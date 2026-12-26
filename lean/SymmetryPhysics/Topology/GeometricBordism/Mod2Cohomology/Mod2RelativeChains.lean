/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Relative Mod-2 Singular Chains, Cochains, and Universal Coefficients

This module builds a concrete `ZMod 2`-linear chain and cochain interface directly on
Mathlib's singular chain complex `AlgebraicTopology.singularChainComplexFunctor`, bridged
by an explicit `LinearEquiv` to finitely supported functions on singular simplices.

## Main Definitions and Theorems

1. **Mod-2 singular chains on `TopCat.toSSet`:** `mod2ChainComplex`, `Mod2Chain`,
   `SingularSimplex`, `simplexChain`, `mod2ChainEquivFinsupp`, `boundary` (`∂² = 0`),
   `chainMap`, and `chainMap_injective`.
2. **`ZMod 2`-linear duality and chain-complex UCT:** `dualMap_surjective_of_injective`,
   `mem_range_dualMap_iff`, `exact_dualMap`, and `gradedUniversalCoeffEquiv`.
3. **Absolute homology, cohomology, and universal coefficients:** `Mod2Homology`,
   `Mod2Cohomology`, `kroneckerEval`, and `universalCoeffEquiv`.
4. **Relative chains, cochains, homology, cohomology, and universal coefficients:**
   `subspaceChains`, `Mod2RelChain`, `relBoundary` (`∂² = 0`), `Mod2RelHomology`,
   `Mod2RelCochain`, `relCochainEquivDual`, `relCoboundary` (`δ² = 0`),
   `Mod2RelCohomology`, `relKroneckerEval`, and `relUniversalCoeffEquiv`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology

noncomputable section

open CategoryTheory Limits
open scoped BigOperators

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Mod-2 Singular Chain Complex on `TopCat.toSSet` -/

/-- The coefficient object `𝔽₂ = ZMod 2` in `ModuleCat (ZMod 2)`. -/
abbrev Z2Cat : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

section SingularChains

variable (X : Type) [TopologicalSpace X]

/-- Mathlib's singular chain complex of `X` with `ZMod 2` coefficients. -/
abbrev mod2ChainComplex : ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Z2Cat).obj
    (TopCat.of X)

/-- Singular `n`-chains on `X` with `ZMod 2` coefficients. -/
abbrev Mod2Chain (n : ℕ) : Type := (mod2ChainComplex X).X n

/-- Singular `n`-simplices of `X`, as `n`-simplices of `TopCat.toSSet.obj (TopCat.of X)`. -/
abbrev SingularSimplex (n : ℕ) : Type :=
  (TopCat.toSSet.obj (TopCat.of X)).obj (.op (SimplexCategory.mk n))

variable {X}

/-- The basis chain in `Mod2Chain X n` corresponding to a singular `n`-simplex `σ`. -/
def simplexChain {n : ℕ} (σ : SingularSimplex X n) : Mod2Chain X n :=
  ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := Z2Cat) σ).hom (1 : ZMod 2)

private def finsuppCofan (S : Type) : Cofan (fun _ : S ↦ Z2Cat) :=
  Cofan.mk (ModuleCat.of (ZMod 2) (S →₀ ZMod 2)) (fun s ↦ ModuleCat.ofHom (Finsupp.lsingle s))

private def isColimitFinsuppCofan (S : Type) : IsColimit (finsuppCofan S) where
  desc c := ModuleCat.ofHom <|
    Finsupp.lift c.pt (ZMod 2) S (fun s ↦ (c.ι.app ⟨s⟩).hom (1 : ZMod 2))
  fac c := by
    rintro ⟨s⟩; apply ModuleCat.hom_ext; refine LinearMap.ext_ring ?_
    change (Finsupp.lift c.pt (ZMod 2) S (fun s' ↦ (c.ι.app ⟨s'⟩).hom (1 : ZMod 2)))
      (Finsupp.single s 1) = (c.ι.app ⟨s⟩).hom (1 : ZMod 2)
    rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]
  uniq c m hm := by
    apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun s ↦ LinearMap.ext_ring ?_
    have hs := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hm ⟨s⟩)) (1 : ZMod 2)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hs
    change m.hom (Finsupp.single s 1) =
      (Finsupp.lift c.pt (ZMod 2) S (fun s' ↦ (c.ι.app ⟨s'⟩).hom (1 : ZMod 2))) (Finsupp.single s 1)
    rw [Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul]
    exact hs

variable (X)

/-- Categorical isomorphism identifying `Mod2Chain X n` with `SingularSimplex X n →₀ ZMod 2`. -/
def mod2ChainIsoFinsupp (n : ℕ) :
    (mod2ChainComplex X).X n ≅ ModuleCat.of (ZMod 2) (SingularSimplex X n →₀ ZMod 2) :=
  IsColimit.coconePointUniqueUpToIso
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan Z2Cat n)
    (isColimitFinsuppCofan (SingularSimplex X n))

/-- Explicit `ZMod 2`-linear equivalence between Mathlib's singular `n`-chains and finitely
supported `ZMod 2`-valued functions on singular `n`-simplices. -/
def mod2ChainEquivFinsupp (n : ℕ) :
    Mod2Chain X n ≃ₗ[ZMod 2] (SingularSimplex X n →₀ ZMod 2) :=
  LinearEquiv.ofLinearMap
    (mod2ChainIsoFinsupp X n).hom.hom (mod2ChainIsoFinsupp X n).inv.hom
    (LinearMap.ext fun x ↦
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mod2ChainIsoFinsupp X n).inv_hom_id) x)
    (LinearMap.ext fun x ↦
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (mod2ChainIsoFinsupp X n).hom_inv_id) x)

variable {X}

@[simp] lemma mod2ChainEquivFinsupp_simplexChain {n : ℕ} (σ : SingularSimplex X n) :
    mod2ChainEquivFinsupp X n (simplexChain σ) = Finsupp.single σ 1 := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj (TopCat.of X)).isColimitChainComplexXCofan Z2Cat n)
    (isColimitFinsuppCofan (SingularSimplex X n)) ⟨σ⟩
  exact congrArg (fun f : Z2Cat ⟶ _ ↦ f.hom (1 : ZMod 2)) h
@[simp] lemma mod2ChainEquivFinsupp_symm_single {n : ℕ} (σ : SingularSimplex X n) (r : ZMod 2) :
    (mod2ChainEquivFinsupp X n).symm (Finsupp.single σ r) = r • simplexChain σ := by
  apply (mod2ChainEquivFinsupp X n).injective; simp [Finsupp.smul_single]
lemma mod2Chain_lhom_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {f g : Mod2Chain X n →ₗ[ZMod 2] M}
    (h : ∀ σ : SingularSimplex X n, f (simplexChain σ) = g (simplexChain σ)) : f = g := by
  ext c; rw [← (mod2ChainEquivFinsupp X n).symm_apply_apply c]
  exact LinearMap.congr_fun (Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring (by simpa using h σ) :
    f.comp (mod2ChainEquivFinsupp X n).symm.toLinearMap =
      g.comp (mod2ChainEquivFinsupp X n).symm.toLinearMap) (mod2ChainEquivFinsupp X n c)
/-- The singular boundary map `∂ : C_{n+1}(X; 𝔽₂) →ₗ[ZMod 2] C_n(X; 𝔽₂)`. -/
def boundary (X : Type) [TopologicalSpace X] (n : ℕ) :
    Mod2Chain X (n + 1) →ₗ[ZMod 2] Mod2Chain X n := ((mod2ChainComplex X).d (n + 1) n).hom
@[simp] lemma boundary_boundary (n : ℕ) (c : Mod2Chain X (n + 2)) :
    boundary X n (boundary X (n + 1) c) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((mod2ChainComplex X).d_comp_d (n + 2) (n + 1) n)) c

private lemma neg_one_pow_zsmul_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (k : ℕ) (x : M) : ((-1 : ℤ) ^ k) • x = x := by
  have hneg : (-x : M) = x := by
    have h2 : (2 : ZMod 2) • x = 0 := by rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
    rw [two_smul] at h2; exact neg_eq_iff_add_eq_zero.mpr h2
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm, mul_zsmul, neg_one_zsmul, ih, hneg]

lemma boundary_simplexChain {n : ℕ} (σ : SingularSimplex X (n + 1)) :
    boundary X n (simplexChain σ) =
      ∑ i : Fin (n + 2), simplexChain ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) := by
  have hd := SSet.ιChainComplex_d (X := TopCat.toSSet.obj (TopCat.of X)) (R := Z2Cat) σ
  have h1 := congrArg (fun f : Z2Cat ⟶ (mod2ChainComplex X).X n ↦ f.hom (1 : ZMod 2)) hd
  change boundary X n (simplexChain σ) =
    (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
      (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := Z2Cat)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)).hom (1 : ZMod 2) at h1
  rw [h1, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply, neg_one_pow_zsmul_zmod2]; rfl

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Induced chain map `f_* : C_n(X; 𝔽₂) →ₗ[ZMod 2] C_n(Y; 𝔽₂)` for a continuous map `f`. -/
def chainMap (f : C(X, Y)) (n : ℕ) : Mod2Chain X n →ₗ[ZMod 2] Mod2Chain Y n :=
  ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} (ZMod 2))).obj Z2Cat).map
    (TopCat.ofHom f)).f n).hom

@[simp] lemma chainMap_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    chainMap (ContinuousMap.id X) n = LinearMap.id := by
  ext c; have h : TopCat.ofHom (ContinuousMap.id X) = 𝟙 (TopCat.of X) := rfl; simp [chainMap, h]
lemma chainMap_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    chainMap (g.comp f) n = (chainMap g n).comp (chainMap f n) := by
  ext c; have h : TopCat.ofHom (g.comp f) = TopCat.ofHom f ≫ TopCat.ofHom g := rfl; simp [chainMap, h]
lemma boundary_chainMap (f : C(X, Y)) (n : ℕ) (c : Mod2Chain X (n + 1)) :
    boundary Y n (chainMap f (n + 1) c) = chainMap f n (boundary X n c) := by
  have h := (((AlgebraicTopology.singularChainComplexFunctor
    (ModuleCat.{0} (ZMod 2))).obj Z2Cat).map (TopCat.ofHom f)).comm (n + 1) n
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h1; exact h1
@[simp] lemma chainMap_simplexChain (f : C(X, Y)) {n : ℕ} (σ : SingularSimplex X n) :
    chainMap f n (simplexChain σ) =
      simplexChain ((TopCat.toSSet.map (TopCat.ofHom f)).app (.op (SimplexCategory.mk n)) σ) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (SSet.ι_chainComplexMap_f (f := TopCat.toSSet.map (TopCat.ofHom f)) (R := Z2Cat) (x := σ))) 1
lemma mod2ChainEquivFinsupp_chainMap (f : C(X, Y)) (n : ℕ) (c : Mod2Chain X n) :
    mod2ChainEquivFinsupp Y n (chainMap f n c) =
      Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (.op (SimplexCategory.mk n)))
        (mod2ChainEquivFinsupp X n c) :=
  LinearMap.congr_fun (mod2Chain_lhom_ext fun σ ↦ by
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] :
    (mod2ChainEquivFinsupp Y n).toLinearMap.comp (chainMap f n) =
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2)
        ((TopCat.toSSet.map (TopCat.ofHom f)).app (.op (SimplexCategory.mk n)))).comp
        (mod2ChainEquivFinsupp X n).toLinearMap) c
@[simp] lemma toSSetObjEquiv_map_apply (f : C(X, Y)) {n : ℕ} (σ : SingularSimplex X n)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of Y) (.op (SimplexCategory.mk n))
      ((TopCat.toSSet.map (TopCat.ofHom f)).app (.op (SimplexCategory.mk n)) σ) t =
      f (TopCat.toSSetObjEquiv (TopCat.of X) (.op (SimplexCategory.mk n)) σ t) := rfl
lemma toSSet_map_injective {f : C(X, Y)} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map (TopCat.ofHom f)).app (.op (SimplexCategory.mk n))) := by
  intro σ₁ σ₂ h; apply (TopCat.toSSetObjEquiv (TopCat.of X) (.op (SimplexCategory.mk n))).injective
  ext t; apply hf; rw [← toSSetObjEquiv_map_apply f σ₁ t, ← toSSetObjEquiv_map_apply f σ₂ t, h]
lemma chainMap_injective {f : C(X, Y)} (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (chainMap f n) := by
  intro c₁ c₂ h; apply (mod2ChainEquivFinsupp X n).injective
  apply Finsupp.mapDomain_injective (toSSet_map_injective hf n)
  rw [← mod2ChainEquivFinsupp_chainMap, ← mod2ChainEquivFinsupp_chainMap, h]

end SingularChains

/-! ### 2. `ZMod 2`-Linear Duality and Graded Chain-Complex UCT -/

section Duality

variable {U V W : Type*} [AddCommGroup U] [Module (ZMod 2) U]
  [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]

lemma dualMap_surjective_of_injective {f : V →ₗ[ZMod 2] W} (hf : Function.Injective f) :
    Function.Surjective f.dualMap := by
  intro α
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot (f := f).mpr hf)
  refine ⟨α.comp g, LinearMap.ext fun v ↦ ?_⟩
  have hgv : g (f v) = v := LinearMap.congr_fun hg v
  simp [LinearMap.dualMap_apply, hgv]

lemma dualMap_injective_of_surjective {f : V →ₗ[ZMod 2] W} (hf : Function.Surjective f) :
    Function.Injective f.dualMap :=
  fun _ _ h ↦ LinearMap.ext fun w ↦ by obtain ⟨v, rfl⟩ := hf w; exact LinearMap.congr_fun h v

lemma mem_range_dualMap_iff (f : V →ₗ[ZMod 2] W) (α : Module.Dual (ZMod 2) V) :
    α ∈ LinearMap.range f.dualMap ↔ LinearMap.ker f ≤ LinearMap.ker α := by
  constructor
  · rintro ⟨β, rfl⟩ v hv; simp [LinearMap.dualMap_apply, LinearMap.mem_ker.mp hv]
  · intro hle
    let αq : (V ⧸ LinearMap.ker f) →ₗ[ZMod 2] ZMod 2 := Submodule.liftQ (LinearMap.ker f) α hle
    let αr : LinearMap.range f →ₗ[ZMod 2] ZMod 2 := αq.comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨β, hβ⟩ := LinearMap.exists_extend αr
    refine ⟨β, LinearMap.ext fun v ↦ ?_⟩
    have h1 : β (f v) = αr ⟨f v, ⟨v, rfl⟩⟩ := LinearMap.congr_fun hβ ⟨f v, ⟨v, rfl⟩⟩
    have h2 : f.quotKerEquivRange.symm ⟨f v, ⟨v, rfl⟩⟩ = Submodule.Quotient.mk v :=
      f.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    simp [LinearMap.dualMap_apply, h1, αr, h2, αq]

lemma exact_dualMap {f : U →ₗ[ZMod 2] V} {g : V →ₗ[ZMod 2] W}
    (hfg : LinearMap.range f = LinearMap.ker g) :
    LinearMap.range g.dualMap = LinearMap.ker f.dualMap := by
  ext α; rw [mem_range_dualMap_iff, ← hfg, LinearMap.mem_ker]
  exact ⟨fun hle ↦ LinearMap.ext fun u ↦ LinearMap.mem_ker.mp (hle ⟨u, rfl⟩),
    fun h _ ⟨u, hu⟩ ↦ hu ▸ LinearMap.congr_fun h u⟩

end Duality

section GradedComplex

variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module (ZMod 2) (C n)]
variable (d : ∀ n, C (n + 1) →ₗ[ZMod 2] C n)

def gradedCycles : (n : ℕ) → Submodule (ZMod 2) (C n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (d n)
def gradedBoundaries (n : ℕ) : Submodule (ZMod 2) (C n) := LinearMap.range (d n)
abbrev gradedBoundariesInCycles (n : ℕ) : Submodule (ZMod 2) (gradedCycles d n) :=
  (gradedBoundaries d n).comap (gradedCycles d n).subtype
abbrev GradedHomology (n : ℕ) : Type := gradedCycles d n ⧸ gradedBoundariesInCycles d n
def gradedHomologyMk (n : ℕ) : gradedCycles d n →ₗ[ZMod 2] GradedHomology d n := Submodule.mkQ _
def gradedCocycles (n : ℕ) : Submodule (ZMod 2) (Module.Dual (ZMod 2) (C n)) :=
  LinearMap.ker (d n).dualMap
def gradedCoboundaries : (n : ℕ) → Submodule (ZMod 2) (Module.Dual (ZMod 2) (C n))
  | 0 => ⊥
  | n + 1 => LinearMap.range (d n).dualMap
abbrev gradedCoboundariesInCocycles (n : ℕ) : Submodule (ZMod 2) (gradedCocycles d n) :=
  (gradedCoboundaries d n).comap (gradedCocycles d n).subtype
abbrev GradedCohomology (n : ℕ) : Type := gradedCocycles d n ⧸ gradedCoboundariesInCocycles d n
def gradedCohomologyMk (n : ℕ) : gradedCocycles d n →ₗ[ZMod 2] GradedCohomology d n :=
  Submodule.mkQ _

def gradedKroneckerEval (n : ℕ) :
    GradedCohomology d n →ₗ[ZMod 2] Module.Dual (ZMod 2) (GradedHomology d n) :=
  Submodule.liftQ (gradedCoboundariesInCocycles d n)
    { toFun := fun α ↦ Submodule.liftQ (gradedBoundariesInCycles d n)
        (α.1.comp (gradedCycles d n).subtype) (by
          rintro ⟨c, _⟩ ⟨x, hx⟩
          change α.1 c = 0
          rw [show c = d n x from hx.symm]
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp α.2) x)
      map_add' := fun _ _ ↦ by ext z; rfl
      map_smul' := fun _ _ ↦ by ext z; rfl }
    (by
      rintro ⟨α, _⟩ hB; ext z
      cases n with
      | zero => have h0 : α = 0 := hB; simp [h0]
      | succ n =>
        obtain ⟨β, hβ⟩ := hB
        change (d n).dualMap β = α at hβ
        have hz : d n z.1 = 0 := z.2
        change α z.1 = 0; rw [← hβ, LinearMap.dualMap_apply, hz, map_zero])

/-- Universal Coefficient Theorem over `𝔽₂` for any `ℕ`-graded chain complex. -/
def gradedUniversalCoeffEquiv (dd : ∀ n c, d n (d (n + 1) c) = 0) (n : ℕ) :
    GradedCohomology d n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (GradedHomology d n) :=
  LinearEquiv.ofBijective (gradedKroneckerEval d n)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      have hvan : ∀ z : gradedCycles d n, α.1 z.1 = 0 := fun z ↦
        LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (gradedHomologyMk d n z)
      rw [Submodule.Quotient.mk_eq_zero]
      cases n with
      | zero => change α.1 = 0; ext c; exact hvan ⟨c, trivial⟩
      | succ n =>
        change α.1 ∈ LinearMap.range (d n).dualMap
        rw [mem_range_dualMap_iff]; exact fun c hc ↦ hvan ⟨c, hc⟩,
    by
      intro φ
      obtain ⟨α, hα⟩ := LinearMap.exists_extend (φ.comp (gradedHomologyMk d n))
      have hα_cyc : α ∈ gradedCocycles d n := by
        ext x
        have hx : d n x ∈ gradedCycles d n := by
          cases n with | zero => trivial | succ n => exact dd n x
        change α (d n x) = 0
        have h1 : α (d n x) = φ (gradedHomologyMk d n ⟨d n x, hx⟩) :=
          LinearMap.congr_fun hα ⟨d n x, hx⟩
        have h0 : gradedHomologyMk d n ⟨d n x, hx⟩ = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
        rw [h1, h0, map_zero]
      refine ⟨gradedCohomologyMk d n ⟨α, hα_cyc⟩, ?_⟩
      ext z
      change gradedKroneckerEval d n (gradedCohomologyMk d n ⟨α, hα_cyc⟩) (gradedHomologyMk d n z) =
        φ (gradedHomologyMk d n z)
      exact LinearMap.congr_fun hα z⟩

end GradedComplex

/-! ### 3. Absolute Mod-2 Homology, Cohomology, and Universal Coefficients -/

section Absolute

variable (X : Type) [TopologicalSpace X]

abbrev Mod2Cycles (n : ℕ) := gradedCycles (boundary X) n
abbrev Mod2Boundaries (n : ℕ) := gradedBoundaries (boundary X) n
abbrev Mod2Homology (n : ℕ) := GradedHomology (boundary X) n
abbrev homologyMk (n : ℕ) := gradedHomologyMk (boundary X) n
abbrev Mod2Cochain (n : ℕ) := Module.Dual (ZMod 2) (Mod2Chain X n)
abbrev coboundary (n : ℕ) : Mod2Cochain X n →ₗ[ZMod 2] Mod2Cochain X (n + 1) :=
  (boundary X n).dualMap
abbrev Mod2Cocycles (n : ℕ) := gradedCocycles (boundary X) n
abbrev Mod2Coboundaries (n : ℕ) := gradedCoboundaries (boundary X) n
abbrev Mod2Cohomology (n : ℕ) := GradedCohomology (boundary X) n
abbrev cohomologyMk (n : ℕ) := gradedCohomologyMk (boundary X) n
abbrev kroneckerEval (n : ℕ) := gradedKroneckerEval (boundary X) n
abbrev universalCoeffEquiv (n : ℕ) := gradedUniversalCoeffEquiv (boundary X) boundary_boundary n

variable {X} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

lemma homologyMk_eq_zero_iff {n : ℕ} (z : Mod2Cycles X n) :
    homologyMk X n z = 0 ↔ z.1 ∈ Mod2Boundaries X n := by
  simp [homologyMk, gradedHomologyMk, Submodule.Quotient.mk_eq_zero]
lemma cohomologyMk_eq_zero_iff {n : ℕ} (α : Mod2Cocycles X n) :
    cohomologyMk X n α = 0 ↔ α.1 ∈ Mod2Coboundaries X n := by
  simp [cohomologyMk, gradedCohomologyMk, Submodule.Quotient.mk_eq_zero]
@[simp] lemma coboundary_apply {n : ℕ} (α : Mod2Cochain X n) (c : Mod2Chain X (n + 1)) :
    coboundary X n α c = α (boundary X n c) := rfl
@[simp] lemma coboundary_coboundary (n : ℕ) (α : Mod2Cochain X n) :
    coboundary X (n + 1) (coboundary X n α) = 0 := by ext c; simp
lemma chainMap_mem_cycles (f : C(X, Y)) {n : ℕ} {c : Mod2Chain X n} (hc : c ∈ Mod2Cycles X n) :
    chainMap f n c ∈ Mod2Cycles Y n := by
  cases n with
  | zero => trivial
  | succ n =>
    simp only [Mod2Cycles, gradedCycles, LinearMap.mem_ker] at hc ⊢
    rw [boundary_chainMap, hc, map_zero]
/-- Induced map `f_* : H_n(X; 𝔽₂) →ₗ[ZMod 2] H_n(Y; 𝔽₂)` in homology. -/
def homologyMap (f : C(X, Y)) (n : ℕ) : Mod2Homology X n →ₗ[ZMod 2] Mod2Homology Y n :=
  Submodule.mapQ (gradedBoundariesInCycles (boundary X) n) (gradedBoundariesInCycles (boundary Y) n)
    ((chainMap f n).restrict (fun _ hc ↦ chainMap_mem_cycles f hc))
    (by rintro ⟨c, _⟩ ⟨x, hx⟩; exact ⟨chainMap f (n + 1) x, by
      change boundary Y n (chainMap f (n + 1) x) = chainMap f n c; rw [boundary_chainMap, hx]; rfl⟩)
@[simp] lemma homologyMap_mk (f : C(X, Y)) (n : ℕ) (z : Mod2Cycles X n) :
    homologyMap f n (homologyMk X n z) =
      homologyMk Y n ⟨chainMap f n z.1, chainMap_mem_cycles f z.2⟩ := rfl
@[simp] lemma homologyMap_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    homologyMap (ContinuousMap.id X) n = LinearMap.id := by
  ext z; change homologyMap (ContinuousMap.id X) n (homologyMk X n z) = homologyMk X n z
  simp [homologyMap_mk]
lemma homologyMap_comp (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    homologyMap (g.comp f) n = (homologyMap g n).comp (homologyMap f n) := by
  ext z; change homologyMap (g.comp f) n (homologyMk X n z) =
    homologyMap g n (homologyMap f n (homologyMk X n z)); simp [homologyMap_mk, chainMap_comp]
def cochainMap (f : C(X, Y)) (n : ℕ) : Mod2Cochain Y n →ₗ[ZMod 2] Mod2Cochain X n :=
  (chainMap f n).dualMap
@[simp] lemma cochainMap_apply (f : C(X, Y)) {n : ℕ} (α : Mod2Cochain Y n) (c : Mod2Chain X n) :
    cochainMap f n α c = α (chainMap f n c) := rfl
lemma coboundary_cochainMap (f : C(X, Y)) (n : ℕ) (α : Mod2Cochain Y n) :
    coboundary X n (cochainMap f n α) = cochainMap f (n + 1) (coboundary Y n α) := by
  ext c; simp [boundary_chainMap]
lemma cochainMap_mem_cocycles (f : C(X, Y)) {n : ℕ} {α : Mod2Cochain Y n}
    (hα : α ∈ Mod2Cocycles Y n) : cochainMap f n α ∈ Mod2Cocycles X n := by
  simp only [Mod2Cocycles, gradedCocycles, LinearMap.mem_ker] at hα ⊢
  rw [show (boundary X n).dualMap = coboundary X n from rfl, coboundary_cochainMap, hα, map_zero]
/-- Induced pullback `f^* : H^n(Y; 𝔽₂) →ₗ[ZMod 2] H^n(X; 𝔽₂)` in cohomology. -/
def cohomologyMap (f : C(X, Y)) (n : ℕ) : Mod2Cohomology Y n →ₗ[ZMod 2] Mod2Cohomology X n :=
  Submodule.mapQ (gradedCoboundariesInCocycles (boundary Y) n)
    (gradedCoboundariesInCocycles (boundary X) n)
    ((cochainMap f n).restrict (fun _ hα ↦ cochainMap_mem_cocycles f hα))
    (by
      cases n with
      | zero => rintro ⟨α, _⟩ h0; have hα0 : α = 0 := h0; change cochainMap f 0 α = 0; simp [hα0]
      | succ n => rintro ⟨α, _⟩ ⟨β, hβ⟩; exact ⟨cochainMap f n β, by
        change coboundary X n (cochainMap f n β) = cochainMap f (n + 1) α
        rw [coboundary_cochainMap, hβ]; rfl⟩)
@[simp] lemma cohomologyMap_mk (f : C(X, Y)) (n : ℕ) (α : Mod2Cocycles Y n) :
    cohomologyMap f n (cohomologyMk Y n α) =
      cohomologyMk X n ⟨cochainMap f n α.1, cochainMap_mem_cocycles f α.2⟩ := rfl
@[simp] lemma kroneckerEval_mk (X : Type) [TopologicalSpace X] (n : ℕ)
    (α : Mod2Cocycles X n) (z : Mod2Cycles X n) :
    kroneckerEval X n (cohomologyMk X n α) (homologyMk X n z) = α.1 z.1 := rfl
lemma kroneckerEval_natural (f : C(X, Y)) (n : ℕ) (x : Mod2Cohomology Y n) (y : Mod2Homology X n) :
    kroneckerEval X n (cohomologyMap f n x) y = kroneckerEval Y n x (homologyMap f n y) := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl

end Absolute

/-! ### 4. Relative Mod-2 Chains, Cochains, Homology, Cohomology, and UCT -/

section Relative

variable (X : Type) [TopologicalSpace X] (A : Set X)

/-- Continuous inclusion `A ↪ X` of a subspace `A : Set X`. -/
def subspaceInclusion {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Submodule `im(i_*) ≤ C_n(X; 𝔽₂)` of chains supported in `A`. -/
def subspaceChains (n : ℕ) : Submodule (ZMod 2) (Mod2Chain X n) :=
  LinearMap.range (chainMap (subspaceInclusion A) n)

lemma boundary_mem_subspaceChains {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    {c : Mod2Chain X (n + 1)} (hc : c ∈ subspaceChains X A (n + 1)) :
    boundary X n c ∈ subspaceChains X A n := by
  obtain ⟨a, rfl⟩ := hc; exact ⟨boundary A n a, (boundary_chainMap (subspaceInclusion A) n a).symm⟩

/-- Relative singular `n`-chains `C_n(X, A; 𝔽₂) = C_n(X; 𝔽₂) ⧸ im(i_*)`. -/
abbrev Mod2RelChain (n : ℕ) : Type := Mod2Chain X n ⧸ subspaceChains X A n
def relChainMk (n : ℕ) : Mod2Chain X n →ₗ[ZMod 2] Mod2RelChain X A n :=
  Submodule.mkQ (subspaceChains X A n)
/-- Induced relative boundary `∂ : C_{n+1}(X, A; 𝔽₂) →ₗ[ZMod 2] C_n(X, A; 𝔽₂)`. -/
def relBoundary (n : ℕ) : Mod2RelChain X A (n + 1) →ₗ[ZMod 2] Mod2RelChain X A n :=
  Submodule.mapQ (subspaceChains X A (n + 1)) (subspaceChains X A n) (boundary X n)
    (fun _ hc ↦ boundary_mem_subspaceChains hc)
@[simp] lemma relBoundary_mk (n : ℕ) (c : Mod2Chain X (n + 1)) :
    relBoundary X A n (relChainMk X A (n + 1) c) = relChainMk X A n (boundary X n c) := rfl
@[simp] lemma relBoundary_relBoundary (n : ℕ) (c : Mod2RelChain X A (n + 2)) :
    relBoundary X A n (relBoundary X A (n + 1) c) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change relChainMk X A n (boundary X n (boundary X (n + 1) c)) = 0
  rw [boundary_boundary, map_zero]
abbrev Mod2RelCycles (n : ℕ) := gradedCycles (relBoundary X A) n
abbrev Mod2RelBoundaries (n : ℕ) := gradedBoundaries (relBoundary X A) n
abbrev Mod2RelHomology (n : ℕ) := GradedHomology (relBoundary X A) n
abbrev relHomologyMk (n : ℕ) := gradedHomologyMk (relBoundary X A) n
lemma relHomologyMk_eq_zero_iff {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (z : Mod2RelCycles X A n) : relHomologyMk X A n z = 0 ↔ z.1 ∈ Mod2RelBoundaries X A n := by
  simp [relHomologyMk, gradedHomologyMk, Submodule.Quotient.mk_eq_zero]

/-- Submodule of cochains on `X` vanishing on `im(i_*)`. -/
def relCochainSubmodule (n : ℕ) : Submodule (ZMod 2) (Mod2Cochain X n) :=
  LinearMap.ker (cochainMap (subspaceInclusion A) n)

lemma mem_relCochainSubmodule_iff {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (α : Mod2Cochain X n) :
    α ∈ relCochainSubmodule X A n ↔ ∀ c ∈ subspaceChains X A n, α c = 0 :=
  ⟨fun hα _ ⟨a, ha⟩ ↦ ha ▸ LinearMap.congr_fun hα a, fun h ↦ LinearMap.ext fun a ↦ h _ ⟨a, rfl⟩⟩

/-- Relative `n`-cochains `C^n(X, A; 𝔽₂) = {α : C_n(X; 𝔽₂) →ₗ 𝔽₂ // ∀ c ∈ im(i_*), α c = 0}`. -/
abbrev Mod2RelCochain (n : ℕ) : Type := ↥(relCochainSubmodule X A n)

/-- Canonical identification `C^n(X, A; 𝔽₂) ≃ₗ[ZMod 2] Dual (C_n(X, A; 𝔽₂))`. -/
def relCochainEquivDual (n : ℕ) :
    Mod2RelCochain X A n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Mod2RelChain X A n) where
  toFun α := Submodule.liftQ (subspaceChains X A n) α.1
    (fun c hc ↦ (mem_relCochainSubmodule_iff α.1).mp α.2 c hc)
  map_add' _ _ := by ext c; rfl
  map_smul' _ _ := by ext c; rfl
  invFun φ := ⟨φ.comp (relChainMk X A n), (mem_relCochainSubmodule_iff _).mpr fun c hc ↦ by
    have h0 : relChainMk X A n c = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hc; simp [h0]⟩
  left_inv _ := by ext c; rfl
  right_inv _ := by ext c; rfl

/-- Relative coboundary `δ : C^n(X, A; 𝔽₂) →ₗ[ZMod 2] C^{n+1}(X, A; 𝔽₂)`. -/
def relCoboundary (n : ℕ) : Mod2RelCochain X A n →ₗ[ZMod 2] Mod2RelCochain X A (n + 1) :=
  (coboundary X n).restrict fun α hα ↦ (mem_relCochainSubmodule_iff _).mpr fun c hc ↦
    (mem_relCochainSubmodule_iff α).mp hα (boundary X n c) (boundary_mem_subspaceChains hc)

@[simp] lemma relCoboundary_val (n : ℕ) (α : Mod2RelCochain X A n) :
    (relCoboundary X A n α).1 = coboundary X n α.1 := rfl
@[simp] lemma relCoboundary_relCoboundary (n : ℕ) (α : Mod2RelCochain X A n) :
    relCoboundary X A (n + 1) (relCoboundary X A n α) = 0 := by
  ext c; exact LinearMap.congr_fun (coboundary_coboundary n α.1) c
lemma relCochainEquivDual_relCoboundary (n : ℕ) (α : Mod2RelCochain X A n) :
    relCochainEquivDual X A (n + 1) (relCoboundary X A n α) =
      (relBoundary X A n).dualMap (relCochainEquivDual X A n α) := by ext c; rfl

def Mod2RelCocycles (n : ℕ) : Submodule (ZMod 2) (Mod2RelCochain X A n) :=
  LinearMap.ker (relCoboundary X A n)
def Mod2RelCoboundaries : (n : ℕ) → Submodule (ZMod 2) (Mod2RelCochain X A n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (relCoboundary X A n)
abbrev Mod2RelCoboundariesInCocycles (n : ℕ) : Submodule (ZMod 2) (Mod2RelCocycles X A n) :=
  (Mod2RelCoboundaries X A n).comap (Mod2RelCocycles X A n).subtype
abbrev Mod2RelCohomology (n : ℕ) : Type :=
  Mod2RelCocycles X A n ⧸ Mod2RelCoboundariesInCocycles X A n
def relCohomologyMk (n : ℕ) : Mod2RelCocycles X A n →ₗ[ZMod 2] Mod2RelCohomology X A n :=
  Submodule.mkQ _
lemma relCohomologyMk_eq_zero_iff {X : Type} [TopologicalSpace X] {A : Set X} {n : ℕ}
    (α : Mod2RelCocycles X A n) :
    relCohomologyMk X A n α = 0 ↔ α.1 ∈ Mod2RelCoboundaries X A n := by
  simp [relCohomologyMk, Submodule.Quotient.mk_eq_zero]

private lemma relCochainEquivDual_mem_cocycles_iff {X : Type} [TopologicalSpace X] {A : Set X}
    {n : ℕ} (α : Mod2RelCochain X A n) :
    relCochainEquivDual X A n α ∈ gradedCocycles (relBoundary X A) n ↔
      α ∈ Mod2RelCocycles X A n := by
  simp only [gradedCocycles, Mod2RelCocycles, LinearMap.mem_ker,
    ← relCochainEquivDual_relCoboundary]
  exact map_eq_zero_iff (relCochainEquivDual X A (n + 1)) (relCochainEquivDual X A (n + 1)).injective

/-- Identification of relative cohomology with the dual-complex cohomology of `C_*(X, A)`. -/
def relCohomologyEquivDualComplex (n : ℕ) :
    Mod2RelCohomology X A n ≃ₗ[ZMod 2] GradedCohomology (relBoundary X A) n :=
  let toZ : Mod2RelCocycles X A n →ₗ[ZMod 2] gradedCocycles (relBoundary X A) n :=
    (relCochainEquivDual X A n).toLinearMap.restrict fun α hα ↦
      (relCochainEquivDual_mem_cocycles_iff α).mpr hα
  let invZ : gradedCocycles (relBoundary X A) n →ₗ[ZMod 2] Mod2RelCocycles X A n :=
    (relCochainEquivDual X A n).symm.toLinearMap.restrict fun φ hφ ↦
      (relCochainEquivDual_mem_cocycles_iff _).mp (by simpa using hφ)
  LinearEquiv.ofLinearMap
    (Submodule.mapQ (Mod2RelCoboundariesInCocycles X A n)
      (gradedCoboundariesInCocycles (relBoundary X A) n) toZ (by
        rintro ⟨α, _⟩ hB
        cases n with
        | zero => have h0 : α = 0 := hB; change relCochainEquivDual X A 0 α = 0; simp [h0]
        | succ n =>
          obtain ⟨β, hβ⟩ := hB
          exact ⟨relCochainEquivDual X A n β, by rw [← relCochainEquivDual_relCoboundary, hβ]; rfl⟩))
    (Submodule.mapQ (gradedCoboundariesInCocycles (relBoundary X A) n)
      (Mod2RelCoboundariesInCocycles X A n) invZ (by
        rintro ⟨φ, _⟩ hB
        cases n with
        | zero => have h0 : φ = 0 := hB; change (relCochainEquivDual X A 0).symm φ = 0; simp [h0]
        | succ n =>
          obtain ⟨ψ, hψ⟩ := hB
          refine ⟨(relCochainEquivDual X A n).symm ψ, (relCochainEquivDual X A (n + 1)).injective ?_⟩
          rw [relCochainEquivDual_relCoboundary, LinearEquiv.apply_symm_apply]
          change (relBoundary X A n).dualMap ψ = (relCochainEquivDual X A (n + 1))
            ((relCochainEquivDual X A (n + 1)).symm φ)
          rw [LinearEquiv.apply_symm_apply]; exact hψ))
    (by
      ext φ
      exact congrArg (gradedCohomologyMk (relBoundary X A) n)
        (Subtype.ext ((relCochainEquivDual X A n).apply_symm_apply φ.1)))
    (by
      ext α
      exact congrArg (relCohomologyMk X A n)
        (Subtype.ext ((relCochainEquivDual X A n).symm_apply_apply α.1)))

/-- Universal Coefficient Theorem over `𝔽₂` (relative):
`H^n(X, A; 𝔽₂) ≃ₗ[ZMod 2] Dual (H_n(X, A; 𝔽₂))`. -/
def relUniversalCoeffEquiv (n : ℕ) :
    Mod2RelCohomology X A n ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Mod2RelHomology X A n) :=
  (relCohomologyEquivDualComplex X A n).trans
    (gradedUniversalCoeffEquiv (relBoundary X A) (relBoundary_relBoundary X A) n)

/-- Relative Kronecker evaluation `H^n(X, A; 𝔽₂) →ₗ[ZMod 2] Dual (H_n(X, A; 𝔽₂))`. -/
def relKroneckerEval (n : ℕ) :
    Mod2RelCohomology X A n →ₗ[ZMod 2] Module.Dual (ZMod 2) (Mod2RelHomology X A n) :=
  (relUniversalCoeffEquiv X A n).toLinearMap

@[simp] lemma relUniversalCoeffEquiv_apply (n : ℕ) (x : Mod2RelCohomology X A n) :
    relUniversalCoeffEquiv X A n x = relKroneckerEval X A n x := rfl
@[simp] lemma relKroneckerEval_mk (n : ℕ) (α : Mod2RelCocycles X A n) (z : Mod2RelCycles X A n) :
    relKroneckerEval X A n (relCohomologyMk X A n α) (relHomologyMk X A n z) =
      relCochainEquivDual X A n α.1 z.1 := rfl
lemma relKroneckerEval_mk_chain (n : ℕ) (α : Mod2RelCocycles X A n) (c : Mod2Chain X n)
    (hc : relChainMk X A n c ∈ Mod2RelCycles X A n) :
    relKroneckerEval X A n (relCohomologyMk X A n α)
      (relHomologyMk X A n ⟨relChainMk X A n c, hc⟩) = α.1.1 c := rfl

end Relative

end

end SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
