/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProductBase

/-!
# Absolute Mod-2 Simplicial Homology, Cohomology, Cup Product, and Cap Product

This module constructs absolute mod-2 simplicial homology `H_n(S; 𝔽₂)` and cohomology
`H^n(S; 𝔽₂)` on any simplicial set `S : SSet.{u}`, proves an explicit isomorphism to Mathlib's
`S.homology (ModuleCat.of (ZMod 2) (ZMod 2)) n`, and induces the Kronecker pairing, Alexander–Whitney
cup product, and cap product together with associativity, unit, adjointness, and naturality.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators

universe u

/-! ### 1. Absolute Mod-2 Homology and Mathlib Isomorphism -/

/-- Mod-2 simplicial `n`-cycles of `S`. -/
noncomputable def cycles (S : SSet.{u}) (n : ℕ) : Submodule (ZMod 2) (Mod2Chain S n) :=
  match n with
  | 0 => ⊤
  | n + 1 => LinearMap.ker (boundary S n)

/-- Mod-2 simplicial `n`-boundaries inside `cycles S n`. -/
noncomputable def boundaries (S : SSet.{u}) (n : ℕ) : Submodule (ZMod 2) (cycles S n) :=
  LinearMap.range ((boundary S n).codRestrict (cycles S n) fun z =>
    match n with
    | 0 => trivial
    | n + 1 => boundary_boundary S n z)

/-- Absolute mod-2 simplicial homology `H_n(S; 𝔽₂)`. -/
abbrev Homology (S : SSet.{u}) (n : ℕ) : Type u :=
  cycles S n ⧸ boundaries S n

/-- Quotient projection `Z_n(S; 𝔽₂) →ₗ H_n(S; 𝔽₂)`. -/
noncomputable def homologyMk (S : SSet.{u}) (n : ℕ) : cycles S n →ₗ[ZMod 2] Homology S n :=
  (boundaries S n).mkQ

lemma boundary_chainCast_of_mem_cycles (S : SSet.{u}) {m n : ℕ} (h : m = n + 1)
    {z : Mod2Chain S m} (hz : z ∈ cycles S m) :
    boundary S n (chainCast S h z) = 0 := by
  subst h; rw [chainCast_refl]; exact hz

private lemma mod2ChainComplex_d_apply (S : SSet.{u}) (n : ℕ) (w : Mod2Chain S (n + 1)) :
    ((mod2ChainComplex S).d (n + 1) n).hom w = boundary S n w := by
  have hd : (mod2ChainComplex S).d (n + 1) n = ModuleCat.ofHom (boundary S n) := by
    dsimp [mod2ChainComplex]; exact ChainComplex.of_d _ _ n
  exact congrArg (fun f : (mod2ChainComplex S).X (n + 1) ⟶ (mod2ChainComplex S).X n => f.hom w) hd

/-- Explicit isomorphism between `Homology S n` and Mathlib's
`S.homology (ModuleCat.of (ZMod 2) (ZMod 2)) n`. -/
noncomputable def homologyIsoMathlib (S : SSet.{0}) (n : ℕ) :
    ModuleCat.of (ZMod 2) (Homology S n) ≅ S.homology (ModuleCat.of (ZMod 2) (ZMod 2)) n := by
  have h1 : ModuleCat.of (ZMod 2) (Homology S n) ≅ (mod2ChainComplex S).homology n := by
    cases n with
    | zero =>
      let SC := (mod2ChainComplex S).sc' 1 0 0
      have hsc : (mod2ChainComplex S).homology 0 ≅ SC.homology :=
        (mod2ChainComplex S).homologyIsoSc' 1 0 0 (by simp) (by simp)
      refine ?_ ≪≫ SC.moduleCatHomologyIso.symm ≪≫ hsc.symm
      have hg : SC.g = 0 :=
        (mod2ChainComplex S).shape 0 0 (by simp [ComplexShape.down])
      have hker : LinearMap.ker SC.g.hom = cycles S 0 := by
        ext z
        simp only [LinearMap.mem_ker, hg, ModuleCat.hom_zero, LinearMap.zero_apply, cycles]
        exact ⟨fun _ => trivial, fun _ => trivial⟩
      let eK : cycles S 0 ≃ₗ[ZMod 2] LinearMap.ker SC.g.hom := LinearEquiv.ofEq _ _ hker.symm
      have hmap : Submodule.map eK.toLinearMap (boundaries S 0) =
          LinearMap.range SC.moduleCatToCycles := by
        ext ⟨z, hz⟩
        simp only [Submodule.mem_map, boundaries, LinearMap.mem_range,
          ShortComplex.moduleCatToCycles, LinearMap.codRestrict_apply, Subtype.ext_iff, eK]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨w, hw1⟩, hw2⟩
          refine ⟨w, ?_⟩
          change ((mod2ChainComplex S).d 1 0).hom w = z
          rw [mod2ChainComplex_d_apply]
          exact hw1.trans hw2
        · rintro ⟨w, hw⟩
          have hw' : boundary S 0 w = z := by
            rw [← mod2ChainComplex_d_apply S 0 w]; exact hw
          exact ⟨⟨boundary S 0 w, trivial⟩, ⟨w, rfl⟩, hw'⟩
      exact (Submodule.Quotient.equiv _ _ eK hmap).toModuleIso
    | succ k =>
      let SC := (mod2ChainComplex S).sc' (k + 2) (k + 1) k
      have hsc : (mod2ChainComplex S).homology (k + 1) ≅ SC.homology :=
        (mod2ChainComplex S).homologyIsoSc' (k + 2) (k + 1) k (by simp) (by simp)
      refine ?_ ≪≫ SC.moduleCatHomologyIso.symm ≪≫ hsc.symm
      have hker : LinearMap.ker SC.g.hom = cycles S (k + 1) := by
        ext z
        exact Iff.of_eq (congrArg (· = 0) (mod2ChainComplex_d_apply S k z))
      let eK : cycles S (k + 1) ≃ₗ[ZMod 2] LinearMap.ker SC.g.hom :=
        LinearEquiv.ofEq _ _ hker.symm
      have hmap : Submodule.map eK.toLinearMap (boundaries S (k + 1)) =
          LinearMap.range SC.moduleCatToCycles := by
        ext ⟨z, hz⟩
        simp only [Submodule.mem_map, boundaries, LinearMap.mem_range,
          ShortComplex.moduleCatToCycles, LinearMap.codRestrict_apply, Subtype.ext_iff, eK]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨w, hw1⟩, hw2⟩
          refine ⟨w, ?_⟩
          change ((mod2ChainComplex S).d (k + 2) (k + 1)).hom w = z
          rw [mod2ChainComplex_d_apply]
          exact hw1.trans hw2
        · rintro ⟨w, hw⟩
          have hw' : boundary S (k + 1) w = z := by
            rw [← mod2ChainComplex_d_apply S (k + 1) w]; exact hw
          exact ⟨⟨boundary S (k + 1) w, boundary_boundary S k w⟩, ⟨w, rfl⟩, hw'⟩
      exact (Submodule.Quotient.equiv _ _ eK hmap).toModuleIso
  exact h1 ≪≫ (HomologicalComplex.homologyFunctor _ _ n).mapIso (mod2ChainComplexIso S)

/-- Specialization of `homologyIsoMathlib` to Mathlib's singular homology of `X : TopCat.{0}`. -/
noncomputable def singularHomologyIsoMathlib (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.of (ZMod 2) (Homology (TopCat.toSSet.obj X) n) ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj X :=
  homologyIsoMathlib (TopCat.toSSet.obj X) n

/-! ### 2. Absolute Mod-2 Cohomology -/

/-- Mod-2 simplicial `n`-cocycles of `S`. -/
def cocycles (S : SSet.{u}) (n : ℕ) : Submodule (ZMod 2) (Mod2Cochain S n) :=
  LinearMap.ker (coboundary S n)

/-- Mod-2 simplicial `n`-coboundaries inside `cocycles S n`. -/
def coboundaries (S : SSet.{u}) (n : ℕ) : Submodule (ZMod 2) (cocycles S n) :=
  match n with
  | 0 => ⊥
  | n + 1 => LinearMap.range ((coboundary S n).codRestrict (cocycles S (n + 1))
      (coboundary_coboundary S n))

/-- Absolute mod-2 simplicial cohomology `H^n(S; 𝔽₂)`. -/
abbrev Cohomology (S : SSet.{u}) (n : ℕ) : Type u :=
  cocycles S n ⧸ coboundaries S n

/-- Quotient projection `Z^n(S; 𝔽₂) →ₗ H^n(S; 𝔽₂)`. -/
def cohomologyMk (S : SSet.{u}) (n : ℕ) : cocycles S n →ₗ[ZMod 2] Cohomology S n :=
  (coboundaries S n).mkQ

/-! ### 3. Degree Casts and Functoriality -/

/-- Degree-cast equivalence on homology induced by `m = n`. -/
noncomputable def homologyCast (S : SSet.{u}) {m n : ℕ} (h : m = n) :
    Homology S m ≃ₗ[ZMod 2] Homology S n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

lemma homologyCast_mk (S : SSet.{u}) {m n : ℕ} (h : m = n) (z : cycles S m) :
    homologyCast S h (homologyMk S m z) =
      homologyMk S n ⟨chainCast S h z.1, by subst h; simp [z.2]⟩ := by
  subst h; simp [homologyCast]

/-- Degree-cast equivalence on cohomology induced by `m = n`. -/
def cohomologyCast (S : SSet.{u}) {m n : ℕ} (h : m = n) :
    Cohomology S m ≃ₗ[ZMod 2] Cohomology S n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

lemma cohomologyCast_mk (S : SSet.{u}) {m n : ℕ} (h : m = n) (α : cocycles S m) :
    cohomologyCast S h (cohomologyMk S m α) =
      cohomologyMk S n ⟨cochainCast S h α.1, by subst h; simp [α.2]⟩ := by
  subst h; simp [cohomologyCast]

/-- Induced pushforward `f_* : H_n(S₁; 𝔽₂) →ₗ H_n(S₂; 𝔽₂)`. -/
noncomputable def homologyMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) :
    Homology S₁ n →ₗ[ZMod 2] Homology S₂ n :=
  Submodule.mapQ (boundaries S₁ n) (boundaries S₂ n)
    ((chainMap f n).restrict fun z hz => by
      cases n with
      | zero => trivial
      | succ k =>
        change boundary S₂ k (chainMap f (k + 1) z) = 0
        rw [← chainMap_boundary, show boundary S₁ k z = 0 from hz, map_zero])
    (by
      rintro _ ⟨w, rfl⟩
      exact ⟨chainMap f (n + 1) w, Subtype.ext (chainMap_boundary f n w).symm⟩)

@[simp]
lemma homologyMap_mk {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (z : cycles S₁ n) :
    homologyMap f n (homologyMk S₁ n z) = homologyMk S₂ n ⟨chainMap f n z.1, by
      cases n with
      | zero => trivial
      | succ k =>
        change boundary S₂ k (chainMap f (k + 1) z.1) = 0
        rw [← chainMap_boundary, show boundary S₁ k z.1 = 0 from z.2, map_zero]⟩ := rfl

/-- Induced pullback `f^* : H^n(S₂; 𝔽₂) →ₗ H^n(S₁; 𝔽₂)`. -/
def cohomologyMap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) :
    Cohomology S₂ n →ₗ[ZMod 2] Cohomology S₁ n :=
  Submodule.mapQ (coboundaries S₂ n) (coboundaries S₁ n)
    ((cochainMap f n).restrict fun α hα => by
      change coboundary S₁ n (cochainMap f n α) = 0
      rw [← cochainMap_coboundary, show coboundary S₂ n α = 0 from hα, map_zero])
    (by
      cases n with
      | zero => simp [coboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        exact ⟨cochainMap f k β, Subtype.ext (cochainMap_coboundary f k β).symm⟩)

@[simp]
lemma cohomologyMap_mk {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) (n : ℕ) (α : cocycles S₂ n) :
    cohomologyMap f n (cohomologyMk S₂ n α) = cohomologyMk S₁ n ⟨cochainMap f n α.1, by
      change coboundary S₁ n (cochainMap f n α.1) = 0
      rw [← cochainMap_coboundary, show coboundary S₂ n α.1 = 0 from α.2, map_zero]⟩ := rfl

/-! ### 4. Induced Kronecker Pairing, Cup Product, and Cap Product -/

/-- Kronecker pairing on absolute cohomology and homology:
`⟨·, ·⟩ : H^n(S; 𝔽₂) →ₗ H_n(S; 𝔽₂) →ₗ 𝔽₂`. -/
noncomputable def homologyKronecker (S : SSet.{u}) (n : ℕ) :
    Cohomology S n →ₗ[ZMod 2] Homology S n →ₗ[ZMod 2] ZMod 2 :=
  Submodule.liftQ (coboundaries S n)
    { toFun := fun α =>
        Submodule.liftQ (boundaries S n)
          ((kronecker S n α.1).comp (cycles S n).subtype)
          (by
            rintro _ ⟨w, rfl⟩
            change kronecker S n α.1 (boundary S n w) = 0
            rw [← kronecker_coboundary, show coboundary S n α.1 = 0 from α.2, map_zero,
              LinearMap.zero_apply])
      map_add' := fun _ _ => by ext ⟨z, hz⟩; simp
      map_smul' := fun _ _ => by ext ⟨z, hz⟩; simp }
    (by
      cases n with
      | zero => simp [coboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩
        ext ⟨z, hz⟩
        change kronecker S (k + 1) (coboundary S k β) z = 0
        rw [kronecker_coboundary, show boundary S k z = 0 from hz, map_zero])

@[simp]
lemma homologyKronecker_mk (S : SSet.{u}) (n : ℕ) (α : cocycles S n) (z : cycles S n) :
    homologyKronecker S n (cohomologyMk S n α) (homologyMk S n z) = kronecker S n α.1 z.1 := rfl

/-- Unit element `1 ∈ H^0(S; 𝔽₂)` for the cup and cap products. -/
def cohomologyOne (S : SSet.{u}) : Cohomology S 0 :=
  cohomologyMk S 0 ⟨cochainOne S, coboundary_cochainOne S⟩

private lemma cochainCup_mem_cocycles (S : SSet.{u}) {p q : ℕ}
    (α : cocycles S p) (β : cocycles S q) :
    cochainCup S α.1 β.1 ∈ cocycles S (p + q) := by
  change coboundary S (p + q) (cochainCup S α.1 β.1) = 0
  rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2,
    show coboundary S q β.1 = 0 from β.2]
  simp

private lemma cohomologyMk_eq_zero_of_cochainCast (S : SSet.{u}) {m n : ℕ} (h : m + 1 = n)
    (α : cocycles S n) (β : Mod2Cochain S m) (hβ : cochainCast S h (coboundary S m β) = α.1) :
    cohomologyMk S n α = 0 := by
  subst h; rw [cochainCast_refl] at hβ
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β, Subtype.ext hβ⟩

/-- Induced cup product `⌣ : H^p(S; 𝔽₂) →ₗ H^q(S; 𝔽₂) →ₗ H^{p+q}(S; 𝔽₂)`. -/
def cup (S : SSet.{u}) {p q : ℕ} :
    Cohomology S p →ₗ[ZMod 2] Cohomology S q →ₗ[ZMod 2] Cohomology S (p + q) :=
  Submodule.liftQ (coboundaries S p)
    { toFun := fun α =>
        Submodule.liftQ (coboundaries S q)
          { toFun := fun β => cohomologyMk S (p + q) ⟨cochainCup S α.1 β.1,
              cochainCup_mem_cocycles S α β⟩
            map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
          (by
            cases q with
            | zero => simp [coboundaries]
            | succ q' =>
              rintro _ ⟨γ, rfl⟩
              refine cohomologyMk_eq_zero_of_cochainCast S rfl _ (cochainCup S α.1 γ) ?_
              rw [cochainCast_refl]
              change coboundary S (p + q') (cochainCup S α.1 γ) =
                cochainCup S α.1 (coboundary S q' γ)
              rw [coboundary_cochainCup, show coboundary S p α.1 = 0 from α.2]
              simp)
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun β => by
        change cohomologyMk S (p + q) _ = cohomologyMk S (p + q) _ + cohomologyMk S (p + q) _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun β => by
        change cohomologyMk S (p + q) _ = c • cohomologyMk S (p + q) _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by
      cases p with
      | zero => simp [coboundaries]
      | succ p' =>
        rintro _ ⟨γ, rfl⟩
        refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
        refine cohomologyMk_eq_zero_of_cochainCast S (Nat.add_right_comm p' q 1) _
          (cochainCup S γ β.1) ?_
        rw [coboundary_cochainCup, show coboundary S q β.1 = 0 from β.2]
        simp [cochainCast_trans]; rfl)

@[simp]
lemma cup_mk (S : SSet.{u}) {p q : ℕ} (α : cocycles S p) (β : cocycles S q) :
    cup S (cohomologyMk S p α) (cohomologyMk S q β) =
      cohomologyMk S (p + q) ⟨cochainCup S α.1 β.1, cochainCup_mem_cocycles S α β⟩ := rfl

lemma cup_assoc (S : SSet.{u}) {p q r : ℕ}
    (α : Cohomology S p) (β : Cohomology S q) (γ : Cohomology S r) :
    cohomologyCast S (Nat.add_assoc p q r) (cup S (cup S α β) γ) = cup S α (cup S β γ) := by
  refine Quotient.inductionOn' α fun α => Quotient.inductionOn' β fun β =>
    Quotient.inductionOn' γ fun γ => ?_
  change cohomologyCast S (Nat.add_assoc p q r) (cohomologyMk S _ _) = cohomologyMk S _ _
  rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCup_assoc S α.1 β.1 γ.1)

lemma cup_one_left (S : SSet.{u}) {q : ℕ} (β : Cohomology S q) :
    cohomologyCast S (Nat.zero_add q) (cup S (cohomologyOne S) β) = β := by
  refine Quotient.inductionOn' β fun β => ?_
  change cohomologyCast S (Nat.zero_add q) (cohomologyMk S _ _) = cohomologyMk S _ _
  rw [cohomologyCast_mk]; congr 1; exact Subtype.ext (cochainCup_one_left S β.1)

lemma cup_one_right (S : SSet.{u}) {p : ℕ} (α : Cohomology S p) :
    cup S α (cohomologyOne S) = α := by
  refine Quotient.inductionOn' α fun α => ?_
  change cohomologyMk S p _ = cohomologyMk S p α
  congr 1; exact Subtype.ext (cochainCup_one_right S α.1)

lemma cohomologyMap_cup {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {p q : ℕ}
    (α : Cohomology S₂ p) (β : Cohomology S₂ q) :
    cohomologyMap f (p + q) (cup S₂ α β) =
      cup S₁ (cohomologyMap f p α) (cohomologyMap f q β) := by
  refine Quotient.inductionOn' α fun α => Quotient.inductionOn' β fun β => ?_
  change cohomologyMk S₁ (p + q) _ = cohomologyMk S₁ (p + q) _
  congr 1; exact Subtype.ext (cochainMap_cochainCup f α.1 β.1)

private lemma chainCap_mem_cycles (S : SSet.{u}) {p q : ℕ}
    (z : cycles S (p + q)) (β : cocycles S q) :
    chainCap S z.1 β.1 ∈ cycles S p := by
  cases p with
  | zero => trivial
  | succ p' =>
    change boundary S p' (chainCap S z.1 β.1) = 0
    let z' := chainCast S (Nat.add_right_comm p' 1 q) z.1
    have hz : chainCast S (Nat.add_right_comm p' q 1) z' = z.1 := by
      simp only [z', chainCast_trans, chainCast_refl]
    rw [← hz, boundary_chainCap, show coboundary S q β.1 = 0 from β.2, map_zero, add_zero,
      boundary_chainCast_of_mem_cycles S (Nat.add_right_comm p' 1 q) z.2, map_zero,
      LinearMap.zero_apply]

/-- Induced cap product `∩ : H_{p+q}(S; 𝔽₂) →ₗ H^q(S; 𝔽₂) →ₗ H_p(S; 𝔽₂)`. -/
noncomputable def cap (S : SSet.{u}) {p q : ℕ} :
    Homology S (p + q) →ₗ[ZMod 2] Cohomology S q →ₗ[ZMod 2] Homology S p :=
  Submodule.liftQ (boundaries S (p + q))
    { toFun := fun z =>
        Submodule.liftQ (coboundaries S q)
          { toFun := fun β => homologyMk S p ⟨chainCap S z.1 β.1, chainCap_mem_cycles S z β⟩
            map_add' := fun _ _ => by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => by rw [← map_smul]; congr 1; exact Subtype.ext (map_smul _ _ _) }
          (by
            cases q with
            | zero => simp [coboundaries]
            | succ q' =>
              rintro _ ⟨γ, rfl⟩
              refine (Submodule.Quotient.mk_eq_zero _).mpr
                ⟨chainCap S (chainCast S (Nat.add_right_comm p q' 1) z.1) γ, Subtype.ext ?_⟩
              change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q' 1) z.1) γ) =
                chainCap S z.1 (coboundary S q' γ)
              have hbd : boundary S (p + q') z.1 = 0 := z.2
              rw [boundary_chainCap, hbd, map_zero, LinearMap.zero_apply, zero_add])
      map_add' := fun _ _ => LinearMap.ext fun β => Quotient.inductionOn' β fun β => by
        change homologyMk S p _ = homologyMk S p _ + homologyMk S p _
        rw [← map_add]; congr 1; exact Subtype.ext (by simp)
      map_smul' := fun c _ => LinearMap.ext fun β => Quotient.inductionOn' β fun β => by
        change homologyMk S p _ = c • homologyMk S p _
        rw [← map_smul]; congr 1; exact Subtype.ext (by simp) }
    (by
      rintro _ ⟨w, rfl⟩
      refine LinearMap.ext fun β => Quotient.inductionOn' β fun β => ?_
      refine (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1, Subtype.ext ?_⟩
      change boundary S p (chainCap S (chainCast S (Nat.add_right_comm p q 1) w) β.1) =
        chainCap S (boundary S (p + q) w) β.1
      rw [boundary_chainCap, show coboundary S q β.1 = 0 from β.2, map_zero, add_zero])

@[simp]
lemma cap_mk (S : SSet.{u}) {p q : ℕ} (z : cycles S (p + q)) (β : cocycles S q) :
    cap S (homologyMk S (p + q) z) (cohomologyMk S q β) =
      homologyMk S p ⟨chainCap S z.1 β.1, chainCap_mem_cycles S z β⟩ := rfl

/-! ### 5. Exact Algebraic Identities on Absolute Homology and Cohomology -/

/-- Associativity of the cap product on homology: `(z ∩ β) ∩ α = z ∩ (α ⌣ β)`. -/
theorem cap_assoc (S : SSet.{u}) {p q r : ℕ}
    (z : Homology S ((p + q) + r)) (β : Cohomology S r) (α : Cohomology S q) :
    cap S (cap S z β) α = cap S (homologyCast S (Nat.add_assoc p q r) z) (cup S α β) := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' β fun β =>
    Quotient.inductionOn' α fun α => ?_
  change homologyMk S p _ =
    cap S (homologyCast S (Nat.add_assoc p q r) (homologyMk S _ z))
      (cup S (cohomologyMk S q α) (cohomologyMk S r β))
  rw [homologyCast_mk, cup_mk, cap_mk]
  congr 1; exact Subtype.ext (chainCap_assoc S z.1 β.1 α.1)

/-- Right unit law for the cap product on homology: `z ∩ 1 = z`. -/
theorem cap_one (S : SSet.{u}) {p : ℕ} (z : Homology S (p + 0)) :
    cap S z (cohomologyOne S) = z := by
  refine Quotient.inductionOn' z fun z => ?_
  change homologyMk S p _ = homologyMk S p z
  congr 1; exact Subtype.ext (chainCap_one S z.1)

/-- Kronecker–cup–cap adjointness on absolute homology and cohomology:
`⟨α, z ∩ β⟩ = ⟨α ⌣ β, z⟩`. -/
theorem kronecker_cap (S : SSet.{u}) {p q : ℕ}
    (α : Cohomology S p) (z : Homology S (p + q)) (β : Cohomology S q) :
    homologyKronecker S p α (cap S z β) = homologyKronecker S (p + q) (cup S α β) z := by
  refine Quotient.inductionOn' α fun α => Quotient.inductionOn' z fun z =>
    Quotient.inductionOn' β fun β => ?_
  exact kronecker_chainCap S α.1 z.1 β.1

/-- Naturality of the cap product under morphisms of simplicial sets:
`f_* (z ∩ f^* α) = (f_* z) ∩ α`. -/
theorem homologyMap_cap {S₁ S₂ : SSet.{u}} (f : S₁ ⟶ S₂) {p q : ℕ}
    (z : Homology S₁ (p + q)) (α : Cohomology S₂ q) :
    homologyMap f p (cap S₁ z (cohomologyMap f q α)) =
      cap S₂ (homologyMap f (p + q) z) α := by
  refine Quotient.inductionOn' z fun z => Quotient.inductionOn' α fun α => ?_
  change homologyMk S₂ p _ = homologyMk S₂ p _
  congr 1; exact Subtype.ext (chainMap_chainCap f z.1 α.1)

/-! ### 6. Relative Chains, Cochains, Homology, and Cohomology for a Subcomplex -/

/-- Chains on `S` supported in a subcomplex `A : S.Subcomplex`, defined as `im(i_*)`. -/
noncomputable def subcomplexChains (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (Mod2Chain S n) :=
  LinearMap.range (chainMap A.ι n)

/-- Relative cochains on `(S, A)` vanishing on `A`, defined as `ker(i^*)`. -/
def relCochains (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (Mod2Cochain S n) :=
  LinearMap.ker (cochainMap A.ι n)

lemma chainMap_subcomplex_ι_injective (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Function.Injective (chainMap A.ι n) :=
  Finsupp.mapDomain_injective Subtype.val_injective

lemma coboundary_mem_relCochains (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ}
    {α : Mod2Cochain S n} (hα : α ∈ relCochains S A n) :
    coboundary S n α ∈ relCochains S A (n + 1) := by
  change cochainMap A.ι (n + 1) (coboundary S n α) = 0
  rw [cochainMap_coboundary, show cochainMap A.ι n α = 0 from hα, map_zero]

lemma chainCap_mem_subcomplexChains (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    {z : Mod2Chain S (p + q)} (hz : z ∈ subcomplexChains S A (p + q)) (α : Mod2Cochain S q) :
    chainCap S z α ∈ subcomplexChains S A p := by
  rcases hz with ⟨a, rfl⟩
  exact ⟨chainCap (A : SSet.{u}) a (cochainMap A.ι q α), chainMap_chainCap A.ι a α⟩

lemma chainCap_eq_zero_of_subcomplex_rel (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    {z : Mod2Chain S (p + q)} (hz : z ∈ subcomplexChains S A (p + q))
    {α : Mod2Cochain S q} (hα : α ∈ relCochains S A q) :
    chainCap S z α = 0 := by
  rcases hz with ⟨a, rfl⟩
  rw [← chainMap_chainCap, show cochainMap A.ι q α = 0 from hα, map_zero, map_zero]

lemma kronecker_eq_zero_of_rel_subcomplex (S : SSet.{u}) (A : S.Subcomplex) {n : ℕ}
    {α : Mod2Cochain S n} (hα : α ∈ relCochains S A n)
    {z : Mod2Chain S n} (hz : z ∈ subcomplexChains S A n) :
    kronecker S n α z = 0 := by
  rcases hz with ⟨a, rfl⟩
  rw [kronecker_chainMap, show cochainMap A.ι n α = 0 from hα, map_zero, LinearMap.zero_apply]

lemma cochainCup_mem_relCochains_left (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    {α : Mod2Cochain S p} (hα : α ∈ relCochains S A p) (β : Mod2Cochain S q) :
    cochainCup S α β ∈ relCochains S A (p + q) := by
  change cochainMap A.ι (p + q) (cochainCup S α β) = 0
  rw [cochainMap_cochainCup, show cochainMap A.ι p α = 0 from hα, map_zero, LinearMap.zero_apply]

lemma cochainCup_mem_relCochains_right (S : SSet.{u}) (A : S.Subcomplex) {p q : ℕ}
    (α : Mod2Cochain S p) {β : Mod2Cochain S q} (hβ : β ∈ relCochains S A q) :
    cochainCup S α β ∈ relCochains S A (p + q) := by
  change cochainMap A.ι (p + q) (cochainCup S α β) = 0
  rw [cochainMap_cochainCup, show cochainMap A.ι q β = 0 from hβ, map_zero]

/-- Relative `n`-cycles of `(S, A)`: chains `z ∈ C_n(S)` with `∂ z ∈ C_{n-1}(A)`. -/
noncomputable def relCycles (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (Mod2Chain S n) :=
  match n with
  | 0 => ⊤
  | n + 1 => Submodule.comap (boundary S n) (subcomplexChains S A n)

lemma boundary_mem_relCycles (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (w : Mod2Chain S (n + 1)) : boundary S n w ∈ relCycles S A n := by
  cases n with
  | zero => trivial
  | succ k =>
    change boundary S k (boundary S (k + 1) w) ∈ subcomplexChains S A k
    rw [boundary_boundary]; exact Submodule.zero_mem _

lemma chainMap_ι_mem_relCycles (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ)
    (a : Mod2Chain (A : SSet.{u}) n) : chainMap A.ι n a ∈ relCycles S A n := by
  cases n with
  | zero => trivial
  | succ k =>
    change boundary S k (chainMap A.ι (k + 1) a) ∈ subcomplexChains S A k
    exact ⟨boundary (A : SSet.{u}) k a, chainMap_boundary A.ι k a⟩

/-- Relative `n`-boundaries of `(S, A)` inside `relCycles S A n`. -/
noncomputable def relBoundaries (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (relCycles S A n) :=
  LinearMap.range ((boundary S n).codRestrict (relCycles S A n) (boundary_mem_relCycles S A n)) ⊔
  LinearMap.range ((chainMap A.ι n).codRestrict (relCycles S A n) (chainMap_ι_mem_relCycles S A n))

/-- Relative mod-2 simplicial homology `H_n(S, A; 𝔽₂)`. -/
abbrev RelHomology (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) : Type u :=
  relCycles S A n ⧸ relBoundaries S A n

/-- Quotient projection `Z_n(S, A; 𝔽₂) →ₗ H_n(S, A; 𝔽₂)`. -/
noncomputable def relHomologyMk (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    relCycles S A n →ₗ[ZMod 2] RelHomology S A n :=
  (relBoundaries S A n).mkQ

/-- Degree-cast equivalence on relative homology induced by `m = n`. -/
noncomputable def relHomologyCast (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    RelHomology S A m ≃ₗ[ZMod 2] RelHomology S A n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

lemma relHomologyCast_mk (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (z : relCycles S A m) :
    relHomologyCast S A h (relHomologyMk S A m z) =
      relHomologyMk S A n ⟨chainCast S h z.1, by subst h; simp [z.2]⟩ := by
  subst h; simp [relHomologyCast]

lemma boundary_chainCast_of_mem_relCycles (S : SSet.{u}) (A : S.Subcomplex) {m n : ℕ}
    (h : m = n + 1) {z : Mod2Chain S m} (hz : z ∈ relCycles S A m) :
    boundary S n (chainCast S h z) ∈ subcomplexChains S A n := by
  subst h; rw [chainCast_refl]; exact hz

/-- Relative `n`-cocycles of `(S, A)`: cochains vanishing on `A` with `δ α = 0`. -/
def relCocycles (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (Mod2Cochain S n) :=
  relCochains S A n ⊓ cocycles S n

/-- Relative `n`-coboundaries of `(S, A)` inside `relCocycles S A n`. -/
def relCoboundaries (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (relCocycles S A n) :=
  match n with
  | 0 => ⊥
  | n + 1 =>
    LinearMap.range (((coboundary S n).comp (relCochains S A n).subtype).codRestrict
      (relCocycles S A (n + 1)) fun β =>
      ⟨coboundary_mem_relCochains S A β.2, coboundary_coboundary S n β.1⟩)

/-- Relative mod-2 simplicial cohomology `H^n(S, A; 𝔽₂)`. -/
abbrev RelCohomology (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) : Type u :=
  relCocycles S A n ⧸ relCoboundaries S A n

/-- Quotient projection `Z^n(S, A; 𝔽₂) →ₗ H^n(S, A; 𝔽₂)`. -/
def relCohomologyMk (S : SSet.{u}) (A : S.Subcomplex) (n : ℕ) :
    relCocycles S A n →ₗ[ZMod 2] RelCohomology S A n :=
  (relCoboundaries S A n).mkQ

end SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
