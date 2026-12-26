/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SphereHemisphereCover

/-!
# Sphere Suspension Induction and Local Euclidean / Half-Space Mod-2 Homology

Building on `LocalEuclideanHomotopy` and `SphereHemisphereCover`, this module packages
concrete Mayer–Vietoris and pair long exact sequence exactness hypotheses on Mathlib's
`AlgebraicTopology.singularHomologyFunctor` (with `ZMod 2` coefficients) and proves:

1. **Sphere homology induction:** given Mayer–Vietoris exactness on the open hemisphere covers
   `S^{m+1} = U_+ ∪ U_-`, every sphere `S^d` (`d ≥ 1`) satisfies `H_0(S^d; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`,
   `H_d(S^d; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`, and `H_k(S^d; 𝔽₂) = 0` for `k ∉ {0, d}`.
2. **Local Euclidean homology:** given a pair long exact sequence for `(ℝ^d, ℝ^d \ {0})`
   (`d ≥ 1`), `H_k(ℝ^d, ℝ^d \ {0}; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` for `k = d` and `0` for `k ≠ d`.
3. **Boundary local homology:** given a pair long exact sequence for `(ℝ^d_+, ℝ^d_+ \ {0})`
   (`d ≥ 1`), `H_k(ℝ^d_+, ℝ^d_+ \ {0}; 𝔽₂) = 0` for all `k : ℕ`.
4. **Unconditional sanity checks:** direct computations of `H_k(ℝ^d; 𝔽₂)`,
   `H_k(ℝ^d_+ \ {0}; 𝔽₂)`, and `H_k(S^0; 𝔽₂)` requiring no extra hypotheses.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Set Metric Topology

namespace SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Elementary `𝔽₂`-Exactness Lemmas -/

private lemma f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma f2_prod_basis_exhaust {v w : F2 × F2} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : w ≠ v)
    (x : F2 × F2) : x = 0 ∨ x = v ∨ x = w ∨ x = v + w := by
  rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩; rcases x with ⟨x1, x2⟩
  rcases f2_eq_zero_or_one v1 with rfl | rfl <;> rcases f2_eq_zero_or_one v2 with rfl | rfl <;>
    rcases f2_eq_zero_or_one w1 with rfl | rfl <;> rcases f2_eq_zero_or_one w2 with rfl | rfl <;>
    rcases f2_eq_zero_or_one x1 with rfl | rfl <;> rcases f2_eq_zero_or_one x2 with rfl | rfl <;>
    first
      | exact absurd rfl hv | exact absurd rfl hw | exact absurd rfl hvw
      | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private lemma toSpanSingleton_injective_of_ne_zero {M : Type} [AddCommGroup M] [Module F2 M]
    {m₀ : M} (hm₀ : m₀ ≠ 0) : Function.Injective (LinearMap.toSpanSingleton F2 M m₀) := by
  intro a b hab
  have hsub : (a - b) • m₀ = 0 := by
    simp only [LinearMap.toSpanSingleton_apply] at hab
    rw [sub_smul, hab, sub_self]
  rcases f2_eq_zero_or_one (a - b) with h | h
  · exact sub_eq_zero.mp h
  · rw [h, one_smul] at hsub; exact absurd hsub hm₀

private lemma linearEquiv_of_surj_ker_f2 {A B : ModuleCat.{0} F2}
    (eA : A ≃ₗ[F2] F2 × F2) (eB : B ≃ₗ[F2] F2) (f : A ⟶ B) (hsurj : Function.Surjective f) :
    Nonempty (LinearMap.ker f.hom ≃ₗ[F2] F2) := by
  let g : F2 × F2 →ₗ[F2] F2 := eB.toLinearMap.comp (f.hom.comp eA.symm.toLinearMap)
  have hg_surj : Function.Surjective g := eB.surjective.comp (hsurj.comp eA.symm.surjective)
  have hex : ∃ v : F2 × F2, v ≠ 0 ∧ g v = 0 := by
    by_cases h10 : g (1, 0) = 0
    · exact ⟨(1, 0), by decide, h10⟩
    · by_cases h01 : g (0, 1) = 0
      · exact ⟨(0, 1), by decide, h01⟩
      · refine ⟨(1, 1), by decide, ?_⟩
        have ha : g (1, 0) = 1 := (f2_eq_zero_or_one _).resolve_left h10
        have hb : g (0, 1) = 1 := (f2_eq_zero_or_one _).resolve_left h01
        have hsum : ((1 : F2), (1 : F2)) = (1, 0) + (0, 1) := by decide
        rw [hsum, map_add, ha, hb]; decide
  rcases hex with ⟨v, hv, hgv⟩
  rcases hg_surj 1 with ⟨w, hgw⟩
  have hw : w ≠ 0 := fun h0 => by rw [h0, map_zero] at hgw; exact zero_ne_one hgw
  have hvw : w ≠ v := fun h => by rw [h, hgv] at hgw; exact zero_ne_one hgw
  let k0 : LinearMap.ker f.hom :=
    ⟨eA.symm v, by
      change f.hom (eA.symm v) = 0
      exact eB.injective (by simpa [g] using hgv)⟩
  have hk0 : k0 ≠ 0 := fun h =>
    hv (eA.symm.injective (by simpa [k0] using congrArg Subtype.val h))
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton F2 (LinearMap.ker f.hom) k0)
    ⟨toSpanSingleton_injective_of_ne_zero hk0, fun ⟨x, hx⟩ => ?_⟩).symm⟩
  have hgx : g (eA x) = 0 := by simp [g, LinearMap.mem_ker.mp hx]
  rcases f2_prod_basis_exhaust hv hw hvw (eA x) with h | h | h | h
  · refine ⟨0, Subtype.ext ?_⟩; simpa using congrArg eA.symm h.symm
  · refine ⟨1, Subtype.ext ?_⟩; simpa [k0] using congrArg eA.symm h.symm
  · rw [h, hgw] at hgx; exact absurd hgx one_ne_zero
  · rw [h, map_add, hgv, hgw, zero_add] at hgx; exact absurd hgx one_ne_zero

private lemma linearEquiv_of_exact_f2_prod {A B C : ModuleCat.{0} F2}
    (eB : B ≃ₗ[F2] F2 × F2) (f : A ⟶ B) (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hex : (ShortComplex.mk f g hfg).Exact) (hsurj : Function.Surjective g)
    (hf_ne : ∃ a : A, f a ≠ 0) (hC_nt : ∃ c : C, c ≠ 0) :
    Nonempty (C ≃ₗ[F2] F2) ∧ Nonempty (LinearMap.range f.hom ≃ₗ[F2] F2) := by
  rcases hf_ne with ⟨a₀, ha₀⟩
  let v : F2 × F2 := eB (f a₀)
  have hv : v ≠ 0 := fun h => ha₀ (eB.injective (by simpa [v] using h))
  rcases hC_nt with ⟨c₀, hc₀⟩
  rcases hsurj c₀ with ⟨b₀, hb₀⟩
  let w : F2 × F2 := eB b₀
  have hgv : g (eB.symm v) = 0 := by simpa [v] using ConcreteCategory.congr_hom hfg a₀
  have hgw : g (eB.symm w) = c₀ := by simpa [w] using hb₀
  have hw : w ≠ 0 := fun h => hc₀ (by rw [← hgw, h, map_zero, map_zero])
  have hvw : w ≠ v := fun h => hc₀ (by rw [← hgw, h, hgv])
  have hker : ∀ y : F2 × F2, g (eB.symm y) = 0 ↔ y = 0 ∨ y = v := fun y => by
    constructor
    · intro hy
      rcases f2_prod_basis_exhaust hv hw hvw y with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · rw [h, hgw] at hy; exact absurd hy hc₀
      · rw [h, map_add, map_add, hgv, hgw, zero_add] at hy; exact absurd hy hc₀
    · rintro (rfl | rfl)
      · simp
      · exact hgv
  have hfa0 : (⟨f a₀, a₀, rfl⟩ : LinearMap.range f.hom) ≠ 0 := fun h =>
    ha₀ (congrArg Subtype.val h)
  refine ⟨⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton F2 C c₀)
      ⟨toSpanSingleton_injective_of_ne_zero hc₀, fun c => ?_⟩).symm⟩,
    ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton F2 (LinearMap.range f.hom)
      ⟨f a₀, a₀, rfl⟩) ⟨toSpanSingleton_injective_of_ne_zero hfa0, fun ⟨b, hb⟩ => ?_⟩).symm⟩⟩
  · rcases hsurj c with ⟨b, rfl⟩
    rcases f2_prod_basis_exhaust hv hw hvw (eB b) with h | h | h | h
    · refine ⟨0, ?_⟩; have hb : b = 0 := eB.injective (by simpa using h); simp [hb]
    · refine ⟨0, ?_⟩; have hb : b = eB.symm v := eB.injective (by simpa using h); simp [hb, hgv]
    · refine ⟨1, ?_⟩; have hb : b = eB.symm w := eB.injective (by simpa using h); simp [hb, hgw]
    · refine ⟨1, ?_⟩
      have hb : b = eB.symm v + eB.symm w := eB.injective (by simpa [map_add] using h)
      simp [hb, hgv, hgw]
  · have hgb : g b = 0 := by
      rw [hex.moduleCat_range_eq_ker] at hb; exact LinearMap.mem_ker.mp hb
    have hgb' : g (eB.symm (eB b)) = 0 := by simpa using hgb
    rcases (hker (eB b)).mp hgb' with h | h
    · refine ⟨0, Subtype.ext ?_⟩; exact (eB.injective (by simpa using h)).symm
    · refine ⟨1, Subtype.ext ?_⟩
      have : b = f a₀ := eB.injective (by simpa [v] using h)
      simp [this]

private def linearEquiv_of_zero_flanked {A B C D : ModuleCat.{0} F2}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (hexB : (ShortComplex.mk f g hfg).Exact) (hexC : (ShortComplex.mk g h hgh).Exact)
    (hA : Subsingleton A) (hD : Subsingleton D) :
    B ≃ₗ[F2] C :=
  LinearEquiv.ofBijective g.hom ⟨
    (LinearMap.ker_eq_bot.mp (by
      rw [← hexB.moduleCat_range_eq_ker]
      ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
      exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero],
             fun hx => ⟨0, by rw [hx, map_zero]⟩⟩)),
    fun c => by
      have hc : c ∈ LinearMap.ker h.hom := Subsingleton.elim _ _
      rw [← hexC.moduleCat_range_eq_ker] at hc
      exact hc⟩

/-! ### 2. Mayer–Vietoris Data and Sphere Suspension Induction -/

/-- Mayer–Vietoris diagonal map `H_k(U ∩ V) → H_k(U) × H_k(V)`. -/
def mvIncl {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    (HMod2 k).obj (TopCat.of ↥(U ∩ V)) ⟶
      ModuleCat.of F2 ((HMod2 k).obj (TopCat.of ↥U) × (HMod2 k).obj (TopCat.of ↥V)) :=
  ModuleCat.ofHom
    (LinearMap.prod ((HMod2 k).map (interInclLeft U V)).hom
      (-((HMod2 k).map (interInclRight U V)).hom))

/-- Mayer–Vietoris sum map `H_k(U) × H_k(V) → H_k(X)`. -/
def mvSum {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    ModuleCat.of F2 ((HMod2 k).obj (TopCat.of ↥U) × (HMod2 k).obj (TopCat.of ↥V)) ⟶
      (HMod2 k).obj (TopCat.of X) :=
  ModuleCat.ofHom
    (LinearMap.coprod ((HMod2 k).map (subspaceIncl U)).hom ((HMod2 k).map (subspaceIncl V)).hom)

lemma mvIncl_comp_mvSum {X : Type} [TopologicalSpace X] (U V : Set X) (k : ℕ) :
    mvIncl U V k ≫ mvSum U V k = 0 := by
  ext c
  have hcomm : interInclLeft U V ≫ subspaceIncl U = interInclRight U V ≫ subspaceIncl V := by
    ext x; rfl
  have hmap := congrArg (fun φ => ((HMod2 k).map φ) c) hcomm
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hmap
  change ((HMod2 k).map (subspaceIncl U)) (((HMod2 k).map (interInclLeft U V)) c) +
      ((HMod2 k).map (subspaceIncl V)) (-((HMod2 k).map (interInclRight U V)) c) = 0
  rw [map_neg, hmap, add_neg_cancel]

/-- Concrete Mayer–Vietoris long exact sequence data for an open cover `X = U ∪ V` on Mathlib's
`singularHomologyFunctor`. -/
structure MayerVietorisData {X : Type} [TopologicalSpace X] (U V : Set X) where
  isOpen_U : IsOpen U
  isOpen_V : IsOpen V
  union_eq_univ : U ∪ V = Set.univ
  connecting : ∀ k : ℕ,
    (HMod2 (k + 1)).obj (TopCat.of X) ⟶ (HMod2 k).obj (TopCat.of ↥(U ∩ V))
  mvSum_comp_connecting : ∀ k : ℕ, mvSum U V (k + 1) ≫ connecting k = 0
  connecting_comp_mvIncl : ∀ k : ℕ, connecting k ≫ mvIncl U V k = 0
  surj_mvSum_zero : Function.Surjective (mvSum U V 0)
  exact_at_prod : ∀ k : ℕ,
    (ShortComplex.mk (mvIncl U V k) (mvSum U V k) (mvIncl_comp_mvSum U V k)).Exact
  exact_at_X : ∀ k : ℕ,
    (ShortComplex.mk (mvSum U V (k + 1)) (connecting k) (mvSum_comp_connecting k)).Exact
  exact_at_inter : ∀ k : ℕ,
    (ShortComplex.mk (connecting k) (mvIncl U V k) (connecting_comp_mvIncl k)).Exact

/-- Single suspension step: given Mayer–Vietoris exactness for the hemisphere cover of `S^{n+1}`,
compute `H_k(S^{n+1}; 𝔽₂)` from `H_*(S^n; 𝔽₂)`. -/
theorem HMod2_sphere_succ_of_mv (n : ℕ)
    (mv : MayerVietorisData (upperHemi n) (lowerHemi n))
    (ih0 : (n = 0 → Nonempty ((HMod2 0).obj (TopCat.of (Sphere n)) ≃ₗ[F2] F2 × F2)) ∧
           (n ≠ 0 → Nonempty ((HMod2 0).obj (TopCat.of (Sphere n)) ≃ₗ[F2] F2)))
    (ihPos : ∀ k : ℕ, k ≠ 0 →
      (k = n → Nonempty ((HMod2 k).obj (TopCat.of (Sphere n)) ≃ₗ[F2] F2)) ∧
      (k ≠ n → Subsingleton ((HMod2 k).obj (TopCat.of (Sphere n))))) :
    Nonempty ((HMod2 0).obj (TopCat.of (Sphere (n + 1))) ≃ₗ[F2] F2) ∧
    (∀ k : ℕ, k ≠ 0 →
      (k = n + 1 → Nonempty ((HMod2 k).obj (TopCat.of (Sphere (n + 1))) ≃ₗ[F2] F2)) ∧
      (k ≠ n + 1 → Subsingleton ((HMod2 k).obj (TopCat.of (Sphere (n + 1)))))) := by
  have hU := upperHemi_isContractible n
  have hV := lowerHemi_isContractible n
  have hProd0 : ModuleCat.of F2 ((HMod2 0).obj (TopCat.of ↥(upperHemi n)) ×
      (HMod2 0).obj (TopCat.of ↥(lowerHemi n))) ≃ₗ[F2] F2 × F2 :=
    LinearEquiv.prodCongr (HMod2ZeroEquivOfContractible hU) (HMod2ZeroEquivOfContractible hV)
  have hProdZero : ∀ m : ℕ, m ≠ 0 →
      Subsingleton (ModuleCat.of F2 ((HMod2 m).obj (TopCat.of ↥(upperHemi n)) ×
        (HMod2 m).obj (TopCat.of ↥(lowerHemi n)))) := fun m hm => by
    have := HMod2SubsingletonOfContractible hU hm
    have := HMod2SubsingletonOfContractible hV hm
    infer_instance
  have hmv0_ne : ∃ a : (HMod2 0).obj (TopCat.of ↥(upperHemi n ∩ lowerHemi n)),
      mvIncl (upperHemi n) (lowerHemi n) 0 a ≠ 0 := by
    have hsurj := surjective_HMod2_zero_of_nonempty_contractible (hemiInterBasepoint n) hU
      (interInclLeft (upperHemi n) (lowerHemi n))
    rcases hsurj ((HMod2ZeroEquivOfContractible hU).symm 1) with ⟨a, ha⟩
    refine ⟨a, fun h0 => ?_⟩
    have hfst : ((HMod2 0).map (interInclLeft (upperHemi n) (lowerHemi n))) a = 0 :=
      congrArg Prod.fst h0
    rw [hfst] at ha
    have : (0 : F2) = 1 := by simpa using congrArg (HMod2ZeroEquivOfContractible hU) ha
    exact zero_ne_one this
  have hS_nt : ∃ c : (HMod2 0).obj (TopCat.of (Sphere (n + 1))), c ≠ 0 :=
    nontrivial_HMod2_zero_of_nonempty (northPole n)
  have hPair0 := linearEquiv_of_exact_f2_prod hProd0
    (mvIncl (upperHemi n) (lowerHemi n) 0) (mvSum (upperHemi n) (lowerHemi n) 0)
    (mvIncl_comp_mvSum _ _ 0) (mv.exact_at_prod 0) mv.surj_mvSum_zero hmv0_ne hS_nt
  refine ⟨hPair0.1, fun k hk => ?_⟩
  cases k with
  | zero => exact absurd rfl hk
  | succ m =>
    cases m with
    | zero =>
      have hInj : Function.Injective (mv.connecting 0) := by
        rw [← LinearMap.ker_eq_bot, ← (mv.exact_at_X 0).moduleCat_range_eq_ker]
        have := hProdZero 1 (Nat.succ_ne_zero 0)
        ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
        exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero],
               fun hx => ⟨0, by rw [hx, map_zero]⟩⟩
      have hH1_ker : (HMod2 1).obj (TopCat.of (Sphere (n + 1))) ≃ₗ[F2]
          LinearMap.ker (mvIncl (upperHemi n) (lowerHemi n) 0).hom :=
        (LinearEquiv.ofInjective (mv.connecting 0).hom hInj).trans
          (LinearEquiv.ofEq _ _ (mv.exact_at_inter 0).moduleCat_range_eq_ker)
      constructor
      · intro hn1
        rcases ih0.1 (Nat.succ.inj hn1.symm) with ⟨eS0⟩
        have eInter : (HMod2 0).obj (TopCat.of ↥(upperHemi n ∩ lowerHemi n)) ≃ₗ[F2] F2 × F2 :=
          (isoToLinearEquiv (HMod2HemiInterIsoSphere n 0)).trans eS0
        rcases hPair0.2 with ⟨eRange⟩
        let q : (HMod2 0).obj (TopCat.of ↥(upperHemi n ∩ lowerHemi n)) ⟶
            ModuleCat.of F2 (LinearMap.range (mvIncl (upperHemi n) (lowerHemi n) 0).hom) :=
          ModuleCat.ofHom (LinearMap.rangeRestrict (mvIncl (upperHemi n) (lowerHemi n) 0).hom)
        rcases linearEquiv_of_surj_ker_f2 eInter eRange q
          (LinearMap.surjective_rangeRestrict _) with ⟨eKer⟩
        have hker_eq : LinearMap.ker (mvIncl (upperHemi n) (lowerHemi n) 0).hom =
            LinearMap.ker q.hom := by
          ext x
          change (mvIncl (upperHemi n) (lowerHemi n) 0).hom x = 0 ↔
            (⟨(mvIncl (upperHemi n) (lowerHemi n) 0).hom x, ⟨x, rfl⟩⟩ :
              LinearMap.range (mvIncl (upperHemi n) (lowerHemi n) 0).hom) = 0
          exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
        exact ⟨hH1_ker.trans ((LinearEquiv.ofEq _ _ hker_eq).trans eKer)⟩
      · intro hne
        rcases ih0.2 (fun h => hne (by simp [h])) with ⟨eSn⟩
        have eInter : (HMod2 0).obj (TopCat.of ↥(upperHemi n ∩ lowerHemi n)) ≃ₗ[F2] F2 :=
          (isoToLinearEquiv (HMod2HemiInterIsoSphere n 0)).trans eSn
        rcases hmv0_ne with ⟨a₀, ha₀⟩
        have ha1 : eInter a₀ = 1 :=
          (f2_eq_zero_or_one _).resolve_left fun h0 => by
            have ha0 : a₀ = 0 := eInter.injective (by simpa using h0)
            rw [ha0, map_zero] at ha₀; exact ha₀ rfl
        have hmv_inj : Function.Injective (mvIncl (upperHemi n) (lowerHemi n) 0) := by
          intro x y hxy
          have hsub : mvIncl (upperHemi n) (lowerHemi n) 0 (x - y) = 0 := by
            rw [map_sub, hxy, sub_self]
          rcases f2_eq_zero_or_one (eInter (x - y)) with h | h
          · exact sub_eq_zero.mp (eInter.injective (by simpa using h))
          · have hxeq : x - y = a₀ := eInter.injective (by rw [h, ha1])
            rw [hxeq] at hsub; exact absurd hsub ha₀
        refine ⟨fun x y => hInj (hmv_inj ?_)⟩
        rw [show mvIncl (upperHemi n) (lowerHemi n) 0 (mv.connecting 0 x) = 0 from
              ConcreteCategory.congr_hom (mv.connecting_comp_mvIncl 0) x,
            show mvIncl (upperHemi n) (lowerHemi n) 0 (mv.connecting 0 y) = 0 from
              ConcreteCategory.congr_hom (mv.connecting_comp_mvIncl 0) y]
    | succ r =>
      have eConn : (HMod2 (r + 2)).obj (TopCat.of (Sphere (n + 1))) ≃ₗ[F2]
          (HMod2 (r + 1)).obj (TopCat.of (Sphere n)) :=
        (linearEquiv_of_zero_flanked
          (mvSum (upperHemi n) (lowerHemi n) (r + 2)) (mv.connecting (r + 1))
          (mvIncl (upperHemi n) (lowerHemi n) (r + 1))
          (mv.mvSum_comp_connecting (r + 1)) (mv.connecting_comp_mvIncl (r + 1))
          (mv.exact_at_X (r + 1)) (mv.exact_at_inter (r + 1))
          (hProdZero (r + 2) (Nat.succ_ne_zero _))
          (hProdZero (r + 1) (Nat.succ_ne_zero _))).trans
          (isoToLinearEquiv (HMod2HemiInterIsoSphere n (r + 1)))
      have hstep := ihPos (r + 1) (Nat.succ_ne_zero r)
      constructor
      · intro hkn; rcases hstep.1 (Nat.succ.inj hkn) with ⟨e⟩; exact ⟨eConn.trans e⟩
      · intro hne
        exact eConn.toEquiv.subsingleton_congr.mpr (hstep.2 fun h => hne (congrArg Nat.succ h))

/-- Full sphere homology induction: given Mayer–Vietoris data on all open hemisphere covers
`S^{m+1} = U_+ ∪ U_-`, every sphere `S^d` (`d ≥ 1`) has `H_0 ≃ 𝔽₂`, `H_d ≃ 𝔽₂`, and `H_k = 0`
for `k ∉ {0, d}`. -/
theorem HMod2_sphere_of_mv
    (mvAll : ∀ m : ℕ, MayerVietorisData (upperHemi m) (lowerHemi m)) :
    ∀ d : ℕ, d ≥ 1 →
      Nonempty ((HMod2 0).obj (TopCat.of (Sphere d)) ≃ₗ[F2] F2) ∧
      (∀ k : ℕ, k ≠ 0 →
        (k = d → Nonempty ((HMod2 k).obj (TopCat.of (Sphere d)) ≃ₗ[F2] F2)) ∧
        (k ≠ d → Subsingleton ((HMod2 k).obj (TopCat.of (Sphere d))))) := by
  intro d hd
  cases d with
  | zero => exact absurd hd (by omega)
  | succ n =>
    induction n with
    | zero =>
      exact HMod2_sphere_succ_of_mv 0 (mvAll 0)
        ⟨fun _ => ⟨HMod2ZeroSphereZeroEquiv⟩, fun h => absurd rfl h⟩
        (fun k hk => ⟨fun h0 => absurd h0 hk, fun _ => HMod2SubsingletonSphereZero hk⟩)
    | succ m ih =>
      have hm := ih (Nat.succ_le_succ (Nat.zero_le m))
      exact HMod2_sphere_succ_of_mv (m + 1) (mvAll (m + 1))
        ⟨fun h => absurd h (Nat.succ_ne_zero m), fun _ => hm.1⟩ hm.2

/-! ### 3. Pair Long Exact Sequence and Local Euclidean / Half-Space Homology -/

/-- Concrete long exact sequence data for a topological pair `(X, A)` on Mathlib's
`singularHomologyFunctor`. -/
structure PairLESData (X : Type) [TopologicalSpace X] (A : Set X) where
  relHomology : ℕ → ModuleCat.{0} F2
  relMap : ∀ k : ℕ, (HMod2 k).obj (TopCat.of X) ⟶ relHomology k
  connecting : ∀ k : ℕ, relHomology (k + 1) ⟶ (HMod2 k).obj (TopCat.of ↥A)
  incl_comp_relMap : ∀ k : ℕ, (HMod2 k).map (subspaceIncl A) ≫ relMap k = 0
  relMap_comp_connecting : ∀ k : ℕ, relMap (k + 1) ≫ connecting k = 0
  connecting_comp_incl : ∀ k : ℕ, connecting k ≫ (HMod2 k).map (subspaceIncl A) = 0
  surj_relMap_zero : Function.Surjective (relMap 0)
  exact_at_X : ∀ k : ℕ,
    (ShortComplex.mk ((HMod2 k).map (subspaceIncl A)) (relMap k) (incl_comp_relMap k)).Exact
  exact_at_rel : ∀ k : ℕ,
    (ShortComplex.mk (relMap (k + 1)) (connecting k) (relMap_comp_connecting k)).Exact
  exact_at_A : ∀ k : ℕ,
    (ShortComplex.mk (connecting k) ((HMod2 k).map (subspaceIncl A)) (connecting_comp_incl k)).Exact

/-- Local Euclidean homology: for `d ≥ 1`, `H_k(ℝ^d, ℝ^d \ {0}; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` for `k = d`
and `0` for `k ≠ d`. -/
theorem local_euclidean_homology (d : ℕ) (hd : 1 ≤ d)
    (mvAll : ∀ m : ℕ, MayerVietorisData (upperHemi m) (lowerHemi m))
    (pair : PairLESData (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d)) :
    ∀ k : ℕ,
      (k = d → Nonempty (pair.relHomology k ≃ₗ[F2] F2)) ∧
      (k ≠ d → Subsingleton (pair.relHomology k)) := by
  cases d with
  | zero => exact absurd hd (by omega)
  | succ n =>
    have hE := euclidean_isContractible (n + 1)
    have hp0 : ↥(puncturedEuclid (n + 1)) :=
      ⟨EuclideanSpace.single 0 1, fun h => by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
        simp at h0⟩
    have hIncl0Surj : Function.Surjective ((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))) :=
      surjective_HMod2_zero_of_nonempty_contractible hp0 hE _
    intro k
    cases k with
    | zero =>
      refine ⟨fun h => absurd h (Nat.succ_ne_zero n).symm, fun _ => ⟨fun x y => ?_⟩⟩
      rcases pair.surj_relMap_zero (x - y) with ⟨u, hu⟩
      rcases hIncl0Surj u with ⟨a, rfl⟩
      have h0 : pair.relMap 0 (((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))) a) = 0 :=
        ConcreteCategory.congr_hom (pair.incl_comp_relMap 0) a
      rw [h0] at hu
      exact sub_eq_zero.mp hu.symm
    | succ m =>
      have hX_zero : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))) :=
        HMod2SubsingletonOfContractible hE (Nat.succ_ne_zero m)
      cases m with
      | zero =>
        have hConnInj : Function.Injective (pair.connecting 0) := by
          rw [← LinearMap.ker_eq_bot, ← (pair.exact_at_rel 0).moduleCat_range_eq_ker]
          ext x; simp only [LinearMap.mem_range, Submodule.mem_bot]
          exact ⟨fun ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero],
                 fun hx => ⟨0, by rw [hx, map_zero]⟩⟩
        have eRelKer : pair.relHomology 1 ≃ₗ[F2]
            LinearMap.ker ((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))).hom :=
          (LinearEquiv.ofInjective (pair.connecting 0).hom hConnInj).trans
            (LinearEquiv.ofEq _ _ (pair.exact_at_A 0).moduleCat_range_eq_ker)
        constructor
        · intro hn1
          have hn0 : n = 0 := Nat.succ.inj hn1.symm
          subst hn0
          have eA0 : (HMod2 0).obj (TopCat.of ↥(puncturedEuclid 1)) ≃ₗ[F2] F2 × F2 :=
            (isoToLinearEquiv (HMod2PuncturedEuclidIsoSphere 1 0)).trans HMod2ZeroSphereZeroEquiv
          rcases linearEquiv_of_surj_ker_f2 eA0 (HMod2ZeroEquivOfContractible hE)
            ((HMod2 0).map (subspaceIncl (puncturedEuclid 1))) hIncl0Surj with ⟨eKer⟩
          exact ⟨eRelKer.trans eKer⟩
        · intro hne
          have hnPos : n ≥ 1 := by omega
          rcases (HMod2_sphere_of_mv mvAll n hnPos).1 with ⟨eSn0⟩
          have eA0 : (HMod2 0).obj (TopCat.of ↥(puncturedEuclid (n + 1))) ≃ₗ[F2] F2 :=
            (isoToLinearEquiv (HMod2PuncturedEuclidIsoSphere (n + 1) 0)).trans eSn0
          have eX0 := HMod2ZeroEquivOfContractible hE
          have hInclInj : Function.Injective ((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))) := by
            let g : F2 →ₗ[F2] F2 :=
              eX0.toLinearMap.comp
                (((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))).hom.comp eA0.symm.toLinearMap)
            have hgSurj : Function.Surjective g :=
              eX0.surjective.comp (hIncl0Surj.comp eA0.symm.surjective)
            have hg1 : g 1 = 1 := by
              rcases hgSurj 1 with ⟨a, ha⟩
              rcases f2_eq_zero_or_one a with rfl | rfl
              · rw [map_zero] at ha; exact absurd ha zero_ne_one
              · exact ha
            intro x y hxy
            have hsub : g (eA0 (x - y)) = 0 := by simp [g, hxy]
            rcases f2_eq_zero_or_one (eA0 (x - y)) with h | h
            · exact sub_eq_zero.mp (eA0.injective (by simpa using h))
            · rw [h, hg1] at hsub; exact absurd hsub one_ne_zero
          refine ⟨fun x y => hConnInj (hInclInj ?_)⟩
          rw [show ((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))) (pair.connecting 0 x) = 0 from
                ConcreteCategory.congr_hom (pair.connecting_comp_incl 0) x,
              show ((HMod2 0).map (subspaceIncl (puncturedEuclid (n + 1)))) (pair.connecting 0 y) = 0 from
                ConcreteCategory.congr_hom (pair.connecting_comp_incl 0) y]
      | succ r =>
        have eRel : pair.relHomology (r + 2) ≃ₗ[F2] (HMod2 (r + 1)).obj (TopCat.of (Sphere n)) :=
          (linearEquiv_of_zero_flanked
            (pair.relMap (r + 2)) (pair.connecting (r + 1))
            ((HMod2 (r + 1)).map (subspaceIncl (puncturedEuclid (n + 1))))
            (pair.relMap_comp_connecting (r + 1)) (pair.connecting_comp_incl (r + 1))
            (pair.exact_at_rel (r + 1)) (pair.exact_at_A (r + 1))
            hX_zero (HMod2SubsingletonOfContractible hE (Nat.succ_ne_zero r))).trans
            (isoToLinearEquiv (HMod2PuncturedEuclidIsoSphere (n + 1) (r + 1)))
        cases n with
        | zero =>
          refine ⟨fun h => by omega, fun _ => ?_⟩
          exact eRel.toEquiv.subsingleton_congr.mpr
            (HMod2SubsingletonSphereZero (Nat.succ_ne_zero r))
        | succ m =>
          have hSn := (HMod2_sphere_of_mv mvAll (m + 1) (Nat.succ_le_succ (Nat.zero_le m))).2
            (r + 1) (Nat.succ_ne_zero r)
          constructor
          · intro hkn; rcases hSn.1 (Nat.succ.inj hkn) with ⟨e⟩; exact ⟨eRel.trans e⟩
          · intro hne
            exact eRel.toEquiv.subsingleton_congr.mpr (hSn.2 fun h => hne (congrArg Nat.succ h))

/-- Boundary local homology vanishes in every degree: `H_k(ℝ^d_+, ℝ^d_+ \ {0}; 𝔽₂) = 0` for all
`k : ℕ` and `d ≥ 1`. -/
theorem boundary_local_homology_zero (d : ℕ) [NeZero d]
    (pair : PairLESData ↥(halfSpaceSet d) {x : ↥(halfSpaceSet d) | x.1 ≠ 0}) (k : ℕ) :
    Subsingleton (pair.relHomology k) := by
  have hH : IsContractible ↥(halfSpaceSet d) := halfSpace_isContractible d
  have hHomeo : ↥({x : ↥(halfSpaceSet d) | x.1 ≠ 0}) ≃ₜ ↥(puncturedHalfSpaceSet d) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hP : IsContractible ↥({x : ↥(halfSpaceSet d) | x.1 ≠ 0}) :=
    IsContractible.of_homeomorph hHomeo (puncturedHalfSpace_isContractible d)
  have hIsoIncl : ∀ m : ℕ, IsIso ((HMod2 m).map (subspaceIncl {x : ↥(halfSpaceSet d) | x.1 ≠ 0})) :=
    fun m => isIso_HMod2_map_of_contractible hP hH _ m
  cases k with
  | zero =>
    have := hIsoIncl 0
    have hSurj : Function.Surjective ((HMod2 0).map (subspaceIncl {x : ↥(halfSpaceSet d) | x.1 ≠ 0})) :=
      (isoToLinearEquiv (asIso ((HMod2 0).map (subspaceIncl {x : ↥(halfSpaceSet d) | x.1 ≠ 0})))).surjective
    refine ⟨fun x y => ?_⟩
    rcases pair.surj_relMap_zero (x - y) with ⟨u, hu⟩
    rcases hSurj u with ⟨a, rfl⟩
    have h0 : pair.relMap 0 (((HMod2 0).map (subspaceIncl _)) a) = 0 :=
      ConcreteCategory.congr_hom (pair.incl_comp_relMap 0) a
    rw [h0] at hu
    exact sub_eq_zero.mp hu.symm
  | succ m =>
    have := hIsoIncl m
    have hInj : Function.Injective ((HMod2 m).map (subspaceIncl {x : ↥(halfSpaceSet d) | x.1 ≠ 0})) :=
      (isoToLinearEquiv (asIso ((HMod2 m).map (subspaceIncl {x : ↥(halfSpaceSet d) | x.1 ≠ 0})))).injective
    have hXzero : Subsingleton ((HMod2 (m + 1)).obj (TopCat.of ↥(halfSpaceSet d))) :=
      HMod2SubsingletonOfContractible hH (Nat.succ_ne_zero m)
    have hConnZero : ∀ x : pair.relHomology (m + 1), pair.connecting m x = 0 := fun x =>
      hInj (by rw [map_zero]; exact ConcreteCategory.congr_hom (pair.connecting_comp_incl m) x)
    refine ⟨fun x y => ?_⟩
    have hxy : x - y ∈ LinearMap.ker (pair.connecting m).hom := by
      change pair.connecting m (x - y) = 0; exact hConnZero (x - y)
    rw [← (pair.exact_at_rel m).moduleCat_range_eq_ker] at hxy
    rcases hxy with ⟨u, hu⟩
    rw [Subsingleton.elim u 0, map_zero] at hu
    exact sub_eq_zero.mp hu.symm

/-! ### 4. Unconditional Sanity Checks -/

/-- Unconditional `H_0(ℝ^d; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂`. -/
def sanity_HMod2_zero_euclidean (d : ℕ) :
    (HMod2 0).obj (TopCat.of (EuclideanSpace ℝ (Fin d))) ≃ₗ[F2] F2 :=
  HMod2ZeroEquivOfContractible (euclidean_isContractible d)

/-- Unconditional `H_k(ℝ^d; 𝔽₂) = 0` for `k ≠ 0`. -/
lemma sanity_HMod2_pos_euclidean (d : ℕ) {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of (EuclideanSpace ℝ (Fin d)))) :=
  HMod2SubsingletonOfContractible (euclidean_isContractible d) hk

/-- Unconditional `H_0(ℝ^d_+ \ {0}; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂` for `d ≥ 1`. -/
def sanity_HMod2_zero_puncturedHalfSpace (d : ℕ) [NeZero d] :
    (HMod2 0).obj (TopCat.of ↥(puncturedHalfSpaceSet d)) ≃ₗ[F2] F2 :=
  HMod2ZeroEquivOfContractible (puncturedHalfSpace_isContractible d)

/-- Unconditional `H_k(ℝ^d_+ \ {0}; 𝔽₂) = 0` for `k ≠ 0` and `d ≥ 1`. -/
lemma sanity_HMod2_pos_puncturedHalfSpace (d : ℕ) [NeZero d] {k : ℕ} (hk : k ≠ 0) :
    Subsingleton ((HMod2 k).obj (TopCat.of ↥(puncturedHalfSpaceSet d))) :=
  HMod2SubsingletonOfContractible (puncturedHalfSpace_isContractible d) hk

/-- Unconditional `H_0(S^0; 𝔽₂) ≃ₗ[𝔽₂] 𝔽₂ × 𝔽₂` and `H_k(S^0; 𝔽₂) = 0` for `k ≠ 0`. -/
lemma sanity_HMod2_sphereZero :
    Nonempty ((HMod2 0).obj (TopCat.of (Sphere 0)) ≃ₗ[F2] F2 × F2) ∧
      ∀ k : ℕ, k ≠ 0 → Subsingleton ((HMod2 k).obj (TopCat.of (Sphere 0))) :=
  ⟨⟨HMod2ZeroSphereZeroEquiv⟩, fun _ hk => HMod2SubsingletonSphereZero hk⟩

end SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
