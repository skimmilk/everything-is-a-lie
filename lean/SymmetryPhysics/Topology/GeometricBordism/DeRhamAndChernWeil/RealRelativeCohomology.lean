/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.RealCohomologyUCTBridge
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.KuhnFundamentalCycle

/-!
# Relative Real Cohomology and Punctured-Cube Smooth-vs-Singular Comparison

Provides the cohomological infrastructure for comparing differential-form integration with
Kronecker evaluation against the integral fundamental class:

1. **Top-degree forms are closed (`diffForm_succ_dim_eq_zero`, `extDeriv_top_eq_zero`):**
   every `(d + 1)`-form on a `d`-manifold vanishes identically.
2. **Relative real cohomology (`RealRelCohomology`, `realRelToAbs`, `realRelDelta`,
   `realRelCohomologyMap`, `realRelKronecker`):** exact pair long exact sequence, bijectivity
   transfer via `fiveLemmaR` and `fourLemmaR_bijective_of_inj_left`, and relative Kronecker pairing.
3. **Punctured chart-cube comparison (`chartClosedCube`, `realToSmoothSing_bijective_of_open_compl_cube`,
   `realToSmoothSingRel_bijective_of_open_compl_cube`):** on a compact smooth `d`-manifold `M`,
   deleting a compact chart cube `K' = e⁻¹(y₀ + r • [-1, 1]^d)` leaves an open set `U₀ = K'ᶜ` on
   which both `realToSmoothSing` and the relative smooth-vs-singular map on `(M, U₀)` are bijective.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open CategoryTheory Limits Opposite Simplicial
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

open PoincareDuality Mod2CapProduct IntegralCohomology LocalEuclideanHomology Generators

/-! ### 1. Top-Degree Differential Forms are Closed -/

/-- Every `(d + 1)`-form on a smooth `d`-manifold vanishes identically. -/
theorem diffForm_succ_dim_eq_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (α : DiffForm (𝓡 d) M (d + 1)) : α = 0 := by
  ext x v
  have : Module.Finite ℝ (TangentSpace (𝓡 d) x) :=
    Module.Finite.equiv (modelToTangent (𝓡 d) x).toLinearEquiv
  have hfin : Module.finrank ℝ (TangentSpace (𝓡 d) x) = d :=
    (modelToTangent (𝓡 d) x).symm.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hnot : ¬ LinearIndependent ℝ v := fun hli => by
    have := hli.fintype_card_le_finrank; simp [hfin] at this
  obtain ⟨c, hsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hv0 : v i₀ = ∑ j ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c j) • v j := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun i => c i • v i) (Finset.mem_univ i₀)
    rw [hsum] at hsplit
    have h1 : c i₀ • v i₀ = - ∑ j ∈ Finset.univ.erase i₀, c j • v j := eq_neg_of_add_eq_zero_left hsplit
    calc v i₀ = (c i₀)⁻¹ • (c i₀ • v i₀) := by rw [inv_smul_smul₀ hi₀]
      _ = (c i₀)⁻¹ • (- ∑ j ∈ Finset.univ.erase i₀, c j • v j) := by rw [h1]
      _ = ∑ j ∈ Finset.univ.erase i₀, (-(c i₀)⁻¹ * c j) • v j := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← neg_smul, neg_mul]
  have hupd : v = Function.update v i₀ (v i₀) := (Function.update_eq_self i₀ v).symm
  change (α x).toAlternatingMap v = 0
  rw [hupd, hv0, (α x).toAlternatingMap.map_update_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(α x).toAlternatingMap.map_update_smul,
    (α x).toAlternatingMap.map_eq_zero_of_eq _ (i := i₀) (j := j)
      (by simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]) (Finset.ne_of_mem_erase hj).symm, smul_zero]

/-- Every top-degree differential form on a smooth `d`-manifold is closed. -/
theorem extDeriv_top_eq_zero {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (η : DiffForm (𝓡 d) M d) : GeometricBordism.extDeriv η = 0 :=
  diffForm_succ_dim_eq_zero (GeometricBordism.extDeriv η)

/-! ### 2. Relative Real Cohomology and Pair Long Exact Sequence -/

/-- Relative real `n`-cochains vanishing on a subcomplex `A ≤ S`. -/
def RealRelCochain (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℝ (RealCochain S n) where
  carrier := {α | ∀ σ : A.toSSet _⦋n⦌, α (A.ι.app (op ⦋n⦌) σ) = 0}
  add_mem' := fun {α β} hα hβ σ => by change α _ + β _ = 0; rw [hα σ, hβ σ, add_zero]
  zero_mem' _ := rfl
  smul_mem' := fun c {α} hα σ => by change c * α _ = 0; rw [hα σ, mul_zero]

def realRelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℝ (RealCochain S n) :=
  RealRelCochain S A n ⊓ realCocycles S n

def realRelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule ℝ (realRelCocycles S A n) :=
  match n with
  | 0 => ⊥
  | k + 1 => LinearMap.range
      ((realCoboundary S k).comp (RealRelCochain S A k).subtype |>.codRestrict (realRelCocycles S A (k + 1)) fun α =>
        ⟨fun σ => by
          change ∑ i : Fin (k + 2), (-1 : ℝ) ^ i.val * α.1 (S.δ i (A.ι.app (op ⦋k + 1⦌) σ)) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          have hmem : S.δ i (A.ι.app (op ⦋k + 1⦌) σ) = A.ι.app (op ⦋k⦌) (A.toSSet.δ i σ) := rfl
          rw [hmem, α.2, mul_zero],
         realCoboundary_realCoboundary S k α.1⟩)

abbrev RealRelCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  realRelCocycles S A n ⧸ realRelCoboundaries S A n

def realRelCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    realRelCocycles S A n →ₗ[ℝ] RealRelCohomology S A n :=
  (realRelCoboundaries S A n).mkQ

/-- Forgetful map `H^n(S, A; ℝ) →ₗ[ℝ] H^n(S; ℝ)`. -/
def realRelToAbs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RealRelCohomology S A n →ₗ[ℝ] RealCohomology S n :=
  Submodule.liftQ (realRelCoboundaries S A n)
    { toFun := fun α => realCohomologyMk S α.1 α.2.2
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (by cases n with
      | zero => simp [realRelCoboundaries]
      | succ k => rintro _ ⟨β, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β.1, rfl⟩)

/-- Zero-extension of a cochain on `A.toSSet` to `S`. -/
private def extZeroRealCochain (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (β : RealCochain A.toSSet n) : RealCochain S n :=
  fun σ => if h : σ ∈ A.obj (op ⦋n⦌) then β ⟨σ, h⟩ else 0

private lemma extZeroRealCochain_restrict (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (β : RealCochain A.toSSet n) : realCochainMap A.ι n (extZeroRealCochain S A n β) = β := by
  funext σ; change (if h : σ.1 ∈ A.obj (op ⦋n⦌) then β ⟨σ.1, h⟩ else 0) = β σ
  rw [dif_pos σ.2]; rfl

/-- Connecting homomorphism `δ : H^n(A; ℝ) →ₗ[ℝ] H^{n+1}(S, A; ℝ)`. -/
def realRelDelta (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RealCohomology A.toSSet n →ₗ[ℝ] RealRelCohomology S A (n + 1) :=
  Submodule.liftQ (realCoboundaries A.toSSet n)
    { toFun := fun β => realRelCohomologyMk S A (n + 1)
        ⟨realCoboundary S n (extZeroRealCochain S A n β.1),
         ⟨fun σ => by
            have h := congrFun (realCochainMap_coboundary A.ι n (extZeroRealCochain S A n β.1)) σ
            rw [extZeroRealCochain_restrict, show realCoboundary A.toSSet n β.1 = 0 from β.2] at h; exact h,
          realCoboundary_realCoboundary S n (extZeroRealCochain S A n β.1)⟩⟩
      map_add' := fun β₁ β₂ => congrArg (realRelCohomologyMk S A (n + 1)) (Subtype.ext (by
        change realCoboundary S n (extZeroRealCochain S A n (β₁.1 + β₂.1)) =
          realCoboundary S n (extZeroRealCochain S A n β₁.1) + realCoboundary S n (extZeroRealCochain S A n β₂.1)
        rw [← map_add]; congr 1; funext σ
        change (if h : σ ∈ A.obj (op ⦋n⦌) then (β₁.1 + β₂.1) ⟨σ, h⟩ else 0) =
          (if h : σ ∈ A.obj (op ⦋n⦌) then β₁.1 ⟨σ, h⟩ else 0) + (if h : σ ∈ A.obj (op ⦋n⦌) then β₂.1 ⟨σ, h⟩ else 0)
        split_ifs
        · rfl
        · exact (add_zero (0 : ℝ)).symm))
      map_smul' := fun c β => congrArg (realRelCohomologyMk S A (n + 1)) (Subtype.ext (by
        change realCoboundary S n (extZeroRealCochain S A n (c • β.1)) = c • realCoboundary S n (extZeroRealCochain S A n β.1)
        rw [← map_smul]; congr 1; funext σ
        change (if h : σ ∈ A.obj (op ⦋n⦌) then (c • β.1) ⟨σ, h⟩ else 0) =
          c • (if h : σ ∈ A.obj (op ⦋n⦌) then β.1 ⟨σ, h⟩ else 0)
        split_ifs
        · rfl
        · exact (smul_zero c).symm)) }
    (by cases n with
      | zero => simp [realCoboundaries]
      | succ k =>
        rintro _ ⟨γ, rfl⟩; rw [LinearMap.mem_ker]
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨extZeroRealCochain S A (k + 1) (realCoboundary A.toSSet k γ) -
          realCoboundary S k (extZeroRealCochain S A k γ), fun σ => by
          change extZeroRealCochain S A (k + 1) (realCoboundary A.toSSet k γ) (A.ι.app _ σ) -
            realCochainMap A.ι (k + 1) (realCoboundary S k (extZeroRealCochain S A k γ)) σ = 0
          rw [realCochainMap_coboundary, extZeroRealCochain_restrict]
          change extZeroRealCochain S A (k + 1) (realCoboundary A.toSSet k γ) σ.1 - realCoboundary A.toSSet k γ σ = 0
          dsimp only [extZeroRealCochain]; rw [dif_pos σ.2]; exact sub_self _⟩, Subtype.ext (by
          change realCoboundary S (k + 1) (extZeroRealCochain S A (k + 1) _ - realCoboundary S k _) = _
          rw [map_sub, realCoboundary_realCoboundary, sub_zero]; rfl)⟩)

/-- Induced map on relative real cohomology for a morphism of pairs. -/
def realRelCohomologyMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : A₁ ≤ A₂.preimage f) (n : ℕ) :
    RealRelCohomology S₂ A₂ n →ₗ[ℝ] RealRelCohomology S₁ A₁ n :=
  Submodule.liftQ (realRelCoboundaries S₂ A₂ n)
    { toFun := fun α => realRelCohomologyMk S₁ A₁ n
        ⟨realCochainMap f n α.1,
         ⟨fun σ => α.2.1 ⟨f.app (op ⦋n⦌) σ.1, hf _ σ.2⟩,
          by change realCoboundary S₁ n (realCochainMap f n α.1) = 0
             rw [← realCochainMap_coboundary, show realCoboundary S₂ n α.1 = 0 from α.2.2, map_zero]⟩⟩
      map_add' := fun _ _ => congrArg (realRelCohomologyMk S₁ A₁ n) (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg (realRelCohomologyMk S₁ A₁ n) (Subtype.ext (map_smul _ _ _)) }
    (by cases n with
      | zero => simp [realRelCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩; rw [LinearMap.mem_ker]
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨realCochainMap f k β.1,
          fun σ => β.2 ⟨f.app (op ⦋k⦌) σ.1, hf _ σ.2⟩⟩, Subtype.ext (by
            change realCoboundary S₁ k (realCochainMap f k β.1) = realCochainMap f (k + 1) (realCoboundary S₂ k β.1)
            rw [← realCochainMap_coboundary])⟩)

lemma realRelToAbs_zero_inj (S : SSet.{0}) (A : S.Subcomplex) :
    Function.Injective (realRelToAbs S A 0) :=
  LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun α hα => by
    have h0 : α.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hα)
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext h0)) hx)

lemma realRelPair_exact_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (realRelToAbs S A (n + 1)) = LinearMap.range (realRelDelta S A n) := by
  ext x; constructor
  · refine Quotient.inductionOn' x fun α hα => ?_
    obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hα
    have hγ' : realCoboundary S n γ = α.1 := congrArg Subtype.val hγ
    have hγA : realCoboundary A.toSSet n (realCochainMap A.ι n γ) = 0 := by
      rw [← realCochainMap_coboundary, hγ']; exact funext fun σ => α.2.1 σ
    refine ⟨realCohomologyMk A.toSSet (realCochainMap A.ι n γ) hγA, ?_⟩
    rw [← sub_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨extZeroRealCochain S A n (realCochainMap A.ι n γ) - γ, fun σ => by
      change extZeroRealCochain S A n (realCochainMap A.ι n γ) (A.ι.app _ σ) - γ (A.ι.app _ σ) = 0
      simp [extZeroRealCochain, realCochainMap, σ.2]⟩, Subtype.ext (by
      change realCoboundary S n (_ - γ) = realCoboundary S n _ - α.1; rw [map_sub, hγ'])⟩
  · rintro ⟨y, rfl⟩; refine Quotient.inductionOn' y fun β => ?_
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨extZeroRealCochain S A n β.1, rfl⟩

lemma realRelPair_exact_abs (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (realCohomologyMap A.ι n) = LinearMap.range (realRelToAbs S A n) := by
  ext x; constructor
  · refine Quotient.inductionOn' x fun α hα => ?_
    cases n with
    | zero =>
      have h0 : realCochainMap A.ι 0 α.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hα)
      exact ⟨realRelCohomologyMk S A 0 ⟨α.1, fun σ => congrFun h0 σ, α.2⟩, rfl⟩
    | succ k =>
      obtain ⟨β, hβ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hα
      have hβ' : realCoboundary A.toSSet k β = realCochainMap A.ι (k + 1) α.1 := congrArg Subtype.val hβ
      let α' : RealCochain S (k + 1) := α.1 - realCoboundary S k (extZeroRealCochain S A k β)
      have hα'_rel : α' ∈ RealRelCochain S A (k + 1) := fun σ => by
        change α.1 (A.ι.app _ σ) - realCochainMap A.ι (k + 1) (realCoboundary S k (extZeroRealCochain S A k β)) σ = 0
        rw [realCochainMap_coboundary, extZeroRealCochain_restrict, hβ']; exact sub_self _
      refine ⟨realRelCohomologyMk S A (k + 1) ⟨α', hα'_rel, by
        change realCoboundary S (k + 1) (α.1 - realCoboundary S k _) = 0
        rw [map_sub, show realCoboundary S (k + 1) α.1 = 0 from α.2,
          realCoboundary_realCoboundary, sub_self]⟩, ?_⟩
      rw [← sub_eq_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-extZeroRealCochain S A k β, Subtype.ext (by
        change realCoboundary S k (-extZeroRealCochain S A k β) = (α.1 - realCoboundary S k _) - α.1
        rw [map_neg]; abel)⟩
  · rintro ⟨y, rfl⟩; refine Quotient.inductionOn' y fun α => ?_
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    convert Submodule.zero_mem (realCoboundaries A.toSSet n)
    ext σ; exact α.2.1 σ

lemma realRelPair_exact_sub (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    LinearMap.ker (realRelDelta S A n) = LinearMap.range (realCohomologyMap A.ι n) := by
  ext y; constructor
  · refine Quotient.inductionOn' y fun β hβ => ?_
    obtain ⟨γ, hγ⟩ := (Submodule.Quotient.mk_eq_zero _).mp hβ
    have hγ' : realCoboundary S n γ.1 = realCoboundary S n (extZeroRealCochain S A n β.1) :=
      congrArg Subtype.val hγ
    refine ⟨realCohomologyMk S (extZeroRealCochain S A n β.1 - γ.1) (by rw [map_sub, hγ', sub_self]),
      congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => by
        change realCochainMap A.ι n (extZeroRealCochain S A n β.1) σ - γ.1 (A.ι.app _ σ) = β.1 σ
        rw [extZeroRealCochain_restrict, γ.2 σ, sub_zero]))⟩
  · rintro ⟨x, rfl⟩; refine Quotient.inductionOn' x fun α => ?_
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨extZeroRealCochain S A n (realCochainMap A.ι n α.1) - α.1, fun σ => by
      change realCochainMap A.ι n (extZeroRealCochain S A n (realCochainMap A.ι n α.1)) σ - α.1 (A.ι.app _ σ) = 0
      rw [extZeroRealCochain_restrict]; exact sub_self _⟩, Subtype.ext (by
      change realCoboundary S n (_ - α.1) = _; rw [map_sub, show realCoboundary S n α.1 = 0 from α.2, sub_zero]; rfl)⟩

/-- Induced pair map on the subcomplexes `A₁.toSSet ⟶ A₂.toSSet`. -/
def subcomplexPairMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : A₁ ≤ A₂.preimage f) : A₁.toSSet ⟶ A₂.toSSet where
  app j := TypeCat.ofHom fun σ => ⟨f.app j σ.1, hf j σ.2⟩
  naturality _ _ g := by
    ext σ; apply Subtype.ext; exact congrFun (congrArg (fun φ => φ.hom) (f.naturality g)) σ.1

/-- Five-lemma / four-lemma transfer of bijectivity to relative real cohomology. -/
theorem realRelCohomologyMap_bijective_of_abs_sub {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex}
    {A₂ : S₂.Subcomplex} (f : S₁ ⟶ S₂) (hf : A₁ ≤ A₂.preimage f)
    (habs : ∀ k, Bijective (realCohomologyMap f k))
    (hsub : ∀ k, Bijective (realCohomologyMap (subcomplexPairMap f hf) k)) :
    ∀ k, Bijective (realRelCohomologyMap f hf k) := by
  let fA : A₁.toSSet ⟶ A₂.toSSet := subcomplexPairMap f hf
  have hsq1 : ∀ k x, realRelToAbs S₁ A₁ k (realRelCohomologyMap f hf k x) = realCohomologyMap f k (realRelToAbs S₂ A₂ k x) :=
    fun _ x => Quotient.inductionOn' x fun _ => rfl
  have hsq2 : ∀ k x, realCohomologyMap A₁.ι k (realCohomologyMap f k x) = realCohomologyMap fA k (realCohomologyMap A₂.ι k x) :=
    fun _ x => Quotient.inductionOn' x fun _ => rfl
  have hsq3 : ∀ k y, realRelDelta S₁ A₁ k (realCohomologyMap fA k y) = realRelCohomologyMap f hf (k + 1) (realRelDelta S₂ A₂ k y) :=
    fun k y => Quotient.inductionOn' y fun β => by
      rw [← sub_eq_zero]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨extZeroRealCochain S₁ A₁ k (realCochainMap fA k β.1) -
        realCochainMap f k (extZeroRealCochain S₂ A₂ k β.1), fun σ => by
        change extZeroRealCochain S₁ A₁ k (realCochainMap fA k β.1) σ.1 -
          extZeroRealCochain S₂ A₂ k β.1 (f.app (op ⦋k⦌) σ.1) = 0
        have hmem : f.app (op ⦋k⦌) σ.1 ∈ A₂.obj (op ⦋k⦌) := hf _ σ.2
        dsimp only [extZeroRealCochain]; rw [dif_pos σ.2, dif_pos hmem]; exact sub_self _⟩, Subtype.ext (by
        change realCoboundary S₁ k (extZeroRealCochain S₁ A₁ k (realCochainMap fA k β.1) -
            realCochainMap f k (extZeroRealCochain S₂ A₂ k β.1)) =
          realCoboundary S₁ k (extZeroRealCochain S₁ A₁ k (realCochainMap fA k β.1)) -
            realCochainMap f (k + 1) (realCoboundary S₂ k (extZeroRealCochain S₂ A₂ k β.1))
        rw [map_sub, realCochainMap_coboundary])⟩
  intro k; cases k with
  | zero =>
    exact fourLemmaR_bijective_of_inj_left
      (f₁ := realRelToAbs S₂ A₂ 0) (g₁ := realCohomologyMap A₂.ι 0)
      (f₂ := realRelToAbs S₁ A₁ 0) (g₂ := realCohomologyMap A₁.ι 0)
      (α := realRelCohomologyMap f hf 0) (β := realCohomologyMap f 0) (γ := realCohomologyMap fA 0)
      (realRelToAbs_zero_inj S₂ A₂) (realRelToAbs_zero_inj S₁ A₁)
      (realRelPair_exact_abs S₂ A₂ 0) (realRelPair_exact_abs S₁ A₁ 0)
      (fun a => (hsq1 0 a).symm) (fun b => (hsq2 0 b).symm) (habs 0) (hsub 0).1
  | succ m =>
    exact fiveLemmaR
      (f₁ := realCohomologyMap A₂.ι m) (g₁ := realRelDelta S₂ A₂ m) (h₁ := realRelToAbs S₂ A₂ (m + 1)) (k₁ := realCohomologyMap A₂.ι (m + 1))
      (f₂ := realCohomologyMap A₁.ι m) (g₂ := realRelDelta S₁ A₁ m) (h₂ := realRelToAbs S₁ A₁ (m + 1)) (k₂ := realCohomologyMap A₁.ι (m + 1))
      (α := realCohomologyMap f m) (β := realCohomologyMap fA m) (γ := realRelCohomologyMap f hf (m + 1))
      (δ := realCohomologyMap f (m + 1)) (ε := realCohomologyMap fA (m + 1))
      (realRelPair_exact_sub S₂ A₂ m) (realRelPair_exact_rel S₂ A₂ m) (realRelPair_exact_abs S₂ A₂ (m + 1))
      (realRelPair_exact_sub S₁ A₁ m) (realRelPair_exact_rel S₁ A₁ m) (realRelPair_exact_abs S₁ A₁ (m + 1))
      (fun a => (hsq2 m a).symm) (fun b => (hsq3 m b).symm) (fun c => (hsq1 (m + 1) c).symm) (fun d => (hsq2 (m + 1) d).symm)
      (habs m).2 (hsub m) (habs (m + 1)) (hsub (m + 1)).1

/-- Relative real Kronecker pairing `H^n(S, A; ℝ) →ₗ[ℝ] Hom_ℤ(H_n(S, A; ℤ), ℝ)`. -/
def realRelKronecker (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RealRelCohomology S A n →ₗ[ℝ] (IntRelHomology S A n →ₗ[ℤ] ℝ) :=
  Submodule.liftQ (realRelCoboundaries S A n)
    { toFun := fun α => Submodule.liftQ (intRelBoundaries S A n)
        ((realKroneckerChain S n α.1).comp (intRelCycles S A n).subtype)
        (by
          rintro z hz
          rcases Submodule.mem_sup.mp hz with ⟨b, hb, c, hc, hbc⟩
          have hval : z.1 = b.1 + c.1 := congrArg Subtype.val hbc.symm
          change realKroneckerChain S n α.1 z.1 = 0
          rw [hval, map_add]
          rcases hb with ⟨w, hw⟩; have hbw : b.1 = intBoundary S n w := (congrArg Subtype.val hw).symm
          rw [hbw, ← realKroneckerChain_coboundary, show realCoboundary S n α.1 = 0 from α.2.2,
            map_zero, LinearMap.zero_apply, zero_add]
          rcases hc with ⟨a, ha⟩; have hca : c.1 = intChainMap A.ι n a := (congrArg Subtype.val ha).symm; rw [hca]
          exact Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by simp [h1, h2])
            fun σ m => by rw [intChainMap_single, realKroneckerChain_single, α.2.1 σ, mul_zero])
      map_add' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun _ => by
        change realKroneckerChain S n (_ + _) _ = _; rw [map_add]; rfl
      map_smul' := fun _ _ => LinearMap.ext fun z => Quotient.inductionOn' z fun _ => by
        change realKroneckerChain S n (_ • _) _ = _; rw [map_smul]; rfl }
    (by cases n with
      | zero => simp [realRelCoboundaries]
      | succ k =>
        rintro _ ⟨β, rfl⟩; rw [LinearMap.mem_ker]; ext z; refine Quotient.inductionOn' z fun c => ?_
        change realKroneckerChain S (k + 1) (realCoboundary S k β.1) c.1 = 0
        rw [realKroneckerChain_coboundary]
        rcases c.2 with ⟨a, ha⟩; rw [← ha]
        exact Finsupp.induction_linear a (by simp) (fun _ _ h1 h2 => by simp [h1, h2])
          fun σ m => by rw [intChainMap_single, realKroneckerChain_single, β.2 σ, mul_zero])

lemma realRelKronecker_intHomQuot (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    (u : RealRelCohomology S A n) (z : IntHomology S n) :
    realRelKronecker S A n u (intHomQuot S A n z) = realKronecker S n (realRelToAbs S A n u) z :=
  Quotient.inductionOn₂' u z fun _ _ => rfl

lemma realRelKronecker_pairMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : A₁ ≤ A₂.preimage f) (n : ℕ)
    (u : RealRelCohomology S₂ A₂ n) (z : IntRelHomology S₁ A₁ n) :
    realRelKronecker S₁ A₁ n (realRelCohomologyMap f hf n u) z =
      realRelKronecker S₂ A₂ n u (intRelHomologyMap f hf n z) :=
  Quotient.inductionOn₂' u z fun α c => (realKroneckerChain_chainMap f n α.1 c.1).symm

/-! ### 3. Punctured Chart-Cube Smooth-vs-Singular Comparison -/

/-- Smooth simplices of `M` whose image lies in `U`. -/
def smoothSubcomplex (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (U : Set M) :
    (smoothSSet d M : SSet.{0}).Subcomplex :=
  (subspaceSubcomplex M U).preimage (smoothSSet d M).ι

/-- Closed cube `e⁻¹(y₀ + r • [-1, 1]^d)` inside a chart `e`. -/
def chartClosedCube {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set M :=
  e.source ∩ e ⁻¹' ((fun v => y₀ + r • v) '' closedUnitCube d)

lemma isClosed_chartClosedCube {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (y₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (hCube : (fun v => y₀ + (2 * r) • v) '' closedUnitCube d ⊆ e.target) :
    IsClosed (chartClosedCube e y₀ r) := by
  have hmem : ∀ v ∈ closedUnitCube d, y₀ + r • v ∈ e.target := fun v hv =>
    hCube ⟨(1 / 2 : ℝ) • v, fun j => by
      change (1 / 2 : ℝ) * v j ∈ Set.Icc (-1 : ℝ) 1; constructor <;> linarith [(hv j).1, (hv j).2],
      by change y₀ + (2 * r) • ((1 / 2 : ℝ) • v) = y₀ + r • v; rw [smul_smul]; congr 2; ring⟩
  have heq : chartClosedCube e y₀ r = e.symm '' ((fun v => y₀ + r • v) '' closedUnitCube d) := by
    ext x; constructor
    · rintro ⟨hx, v, hv, hxv⟩; dsimp only at hxv; exact ⟨y₀ + r • v, ⟨v, hv, rfl⟩, by rw [hxv, e.left_inv hx]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨e.map_target (hmem v hv), v, hv, (e.right_inv (hmem v hv)).symm⟩
  rw [heq]
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) => y₀ + r • v) := by fun_prop
  exact (((isCompact_closedUnitCube d).image hcont).image_of_continuousOn
    (e.continuousOn_symm.mono fun _ ⟨v, hv, h⟩ => h ▸ hmem v hv)).isClosed

private lemma convex_openUnitCube (d : ℕ) : Convex ℝ (openUnitCube d) := fun v₁ hv₁ v₂ hv₂ a b ha hb hab i => by
  change a * v₁ i + b * v₂ i ∈ Set.Ioo (-1 : ℝ) 1
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp [hv₂ i]
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp [hv₁ i]
    · exact ⟨by nlinarith [(hv₁ i).1, (hv₂ i).1], by nlinarith [(hv₁ i).2, (hv₂ i).2]⟩

/-- On a compact smooth `d`-manifold `M`, deleting a compact chart cube `K'` leaves an open set
`U₀ = K'ᶜ` on which `realToSmoothSing d ↥U₀ k` is bijective in every degree `k`. -/
theorem realToSmoothSing_bijective_of_open_compl_cube {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hCube : (fun v => y₀ + (2 * r) • v) '' closedUnitCube d ⊆ e.target) (k : ℕ) :
    Bijective (realToSmoothSing d ↥(⟨(chartClosedCube e y₀ r)ᶜ, (isClosed_chartClosedCube e y₀ r hCube).isOpen_compl⟩ : Opens M) k) := by
  let U₀ : Opens M := ⟨(chartClosedCube e y₀ r)ᶜ, (isClosed_chartClosedCube e y₀ r hCube).isOpen_compl⟩
  let V₁ : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨(fun v => y₀ + (2 * r) • v) '' openUnitCube d, by
      have haff : (fun v => y₀ + (2 * r) • v) '' openUnitCube d =
          (fun y : EuclideanSpace ℝ (Fin d) => (2 * r)⁻¹ • (y - y₀)) ⁻¹' openUnitCube d := by
        ext y; constructor
        · rintro ⟨v, hv, rfl⟩
          change (2 * r)⁻¹ • ((y₀ + (2 * r) • v) - y₀) ∈ openUnitCube d
          rw [add_sub_cancel_left, inv_smul_smul₀ (by positivity : (2 * r) ≠ 0)]; exact hv
        · intro hy; refine ⟨(2 * r)⁻¹ • (y - y₀), hy, ?_⟩
          change y₀ + (2 * r) • ((2 * r)⁻¹ • (y - y₀)) = y
          rw [smul_inv_smul₀ (by positivity : (2 * r) ≠ 0), add_sub_cancel]
      rw [haff]
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) => (2 * r)⁻¹ • (y - y₀)) := by fun_prop
      exact (isOpen_openUnitCube d).preimage hcont⟩
  have hV₁_sub : (V₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ e.target := fun _ ⟨v, hv, h⟩ =>
    h ▸ hCube ⟨v, openUnitCube_subset_closedUnitCube d hv, rfl⟩
  have hV₁_conv : Convex ℝ (V₁ : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ a b ha hb hab
    refine ⟨a • v₁ + b • v₂, convex_openUnitCube d hv₁ hv₂ ha hb hab, ?_⟩
    ext i; change y₀ i + (2 * r) * (a * v₁ i + b * v₂ i) = a * (y₀ i + (2 * r) * v₁ i) + b * (y₀ i + (2 * r) * v₂ i)
    linear_combination -y₀ i * hab
  let U₁ : Opens M := ⟨e.source ∩ e ⁻¹' (V₁ : Set _), e.continuousOn.isOpen_inter_preimage e.open_source V₁.isOpen⟩
  have hcov : (U₀ : Set M) ∪ (U₁ : Set M) = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases hx : x ∈ chartClosedCube e y₀ r
    · right; refine ⟨hx.1, ?_⟩; rcases hx.2 with ⟨v, hv, hxv⟩
      refine ⟨(1 / 2 : ℝ) • v, fun i => by change (1 / 2 : ℝ) * v i ∈ Set.Ioo (-1 : ℝ) 1; constructor <;> linarith [(hv i).1, (hv i).2], ?_⟩
      change y₀ + (2 * r) • ((1 / 2 : ℝ) • v) = e x; rw [smul_smul, show 2 * r * (1 / 2) = r by ring]; exact hxv
    · exact Or.inl hx
  have hU₁_bij : ∀ n, Bijective (realToSmoothSing d ↥U₁ n) := fun n => by
    let ι : ↥U₁ → ↥V₁ := fun x => ⟨e x.1, x.2.2⟩
    let ρ : ↥V₁ → ↥U₁ := fun y => ⟨e.symm y.1, e.map_target (hV₁_sub y.2), by
      change e (e.symm y.1) ∈ (V₁ : Set _); rw [e.right_inv (hV₁_sub y.2)]; exact y.2⟩
    have hι : ContMDiff (𝓡 d) (𝓡 d) ∞ ι := by
      rw [← ContMDiff.subtypeVal_comp_iff]; intro x
      exact (contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas he) x.2.1).comp x (contMDiff_opens_val U₁ x)
    have hρ : ContMDiff (𝓡 d) (𝓡 d) ∞ ρ := by
      rw [← ContMDiff.subtypeVal_comp_iff]; intro y
      exact (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) (hV₁_sub y.2)).comp y (contMDiff_opens_val V₁ y)
    exact realToSmoothSing_bijective_of_retract ι hι ρ hρ (fun x => Subtype.ext (e.left_inv x.2.1)) n
      (realToSmoothSing_convex_bijective V₁ hV₁_conv n)
  have hU₀₁_bij : ∀ n, Bijective (realToSmoothSing d ↥(U₀ ⊓ U₁) n) := fun n => by
    let Bpos : Fin d → Opens (EuclideanSpace ℝ (Fin d)) := fun i =>
      ⟨(V₁ : Set _) ∩ (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Ioi (y₀ i + r),
        V₁.isOpen.inter (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩
    let Bneg : Fin d → Opens (EuclideanSpace ℝ (Fin d)) := fun i =>
      ⟨(V₁ : Set _) ∩ (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Iio (y₀ i - r),
        V₁.isOpen.inter (isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)⟩
    let B : Fin (d + d) → Opens (EuclideanSpace ℝ (Fin d)) := Fin.addCases Bpos Bneg
    have hBpos_conv : ∀ i, Convex ℝ (Bpos i : Set (EuclideanSpace ℝ (Fin d))) := fun i =>
      hV₁_conv.inter ((convex_Ioi (y₀ i + r)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
    have hBneg_conv : ∀ i, Convex ℝ (Bneg i : Set (EuclideanSpace ℝ (Fin d))) := fun i =>
      hV₁_conv.inter ((convex_Iio (y₀ i - r)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap)
    have hB_conv : ∀ idx, Convex ℝ (B idx : Set (EuclideanSpace ℝ (Fin d))) := fun idx =>
      Fin.addCases (motive := fun idx : Fin (d + d) => Convex ℝ (B idx : Set (EuclideanSpace ℝ (Fin d))))
        (fun i => by simp only [B, Fin.addCases_left]; exact hBpos_conv i)
        (fun i => by simp only [B, Fin.addCases_right]; exact hBneg_conv i) idx
    let W : Opens (EuclideanSpace ℝ (Fin d)) := ⨆ idx, B idx
    have hW_iff : ∀ y : EuclideanSpace ℝ (Fin d), y ∈ W ↔ y ∈ V₁ ∧ y ∉ (fun v => y₀ + r • v) '' closedUnitCube d := fun y => by
      constructor
      · intro hy; rcases Opens.mem_iSup.mp hy with ⟨idx, hidx⟩
        refine Fin.addCases (motive := fun idx => y ∈ B idx → _) (fun i hi => ?_) (fun i hi => ?_) idx hidx
        · simp only [B, Fin.addCases_left] at hi; refine ⟨hi.1, ?_⟩
          rintro ⟨v, hv, rfl⟩; have hgt : y₀ i + r < y₀ i + r * v i := hi.2; nlinarith [(hv i).2]
        · simp only [B, Fin.addCases_right] at hi; refine ⟨hi.1, ?_⟩
          rintro ⟨v, hv, rfl⟩; have hlt : y₀ i + r * v i < y₀ i - r := hi.2; nlinarith [(hv i).1]
      · rintro ⟨hyV, hnot⟩
        have hex : ∃ i : Fin d, y₀ i + r < y i ∨ y i < y₀ i - r := by
          by_contra hall; push Not at hall; apply hnot
          refine ⟨r⁻¹ • (y - y₀), fun i => ?_, by change y₀ + r • (r⁻¹ • (y - y₀)) = y; rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
          change r⁻¹ * (y i - y₀ i) ∈ Set.Icc (-1 : ℝ) 1
          have hi := hall i; rw [Set.mem_Icc, ← mul_le_mul_iff_right₀ hr]; field_simp [hr.ne']; constructor <;> linarith [hi.1, hi.2]
        rcases hex with ⟨i, hgt | hlt⟩
        · exact Opens.mem_iSup.mpr ⟨Fin.castAdd d i, by simp only [B, Fin.addCases_left]; exact ⟨hyV, hgt⟩⟩
        · exact Opens.mem_iSup.mpr ⟨Fin.natAdd d i, by simp only [B, Fin.addCases_right]; exact ⟨hyV, hlt⟩⟩
    let ι : ↥(U₀ ⊓ U₁) → ↥W := fun x => ⟨e x.1, (hW_iff (e x.1)).mpr ⟨x.2.2.2, fun h => x.2.1 ⟨x.2.2.1, h⟩⟩⟩
    let ρ : ↥W → ↥(U₀ ⊓ U₁) := fun y => ⟨e.symm y.1,
      fun hK => ((hW_iff y.1).mp y.2).2 (by simpa [e.right_inv (hV₁_sub ((hW_iff y.1).mp y.2).1)] using hK.2),
      e.map_target (hV₁_sub ((hW_iff y.1).mp y.2).1), by
        change e (e.symm y.1) ∈ (V₁ : Set _); rw [e.right_inv (hV₁_sub ((hW_iff y.1).mp y.2).1)]; exact ((hW_iff y.1).mp y.2).1⟩
    have hι : ContMDiff (𝓡 d) (𝓡 d) ∞ ι := by
      rw [← ContMDiff.subtypeVal_comp_iff]; intro x
      exact (contMDiffAt_of_mem_maximalAtlas (subset_maximalAtlas he) x.2.2.1).comp x (contMDiff_opens_val (U₀ ⊓ U₁) x)
    have hρ : ContMDiff (𝓡 d) (𝓡 d) ∞ ρ := by
      rw [← ContMDiff.subtypeVal_comp_iff]; intro y
      exact (contMDiffAt_symm_of_mem_maximalAtlas (subset_maximalAtlas he) (hV₁_sub ((hW_iff y.1).mp y.2).1)).comp y (contMDiff_opens_val W y)
    exact realToSmoothSing_bijective_of_retract ι hι ρ hρ (fun x => Subtype.ext (e.left_inv x.2.2.1)) n
      (finite_convex_union_bijective d (d + d) B hB_conv n).2
  have hProd : Bijective (LinearMap.prodMap (realToSmoothSing d ↥U₀ k) (realToSmoothSing d ↥U₁ k)) := by
    cases k with
    | zero =>
      exact fiveLemmaR
        (f₁ := (0 : PUnit.{1} →ₗ[ℝ] RealSingularCohomology M 0)) (g₁ := realMvRestr U₀ U₁ 0)
        (h₁ := realMvDiff U₀ U₁ 0) (k₁ := realMvDelta hcov 0)
        (f₂ := (0 : PUnit.{1} →ₗ[ℝ] SmoothSingularCohomology d M 0)) (g₂ := smoothMvRestr U₀ U₁ 0)
        (h₂ := smoothMvDiff U₀ U₁ 0) (k₂ := smoothMvDelta hcov 0)
        (α := (0 : PUnit.{1} →ₗ[ℝ] PUnit.{1})) (β := realToSmoothSing d M 0)
        (γ := LinearMap.prodMap (realToSmoothSing d ↥U₀ 0) (realToSmoothSing d ↥U₁ 0))
        (δ := realToSmoothSing d ↥(U₀ ⊓ U₁) 0) (ε := realToSmoothSing d M 1)
        (by rw [LinearMap.ker_eq_bot.mpr (realMvRestr_zero_inj hcov), LinearMap.range_zero])
        (realMv_exact_at_prod hcov 0) (realMv_exact_at_inter hcov 0)
        (by rw [LinearMap.ker_eq_bot.mpr (smoothMvRestr_zero_inj hcov), LinearMap.range_zero])
        (smoothMv_exact_at_prod hcov 0) (smoothMv_exact_at_inter hcov 0)
        (fun _ => by simp) (fun b => (realToSmoothSing_mvRestr U₀ U₁ 0 b).symm)
        (fun c => (realToSmoothSing_mvDiff U₀ U₁ 0 c).symm) (fun d => (realToSmoothSing_mvDelta hcov 0 d).symm)
        (fun _ => ⟨PUnit.unit, rfl⟩) (realToSmoothSing_bijective_compact d M 0)
        (hU₀₁_bij 0) (realToSmoothSing_bijective_compact d M 1).1
    | succ m =>
      exact fiveLemmaR
        (f₁ := realMvDelta hcov m) (g₁ := realMvRestr U₀ U₁ (m + 1))
        (h₁ := realMvDiff U₀ U₁ (m + 1)) (k₁ := realMvDelta hcov (m + 1))
        (f₂ := smoothMvDelta hcov m) (g₂ := smoothMvRestr U₀ U₁ (m + 1))
        (h₂ := smoothMvDiff U₀ U₁ (m + 1)) (k₂ := smoothMvDelta hcov (m + 1))
        (α := realToSmoothSing d ↥(U₀ ⊓ U₁) m) (β := realToSmoothSing d M (m + 1))
        (γ := LinearMap.prodMap (realToSmoothSing d ↥U₀ (m + 1)) (realToSmoothSing d ↥U₁ (m + 1)))
        (δ := realToSmoothSing d ↥(U₀ ⊓ U₁) (m + 1)) (ε := realToSmoothSing d M (m + 2))
        (realMv_exact_at_union hcov m) (realMv_exact_at_prod hcov (m + 1)) (realMv_exact_at_inter hcov (m + 1))
        (smoothMv_exact_at_union hcov m) (smoothMv_exact_at_prod hcov (m + 1)) (smoothMv_exact_at_inter hcov (m + 1))
        (fun a => (realToSmoothSing_mvDelta hcov m a).symm) (fun b => (realToSmoothSing_mvRestr U₀ U₁ (m + 1) b).symm)
        (fun c => (realToSmoothSing_mvDiff U₀ U₁ (m + 1) c).symm) (fun d => (realToSmoothSing_mvDelta hcov (m + 1) d).symm)
        (hU₀₁_bij m).2 (realToSmoothSing_bijective_compact d M (m + 1))
        (hU₀₁_bij (m + 1)) (realToSmoothSing_bijective_compact d M (m + 2)).1
  exact ⟨fun a b h => congrArg Prod.fst (hProd.1 (show (LinearMap.prodMap (realToSmoothSing d ↥U₀ k)
      (realToSmoothSing d ↥U₁ k)) (a, 0) = (LinearMap.prodMap (realToSmoothSing d ↥U₀ k)
      (realToSmoothSing d ↥U₁ k)) (b, 0) from Prod.ext h rfl)),
    fun y => by obtain ⟨⟨x, _⟩, hx⟩ := hProd.2 (y, 0); exact ⟨x, congrArg Prod.fst hx⟩⟩

/-- Relative smooth-vs-singular comparison on `(M, K'ᶜ)` is bijective in every degree `k`. -/
theorem realToSmoothSingRel_bijective_of_open_compl_cube {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    (y₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hCube : (fun v => y₀ + (2 * r) • v) '' closedUnitCube d ⊆ e.target) (k : ℕ) :
    Bijective (realRelCohomologyMap (S₁ := smoothSSet d M) (S₂ := topSSet M)
      (A₁ := smoothSubcomplex d M (chartClosedCube e y₀ r)ᶜ) (A₂ := subspaceSubcomplex M (chartClosedCube e y₀ r)ᶜ)
      (smoothSSet d M).ι le_rfl k) := by
  let U₀ : Opens M := ⟨(chartClosedCube e y₀ r)ᶜ, (isClosed_chartClosedCube e y₀ r hCube).isOpen_compl⟩
  let A_top := subspaceSubcomplex M (U₀ : Set M); let A_sm := smoothSubcomplex d M (U₀ : Set M)
  refine realRelCohomologyMap_bijective_of_abs_sub (smoothSSet d M).ι (le_refl A_sm)
    (realToSmoothSing_bijective_compact d M) (fun n => ?_) k
  let eTopHomApp : ∀ j : SimplexCategoryᵒᵖ, A_top.toSSet.obj j → (topSSet ↥U₀).obj j := fun j σ =>
    ((TopCat.of ↥U₀).toSSetObjEquiv j).symm
      ⟨fun t => ⟨((TopCat.of M).toSSetObjEquiv j σ.1) t, σ.2 ⟨t, rfl⟩⟩,
       ((TopCat.of M).toSSetObjEquiv j σ.1).continuous.subtype_mk _⟩
  let eTopInvApp : ∀ j : SimplexCategoryᵒᵖ, (topSSet ↥U₀).obj j → A_top.toSSet.obj j := fun j τ =>
    ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app j τ,
     by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥U₀).toSSetObjEquiv j τ) t).2⟩
  let eTop : (A_top.toSSet : SSet.{0}) ≅ topSSet ↥U₀ :=
    ⟨⟨fun j => TypeCat.ofHom (eTopHomApp j), fun _ _ _ => by ext σ; apply ((TopCat.of ↥U₀).toSSetObjEquiv _).injective; ext _; rfl⟩,
     ⟨fun j => TypeCat.ofHom (eTopInvApp j), fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of M).toSSetObjEquiv _).injective; ext _; rfl⟩,
     by ext _ σ; apply Subtype.ext; apply ((TopCat.of M).toSSetObjEquiv _).injective; ext _; rfl,
     by ext _ τ; apply ((TopCat.of ↥U₀).toSSetObjEquiv _).injective; ext _; rfl⟩
  let eSmHomApp : ∀ j : SimplexCategoryᵒᵖ, (A_sm.toSSet.obj j) → (smoothSSet d ↥U₀).obj j := fun j σ =>
    ⟨eTop.hom.app j ⟨σ.1.1, σ.2⟩, by
      rcases σ.1.2 with ⟨V, g, hV, hsub, hg, heq⟩
      have h0 : (0 : EuclideanSpace ℝ (Fin j.1.len)) ∈ euclidSimplex j.1.len := ⟨fun _ => le_rfl, by simp⟩
      have hV' : IsOpen (V ∩ g ⁻¹' (U₀ : Set M)) := hg.continuousOn.isOpen_inter_preimage hV U₀.isOpen
      let gU : EuclideanSpace ℝ (Fin j.1.len) → ↥U₀ := fun x =>
        if hx : g x ∈ (U₀ : Set M) then ⟨g x, hx⟩ else ⟨g 0, by rw [heq 0 h0]; exact σ.2 ⟨_, rfl⟩⟩
      refine ⟨V ∩ g ⁻¹' (U₀ : Set M), gU, hV',
        fun x hx => ⟨hsub hx, by change g x ∈ (U₀ : Set M); rw [heq x hx]; exact σ.2 ⟨_, rfl⟩⟩, ?_, fun x hx => ?_⟩
      · intro x hx; rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
        exact ((hg.mono Set.inter_subset_left) x hx).congr_of_eventuallyEq
          (Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hV'.mem_nhds hx))
            fun z (hz : z ∈ V ∩ g ⁻¹' (U₀ : Set M)) => by
              change (gU z).1 = g z; dsimp only [gU]; rw [dif_pos (show g z ∈ (U₀ : Set M) from hz.2)])
          (by change (gU x).1 = g x; dsimp only [gU]; rw [dif_pos (show g x ∈ (U₀ : Set M) from hx.2)])
      · have hgx : g x ∈ (U₀ : Set M) := by rw [heq x hx]; exact σ.2 ⟨_, rfl⟩
        apply Subtype.ext
        change (gU x).1 = (((TopCat.of M).toSSetObjEquiv (op ⦋j.1.len⦌)) σ.1.1) (euclidToStdSimp j.1.len ⟨x, hx⟩)
        dsimp only [gU]; rw [dif_pos hgx]; exact heq x hx⟩
  let eSmInvApp : ∀ j : SimplexCategoryᵒᵖ, (smoothSSet d ↥U₀).obj j → A_sm.toSSet.obj j := fun j τ =>
    ⟨(smoothSSetMap (Subtype.val : ↥U₀ → M) (contMDiff_opens_val U₀)).app j τ,
     by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥U₀).toSSetObjEquiv j τ.1) t).2⟩
  let eSm : (A_sm.toSSet : SSet.{0}) ≅ (smoothSSet d ↥U₀ : SSet.{0}) :=
    ⟨⟨fun j => TypeCat.ofHom (eSmHomApp j), fun _ _ _ => by ext σ; apply Subtype.ext; apply ((TopCat.of ↥U₀).toSSetObjEquiv _).injective; ext _; rfl⟩,
     ⟨fun j => TypeCat.ofHom (eSmInvApp j), fun _ _ _ => by ext τ; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of M).toSSetObjEquiv _).injective; ext _; rfl⟩,
     by ext _ σ; apply Subtype.ext; apply Subtype.ext; apply ((TopCat.of M).toSSetObjEquiv _).injective; ext _; rfl,
     by ext _ τ; apply Subtype.ext; apply ((TopCat.of ↥U₀).toSSetObjEquiv _).injective; ext _; rfl⟩
  have hcomp : realCohomologyMap (subcomplexPairMap (smoothSSet d M).ι (le_refl A_sm)) n =
      (realCohomologyMap eSm.hom n).comp ((realToSmoothSing d ↥U₀ n).comp (realCohomologyMap eTop.inv n)) :=
    LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => by
      change α.1 ⟨(smoothSSet d M).ι.app _ σ.1, σ.2⟩ = α.1 (eTop.inv.app _ ((smoothSSet d ↥U₀).ι.app _ (eSm.hom.app _ σ)))
      congr 1))
  rw [hcomp]
  have hIsoBij : ∀ {S₁ S₂ : SSet.{0}} (iso : S₁ ≅ S₂), Bijective (realCohomologyMap iso.hom n) := fun iso =>
    ⟨fun x₁ x₂ h => by
        have h' := congrArg (realCohomologyMap iso.inv n) h
        simpa only [← LinearMap.comp_apply, ← realCohomologyMap_comp, iso.inv_hom_id, realCohomologyMap_id, LinearMap.id_apply] using h',
     fun y => ⟨realCohomologyMap iso.inv n y, by
        rw [← LinearMap.comp_apply, ← realCohomologyMap_comp, iso.hom_inv_id, realCohomologyMap_id, LinearMap.id_apply]⟩⟩
  exact (hIsoBij eSm).comp ((realToSmoothSing_bijective_of_open_compl_cube e he y₀ hr hCube n).comp (hIsoBij eTop.symm))

end SymmetryPhysics.Topology.GeometricBordism
