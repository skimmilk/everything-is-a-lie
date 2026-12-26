/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SmoothSingularDeRham
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.WhitneyTubular
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.CircleDeRham

/-!
# de Rham's Theorem for Compact Smooth Boundaryless Manifolds

Proves de Rham's theorem `H^k_{dR}(M) ≃ₗ[ℝ] H^k_{sing}(M; ℝ)` for every compact Hausdorff smooth
boundaryless `d`-manifold `M` via Weil's Mayer–Vietoris induction and Whitney tubular projections:

1. **Retract transport:** `bijective_of_retract`, `smoothDeRhamInt_bijective_of_retract`, and
   `realToSmoothSing_bijective_of_retract` show that bijectivity of both comparison maps descends
   along smooth retractions `M ↪ W → M`.
2. **Finite convex unions in `ℝ^N`:** `finite_convex_union_bijective` proves by induction on `m`
   (using the degree-0 Four Lemma, Five Lemma, convex base cases, and Mayer–Vietoris compatibility)
   that `smoothDeRhamInt` and `realToSmoothSing` are bijective on every finite union of convex open
   sets `⨆ i : Fin m, B i ⊆ ℝ^N`.
3. **de Rham's theorem:** Embedding any compact Hausdorff smooth `d`-manifold `M` into `ℝ^N` with a
   smooth tubular neighbourhood (`exists_whitney_tubularNeighborhood`), covering the compact image
   by finitely many open Euclidean balls inside the tubular neighbourhood, and projecting back to
   `M` yields `smoothDeRhamInt_bijective_compact`, `realToSmoothSing_bijective_compact`,
   `deRhamIntegrationHom`, `deRham_theorem`, and `deRhamEquiv`.
4. **Concrete non-vacuous witnesses:** Nontriviality of `H^1_{sing}(S¹; ℝ)` via `[dθ] ≠ 0`, and
   `H^0_{dR}(ℝ⁰) ≃ₗ[ℝ] ℝ` with `H^{k+1}_{dR}(ℝ⁰) = 0`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Smooth Retract Transport -/

section RetractTransport

private lemma bijective_of_retract {A B A' B' : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
    (fM : A →ₗ[ℝ] A') (fW : B →ₗ[ℝ] B')
    (i₁ : B →ₗ[ℝ] A) (r₁ : A →ₗ[ℝ] B) (h₁ : ∀ a, i₁ (r₁ a) = a)
    (i₂ : B' →ₗ[ℝ] A') (r₂ : A' →ₗ[ℝ] B') (h₂ : ∀ a', i₂ (r₂ a') = a')
    (hnat_i : ∀ b, fM (i₁ b) = i₂ (fW b))
    (hnat_r : ∀ a, fW (r₁ a) = r₂ (fM a))
    (hW : Bijective fW) : Bijective fM := by
  refine ⟨fun a₁ a₂ h ↦ ?_, fun a' ↦ ?_⟩
  · have hr : r₁ a₁ = r₁ a₂ := hW.1 (by rw [hnat_r, hnat_r, h])
    rw [← h₁ a₁, ← h₁ a₂, hr]
  · obtain ⟨b, hb⟩ := hW.2 (r₂ a')
    exact ⟨i₁ b, by rw [hnat_i, hb, h₂]⟩

private lemma deRhamPullback_retract {d N : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin N)) W] [IsManifold (𝓡 N) ∞ W]
    (ι : M → W) (hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι) (ρ : W → M) (hρ : ContMDiff (𝓡 N) (𝓡 d) ∞ ρ)
    (hρι : ∀ x, ρ (ι x) = x) (k : ℕ) (a : DeRhamCohomology (𝓡 d) M k) :
    deRhamPullback ι hι (deRhamPullback ρ hρ a) = a := by
  have hcomp : ρ ∘ ι = id := funext hρι
  have h1 := LinearMap.congr_fun (deRhamPullback_comp (k := k) ι hι ρ hρ).symm a
  rw [LinearMap.comp_apply] at h1
  rw [h1]
  have hid : deRhamPullback (ρ ∘ ι) (hρ.comp hι) (k := k) = deRhamPullback id contMDiff_id (k := k) := by
    simp only [hcomp]
  rw [hid, deRhamPullback_id, LinearMap.id_apply]

private lemma smoothSSetMap_retract {d N : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin N)) W] [IsManifold (𝓡 N) ∞ W]
    (ι : M → W) (hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι) (ρ : W → M) (hρ : ContMDiff (𝓡 N) (𝓡 d) ∞ ρ)
    (hρι : ∀ x, ρ (ι x) = x) (k : ℕ) (a : SmoothSingularCohomology d M k) :
    realCohomologyMap (smoothSSetMap ι hι) k (realCohomologyMap (smoothSSetMap ρ hρ) k a) = a := by
  rw [← LinearMap.comp_apply, ← realCohomologyMap_comp]
  have hid : smoothSSetMap ι hι ≫ smoothSSetMap ρ hρ = 𝟙 (smoothSSet d M : SSet.{0}) := by
    ext m σ; apply Subtype.ext
    apply ((TopCat.of M).toSSetObjEquiv m).injective
    ext s; exact hρι _
  rw [hid, realCohomologyMap_id, LinearMap.id_apply]

private lemma realSingularMap_retract {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (ι : C(X, Y)) (ρ : C(Y, X)) (hρι : ∀ x, ρ (ι x) = x) (k : ℕ) (a : RealSingularCohomology X k) :
    realSingularMap ι k (realSingularMap ρ k a) = a := by
  rw [realSingularMap, realSingularMap, ← LinearMap.comp_apply, ← realCohomologyMap_comp]
  have hid : (TopCat.toSSet.map (TopCat.ofHom ι) ≫ TopCat.toSSet.map (TopCat.ofHom ρ)) = 𝟙 (topSSet X) := by
    ext m σ; apply ((TopCat.of X).toSSetObjEquiv m).injective
    ext s; exact hρι _
  rw [hid, realCohomologyMap_id, LinearMap.id_apply]

/-- Bijectivity of `smoothDeRhamInt` descends along any smooth retraction `M ↪ W → M`. -/
theorem smoothDeRhamInt_bijective_of_retract {d N : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin N)) W] [IsManifold (𝓡 N) ∞ W]
    (ι : M → W) (hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι) (ρ : W → M) (hρ : ContMDiff (𝓡 N) (𝓡 d) ∞ ρ)
    (hρι : ∀ x, ρ (ι x) = x) (k : ℕ) (hW : Bijective (smoothDeRhamInt N W k)) :
    Bijective (smoothDeRhamInt d M k) :=
  bijective_of_retract (smoothDeRhamInt d M k) (smoothDeRhamInt N W k)
    (deRhamPullback ι hι) (deRhamPullback ρ hρ) (deRhamPullback_retract ι hι ρ hρ hρι k)
    (realCohomologyMap (smoothSSetMap ι hι) k) (realCohomologyMap (smoothSSetMap ρ hρ) k)
    (smoothSSetMap_retract ι hι ρ hρ hρι k)
    (fun b ↦ smoothDeRhamInt_natural ι hι b) (fun a ↦ smoothDeRhamInt_natural ρ hρ a) hW

/-- Bijectivity of `realToSmoothSing` descends along any smooth retraction `M ↪ W → M`. -/
theorem realToSmoothSing_bijective_of_retract {d N : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin N)) W] [IsManifold (𝓡 N) ∞ W]
    (ι : M → W) (hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι) (ρ : W → M) (hρ : ContMDiff (𝓡 N) (𝓡 d) ∞ ρ)
    (hρι : ∀ x, ρ (ι x) = x) (k : ℕ) (hW : Bijective (realToSmoothSing N W k)) :
    Bijective (realToSmoothSing d M k) :=
  bijective_of_retract (realToSmoothSing d M k) (realToSmoothSing N W k)
    (realSingularMap ⟨ι, hι.continuous⟩ k) (realSingularMap ⟨ρ, hρ.continuous⟩ k)
    (realSingularMap_retract ⟨ι, hι.continuous⟩ ⟨ρ, hρ.continuous⟩ hρι k)
    (realCohomologyMap (smoothSSetMap ι hι) k) (realCohomologyMap (smoothSSetMap ρ hρ) k)
    (smoothSSetMap_retract ι hι ρ hρ hρι k)
    (fun b ↦ realToSmoothSing_natural ι hι b) (fun a ↦ realToSmoothSing_natural ρ hρ a) hW

end RetractTransport

/-! ### 2. Mayer–Vietoris Induction on Finite Unions of Convex Opens in `ℝ^N` -/

section FiniteConvexUnion

private lemma contMDiff_euclidOpen_of_val {N : ℕ} {U V : Opens (EuclideanSpace ℝ (Fin N))}
    (f : U → V) (hval : ∀ x : U, (f x : EuclideanSpace ℝ (Fin N)) = x.1) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ f := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have heq : (Subtype.val : V → EuclideanSpace ℝ (Fin N)) ∘ f = Subtype.val := funext hval
  rw [heq]; exact contMDiff_subtype_val

private lemma contMDiff_subOpen_to_euclidOpen {N : ℕ} {W : Opens (EuclideanSpace ℝ (Fin N))}
    {P : Opens W} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (f : P → U) (hval : ∀ x : P, (f x : EuclideanSpace ℝ (Fin N)) = x.1.1) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ f := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have heq : (Subtype.val : U → EuclideanSpace ℝ (Fin N)) ∘ f =
      (Subtype.val : W → EuclideanSpace ℝ (Fin N)) ∘ (Subtype.val : P → W) := funext hval
  rw [heq]; exact contMDiff_subtype_val.comp contMDiff_subtype_val

private lemma contMDiff_euclidOpen_to_subOpen {N : ℕ} {W : Opens (EuclideanSpace ℝ (Fin N))}
    {P : Opens W} {U : Opens (EuclideanSpace ℝ (Fin N))}
    (g : U → P) (hval : ∀ x : U, ((g x).1 : EuclideanSpace ℝ (Fin N)) = x.1) :
    ContMDiff (𝓡 N) (𝓡 N) ∞ g := by
  rw [← ContMDiff.subtypeVal_comp_iff, ← ContMDiff.subtypeVal_comp_iff]
  have heq : (Subtype.val : W → EuclideanSpace ℝ (Fin N)) ∘ ((Subtype.val : P → W) ∘ g) = Subtype.val :=
    funext hval
  rw [heq]; exact contMDiff_subtype_val

/-- Both comparison maps `smoothDeRhamInt` and `realToSmoothSing` are bijective on every finite
union of convex open subsets of `ℝ^N`. -/
theorem finite_convex_union_bijective (N : ℕ) (m : ℕ) :
    ∀ (B : Fin m → Opens (EuclideanSpace ℝ (Fin N))),
      (∀ i, Convex ℝ (B i : Set (EuclideanSpace ℝ (Fin N)))) →
      ∀ k : ℕ,
        Bijective (smoothDeRhamInt N (⨆ i, B i : Opens (EuclideanSpace ℝ (Fin N))) k) ∧
        Bijective (realToSmoothSing N (⨆ i, B i : Opens (EuclideanSpace ℝ (Fin N))) k) := by
  induction m with
  | zero =>
      intro B _ k
      have hconv : Convex ℝ ((⨆ i : Fin 0, B i : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))) := by
        rw [show ((⨆ i : Fin 0, B i : Opens (EuclideanSpace ℝ (Fin N))) : Set (EuclideanSpace ℝ (Fin N))) = ∅ by
          ext x; simp]
        exact convex_empty
      exact ⟨smoothDeRhamInt_convex_bijective _ hconv k, realToSmoothSing_convex_bijective _ hconv k⟩
  | succ m ih =>
      intro B hB k
      let W : Opens (EuclideanSpace ℝ (Fin N)) := ⨆ i : Fin (m + 1), B i
      let U₀ : Opens (EuclideanSpace ℝ (Fin N)) := B 0
      let U₁ : Opens (EuclideanSpace ℝ (Fin N)) := ⨆ j : Fin m, B j.succ
      let U₀₁ : Opens (EuclideanSpace ℝ (Fin N)) := ⨆ j : Fin m, (B 0 ⊓ B j.succ)
      have hU₀_le : (U₀ : Set (EuclideanSpace ℝ (Fin N))) ⊆ (W : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦
        Opens.mem_iSup.mpr ⟨0, hx⟩
      have hU₁_le : (U₁ : Set (EuclideanSpace ℝ (Fin N))) ⊆ (W : Set (EuclideanSpace ℝ (Fin N))) := fun x hx ↦ by
        rcases Opens.mem_iSup.mp hx with ⟨j, hj⟩
        exact Opens.mem_iSup.mpr ⟨j.succ, hj⟩
      have hW_union : ∀ x : W, x.1 ∈ U₀ ∨ x.1 ∈ U₁ := fun x ↦ by
        rcases Opens.mem_iSup.mp x.2 with ⟨i, hi⟩
        exact Fin.cases (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr (Opens.mem_iSup.mpr ⟨j, hj⟩)) i hi
      have hU₀₁_iff : ∀ y : EuclideanSpace ℝ (Fin N), y ∈ U₀₁ ↔ y ∈ U₀ ∧ y ∈ U₁ := fun y ↦ by
        simp only [U₀₁, U₀, U₁, Opens.mem_iSup, Opens.mem_inf, exists_and_left]
      let P : Opens W := ⟨Subtype.val ⁻¹' (U₀ : Set _), U₀.isOpen.preimage continuous_subtype_val⟩
      let Q : Opens W := ⟨Subtype.val ⁻¹' (U₁ : Set _), U₁.isOpen.preimage continuous_subtype_val⟩
      have hPQ : (P : Set W) ∪ (Q : Set W) = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact hW_union x
      have hP_all : ∀ n, Bijective (smoothDeRhamInt N P n) ∧ Bijective (realToSmoothSing N P n) := fun n ↦
        let ι : P → U₀ := fun x ↦ ⟨x.1.1, x.2⟩
        let ρ : U₀ → P := fun x ↦ ⟨⟨x.1, hU₀_le x.2⟩, x.2⟩
        have hι : ContMDiff (𝓡 N) (𝓡 N) ∞ ι := contMDiff_subOpen_to_euclidOpen ι fun _ ↦ rfl
        have hρ : ContMDiff (𝓡 N) (𝓡 N) ∞ ρ := contMDiff_euclidOpen_to_subOpen ρ fun _ ↦ rfl
        ⟨smoothDeRhamInt_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n (smoothDeRhamInt_convex_bijective U₀ (hB 0) n),
         realToSmoothSing_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n (realToSmoothSing_convex_bijective U₀ (hB 0) n)⟩
      have hQ_all : ∀ n, Bijective (smoothDeRhamInt N Q n) ∧ Bijective (realToSmoothSing N Q n) := fun n ↦
        let ι : Q → U₁ := fun x ↦ ⟨x.1.1, x.2⟩
        let ρ : U₁ → Q := fun x ↦ ⟨⟨x.1, hU₁_le x.2⟩, x.2⟩
        have hι : ContMDiff (𝓡 N) (𝓡 N) ∞ ι := contMDiff_subOpen_to_euclidOpen ι fun _ ↦ rfl
        have hρ : ContMDiff (𝓡 N) (𝓡 N) ∞ ρ := contMDiff_euclidOpen_to_subOpen ρ fun _ ↦ rfl
        have ihQ := ih (fun j ↦ B j.succ) (fun j ↦ hB j.succ) n
        ⟨smoothDeRhamInt_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n ihQ.1,
         realToSmoothSing_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n ihQ.2⟩
      have hI_all : ∀ n, Bijective (smoothDeRhamInt N ↥(P ⊓ Q) n) ∧ Bijective (realToSmoothSing N ↥(P ⊓ Q) n) := fun n ↦
        let ι : ↥(P ⊓ Q) → U₀₁ := fun x ↦ ⟨x.1.1, (hU₀₁_iff x.1.1).mpr x.2⟩
        let ρ : U₀₁ → ↥(P ⊓ Q) := fun x ↦ ⟨⟨x.1, hU₀_le ((hU₀₁_iff x.1).mp x.2).1⟩, (hU₀₁_iff x.1).mp x.2⟩
        have hι : ContMDiff (𝓡 N) (𝓡 N) ∞ ι := contMDiff_subOpen_to_euclidOpen ι fun _ ↦ rfl
        have hρ : ContMDiff (𝓡 N) (𝓡 N) ∞ ρ := contMDiff_euclidOpen_to_subOpen ρ fun _ ↦ rfl
        have ihI := ih (fun j ↦ B 0 ⊓ B j.succ)
          (fun j ↦ (hB 0).inter (hB j.succ)) n
        ⟨smoothDeRhamInt_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n ihI.1,
         realToSmoothSing_bijective_of_retract ι hι ρ hρ (fun _ ↦ rfl) n ihI.2⟩
      cases k with
      | zero =>
        refine ⟨?_, ?_⟩
        · exact fourLemmaR_bijective_of_inj_left
            (f₁ := deRhamMvRestr P Q 0) (g₁ := deRhamMvDiff P Q 0)
            (f₂ := smoothMvRestr P Q 0) (g₂ := smoothMvDiff P Q 0)
            (α := smoothDeRhamInt N W 0)
            (β := LinearMap.prodMap (smoothDeRhamInt N P 0) (smoothDeRhamInt N Q 0))
            (γ := smoothDeRhamInt N ↥(P ⊓ Q) 0)
            (deRhamMvRestr_zero_inj hPQ) (smoothMvRestr_zero_inj hPQ)
            (deRhamMv_exact_at_prod hPQ 0) (smoothMv_exact_at_prod hPQ 0)
            (fun a ↦ (smoothDeRhamInt_mvRestr P Q 0 a).symm)
            (fun b ↦ (smoothDeRhamInt_mvDiff P Q 0 b).symm)
            ⟨(hP_all 0).1.1.prodMap (hQ_all 0).1.1, (hP_all 0).1.2.prodMap (hQ_all 0).1.2⟩
            (hI_all 0).1.1
        · exact fourLemmaR_bijective_of_inj_left
            (f₁ := realMvRestr P Q 0) (g₁ := realMvDiff P Q 0)
            (f₂ := smoothMvRestr P Q 0) (g₂ := smoothMvDiff P Q 0)
            (α := realToSmoothSing N W 0)
            (β := LinearMap.prodMap (realToSmoothSing N P 0) (realToSmoothSing N Q 0))
            (γ := realToSmoothSing N ↥(P ⊓ Q) 0)
            (realMvRestr_zero_inj hPQ) (smoothMvRestr_zero_inj hPQ)
            (realMv_exact_at_prod hPQ 0) (smoothMv_exact_at_prod hPQ 0)
            (fun a ↦ (realToSmoothSing_mvRestr P Q 0 a).symm)
            (fun b ↦ (realToSmoothSing_mvDiff P Q 0 b).symm)
            ⟨(hP_all 0).2.1.prodMap (hQ_all 0).2.1, (hP_all 0).2.2.prodMap (hQ_all 0).2.2⟩
            (hI_all 0).2.1
      | succ k =>
        refine ⟨?_, ?_⟩
        · exact fiveLemmaR
            (f₁ := deRhamMvDiff P Q k) (g₁ := deRhamMvDelta hPQ k)
            (h₁ := deRhamMvRestr P Q (k + 1)) (k₁ := deRhamMvDiff P Q (k + 1))
            (f₂ := smoothMvDiff P Q k) (g₂ := smoothMvDelta hPQ k)
            (h₂ := smoothMvRestr P Q (k + 1)) (k₂ := smoothMvDiff P Q (k + 1))
            (α := LinearMap.prodMap (smoothDeRhamInt N P k) (smoothDeRhamInt N Q k))
            (β := smoothDeRhamInt N ↥(P ⊓ Q) k)
            (γ := smoothDeRhamInt N W (k + 1))
            (δ := LinearMap.prodMap (smoothDeRhamInt N P (k + 1)) (smoothDeRhamInt N Q (k + 1)))
            (ε := smoothDeRhamInt N ↥(P ⊓ Q) (k + 1))
            (deRhamMv_exact_at_inter hPQ k) (deRhamMv_exact_at_union hPQ k) (deRhamMv_exact_at_prod hPQ (k + 1))
            (smoothMv_exact_at_inter hPQ k) (smoothMv_exact_at_union hPQ k) (smoothMv_exact_at_prod hPQ (k + 1))
            (fun a ↦ (smoothDeRhamInt_mvDiff P Q k a).symm)
            (fun b ↦ (smoothDeRhamInt_mvDelta hPQ k b).symm)
            (fun c ↦ (smoothDeRhamInt_mvRestr P Q (k + 1) c).symm)
            (fun d ↦ (smoothDeRhamInt_mvDiff P Q (k + 1) d).symm)
            ((hP_all k).1.2.prodMap (hQ_all k).1.2)
            (hI_all k).1
            ⟨(hP_all (k + 1)).1.1.prodMap (hQ_all (k + 1)).1.1, (hP_all (k + 1)).1.2.prodMap (hQ_all (k + 1)).1.2⟩
            (hI_all (k + 1)).1.1
        · exact fiveLemmaR
            (f₁ := realMvDiff P Q k) (g₁ := realMvDelta hPQ k)
            (h₁ := realMvRestr P Q (k + 1)) (k₁ := realMvDiff P Q (k + 1))
            (f₂ := smoothMvDiff P Q k) (g₂ := smoothMvDelta hPQ k)
            (h₂ := smoothMvRestr P Q (k + 1)) (k₂ := smoothMvDiff P Q (k + 1))
            (α := LinearMap.prodMap (realToSmoothSing N P k) (realToSmoothSing N Q k))
            (β := realToSmoothSing N ↥(P ⊓ Q) k)
            (γ := realToSmoothSing N W (k + 1))
            (δ := LinearMap.prodMap (realToSmoothSing N P (k + 1)) (realToSmoothSing N Q (k + 1)))
            (ε := realToSmoothSing N ↥(P ⊓ Q) (k + 1))
            (realMv_exact_at_inter hPQ k) (realMv_exact_at_union hPQ k) (realMv_exact_at_prod hPQ (k + 1))
            (smoothMv_exact_at_inter hPQ k) (smoothMv_exact_at_union hPQ k) (smoothMv_exact_at_prod hPQ (k + 1))
            (fun a ↦ (realToSmoothSing_mvDiff P Q k a).symm)
            (fun b ↦ (realToSmoothSing_mvDelta hPQ k b).symm)
            (fun c ↦ (realToSmoothSing_mvRestr P Q (k + 1) c).symm)
            (fun d ↦ (realToSmoothSing_mvDiff P Q (k + 1) d).symm)
            ((hP_all k).2.2.prodMap (hQ_all k).2.2)
            (hI_all k).2
            ⟨(hP_all (k + 1)).2.1.prodMap (hQ_all (k + 1)).2.1, (hP_all (k + 1)).2.2.prodMap (hQ_all (k + 1)).2.2⟩
            (hI_all (k + 1)).2.1

end FiniteConvexUnion

/-! ### 3. Compact Manifolds via Whitney Tubular Projections and de Rham's Theorem -/

section DeRhamMain

private lemma compact_manifold_bijective_both
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    Bijective (smoothDeRhamInt d M k) ∧ Bijective (realToSmoothSing d M k) := by
  obtain ⟨D⟩ := Tubular.exists_whitney_tubularNeighborhood (n := d) (M := M)
  let N := D.ambientDim
  let T := D.tubular
  have hrad : ∀ x : M, ∃ r > 0, Metric.ball (D.emb x) r ⊆ (T.nbhd : Set (EuclideanSpace ℝ (Fin N))) := fun x ↦
    Metric.isOpen_iff.mp T.nbhd.isOpen (D.emb x) (T.mem_nbhd_of_mem_range x)
  choose r hr_pos hr_sub using hrad
  have hcov : Set.range D.emb ⊆ ⋃ x : M, Metric.ball (D.emb x) (r x) := by
    rintro _ ⟨x, rfl⟩; exact Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨t, ht⟩ := (isCompact_range D.contMDiff_emb.continuous).elim_finite_subcover
    (fun x ↦ Metric.ball (D.emb x) (r x)) (fun _ ↦ Metric.isOpen_ball) hcov
  let eFin : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let B : Fin t.card → Opens (EuclideanSpace ℝ (Fin N)) :=
    fun i ↦ ⟨Metric.ball (D.emb (eFin i).1) (r (eFin i).1), Metric.isOpen_ball⟩
  let W : Opens (EuclideanSpace ℝ (Fin N)) := ⨆ i, B i
  have hW_sub : (W : Set (EuclideanSpace ℝ (Fin N))) ⊆ (T.nbhd : Set (EuclideanSpace ℝ (Fin N))) := by
    intro y hy; rcases Opens.mem_iSup.mp hy with ⟨i, hi⟩; exact hr_sub (eFin i).1 hi
  have h_range : ∀ x : M, D.emb x ∈ W := fun x ↦ by
    have hx := ht (Set.mem_range_self x)
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨y, hy, hxy⟩
    exact Opens.mem_iSup.mpr ⟨eFin.symm ⟨y, hy⟩, by simpa [B] using hxy⟩
  let ι : M → W := fun x ↦ ⟨D.emb x, h_range x⟩
  let ρ : W → M := fun y ↦ T.retract ⟨y.1, hW_sub y.2⟩
  have hι : ContMDiff (𝓡 d) (𝓡 N) ∞ ι := (ContMDiff.subtypeVal_comp_iff _ _).mp D.contMDiff_emb
  have hρ : ContMDiff (𝓡 N) (𝓡 d) ∞ ρ :=
    T.contMDiff_retract.comp (contMDiff_euclidOpen_of_val (fun y : W ↦ (⟨y.1, hW_sub y.2⟩ : T.nbhd)) fun _ ↦ rfl)
  have hρι : ∀ x : M, ρ (ι x) = x := fun x ↦ T.retract_apply_emb x
  have hW_bij := finite_convex_union_bijective N t.card B (fun i ↦ convex_ball _ _) k
  exact ⟨smoothDeRhamInt_bijective_of_retract ι hι ρ hρ hρι k hW_bij.1,
    realToSmoothSing_bijective_of_retract ι hι ρ hρ hρι k hW_bij.2⟩

/-- Integration of closed forms over smooth singular simplices is bijective on every compact
Hausdorff smooth `d`-manifold. -/
theorem smoothDeRhamInt_bijective_compact
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    Bijective (smoothDeRhamInt d M k) :=
  (compact_manifold_bijective_both d M k).1

/-- Restriction from real singular cohomology to smooth singular cohomology is bijective on every
compact Hausdorff smooth `d`-manifold. -/
theorem realToSmoothSing_bijective_compact
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    Bijective (realToSmoothSing d M k) :=
  (compact_manifold_bijective_both d M k).2

/-- Linear equivalence `H^k_{sing}(M; ℝ) ≃ₗ[ℝ] H^k_{sm}(M; ℝ)` for compact smooth manifolds. -/
def smoothSingEquiv
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] (k : ℕ) :
    RealSingularCohomology M k ≃ₗ[ℝ] SmoothSingularCohomology d M k :=
  LinearEquiv.ofBijective (realToSmoothSing d M k) (realToSmoothSing_bijective_compact d M k)

/-- The canonical de Rham integration homomorphism `H^k_{dR}(M) →ₗ[ℝ] H^k_{sing}(M; ℝ)`,
characterized by `realToSmoothSing d M k (deRhamIntegrationHom d M k x) = smoothDeRhamInt d M k x`. -/
def deRhamIntegrationHom
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (k : ℕ) :
    DeRhamCohomology (𝓡 d) M k →ₗ[ℝ] RealSingularCohomology M k :=
  (smoothSingEquiv d M k).symm.toLinearMap.comp (smoothDeRhamInt d M k)

/-- Characterization of `deRhamIntegrationHom` by integration over smooth singular simplices. -/
theorem realToSmoothSing_deRhamIntegrationHom
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (k : ℕ) (x : DeRhamCohomology (𝓡 d) M k) :
    realToSmoothSing d M k (deRhamIntegrationHom d M k x) = smoothDeRhamInt d M k x :=
  (smoothSingEquiv d M k).apply_symm_apply (smoothDeRhamInt d M k x)

/-- **de Rham's Theorem:** For every compact Hausdorff smooth boundaryless `d`-manifold `M` and
every degree `k`, the de Rham integration homomorphism `H^k_{dR}(M) →ₗ[ℝ] H^k_{sing}(M; ℝ)` is
bijective. -/
theorem deRham_theorem
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (k : ℕ) :
    Function.Bijective (deRhamIntegrationHom d M k) :=
  (smoothSingEquiv d M k).symm.bijective.comp (smoothDeRhamInt_bijective_compact d M k)

/-- The de Rham isomorphism `H^k_{dR}(M) ≃ₗ[ℝ] H^k_{sing}(M; ℝ)` for compact smooth boundaryless
manifolds. -/
def deRhamEquiv
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] (k : ℕ) :
    DeRhamCohomology (𝓡 d) M k ≃ₗ[ℝ] RealSingularCohomology M k :=
  LinearEquiv.ofBijective (deRhamIntegrationHom d M k) (deRham_theorem d M k)

end DeRhamMain

/-! ### 4. Concrete Non-Vacuous Witnesses (`S¹` and `ℝ⁰`) -/

section Witnesses

/-- Under the de Rham isomorphism, the angle 1-form class `[dθ]` maps to a nonzero class in
`H¹_{sing}(S¹; ℝ)`. -/
theorem deRhamIntegrationHom_angleFormSphere_ne_zero :
    deRhamIntegrationHom 1 (SmoothSphere 1) 1
      (deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere) ≠ 0 :=
  (map_ne_zero_iff (deRhamIntegrationHom 1 (SmoothSphere 1) 1)
    (deRham_theorem 1 (SmoothSphere 1) 1).1).mpr deRhamMk_angleFormSphere_ne_zero

/-- Concrete witness: first real singular cohomology of the circle `S¹` is nontrivial. -/
theorem smoothSphereOne_realSingular_nontrivial :
    Nontrivial (RealSingularCohomology (SmoothSphere 1) 1) :=
  ⟨⟨deRhamIntegrationHom 1 (SmoothSphere 1) 1
      (deRhamMk (𝓡 1) (SmoothSphere 1) angleFormSphere extDeriv_angleFormSphere),
    0, deRhamIntegrationHom_angleFormSphere_ne_zero⟩⟩

/-- Concrete witness: `H⁰_{dR}(ℝ⁰) ≃ₗ[ℝ] ℝ` via de Rham's theorem and `H⁰_{sing}(PUnit; ℝ) ≃ₗ[ℝ] ℝ`. -/
def deRham_point_zero : DeRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) 0 ≃ₗ[ℝ] ℝ :=
  let hPt : RealSingularCohomology (EuclideanSpace ℝ (Fin 0)) 0 ≃ₗ[ℝ] RealSingularCohomology PUnit 0 :=
    LinearEquiv.ofLinearMap
      (realSingularMap ⟨fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)), continuous_const⟩ 0)
      (realSingularMap ⟨fun _ ↦ PUnit.unit, continuous_const⟩ 0)
      (LinearMap.ext fun x ↦ realSingularMap_retract ⟨fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)), continuous_const⟩
            ⟨fun _ ↦ PUnit.unit, continuous_const⟩ (fun _ ↦ rfl) 0 x)
      (LinearMap.ext fun x ↦ realSingularMap_retract ⟨fun _ ↦ PUnit.unit, continuous_const⟩
            ⟨fun _ ↦ (0 : EuclideanSpace ℝ (Fin 0)), continuous_const⟩ (fun _ ↦ Subsingleton.elim _ _) 0 x)
  (deRhamEquiv 0 (EuclideanSpace ℝ (Fin 0)) 0).trans (hPt.trans realSingularCohomology_punit_zero)

/-- Concrete witness: higher de Rham cohomology of a point vanishes (`H^{k+1}_{dR}(ℝ⁰) = 0`). -/
theorem deRham_point_succ_subsingleton (k : ℕ) :
    Subsingleton (DeRhamCohomology (𝓡 0) (EuclideanSpace ℝ (Fin 0)) (k + 1)) := by
  have hpt := realSingularCohomology_punit_succ_subsingleton k
  have hinj : Injective (realSingularMap ⟨fun _ : PUnit ↦ (0 : EuclideanSpace ℝ (Fin 0)), continuous_const⟩ (k + 1)) :=
    Function.LeftInverse.injective (realSingularMap_retract
      ⟨fun _ : EuclideanSpace ℝ (Fin 0) ↦ PUnit.unit, continuous_const⟩
      ⟨fun _ : PUnit ↦ (0 : EuclideanSpace ℝ (Fin 0)), continuous_const⟩ (fun _ ↦ Subsingleton.elim _ _) (k + 1))
  have hsub : Subsingleton (RealSingularCohomology (EuclideanSpace ℝ (Fin 0)) (k + 1)) := hinj.subsingleton
  exact (deRham_theorem 0 (EuclideanSpace ℝ (Fin 0)) (k + 1)).1.subsingleton

end Witnesses

end SymmetryPhysics.Topology.GeometricBordism
