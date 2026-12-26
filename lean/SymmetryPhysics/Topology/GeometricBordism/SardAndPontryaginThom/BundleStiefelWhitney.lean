/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomIsomorphism

/-!
# Geometric Mod-2 Stiefel–Whitney Classes and the Whitney Product Formula

Defines the geometric Stiefel–Whitney classes `bundleSWClass r E i := Φ_i⁻¹(Sq^i U_E)` from the
mod-2 Thom isomorphism `thomCupEquiv` and relative Steenrod squares `relSq`, and proves:
- `bundleSWClass_zero`: `w_0(E) = 1`,
- `bundleSWClass_of_gt`: `w_i(E) = 0` for `i > r`,
- `bundleSWClass_top_eq_euler`: `w_r(E) = z^*(relToAbs U_E)`,
- `bundleSWClassGen_pullback`: naturality under pullback bundle morphisms,
- `bundleSWClass_whitney_product`: `w_n(E₁ ⊕ E₂) = ∑_{i+j=n} w_i(E₁) ⌣ w_j(E₂)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares

section StiefelWhitney

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

/-- Geometric Stiefel–Whitney class `w_i(E) := Φ_i⁻¹(Sq^i U_E) ∈ H^i(B; 𝔽₂)` (general fiber). -/
def bundleSWClassGen {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) (i : ℕ) :
    topCohomology B i :=
  (thomCupEquivGen (E := E) eF h0 i).symm
    (relCohomologyCast (topSSet (Bundle.TotalSpace F E))
      (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)) (Nat.add_comm r i)
      (relSq (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E))
        r i (thomClassGen (E := E) eF h0)))

/-- **Geometric Stiefel–Whitney class** `w_i(E) := Φ_i⁻¹(Sq^i U_E) ∈ H^i(B; 𝔽₂)`. -/
def bundleSWClass (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (i : ℕ) : topCohomology B i :=
  bundleSWClassGen (E := E) (eucEquivFin r) (eucEquivFin_nonzero r) i

lemma bundleSWClassGen_spec {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃ₜ (Fin r → ℝ)) (h0 : ∀ v, v ≠ 0 ↔ eF v ≠ 0) (i : ℕ) :
    thomCupMap F E i (thomClassGen (E := E) eF h0) (bundleSWClassGen (E := E) eF h0 i) =
      relCohomologyCast (topSSet (Bundle.TotalSpace F E))
        (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E)) (Nat.add_comm r i)
        (relSq (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex (Bundle.TotalSpace F E) (nonzeroSet F E))
          r i (thomClassGen (E := E) eF h0)) :=
  (thomCupEquivGen (E := E) eF h0 i).apply_symm_apply _

lemma bundleSWClass_spec (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] (i : ℕ) :
    thomCupMap (EuclideanSpace ℝ (Fin r)) E i (thomClass r E) (bundleSWClass r E i) =
      relCohomologyCast (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E))
        (subspaceSubcomplex (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E)) (Nat.add_comm r i)
        (relSq (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E))
          (subspaceSubcomplex (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E) (nonzeroSet _ E))
          r i (thomClass r E)) :=
  bundleSWClassGen_spec (E := E) (eucEquivFin r) (eucEquivFin_nonzero r) i

/-- `w_0(E) = 1`. -/
theorem bundleSWClass_zero (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :
    bundleSWClass r E 0 = cohomologyOne (topSSet B) := by
  apply (thomCupEquiv r E 0).injective
  change thomCupMap _ E 0 (thomClass r E) (bundleSWClass r E 0) = thomCupMap _ E 0 (thomClass r E) (cohomologyOne _)
  rw [bundleSWClass_spec, relSq_zero]
  change _ = cupRelRight _ _ (cohomologyOne _) (thomClass r E)
  rw [cupRelRight_one]

private lemma topRelCohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {k l : ℕ} (h : k = l)
    (z : topRelCohomology Y B k) :
    topRelCohomologyMap f hf l (relCohomologyCast (topSSet Y) (subspaceSubcomplex Y B) h z) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h (topRelCohomologyMap f hf k z) := by
  subst h; rfl

/-- `w_i(E) = 0` for all `i > r`. -/
theorem bundleSWClass_of_gt (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    {i : ℕ} (hi : r < i) :
    bundleSWClass r E i = 0 := by
  apply (thomCupEquiv r E i).injective
  rw [map_zero]; change thomCupMap _ E i (thomClass r E) (bundleSWClass r E i) = 0
  rw [bundleSWClass_spec, relSq_of_gt _ _ hi, map_zero]

/-- Continuous zero section `z : B → Bundle.TotalSpace F E`. -/
def zeroSection {B : Type} [TopologicalSpace B] (F : Type) (E : B → Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] : C(B, Bundle.TotalSpace F E) :=
  ⟨fun b => Bundle.TotalSpace.mk' F b 0, by
    rw [continuous_iff_continuousAt]; intro b₀
    rw [FiberBundle.continuousAt_totalSpace]; refine ⟨continuousAt_id, ?_⟩
    set t := trivializationAt F E b₀
    have hmem : ∀ᶠ b in 𝓝 b₀, b ∈ t.baseSet := t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E b₀)
    have h0 : ∀ b ∈ t.baseSet, (t (Bundle.TotalSpace.mk' F b (0 : E b))).2 = 0 := fun b hb => by
      have hlin : (t.linearMapAt ℝ b) (0 : E b) = (t (Bundle.TotalSpace.mk' F b 0)).2 := by
        rw [Bundle.Trivialization.linearMapAt_apply, if_pos hb]
      rw [← hlin, map_zero]
    exact continuousAt_const.congr (by filter_upwards [hmem] with b hb; exact (h0 b hb).symm)⟩

/-- Top Stiefel–Whitney class equals the mod-2 Euler class `z^* (relToAbs U_E)`. -/
theorem bundleSWClass_top_eq_euler (r : ℕ) (E : B → Type)
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E] :
    bundleSWClass r E r =
      Mod2CapProduct.cohomologyMap (topSSetMap (zeroSection (EuclideanSpace ℝ (Fin r)) E)) r
        (relToAbs (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E))
          (subspaceSubcomplex _ (nonzeroSet _ E)) r (thomClass r E)) := by
  let F := EuclideanSpace ℝ (Fin r)
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Bundle.TotalSpace F E))
      ((zeroSection F E).comp ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) :=
    { toFun := fun q => Bundle.TotalSpace.mk' F q.2.1 ((1 - (q.1 : ℝ)) • q.2.2)
      continuous_toFun := by
        rw [continuous_iff_continuousAt]; intro ⟨s₀, p₀⟩
        rw [FiberBundle.continuousAt_totalSpace]
        refine ⟨((FiberBundle.continuous_proj F E).comp continuous_snd).continuousAt, ?_⟩
        set t := trivializationAt F E p₀.1
        have hmem : ∀ᶠ q : unitInterval × Bundle.TotalSpace F E in 𝓝 (s₀, p₀), q.2.1 ∈ t.baseSet :=
          (((FiberBundle.continuous_proj F E).isOpen_preimage _ t.open_baseSet).preimage continuous_snd).mem_nhds
            (mem_baseSet_trivializationAt F E p₀.1)
        have ht_snd : ContinuousAt (fun q : unitInterval × Bundle.TotalSpace F E => (t q.2).2) (s₀, p₀) :=
          (((FiberBundle.continuousAt_totalSpace (F := F) (E := E) id).mp continuousAt_id).2).comp continuousAt_snd
        have hcont : ContinuousAt (fun q : unitInterval × Bundle.TotalSpace F E => (1 - (q.1 : ℝ)) • (t q.2).2) (s₀, p₀) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.smul ht_snd
        refine hcont.congr ?_
        filter_upwards [hmem] with ⟨s, p⟩ hp
        have h1 : (t.linearMapAt ℝ p.1) ((1 - (s : ℝ)) • p.2) = (t (Bundle.TotalSpace.mk' F p.1 ((1 - (s : ℝ)) • p.2))).2 := by
          rw [Bundle.Trivialization.linearMapAt_apply, if_pos hp]
        have h2 : (t.linearMapAt ℝ p.1) p.2 = (t p).2 := by
          rw [Bundle.Trivialization.linearMapAt_apply, if_pos hp]
        rw [← h1, map_smul, h2]
      map_zero_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))
      map_one_left := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (by simp [zeroSection])) }
  have hret : Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) r
      (Mod2CapProduct.cohomologyMap (topSSetMap (zeroSection F E)) r
        (relToAbs _ _ r (thomClass r E))) = relToAbs _ _ r (thomClass r E) := by
    rw [topCohomologyMap_comp_eq_t (h := (zeroSection F E).comp ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩)
      (fun _ => rfl), ← topCohomologyMap_eq_of_homotopy H r, topCohomologyMap_id_t (fun _ => rfl)]
  apply (thomCupEquiv r E r).injective
  change thomCupMap F E r (thomClass r E) (bundleSWClass r E r) =
    cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩) r _) (thomClass r E)
  rw [hret, bundleSWClass_spec, relSq_self_eq_cupRelRight]; rfl

/-- Naturality of `bundleSWClassGen` under any bundle morphism `φ` over `f` inducing homeomorphisms on fibers. -/
theorem bundleSWClassGen_pullback {B₁ B₂ : Type} [TopologicalSpace B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [CompactSpace B₂]
    {F₁ F₂ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B₁ → Type} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)] [∀ b, TopologicalSpace (E₁ b)]
    [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B₂ → Type} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)] [∀ b, TopologicalSpace (E₂ b)]
    [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {r : ℕ} (eF₁ : F₁ ≃ₜ (Fin r → ℝ)) (h0₁ : ∀ v, v ≠ 0 ↔ eF₁ v ≠ 0)
    (eF₂ : F₂ ≃ₜ (Fin r → ℝ)) (h0₂ : ∀ v, v ≠ 0 ↔ eF₂ v ≠ 0)
    (f : C(B₁, B₂)) (φ : C(Bundle.TotalSpace F₁ E₁, Bundle.TotalSpace F₂ E₂))
    (hproj : ∀ p, (φ p).1 = f p.1)
    (hfib : ∀ b : B₁, ∃ e : E₁ b ≃ₜ E₂ (f b), (∀ v, φ (Bundle.TotalSpace.mk' F₁ b v) = Bundle.TotalSpace.mk' F₂ (f b) (e v)) ∧ (∀ v, v ≠ 0 ↔ e v ≠ 0))
    (i : ℕ) :
    bundleSWClassGen (E := E₁) eF₁ h0₁ i =
      Mod2CapProduct.cohomologyMap (topSSetMap f) i (bundleSWClassGen (E := E₂) eF₂ h0₂ i) := by
  have hφ_nz : Set.MapsTo φ (nonzeroSet F₁ E₁) (nonzeroSet F₂ E₂) := fun ⟨b, v⟩ hv => by
    rcases hfib b with ⟨e, he, h0e⟩
    show (φ (Bundle.TotalSpace.mk' F₁ b v)).2 ≠ 0; rw [he v]; exact (h0e v).mp hv
  have hU : topRelCohomologyMap φ hφ_nz r (thomClassGen (E := E₂) eF₂ h0₂) = thomClassGen (E := E₁) eF₁ h0₁ := by
    refine thomClassGen_unique eF₁ h0₁ _ fun b => ?_
    rcases hfib b with ⟨e, he, h0e⟩
    have hcomp : fiberRestrict E₁ b (topRelCohomologyMap φ hφ_nz r (thomClassGen (E := E₂) eF₂ h0₂)) =
        topPairHomeomorphEquiv e h0e r (fiberRestrict E₂ (f b) (thomClassGen (E := E₂) eF₂ h0₂)) :=
      (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (h := (fiberIncl F₂ E₂ (f b)).comp ⟨e, e.continuous⟩)
          (hh := fun v hv => (h0e v).mp hv) (fun v => he v) r _).trans
        (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (hf := fun v hv => (h0e v).mp hv) (fun _ => rfl) r _).symm
    rw [hcomp]; intro h0
    exact thomClassGen_fiber_ne_zero eF₂ h0₂ (f b) ((topPairHomeomorphEquiv e h0e r).injective (h0.trans (map_zero _).symm))
  apply (thomCupEquivGen (E := E₁) eF₁ h0₁ i).injective
  change thomCupMap F₁ E₁ i (thomClassGen (E := E₁) eF₁ h0₁) (bundleSWClassGen (E := E₁) eF₁ h0₁ i) =
    cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F₁ E₁⟩) i
      (Mod2CapProduct.cohomologyMap (topSSetMap f) i (bundleSWClassGen (E := E₂) eF₂ h0₂ i))) (thomClassGen (E := E₁) eF₁ h0₁)
  rw [bundleSWClassGen_spec, ← hU, ← topRelCohomologyMap_relSq,
    ← topRelCohomologyMap_cast φ hφ_nz (Nat.add_comm r i), ← bundleSWClassGen_spec eF₂ h0₂ i]
  dsimp only [thomCupMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [topRelCohomologyMap_cupRelRight]
  exact congrArg (fun a => cupRelRight _ _ a (topRelCohomologyMap φ hφ_nz r (thomClassGen (E := E₂) eF₂ h0₂)))
    ((topCohomologyMap_comp_eq_t (h := f.comp ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F₁ E₁⟩)
      (fun p => hproj p) i _).trans (topCohomologyMap_comp_eq_t (fun _ => rfl) i _).symm)

private lemma thomClass_prod_eq {r₁ r₂ : ℕ}
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁)) E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₁)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₁)) E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₂)) E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₂)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₂)) E₂]
    (eF₁₂ : EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂) ≃ₜ (Fin (r₁ + r₂) → ℝ))
    (h0₁₂ : ∀ v, v ≠ 0 ↔ eF₁₂ v ≠ 0)
    (pr₁ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁)) E₁))
    (pr₂ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₂)) E₂))
    (hpr₁_eq : ∀ p, pr₁ p = Bundle.TotalSpace.mk' _ p.1 p.2.1)
    (hpr₂_eq : ∀ p, pr₂ p = Bundle.TotalSpace.mk' _ p.1 p.2.2)
    {P Q : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b))}
    (hP : IsOpen P) (hQ : IsOpen Q)
    (hpr₁ : Set.MapsTo pr₁ P (nonzeroSet _ E₁)) (hpr₂ : Set.MapsTo pr₂ Q (nonzeroSet _ E₂))
    (hP_def : ∀ p, p ∈ P ↔ p.2.1 ≠ 0) (hQ_def : ∀ p, p ∈ Q ↔ p.2.2 ≠ 0)
    (hPQ : P ∪ Q = nonzeroSet (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b)) :
    relCohomologySubCast (congrArg (subspaceSubcomplex _) hPQ) (r₁ + r₂)
      (openRelCup hP hQ
        (topRelCohomologyMap pr₁ hpr₁ r₁ (thomClass r₁ E₁))
        (topRelCohomologyMap pr₂ hpr₂ r₂ (thomClass r₂ E₂))) =
      thomClassGen (E := fun b => E₁ b × E₂ b) eF₁₂ h0₁₂ := by
  let F₁ := EuclideanSpace ℝ (Fin r₁); let F₂ := EuclideanSpace ℝ (Fin r₂); let E₁₂ : B → Type := fun b => E₁ b × E₂ b
  let u₁ := topRelCohomologyMap pr₁ hpr₁ r₁ (thomClass r₁ E₁)
  let u₂ := topRelCohomologyMap pr₂ hpr₂ r₂ (thomClass r₂ E₂)
  refine thomClassGen_unique eF₁₂ h0₁₂ _ fun b => ?_
  let t₁ := trivializationAt F₁ E₁ b; let t₂ := trivializationAt F₂ E₂ b
  let c₁ : (Fin r₁ → ℝ) ≃ₜ E₁ b := (eucEquivFin r₁).symm.trans (t₁.continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F₁ E₁ b)).symm.toHomeomorph
  let c₂ : (Fin r₂ → ℝ) ≃ₜ E₂ b := (eucEquivFin r₂).symm.trans (t₂.continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F₂ E₂ b)).symm.toHomeomorph
  have hc₁ : ∀ v, v ∈ finNonzero r₁ ↔ c₁ v ∈ ({w | w ≠ 0} : Set (E₁ b)) := fun v => by
    change v ≠ 0 ↔ (t₁.continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F₁ E₁ b)).symm ((eucEquivFin r₁).symm v) ≠ 0
    rw [ne_eq, ne_eq, (t₁.continuousLinearEquivAt ℝ b _).symm.map_eq_zero_iff, ← ne_eq, ← ne_eq, eucEquivFin_nonzero, (eucEquivFin r₁).apply_symm_apply]
  have hc₂ : ∀ v, v ∈ finNonzero r₂ ↔ c₂ v ∈ ({w | w ≠ 0} : Set (E₂ b)) := fun v => by
    change v ≠ 0 ↔ (t₂.continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F₂ E₂ b)).symm ((eucEquivFin r₂).symm v) ≠ 0
    rw [ne_eq, ne_eq, (t₂.continuousLinearEquivAt ℝ b _).symm.map_eq_zero_iff, ← ne_eq, ← ne_eq, eucEquivFin_nonzero, (eucEquivFin r₂).apply_symm_apply]
  let c₁₂ : (Fin r₁ → ℝ) × (Fin r₂ → ℝ) ≃ₜ E₁ b × E₂ b := c₁.prodCongr c₂
  have hc₁₂ : ∀ p, p ∈ (finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂) ↔ c₁₂ p ∈ ({w | w ≠ 0} : Set (E₁ b × E₂ b)) := fun ⟨v₁, v₂⟩ => by
    simp [c₁₂, hc₁, hc₂, Prod.ext_iff]; tauto
  intro h0
  have h1 := congrArg (topPairHomeomorphEquiv c₁₂ hc₁₂ (r₁ + r₂)) h0; rw [map_zero] at h1
  let ψ : C((Fin r₁ → ℝ) × (Fin r₂ → ℝ), Bundle.TotalSpace (F₁ × F₂) E₁₂) := (fiberIncl (F₁ × F₂) E₁₂ b).comp ⟨c₁₂, c₁₂.continuous⟩
  have hψP : Set.MapsTo ψ (finNonzero r₁ ×ˢ Set.univ) P := fun p hp => (hP_def _).mpr ((hc₁ p.1).mp (Set.mem_prod.mp hp).1)
  have hψQ : Set.MapsTo ψ (Set.univ ×ˢ finNonzero r₂) Q := fun p hp => (hQ_def _).mpr ((hc₂ p.2).mp (Set.mem_prod.mp hp).2)
  have hnat := openRelCup_natural ((isOpen_finNonzero r₁).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero r₂)) hP hQ ψ hψP hψQ u₁ u₂
  have hsub : topPairHomeomorphEquiv c₁₂ hc₁₂ (r₁ + r₂) (fiberRestrict E₁₂ b
      (relCohomologySubCast (congrArg (subspaceSubcomplex _) hPQ) (r₁ + r₂) (openRelCup hP hQ u₁ u₂))) =
      topRelCohomologyMap ψ (Set.MapsTo.union_union hψP hψQ) (r₁ + r₂) (openRelCup hP hQ u₁ u₂) := by
    have aux : ∀ {A₁ A₂ : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂)} (hA : A₁ = A₂)
        (hf1 : Set.MapsTo ψ ((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂)) A₁)
        (hf2 : Set.MapsTo ψ ((finNonzero r₁ ×ˢ Set.univ) ∪ (Set.univ ×ˢ finNonzero r₂)) A₂)
        (z : topRelCohomology _ A₁ (r₁ + r₂)),
        topRelCohomologyMap ψ hf2 (r₁ + r₂) (relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) (r₁ + r₂) z) =
          topRelCohomologyMap ψ hf1 (r₁ + r₂) z := by rintro _ _ rfl _ _ _; rfl
    exact (topRelCohomologyMap_comp_eq_t (h := ψ) (hf := fun p hp => (hc₁₂ p).mp hp) (hh := fun p hp => (hc₁₂ p).mp hp) (fun _ => rfl) (r₁ + r₂) _).trans (aux hPQ _ _ _)
  rw [hsub, hnat] at h1
  have hu1_eq : topRelCohomologyMap ψ hψP r₁ u₁ = topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r₁ (finRealThomClass r₁) := by
    have hc1 : topPairHomeomorphEquiv c₁ hc₁ r₁ (fiberRestrict E₁ b (thomClass r₁ E₁)) = finRealThomClass r₁ :=
      finRealThomClass_unique r₁ _ fun h => thomClassGen_fiber_ne_zero _ _ b ((topPairHomeomorphEquiv c₁ hc₁ r₁).injective (h.trans (map_zero _).symm))
    rw [← hc1]; dsimp only [u₁]
    refine Quotient.inductionOn' (thomClass r₁ E₁) fun α => congrArg (relCohomologyMk _ _ r₁) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of (Bundle.TotalSpace F₁ E₁)).toSSetObjEquiv _).injective (ContinuousMap.ext fun s => hpr₁_eq _))))
  have hu2_eq : topRelCohomologyMap ψ hψQ r₂ u₂ = topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r₂ (finRealThomClass r₂) := by
    have hc2 : topPairHomeomorphEquiv c₂ hc₂ r₂ (fiberRestrict E₂ b (thomClass r₂ E₂)) = finRealThomClass r₂ :=
      finRealThomClass_unique r₂ _ fun h => thomClassGen_fiber_ne_zero _ _ b ((topPairHomeomorphEquiv c₂ hc₂ r₂).injective (h.trans (map_zero _).symm))
    rw [← hc2]; dsimp only [u₂]
    refine Quotient.inductionOn' (thomClass r₂ E₂) fun α => congrArg (relCohomologyMk _ _ r₂) (Subtype.ext (funext fun σ =>
      congrArg α.1 (((TopCat.of (Bundle.TotalSpace F₂ E₂)).toSSetObjEquiv _).injective (ContinuousMap.ext fun s => hpr₂_eq _))))
  rw [hu1_eq, hu2_eq, ← finRealThomClass_prod r₁ r₂] at h1
  exact finRealThomClass_ne_zero (r₁ + r₂) ((topPairHomeomorphEquiv (finAddHomeomorph r₁ r₂) (finAddHomeomorph_nonzero r₁ r₂) (r₁ + r₂)).injective (h1.trans (map_zero _).symm))

/-- **Whitney Product Formula** for geometric Stiefel–Whitney classes of Euclidean vector bundles:
`w_n(E₃) = ∑_{i+j=n} w_i(E₁) ⌣ w_j(E₂)` whenever `E₃ ≅ E₁ ×ᵇ E₂` over compact `B`. -/
theorem bundleSWClass_whitney_product {r₁ r₂ : ℕ}
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁)) E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₁)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₁)) E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₂)) E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r₂)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r₂)) E₂]
    (E₃ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃)]
    [∀ b, TopologicalSpace (E₃ b)] [∀ b, AddCommGroup (E₃ b)] [∀ b, Module ℝ (E₃ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃] [VectorBundle ℝ (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃]
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r₁ + r₂))) E₃,
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin r₁) × EuclideanSpace ℝ (Fin r₂)) (fun b => E₁ b × E₂ b)))
    (hproj : ∀ p, (φ p).1 = p.1)
    (hfib : ∀ b : B, ∃ e : E₃ b ≃ₜ E₁ b × E₂ b,
      (∀ v, φ (Bundle.TotalSpace.mk' _ b v) = Bundle.TotalSpace.mk' _ b (e v)) ∧ (∀ v, v ≠ 0 ↔ e v ≠ 0))
    (n : ℕ) :
    bundleSWClass (r₁ + r₂) E₃ n =
      ∑ i : Fin (n + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
        (cup (topSSet B) (bundleSWClass r₁ E₁ i.val) (bundleSWClass r₂ E₂ (n - i.val))) := by
  let F₁ := EuclideanSpace ℝ (Fin r₁); let F₂ := EuclideanSpace ℝ (Fin r₂)
  let E₁₂ : B → Type := fun b => E₁ b × E₂ b
  let eF₁₂ : F₁ × F₂ ≃ₜ (Fin (r₁ + r₂) → ℝ) := ((eucEquivFin r₁).prodCongr (eucEquivFin r₂)).trans (finAddHomeomorph r₁ r₂)
  have h0₁₂ : ∀ v : F₁ × F₂, v ≠ 0 ↔ eF₁₂ v ≠ 0 := fun ⟨v₁, v₂⟩ => by
    have h := finAddHomeomorph_nonzero r₁ r₂ (eucEquivFin r₁ v₁, eucEquivFin r₂ v₂)
    simp only [finNonzero, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, Set.mem_ofPred_eq,
      ← eucEquivFin_nonzero] at h
    exact (show (v₁, v₂) ≠ 0 ↔ v₁ ≠ 0 ∨ v₂ ≠ 0 by simp [Prod.ext_iff]; tauto).trans h
  rw [show bundleSWClass (r₁ + r₂) E₃ n = bundleSWClassGen (E := E₁₂) eF₁₂ h0₁₂ n from
    (bundleSWClassGen_pullback (eucEquivFin (r₁ + r₂)) (eucEquivFin_nonzero _) eF₁₂ h0₁₂ (ContinuousMap.id B) φ hproj hfib n).trans
      (topCohomologyMap_id_t (fun _ => rfl) n _)]
  let pr₁ : C(Bundle.TotalSpace (F₁ × F₂) E₁₂, Bundle.TotalSpace F₁ E₁) :=
    ⟨fun p => Bundle.TotalSpace.mk' F₁ p.1 p.2.1, continuous_fst.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩
  let pr₂ : C(Bundle.TotalSpace (F₁ × F₂) E₁₂, Bundle.TotalSpace F₂ E₂) :=
    ⟨fun p => Bundle.TotalSpace.mk' F₂ p.1 p.2.2, continuous_snd.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩
  let P : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂) := pr₁ ⁻¹' nonzeroSet F₁ E₁
  let Q : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂) := pr₂ ⁻¹' nonzeroSet F₂ E₂
  have hP : IsOpen P := isOpen_nonzeroSet.preimage pr₁.continuous
  have hQ : IsOpen Q := isOpen_nonzeroSet.preimage pr₂.continuous
  have hPQ : P ∪ Q = nonzeroSet (F₁ × F₂) E₁₂ := by
    ext ⟨b, ⟨v₁, v₂⟩⟩; change v₁ ≠ 0 ∨ v₂ ≠ 0 ↔ (v₁, v₂) ≠ 0; simp [Prod.ext_iff]; tauto
  have hpr₁ : Set.MapsTo pr₁ P (nonzeroSet F₁ E₁) := fun _ h => Set.mem_preimage.mp h
  have hpr₂ : Set.MapsTo pr₂ Q (nonzeroSet F₂ E₂) := fun _ h => Set.mem_preimage.mp h
  let u₁ := topRelCohomologyMap pr₁ hpr₁ r₁ (thomClass r₁ E₁)
  let u₂ := topRelCohomologyMap pr₂ hpr₂ r₂ (thomClass r₂ E₂)
  have hU_prod : relCohomologySubCast (congrArg (subspaceSubcomplex _) hPQ) (r₁ + r₂) (openRelCup hP hQ u₁ u₂) =
      thomClassGen (E := E₁₂) eF₁₂ h0₁₂ :=
    thomClass_prod_eq E₁ E₂ eF₁₂ h0₁₂ pr₁ pr₂ (fun _ => rfl) (fun _ => rfl) hP hQ hpr₁ hpr₂ (fun _ => Iff.rfl) (fun _ => Iff.rfl) hPQ
  apply (thomCupEquivGen (E := E₁₂) eF₁₂ h0₁₂ n).injective
  change thomCupMap (F₁ × F₂) E₁₂ n (thomClassGen (E := E₁₂) eF₁₂ h0₁₂) (bundleSWClassGen (E := E₁₂) eF₁₂ h0₁₂ n) =
    thomCupMap (F₁ × F₂) E₁₂ n (thomClassGen (E := E₁₂) eF₁₂ h0₁₂) _
  rw [bundleSWClassGen_spec, ← hU_prod, map_sum]
  have hsub_sq : ∀ {A₁ A₂ : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂)} (hA : A₁ = A₂) (k d : ℕ) (z : topRelCohomology _ A₁ k),
      relSq (topSSet _) (subspaceSubcomplex _ A₂) k d (relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) k z) =
        relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) (k + d) (relSq (topSSet _) (subspaceSubcomplex _ A₁) k d z) := by
    rintro _ _ rfl _ _ _; rfl
  have hsub_cast : ∀ {A₁ A₂ : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂)} (hA : A₁ = A₂) {k l : ℕ} (hk : k = l) (z : topRelCohomology _ A₁ k),
      relCohomologyCast (topSSet _) (subspaceSubcomplex _ A₂) hk (relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) k z) =
        relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) l (relCohomologyCast (topSSet _) (subspaceSubcomplex _ A₁) hk z) := by
    rintro _ _ rfl _ _ rfl _; rfl
  have hsub_cup : ∀ {A₁ A₂ : Set (Bundle.TotalSpace (F₁ × F₂) E₁₂)} (hA : A₁ = A₂) {k l : ℕ}
      (a : topCohomology _ k) (z : topRelCohomology _ A₁ l),
      cupRelRight (topSSet _) (subspaceSubcomplex _ A₂) a (relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) l z) =
        relCohomologySubCast (congrArg (subspaceSubcomplex _) hA) (k + l) (cupRelRight (topSSet _) (subspaceSubcomplex _ A₁) a z) := by
    rintro _ _ rfl _ _ _ _; rfl
  rw [hsub_sq hPQ, relSq_openRelCup_cartan, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsub_cast hPQ]
  have hi1 : relSq (topSSet _) (subspaceSubcomplex _ P) r₁ i.val u₁ =
      relCohomologyCast (topSSet _) (subspaceSubcomplex _ P) (Nat.add_comm i.val r₁)
        (cupRelRight (topSSet _) (subspaceSubcomplex _ P)
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj (F₁ × F₂) E₁₂⟩) i.val (bundleSWClass r₁ E₁ i.val)) u₁) := by
    dsimp only [u₁]
    rw [← topRelCohomologyMap_relSq, show relSq _ _ r₁ i.val (thomClass r₁ E₁) =
      relCohomologyCast _ _ (Nat.add_comm i.val r₁) (thomCupMap F₁ E₁ i.val (thomClass r₁ E₁) (bundleSWClass r₁ E₁ i.val)) from by
        rw [bundleSWClass_spec, relCohomologyCast_cancel],
      topRelCohomologyMap_cast]
    congr 1; dsimp only [thomCupMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [topRelCohomologyMap_cupRelRight]; congr 2; exact topCohomologyMap_comp_eq_t (fun _ => rfl) i.val _
  have hi2 : relSq (topSSet _) (subspaceSubcomplex _ Q) r₂ (n - i.val) u₂ =
      relCohomologyCast (topSSet _) (subspaceSubcomplex _ Q) (Nat.add_comm (n - i.val) r₂)
        (cupRelRight (topSSet _) (subspaceSubcomplex _ Q)
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj (F₁ × F₂) E₁₂⟩) (n - i.val) (bundleSWClass r₂ E₂ (n - i.val))) u₂) := by
    dsimp only [u₂]
    rw [← topRelCohomologyMap_relSq, show relSq _ _ r₂ (n - i.val) (thomClass r₂ E₂) =
      relCohomologyCast _ _ (Nat.add_comm (n - i.val) r₂) (thomCupMap F₂ E₂ (n - i.val) (thomClass r₂ E₂) (bundleSWClass r₂ E₂ (n - i.val))) from by
        rw [bundleSWClass_spec, relCohomologyCast_cancel],
      topRelCohomologyMap_cast]
    congr 1; dsimp only [thomCupMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [topRelCohomologyMap_cupRelRight]; congr 2; exact topCohomologyMap_comp_eq_t (fun _ => rfl) (n - i.val) _
  have hcast_orc : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (x : topRelCohomology _ P a₁) (y : topRelCohomology _ Q b₁),
      openRelCup hP hQ (relCohomologyCast _ _ ha x) (relCohomologyCast _ _ hb y) =
        relCohomologyCast _ _ (congrArg₂ (· + ·) ha hb) (openRelCup hP hQ x y) := by rintro _ _ _ _ rfl rfl _ _; rfl
  have hcast_comp : ∀ {k l m : ℕ} (h1 : k = l) (h2 : l = m) (z : topRelCohomology _ (P ∪ Q) k),
      relCohomologyCast _ _ h2 (relCohomologyCast _ _ h1 z) = relCohomologyCast _ _ (h1.trans h2) z := by rintro _ _ _ rfl rfl _; rfl
  have hcast_cup : ∀ {k l : ℕ} (hk : k = l) (a : topCohomology _ k) (z : topRelCohomology _ (P ∪ Q) (r₁ + r₂)),
      cupRelRight (topSSet _) (subspaceSubcomplex _ (P ∪ Q)) (topCohomologyCast hk a) z =
        relCohomologyCast _ _ (congrArg (· + (r₁ + r₂)) hk) (cupRelRight _ _ a z) := by rintro _ _ rfl _ _; rfl
  rw [hi1, hi2, hcast_orc, openRelCup_cupRelRight_both, hcast_comp, hcast_comp, hcast_comp,
    show thomCupMap (F₁ × F₂) E₁₂ n (relCohomologySubCast (congrArg (subspaceSubcomplex _) hPQ) (r₁ + r₂) (openRelCup hP hQ u₁ u₂)) _ =
      relCohomologySubCast (congrArg (subspaceSubcomplex _) hPQ) (n + (r₁ + r₂))
        (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj (F₁ × F₂) E₁₂⟩) n _) (openRelCup hP hQ u₁ u₂)) from
      hsub_cup hPQ _ _]
  congr 1; rw [topCohomologyCast_natural, hcast_cup, topCohomologyMap_cup_t]

end StiefelWhitney

/-- Non-vacuous sanity check: on the trivial rank-`r` bundle over `PUnit`, `w_0 = 1` and
`w_{r+1} = 0`. -/
theorem bundleSWClass_punit_sanity (r : ℕ) :
    bundleSWClass r (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) 0 = cohomologyOne (topSSet PUnit.{1}) ∧
    bundleSWClass r (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin r))) (r + 1) = 0 :=
  ⟨bundleSWClass_zero r _, bundleSWClass_of_gt r _ (Nat.lt_succ_self r)⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
