/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreE1

/-!
# `d_1` Differential and `E_2` Identification for the Integral Simplicial Serre Spectral Sequence

Establishes the explicit `d^1` formula for `serreIntChainComplex p` and the general `E^1 ≃ K`
chain-complex upgrade to `E^2 ≃ H_*(K)`:

1. **Pullback face-boundary projection (`pullbackHorn`, `facePullbackToBoundary`,
   `facePullbackRelProj`, `facePullbackRelProj_fiberwise_comm`):** relative homology face-boundary
   maps for `simplexPullback p b` and compatibility with fiberwise maps to `Δ[r] ⊗ F`.
2. **`d^1` formula (`intRelHomologyCongr`, `serreIntE1Equiv_d1`):** under `serreIntE1Equiv`,
   `d^1` on a summand `b : B.nonDegenerate (r + 1)` projects onto `c : B.nonDegenerate r` as
   `∑_{i : B.δ i b = c} facePullbackRelProj p b i`.
3. **`E^2` identification (`e2_equiv_homology_of_e1_iso`):** any chain-complex isomorphism
   `C.E 1 r q ≃ₗ[ℤ] K.C r` intertwining `d^1` with `K.d` induces `C.E 2 r q ≃ₗ[ℤ] K.Homology r`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Pullback Face-Boundary Projection -/

/-- Pullback of the horn `Λ[r+1, i]` along `simplexPullbackProj p b`. -/
def pullbackHorn {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) :
    (simplexPullback p b).Subcomplex :=
  (SSet.horn (r + 1) i).preimage (simplexPullbackProj p b)

lemma pullbackHorn_le_boundary {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) :
    pullbackHorn p b i ≤ pullbackBoundary p b :=
  fun _ _ hx => horn_le_boundary r i _ hx

/-- Inclusion of `simplexPullback p (B.δ i b)` into `pullbackBoundary p b`. -/
def facePullbackToBoundary {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) :
    simplexPullback p (B.δ i b) ⟶ (pullbackBoundary p b : SSet.{0}) where
  app q := TypeCat.ofHom fun x => ⟨(facePullbackIncl p b i).app q x, by
    obtain ⟨⟨m⟩⟩ := q; change ((facePullbackIncl p b i).app (op ⦋m⦌) x).1.2 ∈ (SSet.boundary (r + 1)).obj (op ⦋m⦌)
    rw [SSet.mem_boundary_iff_notMem_range]; exact ⟨i, fun ⟨k, hk⟩ => Fin.succAbove_ne i (x.1.2 k) hk⟩⟩
  naturality _ _ _ := rfl

lemma facePullbackToBoundary_bd {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) :
    ∀ m (x : (simplexPullback p (B.δ i b)).obj m), x ∈ (pullbackBoundary p (B.δ i b)).obj m →
      (facePullbackToBoundary p b i).app m x ∈ ((pullbackHorn p b i).preimage (pullbackBoundary p b).ι).obj m := by
  rintro ⟨⟨m⟩⟩ x hx; change x.1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌) at hx
  change ((facePullbackIncl p b i).app (op ⦋m⦌) x).1.2 ∈ (SSet.horn (r + 1) i).obj (op ⦋m⦌)
  rw [SSet.mem_boundary_iff_notMem_range] at hx; rw [SSet.mem_horn_iff_notMem_range]
  rcases hx with ⟨j, hj⟩; exact ⟨i.succAbove j, Fin.succAbove_ne i j, fun ⟨k, hk⟩ => hj ⟨k, Fin.succAbove_right_injective hk⟩⟩

lemma facePullbackToBoundary_inj {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) : Function.Injective ((facePullbackToBoundary p b i).app (op ⦋m⦌)) := fun _ _ h =>
  Subtype.ext (Prod.ext (congrArg (fun y => y.1.1.1) h)
    (SSet.stdSimplex.ext _ _ fun a => Fin.succAbove_right_injective (congrArg (fun y => y.1.1.2 a) h)))

private lemma facePullback_hits_iff {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) (τ : (pullbackBoundary p b : SSet.{0}) _⦋m⦌) :
    (∃ σ : (simplexPullback p (B.δ i b)) _⦋m⦌, (facePullbackToBoundary p b i).app (op ⦋m⦌) σ = τ) ↔
      i ∉ Set.range (fun a : Fin (m + 1) => τ.1.1.2 a) := by
  constructor
  · rintro ⟨σ, rfl⟩ ⟨a, ha⟩; exact Fin.succAbove_ne i (σ.1.2 a) ha
  · intro hni
    have hne : ∀ a : Fin (m + 1), τ.1.1.2 a ≠ i := fun a ha => hni ⟨a, ha⟩
    let θ : Δ[r] _⦋m⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun a => (Fin.exists_succAbove_eq (hne a)).choose, fun a b hab =>
        Fin.succAbove_le_succAbove_iff.mp (by
          rw [(Fin.exists_succAbove_eq (hne a)).choose_spec, (Fin.exists_succAbove_eq (hne b)).choose_spec]
          exact SSet.stdSimplex.monotone_apply τ.1.1.2 hab)⟩)
    have hθ : (SSet.stdSimplex.δ i).app (op ⦋m⦌) θ = τ.1.1.2 :=
      SSet.stdSimplex.ext _ _ fun a => (Fin.exists_succAbove_eq (hne a)).choose_spec
    have hfib : p.app (op ⦋m⦌) τ.1.1.1 = B.map (SSet.stdSimplex.objEquiv θ).op (B.δ i b) := by
      have hcomp : SSet.stdSimplex.objEquiv θ ≫ SimplexCategory.δ i = SSet.stdSimplex.objEquiv τ.1.1.2 := by
        ext a; exact congrArg Fin.val (Fin.exists_succAbove_eq (hne a)).choose_spec
      rw [τ.1.2, ← hcomp, op_comp, B.map_comp]; rfl
    exact ⟨⟨(τ.1.1.1, θ), hfib⟩, Subtype.ext (Subtype.ext (Prod.ext rfl hθ))⟩

/-- Excision isomorphism `(simplexPullback p (B.δ i b), ∂) ≃ (pullbackBoundary p b, pullbackHorn p b i)`. -/
def facePullbackToBoundaryRelEquiv {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (n : ℕ) :
    IntRelHomology (simplexPullback p (B.δ i b)) (pullbackBoundary p (B.δ i b)) n ≃ₗ[ℤ]
      IntRelHomology (pullbackBoundary p b : SSet.{0}) ((pullbackHorn p b i).preimage (pullbackBoundary p b).ι) n :=
  intRelHomologyEquivOfComplBij (facePullbackToBoundary p b i) (facePullbackToBoundary_bd p b i)
    (fun k x hx hmem => hx <| by
      change x.1.2 ∈ (SSet.boundary r).obj (op ⦋k⦌); rw [SSet.mem_boundary_iff_notMem_range]
      change ((facePullbackIncl p b i).app (op ⦋k⦌) x).1.2 ∈ (SSet.horn (r + 1) i).obj (op ⦋k⦌) at hmem
      rw [SSet.mem_horn_iff_notMem_range] at hmem; rcases hmem with ⟨j, hji, hj⟩
      rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
      exact ⟨j', fun ⟨a, ha⟩ => hj ⟨a, congrArg i.succAbove ha⟩⟩)
    (fun k _ _ _ _ h => facePullbackToBoundary_inj p b i k h)
    (fun k τ hτ => by
      have hni : i ∉ Set.range (fun a : Fin (k + 1) => τ.1.1.2 a) := fun hi => by
        rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
        have hji : j ≠ i := fun h => hj (h ▸ hi)
        exact hτ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hji, hj⟩)
      obtain ⟨σ, hσeq⟩ := (facePullback_hits_iff p b i k τ).mpr hni
      exact ⟨σ, fun hσ => hτ (hσeq ▸ facePullbackToBoundary_bd p b i (op ⦋k⦌) σ hσ), hσeq⟩) n

/-- Face-boundary projection `H_{n+1}(simplexPullback p b, ∂) →ₗ[ℤ] H_n(simplexPullback p (B.δ i b), ∂)`. -/
def facePullbackRelProj {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) (n : ℕ) :
    IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (n + 1) →ₗ[ℤ]
      IntRelHomology (simplexPullback p (B.δ i b)) (pullbackBoundary p (B.δ i b)) n :=
  (facePullbackToBoundaryRelEquiv p b i n).symm.toLinearMap.comp
    (intTripleConnect (simplexPullback p b) (pullbackBoundary p b) (pullbackHorn p b i)
      (pullbackHorn_le_boundary p b i) n)

/-- Fiberwise compatibility between `facePullbackRelProj` and `simplexFaceProj`. -/
lemma facePullbackRelProj_fiberwise_comm {E B F : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (q : ℕ) (ψ : simplexPullback p b ⟶ Δ[r + 1] ⊗ F)
    (hψ : ψ ≫ fst Δ[r + 1] F = simplexPullbackProj p b)
    (ψ_i : simplexPullback p (B.δ i b) ⟶ Δ[r] ⊗ F)
    (hψ_i : ψ_i ≫ fst Δ[r] F = simplexPullbackProj p (B.δ i b))
    (hcomm : facePullbackIncl p b i ≫ ψ = ψ_i ≫ faceProd r i F)
    (x : IntRelHomology (simplexPullback p b) (pullbackBoundary p b) (q + (r + 1))) :
    simplexFaceProj r i q F (intRelHomologyMap ψ (fun m σ hσ => by
      change (ψ.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m
      have h1 : (ψ.app m σ).1 = σ.1.2 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) σ; exact h
      rw [h1]; exact hσ) (q + (r + 1)) x) =
      intRelHomologyMap ψ_i (fun m σ hσ => by
        change (ψ_i.app m σ).1 ∈ (SSet.boundary r).obj m
        have h1 : (ψ_i.app m σ).1 = σ.1.2 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψ_i m) σ; exact h
        rw [h1]; exact hσ) (q + r) (facePullbackRelProj p b i (q + r) x) := by
  have hψ1 : ∀ m (σ : (simplexPullback p b).obj m), (ψ.app m σ).1 = σ.1.2 := fun m σ => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) σ; exact h
  have hψi1 : ∀ m (σ : (simplexPullback p (B.δ i b)).obj m), (ψ_i.app m σ).1 = σ.1.2 := fun m σ => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψ_i m) σ; exact h
  have hbd : ∀ m (σ : (simplexPullback p b).obj m), σ ∈ (pullbackBoundary p b).obj m →
      ψ.app m σ ∈ (prodSubcomplex (SSet.boundary (r + 1)) F).obj m := fun m σ hσ => by
    change (ψ.app m σ).1 ∈ (SSet.boundary (r + 1)).obj m; rw [hψ1]; exact hσ
  have hbd_i : ∀ m (σ : (simplexPullback p (B.δ i b)).obj m), σ ∈ (pullbackBoundary p (B.δ i b)).obj m →
      ψ_i.app m σ ∈ (prodSubcomplex (SSet.boundary r) F).obj m := fun m σ hσ => by
    change (ψ_i.app m σ).1 ∈ (SSet.boundary r).obj m; rw [hψi1]; exact hσ
  have hhorn : ∀ m (σ : (simplexPullback p b).obj m), σ ∈ (pullbackHorn p b i).obj m →
      ψ.app m σ ∈ (prodSubcomplex (SSet.horn (r + 1) i) F).obj m := fun m σ hσ => by
    change (ψ.app m σ).1 ∈ (SSet.horn (r + 1) i).obj m; rw [hψ1]; exact hσ
  have hsq : facePullbackToBoundary p b i ≫ intSubRestrictHom ψ hbd = ψ_i ≫ faceToBoundaryProd r i F := by
    apply NatTrans.ext; funext m; ext u; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomm m) u
  apply (faceToBoundaryRelEquiv r i F (q + r)).injective
  change (faceToBoundaryRelEquiv r i F (q + r)) ((faceToBoundaryRelEquiv r i F (q + r)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  have hnat := intTripleConnect_natural (A₁ := pullbackBoundary p b) (B₁ := pullbackHorn p b i)
    (A₂ := prodSubcomplex (SSet.boundary (r + 1)) F) (B₂ := prodSubcomplex (SSet.horn (r + 1) i) F)
    ψ (pullbackHorn_le_boundary p b i) (fun _ _ h => horn_le_boundary r i _ h) hbd hhorn (q + r) x
  have h2 : ∀ y : IntRelHomology (simplexPullback p (B.δ i b)) (pullbackBoundary p (B.δ i b)) (q + r),
      intRelHomologyMap (intSubRestrictHom ψ hbd) (fun m σ hσ => hhorn m σ.1 hσ) (q + r)
        (facePullbackToBoundaryRelEquiv p b i (q + r) y) =
      faceToBoundaryRelEquiv r i F (q + r) (intRelHomologyMap ψ_i hbd_i (q + r) y) := fun y =>
    Quotient.inductionOn' y fun c => congrArg (intRelHomologyMk _ _ (q + r)) (Subtype.ext <| by
      change intChainMap (intSubRestrictHom ψ hbd) (q + r) (intChainMap (facePullbackToBoundary p b i) (q + r) c.1) =
        intChainMap (faceToBoundaryProd r i F) (q + r) (intChainMap ψ_i (q + r) c.1)
      rw [← intChainMap_comp, ← intChainMap_comp, hsq])
  exact hnat.symm.trans (by
    have hstep : facePullbackToBoundaryRelEquiv p b i (q + r) (facePullbackRelProj p b i (q + r) x) =
        intTripleConnect (simplexPullback p b) (pullbackBoundary p b) (pullbackHorn p b i)
          (pullbackHorn_le_boundary p b i) (q + r) x := LinearEquiv.apply_symm_apply _ _
    rw [← hstep]; exact h2 (facePullbackRelProj p b i (q + r) x))

/-! ### 2. `d^1` Differential Formula -/

/-- Transport `IntRelHomology (simplexPullback p b₁) (pullbackBoundary p b₁) n` along `b₁ = b₂`. -/
def intRelHomologyCongr {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} {b₁ b₂ : B _⦋r⦌} (h : b₁ = b₂) (n : ℕ) :
    IntRelHomology (simplexPullback p b₁) (pullbackBoundary p b₁) n ≃ₗ[ℤ]
      IntRelHomology (simplexPullback p b₂) (pullbackBoundary p b₂) n := by
  subst h; exact LinearEquiv.refl ℤ _

private def facePullbackRestrict {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) :
    IntChain (pullbackBoundary p b : SSet.{0}) m →ₗ[ℤ] IntChain (simplexPullback p (B.δ i b)) m :=
  Finsupp.lsum ℤ fun τ =>
    if h : ∃ σ : (simplexPullback p (B.δ i b)) _⦋m⦌, (facePullbackToBoundary p b i).app (op ⦋m⦌) σ = τ then
      Finsupp.lsingle h.choose
    else 0

private lemma facePullbackRestrict_single_hit {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) (σ : (simplexPullback p (B.δ i b)) _⦋m⦌) (c : ℤ) :
    facePullbackRestrict p b i m (Finsupp.single ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ) c) =
      Finsupp.single σ c := by
  simp only [facePullbackRestrict, Finsupp.lsum_single]
  have hex : ∃ σ', (facePullbackToBoundary p b i).app (op ⦋m⦌) σ' = (facePullbackToBoundary p b i).app (op ⦋m⦌) σ := ⟨σ, rfl⟩
  rw [dif_pos hex]
  exact congrArg (fun x => Finsupp.single x c) (facePullbackToBoundary_inj p b i m hex.choose_spec)

private lemma facePullbackRestrict_single_miss {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) (τ : (pullbackBoundary p b : SSet.{0}) _⦋m⦌)
    (hmiss : ¬ ∃ σ, (facePullbackToBoundary p b i).app (op ⦋m⦌) σ = τ) (c : ℤ) :
    facePullbackRestrict p b i m (Finsupp.single τ c) = 0 := by
  simp only [facePullbackRestrict, Finsupp.lsum_single, dif_neg hmiss, LinearMap.zero_apply]

private lemma facePullbackRestrict_apply {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) (a : IntChain (pullbackBoundary p b : SSet.{0}) m)
    (σ : (simplexPullback p (B.δ i b)) _⦋m⦌) :
    facePullbackRestrict p b i m a σ = a ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ) := by
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply, hx, hy]) fun τ c => ?_
  by_cases h : ∃ σ', (facePullbackToBoundary p b i).app (op ⦋m⦌) σ' = τ
  · rcases h with ⟨σ', rfl⟩
    rw [facePullbackRestrict_single_hit]
    by_cases heq : σ' = σ
    · rw [heq]; exact (Finsupp.single_eq_same).trans (Finsupp.single_eq_same).symm
    · exact (Finsupp.single_eq_of_ne' heq).trans
        (Finsupp.single_eq_of_ne' (fun h' => heq (facePullbackToBoundary_inj p b i m h'))).symm
  · rw [facePullbackRestrict_single_miss p b i m τ h, Finsupp.zero_apply]
    exact (Finsupp.single_eq_of_ne' (fun heq => h ⟨σ, heq.symm⟩)).symm

private lemma facePullbackToBoundary_δ {E B : SSet.{0}} (p : E ⟶ B) {r : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (m : ℕ) (k : Fin (m + 2)) (σ' : (simplexPullback p (B.δ i b)) _⦋m + 1⦌) :
    (pullbackBoundary p b : SSet.{0}).δ k ((facePullbackToBoundary p b i).app (op ⦋m + 1⦌) σ') =
      (facePullbackToBoundary p b i).app (op ⦋m⦌) ((simplexPullback p (B.δ i b)).δ k σ') :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)))

private lemma facePullbackRestrict_boundary_apply_of_not_bd {E B : SSet.{0}} (p : E ⟶ B)
    {r : ℕ} (b : B _⦋r + 1⦌) (i : Fin (r + 2)) (m : ℕ)
    (a : IntChain (pullbackBoundary p b : SSet.{0}) (m + 1))
    (σ : (simplexPullback p (B.δ i b)) _⦋m⦌) (hσ : σ ∉ (pullbackBoundary p (B.δ i b)).obj (op ⦋m⦌)) :
    intBoundary (simplexPullback p (B.δ i b)) m (facePullbackRestrict p b i (m + 1) a) σ =
      intBoundary (pullbackBoundary p b : SSet.{0}) m a ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ) := by
  have hsurj : ∀ j : Fin (r + 1), ∃ u : Fin (m + 1), σ.1.2 u = j := fun j => by
    by_contra h; push Not at h
    exact hσ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j, fun ⟨u, hu⟩ => h u hu⟩)
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply, hx, hy]) fun τ c => ?_
  rw [show Finsupp.single τ c = c • Finsupp.single τ (1 : ℤ) by simp [Finsupp.smul_single],
    map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]; congr 1
  have hR : intBoundary (pullbackBoundary p b : SSet.{0}) m (Finsupp.single τ 1)
      ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ) =
      ∑ k : Fin (m + 2), Finsupp.single ((pullbackBoundary p b : SSet.{0}).δ k τ) ((-1 : ℤ) ^ (k : ℕ) * 1)
        ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ) :=
    (congrArg (fun f : IntChain (pullbackBoundary p b : SSet.{0}) m => f ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ))
      (intBoundary_single (pullbackBoundary p b : SSet.{0}) m τ 1)).trans (Finsupp.finsetSum_apply _ _ _)
  by_cases h : ∃ σ', (facePullbackToBoundary p b i).app (op ⦋m + 1⦌) σ' = τ
  · rcases h with ⟨σ', rfl⟩
    rw [facePullbackRestrict_single_hit]
    have hL : intBoundary (simplexPullback p (B.δ i b)) m (Finsupp.single σ' 1) σ =
        ∑ k : Fin (m + 2), Finsupp.single ((simplexPullback p (B.δ i b)).δ k σ') ((-1 : ℤ) ^ (k : ℕ) * 1) σ :=
      (congrArg (fun f : IntChain (simplexPullback p (B.δ i b)) m => f σ)
        (intBoundary_single (simplexPullback p (B.δ i b)) m σ' 1)).trans (Finsupp.finsetSum_apply _ _ _)
    refine hL.trans ((Finset.sum_congr rfl fun k _ => ?_).trans hR.symm)
    have hnat := facePullbackToBoundary_δ p b i m k σ'
    by_cases h1 : (simplexPullback p (B.δ i b)).δ k σ' = σ
    · rw [h1, hnat.trans (congrArg _ h1)]
      exact (Finsupp.single_eq_same).trans (Finsupp.single_eq_same).symm
    · exact (Finsupp.single_eq_of_ne' h1).trans
        (Finsupp.single_eq_of_ne' (fun h2 => h1 (facePullbackToBoundary_inj p b i m (hnat.symm.trans h2)))).symm
  · rw [facePullbackRestrict_single_miss p b i (m + 1) τ h, map_zero, Finsupp.zero_apply]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm.trans hR.symm
    refine Finsupp.single_eq_of_ne' fun heq => ?_
    have hi : i ∈ Set.range (fun a : Fin (m + 2) => τ.1.1.2 a) := by
      by_contra hni; exact h ((facePullback_hits_iff p b i (m + 1) τ).mpr hni)
    rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact hj hi
    · rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
      rcases hsurj j' with ⟨u, hu⟩
      have hval : τ.1.1.2 (k.succAbove u) = i.succAbove j' := by
        calc τ.1.1.2 (k.succAbove u) = ((pullbackBoundary p b : SSet.{0}).δ k τ).1.1.2 u := rfl
          _ = ((facePullbackToBoundary p b i).app (op ⦋m⦌) σ).1.1.2 u := congrArg (fun x => x.1.1.2 u) heq
          _ = i.succAbove (σ.1.2 u) := rfl
          _ = i.succAbove j' := congrArg i.succAbove hu
      exact hj ⟨k.succAbove u, hval⟩

private lemma facePullbackRelProj_eq_restrict {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B _⦋r + 1⦌)
    (i : Fin (r + 2)) (z : intRelCycles (simplexPullback p b) (pullbackBoundary p b) (n + 1))
    (a : IntChain (pullbackBoundary p b : SSet.{0}) n)
    (ha : intChainMap (pullbackBoundary p b).ι n a = intBoundary (simplexPullback p b) n z.1) :
    ∃ hcyc : facePullbackRestrict p b i n a ∈ intRelCycles (simplexPullback p (B.δ i b)) (pullbackBoundary p (B.δ i b)) n,
      facePullbackRelProj p b i n (intRelHomologyMk _ _ (n + 1) z) =
        intRelHomologyMk _ _ n ⟨facePullbackRestrict p b i n a, hcyc⟩ := by
  have habs : ∀ m (h : n = m + 1), intBoundary (pullbackBoundary p b : SSet.{0}) m (h ▸ a) = 0 := fun m h => by
    subst h
    exact intChainMap_subcomplex_ι_inj (simplexPullback p b) (pullbackBoundary p b) m
      (by rw [intChainMap_boundary, ha, intBoundary_intBoundary, map_zero])
  have hcyc : facePullbackRestrict p b i n a ∈ intRelCycles (simplexPullback p (B.δ i b)) (pullbackBoundary p (B.δ i b)) n := by
    cases n with
    | zero => trivial
    | succ m =>
      refine mem_intSubcomplexChains_of_vanish' (pullbackBoundary p (B.δ i b)) m _ fun σ hσ => ?_
      rw [facePullbackRestrict_boundary_apply_of_not_bd p b i m a σ hσ, habs m rfl, Finsupp.zero_apply]
  refine ⟨hcyc, ?_⟩
  apply (facePullbackToBoundaryRelEquiv p b i n).injective
  change (facePullbackToBoundaryRelEquiv p b i n) ((facePullbackToBoundaryRelEquiv p b i n).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  have haCyc : a ∈ intRelCycles (pullbackBoundary p b : SSet.{0}) ((pullbackHorn p b i).preimage (pullbackBoundary p b).ι) n := by
    cases n with
    | zero => trivial
    | succ m =>
      change intBoundary (pullbackBoundary p b : SSet.{0}) m a ∈
        intSubcomplexChains (pullbackBoundary p b : SSet.{0}) ((pullbackHorn p b i).preimage (pullbackBoundary p b).ι) m
      rw [habs m rfl]; exact Submodule.zero_mem _
  have hconn := intTripleConnect_spec (X := simplexPullback p b) (A := pullbackBoundary p b)
    (B := pullbackHorn p b i) (pullbackHorn_le_boundary p b i) (n := n) z ⟨a, haCyc⟩ ha
  refine hconn.trans ?_; symm
  change intRelHomologyMk _ _ n ⟨intChainMap (facePullbackToBoundary p b i) n (facePullbackRestrict p b i n a), _⟩ =
    intRelHomologyMk _ _ n ⟨a, haCyc⟩
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ?_)
  rcases mem_intSubcomplexChains_of_vanish' ((pullbackHorn p b i).preimage (pullbackBoundary p b).ι) n
      (intChainMap (facePullbackToBoundary p b i) n (facePullbackRestrict p b i n a) - a) (fun τ hτ => by
        have hhit : ∃ σ, (facePullbackToBoundary p b i).app (op ⦋n⦌) σ = τ :=
          (facePullback_hits_iff p b i n τ).mpr fun hi => by
            rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
            exact hτ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, fun h => hj (h ▸ hi), hj⟩)
        rcases hhit with ⟨σ, rfl⟩
        rw [Finsupp.sub_apply]
        change (Finsupp.mapDomain ((facePullbackToBoundary p b i).app (op ⦋n⦌)) (facePullbackRestrict p b i n a))
          ((facePullbackToBoundary p b i).app (op ⦋n⦌) σ) - _ = 0
        rw [Finsupp.mapDomain_apply (facePullbackToBoundary_inj p b i n), facePullbackRestrict_apply, sub_self])
    with ⟨u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

private lemma transport_simplex_fst {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} {b₁ b₂ : B _⦋r⦌}
    (h : b₁ = b₂) (σ' : (simplexPullback p b₂) _⦋n⦌) :
    ((h ▸ σ' : (simplexPullback p b₁) _⦋n⦌)).1.1 = σ'.1.1 := by subst h; rfl

private lemma transport_simplex_ext {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} {b₁ b₂ : B _⦋r⦌}
    (h : b₁ = b₂) (σ₀ : (simplexPullback p b₁) _⦋n⦌) (σ' : (simplexPullback p b₂) _⦋n⦌)
    (h1 : σ₀.1.1 = σ'.1.1) (h2 : σ₀.1.2 = σ'.1.2) :
    σ₀ = h ▸ σ' := by subst h; exact Subtype.ext (Prod.ext h1 h2)

private lemma d1_chain_apply_not_bd {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ}
    (b : B.nonDegenerate (r + 1)) (c : B.nonDegenerate r)
    (a : IntChain (pullbackBoundary p b.1 : SSet.{0}) n)
    (σ' : (simplexPullback p c.1) _⦋n⦌) (hσ' : σ' ∉ (pullbackBoundary p c.1).obj (op ⦋n⦌)) :
    projChain p r c n (intChainMap (simplexPullbackMap p b.1) n (intChainMap (pullbackBoundary p b.1).ι n a)) σ' =
      ∑ i : Fin (r + 2), if h : B.δ i b.1 = c.1 then
        facePullbackRestrict p b.1 i n a (h ▸ σ')
      else 0 := by
  have : Epi (SSet.stdSimplex.objEquiv.{0} σ'.1.2) := epi_of_not_boundary σ'.1.2 hσ'
  rw [projChain_apply_not_bd p c _ σ' hσ']
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply, dite_eq_ite, ite_self, Finset.sum_const_zero])
    (fun u v hu hv => by
      simp only [map_add, Finsupp.add_apply, hu, hv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp) fun τ coeff => ?_
  have hsingle : Finsupp.single τ coeff = coeff • Finsupp.single τ (1 : ℤ) := by simp [Finsupp.smul_single]
  have hRsmul : ∀ i : Fin (r + 2), (if h : B.δ i b.1 = c.1 then
      facePullbackRestrict p b.1 i n (Finsupp.single τ coeff) (h ▸ σ') else 0) =
      coeff * (if h : B.δ i b.1 = c.1 then facePullbackRestrict p b.1 i n (Finsupp.single τ 1) (h ▸ σ') else 0) :=
    fun i => by split_ifs <;> [rw [hsingle, map_smul, Finsupp.smul_apply, smul_eq_mul]; simp]
  simp_rw [hRsmul, ← Finset.mul_sum]
  rw [hsingle, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]; congr 1
  rw [intChainMap_single, intChainMap_single]
  by_cases hτ : τ.1.1.1 = σ'.1.1
  · have hL1 : (Finsupp.single ((simplexPullbackMap p b.1).app (op ⦋n⦌) ((pullbackBoundary p b.1).ι.app (op ⦋n⦌) τ)) (1 : ℤ)) σ'.1.1 = 1 := by
      change (Finsupp.single τ.1.1.1 (1 : ℤ)) σ'.1.1 = 1; rw [hτ, Finsupp.single_eq_same]
    rw [hL1]
    rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨i₀, hi₀⟩
    obtain ⟨σ₀, hσ₀⟩ := (facePullback_hits_iff p b.1 i₀ n τ).mpr hi₀
    have hσ₀_nbd : σ₀ ∉ (pullbackBoundary p (B.δ i₀ b.1)).obj (op ⦋n⦌) := fun hbd => by
      rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
      have hlt : BaseDegLT B r n (B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op c.1) := by
        refine ⟨m, hm, φ, B.map ι.op (B.δ i₀ b.1), ?_⟩
        rw [← σ'.2, ← hτ, show τ.1.1.1 = σ₀.1.1 from congrArg (fun x => x.1.1.1) hσ₀.symm, σ₀.2, ← hfac, op_comp, B.map_comp]; rfl
      exact epi_not_baseDegLT c _ hlt
    have hEpi₀ : Epi (SSet.stdSimplex.objEquiv.{0} σ₀.1.2) := epi_of_not_boundary σ₀.1.2 hσ₀_nbd
    have hnd₀ : B.δ i₀ b.1 ∈ B.nonDegenerate r := fun hdeg => by
      rcases (B.mem_degenerate_iff (B.δ i₀ b.1)).mp hdeg with ⟨m, hm, θ, _, β, hβ⟩
      have hlt : BaseDegLT B r n (B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op c.1) :=
        ⟨m, hm, SSet.stdSimplex.objEquiv.{0} σ₀.1.2 ≫ θ, β, by
          rw [← σ'.2, ← hτ, show τ.1.1.1 = σ₀.1.1 from congrArg (fun x => x.1.1.1) hσ₀.symm, σ₀.2]
          exact (congrArg (B.map (SSet.stdSimplex.objEquiv.{0} σ₀.1.2).op) hβ.symm).trans
            (by rw [op_comp, B.map_comp]; rfl)⟩
      exact epi_not_baseDegLT c _ hlt
    have hEq₀ : B.map (SSet.stdSimplex.objEquiv.{0} σ₀.1.2).op (⟨B.δ i₀ b.1, hnd₀⟩ : B.nonDegenerate r).1 =
        B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op c.1 := by
      rw [← σ'.2, ← hτ, show τ.1.1.1 = σ₀.1.1 from congrArg (fun x => x.1.1.1) hσ₀.symm, σ₀.2]
    have hpair := ez_eq_of_map_eq_epi hEq₀
    have hbi₀ : B.δ i₀ b.1 = c.1 := congrArg Subtype.val hpair.1
    have hσ₀eq : σ₀ = hbi₀ ▸ σ' :=
      transport_simplex_ext p hbi₀ σ₀ σ' ((congrArg (fun x => x.1.1.1) hσ₀).trans hτ)
        (SSet.stdSimplex.objEquiv.{0}.injective hpair.2)
    symm; rw [Finset.sum_eq_single i₀]
    · rw [dif_pos hbi₀, facePullbackRestrict_apply, ← hσ₀eq, hσ₀]; exact Finsupp.single_eq_same
    · intro i _ hne; split_ifs with hbi
      · rw [facePullbackRestrict_apply]
        refine Finsupp.single_eq_of_ne' fun heq => ?_
        have hhit_i : i ∈ Set.range (fun a : Fin (n + 1) => τ.1.1.2 a) := by
          rcases Fin.exists_succAbove_eq hne with ⟨j', hj'⟩
          rcases (SimplexCategory.epi_iff_surjective (f := SSet.stdSimplex.objEquiv.{0} σ₀.1.2)).mp hEpi₀ j' with ⟨a, ha⟩
          refine ⟨a, ?_⟩
          calc τ.1.1.2 a = ((facePullbackToBoundary p b.1 i₀).app (op ⦋n⦌) σ₀).1.1.2 a := congrArg (fun x => x.1.1.2 a) hσ₀.symm
            _ = i₀.succAbove (σ₀.1.2 a) := rfl
            _ = i₀.succAbove j' := congrArg i₀.succAbove ha
            _ = i := hj'
        exact (facePullback_hits_iff p b.1 i n τ).mp ⟨hbi ▸ σ', heq.symm⟩ hhit_i
      · rfl
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  · have hL0 : (Finsupp.single ((simplexPullbackMap p b.1).app (op ⦋n⦌) ((pullbackBoundary p b.1).ι.app (op ⦋n⦌) τ)) (1 : ℤ)) σ'.1.1 = 0 := by
      change (Finsupp.single τ.1.1.1 (1 : ℤ)) σ'.1.1 = 0; exact Finsupp.single_eq_of_ne' hτ
    rw [hL0]; symm; refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hbi
    · rw [facePullbackRestrict_apply]
      refine Finsupp.single_eq_of_ne' fun heq => hτ ?_
      have h1 : τ.1.1.1 = ((facePullbackToBoundary p b.1 i).app (op ⦋n⦌) (hbi ▸ σ')).1.1.1 := congrArg (fun x => x.1.1.1) heq
      exact h1.trans (transport_simplex_fst p hbi σ')
    · rfl

private lemma transport_mem_relCycles {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} {b₁ b₂ : B _⦋r⦌}
    (h : b₁ = b₂) {z : IntChain (simplexPullback p b₁) n}
    (hz : z ∈ intRelCycles (simplexPullback p b₁) (pullbackBoundary p b₁) n) :
    (h ▸ z : IntChain (simplexPullback p b₂) n) ∈ intRelCycles (simplexPullback p b₂) (pullbackBoundary p b₂) n := by
  subst h; exact hz

private lemma intRelHomologyCongr_mk {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} {b₁ b₂ : B _⦋r⦌}
    (h : b₁ = b₂) (z : intRelCycles (simplexPullback p b₁) (pullbackBoundary p b₁) n) :
    intRelHomologyCongr p h n (intRelHomologyMk _ _ n z) =
      intRelHomologyMk _ _ n ⟨h ▸ z.1, by subst h; exact z.2⟩ := by subst h; rfl

private lemma transport_chain_apply {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} {b₁ b₂ : B _⦋r⦌}
    (h : b₁ = b₂) (a : IntChain (simplexPullback p b₁) n) (σ' : (simplexPullback p b₂) _⦋n⦌) :
    (h ▸ a : IntChain (simplexPullback p b₂) n) σ' = a (h ▸ σ') := by subst h; rfl

/-- **Explicit `d^1` formula** for `serreIntChainComplex p`. -/
theorem serreIntE1Equiv_d1 {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (b : B.nonDegenerate (r + 1))
    (x : IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) (n + 1))
    (c : B.nonDegenerate r) :
    serreIntE1Equiv p r n ((serreIntChainComplex p).pageCast 1 (by omega : ((r + 1 : ℕ) : ℤ) - (1 : ℕ) = (r : ℤ)) rfl
      ((serreIntChainComplex p).diff 1 (r + 1) (n + 1) ((serreIntE1Equiv p (r + 1) (n + 1)).symm (DFinsupp.single b x)))) c =
    ∑ i : Fin (r + 2), if h : B.δ i b.1 = c.1 then
      intRelHomologyCongr p h n (facePullbackRelProj p b.1 i n x)
    else 0 := by
  rw [serreIntE1Equiv_apply, serreIntE1Equiv_symm_single]
  refine Quotient.inductionOn' x fun z => ?_
  change projHomology p r c n ((serreIntChainComplex p).pageCast 1 _ rfl
      ((serreIntChainComplex p).diff 1 (r + 1) (n + 1) (pushHomology p (r + 1) b (n + 1) (intRelHomologyMk _ _ (n + 1) z)))) =
    ∑ i : Fin (r + 2), if h : B.δ i b.1 = c.1 then
      intRelHomologyCongr p h n (facePullbackRelProj p b.1 i n (intRelHomologyMk _ _ (n + 1) z))
    else 0
  rcases z.2 with ⟨a, ha⟩
  have hproj : ∀ i : Fin (r + 2),
      ∃ hcyc : facePullbackRestrict p b.1 i n a ∈ intRelCycles (simplexPullback p (B.δ i b.1)) (pullbackBoundary p (B.δ i b.1)) n,
        facePullbackRelProj p b.1 i n (intRelHomologyMk _ _ (n + 1) z) =
          intRelHomologyMk _ _ n ⟨facePullbackRestrict p b.1 i n a, hcyc⟩ :=
    fun i => facePullbackRelProj_eq_restrict p b.1 i z a ha
  have hbd : intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1) =
      intChainMap (simplexPullbackMap p b.1) n (intChainMap (pullbackBoundary p b.1).ι n a) := by
    rw [← intChainMap_boundary, ← ha]
  have hbd_mem : intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1) ∈
      (serreIntChainComplex p).F (r : ℤ) n := by
    rw [hbd]; have h := push_boundary_mem_lt p b.1 a
    rwa [show ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) by omega] at h
  have hLHS_raw : projHomology p r c n ((serreIntChainComplex p).pageCast 1 (by omega : ((r + 1 : ℕ) : ℤ) - (1 : ℕ) = (r : ℤ)) rfl
      ((serreIntChainComplex p).diff 1 (r + 1) (n + 1) (pushHomology p (r + 1) b (n + 1) (intRelHomologyMk _ _ (n + 1) z)))) =
      projHomology p r c n ((serreIntChainComplex p).pageMk 1 r n ⟨intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1), by
        cases n with
        | zero => exact hbd_mem
        | succ m =>
          refine ⟨hbd_mem, ?_⟩
          show intBoundary E m (intBoundary E (m + 1) (intChainMap (simplexPullbackMap p b.1) (m + 2) z.1)) ∈
            (serreIntChainComplex p).F ((r : ℤ) - (1 : ℕ)) m
          rw [intBoundary_intBoundary]; exact Submodule.zero_mem _⟩) := by
    change projHomology p r c n ((serreIntChainComplex p).pageCast 1 _ rfl
      ((serreIntChainComplex p).pageMk 1 _ n ⟨intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1), _⟩)) = _
    rw [(serreIntChainComplex p).pageCast_mk]
  let termCyc (i : Fin (r + 2)) : intRelCycles (simplexPullback p c.1) (pullbackBoundary p c.1) n :=
    if h : B.δ i b.1 = c.1 then
      ⟨h ▸ facePullbackRestrict p b.1 i n a, transport_mem_relCycles p h (hproj i).choose⟩
    else 0
  have hRHS : (∑ i : Fin (r + 2), if h : B.δ i b.1 = c.1 then
      intRelHomologyCongr p h n (facePullbackRelProj p b.1 i n (intRelHomologyMk _ _ (n + 1) z)) else 0) =
      intRelHomologyMk (simplexPullback p c.1) (pullbackBoundary p c.1) n (∑ i : Fin (r + 2), termCyc i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [termCyc]; split_ifs with h
    · exact (congrArg (intRelHomologyCongr p h n) (hproj i).choose_spec).trans (intRelHomologyCongr_mk p h _)
    · exact (map_zero _).symm
  rw [hLHS_raw, hRHS]
  change intRelHomologyMk (simplexPullback p c.1) (pullbackBoundary p c.1) n
      ⟨projChain p r c n (intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1)), _⟩ = _
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ?_)
  rcases mem_intSubcomplexChains_of_vanish' (pullbackBoundary p c.1) n
      (projChain p r c n (intBoundary E n (intChainMap (simplexPullbackMap p b.1) (n + 1) z.1)) -
        (∑ i : Fin (r + 2), termCyc i).1) (fun σ' hσ' => by
        rw [hbd, Finsupp.sub_apply, d1_chain_apply_not_bd p b c a σ' hσ',
          AddSubmonoidClass.coe_finsetSum, Finsupp.finsetSum_apply]
        have hsum_eq : (∑ i : Fin (r + 2), (termCyc i).1 σ') =
            ∑ i : Fin (r + 2), if h : B.δ i b.1 = c.1 then facePullbackRestrict p b.1 i n a (h ▸ σ') else 0 :=
          Finset.sum_congr rfl fun i _ => by
            dsimp only [termCyc]; split_ifs with h
            · exact transport_chain_apply p h _ σ'
            · rfl
        rw [hsum_eq, sub_self]) with ⟨u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

/-! ### 3. General `E^1 ≃ K` Chain-Complex Upgrade to `E^2 ≃ H_*(K)` -/

private lemma pageCast_diff_comm (C : FilteredIntChainComplex.{0}) {r : ℕ} {p₁ p₂ : ℤ} {n₁ n₂ : ℕ}
    (hp : p₁ = p₂) (hn : n₁ = n₂) (hp' : p₁ - (r : ℤ) = p₂ - (r : ℤ)) (hn' : n₁ - 1 = n₂ - 1)
    (x : C.Page r p₁ n₁) :
    C.pageCast r hp' hn' (C.diff r p₁ n₁ x) = C.diff r p₂ n₂ (C.pageCast r hp hn x) := by
  subst hp; subst hn; rfl

private lemma pageCast_trans (C : FilteredIntChainComplex.{0}) {r : ℕ} {p₁ p₂ p₃ : ℤ} {n₁ n₂ n₃ : ℕ}
    (hp₁ : p₁ = p₂) (hn₁ : n₁ = n₂) (hp₂ : p₂ = p₃) (hn₂ : n₂ = n₃) (x : C.Page r p₁ n₁) :
    C.pageCast r hp₂ hn₂ (C.pageCast r hp₁ hn₁ x) = C.pageCast r (hp₁.trans hp₂) (hn₁.trans hn₂) x := by
  subst hp₁; subst hn₁; subst hp₂; subst hn₂; rfl

/-- Any chain-complex isomorphism `e r : C.E 1 r q ≃ₗ[ℤ] K.C r` intertwining `d^1` with `K.d`
induces `C.E 2 r q ≃ₗ[ℤ] K.Homology r`. -/
def e2_equiv_homology_of_e1_iso (C : FilteredIntChainComplex.{0}) (K : IntChainComplex.{0}) (q : ℕ)
    (e : ∀ r : ℕ, C.E 1 r q ≃ₗ[ℤ] K.C r)
    (he : ∀ r : ℕ,
      (e r).toLinearMap.comp
        ((C.pageCast 1 (by omega : ((r + 1 : ℕ) : ℤ) - (1 : ℕ) = (r : ℤ))
            (by omega : (r + 1) + q - 1 = r + q)).toLinearMap.comp
          (C.diff 1 ((r + 1 : ℕ) : ℤ) ((r + 1) + q))) =
      (K.d r).comp (e (r + 1)).toLinearMap) (r : ℕ) :
    C.E 2 r q ≃ₗ[ℤ] K.Homology r := by
  let hCastIn (r : ℕ) :
      (e r).toLinearMap.comp
        ((C.pageCast 1 (add_sub_cancel_right (r : ℤ) (1 : ℕ)) rfl).toLinearMap.comp
          (C.diff 1 ((r : ℤ) + (1 : ℕ)) (r + q + 1))) =
      (K.d r).comp ((e (r + 1)).toLinearMap.comp
        (C.pageCast 1 (by omega : ((r : ℤ) + (1 : ℕ)) = ((r + 1 : ℕ) : ℤ))
          (by omega : r + q + 1 = (r + 1) + q)).toLinearMap) := by
    refine LinearMap.ext fun x => ?_
    have hstep := LinearMap.congr_fun (he r)
      (C.pageCast 1 (by omega : ((r : ℤ) + (1 : ℕ)) = ((r + 1 : ℕ) : ℤ)) (by omega : r + q + 1 = (r + 1) + q) x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hstep ⊢
    rw [← hstep]; congr 1
    rw [← pageCast_diff_comm C (by omega) (by omega) (by omega) (by omega) x, pageCast_trans]
  have hIm : (C.incomingRange 1 r (r + q)).map (e r).toLinearMap = LinearMap.range (K.d r) := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_range, FilteredIntChainComplex.incomingRange]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨e (r + 1) (C.pageCast 1 (by omega) (by omega) x), ?_⟩
      exact (LinearMap.congr_fun (hCastIn r) x).symm
    · rintro ⟨w, rfl⟩
      let x := (C.pageCast 1 (by omega : ((r : ℤ) + (1 : ℕ)) = ((r + 1 : ℕ) : ℤ))
        (by omega : r + q + 1 = (r + 1) + q)).symm ((e (r + 1)).symm w)
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      have h := LinearMap.congr_fun (hCastIn r) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, x, LinearEquiv.apply_symm_apply] at h
      exact h
  have hKer : (LinearMap.ker (C.diff 1 r (r + q))).map (e r).toLinearMap = K.cycles r := by
    cases r with
    | zero =>
      have hsub : Subsingleton (C.Page 1 ((0 : ℕ) - (1 : ℕ) : ℤ) (0 + q - 1)) :=
        C.page_subsingleton_of_neg 1 (by omega) _
      have hkerTop : LinearMap.ker (C.diff 1 (0 : ℕ) (0 + q)) = ⊤ :=
        eq_top_iff.mpr fun x _ => Subsingleton.elim _ _
      rw [hkerTop, Submodule.map_top, LinearEquiv.range]; rfl
    | succ k =>
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker]; constructor
      · rintro ⟨x, hx, rfl⟩
        change K.d k (e (k + 1) x) = 0
        have h := LinearMap.congr_fun (he k) x
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h
        rw [← h, hx, map_zero, map_zero]
      · intro hy; refine ⟨(e (k + 1)).symm y, ?_, LinearEquiv.apply_symm_apply _ _⟩
        have h := LinearMap.congr_fun (he k) ((e (k + 1)).symm y)
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
        have h0 : e k (C.pageCast 1 _ _ (C.diff 1 (k + 1) ((k + 1) + q) ((e (k + 1)).symm y))) = 0 := h.trans hy
        exact (C.pageCast 1 _ _).injective ((e k).injective (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm)
  let eKer : LinearMap.ker (C.diff 1 r (r + q)) ≃ₗ[ℤ] K.cycles r :=
    LinearEquiv.ofLinearMap
      ((e r).toLinearMap.comp (LinearMap.ker (C.diff 1 r (r + q))).subtype |>.codRestrict (K.cycles r) fun x =>
        hKer ▸ Submodule.mem_map_of_mem x.2)
      ((e r).symm.toLinearMap.comp (K.cycles r).subtype |>.codRestrict (LinearMap.ker (C.diff 1 r (r + q))) fun y => by
        have hy : y.1 ∈ (LinearMap.ker (C.diff 1 r (r + q))).map (e r).toLinearMap := hKer.symm ▸ y.2
        rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
        change (e r).symm y.1 ∈ LinearMap.ker (C.diff 1 r (r + q))
        rw [← hxy]; simpa using hx)
      (LinearMap.ext fun y => Subtype.ext (LinearEquiv.apply_symm_apply _ _))
      (LinearMap.ext fun x => Subtype.ext (LinearEquiv.symm_apply_apply _ _))
  refine (C.pageSuccEquiv 1 r (r + q)).trans (Submodule.Quotient.equiv _ _ eKer ?_)
  ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap]; constructor
  · rintro ⟨⟨x, hx⟩, hxIn, hxy⟩
    have hyEq : e r x = y := congrArg Subtype.val hxy
    have hyIm : y ∈ LinearMap.range (K.d r) := hIm ▸ hyEq ▸ Submodule.mem_map_of_mem hxIn
    rcases hyIm with ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩
  · rintro ⟨w, hw⟩
    have hyIm : y ∈ (C.incomingRange 1 r (r + q)).map (e r).toLinearMap := hIm.symm ▸ ⟨w, congrArg Subtype.val hw⟩
    rcases Submodule.mem_map.mp hyIm with ⟨x, hxIn, hxy⟩
    have hxKer : x ∈ LinearMap.ker (C.diff 1 r (r + q)) := by
      have : y ∈ (LinearMap.ker (C.diff 1 r (r + q))).map (e r).toLinearMap := hKer.symm ▸ hy
      rcases Submodule.mem_map.mp this with ⟨x', hx', hx'y⟩
      rwa [show x = x' from (e r).injective (hxy.trans hx'y.symm)]
    exact ⟨⟨x, hxKer⟩, hxIn, Subtype.ext hxy⟩

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
