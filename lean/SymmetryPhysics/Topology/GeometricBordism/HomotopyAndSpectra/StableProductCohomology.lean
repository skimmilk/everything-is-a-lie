/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.HF2SpectrumCohomology
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewicz
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBorelBridge

/-!
# Stable-Range Mod-2 Cohomology of Connected Products

Establishes the stable-range Künneth splitting on reduced mod-2 cohomology of products of
highly connected simplicial sets via the simplicial Serre spectral sequence:

1. `IsEdgeConnected`, `isEdgeConnected_of_kanPi_zero`, `cohomologyZeroEquivOfConnected`:
   any edge-connected pointed simplicial set has `H^0(X; 𝔽₂) ≃ₗ 𝔽₂`.
2. `prod_reducedCohomology_add_bijective`: for edge-connected `(B, b₀)` and `(F, f₀)` with
   vanishing cohomology in `0 < q < n` and finite-dimensional cohomology through degree `m`
   (`1 ≤ m < 2 * n`), `(u, v) ↦ fst^* u + snd^* v` is a linear isomorphism
   `H̃^m(B) × H̃^m(F) ≃ₗ H̃^m(B ⊗ F)`.
3. `finProdSSet`, `finProdBase`, `finProdProj`, and `finProd_reducedCohomology_bijective`:
   extension to arbitrary finite products `∏_{i : Fin k} F i`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.HF2Cohomology
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.StableProductCohomology

/-! ### 1. Connected `H^0` and Filtered-DGA `finrank` Bound -/

/-- Path-connectedness of a pointed simplicial set: every `0`-simplex connects to `x₀` by an edge. -/
def IsEdgeConnected (X : SSet.{0}) (x₀ : X _⦋0⦌) : Prop :=
  ∀ x : X _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = x₀ ∧ X.δ 0 e = x

lemma isEdgeConnected_of_kanPi_zero {X : SSet.{0}} [SSet.KanComplex X] {x₀ : X _⦋0⦌}
    (h0 : Subsingleton (kanPi X x₀ 0)) : IsEdgeConnected X x₀ := fun x => by
  let sx : X.PtSimplex 0 x₀ := ptSimplexZero x₀ x
  let s0 : X.PtSimplex 0 x₀ := ptSimplexZero x₀ x₀
  obtain ⟨R⟩ := (kanPiMk_eq_iff (f := sx) (g := s0)).mp (h0.elim _ _)
  refine ⟨SSet.yonedaEquiv R.map, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) = (Fin.last 0).succ from rfl, R.δ_succ_map]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x₀
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, R.δ_castSucc_map]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv x

lemma isEdgeConnected_prod {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hX : IsEdgeConnected X x₀) (hY : IsEdgeConnected Y y₀) :
    IsEdgeConnected (X ⊗ Y) (x₀, y₀) := fun ⟨x, y⟩ => by
  obtain ⟨eX, hX1, hX0⟩ := hX x; obtain ⟨eY, hY1, hY0⟩ := hY y
  exact ⟨(eX, eY), Prod.ext hX1 hY1, Prod.ext hX0 hY0⟩

/-- For any edge-connected pointed simplicial set `(X, x₀)`, `H^0(X; 𝔽₂) ≃ₗ 𝔽₂`. -/
def cohomologyZeroEquivOfConnected {X : SSet.{0}} {x₀ : X _⦋0⦌} (hX : IsEdgeConnected X x₀) :
    Mod2CapProduct.Cohomology X 0 ≃ₗ[ZMod 2] ZMod 2 := by
  let ev : Mod2CapProduct.Cohomology X 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ (Mod2CapProduct.coboundaries X 0)
      { toFun := fun α => α.1 x₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (fun α hα => by rw [Mod2CapProduct.coboundaries, Submodule.mem_bot] at hα; rw [hα]; rfl)
  refine LinearEquiv.ofBijective ev ⟨(injective_iff_map_eq_zero ev).mpr fun q hq => ?_, fun c => ?_⟩
  · refine Quotient.inductionOn' q (fun α hα => ?_) hq
    have h0 : α = 0 := Subtype.ext (funext fun x => by
      obtain ⟨e, he1, he0⟩ := hX x
      have hc := congrFun α.2 e
      change ∑ i : Fin 2, α.1 (X.δ i e) = 0 at hc
      rw [Fin.sum_univ_two, he0, he1, show α.1 x₀ = 0 from hα, add_zero] at hc; exact hc)
    change Mod2CapProduct.cohomologyMk X 0 α = 0; rw [h0, map_zero]
  · refine ⟨Mod2CapProduct.cohomologyMk X 0 ⟨fun _ => c, funext fun _ => by
      change ∑ _ : Fin 2, c = 0; rw [Fin.sum_univ_two]; exact zmod2_add_self c⟩, rfl⟩

private lemma finrank_subquot_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (K : Submodule (ZMod 2) V) (B : Submodule (ZMod 2) K) :
    Module.finrank (ZMod 2) (K ⧸ B) ≤ Module.finrank (ZMod 2) V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Module.finrank (ZMod 2) (K ⧸ B) ≤ Module.finrank (ZMod 2) K := by
    have h := Submodule.finrank_quotient_add_finrank B; omega
  exact le_trans h1 (Submodule.finrank_le K)

private lemma finrank_page_le_E2 (C : FilteredMod2DGA.{0}) (p q : ℕ)
    [Module.Finite (ZMod 2) (C.E 2 p q)] :
    ∀ r ≥ 2, Module.finrank (ZMod 2) (C.E r p q) ≤ Module.finrank (ZMod 2) (C.E 2 p q) ∧
      Module.Finite (ZMod 2) (C.E r p q) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨le_rfl, inferInstance⟩
  | succ k hk ih =>
    rcases ih with ⟨hle, hfin⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Module.Finite (ZMod 2) (C.E k p q) := hfin
    have hfinK : Module.Finite (ZMod 2) (LinearMap.ker (C.diff k p (p + q))) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    refine ⟨le_trans (le_trans (C.pageSuccEquiv k p (p + q)).finrank_eq.le
        (finrank_subquot_le _ _)) hle, Module.Finite.equiv (C.pageSuccEquiv k p (p + q)).symm⟩

private lemma finrank_filt_step (C : FilteredMod2DGA.{0}) (m p q : ℕ) (hpq : p + q = m)
    [Module.Finite (ZMod 2) (C.Cohomology m)] [Module.Finite (ZMod 2) (C.E 2 p q)] :
    Module.finrank (ZMod 2) (C.filtCohomology p m) ≤
      Module.finrank (ZMod 2) (C.E 2 p q) + Module.finrank (ZMod 2) (C.filtCohomology (p + 1) m) := by
  subst hpq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfilt_anti : C.filtCohomology (p + 1) (p + q) ≤ C.filtCohomology p (p + q) := fun _ ⟨z, hz, hzx⟩ =>
    ⟨z, C.F_antitone p (p + q) hz, hzx⟩
  have : Module.Finite (ZMod 2) (C.filtCohomology p (p + q)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  let N := Submodule.comap (C.filtCohomology p (p + q)).subtype (C.filtCohomology (p + 1) (p + q))
  have heq := Submodule.finrank_quotient_add_finrank N
  have hN : Module.finrank (ZMod 2) N = Module.finrank (ZMod 2) (C.filtCohomology (p + 1) (p + q)) :=
    (LinearEquiv.ofBijective (((C.filtCohomology p (p + q)).subtype.comp N.subtype).codRestrict _ fun x => x.2)
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun y : C.filtCohomology (p + 1) (p + q) => y.1) h)),
       fun ⟨y, hy⟩ => ⟨⟨⟨y, hfilt_anti hy⟩, hy⟩, rfl⟩⟩).finrank_eq
  have hQ : Module.finrank (ZMod 2) (C.filtCohomology p (p + q) ⧸ N) =
      Module.finrank (ZMod 2) (C.E (p + q + 2) p q) :=
    (C.convergenceEquiv (r := p + q + 2) (p := p) (q := q) (by omega) (by omega)).finrank_eq.symm
  have hle := (finrank_page_le_E2 C p q (p + q + 2) (by omega)).1
  omega

private lemma finrank_cohomology_le_sum_E2 (C : FilteredMod2DGA.{0}) (m : ℕ)
    (hE2 : ∀ p q, p + q = m → Module.Finite (ZMod 2) (C.E 2 p q)) :
    Module.finrank (ZMod 2) (C.Cohomology m) ≤
      ∑ p ∈ Finset.range (m + 1), Module.finrank (ZMod 2) (C.E 2 p (m - p)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Module.Finite (ZMod 2) (C.Cohomology m) := totalCohomology_finite_of_E2_finite C m hE2
  have hall : ∀ k ≤ m + 1,
      Module.finrank (ZMod 2) (C.filtCohomology (m + 1 - k) m) ≤
        ∑ i ∈ Finset.range k, Module.finrank (ZMod 2) (C.E 2 (m - i) (m - (m - i))) := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, Finset.range_zero, Finset.sum_empty]
      have hbot : C.filtCohomology (m + 1) m = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨z, hz, rfl⟩
        rw [show z = 0 from Subtype.ext (C.eq_zero_of_mem_F_of_lt (Nat.lt_succ_self m) hz), map_zero]
        exact Submodule.zero_mem _
      have : Subsingleton (C.filtCohomology (m + 1) m) := by rw [hbot]; infer_instance
      exact le_of_eq Module.finrank_zero_of_subsingleton
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have h2 : m + 1 - (k + 1) = m - k := by omega
      have h1 : m - k + 1 = m + 1 - k := by omega
      have : Module.Finite (ZMod 2) (C.E 2 (m - k) (m - (m - k))) := hE2 (m - k) (m - (m - k)) (by omega)
      have hst := finrank_filt_step C m (m - k) (m - (m - k)) (by omega)
      rw [h2]; rw [h1] at hst
      have hih := ih (by omega); omega
  have h0 := hall (m + 1) (le_refl _)
  have htop : C.filtCohomology 0 m = ⊤ := by
    rw [eq_top_iff]; intro x _; refine Quotient.inductionOn' x fun z => ⟨z, by simp [C.F_zero], rfl⟩
  rw [Nat.sub_self, htop, Submodule.topEquiv.finrank_eq] at h0
  refine le_trans h0 (le_of_eq ?_)
  refine Finset.sum_bij (fun i _ => m - i)
    (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h => by have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
    (fun p hp => ⟨m - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
      by have := Finset.mem_range.mp hp; omega⟩)
    (fun _ _ => rfl)

/-! ### 2. Binary and Finite Product Splitting on Reduced Cohomology -/

private lemma reducedCohomologyMap_comp_apply {X Y Z : SSet.{0}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z)
    {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {z₀ : Z _⦋0⦌}
    (hg₁ : g₁.app (op ⦋0⦌) x₀ = y₀) (hg₂ : g₂.app (op ⦋0⦌) y₀ = z₀) (m : ℕ)
    (u : ReducedCohomology Z z₀ m) :
    reducedCohomologyMap g₁ hg₁ m (reducedCohomologyMap g₂ hg₂ m u) =
      reducedCohomologyMap (g₁ ≫ g₂) (by change g₂.app _ (g₁.app _ x₀) = _; rw [hg₁, hg₂]) m u :=
  Submodule.Quotient.induction_on _ u fun _ => rfl

private lemma reducedCohomologyMap_const_eq_zero {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hc : (SSet.const y₀ : X ⟶ Y).app (op ⦋0⦌) x₀ = y₀) (m : ℕ) (u : ReducedCohomology Y y₀ m) :
    reducedCohomologyMap (SSet.const y₀ : X ⟶ Y) hc m u = 0 := by
  refine Submodule.Quotient.induction_on _ u fun α => ?_
  change reducedCohomologyMk X x₀ m _ = 0
  have hα0 : reducedCocyclePullback (SSet.const y₀ : X ⟶ Y) hc m α = 0 := Subtype.ext (funext fun σ => by
    change α.1 ((SSet.const y₀ : X ⟶ Y).app (op ⦋m⦌) σ) = 0
    rw [const_app_eq]; exact α.2.1)
  rw [hα0, map_zero]

private lemma reducedCohomologyMap_eq_of_hom_eq {X Y : SSet.{0}} {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂)
    {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (h₁ : g₁.app (op ⦋0⦌) x₀ = y₀) (h₂ : g₂.app (op ⦋0⦌) x₀ = y₀)
    (m : ℕ) (u : ReducedCohomology Y y₀ m) :
    reducedCohomologyMap g₁ h₁ m u = reducedCohomologyMap g₂ h₂ m u := by
  subst hg; rfl

/-- **Product splitting in the stable range:** if `(B, b₀)` and `(F, f₀)` are edge-connected with
vanishing cohomology in `0 < q < n` and finite-dimensional cohomology up to `m` (`1 ≤ m < 2 * n`),
then `(u, v) ↦ fst^* u + snd^* v` is a linear isomorphism `H̃^m(B) × H̃^m(F) ≃ₗ H̃^m(B ⊗ F)`. -/
theorem prod_reducedCohomology_add_bijective {B F : SSet.{0}} {b₀ : B _⦋0⦌} {f₀ : F _⦋0⦌}
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < 2 * n)
    (hB0 : IsEdgeConnected B b₀) (hF0 : IsEdgeConnected F f₀)
    (hB_van : ∀ p, 0 < p → p < n → Subsingleton (Mod2CapProduct.Cohomology B p))
    (hF_van : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology F q))
    (hB_fin : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B m))
    (hF_fin : ∀ q ≤ m, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q)) :
    Function.Bijective
      (LinearMap.coprod
        (reducedCohomologyMap (x₀ := ((b₀, f₀) : (B ⊗ F) _⦋0⦌)) (y₀ := b₀) (fst B F) rfl m)
        (reducedCohomologyMap (x₀ := ((b₀, f₀) : (B ⊗ F) _⦋0⦌)) (y₀ := f₀) (snd B F) rfl m)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let bf₀ : (B ⊗ F) _⦋0⦌ := (b₀, f₀)
  have hfst0 : (fst B F).app (op ⦋0⦌) bf₀ = b₀ := rfl
  have hsnd0 : (snd B F).app (op ⦋0⦌) bf₀ = f₀ := rfl
  let incl₁ : B ⟶ B ⊗ F := lift (𝟙 B) (SSet.const f₀)
  let incl₂ : F ⟶ B ⊗ F := lift (SSet.const b₀) (𝟙 F)
  have h1_base : incl₁.app (op ⦋0⦌) b₀ = bf₀ :=
    Prod.ext rfl ((const_app_eq B F f₀ ⦋0⦌ b₀).trans (constSimplex_zero F f₀))
  have h2_base : incl₂.app (op ⦋0⦌) f₀ = bf₀ :=
    Prod.ext ((const_app_eq F B b₀ ⦋0⦌ f₀).trans (constSimplex_zero B b₀)) rfl
  have hΦ_inj : Function.Injective
      (LinearMap.coprod
        (reducedCohomologyMap (x₀ := bf₀) (y₀ := b₀) (fst B F) hfst0 m)
        (reducedCohomologyMap (x₀ := bf₀) (y₀ := f₀) (snd B F) hsnd0 m)) := by
    let Ψ : ReducedCohomology (B ⊗ F) bf₀ m →ₗ[ZMod 2] ReducedCohomology B b₀ m × ReducedCohomology F f₀ m :=
      LinearMap.prod (reducedCohomologyMap incl₁ h1_base m) (reducedCohomologyMap incl₂ h2_base m)
    refine Function.LeftInverse.injective (g := Ψ) fun ⟨u, v⟩ => Prod.ext ?_ ?_
    · change reducedCohomologyMap incl₁ h1_base m
        (reducedCohomologyMap (fst B F) hfst0 m u + reducedCohomologyMap (snd B F) hsnd0 m v) = u
      rw [map_add, reducedCohomologyMap_comp_apply incl₁ (fst B F) h1_base hfst0 m u,
        reducedCohomologyMap_comp_apply incl₁ (snd B F) h1_base hsnd0 m v]
      have h11 : incl₁ ≫ fst B F = 𝟙 B := by ext q σ; rfl
      have hr1 : reducedCohomologyMap (incl₁ ≫ fst B F)
          (by change (fst B F).app _ (incl₁.app _ b₀) = b₀; rw [h1_base, hfst0]) m u = u :=
        (reducedCohomologyMap_eq_of_hom_eq h11 _ rfl m u).trans
          (Submodule.Quotient.induction_on _ u fun _ => rfl)
      have h12 : incl₁ ≫ snd B F = SSet.const f₀ := by ext q σ; rfl
      have hr2 : reducedCohomologyMap (incl₁ ≫ snd B F)
          (by change (snd B F).app _ (incl₁.app _ b₀) = f₀; rw [h1_base, hsnd0]) m v = 0 :=
        (reducedCohomologyMap_eq_of_hom_eq h12 _
          ((const_app_eq B F f₀ ⦋0⦌ b₀).trans (constSimplex_zero F f₀)) m v).trans
          (reducedCohomologyMap_const_eq_zero _ m v)
      rw [hr1, hr2, add_zero]
    · change reducedCohomologyMap incl₂ h2_base m
        (reducedCohomologyMap (fst B F) hfst0 m u + reducedCohomologyMap (snd B F) hsnd0 m v) = v
      rw [map_add, reducedCohomologyMap_comp_apply incl₂ (fst B F) h2_base hfst0 m u,
        reducedCohomologyMap_comp_apply incl₂ (snd B F) h2_base hsnd0 m v]
      have h21 : incl₂ ≫ fst B F = SSet.const b₀ := by ext q σ; rfl
      have hr1 : reducedCohomologyMap (incl₂ ≫ fst B F)
          (by change (fst B F).app _ (incl₂.app _ f₀) = b₀; rw [h2_base, hfst0]) m u = 0 :=
        (reducedCohomologyMap_eq_of_hom_eq h21 _
          ((const_app_eq F B b₀ ⦋0⦌ f₀).trans (constSimplex_zero B b₀)) m u).trans
          (reducedCohomologyMap_const_eq_zero _ m u)
      have h22 : incl₂ ≫ snd B F = 𝟙 F := by ext q σ; rfl
      have hr2 : reducedCohomologyMap (incl₂ ≫ snd B F)
          (by change (snd B F).app _ (incl₂.app _ f₀) = f₀; rw [h2_base, hsnd0]) m v = v :=
        (reducedCohomologyMap_eq_of_hom_eq h22 _ rfl m v).trans
          (Submodule.Quotient.induction_on _ v fun _ => rfl)
      rw [hr1, hr2, zero_add]
  have hE2_equiv : ∀ p q, p + q = m →
      (serreDGA (fst B F)).E 2 p q ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q :=
    fun p q hpq =>
      letI : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q) := hF_fin q (by omega)
      letI : Module.Finite (ZMod 2) (NormCohomology F q) := Module.Finite.equiv (normCohomologyEquiv F q).symm
      serreE2EquivGen (prodTrivialFibration B F) p q (hasTrivialMonodromyAt_prod B F q)
  have hsub_mid : ∀ p q, p + q = m → 0 < p → 0 < q →
      Subsingleton (Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q) := fun p q hpq hp hq => by
    by_cases hpn : p < n
    · have := hB_van p hp hpn
      exact ⟨fun x y => by
        have hz : ∀ t : Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q, t = 0 := fun t =>
          TensorProduct.induction_on t rfl (fun a b => by rw [Subsingleton.elim a 0, TensorProduct.zero_tmul])
            (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [hz x, hz y]⟩
    · have := hF_van q hq (by omega)
      exact ⟨fun x y => by
        have hz : ∀ t : Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q, t = 0 := fun t =>
          TensorProduct.induction_on t rfl (fun a b => by rw [Subsingleton.elim b 0, TensorProduct.tmul_zero])
            (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
        rw [hz x, hz y]⟩
  have hE2_fin : ∀ p q, p + q = m → Module.Finite (ZMod 2) ((serreDGA (fst B F)).E 2 p q) := fun p q hpq => by
    have hT : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B p ⊗[ZMod 2] Mod2CapProduct.Cohomology F q) := by
      by_cases hp0 : p = 0
      · subst hp0
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B 0) :=
          Module.Finite.equiv (cohomologyZeroEquivOfConnected hB0).symm
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F q) := hF_fin q (by omega)
        exact tensor_finite_zmod2 _ _
      · by_cases hq0 : q = 0
        · subst hq0; rw [add_zero] at hpq; subst hpq
          have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F 0) :=
            Module.Finite.equiv (cohomologyZeroEquivOfConnected hF0).symm
          exact tensor_finite_zmod2 _ _
        · have := hsub_mid p q hpq (by omega) (by omega)
          exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩
    exact Module.Finite.equiv (hE2_equiv p q hpq).symm
  have hle_sum := finrank_cohomology_le_sum_E2 (serreDGA (fst B F)) m hE2_fin
  have hsum_eq : (∑ p ∈ Finset.range (m + 1), Module.finrank (ZMod 2) ((serreDGA (fst B F)).E 2 p (m - p))) =
      Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology B m) +
      Module.finrank (ZMod 2) (Mod2CapProduct.Cohomology F m) := by
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hm1 : Finset.range m = Finset.range ((m - 1) + 1) := congrArg Finset.range (by omega)
    rw [hm1, Finset.sum_range_succ']
    have hmid : (∑ k ∈ Finset.range (m - 1),
        Module.finrank (ZMod 2) ((serreDGA (fst B F)).E 2 (k + 1) (m - (k + 1)))) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hkm : k + 1 < m := by have := Finset.mem_range.mp hk; omega
        rw [(hE2_equiv (k + 1) (m - (k + 1)) (by omega)).finrank_eq]
        have := hsub_mid (k + 1) (m - (k + 1)) (by omega) (by omega) (by omega)
        exact Module.finrank_zero_of_subsingleton
    rw [hmid, zero_add, Nat.sub_zero,
      (hE2_equiv 0 m (Nat.zero_add m)).finrank_eq, (hE2_equiv m 0 (Nat.add_zero m)).finrank_eq]
    have e0m : Mod2CapProduct.Cohomology B 0 ⊗[ZMod 2] Mod2CapProduct.Cohomology F m ≃ₗ[ZMod 2]
        Mod2CapProduct.Cohomology F m :=
      (TensorProduct.congr (cohomologyZeroEquivOfConnected hB0) (LinearEquiv.refl _ _)).trans (TensorProduct.lid _ _)
    have em0 : Mod2CapProduct.Cohomology B m ⊗[ZMod 2] Mod2CapProduct.Cohomology F 0 ≃ₗ[ZMod 2]
        Mod2CapProduct.Cohomology B m :=
      (TensorProduct.congr (LinearEquiv.refl _ _) (cohomologyZeroEquivOfConnected hF0)).trans (TensorProduct.rid _ _)
    rw [e0m.finrank_eq, em0.finrank_eq, add_comm]
  have hfin_dga : Module.Finite (ZMod 2) ((serreDGA (fst B F)).Cohomology m) :=
    totalCohomology_finite_of_E2_finite (serreDGA (fst B F)) m hE2_fin
  have hfin_tot : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (B ⊗ F) m) :=
    Module.Finite.equiv (serreDGACohomologyEquiv (fst B F) m)
  let eB : ReducedCohomology B b₀ m ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B m :=
    (LinearEquiv.ofBijective (reducedToAbs B b₀ m) (reducedToAbs_bijective_of_pos B b₀ hm)).trans
      (ssetCohomologyEquiv B m).symm
  let eF : ReducedCohomology F f₀ m ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology F m :=
    (LinearEquiv.ofBijective (reducedToAbs F f₀ m) (reducedToAbs_bijective_of_pos F f₀ hm)).trans
      (ssetCohomologyEquiv F m).symm
  let eBF : ReducedCohomology (B ⊗ F) bf₀ m ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology (B ⊗ F) m :=
    (LinearEquiv.ofBijective (reducedToAbs (B ⊗ F) bf₀ m) (reducedToAbs_bijective_of_pos (B ⊗ F) bf₀ hm)).trans
      (ssetCohomologyEquiv (B ⊗ F) m).symm
  have : Module.Finite (ZMod 2) (ReducedCohomology B b₀ m) := Module.Finite.equiv eB.symm
  have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology F m) := hF_fin m le_rfl
  have : Module.Finite (ZMod 2) (ReducedCohomology F f₀ m) := Module.Finite.equiv eF.symm
  have : Module.Finite (ZMod 2) (ReducedCohomology (B ⊗ F) bf₀ m) := Module.Finite.equiv eBF.symm
  have hle_rank : Module.finrank (ZMod 2) (ReducedCohomology (B ⊗ F) bf₀ m) ≤
      Module.finrank (ZMod 2) (ReducedCohomology B b₀ m × ReducedCohomology F f₀ m) := by
    rw [eBF.finrank_eq, (serreDGACohomologyEquiv (fst B F) m).symm.finrank_eq,
      Module.finrank_prod, eB.finrank_eq, eF.finrank_eq]
    exact le_trans hle_sum (le_of_eq hsum_eq)
  have hge_rank : Module.finrank (ZMod 2) (ReducedCohomology B b₀ m × ReducedCohomology F f₀ m) ≤
      Module.finrank (ZMod 2) (ReducedCohomology (B ⊗ F) bf₀ m) :=
    LinearMap.finrank_le_finrank_of_injective hΦ_inj
  exact ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hge_rank hle_rank)).mp hΦ_inj⟩

/-- Finite left-associated binary product `((Δ[0] ⊗ F 0) ⊗ ⋯) ⊗ F (k - 1)`. -/
def finProdSSet (k : ℕ) : (Fin k → SSet.{0}) → SSet.{0} :=
  match k with
  | 0 => fun _ => Δ[0]
  | k + 1 => fun F => finProdSSet k (fun i => F i.castSucc) ⊗ F (Fin.last k)

/-- Basepoint of `finProdSSet k F`. -/
def finProdBase (k : ℕ) : {F : Fin k → SSet.{0}} → (∀ i, (F i) _⦋0⦌) → (finProdSSet k F) _⦋0⦌ :=
  match k with
  | 0 => fun _ => SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  | k + 1 => fun f₀ => (finProdBase k (fun i => f₀ i.castSucc), f₀ (Fin.last k))

/-- Canonical projection `finProdSSet k F ⟶ F i`. -/
def finProdProj (k : ℕ) {F : Fin k → SSet.{0}} : (i : Fin k) → finProdSSet k F ⟶ F i :=
  match k, F with
  | 0, _ => fun i => Fin.elim0 i
  | k + 1, F => fun i =>
      Fin.lastCases (motive := fun j => (finProdSSet k (fun r => F r.castSucc) ⊗ F (Fin.last k)) ⟶ F j)
        (snd (finProdSSet k (fun j => F j.castSucc)) (F (Fin.last k)))
        (fun j => fst (finProdSSet k (fun r => F r.castSucc)) (F (Fin.last k)) ≫ finProdProj k j) i

lemma finProdProj_last (k : ℕ) (F : Fin (k + 1) → SSet.{0}) :
    finProdProj (k + 1) (F := F) (Fin.last k) = snd (finProdSSet k (fun r => F r.castSucc)) (F (Fin.last k)) := by
  change Fin.lastCases (motive := fun j => (finProdSSet k (fun r => F r.castSucc) ⊗ F (Fin.last k)) ⟶ F j) _ _ (Fin.last k) = _
  exact Fin.lastCases_last

lemma finProdProj_castSucc (k : ℕ) (F : Fin (k + 1) → SSet.{0}) (j : Fin k) :
    finProdProj (k + 1) (F := F) j.castSucc =
      fst (finProdSSet k (fun r => F r.castSucc)) (F (Fin.last k)) ≫ finProdProj k j := by
  change Fin.lastCases (motive := fun j => (finProdSSet k (fun r => F r.castSucc) ⊗ F (Fin.last k)) ⟶ F j) _ _ j.castSucc = _
  exact Fin.lastCases_castSucc j

lemma finProdProj_base (k : ℕ) {F : Fin k → SSet.{0}} (f₀ : ∀ i, (F i) _⦋0⦌) (i : Fin k) :
    (finProdProj k i).app (op ⦋0⦌) (finProdBase k f₀) = f₀ i :=
  match k, F, f₀, i with
  | 0, _, _, i => Fin.elim0 i
  | k + 1, F, f₀, i =>
      Fin.lastCases (motive := fun j => (finProdProj (k + 1) j).app (op ⦋0⦌) (finProdBase (k + 1) f₀) = f₀ j)
        (by rw [finProdProj_last]; rfl)
        (fun j => by rw [finProdProj_castSucc]; exact finProdProj_base k (fun r => f₀ r.castSucc) j) i

/-- Finite product splitting in the stable range (`1 ≤ m < 2 * n`). -/
theorem finProd_reducedCohomology_bijective {k m n : ℕ} {F : Fin k → SSet.{0}}
    (f₀ : ∀ i, (F i) _⦋0⦌) (hmn : m < 2 * n)
    (hF0 : ∀ i, IsEdgeConnected (F i) (f₀ i))
    (hF_van : ∀ i q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (F i) q))
    (hF_fin : ∀ i q, q ≤ m → Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (F i) q)) :
    IsEdgeConnected (finProdSSet k F) (finProdBase k f₀) ∧
    (∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (finProdSSet k F) q)) ∧
    (∀ q ≤ m, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (finProdSSet k F) q)) ∧
    (1 ≤ m → Function.Bijective
      ({ toFun := fun v : (∀ i : Fin k, ReducedCohomology (F i) (f₀ i) m) =>
           ∑ i : Fin k, reducedCohomologyMap (finProdProj k i) (finProdProj_base k f₀ i) m (v i)
         map_add' := fun u v => by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
         map_smul' := fun r v => by simp only [Pi.smul_apply, RingHom.id_apply, map_smul, Finset.smul_sum] } :
        (∀ i : Fin k, ReducedCohomology (F i) (f₀ i) m) →ₗ[ZMod 2]
          ReducedCohomology (finProdSSet k F) (finProdBase k f₀) m)) := by
  induction k with
  | zero =>
    have hpt0 : IsEdgeConnected (Δ[0] : SSet.{0}) (finProdBase 0 f₀) := fun x =>
      ⟨SSet.stdSimplex.objEquiv.symm (toZero ⦋1⦌),
       SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm,
       SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
    have hpt_van : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (Δ[0] : SSet.{0}) q) := fun q hq => by
      have h1 : Subsingleton (NormCohomology (Δ[0] : SSet.{0}) q) := by
        have hnd : ∀ σ : (Δ[0] : SSet.{0}) _⦋q⦌, σ ∈ (Δ[0] : SSet.{0}).degenerate q := fun σ =>
          ⟨0, hq, toZero ⦋q⦌, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌),
           SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm⟩
        have hnc : Subsingleton (NormCochain (Δ[0] : SSet.{0}) q) :=
          ⟨fun a b => Subtype.ext (funext fun σ => (a.2 σ (hnd σ)).trans (b.2 σ (hnd σ)).symm)⟩
        exact ⟨fun x y => Quotient.inductionOn₂' x y fun a b =>
          congrArg (normCohomologyMk Δ[0] q) (Subtype.ext (Subsingleton.elim a.1 b.1))⟩
      exact (normCohomologyEquiv Δ[0] q).symm.toEquiv.subsingleton
    refine ⟨hpt0, fun q hq _ => hpt_van q hq, fun q _ => ?_, fun hm => ?_⟩
    · cases q with
      | zero => exact Module.Finite.equiv (cohomologyZeroEquivOfConnected hpt0).symm
      | succ q' =>
        have : Subsingleton (Mod2CapProduct.Cohomology (finProdSSet 0 F) (q' + 1)) := hpt_van (q' + 1) (Nat.succ_pos q')
        exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩
    · have := hpt_van m hm
      have hred : Subsingleton (ReducedCohomology (Δ[0] : SSet.{0}) (finProdBase 0 f₀) m) :=
        ((LinearEquiv.ofBijective (reducedToAbs Δ[0] (finProdBase 0 f₀) m)
          (reducedToAbs_bijective_of_pos Δ[0] (finProdBase 0 f₀) hm)).trans
          (ssetCohomologyEquiv Δ[0] m).symm).toEquiv.subsingleton
      exact ⟨fun _ _ _ => funext fun i => Fin.elim0 i, fun y => ⟨fun i => Fin.elim0 i, hred.elim _ _⟩⟩
  | succ k ih =>
    let F' : Fin k → SSet.{0} := fun i => F i.castSucc
    let f₀' : ∀ i : Fin k, (F' i) _⦋0⦌ := fun i => f₀ i.castSucc
    obtain ⟨h0', hvan', hfin', hbij'⟩ := ih f₀' (fun i => hF0 i.castSucc)
      (fun i => hF_van i.castSucc) (fun i => hF_fin i.castSucc)
    let B := finProdSSet k F'; let b₀ := finProdBase k f₀'
    let L := F (Fin.last k); let l₀ := f₀ (Fin.last k)
    have hsplit : ∀ q, 1 ≤ q → q ≤ m →
        Function.Bijective
          (LinearMap.coprod
            (reducedCohomologyMap (x₀ := ((b₀, l₀) : (B ⊗ L) _⦋0⦌)) (y₀ := b₀) (fst B L) rfl q)
            (reducedCohomologyMap (x₀ := ((b₀, l₀) : (B ⊗ L) _⦋0⦌)) (y₀ := l₀) (snd B L) rfl q)) :=
      fun q hq1 hqm => prod_reducedCohomology_add_bijective hq1 (by omega) h0' (hF0 (Fin.last k))
        hvan' (hF_van (Fin.last k)) (hfin' q hqm) (fun r hr => hF_fin (Fin.last k) r (by omega))
    have hconn : IsEdgeConnected (B ⊗ L) (b₀, l₀) := isEdgeConnected_prod h0' (hF0 (Fin.last k))
    have hvan : ∀ q, 0 < q → q < n → Subsingleton (Mod2CapProduct.Cohomology (B ⊗ L) q) := fun q hq0 hqn => by
      have hbijq := prod_reducedCohomology_add_bijective (m := q) (n := n) hq0 (by omega) h0' (hF0 (Fin.last k))
        hvan' (hF_van (Fin.last k))
        (letI := hvan' q hq0 hqn; Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩)
        (fun r hr => by
          cases r with
          | zero => exact Module.Finite.equiv (cohomologyZeroEquivOfConnected (hF0 (Fin.last k))).symm
          | succ r' =>
            have := hF_van (Fin.last k) (r' + 1) (Nat.succ_pos r') (by omega)
            exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩)
      have h1 : Subsingleton (ReducedCohomology B b₀ q) :=
        letI := hvan' q hq0 hqn
        ((LinearEquiv.ofBijective (reducedToAbs B b₀ q) (reducedToAbs_bijective_of_pos B b₀ hq0)).trans
          (ssetCohomologyEquiv B q).symm).toEquiv.subsingleton
      have h2 : Subsingleton (ReducedCohomology L l₀ q) :=
        letI := hF_van (Fin.last k) q hq0 hqn
        ((LinearEquiv.ofBijective (reducedToAbs L l₀ q) (reducedToAbs_bijective_of_pos L l₀ hq0)).trans
          (ssetCohomologyEquiv L q).symm).toEquiv.subsingleton
      have h3 : Subsingleton (ReducedCohomology (B ⊗ L) (b₀, l₀) q) :=
        (LinearEquiv.ofBijective _ hbijq).symm.toEquiv.subsingleton
      exact ((LinearEquiv.ofBijective (reducedToAbs (B ⊗ L) (b₀, l₀) q)
        (reducedToAbs_bijective_of_pos (B ⊗ L) (b₀, l₀) hq0)).trans
        (ssetCohomologyEquiv (B ⊗ L) q).symm).symm.toEquiv.subsingleton
    have hfin : ∀ q ≤ m, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology (B ⊗ L) q) := fun q hqm => by
      cases q with
      | zero => exact Module.Finite.equiv (cohomologyZeroEquivOfConnected hconn).symm
      | succ q' =>
        let eB : ReducedCohomology B b₀ (q' + 1) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology B (q' + 1) :=
          (LinearEquiv.ofBijective (reducedToAbs B b₀ (q' + 1)) (reducedToAbs_bijective_of_pos B b₀ (Nat.succ_pos q'))).trans
            (ssetCohomologyEquiv B (q' + 1)).symm
        let eL : ReducedCohomology L l₀ (q' + 1) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology L (q' + 1) :=
          (LinearEquiv.ofBijective (reducedToAbs L l₀ (q' + 1)) (reducedToAbs_bijective_of_pos L l₀ (Nat.succ_pos q'))).trans
            (ssetCohomologyEquiv L (q' + 1)).symm
        let eBL : ReducedCohomology (B ⊗ L) (b₀, l₀) (q' + 1) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology (B ⊗ L) (q' + 1) :=
          (LinearEquiv.ofBijective (reducedToAbs (B ⊗ L) (b₀, l₀) (q' + 1))
            (reducedToAbs_bijective_of_pos (B ⊗ L) (b₀, l₀) (Nat.succ_pos q'))).trans
            (ssetCohomologyEquiv (B ⊗ L) (q' + 1)).symm
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology B (q' + 1)) := hfin' (q' + 1) hqm
        have : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology L (q' + 1)) := hF_fin (Fin.last k) (q' + 1) hqm
        have : Module.Finite (ZMod 2) (ReducedCohomology B b₀ (q' + 1)) := Module.Finite.equiv eB.symm
        have : Module.Finite (ZMod 2) (ReducedCohomology L l₀ (q' + 1)) := Module.Finite.equiv eL.symm
        have : Module.Finite (ZMod 2) (ReducedCohomology (B ⊗ L) (b₀, l₀) (q' + 1)) :=
          Module.Finite.equiv (LinearEquiv.ofBijective _ (hsplit (q' + 1) (Nat.succ_pos q') hqm))
        exact Module.Finite.equiv eBL
    refine ⟨hconn, hvan, hfin, fun hm => ?_⟩
    let splitEquiv : (∀ i : Fin (k + 1), ReducedCohomology (F i) (f₀ i) m) ≃ₗ[ZMod 2]
        (∀ i : Fin k, ReducedCohomology (F' i) (f₀' i) m) × ReducedCohomology L l₀ m :=
      { toFun := fun v => (fun i => v i.castSucc, v (Fin.last k))
        invFun := fun p i => Fin.lastCases p.2 p.1 i
        left_inv := fun v => funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
        right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun _ => by simp) (by simp)
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let ePrev := LinearEquiv.ofBijective _ (hbij' hm)
    let eStep := LinearEquiv.ofBijective _ (hsplit m hm le_rfl)
    let eTot := (splitEquiv.trans (LinearEquiv.prodCongr ePrev (LinearEquiv.refl (ZMod 2) _))).trans eStep
    have heq : (⇑eTot : (∀ i : Fin (k + 1), ReducedCohomology (F i) (f₀ i) m) → _) =
        fun v => ∑ i : Fin (k + 1), reducedCohomologyMap (finProdProj (k + 1) i) (finProdProj_base (k + 1) f₀ i) m (v i) := by
      funext v; rw [Fin.sum_univ_castSucc]
      change reducedCohomologyMap (x₀ := ((b₀, l₀) : (B ⊗ L) _⦋0⦌)) (y₀ := b₀) (fst B L) rfl m
          (∑ i : Fin k, reducedCohomologyMap (finProdProj k i) (finProdProj_base k f₀' i) m (v i.castSucc)) +
        reducedCohomologyMap (x₀ := ((b₀, l₀) : (B ⊗ L) _⦋0⦌)) (y₀ := l₀) (snd B L) rfl m (v (Fin.last k)) = _
      rw [map_sum]; congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 := reducedCohomologyMap_comp_apply (X := B ⊗ L) (Y := B) (Z := F' i)
          (fst B L) (finProdProj k i) (x₀ := ((b₀, l₀) : (B ⊗ L) _⦋0⦌)) (y₀ := b₀) (z₀ := f₀' i)
          rfl (finProdProj_base k f₀' i) m (v i.castSucc)
        exact h1.trans (reducedCohomologyMap_eq_of_hom_eq (finProdProj_castSucc k F i).symm _ _ m (v i.castSucc))
      · exact reducedCohomologyMap_eq_of_hom_eq (finProdProj_last k F).symm _ _ m (v (Fin.last k))
    change Function.Bijective (fun v : (∀ i : Fin (k + 1), ReducedCohomology (F i) (f₀ i) m) =>
      ∑ i : Fin (k + 1), reducedCohomologyMap (finProdProj (k + 1) i) (finProdProj_base (k + 1) f₀ i) m (v i))
    rw [← heq]; exact eTot.bijective

/-- Construct a simplex in `finProdSSet k G` from its factor projections. -/
def finProdMk (k : ℕ) {G : Fin k → SSet.{0}} (q : SimplexCategoryᵒᵖ)
    (v : ∀ r : Fin k, (G r).obj q) : (finProdSSet k G).obj q :=
  match k, G, v with
  | 0, _, _ => SSet.stdSimplex.objEquiv.symm (toZero q.unop)
  | k + 1, _, v => (finProdMk k q (fun j => v j.castSucc), v (Fin.last k))

lemma finProdMk_nat (k : ℕ) {G : Fin k → SSet.{0}} {q₁ q₂ : SimplexCategoryᵒᵖ} (φ : q₁ ⟶ q₂)
    (v : ∀ r : Fin k, (G r).obj q₁) :
    finProdMk k q₂ (fun r => (G r).map φ (v r)) = (finProdSSet k G).map φ (finProdMk k q₁ v) :=
  match k, G, v with
  | 0, _, _ => SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  | k + 1, _, v => Prod.ext (finProdMk_nat k φ (fun j => v j.castSucc)) rfl

lemma finProdMk_proj (k : ℕ) {G : Fin k → SSet.{0}} (q : SimplexCategoryᵒᵖ)
    (v : ∀ r : Fin k, (G r).obj q) (r : Fin k) :
    (finProdProj k r).app q (finProdMk k q v) = v r :=
  match k, G, v, r with
  | 0, _, _, r => Fin.elim0 r
  | k + 1, _, v, r =>
      Fin.lastCases (motive := fun j => (finProdProj (k + 1) j).app q (finProdMk (k + 1) q v) = v j)
        (by rw [finProdProj_last]; rfl)
        (fun j => by rw [finProdProj_castSucc]; exact finProdMk_proj k q (fun u => v u.castSucc) j) r

lemma finProdProj_mk (k : ℕ) {G : Fin k → SSet.{0}} (q : SimplexCategoryᵒᵖ)
    (y : (finProdSSet k G).obj q) :
    finProdMk k q (fun r => (finProdProj k r).app q y) = y :=
  match k, G, y with
  | 0, _, _ => SSet.stdSimplex.ext _ _ fun _ => (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  | k + 1, G, ⟨y₁, y₂⟩ => Prod.ext
      ((by congr 1; funext j
           have h := finProdProj_castSucc k G j
           exact congrArg (fun f : finProdSSet (k + 1) G ⟶ G j.castSucc => f.app q (y₁, y₂)) h :
        finProdMk k (G := fun j => G j.castSucc) q (fun j => (finProdProj (k + 1) j.castSucc).app q (y₁, y₂)) =
        finProdMk k (G := fun j => G j.castSucc) q (fun j => (finProdProj k j).app q y₁)).trans
        (finProdProj_mk k q y₁))
      (congrArg (fun f : finProdSSet (k + 1) G ⟶ G (Fin.last k) => f.app q (y₁, y₂)) (finProdProj_last k G))

/-- Concrete sanity check: `H̃^2(K(ℤ/2, 2) ⊗ K(ℤ/2, 2); 𝔽₂)` has dimension `2`. -/
theorem stableProductCohomology_sanity :
    Module.finrank (ZMod 2)
      (ReducedCohomology (simplicialEM (ZMod 2) 2 ⊗ simplicialEM (ZMod 2) 2)
        (simplicialEMBase (ZMod 2) 2, simplicialEMBase (ZMod 2) 2) 2) = 2 := by
  let K2 := simplicialEM (ZMod 2) 2; let k0 := simplicialEMBase (ZMod 2) 2
  have hconn : IsEdgeConnected K2 k0 := isEdgeConnected_of_kanPi_zero (kanPi_simplicialEM_ne (ZMod 2) (by omega))
  have hvan : ∀ q, 0 < q → q < 2 → Subsingleton (Mod2CapProduct.Cohomology K2 q) := fun q hq0 hq2 =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) k0 hq0 hq2 fun _ hk => kanPi_simplicialEM_ne (ZMod 2) (by omega))
  have hfin2 : Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K2 2) := by
    have : Module.Finite (ZMod 2) (steenrodDeg 0) := Module.Finite.of_basis (admissibleBasis 0)
    exact Module.Finite.equiv (SerreKZ2.serre_KZ2_stable_equiv 2 0 (by omega))
  have hfin : ∀ q ≤ 2, Module.Finite (ZMod 2) (Mod2CapProduct.Cohomology K2 q) := fun q hq => by
    interval_cases q
    · exact Module.Finite.equiv (cohomologyZeroEquivOfConnected hconn).symm
    · have := hvan 1 (by omega) (by omega)
      exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] _) fun x => ⟨0, Subsingleton.elim 0 x⟩
    · exact hfin2
  have hbij := prod_reducedCohomology_add_bijective (m := 2) (n := 2) (by omega) (by omega)
    hconn hconn hvan hvan hfin2 hfin
  let e1 : ReducedCohomology K2 k0 2 ≃ₗ[ZMod 2] steenrodDeg 0 :=
    ((LinearEquiv.ofBijective (reducedToAbs K2 k0 2) (reducedToAbs_bijective_of_pos K2 k0 (by omega))).trans
      (ssetCohomologyEquiv K2 2).symm).trans (SerreKZ2.serre_KZ2_stable_equiv 2 0 (by omega)).symm
  have : Module.Finite (ZMod 2) (steenrodDeg 0) := Module.Finite.of_basis (admissibleBasis 0)
  have : Module.Finite (ZMod 2) (ReducedCohomology K2 k0 2) := Module.Finite.equiv e1.symm
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_prod, e1.finrank_eq, finrank_steenrodDeg_zero]

end SymmetryPhysics.Topology.GeometricBordism.StableProductCohomology
