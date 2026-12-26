/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBase

/-!
# Relative Normalized Simplicial Cohomology and Simplex Künneth Equivalence

Proves the relative simplex Künneth equivalence for mod-2 normalized simplicial cochains:

1. **Relative normalized cohomology (`NormRelCohomology S A n`):** normalized cochains vanishing
   on a subcomplex `A : S.Subcomplex`, coboundary, cocycles, coboundaries, and functoriality.
2. **Fundamental simplex and face cocycles (`omegaCochain`, `omegaFace`, `coboundary_omegaFace`):**
   the generator `ω_p ∈ N^p(Δ[p], ∂Δ[p])` and face extensions `ωFace p i ∈ N^p(Δ[p+1], Λ[p+1, i])`
   satisfying `δ(ωFace p i) = ω_{p+1}`.
3. **Horn acyclicity (`normRelCohomology_horn_subsingleton`):** normalized relative cohomology
   of `(Δ[p+1] ⊗ F, Λ[p+1, 0] ⊗ F)` vanishes in all degrees via prism homotopy.
4. **Simplex Künneth equivalence (`crossOmegaEquiv`):** right cross-product with `ω_p` induces
   `NormCohomology F q ≃ₗ[ZMod 2] NormRelCohomology (Δ[p] ⊗ F) (prodSubcomplex ∂Δ[p] F) (q + p)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

/-! ### 1. Relative Normalized Cohomology and Fundamental Face Cocycles -/

/-- Normalized `n`-cochains on `S` vanishing on a subcomplex `A : S.Subcomplex`. -/
def NormRelCochain (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule (ZMod 2) (NormCochain S n) where
  carrier := { α | ∀ σ ∈ A.obj (op ⦋n⦌), α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]

lemma normCoboundary_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    {α : NormCochain S n} (hα : α ∈ NormRelCochain S A n) :
    normCoboundary S n α ∈ NormRelCochain S A (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), α.1 (S.δ i σ) = 0
  exact Finset.sum_eq_zero fun i _ => hα _ (A.map (SimplexCategory.δ i).op hσ)

def normRelCoboundary (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    NormRelCochain S A n →ₗ[ZMod 2] NormRelCochain S A (n + 1) :=
  (normCoboundary S n).restrict fun _ h => normCoboundary_mem_rel S A n h

def normRelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (NormRelCochain S A n) := LinearMap.ker (normRelCoboundary S A n)

def normRelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod 2) (normRelCocycles S A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((normRelCoboundary S A m).codRestrict (normRelCocycles S A (m + 1))
      fun α => Subtype.ext (normCoboundary_normCoboundary S m α.1))

abbrev NormRelCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  normRelCocycles S A n ⧸ normRelCoboundaries S A n

def normRelCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    normRelCocycles S A n →ₗ[ZMod 2] NormRelCohomology S A n := (normRelCoboundaries S A n).mkQ

def normRelCochainMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌))
    (n : ℕ) : NormRelCochain S₂ A₂ n →ₗ[ZMod 2] NormRelCochain S₁ A₁ n :=
  (normCochainMap f n).restrict fun _ hα σ hσ => hα _ (hf n σ hσ)

def normRelCohomologyMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌))
    (n : ℕ) : NormRelCohomology S₂ A₂ n →ₗ[ZMod 2] NormRelCohomology S₁ A₁ n :=
  Submodule.mapQ (normRelCoboundaries S₂ A₂ n) (normRelCoboundaries S₁ A₁ n)
    ((normRelCochainMap f hf n).restrict fun α hα => Subtype.ext <| by
      change normCoboundary S₁ n (normCochainMap f n α.1) = 0
      rw [← normCochainMap_coboundary, show normCoboundary S₂ n α.1 = 0 from congrArg Subtype.val hα, map_zero])
    (by cases n with
      | zero => simp [normRelCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact ⟨normRelCochainMap f hf m β, Subtype.ext (Subtype.ext (normCochainMap_coboundary f m β.1).symm)⟩)

/-- Product subcomplex `A ⊗ F` inside `X ⊗ F`. -/
def prodSubcomplex {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) : (X ⊗ F).Subcomplex where
  obj q := { x | x.1 ∈ A.obj q }; map f _ hx := A.map f hx

/-- Right cross-product `NormCochain F q → NormRelCochain X A p → NormRelCochain (X ⊗ F) (A ⊗ F) (q + p)`. -/
def relCrossCochain {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) {q p : ℕ}
    (α : NormCochain F q) (ω : NormRelCochain X A p) :
    NormRelCochain (X ⊗ F) (prodSubcomplex A F) (q + p) :=
  ⟨normCup (X ⊗ F) (normCochainMap (snd X F) q α) (normCochainMap (fst X F) p ω.1), fun σ hσ => by
    change α.1 (F.map (frontFace q p).op σ.2) * ω.1.1 (X.map (backFace q p).op σ.1) = 0
    rw [ω.2 _ (A.map (backFace q p).op hσ), mul_zero]⟩

private lemma horn_mem_boundary {n d : ℕ} {i : Fin (n + 1)} {s : Δ[n] _⦋d⦌}
    (h : s ∈ (SSet.horn n i).obj (op ⦋d⦌)) : s ∈ (SSet.boundary n).obj (op ⦋d⦌) := by
  rw [SSet.mem_horn_iff_notMem_range] at h; rw [SSet.mem_boundary_iff_notMem_range]
  rcases h with ⟨j, _, hj⟩; exact ⟨j, hj⟩

/-- Fundamental relative `p`-cocycle `ω_p ∈ N^p(Δ[p], ∂Δ[p])`, equal to `1` on `id ⦋p⦌`. -/
def omegaCochain (p : ℕ) : NormRelCochain Δ[p] (SSet.boundary p) p :=
  ⟨⟨fun σ => by classical exact if σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      classical
      dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = 𝟙 ⦋p⦌ := by
        ext i; exact congrArg Fin.val (congrArg (fun w => w i) (hτ.trans h))
      have : Mono φ := mono_of_mono_fac hid
      have hle : p ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    classical
    dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_boundary_iff_notMem_range] at hσ; rcases hσ with ⟨j, hj⟩; exact hj ⟨j, rfl⟩⟩

lemma omegaCochain_cocycle (p : ℕ) : normRelCoboundary Δ[p] (SSet.boundary p) p (omegaCochain p) = 0 :=
  Subtype.ext <| Subtype.ext <| funext fun σ => coboundary_mem_normCochain Δ[p] p (omegaCochain p).1.2 σ
    ⟨p, Nat.lt_succ_self p, SSet.stdSimplex.objEquiv σ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌),
      SSet.stdSimplex.ext _ _ fun _ => rfl⟩

/-- Face `p`-cochain `ωFace p i ∈ N^p(Δ[p+1], Λ[p+1, i])` supported on the `i`-th face `δ_i`. -/
def omegaFace (p : ℕ) (i : Fin (p + 2)) : NormRelCochain Δ[p + 1] (SSet.horn (p + 1) i) p :=
  ⟨⟨fun σ => by classical exact if σ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      classical
      dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = SimplexCategory.δ i := by
        ext k; exact congrArg Fin.val (congrArg (fun w => w k) (hτ.trans h))
      have : Mono (φ ≫ SSet.stdSimplex.objEquiv τ) := hid ▸ inferInstance
      have : Mono φ := mono_of_mono φ (SSet.stdSimplex.objEquiv τ)
      have hle : p ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    classical
    dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_horn_iff_notMem_range] at hσ
    rcases hσ with ⟨j, hji, hj⟩; rcases Fin.exists_succAbove_eq hji with ⟨k, hk⟩; exact hj ⟨k, hk⟩⟩

/-- Every face cochain `omegaFace p i` has coboundary `omegaCochain (p + 1)`. -/
lemma coboundary_omegaFace (p : ℕ) (i : Fin (p + 2)) :
    Mod2CapProduct.coboundary Δ[p + 1] p (omegaFace p i).1.1 = (omegaCochain (p + 1)).1.1 := by
  funext σ; by_cases hσ : σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)
  · subst hσ; classical
    rw [Mod2CapProduct.coboundary_apply, Finset.sum_eq_single i]
    · have hi : Δ[p + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)) =
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) := SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [hi]; change (if _ = _ then (1 : ZMod 2) else 0) = (if _ = _ then 1 else 0); rw [if_pos rfl, if_pos rfl]
    · intro j _ hji
      exact (omegaFace p i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr
        ⟨j, hji, fun ⟨k, hk⟩ => Fin.succAbove_ne j k hk⟩)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hdeg : σ ∈ Δ[p + 1].degenerate (p + 1)
    · rw [coboundary_mem_normCochain Δ[p + 1] p (omegaFace p i).1.2 σ hdeg, (omegaCochain (p + 1)).1.2 σ hdeg]
    · exfalso; apply hσ; apply SSet.stdSimplex.objEquiv.injective
      have : Mono (SSet.stdSimplex.objEquiv σ) :=
        (SSet.stdSimplex.mem_nonDegenerate_iff_mono σ).mp (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate])
      exact SimplexCategory.eq_id_of_mono (SSet.stdSimplex.objEquiv σ)

private lemma relCross_cocycle (p q : ℕ) (F : SSet.{0}) (α : normCocycles F q) :
    normRelCoboundary (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p)
      (relCrossCochain (SSet.boundary p) F α.1 (omegaCochain p)) = 0 := Subtype.ext <| Subtype.ext <| by
  change Mod2CapProduct.coboundary (Δ[p] ⊗ F) (q + p)
    (cochainCup (Δ[p] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p] F) q α.1.1)
      (Mod2CapProduct.cochainMap (fst Δ[p] F) p (omegaCochain p).1.1)) = 0
  rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
    show Mod2CapProduct.coboundary Δ[p] p (omegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle p),
    show Mod2CapProduct.coboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp

private lemma cochainCast_cochainCast (S : SSet.{0}) {a b c : ℕ} (h1 : a = b) (h2 : b = c)
    (x : Mod2Cochain S a) : cochainCast S h2 (cochainCast S h1 x) = cochainCast S (h1.trans h2) x := by
  subst h1; subst h2; simp [cochainCast_refl]

private lemma relCross_coboundary (p m : ℕ) (F : SSet.{0}) (β : NormCochain F m) :
    (⟨relCrossCochain (SSet.boundary p) F (normCoboundary F m β) (omegaCochain p),
      relCross_cocycle p (m + 1) F ⟨normCoboundary F m β, normCoboundary_normCoboundary F m β⟩⟩ :
        normRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (m + 1 + p)) ∈
      normRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (m + 1 + p) := by
  have hcast : m + p + 1 = m + 1 + p := (Nat.add_right_comm m 1 p).symm
  have hmem : ∀ (N : ℕ) (h : m + p + 1 = N) (z : normRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N),
      cochainCast (Δ[p] ⊗ F) h (Mod2CapProduct.coboundary (Δ[p] ⊗ F) (m + p)
        (relCrossCochain (SSet.boundary p) F β (omegaCochain p)).1.1) = z.1.1.1 →
      z ∈ normRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N := by
    rintro _ rfl z hz; refine ⟨relCrossCochain (SSet.boundary p) F β (omegaCochain p), Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    rwa [cochainCast_refl] at hz
  refine hmem (m + 1 + p) hcast _ ?_
  change cochainCast (Δ[p] ⊗ F) hcast (Mod2CapProduct.coboundary (Δ[p] ⊗ F) (m + p)
    (cochainCup (Δ[p] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p] F) m β.1)
      (Mod2CapProduct.cochainMap (fst Δ[p] F) p (omegaCochain p).1.1))) = _
  rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
    show Mod2CapProduct.coboundary Δ[p] p (omegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle p)]
  have hz : cochainCup (Δ[p] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p] F) m β.1)
      (Mod2CapProduct.cochainMap (fst Δ[p] F) (p + 1) 0) = 0 := funext fun _ => by change _ * (0 : ZMod 2) = 0; exact mul_zero _
  rw [hz, add_zero, cochainCast_cochainCast, cochainCast_refl]; rfl

/-- Right cross-product with `ω_p`: `H_N^q(F) →ₗ H_N^{q+p}(Δ[p] ⊗ F, ∂Δ[p] ⊗ F)`. -/
def crossOmegaMap (p q : ℕ) (F : SSet.{0}) :
    NormCohomology F q →ₗ[ZMod 2] NormRelCohomology (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
  Submodule.mapQ (normCoboundaries F q) (normRelCoboundaries _ _ (q + p))
    { toFun := fun α => ⟨relCrossCochain (SSet.boundary p) F α.1 (omegaCochain p), relCross_cocycle p q F α⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [relCrossCochain, normCup])))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [relCrossCochain, normCup]))) }
    (by cases q with
      | zero => simp [normCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact relCross_coboundary p m F β)

/-! ### 2. Acyclicity of `(Δ[p+1] ⊗ F, Λ[p+1, 0] ⊗ F)` and `crossOmegaEquiv` -/

private lemma objMk₁_eq_of_iff {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 1)) (j : Fin (n + 3)) (r : Fin (n + 2))
    (h : (b.predAbove r : ℕ) < a.1 ↔ (r : ℕ) < j.1) :
    ((Δ[1] : SSet.{0}).σ b (SSet.stdSimplex.objMk₁.{0} a)) r = (SSet.stdSimplex.objMk₁.{0} j) r := by
  change (SSet.stdSimplex.objMk₁.{0} a) (b.predAbove r) = (SSet.stdSimplex.objMk₁.{0} j) r
  by_cases hr : (r : ℕ) < j.1
  · rw [SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} j r (by change r.1 < j.1; exact hr),
      SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} a (b.predAbove r) (by change (b.predAbove r).1 < a.1; exact h.mpr hr)]
  · rw [SSet.stdSimplex.objMk₁_of_le_castSucc.{0} j r (by change j.1 ≤ r.1; omega),
      SSet.stdSimplex.objMk₁_of_le_castSucc.{0} a (b.predAbove r) (by change a.1 ≤ (b.predAbove r).1; have := mt h.mp hr; omega)]

private lemma prismHomotopy_mem_norm (S : SSet.{0}) (m : ℕ) {η : Mod2Cochain (S ⊗ Δ[1]) (m + 1)}
    (hη : η ∈ NormCochain (S ⊗ Δ[1]) (m + 1)) : prismHomotopy (ZMod 2) S m η ∈ NormCochain S m := by
  intro σ hσ; cases m with
  | zero => simp at hσ
  | succ m' =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ; rcases hσ with ⟨j, τ, rfl⟩
    change ∑ k : Fin (m' + 2), (-1 : ℤ) ^ (k : ℕ) • η (S.σ k (S.σ j τ), SSet.stdSimplex.objMk₁ k.succ.castSucc) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    suffices hdeg : (S.σ k (S.σ j τ), SSet.stdSimplex.objMk₁ k.succ.castSucc) ∈ (S ⊗ Δ[1]).degenerate (m' + 2) by
      rw [hη _ hdeg, smul_zero]
    by_cases hkj : k.1 ≤ j.1
    · let k0 : Fin (m' + 1) := ⟨k.1, by omega⟩
      have hk0 : k0.castSucc = k := Fin.ext rfl
      refine ⟨m' + 1, Nat.lt_succ_self _, SimplexCategory.σ j.succ, (S.σ k0 τ, SSet.stdSimplex.objMk₁ k.succ),
        Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun r => objMk₁_eq_of_iff k.succ j.succ k.succ.castSucc r ?_)⟩
      · rw [← hk0]; exact (ConcreteCategory.congr_hom (S.σ_comp_σ (i := k0) (j := j) hkj) τ).symm
      · simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | omega | simp <;> omega
    · let k' : Fin (m' + 1) := ⟨k.1 - 1, by omega⟩
      have hk'_val : k'.1 = k.1 - 1 := rfl
      refine ⟨m' + 1, Nat.lt_succ_self _, SimplexCategory.σ j.castSucc, (S.σ k' τ, SSet.stdSimplex.objMk₁ k'.succ.castSucc),
        Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun r => objMk₁_eq_of_iff k'.succ.castSucc j.castSucc k.succ.castSucc r ?_)⟩
      · have hk : k'.succ = k := Fin.ext (by change k.1 - 1 + 1 = k.1; omega)
        rw [← hk]; exact ConcreteCategory.congr_hom (S.σ_comp_σ (i := j) (j := k') (by change j.1 ≤ k.1 - 1; omega)) τ
      · simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hk'_val]; split_ifs <;> first | omega | (simp; omega)

private def coneHomotopyMap (p : ℕ) : Δ[p + 1] ⊗ Δ[1] ⟶ Δ[p + 1] where
  app q := TypeCat.ofHom fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then 0 else (SSet.stdSimplex.objEquiv x.1).toOrderHom i,
     fun a b hab => by
      dsimp only
      have ht := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hab
      have hv := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (le_trans ht (le_of_eq h3)) (Fin.zero_le _)) h1
      · exact hv⟩)
  naturality _ _ _ := by ext ⟨_, _⟩; apply SSet.stdSimplex.objEquiv.injective; ext i; rfl

/-- Acyclicity of `(Δ[p+1] ⊗ F, Λ[p+1, 0] ⊗ F)` on normalized relative cohomology. -/
theorem normRelCohomology_horn_subsingleton (p n : ℕ) (F : SSet.{0}) :
    Subsingleton (NormRelCohomology (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n) := by
  have h10 : (1 : Fin (p + 2)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : NormRelCohomology (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n, z = 0 from
    (this x).trans (this y).symm
  intro z; refine Quotient.inductionOn' z fun α => ?_; change normRelCohomologyMk _ _ n α = 0
  let H : (Δ[p + 1] ⊗ F) ⊗ Δ[1] ⟶ Δ[p + 1] ⊗ F :=
    { app := fun q => TypeCat.ofHom fun x => ((coneHomotopyMap p).app q (x.1.1, x.2), x.1.2), naturality := fun _ _ _ => rfl }
  have hH_horn : ∀ {m : ℕ} (x : ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) _⦋m⦌),
      x.1.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) → (H.app (op ⦋m⦌) x).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) := by
    intro m x hx; rw [SSet.mem_horn_iff_notMem_range] at hx ⊢; rcases hx with ⟨j, hj0, hj⟩
    refine ⟨j, hj0, fun ⟨i, hi⟩ => ?_⟩
    change (if x.2 i = 0 then (0 : Fin (p + 2)) else x.1.1 i) = j at hi
    split_ifs at hi; exact hj0 hi.symm; exact hj ⟨i, hi⟩
  have hH0 : ∀ {m : ℕ} (x : (Δ[p + 1] ⊗ F) _⦋m⦌),
      (H.app (op ⦋m⦌) ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) x)).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) := fun x =>
    (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨i, hi⟩ => by
      have h0 : ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x).2 i = 0 := rfl
      have hval : (H.app (op ⦋_⦌) ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x)).1 i = 0 := by
        change (if ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x).2 i = 0 then (0 : Fin (p + 2)) else x.1 i) = 0
        rw [if_pos h0]
      exact h10 (hi.symm.trans hval)⟩
  have hH1 : SSet.ι₁ (X := Δ[p + 1] ⊗ F) ≫ H = 𝟙 (Δ[p + 1] ⊗ F) := by
    apply NatTrans.ext; funext q; obtain ⟨⟨m⟩⟩ := q; ext ⟨a, b⟩; apply Prod.ext
    · exact SSet.stdSimplex.ext _ _ fun i => by
        have h1 : ((SSet.ι₁ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 1 := rfl
        change (if ((SSet.ι₁ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 then (0 : Fin (p + 2)) else a i) = a i
        rw [h1, if_neg one_ne_zero]
    · rfl
  cases n with
  | zero =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr; refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_
    let e : (Δ[p + 1] ⊗ F) _⦋1⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := 1) (m := p + 1)
      ⟨fun i => if i = 0 then 0 else x.1 0, fun a b hab => by
        dsimp only; fin_cases a <;> fin_cases b; exact le_rfl; exact Fin.zero_le _; exact absurd hab (by decide); exact le_rfl⟩), F.σ 0 x.2)
    have hd : Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) 0 α.1.1.1 e = 0 := congrFun (congrArg (fun z => z.1.1) α.2) e
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_two] at hd
    have he0 : (Δ[p + 1] ⊗ F).δ 0 e = x := Prod.ext
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; change (if (1 : Fin 2) = 0 then 0 else x.1 0) = x.1 0; rfl)
      (by have h2 := ConcreteCategory.congr_hom (F.δ_comp_σ_self (i := (0 : Fin 1))) x.2; exact h2)
    have he1 : ((Δ[p + 1] ⊗ F).δ 1 e).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋0⦌) :=
      (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨i, hi⟩ => by fin_cases i; exact h10 hi.symm⟩
    rw [he0, α.1.2 _ he1, add_zero] at hd; exact hd
  | succ m =>
    let η : Mod2Cochain ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) (m + 1) := Mod2CapProduct.cochainMap H (m + 1) α.1.1.1
    let β : NormCochain (Δ[p + 1] ⊗ F) m := ⟨prismHomotopy (ZMod 2) (Δ[p + 1] ⊗ F) m η,
      prismHomotopy_mem_norm _ m (cochainMap_mem_normCochain H (m + 1) α.1.1.2)⟩
    have hβ : β ∈ NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) m := fun σ hσ => by
      change ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
        α.1.1.1 (H.app (op ⦋m + 1⦌) (((Δ[p + 1] ⊗ F).σ k σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : ((Δ[p + 1] ⊗ F).σ k σ).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m + 1⦌) :=
        (SSet.horn (p + 1) 0).map (SimplexCategory.σ k).op hσ
      have hval : α.1.1.1 (H.app (op ⦋m + 1⦌) (((Δ[p + 1] ⊗ F).σ k σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0 :=
        α.1.2 _ (hH_horn (((Δ[p + 1] ⊗ F).σ k σ), SSet.stdSimplex.objMk₁ k.succ.castSucc) hk)
      rw [hval, smul_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β, hβ⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    have hid := prismHomotopy_identity (ZMod 2) (Δ[p + 1] ⊗ F) m η
    rw [coboundary_zmod2_eq, coboundary_zmod2_eq] at hid
    have hdη : Mod2CapProduct.coboundary ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← Mod2CapProduct.cochainMap_coboundary,
        show Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (m + 1) α.1.1.1 = 0 from congrArg (fun z => z.1.1) α.2, map_zero]
    have hι0 : SimplicialEM.cochainMap (ZMod 2) SSet.ι₀ (m + 1) η = 0 := funext fun σ => α.1.2 _ (hH0 σ)
    have hι1 : SimplicialEM.cochainMap (ZMod 2) SSet.ι₁ (m + 1) η = α.1.1.1 := by
      funext σ; change α.1.1.1 ((SSet.ι₁ ≫ H).app (op ⦋m + 1⦌) σ) = α.1.1.1 σ; rw [hH1]; rfl
    rw [hdη, map_zero, add_zero, hι1, hι0, sub_zero] at hid; exact hid

private def d0Prod (p : ℕ) (F : SSet.{0}) : Δ[p] ⊗ F ⟶ Δ[p + 1] ⊗ F where
  app q := TypeCat.ofHom fun x => ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app q x.1, x.2)
  naturality _ _ _ := rfl

private lemma d0Prod_bd (p : ℕ) (F : SSet.{0}) (n : ℕ) (x : (Δ[p] ⊗ F) _⦋n⦌)
    (hx : x ∈ (prodSubcomplex (SSet.boundary p) F).obj (op ⦋n⦌)) :
    (d0Prod p F).app (op ⦋n⦌) x ∈ (prodSubcomplex (SSet.horn (p + 1) 0) F).obj (op ⦋n⦌) := by
  change x.1 ∈ (SSet.boundary p).obj (op ⦋n⦌) at hx
  change ((d0Prod p F).app (op ⦋n⦌) x).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋n⦌)
  rw [SSet.mem_boundary_iff_notMem_range] at hx; rw [SSet.mem_horn_iff_notMem_range]
  rcases hx with ⟨j, hj⟩; exact ⟨j.succ, Fin.succ_ne_zero j, fun ⟨i, hi⟩ => hj ⟨i, Fin.succ_injective _ hi⟩⟩

private lemma d0Prod_inj (p : ℕ) (F : SSet.{0}) (n : ℕ) : Function.Injective ((d0Prod p F).app (op ⦋n⦌)) :=
  fun _ _ h => Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun z => z.1 i) h))
    (congrArg (fun z => z.2) h)

private lemma d0Prod_ext (p : ℕ) (F : SSet.{0}) {n : ℕ}
    (β : NormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n) :
    ∃ βExt : NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n,
      normRelCochainMap (d0Prod p F) (d0Prod_bd p F) n βExt = β := by
  classical
  let f : Mod2Cochain (Δ[p + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[p] ⊗ F) _⦋n⦌, (d0Prod p F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_d0 : ∀ x : (Δ[p] ⊗ F) _⦋n⦌, f ((d0Prod p F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x' : (Δ[p] ⊗ F) _⦋n⦌, (d0Prod p F).app (op ⦋n⦌) x' = (d0Prod p F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, d0Prod_inj p F n hx.choose_spec]
  have hf_norm : f ∈ NormCochain (Δ[p + 1] ⊗ F) n := fun y hydeg => by
    simp only [f]; split_ifs with hy
    · rw [SSet.mem_degenerate_iff] at hydeg; rcases hydeg with ⟨m, hm, ψ, hψ, z, hz⟩
      have hz0 : ∀ i : Fin (m + 1), z.1 i ≠ 0 := fun i hi => by
        rcases (SimplexCategory.epi_iff_surjective (f := ψ)).mp hψ i with ⟨k, hk⟩
        have h3 : ((Δ[p + 1] ⊗ F).map ψ.op z).1 k = 0 := by change z.1 (ψ.toOrderHom k) = 0; rw [hk, hi]
        exact Fin.succ_ne_zero _ ((congrArg (fun w => w.1 k) hy.choose_spec).trans ((congrArg (fun w => w.1 k) hz.symm).trans h3))
      let z' : (Δ[p] ⊗ F) _⦋m⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun i => (z.1 i).pred (hz0 i), fun a b hab => by
          have hmon : (z.1 a).1 ≤ (z.1 b).1 := SSet.stdSimplex.monotone_apply z.1 hab
          change (z.1 a).1 - 1 ≤ (z.1 b).1 - 1; omega⟩), z.2)
      have hz' : (d0Prod p F).app (op ⦋m⦌) z' = z := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (z.1 i) (hz0 i)) rfl
      have hchoose : (Δ[p] ⊗ F).map ψ.op z' = hy.choose := d0Prod_inj p F n <| by
        have hnat := ConcreteCategory.congr_hom ((d0Prod p F).naturality ψ.op) z'
        change (d0Prod p F).app (op ⦋n⦌) ((Δ[p] ⊗ F).map ψ.op z') = (Δ[p + 1] ⊗ F).map ψ.op ((d0Prod p F).app (op ⦋m⦌) z') at hnat
        rw [hnat, hz', hz, hy.choose_spec]
      exact β.1.2 hy.choose ⟨m, hm, ψ, z', hchoose⟩
    · rfl
  have hf_horn : (⟨f, hf_norm⟩ : NormCochain (Δ[p + 1] ⊗ F) n) ∈
      NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n := fun y hyh => by
    simp only [f]; split_ifs with hy
    · change y.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋n⦌) at hyh
      rw [SSet.mem_horn_iff_notMem_range] at hyh; rcases hyh with ⟨j, hj0, hj⟩
      refine β.2 hy.choose ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j.pred hj0, fun ⟨i, hi⟩ => hj ⟨i, ?_⟩⟩)
      rw [← congrArg (fun w => w.1 i) hy.choose_spec]; change (hy.choose.1 i).succ = j; rw [hi, Fin.succ_pred]
    · rfl
  exact ⟨⟨⟨f, hf_norm⟩, hf_horn⟩, Subtype.ext (Subtype.ext (funext hf_d0))⟩

private lemma d0Prod_coboundary_of_horn_cocycle (p n : ℕ) (F : SSet.{0})
    (γ : NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n)
    (hdγ : normRelCoboundary _ _ n γ = 0)
    (c : normRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n)
    (hc : normRelCochainMap (d0Prod p F) (d0Prod_bd p F) n γ = c.1) :
    normRelCohomologyMk _ _ n c = 0 := by
  cases n with
  | zero =>
    have hγ0 : γ = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (normRelCohomology_horn_subsingleton p 0 F) (normRelCohomologyMk _ _ 0 ⟨γ, hdγ⟩) 0))
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (by rw [← hc, hγ0, map_zero]; rfl))
  | succ r =>
    rcases (Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (normRelCohomology_horn_subsingleton p (r + 1) F) (normRelCohomologyMk _ _ (r + 1) ⟨γ, hdγ⟩) 0)
      with ⟨ν, hν⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨normRelCochainMap (d0Prod p F) (d0Prod_bd p F) r ν, Subtype.ext ?_⟩
    rw [← hc]; refine Subtype.ext ?_
    change normCoboundary (Δ[p] ⊗ F) r (normCochainMap (d0Prod p F) r ν.1) = normCochainMap (d0Prod p F) (r + 1) γ.1
    rw [← normCochainMap_coboundary]; exact congrArg (normCochainMap (d0Prod p F) (r + 1)) (congrArg (fun z => z.1.1) hν)

private lemma d0Prod_rel_lift (p n : ℕ) (F : SSet.{0})
    (γ αExt : NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n)
    (c₁ c₂ : normRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n)
    (hc₁ : c₁.1 = normRelCochainMap (d0Prod p F) (d0Prod_bd p F) n αExt)
    (hc₂ : c₂.1 = normRelCochainMap (d0Prod p F) (d0Prod_bd p F) n γ)
    (heq : normRelCohomologyMk _ _ n c₁ = normRelCohomologyMk _ _ n c₂) :
    ∃ ν : NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n,
      normRelCoboundary _ _ n ν = 0 ∧ normRelCochainMap (d0Prod p F) (d0Prod_bd p F) n (γ + αExt + ν) = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [normRelCoboundaries, Submodule.mem_bot] at hdiff
    refine ⟨0, map_zero _, ?_⟩
    rw [add_zero, map_add, ← hc₁, ← hc₂]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    have h1 := congrFun (congrArg (fun z => z.1.1.1) hdiff) σ
    change c₁.1.1.1 σ - c₂.1.1.1 σ = 0 at h1; rw [zmod2_sub_eq_add, add_comm] at h1; exact h1
  | succ r =>
    rcases hdiff with ⟨η, hη⟩; rcases d0Prod_ext p F η with ⟨ηExt, hηExt⟩
    refine ⟨normRelCoboundary _ _ r ηExt, Subtype.ext (normCoboundary_normCoboundary _ r ηExt.1), ?_⟩
    rw [map_add, map_add, ← hc₁, ← hc₂]
    have hdη : normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (r + 1) (normRelCoboundary _ _ r ηExt) = normRelCoboundary _ _ r η := by
      rw [← hηExt]; exact Subtype.ext (normCochainMap_coboundary (d0Prod p F) r ηExt.1).symm
    rw [hdη]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    have h1 := congrFun (congrArg (fun z => z.1.1.1) hη) σ
    change (normRelCoboundary _ _ r η).1.1 σ = c₁.1.1.1 σ - c₂.1.1.1 σ at h1
    change c₂.1.1.1 σ + c₁.1.1.1 σ + (normRelCoboundary _ _ r η).1.1 σ = 0
    rw [h1, zmod2_sub_eq_add, add_comm (c₁.1.1.1 σ)]; exact zmod2_add_self _

/-- **Simplex Künneth Equivalence:** cupping on the right with `ω_p` induces a `ZMod 2`-linear
bijection `H_N^q(F) ≃ₗ H_N^{q+p}(Δ[p] ⊗ F, ∂Δ[p] ⊗ F)`. -/
theorem crossOmegaMap_bijective (p : ℕ) (F : SSet.{0}) :
    ∀ q : ℕ, Function.Bijective (crossOmegaMap p q F) := by
  induction p with
  | zero =>
    intro q
    let e0 : Δ[0] ⊗ F ≅ F :=
      { hom := snd Δ[0] F
        inv := { app := fun _ => TypeCat.ofHom fun y => (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
                  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩), y), naturality := fun _ _ _ => rfl }
        hom_inv_id := by
          apply NatTrans.ext; funext q'; obtain ⟨⟨m⟩⟩ := q'; ext ⟨_, _⟩
          exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
        inv_hom_id := rfl }
    let invMap : NormRelCohomology (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q →ₗ[ZMod 2] NormCohomology F q :=
      Submodule.mapQ (normRelCoboundaries _ _ q) (normCoboundaries F q)
        { toFun := fun α => ⟨normCochainMap e0.inv q α.1.1, by
            change normCoboundary F q _ = 0
            rw [← normCochainMap_coboundary, show normCoboundary (Δ[0] ⊗ F) q α.1.1 = 0 from congrArg Subtype.val α.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (by simp), map_smul' := fun _ _ => Subtype.ext (by simp) }
        (by cases q with
          | zero => simp [normRelCoboundaries]
          | succ m => rintro _ ⟨β, rfl⟩; exact ⟨normCochainMap e0.inv m β.1, Subtype.ext (normCochainMap_coboundary e0.inv m β.1).symm⟩)
    have hω0 : ∀ x : Δ[0] _⦋0⦌, (omegaCochain 0).1.1 x = 1 := fun x => by
      classical
      have heq : x = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
      change (if _ = _ then (1 : ZMod 2) else 0) = 1; rw [if_pos heq]
    refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun x => Quotient.inductionOn' x fun α => ?_,
      fun y => Quotient.inductionOn' y fun α => ?_⟩
    · refine congrArg (normCohomologyMk F q) (Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1 (F.map (frontFace q 0).op σ) * (omegaCochain 0).1.1 _ = α.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id]; simp
    · refine congrArg (normRelCohomologyMk _ _ q) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1.1 (e0.inv.app (op ⦋q⦌) (F.map (frontFace q 0).op σ.2)) * (omegaCochain 0).1.1 _ = α.1.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id]
      have hid : F.map (𝟙 (op ⦋q⦌)) σ.2 = σ.2 := by simp
      rw [hid]; exact congrArg α.1.1.1 (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl)
  | succ p ih =>
    intro q
    have hd0_cross : ∀ (α : NormCochain F q),
        normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (q + p) (relCrossCochain (SSet.horn (p + 1) 0) F α (omegaFace p 0)) =
          relCrossCochain (SSet.boundary p) F α (omegaCochain p) := fun α => Subtype.ext <| Subtype.ext <| funext fun σ => by
      change α.1 (F.map (frontFace q p).op σ.2) * (omegaFace p 0).1.1 (Δ[p + 1].map (backFace q p).op ((d0Prod p F).app (op ⦋q + p⦌) σ).1) =
        α.1 (F.map (frontFace q p).op σ.2) * (omegaCochain p).1.1 (Δ[p].map (backFace q p).op σ.1)
      congr 1; classical
      have hiff : Δ[p + 1].map (backFace q p).op ((d0Prod p F).app (op ⦋q + p⦌) σ).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) ↔
          Δ[p].map (backFace q p).op σ.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌) :=
        ⟨fun h => SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun w => w i) h),
         fun h => SSet.stdSimplex.ext _ _ fun i => congrArg Fin.succ (congrArg (fun w => w i) h)⟩
      change (if _ then (1 : ZMod 2) else 0) = (if _ then 1 else 0)
      by_cases h1 : Δ[p + 1].map (backFace q p).op ((d0Prod p F).app (op ⦋q + p⦌) σ).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    have hd_cross : ∀ (α : normCocycles F q),
        Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) (relCrossCochain (SSet.horn (p + 1) 0) F α.1 (omegaFace p 0)).1.1 =
          (relCrossCochain (SSet.boundary (p + 1)) F α.1 (omegaCochain (p + 1))).1.1 := fun α => by
      show Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p)
          (cochainCup (Δ[p + 1] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p + 1] F) q α.1.1)
            (Mod2CapProduct.cochainMap (fst Δ[p + 1] F) p (omegaFace p 0).1.1)) =
        cochainCup (Δ[p + 1] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p + 1] F) q α.1.1)
          (Mod2CapProduct.cochainMap (fst Δ[p + 1] F) (p + 1) (omegaCochain (p + 1)).1.1)
      rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
        coboundary_omegaFace p 0, show Mod2CapProduct.coboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp
    constructor
    · intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub] at hx
      refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
      rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨μ, hμ⟩
      let γ : NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) (q + p) :=
        ⟨(relCrossCochain (SSet.horn (p + 1) 0) F α.1 (omegaFace p 0)).1 + μ.1, fun σ hσ => by
          simp [(relCrossCochain (SSet.horn (p + 1) 0) F α.1 (omegaFace p 0)).2 σ hσ, μ.2 σ (horn_mem_boundary hσ)]⟩
      have hdγ : normRelCoboundary _ _ (q + p) γ = 0 := Subtype.ext <| Subtype.ext <| by
        have hμ' : Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) μ.1.1 =
            (relCrossCochain (SSet.boundary (p + 1)) F α.1 (omegaCochain (p + 1))).1.1 := congrArg (fun z => z.1.1.1) hμ
        change Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) ((relCrossCochain _ _ α.1 (omegaFace p 0)).1.1 + μ.1.1) = 0
        rw [map_add, hd_cross α, hμ']; exact funext fun _ => zmod2_add_self _
      have hd0γ : normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (q + p) γ =
          relCrossCochain (SSet.boundary p) F α.1 (omegaCochain p) := by
        rw [← hd0_cross α.1]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
        have hμ0 : μ.1.1 ((d0Prod p F).app (op ⦋q + p⦌) σ) = 0 :=
          μ.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
        change _ + μ.1.1 ((d0Prod p F).app (op ⦋q + p⦌) σ) = _; rw [hμ0, add_zero]; rfl
      apply (ih q).1; rw [map_zero]
      exact d0Prod_coboundary_of_horn_cocycle p (q + p) F γ hdγ
        ⟨relCrossCochain (SSet.boundary p) F α.1 (omegaCochain p), relCross_cocycle p q F α⟩ hd0γ
    · intro y; refine Quotient.inductionOn' y fun α => ?_
      have hα_coc : normRelCoboundary (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) (q + p + 1)
          ⟨α.1.1, fun σ hσ => α.1.2 σ (horn_mem_boundary hσ)⟩ = 0 :=
        Subtype.ext (show normCoboundary (Δ[p + 1] ⊗ F) (q + p + 1) α.1.1 = 0 from congrArg Subtype.val α.2)
      rcases (Submodule.Quotient.mk_eq_zero _).mp
        (@Subsingleton.elim _ (normRelCohomology_horn_subsingleton p (q + p + 1) F)
          (normRelCohomologyMk _ _ (q + p + 1) ⟨⟨α.1.1, fun σ hσ => α.1.2 σ (horn_mem_boundary hσ)⟩, hα_coc⟩) 0)
        with ⟨γ, hγ⟩
      have hγ' : Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) γ.1.1 = α.1.1.1 := congrArg (fun z => z.1.1.1) hγ
      have hd0γ_coc : normRelCoboundary _ _ (q + p) (normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (q + p) γ) = 0 :=
        Subtype.ext <| Subtype.ext <| funext fun σ => by
          change Mod2CapProduct.coboundary (Δ[p] ⊗ F) (q + p) (Mod2CapProduct.cochainMap (d0Prod p F) (q + p) γ.1.1) σ = 0
          rw [← Mod2CapProduct.cochainMap_coboundary]
          change (Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) γ.1.1) ((d0Prod p F).app (op ⦋q + p + 1⦌) σ) = 0
          rw [hγ']; exact α.1.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
      rcases (ih q).2 (normRelCohomologyMk _ _ (q + p) ⟨normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (q + p) γ, hd0γ_coc⟩) with ⟨x, hx⟩
      refine ⟨x, ?_⟩; refine Quotient.inductionOn' x (fun β hβ => ?_) hx
      rcases d0Prod_rel_lift p (q + p) F γ (relCrossCochain (SSet.horn (p + 1) 0) F β.1 (omegaFace p 0))
        ⟨relCrossCochain (SSet.boundary p) F β.1 (omegaCochain p), relCross_cocycle p q F β⟩
        ⟨normRelCochainMap (d0Prod p F) (d0Prod_bd p F) (q + p) γ, hd0γ_coc⟩
        (hd0_cross β.1).symm rfl hβ with ⟨ν, hν0, hμ0⟩
      let μ1 := γ + relCrossCochain (SSet.horn (p + 1) 0) F β.1 (omegaFace p 0) + ν
      have hμ_bd : μ1.1 ∈ NormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.boundary (p + 1)) F) (q + p) := fun y hyb => by
        by_cases hyh : y.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋q + p⦌)
        · exact μ1.2 y hyh
        · change y.1 ∈ (SSet.boundary (p + 1)).obj (op ⦋q + p⦌) at hyb
          rw [SSet.mem_boundary_iff_notMem_range] at hyb; rcases hyb with ⟨j, hj⟩
          have hj0 : j = 0 := by by_contra hne; exact hyh ((SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨j, hne, hj⟩)
          subst hj0
          let x : (Δ[p] ⊗ F) _⦋q + p⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
            ⟨fun i => (y.1 i).pred (fun h => hj ⟨i, h⟩), fun a b hab => by
              have hmon : (y.1 a).1 ≤ (y.1 b).1 := SSet.stdSimplex.monotone_apply y.1 hab
              change (y.1 a).1 - 1 ≤ (y.1 b).1 - 1; omega⟩), y.2)
          have hx : (d0Prod p F).app (op ⦋q + p⦌) x = y := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (y.1 i) (fun h => hj ⟨i, h⟩)) rfl
          rw [← hx]; exact congrFun (congrArg (fun z => z.1.1) hμ0) x
      have hν0' : Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) ν.1.1 = 0 := congrArg (fun z => z.1.1) hν0
      exact (Submodule.Quotient.eq _).mpr ⟨⟨μ1.1, hμ_bd⟩, Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change Mod2CapProduct.coboundary (Δ[p + 1] ⊗ F) (q + p) (γ.1.1 + (relCrossCochain _ _ β.1 (omegaFace p 0)).1.1 + ν.1.1) σ =
          (relCrossCochain _ _ β.1 (omegaCochain (p + 1))).1.1 σ - α.1.1.1 σ
        rw [map_add, map_add, hγ', hd_cross β, hν0', zmod2_sub_eq_add]; simp [add_comm]⟩

/-- Canonical simplex Künneth isomorphism `H_N^q(F) ≃ₗ H_N^{q+p}(Δ[p] ⊗ F, ∂Δ[p] ⊗ F)`. -/
def crossOmegaEquiv (p q : ℕ) (F : SSet.{0}) :
    NormCohomology F q ≃ₗ[ZMod 2] NormRelCohomology (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
  LinearEquiv.ofBijective (crossOmegaMap p q F) (crossOmegaMap_bijective p F q)

/-- Pulling back `relCrossCochain (horn (r+1) i) F α (omegaFace r i)` to face `j` gives `α × ω_r` if `i = j` and `0` otherwise. -/
lemma faceProd_pullback_omegaFace (r q : ℕ) (i j : Fin (r + 2)) (F : SSet.{0}) (α : NormCochain F q) :
    normCochainMap (faceProd r j F) (q + r) (relCrossCochain (SSet.horn (r + 1) i) F α (omegaFace r i)).1 =
      if i = j then (relCrossCochain (SSet.boundary r) F α (omegaCochain r)).1 else 0 := by
  apply Subtype.ext; funext σ
  change α.1 (F.map (frontFace q r).op σ.2) *
      (omegaFace r i).1.1 (Δ[r + 1].map (backFace q r).op ((faceProd r j F).app (op ⦋q + r⦌) σ).1) = _
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    change α.1 (F.map (frontFace q r).op σ.2) * _ = α.1 (F.map (frontFace q r).op σ.2) * (omegaCochain r).1.1 (Δ[r].map (backFace q r).op σ.1)
    congr 1
    have hiff : Δ[r + 1].map (backFace q r).op ((faceProd r i F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) ↔
        Δ[r].map (backFace q r).op σ.1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r⦌) :=
      ⟨fun h => SSet.stdSimplex.ext _ _ fun k => Fin.succAbove_right_injective (congrArg (fun w => w k) h),
       fun h => SSet.stdSimplex.ext _ _ fun k => congrArg i.succAbove (congrArg (fun w => w k) h)⟩
    change (if _ then (1 : ZMod 2) else 0) = (if _ then 1 else 0)
    by_cases h1 : Δ[r + 1].map (backFace q r).op ((faceProd r i F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i)
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  · rw [if_neg hij]; change _ * _ = 0
    rw [(omegaFace r i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, Ne.symm hij, fun ⟨_, hk⟩ => Fin.succAbove_ne j _ hk⟩), mul_zero]

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
