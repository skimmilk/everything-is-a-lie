/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPNormCochains
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEilenbergMacLane

/-!
# Relative Normalized Mod-`p` Cohomology and Simplex Künneth Equivalence

Establishes relative normalized mod-`p` simplicial cohomology and the simplex Künneth equivalence:

1. **Relative normalized cohomology (`ModPNormRelCohomology p S A n`):** normalized cochains
   vanishing on a subcomplex `A : S.Subcomplex`, coboundary, functoriality, and relative homotopy
   invariance `modPNormRelCohomologyMap_eq_of_homotopy` via `prismHomotopy (ZMod p)`.
2. **Fundamental simplex and face cocycles (`modPOmegaCochain`, `modPOmegaFace`,
   `modPCoboundary_omegaFace`):** `δ(modPOmegaFace p r i) = (-1)^i • modPOmegaCochain p (r + 1)`.
3. **Horn acyclicity (`modPNormRelCohomology_horn_subsingleton`):** normalized relative mod-`p`
   cohomology of `(Δ[r+1] ⊗ F, Λ[r+1, 0] ⊗ F)` vanishes in every degree.
4. **Simplex Künneth equivalence (`modPCrossOmegaEquiv`):** right cross-product with `ω_r` induces
   `ModPNormCohomology p F q ≃ₗ[ZMod p] ModPNormRelCohomology p (Δ[r] ⊗ F) (∂Δ[r] ⊗ F) (q + r)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

/-! ### 1. Relative Normalized Mod-`p` Cohomology and Fundamental Face Cocycles -/

/-- Normalized mod-`p` `n`-cochains on `S` vanishing on a subcomplex `A : S.Subcomplex`. -/
def ModPNormRelCochain (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Submodule (ZMod p) (ModPNormCochain p S n) where
  carrier := { α | ∀ σ ∈ A.obj (op ⦋n⦌), α.1 σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hα hβ σ hσ := by simp [hα σ hσ, hβ σ hσ]
  smul_mem' _ _ hα σ hσ := by simp [hα σ hσ]

lemma modPNormCoboundary_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ)
    {α : ModPNormCochain p S n} (hα : α ∈ ModPNormRelCochain p S A n) :
    modPNormCoboundary p S n α ∈ ModPNormRelCochain p S A (n + 1) := fun σ hσ => by
  change ∑ i : Fin (n + 2), (-1 : ZMod p) ^ i.val * α.1 (S.δ i σ) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hδ : S.δ i σ ∈ A.obj (op ⦋n⦌) := A.map (SimplexCategory.δ i).op hσ
  rw [hα _ hδ, mul_zero]

def modPNormRelCoboundary (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    ModPNormRelCochain p S A n →ₗ[ZMod p] ModPNormRelCochain p S A (n + 1) :=
  (modPNormCoboundary p S n).restrict fun _ h => modPNormCoboundary_mem_rel p S A n h

def modPNormRelCocycles (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod p) (ModPNormRelCochain p S A n) := LinearMap.ker (modPNormRelCoboundary p S A n)

def modPNormRelCoboundaries (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Submodule (ZMod p) (modPNormRelCocycles p S A n) :=
  match n with
  | 0 => ⊥
  | m + 1 => LinearMap.range ((modPNormRelCoboundary p S A m).codRestrict (modPNormRelCocycles p S A (m + 1))
      fun α => Subtype.ext (modPNormCoboundary_comp p S m α.1))

abbrev ModPNormRelCohomology (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  modPNormRelCocycles p S A n ⧸ modPNormRelCoboundaries p S A n

def modPNormRelCohomologyMk (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    modPNormRelCocycles p S A n →ₗ[ZMod p] ModPNormRelCohomology p S A n :=
  (modPNormRelCoboundaries p S A n).mkQ

def modPNormRelCochainMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌)) (n : ℕ) :
    ModPNormRelCochain p S₂ A₂ n →ₗ[ZMod p] ModPNormRelCochain p S₁ A₁ n :=
  (modPNormCochainMap p f n).restrict fun _ hα σ hσ => hα _ (hf n σ hσ)

def modPNormRelCohomologyMap {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (f : S₁ ⟶ S₂) (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌)) (n : ℕ) :
    ModPNormRelCohomology p S₂ A₂ n →ₗ[ZMod p] ModPNormRelCohomology p S₁ A₁ n :=
  Submodule.mapQ (modPNormRelCoboundaries p S₂ A₂ n) (modPNormRelCoboundaries p S₁ A₁ n)
    ((modPNormRelCochainMap p f hf n).restrict fun α hα => Subtype.ext <| by
      change modPNormCoboundary p S₁ n (modPNormCochainMap p f n α.1) = 0
      rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p S₂ n α.1 = 0 from congrArg Subtype.val hα, map_zero])
    (by cases n with
      | zero => simp [modPNormRelCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact ⟨modPNormRelCochainMap p f hf m β, Subtype.ext (Subtype.ext (modPNormCochainMap_coboundary p f m β.1).symm)⟩)

lemma modPNormRetract_mem_rel (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) {α : ModPCochain p S n}
    (hα : ∀ σ ∈ A.obj (op ⦋n⦌), α σ = 0) : modPNormRetract p S n α ∈ ModPNormRelCochain p S A n := by
  intro σ hσ; have hnat := modPNormRetract_natural p A.ι n α
  rw [show modPCochainMap p A.ι n α = 0 from funext fun x => hα x.1 x.2, map_zero] at hnat
  exact congrFun (congrArg Subtype.val hnat) ⟨σ, hσ⟩

/-- Product subcomplex `A ⊗ F` inside `X ⊗ F`. -/
def modPProdSubcomplex {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) : (X ⊗ F).Subcomplex where
  obj q := { x | x.1 ∈ A.obj q }; map f _ hx := A.map f hx

/-- Right cross-product `ModPNormCochain p F q → ModPNormRelCochain p X A r → ModPNormRelCochain p (X ⊗ F) (A ⊗ F) (q + r)`. -/
def modPRelCrossCochain {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) {q r : ℕ}
    (α : ModPNormCochain p F q) (ω : ModPNormRelCochain p X A r) :
    ModPNormRelCochain p (X ⊗ F) (modPProdSubcomplex A F) (q + r) :=
  ⟨modPNormCup p (X ⊗ F) (modPNormCochainMap p (snd X F) q α) (modPNormCochainMap p (fst X F) r ω.1), fun σ hσ => by
    change α.1 (F.map (frontFace q r).op σ.2) * ω.1.1 (X.map (backFace q r).op σ.1) = 0
    rw [ω.2 _ (A.map (backFace q r).op hσ), mul_zero]⟩

private lemma pHorn_mem_boundary {n d : ℕ} {i : Fin (n + 1)} {s : Δ[n] _⦋d⦌}
    (h : s ∈ (SSet.horn n i).obj (op ⦋d⦌)) : s ∈ (SSet.boundary n).obj (op ⦋d⦌) := by
  rw [SSet.mem_horn_iff_notMem_range] at h; rw [SSet.mem_boundary_iff_notMem_range]
  rcases h with ⟨j, _, hj⟩; exact ⟨j, hj⟩

/-- Fundamental relative `r`-cocycle `ω_r ∈ N^r(Δ[r], ∂Δ[r]; ZMod p)`. -/
def modPOmegaCochain (r : ℕ) : ModPNormRelCochain p Δ[r] (SSet.boundary r) r :=
  ⟨⟨fun σ => by classical exact if σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      classical dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = 𝟙 ⦋r⦌ := by
        ext i; exact congrArg Fin.val (congrArg (fun w => w i) (hτ.trans h))
      have : Mono φ := mono_of_mono_fac hid
      have hle : r ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    classical dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_boundary_iff_notMem_range] at hσ; rcases hσ with ⟨j, hj⟩; exact hj ⟨j, rfl⟩⟩

lemma modPOmegaCochain_cocycle (r : ℕ) : modPNormRelCoboundary p Δ[r] (SSet.boundary r) r (modPOmegaCochain p r) = 0 :=
  Subtype.ext <| Subtype.ext <| funext fun σ => modPCoboundary_mem_norm p Δ[r] r (modPOmegaCochain p r).1.2 σ
    ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv σ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌), SSet.stdSimplex.ext _ _ fun _ => rfl⟩

/-- Face `r`-cochain `ωFace r i ∈ N^r(Δ[r+1], Λ[r+1, i]; ZMod p)` supported on `δ_i`. -/
def modPOmegaFace (r : ℕ) (i : Fin (r + 2)) : ModPNormRelCochain p Δ[r + 1] (SSet.horn (r + 1) i) r :=
  ⟨⟨fun σ => by classical exact if σ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      classical dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = SimplexCategory.δ i := by
        ext k; exact congrArg Fin.val (congrArg (fun w => w k) (hτ.trans h))
      have : Mono (φ ≫ SSet.stdSimplex.objEquiv τ) := hid ▸ inferInstance
      have : Mono φ := mono_of_mono φ (SSet.stdSimplex.objEquiv τ)
      have hle : r ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    classical dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_horn_iff_notMem_range] at hσ
    rcases hσ with ⟨j, hji, hj⟩; rcases Fin.exists_succAbove_eq hji with ⟨k, hk⟩; exact hj ⟨k, hk⟩⟩

/-- Signed coboundary of face cochains: `δ(modPOmegaFace p r i) = (-1)^i • modPOmegaCochain p (r + 1)`. -/
lemma modPCoboundary_omegaFace (r : ℕ) (i : Fin (r + 2)) :
    modPCoboundary p Δ[r + 1] r (modPOmegaFace p r i).1.1 = (-1 : ZMod p) ^ i.val • (modPOmegaCochain p (r + 1)).1.1 := by
  funext σ; by_cases hσ : σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)
  · subst hσ; classical
    rw [modPCoboundary_apply, Finset.sum_eq_single i]
    · have hi : Δ[r + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)) =
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) := SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [hi]; change (-1 : ZMod p) ^ i.val * (if _ = _ then 1 else 0) = (-1 : ZMod p) ^ i.val * (if _ = _ then 1 else 0)
      rw [if_pos rfl, if_pos rfl]
    · intro j _ hji
      rw [(modPOmegaFace p r i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hji, fun ⟨k, hk⟩ => Fin.succAbove_ne j k hk⟩), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hdeg : σ ∈ Δ[r + 1].degenerate (r + 1)
    · rw [modPCoboundary_mem_norm p Δ[r + 1] r (modPOmegaFace p r i).1.2 σ hdeg, Pi.smul_apply, (modPOmegaCochain p (r + 1)).1.2 σ hdeg, smul_zero]
    · exfalso; apply hσ; apply SSet.stdSimplex.objEquiv.injective
      have : Mono (SSet.stdSimplex.objEquiv σ) :=
        (SSet.stdSimplex.mem_nonDegenerate_iff_mono σ).mp (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate])
      exact SimplexCategory.eq_id_of_mono (SSet.stdSimplex.objEquiv σ)

private lemma pRelCross_cocycle (p r q : ℕ) (F : SSet.{0}) (α : modPNormCocycles p F q) :
    modPNormRelCoboundary p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r)
      (modPRelCrossCochain p (SSet.boundary r) F α.1 (modPOmegaCochain p r)) = 0 := Subtype.ext <| Subtype.ext <| by
  change modPCoboundary p (Δ[r] ⊗ F) (q + r)
    (modPCochainCup p (Δ[r] ⊗ F) (modPCochainMap p (snd Δ[r] F) q α.1.1)
      (modPCochainMap p (fst Δ[r] F) r (modPOmegaCochain p r).1.1)) = 0
  rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary,
    show modPCoboundary p Δ[r] r (modPOmegaCochain p r).1.1 = 0 from congrArg (fun z => z.1.1) (modPOmegaCochain_cocycle p r),
    show modPCoboundary p F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp

private lemma pRelCross_coboundary (p r m : ℕ) (F : SSet.{0}) (β : ModPNormCochain p F m) :
    (⟨modPRelCrossCochain p (SSet.boundary r) F (modPNormCoboundary p F m β) (modPOmegaCochain p r),
      pRelCross_cocycle p r (m + 1) F ⟨modPNormCoboundary p F m β, modPNormCoboundary_comp p F m β⟩⟩ :
        modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (m + 1 + r)) ∈
      modPNormRelCoboundaries p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (m + 1 + r) := by
  have hcast : m + r + 1 = m + 1 + r := (Nat.add_right_comm m 1 r).symm
  have hmem : ∀ (N : ℕ) (h : m + r + 1 = N) (z : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) N),
      modPCochainCast p (Δ[r] ⊗ F) h (modPCoboundary p (Δ[r] ⊗ F) (m + r)
        (modPRelCrossCochain p (SSet.boundary r) F β (modPOmegaCochain p r)).1.1) = z.1.1.1 →
      z ∈ modPNormRelCoboundaries p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) N := by
    rintro _ rfl z hz; refine ⟨modPRelCrossCochain p (SSet.boundary r) F β (modPOmegaCochain p r), Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    rwa [modPCochainCast_refl] at hz
  refine hmem (m + 1 + r) hcast _ ?_
  change modPCochainCast p (Δ[r] ⊗ F) hcast (modPCoboundary p (Δ[r] ⊗ F) (m + r)
    (modPCochainCup p (Δ[r] ⊗ F) (modPCochainMap p (snd Δ[r] F) m β.1)
      (modPCochainMap p (fst Δ[r] F) r (modPOmegaCochain p r).1.1))) = _
  rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary,
    show modPCoboundary p Δ[r] r (modPOmegaCochain p r).1.1 = 0 from congrArg (fun z => z.1.1) (modPOmegaCochain_cocycle p r)]
  have hz : modPCochainCup p (Δ[r] ⊗ F) (modPCochainMap p (snd Δ[r] F) m β.1)
      (modPCochainMap p (fst Δ[r] F) (r + 1) 0) = 0 := funext fun _ => by change _ * (0 : ZMod p) = 0; exact mul_zero _
  rw [hz, smul_zero, add_zero, modPCochainCast_trans, modPCochainCast_refl]; rfl

/-- Right cross-product with `ω_r`: `H_N^q(F; ZMod p) →ₗ H_N^{q+r}(Δ[r] ⊗ F, ∂Δ[r] ⊗ F; ZMod p)`. -/
def modPCrossOmegaMap (r q : ℕ) (F : SSet.{0}) :
    ModPNormCohomology p F q →ₗ[ZMod p] ModPNormRelCohomology p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) :=
  Submodule.mapQ (modPNormCoboundaries p F q) (modPNormRelCoboundaries p _ _ (q + r))
    { toFun := fun α => ⟨modPRelCrossCochain p (SSet.boundary r) F α.1 (modPOmegaCochain p r), pRelCross_cocycle p r q F α⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [modPRelCrossCochain, modPNormCup])))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [modPRelCrossCochain, modPNormCup]))) }
    (by cases q with
      | zero => simp [modPNormCoboundaries]
      | succ m => rintro _ ⟨β, rfl⟩; exact pRelCross_coboundary p r m F β)

/-! ### 2. Relative Homotopy Invariance, Horn Acyclicity, and `modPCrossOmegaEquiv` -/

private lemma pObjMk₁_eq_of_iff {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 1)) (j : Fin (n + 3)) (r : Fin (n + 2))
    (h : (b.predAbove r : ℕ) < a.1 ↔ (r : ℕ) < j.1) :
    ((Δ[1] : SSet.{0}).σ b (SSet.stdSimplex.objMk₁.{0} a)) r = (SSet.stdSimplex.objMk₁.{0} j) r := by
  change (SSet.stdSimplex.objMk₁.{0} a) (b.predAbove r) = (SSet.stdSimplex.objMk₁.{0} j) r
  by_cases hr : (r : ℕ) < j.1
  · rw [SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} j r (by change r.1 < j.1; exact hr),
      SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} a (b.predAbove r) (by change (b.predAbove r).1 < a.1; exact h.mpr hr)]
  · rw [SSet.stdSimplex.objMk₁_of_le_castSucc.{0} j r (by change j.1 ≤ r.1; omega),
      SSet.stdSimplex.objMk₁_of_le_castSucc.{0} a (b.predAbove r) (by change a.1 ≤ (b.predAbove r).1; have := mt h.mp hr; omega)]

lemma prismHomotopy_mem_modPNorm (S : SSet.{0}) (m : ℕ) {η : ModPCochain p (S ⊗ Δ[1]) (m + 1)}
    (hη : η ∈ ModPNormCochain p (S ⊗ Δ[1]) (m + 1)) : prismHomotopy (ZMod p) S m η ∈ ModPNormCochain p S m := by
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
        Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun r => pObjMk₁_eq_of_iff k.succ j.succ k.succ.castSucc r ?_)⟩
      · rw [← hk0]; exact (ConcreteCategory.congr_hom (S.σ_comp_σ (i := k0) (j := j) hkj) τ).symm
      · simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | omega | simp <;> omega
    · let k' : Fin (m' + 1) := ⟨k.1 - 1, by omega⟩; have hk'_val : k'.1 = k.1 - 1 := rfl
      refine ⟨m' + 1, Nat.lt_succ_self _, SimplexCategory.σ j.castSucc, (S.σ k' τ, SSet.stdSimplex.objMk₁ k'.succ.castSucc),
        Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun r => pObjMk₁_eq_of_iff k'.succ.castSucc j.castSucc k.succ.castSucc r ?_)⟩
      · have hk : k'.succ = k := Fin.ext (by change k.1 - 1 + 1 = k.1; omega)
        rw [← hk]; exact ConcreteCategory.congr_hom (S.σ_comp_σ (i := j) (j := k') (by change j.1 ≤ k.1 - 1; omega)) τ
      · simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hk'_val]; split_ifs <;> first | omega | (simp; omega)

/-- Simplicially homotopic maps of pairs induce the same map on `ModPNormRelCohomology`. -/
theorem modPNormRelCohomologyMap_eq_of_homotopy {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    {f g : S₁ ⟶ S₂}
    (hf : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → f.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌))
    (hg : ∀ n (σ : S₁ _⦋n⦌), σ ∈ A₁.obj (op ⦋n⦌) → g.app (op ⦋n⦌) σ ∈ A₂.obj (op ⦋n⦌))
    (H : S₁ ⊗ Δ[1] ⟶ S₂) (h0 : SSet.ι₀ ≫ H = f) (h1 : SSet.ι₁ ≫ H = g)
    (hHA : ∀ n (x : (S₁ ⊗ Δ[1]) _⦋n⦌), x.1 ∈ A₁.obj (op ⦋n⦌) → H.app (op ⦋n⦌) x ∈ A₂.obj (op ⦋n⦌)) (n : ℕ) :
    modPNormRelCohomologyMap p f hf n = modPNormRelCohomologyMap p g hg n := by
  refine LinearMap.ext fun x => Quotient.inductionOn' x fun α => Eq.symm ?_
  cases n with
  | zero =>
    apply (Submodule.Quotient.eq _).mpr; rw [modPNormRelCoboundaries, Submodule.mem_bot]
    refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    change α.1.1.1 (g.app (op ⦋0⦌) σ) - α.1.1.1 (f.app (op ⦋0⦌) σ) = 0
    let τ : (S₁ ⊗ Δ[1]) _⦋1⦌ := (S₁.σ 0 σ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have hd : modPCoboundary p S₂ 0 α.1.1.1 (H.app (op ⦋1⦌) τ) = 0 :=
      congrFun (congrArg (fun z => z.1.1) α.2) _
    rw [modPCoboundary_apply, Fin.sum_univ_two] at hd
    have hnat0 : S₂.δ 0 (H.app (op ⦋1⦌) τ) = g.app (op ⦋0⦌) σ := by
      have hn := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ 0).op) τ
      rw [← h1]; change S₂.δ 0 _ = H.app (op ⦋0⦌) ((SSet.ι₁ (X := S₁)).app (op ⦋0⦌) σ)
      have hn' : H.app (op ⦋0⦌) ((S₁ ⊗ Δ[1]).δ 0 τ) = S₂.δ 0 (H.app (op ⦋1⦌) τ) := hn
      rw [← hn']; congr 1
      exact Prod.ext (by exact ConcreteCategory.congr_hom (S₁.δ_comp_σ_self (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun i => by rw [show i = 0 from Fin.ext (by omega)]; rfl)
    have hnat1 : S₂.δ 1 (H.app (op ⦋1⦌) τ) = f.app (op ⦋0⦌) σ := by
      have hn := ConcreteCategory.congr_hom (H.naturality (SimplexCategory.δ 1).op) τ
      rw [← h0]; change S₂.δ 1 _ = H.app (op ⦋0⦌) ((SSet.ι₀ (X := S₁)).app (op ⦋0⦌) σ)
      have hn' : H.app (op ⦋0⦌) ((S₁ ⊗ Δ[1]).δ 1 τ) = S₂.δ 1 (H.app (op ⦋1⦌) τ) := hn
      rw [← hn']; congr 1
      exact Prod.ext (by exact ConcreteCategory.congr_hom (S₁.δ_comp_σ_succ (i := (0 : Fin 1))) σ)
        (SSet.stdSimplex.ext _ _ fun i => by rw [show i = 0 from Fin.ext (by omega)]; rfl)
    rw [hnat0, hnat1] at hd; simpa [sub_eq_add_neg] using hd
  | succ m =>
    let η : ModPCochain p (S₁ ⊗ Δ[1]) (m + 1) := modPCochainMap p H (m + 1) α.1.1.1
    let β : ModPNormCochain p S₁ m := ⟨prismHomotopy (ZMod p) S₁ m η,
      prismHomotopy_mem_modPNorm p S₁ m (modPCochainMap_mem_norm p H (m + 1) α.1.1.2)⟩
    have hβ : β ∈ ModPNormRelCochain p S₁ A₁ m := fun σ hσ => by
      change ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • α.1.1.1 (H.app (op ⦋m + 1⦌) (S₁.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : S₁.σ k σ ∈ A₁.obj (op ⦋m + 1⦌) := A₁.map (SimplexCategory.σ k).op hσ
      rw [α.1.2 _ (hHA (m + 1) (S₁.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc) hk), smul_zero]
    refine (Submodule.Quotient.eq _).mpr ⟨⟨β, hβ⟩, Subtype.ext <| Subtype.ext <| Subtype.ext ?_⟩
    have hid := prismHomotopy_identity (ZMod p) S₁ m η
    rw [← modPCoboundary_eq_simp, ← modPCoboundary_eq_simp] at hid
    have hdη : modPCoboundary p (S₁ ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← modPCochainMap_coboundary, show modPCoboundary p S₂ (m + 1) α.1.1.1 = 0 from congrArg (fun z => z.1.1) α.2, map_zero]
    rw [hdη, map_zero, add_zero] at hid
    have hι0 : SimplicialEM.cochainMap (ZMod p) SSet.ι₀ (m + 1) η = modPCochainMap p f (m + 1) α.1.1.1 := by
      funext σ; change α.1.1.1 ((SSet.ι₀ ≫ H).app (op ⦋m + 1⦌) σ) = α.1.1.1 (f.app (op ⦋m + 1⦌) σ); rw [h0]
    have hι1 : SimplicialEM.cochainMap (ZMod p) SSet.ι₁ (m + 1) η = modPCochainMap p g (m + 1) α.1.1.1 := by
      funext σ; change α.1.1.1 ((SSet.ι₁ ≫ H).app (op ⦋m + 1⦌) σ) = α.1.1.1 (g.app (op ⦋m + 1⦌) σ); rw [h1]
    rw [hι0, hι1] at hid; exact hid

private def pConeHomotopy (r : ℕ) : Δ[r + 1] ⊗ Δ[1] ⟶ Δ[r + 1] where
  app q := TypeCat.ofHom fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    ⟨fun i => if (SSet.stdSimplex.objEquiv x.2).toOrderHom i = 0 then 0 else (SSet.stdSimplex.objEquiv x.1).toOrderHom i,
     fun a b hab => by
      dsimp only; have ht := (SSet.stdSimplex.objEquiv x.2).toOrderHom.monotone hab
      have hv := (SSet.stdSimplex.objEquiv x.1).toOrderHom.monotone hab
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (le_trans ht (le_of_eq h3)) (Fin.zero_le _)) h1
      · exact hv⟩)
  naturality _ _ _ := by ext ⟨_, _⟩; apply SSet.stdSimplex.objEquiv.injective; ext i; rfl

/-- Acyclicity of `(Δ[r+1] ⊗ F, Λ[r+1, 0] ⊗ F)` on normalized mod-`p` relative cohomology. -/
theorem modPNormRelCohomology_horn_subsingleton (r n : ℕ) (F : SSet.{0}) :
    Subsingleton (ModPNormRelCohomology p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n) := by
  have h10 : (1 : Fin (r + 2)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  let c0 : Δ[r + 1] ⊗ F ⟶ Δ[r + 1] ⊗ F :=
    { app := fun q => TypeCat.ofHom fun x => (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩), x.2)
      naturality := fun _ _ _ => rfl }
  let H : (Δ[r + 1] ⊗ F) ⊗ Δ[1] ⟶ Δ[r + 1] ⊗ F :=
    { app := fun q => TypeCat.ofHom fun x => ((pConeHomotopy r).app q (x.1.1, x.2), x.1.2), naturality := fun _ _ _ => rfl }
  have hc0_horn : ∀ m (x : (Δ[r + 1] ⊗ F) _⦋m⦌), (c0.app (op ⦋m⦌) x).1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌) :=
    fun _ _ => (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨_, hi⟩ => h10 hi.symm⟩
  have hH_horn : ∀ m (x : ((Δ[r + 1] ⊗ F) ⊗ Δ[1]) _⦋m⦌),
      x.1 ∈ (modPProdSubcomplex (SSet.horn (r + 1) 0) F).obj (op ⦋m⦌) →
        H.app (op ⦋m⦌) x ∈ (modPProdSubcomplex (SSet.horn (r + 1) 0) F).obj (op ⦋m⦌) := by
    intro m x hx; change x.1.1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌) at hx
    change (H.app (op ⦋m⦌) x).1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋m⦌)
    rw [SSet.mem_horn_iff_notMem_range] at hx ⊢; rcases hx with ⟨j, hj0, hj⟩
    refine ⟨j, hj0, fun ⟨i, hi⟩ => ?_⟩; change (if x.2 i = 0 then (0 : Fin (r + 2)) else x.1.1 i) = j at hi
    split_ifs at hi; exact hj0 hi.symm; exact hj ⟨i, hi⟩
  have h0 : SSet.ι₀ ≫ H = c0 := by
    apply NatTrans.ext; funext q; obtain ⟨⟨m⟩⟩ := q; ext ⟨a, b⟩
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => by
      have hv : ((SSet.ι₀ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 := rfl
      change (if ((SSet.ι₀ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 then (0 : Fin (r + 2)) else a i) = 0
      rw [if_pos hv]) rfl
  have h1 : SSet.ι₁ ≫ H = 𝟙 (Δ[r + 1] ⊗ F) := by
    apply NatTrans.ext; funext q; obtain ⟨⟨m⟩⟩ := q; ext ⟨a, b⟩
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun i => by
      have hv : ((SSet.ι₁ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 1 := rfl
      change (if ((SSet.ι₁ (X := Δ[r + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 then (0 : Fin (r + 2)) else a i) = a i
      rw [hv, if_neg one_ne_zero]) rfl
  have heq := modPNormRelCohomologyMap_eq_of_homotopy p
    (A₁ := modPProdSubcomplex (SSet.horn (r + 1) 0) F) (A₂ := modPProdSubcomplex (SSet.horn (r + 1) 0) F)
    (fun m x _ => hc0_horn m x) (fun _ _ h => h) H h0 h1 hH_horn n
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : ModPNormRelCohomology p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n, z = 0 := fun z => by
    have h1z : modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.horn (r + 1) 0) F)
        (A₂ := modPProdSubcomplex (SSet.horn (r + 1) 0) F) (𝟙 (Δ[r + 1] ⊗ F)) (fun _ _ h => h) n z = z :=
      Quotient.inductionOn' z fun _ => rfl
    have h0z : modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.horn (r + 1) 0) F)
        (A₂ := modPProdSubcomplex (SSet.horn (r + 1) 0) F) c0 (fun m x _ => hc0_horn m x) n z = 0 :=
      Quotient.inductionOn' z fun α =>
        (congrArg (modPNormRelCohomologyMk p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n)
          (show (⟨modPNormRelCochainMap p c0 (fun m x _ => hc0_horn m x) n α.1, _⟩ : modPNormRelCocycles p _ _ n) = 0 from
            Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => α.1.2 _ (hc0_horn n σ))).trans (map_zero _)
    rw [← h1z, ← heq, h0z]
  exact (hzero x).trans (hzero y).symm

private def pD0Prod (r : ℕ) (F : SSet.{0}) : Δ[r] ⊗ F ⟶ Δ[r + 1] ⊗ F where
  app q := TypeCat.ofHom fun x => ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app q x.1, x.2)
  naturality _ _ _ := rfl

private lemma pD0Prod_bd (r : ℕ) (F : SSet.{0}) (n : ℕ) (x : (Δ[r] ⊗ F) _⦋n⦌)
    (hx : x ∈ (modPProdSubcomplex (SSet.boundary r) F).obj (op ⦋n⦌)) :
    (pD0Prod r F).app (op ⦋n⦌) x ∈ (modPProdSubcomplex (SSet.horn (r + 1) 0) F).obj (op ⦋n⦌) := by
  change x.1 ∈ (SSet.boundary r).obj (op ⦋n⦌) at hx; rw [SSet.mem_boundary_iff_notMem_range] at hx
  change ((pD0Prod r F).app (op ⦋n⦌) x).1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋n⦌); rw [SSet.mem_horn_iff_notMem_range]
  rcases hx with ⟨j, hj⟩; exact ⟨j.succ, Fin.succ_ne_zero j, fun ⟨i, hi⟩ => hj ⟨i, Fin.succ_injective _ hi⟩⟩

private lemma pD0Prod_inj (r : ℕ) (F : SSet.{0}) (n : ℕ) : Function.Injective ((pD0Prod r F).app (op ⦋n⦌)) :=
  fun _ _ h => Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun z => z.1 i) h)) (congrArg (fun z => z.2) h)

private lemma pD0Prod_ext (p r : ℕ) (F : SSet.{0}) {n : ℕ}
    (β : ModPNormRelCochain p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n) :
    ∃ βExt : ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n,
      modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) n βExt = β := by
  classical
  let f : ModPCochain p (Δ[r + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[r] ⊗ F) _⦋n⦌, (pD0Prod r F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_d0 : ∀ x : (Δ[r] ⊗ F) _⦋n⦌, f ((pD0Prod r F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x' : (Δ[r] ⊗ F) _⦋n⦌, (pD0Prod r F).app (op ⦋n⦌) x' = (pD0Prod r F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, pD0Prod_inj r F n hx.choose_spec]
  have hf_norm : f ∈ ModPNormCochain p (Δ[r + 1] ⊗ F) n := fun y hydeg => by
    simp only [f]; split_ifs with hy
    · rw [SSet.mem_degenerate_iff] at hydeg; rcases hydeg with ⟨m, hm, ψ, hψ, z, hz⟩
      have hz0 : ∀ i : Fin (m + 1), z.1 i ≠ 0 := fun i hi => by
        rcases (SimplexCategory.epi_iff_surjective (f := ψ)).mp hψ i with ⟨k, hk⟩
        have h3 : ((Δ[r + 1] ⊗ F).map ψ.op z).1 k = 0 := by change z.1 (ψ.toOrderHom k) = 0; rw [hk, hi]
        exact Fin.succ_ne_zero _ ((congrArg (fun w => w.1 k) hy.choose_spec).trans ((congrArg (fun w => w.1 k) hz.symm).trans h3))
      let z' : (Δ[r] ⊗ F) _⦋m⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
        ⟨fun i => (z.1 i).pred (hz0 i), fun a b hab => by
          have hmon : (z.1 a).1 ≤ (z.1 b).1 := SSet.stdSimplex.monotone_apply z.1 hab
          change (z.1 a).1 - 1 ≤ (z.1 b).1 - 1; omega⟩), z.2)
      have hz' : (pD0Prod r F).app (op ⦋m⦌) z' = z := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (z.1 i) (hz0 i)) rfl
      have hchoose : (Δ[r] ⊗ F).map ψ.op z' = hy.choose := pD0Prod_inj r F n <| by
        have hnat := ConcreteCategory.congr_hom ((pD0Prod r F).naturality ψ.op) z'
        change (pD0Prod r F).app (op ⦋n⦌) ((Δ[r] ⊗ F).map ψ.op z') = (Δ[r + 1] ⊗ F).map ψ.op ((pD0Prod r F).app (op ⦋m⦌) z') at hnat
        rw [hnat, hz', hz, hy.choose_spec]
      exact β.1.2 hy.choose ⟨m, hm, ψ, z', hchoose⟩
    · rfl
  have hf_horn : (⟨f, hf_norm⟩ : ModPNormCochain p (Δ[r + 1] ⊗ F) n) ∈
      ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n := fun y hyh => by
    simp only [f]; split_ifs with hy
    · change y.1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋n⦌) at hyh
      rw [SSet.mem_horn_iff_notMem_range] at hyh; rcases hyh with ⟨j, hj0, hj⟩
      refine β.2 hy.choose ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j.pred hj0, fun ⟨i, hi⟩ => hj ⟨i, ?_⟩⟩)
      rw [← congrArg (fun w => w.1 i) hy.choose_spec]; change (hy.choose.1 i).succ = j; rw [hi, Fin.succ_pred]
    · rfl
  exact ⟨⟨⟨f, hf_norm⟩, hf_horn⟩, Subtype.ext (Subtype.ext (funext hf_d0))⟩

private lemma pD0Prod_coboundary_of_horn_cocycle (p r n : ℕ) (F : SSet.{0})
    (γ : ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n)
    (hdγ : modPNormRelCoboundary p _ _ n γ = 0)
    (c : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n)
    (hc : modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) n γ = c.1) :
    modPNormRelCohomologyMk p _ _ n c = 0 := by
  cases n with
  | zero =>
    have hγ0 : γ = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (modPNormRelCohomology_horn_subsingleton p r 0 F) (modPNormRelCohomologyMk p _ _ 0 ⟨γ, hdγ⟩) 0))
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (by rw [← hc, hγ0, map_zero]; rfl))
  | succ m =>
    rcases (Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (modPNormRelCohomology_horn_subsingleton p r (m + 1) F) (modPNormRelCohomologyMk p _ _ (m + 1) ⟨γ, hdγ⟩) 0)
      with ⟨ν, hν⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) m ν, Subtype.ext ?_⟩
    rw [← hc]; refine Subtype.ext ?_
    change modPNormCoboundary p (Δ[r] ⊗ F) m (modPNormCochainMap p (pD0Prod r F) m ν.1) = modPNormCochainMap p (pD0Prod r F) (m + 1) γ.1
    rw [← modPNormCochainMap_coboundary]; exact congrArg (modPNormCochainMap p (pD0Prod r F) (m + 1)) (congrArg (fun z => z.1.1) hν)

private lemma pD0Prod_rel_lift (p r n : ℕ) (F : SSet.{0})
    (γ αExt : ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n)
    (c₁ c₂ : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) n)
    (hc₁ : c₁.1 = modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) n αExt)
    (hc₂ : c₂.1 = modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) n γ)
    (heq : modPNormRelCohomologyMk p _ _ n c₁ = modPNormRelCohomologyMk p _ _ n c₂) :
    ∃ ν : ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) n,
      modPNormRelCoboundary p _ _ n ν = 0 ∧ modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) n (γ - αExt + ν) = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [modPNormRelCoboundaries, Submodule.mem_bot] at hdiff; refine ⟨0, map_zero _, ?_⟩
    rw [add_zero, map_sub, ← hc₁, ← hc₂]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    have h1 := congrFun (congrArg (fun z => z.1.1.1) hdiff) σ
    change c₁.1.1.1 σ - c₂.1.1.1 σ = 0 at h1; exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
  | succ m =>
    rcases hdiff with ⟨η, hη⟩; rcases pD0Prod_ext p r F η with ⟨ηExt, hηExt⟩
    refine ⟨modPNormRelCoboundary p _ _ m ηExt, Subtype.ext (modPNormCoboundary_comp p _ m ηExt.1), ?_⟩
    rw [map_add, map_sub, ← hc₁, ← hc₂]
    have hdη : modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (m + 1) (modPNormRelCoboundary p _ _ m ηExt) =
        modPNormRelCoboundary p _ _ m η := by rw [← hηExt]; exact Subtype.ext (modPNormCochainMap_coboundary p (pD0Prod r F) m ηExt.1).symm
    rw [hdη]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
    have h1 := congrFun (congrArg (fun z => z.1.1.1) hη) σ
    change (modPNormRelCoboundary p _ _ m η).1.1 σ = c₁.1.1.1 σ - c₂.1.1.1 σ at h1
    change c₂.1.1.1 σ - c₁.1.1.1 σ + (modPNormRelCoboundary p _ _ m η).1.1 σ = 0
    rw [h1, sub_add_sub_cancel', sub_self]

/-- **Mod-`p` Simplex Künneth Equivalence:** cupping on the right with `ω_r` induces a `ZMod p`-linear
bijection `ModPNormCohomology p F q ≃ₗ[ZMod p] ModPNormRelCohomology p (Δ[r] ⊗ F) (∂Δ[r] ⊗ F) (q + r)`. -/
theorem modPCrossOmegaMap_bijective (r : ℕ) (F : SSet.{0}) :
    ∀ q : ℕ, Function.Bijective (modPCrossOmegaMap p r q F) := by
  induction r with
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
    let invMap : ModPNormRelCohomology p (Δ[0] ⊗ F) (modPProdSubcomplex (SSet.boundary 0) F) q →ₗ[ZMod p] ModPNormCohomology p F q :=
      Submodule.mapQ (modPNormRelCoboundaries p _ _ q) (modPNormCoboundaries p F q)
        { toFun := fun α => ⟨modPNormCochainMap p e0.inv q α.1.1, by
            change modPNormCoboundary p F q _ = 0
            rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p (Δ[0] ⊗ F) q α.1.1 = 0 from congrArg Subtype.val α.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (by simp), map_smul' := fun _ _ => Subtype.ext (by simp) }
        (by cases q with
          | zero => simp [modPNormRelCoboundaries]
          | succ m => rintro _ ⟨β, rfl⟩; exact ⟨modPNormCochainMap p e0.inv m β.1, Subtype.ext (modPNormCochainMap_coboundary p e0.inv m β.1).symm⟩)
    have hω0 : ∀ x : Δ[0] _⦋0⦌, (modPOmegaCochain p 0).1.1 x = 1 := fun x => by
      classical
      have heq : x = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
      change (if _ = _ then (1 : ZMod p) else 0) = 1; rw [if_pos heq]
    refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun x => Quotient.inductionOn' x fun α => ?_,
      fun y => Quotient.inductionOn' y fun α => ?_⟩
    · refine congrArg (modPNormCohomologyMk p F q) (Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1 (F.map (frontFace q 0).op ((e0.inv.app (op ⦋q⦌) σ).2)) *
          (modPOmegaCochain p 0).1.1 (Δ[0].map (backFace q 0).op ((e0.inv.app (op ⦋q⦌) σ).1)) = α.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id]; simp [e0]; rfl
    · refine congrArg (modPNormRelCohomologyMk p _ _ q) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1.1 (e0.inv.app (op ⦋q⦌) (F.map (frontFace q 0).op σ.2)) *
          (modPOmegaCochain p 0).1.1 (Δ[0].map (backFace q 0).op σ.1) = α.1.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id]
      have hid : F.map (𝟙 (op ⦋q⦌)) σ.2 = σ.2 := by simp
      rw [hid]; exact congrArg α.1.1.1 (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl)
  | succ r ih =>
    intro q
    have hd0_cross : ∀ (α : ModPNormCochain p F q),
        modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (q + r) (modPRelCrossCochain p (SSet.horn (r + 1) 0) F α (modPOmegaFace p r 0)) =
          modPRelCrossCochain p (SSet.boundary r) F α (modPOmegaCochain p r) := fun α => Subtype.ext <| Subtype.ext <| funext fun σ => by
      change α.1 (F.map (frontFace q r).op σ.2) * (modPOmegaFace p r 0).1.1 (Δ[r + 1].map (backFace q r).op ((pD0Prod r F).app (op ⦋q + r⦌) σ).1) =
        α.1 (F.map (frontFace q r).op σ.2) * (modPOmegaCochain p r).1.1 (Δ[r].map (backFace q r).op σ.1)
      congr 1; classical
      have hiff : Δ[r + 1].map (backFace q r).op ((pD0Prod r F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) ↔
          Δ[r].map (backFace q r).op σ.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) :=
        ⟨fun h => SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun w => w i) h),
         fun h => SSet.stdSimplex.ext _ _ fun i => congrArg Fin.succ (congrArg (fun w => w i) h)⟩
      change (if _ then (1 : ZMod p) else 0) = (if _ then 1 else 0)
      by_cases h1 : Δ[r + 1].map (backFace q r).op ((pD0Prod r F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
    have hd_cross : ∀ (α : modPNormCocycles p F q),
        modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) (modPRelCrossCochain p (SSet.horn (r + 1) 0) F α.1 (modPOmegaFace p r 0)).1.1 =
          (-1 : ZMod p) ^ q • (modPRelCrossCochain p (SSet.boundary (r + 1)) F α.1 (modPOmegaCochain p (r + 1))).1.1 := fun α => by
      show modPCoboundary p (Δ[r + 1] ⊗ F) (q + r)
          (modPCochainCup p (Δ[r + 1] ⊗ F) (modPCochainMap p (snd Δ[r + 1] F) q α.1.1)
            (modPCochainMap p (fst Δ[r + 1] F) r (modPOmegaFace p r 0).1.1)) = _
      rw [modPCoboundary_modPCochainCup, ← modPCochainMap_coboundary, ← modPCochainMap_coboundary,
        modPCoboundary_omegaFace p r 0, show modPCoboundary p F q α.1.1 = 0 from congrArg Subtype.val α.2]
      simp [modPRelCrossCochain, modPNormCup]; rfl
    constructor
    · intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub] at hx
      refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
      rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨μ, hμ⟩
      let γ : ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) (q + r) :=
        ⟨(modPRelCrossCochain p (SSet.horn (r + 1) 0) F α.1 (modPOmegaFace p r 0)).1 - (-1 : ZMod p) ^ q • μ.1, fun σ hσ => by
          simp [(modPRelCrossCochain p (SSet.horn (r + 1) 0) F α.1 (modPOmegaFace p r 0)).2 σ hσ, μ.2 σ (pHorn_mem_boundary hσ)]⟩
      have hdγ : modPNormRelCoboundary p _ _ (q + r) γ = 0 := Subtype.ext <| Subtype.ext <| by
        have hμ' : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) μ.1.1 =
            (modPRelCrossCochain p (SSet.boundary (r + 1)) F α.1 (modPOmegaCochain p (r + 1))).1.1 := congrArg (fun z => z.1.1.1) hμ
        change modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) ((modPRelCrossCochain p _ _ α.1 (modPOmegaFace p r 0)).1.1 - (-1 : ZMod p) ^ q • μ.1.1) = 0
        rw [map_sub, map_smul, hd_cross α, hμ', sub_self]
      have hd0γ : modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (q + r) γ =
          modPRelCrossCochain p (SSet.boundary r) F α.1 (modPOmegaCochain p r) := by
        rw [← hd0_cross α.1]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
        have hμ0 : μ.1.1 ((pD0Prod r F).app (op ⦋q + r⦌) σ) = 0 :=
          μ.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
        change _ - (-1 : ZMod p) ^ q * μ.1.1 ((pD0Prod r F).app (op ⦋q + r⦌) σ) = _; rw [hμ0, mul_zero, sub_zero]; rfl
      apply (ih q).1; rw [map_zero]
      exact pD0Prod_coboundary_of_horn_cocycle p r (q + r) F γ hdγ
        ⟨modPRelCrossCochain p (SSet.boundary r) F α.1 (modPOmegaCochain p r), pRelCross_cocycle p r q F α⟩ hd0γ
    · intro y; refine Quotient.inductionOn' y fun α => ?_
      have hα_coc : modPNormRelCoboundary p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.horn (r + 1) 0) F) (q + r + 1)
          ⟨α.1.1, fun σ hσ => α.1.2 σ (pHorn_mem_boundary hσ)⟩ = 0 :=
        Subtype.ext (show modPNormCoboundary p (Δ[r + 1] ⊗ F) (q + r + 1) α.1.1 = 0 from congrArg Subtype.val α.2)
      rcases (Submodule.Quotient.mk_eq_zero _).mp
        (@Subsingleton.elim _ (modPNormRelCohomology_horn_subsingleton p r (q + r + 1) F)
          (modPNormRelCohomologyMk p _ _ (q + r + 1) ⟨⟨α.1.1, fun σ hσ => α.1.2 σ (pHorn_mem_boundary hσ)⟩, hα_coc⟩) 0)
        with ⟨γ, hγ⟩
      have hγ' : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) γ.1.1 = α.1.1.1 := congrArg (fun z => z.1.1.1) hγ
      have hd0γ_coc : modPNormRelCoboundary p _ _ (q + r) (modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (q + r) γ) = 0 :=
        Subtype.ext <| Subtype.ext <| funext fun σ => by
          change modPCoboundary p (Δ[r] ⊗ F) (q + r) (modPCochainMap p (pD0Prod r F) (q + r) γ.1.1) σ = 0
          rw [← modPCochainMap_coboundary]
          change (modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) γ.1.1) ((pD0Prod r F).app (op ⦋q + r + 1⦌) σ) = 0
          rw [hγ']; exact α.1.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
      rcases (ih q).2 (modPNormRelCohomologyMk p _ _ (q + r) ⟨modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (q + r) γ, hd0γ_coc⟩) with ⟨x, hx⟩
      refine ⟨(-1 : ZMod p) ^ q • x, ?_⟩; refine Quotient.inductionOn' x (fun β hβ => ?_) hx
      rcases pD0Prod_rel_lift p r (q + r) F γ (modPRelCrossCochain p (SSet.horn (r + 1) 0) F β.1 (modPOmegaFace p r 0))
        ⟨modPRelCrossCochain p (SSet.boundary r) F β.1 (modPOmegaCochain p r), pRelCross_cocycle p r q F β⟩
        ⟨modPNormRelCochainMap p (pD0Prod r F) (pD0Prod_bd r F) (q + r) γ, hd0γ_coc⟩
        (hd0_cross β.1).symm rfl hβ with ⟨ν, hν0, hμ0⟩
      let μ1 := γ - modPRelCrossCochain p (SSet.horn (r + 1) 0) F β.1 (modPOmegaFace p r 0) + ν
      have hμ_bd : μ1.1 ∈ ModPNormRelCochain p (Δ[r + 1] ⊗ F) (modPProdSubcomplex (SSet.boundary (r + 1)) F) (q + r) := fun y hyb => by
        by_cases hyh : y.1 ∈ (SSet.horn (r + 1) 0).obj (op ⦋q + r⦌)
        · exact μ1.2 y hyh
        · change y.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋q + r⦌) at hyb
          rw [SSet.mem_boundary_iff_notMem_range] at hyb; rcases hyb with ⟨j, hj⟩
          have hj0 : j = 0 := by by_contra hne; exact hyh ((SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨j, hne, hj⟩)
          subst hj0
          let x0 : (Δ[r] ⊗ F) _⦋q + r⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
            ⟨fun i => (y.1 i).pred (fun h => hj ⟨i, h⟩), fun a b hab => by
              have hmon : (y.1 a).1 ≤ (y.1 b).1 := SSet.stdSimplex.monotone_apply y.1 hab
              change (y.1 a).1 - 1 ≤ (y.1 b).1 - 1; omega⟩), y.2)
          have hx0 : (pD0Prod r F).app (op ⦋q + r⦌) x0 = y := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (y.1 i) (fun h => hj ⟨i, h⟩)) rfl
          rw [← hx0]; exact congrFun (congrArg (fun z => z.1.1) hμ0) x0
      have hν0' : modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) ν.1.1 = 0 := congrArg (fun z => z.1.1) hν0
      rw [map_smul]; change (-1 : ZMod p) ^ q • modPNormRelCohomologyMk p _ _ (q + r + 1) _ = _
      rw [← map_smul]; refine (Submodule.Quotient.eq _).mpr ⟨⟨-μ1.1, Submodule.neg_mem _ hμ_bd⟩, Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_⟩
      change modPCoboundary p (Δ[r + 1] ⊗ F) (q + r) (-(γ.1.1 - (modPRelCrossCochain p _ _ β.1 (modPOmegaFace p r 0)).1.1 + ν.1.1)) σ =
        (-1 : ZMod p) ^ q * (modPRelCrossCochain p _ _ β.1 (modPOmegaCochain p (r + 1))).1.1 σ - α.1.1.1 σ
      rw [map_neg, map_add, map_sub, hγ', hd_cross β, hν0']; simp [sub_eq_add_neg]

/-- Canonical mod-`p` simplex Künneth isomorphism. -/
def modPCrossOmegaEquiv (r q : ℕ) (F : SSet.{0}) :
    ModPNormCohomology p F q ≃ₗ[ZMod p] ModPNormRelCohomology p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (q + r) :=
  LinearEquiv.ofBijective (modPCrossOmegaMap p r q F) (modPCrossOmegaMap_bijective p r F q)

/-- Non-vacuous sanity check: `modPCrossOmegaEquiv` at `r = 1, q = 0` on `Δ[0]`. -/
def modPRelKunneth_sanity :
    ModPNormCohomology 3 Δ[0] 0 ≃ₗ[ZMod 3] ModPNormRelCohomology 3 (Δ[1] ⊗ Δ[0]) (modPProdSubcomplex (SSet.boundary 1) Δ[0]) 1 :=
  modPCrossOmegaEquiv 3 1 0 Δ[0]

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
