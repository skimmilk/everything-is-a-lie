/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalHomotopyAndMonodromy

/-!
# Rational Simplex Künneth Equivalence and Graded Cross-Product Commutation

Develops the rational relative simplex Künneth isomorphism and graded cross commutation:

1. **Simplex & face cocycles (`ratOmegaCochain`, `ratOmegaFace`, `ratCoboundary_omegaFace`):**
   signed coboundary `d(ωFace p i) = (-1)^i • ω_{p+1}` and horn acyclicity
   `ratNormRelCohomology_horn_subsingleton`.
2. **Rational simplex Künneth (`ratCrossOmegaEquiv`):**
   `RatNormCohomology F q ≃ₗ[ℚ] RatNormRelCohomology (Δ[p] ⊗ F) (∂Δ[p] ⊗ F) (q + p)`.
3. **Graded cross commutation (`ratCrossOmega_left_eq_right`):**
   `[fst^*(ω_p) ⌣ snd^*(α)] = (-1)^(p * q) • [snd^*(α) ⌣ fst^*(ω_p)]`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerre

/-! ### 1. Fundamental Simplex Cocycles and Horn Acyclicity -/

def ratRelCrossCochain {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) {q p : ℕ}
    (α : RatNormCochain F q) (ω : RatNormRelCochain X A p) : RatNormRelCochain (X ⊗ F) (prodSubcomplex A F) (q + p) :=
  ⟨ratNormCup (X ⊗ F) (ratNormCochainMap (snd X F) q α) (ratNormCochainMap (fst X F) p ω.1), fun σ hσ => by
    change α.1 (F.map (frontFace q p).op σ.2) * ω.1.1 (X.map (backFace q p).op σ.1) = 0
    rw [ω.2 _ (A.map (backFace q p).op hσ), mul_zero]⟩

def ratLeftCrossCochain {X : SSet.{0}} (A : X.Subcomplex) (F : SSet.{0}) {p q : ℕ}
    (ω : RatNormRelCochain X A p) (α : RatNormCochain F q) : RatNormRelCochain (X ⊗ F) (prodSubcomplex A F) (p + q) :=
  ⟨ratNormCup (X ⊗ F) (ratNormCochainMap (fst X F) p ω.1) (ratNormCochainMap (snd X F) q α), fun σ hσ => by
    change ω.1.1 (X.map (frontFace p q).op σ.1) * α.1 (F.map (backFace p q).op σ.2) = 0
    rw [ω.2 _ (A.map (frontFace p q).op hσ), zero_mul]⟩

private lemma ratHorn_mem_boundary {n d : ℕ} {i : Fin (n + 1)} {s : Δ[n] _⦋d⦌}
    (h : s ∈ (SSet.horn n i).obj (op ⦋d⦌)) : s ∈ (SSet.boundary n).obj (op ⦋d⦌) := by
  rw [SSet.mem_horn_iff_notMem_range] at h; rw [SSet.mem_boundary_iff_notMem_range]; rcases h with ⟨j, _, hj⟩; exact ⟨j, hj⟩

/-- Fundamental rational relative `p`-cocycle `ω_p ∈ N^p(Δ[p], ∂Δ[p]; ℚ)`. -/
def ratOmegaCochain (p : ℕ) : RatNormRelCochain Δ[p] (SSet.boundary p) p :=
  ⟨⟨fun σ => if σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = 𝟙 ⦋p⦌ := by ext i; exact congrArg Fin.val (congrArg (fun w => w i) (hτ.trans h))
      have : Mono φ := mono_of_mono_fac hid; have hle : p ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_boundary_iff_notMem_range] at hσ; rcases hσ with ⟨j, hj⟩; exact hj ⟨j, rfl⟩⟩

lemma ratOmegaCochain_cocycle (p : ℕ) : ratNormRelCoboundary Δ[p] (SSet.boundary p) p (ratOmegaCochain p) = 0 :=
  Subtype.ext <| Subtype.ext <| funext fun σ => ratCoboundary_mem_norm Δ[p] p (ratOmegaCochain p).1.2 σ
    ⟨p, Nat.lt_succ_self p, SSet.stdSimplex.objEquiv σ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌), SSet.stdSimplex.ext _ _ fun _ => rfl⟩

/-- Face `p`-cochain `ωFace p i ∈ N^p(Δ[p+1], Λ[p+1, i]; ℚ)` supported on `δ_i`. -/
def ratOmegaFace (p : ℕ) (i : Fin (p + 2)) : RatNormRelCochain Δ[p + 1] (SSet.horn (p + 1) i) p :=
  ⟨⟨fun σ => if σ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) then 1 else 0,
    fun σ ⟨m, hm, φ, τ, hτ⟩ => by
      dsimp only; refine if_neg fun h => ?_
      have hid : φ ≫ SSet.stdSimplex.objEquiv τ = SimplexCategory.δ i := by ext k; exact congrArg Fin.val (congrArg (fun w => w k) (hτ.trans h))
      have : Mono (φ ≫ SSet.stdSimplex.objEquiv τ) := hid ▸ inferInstance
      have : Mono φ := mono_of_mono φ (SSet.stdSimplex.objEquiv τ); have hle : p ≤ m := SimplexCategory.len_le_of_mono φ; omega⟩,
   fun σ hσ => by
    dsimp only; refine if_neg fun h => ?_
    rw [h, SSet.mem_horn_iff_notMem_range] at hσ; rcases hσ with ⟨j, hji, hj⟩; rcases Fin.exists_succAbove_eq hji with ⟨k, hk⟩; exact hj ⟨k, hk⟩⟩

/-- Signed coboundary of `ratOmegaFace p i`: `d(ωFace p i) = (-1)^i • ω_{p+1}`. -/
lemma ratCoboundary_omegaFace (p : ℕ) (i : Fin (p + 2)) :
    ratCoboundary Δ[p + 1] p (ratOmegaFace p i).1.1 = (-1 : ℚ) ^ i.val • (ratOmegaCochain (p + 1)).1.1 := by
  funext σ; by_cases hσ : σ = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)
  · subst hσ; rw [ratCoboundary_apply, Finset.sum_eq_single i]
    · have hi : Δ[p + 1].δ i (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p + 1⦌)) = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ i) :=
        SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [hi]; change (-1 : ℚ) ^ i.val * (if _ = _ then (1 : ℚ) else 0) = (-1 : ℚ) ^ i.val * (if _ = _ then 1 else 0)
      rw [if_pos rfl, if_pos rfl]
    · intro j _ hji
      rw [(ratOmegaFace p i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hji, fun ⟨k, hk⟩ => Fin.succAbove_ne j k hk⟩), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · by_cases hdeg : σ ∈ Δ[p + 1].degenerate (p + 1)
    · rw [ratCoboundary_mem_norm Δ[p + 1] p (ratOmegaFace p i).1.2 σ hdeg, Pi.smul_apply, (ratOmegaCochain (p + 1)).1.2 σ hdeg, smul_zero]
    · exfalso; apply hσ; apply SSet.stdSimplex.objEquiv.injective
      have : Mono (SSet.stdSimplex.objEquiv σ) := (SSet.stdSimplex.mem_nonDegenerate_iff_mono σ).mp (by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate])
      exact SimplexCategory.eq_id_of_mono (SSet.stdSimplex.objEquiv σ)

lemma ratRelCross_cocycle (p q : ℕ) (F : SSet.{0}) (α : ratNormCocycles F q) :
    ratNormRelCoboundary (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p)
      (ratRelCrossCochain (SSet.boundary p) F α.1 (ratOmegaCochain p)) = 0 := Subtype.ext <| Subtype.ext <| by
  change ratCoboundary (Δ[p] ⊗ F) (q + p) (ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) q α.1.1)
    (ratCochainMap (fst Δ[p] F) p (ratOmegaCochain p).1.1)) = 0
  rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary,
    show ratCoboundary Δ[p] p (ratOmegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (ratOmegaCochain_cocycle p),
    show ratCoboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp

lemma ratCochainCast_trans (S : SSet.{0}) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : RatCochain S a) :
    ratCochainCast S h2 (ratCochainCast S h1 x) = ratCochainCast S (h1.trans h2) x := by
  subst h1; subst h2; simp [ratCochainCast_refl]

private lemma ratRelCross_coboundary (p m : ℕ) (F : SSet.{0}) (β : RatNormCochain F m) :
    (⟨ratRelCrossCochain (SSet.boundary p) F (ratNormCoboundary F m β) (ratOmegaCochain p),
      ratRelCross_cocycle p (m + 1) F ⟨ratNormCoboundary F m β, ratNormCoboundary_sq F m β⟩⟩ :
        ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (m + 1 + p)) ∈
      ratNormRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (m + 1 + p) := by
  have hcast : m + p + 1 = m + 1 + p := (Nat.add_right_comm m 1 p).symm
  have hmem : ∀ (N : ℕ) (h : m + p + 1 = N) (z : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N),
      ratCochainCast (Δ[p] ⊗ F) h (ratCoboundary (Δ[p] ⊗ F) (m + p) (ratRelCrossCochain (SSet.boundary p) F β (ratOmegaCochain p)).1.1) = z.1.1.1 →
      z ∈ ratNormRelCoboundaries (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N := by
    rintro _ rfl z hz; refine ⟨ratRelCrossCochain (SSet.boundary p) F β (ratOmegaCochain p), Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    rwa [ratCochainCast_refl] at hz
  refine hmem (m + 1 + p) hcast _ ?_
  change ratCochainCast (Δ[p] ⊗ F) hcast (ratCoboundary (Δ[p] ⊗ F) (m + p)
    (ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) m β.1) (ratCochainMap (fst Δ[p] F) p (ratOmegaCochain p).1.1))) = _
  rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary,
    show ratCoboundary Δ[p] p (ratOmegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (ratOmegaCochain_cocycle p)]
  have hz : ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (snd Δ[p] F) m β.1) (ratCochainMap (fst Δ[p] F) (p + 1) 0) = 0 :=
    funext fun _ => by change _ * (0 : ℚ) = 0; exact mul_zero _
  rw [hz, smul_zero, add_zero, ratCochainCast_trans, ratCochainCast_refl]; rfl

def ratCrossOmegaMap (p q : ℕ) (F : SSet.{0}) :
    RatNormCohomology F q →ₗ[ℚ] RatNormRelCohomology (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
  Submodule.mapQ (ratNormCoboundaries F q) (ratNormRelCoboundaries _ _ (q + p))
    { toFun := fun α => ⟨ratRelCrossCochain (SSet.boundary p) F α.1 (ratOmegaCochain p), ratRelCross_cocycle p q F α⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [ratRelCrossCochain, ratNormCup])))
      map_smul' := fun _ _ => Subtype.ext (Subtype.ext (Subtype.ext (by simp [ratRelCrossCochain, ratNormCup]))) }
    (by cases q with | zero => simp [ratNormCoboundaries] | succ m => rintro _ ⟨β, rfl⟩; exact ratRelCross_coboundary p m F β)

private lemma ratObjMk1_eq_of_iff {n : ℕ} (a : Fin (n + 2)) (b : Fin (n + 1)) (j : Fin (n + 3)) (r : Fin (n + 2))
    (h : (b.predAbove r : ℕ) < a.1 ↔ (r : ℕ) < j.1) :
    ((Δ[1] : SSet.{0}).σ b (SSet.stdSimplex.objMk₁.{0} a)) r = (SSet.stdSimplex.objMk₁.{0} j) r := by
  change (SSet.stdSimplex.objMk₁.{0} a) (b.predAbove r) = (SSet.stdSimplex.objMk₁.{0} j) r
  by_cases hr : (r : ℕ) < j.1
  · rw [SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} j r (by change r.1 < j.1; exact hr),
      SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} a (b.predAbove r) (by change (b.predAbove r).1 < a.1; exact h.mpr hr)]
  · rw [SSet.stdSimplex.objMk₁_of_le_castSucc.{0} j r (by change j.1 ≤ r.1; omega),
      SSet.stdSimplex.objMk₁_of_le_castSucc.{0} a (b.predAbove r) (by change a.1 ≤ (b.predAbove r).1; have := mt h.mp hr; omega)]

private lemma ratPrismHomotopy_mem_norm (S : SSet.{0}) (m : ℕ) {η : RatCochain (S ⊗ Δ[1]) (m + 1)}
    (hη : η ∈ RatNormCochain (S ⊗ Δ[1]) (m + 1)) : prismHomotopy ℚ S m η ∈ RatNormCochain S m := by
  intro σ hσ; cases m with
  | zero => simp at hσ
  | succ m' =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hσ; rcases hσ with ⟨j, τ, rfl⟩
    change ∑ k : Fin (m' + 2), (-1 : ℤ) ^ (k : ℕ) • η (S.σ k (S.σ j τ), SSet.stdSimplex.objMk₁ k.succ.castSucc) = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    suffices hdeg : (S.σ k (S.σ j τ), SSet.stdSimplex.objMk₁ k.succ.castSucc) ∈ (S ⊗ Δ[1]).degenerate (m' + 2) by rw [hη _ hdeg, smul_zero]
    by_cases hkj : k.1 ≤ j.1
    · let k0 : Fin (m' + 1) := ⟨k.1, by omega⟩
      refine ⟨m' + 1, Nat.lt_succ_self _, SimplexCategory.σ j.succ, (S.σ k0 τ, SSet.stdSimplex.objMk₁ k.succ),
        Prod.ext (by rw [show k = k0.castSucc from Fin.ext rfl]; exact (ConcreteCategory.congr_hom (S.σ_comp_σ (i := k0) (j := j) hkj) τ).symm)
          (SSet.stdSimplex.ext _ _ fun r => ratObjMk1_eq_of_iff k.succ j.succ k.succ.castSucc r (by
            simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; split_ifs <;> first | omega | simp <;> omega))⟩
    · let k' : Fin (m' + 1) := ⟨k.1 - 1, by omega⟩
      have hk'_val : k'.1 = k.1 - 1 := rfl
      refine ⟨m' + 1, Nat.lt_succ_self _, SimplexCategory.σ j.castSucc, (S.σ k' τ, SSet.stdSimplex.objMk₁ k'.succ.castSucc),
        Prod.ext (by rw [show k = k'.succ from Fin.ext (by change k.1 = k.1 - 1 + 1; omega)]
                     exact ConcreteCategory.congr_hom (S.σ_comp_σ (i := j) (j := k') (by change j.1 ≤ k.1 - 1; omega)) τ)
          (SSet.stdSimplex.ext _ _ fun r => ratObjMk1_eq_of_iff k'.succ.castSucc j.castSucc k.succ.castSucc r (by
            simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hk'_val]; split_ifs <;> first | omega | (simp; omega)))⟩

private def ratConeHomotopyMap (p : ℕ) : Δ[p + 1] ⊗ Δ[1] ⟶ Δ[p + 1] where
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

/-- Acyclicity of `(Δ[p+1] ⊗ F, Λ[p+1, 0] ⊗ F)` on rational normalized relative cohomology. -/
theorem ratNormRelCohomology_horn_subsingleton (p n : ℕ) (F : SSet.{0}) :
    Subsingleton (RatNormRelCohomology (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n) := by
  have h10 : (1 : Fin (p + 2)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  refine ⟨fun x y => ?_⟩
  suffices ∀ z : RatNormRelCohomology (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n, z = 0 from (this x).trans (this y).symm
  intro z; refine Quotient.inductionOn' z fun α => ?_; change ratNormRelCohomologyMk _ _ n α = 0
  let H : (Δ[p + 1] ⊗ F) ⊗ Δ[1] ⟶ Δ[p + 1] ⊗ F :=
    { app := fun q => TypeCat.ofHom fun x => ((ratConeHomotopyMap p).app q (x.1.1, x.2), x.1.2), naturality := fun _ _ _ => rfl }
  have hH_horn : ∀ {m : ℕ} (x : ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) _⦋m⦌),
      x.1.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) → (H.app (op ⦋m⦌) x).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) := by
    intro m x hx; rw [SSet.mem_horn_iff_notMem_range] at hx ⊢; rcases hx with ⟨j, hj0, hj⟩
    refine ⟨j, hj0, fun ⟨i, hi⟩ => ?_⟩; change (if x.2 i = 0 then (0 : Fin (p + 2)) else x.1.1 i) = j at hi
    split_ifs at hi; exact hj0 hi.symm; exact hj ⟨i, hi⟩
  have hH0 : ∀ {m : ℕ} (x : (Δ[p + 1] ⊗ F) _⦋m⦌),
      (H.app (op ⦋m⦌) ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) x)).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋m⦌) := fun x =>
    (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨i, hi⟩ => by
      have h0 : ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x).2 i = 0 := rfl
      have hval : (H.app (op ⦋_⦌) ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x)).1 i = 0 := by
        change (if ((SSet.ι₀ (X := Δ[p + 1] ⊗ F)).app (op ⦋_⦌) x).2 i = 0 then (0 : Fin (p + 2)) else x.1 i) = 0; rw [if_pos h0]
      exact h10 (hi.symm.trans hval)⟩
  have hH1 : SSet.ι₁ (X := Δ[p + 1] ⊗ F) ≫ H = 𝟙 (Δ[p + 1] ⊗ F) := by
    apply NatTrans.ext; funext q; obtain ⟨⟨m⟩⟩ := q; ext ⟨a, b⟩; refine Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl
    have h1 : ((SSet.ι₁ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 1 := rfl
    change (if ((SSet.ι₁ (X := Δ[p + 1] ⊗ F)).app (op ⦋m⦌) (a, b)).2 i = 0 then (0 : Fin (p + 2)) else a i) = a i; rw [h1, if_neg one_ne_zero]
  cases n with
  | zero =>
    apply (Submodule.Quotient.mk_eq_zero _).mpr; refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_
    let e : (Δ[p + 1] ⊗ F) _⦋1⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := 1) (m := p + 1)
      ⟨fun i => if i = 0 then 0 else x.1 0, fun a b hab => by
        dsimp only; fin_cases a <;> fin_cases b; exact le_rfl; exact Fin.zero_le _; exact absurd hab (by decide); exact le_rfl⟩), F.σ 0 x.2)
    have hd : ratCoboundary (Δ[p + 1] ⊗ F) 0 α.1.1.1 e = 0 := congrFun (congrArg (fun z => z.1.1) α.2) e
    rw [ratCoboundary_apply, Fin.sum_univ_two] at hd
    have he0 : (Δ[p + 1] ⊗ F).δ 0 e = x := Prod.ext
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; change (if (1 : Fin 2) = 0 then 0 else x.1 0) = x.1 0; rfl)
      (by exact ConcreteCategory.congr_hom (F.δ_comp_σ_self (i := (0 : Fin 1))) x.2)
    have he1 : ((Δ[p + 1] ⊗ F).δ 1 e).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋0⦌) :=
      (SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨1, h10, fun ⟨i, hi⟩ => by fin_cases i; exact h10 hi.symm⟩
    rw [he0, α.1.2 _ he1] at hd; simp at hd; exact hd
  | succ m =>
    let η : RatCochain ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) (m + 1) := ratCochainMap H (m + 1) α.1.1.1
    let β : RatNormCochain (Δ[p + 1] ⊗ F) m := ⟨prismHomotopy ℚ (Δ[p + 1] ⊗ F) m η, ratPrismHomotopy_mem_norm _ m (ratCochainMap_mem_norm H (m + 1) α.1.1.2)⟩
    have hβ : β ∈ RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) m := fun σ hσ => by
      change ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • α.1.1.1 (H.app (op ⦋m + 1⦌) (((Δ[p + 1] ⊗ F).σ k σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [α.1.2 _ (hH_horn (((Δ[p + 1] ⊗ F).σ k σ), SSet.stdSimplex.objMk₁ k.succ.castSucc) ((SSet.horn (p + 1) 0).map (SimplexCategory.σ k).op hσ)), smul_zero]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨β, hβ⟩, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
    have hid := prismHomotopy_rat_coboundary (Δ[p + 1] ⊗ F) m η
    have hdη : ratCoboundary ((Δ[p + 1] ⊗ F) ⊗ Δ[1]) (m + 1) η = 0 := by
      rw [← ratCochainMap_coboundary, show ratCoboundary (Δ[p + 1] ⊗ F) (m + 1) α.1.1.1 = 0 from congrArg (fun z => z.1.1) α.2, map_zero]
    have hι0 : ratCochainMap SSet.ι₀ (m + 1) η = 0 := funext fun σ => α.1.2 _ (hH0 σ)
    have hι1 : ratCochainMap SSet.ι₁ (m + 1) η = α.1.1.1 := funext fun σ => by
      change α.1.1.1 ((SSet.ι₁ ≫ H).app (op ⦋m + 1⦌) σ) = α.1.1.1 σ; rw [hH1]; rfl
    rw [hdη, map_zero, add_zero, hι1, hι0, sub_zero] at hid; exact hid

/-! ### 2. Rational Simplex Künneth Equivalence -/

private def ratD0Prod (p : ℕ) (F : SSet.{0}) : Δ[p] ⊗ F ⟶ Δ[p + 1] ⊗ F where
  app q := TypeCat.ofHom fun x => ((SSet.stdSimplex.map (SimplexCategory.δ 0)).app q x.1, x.2)
  naturality _ _ _ := rfl

private lemma ratD0Prod_bd (p : ℕ) (F : SSet.{0}) (n : ℕ) (x : (Δ[p] ⊗ F) _⦋n⦌)
    (hx : x ∈ (prodSubcomplex (SSet.boundary p) F).obj (op ⦋n⦌)) :
    (ratD0Prod p F).app (op ⦋n⦌) x ∈ (prodSubcomplex (SSet.horn (p + 1) 0) F).obj (op ⦋n⦌) := by
  change x.1 ∈ (SSet.boundary p).obj (op ⦋n⦌) at hx; rw [SSet.mem_boundary_iff_notMem_range] at hx
  change ((ratD0Prod p F).app (op ⦋n⦌) x).1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋n⦌); rw [SSet.mem_horn_iff_notMem_range]
  rcases hx with ⟨j, hj⟩; exact ⟨j.succ, Fin.succ_ne_zero j, fun ⟨i, hi⟩ => hj ⟨i, Fin.succ_injective _ hi⟩⟩

private lemma ratD0Prod_inj (p : ℕ) (F : SSet.{0}) (n : ℕ) : Function.Injective ((ratD0Prod p F).app (op ⦋n⦌)) :=
  fun _ _ h => Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun z => z.1 i) h)) (congrArg (fun z => z.2) h)

private lemma ratD0Prod_ext (p : ℕ) (F : SSet.{0}) {n : ℕ}
    (β : RatNormRelCochain (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n) :
    ∃ βExt : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n,
      ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n βExt = β := by
  let f : RatCochain (Δ[p + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[p] ⊗ F) _⦋n⦌, (ratD0Prod p F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_d0 : ∀ x, f ((ratD0Prod p F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x', (ratD0Prod p F).app (op ⦋n⦌) x' = (ratD0Prod p F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, ratD0Prod_inj p F n hx.choose_spec]
  have hf_norm : f ∈ RatNormCochain (Δ[p + 1] ⊗ F) n := fun y hydeg => by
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
      have hz' : (ratD0Prod p F).app (op ⦋m⦌) z' = z := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (z.1 i) (hz0 i)) rfl
      have hchoose : (Δ[p] ⊗ F).map ψ.op z' = hy.choose := ratD0Prod_inj p F n <| by
        have hnat := ConcreteCategory.congr_hom ((ratD0Prod p F).naturality ψ.op) z'
        change (ratD0Prod p F).app (op ⦋n⦌) ((Δ[p] ⊗ F).map ψ.op z') = (Δ[p + 1] ⊗ F).map ψ.op ((ratD0Prod p F).app (op ⦋m⦌) z') at hnat
        rw [hnat, hz', hz, hy.choose_spec]
      exact β.1.2 hy.choose ⟨m, hm, ψ, z', hchoose⟩
    · rfl
  have hf_horn : (⟨f, hf_norm⟩ : RatNormCochain (Δ[p + 1] ⊗ F) n) ∈ RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n := fun y hyh => by
    simp only [f]; split_ifs with hy
    · change y.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋n⦌) at hyh; rw [SSet.mem_horn_iff_notMem_range] at hyh; rcases hyh with ⟨j, hj0, hj⟩
      refine β.2 hy.choose ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j.pred hj0, fun ⟨i, hi⟩ => hj ⟨i, ?_⟩⟩)
      rw [← congrArg (fun w => w.1 i) hy.choose_spec]; change (hy.choose.1 i).succ = j; rw [hi, Fin.succ_pred]
    · rfl
  exact ⟨⟨⟨f, hf_norm⟩, hf_horn⟩, Subtype.ext (Subtype.ext (funext hf_d0))⟩

private lemma ratD0Prod_coboundary_of_horn_cocycle (p n : ℕ) (F : SSet.{0})
    (γ : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n) (hdγ : ratNormRelCoboundary _ _ n γ = 0)
    (c : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n)
    (hc : ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n γ = c.1) : ratNormRelCohomologyMk _ _ n c = 0 := by
  cases n with
  | zero =>
    have hγ0 : γ = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (ratNormRelCohomology_horn_subsingleton p 0 F) (ratNormRelCohomologyMk _ _ 0 ⟨γ, hdγ⟩) 0))
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (by rw [← hc, hγ0, map_zero]; rfl))
  | succ r =>
    rcases (Submodule.Quotient.mk_eq_zero _).mp
      (@Subsingleton.elim _ (ratNormRelCohomology_horn_subsingleton p (r + 1) F) (ratNormRelCohomologyMk _ _ (r + 1) ⟨γ, hdγ⟩) 0) with ⟨ν, hν⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) r ν, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hc]; change ratNormCoboundary _ r (ratNormCochainMap (ratD0Prod p F) r ν.1) = ratNormCochainMap (ratD0Prod p F) (r + 1) γ.1
    rw [← ratNormCochainMap_coboundary]; exact congrArg (ratNormCochainMap (ratD0Prod p F) (r + 1)) (congrArg (fun z => z.1.1) hν)

private lemma ratD0Prod_mem_boundary (p n : ℕ) (F : SSet.{0})
    (μ : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n)
    (h0 : ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n μ = 0) :
    μ.1 ∈ RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.boundary (p + 1)) F) n := fun y hyb => by
  by_cases hyh : y.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋n⦌)
  · exact μ.2 y hyh
  · change y.1 ∈ (SSet.boundary (p + 1)).obj (op ⦋n⦌) at hyb; rw [SSet.mem_boundary_iff_notMem_range] at hyb; rcases hyb with ⟨j, hj⟩
    have hj0 : j = 0 := by by_contra hne; exact hyh ((SSet.mem_horn_iff_notMem_range _ 0).mpr ⟨j, hne, hj⟩)
    subst hj0
    let x : (Δ[p] ⊗ F) _⦋n⦌ := (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun i => (y.1 i).pred (fun h => hj ⟨i, h⟩), fun a b hab => by
        have hmon : (y.1 a).1 ≤ (y.1 b).1 := SSet.stdSimplex.monotone_apply y.1 hab
        change (y.1 a).1 - 1 ≤ (y.1 b).1 - 1; omega⟩), y.2)
    have hx : (ratD0Prod p F).app (op ⦋n⦌) x = y := Prod.ext (SSet.stdSimplex.ext _ _ fun i => Fin.succ_pred (y.1 i) (fun h => hj ⟨i, h⟩)) rfl
    rw [← hx]; exact congrFun (congrArg (fun z => z.1.1) h0) x

private lemma ratD0Prod_rel_lift (p n : ℕ) (F : SSet.{0})
    (αExt γ : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n)
    (c₁ c₂ : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) n)
    (hc₁ : c₁.1 = ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n αExt)
    (hc₂ : c₂.1 = ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n γ)
    (heq : ratNormRelCohomologyMk _ _ n c₁ = ratNormRelCohomologyMk _ _ n c₂) :
    ∃ ν : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) n,
      ratNormRelCoboundary _ _ n ν = 0 ∧ ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) n (αExt - γ - ν) = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [ratNormRelCoboundaries, Submodule.mem_bot] at hdiff
    refine ⟨0, map_zero _, ?_⟩; rw [sub_zero, map_sub, ← hc₁, ← hc₂]; exact congrArg Subtype.val hdiff
  | succ r =>
    rcases hdiff with ⟨η, hη⟩; rcases ratD0Prod_ext p F η with ⟨ηExt, hηExt⟩
    refine ⟨ratNormRelCoboundary _ _ r ηExt, Subtype.ext (ratNormCoboundary_sq _ r ηExt.1), ?_⟩
    rw [map_sub, map_sub, ← hc₁, ← hc₂]
    have hdη : ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (r + 1) (ratNormRelCoboundary _ _ r ηExt) = ratNormRelCoboundary _ _ r η := by
      rw [← hηExt]; exact Subtype.ext (ratNormCochainMap_coboundary (ratD0Prod p F) r ηExt.1).symm
    rw [hdη]; exact Subtype.ext (Subtype.ext (funext fun σ => by
      have h1 := congrFun (congrArg (fun z => z.1.1.1) hη) σ
      change (ratNormRelCoboundary _ _ r η).1.1 σ = c₁.1.1.1 σ - c₂.1.1.1 σ at h1
      change c₁.1.1.1 σ - c₂.1.1.1 σ - (ratNormRelCoboundary _ _ r η).1.1 σ = 0; linarith))

private lemma ratD0Prod_cross (p q : ℕ) (F : SSet.{0}) (α : RatNormCochain F q) :
    ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) (ratRelCrossCochain (SSet.horn (p + 1) 0) F α (ratOmegaFace p 0)) =
      ratRelCrossCochain (SSet.boundary p) F α (ratOmegaCochain p) := Subtype.ext <| Subtype.ext <| funext fun σ => by
  change α.1 (F.map (frontFace q p).op σ.2) * (ratOmegaFace p 0).1.1 (Δ[p + 1].map (backFace q p).op ((ratD0Prod p F).app (op ⦋q + p⦌) σ).1) =
    α.1 (F.map (frontFace q p).op σ.2) * (ratOmegaCochain p).1.1 (Δ[p].map (backFace q p).op σ.1)
  congr 1
  have hiff : Δ[p + 1].map (backFace q p).op ((ratD0Prod p F).app (op ⦋q + p⦌) σ).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) ↔
      Δ[p].map (backFace q p).op σ.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌) :=
    ⟨fun h => SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun w => w i) h),
     fun h => SSet.stdSimplex.ext _ _ fun i => congrArg Fin.succ (congrArg (fun w => w i) h)⟩
  change (if _ then (1 : ℚ) else 0) = (if _ then 1 else 0); simp only [hiff]

private lemma ratCoboundary_relCross_omegaFace (p q : ℕ) (F : SSet.{0}) (α : ratNormCocycles F q) :
    ratCoboundary (Δ[p + 1] ⊗ F) (q + p) (ratRelCrossCochain (SSet.horn (p + 1) 0) F α.1 (ratOmegaFace p 0)).1.1 =
      (-1 : ℚ) ^ q • (ratRelCrossCochain (SSet.boundary (p + 1)) F α.1 (ratOmegaCochain (p + 1))).1.1 := by
  show ratCoboundary (Δ[p + 1] ⊗ F) (q + p) (ratCochainCup (Δ[p + 1] ⊗ F) (ratCochainMap (snd Δ[p + 1] F) q α.1.1)
    (ratCochainMap (fst Δ[p + 1] F) p (ratOmegaFace p 0).1.1)) = _
  rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary,
    ratCoboundary_omegaFace p 0, Fin.val_zero, pow_zero, one_smul, show ratCoboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp; rfl

private lemma neg_one_pow_sq_q (q : ℕ) : ((-1 : ℚ) ^ q) * ((-1 : ℚ) ^ q) = 1 := by rw [← mul_pow]; norm_num

/-- **Rational Simplex Künneth Equivalence:** cupping on the right with `ω_p` induces a `ℚ`-linear
bijection `H_N^q(F; ℚ) ≃ₗ[ℚ] H_N^{q+p}(Δ[p] ⊗ F, ∂Δ[p] ⊗ F; ℚ)`. -/
theorem ratCrossOmegaMap_bijective (p : ℕ) (F : SSet.{0}) : ∀ q : ℕ, Function.Bijective (ratCrossOmegaMap p q F) := by
  induction p with
  | zero =>
    intro q
    let e0 : Δ[0] ⊗ F ≅ F :=
      { hom := snd Δ[0] F
        inv := { app := fun _ => TypeCat.ofHom fun y => (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩), y), naturality := fun _ _ _ => rfl }
        hom_inv_id := by apply NatTrans.ext; funext q'; obtain ⟨⟨m⟩⟩ := q'; ext ⟨_, _⟩; exact Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl
        inv_hom_id := rfl }
    let invMap : RatNormRelCohomology (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q →ₗ[ℚ] RatNormCohomology F q :=
      Submodule.mapQ (ratNormRelCoboundaries _ _ q) (ratNormCoboundaries F q)
        { toFun := fun α => ⟨ratNormCochainMap e0.inv q α.1.1, by
            change ratNormCoboundary F q _ = 0
            rw [← ratNormCochainMap_coboundary, show ratNormCoboundary (Δ[0] ⊗ F) q α.1.1 = 0 from congrArg Subtype.val α.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (by simp), map_smul' := fun _ _ => Subtype.ext (by simp) }
        (by cases q with | zero => simp [ratNormRelCoboundaries] | succ m => rintro _ ⟨β, rfl⟩; exact ⟨ratNormCochainMap e0.inv m β.1, Subtype.ext (ratNormCochainMap_coboundary e0.inv m β.1).symm⟩)
    have hω0 : ∀ x : Δ[0] _⦋0⦌, (ratOmegaCochain 0).1.1 x = 1 := fun x => by
      have heq : x = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
      change (if _ = _ then (1 : ℚ) else 0) = 1; rw [if_pos heq]
    refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun x => Quotient.inductionOn' x fun α => ?_, fun y => Quotient.inductionOn' y fun α => ?_⟩
    · refine congrArg (ratNormCohomologyMk F q) (Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1 (F.map (frontFace q 0).op σ) * (ratOmegaCochain 0).1.1 (Δ[0].map (backFace q 0).op (e0.inv.app (op ⦋q⦌) σ).1) = α.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id]; simp
    · refine congrArg (ratNormRelCohomologyMk _ _ q) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
      change α.1.1.1 (e0.inv.app (op ⦋q⦌) (F.map (frontFace q 0).op σ.2)) * (ratOmegaCochain 0).1.1 _ = α.1.1.1 σ
      rw [hω0, mul_one, frontFace_zero_right, op_id, show F.map (𝟙 (op ⦋q⦌)) σ.2 = σ.2 by simp]
      exact congrArg α.1.1.1 (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)) rfl)
  | succ p ih =>
    intro q
    constructor
    · intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub] at hx
      refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
      rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨μ, hμ⟩
      let γ : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) (q + p) :=
        ⟨(-1 : ℚ) ^ q • (ratRelCrossCochain (SSet.horn (p + 1) 0) F α.1 (ratOmegaFace p 0)).1 - μ.1, fun σ hσ => by
          simp [(ratRelCrossCochain (SSet.horn (p + 1) 0) F α.1 (ratOmegaFace p 0)).2 σ hσ, μ.2 σ (ratHorn_mem_boundary hσ)]⟩
      have hdγ : ratNormRelCoboundary _ _ (q + p) γ = 0 := Subtype.ext <| Subtype.ext <| by
        have hμ' : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) μ.1.1 = (ratRelCrossCochain (SSet.boundary (p + 1)) F α.1 (ratOmegaCochain (p + 1))).1.1 :=
          congrArg (fun z => z.1.1.1) hμ
        change ratCoboundary (Δ[p + 1] ⊗ F) (q + p) ((-1 : ℚ) ^ q • (ratRelCrossCochain _ _ α.1 (ratOmegaFace p 0)).1.1 - μ.1.1) = 0
        rw [map_sub, map_smul, ratCoboundary_relCross_omegaFace p q F α, smul_smul, neg_one_pow_sq_q, one_smul, hμ', sub_self]
      have hd0γ : ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) γ =
          (-1 : ℚ) ^ q • ratRelCrossCochain (SSet.boundary p) F α.1 (ratOmegaCochain p) := by
        rw [← ratD0Prod_cross p q F α.1]; refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
        have hμ0 : μ.1.1 ((ratD0Prod p F).app (op ⦋q + p⦌) σ) = 0 := μ.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
        change (-1 : ℚ) ^ q * _ - μ.1.1 ((ratD0Prod p F).app (op ⦋q + p⦌) σ) = (-1 : ℚ) ^ q * _; rw [hμ0, sub_zero]; rfl
      have hsmul0 : (-1 : ℚ) ^ q • ratCrossOmegaMap p q F (ratNormCohomologyMk F q α) = 0 := by
        have hc := ratD0Prod_coboundary_of_horn_cocycle p (q + p) F γ hdγ
          ((-1 : ℚ) ^ q • ⟨ratRelCrossCochain (SSet.boundary p) F α.1 (ratOmegaCochain p), ratRelCross_cocycle p q F α⟩) hd0γ
        rw [map_smul] at hc; exact hc
      apply (ih q).1; rw [map_zero]
      have := congrArg (((-1 : ℚ) ^ q) • ·) hsmul0
      rwa [smul_smul, neg_one_pow_sq_q, one_smul, smul_zero] at this
    · intro y; refine Quotient.inductionOn' y fun α => ?_
      have hα_coc : ratNormRelCoboundary (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) (q + p + 1)
          ⟨α.1.1, fun σ hσ => α.1.2 σ (ratHorn_mem_boundary hσ)⟩ = 0 :=
        Subtype.ext (show ratNormCoboundary (Δ[p + 1] ⊗ F) (q + p + 1) α.1.1 = 0 from congrArg Subtype.val α.2)
      rcases (Submodule.Quotient.mk_eq_zero _).mp
        (@Subsingleton.elim _ (ratNormRelCohomology_horn_subsingleton p (q + p + 1) F)
          (ratNormRelCohomologyMk _ _ (q + p + 1) ⟨⟨α.1.1, fun σ hσ => α.1.2 σ (ratHorn_mem_boundary hσ)⟩, hα_coc⟩) 0) with ⟨γ, hγ⟩
      have hγ' : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) γ.1.1 = α.1.1.1 := congrArg (fun z => z.1.1.1) hγ
      have hd0γ_coc : ratNormRelCoboundary _ _ (q + p) (ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) γ) = 0 :=
        Subtype.ext <| Subtype.ext <| funext fun σ => by
          change ratCoboundary (Δ[p] ⊗ F) (q + p) (ratCochainMap (ratD0Prod p F) (q + p) γ.1.1) σ = 0
          rw [← ratCochainMap_coboundary]; change (ratCoboundary (Δ[p + 1] ⊗ F) (q + p) γ.1.1) ((ratD0Prod p F).app (op ⦋q + p + 1⦌) σ) = 0
          rw [hγ']; exact α.1.2 _ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨0, fun ⟨i, hi⟩ => Fin.succ_ne_zero _ hi⟩)
      rcases (ih q).2 ((-1 : ℚ) ^ q • ratNormRelCohomologyMk _ _ (q + p) ⟨ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) γ, hd0γ_coc⟩) with ⟨x, hx⟩
      refine ⟨x, ?_⟩; refine Quotient.inductionOn' x (fun β hβ => ?_) hx
      have hβ' : ratNormRelCohomologyMk _ _ (q + p)
          ((-1 : ℚ) ^ q • ⟨ratRelCrossCochain (SSet.boundary p) F β.1 (ratOmegaCochain p), ratRelCross_cocycle p q F β⟩) =
          ratNormRelCohomologyMk _ _ (q + p) ⟨ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) γ, hd0γ_coc⟩ := by
        have := congrArg (((-1 : ℚ) ^ q) • ·) hβ
        rw [smul_smul, neg_one_pow_sq_q, one_smul] at this; rw [map_smul]; exact this
      rcases ratD0Prod_rel_lift p (q + p) F ((-1 : ℚ) ^ q • ratRelCrossCochain (SSet.horn (p + 1) 0) F β.1 (ratOmegaFace p 0)) γ
        _ _ (by rw [map_smul, ratD0Prod_cross p q F β.1]; rfl) rfl hβ' with ⟨ν, hν0, hμ0⟩
      let μ1 := (-1 : ℚ) ^ q • ratRelCrossCochain (SSet.horn (p + 1) 0) F β.1 (ratOmegaFace p 0) - γ - ν
      have hν0' : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) ν.1.1 = 0 := congrArg (fun z => z.1.1) hν0
      exact (Submodule.Quotient.eq _).mpr ⟨⟨μ1.1, ratD0Prod_mem_boundary p (q + p) F μ1 hμ0⟩, Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change ratCoboundary (Δ[p + 1] ⊗ F) (q + p) ((-1 : ℚ) ^ q • (ratRelCrossCochain _ _ β.1 (ratOmegaFace p 0)).1.1 - γ.1.1 - ν.1.1) σ =
          (ratRelCrossCochain _ _ β.1 (ratOmegaCochain (p + 1))).1.1 σ - α.1.1.1 σ
        rw [map_sub, map_sub, map_smul, ratCoboundary_relCross_omegaFace p q F β, smul_smul, neg_one_pow_sq_q, one_smul, hγ', hν0', sub_zero]; rfl⟩

/-- Canonical rational simplex Künneth isomorphism `H_N^q(F; ℚ) ≃ₗ[ℚ] H_N^{q+p}(Δ[p] ⊗ F, ∂Δ[p] ⊗ F; ℚ)`. -/
def ratCrossOmegaEquiv (p q : ℕ) (F : SSet.{0}) :
    RatNormCohomology F q ≃ₗ[ℚ] RatNormRelCohomology (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (q + p) :=
  LinearEquiv.ofBijective (ratCrossOmegaMap p q F) (ratCrossOmegaMap_bijective p F q)

/-- Pulling back `α × ωFace r i` to face `j` gives `α × ω_r` if `i = j` and `0` otherwise. -/
lemma ratFaceProd_pullback_omegaFace (r q : ℕ) (i j : Fin (r + 2)) (F : SSet.{0}) (α : RatNormCochain F q) :
    ratNormCochainMap (faceProd r j F) (q + r) (ratRelCrossCochain (SSet.horn (r + 1) i) F α (ratOmegaFace r i)).1 =
      if i = j then (ratRelCrossCochain (SSet.boundary r) F α (ratOmegaCochain r)).1 else 0 := by
  apply Subtype.ext; funext σ
  change α.1 (F.map (frontFace q r).op σ.2) * (ratOmegaFace r i).1.1 (Δ[r + 1].map (backFace q r).op ((faceProd r j F).app (op ⦋q + r⦌) σ).1) = _
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    change α.1 (F.map (frontFace q r).op σ.2) * _ = α.1 (F.map (frontFace q r).op σ.2) * (ratOmegaCochain r).1.1 (Δ[r].map (backFace q r).op σ.1)
    congr 1
    have hiff : Δ[r + 1].map (backFace q r).op ((faceProd r i F).app (op ⦋q + r⦌) σ).1 = SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) ↔
        Δ[r].map (backFace q r).op σ.1 = SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋r⦌) :=
      ⟨fun h => SSet.stdSimplex.ext _ _ fun k => Fin.succAbove_right_injective (congrArg (fun w => w k) h),
       fun h => SSet.stdSimplex.ext _ _ fun k => congrArg i.succAbove (congrArg (fun w => w k) h)⟩
    change (if _ then (1 : ℚ) else 0) = (if _ then 1 else 0); simp only [hiff]
  · rw [if_neg hij]; change _ * _ = 0
    rw [(ratOmegaFace r i).2 _ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, Ne.symm hij, fun ⟨_, hk⟩ => Fin.succAbove_ne j _ hk⟩), mul_zero]

/-! ### 3. Graded Cross-Product Commutation: `[ω_p × c] = (-1)^(p * q) • [c × ω_p]` -/

def ratNormRelCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    RatNormRelCohomology S A m ≃ₗ[ℚ] RatNormRelCohomology S A n := by subst h; exact LinearEquiv.refl ℚ _

lemma ratLeftCross_cocycle (p q : ℕ) (F : SSet.{0}) (α : ratNormCocycles F q) :
    ratNormRelCoboundary (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (p + q)
      (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1) = 0 := Subtype.ext <| Subtype.ext <| by
  change ratCoboundary (Δ[p] ⊗ F) (p + q) (ratCochainCup (Δ[p] ⊗ F) (ratCochainMap (fst Δ[p] F) p (ratOmegaCochain p).1.1)
    (ratCochainMap (snd Δ[p] F) q α.1.1)) = 0
  rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary,
    show ratCoboundary Δ[p] p (ratOmegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (ratOmegaCochain_cocycle p),
    show ratCoboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp

private lemma ratNormRelCohomologyCast_eq_of_coboundary {S : SSet.{0}} {A : S.Subcomplex} {a b m : ℕ}
    (hab : a = b) (ha : a = m + 1) (hb : b = m + 1) (z : ratNormRelCocycles S A a) (w : ratNormRelCocycles S A b)
    (μ : RatNormRelCochain S A m) (hμ : ratCoboundary S m μ.1.1 = ratCochainCast S ha z.1.1.1 - ratCochainCast S hb w.1.1.1) :
    ratNormRelCohomologyCast S A hab (ratNormRelCohomologyMk S A a z) = ratNormRelCohomologyMk S A b w := by
  subst hab; subst ha; simp only [ratCochainCast_refl] at hμ
  exact (Submodule.Quotient.eq _).mpr ⟨μ, Subtype.ext (Subtype.ext (Subtype.ext hμ))⟩

/-- **Graded cross commutation:** `[fst^*(ω_p) ⌣ snd^*(α)] = (-1)^(p * q) • [snd^*(α) ⌣ fst^*(ω_p)]`
in `RatNormRelCohomology (Δ[p] ⊗ F) (∂Δ[p] ⊗ F) (q + p)`, proved by induction on `p` via horn acyclicity. -/
theorem ratCrossOmega_left_eq_right (p q : ℕ) (F : SSet.{0}) (α : ratNormCocycles F q) :
    ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.add_comm p q)
      (ratNormRelCohomologyMk _ _ (p + q) ⟨ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1, ratLeftCross_cocycle p q F α⟩) =
    (-1 : ℚ) ^ (p * q) • ratCrossOmegaEquiv p q F (ratNormCohomologyMk F q α) := by
  induction p with
  | zero =>
    have hω0 : ∀ x : Δ[0] _⦋0⦌, (ratOmegaCochain 0).1.1 x = 1 := fun x => by
      have heq : x = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := SSet.stdSimplex.ext _ _ fun _ => Fin.ext (by omega)
      change (if _ = _ then (1 : ℚ) else 0) = 1; rw [if_pos heq]
    have hcast : ∀ (n : ℕ) (h : n = q) (z : ratNormRelCocycles (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) n)
        (w : ratNormRelCocycles (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) q),
        ratCochainCast (Δ[0] ⊗ F) h z.1.1.1 = w.1.1.1 →
        ratNormRelCohomologyCast (Δ[0] ⊗ F) (prodSubcomplex (SSet.boundary 0) F) h (ratNormRelCohomologyMk _ _ n z) = ratNormRelCohomologyMk _ _ q w := by
      rintro _ rfl z w hzw; rw [ratCochainCast_refl] at hzw; exact congrArg (ratNormRelCohomologyMk _ _ _) (Subtype.ext (Subtype.ext (Subtype.ext hzw)))
    rw [zero_mul, pow_zero, one_smul]; refine hcast (0 + q) (Nat.add_comm 0 q) _ _ (funext fun σ => ?_)
    change (ratOmegaCochain 0).1.1 _ * α.1.1 (F.map (backFace 0 q).op (F.map (simplexCast (Nat.add_comm 0 q)).op σ.2)) =
      α.1.1 (F.map (frontFace q 0).op σ.2) * (ratOmegaCochain 0).1.1 _
    rw [hω0, hω0, one_mul, mul_one, frontFace_zero_right, op_id, ← types_comp_apply (F.map _), ← F.map_comp, ← op_comp]
    have hbf : backFace 0 q ≫ simplexCast (Nat.add_comm 0 q) = 𝟙 ⦋q⦌ := by ext i; change 0 + i.1 = i.1; omega
    rw [hbf, op_id]
  | succ p ih =>
    let Lface := ratLeftCrossCochain (SSet.horn (p + 1) 0) F (ratOmegaFace p 0) α.1
    let Rface := ratRelCrossCochain (SSet.horn (p + 1) 0) F α.1 (ratOmegaFace p 0)
    let LfaceCast : RatNormRelCochain (Δ[p + 1] ⊗ F) (prodSubcomplex (SSet.horn (p + 1) 0) F) (q + p) :=
      ⟨⟨ratCochainCast _ (Nat.add_comm p q) Lface.1.1, ratCochainCast_mem_norm _ (Nat.add_comm p q) Lface.1.2⟩,
        (show ∀ (N : ℕ) (h : p + q = N) (σ : (Δ[p + 1] ⊗ F) _⦋N⦌), σ.1 ∈ (SSet.horn (p + 1) 0).obj (op ⦋N⦌) →
          ratCochainCast _ h Lface.1.1 σ = 0 by rintro _ rfl σ hσ; rw [ratCochainCast_refl]; exact Lface.2 σ hσ) (q + p) (Nat.add_comm p q)⟩
    have hd0_L : ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) LfaceCast =
        ⟨⟨ratCochainCast _ (Nat.add_comm p q) (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.1,
          ratCochainCast_mem_norm _ (Nat.add_comm p q) (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.2⟩,
          (show ∀ (N : ℕ) (h : p + q = N) (σ : (Δ[p] ⊗ F) _⦋N⦌), σ.1 ∈ (SSet.boundary p).obj (op ⦋N⦌) →
            ratCochainCast _ h (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.1 σ = 0 by
            rintro _ rfl σ hσ; rw [ratCochainCast_refl]; exact (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).2 σ hσ) (q + p) (Nat.add_comm p q)⟩ := by
      refine Subtype.ext <| Subtype.ext <| funext fun σ => ?_
      exact (show ∀ (N : ℕ) (h : p + q = N) (s : (Δ[p] ⊗ F) _⦋N⦌),
          ratCochainCast (Δ[p + 1] ⊗ F) h Lface.1.1 ((ratD0Prod p F).app (op ⦋N⦌) s) =
            ratCochainCast (Δ[p] ⊗ F) h (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.1 s by
        rintro _ rfl s; simp only [ratCochainCast_refl]
        change (ratOmegaFace p 0).1.1 (Δ[p + 1].map (frontFace p q).op ((ratD0Prod p F).app (op ⦋p + q⦌) s).1) * _ =
          (ratOmegaCochain p).1.1 (Δ[p].map (frontFace p q).op s.1) * _
        congr 1
        have hiff : Δ[p + 1].map (frontFace p q).op ((ratD0Prod p F).app (op ⦋p + q⦌) s).1 = SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0) ↔
            Δ[p].map (frontFace p q).op s.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌) :=
          ⟨fun h => SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ (congrArg (fun w => w i) h),
           fun h => SSet.stdSimplex.ext _ _ fun i => congrArg Fin.succ (congrArg (fun w => w i) h)⟩
        change (if _ then (1 : ℚ) else 0) = (if _ then 1 else 0); simp only [hiff]) (q + p) (Nat.add_comm p q) σ
    have hd0_R := ratD0Prod_cross p q F α.1
    have hcL_coc : ratNormRelCoboundary _ _ (q + p) (ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) LfaceCast) = 0 := by
      rw [hd0_L]; refine Subtype.ext <| Subtype.ext <| (show ∀ (N : ℕ) (h : p + q = N),
          ratCoboundary (Δ[p] ⊗ F) N (ratCochainCast _ h (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.1) = 0 by
        rintro _ rfl; rw [ratCochainCast_refl]; exact congrArg (fun z => z.1.1) (ratLeftCross_cocycle p q F α)) (q + p) (Nat.add_comm p q)
    have hih' : ratNormRelCohomologyMk _ _ (q + p) ⟨ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) LfaceCast, hcL_coc⟩ =
        ratNormRelCohomologyMk _ _ (q + p) ((-1 : ℚ) ^ (p * q) • ⟨ratRelCrossCochain (SSet.boundary p) F α.1 (ratOmegaCochain p), ratRelCross_cocycle p q F α⟩) := by
      have hcastL : ratNormRelCohomologyCast (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) (Nat.add_comm p q)
          (ratNormRelCohomologyMk _ _ (p + q) ⟨ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1, ratLeftCross_cocycle p q F α⟩) =
          ratNormRelCohomologyMk _ _ (q + p) ⟨ratNormRelCochainMap (ratD0Prod p F) (ratD0Prod_bd p F) (q + p) LfaceCast, hcL_coc⟩ :=
        (show ∀ (N : ℕ) (h : p + q = N) (w : ratNormRelCocycles (Δ[p] ⊗ F) (prodSubcomplex (SSet.boundary p) F) N),
            ratCochainCast _ h (ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1).1.1 = w.1.1.1 →
            ratNormRelCohomologyCast _ _ h (ratNormRelCohomologyMk _ _ (p + q) ⟨ratLeftCrossCochain (SSet.boundary p) F (ratOmegaCochain p) α.1, ratLeftCross_cocycle p q F α⟩) =
              ratNormRelCohomologyMk _ _ N w by
          rintro _ rfl w hzw; rw [ratCochainCast_refl] at hzw; exact congrArg (ratNormRelCohomologyMk _ _ _) (Subtype.ext (Subtype.ext (Subtype.ext hzw))))
          (q + p) (Nat.add_comm p q) _ (congrArg (fun z => z.1.1) hd0_L).symm
      rw [← hcastL, map_smul]; exact ih
    rcases ratD0Prod_rel_lift p (q + p) F LfaceCast ((-1 : ℚ) ^ (p * q) • Rface) _ _ rfl (by rw [map_smul, hd0_R]; rfl) hih' with ⟨ν, hν0, hμ0⟩
    let μ1 := LfaceCast - (-1 : ℚ) ^ (p * q) • Rface - ν
    rw [show (-1 : ℚ) ^ ((p + 1) * q) • ratCrossOmegaEquiv (p + 1) q F (ratNormCohomologyMk F q α) =
        ratNormRelCohomologyMk _ _ (q + (p + 1)) ((-1 : ℚ) ^ ((p + 1) * q) • ⟨ratRelCrossCochain (SSet.boundary (p + 1)) F α.1 (ratOmegaCochain (p + 1)), ratRelCross_cocycle (p + 1) q F α⟩) by
      rw [map_smul]; rfl]
    refine ratNormRelCohomologyCast_eq_of_coboundary (Nat.add_comm (p + 1) q) (by omega : (p + 1) + q = q + p + 1) rfl _ _
      ⟨μ1.1, ratD0Prod_mem_boundary p (q + p) F μ1 hμ0⟩ ?_
    have hdL : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) LfaceCast.1.1 =
        ratCochainCast (Δ[p + 1] ⊗ F) (by omega : (p + 1) + q = q + p + 1) (ratLeftCrossCochain (SSet.boundary (p + 1)) F (ratOmegaCochain (p + 1)) α.1).1.1 := by
      have hcomm : ∀ (N : ℕ) (h : p + q = N), ratCoboundary (Δ[p + 1] ⊗ F) N (ratCochainCast _ h Lface.1.1) =
          ratCochainCast _ (congrArg (· + 1) h) (ratCoboundary (Δ[p + 1] ⊗ F) (p + q) Lface.1.1) := by rintro _ rfl; simp [ratCochainCast_refl]
      rw [show LfaceCast.1.1 = ratCochainCast _ (Nat.add_comm p q) Lface.1.1 from rfl, hcomm (q + p) (Nat.add_comm p q)]
      have hd0 : ratCoboundary (Δ[p + 1] ⊗ F) (p + q) Lface.1.1 =
          ratCochainCast _ (Nat.add_right_comm p 1 q) (ratLeftCrossCochain (SSet.boundary (p + 1)) F (ratOmegaCochain (p + 1)) α.1).1.1 := by
        show ratCoboundary (Δ[p + 1] ⊗ F) (p + q) (ratCochainCup (Δ[p + 1] ⊗ F) (ratCochainMap (fst Δ[p + 1] F) p (ratOmegaFace p 0).1.1)
          (ratCochainMap (snd Δ[p + 1] F) q α.1.1)) = _
        rw [ratCoboundary_ratCochainCup, ← ratCochainMap_coboundary, ← ratCochainMap_coboundary,
          ratCoboundary_omegaFace p 0, Fin.val_zero, pow_zero, one_smul, show ratCoboundary F q α.1.1 = 0 from congrArg Subtype.val α.2]; simp; rfl
      rw [hd0, ratCochainCast_trans]
    have hdR := ratCoboundary_relCross_omegaFace p q F α
    have hν0' : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) ν.1.1 = 0 := congrArg (fun z => z.1.1) hν0
    have hμval : μ1.1.1 = LfaceCast.1.1 - (-1 : ℚ) ^ (p * q) • Rface.1.1 - ν.1.1 := rfl
    have hEq : ratCoboundary (Δ[p + 1] ⊗ F) (q + p) μ1.1.1 =
        ratCochainCast (Δ[p + 1] ⊗ F) (by omega : (p + 1) + q = q + p + 1) (ratLeftCrossCochain (SSet.boundary (p + 1)) F (ratOmegaCochain (p + 1)) α.1).1.1 -
          (-1 : ℚ) ^ ((p + 1) * q) • (ratRelCrossCochain (SSet.boundary (p + 1)) F α.1 (ratOmegaCochain (p + 1))).1.1 := by
      rw [hμval, map_sub, map_sub, map_smul, hdL, hdR, hν0', sub_zero, smul_smul, ← pow_add, show p * q + q = (p + 1) * q by ring]
    rw [ratCochainCast_refl]; exact hEq

/-- Non-vacuous sanity check: `ratCrossOmegaEquiv 1 0 Δ[0]` is a linear bijection. -/
theorem rationalRelKunneth_sanity : Function.Bijective (ratCrossOmegaEquiv 1 0 Δ[0]) :=
  (ratCrossOmegaEquiv 1 0 Δ[0]).bijective

end SymmetryPhysics.Topology.GeometricBordism.RationalSerre
