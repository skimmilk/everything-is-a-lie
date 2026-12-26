/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.DFinsupp.Module
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.HomologySerreCore
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreSign

/-!
# `E_1` Page of the Integral Simplicial Serre Spectral Sequence

Constructs the homological base-skeleton filtration spectral sequence `serreIntChainComplex p`
for any simplicial morphism `p : E ⟶ B` in `SSet.{0}` and identifies its `E^1` page:

1. **Filtered chain complex (`serreIntChainComplex`, `serreIntChainComplex_homologyEquiv`):**
   `F_r C_n(E)` consists of integral `n`-chains supported on simplices whose base image has
   `BaseDegLT B (r + 1) n`, with total homology canonically `IntHomology E n`.
2. **`E^1` direct-sum decomposition (`serreIntE1Equiv`, `serreIntE1Equiv_apply`,
   `serreIntE1Equiv_symm_single`):**
   `(serreIntChainComplex p).Page 1 r n ≃ₗ[ℤ] ⨁_{b : B.nonDegenerate r} H_n(simplexPullback p b, pullbackBoundary p b; ℤ)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Base-Skeleton Filtered Integral Chain Complex -/

/-- Submodule of integral `n`-chains on `E` supported on simplices with base dimension `≤ r`. -/
def baseIntFilt {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : Submodule ℤ (IntChain E n) where
  carrier := { c | ∀ σ : E _⦋n⦌, ¬ BaseDegLT B (r + 1) n (p.app (op ⦋n⦌) σ) → c σ = 0 }
  zero_mem' _ _ := rfl
  add_mem' hc hd σ hσ := by rw [Finsupp.add_apply, hc σ hσ, hd σ hσ, add_zero]
  smul_mem' _ _ hc σ hσ := by rw [Finsupp.smul_apply, hc σ hσ, smul_zero]

private lemma baseIntFilt_mono {E B : SSet.{0}} (p : E ⟶ B) {r₁ r₂ n : ℕ} (h : r₁ ≤ r₂) :
    baseIntFilt p r₁ n ≤ baseIntFilt p r₂ n :=
  fun _ hc σ hσ => hc σ fun h1 => hσ (h1.mono (Nat.add_le_add_right h 1))

private lemma baseIntFilt_top {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) : baseIntFilt p n n = ⊤ :=
  eq_top_iff.mpr fun _ _ σ hσ => (hσ ⟨n, Nat.lt_succ_self n, 𝟙 ⦋n⦌, p.app (op ⦋n⦌) σ, by rw [op_id, B.map_id]; rfl⟩).elim

private lemma baseIntFilt_d {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (c : IntChain E (n + 1))
    (hc : c ∈ baseIntFilt p r (n + 1)) : intBoundary E n c ∈ baseIntFilt p r n := by
  intro σ hσ
  have hterm : ∀ τ : E _⦋n + 1⦌, c τ ≠ 0 → ∀ i : Fin (n + 2), E.δ i τ ≠ σ := fun τ hτ i heq => by
    have hlt : BaseDegLT B (r + 1) (n + 1) (p.app (op ⦋n + 1⦌) τ) := by by_contra h; exact hτ (hc τ h)
    have hnat : p.app (op ⦋n⦌) (E.δ i τ) = B.δ i (p.app (op ⦋n + 1⦌) τ) :=
      ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) τ
    exact hσ (heq ▸ hnat ▸ hlt.map (SimplexCategory.δ i))
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [intBoundary_single, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [Finsupp.single_apply, if_neg (hterm τ (Finsupp.mem_support_iff.mp hτ) i)]

/-- Homological base-skeleton filtered integral chain complex of any morphism `p : E ⟶ B`. -/
abbrev serreIntChainComplex {E B : SSet.{0}} (p : E ⟶ B) : FilteredIntChainComplex.{0} where
  C n := IntChain E n
  d n := intBoundary E n
  d_d n x := intBoundary_intBoundary E n x
  F k n := match k with
    | Int.ofNat r => baseIntFilt p r n
    | Int.negSucc _ => ⊥
  F_neg k hk _ := by
    cases k with
    | ofNat r => exact (not_lt_of_ge (Int.natCast_nonneg r) hk).elim
    | negSucc _ => rfl
  F_mono k n := by
    cases k with
    | ofNat r => exact baseIntFilt_mono p (Nat.le_succ r)
    | negSucc _ => exact bot_le
  F_top n := baseIntFilt_top p n
  F_d k n x hx := by
    cases k with
    | ofNat r => exact baseIntFilt_d p r n x hx
    | negSucc _ => rw [(Submodule.mem_bot ℤ).mp hx, map_zero]; exact Submodule.zero_mem _

private lemma serreF_ofNat {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreIntChainComplex p).F (r : ℤ) n = baseIntFilt p r n := rfl

private lemma serreF_succ_sub_one {E B : SSet.{0}} (p : E ⟶ B) (r' n : ℕ) :
    (serreIntChainComplex p).F (((r' + 1 : ℕ) : ℤ) - 1) n = baseIntFilt p r' n := by
  rw [show ((r' + 1 : ℕ) : ℤ) - 1 = (r' : ℤ) by omega]

/-- Total homology of `serreIntChainComplex p` is canonically `IntHomology E n`. -/
def serreIntChainComplex_homologyEquiv {E B : SSet.{0}} (p : E ⟶ B) (n : ℕ) :
    (serreIntChainComplex p).Homology n ≃ₗ[ℤ] IntHomology E n :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (by cases n <;> rfl)) (by
    ext ⟨z, hz⟩; simp only [Submodule.mem_map]; constructor
    · rintro ⟨⟨y, _⟩, ⟨w, hw⟩, heq⟩; obtain rfl : y = z := congrArg Subtype.val heq
      exact ⟨w, Subtype.ext (congrArg Subtype.val hw)⟩
    · rintro ⟨w, hw⟩; refine ⟨⟨z, by cases n <;> exact hz⟩, ⟨w, Subtype.ext (congrArg Subtype.val hw)⟩, rfl⟩)

/-! ### 2. Eilenberg–Zilber Chain Projection and `E^1` Decomposition -/

lemma epi_not_baseDegLT {B : SSet.{0}} {r n : ℕ} (b : B.nonDegenerate r)
    (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] : ¬ BaseDegLT B r n (B.map ψ.op b.1) := by
  rintro ⟨m, hm, φ, τ, hτ⟩; obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi ψ
  exact b.2 ⟨m, hm, s.section_ ≫ φ, τ, by
    have h1 := congrArg (B.map s.section_.op) hτ
    have hL : B.map s.section_.op (B.map ψ.op b.1) = b.1 := by
      rw [← types_comp_apply (B.map ψ.op), ← B.map_comp, ← op_comp, s.id, op_id, B.map_id]; rfl
    rw [hL] at h1; rw [op_comp, B.map_comp]; exact h1.symm⟩

lemma epi_of_not_boundary {r n : ℕ} (s : Δ[r] _⦋n⦌) (hs : s ∉ (SSet.boundary r).obj (op ⦋n⦌)) :
    Epi (SSet.stdSimplex.objEquiv.{0} s) := by
  rw [SimplexCategory.epi_iff_surjective]; intro j
  by_contra h; push Not at h
  exact hs ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j, fun ⟨a, ha⟩ => h a ha⟩)

lemma not_boundary_of_epi {r n : ℕ} (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] :
    SSet.stdSimplex.objEquiv.{0}.symm ψ ∉ (SSet.boundary r).obj (op ⦋n⦌) := fun hbd => by
  rw [SSet.mem_boundary_iff_notMem_range] at hbd; rcases hbd with ⟨j, hj⟩
  rcases (SimplexCategory.epi_iff_surjective (f := ψ)).mp ‹_› j with ⟨a, ha⟩
  exact hj ⟨a, by change ψ.toOrderHom a = j; exact ha⟩

lemma ez_eq_of_map_eq_epi {B : SSet.{0}} {r n : ℕ} {b' b : B.nonDegenerate r}
    {θ φ : ⦋n⦌ ⟶ ⦋r⦌} [Epi φ] (heq : B.map θ.op b'.1 = B.map φ.op b.1) :
    b' = b ∧ θ = φ := by
  have hEpiθ : Epi θ := by
    by_contra hnepi
    have hbd : SSet.stdSimplex.objEquiv.{0}.symm θ ∈ (SSet.boundary r).obj (op ⦋n⦌) := by
      by_contra hnbd; exact hnepi (by simpa using epi_of_not_boundary _ hnbd)
    rcases boundary_factors_lt hbd with ⟨m, hm, α, β, hfac⟩
    exact epi_not_baseDegLT b φ ⟨m, hm, α, B.map β.op b'.1, by
      rw [← heq, ← show α ≫ β = θ from by simpa using hfac, op_comp, B.map_comp]; rfl⟩
  exact ⟨B.unique_nonDegenerate_simplex _ θ b' heq.symm φ b rfl,
    B.unique_nonDegenerate_map _ θ b' heq.symm φ b rfl⟩

lemma mem_intSubcomplexChains_of_vanish' {X : SSet.{0}} (A : X.Subcomplex) (m : ℕ)
    (c : IntChain X m) (hc : ∀ σ : X _⦋m⦌, σ ∉ A.obj (op ⦋m⦌) → c σ = 0) :
    c ∈ intSubcomplexChains X A m := by
  let f : (A : SSet.{0}) _⦋m⦌ → X _⦋m⦌ := A.ι.app (op ⦋m⦌)
  have hf : Function.Injective f := fun _ _ h => Subtype.ext h
  refine ⟨Finsupp.comapDomain f c hf.injOn, Finsupp.ext fun σ => ?_⟩
  change (Finsupp.mapDomain f (Finsupp.comapDomain f c hf.injOn)) σ = c σ
  by_cases h : σ ∈ A.obj (op ⦋m⦌)
  · let y : (A : SSet.{0}) _⦋m⦌ := ⟨σ, h⟩
    change (Finsupp.mapDomain f _) (f y) = c (f y)
    rw [Finsupp.mapDomain_apply hf]; exact Finsupp.comapDomain_apply f c hf.injOn y
  · rw [hc σ h, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun x _ => by rw [Finsupp.single_apply, if_neg (fun heq : f x = σ => h (heq ▸ x.2))]

/-- Chain-level projection onto the `b`-summand of `F_r C_n(E) / F_{r-1} C_n(E)`. -/
def projChain {E B : SSet.{0}} (p : E ⟶ B) (r : ℕ) (b : B.nonDegenerate r) (n : ℕ) :
    IntChain E n →ₗ[ℤ] IntChain (simplexPullback p b.1) n :=
  Finsupp.lsum ℤ fun σ =>
    if h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ), p.app (op ⦋n⦌) σ = B.map ψ.op b.1 then
      Finsupp.lsingle ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm h.choose),
        by rw [Equiv.apply_symm_apply]; exact h.choose_spec.choose_spec⟩
    else 0

lemma projChain_single_hit {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (σ : E _⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] (hψ : p.app (op ⦋n⦌) σ = B.map ψ.op b.1) (c : ℤ) :
    projChain p r b n (Finsupp.single σ c) =
      Finsupp.single ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hψ⟩ c := by
  simp only [projChain, Finsupp.lsum_single]
  have hex : ∃ (ψ' : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ'), p.app (op ⦋n⦌) σ = B.map ψ'.op b.1 := ⟨ψ, ‹_›, hψ⟩
  rw [dif_pos hex]; have : Epi hex.choose := hex.choose_spec.choose
  have hψeq : hex.choose = ψ := B.unique_nonDegenerate_map _ hex.choose b hex.choose_spec.choose_spec ψ b hψ
  exact congrArg (fun x => Finsupp.single x c)
    (Subtype.ext (Prod.ext rfl (congrArg (SSet.stdSimplex.objEquiv.{0}.symm) hψeq)))

lemma projChain_single_miss {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (σ : E _⦋n⦌) (hmiss : ¬ ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ), p.app (op ⦋n⦌) σ = B.map ψ.op b.1) (c : ℤ) :
    projChain p r b n (Finsupp.single σ c) = 0 := by
  simp only [projChain, Finsupp.lsum_single, dif_neg hmiss, LinearMap.zero_apply]

lemma projChain_apply_not_bd {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (c : IntChain E n) (σ' : (simplexPullback p b.1) _⦋n⦌)
    (hσ' : σ' ∉ (pullbackBoundary p b.1).obj (op ⦋n⦌)) :
    projChain p r b n c σ' = c σ'.1.1 := by
  have : Epi (SSet.stdSimplex.objEquiv.{0} σ'.1.2) := epi_of_not_boundary σ'.1.2 hσ'
  refine Finsupp.induction_linear c (by simp only [map_zero, Finsupp.zero_apply])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply, hx, hy]) fun τ a => ?_
  by_cases h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ), p.app (op ⦋n⦌) τ = B.map ψ.op b.1
  · rcases h with ⟨ψ, hψ, hb⟩; have : Epi ψ := hψ
    rw [projChain_single_hit p b τ ψ hb a]
    by_cases hτ : τ = σ'.1.1
    · have hpt : (⟨(τ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩ :
          (simplexPullback p b.1) _⦋n⦌) = σ' := by
        apply Subtype.ext; refine Prod.ext hτ ?_
        have hψeq : ψ = SSet.stdSimplex.objEquiv.{0} σ'.1.2 := (ez_eq_of_map_eq_epi (hb.symm.trans (hτ ▸ σ'.2))).2
        exact (congrArg SSet.stdSimplex.objEquiv.{0}.symm hψeq).trans (Equiv.symm_apply_apply _ _)
      rw [hpt, hτ]; exact (Finsupp.single_eq_same).trans (Finsupp.single_eq_same).symm
    · have hne : (⟨(τ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩ :
          (simplexPullback p b.1) _⦋n⦌) ≠ σ' := fun heq => hτ (congrArg (fun x => x.1.1) heq)
      exact (Finsupp.single_eq_of_ne' hne).trans (Finsupp.single_eq_of_ne' hτ).symm
  · rw [projChain_single_miss p b τ h a, Finsupp.zero_apply]
    exact (Finsupp.single_eq_of_ne' (fun heq : τ = σ'.1.1 => h ⟨SSet.stdSimplex.objEquiv.{0} σ'.1.2, ‹_›, heq ▸ σ'.2⟩)).symm

private lemma projChain_boundary_apply_not_bd {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ}
    (b : B.nonDegenerate r) (c : IntChain E (n + 1)) (hc : c ∈ baseIntFilt p r (n + 1))
    (σ' : (simplexPullback p b.1) _⦋n⦌) (hσ' : σ' ∉ (pullbackBoundary p b.1).obj (op ⦋n⦌)) :
    intBoundary (simplexPullback p b.1) n (projChain p r b (n + 1) c) σ' =
      projChain p r b n (intBoundary E n c) σ' := by
  have : Epi (SSet.stdSimplex.objEquiv.{0} σ'.1.2) := epi_of_not_boundary σ'.1.2 hσ'
  rw [projChain_apply_not_bd p b (intBoundary E n c) σ' hσ', ← Finsupp.sum_single c, Finsupp.sum,
    map_sum, map_sum, map_sum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hlt : BaseDegLT B (r + 1) (n + 1) (p.app (op ⦋n + 1⦌) τ) := by
    by_contra h; exact Finsupp.mem_support_iff.mp hτ (hc τ h)
  obtain ⟨k, ψ, hψ, b', hb'⟩ := B.exists_nonDegenerate (p.app (op ⦋n + 1⦌) τ); have : Epi ψ := hψ
  have hkle : k ≤ r := by
    by_contra hgt; push Not at hgt
    exact epi_not_baseDegLT b' ψ (hb' ▸ hlt.mono (show r + 1 ≤ k by omega))
  rw [show Finsupp.single τ (c τ) = c τ • Finsupp.single τ (1 : ℤ) by simp [Finsupp.smul_single],
    map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]; congr 1
  by_cases hkr : k = r
  · subst k
    by_cases hbb : b' = b
    · subst b'
      let τ' : (simplexPullback p b.1) _⦋n + 1⦌ :=
        ⟨(τ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb'⟩
      have hL : intBoundary (simplexPullback p b.1) n (Finsupp.single τ' 1) σ' =
          ∑ j : Fin (n + 2), Finsupp.single ((simplexPullback p b.1).δ j τ') ((-1 : ℤ) ^ (j : ℕ) * 1) σ' :=
        (congrArg (fun f : IntChain (simplexPullback p b.1) n => f σ')
          (intBoundary_single (simplexPullback p b.1) n τ' 1)).trans (Finsupp.finsetSum_apply _ _ _)
      rw [projChain_single_hit p b τ ψ hb' 1, intBoundary_single E n, Finsupp.finsetSum_apply]
      refine hL.trans (Finset.sum_congr rfl fun j _ => ?_)
      by_cases h2 : E.δ j τ = σ'.1.1
      · have h1 : (simplexPullback p b.1).δ j τ' = σ' := by
          apply Subtype.ext; refine Prod.ext h2 ?_
          have hnat : B.map (SimplexCategory.δ j ≫ ψ).op b.1 = B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op b.1 := by
            have h0 : p.app (op ⦋n⦌) (E.δ j τ) = B.δ j (p.app (op ⦋n + 1⦌) τ) :=
              ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) τ
            calc B.map (SimplexCategory.δ j ≫ ψ).op b.1 = B.δ j (B.map ψ.op b.1) := by rw [op_comp, B.map_comp]; rfl
              _ = p.app (op ⦋n⦌) (E.δ j τ) := by rw [h0, hb']
              _ = B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op b.1 := h2 ▸ σ'.2
          exact SSet.stdSimplex.objEquiv.{0}.injective (ez_eq_of_map_eq_epi hnat).2
        rw [h1, h2]; exact (Finsupp.single_eq_same).trans (Finsupp.single_eq_same).symm
      · have h1 : (simplexPullback p b.1).δ j τ' ≠ σ' := fun heq => h2 (congrArg (fun x => x.1.1) heq)
        exact (Finsupp.single_eq_of_ne' h1).trans (Finsupp.single_eq_of_ne' h2).symm
    · have hmiss : ¬ ∃ (ψ₀ : ⦋n + 1⦌ ⟶ ⦋r⦌) (_ : Epi ψ₀), p.app (op ⦋n + 1⦌) τ = B.map ψ₀.op b.1 :=
        fun ⟨ψ₀, hψ₀, h0⟩ => hbb (B.unique_nonDegenerate_simplex _ ψ b' hb' ψ₀ b h0)
      rw [projChain_single_miss p b τ hmiss 1, map_zero, Finsupp.zero_apply, intBoundary_single,
        Finsupp.finsetSum_apply]
      symm; refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne' fun heq => ?_
      have hnat : B.map (SimplexCategory.δ j ≫ ψ).op b'.1 = B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op b.1 := by
        have h0 : p.app (op ⦋n⦌) (E.δ j τ) = B.δ j (p.app (op ⦋n + 1⦌) τ) :=
          ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) τ
        calc B.map (SimplexCategory.δ j ≫ ψ).op b'.1 = B.δ j (B.map ψ.op b'.1) := by rw [op_comp, B.map_comp]; rfl
          _ = p.app (op ⦋n⦌) (E.δ j τ) := by rw [h0, hb']
          _ = B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op b.1 := heq ▸ σ'.2
      exact hbb (ez_eq_of_map_eq_epi hnat).1
  · have hklt : k < r := by omega
    have hmiss : ¬ ∃ (ψ₀ : ⦋n + 1⦌ ⟶ ⦋r⦌) (_ : Epi ψ₀), p.app (op ⦋n + 1⦌) τ = B.map ψ₀.op b.1 :=
      fun ⟨ψ₀, hψ₀, h0⟩ => epi_not_baseDegLT b ψ₀ ⟨k, hklt, ψ, b'.1, h0.symm.trans hb'⟩
    rw [projChain_single_miss p b τ hmiss 1, map_zero, Finsupp.zero_apply, intBoundary_single, Finsupp.finsetSum_apply]
    symm; refine Finset.sum_eq_zero fun j _ => Finsupp.single_eq_of_ne' fun heq => ?_
    have h0 : p.app (op ⦋n⦌) (E.δ j τ) = B.δ j (p.app (op ⦋n + 1⦌) τ) :=
      ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ j).op) τ
    have hbdlt : BaseDegLT B r n (B.map (SSet.stdSimplex.objEquiv.{0} σ'.1.2).op b.1) := by
      rw [← σ'.2, ← heq, h0]
      exact BaseDegLT.map (SimplexCategory.δ j) ⟨k, hklt, ψ, b'.1, hb'⟩
    exact epi_not_baseDegLT b _ hbdlt

private lemma projChain_zero_of_lt {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (c : IntChain E n) (hc : c ∈ (serreIntChainComplex p).F ((r : ℤ) - 1) n) :
    projChain p r b n c = 0 := by
  cases r with
  | zero => rw [(Submodule.mem_bot ℤ).mp hc, map_zero]
  | succ r' =>
    rw [serreF_succ_sub_one p r' n] at hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun τ hτ => ?_
    have hlt : BaseDegLT B (r' + 1) n (p.app (op ⦋n⦌) τ) := by by_contra h; exact Finsupp.mem_support_iff.mp hτ (hc τ h)
    exact projChain_single_miss p b τ (fun ⟨ψ, hψ, hb⟩ => epi_not_baseDegLT b ψ (hb ▸ hlt)) (c τ)

private lemma projChain_mem_relCycles {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (c : (serreIntChainComplex p).Z 1 r n) :
    projChain p r b n c.1 ∈ intRelCycles (simplexPullback p b.1) (pullbackBoundary p b.1) n := by
  cases n with
  | zero => trivial
  | succ m =>
    refine mem_intSubcomplexChains_of_vanish' (pullbackBoundary p b.1) m _ fun σ' hσ' => ?_
    rw [projChain_boundary_apply_not_bd p b c.1 c.2.1 σ' hσ', projChain_zero_of_lt p b (intBoundary E m c.1) c.2.2,
      Finsupp.zero_apply]

/-- Projection from `Page 1 r n` to the `b`-summand relative homology. -/
def projHomology {E B : SSet.{0}} (p : E ⟶ B) (r : ℕ) (b : B.nonDegenerate r) (n : ℕ) :
    (serreIntChainComplex p).Page 1 r n →ₗ[ℤ]
      IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
  Submodule.liftQ ((serreIntChainComplex p).denomInZ 1 r n)
    { toFun := fun c => intRelHomologyMk _ _ n ⟨projChain p r b n c.1, projChain_mem_relCycles p b c⟩
      map_add' := fun _ _ => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg (intRelHomologyMk _ _ n) (Subtype.ext (map_smul _ _ _)) }
    (fun c hc => by
      rcases Submodule.mem_sup.mp hc with ⟨u, hu, _, ⟨_, w, hwF, rfl⟩, huv⟩
      have hcw_val : (c.1 : IntChain E n) = (u : IntChain E n) + intBoundary E n w := huv.symm
      have hwF' : (w : IntChain E (n + 1)) ∈ baseIntFilt p r (n + 1) := by
        rw [show (r : ℤ) + (0 : ℕ) = (r : ℤ) by omega] at hwF; exact hwF
      have huF : u ∈ (serreIntChainComplex p).F ((r : ℤ) - 1) n := by cases n <;> [exact hu; exact hu.1]
      have hcw : projChain p r b n c.1 = projChain p r b n (intBoundary E n w) := by
        rw [hcw_val, map_add, projChain_zero_of_lt p b u huF, zero_add]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rcases mem_intSubcomplexChains_of_vanish' (pullbackBoundary p b.1) n
          (projChain p r b n c.1 - intBoundary (simplexPullback p b.1) n (projChain p r b (n + 1) w))
          (fun σ' hσ' => by rw [Finsupp.sub_apply, hcw, projChain_boundary_apply_not_bd p b w hwF' σ' hσ', sub_self])
        with ⟨a, ha⟩
      have hsum : projChain p r b n c.1 = intBoundary (simplexPullback p b.1) n (projChain p r b (n + 1) w) +
          intChainMap (pullbackBoundary p b.1).ι n a := by rw [ha]; abel
      convert Submodule.add_mem (intRelBoundaries (simplexPullback p b.1) (pullbackBoundary p b.1) n)
        (Submodule.mem_sup_left ⟨projChain p r b (n + 1) w, rfl⟩) (Submodule.mem_sup_right ⟨a, rfl⟩) using 1
      exact Subtype.ext hsum)

lemma push_mem_baseIntFilt {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B _⦋r⦌)
    (z : IntChain (simplexPullback p b) n) :
    intChainMap (simplexPullbackMap p b) n z ∈ baseIntFilt p r n :=
  Finsupp.induction_linear z (Submodule.zero_mem _) (fun _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy) fun σ' a => by
    rw [intChainMap_single]; intro τ hτ; rw [Finsupp.single_apply, if_neg]; intro heq
    exact hτ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} σ'.1.2, b, heq ▸ σ'.2⟩

lemma push_boundary_mem_lt {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B _⦋r⦌)
    (a : IntChain (pullbackBoundary p b : SSet.{0}) n) :
    intChainMap (simplexPullbackMap p b) n (intChainMap (pullbackBoundary p b).ι n a) ∈
      (serreIntChainComplex p).F ((r : ℤ) - 1) n := by
  cases r with
  | zero =>
    rw [show a = 0 from Finsupp.ext fun σ => by
      rcases (SSet.mem_boundary_iff_notMem_range _).mp σ.2 with ⟨j, hj⟩
      exact (hj ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩).elim, map_zero, map_zero]
    exact Submodule.zero_mem _
  | succ r' =>
    rw [serreF_succ_sub_one p r' n]
    refine Finsupp.induction_linear a (Submodule.zero_mem _) (fun _ _ hx hy => by rw [map_add, map_add]; exact Submodule.add_mem _ hx hy) fun σ' c => ?_
    rw [intChainMap_single, intChainMap_single]; intro τ hτ; rw [Finsupp.single_apply, if_neg]; intro heq
    rcases boundary_factors_lt σ'.2 with ⟨m, hm, φ, ι, hfac⟩
    exact hτ ⟨m, hm, φ, B.map ι.op b, by
      rw [← heq]; exact σ'.1.2.trans (by rw [← hfac, op_comp, B.map_comp]; rfl)⟩

/-- Inclusion of the `b`-summand relative homology into `Page 1 r n`. -/
def pushHomology {E B : SSet.{0}} (p : E ⟶ B) (r : ℕ) (b : B.nonDegenerate r) (n : ℕ) :
    IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n →ₗ[ℤ]
      (serreIntChainComplex p).Page 1 r n :=
  Submodule.liftQ (intRelBoundaries (simplexPullback p b.1) (pullbackBoundary p b.1) n)
    { toFun := fun z => (serreIntChainComplex p).pageMk 1 r n ⟨intChainMap (simplexPullbackMap p b.1) n z.1, by
        cases n with
        | zero => exact push_mem_baseIntFilt p b.1 z.1
        | succ m =>
          refine ⟨push_mem_baseIntFilt p b.1 z.1, ?_⟩; rcases z.2 with ⟨a, ha⟩
          have hbd : intBoundary E m (intChainMap (simplexPullbackMap p b.1) (m + 1) z.1) =
              intChainMap (simplexPullbackMap p b.1) m (intChainMap (pullbackBoundary p b.1).ι m a) := by
            rw [← intChainMap_boundary, ← ha]
          change intBoundary E m (intChainMap (simplexPullbackMap p b.1) (m + 1) z.1) ∈ (serreIntChainComplex p).F ((r : ℤ) - 1) m
          rw [hbd]; exact push_boundary_mem_lt p b.1 a⟩
      map_add' := fun _ _ => congrArg ((serreIntChainComplex p).pageMk 1 r n) (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ => congrArg ((serreIntChainComplex p).pageMk 1 r n) (Subtype.ext (map_smul _ _ _)) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩; change (serreIntChainComplex p).pageMk 1 r n _ = 0
          rw [(serreIntChainComplex p).pageMk_eq_zero_iff]
          exact Submodule.mem_sup_right ⟨push_mem_baseIntFilt p b.1 _, intChainMap (simplexPullbackMap p b.1) (n + 1) w,
            by rw [show (r : ℤ) + (0 : ℕ) = (r : ℤ) by omega]; exact push_mem_baseIntFilt p b.1 w,
            (intChainMap_boundary _ n w).symm⟩)
      (by rintro _ ⟨a, rfl⟩; change (serreIntChainComplex p).pageMk 1 r n _ = 0
          rw [(serreIntChainComplex p).pageMk_eq_zero_iff]
          refine Submodule.mem_sup_left ?_
          cases n with
          | zero => exact push_boundary_mem_lt p b.1 a
          | succ m =>
            refine ⟨push_boundary_mem_lt p b.1 a, ?_⟩
            change intBoundary E m _ ∈ (serreIntChainComplex p).F ((r : ℤ) - 1 - (0 : ℕ)) m
            rw [Nat.cast_zero, sub_zero]; exact (serreIntChainComplex p).F_d _ m _ (push_boundary_mem_lt p b.1 a)))

private lemma push_apply_of_ez {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b' b : B.nonDegenerate r)
    (z : IntChain (simplexPullback p b'.1) n) (σ : E _⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ]
    (hb : p.app (op ⦋n⦌) σ = B.map ψ.op b.1) :
    intChainMap (simplexPullbackMap p b'.1) n z σ =
      if h : b' = b then z ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply, h]; exact hb⟩ else 0 := by
  refine Finsupp.induction_linear z (by simp only [map_zero, Finsupp.zero_apply]; split_ifs <;> rfl)
    (fun u v hu hv => by simp only [map_add, Finsupp.add_apply, hu, hv]; split_ifs <;> rfl) fun τ' a => ?_
  rw [intChainMap_single]
  by_cases h1 : (simplexPullbackMap p b'.1).app (op ⦋n⦌) τ' = σ
  · rw [h1, Finsupp.single_eq_same]
    by_cases h2 : b' = b
    · subst h2; rw [dif_pos rfl]
      have hpt : τ' = ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩ := by
        apply Subtype.ext; refine Prod.ext h1 ?_
        exact SSet.stdSimplex.objEquiv.{0}.injective (by rw [Equiv.apply_symm_apply]; exact (ez_eq_of_map_eq_epi (τ'.2.symm.trans (h1 ▸ hb))).2)
      rw [hpt]; exact (Finsupp.single_eq_same).symm
    · exact absurd (ez_eq_of_map_eq_epi (τ'.2.symm.trans (h1 ▸ hb))).1 h2
  · rw [Finsupp.single_eq_of_ne' h1]
    split_ifs with h2
    · subst h2
      have hne : τ' ≠ ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩ :=
        fun heq => h1 (congrArg (fun x => x.1.1) heq)
      exact (Finsupp.single_eq_of_ne' hne).symm
    · rfl

private def projChainSupport {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (c : IntChain E n) :
    Finset (B.nonDegenerate r) :=
  c.support.biUnion fun σ =>
    if h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ) (b : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ.op b.1 then
      {h.choose_spec.choose_spec.choose}
    else ∅

private lemma projChain_eq_zero_of_notMem_support {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ}
    (c : IntChain E n) {b : B.nonDegenerate r} (hb : b ∉ projChainSupport p r n c) :
    projChain p r b n c = 0 := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]; refine Finset.sum_eq_zero fun σ hσ => ?_
  refine projChain_single_miss p b σ (fun ⟨ψ, hψ, hσb⟩ => hb (Finset.mem_biUnion.mpr ⟨σ, hσ, ?_⟩)) (c σ)
  have hex : ∃ (ψ' : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ') (b' : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ'.op b'.1 := ⟨ψ, hψ, b, hσb⟩
  rw [dif_pos hex, Finset.mem_singleton]
  have : Epi hex.choose := hex.choose_spec.choose; have : Epi ψ := hψ
  exact (B.unique_nonDegenerate_simplex _ hex.choose _ hex.choose_spec.choose_spec.choose_spec ψ b hσb).symm

private lemma projHomology_pushHomology_self {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (b : B.nonDegenerate r) (x : IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n) :
    projHomology p r b n (pushHomology p r b n x) = x := by
  refine Quotient.inductionOn' x fun z => ?_
  change intRelHomologyMk _ _ n ⟨projChain p r b n (intChainMap (simplexPullbackMap p b.1) n z.1), _⟩ =
    intRelHomologyMk _ _ n z
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ?_)
  rcases mem_intSubcomplexChains_of_vanish' (pullbackBoundary p b.1) n
      (projChain p r b n (intChainMap (simplexPullbackMap p b.1) n z.1) - z.1) (fun σ' hσ' => by
        have : Epi (SSet.stdSimplex.objEquiv.{0} σ'.1.2) := epi_of_not_boundary σ'.1.2 hσ'
        rw [Finsupp.sub_apply, projChain_apply_not_bd p b _ σ' hσ', push_apply_of_ez p b b z.1 σ'.1.1 _ σ'.2, dif_pos rfl]
        have : (⟨(σ'.1.1, SSet.stdSimplex.objEquiv.{0}.symm (SSet.stdSimplex.objEquiv.{0} σ'.1.2)), _⟩ :
            (simplexPullback p b.1) _⦋n⦌) = σ' := Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _))
        rw [this, sub_self]) with ⟨a, ha⟩
  exact ⟨a, Subtype.ext ha⟩

private lemma projHomology_pushHomology_ne {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    {b c : B.nonDegenerate r} (h : b ≠ c)
    (x : IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n) :
    projHomology p r c n (pushHomology p r b n x) = 0 := by
  refine Quotient.inductionOn' x fun z => ?_
  have h0 : projChain p r c n (intChainMap (simplexPullbackMap p b.1) n z.1) = 0 :=
    Finsupp.induction_linear z.1 (by simp only [map_zero]) (fun _ _ hu hv => by simp only [map_add, hu, hv, add_zero]) fun τ' a => by
      rw [intChainMap_single]
      exact projChain_single_miss p c τ'.1.1 (fun ⟨ψ, hψ, hτ⟩ => h (ez_eq_of_map_eq_epi (τ'.2.symm.trans hτ)).1) a
  exact (Submodule.Quotient.mk_eq_zero _).mpr (by rw [show (⟨_, _⟩ : intRelCycles _ _ n) = 0 from Subtype.ext h0]; exact Submodule.zero_mem _)

private lemma sum_pushHomology_projHomology {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (c : (serreIntChainComplex p).Z 1 r n) :
    ∑ b ∈ projChainSupport p r n c.1,
        pushHomology p r b n (projHomology p r b n ((serreIntChainComplex p).pageMk 1 r n c)) =
      (serreIntChainComplex p).pageMk 1 r n c := by
  let s' := projChainSupport p r n c.1
  let term (b : B.nonDegenerate r) : (serreIntChainComplex p).Z 1 r n :=
    ⟨intChainMap (simplexPullbackMap p b.1) n (projChain p r b n c.1), by
      cases n with
      | zero => exact push_mem_baseIntFilt p b.1 _
      | succ m =>
        refine ⟨push_mem_baseIntFilt p b.1 _, ?_⟩; rcases projChain_mem_relCycles p b c with ⟨a, ha⟩
        have hbd : intBoundary E m (intChainMap (simplexPullbackMap p b.1) (m + 1) (projChain p r b (m + 1) c.1)) =
            intChainMap (simplexPullbackMap p b.1) m (intChainMap (pullbackBoundary p b.1).ι m a) := by
          rw [← intChainMap_boundary, ← ha]
        change intBoundary E m _ ∈ (serreIntChainComplex p).F ((r : ℤ) - 1) m
        rw [hbd]; exact push_boundary_mem_lt p b.1 a⟩
  have hsum_mk : (∑ b ∈ s', pushHomology p r b n (projHomology p r b n ((serreIntChainComplex p).pageMk 1 r n c))) =
      (serreIntChainComplex p).pageMk 1 r n (∑ b ∈ s', term b) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => rfl
  rw [hsum_mk, ← sub_eq_zero, ← map_sub, (serreIntChainComplex p).pageMk_eq_zero_iff]
  have hcF : c.1 ∈ baseIntFilt p r n := by cases n <;> [exact c.2; exact c.2.1]
  have hsum_val : ((∑ b ∈ s', term b) - c).1 =
      (∑ b ∈ s', intChainMap (simplexPullbackMap p b.1) n (projChain p r b n c.1)) - c.1 := by
    change (∑ b ∈ s', term b).1 - c.1 = _; congr 1; exact AddSubmonoidClass.coe_finsetSum term s'
  have hdiff_lt : ((∑ b ∈ s', term b) - c).1 ∈ (serreIntChainComplex p).F ((r : ℤ) - 1) n := by
    rw [hsum_val]
    have hvanish : ∀ σ : E _⦋n⦌, ¬ BaseDegLT B r n (p.app (op ⦋n⦌) σ) →
        ((∑ b ∈ s', intChainMap (simplexPullbackMap p b.1) n (projChain p r b n c.1)) - c.1) σ = 0 := fun σ hσ => by
      by_cases hlt : BaseDegLT B (r + 1) n (p.app (op ⦋n⦌) σ)
      · obtain ⟨k, ψ, hψ, b, hb⟩ := B.exists_nonDegenerate (p.app (op ⦋n⦌) σ); have : Epi ψ := hψ
        have hk : k = r := by
          have h1 : k ≤ r := by
            by_contra hgt; push Not at hgt
            exact epi_not_baseDegLT b ψ (hb ▸ hlt.mono (show r + 1 ≤ k by omega))
          have h2 : ¬ k < r := fun hklt => hσ ⟨k, hklt, ψ, b.1, hb⟩
          omega
        subst k
        rw [Finsupp.sub_apply, Finsupp.finsetSum_apply]
        have hterm : ∀ b' : B.nonDegenerate r,
            intChainMap (simplexPullbackMap p b'.1) n (projChain p r b' n c.1) σ =
              if b' = b then c.1 σ else 0 := fun b' => by
          rw [push_apply_of_ez p b' b (projChain p r b' n c.1) σ ψ hb]
          split_ifs with hbb
          · subst b'
            exact projChain_apply_not_bd p b c.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩
              (not_boundary_of_epi ψ)
          · rfl
        simp_rw [hterm]
        by_cases hbs : b ∈ s'
        · rw [Finset.sum_ite_eq' s' b, if_pos hbs, sub_self]
        · rw [Finset.sum_ite_eq' s' b, if_neg hbs, zero_sub, neg_eq_zero]
          have h0 := projChain_eq_zero_of_notMem_support p c.1 hbs
          have hval := projChain_apply_not_bd p b c.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩
            (not_boundary_of_epi ψ)
          have hzero : projChain p r b n c.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), by rw [Equiv.apply_symm_apply]; exact hb⟩ = 0 := by
            rw [h0]; rfl
          exact hval.symm.trans hzero
      · rw [Finsupp.sub_apply, Finsupp.finsetSum_apply, hcF σ hlt, sub_zero]
        exact Finset.sum_eq_zero fun b' _ => push_mem_baseIntFilt p b'.1 _ σ hlt
    cases r with
    | zero => exact (Submodule.mem_bot ℤ).mpr (Finsupp.ext fun σ => hvanish σ fun ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim)
    | succ r' => rw [serreF_succ_sub_one p r' n]; exact hvanish
  refine Submodule.mem_sup_left ?_
  cases n with
  | zero => exact hdiff_lt
  | succ m =>
    refine ⟨hdiff_lt, ?_⟩
    change intBoundary E m _ ∈ (serreIntChainComplex p).F ((r : ℤ) - 1 - (0 : ℕ)) m
    rw [Nat.cast_zero, sub_zero]; exact (serreIntChainComplex p).F_d _ m _ hdiff_lt

/-- **`E^1` direct-sum decomposition:**
`Page 1 r n ≃ₗ[ℤ] ⨁_{b : B.nonDegenerate r} H_n(simplexPullback p b, pullbackBoundary p b; ℤ)`. -/
def serreIntE1Equiv {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreIntChainComplex p).Page 1 r n ≃ₗ[ℤ]
      DFinsupp fun b : B.nonDegenerate r => IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n := by
  let rawToFun (c : (serreIntChainComplex p).Z 1 r n) :
      DFinsupp fun b : B.nonDegenerate r => IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
    ∑ b ∈ projChainSupport p r n c.1,
      DFinsupp.single b (projHomology p r b n ((serreIntChainComplex p).pageMk 1 r n c))
  have hraw : ∀ c b, rawToFun c b = projHomology p r b n ((serreIntChainComplex p).pageMk 1 r n c) := fun c b => by
    dsimp only [rawToFun]; rw [DFinsupp.finsetSum_apply]
    simp_rw [DFinsupp.single_apply]
    by_cases hbs : b ∈ projChainSupport p r n c.1
    · rw [Finset.sum_eq_single b (fun b' _ hne => dif_neg hne) (fun h => (h hbs).elim), dif_pos rfl]
    · rw [Finset.sum_eq_zero (fun b' hb' => dif_neg (fun h : b' = b => hbs (h ▸ hb')))]
      have h0 : projChain p r b n c.1 = 0 := projChain_eq_zero_of_notMem_support p c.1 hbs
      exact ((Submodule.Quotient.mk_eq_zero _).mpr
        (by rw [show (⟨_, _⟩ : intRelCycles _ _ n) = 0 from Subtype.ext h0]; exact Submodule.zero_mem _)).symm
  let toFun : (serreIntChainComplex p).Page 1 r n →ₗ[ℤ]
      DFinsupp fun b : B.nonDegenerate r => IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
    Submodule.liftQ ((serreIntChainComplex p).denomInZ 1 r n)
      { toFun := rawToFun
        map_add' := fun c₁ c₂ => by ext b; rw [DFinsupp.add_apply, hraw, hraw, hraw, map_add, map_add]
        map_smul' := fun a c => by ext b; rw [RingHom.id_apply, DFinsupp.smul_apply, hraw, hraw, map_smul, map_smul]; rfl }
      (fun c hc => by
        ext b; change rawToFun c b = 0; rw [hraw, ((serreIntChainComplex p).pageMk_eq_zero_iff c).mpr hc, map_zero])
  have htoFun : ∀ x b, toFun x b = projHomology p r b n x := fun x b =>
    Quotient.inductionOn' x fun c => hraw c b
  let invFun : (DFinsupp fun b : B.nonDegenerate r => IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n) →ₗ[ℤ]
      (serreIntChainComplex p).Page 1 r n :=
    DFinsupp.lsum ℤ fun b => pushHomology p r b n
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · ext b x c; simp only [LinearMap.comp_apply, LinearMap.id_apply, DFinsupp.lsingle_apply]
    have hinv_s : invFun (DFinsupp.single b x) = pushHomology p r b n x := by
      change (DFinsupp.lsum ℤ fun b' => pushHomology p r b' n) (DFinsupp.single b x) = _; rw [DFinsupp.lsum_single]
    rw [hinv_s, htoFun, DFinsupp.single_apply]
    split_ifs with h
    · subst h; exact projHomology_pushHomology_self p r n b x
    · exact projHomology_pushHomology_ne p r n h x
  · refine LinearMap.ext fun x => Quotient.inductionOn' x fun c => ?_
    change invFun (rawToFun c) = (serreIntChainComplex p).pageMk 1 r n c
    have hinv : invFun (rawToFun c) =
        ∑ b ∈ projChainSupport p r n c.1, pushHomology p r b n (projHomology p r b n ((serreIntChainComplex p).pageMk 1 r n c)) := by
      dsimp only [rawToFun, invFun]; rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => DFinsupp.lsum_single _ _ _ _
    exact hinv.trans (sum_pushHomology_projHomology p r n c)

lemma serreIntE1Equiv_apply {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (x : (serreIntChainComplex p).Page 1 r n) (b : B.nonDegenerate r) :
    serreIntE1Equiv p r n x b = projHomology p r b n x :=
  Quotient.inductionOn' x fun c => by
    change (∑ b' ∈ projChainSupport p r n c.1,
      DFinsupp.single b' (projHomology p r b' n ((serreIntChainComplex p).pageMk 1 r n c))) b = _
    rw [DFinsupp.finsetSum_apply]; simp_rw [DFinsupp.single_apply]
    by_cases hbs : b ∈ projChainSupport p r n c.1
    · rw [Finset.sum_eq_single b (fun b' _ hne => dif_neg hne) (fun h => (h hbs).elim), dif_pos rfl]; rfl
    · rw [Finset.sum_eq_zero (fun b' hb' => dif_neg (fun h : b' = b => hbs (h ▸ hb')))]
      have h0 := projChain_eq_zero_of_notMem_support p c.1 hbs
      exact ((Submodule.Quotient.mk_eq_zero _).mpr
        (by rw [show (⟨_, _⟩ : intRelCycles _ _ n) = 0 from Subtype.ext h0]; exact Submodule.zero_mem _)).symm

lemma serreIntE1Equiv_symm_single {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (b : B.nonDegenerate r) (x : IntRelHomology (simplexPullback p b.1) (pullbackBoundary p b.1) n) :
    (serreIntE1Equiv p r n).symm (DFinsupp.single b x) = pushHomology p r b n x := by
  change (DFinsupp.lsum ℤ fun b' : B.nonDegenerate r => pushHomology p r b' n)
    (DFinsupp.single (β := fun b' : B.nonDegenerate r => IntRelHomology (simplexPullback p b'.1) (pullbackBoundary p b'.1) n) b x) = _
  rw [DFinsupp.lsum_single]

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
