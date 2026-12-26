/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.Pi
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.SimplicialRelKunneth

/-!
# `E_0` and `E_1` Pages of the Mod-2 Simplicial Serre Spectral Sequence

Identifies the `E_0` and `E_1` pages and the `d_1` differential of `serreDGA p` for any
morphism `p : E ⟶ B` in `SSet.{0}`:

1. **General `E_0` and `E_1` simplex decompositions (`e0Equiv`, `e1PullbackEquiv`):** for any
   `p : E ⟶ B`, `E_0^{r, q}` is naturally isomorphic to the product over non-degenerate base
   `r`-simplices `b` of relative normalized cochains on `(simplexPullback p b, pullbackBoundary p b)`,
   and `E_1^{r, q}` to the product of their relative normalized cohomology groups.
2. **`SimplexTrivialFibration` identification (`e1FunEquiv`, `e1FunEquiv_d1`):** when `p` is
   simplex-trivial with fiber `F` and `finrank (ZMod 2) (NormCohomology F q) ≤ 1`, `E_1^{r, q}`
   identifies with `B.nonDegenerate r → NormCohomology F q` and `d_1` is the simplicial coboundary
   on the base `B`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.FilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    AddCommGroup (NormRelCohomology S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Module (ZMod 2) (NormRelCohomology S A n) := Submodule.Quotient.module _

/-! ### 1. General `E_0` and `E_1` Simplex Decompositions -/

lemma pullback_mem_rel {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B _⦋r⦌)
    {α : NormCochain E n} (hα : α ∈ baseFilt p r n) :
    normCochainMap (simplexPullbackMap p b) n α ∈ NormRelCochain (simplexPullback p b) (pullbackBoundary p b) n := by
  intro x hx; rcases boundary_factors_lt hx with ⟨m, hm, φ, ι, hfac⟩
  exact hα x.1.1 ⟨m, hm, φ, B.map ι.op b, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩

/-- Restriction from `Page 0 r n` to relative normalized cochains on each non-degenerate base `r`-simplex. -/
def e0Map {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreDGA p).Page 0 r n →ₗ[ZMod 2]
      ∀ b : B.nonDegenerate r, NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
  Submodule.liftQ ((serreDGA p).denomInZ 0 r n)
    { toFun := fun α (b : B.nonDegenerate r) => ⟨normCochainMap (simplexPullbackMap p b.1) n α.1, pullback_mem_rel p b.1 α.2.1⟩
      map_add' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => funext fun (_ : B.nonDegenerate r) => Subtype.ext (map_smul _ _ _) }
    (fun _ hα => funext fun (b : B.nonDegenerate r) => Subtype.ext <| Subtype.ext <| funext fun x =>
      hα x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩)

private lemma mem_baseFilt_succ_of_pullbacks {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ}
    {α : NormCochain E n} (hα : α ∈ baseFilt p r n)
    (hpb : ∀ b : B.nonDegenerate r, normCochainMap (simplexPullbackMap p b.1) n α = 0) :
    α ∈ baseFilt p (r + 1) n := by
  intro σ ⟨m, hm, φ, τ, hτ⟩
  by_cases hmr : m < r
  · exact hα σ ⟨m, hmr, φ, τ, hτ⟩
  · obtain rfl : m = r := by omega
    obtain ⟨k, ψ, _, b, rfl⟩ := B.exists_nonDegenerate τ
    have hkle : k ≤ m := SimplexCategory.len_le_of_epi ψ
    by_cases hkr : k < m
    · exact hα σ ⟨k, hkr, φ ≫ ψ, b.1, by rw [hτ, op_comp, B.map_comp]; rfl⟩
    · obtain rfl : k = m := by omega
      exact congrFun (congrArg Subtype.val (hpb b))
        ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm (φ ≫ ψ)), by rw [Equiv.apply_symm_apply, hτ, op_comp, B.map_comp]; rfl⟩

private lemma e0Map_injective {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : Function.Injective (e0Map p r n) := by
  intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub (e0Map p r n)] at hx
  refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
  exact ((serreDGA p).pageMk_eq_zero_iff α).mpr (mem_baseFilt_succ_of_pullbacks p α.2.1 fun b =>
    congrArg Subtype.val (congrFun hα b))

private def e0LiftVal {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n) :
    Mod2Cochain E n := fun σ =>
  if h : ∃ (ψ : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ) (b : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ.op b.1 then
    (f h.choose_spec.choose_spec.choose).1.1
      ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm h.choose), h.choose_spec.choose_spec.choose_spec⟩
  else 0

private lemma e0LiftVal_eq {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n)
    (σ : E _⦋n⦌) (ψ : ⦋n⦌ ⟶ ⦋r⦌) [Epi ψ] (b : B.nonDegenerate r) (hb : p.app (op ⦋n⦌) σ = B.map ψ.op b.1) :
    e0LiftVal p r n f σ = (f b).1.1 ⟨(σ, SSet.stdSimplex.objEquiv.{0}.symm ψ), hb⟩ := by
  have hex : ∃ (ψ' : ⦋n⦌ ⟶ ⦋r⦌) (_ : Epi ψ') (b' : B.nonDegenerate r), p.app (op ⦋n⦌) σ = B.map ψ'.op b'.1 := ⟨ψ, ‹_›, b, hb⟩
  dsimp only [e0LiftVal]; rw [dif_pos hex]
  set ψ0 := hex.choose; have : Epi ψ0 := hex.choose_spec.choose
  set b0 := hex.choose_spec.choose_spec.choose; have hb0 := hex.choose_spec.choose_spec.choose_spec
  have hbeq : b0 = b := B.unique_nonDegenerate_simplex _ ψ0 b0 hb0 ψ b hb
  have hψeq : ψ0 = ψ := B.unique_nonDegenerate_map _ ψ0 b0 hb0 ψ b hb
  subst hbeq; subst hψeq; rfl

private lemma e0LiftVal_lt {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (f : ∀ b : B.nonDegenerate r, NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n)
    (σ : E _⦋n⦌) (hσ : BaseDegLT B r n (p.app (op ⦋n⦌) σ)) : e0LiftVal p r n f σ = 0 := by
  dsimp only [e0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
  rcases hσ with ⟨m, hm, φ, τ, hτ⟩; obtain ⟨⟨s⟩⟩ := isSplitEpi_of_epi ψ
  exact b.2 ⟨m, hm, s.section_ ≫ φ, τ, by
    have h1 := congrArg (B.map s.section_.op) (hb.symm.trans hτ)
    have hL : B.map s.section_.op (B.map ψ.op b.1) = b.1 := by
      rw [← types_comp_apply (B.map ψ.op), ← B.map_comp, ← op_comp, s.id, op_id, B.map_id]; rfl
    rw [hL] at h1; rw [op_comp, B.map_comp]; exact h1.symm⟩

private lemma e0Map_surjective {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) : Function.Surjective (e0Map p r n) := fun f => by
  have hnorm : e0LiftVal p r n f ∈ NormCochain E n := fun σ hσ => by
    rw [SSet.mem_degenerate_iff] at hσ; rcases hσ with ⟨m, hm, θ, hθ, σ', rfl⟩; have : Epi θ := hθ
    obtain ⟨k', ψ', hψ', b', hb'⟩ := B.exists_nonDegenerate (p.app (op ⦋m⦌) σ'); have : Epi ψ' := hψ'; have : Epi (θ ≫ ψ') := epi_comp θ ψ'
    have hcomp : p.app (op ⦋n⦌) (E.map θ.op σ') = B.map (θ ≫ ψ').op b'.1 := by
      have hnat := ConcreteCategory.congr_hom (p.naturality θ.op) σ'
      change p.app (op ⦋n⦌) (E.map θ.op σ') = B.map θ.op (p.app (op ⦋m⦌) σ') at hnat; rw [hnat, hb', op_comp, B.map_comp]; rfl
    by_cases hk : k' = r
    · subst k'; rw [e0LiftVal_eq p r n f (E.map θ.op σ') (θ ≫ ψ') b' hcomp]
      exact (f b').1.2 _ ⟨m, hm, θ, ⟨(σ', SSet.stdSimplex.objEquiv.{0}.symm ψ'), hb'⟩, Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl))⟩
    · dsimp only [e0LiftVal]; refine dif_neg fun ⟨ψ, hψ, b, hb⟩ => ?_; have : Epi ψ := hψ
      exact hk (B.unique_nonDegenerate_dim _ (θ ≫ ψ') b' hcomp ψ b hb)
  refine ⟨(serreDGA p).pageMk 0 r n ⟨⟨e0LiftVal p r n f, hnorm⟩, ((serreDGA p).Z_zero r n).symm ▸ e0LiftVal_lt p r n f⟩, funext fun b => ?_⟩
  refine Subtype.ext <| Subtype.ext <| funext fun x => ?_
  by_cases hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋n⦌)
  · rw [(f b).2 x hbd]; rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
    exact e0LiftVal_lt p r n f x.1.1 ⟨m, hm, φ, B.map ι.op b.1, by rw [x.2, ← hfac, op_comp, B.map_comp]; rfl⟩
  · have : Epi (SSet.stdSimplex.objEquiv.{0} x.1.2) := SimplexCategory.epi_iff_surjective.mpr fun j => by
      by_contra hnj; exact hbd ((SSet.mem_boundary_iff_notMem_range x.1.2).mpr ⟨j, fun ⟨i, hi⟩ => hnj ⟨i, hi⟩⟩)
    change e0LiftVal p r n f x.1.1 = (f b).1.1 x; rw [e0LiftVal_eq p r n f x.1.1 (SSet.stdSimplex.objEquiv.{0} x.1.2) b x.2]
    exact congrArg (f b).1.1 (Subtype.ext (Prod.ext rfl (Equiv.symm_apply_apply _ _)))

/-- Exact `E_0` simplex decomposition isomorphism. -/
def e0Equiv {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreDGA p).Page 0 r n ≃ₗ[ZMod 2]
      ∀ b : B.nonDegenerate r, NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
  LinearEquiv.ofBijective (e0Map p r n) ⟨e0Map_injective p r n, e0Map_surjective p r n⟩

lemma e0Equiv_diff {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) (x : (serreDGA p).Page 0 r n) (b : B.nonDegenerate r) :
    e0Equiv p r (n + 1) ((serreDGA p).diff 0 r n x) b = normRelCoboundary _ _ n (e0Equiv p r n x b) :=
  Quotient.inductionOn' x fun α => Subtype.ext <| (normCochainMap_coboundary (simplexPullbackMap p b.1) n α.1).symm

lemma e1Pullback_cocycle {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (α : (serreDGA p).Z 1 r n) :
    normRelCoboundary (simplexPullback p b.1) (pullbackBoundary p b.1) n
      ⟨normCochainMap (simplexPullbackMap p b.1) n α.1, pullback_mem_rel p b.1 α.2.1⟩ = 0 := Subtype.ext <| by
  let α' : NormCochain E n := α.1
  change normCoboundary _ n (normCochainMap (simplexPullbackMap p b.1) n α') = 0
  rw [← normCochainMap_coboundary]
  exact Subtype.ext <| funext fun x => α.2.2 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩

private lemma e1Pullback_ker {E B : SSet.{0}} (p : E ⟶ B) {r n : ℕ} (b : B.nonDegenerate r)
    (α : (serreDGA p).Z 1 r n) (hα : α.1 ∈ (serreDGA p).denom 1 r n) :
    normRelCohomologyMk (simplexPullback p b.1) (pullbackBoundary p b.1) n
      ⟨⟨normCochainMap (simplexPullbackMap p b.1) n α.1, pullback_mem_rel p b.1 α.2.1⟩, e1Pullback_cocycle p b α⟩ = 0 := by
  rcases Submodule.mem_sup.mp hα with ⟨z, hz, u, hu, hzu⟩
  have hpart : α.1 = z + u := hzu.symm; apply (Submodule.Quotient.mk_eq_zero _).mpr
  cases n with
  | zero =>
    rw [FilteredMod2DGA.B, Submodule.mem_bot] at hu; rw [hu, add_zero] at hpart
    refine Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_
    change α.1.1 x.1.1 = 0; rw [hpart]
    exact hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
  | succ m =>
    rcases hu with ⟨_, β, hβ, rfl⟩; let β' : NormCochain E m := β
    have hβ' : β' ∈ baseFilt p r m := hβ
    refine ⟨⟨normCochainMap (simplexPullbackMap p b.1) m β', pullback_mem_rel p b.1 hβ'⟩,
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_⟩
    change (normCoboundary _ m (normCochainMap (simplexPullbackMap p b.1) m β')).1 x = α.1.1 x.1.1
    rw [← normCochainMap_coboundary, hpart]
    have hz0 : z.1 x.1.1 = 0 := hz.1 x.1.1 ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} x.1.2, b.1, x.2⟩
    change (normCoboundary E m β').1 x.1.1 = z.1 x.1.1 + (normCoboundary E m β').1 x.1.1; rw [hz0, zero_add]

/-- Restriction from `Page 1 r n` to relative normalized cohomology on each non-degenerate base `r`-simplex. -/
def e1PullbackMap {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreDGA p).Page 1 r n →ₗ[ZMod 2]
      ∀ b : B.nonDegenerate r, NormRelCohomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
  Submodule.liftQ ((serreDGA p).denomInZ 1 r n)
    { toFun := fun α (b : B.nonDegenerate r) => normRelCohomologyMk _ _ n
        ⟨⟨normCochainMap (simplexPullbackMap p b.1) n α.1, pullback_mem_rel p b.1 α.2.1⟩, e1Pullback_cocycle p b α⟩
      map_add' := fun α₁ α₂ => funext fun (b : B.nonDegenerate r) => by
        change normRelCohomologyMk _ _ n _ = normRelCohomologyMk _ _ n _ + normRelCohomologyMk _ _ n _
        rw [← map_add (normRelCohomologyMk _ _ n)]; exact congrArg (normRelCohomologyMk _ _ n) <|
          Subtype.ext <| Subtype.ext <| map_add (normCochainMap (simplexPullbackMap p b.1) n) (α₁.1 : NormCochain E n) α₂.1
      map_smul' := fun c α => funext fun (b : B.nonDegenerate r) => by
        change normRelCohomologyMk _ _ n _ = c • normRelCohomologyMk _ _ n _
        rw [← map_smul (normRelCohomologyMk _ _ n)]; exact congrArg (normRelCohomologyMk _ _ n) <|
          Subtype.ext <| Subtype.ext <| map_smul (normCochainMap (simplexPullbackMap p b.1) n) c (α.1 : NormCochain E n) }
    (fun α hα => funext fun (b : B.nonDegenerate r) => e1Pullback_ker p b α hα)

/-- Exact `E_1` simplex decomposition isomorphism for any `p : E ⟶ B`. -/
def e1PullbackEquiv {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ) :
    (serreDGA p).Page 1 r n ≃ₗ[ZMod 2]
      ∀ b : B.nonDegenerate r, NormRelCohomology (simplexPullback p b.1) (pullbackBoundary p b.1) n :=
  LinearEquiv.ofBijective (e1PullbackMap p r n) ⟨by
    intro x₁ x₂ hx; rw [← sub_eq_zero] at hx ⊢; rw [← map_sub (e1PullbackMap p r n)] at hx
    refine Quotient.inductionOn' (x₁ - x₂) (fun α hα => ?_) hx
    apply ((serreDGA p).pageMk_eq_zero_iff α).mpr
    cases n with
    | zero =>
      have hsucc : (α.1 : NormCochain E 0) ∈ baseFilt p (r + 1) 0 := mem_baseFilt_succ_of_pullbacks p α.2.1 fun b => by
        have h0 := (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b)
        rw [normRelCoboundaries, Submodule.mem_bot] at h0; exact congrArg (fun z => z.1.1) h0
      exact Submodule.mem_sup_left ⟨hsucc, baseFilt_d p (r + 1) 0 α.1 hsucc⟩
    | succ m =>
      have hbd : ∀ b : B.nonDegenerate r, ∃ β : NormRelCochain (simplexPullback p b.1) (pullbackBoundary p b.1) m,
          normRelCoboundary _ _ m β = ⟨normCochainMap (simplexPullbackMap p b.1) (m + 1) α.1, pullback_mem_rel p b.1 α.2.1⟩ := fun b => by
        rcases (Submodule.Quotient.mk_eq_zero _).mp (congrFun hα b) with ⟨β, hβ⟩; exact ⟨β, congrArg Subtype.val hβ⟩
      choose βf hβf using hbd; obtain ⟨y, hy⟩ := (e0Equiv p r m).surjective βf
      refine Quotient.inductionOn' y (fun β hβ => ?_) hy
      let α' : NormCochain E (m + 1) := α.1; let β' : NormCochain E m := β.1
      have hdiff : α' - normCoboundary E m β' ∈ baseFilt p (r + 1) (m + 1) :=
        mem_baseFilt_succ_of_pullbacks p (Submodule.sub_mem _ α.2.1 (baseFilt_d p r m β' β.2.1)) fun b => by
          have h1 : normCochainMap (simplexPullbackMap p b.1) (m + 1) (normCoboundary E m β') =
              normCochainMap (simplexPullbackMap p b.1) (m + 1) α' := by
            rw [normCochainMap_coboundary]; have h2 := congrArg Subtype.val (hβf b); rw [← congrFun hβ b] at h2; exact h2
          rw [map_sub, h1, sub_self]
      rw [show α.1 = (α' - normCoboundary E m β') + normCoboundary E m β' from (sub_add_cancel α' _).symm]
      exact Submodule.add_mem_sup ⟨hdiff, baseFilt_d p (r + 1) (m + 1) _ hdiff⟩
        ⟨baseFilt_d p r m β' β.2.1, β', by simpa [serreDGA] using β.2.1, rfl⟩, by
    intro f; choose cf hcf using fun b => Quotient.exists_rep (f b)
    obtain ⟨y, hy⟩ := (e0Equiv p r n).surjective (fun b => (cf b).1)
    refine Quotient.inductionOn' y (fun α hα => ?_) hy; let α' : NormCochain E n := α.1
    have hdα : normCoboundary E n α' ∈ baseFilt p (r + 1) (n + 1) :=
      mem_baseFilt_succ_of_pullbacks p (baseFilt_d p r n α' α.2.1) fun b => by
        rw [normCochainMap_coboundary]
        have h1 : (⟨normCochainMap (simplexPullbackMap p b.1) n α', pullback_mem_rel p b.1 α.2.1⟩ :
            NormRelCochain _ _ n) = (cf b).1 := congrFun hα b
        exact congrArg Subtype.val (h1.symm ▸ (cf b).2 : normRelCoboundary _ _ n _ = 0)
    refine ⟨(serreDGA p).pageMk 1 r n ⟨α', α.2.1, hdα⟩, funext fun b => ?_⟩
    rw [← hcf b]; exact congrArg (normRelCohomologyMk _ _ n) (Subtype.ext (congrFun hα b))⟩

lemma e1PullbackEquiv_mk {E B : SSet.{0}} (p : E ⟶ B) (r n : ℕ)
    (α : (serreDGA p).Z 1 r n) (b : B.nonDegenerate r) :
    e1PullbackEquiv p r n ((serreDGA p).pageMk 1 r n α) b =
      normRelCohomologyMk _ _ n ⟨⟨normCochainMap (simplexPullbackMap p b.1) n α.1, pullback_mem_rel p b.1 α.2.1⟩,
        e1Pullback_cocycle p b α⟩ := rfl

/-! ### 2. Trivialized `E_1` Page and `d_1 = δ` on `SimplexTrivialFibration` -/

private def relCohomologyIso {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (e : S₁ ≅ S₂)
    (h1 : ∀ m (σ : S₁ _⦋m⦌), σ ∈ A₁.obj (op ⦋m⦌) → e.hom.app (op ⦋m⦌) σ ∈ A₂.obj (op ⦋m⦌))
    (h2 : ∀ m (σ : S₂ _⦋m⦌), σ ∈ A₂.obj (op ⦋m⦌) → e.inv.app (op ⦋m⦌) σ ∈ A₁.obj (op ⦋m⦌)) (n : ℕ) :
    NormRelCohomology S₂ A₂ n ≃ₗ[ZMod 2] NormRelCohomology S₁ A₁ n :=
  LinearEquiv.ofLinearMap (normRelCohomologyMap e.hom h1 n) (normRelCohomologyMap e.inv h2 n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (normRelCohomologyMk _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change α.1.1.1 ((e.hom ≫ e.inv).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.hom_inv_id]; rfl)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun α => congrArg (normRelCohomologyMk _ _ n) <|
      Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change α.1.1.1 ((e.inv ≫ e.hom).app (op ⦋n⦌) σ) = α.1.1.1 σ; rw [e.inv_hom_id]; rfl)

private lemma relCohomologyIso_apply_mk {S₁ S₂ : SSet.{0}} {A₁ : S₁.Subcomplex} {A₂ : S₂.Subcomplex}
    (e : S₁ ≅ S₂) (h1 : ∀ m (σ : S₁ _⦋m⦌), σ ∈ A₁.obj (op ⦋m⦌) → e.hom.app (op ⦋m⦌) σ ∈ A₂.obj (op ⦋m⦌))
    (h2 : ∀ m (σ : S₂ _⦋m⦌), σ ∈ A₂.obj (op ⦋m⦌) → e.inv.app (op ⦋m⦌) σ ∈ A₁.obj (op ⦋m⦌)) (n : ℕ) (c : normRelCocycles S₂ A₂ n) :
    relCohomologyIso e h1 h2 n (normRelCohomologyMk S₂ A₂ n c) = normRelCohomologyMk S₁ A₁ n ⟨normRelCochainMap e.hom h1 n c.1, Subtype.ext <| by
      change normCoboundary S₁ n (normCochainMap e.hom n c.1.1) = 0
      rw [← normCochainMap_coboundary, show normCoboundary S₂ n c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩ := rfl

/-- Relative cohomology equivalence induced by `T.triv b : simplexPullback p b ≅ Δ[r] ⊗ F`. -/
def trivRelCohomologyEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) {r : ℕ} (b : B _⦋r⦌) (n : ℕ) :
    NormRelCohomology (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n ≃ₗ[ZMod 2] NormRelCohomology (simplexPullback p b) (pullbackBoundary p b) n :=
  relCohomologyIso (T.triv b)
    (fun m σ hσ => by change ((T.triv b).hom.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_hom_fst]; exact hσ)
    (fun m σ hσ => by change ((T.triv b).inv.app (op ⦋m⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_inv_fst]; exact hσ) n

lemma trivRelCohomologyEquiv_symm_mk {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r : ℕ} (b : B _⦋r⦌) (n : ℕ) (c : normRelCocycles (simplexPullback p b) (pullbackBoundary p b) n) :
    (trivRelCohomologyEquiv T b n).symm (normRelCohomologyMk _ _ n c) = normRelCohomologyMk _ _ n ⟨normRelCochainMap (T.triv b).inv
      (fun m σ hσ => by change ((T.triv b).inv.app (op ⦋m⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_inv_fst]; exact hσ) n c.1,
      Subtype.ext <| by
        change normCoboundary _ n (normCochainMap (T.triv b).inv n c.1.1) = 0
        rw [← normCochainMap_coboundary, show normCoboundary _ n c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩ := rfl

/-- Transport `NormRelCohomology` along equal degrees. -/
def normRelCohomologyCast (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n) :
    NormRelCohomology S A m ≃ₗ[ZMod 2] NormRelCohomology S A n := by subst h; exact LinearEquiv.refl (ZMod 2) _

lemma trivRel_cast_pullback_mk {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    {r m n : ℕ} (h : m = n) (b : B.nonDegenerate r) (α : (serreDGA p).Z 1 r m)
    (c : normRelCocycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n)
    (hc : c.1.1.1 = cochainCast (Δ[r] ⊗ F) h (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) m α.1.1)) :
    (trivRelCohomologyEquiv T b.1 n).symm (normRelCohomologyCast _ _ h (e1PullbackEquiv p r m ((serreDGA p).pageMk 1 r m α) b)) =
      normRelCohomologyMk _ _ n c := by
  subst h; rw [cochainCast_refl] at hc; change (trivRelCohomologyEquiv T b.1 m).symm (normRelCohomologyMk _ _ m _) = _
  rw [trivRelCohomologyEquiv_symm_mk]; exact congrArg (normRelCohomologyMk _ _ m) (Subtype.ext <| Subtype.ext <| Subtype.ext hc.symm)

/-- Functional `E_1` identification `E_1^{r, q} ≃ₗ (B.nonDegenerate r → NormCohomology F q)`. -/
def e1FunEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F) (r q : ℕ) :
    (serreDGA p).E 1 r q ≃ₗ[ZMod 2] (B.nonDegenerate r → NormCohomology F q) :=
  (e1PullbackEquiv p r (r + q)).trans <| LinearEquiv.piCongrRight fun b =>
    (normRelCohomologyCast _ _ (Nat.add_comm r q)).trans <| (trivRelCohomologyEquiv T b.1 (q + r)).symm.trans (crossOmegaEquiv r q F).symm

lemma crossOmegaEquiv_e1FunEquiv {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (x : (serreDGA p).E 1 r q) (b : B.nonDegenerate r) :
    crossOmegaEquiv r q F (e1FunEquiv T r q x b) =
      (trivRelCohomologyEquiv T b.1 (q + r)).symm (normRelCohomologyCast _ _ (Nat.add_comm r q) (e1PullbackEquiv p r (r + q) x b)) :=
  (crossOmegaEquiv r q F).apply_symm_apply _

private lemma faceProd_zero_ext (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) {n : ℕ}
    (β : NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n) :
    ∃ βExt : NormCochain (Δ[r + 1] ⊗ F) n, normCochainMap (faceProd r j F) n βExt = β.1 ∧
      ∀ (i : Fin (r + 2)), i ≠ j → normCochainMap (faceProd r i F) n βExt = 0 := by
  let f : Mod2Cochain (Δ[r + 1] ⊗ F) n := fun y =>
    if hy : ∃ x : (Δ[r] ⊗ F) _⦋n⦌, (faceProd r j F).app (op ⦋n⦌) x = y then β.1.1 hy.choose else 0
  have hf_j : ∀ x : (Δ[r] ⊗ F) _⦋n⦌, f ((faceProd r j F).app (op ⦋n⦌) x) = β.1.1 x := fun x => by
    have hx : ∃ x' : (Δ[r] ⊗ F) _⦋n⦌, (faceProd r j F).app (op ⦋n⦌) x' = (faceProd r j F).app (op ⦋n⦌) x := ⟨x, rfl⟩
    simp only [f, dif_pos hx, faceProd_inj r j F n hx.choose_spec]
  have hf_norm : f ∈ NormCochain (Δ[r + 1] ⊗ F) n := fun y hydeg => by
    simp only [f]; split_ifs with hy
    · rw [SSet.mem_degenerate_iff] at hydeg; rcases hydeg with ⟨m, hm, ψ, hψ, z, hz⟩
      have hzj : ∀ k : Fin (m + 1), z.1 k ≠ j := fun k hk => by
        rcases (SimplexCategory.epi_iff_surjective (f := ψ)).mp hψ k with ⟨t, ht⟩
        have h3 : ((Δ[r + 1] ⊗ F).map ψ.op z).1 t = j := by change z.1 (ψ.toOrderHom t) = j; rw [ht, hk]
        exact Fin.succAbove_ne j (hy.choose.1 t) ((congrArg (fun w => w.1 t) hy.choose_spec).trans ((congrArg (fun w => w.1 t) hz.symm).trans h3))
      let z' : (Δ[r] ⊗ F) _⦋m⦌ := (simplexPredMap z.1 j hzj, z.2)
      have hz' : (faceProd r j F).app (op ⦋m⦌) z' = z := Prod.ext (simplexPredMap_δ z.1 j hzj) rfl
      have hchoose : (Δ[r] ⊗ F).map ψ.op z' = hy.choose := faceProd_inj r j F n <| by
        have hnat := ConcreteCategory.congr_hom ((faceProd r j F).naturality ψ.op) z'
        change (faceProd r j F).app (op ⦋n⦌) ((Δ[r] ⊗ F).map ψ.op z') = (Δ[r + 1] ⊗ F).map ψ.op ((faceProd r j F).app (op ⦋m⦌) z') at hnat
        rw [hnat, hz', hz, hy.choose_spec]
      exact β.1.2 hy.choose ⟨m, hm, ψ, z', hchoose⟩
    · rfl
  refine ⟨⟨f, hf_norm⟩, Subtype.ext (funext hf_j), fun i hij => Subtype.ext <| funext fun x => ?_⟩
  change f ((faceProd r i F).app (op ⦋n⦌) x) = 0; simp only [f]; split_ifs with hy
  · refine β.2 hy.choose ((SSet.mem_boundary_iff_notMem_range _).mpr ?_)
    rcases Fin.exists_succAbove_eq hij with ⟨k, hk⟩; refine ⟨k, fun ⟨t, ht⟩ => Fin.succAbove_ne i (x.1 t) ?_⟩
    have h1 := congrArg (fun w => w.1 t) hy.choose_spec
    change j.succAbove (hy.choose.1 t) = i.succAbove (x.1 t) at h1; rw [ht, hk] at h1; exact h1.symm
  · rfl

private lemma d1_face_diff {r n : ℕ} {F : SSet.{0}} (j : Fin (r + 2)) (η ξ : NormCochain (Δ[r + 1] ⊗ F) n)
    (c₁ c₂ : normRelCocycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n)
    (hc₁ : c₁.1.1 = normCochainMap (faceProd r j F) n η) (hc₂ : c₂.1.1 = normCochainMap (faceProd r j F) n ξ)
    (heq : normRelCohomologyMk _ _ n c₁ = normRelCohomologyMk _ _ n c₂) :
    ∃ β : NormCochain (Δ[r + 1] ⊗ F) n,
      (∀ i : Fin (r + 2), normCochainMap (faceProd r i F) n β = if i = j then normCochainMap (faceProd r j F) n (η - ξ) else 0) ∧
      normCoboundary (Δ[r + 1] ⊗ F) n β = 0 := by
  have hdiff := (Submodule.Quotient.eq _).mp heq
  cases n with
  | zero =>
    rw [normRelCoboundaries, Submodule.mem_bot] at hdiff; refine ⟨0, fun i => ?_, map_zero _⟩; rw [map_zero]; split_ifs with hij
    · subst hij; rw [map_sub, ← hc₁, ← hc₂]; exact (congrArg (fun z => z.1.1) hdiff).symm
    · rfl
  | succ m =>
    rcases hdiff with ⟨γ, hγ⟩; rcases faceProd_zero_ext r j F γ with ⟨γExt, hγj, hγne⟩
    refine ⟨normCoboundary (Δ[r + 1] ⊗ F) m γExt, fun i => ?_, normCoboundary_normCoboundary _ m γExt⟩
    rw [normCochainMap_coboundary]; split_ifs with hij
    · subst hij; rw [hγj, map_sub, ← hc₁, ← hc₂]; exact congrArg (fun z => z.1.1) hγ
    · rw [hγne i hij, map_zero]

lemma d1_face_coh_bd {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (serreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) :
    let η0 : NormCochain (Δ[r + 1] ⊗ F) (r + q) := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
    let η : NormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ (hbd : normCochainMap (faceProd r i F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r)),
      normRelCoboundary _ _ (q + r) ⟨normCochainMap (faceProd r i F) (q + r) η, hbd⟩ = 0 := by
  intro η0 η; let faceIso := facePullbackIso T b.1 i
  have hbd : normCochainMap (faceProd r i F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) := fun z hz => by
    rcases boundary_factors_lt hz with ⟨m, hm, φ, ι, hφ⟩; have h2 := (faceIso.hom.app (op ⦋q + r⦌) z).2
    change p.app (op ⦋q + r⦌) ((faceIso.hom.app (op ⦋q + r⦌) z).1.1) = B.map (SSet.stdSimplex.objEquiv.{0} z.1).op (B.δ i b.1) at h2
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌), BaseDegLT B r N (p.app (op ⦋N⦌) ((faceIso.hom.app (op ⦋N⦌) w).1.1)) →
      cochainCast (Δ[r + 1] ⊗ F) hN η0.1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by rintro _ rfl w hw; rw [cochainCast_refl]; exact α.2.1 _ hw)
      (q + r) (Nat.add_comm r q) z ⟨m, hm, φ, B.map ι.op (B.δ i b.1), by rw [h2, ← hφ, op_comp, B.map_comp]; rfl⟩
  refine ⟨hbd, Subtype.ext <| Subtype.ext <| funext fun z => ?_⟩
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N + 1⦌),
      Mod2CapProduct.coboundary (Δ[r] ⊗ F) N (Mod2CapProduct.cochainMap (faceProd r i F) N (cochainCast (Δ[r + 1] ⊗ F) hN η0.1)) w = 0 by
    rintro _ rfl w; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
    change (Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (r + q) (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1.1))
      ((faceProd r i F).app (op ⦋r + q + 1⦌) w) = 0
    rw [← Mod2CapProduct.cochainMap_coboundary]
    exact α.2.2 _ ⟨r, Nat.lt_succ_self r, SSet.stdSimplex.objEquiv.{0} w.1, B.δ i b.1, (faceIso.hom.app (op ⦋r + q + 1⦌) w).2⟩) (q + r) (Nat.add_comm r q) z

private lemma d1_face_coh_pos {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (α : (serreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) (hi : B.δ i b.1 ∈ B.nonDegenerate r)
    (hbd : normCochainMap (faceProd r i F) (q + r) ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈
      NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) :
    normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = crossOmegaEquiv r q F (e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩) := by
  let faceIso := facePullbackIso T b.1 i; let ψIso : Δ[r] ⊗ F ≅ Δ[r] ⊗ F := faceIso.trans (T.triv (B.δ i b.1))
  let hψ1 : ∀ m (σ : (Δ[r] ⊗ F) _⦋m⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌) →
      ψIso.hom.app (op ⦋m⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌) := fun m σ hσ => by
    change ((T.triv (B.δ i b.1)).hom.app (op ⦋m⦌) (faceIso.hom.app (op ⦋m⦌) σ)).1 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_hom_fst]; exact hσ
  let hψ2 : ∀ m (σ : (Δ[r] ⊗ F) _⦋m⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌) →
      ψIso.inv.app (op ⦋m⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌) := fun m σ hσ => by
    change ((T.triv (B.δ i b.1)).inv.app (op ⦋m⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋m⦌); rw [triv_inv_fst]; exact hσ
  let eψRel := relCohomologyIso ψIso hψ1 hψ2 (q + r); set val_i := e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩
  have hrel_id : eψRel (crossOmegaEquiv r q F val_i) = crossOmegaEquiv r q F val_i :=
    (LinearEquiv.symm_apply_eq (crossOmegaEquiv r q F)).mp (unique_aut_of_finrank_le_one hF
      ((crossOmegaEquiv r q F).trans (eψRel.trans (crossOmegaEquiv r q F).symm)) val_i)
  let cTriv : NormCochain (Δ[r] ⊗ F) (q + r) :=
    ⟨cochainCast (Δ[r] ⊗ F) (Nat.add_comm r q) (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1),
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩
  have hcTriv_bd : cTriv ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) :=
    (show ∀ (N : ℕ) (hN : r + q = N) (σ : (Δ[r] ⊗ F) _⦋N⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋N⦌) →
      cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) σ = 0 by
      rintro _ rfl σ hσ; rw [cochainCast_refl]; exact pullback_mem_rel p (B.δ i b.1) α.2.1 _ (by
        change ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q⦌) σ).1.2 ∈ (SSet.boundary r).obj (op ⦋r + q⦌); rw [triv_inv_fst]; exact hσ)) (q + r) (Nat.add_comm r q)
  have hcTriv_coc : normRelCoboundary _ _ (q + r) ⟨cTriv, hcTriv_bd⟩ = 0 := Subtype.ext <| Subtype.ext <|
    (show ∀ (N : ℕ) (hN : r + q = N), Mod2CapProduct.coboundary (Δ[r] ⊗ F) N
      (cochainCast _ hN (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1)) = 0 by
      rintro _ rfl; rw [cochainCast_refl, ← Mod2CapProduct.cochainMap_coboundary]
      funext σ; exact congrFun (congrArg (fun z => z.1.1) (e1Pullback_cocycle p ⟨B.δ i b.1, hi⟩ α)) ((T.triv (B.δ i b.1)).inv.app (op ⦋r + q + 1⦌) σ))
      (q + r) (Nat.add_comm r q)
  rw [← hrel_id, crossOmegaEquiv_e1FunEquiv, trivRel_cast_pullback_mk T (Nat.add_comm r q) ⟨B.δ i b.1, hi⟩ α ⟨⟨cTriv, hcTriv_bd⟩, hcTriv_coc⟩ rfl,
    relCohomologyIso_apply_mk]
  refine congrArg (normRelCohomologyMk _ _ (q + r)) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
      cochainCast (Δ[r + 1] ⊗ F) hN (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) =
        cochainCast (Δ[r] ⊗ F) hN (Mod2CapProduct.cochainMap ((T.triv (B.δ i b.1)).inv ≫ simplexPullbackMap p (B.δ i b.1)) (r + q) α.1.1) (ψIso.hom.app (op ⦋N⦌) w) by
    rintro _ rfl w; simp only [cochainCast_refl]
    change α.1.1 ((faceIso.hom.app (op ⦋r + q⦌) w).1.1) = α.1.1 ((((T.triv (B.δ i b.1)).hom ≫ (T.triv (B.δ i b.1)).inv).app (op ⦋r + q⦌) (faceIso.hom.app (op ⦋r + q⦌) w)).1.1)
    rw [(T.triv (B.δ i b.1)).hom_inv_id]; rfl) (q + r) (Nat.add_comm r q) σ

lemma d1_face_coh_neg {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (serreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) (i : Fin (r + 2)) (hi : B.δ i b.1 ∉ B.nonDegenerate r)
    (hbd : normCochainMap (faceProd r i F) (q + r) ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : normRelCoboundary _ _ (q + r) ⟨_, hbd⟩ = 0) : normRelCohomologyMk _ _ (q + r) ⟨⟨_, hbd⟩, hcoc⟩ = 0 := by
  have hdeg : B.δ i b.1 ∈ B.degenerate r := by rwa [SSet.mem_nonDegenerate_iff_notMem_degenerate, not_not] at hi
  rcases hdeg with ⟨m, hm, φ, τ, hτ⟩; let faceIso := facePullbackIso T b.1 i
  have h0 : normCochainMap (faceProd r i F) (q + r) ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q)
      (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1,
      cochainCast_mem_norm _ (Nat.add_comm r q) (normCochainMap _ (r + q) α.1).2⟩ = 0 := Subtype.ext <| funext fun z =>
    (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r] ⊗ F) _⦋N⦌),
        cochainCast (Δ[r + 1] ⊗ F) hN (normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1).1 ((faceProd r i F).app (op ⦋N⦌) w) = 0 by
      rintro _ rfl w; rw [cochainCast_refl]; have hw2 := (faceIso.hom.app (op ⦋r + q⦌) w).2
      change p.app (op ⦋r + q⦌) (((T.triv b.1).inv ≫ simplexPullbackMap p b.1).app (op ⦋r + q⦌) ((faceProd r i F).app (op ⦋r + q⦌) w)) = B.map (SSet.stdSimplex.objEquiv.{0} w.1).op (B.δ i b.1) at hw2
      exact α.2.1 _ ⟨m, hm, SSet.stdSimplex.objEquiv.{0} w.1 ≫ φ, τ, by rw [hw2, ← hτ, op_comp, B.map_comp]; rfl⟩) (q + r) (Nat.add_comm r q) z
  rw [show (⟨⟨_, hbd⟩, hcoc⟩ : normRelCocycles _ _ (q + r)) = 0 from Subtype.ext (Subtype.ext h0), map_zero]

lemma d1_coboundary_homotopy {r q : ℕ} {F : SSet.{0}} (η : NormCochain (Δ[r + 1] ⊗ F) (q + r))
    (ci : Fin (r + 2) → normCocycles F q)
    (hbd : ∀ i : Fin (r + 2), normCochainMap (faceProd r i F) (q + r) η ∈ NormRelCochain (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (hcoc : ∀ i : Fin (r + 2), normRelCoboundary _ _ (q + r) ⟨normCochainMap (faceProd r i F) (q + r) η, hbd i⟩ = 0)
    (heq : ∀ i : Fin (r + 2), normRelCohomologyMk _ _ (q + r) ⟨⟨normCochainMap (faceProd r i F) (q + r) η, hbd i⟩, hcoc i⟩ =
      crossOmegaEquiv r q F (normCohomologyMk F q (ci i))) :
    ∃ μ : NormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r),
      (normRelCoboundary _ _ (q + r) μ).1.1 =
        Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) η.1 -
          (relCrossCochain (SSet.boundary (r + 1)) F (∑ i : Fin (r + 2), (ci i).1) (omegaCochain (r + 1))).1.1 := by
  let ξ : NormCochain (Δ[r + 1] ⊗ F) (q + r) := ∑ i : Fin (r + 2), (relCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (omegaFace r i)).1
  have hface_diff : ∀ j : Fin (r + 2), ∃ β : NormCochain (Δ[r + 1] ⊗ F) (q + r),
      (∀ i : Fin (r + 2), normCochainMap (faceProd r i F) (q + r) β = if i = j then normCochainMap (faceProd r j F) (q + r) (η - ξ) else 0) ∧
      normCoboundary (Δ[r + 1] ⊗ F) (q + r) β = 0 := fun j => by
    have hξj : (relCrossCochain (SSet.boundary r) F (ci j).1 (omegaCochain r)).1 = normCochainMap (faceProd r j F) (q + r) ξ := by
      rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by rw [faceProd_pullback_omegaFace, if_neg hij])
        (fun h => absurd (Finset.mem_univ j) h), faceProd_pullback_omegaFace, if_pos rfl]
    have hcj_coc : normRelCoboundary (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r)
        (relCrossCochain (SSet.boundary r) F (ci j).1 (omegaCochain r)) = 0 := Subtype.ext <| Subtype.ext <| by
      change Mod2CapProduct.coboundary (Δ[r] ⊗ F) (q + r)
        (cochainCup (Δ[r] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r] F) q (ci j).1.1)
          (Mod2CapProduct.cochainMap (fst Δ[r] F) r (omegaCochain r).1.1)) = 0
      rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
        show Mod2CapProduct.coboundary Δ[r] r (omegaCochain r).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle r),
        show Mod2CapProduct.coboundary F q (ci j).1.1 = 0 from congrArg Subtype.val (ci j).2]; simp
    exact d1_face_diff j η ξ ⟨⟨normCochainMap (faceProd r j F) (q + r) η, hbd j⟩, hcoc j⟩
      ⟨relCrossCochain (SSet.boundary r) F (ci j).1 (omegaCochain r), hcj_coc⟩ rfl hξj (heq j)
  choose βf hβface hdβ using hface_diff
  let μ : NormCochain (Δ[r + 1] ⊗ F) (q + r) := η - ξ - ∑ j : Fin (r + 2), βf j
  have hμ_bd : μ ∈ NormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r) := fun y hy => by
    change y.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋q + r⦌) at hy
    rw [SSet.mem_boundary_iff_notMem_range] at hy; rcases hy with ⟨i, hi⟩
    have hne : ∀ k, y.1 k ≠ i := fun k hk => hi ⟨k, hk⟩
    rw [← (Prod.ext (simplexPredMap_δ y.1 i hne) rfl : (faceProd r i F).app (op ⦋q + r⦌) (simplexPredMap y.1 i hne, y.2) = y)]
    have hμi : normCochainMap (faceProd r i F) (q + r) μ = 0 := by
      simp only [μ, map_sub, map_sum, hβface]
      rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, sub_self]
    exact congrFun (congrArg Subtype.val hμi) _
  refine ⟨⟨μ, hμ_bd⟩, ?_⟩
  have hdξ : Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) ξ.1 =
      (relCrossCochain (SSet.boundary (r + 1)) F (∑ i : Fin (r + 2), (ci i).1) (omegaCochain (r + 1))).1.1 := by
    rw [show ξ.1 = ∑ i : Fin (r + 2), (relCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (omegaFace r i)).1.1 by simp [ξ], map_sum]
    have hterm : ∀ i : Fin (r + 2), Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r)
        (relCrossCochain (SSet.horn (r + 1) i) F (ci i).1 (omegaFace r i)).1.1 =
          (relCrossCochain (SSet.boundary (r + 1)) F (ci i).1 (omegaCochain (r + 1))).1.1 := fun i => by
      show Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r)
          (cochainCup (Δ[r + 1] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[r + 1] F) q (ci i).1.1)
            (Mod2CapProduct.cochainMap (fst Δ[r + 1] F) r (omegaFace r i).1.1)) = _
      rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
        coboundary_omegaFace r i, show Mod2CapProduct.coboundary F q (ci i).1.1 = 0 from congrArg Subtype.val (ci i).2]; simp; rfl
    simp only [hterm]; funext σ; rw [Finset.sum_apply]
    change ∑ i : Fin (r + 2), (ci i).1.1 (F.map (frontFace q (r + 1)).op σ.2) *
        (omegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1) =
      (∑ i : Fin (r + 2), (ci i).1).1 (F.map (frontFace q (r + 1)).op σ.2) *
        (omegaCochain (r + 1)).1.1 (Δ[r + 1].map (backFace q (r + 1)).op σ.1)
    rw [← Finset.sum_mul]; simp
  change Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) (η.1 - ξ.1 - (∑ j : Fin (r + 2), βf j).1) = _
  rw [map_sub, map_sub, hdξ]
  have hsum0 : Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j).1 = 0 := by
    change (normCoboundary (Δ[r + 1] ⊗ F) (q + r) (∑ j : Fin (r + 2), βf j)).1 = 0
    rw [map_sum, Finset.sum_eq_zero (fun j _ => hdβ j)]; rfl
  rw [hsum0, sub_zero]

lemma d1_target_eq {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) (α : (serreDGA p).Z 1 r (r + q)) (b : B.nonDegenerate (r + 1)) :
    let η0 : NormCochain (Δ[r + 1] ⊗ F) (r + q) := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
    let η : NormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1,
      cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
    ∃ hηd_bd : normCoboundary (Δ[r + 1] ⊗ F) (q + r) η ∈ NormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)),
      crossOmegaEquiv (r + 1) q F (e1FunEquiv T (r + 1) q ((serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((serreDGA p).pageMk 1 r (r + q) α)) b) =
        normRelCohomologyMk _ _ (q + (r + 1)) ⟨⟨normCoboundary (Δ[r + 1] ⊗ F) (q + r) η, hηd_bd⟩,
          Subtype.ext (normCoboundary_normCoboundary _ (q + r) η)⟩ := by
  intro η0 η
  have hηd_bd : normCoboundary (Δ[r + 1] ⊗ F) (q + r) η ∈ NormRelCochain (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)) := by
    intro σ hσ; change (Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) η.1) σ = 0
    exact (show ∀ (N : ℕ) (hN : r + q = N) (w : (Δ[r + 1] ⊗ F) _⦋N + 1⦌),
        w.1 ∈ (SSet.boundary (r + 1)).obj (op ⦋N + 1⦌) → Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) N (cochainCast (Δ[r + 1] ⊗ F) hN η0.1) w = 0 by
      rintro _ rfl w hw; rw [cochainCast_refl]
      change (Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (r + q) (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1.1)) w = 0
      rw [← Mod2CapProduct.cochainMap_coboundary]; rcases boundary_factors_lt hw with ⟨m, hm, φ, ι, hφ⟩
      have hw2 := ((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).2; rw [triv_inv_fst T b.1] at hw2
      exact α.2.2 _ ⟨m, hm, φ, B.map ι.op b.1, by change p.app (op ⦋r + q + 1⦌) (((T.triv b.1).inv.app (op ⦋r + q + 1⦌) w).1.1) = _; rw [hw2, ← hφ, op_comp, B.map_comp]; rfl⟩)
      (q + r) (Nat.add_comm r q) σ hσ
  refine ⟨hηd_bd, ?_⟩
  rw [crossOmegaEquiv_e1FunEquiv]
  have hd_mk : (serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((serreDGA p).pageMk 1 r (r + q) α) =
      (serreDGA p).pageMk 1 (r + 1) (r + 1 + q)
        ⟨(serreDGA p).castA (by omega : r + q + 1 = r + 1 + q) ((serreDGA p).d (r + q) α.1),
          (serreDGA p).castA_mem_Z (by omega) ((serreDGA p).d_mem_Z α.2)⟩ := by
    change (serreDGA p).pageCast 1 rfl (by omega) ((serreDGA p).diff 1 r (r + q) ((serreDGA p).pageMk 1 r (r + q) α)) = _
    rw [(serreDGA p).diff_mk, (serreDGA p).pageCast_mk]; rfl
  have hηd_eq : Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (q + r) η.1 =
      cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm (r + 1) q)
        (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + 1 + q)
          ((serreDGA p).castA (by omega : r + q + 1 = r + 1 + q) ((serreDGA p).d (r + q) α.1)).1) := by
    have hstep : ∀ (A1 A2 : ℕ) (e1 : r + q + 1 = A1) (e2 : A1 = A2) (e3 : r + q = A2 - 1) (hA : A2 = (A2 - 1) + 1),
        Mod2CapProduct.coboundary (Δ[r + 1] ⊗ F) (A2 - 1) (cochainCast (Δ[r + 1] ⊗ F) e3 η0.1) =
          cochainCast (Δ[r + 1] ⊗ F) hA (cochainCast (Δ[r + 1] ⊗ F) e2
            (Mod2CapProduct.cochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) A1
              ((serreDGA p).castA e1 ((serreDGA p).d (r + q) α.1)).1)) := by
      rintro _ _ rfl rfl e3 hA; have : e3 = rfl := rfl; have : hA = rfl := rfl
      simp only [cochainCast_refl]; exact (Mod2CapProduct.cochainMap_coboundary _ _ _).symm
    simpa [cochainCast_refl] using hstep (r + 1 + q) (q + (r + 1)) (by omega) (Nat.add_comm (r + 1) q) (Nat.add_comm r q) rfl
  rw [hd_mk]; exact trivRel_cast_pullback_mk T (Nat.add_comm (r + 1) q) b _ _ hηd_eq

lemma crossOmegaEquiv_mk (p q : ℕ) (F : SSet.{0}) (c : normCocycles F q) :
    crossOmegaEquiv p q F (normCohomologyMk F q c) =
      normRelCohomologyMk _ _ (q + p) ⟨relCrossCochain (SSet.boundary p) F c.1 (omegaCochain p),
        Subtype.ext <| Subtype.ext <| by
          change Mod2CapProduct.coboundary (Δ[p] ⊗ F) (q + p)
            (cochainCup (Δ[p] ⊗ F) (Mod2CapProduct.cochainMap (snd Δ[p] F) q c.1.1)
              (Mod2CapProduct.cochainMap (fst Δ[p] F) p (omegaCochain p).1.1)) = 0
          rw [coboundary_cochainCup, ← Mod2CapProduct.cochainMap_coboundary, ← Mod2CapProduct.cochainMap_coboundary,
            show Mod2CapProduct.coboundary Δ[p] p (omegaCochain p).1.1 = 0 from congrArg (fun z => z.1.1) (omegaCochain_cocycle p),
            show Mod2CapProduct.coboundary F q c.1.1 = 0 from congrArg Subtype.val c.2, map_zero, map_zero]
          funext σ; simp [cochainCup]⟩ := rfl

lemma normRelCohomologyMk_eq_of_sub {S : SSet.{0}} {A : S.Subcomplex} {n : ℕ}
    {c₁ c₂ : normRelCocycles S A (n + 1)} (μ : NormRelCochain S A n)
    (h : (normRelCoboundary S A n μ).1.1 = c₁.1.1.1 - c₂.1.1.1) :
    normRelCohomologyMk S A (n + 1) c₁ = normRelCohomologyMk S A (n + 1) c₂ :=
  (Submodule.Quotient.eq _).mpr ⟨μ, Subtype.ext <| Subtype.ext <| Subtype.ext h⟩

/-- Naturality of `d_1` on `E_1`: under `e1FunEquiv`, `d_1` equals the simplicial coboundary on `B`. -/
theorem e1FunEquiv_d1 {E B F : SSet.{0}} {p : E ⟶ B} (T : SimplexTrivialFibration p F)
    (r q : ℕ) [Module.Finite (ZMod 2) (NormCohomology F q)] (hF : Module.finrank (ZMod 2) (NormCohomology F q) ≤ 1)
    (x : (serreDGA p).E 1 r q) (b : B.nonDegenerate (r + 1)) :
    e1FunEquiv T (r + 1) q ((serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) x) b =
      ∑ i : Fin (r + 2), if hi : B.δ i b.1 ∈ B.nonDegenerate r then e1FunEquiv T r q x ⟨B.δ i b.1, hi⟩ else 0 := by
  refine Quotient.inductionOn' x fun α => ?_
  let η0 : NormCochain (Δ[r + 1] ⊗ F) (r + q) := normCochainMap ((T.triv b.1).inv ≫ simplexPullbackMap p b.1) (r + q) α.1
  let η : NormCochain (Δ[r + 1] ⊗ F) (q + r) := ⟨cochainCast (Δ[r + 1] ⊗ F) (Nat.add_comm r q) η0.1, cochainCast_mem_norm _ (Nat.add_comm r q) η0.2⟩
  let u : Fin (r + 2) → NormCohomology F q := fun i =>
    if hi : B.δ i b.1 ∈ B.nonDegenerate r then e1FunEquiv T r q ((serreDGA p).pageMk 1 r (r + q) α) ⟨B.δ i b.1, hi⟩ else 0
  change e1FunEquiv T (r + 1) q ((serreDGA p).dPage 1 r q (Nat.le_add_left 1 q) ((serreDGA p).pageMk 1 r (r + q) α)) b = ∑ i, u i
  choose hbd hcoc using fun i => d1_face_coh_bd T r q α b i
  choose ci hci using fun i => Quotient.exists_rep (u i)
  have hface_eq : ∀ i : Fin (r + 2), normRelCohomologyMk _ _ (q + r) ⟨⟨normCochainMap (faceProd r i F) (q + r) η, hbd i⟩, hcoc i⟩ =
      crossOmegaEquiv r q F (normCohomologyMk F q (ci i)) := fun i => by
    change _ = crossOmegaEquiv r q F ⟦ci i⟧; rw [hci i]; dsimp only [u]
    by_cases hi : B.δ i b.1 ∈ B.nonDegenerate r
    · rw [dif_pos hi]; exact d1_face_coh_pos T r q hF α b i hi (hbd i) (hcoc i)
    · rw [dif_neg hi, map_zero]; exact d1_face_coh_neg T r q α b i hi (hbd i) (hcoc i)
  obtain ⟨μ, hdμ⟩ := d1_coboundary_homotopy η ci hbd hcoc hface_eq
  obtain ⟨hηd_bd, hlhs⟩ := d1_target_eq T r q α b
  apply (crossOmegaEquiv (r + 1) q F).injective
  have hsum_coc : normCoboundary F q (∑ i : Fin (r + 2), (ci i).1) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => show normCoboundary F q (ci i).1 = 0 from (ci i).2
  have hsum_u : ∑ i : Fin (r + 2), u i = normCohomologyMk F q ⟨∑ i, (ci i).1, hsum_coc⟩ := by
    rw [show (⟨∑ i, (ci i).1, hsum_coc⟩ : normCocycles F q) = ∑ i, ci i from Subtype.ext (by simp), map_sum]
    exact Finset.sum_congr rfl fun i _ => (hci i).symm
  have hmid : normRelCohomologyMk (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + r + 1)
      ⟨⟨normCoboundary (Δ[r + 1] ⊗ F) (q + r) η, hηd_bd⟩, Subtype.ext (normCoboundary_normCoboundary _ (q + r) η)⟩ =
      crossOmegaEquiv (r + 1) q F (normCohomologyMk F q ⟨∑ i, (ci i).1, hsum_coc⟩) := by
    rw [crossOmegaEquiv_mk]; exact normRelCohomologyMk_eq_of_sub μ hdμ
  exact hlhs.trans (hmid.trans (congrArg (crossOmegaEquiv (r + 1) q F) hsum_u.symm))

end SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
