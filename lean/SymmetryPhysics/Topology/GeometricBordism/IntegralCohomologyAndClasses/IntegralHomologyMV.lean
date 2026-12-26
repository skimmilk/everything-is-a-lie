/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyCore

/-!
# Absolute and Relative Integral Homology Mayer–Vietoris Sequences

Builds on `IntegralHomologyCore` to prove:
1. Absolute homology Mayer–Vietoris over `ℤ`: `intAbsMVIncl`, `intAbsMVSum`, `intAbsMVConnecting`,
   `intAbsMVConnecting_spec`, and exactness at all three terms.
2. Relative homology Mayer–Vietoris over `ℤ` for open subspaces `A, B ⊆ X`: `intRelMVIncl`,
   `intRelMVSum`, `intRelMVConnecting`, and exactness at `H_n(X, A) × H_n(X, B)` and `H_n(X, A ∩ B)`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators

private lemma abel_sub_eq {G : Type*} [AddCommGroup G] {a b c d : G} (h : a + b = c + d) : a - c = d - b := by
  rw [sub_eq_iff_eq_add]
  calc a = a + b - b := by abel
    _ = c + d - b := by rw [h]
    _ = d - b + c := by abel

private lemma abel_sub_eq_sub {G : Type*} [AddCommGroup G] {a b c d : G} (h : a - b = c - d) : a - c = b - d := by
  rw [sub_eq_iff_eq_add]
  calc a = a - b + b := by abel
    _ = c - d + b := by rw [h]
    _ = b - d + c := by abel

/-! ### 3. Absolute and Relative Homology Mayer–Vietoris Sequences over `ℤ` -/

section IntAbsMV

variable {M : Type} [TopologicalSpace M] {U V : Set M}

def intAbsMVIncl (U V : Set M) (n : ℕ) : IntTopHomology ↥(U ∩ V : Set M) n →ₗ[ℤ] IntTopHomology ↥U n × IntTopHomology ↥V n :=
  LinearMap.prod (intTopHomologyMap (openIncl Set.inter_subset_left) n) (intTopHomologyMap (openIncl Set.inter_subset_right) n)

def intAbsMVSum (U V : Set M) (n : ℕ) : IntTopHomology ↥U n × IntTopHomology ↥V n →ₗ[ℤ] IntTopHomology ↥(U ∪ V : Set M) n where
  toFun ab := intTopHomologyMap (openIncl Set.subset_union_left) n ab.1 - intTopHomologyMap (openIncl Set.subset_union_right) n ab.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, RingHom.id_apply, smul_sub]; rfl

private lemma intOpenIncl_chainMap_inj {S T : Set M} (hST : S ⊆ T) (n : ℕ) :
    Function.Injective (intChainMap (topSSetMap (openIncl hST)) n) :=
  Finsupp.mapDomain_injective fun _ _ h => ((TopCat.of ↥S).toSSetObjEquiv _).injective (by
    ext t; exact congrArg (Subtype.val : ↥T → M) (ContinuousMap.congr_fun (congrArg ((TopCat.of ↥T).toSSetObjEquiv _) h) t))

private lemma intExists_chain_preimage {S T : Set M} (hST : S ⊆ T) (n : ℕ) (z : IntChain (topSSet ↥T) n)
    (hz : ∀ σ ∈ z.support, Set.range ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ Subtype.val ⁻¹' S) :
    ∃ c : IntChain (topSSet ↥S) n, intChainMap (topSSetMap (openIncl hST)) n c = z := by
  classical
  have hlift : ∀ σ ∈ z.support, ∃ τ : (topSSet ↥S) _⦋n⦌, (topSSetMap (openIncl hST)).app (op ⦋n⦌) τ = σ := fun σ hσ =>
    ⟨((TopCat.of ↥S).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun t => ⟨(((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ) t).1, hz σ hσ ⟨t, rfl⟩⟩,
      (continuous_subtype_val.comp ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌) σ).continuous).subtype_mk _⟩,
      ((TopCat.of ↥T).toSSetObjEquiv (op ⦋n⦌)).injective (by ext _; rfl)⟩
  refine ⟨z.sum fun σ r => if hσ : σ ∈ z.support then Finsupp.single (hlift σ hσ).choose r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single z]
  exact Finsupp.sum_congr fun σ hσ => by rw [dif_pos hσ, intChainMap_single, (hlift σ hσ).choose_spec]

private abbrev mvW (U V : Set M) : Type := ↥(U ∪ V : Set M)
private abbrev mvSub (U V : Set M) : (topSSet (mvW U V)).Subcomplex :=
  subspaceSubcomplex (mvW U V) (Subtype.val ⁻¹' U) ⊔ subspaceSubcomplex (mvW U V) (Subtype.val ⁻¹' V)

private def mvSmallEquiv (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    IntHomology (mvSub U V : SSet.{0}) n ≃ₗ[ℤ] IntTopHomology (mvW U V) n := by
  have hcov : (Subtype.val ⁻¹' U : Set (mvW U V)) ∪ (Subtype.val ⁻¹' V : Set (mvW U V)) = Set.univ := by
    ext ⟨_, hx⟩; simpa using hx
  let eUniv : ((subspaceSubcomplex (mvW U V) ((Subtype.val ⁻¹' U) ∪ (Subtype.val ⁻¹' V)) : (topSSet (mvW U V)).Subcomplex) : SSet.{0}) ≅
      topSSet (mvW U V) :=
    { hom := (subspaceSubcomplex _ _).ι, inv := { app := fun _ => TypeCat.ofHom fun σ => ⟨σ, by rw [hcov]; exact Set.subset_univ _⟩, naturality := fun _ _ _ => rfl }
      hom_inv_id := by ext _ ⟨_, _⟩; rfl
      inv_hom_id := by ext _ _; rfl }
  have hfac : (mvSub U V).ι = intSubRestrictHom (𝟙 (topSSet (mvW U V))) (A₁ := mvSub U V)
      (A₂ := subspaceSubcomplex (mvW U V) ((Subtype.val ⁻¹' U) ∪ (Subtype.val ⁻¹' V)))
      (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) ≫ eUniv.hom := by
    ext _ ⟨_, _⟩; rfl
  refine LinearEquiv.ofBijective (intHomologyMap (mvSub U V).ι n) ?_
  rw [hfac, intHomologyMap_comp]
  exact (intHomologyMap_bijective_of_iso eUniv n).comp (intInteriorCover_subcomplex_homology_bijective
    (by rw [(hU.preimage continuous_subtype_val).interior_eq, (hV.preimage continuous_subtype_val).interior_eq]) n)

private def mvSplitU (U V : Set M) (n : ℕ) : IntChain (mvSub U V : SSet.{0}) n →ₗ[ℤ] IntChain (topSSet ↥U) n :=
  Finsupp.lsum ℤ fun σ => by
    classical exact if h : σ.1 ∈ (subspaceSubcomplex (mvW U V) (Subtype.val ⁻¹' U)).obj (op ⦋n⦌) then
      Finsupp.lsingle (R := ℤ) (((TopCat.of ↥U).toSSetObjEquiv (op ⦋n⦌)).symm
        ⟨fun t => ⟨(((TopCat.of (mvW U V)).toSSetObjEquiv (op ⦋n⦌) σ.1) t).1, h ⟨t, rfl⟩⟩,
          (continuous_subtype_val.comp ((TopCat.of (mvW U V)).toSSetObjEquiv (op ⦋n⦌) σ.1).continuous).subtype_mk _⟩) else 0

private def mvSplitV (U V : Set M) (n : ℕ) : IntChain (mvSub U V : SSet.{0}) n →ₗ[ℤ] IntChain (topSSet ↥V) n :=
  Finsupp.lsum ℤ fun σ => by
    classical exact if h : σ.1 ∈ (subspaceSubcomplex (mvW U V) (Subtype.val ⁻¹' U)).obj (op ⦋n⦌) then 0 else
      (-1 : ℤ) • Finsupp.lsingle (R := ℤ) (((TopCat.of ↥V).toSSetObjEquiv (op ⦋n⦌)).symm
        ⟨fun t => ⟨(((TopCat.of (mvW U V)).toSSetObjEquiv (op ⦋n⦌) σ.1) t).1, (σ.2.resolve_left h) ⟨t, rfl⟩⟩,
          (continuous_subtype_val.comp ((TopCat.of (mvW U V)).toSSetObjEquiv (op ⦋n⦌) σ.1).continuous).subtype_mk _⟩)

private lemma mvSplit_decomp (U V : Set M) (n : ℕ) (z : IntChain (mvSub U V : SSet.{0}) n) :
    intChainMap (mvSub U V).ι n z =
      intChainMap (topSSetMap (openIncl Set.subset_union_left)) n (mvSplitU U V n z) -
      intChainMap (topSSetMap (openIncl Set.subset_union_right)) n (mvSplitV U V n z) :=
  Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp only [map_add, h1, h2]; abel) fun σ r => by
    classical simp only [mvSplitU, mvSplitV, Finsupp.lsum_single, intChainMap_single]; split_ifs with h
    · rw [LinearMap.zero_apply, map_zero, sub_zero, Finsupp.lsingle_apply, intChainMap_single]; congr 1
    · rw [LinearMap.zero_apply, map_zero, zero_sub, LinearMap.smul_apply, Finsupp.lsingle_apply, map_zsmul,
        intChainMap_single, neg_one_smul, neg_neg]; congr 1

private lemma mvInter_lift (U V : Set M) (n : ℕ) (a : IntChain (topSSet ↥U) n) (b : IntChain (topSSet ↥V) n)
    (heq : intChainMap (topSSetMap (openIncl Set.subset_union_left)) n a = intChainMap (topSSetMap (openIncl Set.subset_union_right)) n b) :
    ∃ c : IntChain (topSSet ↥(U ∩ V : Set M)) n,
      intChainMap (topSSetMap (openIncl Set.inter_subset_left)) n c = a ∧
      intChainMap (topSSetMap (openIncl Set.inter_subset_right)) n c = b := by
  classical
  have hsupp : ∀ σ ∈ a.support, Set.range ((TopCat.of ↥U).toSSetObjEquiv (op ⦋n⦌) σ) ⊆ Subtype.val ⁻¹' (U ∩ V) := by
    rintro σ hσ _ ⟨t, rfl⟩
    have hmem : (topSSetMap (openIncl (Set.subset_union_left (t := V)))).app (op ⦋n⦌) σ ∈
        (intChainMap (topSSetMap (openIncl (Set.subset_union_left (t := V)))) n a).support := by
      rw [Finsupp.mem_support_iff]; change Finsupp.mapDomain _ a _ ≠ 0
      rw [Finsupp.mapDomain_apply (fun _ _ h => ((TopCat.of ↥U).toSSetObjEquiv _).injective (by
        ext s; exact congrArg (Subtype.val : mvW U V → M) (ContinuousMap.congr_fun (congrArg ((TopCat.of (mvW U V)).toSSetObjEquiv _) h) s)))]
      exact Finsupp.mem_support_iff.mp hσ
    rw [heq] at hmem
    obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hmem)
    have hpt := congrArg (Subtype.val : mvW U V → M) (ContinuousMap.congr_fun (congrArg ((TopCat.of (mvW U V)).toSSetObjEquiv (op ⦋n⦌)) hτ) t)
    exact ⟨(((TopCat.of ↥U).toSSetObjEquiv (op ⦋n⦌) σ) t).2, hpt ▸ (((TopCat.of ↥V).toSSetObjEquiv (op ⦋n⦌) τ) t).2⟩
  obtain ⟨c, hc⟩ := intExists_chain_preimage (S := U ∩ V) (T := U) Set.inter_subset_left n a hsupp
  refine ⟨c, hc, intOpenIncl_chainMap_inj (Set.subset_union_right (s := U)) n ?_⟩
  rw [← heq, ← hc, ← intChainMap_comp, ← intChainMap_comp]; rfl

private def mvLiftC (U V : Set M) (n : ℕ) (z : intCycles (mvSub U V : SSet.{0}) (n + 1)) :
    { c : intCycles (topSSet ↥(U ∩ V : Set M)) n //
      intChainMap (topSSetMap (openIncl Set.inter_subset_left)) n c.1 = intBoundary (topSSet ↥U) n (mvSplitU U V (n + 1) z.1) ∧
      intChainMap (topSSetMap (openIncl Set.inter_subset_right)) n c.1 = intBoundary (topSSet ↥V) n (mvSplitV U V (n + 1) z.1) } := by
  have h0 : intChainMap (topSSetMap (openIncl Set.subset_union_left)) n (intBoundary _ n (mvSplitU U V (n + 1) z.1)) =
      intChainMap (topSSetMap (openIncl Set.subset_union_right)) n (intBoundary _ n (mvSplitV U V (n + 1) z.1)) := by
    rw [intChainMap_boundary, intChainMap_boundary, ← sub_eq_zero, ← map_sub, ← mvSplit_decomp, ← intChainMap_boundary,
      show intBoundary _ n z.1 = 0 from z.2, map_zero]
  have hex := mvInter_lift U V n _ _ h0
  refine ⟨⟨Classical.choose hex, ?_⟩, Classical.choose_spec hex⟩
  cases n with
  | zero => trivial
  | succ k =>
    change intBoundary _ k _ = 0; apply intOpenIncl_chainMap_inj Set.inter_subset_left k
    rw [map_zero, intChainMap_boundary, (Classical.choose_spec hex).1, intBoundary_intBoundary]

private def intAbsMVConnectingOnSmall (U V : Set M) (n : ℕ) :
    IntHomology (mvSub U V : SSet.{0}) (n + 1) →ₗ[ℤ] IntTopHomology ↥(U ∩ V : Set M) n :=
  Submodule.liftQ _
    { toFun := fun z => intHomologyMk _ n (mvLiftC U V n z).1
      map_add' := fun z₁ z₂ => congrArg (intHomologyMk _ n) (Subtype.ext <| intOpenIncl_chainMap_inj Set.inter_subset_left n <| by
        change intChainMap _ n (mvLiftC U V n (z₁ + z₂)).1.1 = intChainMap _ n ((mvLiftC U V n z₁).1.1 + (mvLiftC U V n z₂).1.1)
        rw [map_add, (mvLiftC U V n (z₁ + z₂)).2.1, (mvLiftC U V n z₁).2.1, (mvLiftC U V n z₂).2.1]; simp [map_add])
      map_smul' := fun r z => congrArg (intHomologyMk _ n) (Subtype.ext <| intOpenIncl_chainMap_inj Set.inter_subset_left n <| by
        change intChainMap _ n (mvLiftC U V n (r • z)).1.1 = intChainMap _ n (r • (mvLiftC U V n z).1.1)
        rw [map_zsmul, (mvLiftC U V n (r • z)).2.1, (mvLiftC U V n z).2.1]; simp) }
    (by rintro _ ⟨w, rfl⟩
        have h0 : intChainMap (topSSetMap (openIncl Set.subset_union_left)) (n + 1) (mvSplitU U V (n + 1) (intBoundary _ (n + 1) w) - intBoundary _ (n + 1) (mvSplitU U V (n + 2) w)) =
            intChainMap (topSSetMap (openIncl Set.subset_union_right)) (n + 1) (mvSplitV U V (n + 1) (intBoundary _ (n + 1) w) - intBoundary _ (n + 1) (mvSplitV U V (n + 2) w)) := by
          rw [map_sub, map_sub, intChainMap_boundary, intChainMap_boundary]
          have h1 := mvSplit_decomp U V (n + 1) (intBoundary _ (n + 1) w)
          have h2 := congrArg (intBoundary _ (n + 1)) (mvSplit_decomp U V (n + 2) w)
          rw [← intChainMap_boundary, map_sub] at h2; rw [h1] at h2
          exact abel_sub_eq_sub h2
        obtain ⟨d, hdU, _⟩ := mvInter_lift U V (n + 1) _ _ h0
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨d, Subtype.ext <| intOpenIncl_chainMap_inj Set.inter_subset_left n ?_⟩
        change intChainMap _ n (intBoundary _ n d) = intChainMap _ n (mvLiftC U V n _).1.1
        rw [intChainMap_boundary, hdU, map_sub, intBoundary_intBoundary, sub_zero, (mvLiftC U V n _).2.1]; rfl)

/-- Absolute homology Mayer–Vietoris connecting homomorphism `H_{n+1}(U ∪ V; ℤ) →ₗ H_n(U ∩ V; ℤ)`. -/
def intAbsMVConnecting (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    IntTopHomology ↥(U ∪ V : Set M) (n + 1) →ₗ[ℤ] IntTopHomology ↥(U ∩ V : Set M) n :=
  (intAbsMVConnectingOnSmall U V n).comp (mvSmallEquiv hU hV (n + 1)).symm.toLinearMap

private lemma intAbsMVConnecting_onSmall (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (z : IntHomology (mvSub U V : SSet.{0}) (n + 1)) :
    intAbsMVConnecting hU hV n (mvSmallEquiv hU hV (n + 1) z) = intAbsMVConnectingOnSmall U V n z := by
  change intAbsMVConnectingOnSmall U V n ((mvSmallEquiv hU hV (n + 1)).symm (mvSmallEquiv hU hV (n + 1) z)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Chain-level characterization of `intAbsMVConnecting`: if `∂wU = j_U*(wUV)` and `∂wV = j_V*(wUV)`,
then `intAbsMVConnecting [i_U*(wU) - i_V*(wV)] = [wUV]`. -/
theorem intAbsMVConnecting_spec (hU : IsOpen U) (hV : IsOpen V) (n : ℕ)
    (wU : IntChain (topSSet ↥U) (n + 1)) (wV : IntChain (topSSet ↥V) (n + 1)) (wUV : IntChain (topSSet ↥(U ∩ V : Set M)) n)
    (hbdU : intBoundary (topSSet ↥U) n wU = intChainMap (topSSetMap (openIncl Set.inter_subset_left)) n wUV)
    (hbdV : intBoundary (topSSet ↥V) n wV = intChainMap (topSSetMap (openIncl Set.inter_subset_right)) n wUV) :
    ∃ (hcyc : intChainMap (topSSetMap (openIncl Set.subset_union_left)) (n + 1) wU -
        intChainMap (topSSetMap (openIncl Set.subset_union_right)) (n + 1) wV ∈ intCycles (topSSet (mvW U V)) (n + 1))
      (hUVcyc : wUV ∈ intCycles (topSSet ↥(U ∩ V : Set M)) n),
      intAbsMVConnecting hU hV n (intHomologyMk _ (n + 1) ⟨_, hcyc⟩) = intHomologyMk _ n ⟨wUV, hUVcyc⟩ := by
  let iSmU : topSSet ↥U ⟶ (mvSub U V : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap (openIncl Set.subset_union_left)).app m τ, Or.inl (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥U).toSSetObjEquiv m τ) t).2)⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of (mvW U V)).toSSetObjEquiv _).injective; ext _; rfl }
  let iSmV : topSSet ↥V ⟶ (mvSub U V : SSet.{0}) :=
    { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap (openIncl Set.subset_union_right)).app m τ, Or.inr (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥V).toSSetObjEquiv m τ) t).2)⟩
      naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of (mvW U V)).toSSetObjEquiv _).injective; ext _; rfl }
  have hUVcyc : wUV ∈ intCycles (topSSet ↥(U ∩ V : Set M)) n := by
    cases n with
    | zero => trivial
    | succ k => change intBoundary _ k wUV = 0; apply intOpenIncl_chainMap_inj Set.inter_subset_left k
                rw [map_zero, intChainMap_boundary, ← hbdU, intBoundary_intBoundary]
  let zSm : IntChain (mvSub U V : SSet.{0}) (n + 1) := intChainMap iSmU (n + 1) wU - intChainMap iSmV (n + 1) wV
  have hιz : intChainMap (mvSub U V).ι (n + 1) zSm =
      intChainMap (topSSetMap (openIncl Set.subset_union_left)) (n + 1) wU - intChainMap (topSSetMap (openIncl Set.subset_union_right)) (n + 1) wV := by
    rw [map_sub, ← intChainMap_comp, ← intChainMap_comp]; rfl
  have hzSm_cyc : intBoundary (mvSub U V : SSet.{0}) n zSm = 0 := by
    apply intChainMap_subcomplex_ι_inj (topSSet (mvW U V)) (mvSub U V) n
    rw [map_zero, intChainMap_boundary, hιz, map_sub, ← intChainMap_boundary, ← intChainMap_boundary, hbdU, hbdV,
      ← intChainMap_comp, ← intChainMap_comp]; exact sub_self _
  have hcyc : intChainMap (topSSetMap (openIncl Set.subset_union_left)) (n + 1) wU -
      intChainMap (topSSetMap (openIncl Set.subset_union_right)) (n + 1) wV ∈ intCycles (topSSet (mvW U V)) (n + 1) := by
    change intBoundary _ n _ = 0; rw [← hιz, ← intChainMap_boundary, hzSm_cyc, map_zero]
  refine ⟨hcyc, hUVcyc, ?_⟩
  have hpre : intHomologyMk _ (n + 1) ⟨_, hcyc⟩ = mvSmallEquiv hU hV (n + 1) (intHomologyMk _ (n + 1) ⟨zSm, hzSm_cyc⟩) :=
    congrArg (intHomologyMk _ (n + 1)) (Subtype.ext hιz.symm)
  rw [hpre, intAbsMVConnecting_onSmall]
  have hdiff : intChainMap (topSSetMap (openIncl Set.subset_union_left)) (n + 1) (mvSplitU U V (n + 1) zSm - wU) =
      intChainMap (topSSetMap (openIncl Set.subset_union_right)) (n + 1) (mvSplitV U V (n + 1) zSm - wV) := by
    rw [map_sub (intChainMap _ _), map_sub (intChainMap _ _)]
    have h := mvSplit_decomp U V (n + 1) zSm; rw [hιz] at h
    exact abel_sub_eq_sub h.symm
  obtain ⟨d, hdU, _⟩ := mvInter_lift U V (n + 1) _ _ hdiff
  change intHomologyMk _ n (mvLiftC U V n ⟨zSm, hzSm_cyc⟩).1 = intHomologyMk _ n ⟨wUV, hUVcyc⟩; rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨d, Subtype.ext <| intOpenIncl_chainMap_inj Set.inter_subset_left n ?_⟩
  change intChainMap _ n (intBoundary _ n d) = intChainMap _ n ((mvLiftC U V n ⟨zSm, hzSm_cyc⟩).1.1 - wUV)
  rw [intChainMap_boundary, hdU, map_sub (intBoundary _ _), map_sub (intChainMap _ _), (mvLiftC U V n ⟨zSm, hzSm_cyc⟩).2.1, hbdU]

theorem intAbsMVSum_zero_surjective (hU : IsOpen U) (hV : IsOpen V) : Function.Surjective (intAbsMVSum U V 0) := fun x => by
  obtain ⟨z, hz⟩ := (mvSmallEquiv hU hV 0).surjective x
  refine Quotient.inductionOn' z (fun z hz => ?_) hz
  refine ⟨(intHomologyMk _ 0 ⟨mvSplitU U V 0 z.1, trivial⟩, intHomologyMk _ 0 ⟨mvSplitV U V 0 z.1, trivial⟩), ?_⟩
  rw [← hz]; exact congrArg (intHomologyMk _ 0) (Subtype.ext (mvSplit_decomp U V 0 z.1).symm)

theorem intAbsMV_exact_at_prod (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker (intAbsMVSum U V n) = LinearMap.range (intAbsMVIncl U V n) := by
  ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' a b fun a b hab => ?_
    let iSmU : topSSet ↥U ⟶ (mvSub U V : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap (openIncl Set.subset_union_left)).app m τ, Or.inl (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥U).toSSetObjEquiv m τ) t).2)⟩
        naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of (mvW U V)).toSSetObjEquiv _).injective; ext _; rfl }
    let iSmV : topSSet ↥V ⟶ (mvSub U V : SSet.{0}) :=
      { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap (openIncl Set.subset_union_right)).app m τ, Or.inr (by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥V).toSSetObjEquiv m τ) t).2)⟩
        naturality := fun _ _ _ => by ext τ; apply Subtype.ext; apply ((TopCat.of (mvW U V)).toSSetObjEquiv _).injective; ext _; rfl }
    have h0 : intHomologyMap iSmU n (intHomologyMk _ n a) - intHomologyMap iSmV n (intHomologyMk _ n b) = 0 :=
      (mvSmallEquiv hU hV n).injective (by
        rw [map_zero, map_sub]
        have hU' : mvSmallEquiv hU hV n (intHomologyMap iSmU n (intHomologyMk _ n a)) = intTopHomologyMap (openIncl Set.subset_union_left) n (intHomologyMk _ n a) :=
          congrArg (intHomologyMk _ n) (Subtype.ext (by change intChainMap (mvSub U V).ι n (intChainMap iSmU n a.1) = _; rw [← intChainMap_comp]; rfl))
        have hV' : mvSmallEquiv hU hV n (intHomologyMap iSmV n (intHomologyMk _ n b)) = intTopHomologyMap (openIncl Set.subset_union_right) n (intHomologyMk _ n b) :=
          congrArg (intHomologyMk _ n) (Subtype.ext (by change intChainMap (mvSub U V).ι n (intChainMap iSmV n b.1) = _; rw [← intChainMap_comp]; rfl))
        rw [hU', hV']; exact hab)
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨w, hw⟩
    have hw' : intChainMap (topSSetMap (openIncl Set.subset_union_left)) n (a.1 - intBoundary _ n (mvSplitU U V (n + 1) w)) =
        intChainMap (topSSetMap (openIncl Set.subset_union_right)) n (b.1 - intBoundary _ n (mvSplitV U V (n + 1) w)) := by
      have h1 : intChainMap (mvSub U V).ι n (intBoundary (mvSub U V : SSet.{0}) n w) =
          intChainMap (mvSub U V).ι n (intChainMap iSmU n a.1 - intChainMap iSmV n b.1) :=
        congrArg (intChainMap (mvSub U V).ι n) (congrArg Subtype.val hw)
      have h2 := congrArg (intBoundary _ n) (mvSplit_decomp U V (n + 1) w)
      rw [intChainMap_boundary, map_sub, ← intChainMap_comp, ← intChainMap_comp] at h1
      rw [← intChainMap_boundary, map_sub, ← intChainMap_boundary, ← intChainMap_boundary] at h2
      have h1' : intChainMap (mvSub U V).ι n (intBoundary (mvSub U V : SSet.{0}) n w) =
          intChainMap (topSSetMap (openIncl Set.subset_union_left)) n a.1 - intChainMap (topSSetMap (openIncl Set.subset_union_right)) n b.1 := by
        rw [intChainMap_boundary]; exact h1
      rw [h1'] at h2; rw [map_sub, map_sub]
      exact abel_sub_eq_sub h2
    obtain ⟨c, hcU, hcV⟩ := mvInter_lift U V n _ _ hw'
    have hc_cyc : c ∈ intCycles (topSSet ↥(U ∩ V : Set M)) n := by
      cases n with
      | zero => trivial
      | succ k => change intBoundary _ k c = 0; apply intOpenIncl_chainMap_inj Set.inter_subset_left k
                  rw [map_zero, intChainMap_boundary, hcU, map_sub, intBoundary_intBoundary, sub_zero, show intBoundary _ k a.1 = 0 from a.2]
    refine ⟨intHomologyMk _ n ⟨c, hc_cyc⟩, Prod.ext ?_ ?_⟩
    · change intHomologyMk _ n _ = intHomologyMk _ n a; rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-mvSplitU U V (n + 1) w, Subtype.ext (by
        change intBoundary _ n (-mvSplitU U V (n + 1) w) = intChainMap (topSSetMap (openIncl Set.inter_subset_left)) n c - a.1
        rw [hcU, map_neg]; abel)⟩
    · change intHomologyMk _ n _ = intHomologyMk _ n b; rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-mvSplitV U V (n + 1) w, Subtype.ext (by
        change intBoundary _ n (-mvSplitV U V (n + 1) w) = intChainMap (topSSetMap (openIncl Set.inter_subset_right)) n c - b.1
        rw [hcV, map_neg]; abel)⟩
  · rintro ⟨c, hc⟩; rw [← hc]; refine Quotient.inductionOn' c fun c => ?_
    change intHomologyMk (topSSet (mvW U V)) n _ - intHomologyMk (topSSet (mvW U V)) n _ = 0
    rw [sub_eq_zero]; congr 1; apply Subtype.ext
    change intChainMap _ n (intChainMap _ n c.1) = intChainMap _ n (intChainMap _ n c.1); rw [← intChainMap_comp, ← intChainMap_comp]; rfl

theorem intAbsMV_exact_at_union (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker (intAbsMVConnecting hU hV n) = LinearMap.range (intAbsMVSum U V (n + 1)) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · intro hx; obtain ⟨z, rfl⟩ := (mvSmallEquiv hU hV (n + 1)).surjective x
    rw [intAbsMVConnecting_onSmall] at hx
    refine Quotient.inductionOn' z (fun z hz => ?_) hx
    rcases (Submodule.Quotient.mk_eq_zero _).mp hz with ⟨d, hd⟩
    have hd' : intBoundary (topSSet ↥(U ∩ V : Set M)) n d = (mvLiftC U V n z).1.1 := congrArg Subtype.val hd
    have hdU : intBoundary _ n (mvSplitU U V (n + 1) z.1 - intChainMap (topSSetMap (openIncl Set.inter_subset_left)) (n + 1) d) = 0 := by
      rw [map_sub, ← intChainMap_boundary, hd', (mvLiftC U V n z).2.1, sub_self]
    have hdV : intBoundary _ n (mvSplitV U V (n + 1) z.1 - intChainMap (topSSetMap (openIncl Set.inter_subset_right)) (n + 1) d) = 0 := by
      rw [map_sub, ← intChainMap_boundary, hd', (mvLiftC U V n z).2.2, sub_self]
    refine ⟨(intHomologyMk _ (n + 1) ⟨_, hdU⟩, intHomologyMk _ (n + 1) ⟨_, hdV⟩), congrArg (intHomologyMk _ (n + 1)) (Subtype.ext ?_)⟩
    change intChainMap _ _ (_ - _) - intChainMap _ _ (_ - _) = intChainMap (mvSub U V).ι (n + 1) z.1
    rw [map_sub, map_sub, ← intChainMap_comp, ← intChainMap_comp, mvSplit_decomp]
    have hcomp : topSSetMap (openIncl (Set.inter_subset_left (s := U) (t := V))) ≫ topSSetMap (openIncl Set.subset_union_left) =
        topSSetMap (openIncl Set.inter_subset_right) ≫ topSSetMap (openIncl Set.subset_union_right) := rfl
    rw [hcomp]; abel
  · rintro ⟨⟨a, b⟩, rfl⟩; refine Quotient.inductionOn₂' a b fun a b => ?_
    obtain ⟨hcyc, h0, hspec⟩ := intAbsMVConnecting_spec hU hV n a.1 b.1 0 (by rw [map_zero]; exact a.2) (by rw [map_zero]; exact b.2)
    exact hspec.trans (map_zero (intHomologyMk (topSSet ↥(U ∩ V : Set M)) n))

theorem intAbsMV_exact_at_inter (hU : IsOpen U) (hV : IsOpen V) (n : ℕ) :
    LinearMap.ker (intAbsMVIncl U V n) = LinearMap.range (intAbsMVConnecting hU hV n) := by
  ext c; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' c fun c hc => ?_
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hc) with ⟨wU, hwU⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hc) with ⟨wV, hwV⟩
    obtain ⟨hcyc, _, hspec⟩ := intAbsMVConnecting_spec hU hV n wU wV c.1 (congrArg Subtype.val hwU) (congrArg Subtype.val hwV)
    exact ⟨intHomologyMk _ (n + 1) ⟨_, hcyc⟩, hspec⟩
  · rintro ⟨x, rfl⟩; obtain ⟨z, rfl⟩ := (mvSmallEquiv hU hV (n + 1)).surjective x
    rw [intAbsMVConnecting_onSmall]
    refine Quotient.inductionOn' z fun z => ?_
    refine Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨mvSplitU U V (n + 1) z.1, Subtype.ext (mvLiftC U V n z).2.1.symm⟩)
      ((Submodule.Quotient.mk_eq_zero _).mpr ⟨mvSplitV U V (n + 1) z.1, Subtype.ext (mvLiftC U V n z).2.2.symm⟩)

end IntAbsMV

section IntRelMV

variable {X : Type} [TopologicalSpace X] {A B : Set X}

def intRelMVIncl (A B : Set X) (n : ℕ) : IntTopRelHomology X (A ∩ B) n →ₗ[ℤ] IntTopRelHomology X A n × IntTopRelHomology X B n :=
  LinearMap.prod (intTopRelHomologyMap (ContinuousMap.id X) Set.inter_subset_left n)
    (intTopRelHomologyMap (ContinuousMap.id X) Set.inter_subset_right n)

def intRelMVSum (A B : Set X) (n : ℕ) : IntTopRelHomology X A n × IntTopRelHomology X B n →ₗ[ℤ] IntTopRelHomology X (A ∪ B) n where
  toFun xy := intTopRelHomologyMap (ContinuousMap.id X) Set.subset_union_left n xy.1 -
    intTopRelHomologyMap (ContinuousMap.id X) Set.subset_union_right n xy.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r _ := by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, RingHom.id_apply, smul_sub]; rfl

private def relMVSmallEquiv (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    IntRelHomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) n ≃ₗ[ℤ] IntTopRelHomology X (A ∪ B) n :=
  LinearEquiv.ofBijective (intRelHomologyMap (𝟙 (topSSet X))
      (A₁ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (A₂ := subspaceSubcomplex X (A ∪ B))
      (fun _ _ h => h.elim (fun h1 => h1.trans Set.subset_union_left) (fun h2 => h2.trans Set.subset_union_right)) n)
    (intRelHomologyMap_bijective_of_pair (𝟙 (topSSet X)) _
      (fun k => by convert Function.bijective_id; ext z; exact Quotient.inductionOn' z fun z => congrArg (intHomologyMk _ k) (Subtype.ext (intChainMap_id _ k z.1)))
      (fun k => intInteriorCover_subcomplex_homology_bijective (by rw [hA.interior_eq, hB.interior_eq]) k) n)

private lemma subcomplex_sup_split (A B : Set X) (n : ℕ) (w : IntChain (topSSet X) n)
    (hw : w ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) n) :
    ∃ a b : IntChain (topSSet X) n, a ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) n ∧
      b ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X B) n ∧ a + b = w := by
  classical
  rcases hw with ⟨c, rfl⟩
  refine Finsupp.induction_linear c ⟨0, 0, Submodule.zero_mem _, Submodule.zero_mem _, by simp⟩
    (fun _ _ ⟨a₁, b₁, ha₁, hb₁, h1⟩ ⟨a₂, b₂, ha₂, hb₂, h2⟩ =>
      ⟨a₁ + a₂, b₁ + b₂, Submodule.add_mem _ ha₁ ha₂, Submodule.add_mem _ hb₁ hb₂, by rw [map_add, ← h1, ← h2]; abel⟩)
    fun σ r => ?_
  rcases σ.2 with hA | hB
  · exact ⟨Finsupp.single σ.1 r, 0, ⟨Finsupp.single (⟨σ.1, hA⟩ : (subspaceSubcomplex X A : SSet.{0}) _⦋n⦌) r, intChainMap_single _ n _ r⟩, Submodule.zero_mem _, by rw [add_zero]; exact (intChainMap_single (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B).ι n σ r).symm⟩
  · exact ⟨0, Finsupp.single σ.1 r, Submodule.zero_mem _, ⟨Finsupp.single (⟨σ.1, hB⟩ : (subspaceSubcomplex X B : SSet.{0}) _⦋n⦌) r, intChainMap_single _ n _ r⟩, by rw [zero_add]; exact (intChainMap_single (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B).ι n σ r).symm⟩

private lemma subcomplex_inter_mem (A B : Set X) (n : ℕ) (w : IntChain (topSSet X) n)
    (hA : w ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) n)
    (hB : w ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X B) n) :
    w ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X (A ∩ B)) n := by
  classical
  rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩
  have hsupp : ∀ σ ∈ w.support, σ ∈ (subspaceSubcomplex X (A ∩ B)).obj (op ⦋n⦌) := fun σ hσ => by
    have h1 : σ ∈ (intChainMap (subspaceSubcomplex X A).ι n a).support := ha.symm ▸ hσ
    have h2 : σ ∈ (intChainMap (subspaceSubcomplex X B).ι n b).support := hb.symm ▸ hσ
    obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
    obtain ⟨τ₂, _, hτ₂⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h2)
    have hτ : τ₂.1 = τ₁.1 := hτ₂
    exact fun y hy => ⟨τ₁.2 hy, τ₂.2 (hτ.symm ▸ hy)⟩
  refine ⟨w.sum fun σ r => if hσ : σ ∈ w.support then Finsupp.single (⟨σ, hsupp σ hσ⟩ : (subspaceSubcomplex X (A ∩ B) : SSet.{0}) _⦋n⦌) r else 0, ?_⟩
  rw [map_finsuppSum]; conv_rhs => rw [← Finsupp.sum_single w]
  exact Finsupp.sum_congr fun σ hσ => by rw [dif_pos hσ]; exact intChainMap_single _ n _ _

private def intRelMVConnectingOnSmall (A B : Set X) (n : ℕ) :
    IntRelHomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (n + 1) →ₗ[ℤ] IntTopRelHomology X (A ∩ B) n :=
  let pickA (z : intRelCycles (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (n + 1)) :
      intRelCycles (topSSet X) (subspaceSubcomplex X (A ∩ B)) n :=
    let hsp := subcomplex_sup_split A B n (intBoundary (topSSet X) n z.1) z.2
    ⟨Classical.choose hsp, by
      cases n with
      | zero => trivial
      | succ k =>
        rcases Classical.choose_spec hsp with ⟨b, ha, hb, hab⟩
        have hbdA : intBoundary (topSSet X) k (Classical.choose hsp) ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A) k := by
          rcases ha with ⟨ca, hca⟩; rw [← hca, ← intChainMap_boundary]; exact ⟨intBoundary _ k ca, rfl⟩
        have hbdB : intBoundary (topSSet X) k (Classical.choose hsp) ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X B) k := by
          have h0 : intBoundary (topSSet X) k (Classical.choose hsp) = -intBoundary (topSSet X) k b := by
            have := congrArg (intBoundary (topSSet X) k) hab; rw [map_add, intBoundary_intBoundary] at this; exact eq_neg_of_add_eq_zero_left this
          rw [h0]; rcases hb with ⟨cb, hcb⟩; rw [← hcb, ← intChainMap_boundary, ← map_neg]; exact ⟨-intBoundary _ k cb, rfl⟩
        exact subcomplex_inter_mem A B k _ hbdA hbdB⟩
  Submodule.liftQ _
    { toFun := fun z => intRelHomologyMk _ _ n (pickA z)
      map_add' := fun z₁ z₂ => by
        change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n _ + intRelHomologyMk _ _ n _
        rw [← map_add, ← sub_eq_zero, ← map_sub]
        have hsp12 := subcomplex_sup_split A B n (intBoundary (topSSet X) n (z₁ + z₂).1) (z₁ + z₂).2
        have hsp1 := subcomplex_sup_split A B n (intBoundary (topSSet X) n z₁.1) z₁.2
        have hsp2 := subcomplex_sup_split A B n (intBoundary (topSSet X) n z₂.1) z₂.2
        rcases Classical.choose_spec hsp12 with ⟨b12, ha12, hb12, hab12⟩
        rcases Classical.choose_spec hsp1 with ⟨b1, ha1, hb1, hab1⟩
        rcases Classical.choose_spec hsp2 with ⟨b2, ha2, hb2, hab2⟩
        set a12 := Classical.choose hsp12; set a1 := Classical.choose hsp1; set a2 := Classical.choose hsp2
        have hA' := Submodule.sub_mem _ ha12 (Submodule.add_mem _ ha1 ha2)
        have hB' : a12 - (a1 + a2) ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by
          have hsum : a12 + b12 = (a1 + a2) + (b1 + b2) := by
            have h0 : intBoundary (topSSet X) n (z₁ + z₂).1 = intBoundary (topSSet X) n z₁.1 + intBoundary (topSSet X) n z₂.1 := map_add _ _ _
            rw [hab12, h0, ← hab1, ← hab2]; abel
          rw [abel_sub_eq hsum]; exact Submodule.sub_mem _ (Submodule.add_mem _ hb1 hb2) hb12
        rcases subcomplex_inter_mem A B n _ hA' hB' with ⟨c, hc⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨c, Subtype.ext hc⟩)
      map_smul' := fun r z => by
        change intRelHomologyMk _ _ n _ = r • intRelHomologyMk _ _ n _
        rw [← map_zsmul, ← sub_eq_zero, ← map_sub]
        have hspr := subcomplex_sup_split A B n (intBoundary (topSSet X) n (r • z).1) (r • z).2
        have hsp := subcomplex_sup_split A B n (intBoundary (topSSet X) n z.1) z.2
        rcases Classical.choose_spec hspr with ⟨br, har, hbr, habr⟩
        rcases Classical.choose_spec hsp with ⟨b, ha, hb, hab⟩
        set ar := Classical.choose hspr; set a := Classical.choose hsp
        have hA' := Submodule.sub_mem _ har (Submodule.smul_mem _ r ha)
        have hB' : ar - r • a ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by
          have hs : ar + br = r • a + r • b := by
            have h0 : intBoundary (topSSet X) n (r • z).1 = r • intBoundary (topSSet X) n z.1 := map_zsmul _ _ _
            rw [habr, h0, ← hab, smul_add]
          rw [abel_sub_eq hs]; exact Submodule.sub_mem _ (Submodule.smul_mem _ r hb) hbr
        rcases subcomplex_inter_mem A B n _ hA' hB' with ⟨c, hc⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨c, Subtype.ext hc⟩) }
    (sup_le
      (by rintro _ ⟨w, rfl⟩
          have hsp := subcomplex_sup_split A B n (intBoundary (topSSet X) n (intBoundary (topSSet X) (n + 1) w)) (intBoundary_mem_relCycles _ _ (n + 1) w)
          rcases Classical.choose_spec hsp with ⟨b, ha, hb, hab⟩
          have hab0 : Classical.choose hsp + b = 0 := hab.trans (intBoundary_intBoundary _ _ _)
          have hB' : Classical.choose hsp ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by
            rw [eq_neg_of_add_eq_zero_left hab0]; exact Submodule.neg_mem _ hb
          rcases subcomplex_inter_mem A B n _ ha hB' with ⟨c, hc⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨c, Subtype.ext hc⟩))
      (by rintro _ ⟨s, rfl⟩
          rcases subcomplex_sup_split A B (n + 1) (intChainMap (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B).ι (n + 1) s) ⟨s, rfl⟩ with ⟨a, b, ha, hb, hab⟩
          have hsp' := subcomplex_sup_split A B n (intBoundary (topSSet X) n (intChainMap (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B).ι (n + 1) s)) (intChainMap_ι_mem_relCycles _ _ (n + 1) s)
          rcases Classical.choose_spec hsp' with ⟨b', ha', hb', hab'⟩
          have hda : intBoundary (topSSet X) n a ∈ intSubcomplexChains _ (subspaceSubcomplex X A) n := by rcases ha with ⟨ca, hca⟩; rw [← hca, ← intChainMap_boundary]; exact ⟨intBoundary _ n ca, rfl⟩
          have hdb : intBoundary (topSSet X) n b ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by rcases hb with ⟨cb, hcb⟩; rw [← hcb, ← intChainMap_boundary]; exact ⟨intBoundary _ n cb, rfl⟩
          have hA' := Submodule.sub_mem _ ha' hda
          have hB' : Classical.choose hsp' - intBoundary (topSSet X) n a ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by
            have h := congrArg (intBoundary (topSSet X) n) hab; rw [map_add, ← hab'] at h
            rw [abel_sub_eq h.symm]; exact Submodule.sub_mem _ hdb hb'
          rcases subcomplex_inter_mem A B n _ hA' hB' with ⟨c, hc⟩
          refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
          convert Submodule.add_mem (intRelBoundaries (topSSet X) (subspaceSubcomplex X (A ∩ B)) n)
            (Submodule.mem_sup_left ⟨a, rfl⟩) (Submodule.mem_sup_right ⟨c, rfl⟩) using 1
          exact Subtype.ext (by change Classical.choose hsp' = intBoundary _ n a + intChainMap _ n c; rw [hc]; abel)))

/-- Relative homology Mayer–Vietoris connecting homomorphism `H_{n+1}(X, A ∪ B; ℤ) →ₗ H_n(X, A ∩ B; ℤ)`. -/
def intRelMVConnecting (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    IntTopRelHomology X (A ∪ B) (n + 1) →ₗ[ℤ] IntTopRelHomology X (A ∩ B) n :=
  (intRelMVConnectingOnSmall A B n).comp (relMVSmallEquiv hA hB (n + 1)).symm.toLinearMap

private lemma intRelMVConnecting_onSmall (hA : IsOpen A) (hB : IsOpen B) (n : ℕ)
    (z : IntRelHomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (n + 1)) :
    intRelMVConnecting hA hB n (relMVSmallEquiv hA hB (n + 1) z) = intRelMVConnectingOnSmall A B n z := by
  change intRelMVConnectingOnSmall A B n ((relMVSmallEquiv hA hB (n + 1)).symm (relMVSmallEquiv hA hB (n + 1) z)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem intRelMV_exact_at_prod (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    LinearMap.ker (intRelMVSum A B n) = LinearMap.range (intRelMVIncl A B n) := by
  have hid : topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) := TopCat.toSSet.map_id (TopCat.of X)
  ext ⟨x, y⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' x y fun x y hxy => ?_
    have hxy_cyc : x.1 - y.1 ∈ intRelCycles (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) n := by
      cases n with
      | zero => trivial
      | succ k =>
        change intBoundary (topSSet X) k (x.1 - y.1) ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k
        rw [map_sub]; rcases x.2 with ⟨ax, hax⟩; rcases y.2 with ⟨by_, hby⟩
        refine Submodule.sub_mem _ ⟨intChainMap (intSubRestrictHom (𝟙 _) (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) fun _ _ h => Or.inl h) k ax, ?_⟩
          ⟨intChainMap (intSubRestrictHom (𝟙 _) (A₁ := subspaceSubcomplex X B) (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) fun _ _ h => Or.inr h) k by_, ?_⟩
        · rw [← intChainMap_comp]; exact hax
        · rw [← intChainMap_comp]; exact hby
    have h0 : intRelHomologyMk (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) n ⟨x.1 - y.1, hxy_cyc⟩ = 0 :=
      (relMVSmallEquiv hA hB n).injective (by
        rw [map_zero]
        have hEq : relMVSmallEquiv hA hB n (intRelHomologyMk _ _ n ⟨x.1 - y.1, hxy_cyc⟩) = intRelMVSum A B n (intRelHomologyMk _ _ n x, intRelHomologyMk _ _ n y) := by
          change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n _ - intRelHomologyMk _ _ n _
          rw [← map_sub]; congr 1; apply Subtype.ext
          change intChainMap (𝟙 (topSSet X)) n (x.1 - y.1) = intChainMap (topSSetMap (ContinuousMap.id X)) n x.1 - intChainMap (topSSetMap (ContinuousMap.id X)) n y.1
          rw [hid, intChainMap_id, intChainMap_id, intChainMap_id]
        rw [hEq]; exact hxy)
    rcases Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp h0) with ⟨_, ⟨w, rfl⟩, _, ⟨s, rfl⟩, hsum⟩
    rcases subcomplex_sup_split A B n (intChainMap _ n s) ⟨s, rfl⟩ with ⟨a, b, ha, hb, hab⟩
    let u := x.1 - intBoundary (topSSet X) n w - a
    have hu_eq : u = y.1 + b := by
      have h1 : intBoundary (topSSet X) n w + (a + b) = x.1 - y.1 := by rw [hab]; exact congrArg Subtype.val hsum
      dsimp only [u]; rw [eq_sub_iff_add_eq] at h1
      have h2 : x.1 = intBoundary (topSSet X) n w + (a + b) + y.1 := h1.symm
      rw [h2]; abel
    have hu_cyc : u ∈ intRelCycles (topSSet X) (subspaceSubcomplex X (A ∩ B)) n := by
      cases n with
      | zero => trivial
      | succ k =>
        refine subcomplex_inter_mem A B k (intBoundary (topSSet X) k u) ?_ ?_
        · dsimp only [u]; rw [map_sub, map_sub, intBoundary_intBoundary, sub_zero]
          exact Submodule.sub_mem _ x.2 (by rcases ha with ⟨ca, hca⟩; rw [← hca, ← intChainMap_boundary]; exact ⟨intBoundary _ k ca, rfl⟩)
        · rw [hu_eq, map_add]; exact Submodule.add_mem _ y.2 (by rcases hb with ⟨cb, hcb⟩; rw [← hcb, ← intChainMap_boundary]; exact ⟨intBoundary _ k cb, rfl⟩)
    refine ⟨intRelHomologyMk _ _ n ⟨u, hu_cyc⟩, Prod.ext ?_ ?_⟩
    · change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n x; rw [← sub_eq_zero, ← map_sub]
      rcases ha with ⟨ca, hca⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      convert Submodule.add_mem (intRelBoundaries (topSSet X) (subspaceSubcomplex X A) n)
        (Submodule.mem_sup_left ⟨-w, rfl⟩) (Submodule.mem_sup_right ⟨-ca, rfl⟩) using 1
      exact Subtype.ext (by change intChainMap (topSSetMap (ContinuousMap.id X)) n u - x.1 = intBoundary _ n (-w) + intChainMap _ n (-ca); rw [hid, intChainMap_id, map_neg, map_neg, hca]; dsimp only [u]; abel)
    · change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n y; rw [← sub_eq_zero, ← map_sub]
      rcases hb with ⟨cb, hcb⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨cb, Subtype.ext (by
        change intChainMap _ n cb = intChainMap (topSSetMap (ContinuousMap.id X)) n u - y.1
        rw [hid, intChainMap_id, hu_eq, hcb]; abel)⟩)
  · rintro ⟨z, h⟩; cases h; refine Quotient.inductionOn' z fun z => ?_
    change intRelHomologyMk _ _ n _ - intRelHomologyMk _ _ n _ = 0; rw [sub_eq_zero]; rfl

theorem intRelMV_exact_at_inter (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    LinearMap.ker (intRelMVIncl A B n) = LinearMap.range (intRelMVConnecting hA hB n) := by
  have hid : topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) := TopCat.toSSet.map_id (TopCat.of X)
  ext z; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' z fun z hz => ?_
    rcases Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hz)) with ⟨_, ⟨w1, rfl⟩, _, ⟨ca, rfl⟩, h1⟩
    rcases Submodule.mem_sup.mp ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hz)) with ⟨_, ⟨w2, rfl⟩, _, ⟨cb, rfl⟩, h2⟩
    have hw1 : intBoundary (topSSet X) n w1 + intChainMap (subspaceSubcomplex X A).ι n ca = z.1 := by
      have h' : intBoundary (topSSet X) n w1 + intChainMap (subspaceSubcomplex X A).ι n ca = intChainMap (topSSetMap (ContinuousMap.id X)) n z.1 := congrArg Subtype.val h1
      rwa [hid, intChainMap_id] at h'
    have hw2 : intBoundary (topSSet X) n w2 + intChainMap (subspaceSubcomplex X B).ι n cb = z.1 := by
      have h' : intBoundary (topSSet X) n w2 + intChainMap (subspaceSubcomplex X B).ι n cb = intChainMap (topSSetMap (ContinuousMap.id X)) n z.1 := congrArg Subtype.val h2
      rwa [hid, intChainMap_id] at h'
    have hbd : intBoundary (topSSet X) n (w2 - w1) ∈ intSubcomplexChains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) n := by
      rw [map_sub, abel_sub_eq (hw2.trans hw1.symm)]
      refine Submodule.sub_mem _ ⟨intChainMap (intSubRestrictHom (𝟙 _) (A₁ := subspaceSubcomplex X A) (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) fun _ _ h => Or.inl h) n ca, by rw [← intChainMap_comp]; rfl⟩
        ⟨intChainMap (intSubRestrictHom (𝟙 _) (A₁ := subspaceSubcomplex X B) (A₂ := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) fun _ _ h => Or.inr h) n cb, by rw [← intChainMap_comp]; rfl⟩
    refine ⟨relMVSmallEquiv hA hB (n + 1) (intRelHomologyMk _ _ (n + 1) ⟨w2 - w1, hbd⟩), ?_⟩
    rw [intRelMVConnecting_onSmall]
    change intRelHomologyMk _ _ n _ = intRelHomologyMk _ _ n z; rw [← sub_eq_zero, ← map_sub]
    have hsp := subcomplex_sup_split A B n (intBoundary (topSSet X) n (w2 - w1)) hbd
    rcases Classical.choose_spec hsp with ⟨b', ha', hb', hab'⟩
    set a' := Classical.choose hsp
    have hA' : a' - intChainMap (subspaceSubcomplex X A).ι n ca ∈ intSubcomplexChains _ (subspaceSubcomplex X A) n :=
      Submodule.sub_mem _ ha' ⟨ca, rfl⟩
    have hB' : a' - intChainMap (subspaceSubcomplex X A).ι n ca ∈ intSubcomplexChains _ (subspaceSubcomplex X B) n := by
      have heq : a' - intChainMap (subspaceSubcomplex X A).ι n ca = -(b' + intChainMap (subspaceSubcomplex X B).ι n cb) := by
        rw [map_sub] at hab'
        have h' : intBoundary (topSSet X) n w2 + intChainMap (subspaceSubcomplex X B).ι n cb = intBoundary (topSSet X) n w1 + intChainMap (subspaceSubcomplex X A).ι n ca := hw2.trans hw1.symm
        have h1' : a' + b' + intBoundary (topSSet X) n w1 = intBoundary (topSSet X) n w2 := by rw [hab']; abel
        have h3' : a' + (b' + intChainMap (subspaceSubcomplex X B).ι n cb) = intChainMap (subspaceSubcomplex X A).ι n ca :=
          add_left_cancel (a := intBoundary (topSSet X) n w1) (by calc _ = a' + b' + intBoundary (topSSet X) n w1 + intChainMap (subspaceSubcomplex X B).ι n cb := by abel
            _ = intBoundary (topSSet X) n w2 + intChainMap (subspaceSubcomplex X B).ι n cb := by rw [h1']
            _ = _ := h')
        rw [← h3']; abel
      rw [heq]; exact Submodule.neg_mem _ (Submodule.add_mem _ hb' ⟨cb, rfl⟩)
    rcases subcomplex_inter_mem A B n _ hA' hB' with ⟨cab, hcab⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    convert Submodule.add_mem (intRelBoundaries (topSSet X) (subspaceSubcomplex X (A ∩ B)) n)
      (Submodule.mem_sup_left ⟨-w1, rfl⟩) (Submodule.mem_sup_right ⟨cab, rfl⟩) using 1
    exact Subtype.ext (by change a' - z.1 = intBoundary _ n (-w1) + intChainMap _ n cab; rw [map_neg, hcab, ← hw1]; abel)
  · rintro ⟨w, rfl⟩; obtain ⟨z, rfl⟩ := (relMVSmallEquiv hA hB (n + 1)).surjective w
    rw [intRelMVConnecting_onSmall]
    refine Quotient.inductionOn' z fun z => ?_
    have hsp := subcomplex_sup_split A B n (intBoundary (topSSet X) n z.1) z.2
    rcases Classical.choose_spec hsp with ⟨b, ha, hb, hab⟩
    set a := Classical.choose hsp
    refine Prod.ext ?_ ?_
    · rcases ha with ⟨ca, hca⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_sup_right ⟨ca, Subtype.ext (by
        change intChainMap _ n ca = intChainMap (topSSetMap (ContinuousMap.id X)) n a; rw [hid, intChainMap_id, hca])⟩)
    · rcases hb with ⟨cb, hcb⟩
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      convert Submodule.add_mem (intRelBoundaries (topSSet X) (subspaceSubcomplex X B) n)
        (Submodule.mem_sup_left ⟨z.1, rfl⟩) (Submodule.mem_sup_right ⟨-cb, rfl⟩) using 1
      exact Subtype.ext (by change intChainMap (topSSetMap (ContinuousMap.id X)) n a = intBoundary _ n z.1 + intChainMap _ n (-cb); rw [hid, intChainMap_id, map_neg, hcb, ← hab]; abel)

end IntRelMV

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
