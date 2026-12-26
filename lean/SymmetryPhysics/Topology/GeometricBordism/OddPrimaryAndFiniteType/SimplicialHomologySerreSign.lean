/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreCore

/-!
# Face-Boundary Sign Law for Relative Simplex Suspension

Proves the alternating face-boundary sign formula for `simplexFaceProj` under
`simplexRelSuspEquiv`:
```
simplexRelSuspEquiv r q F (simplexFaceProj r i q F x) =
  ((-1 : ℤ) ^ (i : ℕ)) • simplexRelSuspEquiv (r + 1) q F x
```
via chain-level face restriction on `∂Δ[r+1] ⊗ F` and codimension-2 face anticommutation.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism.HomologySerre
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

/-! ### 1. Chain-Level Face Restriction -/

private lemma faceToBoundaryProd_inj (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) :
    Function.Injective ((faceToBoundaryProd r i F).app (op ⦋m⦌)) :=
  fun _ _ h => faceProd_inj r i F m (congrArg Subtype.val h)

private lemma face_hits_iff (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (τ : (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) _⦋m⦌) :
    (∃ σ : (Δ[r] ⊗ F) _⦋m⦌, (faceToBoundaryProd r i F).app (op ⦋m⦌) σ = τ) ↔
      i ∉ Set.range (fun a : Fin (m + 1) => τ.1.1 a) := by
  constructor
  · rintro ⟨σ, rfl⟩ ⟨a, ha⟩; exact Fin.succAbove_ne i (σ.1 a) ha
  · intro hni
    have hne : ∀ a : Fin (m + 1), τ.1.1 a ≠ i := fun a ha => hni ⟨a, ha⟩
    refine ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun a => (Fin.exists_succAbove_eq (hne a)).choose, fun a b hab =>
        Fin.succAbove_le_succAbove_iff.mp (by
          rw [(Fin.exists_succAbove_eq (hne a)).choose_spec, (Fin.exists_succAbove_eq (hne b)).choose_spec]
          exact SSet.stdSimplex.monotone_apply τ.1.1 hab)⟩), τ.1.2),
      Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun a => (Fin.exists_succAbove_eq (hne a)).choose_spec) rfl)⟩

private def faceRestrict (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) :
    IntChain (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) m →ₗ[ℤ] IntChain (Δ[r] ⊗ F) m :=
  Finsupp.lsum ℤ fun τ =>
    if h : ∃ σ : (Δ[r] ⊗ F) _⦋m⦌, (faceToBoundaryProd r i F).app (op ⦋m⦌) σ = τ then
      Finsupp.lsingle h.choose
    else 0

private lemma faceRestrict_single_hit (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (σ : (Δ[r] ⊗ F) _⦋m⦌) (c : ℤ) :
    faceRestrict r i F m (Finsupp.single ((faceToBoundaryProd r i F).app (op ⦋m⦌) σ) c) =
      Finsupp.single σ c := by
  simp only [faceRestrict, Finsupp.lsum_single]
  have hex : ∃ σ' : (Δ[r] ⊗ F) _⦋m⦌,
      (faceToBoundaryProd r i F).app (op ⦋m⦌) σ' = (faceToBoundaryProd r i F).app (op ⦋m⦌) σ := ⟨σ, rfl⟩
  rw [dif_pos hex]
  exact congrArg (fun x => Finsupp.single x c) (faceToBoundaryProd_inj r i F m hex.choose_spec)

private lemma faceRestrict_single_miss (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (τ : (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) _⦋m⦌)
    (hmiss : ¬ ∃ σ : (Δ[r] ⊗ F) _⦋m⦌, (faceToBoundaryProd r i F).app (op ⦋m⦌) σ = τ) (c : ℤ) :
    faceRestrict r i F m (Finsupp.single τ c) = 0 := by
  simp only [faceRestrict, Finsupp.lsum_single, dif_neg hmiss, LinearMap.zero_apply]

private lemma faceRestrict_apply (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (a : IntChain (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) m) (σ : (Δ[r] ⊗ F) _⦋m⦌) :
    faceRestrict r i F m a σ = a ((faceToBoundaryProd r i F).app (op ⦋m⦌) σ) := by
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply, hx, hy]) fun τ c => ?_
  by_cases h : ∃ σ' : (Δ[r] ⊗ F) _⦋m⦌, (faceToBoundaryProd r i F).app (op ⦋m⦌) σ' = τ
  · rcases h with ⟨σ', rfl⟩
    rw [faceRestrict_single_hit, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg _ h1) h2
    · exact absurd (faceToBoundaryProd_inj r i F m h2) h1
    · rfl
  · rw [faceRestrict_single_miss r i F m τ h, Finsupp.zero_apply, Finsupp.single_apply,
      if_neg (fun heq => h ⟨σ, heq.symm⟩)]

private lemma intBoundary_single_apply (X : SSet.{0}) (m : ℕ) (τ : X _⦋m + 1⦌) (x : X _⦋m⦌) :
    intBoundary X m (Finsupp.single τ 1) x =
      ∑ k : Fin (m + 2), if X.δ k τ = x then (-1 : ℤ) ^ (k : ℕ) else 0 := by
  rw [intBoundary_single, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply, mul_one]

private lemma faceToBoundaryProd_δ (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) (k : Fin (m + 2))
    (σ' : (Δ[r] ⊗ F) _⦋m + 1⦌) :
    (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}).δ k
        ((faceToBoundaryProd r i F).app (op ⦋m + 1⦌) σ') =
      (faceToBoundaryProd r i F).app (op ⦋m⦌) ((Δ[r] ⊗ F).δ k σ') :=
  Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)

private lemma faceRestrict_boundary_apply_of_not_bd (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (a : IntChain (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) (m + 1))
    (σ : (Δ[r] ⊗ F) _⦋m⦌) (hσ : σ ∉ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌)) :
    intBoundary (Δ[r] ⊗ F) m (faceRestrict r i F (m + 1) a) σ =
      intBoundary (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) m a
        ((faceToBoundaryProd r i F).app (op ⦋m⦌) σ) := by
  have hsurj : ∀ j : Fin (r + 1), ∃ u : Fin (m + 1), σ.1 u = j := fun j => by
    by_contra h; push Not at h
    exact hσ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨j, fun ⟨u, hu⟩ => h u hu⟩)
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply, hx, hy]) fun τ c => ?_
  rw [show Finsupp.single τ c = c • Finsupp.single τ (1 : ℤ) by simp [Finsupp.smul_single],
    map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]; congr 1
  by_cases h : ∃ σ' : (Δ[r] ⊗ F) _⦋m + 1⦌, (faceToBoundaryProd r i F).app (op ⦋m + 1⦌) σ' = τ
  · rcases h with ⟨σ', rfl⟩
    rw [faceRestrict_single_hit, intBoundary_single_apply, intBoundary_single_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hnat := faceToBoundaryProd_δ r i F m k σ'
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hnat.trans (congrArg _ h1)) h2
    · exact absurd (faceToBoundaryProd_inj r i F m (hnat.symm.trans h2)) h1
    · rfl
  · rw [faceRestrict_single_miss r i F (m + 1) τ h, map_zero, Finsupp.zero_apply, intBoundary_single_apply]
    symm; refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro heq
    have hi : i ∈ Set.range (fun a : Fin (m + 2) => τ.1.1 a) := by
      by_contra hni; exact h ((face_hits_iff r i F (m + 1) τ).mpr hni)
    rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; exact hj hi
    · rcases Fin.exists_succAbove_eq hji with ⟨j', rfl⟩
      rcases hsurj j' with ⟨u, hu⟩
      have hface := congrArg (fun x => x.1.1 u) heq
      have hval : τ.1.1 (k.succAbove u) = i.succAbove j' := by
        calc τ.1.1 (k.succAbove u) = ((prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}).δ k τ).1.1 u := rfl
          _ = ((faceToBoundaryProd r i F).app (op ⦋m⦌) σ).1.1 u := hface
          _ = i.succAbove (σ.1 u) := rfl
          _ = i.succAbove j' := congrArg i.succAbove hu
      exact hj ⟨k.succAbove u, hval⟩

private lemma subcomplex_ι_inj {X : SSet.{0}} (A : X.Subcomplex) (m : ℕ) :
    Function.Injective (A.ι.app (op ⦋m⦌)) :=
  fun _ _ h => Subtype.ext h

private lemma mem_intSubcomplexChains_of_vanish {X : SSet.{0}} (A : X.Subcomplex) (m : ℕ)
    (c : IntChain X m) (hc : ∀ σ : X _⦋m⦌, σ ∉ A.obj (op ⦋m⦌) → c σ = 0) :
    c ∈ intSubcomplexChains X A m := by
  let f : (A : SSet.{0}) _⦋m⦌ → X _⦋m⦌ := A.ι.app (op ⦋m⦌)
  have hf : Function.Injective f := subcomplex_ι_inj A m
  let b : IntChain (A : SSet.{0}) m := Finsupp.comapDomain f c hf.injOn
  refine ⟨b, Finsupp.ext fun σ => ?_⟩
  change (Finsupp.mapDomain f b) σ = c σ
  by_cases h : σ ∈ A.obj (op ⦋m⦌)
  · let y : (A : SSet.{0}) _⦋m⦌ := ⟨σ, h⟩
    change (Finsupp.mapDomain f b) (f y) = c (f y)
    rw [Finsupp.mapDomain_apply hf]; exact Finsupp.comapDomain_apply f c hf.injOn y
  · rw [hc σ h, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun x _ => by
      rw [Finsupp.single_apply, if_neg (fun heq : f x = σ => h (heq ▸ x.2))]

private lemma boundary_lift_is_absCycle {X : SSet.{0}} {A : X.Subcomplex} (m : ℕ)
    (z : IntChain X (m + 2)) (a : IntChain (A : SSet.{0}) (m + 1))
    (ha : intChainMap A.ι (m + 1) a = intBoundary X (m + 1) z) :
    intBoundary (A : SSet.{0}) m a = 0 :=
  intChainMap_subcomplex_ι_inj X A m (by rw [intChainMap_boundary, ha, intBoundary_intBoundary, map_zero])

private lemma faceRestrict_mem_relCycles (r : ℕ) (i : Fin (r + 2)) (F : SSet.{0}) (n : ℕ)
    (z : IntChain (Δ[r + 1] ⊗ F) (n + 1))
    (a : IntChain (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) n)
    (ha : intChainMap (prodSubcomplex (SSet.boundary (r + 1)) F).ι n a = intBoundary (Δ[r + 1] ⊗ F) n z) :
    faceRestrict r i F n a ∈ intRelCycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) n := by
  cases n with
  | zero => trivial
  | succ m =>
    have habs : intBoundary (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) m a = 0 :=
      boundary_lift_is_absCycle m z a ha
    exact mem_intSubcomplexChains_of_vanish _ m _ fun σ hσ => by
      rw [faceRestrict_boundary_apply_of_not_bd r i F m a σ hσ, habs, Finsupp.zero_apply]

private lemma boundary_lift_mem_relCycles {X : SSet.{0}} {A B : X.Subcomplex} (n : ℕ)
    (z : IntChain X (n + 1)) (a : IntChain (A : SSet.{0}) n)
    (ha : intChainMap A.ι n a = intBoundary X n z) :
    a ∈ intRelCycles (A : SSet.{0}) (B.preimage A.ι) n := by
  cases n with
  | zero => trivial
  | succ m =>
    change intBoundary (A : SSet.{0}) m a ∈ intSubcomplexChains (A : SSet.{0}) (B.preimage A.ι) m
    rw [boundary_lift_is_absCycle m z a ha]; exact Submodule.zero_mem _

private lemma simplexFaceProj_eq_faceRestrict (r : ℕ) (i : Fin (r + 2)) (q : ℕ) (F : SSet.{0})
    (z : intRelCycles (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1)))
    (a : IntChain (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0}) (q + r))
    (ha : intChainMap (prodSubcomplex (SSet.boundary (r + 1)) F).ι (q + r) a =
      intBoundary (Δ[r + 1] ⊗ F) (q + r) z.1) :
    ∃ hcyc : faceRestrict r i F (q + r) a ∈
        intRelCycles (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r),
      simplexFaceProj r i q F (intRelHomologyMk _ _ (q + (r + 1)) z) =
        intRelHomologyMk _ _ (q + r) ⟨faceRestrict r i F (q + r) a, hcyc⟩ := by
  have hcyc := faceRestrict_mem_relCycles r i F (q + r) z.1 a ha
  refine ⟨hcyc, ?_⟩
  apply (faceToBoundaryRelEquiv r i F (q + r)).injective
  change (faceToBoundaryRelEquiv r i F (q + r)) ((faceToBoundaryRelEquiv r i F (q + r)).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  have haCyc : a ∈ intRelCycles (prodSubcomplex (SSet.boundary (r + 1)) F : SSet.{0})
      ((prodSubcomplex (SSet.horn (r + 1) i) F).preimage (prodSubcomplex (SSet.boundary (r + 1)) F).ι) (q + r) :=
    boundary_lift_mem_relCycles (q + r) z.1 a ha
  have hconn := intTripleConnect_spec (X := Δ[r + 1] ⊗ F)
    (A := prodSubcomplex (SSet.boundary (r + 1)) F) (B := prodSubcomplex (SSet.horn (r + 1) i) F)
    (fun _ _ h => horn_le_boundary r i _ h) (n := q + r) z ⟨a, haCyc⟩ ha
  refine hconn.trans ?_; symm
  change intRelHomologyMk _ _ (q + r) ⟨intChainMap (faceToBoundaryProd r i F) (q + r) (faceRestrict r i F (q + r) a), _⟩ =
    intRelHomologyMk _ _ (q + r) ⟨a, haCyc⟩
  rw [← sub_eq_zero, ← map_sub]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine Submodule.mem_sup_right ?_
  have hmem := mem_intSubcomplexChains_of_vanish
    ((prodSubcomplex (SSet.horn (r + 1) i) F).preimage (prodSubcomplex (SSet.boundary (r + 1)) F).ι) (q + r)
    (intChainMap (faceToBoundaryProd r i F) (q + r) (faceRestrict r i F (q + r) a) - a) fun τ hτ => by
      have hhit : ∃ σ : (Δ[r] ⊗ F) _⦋q + r⦌, (faceToBoundaryProd r i F).app (op ⦋q + r⦌) σ = τ :=
        (face_hits_iff r i F (q + r) τ).mpr fun hi => by
          rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
          have hji : j ≠ i := fun h => hj (h ▸ hi)
          exact hτ ((SSet.mem_horn_iff_notMem_range _ i).mpr ⟨j, hji, hj⟩)
      rcases hhit with ⟨σ, rfl⟩
      rw [Finsupp.sub_apply]
      change (faceRestrict r i F (q + r) a).mapDomain ((faceToBoundaryProd r i F).app (op ⦋q + r⦌))
        ((faceToBoundaryProd r i F).app (op ⦋q + r⦌) σ) - _ = 0
      rw [Finsupp.mapDomain_apply (faceToBoundaryProd_inj r i F (q + r)), faceRestrict_apply, sub_self]
  rcases hmem with ⟨b, hb⟩; exact ⟨b, Subtype.ext hb⟩

/-! ### 2. Base Case `r = 0` and Codimension-2 Anticommutation -/

private lemma simplexFaceProj_zero_sum (q : ℕ) (F : SSet.{0})
    (x : IntRelHomology (Δ[1] ⊗ F) (prodSubcomplex (SSet.boundary 1) F) (q + 1)) :
    simplexRelSuspEquiv 0 q F (simplexFaceProj 0 0 q F x) +
      simplexRelSuspEquiv 0 q F (simplexFaceProj 0 1 q F x) = 0 := by
  refine Quotient.inductionOn' x fun z => ?_
  rcases z.2 with ⟨a, ha⟩
  obtain ⟨h0, heq0⟩ := simplexFaceProj_eq_faceRestrict 0 0 q F z a ha
  obtain ⟨h1, heq1⟩ := simplexFaceProj_eq_faceRestrict 0 1 q F z a ha
  change simplexRelSuspEquiv 0 q F (simplexFaceProj 0 0 q F (intRelHomologyMk _ _ (q + 1) z)) +
    simplexRelSuspEquiv 0 q F (simplexFaceProj 0 1 q F (intRelHomologyMk _ _ (q + 1) z)) = 0
  rw [heq0, heq1]
  change intHomologyMk F q ⟨intChainMap (snd Δ[0] F) q (faceRestrict 0 0 F q a), _⟩ +
    intHomologyMk F q ⟨intChainMap (snd Δ[0] F) q (faceRestrict 0 1 F q a), _⟩ = 0
  rw [← map_add]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  refine ⟨intChainMap (snd Δ[1] F) (q + 1) z.1, Subtype.ext ?_⟩
  change intBoundary F q (intChainMap (snd Δ[1] F) (q + 1) z.1) =
    intChainMap (snd Δ[0] F) q (faceRestrict 0 0 F q a) + intChainMap (snd Δ[0] F) q (faceRestrict 0 1 F q a)
  rw [← intChainMap_boundary, ← ha, ← intChainMap_comp]
  symm; refine Finsupp.induction_linear a (by simp only [map_zero, add_zero])
    (fun u v hu hv => by rw [map_add, map_add, map_add, map_add, map_add, ← hu, ← hv]; abel) fun τ c => ?_
  by_cases h0' : (0 : Fin 2) ∉ Set.range (fun u : Fin (q + 1) => τ.1.1 u)
  · have h1' : ¬ (1 : Fin 2) ∉ Set.range (fun u : Fin (q + 1) => τ.1.1 u) := fun h1' => by
      have hv0 : (τ.1.1 0).val ≠ 0 := fun heq => h0' ⟨0, Fin.ext heq⟩
      have hv1 : (τ.1.1 0).val ≠ 1 := fun heq => h1' ⟨0, Fin.ext heq⟩
      have hlt := (τ.1.1 0).2; omega
    obtain ⟨σ, rfl⟩ := (face_hits_iff 0 0 F q τ).mpr h0'
    rw [faceRestrict_single_hit, faceRestrict_single_miss 0 1 F q _ (fun h => h1' ((face_hits_iff 0 1 F q _).mp h)),
      map_zero, add_zero, intChainMap_single, intChainMap_single]; rfl
  · have h1' : (1 : Fin 2) ∉ Set.range (fun u : Fin (q + 1) => τ.1.1 u) := by
      rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨j, hj⟩
      fin_cases j; exact (h0' hj).elim; exact hj
    obtain ⟨σ, rfl⟩ := (face_hits_iff 0 1 F q τ).mpr h1'
    rw [faceRestrict_single_miss 0 0 F q _ (fun h => h0' ((face_hits_iff 0 0 F q _).mp h)),
      faceRestrict_single_hit, map_zero, zero_add, intChainMap_single, intChainMap_single]; rfl

private def codim2Prod (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) :
    Δ[r] ⊗ F ⟶ (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) :=
  faceProd r 0 F ≫ faceToBoundaryProd (r + 1) j.succ F

private lemma codim2Prod_app_eq (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) (σ : (Δ[r] ⊗ F) _⦋m⦌) :
    (codim2Prod r j F).app (op ⦋m⦌) σ =
      (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m⦌) ((faceProd r j F).app (op ⦋m⦌) σ) :=
  Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun u => by
    change j.succ.succAbove ((0 : Fin (r + 2)).succAbove (σ.1 u)) =
      (0 : Fin (r + 3)).succAbove (j.succAbove (σ.1 u))
    simp only [Fin.succAbove_zero, Fin.succ_succAbove_succ]) rfl)

private lemma codim2Prod_δ (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) (k : Fin (m + 2))
    (σ' : (Δ[r] ⊗ F) _⦋m + 1⦌) :
    (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}).δ k ((codim2Prod r j F).app (op ⦋m + 1⦌) σ') =
      (codim2Prod r j F).app (op ⦋m⦌) ((Δ[r] ⊗ F).δ k σ') :=
  Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)

private lemma codim2Prod_inj (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) :
    Function.Injective ((codim2Prod r j F).app (op ⦋m⦌)) :=
  (faceToBoundaryProd_inj (r + 1) j.succ F m).comp (faceProd_inj r 0 F m)

private lemma succAbove_succ_zero (r : ℕ) (j : Fin (r + 2)) :
    j.succ.succAbove (0 : Fin (r + 2)) = 0 := by
  apply Fin.ext; simp [Fin.succAbove, Fin.lt_def]

private lemma codim2_hits_iff (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (τ : (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) _⦋m⦌) :
    (∃ σ : (Δ[r] ⊗ F) _⦋m⦌, (codim2Prod r j F).app (op ⦋m⦌) σ = τ) ↔
      (∃ σ₁, (faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m⦌) σ₁ = τ) ∧
      (∃ σ₀, (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m⦌) σ₀ = τ) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨(faceProd r 0 F).app (op ⦋m⦌) σ, rfl⟩,
      ⟨(faceProd r j F).app (op ⦋m⦌) σ, (codim2Prod_app_eq r j F m σ).symm⟩⟩
  · rintro ⟨⟨σ₁, rfl⟩, h0⟩
    have h0' : (0 : Fin (r + 2)) ∉ Set.range (fun a : Fin (m + 1) => σ₁.1 a) := fun ⟨a, ha⟩ =>
      (face_hits_iff (r + 1) 0 F m _).mp h0 ⟨a, by
        dsimp only at ha; change j.succ.succAbove (σ₁.1 a) = 0; rw [ha]; exact succAbove_succ_zero r j⟩
    have hne : ∀ a : Fin (m + 1), σ₁.1 a ≠ 0 := fun a ha => h0' ⟨a, ha⟩
    refine ⟨(SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      ⟨fun a => (Fin.exists_succAbove_eq (hne a)).choose, fun a b hab =>
        Fin.succAbove_le_succAbove_iff.mp (by
          rw [(Fin.exists_succAbove_eq (hne a)).choose_spec, (Fin.exists_succAbove_eq (hne b)).choose_spec]
          exact SSet.stdSimplex.monotone_apply σ₁.1 hab)⟩), σ₁.2),
      congrArg ((faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m⦌))
        (Prod.ext (SSet.stdSimplex.ext _ _ fun a => (Fin.exists_succAbove_eq (hne a)).choose_spec) rfl)⟩

private def codim2Restrict (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ) :
    IntChain (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) m →ₗ[ℤ] IntChain (Δ[r] ⊗ F) m :=
  Finsupp.lsum ℤ fun τ =>
    if h : ∃ σ : (Δ[r] ⊗ F) _⦋m⦌, (codim2Prod r j F).app (op ⦋m⦌) σ = τ then
      Finsupp.lsingle h.choose
    else 0

private lemma codim2_boundary_identity (r : ℕ) (j : Fin (r + 2)) (F : SSet.{0}) (m : ℕ)
    (a : IntChain (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) (m + 1))
    (σ : (Δ[r] ⊗ F) _⦋m⦌) (hσ : σ ∉ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋m⦌)) :
    intBoundary (Δ[r + 1] ⊗ F) m (faceRestrict (r + 1) j.succ F (m + 1) a) ((faceProd r 0 F).app (op ⦋m⦌) σ) +
      intBoundary (Δ[r + 1] ⊗ F) m (faceRestrict (r + 1) 0 F (m + 1) a) ((faceProd r j F).app (op ⦋m⦌) σ) =
    intBoundary (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) m a ((codim2Prod r j F).app (op ⦋m⦌) σ) +
      intBoundary (Δ[r] ⊗ F) m (codim2Restrict r j F (m + 1) a) σ := by
  have hsurj : ∀ u : Fin (r + 1), ∃ t : Fin (m + 1), σ.1 t = u := fun u => by
    by_contra h; push Not at h
    exact hσ ((SSet.mem_boundary_iff_notMem_range _).mpr ⟨u, fun ⟨t, ht⟩ => h t ht⟩)
  refine Finsupp.induction_linear a (by simp only [map_zero, Finsupp.zero_apply, add_zero])
    (fun x y hx hy => by simp only [map_add, Finsupp.add_apply]; omega) fun τ c => ?_
  rw [show Finsupp.single τ c = c • Finsupp.single τ (1 : ℤ) by simp [Finsupp.smul_single],
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    ← smul_add, ← smul_add]; congr 1
  set v : ℤ := intBoundary (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) m (Finsupp.single τ 1)
      ((codim2Prod r j F).app (op ⦋m⦌) σ)
  have hterm1 : intBoundary (Δ[r + 1] ⊗ F) m (faceRestrict (r + 1) j.succ F (m + 1) (Finsupp.single τ 1))
      ((faceProd r 0 F).app (op ⦋m⦌) σ) =
      if ∃ σ₁, (faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m + 1⦌) σ₁ = τ then v else 0 := by
    by_cases h1 : ∃ σ₁, (faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m + 1⦌) σ₁ = τ
    · rw [if_pos h1]; rcases h1 with ⟨σ₁, rfl⟩
      rw [faceRestrict_single_hit, intBoundary_single_apply]; dsimp only [v]; rw [intBoundary_single_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnat := faceToBoundaryProd_δ (r + 1) j.succ F m k σ₁
      split_ifs with h1' h2' h2'
      · rfl
      · exact absurd (hnat.trans (congrArg _ h1')) h2'
      · exact absurd (faceToBoundaryProd_inj (r + 1) j.succ F m (hnat.symm.trans h2')) h1'
      · rfl
    · rw [if_neg h1, faceRestrict_single_miss _ _ _ _ _ h1, map_zero, Finsupp.zero_apply]
  have hterm0 : intBoundary (Δ[r + 1] ⊗ F) m (faceRestrict (r + 1) 0 F (m + 1) (Finsupp.single τ 1))
      ((faceProd r j F).app (op ⦋m⦌) σ) =
      if ∃ σ₀, (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m + 1⦌) σ₀ = τ then v else 0 := by
    by_cases h0 : ∃ σ₀, (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m + 1⦌) σ₀ = τ
    · rw [if_pos h0]; rcases h0 with ⟨σ₀, rfl⟩
      rw [faceRestrict_single_hit, intBoundary_single_apply]; dsimp only [v]; rw [intBoundary_single_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnat := faceToBoundaryProd_δ (r + 1) 0 F m k σ₀
      have hcod := codim2Prod_app_eq r j F m σ
      split_ifs with h1' h2' h2'
      · rfl
      · exact absurd ((hnat.trans (congrArg _ h1')).trans hcod.symm) h2'
      · exact absurd (faceToBoundaryProd_inj (r + 1) 0 F m ((hnat.symm.trans h2').trans hcod)) h1'
      · rfl
    · rw [if_neg h0, faceRestrict_single_miss _ _ _ _ _ h0, map_zero, Finsupp.zero_apply]
  have hterm2 : intBoundary (Δ[r] ⊗ F) m (codim2Restrict r j F (m + 1) (Finsupp.single τ 1)) σ =
      if (∃ σ₁, (faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m + 1⦌) σ₁ = τ) ∧
         (∃ σ₀, (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m + 1⦌) σ₀ = τ) then v else 0 := by
    by_cases h2 : ∃ σ', (codim2Prod r j F).app (op ⦋m + 1⦌) σ' = τ
    · rw [if_pos ((codim2_hits_iff r j F (m + 1) τ).mp h2)]; rcases h2 with ⟨σ', rfl⟩
      have hsing : codim2Restrict r j F (m + 1) (Finsupp.single ((codim2Prod r j F).app (op ⦋m + 1⦌) σ') 1) =
          Finsupp.single σ' 1 := by
        simp only [codim2Restrict, Finsupp.lsum_single]
        have hex : ∃ σ'', (codim2Prod r j F).app (op ⦋m + 1⦌) σ'' = (codim2Prod r j F).app (op ⦋m + 1⦌) σ' := ⟨σ', rfl⟩
        rw [dif_pos hex]
        exact congrArg (fun x => Finsupp.single x (1 : ℤ)) (codim2Prod_inj r j F (m + 1) hex.choose_spec)
      rw [hsing, intBoundary_single_apply]; dsimp only [v]; rw [intBoundary_single_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hnat := codim2Prod_δ r j F m k σ'
      split_ifs with h1' h2' h2'
      · rfl
      · exact absurd (hnat.trans (congrArg _ h1')) h2'
      · exact absurd (codim2Prod_inj r j F m (hnat.symm.trans h2')) h1'
      · rfl
    · rw [if_neg (fun h => h2 ((codim2_hits_iff r j F (m + 1) τ).mpr h))]
      simp only [codim2Restrict, Finsupp.lsum_single, dif_neg h2, LinearMap.zero_apply,
        map_zero, Finsupp.zero_apply]
  rw [hterm1, hterm0, hterm2]
  by_cases h1 : ∃ σ₁, (faceToBoundaryProd (r + 1) j.succ F).app (op ⦋m + 1⦌) σ₁ = τ <;>
    by_cases h0 : ∃ σ₀, (faceToBoundaryProd (r + 1) 0 F).app (op ⦋m + 1⦌) σ₀ = τ
  · rw [if_pos h1, if_pos h0, if_pos ⟨h1, h0⟩]
  · rw [if_pos h1, if_neg h0, if_neg (fun h => h0 h.2), add_zero]
  · rw [if_neg h1, if_pos h0, if_neg (fun h => h1 h.1), zero_add, add_zero]
  · rw [if_neg h1, if_neg h0, if_neg (fun h => h1 h.1), add_zero, add_zero]; symm
    change intBoundary (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) m (Finsupp.single τ 1)
      ((codim2Prod r j F).app (op ⦋m⦌) σ) = 0
    rw [intBoundary_single_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]; intro heq
    have hhit1 : j.succ ∈ Set.range (fun t : Fin (m + 2) => τ.1.1 t) := by
      by_contra hni; exact h1 ((face_hits_iff (r + 1) j.succ F (m + 1) τ).mpr hni)
    have hhit0 : (0 : Fin (r + 3)) ∈ Set.range (fun t : Fin (m + 2) => τ.1.1 t) := by
      by_contra hni; exact h0 ((face_hits_iff (r + 1) 0 F (m + 1) τ).mpr hni)
    rcases (SSet.mem_boundary_iff_notMem_range _).mp τ.2 with ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h => hw (h ▸ hhit0)
    have hwj : w ≠ j.succ := fun h => hw (h ▸ hhit1)
    rcases Fin.exists_succAbove_eq hwj with ⟨w₁, rfl⟩
    have hw₁0 : w₁ ≠ 0 := fun h => hw0 (by rw [h]; exact succAbove_succ_zero r j)
    rcases Fin.exists_succAbove_eq hw₁0 with ⟨u, rfl⟩
    rcases hsurj u with ⟨t, ht⟩
    have hface := congrArg (fun x => x.1.1 t) heq
    have hval : τ.1.1 (k.succAbove t) = j.succ.succAbove ((0 : Fin (r + 2)).succAbove u) := by
      calc τ.1.1 (k.succAbove t) = ((prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}).δ k τ).1.1 t := rfl
        _ = ((codim2Prod r j F).app (op ⦋m⦌) σ).1.1 t := hface
        _ = j.succ.succAbove ((0 : Fin (r + 2)).succAbove (σ.1 t)) := rfl
        _ = j.succ.succAbove ((0 : Fin (r + 2)).succAbove u) := by rw [ht]
    exact hw ⟨k.succAbove t, hval⟩

private lemma simplexFaceProj_anticomm (r : ℕ) (j : Fin (r + 2)) (q : ℕ) (F : SSet.{0})
    (x : IntRelHomology (Δ[r + 2] ⊗ F) (prodSubcomplex (SSet.boundary (r + 2)) F) (q + (r + 2))) :
    simplexFaceProj r 0 q F (simplexFaceProj (r + 1) j.succ q F x) =
      -(simplexFaceProj r j q F (simplexFaceProj (r + 1) 0 q F x)) := by
  refine Quotient.inductionOn' x fun z => ?_
  rcases z.2 with ⟨a, ha⟩
  have habs : intBoundary (prodSubcomplex (SSet.boundary (r + 2)) F : SSet.{0}) (q + r) a = 0 :=
    boundary_lift_is_absCycle (q + r) z.1 a ha
  obtain ⟨hc1, hproj1⟩ := simplexFaceProj_eq_faceRestrict (r + 1) j.succ q F z a ha
  obtain ⟨hc0, hproj0⟩ := simplexFaceProj_eq_faceRestrict (r + 1) 0 q F z a ha
  rcases hc1 with ⟨a₁, ha₁⟩
  rcases hc0 with ⟨a₀, ha₀⟩
  obtain ⟨hd1, hproj10⟩ := simplexFaceProj_eq_faceRestrict r 0 q F ⟨_, ⟨a₁, ha₁⟩⟩ a₁ ha₁
  obtain ⟨hd0, hproj0j⟩ := simplexFaceProj_eq_faceRestrict r j q F ⟨_, ⟨a₀, ha₀⟩⟩ a₀ ha₀
  change simplexFaceProj r 0 q F (simplexFaceProj (r + 1) j.succ q F (intRelHomologyMk _ _ _ z)) =
    -(simplexFaceProj r j q F (simplexFaceProj (r + 1) 0 q F (intRelHomologyMk _ _ _ z)))
  rw [hproj1, hproj0, hproj10, hproj0j, eq_neg_iff_add_eq_zero, ← map_add]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  have hdiff_mem : (faceRestrict r 0 F (q + r) a₁ + faceRestrict r j F (q + r) a₀) -
      intBoundary (Δ[r] ⊗ F) (q + r) (codim2Restrict r j F (q + r + 1) a) ∈
      intSubcomplexChains (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r) := by
    refine mem_intSubcomplexChains_of_vanish _ (q + r) _ fun σ hσ => ?_
    rw [Finsupp.sub_apply, Finsupp.add_apply, faceRestrict_apply, faceRestrict_apply]
    have hev1 : a₁ ((faceToBoundaryProd r 0 F).app (op ⦋q + r⦌) σ) =
        intBoundary (Δ[r + 1] ⊗ F) (q + r) (faceRestrict (r + 1) j.succ F (q + r + 1) a)
          ((faceProd r 0 F).app (op ⦋q + r⦌) σ) := by
      have := congrArg (fun f : IntChain (Δ[r + 1] ⊗ F) (q + r) => f ((faceProd r 0 F).app (op ⦋q + r⦌) σ)) ha₁
      change (Finsupp.mapDomain ((prodSubcomplex (SSet.boundary (r + 1)) F).ι.app (op ⦋q + r⦌)) a₁)
        (((prodSubcomplex (SSet.boundary (r + 1)) F).ι.app (op ⦋q + r⦌)) ((faceToBoundaryProd r 0 F).app (op ⦋q + r⦌) σ)) = _ at this
      rwa [Finsupp.mapDomain_apply (subcomplex_ι_inj _ (q + r))] at this
    have hev0 : a₀ ((faceToBoundaryProd r j F).app (op ⦋q + r⦌) σ) =
        intBoundary (Δ[r + 1] ⊗ F) (q + r) (faceRestrict (r + 1) 0 F (q + r + 1) a)
          ((faceProd r j F).app (op ⦋q + r⦌) σ) := by
      have := congrArg (fun f : IntChain (Δ[r + 1] ⊗ F) (q + r) => f ((faceProd r j F).app (op ⦋q + r⦌) σ)) ha₀
      change (Finsupp.mapDomain ((prodSubcomplex (SSet.boundary (r + 1)) F).ι.app (op ⦋q + r⦌)) a₀)
        (((prodSubcomplex (SSet.boundary (r + 1)) F).ι.app (op ⦋q + r⦌)) ((faceToBoundaryProd r j F).app (op ⦋q + r⦌) σ)) = _ at this
      rwa [Finsupp.mapDomain_apply (subcomplex_ι_inj _ (q + r))] at this
    rw [hev1, hev0, codim2_boundary_identity r j F (q + r) a σ hσ, habs, Finsupp.zero_apply, zero_add, sub_self]
  rcases hdiff_mem with ⟨b, hb⟩
  have hsum : faceRestrict r 0 F (q + r) a₁ + faceRestrict r j F (q + r) a₀ =
      intBoundary (Δ[r] ⊗ F) (q + r) (codim2Restrict r j F (q + r + 1) a) +
      intChainMap (prodSubcomplex (SSet.boundary r) F).ι (q + r) b := by
    rw [hb]; abel
  have hmem := Submodule.add_mem (intRelBoundaries (Δ[r] ⊗ F) (prodSubcomplex (SSet.boundary r) F) (q + r))
    (Submodule.mem_sup_left ⟨codim2Restrict r j F (q + r + 1) a, rfl⟩)
    (Submodule.mem_sup_right ⟨b, rfl⟩)
  convert hmem using 1; exact Subtype.ext hsum

/-! ### 3. Main Face-Boundary Sign Formula -/

/-- **Face-boundary sign law:** under `simplexRelSuspEquiv`, the `i`-th face-boundary projection
acts as multiplication by `(-1)^i`. -/
theorem simplexFaceProj_eq_sign (r : ℕ) (i : Fin (r + 2)) (q : ℕ) (F : SSet.{0})
    (x : IntRelHomology (Δ[r + 1] ⊗ F) (prodSubcomplex (SSet.boundary (r + 1)) F) (q + (r + 1))) :
    simplexRelSuspEquiv r q F (simplexFaceProj r i q F x) =
      ((-1 : ℤ) ^ (i : ℕ)) • simplexRelSuspEquiv (r + 1) q F x := by
  induction r with
  | zero =>
    fin_cases i
    · simp only [pow_zero, one_smul]; rfl
    · change simplexRelSuspEquiv 0 q F (simplexFaceProj 0 1 q F x) =
        ((-1 : ℤ) ^ 1) • simplexRelSuspEquiv 0 q F (simplexFaceProj 0 0 q F x)
      rw [pow_one, neg_one_smul]
      exact eq_neg_of_add_eq_zero_right (simplexFaceProj_zero_sum q F x)
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, one_smul]; rfl
    · rw [simplexRelSuspEquiv_succ, simplexFaceProj_anticomm r j q F x, map_neg,
        ih j (simplexFaceProj (r + 1) 0 q F x), ← simplexRelSuspEquiv_succ]
      simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul]; rfl

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre
