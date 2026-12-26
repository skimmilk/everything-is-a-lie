/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2KunnethMV

/-!
# Gluing and Homeomorphism Transport for Compactly Supported Mod-2 Künneth

Building on Mayer–Vietoris gluing (`Mod2KunnethMV`), this module establishes the formal
bootstrap properties of `kunnethCompactMap`:
- `kunnethCompactMap_empty_bijective`: bijectivity on the empty open set;
- `kunnethCompactMap_biUnion_bijective`: finite-union induction;
- `kunnethCompactMap_directedUnion_bijective`: directed-union colimit preservation;
- `compactCohomologyEquivOfHomeo` and `kunnethCompactMap_bijective_of_openHomeomorph`:
  invariance under homeomorphisms `↥U ≃ₜ ↥V`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.Kunneth

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators TensorProduct

section FormalProperties

variable {M : Type} [TopologicalSpace M]

private lemma compactCohomology_empty_subsingleton (k : ℕ) :
    Subsingleton (CompactCohomology (∅ : Set M) k) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of (∅ : Set M) k x
  obtain ⟨L, β, rfl⟩ := compactCohomology_exists_of (∅ : Set M) k y
  have hsub : ∀ C : CompactIn (∅ : Set M), Subsingleton (topRelCohomology ↥(∅ : Set M) (uCompl ∅ C) k) := fun C =>
    ⟨fun u v => Quotient.inductionOn₂' u v fun a b => congrArg (relCohomologyMk _ _ k)
      (Subtype.ext (funext fun σ => False.elim ((((TopCat.of ↥(∅ : Set M)).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexZeroVertex k)).2)))⟩
  rw [(hsub K).elim α 0, (hsub L).elim β 0, map_zero, map_zero]

lemma kunnethCompactMap_empty_bijective {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (n : ℕ) :
    Function.Bijective (kunnethCompactMap (∅ : Set M) Y n) := by
  have hDom : Subsingleton (KunnethCompactDomain (∅ : Set M) Y n) := by
    refine ⟨fun f g => funext fun i => ?_⟩
    have hsub := compactCohomology_empty_subsingleton (M := M) i.val
    have h0 : ∀ w : CompactCohomology (∅ : Set M) i.val ⊗[ZMod 2] topCohomology Y (n - i.val), w = 0 := fun w =>
      TensorProduct.induction_on w rfl (fun a b => by rw [hsub.elim a 0, TensorProduct.zero_tmul])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [h0 (f i), h0 (g i)]
  have hCod : Subsingleton (CompactCohomology ((∅ : Set M) ×ˢ (Set.univ : Set Y)) n) := by
    have heq : (∅ : Set M) ×ˢ (Set.univ : Set Y) = (∅ : Set (M × Y)) := Set.empty_prod
    exact (compactCohomologyCastSet heq n).toEquiv.subsingleton_congr.mpr
      (compactCohomology_empty_subsingleton (M := M × Y) n)
  exact ⟨fun a b _ => hDom.elim a b, fun y => ⟨0, hCod.elim _ y⟩⟩

lemma kunnethCompactMap_bijective_of_eq {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    {U V : Set M} (hUV : U = V) (n : ℕ)
    (hU : Function.Bijective (kunnethCompactMap U Y n)) :
    Function.Bijective (kunnethCompactMap V Y n) := by
  subst hUV; exact hU

theorem kunnethCompactMap_biUnion_bijective [T2Space M] [LocallyCompactSpace M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    ∀ (c : ℕ) {ι : Type*} [DecidableEq ι] (s : Finset ι) (_hs : s.card = c)
      (U : ι → Set M) (_hU : ∀ i ∈ s, IsOpen (U i))
      (_hInter : ∀ (t : Finset ι) (_ht : t ⊆ s), t.Nonempty →
        ∀ k, Function.Bijective (kunnethCompactMap (⋂ i ∈ t, U i) Y k)) (k : ℕ),
      Function.Bijective (kunnethCompactMap (⋃ i ∈ s, U i) Y k) := by
  intro c; induction c with
  | zero =>
    intro ι _ s hs U _ _ k
    have hemp : s = ∅ := Finset.card_eq_zero.mp hs
    exact kunnethCompactMap_bijective_of_eq (by simp [hemp]) k (kunnethCompactMap_empty_bijective k)
  | succ m ih =>
    intro ι _ s hs U hU hInter k
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let s' := s.erase a
    have hs' : s'.card = m := by rw [Finset.card_erase_of_mem ha, hs]; omega
    have hs'sub : s' ⊆ s := Finset.erase_subset a s
    have hUs' : ∀ i ∈ s', IsOpen (U i) := fun i hi => hU i (hs'sub hi)
    have hD_a : ∀ j, Function.Bijective (kunnethCompactMap (U a) Y j) := fun j =>
      kunnethCompactMap_bijective_of_eq (by simp : (⋂ i ∈ ({a} : Finset ι), U i) = U a) j
        (hInter {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a) j)
    have hD_s' : ∀ j, Function.Bijective (kunnethCompactMap (⋃ i ∈ s', U i) Y j) := fun j =>
      ih s' hs' U hUs' (fun t ht htn j' => hInter t (ht.trans hs'sub) htn j') j
    have hD_inter : ∀ j, Function.Bijective (kunnethCompactMap (U a ∩ ⋃ i ∈ s', U i) Y j) := fun j => by
      have hEq : (⋃ i ∈ s', (U a ∩ U i)) = U a ∩ ⋃ i ∈ s', U i := by ext x; simp [Set.mem_iUnion, exists_and_left]
      refine kunnethCompactMap_bijective_of_eq hEq j (ih s' hs' (fun i => U a ∩ U i)
        (fun i hi => (hU a ha).inter (hUs' i hi)) (fun t ht htn j' => ?_) j)
      have hEqT : (⋂ i ∈ insert a t, U i) = ⋂ i ∈ t, (U a ∩ U i) := by
        ext x; simp only [Set.mem_iInter, Finset.mem_insert]
        exact ⟨fun h i hi => ⟨h a (Or.inl rfl), h i (Or.inr hi)⟩,
          fun h i hi => hi.elim (fun r => by subst r; rcases htn with ⟨b, hb⟩; exact (h b hb).1) (fun hi' => (h i hi').2)⟩
      exact kunnethCompactMap_bijective_of_eq hEqT j'
        (hInter (insert a t) (Finset.insert_subset_iff.mpr ⟨ha, ht.trans hs'sub⟩) (Finset.insert_nonempty a t) j')
    have hEqU : (U a ∪ ⋃ i ∈ s', U i) = ⋃ i ∈ s, U i := by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, s', Finset.mem_erase]
      refine ⟨fun h => h.elim (fun hx => ⟨a, ha, hx⟩) (fun ⟨i, ⟨_, hi⟩, hxi⟩ => ⟨i, hi, hxi⟩),
        fun ⟨i, hi, hxi⟩ => ?_⟩
      by_cases hia : i = a
      · subst hia; exact Or.inl hxi
      · exact Or.inr ⟨i, ⟨hia, hi⟩, hxi⟩
    exact kunnethCompactMap_bijective_of_eq hEqU k
      (kunnethCompactMap_union_bijective (hU a ha) (isOpen_biUnion hUs') hD_a hD_s' hD_inter k)

private lemma compact_subset_directed_open {ι : Type*} [Nonempty ι] {U : ι → Set M}
    (hOpen : ∀ i, IsOpen (U i)) (hDir : Directed (· ⊆ ·) U) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ ⋃ i, U i) : ∃ i, K ⊆ U i := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hOpen hKU
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hfin : ∀ s : Finset ι, ∃ i, ∀ j ∈ s, U j ⊆ U i := fun s =>
    Finset.induction_on s ⟨i₀, fun _ h => (Finset.notMem_empty _ h).elim⟩ fun a s' _ ⟨b, hb⟩ => by
      obtain ⟨c, hac, hbc⟩ := hDir a b
      exact ⟨c, fun j hj => (Finset.mem_insert.mp hj).elim (fun r => r ▸ hac) (fun h' => (hb j h').trans hbc)⟩
  obtain ⟨i, hi⟩ := hfin t
  exact ⟨i, ht.trans (Set.iUnion₂_subset fun j hj => hi j hj)⟩

private def domPush [T2Space M] {Y : Type} [TopologicalSpace Y] {W₁ W₂ : Set M}
    (h1 : IsOpen W₁) (h12 : W₁ ⊆ W₂) (n : ℕ) :
    KunnethCompactDomain W₁ Y n →ₗ[ZMod 2] KunnethCompactDomain W₂ Y n :=
  LinearMap.pi fun i : Fin (n + 1) =>
    ((compactCohomologyPush h1 h12 i.val).rTensor (topCohomology Y (n - i.val))).comp (LinearMap.proj i)

private lemma domPush_comp [T2Space M] {Y : Type} [TopologicalSpace Y] {W₁ W₂ W₃ : Set M}
    (h1 : IsOpen W₁) (h2 : IsOpen W₂) (h12 : W₁ ⊆ W₂) (h23 : W₂ ⊆ W₃) (n : ℕ)
    (x : KunnethCompactDomain W₁ Y n) :
    domPush h2 h23 n (domPush h1 h12 n x) = domPush h1 (h12.trans h23) n x := by
  funext i; change (compactCohomologyPush h2 h23 i.val).rTensor _ ((compactCohomologyPush h1 h12 i.val).rTensor _ (x i)) = _
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  exact congrArg (fun f => LinearMap.rTensor (topCohomology Y (n - i.val)) f (x i))
    (LinearMap.ext fun z => compactCohomologyPush_comp h1 h2 h12 h23 i.val z)

private lemma kunnethCompactMap_domPush [T2Space M] {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {W₁ W₂ : Set M} (h1 : IsOpen W₁) (h12 : W₁ ⊆ W₂) (n : ℕ) (x : KunnethCompactDomain W₁ Y n) :
    kunnethCompactMap W₂ Y n (domPush h1 h12 n x) =
      compactCohomologyPush (h1.prod isOpen_univ) (Set.prod_mono h12 Set.Subset.rfl) n
        (kunnethCompactMap W₁ Y n x) := by
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : CompactCohomology (W₁ ×ˢ (Set.univ : Set Y)) k),
      compactCohomologyPush (h1.prod isOpen_univ) (Set.prod_mono h12 Set.Subset.rfl) l (compactCohomologyCast hk z) =
        compactCohomologyCast hk (compactCohomologyPush (h1.prod isOpen_univ) (Set.prod_mono h12 Set.Subset.rfl) k z) := by
    rintro _ _ rfl _; rfl
  change ∑ i : Fin (n + 1), compactCohomologyCast _ (TensorProduct.lift (compactCrossProd W₂ Y)
      ((compactCohomologyPush h1 h12 i.val).rTensor _ (x i))) =
    compactCohomologyPush (h1.prod isOpen_univ) (Set.prod_mono h12 Set.Subset.rfl) n
      (∑ i : Fin (n + 1), compactCohomologyCast _ (TensorProduct.lift (compactCrossProd W₁ Y) (x i)))
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcast]; congr 1
  exact TensorProduct.induction_on (x i) (by simp)
    (fun a b => by rw [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]; exact compactCrossProd_push h1 h12 a b)
    (fun _ _ h1' h2' => by simp [map_add, h1', h2'])

theorem kunnethCompactMap_directedUnion_bijective [T2Space M]
    {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {ι : Type*} [Nonempty ι] {U : ι → Set M}
    (hOpen : ∀ i, IsOpen (U i)) (hDir : Directed (· ⊆ ·) U) (n : ℕ)
    (hb : ∀ i, Function.Bijective (kunnethCompactMap (U i) Y n)) :
    Function.Bijective (kunnethCompactMap (⋃ i, U i) Y n) := by
  classical
  let W : Set M := ⋃ i, U i
  have hsub : ∀ i, U i ⊆ W := fun i => Set.subset_iUnion U i
  have hW_lift_comp : ∀ (k : ℕ) (a : CompactCohomology W k), ∃ i a₀, compactCohomologyPush (hOpen i) (hsub i) k a₀ = a := by
    intro k a; obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of W k a
    obtain ⟨i, hi⟩ := compact_subset_directed_open hOpen hDir K.2.1 K.2.2
    let Ki : CompactIn (U i) := ⟨K.1, K.2.1, hi⟩
    refine ⟨i, compactCohomologyOf (U i) k Ki (openInclRelCohomologyEquiv (hOpen i) (hsub i) Ki k α), ?_⟩
    rw [compactCohomologyPush_of, LinearEquiv.symm_apply_apply]
  have hW_lift_tens : ∀ (p q : ℕ) (w : CompactCohomology W p ⊗[ZMod 2] topCohomology Y q),
      ∃ i w₀, (compactCohomologyPush (hOpen i) (hsub i) p).rTensor _ w₀ = w := by
    intro p q w; refine TensorProduct.induction_on w ?_ (fun a b => ?_) (fun _ _ ⟨i₁, w₁, h1⟩ ⟨i₂, w₂, h2⟩ => ?_)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›; exact ⟨i₀, 0, map_zero _⟩
    · obtain ⟨i, a₀, rfl⟩ := hW_lift_comp p a
      exact ⟨i, a₀ ⊗ₜ[ZMod 2] b, by rw [LinearMap.rTensor_tmul]⟩
    · obtain ⟨i₃, hi₁, hi₂⟩ := hDir i₁ i₂
      refine ⟨i₃, (compactCohomologyPush (hOpen i₁) hi₁ p).rTensor _ w₁ +
          (compactCohomologyPush (hOpen i₂) hi₂ p).rTensor _ w₂, ?_⟩
      rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
      have hc1 : (compactCohomologyPush (hOpen i₃) (hsub i₃) p).comp (compactCohomologyPush (hOpen i₁) hi₁ p) =
          compactCohomologyPush (hOpen i₁) (hsub i₁) p := LinearMap.ext fun z => compactCohomologyPush_comp (hOpen i₁) (hOpen i₃) hi₁ (hsub i₃) p z
      have hc2 : (compactCohomologyPush (hOpen i₃) (hsub i₃) p).comp (compactCohomologyPush (hOpen i₂) hi₂ p) =
          compactCohomologyPush (hOpen i₂) (hsub i₂) p := LinearMap.ext fun z => compactCohomologyPush_comp (hOpen i₂) (hOpen i₃) hi₂ (hsub i₃) p z
      rw [hc1, hc2, h1, h2]
  have hW_lift_dom : ∀ x : KunnethCompactDomain W Y n, ∃ i x₀, domPush (hOpen i) (hsub i) n x₀ = x := by
    intro x
    have hcoord : ∀ p : Fin (n + 1), ∃ i w₀, (compactCohomologyPush (hOpen i) (hsub i) p.val).rTensor _ w₀ = x p :=
      fun p => hW_lift_tens p.val (n - p.val) (x p)
    choose idx w0 hw0 using hcoord
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hbd : ∀ s : Finset (Fin (n + 1)), ∃ j, ∀ p ∈ s, U (idx p) ⊆ U j := fun s =>
      Finset.induction_on s ⟨i₀, fun _ h => (Finset.notMem_empty _ h).elim⟩ fun a s' _ ⟨b, hb⟩ => by
        obtain ⟨c, hac, hbc⟩ := hDir (idx a) b
        exact ⟨c, fun p hp => (Finset.mem_insert.mp hp).elim (fun r => r ▸ hac) (fun h' => (hb p h').trans hbc)⟩
    obtain ⟨j, hj⟩ := hbd Finset.univ
    refine ⟨j, fun p => (compactCohomologyPush (hOpen (idx p)) (hj p (Finset.mem_univ p)) p.val).rTensor _ (w0 p), funext fun p => ?_⟩
    change (compactCohomologyPush (hOpen j) (hsub j) p.val).rTensor _
      ((compactCohomologyPush (hOpen (idx p)) (hj p (Finset.mem_univ p)) p.val).rTensor _ (w0 p)) = x p
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    have hc : (compactCohomologyPush (hOpen j) (hsub j) p.val).comp
        (compactCohomologyPush (hOpen (idx p)) (hj p (Finset.mem_univ p)) p.val) =
        compactCohomologyPush (hOpen (idx p)) (hsub (idx p)) p.val :=
      LinearMap.ext fun z => compactCohomologyPush_comp (hOpen (idx p)) (hOpen j) (hj p (Finset.mem_univ p)) (hsub j) p.val z
    rw [hc, hw0 p]
  refine ⟨fun x₁ x₂ h12 => ?_, fun y => ?_⟩
  · have hsum : x₁ + x₂ = 0 := by
      have hk0 : kunnethCompactMap W Y n (x₁ + x₂) = 0 := by
        rw [map_add, h12]
        have := congrArg (· • kunnethCompactMap W Y n x₂) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this
      obtain ⟨i, x₀, hx₀⟩ := hW_lift_dom (x₁ + x₂)
      rw [← hx₀, kunnethCompactMap_domPush] at hk0
      obtain ⟨C₀, α₀, hC₀⟩ := compactCohomology_exists_of (U i ×ˢ (Set.univ : Set Y)) n (kunnethCompactMap (U i) Y n x₀)
      rw [hC₀, compactCohomologyPush_of, compactCohomologyOf_eq_zero_iff] at hk0
      obtain ⟨C₁, hC01, hres0⟩ := hk0
      have hK1 : IsCompact (Prod.fst '' C₁.1) := C₁.2.1.image continuous_fst
      have hK1sub : Prod.fst '' C₁.1 ⊆ W := by rintro _ ⟨p, hp, rfl⟩; exact (C₁.2.2 hp).1
      obtain ⟨j₁, hj₁⟩ := compact_subset_directed_open hOpen hDir hK1 hK1sub
      obtain ⟨j, hij, hj1j⟩ := hDir i j₁
      let Cj : CompactIn (U j ×ˢ (Set.univ : Set Y)) := ⟨C₁.1, C₁.2.1, fun p hp => ⟨hj1j (hj₁ ⟨p, hp, rfl⟩), trivial⟩⟩
      have h0j : compactCohomologyPush ((hOpen i).prod isOpen_univ) (Set.prod_mono hij Set.Subset.rfl) n
          (kunnethCompactMap (U i) Y n x₀) = 0 := by
        rw [hC₀, compactCohomologyPush_of, compactCohomologyOf_eq_zero_iff]
        refine ⟨Cj, hC01, ?_⟩
        apply (openInclRelCohomologyEquiv ((hOpen j).prod isOpen_univ) (Set.prod_mono (hsub j) Set.Subset.rfl) Cj n).symm.injective
        rw [map_zero, openInclRelCohomologyEquiv_symm_res, ← hres0]
        congr 1
        apply (openInclRelCohomologyEquiv ((hOpen i).prod isOpen_univ) (Set.prod_mono (hsub i) Set.Subset.rfl) C₀ n).injective
        rw [LinearEquiv.apply_symm_apply, openInclRelCohomologyEquiv_comp ((hOpen i).prod isOpen_univ) ((hOpen j).prod isOpen_univ)
          (Set.prod_mono hij Set.Subset.rfl) (Set.prod_mono (hsub j) Set.Subset.rfl),
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [← kunnethCompactMap_domPush (hOpen i) hij] at h0j
      have hdom0 : domPush (hOpen i) hij n x₀ = 0 := (hb j).1 (h0j.trans (map_zero _).symm)
      rw [← hx₀, ← domPush_comp (hOpen i) (hOpen j) hij (hsub j), hdom0, map_zero]
    have hself : x₂ + x₂ = 0 := by
      have := congrArg (· • x₂) (show (1 : ZMod 2) + 1 = 0 by decide); simpa [add_smul] using this
    calc x₁ = x₁ + (x₂ + x₂) := by rw [hself, add_zero]
      _ = (x₁ + x₂) + x₂ := (add_assoc x₁ x₂ x₂).symm
      _ = x₂ := by rw [hsum, zero_add]
  · obtain ⟨C, β, rfl⟩ := compactCohomology_exists_of (W ×ˢ (Set.univ : Set Y)) n y
    have hK : IsCompact (Prod.fst '' C.1) := C.2.1.image continuous_fst
    have hKsub : Prod.fst '' C.1 ⊆ W := by rintro _ ⟨p, hp, rfl⟩; exact (C.2.2 hp).1
    obtain ⟨i, hi⟩ := compact_subset_directed_open hOpen hDir hK hKsub
    let Ci : CompactIn (U i ×ˢ (Set.univ : Set Y)) := ⟨C.1, C.2.1, fun p hp => ⟨hi ⟨p, hp, rfl⟩, trivial⟩⟩
    let βi := openInclRelCohomologyEquiv ((hOpen i).prod isOpen_univ) (Set.prod_mono (hsub i) Set.Subset.rfl) Ci n β
    obtain ⟨x₀, hx₀⟩ := (hb i).2 (compactCohomologyOf (U i ×ˢ (Set.univ : Set Y)) n Ci βi)
    refine ⟨domPush (hOpen i) (hsub i) n x₀, ?_⟩
    rw [kunnethCompactMap_domPush, hx₀, compactCohomologyPush_of, LinearEquiv.symm_apply_apply]

/-- Image of a compact subset of `U` along a homeomorphism `φ : ↥U ≃ₜ ↥V`. -/
def mapCompactHomeo {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (K : CompactIn U) : CompactIn V :=
  ⟨Subtype.val '' (φ '' (Subtype.val ⁻¹' K.1)),
    (((Topology.IsInducing.subtypeVal.isCompact_iff.mpr (by
        rw [Set.image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using K.2.2)]; exact K.2.1)).image
      φ.continuous).image continuous_subtype_val),
    by rintro _ ⟨v, _, rfl⟩; exact v.2⟩

private lemma uCompl_mapCompactHomeo {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (K : CompactIn U) (u : ↥U) :
    u ∈ uCompl U K ↔ φ u ∈ uCompl V (mapCompactHomeo φ K) := by
  simp only [uCompl, Set.mem_preimage, Set.mem_compl_iff, mapCompactHomeo, Set.mem_image,
    Subtype.val_injective.eq_iff, exists_eq_right, φ.injective.eq_iff]

private lemma mapCompactHomeo_symm {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (K : CompactIn U) :
    mapCompactHomeo φ.symm (mapCompactHomeo φ K) = K := by
  apply Subtype.ext; ext x; simp only [mapCompactHomeo, Set.mem_image, Set.mem_preimage]
  refine ⟨fun ⟨u, ⟨v, ⟨w, ⟨z, hz, hzw⟩, hvw⟩, hvu⟩, hx⟩ => ?_,
    fun hx => ⟨⟨x, K.2.2 hx⟩, ⟨φ ⟨x, K.2.2 hx⟩, ⟨φ ⟨x, K.2.2 hx⟩, ⟨⟨x, K.2.2 hx⟩, hx, rfl⟩, rfl⟩, φ.symm_apply_apply _⟩, rfl⟩⟩
  have hvw' : v = φ z := Subtype.ext (by rw [← hvw, hzw])
  rw [hvw', φ.symm_apply_apply] at hvu; rw [← hx, ← hvu]; exact hz

/-- Pullback of compactly supported cohomology along a homeomorphism `φ : ↥U ≃ₜ ↥V`. -/
def compactCohomologyPullHomeo {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (k : ℕ) :
    CompactCohomology V k →ₗ[ZMod 2] CompactCohomology U k :=
  Module.DirectLimit.lift (ZMod 2) (CompactIn V)
    (fun L => topRelCohomology ↥V (uCompl V L) k) (compactRes V k)
    (fun L => (compactCohomologyOf U k (mapCompactHomeo φ.symm L)).comp
      (topRelCohomologyMap ⟨φ, φ.continuous⟩ (fun u hu => (uCompl_mapCompactHomeo φ.symm L (φ u)).mpr (by simpa using hu)) k))
    (fun L₁ L₂ hL α => by
      have hm : mapCompactHomeo φ.symm L₁ ≤ mapCompactHomeo φ.symm L₂ := by
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨φ.symm v, ⟨v, hL hv, rfl⟩, rfl⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← compactCohomologyOf_res hm]
      congr 1; exact Quotient.inductionOn' α fun a => congrArg (relCohomologyMk _ _ k) (Subtype.ext rfl))

lemma compactCohomologyPullHomeo_of {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (k : ℕ) (L : CompactIn V)
    (α : topRelCohomology ↥V (uCompl V L) k) :
    compactCohomologyPullHomeo φ k (compactCohomologyOf V k L α) =
      compactCohomologyOf U k (mapCompactHomeo φ.symm L)
        (topRelCohomologyMap ⟨φ, φ.continuous⟩
          (fun u hu => (uCompl_mapCompactHomeo φ.symm L (φ u)).mpr (by simpa using hu)) k α) :=
  Module.DirectLimit.lift_of _ _ _

private lemma compactCohomologyPullHomeo_comp_symm {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (k : ℕ) (z : CompactCohomology U k) :
    compactCohomologyPullHomeo φ k (compactCohomologyPullHomeo φ.symm k z) = z := by
  obtain ⟨K, α, rfl⟩ := compactCohomology_exists_of U k z
  have hK : mapCompactHomeo φ.symm (mapCompactHomeo φ.symm.symm K) = K := by
    simpa [Homeomorph.symm_symm] using mapCompactHomeo_symm φ K
  rw [compactCohomologyPullHomeo_of, compactCohomologyPullHomeo_of,
    ← compactCohomologyOf_res (K₂ := K) (le_of_eq hK)]
  congr 1; refine Quotient.inductionOn' α fun a => congrArg (relCohomologyMk _ _ k) (Subtype.ext (funext fun σ =>
    congrArg a.1 (((TopCat.of ↥U).toSSetObjEquiv _).injective (by ext t; exact congrArg Subtype.val (φ.symm_apply_apply _)))))

/-- Linear equivalence on `CompactCohomology` induced by a homeomorphism `φ : ↥U ≃ₜ ↥V`. -/
def compactCohomologyEquivOfHomeo {M₁ M₂ : Type} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (k : ℕ) :
    CompactCohomology V k ≃ₗ[ZMod 2] CompactCohomology U k :=
  LinearEquiv.ofLinearMap (compactCohomologyPullHomeo φ k) (compactCohomologyPullHomeo φ.symm k)
    (LinearMap.ext (compactCohomologyPullHomeo_comp_symm φ k))
    (LinearMap.ext (compactCohomologyPullHomeo_comp_symm φ.symm k))

theorem kunnethCompactMap_bijective_of_openHomeomorph {M₁ M₂ Y : Type}
    [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y] [CompactSpace Y]
    {U : Set M₁} {V : Set M₂} (φ : ↥U ≃ₜ ↥V) (n : ℕ)
    (hV : Function.Bijective (kunnethCompactMap V Y n)) :
    Function.Bijective (kunnethCompactMap U Y n) := by
  let φY : ↥(U ×ˢ (Set.univ : Set Y)) ≃ₜ ↥(V ×ˢ (Set.univ : Set Y)) :=
    { toFun := fun p => ⟨((φ ⟨p.1.1, p.2.1⟩).1, p.1.2), ⟨(φ ⟨p.1.1, p.2.1⟩).2, trivial⟩⟩
      invFun := fun q => ⟨((φ.symm ⟨q.1.1, q.2.1⟩).1, q.1.2), ⟨(φ.symm ⟨q.1.1, q.2.1⟩).2, trivial⟩⟩
      left_inv := fun ⟨⟨u, y⟩, hu⟩ => Subtype.ext (Prod.ext (congrArg Subtype.val (φ.symm_apply_apply ⟨u, hu.1⟩)) rfl)
      right_inv := fun ⟨⟨v, y⟩, hv⟩ => Subtype.ext (Prod.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨v, hv.1⟩)) rfl)
      continuous_toFun := ((continuous_subtype_val.comp (φ.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp (φ.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _))).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _ }
  let eDom : KunnethCompactDomain V Y n ≃ₗ[ZMod 2] KunnethCompactDomain U Y n :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.rTensor (topCohomology Y (n - i.val)) (compactCohomologyEquivOfHomeo φ i.val)
  let eCod : CompactCohomology (V ×ˢ (Set.univ : Set Y)) n ≃ₗ[ZMod 2] CompactCohomology (U ×ˢ (Set.univ : Set Y)) n :=
    compactCohomologyEquivOfHomeo φY n
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : CompactCohomology (V ×ˢ (Set.univ : Set Y)) k),
      compactCohomologyPullHomeo φY l (compactCohomologyCast hk z) =
        compactCohomologyCast hk (compactCohomologyPullHomeo φY k z) := by rintro _ _ rfl _; rfl
  have hcross : ∀ {p q : ℕ} (a : CompactCohomology V p) (b : topCohomology Y q),
      compactCohomologyPullHomeo φY (p + q) (compactCrossProd V Y a b) =
        compactCrossProd U Y (compactCohomologyPullHomeo φ p a) b := by
    intro p q a b; obtain ⟨L, α, rfl⟩ := compactCohomology_exists_of V p a
    have hK : mapCompactHomeo φY.symm (compactProd L) = compactProd (mapCompactHomeo φ.symm L) := by
      apply Subtype.ext; ext ⟨u, y⟩; simp only [mapCompactHomeo, compactProd, Set.mem_image, Set.mem_preimage, Set.mem_prod,
        Set.mem_univ, and_true]
      refine ⟨fun ⟨p', ⟨q', hq', hpq'⟩, hp'u⟩ => ?_, fun ⟨u', ⟨v, hv, huv⟩, hu'u⟩ => ?_⟩
      · refine ⟨⟨p'.1.1, p'.2.1⟩, ⟨⟨q'.1.1, q'.2.1⟩, hq', ?_⟩, congrArg Prod.fst hp'u⟩
        exact Subtype.ext (congrArg (fun z : ↥(U ×ˢ (Set.univ : Set Y)) => z.1.1) hpq')
      · refine ⟨⟨(u'.1, y), ⟨u'.2, trivial⟩⟩, ⟨⟨(v.1, y), ⟨v.2, trivial⟩⟩, hv, ?_⟩, Prod.ext hu'u rfl⟩
        exact Subtype.ext (Prod.ext (congrArg Subtype.val huv) rfl)
    rw [compactCrossProd_of, compactCohomologyPullHomeo_of, compactCohomologyPullHomeo_of, compactCrossProd_of,
      ← compactCohomologyOf_res (K₂ := compactProd (mapCompactHomeo φ.symm L)) (le_of_eq hK)]
    congr 1; dsimp only [relCrossProdRight, LinearMap.coe_mk, AddHom.coe_mk, compactRes]
    have hrc : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl _ (mapCompactHomeo φY.symm (compactProd L))) k),
        topRelCohomologyMap (ContinuousMap.id _) (uCompl_mapsTo _ (le_of_eq hK)) l (relCohomologyCast _ _ hk z) =
        relCohomologyCast _ _ hk (topRelCohomologyMap (ContinuousMap.id _) (uCompl_mapsTo _ (le_of_eq hK)) k z) := by
      rintro _ _ rfl _; rfl
    have hrc2 : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology _ (uCompl _ (compactProd L)) k),
        topRelCohomologyMap (A := uCompl _ (mapCompactHomeo φY.symm (compactProd L))) ⟨φY, φY.continuous⟩
          (fun u hu => (uCompl_mapCompactHomeo φY.symm (compactProd L) (φY u)).mpr (by simpa using hu)) l
          (relCohomologyCast _ _ hk z) =
        relCohomologyCast _ _ hk (topRelCohomologyMap (A := uCompl _ (mapCompactHomeo φY.symm (compactProd L))) ⟨φY, φY.continuous⟩
          (fun u hu => (uCompl_mapCompactHomeo φY.symm (compactProd L) (φY u)).mpr (by simpa using hu)) k z) := by
      rintro _ _ rfl _; rfl
    rw [hrc2, hrc]; congr 1
    exact Quotient.inductionOn₂' b α fun β a => congrArg (relCohomologyMk _ _ (q + p)) (Subtype.ext rfl)
  have hcomm : (kunnethCompactMap U Y n : _ → _) = eCod ∘ kunnethCompactMap V Y n ∘ eDom.symm := funext fun x => by
    change kunnethCompactMap U Y n x = compactCohomologyPullHomeo φY n (kunnethCompactMap V Y n (eDom.symm x))
    have hx : x = eDom (eDom.symm x) := (eDom.apply_symm_apply x).symm
    conv_lhs => rw [hx]
    change ∑ i : Fin (n + 1), compactCohomologyCast _ (TensorProduct.lift (compactCrossProd U Y)
        ((compactCohomologyPullHomeo φ i.val).rTensor _ ((eDom.symm x) i))) =
      compactCohomologyPullHomeo φY n (∑ i : Fin (n + 1), compactCohomologyCast _
        (TensorProduct.lift (compactCrossProd V Y) ((eDom.symm x) i)))
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcast]; congr 1
    exact TensorProduct.induction_on ((eDom.symm x) i) (by simp)
      (fun a b => by rw [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hcross])
      (fun _ _ h1 h2 => by simp [map_add, h1, h2])
  rw [hcomm]; exact eCod.bijective.comp (hV.comp eDom.symm.bijective)

end FormalProperties

end

end SymmetryPhysics.Topology.GeometricBordism.Kunneth
