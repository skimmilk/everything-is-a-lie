/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOpenPair

/-!
# Integral Relative Cohomology Mayer–Vietoris Sequence for Two Open Subspaces

For open subspaces `A, B ⊆ X`, constructs the cochain-splitting Mayer–Vietoris sequence over `ℤ`:
`H^k(X, A ∪ B; ℤ) → H^k(X, A; ℤ) × H^k(X, B; ℤ) → H^k(X, A ∩ B; ℤ) → H^{k+1}(X, A ∪ B; ℤ)`,
proving exactness at all three terms (`intRelCohSup_exact_diff`, `intRelCohSup_exact_delta`,
`intRelCohSup_exact_incl`), degree-0 injectivity (`intRelCohSupIncl_zero_inj`), and naturality
of the connecting homomorphism (`intRelCohDeltaSup_natural`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators

lemma intRelCochains_sup_eq {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ)
    (α : IntCochain (topSSet X) k) :
    α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k ↔
      α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) k ∧
      α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X B) k := by
  simp only [intRelCochains_mem_iff]
  exact ⟨fun h => ⟨fun σ hσ => h σ (Or.inl hσ), fun σ hσ => h σ (Or.inr hσ)⟩,
    fun ⟨hA, hB⟩ σ hσ => hσ.elim (hA σ) (hB σ)⟩

def intCochainSplitA {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ)
    (α : IntCochain (topSSet X) k) : IntCochain (topSSet X) k := by
  classical exact fun σ => if σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then 0 else α σ

def intCochainSplitB {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ)
    (α : IntCochain (topSSet X) k) : IntCochain (topSSet X) k := by
  classical exact fun σ => if σ ∈ (subspaceSubcomplex X A).obj (op ⦋k⦌) then α σ else 0

lemma intCochainSplit_add {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) (α : IntCochain (topSSet X) k) :
    intCochainSplitA A k α + intCochainSplitB A k α = α := by
  classical funext σ; dsimp only [Pi.add_apply, intCochainSplitA, intCochainSplitB]; split_ifs <;> simp

lemma intCochainSplitA_mem {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ) (α : IntCochain (topSSet X) k) :
    intCochainSplitA A k α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A) k := by
  classical exact (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => dif_pos hσ

lemma intCochainSplitB_mem {X : Type} [TopologicalSpace X] {A B : Set X} {k : ℕ} {α : IntCochain (topSSet X) k}
    (hα : α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X (A ∩ B)) k) :
    intCochainSplitB A k α ∈ intRelCochains (topSSet X) (subspaceSubcomplex X B) k := by
  classical refine (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => ?_
  dsimp only [intCochainSplitB]; split_ifs with hA
  · exact (intRelCochains_mem_iff _ _ α).mp hα σ (Set.subset_inter hA hσ)
  · rfl

lemma intCoboundary_splitA_eq_neg_splitB {X : Type} [TopologicalSpace X] (A : Set X) {k : ℕ}
    {α : IntCochain (topSSet X) k} (hα : intCoboundary (topSSet X) k α = 0) :
    intCoboundary (topSSet X) k (intCochainSplitA A k α) = -intCoboundary (topSSet X) k (intCochainSplitB A k α) :=
  eq_neg_of_add_eq_zero_left (by rw [← map_add, intCochainSplit_add, hα])

def intRelCohSupIncl {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    IntRelCohomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k →ₗ[ℤ]
      IntTopRelCohomology X A k × IntTopRelCohomology X B k :=
  LinearMap.prod (intRelCohomologyOfLe le_sup_left k) (intRelCohomologyOfLe le_sup_right k)

def intRelCohInterDiff {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    IntTopRelCohomology X A k × IntTopRelCohomology X B k →ₗ[ℤ] IntTopRelCohomology X (A ∩ B) k where
  toFun p := intTopRelCohomologyMap (ContinuousMap.id X) Set.inter_subset_left k p.1 -
    intTopRelCohomologyMap (ContinuousMap.id X) Set.inter_subset_right k p.2
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, map_zsmul, RingHom.id_apply, smul_sub]; rfl

def intRelCohDeltaSup {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    IntTopRelCohomology X (A ∩ B) k →ₗ[ℤ]
      IntRelCohomology (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (k + 1) :=
  Submodule.liftQ _
    { toFun := fun α => intRelCohomologyMk _ _ (k + 1) ⟨intCoboundary (topSSet X) k (intCochainSplitA A k α.1),
        (intRelCochains_sup_eq A B (k + 1) _).mpr ⟨intCoboundary_mem_relCochains _ _ (intCochainSplitA_mem A k α.1), by
          rw [intCoboundary_splitA_eq_neg_splitB A α.2.2]
          exact Submodule.neg_mem _ (intCoboundary_mem_relCochains _ _ (intCochainSplitB_mem α.2.1))⟩,
        intCoboundary_intCoboundary _ _ _⟩
      map_add' := fun α₁ α₂ => congrArg (intRelCohomologyMk _ _ (k + 1)) (Subtype.ext (by
        classical
        have h : intCochainSplitA A k (α₁.1 + α₂.1) = intCochainSplitA A k α₁.1 + intCochainSplitA A k α₂.1 := funext fun σ => by
          dsimp only [Pi.add_apply, intCochainSplitA]; split_ifs <;> simp
        change intCoboundary _ k (intCochainSplitA A k (α₁.1 + α₂.1)) = _ + _; rw [h, map_add]))
      map_smul' := fun c α => congrArg (intRelCohomologyMk _ _ (k + 1)) (Subtype.ext (by
        classical
        have h : intCochainSplitA A k (c • α.1) = c • intCochainSplitA A k α.1 := funext fun σ => by
          dsimp only [Pi.smul_apply, intCochainSplitA, smul_eq_mul]; split_ifs <;> simp
        change intCoboundary _ k (intCochainSplitA A k (c • α.1)) = c • _; rw [h, map_zsmul])) }
    (by cases k with
      | zero => rintro _ rfl; simp
      | succ m =>
        rintro _ ⟨⟨η, hη⟩, rfl⟩
        have hηA : intCochainSplitA A (m + 1) (intCoboundary (topSSet X) m η) - intCoboundary (topSSet X) m (intCochainSplitA A m η) ∈
            intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (m + 1) := by
          rw [intRelCochains_sup_eq]
          refine ⟨Submodule.sub_mem _ (intCochainSplitA_mem A (m + 1) _) (intCoboundary_mem_relCochains _ _ (intCochainSplitA_mem A m η)), ?_⟩
          have hEq : intCochainSplitA A (m + 1) (intCoboundary (topSSet X) m η) - intCoboundary (topSSet X) m (intCochainSplitA A m η) =
              -(intCochainSplitB A (m + 1) (intCoboundary (topSSet X) m η) - intCoboundary (topSSet X) m (intCochainSplitB A m η)) := by
            have h1 := intCochainSplit_add A (m + 1) (intCoboundary (topSSet X) m η)
            have h2 : intCoboundary (topSSet X) m (intCochainSplitA A m η) + intCoboundary (topSSet X) m (intCochainSplitB A m η) =
                intCoboundary (topSSet X) m η := by rw [← map_add, intCochainSplit_add]
            funext σ; have h1s := congrFun h1 σ; have h2s := congrFun h2 σ
            change _ - _ = -(_ - _); dsimp only [Pi.add_apply] at h1s h2s; linarith
          rw [hEq]
          exact Submodule.neg_mem _ (Submodule.sub_mem _ (intCochainSplitB_mem (intCoboundary_mem_relCochains _ _ hη))
            (intCoboundary_mem_relCochains _ _ (intCochainSplitB_mem hη)))
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hηA⟩, Subtype.ext ?_⟩
        change intCoboundary (topSSet X) (m + 1) (_ - _) = _; rw [map_sub, intCoboundary_intCoboundary, sub_zero]; rfl)

def intRelCohMVDelta {X : Type} [TopologicalSpace X] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (k : ℕ) :
    IntTopRelCohomology X (A ∩ B) k →ₗ[ℤ] IntTopRelCohomology X (A ∪ B) (k + 1) :=
  (intOpenUnionRelEquiv hA hB (k + 1)).symm.toLinearMap.comp (intRelCohDeltaSup A B k)

lemma intRelCohSup_exact_diff {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    LinearMap.ker (intRelCohInterDiff A B k) = LinearMap.range (intRelCohSupIncl A B k) := by
  ext ⟨a, b⟩; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn₂' a b fun α β h0 => ?_
    change intRelCohomologyMk _ _ k _ - intRelCohomologyMk _ _ k _ = 0 at h0; rw [← map_sub] at h0
    cases k with
    | zero =>
      have hEq : α.1 = β.1 := sub_eq_zero.mp (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0))
      refine ⟨intRelCohomologyMk _ _ 0 ⟨α.1, (intRelCochains_sup_eq A B 0 α.1).mpr ⟨α.2.1, hEq ▸ β.2.1⟩, α.2.2⟩, Prod.ext rfl ?_⟩
      exact congrArg (intRelCohomologyMk _ _ 0) (Subtype.ext hEq)
    | succ m =>
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨⟨η, hη⟩, hηeq⟩
      have hηeq' : intCoboundary (topSSet X) m η = α.1 - β.1 := congrArg Subtype.val hηeq
      let γ := α.1 - intCoboundary (topSSet X) m (intCochainSplitA A m η)
      have hγB : γ = β.1 + intCoboundary (topSSet X) m (intCochainSplitB A m η) := by
        have h1 : intCoboundary (topSSet X) m (intCochainSplitA A m η) + intCoboundary (topSSet X) m (intCochainSplitB A m η) = α.1 - β.1 := by
          rw [← map_add, intCochainSplit_add, hηeq']
        funext σ; have hs := congrFun h1 σ; dsimp only [γ, Pi.sub_apply, Pi.add_apply] at hs ⊢; linarith
      have hγ_mem : γ ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) (m + 1) :=
        (intRelCochains_sup_eq A B (m + 1) γ).mpr
          ⟨Submodule.sub_mem _ α.2.1 (intCoboundary_mem_relCochains _ _ (intCochainSplitA_mem A m η)),
           hγB ▸ Submodule.add_mem _ β.2.1 (intCoboundary_mem_relCochains _ _ (intCochainSplitB_mem hη))⟩
      have hγ_cyc : intCoboundary (topSSet X) (m + 1) γ = 0 := by
        dsimp only [γ]; rw [map_sub, intCoboundary_intCoboundary, sub_zero]; exact α.2.2
      refine ⟨intRelCohomologyMk _ _ (m + 1) ⟨γ, hγ_mem, hγ_cyc⟩, Prod.ext ?_ ?_⟩
      · change intRelCohomologyMk _ _ (m + 1) _ = intRelCohomologyMk _ _ (m + 1) α; rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨-intCochainSplitA A m η, Submodule.neg_mem _ (intCochainSplitA_mem A m η)⟩,
          Subtype.ext (by change intCoboundary _ m (-_) = γ - α.1; rw [map_neg]; dsimp only [γ]; abel)⟩
      · change intRelCohomologyMk _ _ (m + 1) _ = intRelCohomologyMk _ _ (m + 1) β; rw [← sub_eq_zero, ← map_sub]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intCochainSplitB A m η, intCochainSplitB_mem hη⟩,
          Subtype.ext (by change intCoboundary _ m _ = γ - β.1; rw [hγB]; abel)⟩
  · rintro ⟨w, hw⟩; rw [← hw]; refine Quotient.inductionOn' w fun γ => ?_
    change intRelCohomologyMk _ _ k _ - intRelCohomologyMk _ _ k _ = 0
    rw [← map_sub]; exact (congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (sub_self _))).trans (map_zero _)

lemma intRelCohSup_exact_delta {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    LinearMap.ker (intRelCohDeltaSup A B k) = LinearMap.range (intRelCohInterDiff A B k) := by
  ext x; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' x fun α h0 => ?_
    rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨⟨γ, hγ⟩, hγeq⟩
    rcases (intRelCochains_sup_eq A B k γ).mp hγ with ⟨hγA, hγB⟩
    have hγeq' : intCoboundary (topSSet X) k γ = intCoboundary (topSSet X) k (intCochainSplitA A k α.1) := congrArg Subtype.val hγeq
    have h1_cyc : intCoboundary (topSSet X) k (intCochainSplitA A k α.1 - γ) = 0 := by rw [map_sub, hγeq', sub_self]
    have h2_cyc : intCoboundary (topSSet X) k (-(intCochainSplitB A k α.1 + γ)) = 0 := by
      rw [map_neg, map_add, hγeq', intCoboundary_splitA_eq_neg_splitB A α.2.2, add_neg_cancel, neg_zero]
    refine ⟨(intRelCohomologyMk _ _ k ⟨_, Submodule.sub_mem _ (intCochainSplitA_mem A k α.1) hγA, h1_cyc⟩,
      intRelCohomologyMk _ _ k ⟨_, Submodule.neg_mem _ (Submodule.add_mem _ (intCochainSplitB_mem α.2.1) hγB), h2_cyc⟩), ?_⟩
    change intRelCohomologyMk _ _ k _ - intRelCohomologyMk _ _ k _ = intRelCohomologyMk _ _ k α
    rw [← map_sub]; congr 1; apply Subtype.ext
    change (intCochainSplitA A k α.1 - γ) - -(intCochainSplitB A k α.1 + γ) = α.1
    rw [sub_neg_eq_add]
    calc intCochainSplitA A k α.1 - γ + (intCochainSplitB A k α.1 + γ)
        = intCochainSplitA A k α.1 + intCochainSplitB A k α.1 := by abel
      _ = α.1 := intCochainSplit_add A k α.1
  · rintro ⟨⟨a, b⟩, rfl⟩; refine Quotient.inductionOn₂' a b fun α β => ?_
    have hmem : -intCochainSplitA A k β.1 ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k := by
      rw [intRelCochains_sup_eq]
      refine ⟨Submodule.neg_mem _ (intCochainSplitA_mem A k β.1), Submodule.neg_mem _ ((intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        classical dsimp only [intCochainSplitA]; split_ifs; rfl; exact (intRelCochains_mem_iff _ _ β.1).mp β.2.1 σ hσ)⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨-intCochainSplitA A k β.1, hmem⟩, Subtype.ext ?_⟩
    have hsp : intCochainSplitA A k (α.1 - β.1) = α.1 - intCochainSplitA A k β.1 := by
      classical funext σ; dsimp only [Pi.sub_apply, intCochainSplitA]; split_ifs with hA
      · rw [(intRelCochains_mem_iff _ _ α.1).mp α.2.1 σ hA, sub_zero]
      · rfl
    change intCoboundary (topSSet X) k (-intCochainSplitA A k β.1) = intCoboundary (topSSet X) k (intCochainSplitA A k (α.1 - β.1))
    rw [hsp, map_sub, map_neg, show intCoboundary (topSSet X) k α.1 = 0 from α.2.2, zero_sub]

lemma intRelCohSup_exact_incl {X : Type} [TopologicalSpace X] (A B : Set X) (k : ℕ) :
    LinearMap.ker (intRelCohSupIncl A B (k + 1)) = LinearMap.range (intRelCohDeltaSup A B k) := by
  ext w; simp only [LinearMap.mem_ker, LinearMap.mem_range]; constructor
  · refine Quotient.inductionOn' w fun γ h0 => ?_
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h0) with ⟨⟨a, ha⟩, haeq⟩
    rcases (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd h0) with ⟨⟨b, hb⟩, hbeq⟩
    have haeq' : intCoboundary (topSSet X) k a = γ.1 := congrArg Subtype.val haeq
    have hbeq' : intCoboundary (topSSet X) k b = γ.1 := congrArg Subtype.val hbeq
    have hab_mem : a - b ∈ intRelCochains (topSSet X) (subspaceSubcomplex X (A ∩ B)) k :=
      (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        change a σ - b σ = 0
        rw [(intRelCochains_mem_iff _ _ a).mp ha σ (hσ.trans Set.inter_subset_left),
          (intRelCochains_mem_iff _ _ b).mp hb σ (hσ.trans Set.inter_subset_right), sub_zero]
    have hab_cyc : intCoboundary (topSSet X) k (a - b) = 0 := by rw [map_sub, haeq', hbeq', sub_self]
    refine ⟨intRelCohomologyMk _ _ k ⟨a - b, hab_mem, hab_cyc⟩, ?_⟩
    change intRelCohomologyMk _ _ (k + 1) _ = intRelCohomologyMk _ _ (k + 1) γ; rw [← sub_eq_zero, ← map_sub]
    have hdiff : intCochainSplitA A k (a - b) - a ∈ intRelCochains (topSSet X) (subspaceSubcomplex X A ⊔ subspaceSubcomplex X B) k := by
      rw [intRelCochains_sup_eq]
      refine ⟨Submodule.sub_mem _ (intCochainSplitA_mem A k _) ha, (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        classical dsimp only [Pi.sub_apply, intCochainSplitA]; split_ifs with hA
        · rw [zero_sub, (intRelCochains_mem_iff _ _ a).mp ha σ hA, neg_zero]
        · rw [(intRelCochains_mem_iff _ _ b).mp hb σ hσ, sub_zero, sub_self]⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext (by
      change intCoboundary (topSSet X) k (_ - a) = intCoboundary (topSSet X) k _ - γ.1
      rw [map_sub, haeq'])⟩
  · rintro ⟨x, rfl⟩; refine Quotient.inductionOn' x fun α => Prod.ext ?_ ?_
    · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intCochainSplitA A k α.1, intCochainSplitA_mem A k α.1⟩,
        Subtype.ext (funext fun _ => rfl)⟩
    · exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨-intCochainSplitB A k α.1, Submodule.neg_mem _ (intCochainSplitB_mem α.2.1)⟩,
        Subtype.ext (by change intCoboundary _ k (-_) = _; rw [map_neg, ← intCoboundary_splitA_eq_neg_splitB A α.2.2]; exact funext fun _ => rfl)⟩

lemma intRelCohSupIncl_zero_inj {X : Type} [TopologicalSpace X] (A B : Set X) :
    Function.Injective (intRelCohSupIncl A B 0) :=
  LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun w hw => Quotient.inductionOn' w (fun γ h0 => by
    have ha : γ.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst h0))
    exact congrArg (intRelCohomologyMk _ _ 0) (Subtype.ext ha)) hw)

lemma intRelCohDeltaSup_natural {X : Type} [TopologicalSpace X] {A A' B B' : Set X}
    (hAA : A' ⊆ A) (hBB : B' ⊆ B) (k : ℕ) (x : IntTopRelCohomology X (A ∩ B) k) :
    intRelCohDeltaSup A' B' k (intTopRelCohomologyMap (ContinuousMap.id X) (Set.inter_subset_inter hAA hBB) k x) =
      intRelCohomologyOfLe (A := subspaceSubcomplex X A' ⊔ subspaceSubcomplex X B')
        (B := subspaceSubcomplex X A ⊔ subspaceSubcomplex X B)
        (sup_le (fun _ _ h => Or.inl (h.trans hAA)) (fun _ _ h => Or.inr (h.trans hBB))) (k + 1)
        (intRelCohDeltaSup A B k x) := by
  classical refine Quotient.inductionOn' x fun α => ?_
  change intRelCohomologyMk _ _ (k + 1) _ = intRelCohomologyMk _ _ (k + 1) _; rw [← sub_eq_zero, ← map_sub]
  have hdiff : intCochainSplitA A' k α.1 - intCochainSplitA A k α.1 ∈
      intRelCochains (topSSet X) (subspaceSubcomplex X A' ⊔ subspaceSubcomplex X B') k := by
    rw [intRelCochains_sup_eq]
    refine ⟨Submodule.sub_mem _ (intCochainSplitA_mem A' k _) ((intRelCochains_mem_iff _ _ _).mpr fun σ hσ =>
        (intRelCochains_mem_iff _ _ _).mp (intCochainSplitA_mem A k α.1) σ (hσ.trans hAA)),
      (intRelCochains_mem_iff _ _ _).mpr fun σ hσB' => ?_⟩
    dsimp only [Pi.sub_apply, intCochainSplitA]; split_ifs with h1 h2 h2
    · exact sub_self 0
    · exact absurd (h1.trans hAA) h2
    · rw [sub_zero]; exact (intRelCochains_mem_iff _ _ α.1).mp α.2.1 σ (Set.subset_inter h2 (hσB'.trans hBB))
    · exact sub_self _
  refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨_, hdiff⟩, Subtype.ext ?_⟩
  change intCoboundary (topSSet X) k (_ - _) = _; rw [map_sub]; exact funext fun _ => rfl

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
