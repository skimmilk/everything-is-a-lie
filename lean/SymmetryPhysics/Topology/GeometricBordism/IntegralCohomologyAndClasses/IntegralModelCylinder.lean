/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCollaredLefschetz

/-!
# Integral Model-Cylinder Boundary Isomorphism and Universal Boundary Sign

Establishes the local model-cylinder boundary homology isomorphism over `ℤ`:

1. **Contractible-triple boundary isomorphism** (`int_quot_boundaryConnect_bijective_of_contractible_triple`):
   when `H_{d+1}(X; ℤ) = 0` and `B ↪ X` induces bijections on `H_m` for all `m`, the composite
   `q ∘ ∂ : H_{d+1}(X, A; ℤ) →ₗ[ℤ] H_d(A, B; ℤ)` is bijective.
2. **Model-cylinder isomorphism** (`modelCylBoundaryEquiv d`):
   `H_{d+1}(ModelCyl d, ModelCyl d \ {(0, 3/8)}; ℤ) ≃ₗ[ℤ] H_d(ℝ^d, ℝ^d \ {0}; ℤ)`,
   together with `modelCylStdGen d` and the universal unit `boundaryStdSign d : ℤˣ` satisfying
   `modelCylBoundaryEquiv d (modelCylStdGen d) = (boundaryStdSign d : ℤ) • (intEuclidLocalHomologyEquivInt d).symm 1`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory Opposite Simplicial
open scoped Classical BigOperators
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

private lemma intHomologyMap_comp_eval {S₁ S₂ S₃ : SSet.{0}} (f : S₁ ⟶ S₂) (g : S₂ ⟶ S₃) (n : ℕ)
    (z : IntHomology S₁ n) :
    intHomologyMap g n (intHomologyMap f n z) = intHomologyMap (f ≫ g) n z :=
  Quotient.inductionOn' z fun c => congrArg (intHomologyMk S₃ n) (Subtype.ext (intChainMap_comp f g n c.1).symm)

private lemma intHomologyMap_id_eval {S : SSet.{0}} (n : ℕ) (z : IntHomology S n) :
    intHomologyMap (𝟙 S) n z = z :=
  Quotient.inductionOn' z fun c => congrArg (intHomologyMk S n) (Subtype.ext (intChainMap_id S n c.1))

/-- If `H_{d+1}(X; ℤ) = 0` and `B ↪ X` induces bijections on `H_m` for all `m`, then
`q ∘ ∂ : H_{d+1}(X, A; ℤ) →ₗ[ℤ] H_d(A, B; ℤ)` is bijective. -/
theorem int_quot_boundaryConnect_bijective_of_contractible_triple
    {X : Type} [TopologicalSpace X] {B A : Set X} (hBA : B ⊆ A) (d : ℕ)
    (hX : Subsingleton (IntTopHomology X (d + 1)))
    (hB_bij : ∀ m, Function.Bijective (intTopHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) m)) :
    let eA := intSubspaceSSetIso X A
    let B' : Set ↥A := Subtype.val ⁻¹' B
    Function.Bijective
      ((intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d).comp
        ((intHomologyMap eA.hom d).comp (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) d))) := by
  intro eA B'
  let f := (intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d).comp
    ((intHomologyMap eA.hom d).comp (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) d))
  let φBA : ↥B' ≃ₜ ↥B :=
    { toFun := fun y => ⟨y.1.1, y.2⟩, invFun := fun y => ⟨⟨y.1, hBA y.2⟩, y.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk (fun y : ↥B => hBA y.2)).subtype_mk (fun y : ↥B => y.2) }
  let mkB' : ∀ m, IntHomology (subspaceSubcomplex ↥A B' : SSet.{0}) m ≃ₗ[ℤ] IntTopHomology ↥B m := fun m =>
    let eSub : IntHomology (subspaceSubcomplex ↥A B' : SSet.{0}) m ≃ₗ[ℤ] IntTopHomology ↥B' m :=
      LinearEquiv.ofLinearMap (intHomologyMap (intSubspaceSSetIso ↥A B').hom m)
        (intHomologyMap (intSubspaceSSetIso ↥A B').inv m)
        (LinearMap.ext fun z => by change intHomologyMap _ m (intHomologyMap _ m z) = z; rw [intHomologyMap_comp_eval, Iso.inv_hom_id, intHomologyMap_id_eval])
        (LinearMap.ext fun z => by change intHomologyMap _ m (intHomologyMap _ m z) = z; rw [intHomologyMap_comp_eval, Iso.hom_inv_id, intHomologyMap_id_eval])
    eSub.trans (intTopHomologyEquivOfHomeomorph φBA m)
  have hcomp_B : ∀ m (b : IntHomology (subspaceSubcomplex ↥A B' : SSet.{0}) m),
      intTopHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) m (mkB' m b) =
        intHomIncl (topSSet X) (subspaceSubcomplex X A) m
          (intHomologyMap eA.inv m (intHomIncl (topSSet ↥A) (subspaceSubcomplex ↥A B') m b)) := fun m b =>
    Quotient.inductionOn' b fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
      change intChainMap _ m (intChainMap _ m (intChainMap _ m c.1)) = intChainMap _ m (intChainMap _ m (intChainMap _ m c.1))
      exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
        fun _ _ => by simp only [intChainMap_single]; rfl))
  refine ⟨fun z₁ z₂ hz => sub_eq_zero.mp ?_, fun w => ?_⟩
  · let z := z₁ - z₂
    have hz0 : f z = 0 := by rw [map_sub, hz, sub_self]
    obtain ⟨b, hb⟩ : intHomologyMap eA.hom d (intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) d z) ∈
        LinearMap.range (intHomIncl (topSSet ↥A) (subspaceSubcomplex ↥A B') d) := by
      rw [← intHomPairLES_exact_abs]; exact hz0
    have hzero : intTopHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)) d (mkB' d b) = 0 := by
      rw [hcomp_B d, hb, intHomologyMap_comp_eval, Iso.hom_inv_id, intHomologyMap_id_eval]
      exact LinearMap.mem_ker.mp ((intHomPairLES_exact_sub _ _ d).symm ▸ ⟨z, rfl⟩)
    have hb0 : b = 0 := (mkB' d).injective ((hB_bij d).1 (hzero.trans (map_zero _).symm) |>.trans (map_zero _).symm)
    have hbd0 : intHomBoundaryConnect (topSSet X) (subspaceSubcomplex X A) d z = 0 := by
      have h1 := congrArg (intHomologyMap eA.inv d) hb
      rw [hb0, map_zero, map_zero, intHomologyMap_comp_eval, Iso.hom_inv_id, intHomologyMap_id_eval] at h1
      exact h1.symm
    obtain ⟨u, hu⟩ := (intHomPairLES_exact_rel (topSSet X) (subspaceSubcomplex X A) d).symm ▸ LinearMap.mem_ker.mpr hbd0
    change z = 0; rw [← hu, hX.elim u 0, map_zero]
  · have hw_surj : ∃ a : IntTopHomology ↥A d, intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d a = w := by
      cases d with
      | zero => exact Quotient.inductionOn' w fun c => ⟨intHomologyMk (topSSet ↥A) 0 ⟨c.1, trivial⟩, rfl⟩
      | succ k =>
        have hbd_zero : intHomBoundaryConnect (topSSet ↥A) (subspaceSubcomplex ↥A B') k w = 0 := by
          apply (mkB' k).injective; rw [map_zero]; apply (hB_bij k).1; rw [map_zero, hcomp_B k]
          have h0 : intHomIncl (topSSet ↥A) (subspaceSubcomplex ↥A B') k
              (intHomBoundaryConnect (topSSet ↥A) (subspaceSubcomplex ↥A B') k w) = 0 :=
            LinearMap.mem_ker.mp ((intHomPairLES_exact_sub (topSSet ↥A) (subspaceSubcomplex ↥A B') k).symm ▸ ⟨w, rfl⟩)
          rw [h0, map_zero, map_zero]
        have hmem : w ∈ LinearMap.range (intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') (k + 1)) := by
          rw [← intHomPairLES_exact_rel]; exact hbd_zero
        exact hmem
    obtain ⟨a, rfl⟩ := hw_surj
    obtain ⟨b0, hb0⟩ := (hB_bij d).2 (intHomIncl (topSSet X) (subspaceSubcomplex X A) d (intHomologyMap eA.inv d a))
    let b := (mkB' d).symm b0; let a' := a - intHomIncl (topSSet ↥A) (subspaceSubcomplex ↥A B') d b
    have hqa' : intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d a' = intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d a := by
      have hqb : intHomQuot (topSSet ↥A) (subspaceSubcomplex ↥A B') d (intHomIncl (topSSet ↥A) (subspaceSubcomplex ↥A B') d b) = 0 :=
        LinearMap.mem_ker.mp ((intHomPairLES_exact_abs (topSSet ↥A) (subspaceSubcomplex ↥A B') d).symm ▸ ⟨b, rfl⟩)
      rw [map_sub, hqb, sub_zero]
    have hincl0 : intHomIncl (topSSet X) (subspaceSubcomplex X A) d (intHomologyMap eA.inv d a') = 0 := by
      rw [map_sub, map_sub, ← hcomp_B d b, (mkB' d).apply_symm_apply, hb0, sub_self]
    obtain ⟨z, hz⟩ := (intHomPairLES_exact_sub (topSSet X) (subspaceSubcomplex X A) d).symm ▸ LinearMap.mem_ker.mpr hincl0
    refine ⟨z, ?_⟩
    dsimp only [f, LinearMap.comp_apply]; rw [hz, intHomologyMap_comp_eval, Iso.inv_hom_id, intHomologyMap_id_eval, hqa']

/-- Standard model cylinder `B(0, 1) × [0, 1) ⊆ ℝ^d × ℝ`. -/
abbrev ModelCyl (d : ℕ) : Type := ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Ico (0 : ℝ) 1)

def modelCylPt (d : ℕ) : ModelCyl d := ⟨(0, 3 / 8), Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
def modelCylB (d : ℕ) : Set (ModelCyl d) := {p | ¬ (p.1.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ∧ p.1.2 ≤ 1 / 2)}
def modelCylA (d : ℕ) : Set (ModelCyl d) := {p | p.1.2 < 1 / 4 ∨ ¬ (p.1.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ∧ p.1.2 ≤ 1 / 2)}

private abbrev modelCylTopU (d : ℕ) : Set (ModelCyl d) := {p | 0 < p.1.2}
private abbrev modelCylEuclU (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) := {v | euclidInit v ∈ Metric.ball 0 1 ∧ v (Fin.last d) ∈ Set.Ioo (0 : ℝ) 1}
private def modelCylPtE (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) := euclidSnoc 0 (3 / 8)

private def modelCylTopHomeo (d : ℕ) : ↥(modelCylTopU d) ≃ₜ ↥(modelCylEuclU d) where
  toFun p := ⟨euclidSnoc p.1.1.1 p.1.1.2, by
    refine ⟨by rw [euclidInit_euclidSnoc]; exact p.1.2.1, ?_, ?_⟩
    · rw [euclidSnoc_last]; exact p.2
    · rw [euclidSnoc_last]; exact p.1.2.2.2⟩
  invFun v := ⟨⟨(euclidInit v.1, v.1 (Fin.last d)), v.2.1, v.2.2.1.le, v.2.2.2⟩, v.2.2.1⟩
  left_inv _ := by ext <;> simp
  right_inv _ := Subtype.ext (euclidSnoc_euclidInit_last _)
  continuous_toFun := (continuous_euclidSnoc.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((continuous_euclidInit.comp continuous_subtype_val).prodMk
    (continuous_euclidLast.comp continuous_subtype_val) |>.subtype_mk _).subtype_mk _

private lemma modelCylTopHomeo_pt (d : ℕ) (p : ↥(modelCylTopU d)) :
    p ∈ Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set (ModelCyl d)) ↔
      modelCylTopHomeo d p ∈ Subtype.val ⁻¹' ({modelCylPtE d}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · change euclidSnoc p.1.1.1 p.1.1.2 = euclidSnoc 0 (3 / 8)
    have hp : p.1 = modelCylPt d := h; rw [hp]; rfl
  · change p.1 = modelCylPt d
    have h' : euclidSnoc p.1.1.1 p.1.1.2 = euclidSnoc 0 (3 / 8) := h
    apply Subtype.ext; apply Prod.ext
    · have := congrArg euclidInit h'; rwa [euclidInit_euclidSnoc, euclidInit_euclidSnoc] at this
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) => v (Fin.last d)) h'; rwa [euclidSnoc_last, euclidSnoc_last] at this

lemma modelCylA_subset_ptCompl (d : ℕ) : modelCylA d ⊆ ({modelCylPt d}ᶜ : Set (ModelCyl d)) := by
  intro p hp hEq; rw [Set.mem_singleton_iff.mp hEq] at hp
  rcases hp with h | h
  · change (3 / 8 : ℝ) < 1 / 4 at h; norm_num at h
  · exact h ⟨Metric.mem_closedBall_self (by norm_num), by change (3 / 8 : ℝ) ≤ 1 / 2; norm_num⟩

lemma modelCyl_top_incl_bijective (d : ℕ) :
    Function.Bijective (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d))
      (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1)) := by
  let Xm := ModelCyl d; let Am := modelCylA d
  have hUtop : IsOpen (modelCylTopU d) := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hAm_open : IsOpen Am :=
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).union
      ((Metric.isClosed_closedBall.preimage (continuous_fst.comp continuous_subtype_val)).inter
        (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)).isOpen_compl
  have hExcA : (modelCylTopU d)ᶜ ⊆ interior Am := by
    rw [hAm_open.interior_eq]; intro p hp; left; have h0 : p.1.2 ≤ 0 := not_lt.mp hp; change p.1.2 < 1 / 4; linarith
  have hExcPt : (modelCylTopU d)ᶜ ⊆ interior ({modelCylPt d}ᶜ : Set Xm) := by
    rw [isOpen_compl_singleton.interior_eq]; intro p hp hEq
    have h0 : p.1.2 ≤ 0 := not_lt.mp hp; have h38 : p.1.2 = 3 / 8 := by rw [Set.mem_singleton_iff.mp hEq]; rfl
    linarith
  have hUeucl : IsOpen (modelCylEuclU d) := (Metric.isOpen_ball.preimage continuous_euclidInit).inter (isOpen_Ioo.preimage continuous_euclidLast)
  let Ktop : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    {v | euclidInit v ∈ Metric.closedBall 0 (1 / 2) ∧ 1 / 4 ≤ v (Fin.last d) ∧ v (Fin.last d) ≤ 1 / 2}
  have hKtop_comp : IsCompact Ktop := by
    have hEq : Ktop = (fun p : EuclideanSpace ℝ (Fin d) × ℝ => euclidSnoc p.1 p.2) ''
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
      ext v; constructor
      · intro hv; exact ⟨(euclidInit v, v (Fin.last d)), ⟨hv.1, hv.2.1, hv.2.2⟩, euclidSnoc_euclidInit_last v⟩
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact ⟨by rw [euclidInit_euclidSnoc]; exact hx, by rw [euclidSnoc_last]; exact ht.1, by rw [euclidSnoc_last]; exact ht.2⟩
    rw [hEq]; exact ((isCompact_closedBall _ _).prod isCompact_Icc).image continuous_euclidSnoc
  have hKtop_conv : Convex ℝ Ktop := fun v₁ hv₁ v₂ hv₂ a b ha hb hab => by
    have hi : euclidInit (a • v₁ + b • v₂) = a • euclidInit v₁ + b • euclidInit v₂ := by ext i; rfl
    exact ⟨by rw [hi]; exact convex_closedBall _ _ hv₁.1 hv₂.1 ha hb hab,
      by change 1 / 4 ≤ a * v₁ (Fin.last d) + b * v₂ (Fin.last d); nlinarith [hv₁.2.1, hv₂.2.1],
      by change a * v₁ (Fin.last d) + b * v₂ (Fin.last d) ≤ 1 / 2; nlinarith [hv₁.2.2, hv₂.2.2]⟩
  have hptE_K : modelCylPtE d ∈ Ktop :=
    ⟨by rw [modelCylPtE, euclidInit_euclidSnoc]; exact Metric.mem_closedBall_self (by norm_num),
      by rw [modelCylPtE, euclidSnoc_last]; norm_num, by rw [modelCylPtE, euclidSnoc_last]; norm_num⟩
  have hExcEU : (modelCylEuclU d)ᶜ ⊆ interior Ktopᶜ := by
    rw [hKtop_comp.isClosed.isOpen_compl.interior_eq]; intro v hv hK; apply hv
    exact ⟨Metric.closedBall_subset_ball (by norm_num) hK.1, by linarith [hK.2.1], by linarith [hK.2.2]⟩
  have hExcEPt : (modelCylEuclU d)ᶜ ⊆ interior ({modelCylPtE d}ᶜ : Set _) := by
    rw [isOpen_compl_singleton.interior_eq]; intro v hv hEq; apply hv; rw [Set.mem_singleton_iff.mp hEq]
    exact ⟨by rw [modelCylPtE, euclidInit_euclidSnoc]; exact Metric.mem_ball_self zero_lt_one,
      by rw [modelCylPtE, euclidSnoc_last]; norm_num, by rw [modelCylPtE, euclidSnoc_last]; norm_num⟩
  have hφA : ∀ p : ↥(modelCylTopU d), p ∈ Subtype.val ⁻¹' Am ↔ modelCylTopHomeo d p ∈ Subtype.val ⁻¹' Ktopᶜ := fun p => by
    change (p.1.1.2 < 1 / 4 ∨ ¬ (p.1.1.1 ∈ Metric.closedBall 0 (1 / 2) ∧ p.1.1.2 ≤ 1 / 2)) ↔
      ¬ (euclidInit (euclidSnoc p.1.1.1 p.1.1.2) ∈ Metric.closedBall 0 (1 / 2) ∧
        1 / 4 ≤ euclidSnoc p.1.1.1 p.1.1.2 (Fin.last d) ∧ euclidSnoc p.1.1.1 p.1.1.2 (Fin.last d) ≤ 1 / 2)
    rw [euclidInit_euclidSnoc, euclidSnoc_last]; constructor
    · rintro (hlt | hnot) ⟨h1, h2, h3⟩
      · linarith
      · exact hnot ⟨h1, h3⟩
    · intro h; by_cases hlt : p.1.1.2 < 1 / 4
      · exact Or.inl hlt
      · exact Or.inr fun ⟨h1, h3⟩ => h ⟨h1, not_lt.mp hlt, h3⟩
  let isoA := (intTopRelHomology_excision_open hUtop hExcA (d + 1)).symm.trans
    ((intTopRelHomologyEquivOfPairHomeomorph (modelCylTopHomeo d) hφA (d + 1)).trans (intTopRelHomology_excision_open hUeucl hExcEU (d + 1)))
  let isoPt := (intTopRelHomology_excision_open hUtop hExcPt (d + 1)).symm.trans
    ((intTopRelHomologyEquivOfPairHomeomorph (modelCylTopHomeo d) (modelCylTopHomeo_pt d) (d + 1)).trans (intTopRelHomology_excision_open hUeucl hExcEPt (d + 1)))
  have hSubA : Set.MapsTo (ContinuousMap.id Xm) Am ({modelCylPt d}ᶜ : Set Xm) := fun _ hp => modelCylA_subset_ptCompl d hp
  have hsq : ∀ z, isoPt (intTopRelHomologyMap (ContinuousMap.id Xm) hSubA (d + 1) z) =
      intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hptE_K)) (d + 1) (isoA z) := fun z => by
    obtain ⟨w, rfl⟩ := (intTopRelHomology_excision_open hUtop hExcA (d + 1)).surjective z
    have hSub : Set.MapsTo (ContinuousMap.id ↥(modelCylTopU d)) (Subtype.val ⁻¹' Am) (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set Xm)) :=
      fun _ hp => modelCylA_subset_ptCompl d hp
    have hSubVal : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(modelCylTopU d), Xm)) (Subtype.val ⁻¹' Am) ({modelCylPt d}ᶜ : Set Xm) :=
      fun _ hp => modelCylA_subset_ptCompl d hp
    have hValA : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(modelCylTopU d), Xm)) (Subtype.val ⁻¹' Am) Am := fun _ h => h
    have hValPt : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(modelCylTopU d), Xm)) (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set Xm)) ({modelCylPt d}ᶜ : Set Xm) := fun _ h => h
    have hcomm : intTopRelHomologyMap (ContinuousMap.id Xm) hSubA (d + 1) (intTopRelHomology_excision_open hUtop hExcA (d + 1) w) =
        intTopRelHomology_excision_open hUtop hExcPt (d + 1) (intTopRelHomologyMap (ContinuousMap.id ↥(modelCylTopU d)) hSub (d + 1) w) := by
      change intTopRelHomologyMap (ContinuousMap.id Xm) hSubA (d + 1) (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hValA (d + 1) w) =
        intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hValPt (d + 1) (intTopRelHomologyMap (ContinuousMap.id ↥(modelCylTopU d)) hSub (d + 1) w)
      rw [intTopRelHomologyMap_comp_apply (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := hSubVal) (fun _ => rfl),
        intTopRelHomologyMap_comp_apply (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := hSubVal) (fun _ => rfl)]
    rw [hcomm]; simp only [isoA, isoPt, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    let fE : C(↥(modelCylTopU d), EuclideanSpace ℝ (Fin (d + 1))) := ⟨fun p => (modelCylTopHomeo d p).1, continuous_subtype_val.comp (modelCylTopHomeo d).continuous⟩
    have hfA : Set.MapsTo fE (Subtype.val ⁻¹' Am) Ktopᶜ := fun p hp => (hφA p).mp hp
    have hfPt : Set.MapsTo fE (Subtype.val ⁻¹' Am) ({modelCylPtE d}ᶜ : Set _) := fun p hp => (modelCylTopHomeo_pt d p).mp (hSub hp)
    have hφSub : Set.MapsTo (⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩ : C(_, _)) (Subtype.val ⁻¹' Am) (Subtype.val ⁻¹' ({modelCylPtE d}ᶜ : Set _)) :=
      fun p hp => (modelCylTopHomeo_pt d p).mp (hSub hp)
    have hValEuPt : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(modelCylEuclU d), _)) (Subtype.val ⁻¹' ({modelCylPtE d}ᶜ : Set _)) ({modelCylPtE d}ᶜ : Set _) := fun _ h => h
    have hValEuK : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(modelCylEuclU d), _)) (Subtype.val ⁻¹' Ktopᶜ) Ktopᶜ := fun _ h => h
    have hφPtM : Set.MapsTo (⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩ : C(_, _)) (Subtype.val ⁻¹' ({modelCylPt d}ᶜ : Set Xm)) (Subtype.val ⁻¹' ({modelCylPtE d}ᶜ : Set _)) :=
      fun p hp => (modelCylTopHomeo_pt d p).mp hp
    have hφAM : Set.MapsTo (⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩ : C(_, _)) (Subtype.val ⁻¹' Am) (Subtype.val ⁻¹' Ktopᶜ) :=
      fun p hp => (hφA p).mp hp
    have hL : intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hValEuPt (d + 1)
        (intTopRelHomologyMap ⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩ hφPtM (d + 1)
          (intTopRelHomologyMap (ContinuousMap.id ↥(modelCylTopU d)) hSub (d + 1) w)) = intTopRelHomologyMap fE hfPt (d + 1) w := by
      rw [intTopRelHomologyMap_comp_apply (h := ⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩) (hh := hφSub) (fun _ => rfl),
        intTopRelHomologyMap_comp_apply (h := fE) (hh := hfPt) (fun _ => rfl)]
    have hKpt : Set.MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin (d + 1)))) Ktopᶜ ({modelCylPtE d}ᶜ : Set _) :=
      fun _ h => Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hptE_K) h
    have hR : intTopRelHomologyMap (ContinuousMap.id _) hKpt (d + 1)
        (intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ hValEuK (d + 1)
          (intTopRelHomologyMap ⟨modelCylTopHomeo d, (modelCylTopHomeo d).continuous⟩ hφAM (d + 1) w)) =
        intTopRelHomologyMap fE hfPt (d + 1) w := by
      rw [intTopRelHomologyMap_comp_apply (h := fE) (hh := hfA) (fun _ => rfl),
        intTopRelHomologyMap_comp_apply (h := fE) (hh := hfPt) (fun _ => rfl)]
    exact hL.trans hR.symm
  have hEq : (intTopRelHomologyMap (ContinuousMap.id Xm) (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) : _ → _) =
      isoPt.symm ∘ intTopRelHomologyMap (ContinuousMap.id _) (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hptE_K)) (d + 1) ∘ isoA :=
    funext fun z => (isoPt.symm_apply_apply _).symm.trans (congrArg isoPt.symm (hsq z))
  rw [hEq]; exact isoPt.symm.bijective.comp ((intRelHomology_convex_iso_point hKtop_comp hKtop_conv hptE_K (d + 1)).comp isoA.bijective)

lemma modelCyl_triple_bijective (d : ℕ) :
    Function.Bijective
      ((intHomQuot (topSSet ↥(modelCylA d)) (subspaceSubcomplex ↥(modelCylA d) (Subtype.val ⁻¹' modelCylB d)) d).comp
        ((intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d).comp
          (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d))) := by
  let Xm := ModelCyl d; let Bm := modelCylB d; let Am := modelCylA d
  let x₀ : Xm := ⟨(0, 3 / 4), Metric.mem_ball_self zero_lt_one, by norm_num, by norm_num⟩
  have hx₀B : x₀ ∈ Bm := fun h => by linarith [h.2]
  let Hx : ContinuousMap.Homotopy (ContinuousMap.id Xm) (ContinuousMap.const Xm x₀) :=
    { toFun := fun p => ⟨((1 - (p.1 : ℝ)) • p.2.1.1, (1 - (p.1 : ℝ)) * p.2.1.2 + (p.1 : ℝ) * (3 / 4)),
        by simpa using convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1 p.2.2.1 (Metric.mem_ball_self zero_lt_one)
            (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ)),
        convex_Ico (0 : ℝ) 1 p.2.2.2 ⟨by norm_num, by norm_num⟩ (sub_nonneg.mpr p.1.2.2) p.1.2.1 (sub_add_cancel 1 (p.1 : ℝ))⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))) _
      map_zero_left := fun p => by ext <;> simp
      map_one_left := fun p => by ext <;> simp [x₀] }
  have hXm_contr : ContractibleSpace Xm :=
    ⟨⟨{ toFun := ContinuousMap.const Xm PUnit.unit
        invFun := ContinuousMap.const PUnit x₀
        left_inv := ⟨Hx.symm⟩
        right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩
  let liftTop : C(↥Bm, ↥Bm) :=
    ⟨fun p => ⟨⟨(p.1.1.1, 3 / 4), p.1.2.1, by norm_num, by norm_num⟩, fun h => by linarith [h.2]⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk continuous_const |>.subtype_mk _).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥Bm) liftTop :=
    { toFun := fun q => ⟨⟨(q.2.1.1.1, (1 - (q.1 : ℝ)) * q.2.1.1.2 + (q.1 : ℝ) * (3 / 4)),
          q.2.1.2.1, convex_Ico (0 : ℝ) 1 q.2.1.2.2 ⟨by norm_num, by norm_num⟩
            (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 (q.1 : ℝ))⟩, fun h => by
          have hgt : 1 / 2 < q.2.1.1.2 := lt_of_not_ge fun hle => q.2.2 ⟨h.1, hle⟩
          have hs0 := q.1.2.1; have hs1 := q.1.2.2; have hle' : (1 - (q.1 : ℝ)) * q.2.1.1.2 + (q.1 : ℝ) * (3 / 4) ≤ 1 / 2 := h.2
          by_cases hs : (q.1 : ℝ) = 0; · rw [hs] at hle'; linarith
          · have hspos : 0 < (q.1 : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs); nlinarith⟩
      continuous_toFun := (Continuous.subtype_mk (Continuous.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))) _).subtype_mk _
      map_zero_left := fun p => by ext <;> simp
      map_one_left := fun p => by ext <;> simp [liftTop] }
  let H₂ : ContinuousMap.Homotopy liftTop (ContinuousMap.const ↥Bm ⟨x₀, hx₀B⟩) :=
    { toFun := fun q => ⟨⟨((1 - (q.1 : ℝ)) • q.2.1.1.1, 3 / 4),
          by simpa using convex_ball (0 : EuclideanSpace ℝ (Fin d)) 1 q.2.1.2.1 (Metric.mem_ball_self zero_lt_one)
              (sub_nonneg.mpr q.1.2.2) q.1.2.1 (sub_add_cancel 1 (q.1 : ℝ)),
          by norm_num, by norm_num⟩, fun h => by linarith [h.2]⟩
      continuous_toFun := (Continuous.subtype_mk (Continuous.prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
        continuous_const) _).subtype_mk _
      map_zero_left := fun p => by ext <;> simp [liftTop]
      map_one_left := fun p => by ext <;> simp [x₀] }
  refine int_quot_boundaryConnect_bijective_of_contractible_triple (fun _ h => Or.inr h) d
    (intTopHomology_contractible_pos_subsingleton Xm (d + 1) (Nat.succ_pos d)) fun m => ?_
  let inclB : C(↥Bm, Xm) := ⟨Subtype.val, continuous_subtype_val⟩
  let rX : C(Xm, ↥Bm) := ContinuousMap.const Xm ⟨x₀, hx₀B⟩
  have hcomp : ∀ {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (f : C(Y, Z)) (g : C(Z, Y)),
      ContinuousMap.Homotopy (ContinuousMap.id Y) (g.comp f) →
      (intTopHomologyMap g m).comp (intTopHomologyMap f m) = LinearMap.id := fun f g H =>
    LinearMap.ext fun z => by
      have hc : intTopHomologyMap g m (intTopHomologyMap f m z) = intTopHomologyMap (g.comp f) m z :=
        Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
          change intChainMap (topSSetMap g) m (intChainMap (topSSetMap f) m c.1) = _
          rw [← intChainMap_comp, ← TopCat.toSSet.map_comp]; rfl))
      rw [LinearMap.comp_apply, LinearMap.id_apply, hc, ← intTopHomologyMap_eq_of_homotopy H m]
      exact Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
        change intChainMap (topSSetMap (ContinuousMap.id _)) m c.1 = c.1
        rw [show topSSetMap (ContinuousMap.id _) = 𝟙 _ from TopCat.toSSet.map_id _, intChainMap_id]))
  let eB : IntTopHomology ↥Bm m ≃ₗ[ℤ] IntTopHomology Xm m :=
    LinearEquiv.ofLinearMap (intTopHomologyMap inclB m) (intTopHomologyMap rX m)
      (hcomp rX inclB Hx) (hcomp inclB rX (H₁.trans H₂))
  exact eB.bijective

/-- Outer annulus `{v ∈ B(0, 1) | v ∉ B̄(0, 1/2)}` in the open unit ball. -/
def modelCylBallOut (d : ℕ) : Set ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  {v | v.1 ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)}

/-- Bottom boundary inclusion `B(0, 1) ↪ modelCylA d`, `v ↦ (v, 0)`. -/
def modelCylBotIncl (d : ℕ) :
    C(↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), ↥(modelCylA d)) :=
  ⟨fun v => ⟨⟨(v.1, 0), v.2, le_rfl, zero_lt_one⟩, Or.inl (by norm_num)⟩,
    Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) fun v => ⟨v.2, le_rfl, zero_lt_one⟩)
      fun _ => Or.inl (by norm_num)⟩

lemma modelCylBotIncl_mapsTo (d : ℕ) :
    Set.MapsTo (modelCylBotIncl d) (modelCylBallOut d) (Subtype.val ⁻¹' modelCylB d) :=
  fun _ hv h => hv h.1

lemma modelCyl_bottom_incl_bijective (d : ℕ) :
    Function.Bijective (intTopRelHomologyMap (modelCylBotIncl d) (modelCylBotIncl_mapsTo d) d) := by
  let ballD := ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let bdyOut : Set ballD := modelCylBallOut d
  let iBdyA := modelCylBotIncl d
  let Am := modelCylA d; let Bm := modelCylB d
  let N₀ : Set ↥Am := {p | p.1.1.2 < 1 / 4}
  have hN₀_open : IsOpen N₀ := isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
  have hBm_open : IsOpen Bm := ((Metric.isClosed_closedBall.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)).isOpen_compl
  have hExcN₀ : N₀ᶜ ⊆ interior (Subtype.val ⁻¹' Bm : Set ↥Am) := by
    rw [(hBm_open.preimage continuous_subtype_val).interior_eq]; intro p hp; exact p.2.resolve_left hp
  let iBdy : C(ballD, ↥N₀) := ⟨fun v => ⟨iBdyA v, by change (0 : ℝ) < 1 / 4; norm_num⟩,
    iBdyA.continuous.subtype_mk fun _ => by change (0 : ℝ) < 1 / 4; norm_num⟩
  let rN₀ : C(↥N₀, ballD) := ⟨fun p => ⟨p.1.1.1.1, p.1.1.2.1⟩,
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _⟩
  have hi : Set.MapsTo iBdy bdyOut (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am)) := fun _ hv ⟨h1, _⟩ => hv h1
  have hr : Set.MapsTo rN₀ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am)) bdyOut :=
    fun p hp hcl => hp ⟨hcl, le_trans (le_of_lt p.2) (by norm_num)⟩
  have hir : Set.MapsTo (iBdy.comp rN₀) (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am))
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am)) := fun p hp => hi (hr hp)
  let H_N₀ : ContinuousMap.Homotopy (ContinuousMap.id ↥N₀) (iBdy.comp rN₀) :=
    { toFun := fun q => ⟨⟨⟨(q.2.1.1.1.1, (1 - (q.1 : ℝ)) * q.2.1.1.1.2), q.2.1.1.2.1,
          mul_nonneg (sub_nonneg.mpr q.1.2.2) q.2.1.1.2.2.1,
          lt_of_le_of_lt (mul_le_of_le_one_left q.2.1.1.2.2.1 (by linarith [q.1.2.1])) q.2.1.1.2.2.2⟩,
        Or.inl (lt_of_le_of_lt (mul_le_of_le_one_left q.2.1.1.2.2.1 (by linarith [q.1.2.1])) q.2.2)⟩,
        lt_of_le_of_lt (mul_le_of_le_one_left q.2.1.1.2.2.1 (by linarith [q.1.2.1])) q.2.2⟩
      continuous_toFun := (((continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))).prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_snd))))) |>.subtype_mk _).subtype_mk _).subtype_mk _
      map_zero_left := fun p => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))))
      map_one_left := fun p => Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl (by simp [iBdy, iBdyA, modelCylBotIncl, rN₀])))) }
  have hHN₀ : ∃ H : ContinuousMap.Homotopy (ContinuousMap.id ↥N₀) (iBdy.comp rN₀),
      ∀ t p, p ∈ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am) : Set ↥N₀) →
        H (t, p) ∈ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am) : Set ↥N₀) :=
    ⟨H_N₀, fun _ p hp h => hp ⟨h.1, le_trans (le_of_lt p.2) (by norm_num)⟩⟩
  let eRet : IntTopRelHomology ballD bdyOut d ≃ₗ[ℤ]
      IntTopRelHomology ↥N₀ (Subtype.val ⁻¹' (Subtype.val ⁻¹' Bm : Set ↥Am)) d :=
    LinearEquiv.ofLinearMap (intTopRelHomologyMap iBdy hi d) (intTopRelHomologyMap rN₀ hr d)
      (LinearMap.ext fun z => by
        change intTopRelHomologyMap iBdy hi d (intTopRelHomologyMap rN₀ hr d z) = z
        rw [intTopRelHomologyMap_comp_apply (h := iBdy.comp rN₀) (hh := hir) (fun _ => rfl) d z,
          ← intTopRelHomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id ↥N₀) (hf := fun _ h => h) hHN₀ d,
          intTopRelHomologyMap_id_apply])
      (LinearMap.ext fun z => by
        change intTopRelHomologyMap rN₀ hr d (intTopRelHomologyMap iBdy hi d z) = z
        rw [intTopRelHomologyMap_comp_apply (h := ContinuousMap.id ballD) (hh := fun _ h => h) (fun _ => rfl) d z,
          intTopRelHomologyMap_id_apply])
  have hiA : Set.MapsTo iBdyA bdyOut (Subtype.val ⁻¹' Bm) := fun _ hv h => hv h.1
  have hfac : (intTopRelHomologyMap iBdyA hiA d : _ → _) =
      (intTopRelHomology_excision_open hN₀_open hExcN₀ d) ∘ eRet :=
    funext fun z => (intTopRelHomologyMap_comp_apply (f := iBdy) (g := ⟨Subtype.val, continuous_subtype_val⟩)
      (h := iBdyA) (hf := hi) (hg := fun _ h => h) (hh := hiA) (fun _ => rfl) d z).symm
  rw [hfac]; exact (intTopRelHomology_excision_open hN₀_open hExcN₀ d).bijective.comp eRet.bijective

private def modelCylEuclEquiv (d : ℕ) :
    IntTopRelHomology ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (modelCylBallOut d) d ≃ₗ[ℤ]
      IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d :=
  have hExcBall : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ ⊆ interior ((Metric.closedBall 0 (1 / 2))ᶜ : Set _) := by
    rw [Metric.isClosed_closedBall.isOpen_compl.interior_eq]
    exact Set.compl_subset_compl.mpr (Metric.closedBall_subset_ball (by norm_num))
  (intTopRelHomology_excision_open Metric.isOpen_ball hExcBall d).trans
    (LinearEquiv.ofBijective _ (intRelHomology_convex_iso_point (isCompact_closedBall 0 (1 / 2))
      (convex_closedBall 0 (1 / 2)) (Metric.mem_closedBall_self (by norm_num)) d))

/-- Canonical local boundary isomorphism on `ModelCyl d`:
`H_{d+1}(ModelCyl d, ModelCyl d \ {(0, 3/8)}; ℤ) ≃ₗ[ℤ] H_d(ℝ^d, ℝ^d \ {0}; ℤ)`. -/
def modelCylBoundaryEquiv (d : ℕ) :
    IntTopRelHomology (ModelCyl d) ({modelCylPt d}ᶜ : Set (ModelCyl d)) (d + 1) ≃ₗ[ℤ]
      IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d :=
  (LinearEquiv.ofBijective _ (modelCyl_top_incl_bijective d)).symm.trans
    ((LinearEquiv.ofBijective _ (modelCyl_triple_bijective d)).trans
      ((LinearEquiv.ofBijective _ (modelCyl_bottom_incl_bijective d)).symm.trans (modelCylEuclEquiv d)))

/-- Direct evaluation of `modelCylBoundaryEquiv d` on any lift `zM` whose connecting boundary
matches a boundary ball class `bdyClass`. -/
theorem modelCylBoundaryEquiv_spec (d : ℕ)
    (zM : IntTopRelHomology (ModelCyl d) (modelCylA d) (d + 1))
    (bdyClass : IntTopRelHomology ↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) (modelCylBallOut d) d)
    (hBot : intTopRelHomologyMap (modelCylBotIncl d) (modelCylBotIncl_mapsTo d) d bdyClass =
      intHomQuot (topSSet ↥(modelCylA d)) (subspaceSubcomplex ↥(modelCylA d) (Subtype.val ⁻¹' modelCylB d)) d
        (intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
          (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d zM))) :
    modelCylBoundaryEquiv d
        (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d))
          (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM) =
      intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), EuclideanSpace ℝ (Fin d)))
        (A := modelCylBallOut d) (B := puncturedEuclid d)
        (fun v hv h0 => hv (by have h0' : v.1 = 0 := Set.mem_singleton_iff.mp h0; rw [h0']; exact Metric.mem_closedBall_self (by norm_num)))
        d bdyClass := by
  have h3 : (LinearEquiv.ofBijective _ (modelCyl_bottom_incl_bijective d)).symm
      ((LinearEquiv.ofBijective _ (modelCyl_triple_bijective d))
        ((LinearEquiv.ofBijective _ (modelCyl_top_incl_bijective d)).symm
          (intTopRelHomologyMap (ContinuousMap.id (ModelCyl d))
            (fun _ hp => modelCylA_subset_ptCompl d hp) (d + 1) zM))) = bdyClass := by
    apply (LinearEquiv.ofBijective _ (modelCyl_bottom_incl_bijective d)).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = intTopRelHomologyMap (modelCylBotIncl d) (modelCylBotIncl_mapsTo d) d bdyClass
    rw [hBot]
    exact congrArg (fun w => intHomQuot (topSSet ↥(modelCylA d))
      (subspaceSubcomplex ↥(modelCylA d) (Subtype.val ⁻¹' modelCylB d)) d
        (intHomologyMap (intSubspaceSSetIso (ModelCyl d) (modelCylA d)).hom d
          (intHomBoundaryConnect (topSSet (ModelCyl d)) (subspaceSubcomplex (ModelCyl d) (modelCylA d)) d w)))
      (by apply (LinearEquiv.ofBijective _ (modelCyl_top_incl_bijective d)).injective
          rw [LinearEquiv.apply_symm_apply]; rfl)
  refine (congrArg (modelCylEuclEquiv d) h3).trans ?_
  exact intTopRelHomologyMap_comp_apply (A := modelCylBallOut d)
    (B := (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2))ᶜ) (C := puncturedEuclid d)
    (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ContinuousMap.id _)
    (h := ⟨Subtype.val, continuous_subtype_val⟩) (hf := fun _ h => h)
    (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by norm_num))))
    (hh := fun v hv h0 => hv (by have h0' : v.1 = 0 := Set.mem_singleton_iff.mp h0; rw [h0']; exact Metric.mem_closedBall_self (by norm_num)))
    (fun _ => rfl) d bdyClass

/-- Standard generator of `H_{d+1}(ModelCyl d, ModelCyl d \ {(0, 3/8)}; ℤ)`. -/
def modelCylStdGen (d : ℕ) : IntTopRelHomology (ModelCyl d) ({modelCylPt d}ᶜ : Set (ModelCyl d)) (d + 1) := by
  have hUtop : IsOpen (modelCylTopU d) := isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  have hExc : (modelCylTopU d)ᶜ ⊆ interior ({modelCylPt d}ᶜ : Set (ModelCyl d)) := by
    rw [isOpen_compl_singleton.interior_eq]; intro p hp hEq
    have h0 : p.1.2 ≤ 0 := not_lt.mp hp; have h38 : p.1.2 = 3 / 8 := by rw [Set.mem_singleton_iff.mp hEq]; rfl
    linarith
  have hUeucl : IsOpen (modelCylEuclU d) := (Metric.isOpen_ball.preimage continuous_euclidInit).inter (isOpen_Ioo.preimage continuous_euclidLast)
  have hExcE : (modelCylEuclU d)ᶜ ⊆ interior ({modelCylPtE d}ᶜ : Set _) := by
    rw [isOpen_compl_singleton.interior_eq]; intro v hv hEq; apply hv; rw [Set.mem_singleton_iff.mp hEq]
    exact ⟨by rw [modelCylPtE, euclidInit_euclidSnoc]; exact Metric.mem_ball_self zero_lt_one,
      by rw [modelCylPtE, euclidSnoc_last]; norm_num, by rw [modelCylPtE, euclidSnoc_last]; norm_num⟩
  let tr : EuclideanSpace ℝ (Fin (d + 1)) ≃ₜ EuclideanSpace ℝ (Fin (d + 1)) := Homeomorph.addRight (modelCylPtE d)
  have htr : ∀ v, v ∈ puncturedEuclid (d + 1) ↔ tr v ∈ ({modelCylPtE d}ᶜ : Set _) := fun v => by simp [puncturedEuclid, tr]
  exact intTopRelHomology_excision_open hUtop hExc (d + 1)
    ((intTopRelHomologyEquivOfPairHomeomorph (modelCylTopHomeo d) (modelCylTopHomeo_pt d) (d + 1)).symm
      ((intTopRelHomology_excision_open hUeucl hExcE (d + 1)).symm
        (intTopRelHomologyEquivOfPairHomeomorph tr htr (d + 1) ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1))))

/-- Universal boundary sign `boundaryStdSign d : ℤˣ` satisfying
`modelCylBoundaryEquiv d (modelCylStdGen d) = (boundaryStdSign d : ℤ) • (intEuclidLocalHomologyEquivInt d).symm 1`. -/
def boundaryStdSign (d : ℕ) : ℤˣ :=
  have hc_unit : IsUnit (intEuclidLocalHomologyEquivInt d (modelCylBoundaryEquiv d (modelCylStdGen d))) := by
    have hstd : Function.Bijective (LinearMap.toSpanSingleton ℤ _ ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1)) := by
      have hfac : (LinearMap.toSpanSingleton ℤ _ ((intEuclidLocalHomologyEquivInt (d + 1)).symm 1) : ℤ → _) =
          (intEuclidLocalHomologyEquivInt (d + 1)).symm :=
        funext fun k => by change k • (intEuclidLocalHomologyEquivInt (d + 1)).symm 1 = _; rw [← map_zsmul, smul_eq_mul, mul_one]
      rw [hfac]; exact (intEuclidLocalHomologyEquivInt (d + 1)).symm.bijective
    have htr : ∀ {M₁ M₂ : Type} [AddCommGroup M₁] [AddCommGroup M₂] (e : M₁ ≃ₗ[ℤ] M₂) (g : M₁),
        Function.Bijective (LinearMap.toSpanSingleton ℤ M₁ g) →
        Function.Bijective (LinearMap.toSpanSingleton ℤ M₂ (e g)) := fun e g hg => by
      have hf : (LinearMap.toSpanSingleton ℤ _ (e g) : ℤ → _) = e ∘ LinearMap.toSpanSingleton ℤ _ g :=
        funext fun k => by change k • e g = e (k • g); rw [map_zsmul]
      rw [hf]; exact e.bijective.comp hg
    have hgen_top : Function.Bijective (LinearMap.toSpanSingleton ℤ _ (modelCylStdGen d)) := by
      unfold modelCylStdGen
      exact htr _ _ (htr _ _ (htr _ _ (htr _ _ hstd)))
    have hgen : Function.Bijective (LinearMap.toSpanSingleton ℤ _ (modelCylBoundaryEquiv d (modelCylStdGen d))) :=
      htr (modelCylBoundaryEquiv d) _ hgen_top
    obtain ⟨k, hk⟩ := hgen.2 ((intEuclidLocalHomologyEquivInt d).symm 1)
    have hkc : k * intEuclidLocalHomologyEquivInt d (modelCylBoundaryEquiv d (modelCylStdGen d)) = 1 := by
      have h1 := congrArg (intEuclidLocalHomologyEquivInt d) hk
      change intEuclidLocalHomologyEquivInt d (k • modelCylBoundaryEquiv d (modelCylStdGen d)) =
        intEuclidLocalHomologyEquivInt d ((intEuclidLocalHomologyEquivInt d).symm 1) at h1
      rw [map_zsmul, smul_eq_mul, LinearEquiv.apply_symm_apply] at h1; exact h1
    exact isUnit_iff_exists_inv.mpr ⟨k, by rw [mul_comm]; exact hkc⟩
  hc_unit.unit

lemma modelCylBoundaryEquiv_stdGen (d : ℕ) :
    modelCylBoundaryEquiv d (modelCylStdGen d) = (boundaryStdSign d : ℤ) • (intEuclidLocalHomologyEquivInt d).symm 1 := by
  apply (intEuclidLocalHomologyEquivInt d).injective
  rw [map_zsmul, smul_eq_mul, LinearEquiv.apply_symm_apply, mul_one]; rfl

/-- Positive radial scaling `v ↦ c • v` (`c > 0`) acts as the identity on `H_k(ℝ^d, ℝ^d \ {0}; ℤ)`. -/
lemma pos_smul_intEuclidLocalHomology {d : ℕ} {c : ℝ} (hc : 0 < c)
    (hf : Set.MapsTo (⟨fun v : EuclideanSpace ℝ (Fin d) => c • v, continuous_const_smul c⟩ : C(_, _))
      (puncturedEuclid d) (puncturedEuclid d)) (k : ℕ) :
    intTopRelHomologyMap (⟨fun v : EuclideanSpace ℝ (Fin d) => c • v, continuous_const_smul c⟩ : C(_, _)) hf k =
      LinearMap.id := by
  let f : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) := ⟨fun v => c • v, continuous_const_smul c⟩
  have hH : ∃ H : ContinuousMap.Homotopy (ContinuousMap.id (EuclideanSpace ℝ (Fin d))) f,
      ∀ (t : unitInterval) (v : EuclideanSpace ℝ (Fin d)), v ∈ puncturedEuclid d → H (t, v) ∈ puncturedEuclid d :=
    ⟨{ toFun := fun p => ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * c) • p.2
       continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
         ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul continuous_snd
       map_zero_left := fun v => by simp
       map_one_left := fun v => by simp [f] },
     fun t v hv h0 => by
       have hpos : 0 < (1 - (t : ℝ)) + (t : ℝ) * c := by
         by_cases ht : (t : ℝ) = 0; · rw [ht]; norm_num
         · have := lt_of_le_of_ne t.2.1 (Ne.symm ht); nlinarith [t.2.2]
       exact hv (Set.mem_singleton_iff.mpr ((smul_eq_zero.mp (Set.mem_singleton_iff.mp h0)).resolve_left hpos.ne'))⟩
  rw [← intTopRelHomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id _) (g := f) (hf := fun _ h => h) (hg := hf) hH k]
  exact LinearMap.ext fun z => intTopRelHomologyMap_id_apply k z

lemma intTopRelHomologyEquivOfEq_symm_self {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : A = B) (k : ℕ) (z : IntTopRelHomology X A k) :
    intTopRelHomologyEquivOfEq h.symm k (intTopRelHomologyEquivOfEq h k z) = z := by
  cases h; rfl

lemma intChartLocalHomologyEquiv_excision {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) (k : ℕ)
    (w : IntTopRelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) k) :
    intChartLocalHomologyEquiv e hx k (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M))
      (B := ({x}ᶜ : Set M)) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k w) =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := puncturedEuclid d)
        ⟨fun u => e u.1 - e x, (e.continuousOn.comp_continuous continuous_subtype_val fun u => u.2).sub continuous_const⟩
        (fun u hu h0 => hu (Set.mem_singleton_iff.mpr (e.injOn u.2 hx (sub_eq_zero.mp (Set.mem_singleton_iff.mp h0))))) k w := by
  have hExcM : (e.source)ᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx)
  unfold intChartLocalHomologyEquiv; dsimp only [LinearEquiv.trans_apply]
  have h1 : (intTopRelHomology_excision_open e.open_source hExcM k).symm
      (intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := ({x}ᶜ : Set M))
        ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k w) = w :=
    (intTopRelHomology_excision_open e.open_source hExcM k).symm_apply_apply w
  rw [h1]
  exact Quotient.inductionOn' w fun c => congrArg (intRelHomologyMk _ _ k) (Subtype.ext (by
    change intChainMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) k (intChainMap (topSSetMap _) k c.1) = intChainMap (topSSetMap _) k c.1
    exact Finsupp.induction_linear c.1 (by rw [map_zero, map_zero, map_zero])
      (fun _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb])
      fun _ _ => by rw [intChainMap_single, intChainMap_single, intChainMap_single]; rfl))

lemma intHomologyMap_comp_eq {S₁ S₂ S₃ S₄ : SSet.{0}} (f₁ : S₁ ⟶ S₂) (g₁ : S₂ ⟶ S₄)
    (f₂ : S₁ ⟶ S₃) (g₂ : S₃ ⟶ S₄) (h : f₁ ≫ g₁ = f₂ ≫ g₂) (k : ℕ) (w : IntHomology S₁ k) :
    intHomologyMap g₁ k (intHomologyMap f₁ k w) = intHomologyMap g₂ k (intHomologyMap f₂ k w) :=
  Quotient.inductionOn' w fun c => congrArg (intHomologyMk S₄ k) (Subtype.ext (by
    change intChainMap g₁ k (intChainMap f₁ k c.1) = intChainMap g₂ k (intChainMap f₂ k c.1)
    exact Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      fun σ a => by simp only [intChainMap_single]; congr 1; exact congrArg (fun φ : S₁ ⟶ S₄ => φ.app _ σ) h))

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
