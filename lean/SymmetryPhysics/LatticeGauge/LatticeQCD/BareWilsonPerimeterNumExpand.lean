/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterSuperSpace

/-!
# Numerator Orbit-Atom Weights & Exact Wilson-Loop Integrand Expansion

Defines the numerator Grassmann weights `numWeightE` and `bareLinksWeightE`, establishes their
site support, link dependence, continuity, and untouched identity `numWeightE = bulkWeightE`,
and proves the exact pointwise expansion `num_integrand_orbit_expand` and `superIntegral`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 2. Numerator Weights, Exact Expansion, Bare-Ring Value & Exact Reality -/

section NumeratorExpansion
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-- Numerator even Grassmann weight of an atom set `A` on rectangle `rp`. -/
def numWeightE (rp : RectParams L) (A : Finset (OrbitAtom L)) (U : Config4D N L) (β κ : ℝ) :
    EvenGrassmann (2 * nQ L Nf N) :=
  (∏ a ∈ A \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ) *
  (∏ k ∈ (Finset.univ : Finset (Fin rp.perim)).filter (fun k => rectLinkAt rp k ∈ plaqAtomLinks A),
    EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) *
  (∏ k ∈ (Finset.univ : Finset (Fin rp.perim)).filter (fun k => onLoopAtom rp k ∈ A),
    remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ)

/-- Product of `bareOppE` over all bare boundary links of `A` (`rectLinkAt rp k ∉ polymerLinks A`). -/
def bareLinksWeightE (rp : RectParams L) (A : Finset (OrbitAtom L)) (U : Config4D N L) (κ : ℝ) :
    EvenGrassmann (2 * nQ L Nf N) :=
  ∏ k ∈ (Finset.univ : Finset (Fin rp.perim)).filter (fun k => rectLinkAt rp k ∉ polymerLinks A),
    bareOppE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ

lemma numWeightE_empty (rp : RectParams L) (U : Config4D N L) (β κ : ℝ) :
    numWeightE (Nf := Nf) rp ∅ U β κ = 1 := by
  simp [numWeightE, plaqAtomLinks]

lemma numWeightE_eq_bulkWeightE_of_untouched {rp : RectParams L} {A : Finset (OrbitAtom L)}
    (hT : touchIdx rp A = ∅) (U : Config4D N L) (β κ : ℝ) :
    numWeightE (Nf := Nf) rp A U β κ = bulkWeightE (Nf := Nf) A U β κ := by
  have hnoLink : ∀ k : Fin rp.perim, rectLinkAt rp k ∉ polymerLinks A := fun k hk => by
    have hv : rectVertAt rp k ∈ polymerSites A := by
      rcases Finset.mem_biUnion.mp hk with ⟨a, ha, he⟩
      refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, he, rectVertAt_mem_linkSites_rectLinkAt rp k⟩⟩
    have hm : k.1 ∈ touchIdx rp A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, hv⟩
    rw [hT] at hm; exact Finset.notMem_empty _ hm
  have h1 : A \ onLoopAtoms rp = A := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun a ha1 ha2 => by
    rcases Finset.mem_image.mp ha2 with ⟨k, _, rfl⟩
    exact hnoLink k (Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, ha1, Finset.mem_singleton_self _⟩))
  have h2 : (Finset.univ : Finset (Fin rp.perim)).filter (fun k => rectLinkAt rp k ∈ plaqAtomLinks A) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun k hk => hnoLink k (plaqAtomLinks_subset_polymerLinks A (Finset.mem_filter.mp hk).2)
  have h3 : (Finset.univ : Finset (Fin rp.perim)).filter (fun k => onLoopAtom rp k ∈ A) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      hnoLink k (Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, (Finset.mem_filter.mp hk).2, Finset.mem_singleton_self _⟩)
  simp [numWeightE, bulkWeightE, h1, h2, h3]

lemma supportedOn_fwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    SupportedOn (linkSites4D e) (fwdHopG (Nf := Nf) e u κ) :=
  supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ =>
    supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_smul _
      (supportedOn_mul (supportedOn_qBar (by simp [linkSites4D]) _ _ _) (supportedOn_qPsi (by simp [linkSites4D]) _ _ _))

lemma supportedOn_bwdHopG (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    SupportedOn (linkSites4D e) (bwdHopG (Nf := Nf) e u κ) :=
  supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ =>
    supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_smul _
      (supportedOn_mul (supportedOn_qBar (by simp [linkSites4D]) _ _ _) (supportedOn_qPsi (by simp [linkSites4D]) _ _ _))

lemma supportedOn_bareOppG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    SupportedOn (linkSites4D (rectLinkAt rp k)) (bareOppG (Nf := Nf) rp k u κ) := by
  unfold bareOppG; split_ifs
  · exact supportedOn_bwdHopG (rectLinkAt rp k) u κ
  · exact supportedOn_fwdHopG (rectLinkAt rp k) u κ

lemma supportedOn_remLoopG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    SupportedOn (linkSites4D (rectLinkAt rp k)) (remLoopG (Nf := Nf) rp k u κ) := by
  unfold remLoopG; rw [sub_eq_add_neg, ← neg_one_smul ℂ (bareOppG rp k u κ)]
  exact supportedOn_add (supportedOn_gExp (supportedOn_linkHoppingG _ _ _)) (supportedOn_smul _ (supportedOn_bareOppG rp k u κ))

lemma supportedOn_numWeightE (rp : RectParams L) (A : Finset (OrbitAtom L)) (U : Config4D N L) (β κ : ℝ) :
    SupportedOn (polymerSites A) (numWeightE (Nf := Nf) rp A U β κ).1 := by
  unfold numWeightE; rw [EvenGrassmann.val_mul, EvenGrassmann.val_mul]
  have hlink_sub : ∀ k : Fin rp.perim, rectLinkAt rp k ∈ polymerLinks A → linkSites4D (rectLinkAt rp k) ⊆ polymerSites A := fun k hk v hv => by
    rcases Finset.mem_biUnion.mp hk with ⟨a, ha, hea⟩
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, hea, hv⟩⟩
  refine supportedOn_mul (supportedOn_mul ?_ ?_) ?_
  · exact supportedOn_mono (Finset.biUnion_subset_biUnion_of_subset_left atomSites Finset.sdiff_subset)
      (supportedOn_bulkWeightE (A \ onLoopAtoms rp) U β κ)
  · have hprod1 : ∀ s : Finset (Fin rp.perim), (∀ k ∈ s, rectLinkAt rp k ∈ plaqAtomLinks A) →
        SupportedOn (polymerSites A) (∏ k ∈ s, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)).1 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp; exact supportedOn_one _
      | insert k s hk ih =>
        intro hs; rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
        exact supportedOn_mul (supportedOn_mono (hlink_sub k (plaqAtomLinks_subset_polymerLinks A (hs k (Finset.mem_insert_self k s))))
            (supportedOn_gExp (supportedOn_linkHoppingG _ _ _)))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hprod1 _ fun k hk => (Finset.mem_filter.mp hk).2
  · have hprod2 : ∀ s : Finset (Fin rp.perim), (∀ k ∈ s, onLoopAtom rp k ∈ A) →
        SupportedOn (polymerSites A) (∏ k ∈ s, remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ).1 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp; exact supportedOn_one _
      | insert k s hk ih =>
        intro hs; rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
        exact supportedOn_mul (supportedOn_mono (hlink_sub k (Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, hs k (Finset.mem_insert_self k s), Finset.mem_singleton_self _⟩))
            (supportedOn_remLoopG rp k _ κ))
          (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
    exact hprod2 _ fun k hk => (Finset.mem_filter.mp hk).2

lemma numWeightE_linkDep (rp : RectParams L) (A : Finset (OrbitAtom L)) (β κ : ℝ) {U V : Config4D N L}
    (h : ∀ e ∈ polymerLinks A, U e = V e) :
    numWeightE (Nf := Nf) rp A U β κ = numWeightE (Nf := Nf) rp A V β κ := by
  unfold numWeightE
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · exact Finset.prod_congr rfl fun a ha => bulkAtomWeightE_linkDep a β κ fun e he =>
      h e (Finset.mem_biUnion.mpr ⟨a, (Finset.mem_sdiff.mp ha).1, he⟩)
  · exact Finset.prod_congr rfl fun k hk => by rw [h _ (plaqAtomLinks_subset_polymerLinks A (Finset.mem_filter.mp hk).2)]
  · exact Finset.prod_congr rfl fun k hk => by
      rw [h _ (Finset.mem_biUnion.mpr ⟨onLoopAtom rp k, (Finset.mem_filter.mp hk).2, Finset.mem_singleton_self _⟩)]

lemma continuous_bareOppG_cfg (rp : RectParams L) (k : Fin rp.perim) (κ : ℝ) (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => bareOppG (Nf := Nf) rp k (U (rectLinkAt rp k)) κ S := by
  unfold bareOppG; split_ifs
  · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul ((continuous_suN_entry N b a).comp (continuous_apply (rectLinkAt rp k))).star).mul continuous_const
  · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
      continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        (continuous_const.mul ((continuous_suN_entry N a b).comp (continuous_apply (rectLinkAt rp k)))).mul continuous_const

lemma continuous_numWeightE (rp : RectParams L) (A : Finset (OrbitAtom L)) (β κ : ℝ)
    (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (numWeightE (Nf := Nf) rp A U β κ).1 S := by
  unfold numWeightE; simp_rw [EvenGrassmann.val_mul]
  refine continuous_mul_cfg (continuous_mul_cfg (continuous_bulkWeightE (A \ onLoopAtoms rp) β κ) ?_) ?_ S
  · intro T
    induction ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A) using Finset.induction_on generalizing T with
    | empty => exact continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
      exact continuous_mul_cfg (continuous_gExp_cfg (continuous_linkHoppingG_cfg (rectLinkAt rp k) κ)) ih T
  · intro T
    induction ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A) using Finset.induction_on generalizing T with
    | empty => exact continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
      exact continuous_mul_cfg (fun A' => (continuous_gExp_cfg (continuous_linkHoppingG_cfg (rectLinkAt rp k) κ) A').sub
        (continuous_bareOppG_cfg rp k κ A')) ih T

lemma continuous_bareLinksWeightE (rp : RectParams L) (A : Finset (OrbitAtom L)) (κ : ℝ)
    (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (bareLinksWeightE (Nf := Nf) rp A U κ).1 S := by
  unfold bareLinksWeightE
  induction ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks A) using Finset.induction_on generalizing S with
  | empty => exact continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
    exact continuous_mul_cfg (continuous_bareOppG_cfg rp k κ) ih S

private lemma plaqAtomLinks_image_onLoopAtom (rp : RectParams L) (K : Finset (Fin rp.perim)) :
    plaqAtomLinks (K.image (onLoopAtom rp)) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
  rcases Finset.mem_biUnion.mp he with ⟨a, ha, _⟩
  rcases Finset.mem_filter.mp ha with ⟨haK, hleft⟩
  rcases Finset.mem_image.mp haK with ⟨k, _, rfl⟩
  simp [onLoopAtom] at hleft

private lemma sum_offAtoms_sigma_eq_admissible {G : Type*} [AddCommMonoid G]
    (rp : RectParams L) (F : Finset (OrbitAtom L) → G) :
    ∑ B ∈ (allOrbitAtoms L \ onLoopAtoms rp).powerset,
      ∑ K ∈ ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ plaqAtomLinks B).powerset,
        F (B ∪ K.image (onLoopAtom rp)) =
    ∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp), F A := by
  classical
  let offAtoms := allOrbitAtoms L \ onLoopAtoms rp
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2.image (onLoopAtom rp)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨B, K⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hB, hK⟩
    have hBsub : B ⊆ offAtoms := Finset.mem_powerset.mp hB
    have hKfree : ∀ k ∈ K, rectLinkAt rp k ∉ plaqAtomLinks B := fun k hk => (Finset.mem_filter.mp (Finset.mem_powerset.mp hK hk)).2
    have hAall : B ∪ K.image (onLoopAtom rp) ⊆ allOrbitAtoms L :=
      Finset.union_subset (hBsub.trans Finset.sdiff_subset) (Finset.image_subset_iff.mpr fun k _ => onLoopAtom_mem_allOrbitAtoms rp k)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAall, hAall, fun k hk hpl => ?_⟩
    rw [plaqAtomLinks_union, plaqAtomLinks_image_onLoopAtom, Finset.union_empty] at hpl
    rcases Finset.mem_union.mp hk with h1 | h2
    · exact (Finset.mem_sdiff.mp (hBsub h1)).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩
      exact hKfree k (onLoopAtom_injective rp hEq ▸ hj) hpl
  · intro ⟨B₁, K₁⟩ hp₁ ⟨B₂, K₂⟩ hp₂ hEq
    have hB₁ : B₁ ⊆ offAtoms := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₁).1
    have hB₂ : B₂ ⊆ offAtoms := Finset.mem_powerset.mp (Finset.mem_sigma.mp hp₂).1
    have hsd : ∀ (B : Finset (OrbitAtom L)) (K : Finset (Fin rp.perim)), B ⊆ offAtoms → (B ∪ K.image (onLoopAtom rp)) \ onLoopAtoms rp = B :=
      fun B K hB => by
        ext a; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id fun ⟨k, _, h⟩ => absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) h2,
          fun ha => ⟨Or.inl ha, (Finset.mem_sdiff.mp (hB ha)).2⟩⟩
    have hEqB : B₁ = B₂ := by have := congrArg (· \ onLoopAtoms rp) hEq; rwa [hsd B₁ K₁ hB₁, hsd B₂ K₂ hB₂] at this
    have hEqK : K₁ = K₂ := by
      ext k; constructor <;> intro hk
      · have hmem : onLoopAtom rp k ∈ B₂ ∪ K₂.image (onLoopAtom rp) :=
          hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_sdiff.mp (hB₂ h1)).2
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, hjEq⟩; exact onLoopAtom_injective rp hjEq ▸ hj
      · have hmem : onLoopAtom rp k ∈ B₁ ∪ K₁.image (onLoopAtom rp) :=
          hEq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_sdiff.mp (hB₁ h1)).2
        · rcases Finset.mem_image.mp h2 with ⟨j, hj, hjEq⟩; exact onLoopAtom_injective rp hjEq ▸ hj
    exact Sigma.ext hEqB (heq_of_eq hEqK)
  · intro A hA
    have hAdm : AdmissibleAtoms rp A := (Finset.mem_filter.mp hA).2
    let B := A \ onLoopAtoms rp
    let K := (Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A
    refine ⟨⟨B, K⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAdm.1 Finset.Subset.rfl),
      Finset.mem_powerset.mpr fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hpl =>
        hAdm.2 k (Finset.mem_filter.mp hk).2 (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset_filter _ Finset.sdiff_subset) hpl)⟩⟩, ?_⟩
    ext a; simp only [B, K, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim (fun h1 => h1.1) fun ⟨k, hk, hEq⟩ => hEq ▸ hk,
      fun ha => by
        by_cases hon : a ∈ onLoopAtoms rp
        · rcases Finset.mem_image.mp hon with ⟨k, _, rfl⟩; exact Or.inr ⟨k, ha, rfl⟩
        · exact Or.inl ⟨ha, hon⟩⟩

/-- **Exact Pointwise Numerator Expansion over Admissible Atom Sets.** -/
theorem num_integrand_orbit_expand (rp : RectParams L) (U : Config4D N L) (β κ : ℝ) :
    rectWilsonLoopAt N rp U * ((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p) : ℝ) : ℂ) *
        (((wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp),
          rectWilsonLoopAt N rp U *
            berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1) := by
  classical
  have hplaq_part : ((∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p) : ℝ) : ℂ) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        ∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ) := by
    have h1 : (∏ p : Plaq4DZ L, linkWeight N β (plaqHol4D N U p)) =
        (linkPartition N β) ^ Fintype.card (Plaq4DZ L) *
          ∏ p : Plaq4DZ L, (linkWeight N β (plaqHol4D N U p) / linkPartition N β) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        mul_div_cancel₀ _ (pow_ne_zero _ (linkPartition_pos N β).ne')]
    rw [h1, Complex.ofReal_mul, Complex.ofReal_pow]; congr 1
    have hbi : (Finset.univ : Finset (Plaq4DZ L)) = (allPlaqOrbits L).biUnion id := by
      ext p; simp only [Finset.mem_univ, Finset.mem_biUnion, allPlaqOrbits, Finset.mem_image, id_eq, true_iff]
      exact ⟨plaqOrbit p, ⟨p, trivial, rfl⟩, mem_plaqOrbit_self p⟩
    have hpd : (allPlaqOrbits L : Set (Finset (Plaq4DZ L))).PairwiseDisjoint id := fun o₁ h₁ o₂ h₂ hne => by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ((plaqOrbit_eq_of_mem hp₁).symm.trans (plaqOrbit_eq_of_mem hp₂))
    conv_lhs => rw [hbi, Finset.prod_biUnion hpd]
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun o _ => by simp [plaqOrbitWeight]
  rw [mul_assoc, hplaq_part, wilsonDirac_det_re_pow_eq_berezinInt]
  rw [show rectWilsonLoopAt N rp U * (((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        (∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) *
        berezinInt (gExp (massAll L Nf N) * (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)).1)) =
      ((linkPartition N β : ℝ) : ℂ) ^ Fintype.card (Plaq4DZ L) *
        (rectWilsonLoopAt N rp U * ((∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) *
          berezinInt (gExp (massAll L Nf N) * (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)).1))) by ring]
  congr 1; rw [← Finset.mul_sum]; congr 1
  -- Split allLinkOrbits into off-loop link orbits and singleton on-loop link orbits
  let offOrbits : Finset (Finset (Link4D L)) := (allLinkOrbits L).filter fun o => Disjoint o (rectLinkSet rp)
  let offAtoms : Finset (OrbitAtom L) := allOrbitAtoms L \ onLoopAtoms rp
  have hoff_eq : offAtoms = (allPlaqOrbits L).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ offOrbits.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext a; simp only [offAtoms, allOrbitAtoms, offOrbits, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Function.Embedding.coeFn_mk]
    cases a with
    | inl o => simp [onLoopAtoms, onLoopAtom]
    | inr o =>
      simp only [reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨⟨o', ho', hEq⟩, hNotOn⟩; cases Sum.inr.inj hEq
        refine ⟨o, ⟨ho', Finset.disjoint_right.mpr fun e he heO => ?_⟩, rfl⟩
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact hNotOn (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [onLoopAtom, (mem_linkOrbit_rectLinkAt_iff rp ho' k).mp heO]⟩)
      · rintro ⟨o', ⟨ho', hdj⟩, hEq⟩; cases Sum.inr.inj hEq
        refine ⟨⟨o, ho', rfl⟩, fun hOn => ?_⟩
        rcases Finset.mem_image.mp hOn with ⟨k, _, hEq'⟩
        have hEqo : {rectLinkAt rp k} = o := Sum.inr.inj hEq'
        exact Finset.disjoint_left.mp hdj (hEqo ▸ Finset.mem_singleton_self _) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hlinks_split : (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)) =
      (∏ o ∈ offOrbits, (1 + linkOrbitWeightE (Nf := Nf) o U κ)) *
      (∏ k : Fin rp.perim, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) := by
    have hpart : (Finset.univ : Finset (Link4D L)) = offOrbits.biUnion id ∪ rectLinkSet rp := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, id_eq, true_iff]
      by_cases he : e ∈ rectLinkSet rp; (exact Or.inr he)
      left; refine ⟨linkOrbit e, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.disjoint_right.mpr fun e' he' hmem => ?_⟩, mem_linkOrbit_self e⟩
      rcases Finset.mem_image.mp he' with ⟨k, _, rfl⟩
      have h1 : linkOrbit e = {rectLinkAt rp k} := (mem_linkOrbit_rectLinkAt_iff rp (Finset.mem_image_of_mem _ (Finset.mem_univ _)) k).mp hmem
      have h2 : e = rectLinkAt rp k := Finset.mem_singleton.mp (h1 ▸ mem_linkOrbit_self e)
      exact he (h2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hdj : Disjoint (offOrbits.biUnion id) (rectLinkSet rp) :=
      Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he1 with ⟨o, ho, heo⟩
        exact Finset.disjoint_left.mp (Finset.mem_filter.mp ho).2 heo he2
    have hpd : (offOrbits : Set (Finset (Link4D L))).PairwiseDisjoint id := fun o₁ h₁ o₂ h₂ hne => by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h₁).1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp h₂).1 with ⟨_, _, rfl⟩
      exact Finset.disjoint_left.mpr fun e he₁ he₂ => hne ((linkOrbit_eq_of_mem he₁).symm.trans (linkOrbit_eq_of_mem he₂))
    conv_lhs => rw [hpart, Finset.prod_union hdj, Finset.prod_biUnion hpd]
    congr 1
    · exact Finset.prod_congr rfl fun o _ => by simp [linkOrbitWeightE]
    · exact Finset.prod_image fun i _ j _ h => rectLinkAt_injective rp h
  have hoff_expand : ((∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) •
        (∏ o ∈ offOrbits, (1 + linkOrbitWeightE (Nf := Nf) o U κ)).1) =
      (∑ B ∈ offAtoms.powerset, bulkWeightE (Nf := Nf) B U β κ).1 := by
    have hstep : ∀ s : Finset (Finset (Plaq4DZ L)),
        (∏ o ∈ s, ((1 : EvenGrassmann (2 * nQ L Nf N)) + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • 1)).1 =
          (∏ o ∈ s, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) • (1 : Grassmann (2 * nQ L Nf N)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert o s ho ih =>
        rw [Finset.prod_insert ho, Finset.prod_insert ho, EvenGrassmann.val_mul, ih]
        change (1 + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • (1 : Grassmann _)) * _ = _
        rw [add_mul, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul, ← add_smul]
        congr 1; push_cast; ring
    have hprod_off : (∏ a ∈ offAtoms, (1 + bulkAtomWeightE (Nf := Nf) a U β κ)).1 =
        (∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) •
          (∏ o ∈ offOrbits, (1 + linkOrbitWeightE (Nf := Nf) o U κ)).1 := by
      rw [hoff_eq, Finset.prod_union (Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩; cases h),
        Finset.prod_map, Finset.prod_map, EvenGrassmann.val_mul]
      change (∏ o ∈ allPlaqOrbits L, ((1 : EvenGrassmann _) + ((plaqOrbitWeight N β o U : ℝ) : ℂ) • 1)).1 *
        (∏ o ∈ offOrbits, (1 + linkOrbitWeightE (Nf := Nf) o U κ)).1 = _
      rw [hstep, Algebra.smul_mul_assoc, one_mul]
    rw [← hprod_off, Finset.prod_one_add]; rfl
  have hmainE : ((∏ o ∈ allPlaqOrbits L, ((1 + plaqOrbitWeight N β o U : ℝ) : ℂ)) •
        (∏ e : Link4D L, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)).1) =
      (∑ A ∈ (allOrbitAtoms L).powerset.filter (AdmissibleAtoms rp),
        numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ).1 := by
    rw [hlinks_split, EvenGrassmann.val_mul, ← Algebra.smul_mul_assoc, hoff_expand,
      ← EvenGrassmann.val_mul, Finset.sum_mul]
    have hB_exp : ∀ B ∈ offAtoms.powerset,
        bulkWeightE (Nf := Nf) B U β κ *
          (∏ k : Fin rp.perim, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) =
        ∑ K ∈ ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ plaqAtomLinks B).powerset,
          numWeightE (Nf := Nf) rp (B ∪ K.image (onLoopAtom rp)) U β κ *
            bareLinksWeightE (Nf := Nf) rp (B ∪ K.image (onLoopAtom rp)) U κ := fun B hB => by
      set hit := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks B
      set free := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ plaqAtomLinks B
      have hpartK : (Finset.univ : Finset (Fin rp.perim)) = hit ∪ free := by ext k; simp [hit, free]; tauto
      have hdjK : Disjoint hit free := Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [hpartK, Finset.prod_union hdjK]
      have hfree_exp : (∏ k ∈ free, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)) =
          ∑ K ∈ free.powerset, (∏ k ∈ K, remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) *
            (∏ k ∈ free \ K, bareOppE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) := by
        have hsum := Finset.prod_add (fun k => remLoopE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ)
          (fun k => bareOppE (Nf := Nf) rp k (U (rectLinkAt rp k)) κ) free
        refine (Finset.prod_congr rfl fun k _ => by rw [← bareOppE_add_remLoopE, add_comm]).trans hsum
      rw [hfree_exp, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K hK => ?_
      have hBsub : B ⊆ offAtoms := Finset.mem_powerset.mp hB
      have hKsub : K ⊆ free := Finset.mem_powerset.mp hK
      set A := B ∪ K.image (onLoopAtom rp)
      have hAsdiff : A \ onLoopAtoms rp = B := by
        ext a; simp only [A, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim id fun ⟨k, _, hEq⟩ => absurd (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) h2,
          fun ha => ⟨Or.inl ha, (Finset.mem_sdiff.mp (hBsub ha)).2⟩⟩
      have hAplaq : plaqAtomLinks A = plaqAtomLinks B := by
        rw [plaqAtomLinks_union, plaqAtomLinks_image_onLoopAtom, Finset.union_empty]
      have hAon : (Finset.univ : Finset (Fin rp.perim)).filter (fun k => onLoopAtom rp k ∈ A) = K := by
        ext k; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun hB' => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (Finset.mem_sdiff.mp (hBsub hB')).2)
          fun ⟨j, hj, hEq⟩ => onLoopAtom_injective rp hEq ▸ hj, fun hk => Or.inr ⟨k, hk, rfl⟩⟩
      have hAbare : (Finset.univ : Finset (Fin rp.perim)).filter (fun k => rectLinkAt rp k ∉ polymerLinks A) = free \ K := by
        have hAall : A ⊆ allOrbitAtoms L := Finset.union_subset (hBsub.trans Finset.sdiff_subset)
          (Finset.image_subset_iff.mpr fun k _ => onLoopAtom_mem_allOrbitAtoms rp k)
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, free,
          rectLinkAt_mem_polymerLinks_iff hAall, hAplaq, not_or]
        have hiff : onLoopAtom rp k ∈ A ↔ k ∈ K := by
          have := Finset.ext_iff.mp hAon k; simpa using this
        rw [hiff]
      simp only [numWeightE, bareLinksWeightE, bulkWeightE, hAsdiff, hAplaq, hAon, hAbare, hit]
      ring
    rw [Finset.sum_congr rfl hB_exp]
    exact congrArg Subtype.val (sum_offAtoms_sigma_eq_admissible rp fun A =>
      numWeightE (Nf := Nf) rp A U β κ * bareLinksWeightE (Nf := Nf) rp A U κ)
  rw [← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm, hmainE,
    EvenGrassmann.val_sum, Finset.mul_sum, map_sum]

/-- Numerator integral associated with a super-polymer family `Γ` (`A = Γ.biUnion id`). -/
def superIntegral (rp : RectParams L) (N Nf : ℕ) (β κ : ℝ) (Γ : Finset (Finset (OrbitAtom L))) : ℂ :=
  ∫ U : Config4D N L,
    rectWilsonLoopAt N rp U *
      berezinInt (gExp (massAll L Nf N) *
        (numWeightE (Nf := Nf) rp (Γ.biUnion id) U β κ * bareLinksWeightE (Nf := Nf) rp (Γ.biUnion id) U κ).1)
    ∂(μConfig4D N L)


end NumeratorExpansion

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
