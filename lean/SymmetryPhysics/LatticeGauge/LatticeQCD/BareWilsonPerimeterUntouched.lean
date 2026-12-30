/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterBlock

/-!
# Super-Polymer Activities, Untouched Pullout & Exterior Bare-Link Weights

Defines the unified super-polymer activity `zSuperC` / `zSuper`, proves exact bulk matching
`zSuper = zBulk` and factorization `superIntegral_insert_untouched` on untouched polymers,
and introduces the exterior bare-link weight `outerBareE`.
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

section SuperFactorization
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

lemma continuous_even_mul_cfg {F G : Config4D N L → EvenGrassmann (2 * nQ L Nf N)}
    (hF : ∀ S, Continuous fun U => (F U).1 S) (hG : ∀ S, Continuous fun U => (G U).1 S)
    (S : Finset (Fin (2 * nQ L Nf N))) : Continuous fun U => (F U * G U).1 S :=
  continuous_mul_cfg hF hG S

/-! ### 1. Unified Super-Polymer Activity & Disjoint Weight Multiplication -/

/-- Complex super-polymer activity `zSuperC S := superIntegral {S} / bareRingVal`. -/
def zSuperC (rp : RectParams L) (N Nf : ℕ) (β κ : ℝ) (S : Finset (OrbitAtom L)) : ℂ :=
  superIntegral rp N Nf β κ {S} / ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ)

/-- Real super-polymer activity `zSuper S := (zSuperC S).re`. -/
def zSuper (rp : RectParams L) (N Nf : ℕ) (β κ : ℝ) (S : Finset (OrbitAtom L)) : ℝ :=
  (zSuperC rp N Nf β κ S).re

lemma zSuperC_eq_ofReal (rp : RectParams L) (β κ : ℝ) (S : Finset (OrbitAtom L)) :
    zSuperC rp N Nf β κ S = (zSuper rp N Nf β κ S : ℂ) := by
  have him : (zSuperC rp N Nf β κ S).im = 0 := by
    unfold zSuperC
    rw [Complex.div_ofReal_im, superIntegral_im_eq_zero, zero_div]
  exact Complex.ext rfl (by simp [zSuper, him])

lemma disjoint_polymerLinks_of_disjoint_polymerSites {A₁ A₂ : Finset (OrbitAtom L)}
    (h : Disjoint (polymerSites A₁) (polymerSites A₂)) :
    Disjoint (polymerLinks A₁) (polymerLinks A₂) :=
  Finset.disjoint_left.mpr fun e he1 he2 => by
    rcases Finset.mem_biUnion.mp he1 with ⟨a₁, ha₁, hea₁⟩
    rcases Finset.mem_biUnion.mp he2 with ⟨a₂, ha₂, hea₂⟩
    exact Finset.disjoint_left.mp h
      (Finset.mem_biUnion.mpr ⟨a₁, ha₁, Finset.mem_biUnion.mpr ⟨e, hea₁, Finset.mem_insert_self _ _⟩⟩)
      (Finset.mem_biUnion.mpr ⟨a₂, ha₂, Finset.mem_biUnion.mpr ⟨e, hea₂, Finset.mem_insert_self _ _⟩⟩)

lemma numWeightE_union_of_disjoint (rp : RectParams L) {A₁ A₂ : Finset (OrbitAtom L)}
    (hA₁ : A₁ ⊆ allOrbitAtoms L) (_hA₂ : A₂ ⊆ allOrbitAtoms L)
    (hDisj : Disjoint (polymerSites A₁) (polymerSites A₂)) (U : Config4D N L) (β κ : ℝ) :
    numWeightE (Nf := Nf) rp (A₁ ∪ A₂) U β κ =
      numWeightE (Nf := Nf) rp A₁ U β κ * numWeightE (Nf := Nf) rp A₂ U β κ := by
  have hDisjA : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun a ha1 ha2 => by
    obtain ⟨v, hv⟩ := atomSites_nonempty (hA₁ ha1)
    exact Finset.disjoint_left.mp hDisj (Finset.mem_biUnion.mpr ⟨a, ha1, hv⟩) (Finset.mem_biUnion.mpr ⟨a, ha2, hv⟩)
  have hDisjL := disjoint_polymerLinks_of_disjoint_polymerSites hDisj
  have h1 : (A₁ ∪ A₂) \ onLoopAtoms rp = (A₁ \ onLoopAtoms rp) ∪ (A₂ \ onLoopAtoms rp) := Finset.union_sdiff_distrib ..
  have h1d : Disjoint (A₁ \ onLoopAtoms rp) (A₂ \ onLoopAtoms rp) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset (Finset.disjoint_of_subset_right Finset.sdiff_subset hDisjA)
  have h2 : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks (A₁ ∪ A₂)) =
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A₁) ∪
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A₂) := by
    ext k; simp [plaqAtomLinks_union]
  have h2d : Disjoint ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A₁)
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks A₂) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 =>
      Finset.disjoint_left.mp hDisjL (plaqAtomLinks_subset_polymerLinks A₁ (Finset.mem_filter.mp hk1).2)
        (plaqAtomLinks_subset_polymerLinks A₂ (Finset.mem_filter.mp hk2).2)
  have h3 : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A₁ ∪ A₂) =
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A₁) ∪
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A₂) := by
    ext k; simp
  have h3d : Disjoint ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A₁)
      ((Finset.univ : Finset (Fin rp.perim)).filter fun k => onLoopAtom rp k ∈ A₂) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 =>
      Finset.disjoint_left.mp hDisjA (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
  unfold numWeightE
  rw [h1, Finset.prod_union h1d, h2, Finset.prod_union h2d, h3, Finset.prod_union h3d]; ring

/-! ### 2. Untouched Super-Polymer Pullout & Exact Bulk Matching -/

lemma disjoint_rectVertSet_of_touchIdx_empty {rp : RectParams L} {S : Finset (OrbitAtom L)}
    (hT : touchIdx rp S = ∅) : Disjoint (polymerSites S) (rectVertSet rp) :=
  Finset.disjoint_right.mpr fun v hv hvS => by
    rcases Finset.mem_image.mp hv with ⟨k, _, rfl⟩
    have hm : k.1 ∈ touchIdx rp S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.2, k.2, hvS⟩
    rw [hT] at hm; exact Finset.notMem_empty _ hm

lemma disjoint_rectLinkSet_of_touchIdx_empty {rp : RectParams L} {S : Finset (OrbitAtom L)}
    (hT : touchIdx rp S = ∅) : Disjoint (polymerLinks S) (rectLinkSet rp) :=
  Finset.disjoint_right.mpr fun e he heS => by
    rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
    rcases Finset.mem_biUnion.mp heS with ⟨a, ha, hea⟩
    exact Finset.disjoint_left.mp (disjoint_rectVertSet_of_touchIdx_empty hT)
      (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨rectLinkAt rp k, hea, rectVertAt_mem_linkSites_rectLinkAt rp k⟩⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma superIntegral_insert_untouched (rp : RectParams L) {S : Finset (OrbitAtom L)}
    {Γ' : Finset (Finset (OrbitAtom L))} (hS : S ∈ SuperBox rp) (hΓ' : Γ' ⊆ SuperBox rp)
    (hNotIn : S ∉ Γ') (hComp : IsCompatible (superIncompat rp) (insert S Γ'))
    (hT : touchIdx rp S = ∅) (β κ : ℝ) :
    superIntegral rp N Nf β κ (insert S Γ') = zBulkC N Nf β κ S * superIntegral rp N Nf β κ Γ' := by
  set A' := Γ'.biUnion id
  have hSall : S ⊆ allOrbitAtoms L := (mem_SuperBox.mp hS).1
  have hA'all : A' ⊆ allOrbitAtoms L := Finset.biUnion_subset.mpr fun S' hS' => (mem_SuperBox.mp (hΓ' hS')).1
  have hbiU : (insert S Γ').biUnion id = S ∪ A' := Finset.biUnion_insert ..
  have hDisjVA' : Disjoint (polymerSites S) (polymerSites A') := by
    refine Finset.disjoint_right.mpr fun v hvA' hvS => ?_
    rcases Finset.mem_biUnion.mp hvA' with ⟨a, ha, hva⟩; rcases Finset.mem_biUnion.mp ha with ⟨S', hS', haS'⟩
    have hne : S ≠ S' := fun h => hNotIn (h ▸ hS')
    exact hComp S (Finset.mem_insert_self _ _) S' (Finset.mem_insert_of_mem hS') hne
      (Or.inl (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hvS, Finset.mem_biUnion.mpr ⟨a, haS', hva⟩⟩)))
  have hDisjVR : Disjoint (polymerSites S) (rectVertSet rp) := disjoint_rectVertSet_of_touchIdx_empty hT
  have hDisjV : Disjoint (polymerSites S) (polymerSites A' ∪ rectVertSet rp) :=
    Finset.disjoint_union_right.mpr ⟨hDisjVA', hDisjVR⟩
  have hDisjE : Disjoint (polymerLinks S) (polymerLinks A' ∪ rectLinkSet rp) :=
    Finset.disjoint_union_right.mpr ⟨disjoint_polymerLinks_of_disjoint_polymerSites hDisjVA',
      disjoint_rectLinkSet_of_touchIdx_empty hT⟩
  have hbare_eq : ∀ U : Config4D N L, bareLinksWeightE (Nf := Nf) rp (S ∪ A') U κ = bareLinksWeightE (Nf := Nf) rp A' U κ := fun U => by
    unfold bareLinksWeightE
    refine Finset.prod_congr (Finset.filter_congr fun k _ => ?_) fun _ _ => rfl
    have hnotS : rectLinkAt rp k ∉ polymerLinks S := fun hm =>
      Finset.disjoint_left.mp (disjoint_rectLinkSet_of_touchIdx_empty hT) hm (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    unfold polymerLinks; rw [Finset.union_biUnion, Finset.mem_union, not_or]
    exact ⟨fun h => h.2, fun h => ⟨hnotS, h⟩⟩
  have hW_cont : Continuous fun U : Config4D N L => rectWilsonLoopAt N rp U := by
    unfold rectWilsonLoopAt; simp_rw [← rectArcMat_zero_full rp, Matrix.trace, Matrix.diag]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_rectArcMat_entry rp 0 rp.perim i i)
  have hG_cont : ∀ T, Continuous fun U : Config4D N L =>
      (rectWilsonLoopAt N rp U • (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1) T := fun T => by
    simp only [Grassmann.smul_apply]
    exact hW_cont.mul (continuous_mul_cfg (continuous_numWeightE (Nf := Nf) rp A' β κ) (continuous_bareLinksWeightE (Nf := Nf) rp A' κ) T)
  have hG_supp : ∀ U : Config4D N L,
      SupportedOn (polymerSites A' ∪ rectVertSet rp)
        (rectWilsonLoopAt N rp U • (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1) := fun U => by
    refine supportedOn_smul _ (by
      rw [EvenGrassmann.val_mul]
      refine supportedOn_mul (supportedOn_mono Finset.subset_union_left (supportedOn_numWeightE rp A' U β κ))
        (supportedOn_mono Finset.subset_union_right ?_)
      unfold bareLinksWeightE
      induction ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks A') using Finset.induction_on with
      | empty => simp; exact supportedOn_one _
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, EvenGrassmann.val_mul]
        refine supportedOn_mul (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp k _ κ)) ih
        rcases rectLinkAt_geom rp k with ⟨ht, hf⟩
        cases hb : (rectOrientedLinkAt rp k).2
        · simp only [linkSites4D, (hf hb).2.1, (hf hb).2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp only [linkSites4D, (ht hb).2.1, (ht hb).2.2.1, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hG_dep : ∀ U V : Config4D N L, (∀ e ∉ polymerLinks S, U e = V e) →
      rectWilsonLoopAt N rp U • (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1 =
      rectWilsonLoopAt N rp V • (numWeightE (Nf := Nf) rp A' V β κ * bareLinksWeightE (Nf := Nf) rp A' V κ).1 := fun U V h => by
    have hW : rectWilsonLoopAt N rp U = rectWilsonLoopAt N rp V := by
      unfold rectWilsonLoopAt; rw [← rectArcMat_zero_full rp, ← rectArcMat_zero_full rp]
      congr 2; exact rectArcMat_linkDep rp 0 rp.perim fun j _ =>
        h _ fun hm => Finset.disjoint_left.mp hDisjE hm (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hN : numWeightE (Nf := Nf) rp A' U β κ = numWeightE (Nf := Nf) rp A' V β κ :=
      numWeightE_linkDep rp A' β κ fun e he => h e fun hm => Finset.disjoint_left.mp hDisjE hm (Finset.mem_union_left _ he)
    have hB : bareLinksWeightE (Nf := Nf) rp A' U κ = bareLinksWeightE (Nf := Nf) rp A' V κ :=
      Finset.prod_congr rfl fun k _ => by
        rw [h _ fun hm => Finset.disjoint_left.mp hDisjE hm (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
    rw [hW, hN, hB]
  have hLHS : superIntegral rp N Nf β κ (insert S Γ') =
      berezinInt (gIntCfg N fun U : Config4D N L =>
        gExp (massAll L Nf N) *
          ((bulkWeightE (Nf := Nf) S U β κ).1 *
            (rectWilsonLoopAt N rp U • (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1))) := by
    unfold superIntegral; rw [hbiU]
    change _ = ∫ U : Config4D N L, berezinInt _ ∂(μConfig4D N L)
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [numWeightE_union_of_disjoint rp hSall hA'all hDisjVA', numWeightE_eq_bulkWeightE_of_untouched hT, hbare_eq U,
      mul_assoc, EvenGrassmann.val_mul, ← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm]; rfl
  have hRHS : superIntegral rp N Nf β κ Γ' =
      berezinInt (gIntCfg N fun U : Config4D N L =>
        gExp (massAll L Nf N) *
          (rectWilsonLoopAt N rp U • (numWeightE (Nf := Nf) rp A' U β κ * bareLinksWeightE (Nf := Nf) rp A' U κ).1)) := by
    unfold superIntegral; change _ = ∫ U : Config4D N L, berezinInt _ ∂(μConfig4D N L)
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm]; rfl
  have hme0 : ∀ V : Finset (Site4D L), massOn (Nf := Nf) (N := N) V ∅ = 0 := fun V => by
    unfold massOn massAt; simp [qBar, qPsi, psiBar_mul_psi_empty]
  have h1 : superIntegral rp N Nf β κ (insert S Γ') • (1 : Grassmann (2 * nQ L Nf N)) =
      (zBulkC N Nf β κ S * superIntegral rp N Nf β κ Γ') • 1 := by
    rw [hLHS, gIntCfg_const_mul _ _ (continuous_mul_cfg (continuous_bulkWeightE S β κ) hG_cont),
      berezinInt_massAll_eq_berezinOn (polymerSites S ∪ (polymerSites A' ∪ rectVertSet rp))
        (gIntCfg_supportedOn _ fun U => supportedOn_mul
          (supportedOn_mono Finset.subset_union_left (supportedOn_bulkWeightE S U β κ))
          (supportedOn_mono Finset.subset_union_right (hG_supp U))),
      gIntCfg_mul_of_disjoint_linkDeps (N := N) (polymerLinks S)
        (fun U V h => congrArg Subtype.val (bulkWeightE_linkDep S β κ h)) hG_dep
        (continuous_bulkWeightE S β κ) hG_cont,
      berezinOn_union hDisjV, massOn, Finset.sum_union hDisjV, ← massOn, ← massOn,
      gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _)]
    have hcm := (isEven_gExp (isEven_massOn (Nf := Nf) (N := N) (polymerSites A' ∪ rectVertSet rp))).mul_comm
      (gIntCfg N fun U : Config4D N L => (bulkWeightE (Nf := Nf) S U β κ).1)
    rw [mul_assoc, ← mul_assoc (gExp (massOn (polymerSites A' ∪ rectVertSet rp))), hcm,
      mul_assoc (gIntCfg N fun U : Config4D N L => (bulkWeightE (Nf := Nf) S U β κ).1),
      ← mul_assoc (gExp (massOn (polymerSites S))),
      berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint
        (supportedOn_mul (supportedOn_gExp (supportedOn_massOn _)) (gIntCfg_supportedOn _ fun U => supportedOn_bulkWeightE S U β κ)) hDisjV),
      ← berezinInt_massAll_eq_berezinOn (polymerSites A' ∪ rectVertSet rp) (gIntCfg_supportedOn _ hG_supp),
      ← gIntCfg_const_mul _ _ hG_cont, ← hRHS, Algebra.mul_smul_comm, mul_one, berezinOn_smul,
      ← gIntCfg_const_mul _ _ (continuous_bulkWeightE S β κ), ← zBulkC_eq_berezinOn, smul_smul,
      mul_comm (superIntegral rp N Nf β κ Γ')]
  simpa [one_apply] using congrArg (fun x : Grassmann (2 * nQ L Nf N) => x ∅) h1

lemma zSuperC_eq_zBulkC_of_untouched (hN : 2 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : 0 < κ)
    (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp) (hT : touchIdx rp S = ∅) (β : ℝ) :
    zSuperC rp N Nf β κ S = zBulkC N Nf β κ S := by
  have h1 := superIntegral_insert_untouched (N := N) (Nf := Nf) rp hS (Finset.empty_subset _) (Finset.notMem_empty S)
    (fun a ha b hb hne => absurd (by simp at ha hb; rw [ha, hb]) hne) hT β κ
  have hne : ((bareRingVal N Nf rp.perim κ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (bareRingVal_pos (by omega) hNf hκ).ne'
  rw [zSuperC, show ({S} : Finset (Finset (OrbitAtom L))) = insert S ∅ from rfl, h1, superIntegral_empty hN,
    mul_div_cancel_right₀ _ hne]

lemma zSuper_eq_zBulk_of_untouched (hN : 2 ≤ N) (hNf : 1 ≤ Nf) {κ : ℝ} (hκ : 0 < κ)
    (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp) (hT : touchIdx rp S = ∅) (β : ℝ) :
    zSuper rp N Nf β κ S = zBulk N Nf β κ S := by
  unfold zSuper zBulk; rw [zSuperC_eq_zBulkC_of_untouched hN hNf hκ rp hS hT β]

/-! ### 3. Innermost Touching Super-Polymer Factorization -/

/-- Exterior bare boundary links in `[b + 1, a + P - 1)` outside `polymerLinks A'`. -/
def outerBareE (rp : RectParams L) (A' : Finset (OrbitAtom L)) (a b : ℕ) (U : Config4D N L) (κ : ℝ) :
    EvenGrassmann (2 * nQ L Nf N) :=
  ∏ j ∈ (Finset.Ico (b + 1) (a + rp.perim - 1)).filter (fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A'),
    bareOppE (Nf := Nf) rp (rectIdx rp j) (U (rectLinkAt rp (rectIdx rp j))) κ

lemma continuous_outerBareE (rp : RectParams L) (A' : Finset (OrbitAtom L)) (a b : ℕ) (κ : ℝ)
    (S : Finset (Fin (2 * nQ L Nf N))) :
    Continuous fun U : Config4D N L => (outerBareE (Nf := Nf) rp A' a b U κ).1 S := by
  unfold outerBareE
  induction ((Finset.Ico (b + 1) (a + rp.perim - 1)).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A') using Finset.induction_on generalizing S with
  | empty => exact continuous_const
  | insert j s hj ih =>
    simp_rw [Finset.prod_insert hj, EvenGrassmann.val_mul]
    exact continuous_mul_cfg (continuous_bareOppG_cfg rp (rectIdx rp j) κ) ih S

lemma supportedOn_outerBareE (rp : RectParams L) (A' : Finset (OrbitAtom L)) {a b : ℕ}
    (_hab : a ≤ b) (_hbP : b < rp.perim) (_hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1)) (U : Config4D N L) (κ : ℝ) :
    SupportedOn (rectVertSet rp \ innerVerts rp a b) (outerBareE (Nf := Nf) rp A' a b U κ).1 := by
  have hstep : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.Ico (b + 1) (a + rp.perim - 1)) →
      SupportedOn (rectVertSet rp \ innerVerts rp a b)
        (∏ j ∈ s, bareOppE (Nf := Nf) rp (rectIdx rp j) (U (rectLinkAt rp (rectIdx rp j))) κ).1 := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp; exact supportedOn_one _
    | insert j s hj ih =>
      intro hs; rw [Finset.prod_insert hj, EvenGrassmann.val_mul]
      refine supportedOn_mul (supportedOn_mono (fun v hv => ?_) (supportedOn_bareOppG rp (rectIdx rp j) _ κ))
        (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      have hjI := Finset.mem_Ico.mp (hs j (Finset.mem_insert_self j s))
      have hnotIn : ∀ m : ℕ, b + 1 ≤ m → m ≤ a + rp.perim - 1 → rectVertAt rp (rectIdx rp m) ∉ innerVerts rp a b := fun m hm1 hm2 hm => by
        rcases Finset.mem_image.mp hm with ⟨t, ht, heq⟩; have htI := Finset.mem_Icc.mp ht
        have hne := rectIdx_add_ne_of_lt rp (a := 0) (i := t) (j := m) (by omega) (by omega)
        simp only [zero_add] at hne; exact hne (rectVertAt_injective rp heq)
      rcases rectLinkAt_geom rp (rectIdx rp j) with ⟨ht, hf⟩
      cases hb' : (rectOrientedLinkAt rp (rectIdx rp j)).2
      · simp only [linkSites4D, (hf hb').2.1, (hf hb').2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotIn (j + 1) (by omega) (by omega)⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotIn j hjI.1 (by omega)⟩
      · simp only [linkSites4D, (ht hb').2.1, (ht hb').2.2.1, rectNextIdx_rectIdx, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotIn j hjI.1 (by omega)⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hnotIn (j + 1) (by omega) (by omega)⟩
  exact hstep _ fun j hj => (Finset.mem_filter.mp hj).1

lemma rectIdx_injOn_filter_Ico (rp : RectParams L) {u v : ℕ} (huv : v - u ≤ rp.perim)
    (P : ℕ → Prop) [DecidablePred P] :
    Set.InjOn (rectIdx rp) (((Finset.Ico u v).filter P : Finset ℕ) : Set ℕ) := fun i hi j hj heq => by
  have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
  have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact rectIdx_add_ne_of_lt rp (a := 0) hlt (by omega) (by simpa using heq)
  · exact rectIdx_add_ne_of_lt rp (a := 0) hgt (by omega) (by simpa using heq.symm)

lemma bareLinksWeightE_split_outer (rp : RectParams L) (A' : Finset (OrbitAtom L)) {a b : ℕ}
    (hab : a ≤ b) (hbP : b < rp.perim) (hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (hlink_not_A' : ∀ j, a ≤ j → j ≤ b → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A')
    (hlink_aPrev_not_A' : rectLinkAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerLinks A')
    (U : Config4D N L) (κ : ℝ) :
    bareLinksWeightE (Nf := Nf) rp A' U κ =
      bareArcE (Nf := Nf) rp (a + rp.perim - 1) (b - a + 2) U κ * outerBareE (Nf := Nf) rp A' a b U κ := by
  have hP := rp.perim_pos; set aPrev := a + rp.perim - 1; set len := b - a + 2
  unfold bareLinksWeightE bareArcE outerBareE
  set S_bare := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks A'
  set S_arc := (Finset.range len).image fun j => rectIdx rp (aPrev + j)
  set S_out := ((Finset.Ico (b + 1) aPrev).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A').image (rectIdx rp)
  have hsub_arc : S_arc ⊆ S_bare := fun k hk => by
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩; have hjL := Finset.mem_range.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hj0 : j = 0; (subst hj0; simpa using hlink_aPrev_not_A')
    have heq : rectIdx rp (aPrev + j) = rectIdx rp (a + j - 1) :=
      Fin.ext (by simp [rectIdx, show aPrev + j = (a + j - 1) + rp.perim by omega])
    rw [heq]; exact hlink_not_A' (a + j - 1) (by omega) (by omega)
  have hpart : S_bare = S_arc ∪ S_out := by
    ext k; rw [Finset.mem_union]; constructor
    · intro hk; have hkN := (Finset.mem_filter.mp hk).2
      by_cases h1 : k.1 < a
      · by_cases h2 : k.1 = a - 1
        · left; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext (by simp [rectIdx, aPrev, h2, Nat.mod_eq_of_lt (show a - 1 < rp.perim by omega), show a + rp.perim - 1 = (a - 1) + rp.perim by omega])⟩
        · right; refine Finset.mem_image.mpr ⟨k.1 + rp.perim, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
          simpa [show rectIdx rp (k.1 + rp.perim) = k from Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])] using hkN
      · by_cases h2 : k.1 ≤ b
        · left; exact Finset.mem_image.mpr ⟨k.1 - a + 1, Finset.mem_range.mpr (by omega), Fin.ext (by simp [rectIdx, show aPrev + (k.1 - a + 1) = k.1 + rp.perim by omega, Nat.mod_eq_of_lt k.2])⟩
        · by_cases h3 : a = 0 ∧ k.1 = rp.perim - 1
          · left; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), Fin.ext (by simp [rectIdx, aPrev, h3.1, h3.2, Nat.mod_eq_of_lt (show rp.perim - 1 < rp.perim by omega)])⟩
          · right; refine Finset.mem_image.mpr ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
            simpa [show rectIdx rp k.1 = k from Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])] using hkN
    · rintro (h1 | h2)
      · exact hsub_arc h1
      · rcases Finset.mem_image.mp h2 with ⟨j, hj, rfl⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hdj : Disjoint S_arc S_out := Finset.disjoint_left.mpr fun k h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨m, hm, heq⟩
    have hjL := Finset.mem_range.mp hj; have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    by_cases hjm : m < aPrev + j
    · exact rectIdx_add_ne_of_lt rp (a := 0) (i := m) (j := aPrev + j) hjm (by omega) (by simpa using heq)
    · exact rectIdx_add_ne_of_lt rp (a := 0) (i := aPrev + j) (j := m) (by omega) (by omega) (by simpa using heq.symm)
  rw [hpart, Finset.prod_union hdj]; congr 1
  · exact Finset.prod_image fun i hi j hj heq => by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact rectIdx_add_ne_of_lt rp hlt (by have := Finset.mem_range.mp hj; omega) heq
      · exact rectIdx_add_ne_of_lt rp hgt (by have := Finset.mem_range.mp hi; omega) heq.symm
  · exact Finset.prod_image (rectIdx_injOn_filter_Ico rp (by omega) _)

lemma bareLinksWeightE_split_insert (rp : RectParams L) (S₀ A' : Finset (OrbitAtom L)) {a b : ℕ}
    (hab : a ≤ b) (hbP : b < rp.perim) (hNotFull : ¬ (a = 0 ∧ b = rp.perim - 1))
    (hlink_not_S₀ : ∀ j, b ≤ j → j ≤ a + rp.perim - 1 → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀)
    (hlink_not_A' : ∀ j, a ≤ j → j ≤ b → rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A')
    (hlink_aPrev_not_A' : rectLinkAt rp (rectIdx rp (a + rp.perim - 1)) ∉ polymerLinks A')
    (U : Config4D N L) (κ : ℝ) :
    bareLinksWeightE (Nf := Nf) rp (S₀ ∪ A') U κ =
      bareOppE (Nf := Nf) rp (rectIdx rp b) (U (rectLinkAt rp (rectIdx rp b))) κ *
      bareOppE (Nf := Nf) rp (rectIdx rp (a + rp.perim - 1)) (U (rectLinkAt rp (rectIdx rp (a + rp.perim - 1)))) κ *
      innerBareE (Nf := Nf) rp S₀ a b U κ * outerBareE (Nf := Nf) rp A' a b U κ := by
  have hP := rp.perim_pos; set aPrev := a + rp.perim - 1
  set K_bare := (Finset.Ico a b).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks S₀
  have hbare_set : ((Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∉ polymerLinks (S₀ ∪ A')) =
      ({rectIdx rp b, rectIdx rp aPrev} ∪ K_bare.image (rectIdx rp)) ∪
      ((Finset.Ico (b + 1) aPrev).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A').image (rectIdx rp) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, polymerLinks, Finset.union_biUnion, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hkS, hkA'⟩
      by_cases h1 : k.1 < a
      · by_cases h2 : k.1 = a - 1
        · left; left; right; exact Fin.ext (by simp [rectIdx, aPrev, h2, Nat.mod_eq_of_lt (show a - 1 < rp.perim by omega), show a + rp.perim - 1 = (a - 1) + rp.perim by omega])
        · right; refine ⟨k.1 + rp.perim, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
          rw [show rectIdx rp (k.1 + rp.perim) = k from Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])]; exact hkA'
      · by_cases h2 : k.1 < b
        · left; right; refine ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, h2⟩, ?_⟩, Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
          rw [show rectIdx rp k.1 = k from Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])]; exact hkS
        · by_cases h3 : k.1 = b
          · left; left; left; exact Fin.ext (by simp [rectIdx, h3, Nat.mod_eq_of_lt hbP])
          · by_cases h4 : a = 0 ∧ k.1 = rp.perim - 1
            · left; left; right; exact Fin.ext (by simp [rectIdx, aPrev, h4.1, h4.2, Nat.mod_eq_of_lt (show rp.perim - 1 < rp.perim by omega)])
            · right; refine ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])⟩
              rw [show rectIdx rp k.1 = k from Fin.ext (by simp [rectIdx, Nat.mod_eq_of_lt k.2])]; exact hkA'
    · rintro (((rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact ⟨hlink_not_S₀ b le_rfl (by omega), hlink_not_A' b hab le_rfl⟩
      · exact ⟨hlink_not_S₀ aPrev (by omega) le_rfl, hlink_aPrev_not_A'⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjI, hjS⟩
        exact ⟨hjS, hlink_not_A' j (Finset.mem_Ico.mp hjI).1 (by have := (Finset.mem_Ico.mp hjI).2; omega)⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjI, hjA'⟩
        exact ⟨hlink_not_S₀ j (by have := (Finset.mem_Ico.mp hjI).1; omega) (by have := (Finset.mem_Ico.mp hjI).2; omega), hjA'⟩
  have hne_ba : rectIdx rp b ≠ rectIdx rp aPrev := by
    simpa using rectIdx_add_ne_of_lt rp (a := 0) (i := b) (j := aPrev) (by omega) (by omega)
  have hdj1 : Disjoint ({rectIdx rp b, rectIdx rp aPrev} : Finset (Fin rp.perim)) (K_bare.image (rectIdx rp)) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := b) hI.2 (by omega) (by simpa using heq)
    · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := aPrev) (by omega) (by omega) (by simpa using heq)
  have hdj2 : Disjoint ({rectIdx rp b, rectIdx rp aPrev} ∪ K_bare.image (rectIdx rp))
      (((Finset.Ico (b + 1) aPrev).filter fun j => rectLinkAt rp (rectIdx rp j) ∉ polymerLinks A').image (rectIdx rp)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, Finset.disjoint_left.mpr fun k h1 h2 => ?_⟩
    · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact rectIdx_add_ne_of_lt rp (a := 0) (i := b) (j := j) (by omega) (by omega) (by simpa using heq.symm)
    · rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩; have hI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact rectIdx_add_ne_of_lt rp (a := 0) (i := j) (j := aPrev) hI.2 (by omega) (by simpa using heq)
    · rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
      have hI1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1; have hI2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      exact rectIdx_add_ne_of_lt rp (a := 0) (i := i) (j := j) (by omega) (by omega) (by simpa using heq.symm)
  unfold bareLinksWeightE innerBareE outerBareE
  rw [hbare_set, Finset.prod_union hdj2, Finset.prod_union hdj1, Finset.prod_pair hne_ba]
  congr 1
  · congr 1; exact Finset.prod_image (rectIdx_injOn_filter_Ico rp (by omega) _)
  · exact Finset.prod_image (rectIdx_injOn_filter_Ico rp (by omega) _)

end SuperFactorization

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
