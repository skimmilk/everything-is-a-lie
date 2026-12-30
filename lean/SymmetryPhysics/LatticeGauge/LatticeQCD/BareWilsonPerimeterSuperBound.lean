/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterTouchSeg

/-!
# Uniform Super-Polymer Activity Bound (`N ≥ 3`, All `N_f ≥ 1`)

Proves `abs_zSuper_le : |zSuper rp N Nf β κ S| ≤ (superEps N Nf β κ) ^ S.card` uniformly over all
4D boxes `L`, all rectangle sizes `R, T ≥ 1`, and all `S ∈ SuperBox rp`, using the sorted
boundary-touching vertex partition into bare arcs, admissible on-loop remainder links, and
plaquette-covered boundary links.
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

section SuperActivityBound
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

private lemma supportedOn_plaqHopProd (rp : RectParams L) {S : Finset (OrbitAtom L)}
    (K : Finset (Fin rp.perim)) (hK : ∀ k ∈ K, rectLinkAt rp k ∈ plaqAtomLinks S)
    (U : Config4D N L) (κ : ℝ) :
    SupportedOn (polymerSites S)
      (∏ k ∈ K, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)).1 :=
  supportedOn_prod_even (polymerSites S) K _ fun k hk => by
    rw [EvenGrassmann.val_gExpE]
    exact supportedOn_mono (fun v hv => by
      rcases Finset.mem_biUnion.mp (plaqAtomLinks_subset_polymerLinks S (hK k hk)) with ⟨a, haS, hea⟩
      exact Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_biUnion.mpr ⟨_, hea, hv⟩⟩)
      (supportedOn_gExp (supportedOn_linkHoppingG _ _ _))

private lemma abs_zSuper_per_color_le (hN : 3 ≤ N) {β κ : ℝ} (hβ : 0 ≤ β)
    (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4) (hκ0 : 0 < κ) (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2)
    (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp)
    (hm1 : 1 ≤ (touchSort rp S).length) (c : Fin (touchSort rp S).length → Fin N) :
    let m := (touchSort rp S).length
    let cNext : Fin m → Fin N := fun j => c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    let n_p := (S.filter fun a => a.isLeft = true).card
    let n_l_off := ((S \ onLoopAtoms rp).filter fun a => a.isLeft = false).card
    ‖berezinInt (gIntCfg N fun U : Config4D N L =>
      gExp (massAll L Nf N) *
        ((∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
          (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1))‖ ≤
    (16 * (Nf : ℝ) / (N : ℝ)) ^ (bareSegs rp S).card *
      (2 * κ) ^ (rp.perim - (plaqSegs rp S).card - (remSegs rp S).card) *
      (2 * (hopL1Bound N Nf κ) ^ 2) ^ (remSegs rp S).card *
      (2 : ℝ) ^ (plaqSegs rp S).card *
      (8 * (Real.exp (2 * β) - 1)) ^ n_p *
      (8 * hopL1Bound N Nf κ) ^ n_l_off := by
  intro m cNext n_p n_l_off
  obtain ⟨hts_mem, hts_ltP, _⟩ := touchSort_props rp S
  obtain ⟨hdj_BR, hdj_BP, hdj_RP, hpart, hstart_inj, _, hK_plaq_eq, _⟩ := seg_partition_props (N := N) (Nf := Nf) rp hS hm1
  have hSall := (mem_SuperBox.mp hS).1
  let K_plaq := (Finset.univ : Finset (Fin rp.perim)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S
  let bareSegE := segBareE (Nf := Nf) rp S hm1 c κ
  let remSegE := segRemE (Nf := Nf) rp S hm1 c κ
  let restE := segRestE (Nf := Nf) rp S hm1 c β κ
  obtain ⟨hcont_bare, hcont_rest, hcont_tot, hfac_all⟩ := seg_cont_and_fac_eq (N := N) (Nf := Nf) rp hS hm1 c β κ
  let V_mid : Fin m → Finset (Site4D L) := fun j => bareArcMidSites rp (segStart rp S j) (segLen rp S j)
  let G_bare : Fin m → EvenGrassmann (2 * nQ L Nf N) := fun j =>
    ⟨bareArcG (Nf := Nf) rp (segStart rp S j) (segLen rp S j) (c j) (cNext j) κ, by
      unfold bareArcG
      exact ((IsEven.sum fun _ _ => IsEven.sum fun _ _ => IsEven.sum fun _ _ => (isEven_psiBar_mul_psi _ _).smul _).smul _).smul _⟩
  have hdisj_Vmid : Set.PairwiseDisjoint (bareSegs rp S : Set (Fin m)) V_mid := fun j₁ _ j₂ _ hne =>
    Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
      have := (seg_cover_unique rp S hm1 (rectIdx rp (segStart rp S j₁ + r₁))).unique
        (y₁ := ⟨j₁, ⟨r₁, (Finset.mem_Ioo.mp hr₁).2⟩⟩) (y₂ := ⟨j₂, ⟨r₂, (Finset.mem_Ioo.mp hr₂).2⟩⟩) rfl (rectVertAt_injective rp heq)
      exact hne (congrArg Sigma.fst this)
  have hVmid_disj_S : Disjoint ((bareSegs rp S).biUnion V_mid) (polymerSites S) :=
    Finset.disjoint_left.mpr fun v hv hS' => by
      rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
      rcases Finset.mem_image.mp hvj with ⟨r, hr, rfl⟩
      exact seg_noTouch rp S j (Finset.mem_Ioo.mp hr).1 (Finset.mem_Ioo.mp hr).2 hS'
  have hend_in_S : ∀ j : Fin m, rectVertAt rp (rectIdx rp (segStart rp S j)) ∈ polymerSites S ∧
      rectVertAt rp (rectIdx rp (segStart rp S j + segLen rp S j)) ∈ polymerSites S := fun j => by
    have h1 : rectVertAt rp (rectIdx rp (segStart rp S j)) ∈ polymerSites S := by
      have := (Finset.mem_filter.mp (hts_mem j)).2.2; simpa [segStart, rectIdx, Nat.mod_eq_of_lt (hts_ltP j)] using this
    have hnxt : rectIdx rp (segStart rp S j + segLen rp S j) = rectIdx rp (segStart rp S ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) := by
      have hltS := (segLen_bounds rp S j).1; unfold segLen segStart segEnd
      split_ifs with h
      · have hmod : (j.1 + 1) % m = j.1 + 1 := Nat.mod_eq_of_lt h
        have hadd : (touchSort rp S)[j.1] + ((touchSort rp S)[j.1 + 1] - (touchSort rp S)[j.1]) = (touchSort rp S)[j.1 + 1] := by
          unfold segStart segEnd at hltS; rw [dif_pos h] at hltS; omega
        apply Fin.ext; simp only [rectIdx, hadd]; congr 2; exact hmod.symm
      · have hm_eq : (j.1 + 1) % m = 0 := by
          have heq : j.1 + 1 = m := by omega
          rw [heq, Nat.mod_self]
        have hadd : (touchSort rp S)[j.1] + ((touchSort rp S)[0]'(by omega) + rp.perim - (touchSort rp S)[j.1]) =
            (touchSort rp S)[0]'(by omega) + rp.perim := by
          unfold segStart segEnd at hltS; rw [dif_neg h] at hltS; omega
        apply Fin.ext; simp only [rectIdx, hadd, Nat.add_mod_right]; congr 2; exact hm_eq.symm
    exact ⟨h1, by rw [hnxt]; have := (Finset.mem_filter.mp (hts_mem ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)).2.2; simpa [segStart, rectIdx, Nat.mod_eq_of_lt (hts_ltP ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)] using this⟩
  have hH_supp : SupportedOn (polymerSites S) ((∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 * (gIntCfgE N restE).1) := by
    have h1 : SupportedOn (polymerSites S) (∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 :=
      supportedOn_prod_even (polymerSites S) (remSegs rp S) _ fun j hj =>
        gIntCfg_supportedOn _ fun U => by
          dsimp only [remSegE, segRemE]; rw [smulE_val]
          exact supportedOn_smul _ (supportedOn_mono (fun v hv =>
            Finset.mem_biUnion.mpr ⟨onLoopAtom rp (rectIdx rp (segStart rp S j)), (Finset.mem_filter.mp hj).2.2,
              Finset.mem_biUnion.mpr ⟨_, Finset.mem_singleton_self _, hv⟩⟩) (supportedOn_remLoopG rp _ _ κ))
    have h2 : SupportedOn (polymerSites S) (gIntCfgE N restE).1 :=
      gIntCfg_supportedOn _ fun U => by
        dsimp only [restE, segRestE]; rw [smulE_val]
        refine supportedOn_smul _ ?_
        rw [EvenGrassmann.val_mul]
        refine supportedOn_mul ?_ ?_
        · change SupportedOn (polymerSites S) (bulkWeightE (Nf := Nf) (S \ onLoopAtoms rp) U β κ).1
          exact supportedOn_mono (Finset.biUnion_subset_biUnion_of_subset_left atomSites Finset.sdiff_subset)
            (supportedOn_bulkWeightE (S \ onLoopAtoms rp) U β κ)
        · exact supportedOn_plaqHopProd (Nf := Nf) rp K_plaq (fun k hk => (Finset.mem_filter.mp hk).2) U κ
    exact supportedOn_mul h1 h2
  have hbare_supp : ∀ j : Fin m, SupportedOn (V_mid j ∪ {rectVertAt rp (rectIdx rp (segStart rp S j)), rectVertAt rp (rectIdx rp (segStart rp S j + segLen rp S j))})
      (gIntCfgE N (bareSegE j)).1 := fun j => gIntCfg_supportedOn _ fun U => supportedOn_smul _ (supportedOn_bareArcE_ends rp _ _ U κ)
  have hGbare_supp : ∀ j : Fin m, SupportedOn {rectVertAt rp (rectIdx rp (segStart rp S j)), rectVertAt rp (rectIdx rp (segStart rp S j + segLen rp S j))}
      (G_bare j).1 := fun j => supportedOn_smul _ (supportedOn_smul _ (supportedOn_sum _ _ fun _ _ =>
    supportedOn_sum _ _ fun _ _ => supportedOn_sum _ _ fun _ _ => supportedOn_smul _
      (supportedOn_mul (supportedOn_qBar (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) _ _ _)
        (supportedOn_qPsi (Finset.mem_insert_self _ _) _ _ _))))
  have hbi_eq : berezinInt (gIntCfg N fun U : Config4D N L =>
        gExp (massAll L Nf N) *
          ((∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
            (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1)) =
      berezinInt (gExp (massAll L Nf N) *
        ((∏ j ∈ bareSegs rp S, G_bare j).1 * ((∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 * (gIntCfgE N restE).1))) := by
    have hme0 : ∀ W : Finset (Site4D L), massOn (Nf := Nf) (N := N) W ∅ = 0 := fun W => by
      unfold massOn massAt qBar qPsi
      simp only [Grassmann.sum_apply, psiBar_mul_psi_empty, Finset.sum_const_zero]
    have h1 : berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) *
            ((∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext j)) •
              (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1)) • (1 : Grassmann (2 * nQ L Nf N)) =
        berezinInt (gExp (massAll L Nf N) *
          ((∏ j ∈ bareSegs rp S, G_bare j).1 * ((∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 * (gIntCfgE N restE).1))) • 1 := by
      rw [gIntCfg_const_mul _ _ hcont_tot, hfac_all]
      rw [berezinInt_massAll_eq_berezinOn ((bareSegs rp S).biUnion V_mid ∪ polymerSites S)
          (supportedOn_mul (supportedOn_prod_even _ (bareSegs rp S) _ fun j hj => supportedOn_mono (fun v hv => by
            rcases Finset.mem_union.mp hv with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, h1⟩)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl; exact Finset.mem_union_right _ (hend_in_S j).1; exact Finset.mem_union_right _ (hend_in_S j).2) (hbare_supp j))
            (supportedOn_mono Finset.subset_union_right hH_supp)),
        berezinInt_massAll_eq_berezinOn (polymerSites S)
          (supportedOn_mul (supportedOn_prod_even _ (bareSegs rp S) _ fun j _ => supportedOn_mono (fun v hv => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl; exact (hend_in_S j).1; exact (hend_in_S j).2) (hGbare_supp j)) hH_supp)]
      rw [Finset.union_comm ((bareSegs rp S).biUnion V_mid) (polymerSites S),
        berezinOn_union hVmid_disj_S.symm, massOn, Finset.sum_union hVmid_disj_S.symm, ← massOn, ← massOn,
        gExp_add (hme0 _) (hme0 _) ((isEven_massOn _).mul_comm _), mul_assoc,
        berezinOn_supportedOff_mul_left (supportedOff_of_supportedOn_disjoint (supportedOn_gExp (supportedOn_massOn _)) hVmid_disj_S.symm)]
      refine congrArg (fun x => berezinOn (polymerSites S) (gExp (massOn (Nf := Nf) (N := N) (polymerSites S)) * x)) ?_
      have hnotV : ∀ i j : Fin m, j ∈ bareSegs rp S → Disjoint {rectVertAt rp (rectIdx rp (segStart rp S i)), rectVertAt rp (rectIdx rp (segStart rp S i + segLen rp S i))} (V_mid j) :=
        fun i j hj => Finset.disjoint_insert_left.mpr
          ⟨fun hm => Finset.disjoint_left.mp hVmid_disj_S (Finset.mem_biUnion.mpr ⟨j, hj, hm⟩) (hend_in_S i).1,
           Finset.disjoint_singleton_left.mpr fun hm => Finset.disjoint_left.mp hVmid_disj_S (Finset.mem_biUnion.mpr ⟨j, hj, hm⟩) (hend_in_S i).2⟩
      exact berezinOn_biUnion_prod_even (bareSegs rp S) V_mid (fun j => gIntCfgE N (bareSegE j)) G_bare _ hdisj_Vmid
        (supportedOff_of_supportedOn_disjoint hH_supp hVmid_disj_S.symm)
        (fun i hi j hj hne => supportedOff_of_supportedOn_disjoint (hbare_supp i)
          (Finset.disjoint_union_left.mpr ⟨hdisj_Vmid hi hj hne, hnotV i j hj⟩))
        (fun i _ j hj _ => supportedOff_of_supportedOn_disjoint (hGbare_supp i) (hnotV i j hj))
        (fun i hi => by
          change berezinOn (V_mid i) (gExp (massOn (V_mid i)) * gIntCfg N fun U => (segBareE (Nf := Nf) rp S hm1 c κ i U).1) = _
          rw [← gIntCfg_const_mul _ _ (hcont_bare i hi)]
          exact bareArc_contraction_eq (by omega) rp (segStart rp S i) (segLen rp S i)
            (segLen_bounds rp S i).2.1 (segLen_bounds rp S i).2.2 (c i) (cNext i) κ)
    have h2 := congrArg (fun x : Grassmann (2 * nQ L Nf N) => x ∅) h1
    rw [Grassmann.smul_apply, Grassmann.smul_apply, one_apply, if_pos rfl, mul_one, mul_one] at h2
    exact h2
  rw [hbi_eq]
  refine (norm_berezinInt_gExp_massAll_mul_le _).trans ((grassmannL1Norm_mul_le _ _).trans ?_)
  have hlen_bare : ∑ j ∈ bareSegs rp S, segLen rp S j = rp.perim - (plaqSegs rp S).card - (remSegs rp S).card := by
    have h1 := (sum_segLen_and_rectProd (N := 1) rp S hm1).1
    rw [hpart, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_BP, hdj_RP⟩), Finset.sum_union hdj_BR] at h1
    have h2 : ∑ j ∈ remSegs rp S, segLen rp S j = (remSegs rp S).card := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.1]; simp
    have h3 : ∑ j ∈ plaqSegs rp S, segLen rp S j = (plaqSegs rp S).card := by
      rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.1]; simp
    omega
  have hB_norm : grassmannL1Norm (∏ j ∈ bareSegs rp S, G_bare j).1 ≤
      (16 * (Nf : ℝ) / (N : ℝ)) ^ (bareSegs rp S).card * (2 * κ) ^ (rp.perim - (plaqSegs rp S).card - (remSegs rp S).card) :=
    (grassmannL1Norm_prod_even_le (bareSegs rp S) G_bare (fun j => (16 * (Nf : ℝ) / (N : ℝ)) * (2 * κ) ^ segLen rp S j)
      (fun _ _ => by positivity) (fun j _ => grassmannL1Norm_bareArcG_le (by omega) rp _ _ (c j) (cNext j) hκ0.le)).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, hlen_bare])
  have hR_norm : grassmannL1Norm (∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 ≤
      (2 * (hopL1Bound N Nf κ) ^ 2) ^ (remSegs rp S).card :=
    (grassmannL1Norm_prod_even_le (remSegs rp S) (fun j => gIntCfgE N (remSegE j))
      (fun _ => 2 * (hopL1Bound N Nf κ) ^ 2) (fun _ _ => by positivity)
      fun j _ => gIntCfg_remLink_norm_le hN (by linarith [hopL1Bound_nonneg N Nf κ]) rp _ (c j) (cNext j)).trans_eq (by simp)
  have hE_norm : grassmannL1Norm (gIntCfgE N restE).1 ≤
      (2 : ℝ) ^ (plaqSegs rp S).card * (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off := by
    have he0 : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
    have hhop0 : 0 ≤ hopL1Bound N Nf κ := hopL1Bound_nonneg N Nf κ
    refine grassmannL1Norm_gIntCfg_le hcont_rest fun U => ?_
    dsimp only [restE, segRestE]; rw [smulE_val, grassmannL1Norm_smul, EvenGrassmann.val_mul]
    have hmat_le : ‖∏ j ∈ plaqSegs rp S, orientedLinkMat U (rectOrientedLinkAt rp (rectIdx rp (segStart rp S j))) (c j) (cNext j)‖ ≤ 1 := by
      rw [norm_prod]; refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
      unfold orientedLinkMat; split_ifs <;> exact norm_suN_entry_le_one N _ _ _
    have hbulk_le : grassmannL1Norm (∏ a ∈ S \ onLoopAtoms rp, bulkAtomWeightE (Nf := Nf) a U β κ).1 ≤
        (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off := by
      set S_p := (S \ onLoopAtoms rp).filter fun a => a.isLeft = true
      set S_l := (S \ onLoopAtoms rp).filter fun a => a.isLeft = false
      have hSp : S_p = S.filter fun a => a.isLeft = true := by
        ext a; simp only [S_p, Finset.mem_filter, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨ha, _⟩, hl⟩; exact ⟨ha, hl⟩
        · rintro ⟨ha, hl⟩; refine ⟨⟨ha, fun hm => ?_⟩, hl⟩
          rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; simp [onLoopAtom] at hl
      have hpart' : S \ onLoopAtoms rp = S_p ∪ S_l := by ext a; simp only [S_p, S_l, Finset.mem_union, Finset.mem_filter]; cases a <;> simp
      have hdj' : Disjoint S_p S_l := Finset.disjoint_left.mpr fun a h1 h2 => by
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
        rw [h1'] at h2'; exact Bool.noConfusion h2'
      rw [hpart', Finset.prod_union hdj', EvenGrassmann.val_mul]
      refine (grassmannL1Norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (grassmannL1Norm_nonneg _) (by positivity))
      · rw [hSp]; refine (grassmannL1Norm_prod_even_le _ _ (fun _ => 8 * (Real.exp (2 * β) - 1))
          (fun _ _ => by positivity) fun a ha => ?_).trans_eq (by simp [n_p])
        cases a with
        | inl o_p =>
          have ho : o_p ∈ allPlaqOrbits L := by
            rcases Finset.mem_union.mp (hSall (Finset.mem_filter.mp ha).1) with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨o', ho', h'⟩; exact Sum.inl.inj h' ▸ ho'
            · rcases Finset.mem_map.mp h2 with ⟨_, _, h'⟩; cases h'
          rcases Finset.mem_image.mp ho with ⟨p, _, rfl⟩
          rw [bulkAtomWeightE_inl_val, grassmannL1Norm_smul, grassmannL1Norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_plaqOrbitWeight_le hβ hβs (card_plaqOrbit_le_four p) U
        | inr _ => simp at ha
      · refine (grassmannL1Norm_prod_even_le _ _ (fun _ => 8 * hopL1Bound N Nf κ)
          (fun _ _ => by positivity) fun a ha => ?_).trans_eq (by simp [S_l, n_l_off])
        cases a with
        | inl _ => simp [S_l] at ha
        | inr o_l =>
          have ho : o_l ∈ allLinkOrbits L := by
            rcases Finset.mem_union.mp (hSall (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).1) with h1 | h2
            · rcases Finset.mem_map.mp h1 with ⟨_, _, h'⟩; cases h'
            · rcases Finset.mem_map.mp h2 with ⟨o', ho', h'⟩; exact Sum.inr.inj h' ▸ ho'
          rcases Finset.mem_image.mp ho with ⟨e, _, rfl⟩
          rw [bulkAtomWeightE_inr_val]; exact grassmannL1Norm_linkOrbitWeight_le (card_linkOrbit_le_four e) U hH
    have hplaq_le : grassmannL1Norm (∏ k ∈ K_plaq, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) (U (rectLinkAt rp k)) κ)).1 ≤
        (2 : ℝ) ^ (plaqSegs rp S).card := by
      have hcard : (plaqSegs rp S).card = K_plaq.card := by
        dsimp only [K_plaq]; rw [hK_plaq_eq, Finset.card_image_of_injective _ hstart_inj]
      rw [hcard]; exact (grassmannL1Norm_prod_even_le K_plaq _ (fun _ => (2 : ℝ)) (fun _ _ => by norm_num)
        fun k _ => grassmannL1Norm_gExp_linkHopping_le hH _ _).trans_eq (by simp)
    calc ‖_‖ * grassmannL1Norm _ ≤ 1 * (grassmannL1Norm _ * grassmannL1Norm _) :=
          mul_le_mul hmat_le (grassmannL1Norm_mul_le _ _) (grassmannL1Norm_nonneg _) zero_le_one
      _ ≤ ((8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off) * (2 : ℝ) ^ (plaqSegs rp S).card := by
          rw [one_mul]; exact mul_le_mul hbulk_le hplaq_le (grassmannL1Norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc grassmannL1Norm (∏ j ∈ bareSegs rp S, G_bare j).1 *
        grassmannL1Norm ((∏ j ∈ remSegs rp S, gIntCfgE N (remSegE j)).1 * (gIntCfgE N restE).1)
      ≤ ((16 * (Nf : ℝ) / (N : ℝ)) ^ (bareSegs rp S).card * (2 * κ) ^ (rp.perim - (plaqSegs rp S).card - (remSegs rp S).card)) *
        ((2 * (hopL1Bound N Nf κ) ^ 2) ^ (remSegs rp S).card *
          ((2 : ℝ) ^ (plaqSegs rp S).card * (8 * (Real.exp (2 * β) - 1)) ^ n_p * (8 * hopL1Bound N Nf κ) ^ n_l_off)) :=
        mul_le_mul hB_norm ((grassmannL1Norm_mul_le _ _).trans (mul_le_mul hR_norm hE_norm (grassmannL1Norm_nonneg _) (by positivity)))
          (grassmannL1Norm_nonneg _) (by positivity)
    _ = _ := by ring

private lemma superIntegral_singleton_eq_sum_color (rp : RectParams L) {S : Finset (OrbitAtom L)}
    (hm1 : 1 ≤ (touchSort rp S).length) (β κ : ℝ) :
    let m := (touchSort rp S).length
    let cNext : (Fin m → Fin N) → Fin m → Fin N := fun c j => c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    superIntegral rp N Nf β κ {S} =
      ((1 : ℂ) / (N : ℂ)) * ∑ c : Fin m → Fin N,
        berezinInt (gIntCfg N fun U : Config4D N L =>
          gExp (massAll L Nf N) *
            ((∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext c j)) •
              (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1)) := by
  intro m cNext
  have hrect_prod := (sum_segLen_and_rectProd (N := N) rp S hm1).2
  unfold superIntegral
  have hbiS : ({S} : Finset (Finset (OrbitAtom L))).biUnion id = S := by simp
  simp_rw [hbiS]
  have hW_eq : ∀ U : Config4D N L, rectWilsonLoopAt N rp U =
      ((1 : ℂ) / (N : ℂ)) * ∑ c : Fin m → Fin N, ∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext c j) := fun U => by
    unfold rectWilsonLoopAt; rw [← trace_rectArcMat_full rp U ((touchSort rp S)[0]'(by omega)), hrect_prod U, trace_listProd_eq_sum_cycle hm1]
  simp_rw [hW_eq, mul_assoc, Finset.sum_mul]; rw [integral_const_mul]; congr 1
  have hbi_c := continuous_berezinInt_const_mul (gExp (massAll L Nf N))
    (continuous_even_mul_cfg (continuous_numWeightE (Nf := Nf) rp S β κ) (continuous_bareLinksWeightE (Nf := Nf) rp S κ))
  rw [integral_finsetSum (f := fun (c : Fin m → Fin N) (U : Config4D N L) =>
    (∏ j : Fin m, rectArcMat rp U (segStart rp S j) (segLen rp S j) (c j) (cNext c j)) *
      berezinInt (gExp (massAll L Nf N) * (numWeightE (Nf := Nf) rp S U β κ * bareLinksWeightE (Nf := Nf) rp S U κ).1))
    Finset.univ fun c _ => ((continuous_finsetProd _ fun j _ =>
      continuous_rectArcMat_entry rp (segStart rp S j) (segLen rp S j) (c j) (cNext c j)).mul hbi_c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  change _ = ∫ U : Config4D N L, berezinInt _ ∂(μConfig4D N L)
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; rw [← smul_eq_mul, ← map_smul berezinInt, ← Algebra.mul_smul_comm]; rfl

private lemma norm_superIntegral_singleton_le (hN : 3 ≤ N) {β κ : ℝ} (hβ : 0 ≤ β)
    (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4) (hκ0 : 0 < κ) (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2)
    (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp)
    (hm1 : 1 ≤ (touchSort rp S).length) :
    ‖superIntegral rp N Nf β κ {S}‖ ≤
      (1 / (N : ℝ)) * ((N : ℝ) ^ (touchSort rp S).length *
        ((16 * (Nf : ℝ) / (N : ℝ)) ^ (bareSegs rp S).card *
         (2 * κ) ^ (rp.perim - (plaqSegs rp S).card - (remSegs rp S).card) *
         (2 * (hopL1Bound N Nf κ) ^ 2) ^ (remSegs rp S).card *
         (2 : ℝ) ^ (plaqSegs rp S).card *
         (8 * (Real.exp (2 * β) - 1)) ^ (S.filter fun a => a.isLeft = true).card *
         (8 * hopL1Bound N Nf κ) ^ ((S \ onLoopAtoms rp).filter fun a => a.isLeft = false).card)) := by
  rw [superIntegral_singleton_eq_sum_color (N := N) (Nf := Nf) rp hm1 β κ, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => abs_zSuper_per_color_le hN hβ hβs hκ0 hH rp hS hm1 c).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- **Uniform Super-Polymer Activity Bound (`N ≥ 3`, All `N_f ≥ 1`):**
`|zSuper rp N Nf β κ S| ≤ (superEps N Nf β κ) ^ S.card` uniformly over all 4D boxes `L`,
rectangle sizes `R, T ≥ 1`, and `S ∈ SuperBox rp`. -/
theorem abs_zSuper_le (hN : 3 ≤ N) (hNf : 1 ≤ Nf) {β κ : ℝ} (hβ : 0 ≤ β)
    (hβs : Real.exp (2 * β) - 1 ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hH : 4 * hopL1Bound N Nf κ ≤ 1 / 2)
    (rp : RectParams L) {S : Finset (OrbitAtom L)} (hS : S ∈ SuperBox rp) :
    |zSuper rp N Nf β κ S| ≤ (superEps N Nf β κ) ^ S.card := by
  have hSall := (mem_SuperBox.mp hS).1; have hSne := (mem_SuperBox.mp hS).2.1
  by_cases hT : (touchIdx rp S).Nonempty
  · let m := (touchSort rp S).length; let P := rp.perim
    have hm_card : m = (touchIdx rp S).card := Finset.length_sort (· ≤ ·)
    have hm1 : 1 ≤ m := by rw [hm_card]; exact Finset.card_pos.mpr hT
    have hsum_segLen := (sum_segLen_and_rectProd (N := 1) rp S hm1).1
    obtain ⟨hdj_BR, hdj_BP, hdj_RP, hpart, hstart_inj, hK_rem_eq, hK_plaq_eq, _⟩ := seg_partition_props (N := N) (Nf := Nf) rp hS hm1
    let K_rem := (Finset.univ : Finset (Fin P)).filter fun k => onLoopAtom rp k ∈ S
    let K_plaq := (Finset.univ : Finset (Fin P)).filter fun k => rectLinkAt rp k ∈ plaqAtomLinks S
    let n_p := (S.filter fun a => a.isLeft = true).card
    let n_l_off := ((S \ onLoopAtoms rp).filter fun a => a.isLeft = false).card
    let n_l_on := K_rem.card
    have hRem_card : (remSegs rp S).card = n_l_on := by
      dsimp only [n_l_on, K_rem]; rw [hK_rem_eq, Finset.card_image_of_injective _ hstart_inj]
    have hPlaq_card : (plaqSegs rp S).card = K_plaq.card := by
      dsimp only [K_plaq]; rw [hK_plaq_eq, Finset.card_image_of_injective _ hstart_inj]
    have hm_sum : m = (bareSegs rp S).card + (plaqSegs rp S).card + (remSegs rp S).card := by
      have h1 : (Finset.univ : Finset (Fin m)).card = m := by simp
      rw [← h1, hpart, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_BP, hdj_RP⟩),
        Finset.card_union_of_disjoint hdj_BR]; omega
    have hcard_split : n_p + n_l_off + n_l_on = S.card := by
      have h1 := Finset.card_sdiff_add_card_inter S (onLoopAtoms rp)
      have h2 : (S \ onLoopAtoms rp).filter (fun a => a.isLeft = true) = S.filter (fun a => a.isLeft = true) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_sdiff]; constructor
        · rintro ⟨⟨ha, _⟩, hl⟩; exact ⟨ha, hl⟩
        · rintro ⟨ha, hl⟩; refine ⟨⟨ha, fun hm => ?_⟩, hl⟩
          rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; simp [onLoopAtom] at hl
      have h3 : n_p + n_l_off = (S \ onLoopAtoms rp).card := by
        dsimp only [n_p, n_l_off]; rw [← h2]
        have hfl : (S \ onLoopAtoms rp).filter (fun a => a.isLeft = false) =
            (S \ onLoopAtoms rp).filter (fun a => ¬(a.isLeft = true)) := by ext x; cases x <;> simp
        rw [hfl]; exact Finset.card_filter_add_card_filter_not _
      have h4 : (S ∩ onLoopAtoms rp).card = n_l_on := by
        have heq : S ∩ onLoopAtoms rp = K_rem.image (onLoopAtom rp) := by
          ext a; simp only [Finset.mem_inter, Finset.mem_image, K_rem, Finset.mem_filter, Finset.mem_univ, true_and, onLoopAtoms]
          constructor
          · rintro ⟨ha, k, rfl⟩; exact ⟨k, ha, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact ⟨hk, k, rfl⟩
        rw [heq, Finset.card_image_of_injective _ fun k₁ k₂ h => rectLinkAt_injective rp (by
          have := congrArg atomLinks h
          exact Finset.singleton_injective (by simpa [onLoopAtom, atomLinks] using this))]
      omega
    have hBR_pos : 0 < bareRingVal N Nf P κ := bareRingVal_pos (by omega) hNf hκ0
    refine (Complex.abs_re_le_norm (zSuperC rp N Nf β κ S)).trans ?_
    rw [zSuperC, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hBR_pos]
    have hnorm_sup := norm_superIntegral_singleton_le hN hβ hβs hκ0 hH rp hS hm1
    have hPR : (plaqSegs rp S).card + (remSegs rp S).card ≤ P := by
      have h1 : ∑ j ∈ remSegs rp S, segLen rp S j = (remSegs rp S).card := by rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.1]; simp
      have h2 : ∑ j ∈ plaqSegs rp S, segLen rp S j = (plaqSegs rp S).card := by rw [Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2.1]; simp
      have h3 := hsum_segLen; rw [hpart, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_BP, hdj_RP⟩), Finset.sum_union hdj_BR, h1, h2] at h3; omega
    have hstep1 : ‖superIntegral rp N Nf β κ {S}‖ / bareRingVal N Nf P κ ≤
        (2 / (Nf : ℝ)) * (N : ℝ) ^ ((plaqSegs rp S).card + (remSegs rp S).card) *
          (16 * (Nf : ℝ)) ^ (bareSegs rp S).card * (2 * (hopL1Bound N Nf κ) ^ 2) ^ (remSegs rp S).card *
          (2 : ℝ) ^ (plaqSegs rp S).card * (8 * (Real.exp (2 * β) - 1)) ^ n_p *
          (8 * hopL1Bound N Nf κ) ^ n_l_off / (2 * κ) ^ ((plaqSegs rp S).card + (remSegs rp S).card) := by
      refine (div_le_div_of_nonneg_right hnorm_sup hBR_pos.le).trans_eq ?_
      unfold bareRingVal
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hNfne : (Nf : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2κne : (2 * κ) ≠ 0 := by positivity
      have hpow_P : (2 * κ) ^ P = (2 * κ) ^ (P - (plaqSegs rp S).card - (remSegs rp S).card) * (2 * κ) ^ ((plaqSegs rp S).card + (remSegs rp S).card) := by
        rw [← pow_add, show P - (plaqSegs rp S).card - (remSegs rp S).card + ((plaqSegs rp S).card + (remSegs rp S).card) = P by omega]
      have hpow_N : (N : ℝ) ^ m = (N : ℝ) ^ (bareSegs rp S).card * (N : ℝ) ^ ((plaqSegs rp S).card + (remSegs rp S).card) := by
        rw [← pow_add, hm_sum]; congr 1; omega
      rw [hpow_P, hpow_N, div_pow]; field_simp [hNne, hNfne, h2κne]; dsimp only [P, n_p, n_l_off]; ring
    have hm_le' : m ≤ 4 * n_p + 2 * n_l_off + 2 * n_l_on := by
      have h1 := card_touchIdx_le rp hSall
      have hfl : S.filter (fun a => a.isLeft = false) = S.filter (fun a => ¬(a.isLeft = true)) := by
        ext x; cases x <;> simp
      have hpart' : n_p + (S.filter fun a => ¬(a.isLeft = true)).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have h2 : (S.filter fun a => a.isLeft = false).card = n_l_off + n_l_on :=
        Nat.add_left_cancel (by rw [hfl, hpart', ← hcard_split, add_assoc])
      calc m = (touchIdx rp S).card := hm_card
        _ ≤ 4 * n_p + 2 * (S.filter fun a => a.isLeft = false).card := h1
        _ = 4 * n_p + 2 * n_l_off + 2 * n_l_on := by rw [h2, mul_add, ← add_assoc]
    have hcard_pos : 1 ≤ n_p + n_l_off + n_l_on := hcard_split.symm ▸ Finset.card_pos.mpr hSne
    rw [← hcard_split]
    exact hstep1.trans (superEps_exponent_combine hN hNf hβ hκ0 hκ1 hcard_pos hm_sum hm_le'
      (by rw [hPlaq_card]; exact card_plaqAtomLinks_rect_le rp hSall) hRem_card)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    rw [zSuper_eq_zBulk_of_untouched (by omega) hNf hκ0 rp hS hT β]
    exact (abs_zBulk_le hβ hβs hH hSall).trans
      (pow_le_pow_left₀ (bulkEps_nonneg hβ N Nf κ) (bulkEps_le_superEps hN hNf hβ hκ0 hκ1) _)

end SuperActivityBound

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
