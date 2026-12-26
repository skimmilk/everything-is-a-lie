/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ZeroSectionTransversalityCore

/-!
# Absolute and Collared Homotopy Zero-Section Transversality in `MO(k, N)`

Using the single-chart Sard perturbation step from `ZeroSectionTransversalityCore.lean`, this
module proves:

1. `exists_transverse_perturb_rel`: finite-cover induction perturbing a map smooth near its zero
   section (and already transverse on `U_tr`) to be transverse everywhere on `S_dom`, fixing
   `K_fix` and everything outside a compact subset of `D.nbhd`.
2. `exists_transverse_approx_mo`: **Zero-Section Transversality Theorem** for ball-supported maps
   `ℝ^m → MO k N`.
3. `exists_transverse_homotopy_mo`: **Relative / Collared Homotopy Transversality Theorem** on
   `ℝ × ℝ^m`, keeping `t ≤ 1/16` equal to `h₀` and `t ≥ 15/16` equal to `h₁`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Finite-Cover Relative Transversality Induction -/

section TransversalityTheorems

private lemma liftOpenDisk_of_smoothNearZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S) {x : E} (hx : x ∈ D.nbhd) :
    liftOpenDisk (D.mapsTo_openDisk hx) =
      ⟨Bundle.TotalSpace.mk (D.baseProj x hx) ⟨D.fiberVec x, D.fiberVec_mem x hx⟩,
        D.fiberVec_norm_lt x hx⟩ := by
  apply (isOpenEmbedding_openDiskToMO k N).injective
  rw [openDiskToMO_liftOpenDisk, D.eq_mkMO x hx, openDiskToMO,
    mkMO_of_norm_le_one (by rw [grProjVec_eq_self (D.fiberVec_mem x hx)]; exact (D.fiberVec_norm_lt x hx).le)]
  exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl
    (heq_of_eq (Subtype.ext (grProjVec_eq_self (D.fiberVec_mem x hx))))))

/-- **Unified relative zero-section transversality theorem**: perturbs a map already smooth near
its zero set on `S_dom` (and already transverse on `U_tr`) to be transverse everywhere on `S_dom`,
while fixing `K_fix` and everything outside a compact subset of `D.nbhd`. -/
theorem exists_transverse_perturb_rel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m k N : ℕ} (eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {f : C(E, MO k N)} {S_dom K_all K_mid_dom K_tr_cl U_tr K_fix : Set E}
    (hS_closed : IsClosed S_dom) (hK_all : IsCompact K_all)
    (hZ_sub : S_dom ∩ f ⁻¹' zeroSection k N ⊆ K_all)
    (hKmid_closed : IsClosed K_mid_dom) (hKtr_closed : IsClosed K_tr_cl)
    (hKfix_closed : IsClosed K_fix)
    (hcompl_sub : K_mid_domᶜ ⊆ K_tr_cl) (hKtr_sub : K_tr_cl ⊆ U_tr)
    (hdisj : Disjoint K_fix K_mid_dom)
    (D : SmoothNearZeroData f S_dom)
    (hUtr_tr : ∀ x ∈ U_tr ∩ D.nbhd, IsTransverseToZeroAt D x) :
    ∃ (h : C(E, MO k N)) (H : C(unitInterval × E, MO k N)) (K_supp : Set E),
      IsCompact K_supp ∧ K_supp ⊆ D.nbhd ∧ Disjoint K_fix K_supp ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = h x) ∧
      (∀ t x, x ∉ K_supp → H (t, x) = f x) ∧
      (∀ t x, x ∈ K_supp → H (t, x) ∈ openDiskMO k N 1) ∧
      Nonempty (TransverseZeroData h S_dom) := by
  let Z_todo : Set E := S_dom ∩ K_mid_dom ∩ f ⁻¹' zeroSection k N
  have hZ_todo_compact : IsCompact Z_todo :=
    hK_all.of_isClosed_subset
      ((hS_closed.inter hKmid_closed).inter ((isClosed_zeroSection k N).preimage f.continuous))
      fun x hx => hZ_sub ⟨hx.1.1, hx.2⟩
  have hloc : ∀ x ∈ Z_todo, ∃ (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (V W_B : Set E) (r : ℝ) (ρ : E → ℝ)
      (hV_sub : V ⊆ K_fixᶜ ∩ D.nbhd),
      0 < r ∧ IsOpen V ∧
      (∀ z (hz : z ∈ V), D.baseProj z (hV_sub hz).2 ∈ grChartSource e) ∧
      IsOpen W_B ∧ Metric.closedBall x r ⊆ W_B ∧ W_B ⊆ V ∧
      ContDiff ℝ ∞ ρ ∧ (∀ z ∈ W_B, ρ z = 1) ∧ tsupport ρ ⊆ V ∧ IsCompact (tsupport ρ) := fun x hx => by
    have hxD : x ∈ D.nbhd := D.zero_subset ⟨hx.1.1, hx.2⟩
    have hxKf : x ∉ K_fix := Set.disjoint_right.mp hdisj hx.1.2
    obtain ⟨e, he⟩ := grChart_exists_mem (D.baseProj x hxD)
    have hdet_cont : ContinuousOn (fun z => (block11 e (euclidToMat (D.baseEmb z))).det) D.nbhd :=
      continuousOn_matrix_det fun a b =>
        (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e (Sum.inl b), e (Sum.inl a)))).continuous.comp_continuousOn
          D.contDiffOn_base.continuousOn
    let V : Set E := K_fixᶜ ∩ (D.nbhd ∩ {z | (block11 e (euclidToMat (D.baseEmb z))).det ≠ 0})
    have hV_open : IsOpen V :=
      hKfix_closed.isOpen_compl.inter (hdet_cont.isOpen_inter_preimage D.isOpen_nbhd isOpen_ne)
    have hxV : x ∈ V := ⟨hxKf, hxD, by
      change (block11 e (euclidToMat (D.baseEmb x))).det ≠ 0
      rw [D.baseEmb_eq x hxD, euclidToMat_grEmbed]; exact he⟩
    obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV_open x hxV
    let r := R / 2
    have hB_sub : Metric.closedBall x r ⊆ V := (Metric.closedBall_subset_ball (half_lt_self hR)).trans hRV
    obtain ⟨ρ, W_B, hρ_cd, _, hWB_open, hB_WB, hρ_one, hρ_supp, hρ_compact⟩ :=
      exists_smooth_cutoff (isCompact_closedBall x r) hV_open hB_sub
    refine ⟨e, V, W_B ∩ V, r, ρ, fun z hz => ⟨hz.1, hz.2.1⟩, half_pos hR, hV_open, fun z hz => ?_,
      hWB_open.inter hV_open, subset_inter hB_WB hB_sub, inter_subset_right, hρ_cd,
      fun z hz => hρ_one z hz.1, hρ_supp, hρ_compact⟩
    have hne : (block11 e (euclidToMat (D.baseEmb z))).det ≠ 0 := hz.2.2
    rwa [D.baseEmb_eq z hz.2.1, euclidToMat_grEmbed] at hne
  choose e_c V_c WB_c r_c ρ_c hV_sub hr_pos hV_open hV_chart hWB_open hB_WB hWB_V
    hρ_cd hρ_one hρ_supp hρ_compact using fun x : Z_todo => hloc x.1 x.2
  obtain ⟨s, hs⟩ := hZ_todo_compact.elim_finite_subcover (fun x : Z_todo => Metric.ball x.1 (r_c x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  let C_all : Set E := ⋃ x ∈ s, tsupport (ρ_c x)
  have hC_all_compact : IsCompact C_all := s.isCompact_biUnion fun x _ => hρ_compact x
  have hC_all_D : C_all ⊆ D.nbhd := iUnion₂_subset fun x _ => (hρ_supp x).trans (fun _ hz => (hV_sub x hz).2)
  have hC_all_disj : Disjoint K_fix C_all := Set.disjoint_right.mpr fun z hz => by
    rcases mem_iUnion₂.mp hz with ⟨x, _, hzx⟩; exact (hV_sub x (hρ_supp x hzx)).1
  let U_zero : Set E := (K_mid_domᶜ ∩ D.nbhd) ∪ ⋃ x ∈ s, Metric.ball x.1 (r_c x)
  have hU_zero_open : IsOpen U_zero :=
    (hKmid_closed.isOpen_compl.inter D.isOpen_nbhd).union (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  have hZ_U0 : S_dom ∩ f ⁻¹' zeroSection k N ⊆ U_zero := fun z ⟨hzS, hzz⟩ => by
    by_cases hzm : z ∈ K_mid_dom
    · exact Or.inr (hs ⟨⟨hzS, hzm⟩, hzz⟩)
    · exact Or.inl ⟨hzm, D.zero_subset ⟨hzS, hzz⟩⟩
  let A₀ : Set E := C_all ∩ K_tr_cl
  have hA₀_compact : IsCompact A₀ := hC_all_compact.inter_right hKtr_closed
  suffices hind : ∀ (l : List Z_todo), (∀ x ∈ l, x ∈ s) →
      ∃ (h : C(E, MO k N)) (H : C(unitInterval × E, MO k N)) (Dh : SmoothNearZeroData h S_dom)
        (hnb : Dh.nbhd = D.nbhd),
        (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = h x) ∧
        (∀ t x, x ∉ C_all → H (t, x) = f x) ∧
        (∀ t x, x ∈ C_all → H (t, x) ∈ openDiskMO k N 1) ∧
        (∀ x, Dh.baseEmb x = D.baseEmb x) ∧
        (∀ x (hx : x ∈ D.nbhd), Dh.baseProj x (hnb.symm ▸ hx) = D.baseProj x hx) ∧
        (S_dom ∩ h ⁻¹' zeroSection k N ⊆ U_zero) ∧
        (∀ x ∈ A₀ ∪ ⋃ i ∈ l, Metric.closedBall i.1 (r_c i), IsTransverseToZeroAt Dh x) by
    obtain ⟨h, H, Dh, hnb, hH0, hH1, hHout, hHdisk, _, _, hZU, hAtr⟩ :=
      hind s.toList (fun _ hx => Finset.mem_toList.mp hx)
    refine ⟨h, H, C_all, hC_all_compact, hC_all_D, hC_all_disj, hH0, hH1, hHout, hHdisk, ⟨⟨Dh, ?_⟩⟩⟩
    intro z hzS hzz
    by_cases hzC : z ∈ C_all
    · refine hAtr z ?_
      rcases hZU ⟨hzS, hzz⟩ with ⟨hzm, _⟩ | hball
      · exact Or.inl ⟨hzC, hcompl_sub hzm⟩
      · rcases mem_iUnion₂.mp hball with ⟨x, hxs, hzx⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨x, Finset.mem_toList.mpr hxs, Metric.ball_subset_closedBall hzx⟩)
    · have hfz : f z ∈ zeroSection k N := by rwa [← hH1 z, hHout 1 z hzC] at hzz
      have hzm : z ∉ K_mid_dom := fun hmid => by
        rcases mem_iUnion₂.mp (hs ⟨⟨hzS, hmid⟩, hfz⟩) with ⟨x, hxs, hzx⟩
        have h1 : ρ_c x z = 1 := hρ_one x z (hB_WB x (Metric.ball_subset_closedBall hzx))
        exact hzC (mem_iUnion₂.mpr ⟨x, hxs, subset_closure (show ρ_c x z ≠ 0 by rw [h1]; exact one_ne_zero)⟩)
      have hzD : z ∈ D.nbhd := D.zero_subset ⟨hzS, hfz⟩
      have htr0 := hUtr_tr z ⟨hKtr_sub (hcompl_sub hzm), hzD⟩
      have hnhds : D.nbhd ∩ C_allᶜ ∈ 𝓝 z :=
        (D.isOpen_nbhd.inter hC_all_compact.isClosed.isOpen_compl).mem_nhds ⟨hzD, hzC⟩
      have hlift_same : ∀ w (hwD : w ∈ D.nbhd), w ∉ C_all →
          Dh.fiberVec w = D.fiberVec w ∧ Dh.baseProj w (hnb.symm ▸ hwD) = D.baseProj w hwD :=
        fun w hwD hwC => by
          have hwDh : w ∈ Dh.nbhd := hnb.symm ▸ hwD
          have hl1 := liftOpenDisk_of_smoothNearZero Dh hwDh
          have hl2 := liftOpenDisk_of_smoothNearZero D hwD
          have hgw : h w = f w := by rw [← hH1 w, hHout 1 w hwC]
          have hl_eq : liftOpenDisk (Dh.mapsTo_openDisk hwDh) = liftOpenDisk (D.mapsTo_openDisk hwD) := by
            apply (isOpenEmbedding_openDiskToMO k N).injective
            rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hgw]
          have htot := hl1.symm.trans (hl_eq.trans hl2)
          exact ⟨congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) htot,
            congrArg (fun p : OpenDiskBundle k N => p.1.1) htot⟩
      have hEq_v : Dh.fiberVec =ᶠ[𝓝 z] D.fiberVec :=
        Filter.eventuallyEq_of_mem hnhds fun w ⟨hwD, hwC⟩ => (hlift_same w hwD hwC).1
      refine ⟨hnb.symm ▸ hzD, fun hv0 e' he' => ?_⟩
      rw [(hlift_same z hzD hzC).2] at he'
      have hv0' : D.fiberVec z = 0 := by rw [← (hlift_same z hzD hzC).1, hv0]
      rw [(hEq_v.fun_comp (tautProjCLM e')).fderiv_eq]
      exact htr0.2 hv0' e' he'
  intro l hl
  induction l with
  | nil =>
    refine ⟨f, ⟨fun p => f p.2, f.continuous.comp continuous_snd⟩, D, rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x hxC => D.mapsTo_openDisk (hC_all_D hxC),
      fun _ => rfl, fun _ _ => rfl, hZ_U0, ?_⟩
    intro x hx
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, union_empty] at hx
    exact hUtr_tr x ⟨hKtr_sub hx.2, hC_all_D hx.1⟩
  | cons a t ih =>
    have ha_s : a ∈ s := hl a (List.mem_cons_self ..)
    obtain ⟨h₁, H₁, D₁, hnb₁, hH₁0, hH₁1, hH₁out, hH₁disk, hemb₁, hproj₁, hZU₁, hAtr₁⟩ :=
      ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    let A_cur : Set E := A₀ ∪ ⋃ i ∈ t, Metric.closedBall i.1 (r_c i)
    have hA_cur_compact : IsCompact A_cur :=
      hA₀_compact.union (by
        have hcomp := t.toFinset.isCompact_biUnion (fun i _ => isCompact_closedBall i.1 (r_c i))
        simpa [List.mem_toFinset] using hcomp)
    have hA_cur_sub : A_cur ⊆ D₁.nbhd := by
      rw [hnb₁]; refine union_subset (inter_subset_left.trans hC_all_D) (iUnion₂_subset fun i _ => ?_)
      exact (hB_WB i).trans ((hWB_V i).trans fun _ hz => (hV_sub i hz).2)
    have hV_sub₁ : V_c a ⊆ D₁.nbhd := fun z hz => hnb₁.symm ▸ (hV_sub a hz).2
    have hV_chart₁ : ∀ z (hz : z ∈ V_c a), D₁.baseProj z (hV_sub₁ hz) ∈ grChartSource (e_c a) := fun z hz => by
      rw [hproj₁ z (hV_sub a hz).2]; exact hV_chart a z hz
    obtain ⟨h₂, H₂, D₂, hnb₂, hH₂0, hH₂1, hH₂out, hH₂disk, hemb₂, hproj₂, hZU₂, hAtr₂⟩ :=
      transverse_perturb_step eE hS_closed hU_zero_open hA_cur_compact (hV_open a) (hWB_open a)
        D₁ hZU₁ hA_cur_sub hAtr₁ (e_c a) hV_sub₁ hV_chart₁ (hB_WB a) (hWB_V a)
        (hρ_cd a) (hρ_one a) (hρ_supp a) (hρ_compact a)
    let pIcc : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
    let Hcat : C(unitInterval × E, MO k N) :=
      ⟨fun ⟨u, x⟩ => if (u : ℝ) ≤ 1 / 2 then H₁ (pIcc (2 * (u : ℝ)), x)
        else H₂ (pIcc (2 * (u : ℝ) - 1), x), by
        let S₁ : Set (unitInterval × E) := {p | (p.1 : ℝ) ≤ 1 / 2}
        let S₂ : Set (unitInterval × E) := {p | 1 / 2 ≤ (p.1 : ℝ)}
        have hcov : S₁ ∪ S₂ = univ := eq_univ_of_forall fun p => le_total (p.1 : ℝ) (1 / 2)
        rw [← continuousOn_univ, ← hcov]
        have h1c : Continuous (fun p : unitInterval × E => H₁ (pIcc (2 * (p.1 : ℝ)), p.2)) :=
          H₁.continuous.comp ((continuous_projIcc.comp
            (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd)
        have h2c : Continuous (fun p : unitInterval × E => H₂ (pIcc (2 * (p.1 : ℝ) - 1), p.2)) :=
          H₂.continuous.comp ((continuous_projIcc.comp
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const)).prodMk
            continuous_snd)
        refine ContinuousOn.union_of_isClosed
          (h1c.continuousOn.congr fun p hp => by
            change (if (p.1 : ℝ) ≤ 1 / 2 then _ else _) = _; exact if_pos hp)
          (h2c.continuousOn.congr fun p hp => by
            change (if (p.1 : ℝ) ≤ 1 / 2 then _ else _) = _
            by_cases h1 : (p.1 : ℝ) ≤ 1 / 2
            · have hu : (p.1 : ℝ) = 1 / 2 := le_antisymm h1 hp
              rw [if_pos h1]
              have ha1 : pIcc (2 * (p.1 : ℝ)) = 1 := Set.projIcc_of_right_le zero_le_one (by linarith)
              have ha0 : pIcc (2 * (p.1 : ℝ) - 1) = 0 := Set.projIcc_of_le_left zero_le_one (by linarith)
              dsimp only; rw [ha1, ha0, hH₁1, hH₂0]
            · exact if_neg h1)
          (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
          (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst))⟩
    refine ⟨h₂, Hcat, D₂, hnb₂.trans hnb₁, fun x => ?_, fun x => ?_, fun u x hxC => ?_,
      fun u x hxC => ?_, fun x => (hemb₂ x).trans (hemb₁ x), fun x hx => ?_, hZU₂, fun x hx => ?_⟩
    · change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then H₁ (pIcc (2 * 0), x) else _) = f x
      rw [if_pos (by norm_num), show pIcc (2 * 0) = 0 from Set.projIcc_of_le_left zero_le_one (by norm_num), hH₁0]
    · change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else H₂ (pIcc (2 * 1 - 1), x)) = h₂ x
      rw [if_neg (by norm_num), show pIcc (2 * 1 - 1) = 1 from Set.projIcc_of_right_le zero_le_one (by norm_num), hH₂1]
    · have hxa : x ∉ tsupport (ρ_c a) := fun h => hxC (mem_iUnion₂.mpr ⟨a, ha_s, h⟩)
      change (if (u : ℝ) ≤ 1 / 2 then H₁ _ else H₂ _) = f x
      by_cases h1 : (u : ℝ) ≤ 1 / 2
      · rw [if_pos h1]; exact hH₁out _ x hxC
      · rw [if_neg h1, hH₂out _ x hxa, ← hH₁1 x]; exact hH₁out 1 x hxC
    · change (if (u : ℝ) ≤ 1 / 2 then H₁ _ else H₂ _) ∈ openDiskMO k N 1
      by_cases h1 : (u : ℝ) ≤ 1 / 2
      · rw [if_pos h1]; exact hH₁disk _ x hxC
      · rw [if_neg h1]
        by_cases hxa : x ∈ tsupport (ρ_c a)
        · exact hH₂disk _ x hxa
        · rw [hH₂out _ x hxa, ← hH₁1 x]; exact hH₁disk 1 x hxC
    · exact (hproj₂ x (hnb₁.symm ▸ hx)).trans (hproj₁ x hx)
    · refine hAtr₂ x ?_
      rcases hx with hxA₀ | hxU
      · exact Or.inl (Or.inl hxA₀)
      · rcases mem_iUnion₂.mp hxU with ⟨i, hi, hxi⟩
        rcases List.mem_cons.mp hi with rfl | hit
        · exact Or.inr hxi
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i, hit, hxi⟩))

/-! ### 2. Absolute and Collared Homotopy Zero-Section Transversality -/

/-- **Zero-Section Transversality Theorem**: every ball-supported continuous map `ℝ^m → MO k N` is
ball-supportedly homotopic to a ball-supported map smooth and transverse to `zeroSection k N`. -/
theorem exists_transverse_approx_mo {m k N : ℕ} (f : BallSupportedMO m k N) :
    ∃ (h : BallSupportedMO m k N),
      h.homotopyClass = f.homotopyClass ∧
      Nonempty (TransverseZeroData h.toContinuousMap Set.univ) := by
  obtain ⟨g, hgc, ⟨Dg⟩⟩ := exists_smooth_approx_mo f
  have hZ_sub : Set.univ ∩ g.toContinuousMap ⁻¹' zeroSection k N ⊆ Metric.closedBall 0 g.radius := by
    rintro x ⟨_, hxz⟩; by_contra hx
    have hb := g.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb)
    change g.toContinuousMap x ∈ zeroSection k N at hxz; rw [hb] at hxz
    rcases hxz with ⟨P, h⟩
    have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp h.symm
    simp at h0
  obtain ⟨hC, H, K_supp, _, hK_D, _, hH0, hH1, hHout, _, hT⟩ :=
    exists_transverse_perturb_rel (U_tr := ∅) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))
      isClosed_univ (isCompact_closedBall 0 g.radius) hZ_sub
      isClosed_univ isClosed_empty isClosed_empty
      (by simp) (by simp) (by simp) Dg (fun _ h => h.1.elim)
  have hH_ball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) g.radius →
      H (t, x) = moBase k N := fun t x hx => by
    have hxK : x ∉ K_supp := fun hk => by
      have hm := Dg.mapsTo_openDisk (hK_D hk)
      rw [g.support_ball x hx] at hm
      rcases hm with ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    rw [hHout t x hxK, g.support_ball x hx]
  let h : BallSupportedMO m k N :=
    ⟨hC, g.radius, g.radius_pos, fun x hx => by rw [← hH1 x]; exact hH_ball 1 x hx⟩
  refine ⟨h, ?_, hT⟩
  rw [← hgc]
  exact (homotopyGroupClassOfBallSupport_eq_of_homotopy
    g.support_ball h.support_ball H hH0 hH1 hH_ball).symm

/-- **Relative / Homotopy Transversality Theorem**: given a ball-supported homotopy between two
already-transverse maps `h₀, h₁`, produces a collared ball-supported homotopy `G : ℝ × ℝ^m → MO k N`
equal to `h₀` for `t ≤ 1/16`, `h₁` for `t ≥ 15/16`, and smooth & transverse to `zeroSection k N`
on `[0, 1] × ℝ^m`. -/
theorem exists_transverse_homotopy_mo {m k N : ℕ}
    {h₀ h₁ : BallSupportedMO m k N}
    (T₀ : TransverseZeroData h₀.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toContinuousMap Set.univ)
    {R : ℝ} (H : C(unitInterval × EuclideanSpace ℝ (Fin m), MO k N))
    (hH0 : ∀ x, H (0, x) = h₀.toContinuousMap x)
    (hH1 : ∀ x, H (1, x) = h₁.toContinuousMap x)
    (hHR : ∀ s x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → H (s, x) = moBase k N) :
    ∃ (G : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N)),
      (∀ t x, t ≤ 1 / 16 → G (t, x) = h₀.toContinuousMap x) ∧
      (∀ t x, 15 / 16 ≤ t → G (t, x) = h₁.toContinuousMap x) ∧
      (∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → G (t, x) = moBase k N) ∧
      Nonempty (TransverseZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) := by
  obtain ⟨G₀, hG₀L, hG₀R, hG₀ball, ⟨DG₀⟩⟩ :=
    exists_smooth_approx_mo_homotopy T₀.toSmoothNearZeroData T₁.toSmoothNearZeroData H hH0 hH1 hHR
  let S_dom : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  let K_mid : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.Icc (3 / 32 : ℝ) (29 / 32) ×ˢ Set.univ
  let K_tr : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 3 / 32 ∨ 29 / 32 ≤ p.1}
  let U_tr : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 1 / 8 ∨ 7 / 8 < p.1}
  let K_fix : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 1 / 16 ∨ 15 / 16 ≤ p.1}
  have hK_mid_cl : IsClosed K_mid := isClosed_Icc.prod isClosed_univ
  have hK_tr_cl : IsClosed K_tr :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hK_fix_cl : IsClosed K_fix :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hZ_sub : S_dom ∩ G₀ ⁻¹' zeroSection k N ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R := by
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hxz⟩; refine ⟨ht, ?_⟩; by_contra hx
    have hb := hG₀ball t x fun hb => hx (Metric.ball_subset_closedBall hb)
    change G₀ (t, x) ∈ zeroSection k N at hxz; rw [hb] at hxz
    rcases hxz with ⟨P, h⟩
    have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp h.symm
    simp at h0
  have hUtr_tr : ∀ p ∈ U_tr ∩ DG₀.nbhd, IsTransverseToZeroAt DG₀ p := by
    rintro ⟨t, x⟩ ⟨ht_tr, hpD⟩
    refine ⟨hpD, fun hv0 e he w => ?_⟩
    have htr_side : ∀ {h_s : BallSupportedMO m k N} (T_s : TransverseZeroData h_s.toContinuousMap Set.univ)
        (U_s : Set (ℝ × EuclideanSpace ℝ (Fin m))),
        IsOpen U_s → (t, x) ∈ U_s → (∀ q ∈ U_s, G₀ q = h_s.toContinuousMap q.2) →
        ∃ u : ℝ × EuclideanSpace ℝ (Fin m), fderiv ℝ (tautProjCLM e ∘ DG₀.fiberVec) (t, x) u = w :=
      fun {h_s} T_s U_s hUs htxU hEqG => by
        have hxz : h_s.toContinuousMap x ∈ zeroSection k N := by
          rw [← hEqG (t, x) htxU]; exact (DG₀.mem_zeroSection_iff hpD).mpr hv0
        have hxDs : x ∈ T_s.nbhd := T_s.zero_subset ⟨mem_univ _, hxz⟩
        have hnhds : U_s ∩ DG₀.nbhd ∩ Prod.snd ⁻¹' T_s.nbhd ∈ 𝓝 (t, x) :=
          ((hUs.inter DG₀.isOpen_nbhd).inter (T_s.isOpen_nbhd.preimage continuous_snd)).mem_nhds
            ⟨⟨htxU, hpD⟩, hxDs⟩
        have hlift_eq : ∀ q ∈ U_s ∩ DG₀.nbhd ∩ Prod.snd ⁻¹' T_s.nbhd,
            DG₀.fiberVec q = T_s.fiberVec q.2 ∧
            ∀ (hqD : q ∈ DG₀.nbhd) (hqT : q.2 ∈ T_s.nbhd), DG₀.baseProj q hqD = T_s.baseProj q.2 hqT := by
          rintro q ⟨⟨hqU, hqD⟩, hqT⟩
          have hl1 := liftOpenDisk_of_smoothNearZero DG₀ hqD
          have hl2 := liftOpenDisk_of_smoothNearZero T_s.toSmoothNearZeroData hqT
          have hl_eq : liftOpenDisk (DG₀.mapsTo_openDisk hqD) =
              liftOpenDisk (T_s.toSmoothNearZeroData.mapsTo_openDisk hqT) := by
            apply (isOpenEmbedding_openDiskToMO k N).injective
            rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hEqG q hqU]
          have htot := hl1.symm.trans (hl_eq.trans hl2)
          exact ⟨congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) htot,
            fun _ _ => congrArg (fun p : OpenDiskBundle k N => p.1.1) htot⟩
        have hP_eq : DG₀.baseProj (t, x) hpD = T_s.baseProj x hxDs :=
          (hlift_eq (t, x) ⟨⟨htxU, hpD⟩, hxDs⟩).2 hpD hxDs
        have hv0_s : T_s.fiberVec x = 0 := by
          rw [← (hlift_eq (t, x) ⟨⟨htxU, hpD⟩, hxDs⟩).1, hv0]
        obtain ⟨u, hu⟩ := (T_s.transverse x (mem_univ _) hxz).2 hv0_s e (hP_eq ▸ he) w
        have hcomp_eq : (tautProjCLM e ∘ DG₀.fiberVec) =ᶠ[𝓝 (t, x)]
            ((tautProjCLM e ∘ T_s.fiberVec) ∘ Prod.snd) :=
          Filter.eventuallyEq_of_mem hnhds fun q hq => by
            change tautProjCLM e (DG₀.fiberVec q) = tautProjCLM e (T_s.fiberVec q.2)
            rw [(hlift_eq q hq).1]
        have hd_s : DifferentiableAt ℝ (tautProjCLM e ∘ T_s.fiberVec) x :=
          (((tautProjCLM e).contDiff.comp_contDiffOn T_s.contDiffOn_fiber).contDiffAt
            (T_s.isOpen_nbhd.mem_nhds hxDs)).differentiableAt (by simp)
        refine ⟨(0, u), ?_⟩
        rw [hcomp_eq.fderiv_eq, (hd_s.hasFDerivAt.comp (t, x) hasFDerivAt_snd).fderiv]
        simpa using hu
    rcases ht_tr with hlt | hgt
    · exact htr_side T₀ {q | q.1 < 1 / 8} (isOpen_lt continuous_fst continuous_const) hlt
        fun q hq => hG₀L q.1 q.2 (le_of_lt hq)
    · exact htr_side T₁ {q | 7 / 8 < q.1} (isOpen_lt continuous_const continuous_fst) hgt
        fun q hq => hG₀R q.1 q.2 (le_of_lt hq)
  have hcompl_sub : K_midᶜ ⊆ K_tr := fun p hp => by
    have hnot : ¬ (3 / 32 ≤ p.1 ∧ p.1 ≤ 29 / 32) := fun h => hp ⟨h, mem_univ _⟩
    rcases lt_or_ge p.1 (3 / 32) with h | h
    · exact Or.inl h.le
    · exact Or.inr (le_of_not_ge fun h2 => hnot ⟨h, h2⟩)
  have hKtr_sub : K_tr ⊆ U_tr := fun p hp => hp.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
  have hdisj : Disjoint K_fix K_mid := Set.disjoint_left.mpr fun p hp1 hp2 =>
    hp1.elim (fun h => by linarith [hp2.1.1]) (fun h => by linarith [hp2.1.2])
  obtain ⟨G, H', K_supp, _, hK_D, hK_disj, _, hH1', hHout, _, hTG⟩ :=
    exists_transverse_perturb_rel (prodRealEquivEuclid m)
      (isClosed_Icc.prod isClosed_univ) (isCompact_Icc.prod (isCompact_closedBall 0 R)) hZ_sub
      hK_mid_cl hK_tr_cl hK_fix_cl hcompl_sub hKtr_sub hdisj DG₀ hUtr_tr
  refine ⟨G, fun t x ht => ?_, fun t x ht => ?_, fun t x hx => ?_, hTG⟩
  · rw [← hH1', hHout 1 (t, x) (Set.disjoint_left.mp hK_disj (Or.inl ht))]
    exact hG₀L t x (by linarith)
  · rw [← hH1', hHout 1 (t, x) (Set.disjoint_left.mp hK_disj (Or.inr ht))]
    exact hG₀R t x (by linarith)
  · have hxK : (t, x) ∉ K_supp := fun hk => by
      have hm := DG₀.mapsTo_openDisk (hK_D hk)
      rw [hG₀ball t x hx] at hm
      rcases hm with ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]
    rw [← hH1', hHout 1 (t, x) hxK]; exact hG₀ball t x hx

end TransversalityTheorems

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
