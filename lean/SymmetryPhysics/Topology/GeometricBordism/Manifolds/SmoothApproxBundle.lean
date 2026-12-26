/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.GrassmannianRetract

/-!
# Smooth Approximation of Maps into `MO(k, N)` near the Zero Section

Using the Grassmannian tubular retraction and Euclidean bump approximation from
`GrassmannianRetract.lean`, this module defines `SmoothNearZeroData` and proves:

1. `exists_smooth_approx_mo_rel`: unified relative smooth approximation of a continuous map
   `f : E → MO k N`, fixing a closed region `K_clean` where `f` is already smooth and keeping
   `f` untouched outside a compact subset of `f ⁻¹' openDiskMO k N (1 / 2)`.
2. `exists_smooth_approx_mo`: absolute smooth approximation of any ball-supported continuous map
   `ℝ^m → MO k N` within its pointed homotopy class.
3. `exists_smooth_approx_mo_homotopy`: collared relative smooth approximation of a ball-supported
   homotopy between two maps already smooth near their zero sections.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Smoothness near the Zero Section -/

/-- Witness that a map `f : E → MO k N` is `C^∞` on an open neighborhood of
`S ∩ f ⁻¹' zeroSection k N`. -/
structure SmoothNearZeroData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} (f : E → MO k N) (S : Set E) where
  nbhd : Set E
  isOpen_nbhd : IsOpen nbhd
  zero_subset : S ∩ f ⁻¹' zeroSection k N ⊆ nbhd
  baseProj : ∀ x, x ∈ nbhd → Grassmannian k N
  baseEmb : E → EuclideanSpace ℝ (Fin (N * N))
  fiberVec : E → EuclideanSpace ℝ (Fin N)
  baseEmb_eq : ∀ x (hx : x ∈ nbhd), baseEmb x = grEmbed k N (baseProj x hx)
  eq_mkMO : ∀ x (hx : x ∈ nbhd), f x = mkMO (baseProj x hx) (fiberVec x)
  fiberVec_mem : ∀ x (hx : x ∈ nbhd), (baseProj x hx).1 *ᵥ (fiberVec x) = (fiberVec x : Fin N → ℝ)
  fiberVec_norm_lt : ∀ x, x ∈ nbhd → ‖fiberVec x‖ < 1
  contDiffOn_base : ContDiffOn ℝ ∞ baseEmb nbhd
  contDiffOn_fiber : ContDiffOn ℝ ∞ fiberVec nbhd

/-- Empty smooth-near-zero witness on `∅`. -/
def SmoothNearZeroData.empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} (f : E → MO k N) : SmoothNearZeroData f (∅ : Set E) :=
  ⟨∅, isOpen_empty, by simp, fun _ h => h.elim, fun _ => 0, fun _ => 0,
    fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
    fun _ h => h.elim, fun _ h => h.elim⟩

lemma SmoothNearZeroData.mapsTo_openDisk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S) {x : E}
    (hx : x ∈ D.nbhd) : f x ∈ openDiskMO k N 1 := by
  rw [D.eq_mkMO x hx, mkMO_mem_openDiskMO_iff le_rfl, grProjVec_eq_self (D.fiberVec_mem x hx)]
  exact D.fiberVec_norm_lt x hx

lemma SmoothNearZeroData.mem_zeroSection_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S) {x : E}
    (hx : x ∈ D.nbhd) : f x ∈ zeroSection k N ↔ D.fiberVec x = 0 := by
  rw [D.eq_mkMO x hx, mkMO_mem_zeroSection_iff, grProjVec_eq_self (D.fiberVec_mem x hx)]

private lemma contDiffAt_euclidMat_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {Pfn : E → EuclideanSpace ℝ (Fin (N * N))} {wfn : E → EuclideanSpace ℝ (Fin N)} {x₀ : E}
    (hP : ContDiffAt ℝ ∞ Pfn x₀) (hw : ContDiffAt ℝ ∞ wfn x₀) :
    ContDiffAt ℝ ∞ (fun x => (WithLp.equiv 2 (Fin N → ℝ)).symm
      (euclidToMat (Pfn x) *ᵥ (wfn x))) x₀ := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.contDiffAt.comp x₀ (contDiffAt_pi.mpr fun i => ?_)
  change ContDiffAt ℝ ∞ (fun x => ∑ j : Fin N, Pfn x (finProdFinEquiv (j, i)) * wfn x j) x₀
  exact ContDiffAt.sum fun j _ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, i))).contDiff.contDiffAt.comp x₀ hP).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x₀ hw)

private lemma contDiffOn_grTubular_emb (k N : ℕ) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (N * N)) =>
      if hq : q ∈ (grTubular k N).nbhd then grEmbed k N ((grTubular k N).retract ⟨q, hq⟩) else 0)
      (grTubular k N).nbhd := by
  let T := grTubular k N
  intro q hq
  have hmd : ContMDiffAt (𝓡 (N * N)) (𝓡 (N * N)) ∞
      (fun y : T.nbhd => grEmbed k N (T.retract y)) ⟨q, hq⟩ :=
    ((contMDiff_grEmbed k N).comp T.contMDiff_retract) ⟨q, hq⟩
  rw [← contMDiffWithinAt_iff_contDiffWithinAt]
  exact ((contMDiffAt_subtype_iff (U := T.nbhd)
    (f := fun y => if hy : y ∈ T.nbhd then grEmbed k N (T.retract ⟨y, hy⟩) else 0)
    (x := ⟨q, hq⟩)).mp (hmd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => dif_pos y.2))).contMDiffWithinAt

private lemma liftOpenDisk_eq_of_eq_mkMO {k N : ℕ} {z : MO k N} (hz : z ∈ openDiskMO k N 1)
    {P : Grassmannian k N} {v : EuclideanSpace ℝ (Fin N)}
    (heq : z = mkMO P v) (hmem : P.1 *ᵥ v = (v : Fin N → ℝ)) (hlt : ‖v‖ < 1) :
    liftOpenDisk hz = ⟨Bundle.TotalSpace.mk P ⟨v, hmem⟩, hlt⟩ := by
  apply (isOpenEmbedding_openDiskToMO k N).injective
  rw [openDiskToMO_liftOpenDisk, heq, openDiskToMO,
    mkMO_of_norm_le_one (by rw [grProjVec_eq_self hmem]; exact hlt.le)]
  exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl
    (heq_of_eq (Subtype.ext (grProjVec_eq_self hmem)))))

/-! ### 2. Unified Relative Smooth Approximation in `MO k N` -/

/-- **Unified relative smooth approximation theorem in `MO k N`**: homotopes `f` (fixing `K_clean`
and everything outside a compact subset of `f ⁻¹' openDiskMO k N (1 / 2)`) to a map `g` admitting
`SmoothNearZeroData g S_dom`. -/
theorem exists_smooth_approx_mo_rel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {k N : ℕ}
    (f : C(E, MO k N)) {S_dom K_all U_clean K_clean : Set E}
    (hS_closed : IsClosed S_dom) (hK_all : IsCompact K_all)
    (hZ_sub : S_dom ∩ f ⁻¹' zeroSection k N ⊆ K_all)
    (hU_clean : IsOpen U_clean) (hK_clean : IsClosed K_clean) (hKU : K_clean ⊆ U_clean)
    (D_clean : SmoothNearZeroData f U_clean) :
    ∃ (g : C(E, MO k N)) (H : C(unitInterval × E, MO k N)) (K_supp : Set E),
      IsCompact K_supp ∧ K_supp ⊆ f ⁻¹' openDiskMO k N (1 / 2) ∧
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      (∀ t x, x ∈ K_clean → H (t, x) = f x) ∧
      (∀ t x, x ∉ K_supp → H (t, x) = f x) ∧
      (∀ t x, x ∈ K_supp → H (t, x) ∈ openDiskMO k N 1) ∧
      Nonempty (SmoothNearZeroData g S_dom) := by
  let Z : Set E := S_dom ∩ f ⁻¹' zeroSection k N
  have hZ_compact : IsCompact Z :=
    hK_all.of_isClosed_subset (hS_closed.inter ((isClosed_zeroSection k N).preimage f.continuous)) hZ_sub
  let Z_dirty : Set E := Z \ U_clean
  have hZ_dirty_compact : IsCompact Z_dirty := hZ_compact.diff hU_clean
  let U_half : Set E := f ⁻¹' openDiskMO k N (1 / 2)
  have hU_half_open : IsOpen U_half := (isOpen_openDiskMO (by norm_num)).preimage f.continuous
  let U_target : Set E := K_cleanᶜ ∩ U_half
  have hU_target_open : IsOpen U_target := hK_clean.isOpen_compl.inter hU_half_open
  have hZd_sub : Z_dirty ⊆ U_target := fun x hx =>
    ⟨fun hkc => hx.2 (hKU hkc), zeroSection_subset_openDiskMO (by norm_num) hx.1.2⟩
  obtain ⟨ρ, W₁, hρ_cd, hρ_Icc, hW₁_open, hZd_W₁, hρ_one, htsupp_sub, htsupp_compact⟩ :=
    exists_smooth_cutoff hZ_dirty_compact hU_target_open hZd_sub
  let C_ρ : Set E := tsupport ρ
  have hW₁_sub_C : W₁ ⊆ C_ρ := fun x hx =>
    subset_closure (show ρ x ≠ 0 by rw [hρ_one x hx]; exact one_ne_zero)
  let U₁ : Set E := f ⁻¹' openDiskMO k N 1
  have hUh_sub_U₁ : U_half ⊆ U₁ := fun x ⟨p, hp, h⟩ => ⟨p, hp.trans (by norm_num), h⟩
  let P_f : ∀ x ∈ U₁, Grassmannian k N := fun x hx => (liftOpenDisk hx).1.1
  let e_f : E → EuclideanSpace ℝ (Fin (N * N)) := fun x =>
    if hx : x ∈ U₁ then grEmbed k N (P_f x hx) else 0
  let v_f : E → EuclideanSpace ℝ (Fin N) := fun x =>
    if hx : x ∈ U₁ then (liftOpenDisk hx).1.2.1 else 0
  have hl_cont : Continuous (fun x : U₁ => liftOpenDisk x.2) :=
    (isOpenEmbedding_openDiskToMO k N).continuous_iff.mpr <| by
      have heq : openDiskToMO k N ∘ (fun x : U₁ => liftOpenDisk x.2) = f ∘ Subtype.val :=
        funext fun x => openDiskToMO_liftOpenDisk x.2
      rw [heq]; exact f.continuous.comp continuous_subtype_val
  have he_f_cont : ContinuousOn e_f U₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((contMDiff_grEmbed k N).continuous.comp
      (continuous_fst.comp ((isInducing_tautEmbed k N).continuous.comp
        (continuous_subtype_val.comp hl_cont)))).congr fun x => by
      change grEmbed k N (liftOpenDisk x.2).1.1 = e_f x.1; simp [e_f, dif_pos x.2, P_f]
  have hv_f_cont : ContinuousOn v_f U₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
      (continuous_subtype_val.comp hl_cont))).congr fun x => by
      change (liftOpenDisk x.2).1.2.1 = v_f x.1; simp [v_f, dif_pos x.2]
  let B_bad : Set E := (S_dom ∩ C_ρ) \ (W₁ ∪ D_clean.nbhd)
  have hB_bad_compact : IsCompact B_bad :=
    (htsupp_compact.inter_left hS_closed).diff (hW₁_open.union D_clean.isOpen_nbhd)
  have hB_bad_pos : ∀ x ∈ B_bad, 0 < ‖v_f x‖ := fun x hx => by
    have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (htsupp_sub hx.1.2).2
    refine norm_pos_iff.mpr fun hv0 => ?_
    have hxz : f x ∈ zeroSection k N := by
      rw [← mkMO_liftOpenDisk hxU₁, mkMO_mem_zeroSection_iff,
        grProjVec_eq_self (liftOpenDisk hxU₁).1.2.2]
      simpa [v_f, dif_pos hxU₁] using hv0
    by_cases hxu : x ∈ U_clean
    · exact hx.2 (Or.inr (D_clean.zero_subset ⟨hxu, hxz⟩))
    · exact hx.2 (Or.inl (hZd_W₁ ⟨⟨hx.1.1, hxz⟩, hxu⟩))
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ : ∃ m₀ > 0, ∀ x ∈ B_bad, m₀ ≤ ‖v_f x‖ := by
    rcases B_bad.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1 / 2, by norm_num, fun x hx => (hemp ▸ hx : x ∈ (∅ : Set _)).elim⟩
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := hB_bad_compact.exists_isMinOn hne
        (continuous_norm.comp_continuousOn (hv_f_cont.mono fun x hx => hUh_sub_U₁ (htsupp_sub hx.1.2).2))
      exact ⟨‖v_f x₀‖, hB_bad_pos x₀ hx₀, fun x hx => hx₀_min hx⟩
  let η : ℝ := min (m₀ / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_tube⟩ := exists_grTube_delta k N hη_pos
  obtain ⟨V₁, Q_s, hV₁_open, hC_V₁, hV₁_sub, hQ_s_cd, hQ_s_dist⟩ :=
    exists_contDiffOn_approx_of_isCompact hU_half_open htsupp_compact
      (htsupp_sub.trans inter_subset_right) (he_f_cont.mono hUh_sub_U₁) hδ_pos
  obtain ⟨V₂, w_s, hV₂_open, hC_V₂, hV₂_sub, hw_s_cd, hw_s_dist⟩ :=
    exists_contDiffOn_approx_of_isCompact hU_half_open htsupp_compact
      (htsupp_sub.trans inter_subset_right) (hv_f_cont.mono hUh_sub_U₁) hη_pos
  let V : Set E := V₁ ∩ V₂
  have hV_open : IsOpen V := hV₁_open.inter hV₂_open
  have hC_V : C_ρ ⊆ V := subset_inter hC_V₁ hC_V₂
  have hV_half : V ⊆ U_half := inter_subset_left.trans hV₁_sub
  let T := grTubular k N
  have hQ_mem : ∀ (t : unitInterval) (x : E) (hx : x ∈ V),
      ((1 - (t : ℝ) * ρ x) • e_f x + ((t : ℝ) * ρ x) • Q_s x) ∈ T.nbhd := fun t x hx => by
    have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (hV_half hx)
    have hts : (t : ℝ) * ρ x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.2.1 (hρ_Icc x).1, by nlinarith [t.2.1, t.2.2, (hρ_Icc x).1, (hρ_Icc x).2]⟩
    have hdiff : ((1 - (t : ℝ) * ρ x) • e_f x + ((t : ℝ) * ρ x) • Q_s x) - grEmbed k N (P_f x hxU₁) =
        ((t : ℝ) * ρ x) • (Q_s x - e_f x) := by
      have he : e_f x = grEmbed k N (P_f x hxU₁) := dif_pos hxU₁
      rw [← he, sub_smul, one_smul, smul_sub]; abel
    have hnorm : ‖((1 - (t : ℝ) * ρ x) • e_f x + ((t : ℝ) * ρ x) • Q_s x) - grEmbed k N (P_f x hxU₁)‖ < δ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hts.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hts.2).trans_lt (hQ_s_dist x hx.1)
    exact (hδ_tube (P_f x hxU₁) _ hnorm).1
  let Hfun : unitInterval × E → MO k N := fun ⟨t, x⟩ =>
    if hx : x ∈ V then
      let s := (t : ℝ) * ρ x
      mkMO (T.retract ⟨(1 - s) • e_f x + s • Q_s x, hQ_mem t x hx⟩) ((1 - s) • v_f x + s • w_s x)
    else f x
  have hH_eq_f_of_zero : ∀ (t : unitInterval) (x : E), (t : ℝ) * ρ x = 0 → Hfun (t, x) = f x := fun t x h0 => by
    by_cases hxV : x ∈ V
    · have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (hV_half hxV)
      simp only [Hfun, dif_pos hxV, h0, sub_zero, one_smul, zero_smul, add_zero]
      have hPe : ∀ hmem : e_f x ∈ T.nbhd,
          T.retract ⟨e_f x, hmem⟩ = P_f x hxU₁ := fun hmem => by
        rw [show (⟨e_f x, hmem⟩ : T.nbhd) = ⟨grEmbed k N (P_f x hxU₁), T.mem_nbhd_of_mem_range _⟩ from
          Subtype.ext (dif_pos hxU₁), T.retract_apply_emb]
      rw [hPe, show v_f x = (liftOpenDisk hxU₁).1.2.1 from dif_pos hxU₁]
      exact mkMO_liftOpenDisk hxU₁
    · exact dif_neg hxV
  have hH_eq_f_of_notMem_C : ∀ (t : unitInterval) (x : E), x ∉ C_ρ → Hfun (t, x) = f x := fun t x hxC =>
    hH_eq_f_of_zero t x (by rw [image_eq_zero_of_notMem_tsupport hxC, mul_zero])
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
    by_cases hx₀ : x₀ ∈ V
    · have hcont_V : ContinuousOn Hfun ((univ : Set unitInterval) ×ˢ V) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hs_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) =>
            (p.1.1 : ℝ) * ρ p.1.2) :=
          (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).mul
            (hρ_cd.continuous.comp (continuous_snd.comp continuous_subtype_val))
        have he_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) => e_f p.1.2) :=
          he_f_cont.comp_continuous (continuous_snd.comp continuous_subtype_val)
            fun p => hUh_sub_U₁ (hV_half p.2.2)
        have hv_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) => v_f p.1.2) :=
          hv_f_cont.comp_continuous (continuous_snd.comp continuous_subtype_val)
            fun p => hUh_sub_U₁ (hV_half p.2.2)
        have hQ_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) => Q_s p.1.2) :=
          hQ_s_cd.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2.2.1
        have hw_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) => w_s p.1.2) :=
          hw_s_cd.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val) fun p => p.2.2.2
        have hQmix : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) =>
            (⟨(1 - (p.1.1 : ℝ) * ρ p.1.2) • e_f p.1.2 + ((p.1.1 : ℝ) * ρ p.1.2) • Q_s p.1.2,
              hQ_mem p.1.1 p.1.2 p.2.2⟩ : T.nbhd)) :=
          (((continuous_const.sub hs_c).smul he_c).add (hs_c.smul hQ_c)).subtype_mk _
        have hvmix : Continuous (fun p : ((univ : Set unitInterval) ×ˢ V : Set (unitInterval × E)) =>
            (1 - (p.1.1 : ℝ) * ρ p.1.2) • v_f p.1.2 + ((p.1.1 : ℝ) * ρ p.1.2) • w_s p.1.2) :=
          ((continuous_const.sub hs_c).smul hv_c).add (hs_c.smul hw_c)
        exact ((continuous_mkMO k N).comp ((T.contMDiff_retract.continuous.comp hQmix).prodMk hvmix)).congr
          fun p => by simp [Hfun, dif_pos p.2.2]
      exact hcont_V.continuousAt ((isOpen_univ.prod hV_open).mem_nhds ⟨mem_univ _, hx₀⟩)
    · have hxC : x₀ ∉ C_ρ := fun hc => hx₀ (hC_V hc)
      exact (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isOpen_univ.prod isClosed_closure.isOpen_compl).mem_nhds
          ⟨mem_univ _, hxC⟩) fun p hp => hH_eq_f_of_notMem_C p.1 p.2 hp.2)
  let H : C(unitInterval × E, MO k N) := ⟨Hfun, hH_cont⟩
  let g : C(E, MO k N) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let W_new : Set E := W₁ ∪ D_clean.nbhd
  have hW_new_open : IsOpen W_new := hW₁_open.union D_clean.isOpen_nbhd
  have hnorm_v_Vt : ∀ (t : unitInterval) (x : E) (hxV : x ∈ V),
      ‖grProjVec (T.retract ⟨(1 - (t : ℝ) * ρ x) • e_f x + ((t : ℝ) * ρ x) • Q_s x,
          hQ_mem t x hxV⟩) ((1 - (t : ℝ) * ρ x) • v_f x + ((t : ℝ) * ρ x) • w_s x)‖ < 3 / 4 :=
    fun t x hxV => by
    have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (hV_half hxV)
    have hvf_lt : ‖v_f x‖ < 1 / 2 := by
      rcases hV_half hxV with ⟨q, hq, hfq⟩
      rcases (thomMk_eq_thomMk_iff _ q).mp ((openDiskToMO_liftOpenDisk hxU₁).trans hfq) with h' | ⟨_, hq1⟩
      · exact (show ‖v_f x‖ = ‖q.1.2‖ by
          rw [show v_f x = (liftOpenDisk hxU₁).1.2.1 from dif_pos hxU₁]
          exact congrArg (fun d : DiskBundle _ _ => ‖d.1.2‖) h').trans_lt hq
      · linarith
    have hts : (t : ℝ) * ρ x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg t.2.1 (hρ_Icc x).1, by nlinarith [t.2.1, t.2.2, (hρ_Icc x).1, (hρ_Icc x).2]⟩
    have hmix : ‖(1 - (t : ℝ) * ρ x) • v_f x + ((t : ℝ) * ρ x) • w_s x‖ < 3 / 4 := by
      rw [show (1 - (t : ℝ) * ρ x) • v_f x + ((t : ℝ) * ρ x) • w_s x =
          v_f x + ((t : ℝ) * ρ x) • (w_s x - v_f x) by rw [sub_smul, one_smul, smul_sub]; abel]
      calc ‖v_f x + ((t : ℝ) * ρ x) • (w_s x - v_f x)‖
          ≤ ‖v_f x‖ + ((t : ℝ) * ρ x) * ‖w_s x - v_f x‖ := by
            have h1 := norm_add_le (v_f x) (((t : ℝ) * ρ x) • (w_s x - v_f x))
            rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hts.1] at h1
        _ < 1 / 2 + 1 * η := add_lt_add hvf_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hts.2 (norm_nonneg _)) (by simpa using hw_s_dist x hxV.2))
        _ ≤ 3 / 4 := by linarith [min_le_right (m₀ / 4) (1 / 4)]
    exact (norm_grProjVec_le _ _).trans_lt hmix
  have hnorm_v_V (x : E) (hxV : x ∈ V) := by simpa using hnorm_v_Vt 1 x hxV
  have hg_zero_sub : S_dom ∩ g ⁻¹' zeroSection k N ⊆ W_new := by
    intro x ⟨hxS, hxz⟩; by_contra hxW
    by_cases hxC : x ∈ C_ρ
    · have hxV : x ∈ V := hC_V hxC
      have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (hV_half hxV)
      have hm_le : m₀ ≤ ‖v_f x‖ := hm₀_le x ⟨⟨hxS, hxC⟩, hxW⟩
      have hvf_lt : ‖v_f x‖ < 1 := by
        rw [show v_f x = (liftOpenDisk hxU₁).1.2.1 from dif_pos hxU₁]; exact (liftOpenDisk hxU₁).2
      let P₁ := T.retract ⟨(1 - ρ x) • e_f x + ρ x • Q_s x, by simpa using hQ_mem 1 x hxV⟩
      have hP₁_dist : ‖grEmbed k N P₁ - grEmbed k N (P_f x hxU₁)‖ < η := by
        have hdiff : ((1 - ρ x) • e_f x + ρ x • Q_s x) - grEmbed k N (P_f x hxU₁) =
            ρ x • (Q_s x - e_f x) := by
          have he : e_f x = grEmbed k N (P_f x hxU₁) := dif_pos hxU₁
          rw [← he, sub_smul, one_smul, smul_sub]; abel
        have hlt : ‖((1 - ρ x) • e_f x + ρ x • Q_s x) - grEmbed k N (P_f x hxU₁)‖ < δ := by
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_Icc x).1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hρ_Icc x).2).trans_lt (hQ_s_dist x hxV.1)
        exact (hδ_tube (P_f x hxU₁) _ hlt).2
      have hgx : g x = mkMO P₁ ((1 - ρ x) • v_f x + ρ x • w_s x) := by
        change Hfun (1, x) = _; simp [Hfun, dif_pos hxV, P₁]
      change g x ∈ zeroSection k N at hxz
      rw [hgx, mkMO_mem_zeroSection_iff] at hxz
      have hsub_eq : grProjVec P₁ ((1 - ρ x) • v_f x + ρ x • w_s x) - v_f x =
          (grProjVec P₁ (v_f x) - grProjVec (P_f x hxU₁) (v_f x)) +
          ρ x • grProjVec P₁ (w_s x - v_f x) := by
        have hlin : grProjVec P₁ ((1 - ρ x) • v_f x + ρ x • w_s x) =
            grProjVec P₁ (v_f x) + ρ x • grProjVec P₁ (w_s x - v_f x) := by
          ext i
          change (P₁.1 *ᵥ ((1 - ρ x) • (v_f x : Fin N → ℝ) + ρ x • (w_s x : Fin N → ℝ))) i =
            (P₁.1 *ᵥ v_f x) i + ρ x * (P₁.1 *ᵥ (w_s x - v_f x : Fin N → ℝ)) i
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub]
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have hself : grProjVec (P_f x hxU₁) (v_f x) = v_f x := by
          simpa [v_f, dif_pos hxU₁] using grProjVec_eq_self (liftOpenDisk hxU₁).1.2.2
        rw [hlin, hself]; abel
      have h1 : ‖grProjVec P₁ (v_f x) - grProjVec (P_f x hxU₁) (v_f x)‖ < η :=
        (norm_grProjVec_sub_le P₁ (P_f x hxU₁) (v_f x)).trans_lt
          (by nlinarith [norm_nonneg (grEmbed k N P₁ - grEmbed k N (P_f x hxU₁)), norm_nonneg (v_f x)])
      have h2 : ‖ρ x • grProjVec P₁ (w_s x - v_f x)‖ < η := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ_Icc x).1]
        exact ((mul_le_of_le_one_left (norm_nonneg _) (hρ_Icc x).2).trans
          (norm_grProjVec_le P₁ _)).trans_lt (hw_s_dist x hxV.2)
      have hbound : ‖grProjVec P₁ ((1 - ρ x) • v_f x + ρ x • w_s x) - v_f x‖ < m₀ := by
        rw [hsub_eq]; exact (norm_add_le _ _).trans_lt
          ((add_lt_add h1 h2).trans (by linarith [min_le_left (m₀ / 4) (1 / 4), hm₀_pos]))
      rw [hxz, zero_sub, norm_neg] at hbound; linarith
    · change g x ∈ zeroSection k N at hxz
      rw [show g x = f x from hH_eq_f_of_notMem_C 1 x hxC] at hxz
      by_cases hxu : x ∈ U_clean
      · exact hxW (Or.inr (D_clean.zero_subset ⟨hxu, hxz⟩))
      · exact hxW (Or.inl (hZd_W₁ ⟨⟨hxS, hxz⟩, hxu⟩))
  have hg_maps : ∀ x ∈ W_new, g x ∈ openDiskMO k N 1 := fun x hx => by
    by_cases hxV : x ∈ V
    · have hgx : g x = mkMO (T.retract ⟨(1 - ρ x) • e_f x + ρ x • Q_s x, by simpa using hQ_mem 1 x hxV⟩)
          ((1 - ρ x) • v_f x + ρ x • w_s x) := by change Hfun (1, x) = _; simp [Hfun, dif_pos hxV]
      rw [hgx, mkMO_mem_openDiskMO_iff le_rfl]
      exact (hnorm_v_V x hxV).trans (by norm_num)
    · have hxC : x ∉ C_ρ := fun hc => hxV (hC_V hc)
      rw [show g x = f x from hH_eq_f_of_notMem_C 1 x hxC]
      exact D_clean.mapsTo_openDisk (hx.resolve_left fun hx1 => hxC (hW₁_sub_C hx1))
  let P_g : ∀ x ∈ W_new, Grassmannian k N := fun x hx => (liftOpenDisk (hg_maps x hx)).1.1
  let e_g : E → EuclideanSpace ℝ (Fin (N * N)) := fun x =>
    if hx : x ∈ W_new then grEmbed k N (P_g x hx) else 0
  let v_g : E → EuclideanSpace ℝ (Fin N) := fun x =>
    if hx : x ∈ W_new then (liftOpenDisk (hg_maps x hx)).1.2.1 else 0
  have hcd_W_new : ContDiffOn ℝ ∞ e_g W_new ∧ ContDiffOn ℝ ∞ v_g W_new := by
    suffices h : ∀ x₀ ∈ W_new, ContDiffAt ℝ ∞ e_g x₀ ∧ ContDiffAt ℝ ∞ v_g x₀ from
      ⟨fun x hx => (h x hx).1.contDiffWithinAt, fun x hx => (h x hx).2.contDiffWithinAt⟩
    intro x₀ hx₀
    have hlocal_mix : ∀ (U_loc : Set E) (Qfn : E → EuclideanSpace ℝ (Fin (N * N)))
        (wfn : E → EuclideanSpace ℝ (Fin N)),
        IsOpen U_loc → x₀ ∈ U_loc → U_loc ⊆ W_new →
        ContDiffAt ℝ ∞ Qfn x₀ → ContDiffAt ℝ ∞ wfn x₀ →
        (∀ x ∈ U_loc, ∃ hq : Qfn x ∈ T.nbhd,
          ‖grProjVec (T.retract ⟨Qfn x, hq⟩) (wfn x)‖ < 1 ∧
          g x = mkMO (T.retract ⟨Qfn x, hq⟩) (wfn x)) →
        ContDiffAt ℝ ∞ e_g x₀ ∧ ContDiffAt ℝ ∞ v_g x₀ := fun U_loc Qfn wfn hUo hxU hUW hQcd hwcd hspec => by
      have hEg_at : ContDiffAt ℝ ∞ (fun x =>
          if hq : Qfn x ∈ T.nbhd then grEmbed k N (T.retract ⟨Qfn x, hq⟩) else 0) x₀ :=
        ((contDiffOn_grTubular_emb k N).contDiffAt (T.nbhd.isOpen.mem_nhds (hspec x₀ hxU).1)).comp x₀ hQcd
      have hlift_loc : ∀ x (hx : x ∈ U_loc),
          liftOpenDisk (hg_maps x (hUW hx)) =
            ⟨Bundle.TotalSpace.mk (T.retract ⟨Qfn x, (hspec x hx).1⟩) (grProjFiber _ (wfn x)),
              (hspec x hx).2.1⟩ := fun x hx => by
        apply (isOpenEmbedding_openDiskToMO k N).injective
        rw [openDiskToMO_liftOpenDisk, openDiskToMO, ← mkMO_of_norm_le_one (hspec x hx).2.1.le]
        exact (hspec x hx).2.2
      refine ⟨hEg_at.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) fun x hx => by
          dsimp only [e_g, P_g]; rw [dif_pos (hUW hx), dif_pos (hspec x hx).1]
          exact congrArg (fun p : OpenDiskBundle k N => grEmbed k N p.1.1) (hlift_loc x hx)),
        (contDiffAt_euclidMat_mulVec hEg_at hwcd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hUo.mem_nhds hxU) fun x hx => by
            dsimp only [v_g]; rw [dif_pos (hUW hx), dif_pos (hspec x hx).1]
            exact (congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) (hlift_loc x hx)).trans
              (by simp [tautEmbed, grProjFiber, grProjVec, grEmbed]))⟩
    rcases hx₀ with hx₁ | hxD
    · exact hlocal_mix (W₁ ∩ V) Q_s w_s (hW₁_open.inter hV_open) ⟨hx₁, hC_V (hW₁_sub_C hx₁)⟩
        (inter_subset_left.trans subset_union_left)
        (hQ_s_cd.contDiffAt (hV₁_open.mem_nhds (hC_V (hW₁_sub_C hx₁)).1))
        (hw_s_cd.contDiffAt (hV₂_open.mem_nhds (hC_V (hW₁_sub_C hx₁)).2))
        fun x ⟨hx1, hxV⟩ =>
          ⟨by simpa [hρ_one x hx1] using hQ_mem 1 x hxV,
            by simpa [hρ_one x hx1] using (hnorm_v_V x hxV).trans (by norm_num : (3 / 4 : ℝ) < 1),
            by change Hfun (1, x) = _; simp [Hfun, dif_pos hxV, hρ_one x hx1]⟩
    · by_cases hxC : x₀ ∈ C_ρ
      · have hxV : x₀ ∈ V := hC_V hxC
        have hD_eq : ∀ x ∈ D_clean.nbhd ∩ V,
            e_f x = D_clean.baseEmb x ∧ v_f x = D_clean.fiberVec x := fun x ⟨hxD', hxV'⟩ => by
          have hxU₁ : x ∈ U₁ := hUh_sub_U₁ (hV_half hxV')
          have hl := liftOpenDisk_eq_of_eq_mkMO hxU₁ (D_clean.eq_mkMO x hxD')
            (D_clean.fiberVec_mem x hxD') (D_clean.fiberVec_norm_lt x hxD')
          exact ⟨by dsimp only [e_f, P_f]; rw [dif_pos hxU₁, hl]; exact (D_clean.baseEmb_eq x hxD').symm,
            by dsimp only [v_f]; rw [dif_pos hxU₁, hl]⟩
        exact hlocal_mix (D_clean.nbhd ∩ V)
          (fun x => (1 - ρ x) • D_clean.baseEmb x + ρ x • Q_s x)
          (fun x => (1 - ρ x) • D_clean.fiberVec x + ρ x • w_s x)
          (D_clean.isOpen_nbhd.inter hV_open) ⟨hxD, hxV⟩
          (inter_subset_left.trans subset_union_right)
          (((contDiffAt_const.sub hρ_cd.contDiffAt).smul
            (D_clean.contDiffOn_base.contDiffAt (D_clean.isOpen_nbhd.mem_nhds hxD))).add
            (hρ_cd.contDiffAt.smul (hQ_s_cd.contDiffAt (hV₁_open.mem_nhds hxV.1))))
          (((contDiffAt_const.sub hρ_cd.contDiffAt).smul
            (D_clean.contDiffOn_fiber.contDiffAt (D_clean.isOpen_nbhd.mem_nhds hxD))).add
            (hρ_cd.contDiffAt.smul (hw_s_cd.contDiffAt (hV₂_open.mem_nhds hxV.2))))
          fun x hx => by
            obtain ⟨he_eq, hv_eq⟩ := hD_eq x hx
            refine ⟨by rw [← he_eq]; simpa using hQ_mem 1 x hx.2,
              by simpa [he_eq, hv_eq] using (hnorm_v_V x hx.2).trans (by norm_num : (3 / 4 : ℝ) < 1),
              by change Hfun (1, x) = _; simp [Hfun, dif_pos hx.2, he_eq, hv_eq]⟩
      · have hnhds : D_clean.nbhd ∩ C_ρᶜ ∈ 𝓝 x₀ :=
          (D_clean.isOpen_nbhd.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hxD, hxC⟩
        have hl : ∀ x (hx : x ∈ D_clean.nbhd ∩ C_ρᶜ),
            liftOpenDisk (hg_maps x (Or.inr hx.1)) =
              ⟨Bundle.TotalSpace.mk (D_clean.baseProj x hx.1)
                ⟨D_clean.fiberVec x, D_clean.fiberVec_mem x hx.1⟩,
                D_clean.fiberVec_norm_lt x hx.1⟩ := fun x hx =>
          liftOpenDisk_eq_of_eq_mkMO (hg_maps x (Or.inr hx.1))
            ((hH_eq_f_of_notMem_C 1 x hx.2).trans (D_clean.eq_mkMO x hx.1))
            (D_clean.fiberVec_mem x hx.1) (D_clean.fiberVec_norm_lt x hx.1)
        exact ⟨(D_clean.contDiffOn_base.contDiffAt (D_clean.isOpen_nbhd.mem_nhds hxD)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem hnhds fun x hx => by
              dsimp only [e_g, P_g]; rw [dif_pos (show x ∈ W_new from Or.inr hx.1)]
              exact (congrArg (fun p : OpenDiskBundle k N => grEmbed k N p.1.1) (hl x hx)).trans
                (D_clean.baseEmb_eq x hx.1).symm),
          (D_clean.contDiffOn_fiber.contDiffAt (D_clean.isOpen_nbhd.mem_nhds hxD)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem hnhds fun x hx => by
              dsimp only [v_g]; rw [dif_pos (show x ∈ W_new from Or.inr hx.1)]
              exact congrArg (fun p : OpenDiskBundle k N => (tautEmbed k N p.1).2) (hl x hx))⟩
  refine ⟨g, H, C_ρ, htsupp_compact, htsupp_sub.trans inter_subset_right,
    fun x => hH_eq_f_of_zero 0 x (by simp), fun _ => rfl,
    fun t x hxk => hH_eq_f_of_notMem_C t x fun hxc => (htsupp_sub hxc).1 hxk,
    hH_eq_f_of_notMem_C, fun t x hxC => by
      change Hfun (t, x) ∈ openDiskMO k N 1
      rw [show Hfun (t, x) = _ from dif_pos (hC_V hxC), mkMO_mem_openDiskMO_iff le_rfl]
      exact (hnorm_v_Vt t x (hC_V hxC)).trans (by norm_num), ⟨⟨W_new, hW_new_open, hg_zero_sub, P_g, e_g, v_g,
      fun _ hx => dif_pos hx,
      fun x hx => by rw [show v_g x = (liftOpenDisk (hg_maps x hx)).1.2.1 from dif_pos hx]; exact (mkMO_liftOpenDisk (hg_maps x hx)).symm,
      fun x hx => by rw [show v_g x = (liftOpenDisk (hg_maps x hx)).1.2.1 from dif_pos hx]; exact (liftOpenDisk (hg_maps x hx)).1.2.2,
      fun x hx => by rw [show v_g x = (liftOpenDisk (hg_maps x hx)).1.2.1 from dif_pos hx]; exact (liftOpenDisk (hg_maps x hx)).2,
      hcd_W_new.1, hcd_W_new.2⟩⟩⟩

/-! ### 3. Absolute and Collared Homotopy Smooth Approximation -/

private lemma moBase_notMem_openDiskMO {k N : ℕ} {r : ℝ} (hr : r ≤ 1) :
    moBase k N ∉ openDiskMO k N r := by
  rintro ⟨p, hp, h⟩; linarith [(thomMk_eq_basepoint_iff p).mp h.symm]

private lemma moBase_notMem_zeroSection {k N : ℕ} : moBase k N ∉ zeroSection k N :=
  fun h => moBase_notMem_openDiskMO (r := 1) le_rfl (zeroSection_subset_openDiskMO zero_lt_one h)

/-- **Absolute smooth approximation in `MO k N`**: any ball-supported continuous map `ℝ^m → MO k N`
is ball-supportedly homotopic to a ball-supported map smooth on an open neighborhood of its zero set. -/
theorem exists_smooth_approx_mo {m k N : ℕ} (f : BallSupportedMO m k N) :
    ∃ (g : BallSupportedMO m k N),
      g.homotopyClass = f.homotopyClass ∧
      Nonempty (SmoothNearZeroData g.toContinuousMap Set.univ) := by
  have hZ_sub : Set.univ ∩ f.toContinuousMap ⁻¹' zeroSection k N ⊆ Metric.closedBall 0 f.radius := by
    rintro x ⟨_, hxz⟩; by_contra hx
    have hbase := f.support_ball x fun hb => hx (Metric.ball_subset_closedBall hb)
    exact moBase_notMem_zeroSection (by change f.toContinuousMap x ∈ zeroSection k N at hxz; rwa [hbase] at hxz)
  obtain ⟨gC, H, K_supp, _, hK_half, hH0, hH1, _, hH_out, _, hD⟩ :=
    exists_smooth_approx_mo_rel f.toContinuousMap isClosed_univ (isCompact_closedBall 0 f.radius)
      hZ_sub isOpen_empty isClosed_empty Subset.rfl (SmoothNearZeroData.empty f.toContinuousMap)
  have hH_ball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) f.radius →
      H (t, x) = moBase k N := fun t x hx => by
    have hxK : x ∉ K_supp := fun hk => by
      have hm : f.toContinuousMap x ∈ openDiskMO k N (1 / 2) := hK_half hk
      rw [f.support_ball x hx] at hm
      exact moBase_notMem_openDiskMO (by norm_num) hm
    rw [hH_out t x hxK, f.support_ball x hx]
  let g : BallSupportedMO m k N :=
    ⟨gC, f.radius, f.radius_pos, fun x hx => by rw [← hH1 x]; exact hH_ball 1 x hx⟩
  exact ⟨g, (homotopyGroupClassOfBallSupport_eq_of_homotopy
    f.support_ball g.support_ball H hH0 hH1 hH_ball).symm, hD⟩

/-- **Relative smooth approximation of a homotopy in `MO k N`**: produces a collared ball-supported
homotopy `G : ℝ × ℝ^m → MO k N` equal to `h₀` for `t ≤ 1/8`, `h₁` for `t ≥ 7/8`, and smooth on
an open neighborhood of its zero set on `[0, 1] × ℝ^m`. -/
theorem exists_smooth_approx_mo_homotopy {m k N : ℕ}
    {h₀ h₁ : BallSupportedMO m k N}
    (D₀ : SmoothNearZeroData h₀.toContinuousMap Set.univ)
    (D₁ : SmoothNearZeroData h₁.toContinuousMap Set.univ)
    {R : ℝ} (H : C(unitInterval × EuclideanSpace ℝ (Fin m), MO k N))
    (hH0 : ∀ x, H (0, x) = h₀.toContinuousMap x)
    (hH1 : ∀ x, H (1, x) = h₁.toContinuousMap x)
    (hHR : ∀ s x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → H (s, x) = moBase k N) :
    ∃ (G : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N)),
      (∀ t x, t ≤ 1 / 8 → G (t, x) = h₀.toContinuousMap x) ∧
      (∀ t x, 7 / 8 ≤ t → G (t, x) = h₁.toContinuousMap x) ∧
      (∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R → G (t, x) = moBase k N) ∧
      Nonempty (SmoothNearZeroData G (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) := by
  let τ : ℝ → unitInterval := fun t =>
    ⟨Real.smoothTransition (2 * t - 1 / 2), Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτ_cont : Continuous τ := Continuous.subtype_mk
    (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub continuous_const)) _
  have hτ_zero : ∀ t ≤ (1 / 4 : ℝ), τ t = 0 := fun t ht => Subtype.ext (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hτ_one : ∀ t ≥ (3 / 4 : ℝ), τ t = 1 := fun t ht => Subtype.ext (Real.smoothTransition.one_of_one_le (by linarith))
  let F : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N) :=
    ⟨fun p => H (τ p.1, p.2), H.continuous.comp ((hτ_cont.comp continuous_fst).prodMk continuous_snd)⟩
  let U_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 1 / 4 ∨ 3 / 4 < p.1}
  let K_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 ≤ 1 / 8 ∨ 7 / 8 ≤ p.1}
  let W_clean : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    ({p | p.1 < 1 / 4} ∩ Prod.snd ⁻¹' D₀.nbhd) ∪ ({p | 3 / 4 < p.1} ∩ Prod.snd ⁻¹' D₁.nbhd)
  have hW_clean_open : IsOpen W_clean :=
    ((isOpen_lt continuous_fst continuous_const).inter (D₀.isOpen_nbhd.preimage continuous_snd)).union
      ((isOpen_lt continuous_const continuous_fst).inter (D₁.isOpen_nbhd.preimage continuous_snd))
  have hmemL : ∀ {p : ℝ × EuclideanSpace ℝ (Fin m)}, p ∈ W_clean → p.1 < 1 / 2 →
      p.1 < 1 / 4 ∧ p.2 ∈ D₀.nbhd := fun {p} hp hlt =>
    hp.elim id fun ⟨hgt, _⟩ => by exfalso; change 3 / 4 < p.1 at hgt; linarith
  have hmemR : ∀ {p : ℝ × EuclideanSpace ℝ (Fin m)}, p ∈ W_clean → ¬ p.1 < 1 / 2 →
      3 / 4 < p.1 ∧ p.2 ∈ D₁.nbhd := fun {p} hp hge =>
    hp.elim (fun ⟨hlt, _⟩ => by exfalso; change p.1 < 1 / 4 at hlt; linarith) id
  have hcd_piece : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {φ₀ φ₁ : EuclideanSpace ℝ (Fin m) → V},
      ContDiffOn ℝ ∞ φ₀ D₀.nbhd → ContDiffOn ℝ ∞ φ₁ D₁.nbhd →
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin m) => if p.1 < 1 / 2 then φ₀ p.2 else φ₁ p.2) W_clean :=
    fun h₀cd h₁cd p hp => by
      rcases hp with ⟨hlt, hD₀⟩ | ⟨hgt, hD₁⟩
      · change p.1 < 1 / 4 at hlt
        have hnhds : {q : ℝ × EuclideanSpace ℝ (Fin m) | q.1 < (1 / 2 : ℝ)} ∈ 𝓝 p :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds (by change p.1 < 1 / 2; linarith)
        exact (((h₀cd.contDiffAt (D₀.isOpen_nbhd.mem_nhds hD₀)).comp p contDiffAt_snd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun q hq => if_pos hq)).contDiffWithinAt
      · change 3 / 4 < p.1 at hgt
        have hnhds : {q : ℝ × EuclideanSpace ℝ (Fin m) | (1 / 2 : ℝ) < q.1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds (by change 1 / 2 < p.1; linarith)
        exact (((h₁cd.contDiffAt (D₁.isOpen_nbhd.mem_nhds hD₁)).comp p contDiffAt_snd).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem hnhds fun q hq => if_neg (not_lt.mpr (le_of_lt hq)))).contDiffWithinAt
  let D_clean : SmoothNearZeroData F U_clean :=
    { nbhd := W_clean, isOpen_nbhd := hW_clean_open
      zero_subset := fun p ⟨hpU, hpz⟩ => by
        rcases hpU with hlt | hgt
        · left; refine ⟨hlt, D₀.zero_subset ⟨mem_univ _, ?_⟩⟩
          change H (τ p.1, p.2) ∈ zeroSection k N at hpz; rwa [hτ_zero p.1 hlt.le, hH0] at hpz
        · right; refine ⟨hgt, D₁.zero_subset ⟨mem_univ _, ?_⟩⟩
          change H (τ p.1, p.2) ∈ zeroSection k N at hpz; rwa [hτ_one p.1 hgt.le, hH1] at hpz
      baseProj := fun p hp =>
        if h : p.1 < 1 / 2 then D₀.baseProj p.2 (hmemL hp h).2 else D₁.baseProj p.2 (hmemR hp h).2
      baseEmb := fun p => if p.1 < 1 / 2 then D₀.baseEmb p.2 else D₁.baseEmb p.2
      fiberVec := fun p => if p.1 < 1 / 2 then D₀.fiberVec p.2 else D₁.fiberVec p.2
      baseEmb_eq := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [if_pos h, dif_pos h]; exact D₀.baseEmb_eq p.2 _
        · rw [if_neg h, dif_neg h]; exact D₁.baseEmb_eq p.2 _
      eq_mkMO := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [dif_pos h, if_pos h]; change H (τ p.1, p.2) = _
          rw [hτ_zero p.1 (hmemL hp h).1.le, hH0]; exact D₀.eq_mkMO p.2 _
        · rw [dif_neg h, if_neg h]; change H (τ p.1, p.2) = _
          rw [hτ_one p.1 (hmemR hp h).1.le, hH1]; exact D₁.eq_mkMO p.2 _
      fiberVec_mem := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [dif_pos h, if_pos h]; exact D₀.fiberVec_mem p.2 _
        · rw [dif_neg h, if_neg h]; exact D₁.fiberVec_mem p.2 _
      fiberVec_norm_lt := fun p hp => by
        by_cases h : p.1 < 1 / 2
        · rw [if_pos h]; exact D₀.fiberVec_norm_lt p.2 (hmemL hp h).2
        · rw [if_neg h]; exact D₁.fiberVec_norm_lt p.2 (hmemR hp h).2
      contDiffOn_base := hcd_piece D₀.contDiffOn_base D₁.contDiffOn_base
      contDiffOn_fiber := hcd_piece D₀.contDiffOn_fiber D₁.contDiffOn_fiber }
  have hZ_sub : (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∩ F ⁻¹' zeroSection k N ⊆
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 R := by
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, hxz⟩; refine ⟨ht, ?_⟩; by_contra hx
    have hb : F (t, x) = moBase k N := hHR (τ t) x fun hb => hx (Metric.ball_subset_closedBall hb)
    exact moBase_notMem_zeroSection (by change F (t, x) ∈ zeroSection k N at hxz; rwa [hb] at hxz)
  have hU_clean : IsOpen U_clean :=
    (isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst)
  have hK_clean : IsClosed K_clean :=
    (isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_fst)
  have hKU : K_clean ⊆ U_clean := fun p hp => hp.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
  obtain ⟨G, H', K_supp, _, hK_half, _, hH1', hH_clean, hH_out, _, hDG⟩ :=
    exists_smooth_approx_mo_rel F (isClosed_Icc.prod isClosed_univ)
      (isCompact_Icc.prod (isCompact_closedBall 0 R)) hZ_sub hU_clean hK_clean hKU D_clean
  refine ⟨G, fun t x ht => ?_, fun t x ht => ?_, fun t x hx => ?_, hDG⟩
  · rw [← hH1', hH_clean 1 (t, x) (Or.inl ht)]
    change H (τ t, x) = _; rw [hτ_zero t (by linarith), hH0]
  · rw [← hH1', hH_clean 1 (t, x) (Or.inr ht)]
    change H (τ t, x) = _; rw [hτ_one t (by linarith), hH1]
  · have hxK : (t, x) ∉ K_supp := fun hk => by
      have hm : H (τ t, x) ∈ openDiskMO k N (1 / 2) := hK_half hk
      rw [hHR (τ t) x hx] at hm
      exact moBase_notMem_openDiskMO (by norm_num) hm
    rw [← hH1', hH_out 1 (t, x) hxK]; exact hHR (τ t) x hx

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
