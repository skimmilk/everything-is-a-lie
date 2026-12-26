/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismDoubleSlabCharts

/-!
# Smooth Manifold Structure and Boundary of `DoubleSpace`

Assembles the smooth manifold-with-boundary atlas on `DoubleSpace c₁ c₂ h₁ h₂`, proves
`IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (DoubleSpace c₁ c₂ h₁ h₂)` and `DoubleSpace.contMDiff_val`,
and characterizes `((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux
namespace DoubleSpace

variable {d : ℕ} {N M : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N]
  [TopologicalSpace M] [T2Space M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
  {c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M}
  {h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}
  {h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}

private def openMid : Opens (M × ℝ) := ⟨univ ×ˢ Ioo (-doubleL / 2) (doubleL / 2), isOpen_univ.prod isOpen_Ioo⟩
omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma openMid_sub : (openMid (M := M)).carrier ⊆ doubleSet c₁ c₂ := fun ⟨p, u⟩ ⟨_, hu1, hu2⟩ ↦
  ⟨⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩,
    by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith)), zero_add]; exact collarDecay_le_one c₁ p,
    by rw [smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith)), zero_add]; exact collarDecay_le_one c₂ p⟩

private def openInt (c₁ c₂ : BoundaryCollar (𝓡 d) ∞ N M) : Opens (M × ℝ) :=
  ⟨{z | z.2 ∈ Ioo (-doubleL) doubleL ∧ smoothRise (z.2 / doubleL) + collarDecay c₁ z.1 < 1 ∧ smoothRise (-z.2 / doubleL) + collarDecay c₂ z.1 < 1},
    (isOpen_Ioo.preimage continuous_snd).inter <|
      (isOpen_lt ((contDiff_smoothRise.continuous.comp (continuous_snd.div_const _)).add ((contMDiff_collarDecay c₁).continuous.comp continuous_fst)) continuous_const).inter
      (isOpen_lt ((contDiff_smoothRise.continuous.comp (continuous_snd.neg.div_const _)).add ((contMDiff_collarDecay c₂).continuous.comp continuous_fst)) continuous_const)⟩

private lemma openInt_sub : (openInt c₁ c₂).carrier ⊆ doubleSet c₁ c₂ := fun _ hz ↦ ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩

private def doubleAtlas : Set (OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d)) :=
  {φ | ∃ w₀ e, e ∈ atlas _ M ∧ ((∃ U hU, φ = chartOfOpen w₀ e U hU) ∨ ∃ S, φ = chartSideFlat w₀ S e)} ∪
  {φ | ∃ w₀ S C eN, eN ∈ atlas _ N ∧ φ = chartSideCollar w₀ S C eN}

omit [T2Space M] in
private lemma pos_snd_of_not_bdy {p : M} (hp : p ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary M) : 0 < (chartAt (ModelM d) p p).2.1 0 := by
  have hne := mt (isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ p) (mem_chart_source _ p)).mpr hp
  exact lt_of_le_of_ne (chartAt (ModelM d) p p).2.2 fun h0 ↦ hne (by ext i; rw [Subsingleton.elim i 0]; exact h0.symm)

private def doubleChartSide (S : SideSpec c₁ c₂) (w : DoubleSpace c₁ c₂ h₁ h₂) :
    OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d) :=
  if hp : w.val.1 ∈ S.c.target then
    if (S.c.symmVal ⟨w.val.1, hp⟩).2.1 0 < 1 / 2 then chartSideCollar w S cornerChartA (chartAt _ (S.c.symmVal ⟨w.val.1, hp⟩).1)
    else if doubleL / 2 < S.σ * w.val.2 then chartSideCollar w S cornerChartB (chartAt _ (S.c.symmVal ⟨w.val.1, hp⟩).1)
    else chartOfOpen w (chartAt _ w.val.1) (openInt c₁ c₂) openInt_sub
  else if doubleL / 2 < S.σ * w.val.2 then chartSideFlat w S (chartAt _ w.val.1)
  else chartOfOpen w (chartAt _ w.val.1) (openInt c₁ c₂) openInt_sub

private def doubleChartAt (w : DoubleSpace c₁ c₂ h₁ h₂) : OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d) :=
  if w.val.2 ∈ Ioo (-doubleL / 2) (doubleL / 2) then chartOfOpen w (chartAt _ w.val.1) openMid openMid_sub
  else if 0 < w.val.2 then doubleChartSide SideSpec.top w else doubleChartSide SideSpec.bot w

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] in
private lemma not_bdy_of_far_or_ge (S : SideSpec c₁ c₂)
    (h₁ : Set.range c₁.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
    (h₂ : Set.range c₂.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) {p : M}
    (hcase : p ∉ S.c.target ∨ ∃ hp : p ∈ S.c.target, 1 / 2 ≤ (S.c.symmVal ⟨p, hp⟩).2.1 0) :
    p ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary M := fun hb ↦ by
  rw [← S.bdy_eq h₁ h₂] at hb; obtain ⟨x, hx⟩ := hb
  rcases hcase with hnt | ⟨hp, hge⟩
  · exact hnt (hx ▸ S.c.bdy_mem_target x)
  · have hsym : S.c.symmVal ⟨p, hp⟩ = (x, 0) := by convert S.c.symmVal_bdy x using 2; exact Subtype.ext hx.symm
    rw [hsym] at hge; norm_num at hge

private lemma mem_doubleChartSide_source (S : SideSpec c₁ c₂) (w : DoubleSpace c₁ c₂ h₁ h₂)
    (hge : doubleL / 2 ≤ S.σ * w.val.2) : w ∈ (doubleChartSide S w).source := by
  unfold doubleChartSide; have hpos : 0 < S.σ * w.val.2 := by linarith [doubleL_pos]
  have hint : w.val.1 ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary M → ¬ doubleL / 2 < S.σ * w.val.2 → w.val ∈ openInt c₁ c₂ := fun hnb hnu ↦ by
    have hu : w.val.2 = S.σ * (doubleL / 2) := by rw [← le_antisymm (not_lt.mp hnu) hge, ← mul_assoc, S.sq, one_mul]
    have hc1 : collarDecay c₁ w.val.1 < 1 := lt_of_le_of_ne (collarDecay_le_one c₁ _) fun h1' ↦ hnb (h₁ ▸ (collarDecay_eq_one_iff c₁ _).mp h1')
    have hc2 : collarDecay c₂ w.val.1 < 1 := lt_of_le_of_ne (collarDecay_le_one c₂ _) fun h1' ↦ hnb (h₂ ▸ (collarDecay_eq_one_iff c₂ _).mp h1')
    rcases S with ⟨_, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp only [one_mul, neg_mul] at hu
    · exact ⟨⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩,
        by rw [hu, show doubleL / 2 / doubleL = 1 / 2 by field_simp [doubleL_pos.ne'], smoothRise_eq_zero_of_le le_rfl, zero_add]; exact hc1,
        by rw [hu, show -(doubleL / 2) / doubleL = -1 / 2 by field_simp [doubleL_pos.ne'], smoothRise_eq_zero_of_le (by norm_num), zero_add]; exact hc2⟩
    · exact ⟨⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩,
        by rw [hu, show -(doubleL / 2) / doubleL = -1 / 2 by field_simp [doubleL_pos.ne'], smoothRise_eq_zero_of_le (by norm_num), zero_add]; exact hc1,
        by rw [hu, show -(-(doubleL / 2)) / doubleL = 1 / 2 by field_simp [doubleL_pos.ne'], smoothRise_eq_zero_of_le le_rfl, zero_add]; exact hc2⟩
  by_cases hp : w.val.1 ∈ S.c.target
  · rw [dif_pos hp]; by_cases hs : (S.c.symmVal ⟨w.val.1, hp⟩).2.1 0 < 1 / 2
    · rw [if_pos hs]; have huL : S.σ * w.val.2 < doubleL := by
        by_contra hgeL; push Not at hgeL; have hi := S.prop_ineq w; unfold collarDecay at hi; rw [dif_pos hp] at hi
        rw [show S.σ * w.val.2 = doubleL by linarith [S.prop_le w], div_self doubleL_pos.ne', smoothRise_one] at hi; linarith [smoothDecay_pos_of_lt hs]
      exact ⟨hp, mem_chart_source _ _, hpos, hs, hpos, huL⟩
    · rw [if_neg hs]; by_cases hu : doubleL / 2 < S.σ * w.val.2
      · rw [if_pos hu]; exact ⟨hp, mem_chart_source _ _, hpos, by linarith, hu⟩
      · rw [if_neg hu]; exact ⟨mem_chart_source _ _, hint (not_bdy_of_far_or_ge S h₁ h₂ (Or.inr ⟨hp, not_lt.mp hs⟩)) hu⟩
  · rw [dif_neg hp]; by_cases hu : doubleL / 2 < S.σ * w.val.2
    · rw [if_pos hu]; exact ⟨mem_chart_source _ _, pos_snd_of_not_bdy (not_bdy_of_far_or_ge S h₁ h₂ (Or.inl hp)), fun ⟨q, _, hq⟩ ↦ hp (hq ▸ S.c.val_mem_target q), hu⟩
    · rw [if_neg hu]; exact ⟨mem_chart_source _ _, hint (not_bdy_of_far_or_ge S h₁ h₂ (Or.inl hp)) hu⟩

instance instChartedSpace : ChartedSpace (ModelH d) (DoubleSpace c₁ c₂ h₁ h₂) where
  atlas := doubleAtlas; chartAt := doubleChartAt
  chart_mem_atlas w := by
    unfold doubleChartAt doubleChartSide
    repeat (split_ifs; all_goals first | exact Or.inl ⟨w, _, chart_mem_atlas _ _, Or.inl ⟨_, _, rfl⟩⟩ | exact Or.inl ⟨w, _, chart_mem_atlas _ _, Or.inr ⟨_, rfl⟩⟩ | exact Or.inr ⟨w, _, _, _, chart_mem_atlas _ _, rfl⟩)
  mem_chart_source w := by
    unfold doubleChartAt; by_cases hm : w.val.2 ∈ Ioo (-doubleL / 2) (doubleL / 2)
    · rw [if_pos hm]; exact ⟨mem_chart_source _ _, trivial, hm⟩
    · rw [if_neg hm]; by_cases hpos : 0 < w.val.2
      · rw [if_pos hpos]; exact mem_doubleChartSide_source SideSpec.top w (by by_contra h; push Not at h; exact hm ⟨by linarith [doubleL_pos], by simpa [SideSpec.top] using h⟩)
      · rw [if_neg hpos]; exact mem_doubleChartSide_source SideSpec.bot w (by by_contra h; push Not at h; exact hm ⟨by simp [SideSpec.bot] at h; linarith, by linarith [doubleL_pos]⟩)

private lemma contMDiffOn_atlas_symm_val {φ : OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d)} (hφ : φ ∈ doubleAtlas) :
    ContMDiffOn ((𝓡 (d + 1)).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun q ↦ (φ.symm q).val) φ.target := by
  let I := (𝓡 (d + 1)).prod (𝓡∂ 1)
  have hFst : ContMDiff I (𝓡 (d + 1)) ∞ (fun q : ModelH d ↦ q.1) := contMDiff_modelProd_fst (𝓡 (d + 1)) (𝓡∂ 1)
  have hSnd : ContMDiff I (𝓡∂ 1) ∞ (fun q : ModelH d ↦ q.2) := contMDiff_modelProd_snd (𝓡 (d + 1)) (𝓡∂ 1)
  rcases hφ with ⟨w₀, e, he, ⟨U, hU, rfl⟩ | ⟨S, rfl⟩⟩ | ⟨w₀, S, C, eN, heN, rfl⟩
  · have he' : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    exact ((he'.comp (contMDiffOn_toModelProd (contDiff_initE.contMDiff.comp hFst).contMDiffOn hSnd.contMDiffOn) fun _ h ↦ h.1).prodMk
      ((contDiff_lastE (d := d)).contMDiff.comp hFst).contMDiffOn).congr fun _ hq ↦ chartOfOpen_symm_val hq
  · have he' : ContMDiffOn ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)
    have harg := contMDiffOn_toModelProd (contDiff_initE.contMDiff.comp hFst).contMDiffOn
      (contMDiffOn_mkHalfClamped (s := (chartSideFlat w₀ S e).target) ((contDiff_lastE (d := d)).contMDiff.comp hFst).contMDiffOn fun q hq ↦ hq.1.le)
    exact ((he'.comp harg fun _ h ↦ h.2.1).prodMk (contMDiff_const.mul (contMDiff_const.sub (contMDiff_halfCoord.comp hSnd))).contMDiffOn).congr fun _ hq ↦ chartSideFlat_symm_val hq
  · intro q₀ hq₀; have heN' : ContMDiffOn (𝓡 d) (𝓡 d) ∞ eN.symm eN.target := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas heN)
    let T := (chartSideCollar w₀ S C eN).target; have hT : IsOpen T := (chartSideCollar w₀ S C eN).open_target
    let p2 : ModelH d → ℝ × ℝ := fun q ↦ (q.1 (Fin.last d), q.2.1 0)
    have hp2 : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ p2 := ((contDiff_lastE (d := d)).contMDiff.comp hFst).prodMk_space (contMDiff_halfCoord.comp hSnd)
    have hS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q ↦ C.invS (p2 q).1 (p2 q).2) T := C.hinvS_cd.contMDiffOn.comp hp2.contMDiffOn fun _ h ↦ h.2
    have hU : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun q ↦ C.invU (p2 q).1 (p2 q).2) T := C.hinvU_cd.contMDiffOn.comp hp2.contMDiffOn fun _ h ↦ h.2
    have hcol : ContMDiffOn I ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q ↦ (eN.symm (initE q.1), mkHalfClamped (C.invS (p2 q).1 (p2 q).2))) T :=
      (heN'.comp (contDiff_initE.contMDiff.comp hFst).contMDiffOn fun _ h ↦ h.1).prodMk (contMDiffOn_mkHalfClamped hS fun q hq ↦ (C.hmap_tgt q.2.2 hq.2).1)
    let gCol : (⟨T, hT⟩ : Opens (ModelH d)) → collarOpen N := fun q ↦
      ⟨(eN.symm (initE q.1.1), mkHalfClamped (C.invS (p2 q.1).1 (p2 q.1).2)), by
        have hm := C.hmap_tgt q.1.2.2 q.2.2; change max (C.invS _ _) 0 < 1; rw [max_eq_left hm.1]; exact hm.2.1⟩
    have hgCol : ContMDiff I ((𝓡 d).prod (𝓡∂ 1)) ∞ gCol :=
      (BoundaryCollar.contMDiff_opens_iff).mpr fun q ↦ (hcol q.1 q.2).contMDiffAt (hT.mem_nhds q.2) |>.comp q contMDiff_subtype_val.contMDiffAt
    have hfst : ContMDiffAt I ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun q ↦ ((chartSideCollar w₀ S C eN).symm q).val.1) q₀ :=
      (contMDiffAt_subtype_iff (U := ⟨T, hT⟩) (x := ⟨q₀, hq₀⟩)).mp ((contMDiff_subtype_val.comp (S.c.toDiffeomorph.contMDiff.comp hgCol)).contMDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ⟨q, hq⟩ ↦ by
          dsimp only [Function.comp_apply]; rw [chartSideCollar_symm_val hq]; exact congrArg S.c.val (Subtype.ext (Prod.ext rfl (mkHalfClamped_eq_mkHalf _).symm))))
    have hsnd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q ↦ ((chartSideCollar w₀ S C eN).symm q).val.2) q₀ :=
      ((contMDiffAt_const (c := S.σ)).mul ((hU q₀ hq₀).contMDiffAt (hT.mem_nhds hq₀))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hT.mem_nhds hq₀) fun q hq ↦ by dsimp only [Pi.mul_apply]; rw [chartSideCollar_symm_val hq])
    exact (hfst.prodMk hsnd).contMDiffWithinAt

private lemma exists_ambient_ext_atlas {φ : OpenPartialHomeomorph (DoubleSpace c₁ c₂ h₁ h₂) (ModelH d)} (hφ : φ ∈ doubleAtlas) :
    ∃ (U : Set (M × ℝ)) (F : M × ℝ → EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1)),
      IsOpen U ∧ DoubleSpace.val '' φ.source ⊆ U ∧
      ContMDiffOn (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1)) ∞ F U ∧
      ∀ w ∈ φ.source, ((𝓡 (d + 1)).prod (𝓡∂ 1)) (φ w) = F w.val := by
  let IY := ((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ); let E0 := EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin 1)
  have hMFst : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 d) ∞ (fun p : ModelM d ↦ p.1) := contMDiff_modelProd_fst (𝓡 d) (𝓡∂ 1)
  have hMSnd : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡∂ 1) ∞ (fun p : ModelM d ↦ p.2) := contMDiff_modelProd_snd (𝓡 d) (𝓡∂ 1)
  have htoLp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) :=
    (PiLp.contDiff_toLp.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).contMDiff
  rcases hφ with ⟨w₀, e, he, ⟨V, hV, rfl⟩ | ⟨S, rfl⟩⟩ | ⟨w₀, S, C, eN, heN, rfl⟩
  · have hcomp : ContMDiffOn IY ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun z : M × ℝ ↦ e z.1) (e.source ×ˢ univ) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp contMDiff_fst.contMDiffOn fun _ h ↦ h.1
    exact ⟨e.source ×ˢ univ, fun z ↦ (snocE (e z.1).1 z.2, WithLp.toLp 2 (fun _ : Fin 1 ↦ (e z.1).2.1 0)), e.open_source.prod isOpen_univ,
      by rintro _ ⟨w, hw, rfl⟩; exact ⟨hw.1, trivial⟩,
      (contDiff_snocE.contMDiff.comp_contMDiffOn ((hMFst.comp_contMDiffOn hcomp).prodMk_space contMDiff_snd.contMDiffOn)).prodMk_space
        (htoLp.comp_contMDiffOn (contMDiff_halfCoord.comp_contMDiffOn (hMSnd.comp_contMDiffOn hcomp))),
      fun _ _ ↦ Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; rfl)⟩
  · have hcomp : ContMDiffOn IY ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun z : M × ℝ ↦ e z.1) (e.source ×ˢ univ) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp contMDiff_fst.contMDiffOn fun _ h ↦ h.1
    refine ⟨e.source ×ˢ univ, fun z ↦ (snocE (e z.1).1 ((e z.1).2.1 0), WithLp.toLp 2 (fun _ : Fin 1 ↦ doubleL - S.σ * z.2)),
      e.open_source.prod isOpen_univ, by rintro _ ⟨w, hw, rfl⟩; exact ⟨hw.1, trivial⟩,
      (contDiff_snocE.contMDiff.comp_contMDiffOn ((hMFst.comp_contMDiffOn hcomp).prodMk_space (contMDiff_halfCoord.comp_contMDiffOn (hMSnd.comp_contMDiffOn hcomp)))).prodMk_space
        (htoLp.comp (contMDiff_const.sub (contMDiff_const.mul contMDiff_snd))).contMDiffOn, fun w _ ↦ ?_⟩
    refine Prod.ext rfl (by ext i; rw [Subsingleton.elim i 0]; change max (doubleL - S.σ * w.val.2) 0 = _; exact max_eq_left (sub_nonneg.mpr (S.prop_le w)))
  · have heN' : ContMDiffOn (𝓡 d) (𝓡 d) ∞ eN eN.source := contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas heN)
    let U : Set (M × ℝ) := {z | ∃ hp : z.1 ∈ S.c.target, (S.c.symmVal ⟨z.1, hp⟩).1 ∈ eN.source ∧ ((S.c.symmVal ⟨z.1, hp⟩).2.1 0, S.σ * z.2) ∈ C.src}
    have hU : IsOpen U := isOpen_collarPreimage S C eN
    let F : M × ℝ → E0 := fun z ↦ if hp : z.1 ∈ S.c.target then
      (snocE (eN (S.c.symmVal ⟨z.1, hp⟩).1) (C.toA ((S.c.symmVal ⟨z.1, hp⟩).2.1 0) (S.σ * z.2)),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 - smoothRise (S.σ * z.2 / doubleL) - collarDecay S.c z.1)) else (0, 0)
    refine ⟨U, F, hU, by rintro _ ⟨w, ⟨hp, hN, _, hsrc⟩, rfl⟩; exact ⟨hp, hN, hsrc⟩, fun z₀ hz₀ ↦ ?_, fun w ⟨hp, _, _, _⟩ ↦ ?_⟩
    · let V : Opens (M × ℝ) := ⟨U, hU⟩; let fN : V → N × EuclideanHalfSpace 1 := fun z ↦ S.c.symmVal ⟨z.1.1, z.2.1⟩
      have hfN : ContMDiff IY ((𝓡 d).prod (𝓡∂ 1)) ∞ fN :=
        contMDiff_subtype_val.comp (S.c.toDiffeomorph.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr (contMDiff_fst.comp contMDiff_subtype_val)))
      have h1 : ContMDiff IY (𝓡 d) ∞ (fun z : V ↦ eN (fN z).1) := fun z ↦ (heN' _ z.2.2.1).contMDiffAt (eN.open_source.mem_nhds z.2.2.1) |>.comp z (contMDiff_fst.comp hfN).contMDiffAt
      have h2 : ContMDiff IY 𝓘(ℝ, ℝ) ∞ (fun z : V ↦ C.toA ((fN z).2.1 0) (S.σ * z.1.2)) := fun z ↦
        (C.htoA_cd.contMDiffOn _ z.2.2.2).contMDiffAt (C.hsrc_open.mem_nhds z.2.2.2) |>.comp z
          ((contMDiff_halfCoord.comp (contMDiff_snd.comp hfN)).prodMk_space (contMDiff_const.mul (contMDiff_snd.comp contMDiff_subtype_val))).contMDiffAt
      have h3 : ContMDiff IY 𝓘(ℝ, ℝ) ∞ (fun z : V ↦ 1 - smoothRise (S.σ * z.1.2 / doubleL) - collarDecay S.c z.1.1) :=
        ((contMDiff_const (c := (1 : ℝ))).sub (contDiff_smoothRise.contMDiff.comp (((contMDiff_const (c := S.σ)).mul (contMDiff_snd.comp contMDiff_subtype_val)).div_const doubleL))).sub
          ((contMDiff_collarDecay S.c).comp (contMDiff_fst.comp contMDiff_subtype_val))
      have hF : ContMDiff IY 𝓘(ℝ, E0) ∞ (fun z : V ↦ F z.1) :=
        ((contDiff_snocE.contMDiff.comp (h1.prodMk_space h2)).prodMk_space (htoLp.comp h3)).congr fun ⟨z, hz⟩ ↦ by dsimp only [Function.comp_apply, F, fN]; rw [dif_pos hz.1]
      exact ((contMDiffAt_subtype_iff (U := V) (x := ⟨z₀, hz₀⟩)).mp hF.contMDiffAt).contMDiffWithinAt
    · rw [chartSideCollar_apply hp]; dsimp only [F]; rw [dif_pos hp]; refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]
      have hi := S.prop_ineq w; unfold collarDecay at hi ⊢; rw [dif_pos hp] at hi ⊢
      change max (1 - smoothRise (S.σ * w.val.2 / doubleL) - smoothDecay ((S.c.symmVal ⟨w.val.1, hp⟩).2.1 0)) 0 = _; exact max_eq_left (by linarith)

/-- `DoubleSpace c₁ c₂ h₁ h₂` is a `C^∞` manifold with boundary modelled on `(𝓡 (d + 1)).prod (𝓡∂ 1)`. -/
instance instIsManifold : IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (DoubleSpace c₁ c₂ h₁ h₂) := by
  let I := (𝓡 (d + 1)).prod (𝓡∂ 1)
  apply isManifold_of_contDiffOn; intro e₁ e₂ he₁ he₂
  obtain ⟨U₂, F₂, _, hsub₂, hF₂, hEq₂⟩ := exists_ambient_ext_atlas he₂
  have hcomp : ContMDiffOn I 𝓘(ℝ, _) ∞ (fun x : ModelH d ↦ F₂ (e₁.symm x).val) (e₁.symm.trans e₂).source :=
    hF₂.comp ((contMDiffOn_atlas_symm_val he₁).mono fun _ hx ↦ hx.1) fun x hx ↦ hsub₂ ⟨e₁.symm x, hx.2, rfl⟩
  have hcd := (contMDiffOn_iff_of_mem_maximalAtlas' (f := fun x : ModelH d ↦ F₂ (e₁.symm x).val)
    (e := OpenPartialHomeomorph.refl _) (e' := OpenPartialHomeomorph.refl _)
    (IsManifold.subset_maximalAtlas (mem_singleton _)) (IsManifold.subset_maximalAtlas (mem_singleton _))
    (subset_univ _) (fun _ _ ↦ mem_univ _)).mp hcomp
  refine (hcd.mono ?_).congr fun v ⟨hv₁, _⟩ ↦ hEq₂ (e₁.symm (I.symm v)) hv₁.2
  rintro v ⟨hv₁, hv₂⟩; exact ⟨I.symm v, hv₁, I.right_inv hv₂⟩

/-- The underlying inclusion `DoubleSpace.val : DoubleSpace → M × ℝ` is `C^∞`. -/
lemma contMDiff_val :
    ContMDiff ((𝓡 (d + 1)).prod (𝓡∂ 1)) (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞
      (DoubleSpace.val (c₁ := c₁) (c₂ := c₂) (h₁ := h₁) (h₂ := h₂)) := fun w ↦ by
  let φ := chartAt (ModelH d) w
  have h1 := (contMDiffOn_atlas_symm_val (chart_mem_atlas _ w) (φ w) (φ.map_source (mem_chart_source _ w))).contMDiffAt (φ.open_target.mem_nhds (φ.map_source (mem_chart_source _ w)))
  have h2 := (contMDiffOn_of_mem_maximalAtlas (I := (𝓡 (d + 1)).prod (𝓡∂ 1)) (n := ∞) (IsManifold.subset_maximalAtlas (chart_mem_atlas _ w))
    w (mem_chart_source _ w)).contMDiffAt (φ.open_source.mem_nhds (mem_chart_source _ w))
  exact (h1.comp w h2).congr_of_eventuallyEq (Filter.eventually_of_mem (φ.open_source.mem_nhds (mem_chart_source _ w)) fun w' hw' ↦ by
    change DoubleSpace.val w' = (φ.symm (φ w')).val; rw [φ.left_inv hw'])

/-- A map into `DoubleSpace` is `C^∞` at `x` iff its composition with `DoubleSpace.val` is `C^∞` at `x`. -/
lemma contMDiffAt_iff_val {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    {g : X → DoubleSpace c₁ c₂ h₁ h₂} {x : X} :
    ContMDiffAt I' ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ g x ↔
      ContMDiffAt I' (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) ∞ (fun y ↦ (g y).val) x := by
  refine ⟨fun hg ↦ (contMDiff_val (g x)).comp x hg, fun hgv ↦ ?_⟩
  have hcont : ContinuousAt g x := (Topology.IsInducing.mk (f := DoubleSpace.val) rfl).continuousAt_iff.mpr hgv.continuousAt
  obtain ⟨U, F, hU, hsub, hF, hEq⟩ := exists_ambient_ext_atlas (chart_mem_atlas (ModelH d) (g x))
  have hF_at : ContMDiffAt (((𝓡 d).prod (𝓡∂ 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, _) ∞ F (g x).val :=
    (hF (g x).val (hsub ⟨g x, mem_chart_source _ (g x), rfl⟩)).contMDiffAt
      (hU.mem_nhds (hsub ⟨g x, mem_chart_source _ (g x), rfl⟩))
  have hcomp := (contMDiffAt_iff.mp (hF_at.comp x hgv)).2
  rw [contMDiffAt_iff]; refine ⟨hcont, hcomp.congr_of_eventuallyEq ?_ (by
    change ((𝓡 (d + 1)).prod (𝓡∂ 1)) (chartAt (ModelH d) (g x) (g ((extChartAt I' x).symm (extChartAt I' x x)))) =
      F (g ((extChartAt I' x).symm (extChartAt I' x x))).val
    rw [(extChartAt I' x).left_inv (mem_extChartAt_source x)]
    exact hEq (g x) (mem_chart_source _ (g x)))⟩
  have hmem : ∀ᶠ y in 𝓝 x, g y ∈ (chartAt (ModelH d) (g x)).source :=
    hcont.eventually ((chartAt (ModelH d) (g x)).open_source.mem_nhds (mem_chart_source _ (g x)))
  have hsym : ContinuousWithinAt (extChartAt I' x).symm (range I') (extChartAt I' x x) :=
    (continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x)
  have hev := hsym.eventually (by rwa [(extChartAt I' x).left_inv (mem_extChartAt_source x)])
  filter_upwards [hev] with v hv
  exact hEq (g ((extChartAt I' x).symm v)) hv

private lemma mem_boundary_side (S : SideSpec c₁ c₂) (w : DoubleSpace c₁ c₂ h₁ h₂) (hge : doubleL / 2 ≤ S.σ * w.val.2) :
    (doubleChartSide S w w).2 = 0 ↔ smoothRise (S.σ * w.val.2 / doubleL) + collarDecay S.c w.val.1 = 1 := by
  have hzero : ∀ t : EuclideanHalfSpace 1, t = 0 ↔ t.1 0 = 0 := fun t ↦ ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext i; rw [Subsingleton.elim i 0]; exact h⟩
  have hopen : ∀ (hnb : w.val.1 ∉ ((𝓡 d).prod (𝓡∂ 1)).boundary M) (hcd0 : collarDecay S.c w.val.1 = 0) (hu : ¬ doubleL / 2 < S.σ * w.val.2),
      (chartAt (ModelM d) w.val.1 w.val.1).2 = 0 ↔ smoothRise (S.σ * w.val.2 / doubleL) + collarDecay S.c w.val.1 = 1 := fun hnb hcd0 hu ↦ by
    rw [← isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ w.val.1) (mem_chart_source _ w.val.1)]
    refine ⟨fun hb ↦ (hnb hb).elim, fun h1 ↦ ?_⟩
    rw [le_antisymm (not_lt.mp hu) hge, show doubleL / 2 / doubleL = 1 / 2 by field_simp [doubleL_pos.ne'], smoothRise_eq_zero_of_le le_rfl, hcd0] at h1; norm_num at h1
  unfold doubleChartSide; by_cases hp : w.val.1 ∈ S.c.target
  · rw [dif_pos hp]; by_cases hs : (S.c.symmVal ⟨w.val.1, hp⟩).2.1 0 < 1 / 2
    · rw [if_pos hs, hzero]; have hi := S.prop_ineq w; unfold collarDecay at hi ⊢; rw [dif_pos hp] at hi ⊢
      rw [chartSideCollar_apply hp, mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
    · rw [if_neg hs]; by_cases hu : doubleL / 2 < S.σ * w.val.2
      · rw [if_pos hu, hzero]; have hi := S.prop_ineq w; unfold collarDecay at hi ⊢; rw [dif_pos hp] at hi ⊢
        rw [chartSideCollar_apply hp, mkHalfClamped_val_zero, max_eq_left (by linarith)]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · rw [if_neg hu]; exact hopen (not_bdy_of_far_or_ge S h₁ h₂ (Or.inr ⟨hp, not_lt.mp hs⟩)) (by unfold collarDecay; rw [dif_pos hp]; exact smoothDecay_eq_zero_of_ge (not_lt.mp hs)) hu
  · rw [dif_neg hp]; by_cases hu : doubleL / 2 < S.σ * w.val.2
    · rw [if_pos hu, hzero]; unfold collarDecay; rw [dif_neg hp, add_zero]
      rw [chartSideFlat_apply, mkHalfClamped_val_zero, max_eq_left (sub_nonneg.mpr (S.prop_le w))]
      refine ⟨fun h0 ↦ by rw [show S.σ * w.val.2 = doubleL by linarith, div_self doubleL_pos.ne', smoothRise_one], fun h1 ↦ ?_⟩
      by_contra hne; linarith [smoothRise_lt_one_of_lt ((div_lt_one doubleL_pos).mpr (lt_of_le_of_ne (S.prop_le w) fun h ↦ hne (by linarith)))]
    · rw [if_neg hu]; exact hopen (not_bdy_of_far_or_ge S h₁ h₂ (Or.inl hp)) (by unfold collarDecay; rw [dif_neg hp]) hu

/-- Exact characterization of the smooth boundary `∂(DoubleSpace c₁ c₂ h₁ h₂)`. -/
theorem mem_boundary_iff (w : DoubleSpace c₁ c₂ h₁ h₂) :
    w ∈ ((𝓡 (d + 1)).prod (𝓡∂ 1)).boundary (DoubleSpace c₁ c₂ h₁ h₂) ↔
      (0 ≤ w.val.2 ∧ smoothRise (w.val.2 / doubleL) + collarDecay c₁ w.val.1 = 1) ∨
      (w.val.2 ≤ 0 ∧ smoothRise (-w.val.2 / doubleL) + collarDecay c₂ w.val.1 = 1) := by
  change ((𝓡 (d + 1)).prod (𝓡∂ 1)).IsBoundaryPoint w ↔ _
  rw [isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ w) (mem_chart_source _ w)]
  change (doubleChartAt w w).2 = 0 ↔ _; unfold doubleChartAt
  by_cases hm : w.val.2 ∈ Ioo (-doubleL / 2) (doubleL / 2)
  · rw [if_pos hm, smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hm.2])),
      smoothRise_eq_zero_of_le ((div_le_iff₀ doubleL_pos).mpr (by linarith [hm.1])),
      zero_add, zero_add, collarDecay_eq_one_iff, collarDecay_eq_one_iff, h₁, h₂]
    change (chartAt (ModelM d) w.val.1 w.val.1).2 = 0 ↔ _
    rw [← isBoundaryPoint_iff_chart_snd_eq_zero (chart_mem_atlas _ w.val.1) (mem_chart_source _ w.val.1)]
    exact ⟨fun hb ↦ (le_total 0 w.val.2).elim (fun h ↦ Or.inl ⟨h, hb⟩) (fun h ↦ Or.inr ⟨h, hb⟩), fun | Or.inl ⟨_, hb⟩ | Or.inr ⟨_, hb⟩ => hb⟩
  · rw [if_neg hm]; by_cases hpos : 0 < w.val.2
    · rw [if_pos hpos, mem_boundary_side SideSpec.top w (by by_contra h; push Not at h; exact hm ⟨by linarith [doubleL_pos], by simpa [SideSpec.top] using h⟩)]
      simp only [SideSpec.top, one_mul]; exact ⟨fun h1 ↦ Or.inl ⟨hpos.le, h1⟩, fun | Or.inl ⟨_, h1⟩ => h1 | Or.inr ⟨hle, _⟩ => by linarith⟩
    · rw [if_neg hpos, mem_boundary_side SideSpec.bot w (by by_contra h; push Not at h; exact hm ⟨by simp [SideSpec.bot] at h; linarith, by linarith [doubleL_pos]⟩)]
      have hneg : w.val.2 < 0 := by by_contra h; push Not at h; exact hm ⟨by linarith [doubleL_pos], by linarith [doubleL_pos]⟩
      simp only [SideSpec.bot, neg_mul, one_mul]; exact ⟨fun h1 ↦ Or.inr ⟨hneg.le, h1⟩, fun | Or.inl ⟨hge, _⟩ => by linarith | Or.inr ⟨_, h1⟩ => h1⟩

end DoubleSpace
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
