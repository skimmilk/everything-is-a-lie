/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlabBase

/-!
# Rescaled Boundary Collars and `ThetaBordism.toSmoothBordism`

On the smooth manifold-with-boundary slab `ThetaBordism.Slab B` constructed in
`ThetaBordismSlabBase.lean`, this file builds the rescaled smooth boundary collars along `s.M` and
`t.M`, proves `∂(Slab B) = range leftCollar.bdy ∪ range rightCollar.bdy`, and defines the forgetful
map `ThetaBordism.toSmoothBordism : SmoothBordism s.toHausdorff t.toHausdorff`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix Manifold
open scoped ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section SlabCollars

variable {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
  {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
  {s t : ThetaSingularManifold n k N hN θ X}

namespace ThetaBordism.Slab

variable (B : ThetaBordism hN1 s t)

private lemma CollarSide.int_trans (S : CollarSide B) {z₁ z₂ : B.Slab}
    {c₁ : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))}
    {c₂ : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin n))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) B.U) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M) :
    ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘ ((intChart B z₁ c₁).symm.trans (S.chart B z₂ c₂)) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
      (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' ((intChart B z₁ c₁).symm.trans (S.chart B z₂ c₂)).source ∩ Set.range ((𝓡 n).prod (𝓡∂ 1))) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  intro p hp
  obtain ⟨hw0, hq₀_t, hu₀_0, hu₀_L⟩ := intChart_target_props B hp.2 hp.1.1
  let q₀ := snocVec n (p.1, Real.log (p.2 0))
  let u₀ := c₁.symm q₀
  have hu₀_int : 0 < B.E u₀ (Fin.last (n + k)) ∧ B.E u₀ (Fin.last (n + k)) < B.L := ⟨hu₀_0, hu₀_L⟩
  have hinv_u : ((intChart B z₁ c₁).symm (J.symm p)).1 = u₀ :=
    intChart_symm_val B hp.2 hu₀_0.le hu₀_L.le
  have h2 := hp.1.2
  simp only [OpenPartialHomeomorph.symm_symm] at h2
  have hu₀_O : u₀ ∈ S.O := by rcases h2 with ⟨hu, _⟩; rwa [hinv_u] at hu
  have hx₀_src : (S.col.symm ⟨u₀, hu₀_O⟩).1 ∈ c₂.source := by
    rcases h2 with ⟨hu, hsrc⟩; rwa [show (⟨_, hu⟩ : S.O) = ⟨u₀, hu₀_O⟩ from Subtype.ext hinv_u] at hsrc
  let g_u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → B.U :=
    fun q => c₁.symm (snocVec n (q.1, Real.log (q.2 0)))
  have hg_u : ContMDiffAt ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1)) ∞ g_u p :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁)).contMDiffAt
      (c₁.open_target.mem_nhds hq₀_t)).comp p (contMDiffAt_prod_of_contDiffAt (contDiffAt_fromHalf_vec hw0))
  have h_col : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞
      (fun u : B.U => if hu : u ∈ S.O then (S.col.symm ⟨u, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1) u₀ := by
    have hsub : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (fun w : S.O => (S.col.symm w).1) ⟨u₀, hu₀_O⟩ :=
      contMDiff_fst.contMDiffAt.comp _ S.col.symm.contMDiff.contMDiffAt
    exact (contMDiffAt_subtype_iff (U := S.O) (x := ⟨u₀, hu₀_O⟩)).mp
      (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        have hw : w.1 ∈ S.O := w.2; dsimp only; rw [dif_pos hw]))
  have h_fst : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      c₂ (if hu : g_u q ∈ S.O then (S.col.symm ⟨g_u q, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1)) p := by
    have h_c2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c₂ (S.col.symm ⟨u₀, hu₀_O⟩).1 :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂)).contMDiffAt (c₂.open_source.mem_nhds hx₀_src)
    have h_c2' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c₂
        (if hu : u₀ ∈ S.O then (S.col.symm ⟨u₀, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1) := by
      rw [dif_pos hu₀_O]; exact h_c2
    have h1 : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (fun u : B.U =>
        c₂ (if hu : u ∈ S.O then (S.col.symm ⟨u, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1)) u₀ :=
      h_c2'.comp u₀ h_col
    exact contDiffAt_of_contMDiffAt_prod
      (ContMDiffAt.comp (g := fun u : B.U =>
        c₂ (if hu : u ∈ S.O then (S.col.symm ⟨u, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1)) p h1 hg_u)
  have h_snd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 (fun _ : Fin 1 => S.σ (B.E (g_u q) (Fin.last (n + k)))) : EuclideanSpace ℝ (Fin 1))) p := by
    have hτ : ContDiffAt ℝ ∞ (fun q => B.E (g_u q) (Fin.last (n + k))) p :=
      contDiffAt_of_contMDiffAt_prod
        (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + k))).contDiff.contMDiff.contMDiffAt.comp _
          B.E_smooth.contMDiffAt).comp p hg_u)
    exact (contDiffAt_halfVec_of_real _).comp p (S.σ_smooth.contDiffAt.comp p hτ)
  have hopen : {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) |
      0 < q.2 0 ∧ g_u q ∈ S.O ∧ 0 < B.E (g_u q) (Fin.last (n + k)) ∧ B.E (g_u q) (Fin.last (n + k)) < B.L} ∈ 𝓝 p :=
    Filter.inter_mem
      ((isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).mem_nhds
        (x := p) hw0)
      (hg_u.continuousAt.preimage_mem_nhds ((S.O.isOpen.inter
        ((isOpen_lt continuous_const B.continuous_tau).inter (isOpen_lt B.continuous_tau continuous_const))).mem_nhds
          ⟨hu₀_O, hu₀_int⟩))
  have heval : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      0 < q.2 0 → g_u q ∈ S.O → 0 < B.E (g_u q) (Fin.last (n + k)) → B.E (g_u q) (Fin.last (n + k)) < B.L →
      (J ∘ ((intChart B z₁ c₁).symm.trans (S.chart B z₂ c₂)) ∘ J.symm) q =
        (c₂ (if hu : g_u q ∈ S.O then (S.col.symm ⟨g_u q, hu⟩).1 else (S.col.symm ⟨u₀, hu₀_O⟩).1),
         (WithLp.toLp 2 (fun _ : Fin 1 => S.σ (B.E (g_u q) (Fin.last (n + k)))) : EuclideanSpace ℝ (Fin 1))) := by
    intro q hq0 hqO hq_0 hq_L
    have hinv_q : ((intChart B z₁ c₁).symm (J.symm q)).1 = g_u q :=
      intChart_symm_val B (mem_range_prod_half_of_pos hq0) hq_0.le hq_L.le
    have hqO' : ((intChart B z₁ c₁).symm (J.symm q)).1 ∈ S.O := by rw [hinv_q]; exact hqO
    have hval : S.chart B z₂ c₂ ((intChart B z₁ c₁).symm (J.symm q)) =
        (c₂ (S.col.symm ⟨((intChart B z₁ c₁).symm (J.symm q)).1, hqO'⟩).1,
         mkHalf (S.σ (B.E ((intChart B z₁ c₁).symm (J.symm q)).1 (Fin.last (n + k))))
           (S.σ_nonneg_of_slab ((intChart B z₁ c₁).symm (J.symm q)))) := by
      change (if hz : _ ∈ S.O then _ else _) = _; exact dif_pos hqO'
    change J (S.chart B z₂ c₂ ((intChart B z₁ c₁).symm (J.symm q))) = _
    rw [hval, dif_pos hqO]
    exact Prod.ext (congrArg c₂ (congrArg (fun w : S.O => (S.col.symm w).1) (Subtype.ext hinv_q)))
      (by ext i; rw [Subsingleton.elim i 0]; change S.σ (B.E _ _) = _; rw [hinv_q])
  exact (h_fst.prodMk h_snd).contDiffWithinAt.congr_of_eventuallyEq
    (Filter.Eventually.mono (nhdsWithin_le_nhds hopen) fun q hq => heval q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2)
    (heval p hw0 hu₀_O hu₀_0 hu₀_L)

private lemma int_trans_int {z₁ z₂ : B.Slab}
    {c₁ c₂ : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) B.U) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) B.U) :
    ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘ ((intChart B z₁ c₁).symm.trans (intChart B z₂ c₂)) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
      (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' ((intChart B z₁ c₁).symm.trans (intChart B z₂ c₂)).source ∩ Set.range ((𝓡 n).prod (𝓡∂ 1))) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  intro p hp
  obtain ⟨hw0, hq₀_t, hu₀_0, hu₀_L⟩ := intChart_target_props B hp.2 hp.1.1
  let q₀ := snocVec n (p.1, Real.log (p.2 0))
  let u₀ := c₁.symm q₀
  have hu₀_int : 0 < B.E u₀ (Fin.last (n + k)) ∧ B.E u₀ (Fin.last (n + k)) < B.L := ⟨hu₀_0, hu₀_L⟩
  have hinv_u : ((intChart B z₁ c₁).symm (J.symm p)).1 = u₀ :=
    intChart_symm_val B hp.2 hu₀_0.le hu₀_L.le
  have hu₀_c2 : u₀ ∈ c₂.source := by
    have h2 := hp.1.2
    simp only [intChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_symm,
      mem_inter_iff, mem_preimage] at h2
    have h := h2.1.2; change ((intChart B z₁ c₁).symm (J.symm p)).1 ∈ c₂.source at h; rwa [hinv_u] at h
  have hcd_c : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    have hc : ContDiffOn ℝ ∞ ((𝓡 (n + 1)) ∘ (c₁.symm.trans c₂) ∘ (𝓡 (n + 1)).symm)
        ((𝓡 (n + 1)).symm ⁻¹' (c₁.symm.trans c₂).source ∩ Set.range (𝓡 (n + 1))) :=
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 (n + 1))) hc₁ hc₂).1
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hc
  have hcd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      let w := (snocVec n).symm ((c₁.symm.trans c₂) (snocVec n (q.1, Real.log (q.2 0))))
      (w.1, (WithLp.toLp 2 fun _ : Fin 1 => Real.exp w.2 : EuclideanSpace ℝ (Fin 1)))) p :=
    (contDiffAt_toHalf_vec _).comp p
      ((hcd_c.contDiffAt ((c₁.symm.trans c₂).open_source.mem_nhds ⟨hq₀_t, hu₀_c2⟩)).comp p (contDiffAt_fromHalf_vec hw0))
  let g_u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → B.U :=
    fun q => c₁.symm (snocVec n (q.1, Real.log (q.2 0)))
  have hg_cont : ContinuousAt g_u p :=
    ContinuousAt.comp (c₁.continuousOn_invFun.continuousAt (c₁.open_target.mem_nhds hq₀_t))
      (contDiffAt_fromHalf_vec hw0).continuousAt
  have hopen : {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) |
      0 < q.2 0 ∧ 0 < B.E (g_u q) (Fin.last (n + k)) ∧ B.E (g_u q) (Fin.last (n + k)) < B.L} ∈ 𝓝 p :=
    Filter.inter_mem
      ((isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)).mem_nhds
        (x := p) hw0)
      (hg_cont.preimage_mem_nhds (((isOpen_lt continuous_const B.continuous_tau).inter
        (isOpen_lt B.continuous_tau continuous_const)).mem_nhds hu₀_int))
  refine hcd.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.Eventually.mono (nhdsWithin_le_nhds hopen) fun q hq => ?_) ?_
  · have hinv_q : ((intChart B z₁ c₁).symm (J.symm q)).1 = g_u q :=
      intChart_symm_val B (mem_range_prod_half_of_pos hq.1) hq.2.1.le hq.2.2.le
    change ((𝓡 n).prod (𝓡∂ 1)) (intChart B z₂ c₂ ((intChart B z₁ c₁).symm (J.symm q))) = _
    rw [intChart_apply_J, hinv_q]; rfl
  · change ((𝓡 n).prod (𝓡∂ 1)) (intChart B z₂ c₂ ((intChart B z₁ c₁).symm (J.symm p))) = _
    rw [intChart_apply_J, hinv_u]; rfl

private lemma slab_transition_smooth
    {e₁ e₂ : OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))}
    (he₁ : e₁ ∈ slabAtlas B) (he₂ : e₂ ∈ slabAtlas B) :
    ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘ (e₁.symm.trans e₂) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
      (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' (e₁.symm.trans e₂).source ∩ Set.range ((𝓡 n).prod (𝓡∂ 1))) := by
  rcases he₁ with (⟨z₁, c₁, hc₁, rfl⟩ | ⟨z₁, c₁, hc₁, rfl⟩) | ⟨z₁, c₁, hc₁, rfl⟩ <;>
  rcases he₂ with (⟨z₂, c₂, hc₂, rfl⟩ | ⟨z₂, c₂, hc₂, rfl⟩) | ⟨z₂, c₂, hc₂, rfl⟩
  · exact (leftSide B).trans_self B hc₁ hc₂
  · intro p hp; exfalso
    have hp_w := symm_half_val hp.2
    have hw : p.2 0 < B.δ := by simpa [CollarSide.chart, hp_w] using hp.1.1.2
    have h2 := hp.1.2; simp only [OpenPartialHomeomorph.symm_symm] at h2
    rcases h2 with ⟨hτ, _⟩
    have hinv := (leftSide B).chart_symm_val B (z₁ := z₁) (c₁ := c₁) hp.2 hw
    change B.L - B.δ < B.E _ (Fin.last (n + k)) at hτ
    rw [hinv, (leftSide B).col_tau] at hτ; dsimp [leftSide] at hτ; linarith [B.δ_lt]
  · exact (leftSide B).trans_int B hc₁ hc₂
  · intro p hp; exfalso
    have hp_w := symm_half_val hp.2
    have hw : p.2 0 < B.δ := by simpa [CollarSide.chart, hp_w] using hp.1.1.2
    have h2 := hp.1.2; simp only [OpenPartialHomeomorph.symm_symm] at h2
    rcases h2 with ⟨hτ, _⟩
    have hinv := (rightSide B).chart_symm_val B (z₁ := z₁) (c₁ := c₁) hp.2 hw
    change B.E _ (Fin.last (n + k)) < B.δ at hτ
    rw [hinv, (rightSide B).col_tau] at hτ; dsimp [rightSide] at hτ; linarith [B.δ_lt]
  · exact (rightSide B).trans_self B hc₁ hc₂
  · exact (rightSide B).trans_int B hc₁ hc₂
  · exact (leftSide B).int_trans B hc₁ hc₂
  · exact (rightSide B).int_trans B hc₁ hc₂
  · exact int_trans_int B hc₁ hc₂

instance instIsManifold : IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ B.Slab :=
  { compatible := fun he₁ he₂ => ⟨slab_transition_smooth B he₁ he₂, slab_transition_smooth B he₂ he₁⟩ }

private def CollarSide.boundaryCollarEquiv (S : CollarSide B) :
    collarOpen S.M ≃ (⟨{z : B.Slab | z.1 ∈ S.O}, S.O.isOpen.preimage continuous_subtype_val⟩ : Opens B.Slab) where
  toFun p := have hp : p.1.2.1 0 < 1 := p.2
    have hδr : B.δ * p.1.2.1 0 < B.δ := by nlinarith [B.δ_pos]
    have h0r : 0 ≤ B.δ * p.1.2.1 0 := mul_nonneg B.δ_pos.le p.1.2.2
    ⟨⟨(S.col (p.1.1, ⟨S.σ (B.δ * p.1.2.1 0), S.σ_mem_Ioo _ h0r hδr⟩)).1, by
      rw [S.col_tau]; exact S.slab_of_σ_lt _ h0r hδr⟩, (S.col _).2⟩
  invFun q := have hq : S.σ (B.E q.1.1 (Fin.last (n + k))) < B.δ := (S.mem_O_iff q.1.1).mp q.2
    ⟨((S.col.symm ⟨q.1.1, q.2⟩).1,
      mkHalf (S.σ (B.E q.1.1 (Fin.last (n + k))) / B.δ) (div_nonneg (S.σ_nonneg_of_slab q.1) B.δ_pos.le)),
      by change S.σ (B.E q.1.1 (Fin.last (n + k))) / B.δ < 1; exact (div_lt_one B.δ_pos).mpr hq⟩
  left_inv := fun ⟨⟨x, r⟩, (hr : r.1 0 < 1)⟩ => by
    have hδr : B.δ * r.1 0 < B.δ := by nlinarith [B.δ_pos]
    have h0r : 0 ≤ B.δ * r.1 0 := mul_nonneg B.δ_pos.le r.2
    ext1; apply Prod.ext
    · have heq : (⟨(S.col (x, ⟨S.σ (B.δ * r.1 0), S.σ_mem_Ioo _ h0r hδr⟩)).1, (S.col _).2⟩ : S.O) =
          S.col (x, ⟨S.σ (B.δ * r.1 0), S.σ_mem_Ioo _ h0r hδr⟩) := Subtype.ext rfl
      change (S.col.symm _).1 = x; rw [heq, S.col.symm_apply_apply]
    · ext i; rw [Subsingleton.elim i 0]
      change S.σ (B.E (S.col (x, ⟨S.σ (B.δ * r.1 0), S.σ_mem_Ioo _ h0r hδr⟩)).1 (Fin.last (n + k))) / B.δ = r.1 0
      rw [S.col_tau, S.σ_invol, mul_div_cancel_left₀ _ B.δ_pos.ne']
  right_inv := fun ⟨z, (hz : z.1 ∈ S.O)⟩ => by
    have hq : S.σ (B.E z.1 (Fin.last (n + k))) < B.δ := (S.mem_O_iff z.1).mp hz
    have hdiv : B.δ * (S.σ (B.E z.1 (Fin.last (n + k))) / B.δ) = S.σ (B.E z.1 (Fin.last (n + k))) :=
      mul_div_cancel₀ _ B.δ_pos.ne'
    ext1; apply Subtype.ext
    have hpair : ((S.col.symm ⟨z.1, hz⟩).1,
        (⟨S.σ (B.δ * (S.σ (B.E z.1 (Fin.last (n + k))) / B.δ)),
          S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le (div_nonneg (S.σ_nonneg_of_slab z) B.δ_pos.le))
            (by rw [hdiv]; exact hq)⟩ : (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ))) = S.col.symm ⟨z.1, hz⟩ :=
      Prod.ext rfl (Subtype.ext (by
        change S.σ (B.δ * (S.σ (B.E z.1 (Fin.last (n + k))) / B.δ)) = (S.col.symm ⟨z.1, hz⟩).2.1
        rw [hdiv, S.σ_invol]; exact (S.col_symm_snd B z.1 hz).symm))
    change (S.col ((S.col.symm ⟨z.1, hz⟩).1,
      ⟨S.σ (B.δ * (S.σ (B.E z.1 (Fin.last (n + k))) / B.δ)), _⟩)).1 = z.1
    rw [hpair]; exact congrArg Subtype.val (S.col.apply_symm_apply ⟨z.1, hz⟩)

private lemma CollarSide.boundaryCollar_contMDiff_toFun (S : CollarSide B)
    (hchart : ∀ z₀ c, c ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M → S.chart B z₀ c ∈ slabAtlas B) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (S.boundaryCollarEquiv B) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  rw [BoundaryCollar.contMDiff_opens_iff]
  intro ⟨⟨x, r⟩, (hr : r.1 0 < 1)⟩
  have hδr : B.δ * r.1 0 < B.δ := by nlinarith [B.δ_pos]
  have h0r : 0 ≤ B.δ * r.1 0 := mul_nonneg B.δ_pos.le r.2
  let z₀ : B.Slab := ⟨(S.col (x, ⟨S.σ (B.δ * r.1 0), S.σ_mem_Ioo _ h0r hδr⟩)).1, by
    rw [S.col_tau]; exact S.slab_of_σ_lt _ h0r hδr⟩
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e₁ := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (x, (0 : EuclideanHalfSpace 1))
  let e₂ := S.chart B z₀ c
  have he₁ := IsManifold.subset_maximalAtlas (I := J) (n := ∞)
    (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (x, (0 : EuclideanHalfSpace 1)))
  have he₂ := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (hchart z₀ c (chart_mem_atlas _ x))
  let g : S.M × EuclideanHalfSpace 1 → B.Slab := fun p =>
    if hp : p.2.1 0 < 1 then
      ⟨(S.col (p.1, ⟨S.σ (B.δ * p.2.1 0), S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩)).1,
        by rw [S.col_tau]; exact S.slab_of_σ_lt _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩
    else z₀
  have hg : ContMDiffOn J J ∞ g (c.source ×ˢ {q : EuclideanHalfSpace 1 | q.1 0 < 1}) := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := g) he₁ he₂ (fun p hp => ⟨hp.1, mem_univ _⟩)
      (fun p hp => by
        have hp2 : p.2.1 0 < 1 := hp.2
        have hgp : g p = ⟨(S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
            S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩)).1,
            by rw [S.col_tau]; exact S.slab_of_σ_lt _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩ :=
          dif_pos hp2
        rw [hgp]
        have hu : (S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
            S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩)).1 ∈ S.O := (S.col _).2
        refine ⟨hu, ?_⟩
        have heq : (⟨(S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
            S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩)).1, hu⟩ : S.O) =
            S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
              S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩) := Subtype.ext rfl
        rw [heq, S.col.symm_apply_apply]; exact hp.1)]
    refine (contDiff_fst.prodMk (contDiff_snd.const_smul B.δ) :
      ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => (v.1, B.δ • v.2)).contDiffOn.congr ?_
    rintro _ ⟨p, hp, rfl⟩
    have hp2 : p.2.1 0 < 1 := hp.2
    have hmem : p ∈ e₁.source := ⟨hp.1, mem_univ _⟩
    have hgp : g p = ⟨(S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
        S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩)).1,
        by rw [S.col_tau]; exact S.slab_of_σ_lt _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩ :=
      dif_pos hp2
    have hu : (g p).1 ∈ S.O := by rw [hgp]; exact (S.col _).2
    have heq : (⟨(g p).1, hu⟩ : S.O) = S.col (p.1, ⟨S.σ (B.δ * p.2.1 0),
        S.σ_mem_Ioo _ (mul_nonneg B.δ_pos.le p.2.2) (by nlinarith [B.δ_pos])⟩) :=
      Subtype.ext (congrArg (Subtype.val : B.Slab → B.U) hgp)
    have hchart_gp : e₂ (g p) = (c (S.col.symm ⟨(g p).1, hu⟩).1,
        mkHalf (S.σ (B.E (g p).1 (Fin.last (n + k)))) (S.σ_nonneg_of_slab (g p))) := dif_pos hu
    change J (e₂ (g ((e₁.extend J).symm ((e₁.extend J) p)))) = ((J (e₁ p)).1, B.δ • (J (e₁ p)).2)
    rw [e₁.extend_left_inv hmem, hchart_gp, heq, S.col.symm_apply_apply]
    refine Prod.ext rfl (by
      ext i; rw [Subsingleton.elim i 0]
      change S.σ (B.E (g p).1 (Fin.last (n + k))) = B.δ * p.2.1 0
      rw [hgp, S.col_tau, S.σ_invol])
  have hAt : ContMDiffAt J J ∞ g (x, r) :=
    (hg (x, r) ⟨mem_chart_source _ x, hr⟩).contMDiffAt
      ((c.open_source.prod (isOpen_lt continuous_halfCoord continuous_const)).mem_nhds ⟨mem_chart_source _ x, hr⟩)
  exact ((contMDiffAt_subtype_iff (U := collarOpen S.M) (x := ⟨(x, r), hr⟩)).mpr hAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p => by
      have hp : p.1.2.1 0 < 1 := p.2; change _ = g p.1; dsimp only [g]; rw [dif_pos hp]; rfl)

private lemma CollarSide.boundaryCollar_contMDiff_invFun (S : CollarSide B)
    (hchart : ∀ z₀ c, c ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M → S.chart B z₀ c ∈ slabAtlas B) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ (S.boundaryCollarEquiv B).symm := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  rw [BoundaryCollar.contMDiff_opens_iff]
  intro ⟨z, (hz : z.1 ∈ S.O)⟩
  let x := (S.col.symm ⟨z.1, hz⟩).1
  let c := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e₁ := S.chart B z c
  let e₂ := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (x, (0 : EuclideanHalfSpace 1))
  have he₁ := IsManifold.subset_maximalAtlas (I := J) (n := ∞) (hchart z c (chart_mem_atlas _ x))
  have he₂ := IsManifold.subset_maximalAtlas (I := J) (n := ∞)
    (chart_mem_atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) (x, (0 : EuclideanHalfSpace 1)))
  let g : B.Slab → S.M × EuclideanHalfSpace 1 := fun w =>
    if hw : w.1 ∈ S.O then
      ((S.col.symm ⟨w.1, hw⟩).1, mkHalf (S.σ (B.E w.1 (Fin.last (n + k))) / B.δ) (div_nonneg (S.σ_nonneg_of_slab w) B.δ_pos.le))
    else (x, 0)
  have hg : ContMDiffOn J J ∞ g e₁.source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (f := g) he₁ he₂ Subset.rfl
      (fun w hw => by rcases hw with ⟨hτ, hsrc⟩; simp only [g, hτ, ↓reduceDIte]; exact ⟨hsrc, mem_univ _⟩)]
    refine (contDiff_fst.prodMk (contDiff_snd.const_smul B.δ⁻¹) :
      ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => (v.1, B.δ⁻¹ • v.2)).contDiffOn.congr ?_
    rintro _ ⟨w, hw, rfl⟩
    rcases hw with ⟨hτ, hsrc⟩
    have hmem : w ∈ e₁.source := ⟨hτ, hsrc⟩
    have hchart_w : e₁ w = (c (S.col.symm ⟨w.1, hτ⟩).1,
        mkHalf (S.σ (B.E w.1 (Fin.last (n + k)))) (S.σ_nonneg_of_slab w)) := dif_pos hτ
    have hgw : g w = ((S.col.symm ⟨w.1, hτ⟩).1,
        mkHalf (S.σ (B.E w.1 (Fin.last (n + k))) / B.δ) (div_nonneg (S.σ_nonneg_of_slab w) B.δ_pos.le)) :=
      dif_pos hτ
    change J (e₂ (g ((e₁.extend J).symm ((e₁.extend J) w)))) = ((J (e₁ w)).1, B.δ⁻¹ • (J (e₁ w)).2)
    rw [e₁.extend_left_inv hmem, hgw, hchart_w]
    exact Prod.ext rfl (by
      ext i; rw [Subsingleton.elim i 0]
      change S.σ (B.E w.1 (Fin.last (n + k))) / B.δ = B.δ⁻¹ * S.σ (B.E w.1 (Fin.last (n + k)))
      exact div_eq_inv_mul _ _)
  have hAt : ContMDiffAt J J ∞ g z :=
    (hg z ⟨hz, mem_chart_source _ x⟩).contMDiffAt (e₁.open_source.mem_nhds ⟨hz, mem_chart_source _ x⟩)
  exact ((contMDiffAt_subtype_iff (U := ⟨{w : B.Slab | w.1 ∈ S.O}, S.O.isOpen.preimage continuous_subtype_val⟩)
    (x := ⟨z, hz⟩)).mpr hAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      have hw : w.1.1 ∈ S.O := w.2; change _ = g w.1; dsimp only [g]; rw [dif_pos hw]; rfl)

/-- Rescaled smooth boundary collar `S.M × [0, 1) ≃ₘ^∞ {z : Slab B | z.1 ∈ S.O}` for either side. -/
def CollarSide.boundaryCollar (S : CollarSide B)
    (hchart : ∀ z₀ c, c ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M → S.chart B z₀ c ∈ slabAtlas B) :
    BoundaryCollar (𝓡 n) ∞ S.M B.Slab where
  targetOpen := ⟨{z : B.Slab | z.1 ∈ S.O}, S.O.isOpen.preimage continuous_subtype_val⟩
  toDiffeomorph :=
    { toEquiv := S.boundaryCollarEquiv B
      contMDiff_toFun := S.boundaryCollar_contMDiff_toFun B hchart
      contMDiff_invFun := S.boundaryCollar_contMDiff_invFun B hchart }

/-- Rescaled left boundary collar `s.M × [0, 1) ≃ₘ^∞ {z : Slab B | τ z < B.δ}`. -/
def slabLeftCollar : BoundaryCollar (𝓡 n) ∞ s.M B.Slab :=
  (leftSide B).boundaryCollar B fun z₀ c hc => Or.inl (Or.inl ⟨z₀, c, hc, rfl⟩)

/-- Rescaled right boundary collar `t.M × [0, 1) ≃ₘ^∞ {z : Slab B | B.L - B.δ < τ z}`. -/
def slabRightCollar : BoundaryCollar (𝓡 n) ∞ t.M B.Slab :=
  (rightSide B).boundaryCollar B fun z₀ c hc => Or.inl (Or.inr ⟨z₀, c, hc, rfl⟩)

lemma slabLeftCollar_bdy_val (x : s.M) :
    ((slabLeftCollar B).bdy x).1 = (B.leftCollar (x, ⟨0, by linarith [B.δ_pos], B.δ_pos⟩)).1 := by
  change (B.leftCollar (x, ⟨B.δ * 0, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)).1 = _
  exact congrArg (fun p : s.M × (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : Opens ℝ) => (B.leftCollar p).1)
    (Prod.ext rfl (Subtype.ext (mul_zero B.δ)))

lemma slabRightCollar_bdy_val (y : t.M) :
    ((slabRightCollar B).bdy y).1 = (B.rightCollar (y, ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)).1 := by
  change (B.rightCollar (y, ⟨B.L - B.δ * 0, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)).1 = _
  exact congrArg (fun p : t.M × (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : Opens ℝ) => (B.rightCollar p).1)
    (Prod.ext rfl (Subtype.ext (by ring)))

lemma boundary_slab :
    ((𝓡 n).prod (𝓡∂ 1)).boundary B.Slab =
      Set.range (slabLeftCollar B).bdy ∪ Set.range (slabRightCollar B).bdy := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  ext z; constructor
  · intro hz
    rcases lt_or_eq_of_le z.2.1 with hpos | h0
    · rcases lt_or_eq_of_le z.2.2 with hltL | hL
      · exfalso
        have hφ : intChart B z (chartAt (EuclideanSpace ℝ (Fin (n + 1))) z.1) ∈
            atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) B.Slab :=
          Or.inr ⟨z, _, chart_mem_atlas _ z.1, rfl⟩
        have hzφ : z ∈ (intChart B z (chartAt (EuclideanSpace ℝ (Fin (n + 1))) z.1)).source :=
          ⟨⟨⟨hpos, hltL⟩, mem_chart_source _ z.1⟩, ⟨mem_univ _, ⟨mem_univ _, mem_univ _⟩⟩⟩
        have hint : J.IsInteriorPoint z := by
          rw [J.isInteriorPoint_iff_of_mem_atlas hinfty hφ hzφ]
          refine (intChart B z (chartAt _ z.1)).mem_interior_extend_target
            ((intChart B z (chartAt _ z.1)).map_source hzφ) ?_
          have hrange : interior (Set.range J) = interior (Set.range (𝓡 n)) ×ˢ interior (Set.range (𝓡∂ 1)) := by
            rw [← interior_prod_eq, ← range_prodMap, modelWithCorners_prod_coe]
          rw [hrange]
          exact ⟨by rw [(𝓡 n).range_eq_univ, interior_univ]; exact mem_univ _,
            by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact Real.exp_pos _⟩
        exact (J.isBoundaryPoint_iff_not_isInteriorPoint z).mp hz hint
      · have hzR : B.L - B.δ < B.E z.1 (Fin.last (n + k)) := by rw [hL]; linarith [B.δ_pos]
        refine Or.inr ⟨(B.rightCollar.symm ⟨z.1, hzR⟩).1, Subtype.ext ?_⟩
        rw [slabRightCollar_bdy_val]
        have hs : (B.rightCollar.symm ⟨z.1, hzR⟩).2.1 = B.L :=
          ((rightSide B).col_symm_snd B z.1 hzR).trans hL
        have hpair : ((B.rightCollar.symm ⟨z.1, hzR⟩).1,
            (⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩ : (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : Opens ℝ))) =
            B.rightCollar.symm ⟨z.1, hzR⟩ := Prod.ext rfl (Subtype.ext hs.symm)
        rw [hpair]; exact congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z.1, hzR⟩)
    · have hzL : B.E z.1 (Fin.last (n + k)) < B.δ := by rw [← h0]; exact B.δ_pos
      refine Or.inl ⟨(B.leftCollar.symm ⟨z.1, hzL⟩).1, Subtype.ext ?_⟩
      rw [slabLeftCollar_bdy_val]
      have hs : (B.leftCollar.symm ⟨z.1, hzL⟩).2.1 = 0 :=
        ((leftSide B).col_symm_snd B z.1 hzL).trans h0.symm
      have hpair : ((B.leftCollar.symm ⟨z.1, hzL⟩).1,
          (⟨0, by linarith [B.δ_pos], B.δ_pos⟩ : (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : Opens ℝ))) =
          B.leftCollar.symm ⟨z.1, hzL⟩ := Prod.ext rfl (Subtype.ext hs.symm)
      rw [hpair]; exact congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z.1, hzL⟩)
  · rintro (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · exact (slabLeftCollar B).bdy_mem_boundary hinfty x
    · exact (slabRightCollar B).bdy_mem_boundary hinfty y

end ThetaBordism.Slab

/-- Forget the ambient embedding and `θ`-lift of a collared `θ`-bordism `B`, returning an
unoriented `SmoothBordism s.toHausdorff t.toHausdorff` on its compact `[0, B.L]`-slab. -/
def ThetaBordism.toSmoothBordism (B : ThetaBordism hN1 s t) :
    SmoothBordism s.toHausdorff t.toHausdorff where
  W := B.Slab
  F := fun z => B.F z.1
  hF := B.F.continuous.comp continuous_subtype_val
  leftCollar := ThetaBordism.Slab.slabLeftCollar B
  rightCollar := ThetaBordism.Slab.slabRightCollar B
  disjoint_collars := Set.disjoint_left.mpr fun z h1 h2 => by
    have h1' : B.E z.1 (Fin.last (n + k)) < B.δ := h1
    have h2' : B.L - B.δ < B.E z.1 (Fin.last (n + k)) := h2
    linarith [B.δ_lt]
  boundary_eq := ThetaBordism.Slab.boundary_slab B
  left_compat := fun x =>
    (congrArg B.F (ThetaBordism.Slab.slabLeftCollar_bdy_val B x)).trans
      (B.leftCollar_F x ⟨0, by linarith [B.δ_pos], B.δ_pos⟩)
  right_compat := fun y =>
    (congrArg B.F (ThetaBordism.Slab.slabRightCollar_bdy_val B y)).trans
      (B.rightCollar_F y ⟨B.L, by linarith [B.δ_pos], by linarith [B.δ_pos]⟩)

end SlabCollars

end SymmetryPhysics.Topology.GeometricBordism.Theta
