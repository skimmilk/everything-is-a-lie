/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismTrans
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smooth Manifold-with-Boundary Structure on the Compact Slab of a `θ`-Bordism

Given any collared `θ`-bordism `B : ThetaBordism hN1 s t`, this file defines the compact
`[0, B.L]`-slab `ThetaBordism.Slab B`, unifies its left and right collar charts via
`ThetaBordism.Slab.CollarSide`, equips `B.Slab` with a `ChartedSpace` modelled on
`ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)`, and proves
`IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ B.Slab`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Exponential half-space chart helper -/

section HalfSpaceExp

/-- Global open partial homeomorphism `ℝ → {t : EuclideanHalfSpace 1 | 0 < t.1 0}` via `Real.exp`. -/
def halfSpaceExp : OpenPartialHomeomorph ℝ (EuclideanHalfSpace 1) where
  toFun r := mkHalf (Real.exp r) (Real.exp_pos r).le
  invFun t := Real.log (t.1 0)
  source := Set.univ
  target := {t : EuclideanHalfSpace 1 | 0 < t.1 0}
  map_source' r _ := Real.exp_pos r
  map_target' _ _ := mem_univ _
  left_inv' r _ := Real.log_exp r
  right_inv' t ht := by ext i; rw [Subsingleton.elim i 0]; exact Real.exp_log ht
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const continuous_halfCoord
  continuousOn_toFun :=
    ((continuous_mkHalfClamped.comp Real.continuous_exp).congr fun r =>
      mkHalfClamped_eq_mkHalf (Real.exp_pos r).le).continuousOn
  continuousOn_invFun :=
    Real.continuousOn_log.comp continuous_halfCoord.continuousOn fun _ ht => ne_of_gt ht

private lemma contDiffAt_halfExp_vec (r : ℝ) :
    ContDiffAt ℝ ∞ (fun x : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => Real.exp x) : EuclideanSpace ℝ (Fin 1))) r :=
  ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun _ => Real.contDiff_exp)).contDiffAt

private lemma contDiffAt_halfLog_vec {v : EuclideanSpace ℝ (Fin 1)} (hv : 0 < v 0) :
    ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 1) => Real.log (w 0)) v :=
  (Real.contDiffAt_log.mpr hv.ne').comp v (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt

lemma contDiffAt_halfVec_of_real (r : ℝ) :
    ContDiffAt ℝ ∞ (fun x : ℝ => (WithLp.toLp 2 (fun _ : Fin 1 => x) : EuclideanSpace ℝ (Fin 1))) r :=
  ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun _ => contDiff_id)).contDiffAt

private lemma range_prod_half_nonneg {n : ℕ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1))) : 0 ≤ p.2 0 := by
  rcases hp with ⟨q, rfl⟩; exact q.2.2

lemma symm_half_val {n : ℕ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1))) : ((𝓡∂ 1).symm p.2).1 = p.2 :=
  congrArg Prod.snd (((𝓡 n).prod (𝓡∂ 1)).right_inv hp)

lemma mem_range_prod_half_of_pos {n : ℕ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp : 0 < p.2 0) : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1)) :=
  ⟨(p.1, ⟨p.2, hp.le⟩), rfl⟩

lemma contDiffAt_toHalf_vec {n : ℕ} (q : EuclideanSpace ℝ (Fin (n + 1))) :
    ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (n + 1)) =>
      (((snocVec n).symm u).1,
        (WithLp.toLp 2 (fun _ : Fin 1 => Real.exp ((snocVec n).symm u).2) : EuclideanSpace ℝ (Fin 1)))) q :=
  (contDiff_fst.comp (snocVec n).symm.contDiff).contDiffAt.prodMk
    ((contDiffAt_halfExp_vec _).comp q (contDiff_snd.comp (snocVec n).symm.contDiff).contDiffAt)

lemma contDiffAt_fromHalf_vec {n : ℕ} {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp : 0 < p.2 0) :
    ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      snocVec n (q.1, Real.log (q.2 0))) p :=
  (snocVec n).contDiff.contDiffAt.comp p
    (contDiffAt_fst.prodMk ((contDiffAt_halfLog_vec hp).comp p contDiffAt_snd))

lemma contDiffAt_of_contMDiffAt_prod {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G} {p : E × F}
    (hf : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ f p) : ContDiffAt ℝ ∞ f p :=
  contMDiffAt_iff_contDiffAt.mp
    (hf.comp p ((contDiff_fst (E := E) (F := F)).contMDiff.prodMk
      (contDiff_snd (E := E) (F := F)).contMDiff).contMDiffAt)

lemma contMDiffAt_prod_of_contDiffAt {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G} {p : E × F}
    (hf : ContDiffAt ℝ ∞ f p) : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, G) ∞ f p :=
  (contMDiffAt_iff_contDiffAt.mpr hf).comp p (contMDiff_fst.prodMk_space contMDiff_snd).contMDiffAt

end HalfSpaceExp

/-! ### 2. Unified collar side, charts, and `ChartedSpace` on `Slab B` -/

section SlabManifold

variable {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
  {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
  {s t : ThetaSingularManifold n k N hN θ X}

/-- The compact `[0, B.L]`-slab of a collared `θ`-bordism `B`. -/
abbrev ThetaBordism.Slab (B : ThetaBordism hN1 s t) : Type :=
  {z : B.U // 0 ≤ B.E z (Fin.last (n + k)) ∧ B.E z (Fin.last (n + k)) ≤ B.L}

namespace ThetaBordism.Slab

variable (B : ThetaBordism hN1 s t)

instance instCompactSpace : CompactSpace B.Slab := isCompact_iff_compactSpace.mp B.slab_compact

/-- Abstract collar side of `B` unifying the left `τ ∈ (-δ, δ)` and right `τ ∈ (L - δ, L + δ)` collars. -/
structure CollarSide where
  M : Type
  [topM : TopologicalSpace M]
  [chartedM : ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [manifoldM : IsManifold (𝓡 n) ∞ M]
  a : ℝ
  b : ℝ
  O : Opens B.U
  col : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × (⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ)) O ∞
  σ : ℝ → ℝ
  σ_smooth : ContDiff ℝ ∞ σ
  σ_invol : ∀ r, σ (σ r) = r
  σ_mem_Ioo : ∀ r, 0 ≤ r → r < B.δ → σ r ∈ Set.Ioo a b
  σ_nonneg_of_slab : ∀ z : B.Slab, 0 ≤ σ (B.E z.1 (Fin.last (n + k)))
  slab_of_σ_lt : ∀ r, 0 ≤ r → r < B.δ → 0 ≤ σ r ∧ σ r ≤ B.L
  pos_of_σ_int : ∀ r, 0 ≤ r → 0 < σ r → σ r < B.L → 0 < r
  mem_O_iff : ∀ u : B.U, u ∈ O ↔ σ (B.E u (Fin.last (n + k))) < B.δ
  col_tau : ∀ x r, B.E (col (x, r)).1 (Fin.last (n + k)) = r.1

attribute [instance] CollarSide.topM CollarSide.chartedM CollarSide.manifoldM

lemma CollarSide.col_symm_snd (S : CollarSide B) (u : B.U) (hu : u ∈ S.O) :
    (S.col.symm ⟨u, hu⟩).2.1 = B.E u (Fin.last (n + k)) := by
  have h := congrArg (fun w : S.O => B.E w.1 (Fin.last (n + k))) (S.col.apply_symm_apply ⟨u, hu⟩)
  dsimp only at h; rw [S.col_tau] at h; exact h

/-- Left collar side (`σ(r) = r`). -/
def leftSide : CollarSide B where
  M := s.M; a := -B.δ; b := B.δ
  O := ⟨{u : B.U | B.E u (Fin.last (n + k)) < B.δ}, isOpen_lt B.continuous_tau continuous_const⟩
  col := B.leftCollar; σ := fun r => r; σ_smooth := contDiff_id; σ_invol := fun _ => rfl
  σ_mem_Ioo := fun _ hr0 hrδ => ⟨by linarith [B.δ_pos], hrδ⟩
  σ_nonneg_of_slab := fun z => z.2.1
  slab_of_σ_lt := fun _ hr0 hrδ => ⟨hr0, by linarith [B.δ_lt]⟩
  pos_of_σ_int := fun _ _ h _ => h
  mem_O_iff := fun _ => Iff.rfl
  col_tau := fun x r => by rw [B.leftCollar_E, snocVec_last]

/-- Right collar side (`σ(τ) = B.L - τ`). -/
def rightSide : CollarSide B where
  M := t.M; a := B.L - B.δ; b := B.L + B.δ
  O := ⟨{u : B.U | B.L - B.δ < B.E u (Fin.last (n + k))}, isOpen_lt continuous_const B.continuous_tau⟩
  col := B.rightCollar; σ := fun r => B.L - r; σ_smooth := contDiff_const.sub contDiff_id
  σ_invol := fun _ => sub_sub_cancel _ _
  σ_mem_Ioo := fun _ hr0 hrδ => ⟨by linarith, by linarith [B.δ_pos]⟩
  σ_nonneg_of_slab := fun z => sub_nonneg.mpr z.2.2
  slab_of_σ_lt := fun _ hr0 hrδ => ⟨by linarith [B.δ_lt], by linarith⟩
  pos_of_σ_int := fun _ _ _ h => by linarith
  mem_O_iff := fun u => by
    change B.L - B.δ < B.E u (Fin.last (n + k)) ↔ B.L - B.E u (Fin.last (n + k)) < B.δ
    constructor <;> intro h <;> linarith
  col_tau := fun y r => by rw [B.rightCollar_E, snocVec_last]

/-- Open partial homeomorphism pulling a chart `c` of `S.M` back across `S.col` to `Slab B`. -/
def CollarSide.chart (S : CollarSide B) (z₀ : B.Slab)
    (c : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin n))) :
    OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) where
  toFun z :=
    if hz : z.1 ∈ S.O then
      (c (S.col.symm ⟨z.1, hz⟩).1, mkHalf (S.σ (B.E z.1 (Fin.last (n + k)))) (S.σ_nonneg_of_slab z))
    else (0, 0)
  invFun p :=
    if hp : p.2.1 0 < B.δ then
      ⟨(S.col (c.symm p.1, ⟨S.σ (p.2.1 0), S.σ_mem_Ioo _ p.2.2 hp⟩)).1, by
        rw [S.col_tau]; exact S.slab_of_σ_lt _ p.2.2 hp⟩
    else z₀
  source := {z : B.Slab | ∃ hz : z.1 ∈ S.O, (S.col.symm ⟨z.1, hz⟩).1 ∈ c.source}
  target := c.target ×ˢ {r : EuclideanHalfSpace 1 | r.1 0 < B.δ}
  map_source' := by rintro z ⟨hz, hsrc⟩; rw [dif_pos hz]; exact ⟨c.map_source hsrc, (S.mem_O_iff z.1).mp hz⟩
  map_target' := by
    rintro ⟨v, r⟩ ⟨hv, hr⟩; have hr' : r.1 0 < B.δ := hr; rw [dif_pos hr']
    have hu : (S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩)).1 ∈ S.O := (S.col _).2
    refine ⟨hu, ?_⟩
    have heq : (⟨(S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩)).1, hu⟩ : S.O) =
        S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩) := Subtype.ext rfl
    rw [heq, S.col.symm_apply_apply]; exact c.map_target hv
  left_inv' := by
    rintro z ⟨hz, hsrc⟩; rw [dif_pos hz]
    have hlt : S.σ (B.E z.1 (Fin.last (n + k))) < B.δ := (S.mem_O_iff z.1).mp hz
    have hlt' : (mkHalf (S.σ (B.E z.1 (Fin.last (n + k)))) (S.σ_nonneg_of_slab z)).1 0 < B.δ := hlt
    rw [dif_pos hlt']; apply Subtype.ext
    have hpair : (c.symm (c (S.col.symm ⟨z.1, hz⟩).1),
        (⟨S.σ (S.σ (B.E z.1 (Fin.last (n + k)))), S.σ_mem_Ioo _ (S.σ_nonneg_of_slab z) hlt⟩ :
          (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ))) = S.col.symm ⟨z.1, hz⟩ :=
      Prod.ext (c.left_inv hsrc) (Subtype.ext ((S.σ_invol _).trans (S.col_symm_snd B z.1 hz).symm))
    change (S.col (c.symm (c (S.col.symm ⟨z.1, hz⟩).1),
      ⟨S.σ (S.σ (B.E z.1 (Fin.last (n + k)))), _⟩)).1 = z.1
    rw [hpair]; exact congrArg Subtype.val (S.col.apply_symm_apply ⟨z.1, hz⟩)
  right_inv' := by
    rintro ⟨v, r⟩ ⟨hv, hr⟩; have hr' : r.1 0 < B.δ := hr; rw [dif_pos hr']
    have hu : (S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩)).1 ∈ S.O := (S.col _).2
    rw [dif_pos hu]
    refine Prod.ext ?_ (by ext i; rw [Subsingleton.elim i 0]; simp [mkHalf, S.col_tau, S.σ_invol])
    have heq : (⟨(S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩)).1, hu⟩ : S.O) =
        S.col (c.symm v, ⟨S.σ (r.1 0), S.σ_mem_Ioo _ r.2 hr'⟩) := Subtype.ext rfl
    rw [heq, S.col.symm_apply_apply]; exact c.right_inv hv
  open_source := by
    let Os : Opens B.Slab := ⟨{z : B.Slab | z.1 ∈ S.O}, S.O.isOpen.preimage continuous_subtype_val⟩
    have hO : IsOpen ((Subtype.val : Os → B.Slab) '' {w : Os | (S.col.symm ⟨w.1.1, w.2⟩).1 ∈ c.source}) :=
      Os.isOpen.isOpenMap_subtype_val _ (c.open_source.preimage (continuous_fst.comp (S.col.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))))
    convert hO using 1; ext z; constructor
    · rintro ⟨hz, hsrc⟩; exact ⟨⟨z, hz⟩, hsrc, rfl⟩
    · rintro ⟨⟨z, hz⟩, hsrc, rfl⟩; exact ⟨hz, hsrc⟩
  open_target := c.open_target.prod (isOpen_lt continuous_halfCoord continuous_const)
  continuousOn_toFun := by
    intro z ⟨hz, hsrc⟩
    let Os : Opens B.Slab := ⟨{w : B.Slab | w.1 ∈ S.O}, S.O.isOpen.preimage continuous_subtype_val⟩
    let projM : Os → S.M := fun w => (S.col.symm ⟨w.1.1, w.2⟩).1
    have hprojM : Continuous projM :=
      continuous_fst.comp (S.col.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have hc : ContinuousAt (fun w : Os => c (projM w)) ⟨z, hz⟩ :=
      ContinuousAt.comp (c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hsrc)) hprojM.continuousAt
    have h2 : ContinuousAt (fun w : B.Slab => mkHalf (S.σ (B.E w.1 (Fin.last (n + k)))) (S.σ_nonneg_of_slab w)) z :=
      ((continuous_mkHalfClamped.comp (S.σ_smooth.continuous.comp (B.continuous_tau.comp continuous_subtype_val))).congr
        fun w => mkHalfClamped_eq_mkHalf (S.σ_nonneg_of_slab w)).continuousAt
    have hsrc_open : IsOpen {w : B.Slab | ∃ hw : w.1 ∈ S.O, (S.col.symm ⟨w.1, hw⟩).1 ∈ c.source} := by
      have hO : IsOpen ((Subtype.val : Os → B.Slab) '' (projM ⁻¹' c.source)) :=
        Os.isOpen.isOpenMap_subtype_val _ (c.open_source.preimage hprojM)
      convert hO using 1; ext w; constructor
      · rintro ⟨hw, hs⟩; exact ⟨⟨w, hw⟩, hs, rfl⟩
      · rintro ⟨⟨w, hw⟩, hs, rfl⟩; exact ⟨hw, hs⟩
    rw [continuousWithinAt_iff_continuousAt (hsrc_open.mem_nhds ⟨hz, hsrc⟩)]
    have htop : ContinuousAt (fun w : B.Slab => if hw : w.1 ∈ S.O then c (S.col.symm ⟨w.1, hw⟩).1 else 0) z := by
      have hopen : IsOpen (Os : Set B.Slab) := Os.isOpen
      rw [← hopen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, hz⟩)]
      exact hc.congr (Filter.Eventually.of_forall fun w => by
        have hw : w.1.1 ∈ S.O := w.2; dsimp only [Function.comp_apply, projM]; rw [dif_pos hw])
    exact (htop.prodMk h2).congr (Filter.Eventually.mono (Os.isOpen.mem_nhds hz) fun w hw => by
      have hw' : w.1 ∈ S.O := hw; dsimp only; rw [dif_pos hw', dif_pos hw'])
  continuousOn_invFun := by
    intro ⟨v, r⟩ ⟨hv, hr⟩; have hr' : r.1 0 < B.δ := hr
    rw [continuousWithinAt_iff_continuousAt
      ((c.open_target.prod (isOpen_lt continuous_halfCoord continuous_const)).mem_nhds ⟨hv, hr⟩)]
    let U₀ : Opens (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
      ⟨{p | p.2.1 0 < B.δ}, isOpen_lt (continuous_halfCoord.comp continuous_snd) continuous_const⟩
    have hfst : ContinuousAt (fun p : U₀ => c.symm p.1.1) ⟨(v, r), hr'⟩ :=
      ContinuousAt.comp (c.continuousOn_invFun.continuousAt (c.open_target.mem_nhds hv))
        (continuous_fst.comp continuous_subtype_val).continuousAt
    have hsnd : ContinuousAt (fun p : U₀ => (⟨S.σ (p.1.2.1 0), S.σ_mem_Ioo _ p.1.2.2 p.2⟩ :
        (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ))) ⟨(v, r), hr'⟩ :=
      ((S.σ_smooth.continuous.comp (continuous_halfCoord.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _).continuousAt
    have hmapU : ContinuousAt (fun p : U₀ =>
        (S.col (c.symm p.1.1, ⟨S.σ (p.1.2.1 0), S.σ_mem_Ioo _ p.1.2.2 p.2⟩)).1) ⟨(v, r), hr'⟩ :=
      (continuous_subtype_val.comp S.col.continuous).continuousAt.comp (hfst.prodMk hsnd)
    have hmap : ContinuousAt (fun p : U₀ =>
        (⟨(S.col (c.symm p.1.1, ⟨S.σ (p.1.2.1 0), S.σ_mem_Ioo _ p.1.2.2 p.2⟩)).1, by
          rw [S.col_tau]; exact S.slab_of_σ_lt _ p.1.2.2 p.2⟩ : B.Slab)) ⟨(v, r), hr'⟩ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hmapU
    have hopenU₀ : IsOpen (U₀ : Set (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))) := U₀.isOpen
    rw [← hopenU₀.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(v, r), hr'⟩)]
    exact hmap.congr (Filter.Eventually.of_forall fun p => by
      have hp : p.1.2.1 0 < B.δ := p.2; dsimp only [Function.comp_apply]; rw [dif_pos hp])

/-- Open partial homeomorphism pulling a chart `c` of `B.U` back to `{0 < τ < B.L}` via `halfSpaceExp`. -/
def intChart (z₀ : B.Slab) (c : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))) :
    OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
  let intOpen : Opens B.U :=
    ⟨{u : B.U | 0 < B.E u (Fin.last (n + k)) ∧ B.E u (Fin.last (n + k)) < B.L},
      (isOpen_lt continuous_const B.continuous_tau).inter (isOpen_lt B.continuous_tau continuous_const)⟩
  let toInt : OpenPartialHomeomorph B.Slab B.U :=
    { toFun := Subtype.val
      invFun := fun u =>
        if hu : 0 ≤ B.E u (Fin.last (n + k)) ∧ B.E u (Fin.last (n + k)) ≤ B.L then ⟨u, hu⟩ else z₀
      source := {z : B.Slab | 0 < B.E z.1 (Fin.last (n + k)) ∧ B.E z.1 (Fin.last (n + k)) < B.L}
      target := (intOpen : Set B.U)
      map_source' := fun _ hz => hz
      map_target' := fun u hu => by
        have hle : 0 ≤ B.E u (Fin.last (n + k)) ∧ B.E u (Fin.last (n + k)) ≤ B.L := ⟨hu.1.le, hu.2.le⟩
        simp only [mem_ofPred_eq, dif_pos hle]; exact hu
      left_inv' := fun z _ => by simp [z.2]
      right_inv' := fun u hu => by
        have hle : 0 ≤ B.E u (Fin.last (n + k)) ∧ B.E u (Fin.last (n + k)) ≤ B.L := ⟨hu.1.le, hu.2.le⟩
        simp [hle]
      open_source := (isOpen_lt continuous_const (B.continuous_tau.comp continuous_subtype_val)).inter
        (isOpen_lt (B.continuous_tau.comp continuous_subtype_val) continuous_const)
      open_target := intOpen.isOpen
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := by
        intro u hu
        have hopenInt : IsOpen (intOpen : Set B.U) := intOpen.isOpen
        rw [continuousWithinAt_iff_continuousAt (hopenInt.mem_nhds hu)]
        have hcont : Continuous (fun w : intOpen => (⟨w.1, ⟨w.2.1.le, w.2.2.le⟩⟩ : B.Slab)) :=
          continuous_subtype_val.subtype_mk _
        rw [← hopenInt.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨u, hu⟩)]
        exact hcont.continuousAt.congr (Filter.Eventually.of_forall fun w => by
          have hw : 0 ≤ B.E w.1 (Fin.last (n + k)) ∧ B.E w.1 (Fin.last (n + k)) ≤ B.L := ⟨w.2.1.le, w.2.2.le⟩
          exact (dif_pos hw).symm) }
  let toHalf : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
    (snocVec n).symm.toHomeomorph.toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).prod halfSpaceExp)
  (toInt.trans c).trans toHalf

lemma intChart_apply_J {z₀ : B.Slab}
    {c : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))} (z : B.Slab) :
    ((𝓡 n).prod (𝓡∂ 1)) (intChart B z₀ c z) =
      (((snocVec n).symm (c z.1)).1,
        (WithLp.toLp 2 (fun _ : Fin 1 => Real.exp ((snocVec n).symm (c z.1)).2) : EuclideanSpace ℝ (Fin 1))) := rfl

lemma intChart_target_props {z₀ : B.Slab}
    {c : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp_rng : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1)))
    (hp_tgt : ((𝓡 n).prod (𝓡∂ 1)).symm p ∈ (intChart B z₀ c).target) :
    0 < p.2 0 ∧ snocVec n (p.1, Real.log (p.2 0)) ∈ c.target ∧
      0 < B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) ∧
      B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) < B.L := by
  have hp_w : ((𝓡∂ 1).symm p.2).1 = p.2 := symm_half_val hp_rng
  have h1 := hp_tgt.1; have h2 := hp_tgt.2
  have hw0 : 0 < p.2 0 := by
    have h1' : (p.1, (𝓡∂ 1).symm p.2) ∈
        ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).prod halfSpaceExp).target := h1.1
    simpa [halfSpaceExp, hp_w] using h1'.2
  have htoHalf : ((snocVec n).symm.toHomeomorph.toOpenPartialHomeomorph.trans
      ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).prod halfSpaceExp)).symm
      (((𝓡 n).prod (𝓡∂ 1)).symm p) = snocVec n (p.1, Real.log (p.2 0)) := by
    change (snocVec n) (p.1, Real.log (((𝓡∂ 1).symm p.2).1 0)) = _; rw [hp_w]
  have hq : snocVec n (p.1, Real.log (p.2 0)) ∈ c.target := by
    have h := h2.1; rwa [htoHalf] at h
  have hu : 0 < B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) ∧
      B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) < B.L := by
    have h := h2.2; rwa [htoHalf] at h
  exact ⟨hw0, hq, hu.1, hu.2⟩

lemma intChart_symm_val {z₀ : B.Slab}
    {c : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp_rng : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1)))
    (hu0 : 0 ≤ B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)))
    (huL : B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) ≤ B.L) :
    ((intChart B z₀ c).symm (((𝓡 n).prod (𝓡∂ 1)).symm p)).1 =
      c.symm (snocVec n (p.1, Real.log (p.2 0))) := by
  have hp_w : ((𝓡∂ 1).symm p.2).1 = p.2 := symm_half_val hp_rng
  have hle : 0 ≤ B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) ∧
      B.E (c.symm (snocVec n (p.1, Real.log (p.2 0)))) (Fin.last (n + k)) ≤ B.L := ⟨hu0, huL⟩
  change (if hu : 0 ≤ B.E (c.symm (snocVec n (p.1, Real.log (((𝓡∂ 1).symm p.2).1 0)))) (Fin.last (n + k)) ∧
      B.E (c.symm (snocVec n (p.1, Real.log (((𝓡∂ 1).symm p.2).1 0)))) (Fin.last (n + k)) ≤ B.L
    then ⟨c.symm (snocVec n (p.1, Real.log (((𝓡∂ 1).symm p.2).1 0))), hu⟩ else z₀).1 = _
  simp only [hp_w, dif_pos hle]

/-- Three-family atlas on `Slab B` from left collar charts, right collar charts, and interior charts. -/
def slabAtlas : Set (OpenPartialHomeomorph B.Slab (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))) :=
  {e | ∃ z₀ : B.Slab, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) s.M, e = (leftSide B).chart B z₀ c} ∪
  {e | ∃ z₀ : B.Slab, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin n)) t.M, e = (rightSide B).chart B z₀ c} ∪
  {e | ∃ z₀ : B.Slab, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) B.U, e = intChart B z₀ c}

instance instChartedSpace : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) B.Slab where
  atlas := slabAtlas B
  chartAt z :=
    if hz : B.E z.1 (Fin.last (n + k)) < B.δ then
      (leftSide B).chart B z (chartAt (EuclideanSpace ℝ (Fin n)) (B.leftCollar.symm ⟨z.1, hz⟩).1)
    else if hz' : B.L - B.δ < B.E z.1 (Fin.last (n + k)) then
      (rightSide B).chart B z (chartAt (EuclideanSpace ℝ (Fin n)) (B.rightCollar.symm ⟨z.1, hz'⟩).1)
    else
      intChart B z (chartAt (EuclideanSpace ℝ (Fin (n + 1))) z.1)
  mem_chart_source z := by
    by_cases hz : B.E z.1 (Fin.last (n + k)) < B.δ
    · simp only [hz, ↓reduceDIte]; exact ⟨hz, mem_chart_source _ _⟩
    · by_cases hz' : B.L - B.δ < B.E z.1 (Fin.last (n + k))
      · simp only [hz, hz', ↓reduceDIte]; exact ⟨hz', mem_chart_source _ _⟩
      · simp only [hz, hz', ↓reduceDIte]
        have h0 : 0 < B.E z.1 (Fin.last (n + k)) := lt_of_lt_of_le B.δ_pos (not_lt.mp hz)
        have hL : B.E z.1 (Fin.last (n + k)) < B.L := lt_of_le_of_lt (not_lt.mp hz') (by linarith [B.δ_pos])
        exact ⟨⟨⟨h0, hL⟩, mem_chart_source _ z.1⟩, ⟨mem_univ _, ⟨mem_univ _, mem_univ _⟩⟩⟩
  chart_mem_atlas z := by
    by_cases hz : B.E z.1 (Fin.last (n + k)) < B.δ
    · simp only [hz, ↓reduceDIte]; exact Or.inl (Or.inl ⟨z, _, chart_mem_atlas _ _, rfl⟩)
    · by_cases hz' : B.L - B.δ < B.E z.1 (Fin.last (n + k))
      · simp only [hz, hz', ↓reduceDIte]; exact Or.inl (Or.inr ⟨z, _, chart_mem_atlas _ _, rfl⟩)
      · simp only [hz, hz', ↓reduceDIte]; exact Or.inr ⟨z, _, chart_mem_atlas _ _, rfl⟩

/-! ### 3. Smoothness of chart transitions and `IsManifold` -/

lemma CollarSide.chart_symm_val (S : CollarSide B) {z₁ : B.Slab}
    {c₁ : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)}
    (hp_rng : p ∈ Set.range ((𝓡 n).prod (𝓡∂ 1))) (hw : p.2 0 < B.δ) :
    ((S.chart B z₁ c₁).symm (((𝓡 n).prod (𝓡∂ 1)).symm p)).1 =
      (S.col (c₁.symm p.1, ⟨S.σ (p.2 0), S.σ_mem_Ioo _ (range_prod_half_nonneg hp_rng) hw⟩)).1 := by
  have hp_w : ((𝓡∂ 1).symm p.2).1 = p.2 := symm_half_val hp_rng
  change (if hp' : ((𝓡∂ 1).symm p.2).1 0 < B.δ then _ else z₁).1 = _
  rw [dif_pos (by rw [hp_w]; exact hw)]
  exact congrArg (fun x : S.M × (⟨Set.Ioo S.a S.b, isOpen_Ioo⟩ : Opens ℝ) => (S.col x).1)
    (Prod.ext rfl (Subtype.ext (congrArg S.σ (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hp_w))))

lemma CollarSide.trans_self (S : CollarSide B) {z₁ z₂ : B.Slab}
    {c₁ c₂ : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin n))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M) :
    ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘ ((S.chart B z₁ c₁).symm.trans (S.chart B z₂ c₂)) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
      (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' ((S.chart B z₁ c₁).symm.trans (S.chart B z₂ c₂)).source ∩ Set.range ((𝓡 n).prod (𝓡∂ 1))) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  intro p hp
  have hp_w : ((𝓡∂ 1).symm p.2).1 = p.2 := symm_half_val hp.2
  have hv1 : p.1 ∈ c₁.target := hp.1.1.1
  have hw : p.2 0 < B.δ := by simpa [CollarSide.chart, hp_w] using hp.1.1.2
  have hv2 : c₁.symm p.1 ∈ c₂.source := by
    have hinv := S.chart_symm_val B (z₁ := z₁) (c₁ := c₁) hp.2 hw
    have h2 := hp.1.2
    simp only [OpenPartialHomeomorph.symm_symm] at h2
    rcases h2 with ⟨hu, hsrc⟩
    have heq : (⟨((S.chart B z₁ c₁).symm (J.symm p)).1, hu⟩ : S.O) =
        S.col (c₁.symm p.1, ⟨S.σ (p.2 0), S.σ_mem_Ioo _ (range_prod_half_nonneg hp.2) hw⟩) :=
      Subtype.ext hinv
    rwa [heq, S.col.symm_apply_apply] at hsrc
  have hcd_c : ContDiffOn ℝ ∞ (c₁.symm.trans c₂) (c₁.symm.trans c₂).source := by
    have hc : ContDiffOn ℝ ∞ ((𝓡 n) ∘ (c₁.symm.trans c₂) ∘ (𝓡 n).symm)
        ((𝓡 n).symm ⁻¹' (c₁.symm.trans c₂).source ∩ Set.range (𝓡 n)) :=
      (HasGroupoid.compatible (G := contDiffGroupoid ∞ (𝓡 n)) hc₁ hc₂).1
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hc
  have hcd : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      ((c₁.symm.trans c₂) q.1, q.2)) p :=
    ((hcd_c.contDiffAt ((c₁.symm.trans c₂).open_source.mem_nhds ⟨hv1, hv2⟩)).comp p contDiffAt_fst).prodMk
      contDiffAt_snd
  have heval : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      q.1 ∈ (c₁.symm.trans c₂).source → q.2 0 < B.δ → q ∈ Set.range J →
      (J ∘ ((S.chart B z₁ c₁).symm.trans (S.chart B z₂ c₂)) ∘ J.symm) q = ((c₁.symm.trans c₂) q.1, q.2) := by
    intro q _ hq_w hq_rng
    have hq_inv := S.chart_symm_val B (z₁ := z₁) (c₁ := c₁) hq_rng hq_w
    have hu : ((S.chart B z₁ c₁).symm (J.symm q)).1 ∈ S.O := by rw [hq_inv]; exact (S.col _).2
    have heq : (⟨((S.chart B z₁ c₁).symm (J.symm q)).1, hu⟩ : S.O) =
        S.col (c₁.symm q.1, ⟨S.σ (q.2 0), S.σ_mem_Ioo _ (range_prod_half_nonneg hq_rng) hq_w⟩) :=
      Subtype.ext hq_inv
    have hval : S.chart B z₂ c₂ ((S.chart B z₁ c₁).symm (J.symm q)) =
        (c₂ (S.col.symm ⟨((S.chart B z₁ c₁).symm (J.symm q)).1, hu⟩).1,
         mkHalf (S.σ (B.E ((S.chart B z₁ c₁).symm (J.symm q)).1 (Fin.last (n + k))))
           (S.σ_nonneg_of_slab ((S.chart B z₁ c₁).symm (J.symm q)))) := by
      change (if hz : _ ∈ S.O then _ else _) = _; exact dif_pos hu
    change J (S.chart B z₂ c₂ ((S.chart B z₁ c₁).symm (J.symm q))) = _
    rw [hval]
    refine Prod.ext (by rw [heq, S.col.symm_apply_apply]; rfl)
      (by ext i; rw [Subsingleton.elim i 0]
          change S.σ (B.E ((S.chart B z₁ c₁).symm (J.symm q)).1 (Fin.last (n + k))) = q.2 0
          rw [hq_inv, S.col_tau, S.σ_invol])
  have hopen : IsOpen ((c₁.symm.trans c₂).source ×ˢ {u : EuclideanSpace ℝ (Fin 1) | u 0 < B.δ}) :=
    (c₁.symm.trans c₂).open_source.prod (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)
  refine hcd.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.Eventually.mono
      (Filter.inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds ⟨⟨hv1, hv2⟩, hw⟩)) self_mem_nhdsWithin)
      fun q hq => heval q hq.1.1 hq.1.2 hq.2.2) (heval p ⟨hv1, hv2⟩ hw hp.2)

lemma CollarSide.trans_int (S : CollarSide B) {z₁ z₂ : B.Slab}
    {c₁ : OpenPartialHomeomorph S.M (EuclideanSpace ℝ (Fin n))}
    {c₂ : OpenPartialHomeomorph B.U (EuclideanSpace ℝ (Fin (n + 1)))}
    (hc₁ : c₁ ∈ atlas (EuclideanSpace ℝ (Fin n)) S.M) (hc₂ : c₂ ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) B.U) :
    ContDiffOn ℝ ∞ (((𝓡 n).prod (𝓡∂ 1)) ∘ ((S.chart B z₁ c₁).symm.trans (intChart B z₂ c₂)) ∘ ((𝓡 n).prod (𝓡∂ 1)).symm)
      (((𝓡 n).prod (𝓡∂ 1)).symm ⁻¹' ((S.chart B z₁ c₁).symm.trans (intChart B z₂ c₂)).source ∩ Set.range ((𝓡 n).prod (𝓡∂ 1))) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  intro p hp
  have hp_w : ((𝓡∂ 1).symm p.2).1 = p.2 := symm_half_val hp.2
  have hv1 : p.1 ∈ c₁.target := hp.1.1.1
  have hw : p.2 0 < B.δ := by simpa [CollarSide.chart, hp_w] using hp.1.1.2
  have hp_inv := S.chart_symm_val B (z₁ := z₁) (c₁ := c₁) hp.2 hw
  have h2 := hp.1.2
  simp only [intChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_symm,
    mem_preimage, mem_inter_iff] at h2
  have hτ_int : 0 < S.σ (p.2 0) ∧ S.σ (p.2 0) < B.L := by
    have h := h2.1.1
    change 0 < B.E ((S.chart B z₁ c₁).symm (J.symm p)).1 (Fin.last (n + k)) ∧
      B.E ((S.chart B z₁ c₁).symm (J.symm p)).1 (Fin.last (n + k)) < B.L at h
    rwa [hp_inv, S.col_tau] at h
  have hw0 : 0 < p.2 0 := S.pos_of_σ_int (p.2 0) (range_prod_half_nonneg hp.2) hτ_int.1 hτ_int.2
  have hu_src : (S.col (c₁.symm p.1, ⟨S.σ (p.2 0), S.σ_mem_Ioo _ hw0.le hw⟩)).1 ∈ c₂.source := by
    have h := h2.1.2; change ((S.chart B z₁ c₁).symm (J.symm p)).1 ∈ c₂.source at h; rwa [hp_inv] at h
  let IooOpen : Opens ℝ := ⟨Set.Ioo S.a S.b, isOpen_Ioo⟩
  let r₀ : IooOpen := ⟨S.σ (p.2 0), S.σ_mem_Ioo _ hw0.le hw⟩
  let g_r : EuclideanSpace ℝ (Fin 1) → IooOpen := fun v =>
    if hr : S.σ (v 0) ∈ Set.Ioo S.a S.b then ⟨S.σ (v 0), hr⟩ else r₀
  let φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    fun q =>
      let w := (snocVec n).symm (c₂ (S.col (c₁.symm q.1, g_r q.2)).1)
      (w.1, WithLp.toLp 2 fun _ : Fin 1 => Real.exp w.2)
  have h_c1s : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c₁.symm p.1 :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₁)).contMDiffAt
      (c₁.open_target.mem_nhds hv1)
  have h_r : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ g_r p.2 := by
    have hmem : S.σ (p.2 0) ∈ Set.Ioo S.a S.b := S.σ_mem_Ioo _ hw0.le hw
    refine contMDiffAt_opens_mk ?_
    have hproj : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun v : EuclideanSpace ℝ (Fin 1) => S.σ (v 0)) p.2 :=
      (S.σ_smooth.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).contMDiff.contMDiffAt
    exact hproj.congr_of_eventuallyEq (Filter.Eventually.mono
      ((isOpen_Ioo.preimage (S.σ_smooth.continuous.comp (EuclideanSpace.proj (0 : Fin 1)).continuous)).mem_nhds hmem)
      fun v hv => by
        have hv' : S.σ (v 0) ∈ Set.Ioo S.a S.b := hv
        change (if hr : S.σ (v 0) ∈ Set.Ioo S.a S.b then (⟨S.σ (v 0), hr⟩ : IooOpen) else r₀).1 = S.σ (v 0)
        rw [dif_pos hv'])
  have h_u : ContMDiffAt ((𝓡 n).prod (𝓡 1)) (𝓡 (n + 1)) ∞
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) => (S.col (c₁.symm q.1, g_r q.2)).1) p :=
    contMDiff_subtype_val.contMDiffAt.comp _ (S.col.contMDiff.contMDiffAt.comp _
      ((h_c1s.comp p contMDiff_fst.contMDiffAt).prodMk (h_r.comp p contMDiff_snd.contMDiffAt)))
  have h_c2 : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ c₂ (S.col (c₁.symm p.1, g_r p.2)).1 := by
    have hg : g_r p.2 = r₀ := by simp [g_r, r₀]
    rw [hg]
    exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc₂)).contMDiffAt
      (c₂.open_source.mem_nhds hu_src)
  have hcd_c2u : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) =>
      c₂ (S.col (c₁.symm q.1, g_r q.2)).1) p :=
    contDiffAt_of_contMDiffAt_prod (h_c2.comp p h_u)
  have hcd_φ : ContDiffAt ℝ ∞ φ p := (contDiffAt_toHalf_vec _).comp p hcd_c2u
  have heval : ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1),
      q.1 ∈ c₁.target → 0 < q.2 0 → q.2 0 < B.δ →
      (J ∘ ((S.chart B z₁ c₁).symm.trans (intChart B z₂ c₂)) ∘ J.symm) q = φ q := by
    intro q _ hq0 hqδ
    have hmem : S.σ (q.2 0) ∈ Set.Ioo S.a S.b := S.σ_mem_Ioo _ hq0.le hqδ
    have hq_inv : ((S.chart B z₁ c₁).symm (J.symm q)).1 = (S.col (c₁.symm q.1, g_r q.2)).1 := by
      rw [S.chart_symm_val B (mem_range_prod_half_of_pos hq0) hqδ]
      simp only [g_r, hmem, ↓reduceDIte]
    change ((𝓡 n).prod (𝓡∂ 1)) (intChart B z₂ c₂ ((S.chart B z₁ c₁).symm (J.symm q))) = φ q
    rw [intChart_apply_J, hq_inv]
  have hopen : IsOpen (c₁.target ×ˢ {u : EuclideanSpace ℝ (Fin 1) | 0 < u 0 ∧ u 0 < B.δ}) :=
    c₁.open_target.prod ((isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const))
  exact hcd_φ.contDiffWithinAt.congr_of_eventuallyEq
    (Filter.Eventually.mono (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hv1, hw0, hw⟩)) fun q hq => heval q hq.1 hq.2.1 hq.2.2)
    (heval p hv1 hw0 hw)

end ThetaBordism.Slab

end SlabManifold

end SymmetryPhysics.Topology.GeometricBordism.Theta
