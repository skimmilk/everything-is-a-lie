/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothArcGlue

/-!
# Smooth Interval Charts and Smooth Arcs on 1-Manifolds

Defines smooth open interval charts (`SmoothIntervalChart`) and smooth embedded open arcs
(`SmoothArc`) on boundaryless smooth 1-manifolds, proves chart existence avoiding any closed set
(`exists_smoothIntervalChart_avoiding`), smooth chart-transition positive-derivative lemma
(`chart_transition_smooth_deriv_pos`), exit-limit lemmas, and bounded-component coverage
(`chart_subset_range_of_bounded_component_smooth`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Helper equivalence for `ContMDiff` into an open submanifold `U : Opens M'`. -/
lemma contMDiff_to_opens_iff {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {k : WithTop ℕ∞} {U : Opens M'} {f : M → U} :
    ContMDiff I I' k f ↔ ContMDiff I I' k (Subtype.val ∘ f) :=
  forall_congr' fun _ ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).symm

/-- Canonical open interval `Ioo a b` bundled as an `Opens ℝ`. -/
def iooOpen (a b : ℝ) : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩

/-- A smooth open interval chart `(-1, 1) ≃ₘ^∞ carrier ⊆ M` on a 1-manifold `M`. -/
structure SmoothIntervalChart (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] where
  carrier : Opens M
  toDiffeomorph : Diffeomorph 𝓘(ℝ, ℝ) (𝓡 1) (iooOpen (-1) 1) carrier ∞

namespace SmoothIntervalChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]

/-- Forward evaluation `Ioo (-1) 1 → M`. -/
def val (V : SmoothIntervalChart M) (u : iooOpen (-1) 1) : M := (V.toDiffeomorph u).1

/-- Total extension of `V.val` to `ℝ` with default value `p₀`. -/
def extFun (V : SmoothIntervalChart M) (p₀ : M) (u : ℝ) : M :=
  open Classical in if hu : u ∈ Ioo (-1 : ℝ) 1 then V.val ⟨u, hu⟩ else p₀

/-- Total extension of `V.toDiffeomorph.symm` to `M`. -/
def symmExt (V : SmoothIntervalChart M) (w : M) : ℝ :=
  open Classical in if hw : w ∈ V.carrier then (V.toDiffeomorph.symm ⟨w, hw⟩).1 else 0

@[simp] lemma extFun_of_mem (V : SmoothIntervalChart M) (p₀ : M) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    V.extFun p₀ u = V.val ⟨u, hu⟩ := by unfold extFun; exact dif_pos hu

@[simp] lemma symmExt_of_mem (V : SmoothIntervalChart M) {w : M} (hw : w ∈ (V.carrier : Set M)) :
    V.symmExt w = (V.toDiffeomorph.symm ⟨w, hw⟩).1 := by unfold symmExt; exact dif_pos hw

lemma contMDiffAt_extFun (V : SmoothIntervalChart M) (p₀ : M) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (V.extFun p₀) u :=
  (contMDiffAt_subtype_iff (U := iooOpen (-1) 1) (x := ⟨u, hu⟩)).mp
    ((contMDiff_subtype_val.comp V.toDiffeomorph.contMDiff).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x : iooOpen (-1) 1 ↦ V.extFun_of_mem p₀ x.2))

lemma contMDiffAt_symmExt (V : SmoothIntervalChart M) {w : M} (hw : w ∈ (V.carrier : Set M)) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ V.symmExt w :=
  (contMDiffAt_subtype_iff (U := V.carrier) (f := V.symmExt) (x := ⟨w, hw⟩)).mp
    ((contMDiff_subtype_val.comp V.toDiffeomorph.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z : V.carrier ↦ V.symmExt_of_mem z.2))

/-- Flip orientation via `u ↦ -u`. -/
def flip (V : SmoothIntervalChart M) : SmoothIntervalChart M where
  carrier := V.carrier
  toDiffeomorph :=
    let negD : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (iooOpen (-1) 1) (iooOpen (-1) 1) ∞ :=
      { toFun := fun u ↦ ⟨-u.1, by linarith [u.2.2], by linarith [u.2.1]⟩
        invFun := fun u ↦ ⟨-u.1, by linarith [u.2.2], by linarith [u.2.1]⟩
        left_inv := fun _ ↦ Subtype.ext (neg_neg _)
        right_inv := fun _ ↦ Subtype.ext (neg_neg _)
        contMDiff_toFun := contMDiff_to_opens_iff.mpr (contDiff_neg.contMDiff.comp contMDiff_subtype_val)
        contMDiff_invFun := contMDiff_to_opens_iff.mpr (contDiff_neg.contMDiff.comp contMDiff_subtype_val) }
    negD.trans V.toDiffeomorph

lemma tendsto_ext (V : SmoothIntervalChart M) {l : Filter ℝ} {g : ℝ → ℝ}
    {u : iooOpen (-1) 1} (hg : Tendsto g l (𝓝 u.1)) (p₀ : M) :
    Tendsto (fun t ↦ V.extFun p₀ (g t)) l (𝓝 (V.val u)) := by
  have hF_on : ContinuousOn (V.extFun p₀) (Ioo (-1 : ℝ) 1) :=
    fun _ hx ↦ (V.contMDiffAt_extFun p₀ hx).continuousAt.continuousWithinAt
  have hcomp : Tendsto (V.extFun p₀ ∘ g) l (𝓝 (V.extFun p₀ u.1)) :=
    (hF_on.continuousAt (isOpen_Ioo.mem_nhds u.2)).tendsto.comp hg
  simpa only [V.extFun_of_mem p₀ u.2, Function.comp_def] using hcomp

end SmoothIntervalChart

/-- Around any point `q ∉ K` of a smooth 1-manifold `M` (where `K` is closed), there exists a
smooth open interval chart containing `q` and disjoint from `K`. -/
theorem exists_smoothIntervalChart_avoiding {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    {K : Set M} (hK : IsClosed K) {q : M} (hqK : q ∉ K) :
    ∃ V : SmoothIntervalChart M, q ∈ (V.carrier : Set M) ∧ Disjoint (V.carrier : Set M) K := by
  let c := chartAt (EuclideanSpace ℝ (Fin 1)) q
  let O : Set M := c.source ∩ Kᶜ
  have hOo : IsOpen O := c.open_source.inter hK.isOpen_compl
  have hqO : q ∈ O := ⟨mem_chart_source _ q, hqK⟩
  have himg_open : IsOpen (c '' O) := by
    have heq : c '' O = c.target ∩ c.symm ⁻¹' O := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨c.map_source hw.1, by simp [c.left_inv hw.1, hw]⟩
      · rintro ⟨hy, hsy⟩; exact ⟨c.symm y, hsy, c.right_inv hy⟩
    rw [heq]; exact c.continuousOn_invFun.isOpen_inter_preimage c.open_target hOo
  let toE1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ s)
  have htoE1_cont : Continuous toE1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have htoE1_diff : ContDiff ℝ ∞ toE1 := (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  let x₀ : ℝ := (c q) 0
  have hx₀_eq : toE1 x₀ = c q := by ext i; rw [Subsingleton.elim i 0]
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (himg_open.preimage htoE1_cont) x₀ ⟨q, hqO, hx₀_eq.symm⟩
  let emb : ℝ → M := fun u ↦ c.symm (toE1 (x₀ + δ * u))
  have hmem_ball : ∀ u ∈ Ioo (-1 : ℝ) 1, x₀ + δ * u ∈ Metric.ball x₀ δ := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδpos]
    have : |u| < 1 := abs_lt.mpr hu; nlinarith
  have hemb_memO : ∀ u ∈ Ioo (-1 : ℝ) 1, emb u ∈ O := fun u hu ↦ by
    obtain ⟨w, hwO, hwc⟩ := hball (hmem_ball u hu)
    have : emb u = w := by simp only [emb, ← hwc, c.left_inv hwO.1]
    exact this ▸ hwO
  have hemb_tgt : ∀ u ∈ Ioo (-1 : ℝ) 1, toE1 (x₀ + δ * u) ∈ c.target := fun u hu ↦ by
    obtain ⟨w, hwO, hwc⟩ := hball (hmem_ball u hu); exact hwc ▸ c.map_source hwO.1
  let Vcar : Set M := emb '' Ioo (-1 : ℝ) 1
  have hVcar_eq : Vcar = O ∩ c ⁻¹' {y | |y 0 - x₀| < δ} := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hemb_memO u hu, ?_⟩
      simp only [mem_preimage, mem_ofPred_eq, emb, c.right_inv (hemb_tgt u hu), toE1,
        add_sub_cancel_left, abs_mul, abs_of_pos hδpos]
      have : |u| < 1 := abs_lt.mpr hu; nlinarith
    · rintro ⟨hwO, hdist⟩
      have hu : ((c w) 0 - x₀) / δ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (by
        rw [abs_div, abs_of_pos hδpos]; exact (div_lt_one hδpos).mpr hdist)
      refine ⟨((c w) 0 - x₀) / δ, hu, ?_⟩
      have hval : toE1 (x₀ + δ * (((c w) 0 - x₀) / δ)) = c w := by
        ext i; rw [Subsingleton.elim i 0]; simp [toE1, mul_div_cancel₀ _ hδpos.ne']
      simp only [emb, hval, c.left_inv hwO.1]
  have hVcar_open : IsOpen Vcar := by
    rw [hVcar_eq]
    have h1 : IsOpen {y : EuclideanSpace ℝ (Fin 1) | |y 0 - x₀| < δ} :=
      isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const)) continuous_const
    have h2 := c.continuousOn_toFun.isOpen_inter_preimage c.open_source h1
    have heq : O ∩ c ⁻¹' {y | |y 0 - x₀| < δ} = (c.source ∩ c ⁻¹' {y | |y 0 - x₀| < δ}) ∩ Kᶜ := by
      ext w; simp [O, and_right_comm]
    rw [heq]; exact h2.inter hK.isOpen_compl
  let Vopen : Opens M := ⟨Vcar, hVcar_open⟩
  have hmem_Vopen : ∀ {w : M}, w ∈ (Vopen : Set M) → w ∈ O ∧ |(c w) 0 - x₀| < δ := fun {w} hw ↦ by
    change w ∈ Vcar at hw; rwa [hVcar_eq] at hw
  have hc_mem : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ M := IsManifold.subset_maximalAtlas (chart_mem_atlas _ q)
  let V : SmoothIntervalChart M :=
    { carrier := Vopen
      toDiffeomorph :=
        { toFun := fun u ↦ ⟨emb u.1, ⟨u.1, u.2, rfl⟩⟩
          invFun := fun w ↦ ⟨((c w.1) 0 - x₀) / δ, abs_lt.mp (by
            rw [abs_div, abs_of_pos hδpos]; exact (div_lt_one hδpos).mpr (hmem_Vopen w.2).2)⟩
          left_inv := fun u ↦ Subtype.ext (by
            simp only [emb, c.right_inv (hemb_tgt u.1 u.2), toE1, WithLp.ofLp_toLp,
              add_sub_cancel_left, mul_div_cancel_left₀ _ hδpos.ne'])
          right_inv := fun w ↦ Subtype.ext (by
            have hval : toE1 (x₀ + δ * (((c w.1) 0 - x₀) / δ)) = c w.1 := by
              ext i; rw [Subsingleton.elim i 0]; simp [toE1, mul_div_cancel₀ _ hδpos.ne']
            simp only [emb, hval, c.left_inv (hmem_Vopen w.2).1.1])
          contMDiff_toFun := contMDiff_to_opens_iff.mpr fun u ↦ by
            have hcsymm : ContMDiffAt (𝓡 1) (𝓡 1) ∞ c.symm (toE1 (x₀ + δ * u.1)) :=
              (contMDiffOn_symm_of_mem_maximalAtlas hc_mem).contMDiffAt (c.open_target.mem_nhds (hemb_tgt u.1 u.2))
            have haff : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s : ℝ ↦ toE1 (x₀ + δ * s)) u.1 :=
              (htoE1_diff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contMDiff.contMDiffAt
            exact ((contMDiffAt_subtype_iff (U := iooOpen (-1) 1) (x := u)).mpr (hcsymm.comp u.1 haff)).contMDiffWithinAt
          contMDiff_invFun := contMDiff_to_opens_iff.mpr fun w ↦ by
            have hc_at : ContMDiffAt (𝓡 1) (𝓡 1) ∞ c w.1 :=
              (contMDiffOn_of_mem_maximalAtlas hc_mem).contMDiffAt (c.open_source.mem_nhds (hmem_Vopen w.2).1.1)
            have hlin : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - x₀) / δ) (c w.1) :=
              ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.sub contDiff_const).div_const δ)).contMDiff.contMDiffAt
            exact ((contMDiffAt_subtype_iff (U := Vopen) (x := w)).mpr (hlin.comp w.1 hc_at)).contMDiffWithinAt } }
  refine ⟨V, ?_, Set.disjoint_left.mpr fun w hw hwK ↦ (hmem_Vopen hw).1.2 hwK⟩
  change q ∈ Vcar; rw [hVcar_eq]; exact ⟨hqO, by simp [x₀, hδpos]⟩

/-- A smooth embedded open arc `γ : (-1/2, T) ≃ₘ^∞ carrier ⊆ M` anchored on an initial chart `V₀`. -/
structure SmoothArc {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] (V₀ : SmoothIntervalChart M) where
  T : ℝ
  hT : (1 / 2 : ℝ) < T
  carrier : Opens M
  toDiffeomorph : Diffeomorph 𝓘(ℝ, ℝ) (𝓡 1) (iooOpen (-1 / 2) T) carrier ∞
  agree_V₀ : ∀ (t : ℝ) (ht : t ∈ Ioo (-1 / 2 : ℝ) (1 / 2)),
    (toDiffeomorph ⟨t, ht.1, ht.2.trans hT⟩).1 =
    V₀.val ⟨t, by linarith [ht.1], by linarith [ht.2]⟩
  covers_right_V₀ : ∀ (u : ℝ) (hu : u ∈ Ioo (-1 / 2 : ℝ) 1),
    V₀.val ⟨u, by linarith [hu.1], hu.2⟩ ∈ (carrier : Set M)

namespace SmoothArc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
  {V₀ : SmoothIntervalChart M}

/-- Forward evaluation `Ioo (-1/2) T → M`. -/
def val (γ : SmoothArc V₀) (t : iooOpen (-1 / 2) γ.T) : M := (γ.toDiffeomorph t).1

/-- Total extension of `γ.val` to `ℝ` with default value `p₀`. -/
def extFun (γ : SmoothArc V₀) (p₀ : M) (t : ℝ) : M :=
  open Classical in if ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T then γ.val ⟨t, ht⟩ else p₀

/-- Total extension of `γ.toDiffeomorph.symm` to `M`. -/
def symmExt (γ : SmoothArc V₀) (w : M) : ℝ :=
  open Classical in if hw : w ∈ γ.carrier then (γ.toDiffeomorph.symm ⟨w, hw⟩).1 else 0

@[simp] lemma extFun_of_mem (γ : SmoothArc V₀) (p₀ : M) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T) :
    γ.extFun p₀ t = γ.val ⟨t, ht⟩ := by unfold extFun; exact dif_pos ht

@[simp] lemma symmExt_of_mem (γ : SmoothArc V₀) {w : M} (hw : w ∈ (γ.carrier : Set M)) :
    γ.symmExt w = (γ.toDiffeomorph.symm ⟨w, hw⟩).1 := by unfold symmExt; exact dif_pos hw

lemma contMDiffAt_extFun (γ : SmoothArc V₀) (p₀ : M) {t : ℝ} (ht : t ∈ Ioo (-1 / 2 : ℝ) γ.T) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (γ.extFun p₀) t :=
  (contMDiffAt_subtype_iff (U := iooOpen (-1 / 2) γ.T) (x := ⟨t, ht⟩)).mp
    ((contMDiff_subtype_val.comp γ.toDiffeomorph.contMDiff).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s : iooOpen (-1 / 2) γ.T ↦ γ.extFun_of_mem p₀ s.2))

lemma contMDiffAt_symmExt (γ : SmoothArc V₀) {w : M} (hw : w ∈ (γ.carrier : Set M)) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ γ.symmExt w :=
  (contMDiffAt_subtype_iff (U := γ.carrier) (f := γ.symmExt) (x := ⟨w, hw⟩)).mp
    ((contMDiff_subtype_val.comp γ.toDiffeomorph.symm.contMDiff).contMDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z : γ.carrier ↦ γ.symmExt_of_mem z.2))

lemma continuousOn_extFun (γ : SmoothArc V₀) (p₀ : M) :
    ContinuousOn (γ.extFun p₀) (Ioo (-1 / 2 : ℝ) γ.T) :=
  fun _ ht ↦ (γ.contMDiffAt_extFun p₀ ht).continuousAt.continuousWithinAt

/-- Initial smooth arc `γ₀ : (-1/2, 1) → V₀((-1/2, 1))` from `V₀`. -/
def initial (V₀ : SmoothIntervalChart M) : SmoothArc V₀ :=
  let sub : Opens (iooOpen (-1) 1) := ⟨{u | (-1 / 2 : ℝ) < u.1}, isOpen_lt continuous_const continuous_subtype_val⟩
  let car : Opens M := ⟨Subtype.val '' (V₀.toDiffeomorph '' (sub : Set _)),
    V₀.carrier.isOpen.isOpenMap_subtype_val _ (V₀.toDiffeomorph.toHomeomorph.isOpenMap _ sub.isOpen)⟩
  have hle : car ≤ V₀.carrier := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2
  { T := 1, hT := by norm_num, carrier := car
    toDiffeomorph :=
      { toFun := fun t ↦ ⟨V₀.val ⟨t.1, by linarith [t.2.1], t.2.2⟩,
          ⟨V₀.toDiffeomorph ⟨t.1, by linarith [t.2.1], t.2.2⟩,
            ⟨⟨t.1, by linarith [t.2.1], t.2.2⟩, t.2.1, rfl⟩, rfl⟩⟩
        invFun := fun w ↦
          have hwV : w.1 ∈ V₀.carrier := hle w.2
          have hgt : (-1 / 2 : ℝ) < (V₀.toDiffeomorph.symm ⟨w.1, hwV⟩).1 := by
            rcases w.2 with ⟨v, ⟨u, (hu : (-1 / 2 : ℝ) < u.1), rfl⟩, hEq⟩
            have hv : (⟨w.1, hwV⟩ : V₀.carrier) = V₀.toDiffeomorph u := Subtype.ext hEq.symm
            simpa [hv] using hu
          ⟨(V₀.toDiffeomorph.symm ⟨w.1, hwV⟩).1, hgt, (V₀.toDiffeomorph.symm ⟨w.1, hwV⟩).2.2⟩
        left_inv := fun t ↦ Subtype.ext (by
          change (V₀.toDiffeomorph.symm (V₀.toDiffeomorph ⟨t.1, _⟩)).1 = t.1; simp)
        right_inv := fun w ↦ Subtype.ext (by
          change (V₀.toDiffeomorph (V₀.toDiffeomorph.symm ⟨w.1, hle w.2⟩)).1 = w.1; simp)
        contMDiff_toFun := contMDiff_to_opens_iff.mpr <|
          (contMDiff_subtype_val (U := V₀.carrier)).comp (V₀.toDiffeomorph.contMDiff.comp
            (contMDiff_inclusion (U := iooOpen (-1 / 2) 1) (V := iooOpen (-1) 1)
              fun _ hs ↦ ⟨by linarith [hs.1], hs.2⟩))
        contMDiff_invFun := contMDiff_to_opens_iff.mpr <|
          (contMDiff_subtype_val (U := iooOpen (-1) 1)).comp
            (V₀.toDiffeomorph.symm.contMDiff.comp (contMDiff_inclusion hle)) }
    agree_V₀ := fun _ _ ↦ rfl
    covers_right_V₀ := fun u hu ↦
      ⟨V₀.toDiffeomorph ⟨u, by linarith [hu.1], hu.2⟩, ⟨⟨u, by linarith [hu.1], hu.2⟩, hu.1, rfl⟩, rfl⟩ }

/-- Smoothness and positive derivative of a strictly increasing chart transition `g = V⁻¹ ∘ γ` on `(a, b)`. -/
lemma chart_transition_smooth_deriv_pos (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ γ.T)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.val ⟨t, ha.trans_lt ht.1, ht.2.trans_le hb⟩ ∈ (V.carrier : Set M))
    {g : ℝ → ℝ}
    (hg : ∀ t (ht : t ∈ Ioo a b), g t = (V.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans_lt ht.1, ht.2.trans_le hb⟩, hIoo t ht⟩).1)
    (hmono : StrictMonoOn g (Ioo a b)) :
    ContDiffOn ℝ ∞ g (Ioo a b) ∧ ∀ t ∈ Ioo a b, 0 < deriv g t := by
  have hg_diff : ContDiffOn ℝ ∞ g (Ioo a b) := fun t ht ↦ by
    have ht_dom : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    let p₀ := γ.val ⟨t, ht_dom⟩
    have hV_at : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ V.symmExt (γ.extFun p₀ t) := by
      rw [γ.extFun_of_mem p₀ ht_dom]; exact V.contMDiffAt_symmExt (hIoo t ht)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (V.symmExt ∘ γ.extFun p₀) t :=
      hV_at.comp t (γ.contMDiffAt_extFun p₀ ht_dom)
    have hcd : ContDiffAt ℝ ∞ g t := (contMDiffAt_iff_contDiffAt.mp hcomp).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_dom : s ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
      rw [Function.comp_apply, γ.extFun_of_mem p₀ hs_dom, V.symmExt_of_mem (hIoo s hs)]
      exact hg s hs)
    exact hcd.contDiffWithinAt
  refine ⟨hg_diff, fun t ht ↦ ?_⟩
  have hnonneg : 0 ≤ deriv g t := by
    have hdg : DifferentiableAt ℝ g t := (hg_diff.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hlim : Tendsto (slope g t) (𝓝[>] t) (𝓝 (deriv g t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdg.hasDerivAt).mono_left
        (nhdsWithin_mono t fun s (hs : t < s) ↦ hs.ne')
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono ht ⟨ht.1.trans hs.1, hs.2⟩ hs.1).le) (sub_nonneg.mpr hs.1.le)
  have hne : deriv g t ≠ 0 := by
    have ht_dom : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    let u := V.toDiffeomorph.symm ⟨γ.val ⟨t, ht_dom⟩, hIoo t ht⟩
    have hgt : g t = u.1 := hg t ht
    have hVu : V.val u = γ.val ⟨t, ht_dom⟩ := congrArg Subtype.val (V.toDiffeomorph.apply_symm_apply _)
    have hVu_mem : V.val u ∈ (γ.carrier : Set M) := by rw [hVu]; exact (γ.toDiffeomorph _).2
    have hγ_at : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ γ.symmExt (V.extFun (V.val u) (g t)) := by
      rw [hgt, V.extFun_of_mem _ u.2]; exact γ.contMDiffAt_symmExt hVu_mem
    have hpsi : DifferentiableAt ℝ (γ.symmExt ∘ V.extFun (V.val u)) (g t) :=
      (contMDiffAt_iff_contDiffAt.mp (hγ_at.comp (g t) (hgt ▸ V.contMDiffAt_extFun (V.val u) u.2))).differentiableAt (by simp)
    have hdg : DifferentiableAt ℝ g t := (hg_diff.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hcomp_id : (γ.symmExt ∘ V.extFun (V.val u)) ∘ g =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs_dom : s ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩
      have hgs_mem : g s ∈ Ioo (-1 : ℝ) 1 := by rw [hg s hs]; exact (V.toDiffeomorph.symm _).2
      have hVgs : V.extFun (V.val u) (g s) = γ.val ⟨s, hs_dom⟩ := by
        rw [V.extFun_of_mem _ hgs_mem]
        rw [show (⟨g s, hgs_mem⟩ : iooOpen (-1) 1) = V.toDiffeomorph.symm ⟨γ.val ⟨s, hs_dom⟩, hIoo s hs⟩ from
          Subtype.ext (hg s hs)]
        exact congrArg Subtype.val (V.toDiffeomorph.apply_symm_apply _)
      rw [Function.comp_apply, Function.comp_apply, hVgs,
        γ.symmExt_of_mem (w := γ.val ⟨s, hs_dom⟩) (γ.toDiffeomorph ⟨s, hs_dom⟩).2, id_eq]
      exact congrArg Subtype.val (γ.toDiffeomorph.left_inv ⟨s, hs_dom⟩)
    have h1 := (hpsi.hasDerivAt.comp t hdg.hasDerivAt).congr_of_eventuallyEq hcomp_id.symm
    have heq1 : deriv (γ.symmExt ∘ V.extFun (V.val u)) (g t) * deriv g t = 1 := by
      rw [← h1.deriv]; exact deriv_id t
    intro h0; rw [h0, mul_zero] at heq1; exact zero_ne_one heq1
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Exit limit at the left endpoint of a chart interval inside `γ`. -/
lemma sInf_eq_neg_one_of_exit_smooth [T2Space M] (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {a b : ℝ} (ha : -1 / 2 < a) (hab : a < b) (hbT : b ≤ γ.T)
    (haV : γ.val ⟨a, ha, hab.trans_le hbT⟩ ∉ (V.carrier : Set M))
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.val ⟨t, ha.trans ht.1, ht.2.trans_le hbT⟩ ∈ (V.carrier : Set M))
    {g : ℝ → ℝ} (hg : ∀ t (ht : t ∈ Ioo a b),
      g t = (V.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans ht.1, ht.2.trans_le hbT⟩, hIoo t ht⟩).1)
    (hmono : StrictMonoOn g (Ioo a b)) : sInf (g '' Ioo a b) = -1 := by
  have hrange : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.toDiffeomorph.symm _).2
  have hbddB : BddBelow (g '' Ioo a b) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hge : -1 ≤ sInf (g '' Ioo a b) := le_csInf ⟨_, ⟨_, hmid, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le)
  have hlt1 : sInf (g '' Ioo a b) < 1 := (csInf_le hbddB ⟨_, hmid, rfl⟩).trans_lt (hrange _ hmid).2
  by_contra hne
  let m : iooOpen (-1) 1 := ⟨sInf (g '' Ioo a b), lt_of_le_of_ne hge (Ne.symm hne), hlt1⟩
  let p₀ := γ.val ⟨a, ha, hab.trans_le hbT⟩
  have ht1 : Tendsto (γ.extFun p₀) (𝓝[>] a) (𝓝 (V.val m)) :=
    (V.tendsto_ext (tendsto_sInf_nhdsGT' hab hmono hbddB) p₀).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      have htIoo : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans ht.1, ht.2.trans_le hbT⟩
      rw [V.extFun_of_mem p₀ (hrange t ht), γ.extFun_of_mem p₀ htIoo]
      rw [show (⟨g t, hrange t ht⟩ : iooOpen (-1) 1) = V.toDiffeomorph.symm ⟨γ.val ⟨t, htIoo⟩, hIoo t ht⟩ from
        Subtype.ext (hg t ht)]
      exact congrArg Subtype.val (V.toDiffeomorph.apply_symm_apply _))
  have haIoo : a ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha, hab.trans_le hbT⟩
  have ht2 : Tendsto (γ.extFun p₀) (𝓝[>] a) (𝓝 (γ.val ⟨a, haIoo⟩)) := by
    have h := (γ.continuousOn_extFun p₀ a haIoo).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hab) fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_le hbT⟩))
    rwa [γ.extFun_of_mem p₀ haIoo] at h
  exact haV ((tendsto_nhds_unique ht2 ht1) ▸ (V.toDiffeomorph m).2)

/-- Exit limit at the right endpoint of a chart interval inside `γ`. -/
lemma sSup_eq_one_of_exit_smooth [T2Space M] (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {a b : ℝ} (ha : -1 / 2 < a) (hab : a < b) (hbT : b < γ.T)
    (hbV : γ.val ⟨b, ha.trans hab, hbT⟩ ∉ (V.carrier : Set M))
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.val ⟨t, ha.trans ht.1, ht.2.trans hbT⟩ ∈ (V.carrier : Set M))
    {g : ℝ → ℝ} (hg : ∀ t (ht : t ∈ Ioo a b),
      g t = (V.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans ht.1, ht.2.trans hbT⟩, hIoo t ht⟩).1)
    (hmono : StrictMonoOn g (Ioo a b)) : sSup (g '' Ioo a b) = 1 := by
  have hrange : ∀ t ∈ Ioo a b, g t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg t ht]; exact (V.toDiffeomorph.symm _).2
  have hbddA : BddAbove (g '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le⟩
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hle1 : sSup (g '' Ioo a b) ≤ 1 := csSup_le ⟨_, ⟨_, hmid, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le)
  have hgt : -1 < sSup (g '' Ioo a b) := (hrange _ hmid).1.trans_le (le_csSup hbddA ⟨_, hmid, rfl⟩)
  by_contra hne
  let Mpt : iooOpen (-1) 1 := ⟨sSup (g '' Ioo a b), hgt, lt_of_le_of_ne hle1 hne⟩
  let p₀ := γ.val ⟨b, ha.trans hab, hbT⟩
  have ht1 : Tendsto (γ.extFun p₀) (𝓝[<] b) (𝓝 (V.val Mpt)) :=
    (V.tendsto_ext (tendsto_sSup_nhdsLT' hab hmono hbddA) p₀).congr' (by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have htIoo : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans ht.1, ht.2.trans hbT⟩
      rw [V.extFun_of_mem p₀ (hrange t ht), γ.extFun_of_mem p₀ htIoo]
      rw [show (⟨g t, hrange t ht⟩ : iooOpen (-1) 1) = V.toDiffeomorph.symm ⟨γ.val ⟨t, htIoo⟩, hIoo t ht⟩ from
        Subtype.ext (hg t ht)]
      exact congrArg Subtype.val (V.toDiffeomorph.apply_symm_apply _))
  have hbIoo : b ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans hab, hbT⟩
  have ht2 : Tendsto (γ.extFun p₀) (𝓝[<] b) (𝓝 (γ.val ⟨b, hbIoo⟩)) := by
    have h := (γ.continuousOn_extFun p₀ b hbIoo).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hbT⟩))
    rwa [γ.extFun_of_mem p₀ hbIoo] at h
  exact hbV ((tendsto_nhds_unique ht2 ht1) ▸ (V.toDiffeomorph Mpt).2)

/-- Continuity and injectivity of `V.symmExt ∘ γ.extFun` on any subinterval `(a, b)` mapped into `V`. -/
lemma chart_coord_continuousOn_injOn (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {a b : ℝ} (ha : -1 / 2 ≤ a) (hb : b ≤ γ.T)
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.val ⟨t, ha.trans_lt ht.1, ht.2.trans_le hb⟩ ∈ (V.carrier : Set M))
    (p₀ : M) :
    ContinuousOn (V.symmExt ∘ γ.extFun p₀) (Ioo a b) ∧ InjOn (V.symmExt ∘ γ.extFun p₀) (Ioo a b) := by
  refine ⟨fun t ht ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · have ht_dom : t ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
    have hV_at : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ V.symmExt (γ.extFun p₀ t) := by
      rw [γ.extFun_of_mem p₀ ht_dom]; exact V.contMDiffAt_symmExt (hIoo t ht)
    exact (hV_at.comp t (γ.contMDiffAt_extFun p₀ ht_dom)).continuousAt.continuousWithinAt
  · have hx_dom : x ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
    have hy_dom : y ∈ Ioo (-1 / 2 : ℝ) γ.T := ⟨ha.trans_lt hy.1, hy.2.trans_le hb⟩
    simp only [Function.comp_apply, γ.extFun_of_mem p₀ hx_dom, γ.extFun_of_mem p₀ hy_dom,
      V.symmExt_of_mem (hIoo x hx), V.symmExt_of_mem (hIoo y hy)] at hxy
    have h1 := congrArg (fun u : iooOpen (-1) 1 ↦ V.val u) (Subtype.ext hxy)
    have h2 : γ.val ⟨x, hx_dom⟩ = γ.val ⟨y, hy_dom⟩ := by simpa [SmoothIntervalChart.val] using h1
    exact congrArg Subtype.val (γ.toDiffeomorph.injective (Subtype.ext h2))

/-- If `γ` enters `V` at `a` and exits `V` at `b < γ.T`, then `γ((a, b))` covers all of `V`. -/
lemma chart_subset_range_of_bounded_component_smooth [T2Space M]
    (γ : SmoothArc V₀) (V : SmoothIntervalChart M)
    {a b : ℝ} (ha : -1 / 2 < a) (hab : a < b) (hbT : b < γ.T)
    (haV : γ.val ⟨a, ha, hab.trans hbT⟩ ∉ (V.carrier : Set M))
    (hbV : γ.val ⟨b, ha.trans hab, hbT⟩ ∉ (V.carrier : Set M))
    (hIoo : ∀ t (ht : t ∈ Ioo a b), γ.val ⟨t, ha.trans ht.1, ht.2.trans hbT⟩ ∈ (V.carrier : Set M)) :
    (V.carrier : Set M) ⊆ γ.val '' {t | t.1 ∈ Ioo a b} := by
  let p₀ := γ.val ⟨a, ha, hab.trans hbT⟩
  let g := V.symmExt ∘ γ.extFun p₀
  obtain ⟨hg_cont, hg_inj⟩ := chart_coord_continuousOn_injOn γ V ha.le hbT.le hIoo p₀
  have hg_eq : ∀ t (ht : t ∈ Ioo a b),
      g t = (V.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans ht.1, ht.2.trans hbT⟩, hIoo t ht⟩).1 := fun t ht ↦ by
    dsimp only [g]
    rw [Function.comp_apply, γ.extFun_of_mem p₀ ⟨ha.trans ht.1, ht.2.trans hbT⟩, V.symmExt_of_mem (hIoo t ht)]
  have hmono_case : ∀ (V' : SmoothIntervalChart M) (hVeq : V'.carrier = V.carrier)
      (g' : ℝ → ℝ)
      (hg' : ∀ t (ht : t ∈ Ioo a b), g' t = (V'.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans ht.1, ht.2.trans hbT⟩, hVeq.symm ▸ hIoo t ht⟩).1)
      (hg'_cont : ContinuousOn g' (Ioo a b)) (hmono : StrictMonoOn g' (Ioo a b)),
      (V'.carrier : Set M) ⊆ γ.val '' {t | t.1 ∈ Ioo a b} := fun V' hVeq g' hg' hg'_cont hmono ↦ by
    have hrange : ∀ t ∈ Ioo a b, g' t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by rw [hg' t ht]; exact (V'.toDiffeomorph.symm _).2
    have hbddA : BddAbove (g' '' Ioo a b) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).2.le⟩
    have hbddB : BddBelow (g' '' Ioo a b) := ⟨-1, by rintro _ ⟨t, ht, rfl⟩; exact (hrange t ht).1.le⟩
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have hInf := sInf_eq_neg_one_of_exit_smooth γ V' ha hab hbT.le (hVeq.symm ▸ haV)
      (fun t ht ↦ hVeq.symm ▸ hIoo t ht) hg' hmono
    have hSup := sSup_eq_one_of_exit_smooth γ V' ha hab hbT (hVeq.symm ▸ hbV)
      (fun t ht ↦ hVeq.symm ▸ hIoo t ht) hg' hmono
    intro w hw
    let u := V'.toDiffeomorph.symm ⟨w, hw⟩
    obtain ⟨_, ⟨t₁, ht₁, rfl⟩, h1⟩ := (csInf_lt_iff hbddB ⟨_, ⟨_, hmid, rfl⟩⟩).mp (by rw [hInf]; exact u.2.1)
    obtain ⟨_, ⟨t₂, ht₂, rfl⟩, h2⟩ := (lt_csSup_iff hbddA ⟨_, ⟨_, hmid, rfl⟩⟩).mp (by rw [hSup]; exact u.2.2)
    have ht12 : t₁ ≤ t₂ := le_of_not_gt fun hgt ↦ not_le_of_gt (h1.trans h2) (hmono ht₂ ht₁ hgt).le
    have hsub : Icc t₁ t₂ ⊆ Ioo a b := fun t ⟨h1', h2'⟩ ↦ ⟨ht₁.1.trans_le h1', h2'.trans_lt ht₂.2⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc ht12 (hg'_cont.mono hsub) ⟨h1.le, h2.le⟩
    have htIoo := hsub ht
    refine ⟨⟨t, ha.trans htIoo.1, htIoo.2.trans hbT⟩, htIoo, ?_⟩
    have hval := congrArg (fun z : iooOpen (-1) 1 ↦ V'.val z)
      (Subtype.ext ((hg' t htIoo).symm.trans hgt) :
        V'.toDiffeomorph.symm ⟨γ.val ⟨t, ha.trans htIoo.1, htIoo.2.trans hbT⟩, hVeq.symm ▸ hIoo t htIoo⟩ = u)
    simpa [u, SmoothIntervalChart.val] using hval
  rcases strictMonoOn_or_strictAntiOn_Ioo' hg_cont hg_inj with hmono | hanti
  · exact hmono_case V rfl g hg_eq hg_cont hmono
  · exact hmono_case V.flip rfl (-g)
      (fun t ht ↦ by simp only [Pi.neg_apply, hg_eq t ht, SmoothIntervalChart.flip]; rfl)
      hg_cont.neg (fun x hx y hy hxy ↦ neg_lt_neg (hanti hx hy hxy))

end SmoothArc

end SymmetryPhysics.Topology.GeometricBordism
