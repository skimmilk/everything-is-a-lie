/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.NormalBundleWhitney
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomDiskExpansion

/-!
# Local Bundle Charts, `MO(k, N)` Excision Lift, and Tubular Sphere Homeomorphism

Geometric infrastructure for evaluating Pontryagin–Thom collapse maps on `[S^{n+k}]`:

1. **Local product-box bundle chart (`exists_localBundleChartNM`):** constructs local product-box
   coordinates `(Fin n → ℝ) × (Fin k → ℝ) → W` into any open neighborhood `W` of the zero section
   of a rank-`k` vector bundle `E → M` over an `n`-manifold `M`, preserving nonvanishing of both
   base local orientation classes and the fiber Thom class.
2. **Open-set excision lift on `MO(k, N)` (`exists_moZeroCompl_lift`):** lifts every class on
   `(E(γ_k), E(γ_k) \ 0)` to `H^m(MO(k, N), (zeroSection k N)ᶜ; 𝔽₂)` restricting to
   `thomSpaceRelCohomologyEquiv.symm` on `(MO, {moBase})` and to `diskBundleRelEquiv` on
   `(D(γ_k), D(γ_k) \ 0)`.
3. **Pontryagin–Thom sphere collapse and tubular homeomorphism (`ptSphereCollapse`,
   `tubularSphereHomeo`, `ptThomEquiv`):** identifies the tubular neighborhood `U_T ⊆ S^{n+k}`
   with the open unit disk bundle of `NormalPullback`, yielding the excision equivalence
   `ptThomEquiv : H^m(E_ν, E_ν \ 0; 𝔽₂) ≃ₗ H^m(S^{n+k}, (iEuc(e(M)))ᶜ; 𝔽₂)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function Matrix
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Classical

namespace SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval

open SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Kunneth
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.NormalBundleWhitney
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tubular

/-! ### 1. Local Product-Box Bundle Chart for Base Dimension `n` and Fiber Rank `k` -/

private lemma openBox_subset_ball_half_nm {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    openBox (fun i => x₀.ofLp i - ε / (2 * ((d : ℝ) + 1)))
      (fun i => x₀.ofLp i + ε / (2 * ((d : ℝ) + 1))) ⊆ Metric.ball x₀ ε := by
  set r := ε / (2 * ((d : ℝ) + 1))
  have hr : 0 < r := div_pos hε (by positivity)
  have hrε : ((d : ℝ) + 1) * r < ε := by
    have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    dsimp only [r]; field_simp [hpos.ne']; linarith
  intro y hy; rw [Metric.mem_ball, dist_eq_norm]
  have hsq : ‖y - x₀‖ ^ 2 < ε ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖(y - x₀).ofLp i‖ ^ 2) ≤ (d : ℝ) * r ^ 2 :=
      (Finset.sum_le_sum fun i _ => by
        have hlt : ‖(y - x₀).ofLp i‖ < r := by
          simpa [PiLp.sub_apply, Real.norm_eq_abs] using
            abs_lt.mpr ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
        exact sq_le_sq' (by linarith [norm_nonneg ((y - x₀).ofLp i)]) hlt.le).trans (by simp)
    have h1 : (d : ℝ) * r ^ 2 < ((d : ℝ) + 1) ^ 2 * r ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_pos_of_pos hr)
    have hpos : 0 < ((d : ℝ) + 1) * r := by positivity
    nlinarith [sq_nonneg (((d : ℝ) + 1) * r - ε)]
  nlinarith [norm_nonneg (y - x₀)]

private lemma openBoxHomeoFin_symm_zero_nm {d : ℕ} {r : ℝ} (hr : 0 < r)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((openBoxHomeoFin (fun i : Fin d => show x₀.ofLp i - r < x₀.ofLp i + r by linarith)).symm 0).1 = x₀ := by
  let e := openBoxHomeoFin (fun i : Fin d => show x₀.ofLp i - r < x₀.ofLp i + r by linarith)
  have hc : e ⟨x₀, fun _ => ⟨by linarith, by linarith⟩⟩ = 0 := by
    funext i
    change ((2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r))) / ((x₀.ofLp i + r) - (x₀.ofLp i - r))) /
      (1 - abs ((2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r))) / ((x₀.ofLp i + r) - (x₀.ofLp i - r)))) = 0
    rw [show 2 * x₀.ofLp i - ((x₀.ofLp i - r) + (x₀.ofLp i + r)) = 0 by ring, zero_div, zero_div]
  exact congrArg Subtype.val (e.injective ((e.apply_symm_apply 0).trans hc.symm))

private lemma exists_localChartBoxNM {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) {V : Set M} (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ (ψ₁ : C(Fin d → ℝ, M)) (_hV : ∀ u, ψ₁ u ∈ V) (h0 : ∀ u, ψ₁ u = x ↔ u = 0),
      ∀ α : topRelCohomology M ({x}ᶜ : Set M) d, α ≠ 0 →
        topRelCohomologyMap (A := finNonzero d) (B := ({x}ᶜ : Set M)) ψ₁
          (fun u hu h => hu ((h0 u).mp h)) d α ≠ 0 := by
  let ch := chartAt (EuclideanSpace ℝ (Fin d)) x
  let V' : Set M := V ∩ ch.source
  have hchV : IsOpen (ch '' V') := ch.isOpen_image_of_subset_source (hV.inter ch.open_source) Set.inter_subset_right
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hchV (ch x) ⟨x, ⟨hxV, mem_chart_source _ x⟩, rfl⟩
  let r := ε / (2 * ((d : ℝ) + 1)); have hr : 0 < r := div_pos hε (by positivity)
  let Box := openBox (fun i => (ch x).ofLp i - r) (fun i => (ch x).ofLp i + r)
  have hBox_sub : Box ⊆ ch '' V' := (openBox_subset_ball_half_nm hε (ch x)).trans hB
  let eB : ↥Box ≃ₜ (Fin d → ℝ) := openBoxHomeoFin (fun i => show (ch x).ofLp i - r < (ch x).ofLp i + r by linarith)
  have heB_0 : (eB.symm 0).1 = ch x := openBoxHomeoFin_symm_zero_nm hr (ch x)
  have hBox_tgt : Box ⊆ ch.target := hBox_sub.trans (by rintro _ ⟨w, hw, rfl⟩; exact ch.map_source hw.2)
  let ψ₁ : C(Fin d → ℝ, M) := ⟨fun u => ch.symm (eB.symm u).1,
    (ch.continuousOn_symm.mono hBox_tgt).comp_continuous (continuous_subtype_val.comp eB.symm.continuous) fun u => (eB.symm u).2⟩
  have hmem : ∀ u, ψ₁ u ∈ V := fun u => by
    obtain ⟨w, hw, hwe⟩ := hBox_sub (eB.symm u).2
    change ch.symm (eB.symm u).1 ∈ V; rw [← hwe, ch.left_inv hw.2]; exact hw.1
  have h0 : ∀ u, ψ₁ u = x ↔ u = 0 := fun u =>
    ⟨fun h => eB.symm.injective (Subtype.ext <| (by
        have hch : ch (ch.symm (eB.symm u).1) = ch x := congrArg ch h
        rwa [ch.right_inv (hBox_tgt (eB.symm u).2)] at hch : (eB.symm u).1 = ch x).trans heB_0.symm),
     fun h => by subst h; change ch.symm (eB.symm 0).1 = x; rw [heB_0]; exact ch.left_inv (mem_chart_source _ x)⟩
  let eImg : (Fin d → ℝ) ≃ₜ ↥(ch.symm '' Box) :=
    { toFun := fun u => ⟨ch.symm (eB.symm u).1, ⟨(eB.symm u).1, (eB.symm u).2, rfl⟩⟩
      invFun := fun w => eB ⟨ch w.1, by obtain ⟨y, hy, hyw⟩ := w.2; rw [← hyw, ch.right_inv (hBox_tgt hy)]; exact hy⟩
      left_inv := fun u => by
        dsimp only; rw [show (⟨ch (ch.symm (eB.symm u).1), _⟩ : ↥Box) = eB.symm u from
          Subtype.ext (ch.right_inv (hBox_tgt (eB.symm u).2)), eB.apply_symm_apply]
      right_inv := fun w => Subtype.ext <| by
        obtain ⟨y, hy, hyw⟩ := w.2; dsimp only
        rw [show (⟨ch w.1, _⟩ : ↥Box) = ⟨y, hy⟩ from Subtype.ext (by change ch w.1 = y; rw [← hyw, ch.right_inv (hBox_tgt hy)]),
          eB.symm_apply_apply]; exact hyw
      continuous_toFun := ((ch.continuousOn_symm.mono hBox_tgt).comp_continuous
        (continuous_subtype_val.comp eB.symm.continuous) fun u => (eB.symm u).2).subtype_mk _
      continuous_invFun := eB.continuous.comp (((ch.continuousOn.mono fun _ h => by
          obtain ⟨_, hy, rfl⟩ := h; exact ch.map_target (hBox_tgt hy)).comp_continuous continuous_subtype_val fun w => w.2).subtype_mk
        fun w => by obtain ⟨y, hy, hyw⟩ := w.2; change ch w.1 ∈ Box; rw [← hyw, ch.right_inv (hBox_tgt hy)]; exact hy) }
  refine ⟨ψ₁, hmem, h0, fun α hα => openEmbedPull_ne_zero
    (ch.symm.isOpen_image_of_subset_source (isOpen_openBox _ _) hBox_tgt)
    (by rw [isOpen_compl_singleton.interior_eq]; intro w hw hwx
        rw [Set.mem_singleton_iff] at hwx; subst hwx
        exact hw ⟨ch w, ⟨fun _ => ⟨by linarith, by linarith⟩, ch.left_inv (mem_chart_source _ w)⟩⟩)
    eImg (fun u => by change u ≠ 0 ↔ ψ₁ u ≠ x; rw [not_iff_not]; exact (h0 u).symm) ψ₁ (fun _ => rfl) _ hα⟩

private lemma exists_localFiberBoxNM {k : ℕ} {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    (hcle : E ≃L[ℝ] EuclideanSpace ℝ (Fin k)) {V₂ : Set (EuclideanSpace ℝ (Fin k))} (hV₂ : IsOpen V₂) (h0V₂ : 0 ∈ V₂) :
    ∃ (ψ₂ : C(Fin k → ℝ, EuclideanSpace ℝ (Fin k))) (_hV : ∀ v, ψ₂ v ∈ V₂) (h0 : ∀ v, ψ₂ v = 0 ↔ v = 0),
      ∀ z : topRelCohomology E (Set.ofPred fun w => w ≠ 0) k, z ≠ 0 →
        topRelCohomologyMap (A := finNonzero k) (B := Set.ofPred fun w => w ≠ 0)
          ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩
          (fun v hv h => hv ((h0 v).mp (hcle.symm.injective (h.trans (map_zero _).symm)))) k z ≠ 0 := by
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hV₂ 0 h0V₂
  let r := ε / (2 * ((k : ℝ) + 1)); have hr : 0 < r := div_pos hε (by positivity)
  let Box := openBox (fun i => (0 : EuclideanSpace ℝ (Fin k)).ofLp i - r) (fun i => (0 : EuclideanSpace ℝ (Fin k)).ofLp i + r)
  have hBox_sub : Box ⊆ V₂ := (openBox_subset_ball_half_nm hε 0).trans hB
  let eB : ↥Box ≃ₜ (Fin k → ℝ) := openBoxHomeoFin (fun i => show (0 : EuclideanSpace ℝ (Fin k)).ofLp i - r < (0 : EuclideanSpace ℝ (Fin k)).ofLp i + r by linarith)
  have heB_0 : (eB.symm 0).1 = 0 := openBoxHomeoFin_symm_zero_nm hr 0
  let ψ₂ : C(Fin k → ℝ, EuclideanSpace ℝ (Fin k)) := ⟨fun v => (eB.symm v).1, continuous_subtype_val.comp eB.symm.continuous⟩
  have h0 : ∀ v, ψ₂ v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => eB.symm.injective (Subtype.ext (h.trans heB_0.symm)),
     fun h => by subst h; change (eB.symm 0).1 = 0; rw [heB_0]⟩
  let eFib : (Fin k → ℝ) ≃ₜ ↥(hcle.symm '' Box) :=
    { toFun := fun v => ⟨hcle.symm (eB.symm v).1, ⟨(eB.symm v).1, (eB.symm v).2, rfl⟩⟩
      invFun := fun w => eB ⟨hcle w.1, by obtain ⟨y, hy, hyw⟩ := w.2; rw [← hyw, hcle.apply_symm_apply]; exact hy⟩
      left_inv := fun v => by
        dsimp only; rw [show (⟨hcle (hcle.symm (eB.symm v).1), _⟩ : ↥Box) = eB.symm v from
          Subtype.ext (hcle.apply_symm_apply _), eB.apply_symm_apply]
      right_inv := fun w => Subtype.ext <| by
        obtain ⟨y, hy, hyw⟩ := w.2; dsimp only
        rw [show (⟨hcle w.1, _⟩ : ↥Box) = ⟨y, hy⟩ from Subtype.ext (by change hcle w.1 = y; rw [← hyw, hcle.apply_symm_apply]),
          eB.symm_apply_apply]; exact hyw
      continuous_toFun := (hcle.symm.continuous.comp (continuous_subtype_val.comp eB.symm.continuous)).subtype_mk _
      continuous_invFun := eB.continuous.comp ((hcle.continuous.comp continuous_subtype_val).subtype_mk fun w => by
        obtain ⟨y, hy, hyw⟩ := w.2; change hcle w.1 ∈ Box; rw [← hyw, hcle.apply_symm_apply]; exact hy) }
  have heFib : ∀ v, v ∈ finNonzero k ↔ eFib v ∈ Subtype.val ⁻¹' (Set.ofPred fun w : E => w ≠ 0) := fun v => by
    change v ≠ 0 ↔ hcle.symm (eB.symm v).1 ≠ 0; rw [not_iff_not, ← h0 v]
    exact ⟨fun h => by rw [show (eB.symm v).1 = 0 from h, map_zero],
      fun h => hcle.symm.injective (h.trans (map_zero _).symm)⟩
  have hNZ_open : IsOpen (Set.ofPred fun w : E => w ≠ 0) := by
    have heq : (Set.ofPred fun w : E => w ≠ 0) = hcle ⁻¹' (Set.ofPred fun y : EuclideanSpace ℝ (Fin k) => y ≠ 0) := by ext w; simp
    rw [heq]; exact isOpen_ne.preimage hcle.continuous
  refine ⟨ψ₂, fun v => hBox_sub (eB.symm v).2, h0, fun z hz => openEmbedPull_ne_zero
    (hcle.symm.toHomeomorph.isOpenMap _ (isOpen_openBox _ _))
    (by rw [hNZ_open.interior_eq]; intro w hw h0w
        exact hw (h0w ▸ ⟨0, ⟨fun _ => ⟨by linarith, by linarith⟩, map_zero hcle.symm⟩⟩))
    eFib heFib ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩ (fun _ => rfl) _ hz⟩

/-- Local product-box coordinate map into an open neighborhood `W` of the zero section of a
rank-`k` vector bundle `E → M` over an `n`-manifold `M`. -/
lemma exists_localBundleChartNM {n k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (E : M → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin k)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) E]
    {W : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E)} (hW : IsOpen W)
    (h0W : ∀ b : M, Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) b (0 : E b) ∈ W) (x : M) :
    ∃ (ψ₁ : C(Fin n → ℝ, M)) (F_W : C((Fin n → ℝ) × (Fin k → ℝ), ↥W))
      (hψ₁_zero : ∀ u, ψ₁ u = x ↔ u = 0)
      (_hF_proj : ∀ p, (F_W p).1.1 = ψ₁ p.1)
      (hF_nz : ∀ p, (F_W p).1 ∈ nonzeroSet (EuclideanSpace ℝ (Fin k)) E ↔ p.2 ≠ 0),
      (∀ α : topRelCohomology M ({x}ᶜ : Set M) n, α ≠ 0 →
        topRelCohomologyMap (A := finNonzero n) (B := ({x}ᶜ : Set M)) ψ₁
          (fun u hu h => hu ((hψ₁_zero u).mp h)) n α ≠ 0) ∧
      topRelCohomologyMap (A := finNonzero k) (B := nonzeroSet (EuclideanSpace ℝ (Fin k)) E)
        (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
        (fun _ hv => (hF_nz _).mpr hv) k (thomClass k E) ≠ 0 := by
  let tr := trivializationAt (EuclideanSpace ℝ (Fin k)) E x
  have hbase_x : x ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ x
  let hcle := tr.continuousLinearEquivAt ℝ x hbase_x
  let z0 : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) E := Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin k)) x 0
  have hz0_mem : z0 ∈ W ∩ tr.source := ⟨h0W x, tr.mem_source.mpr hbase_x⟩
  have h0_img : (x, (0 : EuclideanSpace ℝ (Fin k))) ∈ tr.toOpenPartialHomeomorph '' (W ∩ tr.source) :=
    ⟨z0, hz0_mem, Prod.ext (tr.coe_fst hz0_mem.2) (by
      have hlin : tr.linearMapAt ℝ x (0 : E x) = (tr z0).2 := by rw [Bundle.Trivialization.linearMapAt_apply, if_pos hbase_x]
      rw [map_zero] at hlin; exact hlin.symm)⟩
  obtain ⟨V₁, V₂, hV₁, hV₂, hxV₁, h0V₂, hVprod⟩ := isOpen_prod_iff.mp
    (tr.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hW.inter tr.open_source) Set.inter_subset_right) x 0 h0_img
  obtain ⟨ψ₁, hψ₁_mem, hψ₁_zero, hα_pull⟩ := exists_localChartBoxNM (d := n) x (hV₁.inter tr.open_baseSet) ⟨hxV₁, hbase_x⟩
  obtain ⟨ψ₂, hψ₂_mem, hψ₂_zero, hfib_pull⟩ := exists_localFiberBoxNM hcle hV₂ h0V₂
  have hF_mem : ∀ u v, tr.toOpenPartialHomeomorph.symm (ψ₁ u, ψ₂ v) ∈ W ∩ tr.source := fun u v => by
    obtain ⟨q, hq, hqt⟩ := hVprod (show (ψ₁ u, ψ₂ v) ∈ V₁ ×ˢ V₂ from ⟨(hψ₁_mem u).1, hψ₂_mem v⟩)
    rw [← hqt, tr.toOpenPartialHomeomorph.left_inv hq.2]; exact hq
  let F_W : C((Fin n → ℝ) × (Fin k → ℝ), ↥W) :=
    ⟨fun p => ⟨tr.toOpenPartialHomeomorph.symm (ψ₁ p.1, ψ₂ p.2), (hF_mem p.1 p.2).1⟩,
      ((tr.toOpenPartialHomeomorph.continuousOn_symm.mono
        (show tr.baseSet ×ˢ Set.univ ⊆ tr.toOpenPartialHomeomorph.target from fun q hq => tr.mem_target.mpr hq.1)).comp_continuous
        ((ψ₁.continuous.comp continuous_fst).prodMk (ψ₂.continuous.comp continuous_snd))
        fun p => ⟨(hψ₁_mem p.1).2, trivial⟩).subtype_mk _⟩
  have hF_proj : ∀ p, (F_W p).1.1 = ψ₁ p.1 := fun p =>
    (tr.coe_fst (hF_mem p.1 p.2).2).symm.trans
      (congrArg Prod.fst (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem p.1).2)))
  have hF_nz : ∀ p, (F_W p).1 ∈ nonzeroSet (EuclideanSpace ℝ (Fin k)) E ↔ p.2 ≠ 0 := fun p => by
    have hbase : (F_W p).1.1 ∈ tr.baseSet := tr.mem_source.mp (hF_mem p.1 p.2).2
    have hlin : tr.linearEquivAt ℝ (F_W p).1.1 hbase (F_W p).1.2 = ψ₂ p.2 :=
      (tr.linearEquivAt_apply (F_W p).1.1 hbase (F_W p).1.2).trans
        (congrArg Prod.snd (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem p.1).2)))
    change (F_W p).1.2 ≠ 0 ↔ p.2 ≠ 0
    rw [not_iff_not, ← (tr.linearEquivAt ℝ (F_W p).1.1 hbase).map_eq_zero_iff, hlin, hψ₂_zero]
  let fFib : C(Fin k → ℝ, E x) := ⟨fun v => hcle.symm (ψ₂ v), hcle.symm.continuous.comp ψ₂.continuous⟩
  have hfFib_nz : Set.MapsTo fFib (finNonzero k) (Set.ofPred fun w : E x => w ≠ 0) :=
    fun v hv h => hv ((hψ₂_zero v).mp (hcle.symm.injective (h.trans (map_zero _).symm)))
  have hGi0_eq : ∀ v, (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩) v =
      fiberIncl (EuclideanSpace ℝ (Fin k)) E x (fFib v) := fun v => by
    have h2 : tr (tr.toOpenPartialHomeomorph.symm (ψ₁ 0, ψ₂ v)) = (x, ψ₂ v) :=
      (tr.toOpenPartialHomeomorph.right_inv (tr.mem_target.mpr (hψ₁_mem 0).2)).trans (Prod.ext ((hψ₁_zero 0).mpr rfl) rfl)
    have h3 : tr (fiberIncl _ _ x (fFib v)) = (x, ψ₂ v) :=
      Prod.ext (tr.coe_fst (tr.mem_source.mpr hbase_x))
        ((tr.linearEquivAt_apply x hbase_x (fFib v)).symm.trans (hcle.apply_symm_apply _))
    exact tr.toOpenPartialHomeomorph.injOn (hF_mem 0 v).2 (tr.mem_source.mpr hbase_x) (h2.trans h3.symm)
  have hfib_ne : topRelCohomologyMap (A := finNonzero k) (B := nonzeroSet (EuclideanSpace ℝ (Fin k)) E)
      (((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
      (fun _ hv => (hF_nz _).mpr hv) k (thomClass k E) ≠ 0 := by
    intro h0
    apply hfib_pull (fiberRestrict E x (thomClass k E))
      (thomClassGen_fiber_ne_zero (E := E) (eucEquivFin k) (eucEquivFin_nonzero k) x)
    have hcomp := DiagonalTubular.topRelCohomologyMap_comp (A := finNonzero k)
      (B := Set.ofPred fun w : E x => w ≠ 0) (C := nonzeroSet (EuclideanSpace ℝ (Fin k)) E)
      fFib (fiberIncl (EuclideanSpace ℝ (Fin k)) E x) hfFib_nz (fun _ h => h) k (thomClass k E)
    have hcongr := topRelCohomologyMap_congr_fun (A := finNonzero k)
      (B := nonzeroSet (EuclideanSpace ℝ (Fin k)) E)
      (f := (fiberIncl (EuclideanSpace ℝ (Fin k)) E x).comp fFib)
      (g := ((subspaceInclusion W).comp F_W).comp ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩)
      (fun v => (hGi0_eq v).symm) (fun _ hv => hfFib_nz hv) (fun _ hv => (hF_nz _).mpr hv) k (thomClass k E)
    exact hcomp.symm.trans (hcongr.trans h0)
  exact ⟨ψ₁, F_W, hψ₁_zero, hF_proj, hF_nz, hα_pull, hfib_ne⟩

/-! ### 2. Open-Set Excision Lift on `MO(k, N)` -/

lemma openRelCup_forget_left {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) {p q : ℕ}
    (x : topRelCohomology X P p) (y : topRelCohomology X Q q) :
    topRelCohomologyMap (A := Q) (B := P ∪ Q) (ContinuousMap.id X) (fun _ h => Or.inr h) (p + q)
        (openRelCup hP hQ x y) =
      cupRelRight (topSSet X) (subspaceSubcomplex X Q)
        (relToAbs (topSSet X) (subspaceSubcomplex X P) p x) y := by
  have h1 : topRelCohomologyMap (A := Q) (B := P ∪ Q) (ContinuousMap.id X) (fun _ h => Or.inr h) (p + q)
        (openRelCup hP hQ x y) =
      relCohomologyOfLe (le_sup_right : subspaceSubcomplex X Q ≤ subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (p + q)
        (openUnionRelEquiv hP hQ (p + q) (openRelCup hP hQ x y)) :=
    Quotient.inductionOn' (openRelCup hP hQ x y) fun _ => rfl
  rw [h1, openUnionRelEquiv_openRelCup]
  exact Quotient.inductionOn₂' x y fun _ _ => rfl

lemma moBase_mem_zeroSection_compl (k N : ℕ) :
    moBase k N ∈ ((PontryaginThom.zeroSection k N)ᶜ : Set (MO k N)) := by
  rintro ⟨P, hP⟩
  have h1 := (thomMk_eq_basepoint_iff ⟨Bundle.TotalSpace.mk P 0, by simp⟩).mp hP.symm
  simp at h1

lemma thomMk_mem_zeroSection_compl {k N : ℕ}
    {p : DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N)}
    (hp : p ∈ diskNonzeroSet (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :
    thomMk p ∈ ((PontryaginThom.zeroSection k N)ᶜ : Set (MO k N)) := by
  rintro ⟨P, hP⟩
  rcases (thomMk_eq_thomMk_iff p ⟨Bundle.TotalSpace.mk P 0, by simp⟩).mp hP with h | ⟨_, h1⟩
  · exact hp (by rw [h])
  · simp at h1

/-- Open-set excision comparison between `(MO(k, N), (zeroSection k N)ᶜ)` and `(MO(k, N), {moBase k N})`:
every class on `(E(γ_k), E(γ_k) \ 0)` lifts to `(MO(k, N), (zeroSection k N)ᶜ)` matching
`thomSpaceRelCohomologyEquiv.symm` on `(MO(k, N), {moBase k N})` and `diskBundleRelEquiv` on `(D(γ_k), D(γ_k) \ 0)`. -/
lemma exists_moZeroCompl_lift (k N m : ℕ)
    (u : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N))
      (nonzeroSet (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) m) :
    ∃ z' : topRelCohomology (MO k N) (PontryaginThom.zeroSection k N)ᶜ m,
      topRelCohomologyMap (A := {moBase k N}) (B := (PontryaginThom.zeroSection k N)ᶜ) (ContinuousMap.id (MO k N))
          (fun _ hx => by rw [Set.mem_singleton_iff.mp hx]; exact moBase_mem_zeroSection_compl k N) m z' =
        (thomSpaceRelCohomologyEquiv (TautFiber k N) (continuous_tautFiber_norm k N) m).symm u ∧
      topRelCohomologyMap (A := diskNonzeroSet (EuclideanSpace ℝ (Fin k)) (TautFiber k N))
          (B := (PontryaginThom.zeroSection k N)ᶜ) ⟨thomMk, continuous_thomMk⟩
          (fun _ hp => thomMk_mem_zeroSection_compl hp) m z' =
        diskBundleRelEquiv (TautFiber k N) (continuous_tautFiber_norm k N) m u := by
  let E := TautFiber k N; let F := EuclideanSpace ℝ (Fin k); let hnorm := continuous_tautFiber_norm k N
  have hZopen : IsOpen ((PontryaginThom.zeroSection k N)ᶜ : Set (MO k N)) := (isClosed_zeroSection k N).isOpen_compl
  have hOD_open : IsOpen (openDiskMO k N 1) := isOpen_openDiskMO le_rfl
  have hOD_exc : (openDiskMO k N 1)ᶜ ⊆ interior ((PontryaginThom.zeroSection k N)ᶜ : Set (MO k N)) := by
    rw [hZopen.interior_eq, openDiskMO_one_eq_compl_base, compl_compl]
    rintro _ h; rw [Set.mem_singleton_iff.mp h]; exact moBase_mem_zeroSection_compl k N
  let eExcMO := topRelCohomology_excision_open hOD_open hOD_exc m
  let eOD : OpenDiskBundle k N ≃ₜ ↥(openDiskMO k N 1) :=
    { toFun := fun p => ⟨openDiskToMO k N p, ⟨⟨p.1, p.2.le⟩, p.2, rfl⟩⟩
      invFun := fun z => liftOpenDisk z.2
      left_inv := liftOpenDisk_openDiskToMO
      right_inv := fun z => Subtype.ext (openDiskToMO_liftOpenDisk z.2)
      continuous_toFun := (isOpenEmbedding_openDiskToMO k N).continuous.subtype_mk _
      continuous_invFun := by
        rw [(isOpenEmbedding_openDiskToMO k N).isInducing.continuous_iff]
        exact continuous_subtype_val.congr fun z => (openDiskToMO_liftOpenDisk z.2).symm }
  have heOD : ∀ p : OpenDiskBundle k N,
      p ∈ Subtype.val ⁻¹' nonzeroSet F E ↔ eOD p ∈ Subtype.val ⁻¹' ((PontryaginThom.zeroSection k N)ᶜ : Set (MO k N)) := fun p => by
    change p.1.2 ≠ 0 ↔ openDiskToMO k N p ∉ PontryaginThom.zeroSection k N
    exact ⟨fun hp => thomMk_mem_zeroSection_compl (p := ⟨p.1, p.2.le⟩) hp,
      fun h hp0 => h ⟨p.1.1, congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq hp0)))⟩⟩
  let W_E : Set (Bundle.TotalSpace F E) := {p | ‖p.2‖ < 1}
  have hW_open : IsOpen W_E := isOpen_lt hnorm continuous_const
  have hW_exc : W_Eᶜ ⊆ interior (nonzeroSet F E) := by
    rw [isOpen_nonzeroSet.interior_eq]; intro p hp h0; apply hp; change ‖p.2‖ < 1; rw [h0, norm_zero]; exact zero_lt_one
  let eExcE := topRelCohomology_excision_open hW_open hW_exc m
  let z' : topRelCohomology (MO k N) (PontryaginThom.zeroSection k N)ᶜ m :=
    eExcMO.symm ((topPairHomeomorphEquiv eOD heOD m).symm (eExcE u))
  let W_D : Set (DiskBundle F E) := {p | ‖p.1.2‖ < 1}
  have hD_open : IsOpen W_D := isOpen_lt (hnorm.comp continuous_subtype_val) continuous_const
  have hD_nz_open : IsOpen (diskNonzeroSet F E) := isOpen_nonzeroSet.preimage continuous_subtype_val
  have hD_exc : W_Dᶜ ⊆ interior (diskNonzeroSet F E) := by
    rw [hD_nz_open.interior_eq]; intro p hp h0; apply hp; change ‖p.1.2‖ < 1; rw [h0, norm_zero]; exact zero_lt_one
  let eExcD := topRelCohomology_excision_open hD_open hD_exc m
  let eD_OD : ↥W_D ≃ₜ OpenDiskBundle k N :=
    { toFun := fun p => ⟨p.1.1, p.2⟩, invFun := fun p => ⟨⟨p.1, p.2.le⟩, p.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have heD_OD : ∀ p : ↥W_D, p ∈ Subtype.val ⁻¹' diskNonzeroSet F E ↔ eD_OD p ∈ Subtype.val ⁻¹' nonzeroSet F E := fun _ => Iff.rfl
  have hq_disk : topRelCohomologyMap (A := diskNonzeroSet F E) (B := (PontryaginThom.zeroSection k N)ᶜ)
      ⟨thomMk, continuous_thomMk⟩ (fun _ hp => thomMk_mem_zeroSection_compl hp) m z' = diskBundleRelEquiv E hnorm m u := by
    apply eExcD.injective
    have hL : eExcD (topRelCohomologyMap (A := diskNonzeroSet F E) (B := (PontryaginThom.zeroSection k N)ᶜ)
        ⟨thomMk, continuous_thomMk⟩ (fun _ hp => thomMk_mem_zeroSection_compl hp) m z') =
        topPairHomeomorphEquiv eD_OD heD_OD m (topPairHomeomorphEquiv eOD heOD m (eExcMO z')) := by
      rw [topRelCohomology_excision_open_apply, topRelCohomology_excision_open_apply]
      exact Quotient.inductionOn' z' fun _ => rfl
    have hR : eExcD (diskBundleRelEquiv E hnorm m u) = topPairHomeomorphEquiv eD_OD heD_OD m (eExcE u) := by
      rw [diskBundleRelEquiv_apply, topRelCohomology_excision_open_apply, topRelCohomology_excision_open_apply]
      exact Quotient.inductionOn' u fun _ => rfl
    rw [hL, hR, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  refine ⟨z', ?_, hq_disk⟩
  apply (thomSpaceRelCohomologyEquiv E hnorm m).injective
  rw [LinearEquiv.apply_symm_apply]
  apply (diskBundleRelEquiv E hnorm m).injective
  apply (diskSphereRelEquiv E hnorm m).injective
  have hmapBase : Set.MapsTo (ContinuousMap.id (MO k N)) ({moBase k N} : Set (MO k N)) (PontryaginThom.zeroSection k N)ᶜ :=
    fun _ hx => by rw [Set.mem_singleton_iff.mp hx]; exact moBase_mem_zeroSection_compl k N
  have hlhs : diskSphereRelEquiv E hnorm m (diskBundleRelEquiv E hnorm m
      (thomSpaceRelCohomologyEquiv E hnorm m (topRelCohomologyMap (ContinuousMap.id (MO k N)) hmapBase m z'))) =
      thomQuotRelEquiv E hnorm m (topRelCohomologyMap (ContinuousMap.id (MO k N)) hmapBase m z') := by
    change diskSphereRelEquiv E hnorm m (diskBundleRelEquiv E hnorm m
      ((diskBundleRelEquiv E hnorm m).symm ((diskSphereRelEquiv E hnorm m).symm (thomQuotRelEquiv E hnorm m _)))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hlhs, thomQuotRelEquiv_apply, ← hq_disk, diskSphereRelEquiv_apply]
  exact topRelCohomologyMap_comp_congr ⟨thomMk, continuous_thomMk⟩ (ContinuousMap.id (MO k N))
    (ContinuousMap.id (DiskBundle F E)) ⟨thomMk, continuous_thomMk⟩
    (fun _ hp => by
      change thomMk _ ∈ ({moBase k N} : Set (MO k N))
      rw [Set.mem_singleton_iff, thomMk_eq_basepoint_iff]; exact hp)
    hmapBase
    (fun p hp => by change p.1.2 ≠ 0; intro h0; have hp1 : ‖p.1.2‖ = 1 := hp; rw [h0, norm_zero] at hp1; norm_num at hp1)
    (fun _ hp => thomMk_mem_zeroSection_compl hp) (fun _ => rfl) m z'

/-! ### 3. Pontryagin–Thom Sphere Collapse and Tubular Sphere Homeomorphism -/

section TubularSetup

variable {n k N : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {e : M → EuclideanSpace ℝ (Fin (n + k))}
  {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
  {himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}

/-- Pointed sphere collapse map `S^{n+k} →* MO(k, N)` extending `ptCollapseMap T hN`. -/
def ptSphereCollapse [T2Space M] [CompactSpace M]
    (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    PointedMap (smoothSphereBasepoint (n + k)) (moBase k N) :=
  extendOfBallSupport (ptCollapseMap T hN) (moBase k N) (ptSupportRadius T)
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T hN T.radius T.radius_pos le_rfl hy)

/-- Open Euclidean chart `ℝ^d ↪ S^d` via one-point compactification. -/
def sphereEucIncl (d : ℕ) : C(EuclideanSpace ℝ (Fin d), SmoothSphere d) :=
  ⟨fun v => onePointEuclideanHomeoSphere d v, (onePointEuclideanHomeoSphere d).continuous.comp OnePoint.continuous_coe⟩

lemma isOpenEmbedding_sphereEucIncl (d : ℕ) : IsOpenEmbedding (sphereEucIncl d) :=
  (onePointEuclideanHomeoSphere d).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- Open unit disk neighborhood `W = {p ∈ E_ν | ‖p.2‖ < 1}` in `NormalPullback he himm hN`. -/
def normalOpenUnitDisk (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) :
    Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN)) :=
  {p | ‖(p.2 : TautFiber k N (normalGaussCont he himm hN p.1)).1‖ < 1}

lemma isOpen_normalOpenUnitDisk (hN : n + k ≤ N) :
    IsOpen (normalOpenUnitDisk he himm hN) :=
  isOpen_lt (continuous_pullback_norm (normalGaussCont he himm hN) (continuous_tautFiber_norm k N)) continuous_const

/-- Homeomorphism identifying the tubular image `U_T ⊆ S^{n+k}` with the open unit disk bundle
`normalOpenUnitDisk he himm hN ⊆ E_ν`. -/
def tubularSphereHomeo (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) :
    ↥(sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))) ≃ₜ
      ↥(normalOpenUnitDisk he himm hN) := by
  let g := normalGaussCont he himm hN; let F := EuclideanSpace ℝ (Fin k)
  let iEuc := sphereEucIncl (n + k); have hiEuc := isOpenEmbedding_sphereEucIncl (n + k)
  let U_T : Set (SmoothSphere (n + k)) := iEuc '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))
  let W := normalOpenUnitDisk he himm hN
  let hT_fwd : ↥U_T → ↥W := fun z =>
    let y0 := Classical.choose z.2; have hy0 : y0 ∈ T.nbhd := (Classical.choose_spec z.2).1
    let pt := mkTautDiskPoint (himm := himm) hN T.radius_pos (T.fiberVec_mem_normal ⟨y0, hy0⟩) (T.fiberVec_norm_lt ⟨y0, hy0⟩)
    ⟨Bundle.TotalSpace.mk (T.retract ⟨y0, hy0⟩) pt.1.2, by
      change ‖T.radius⁻¹ • padVec hN (T.fiberVec ⟨y0, hy0⟩)‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr T.radius_pos), norm_padVec]
      exact (inv_mul_lt_iff₀ T.radius_pos).mpr (by simpa using T.fiberVec_norm_lt ⟨y0, hy0⟩)⟩
  let hT_bwd : ↥W → ↥U_T := fun p =>
    let v := T.radius • projVec hN (p.1.2 : TautFiber k N (g p.1.1)).1
    have hv_mem : v ∈ normalSubspace n e p.1.1 :=
      Submodule.smul_mem _ _ (normalPullback_vec_mem_normal he himm hN p.1.1 p.1.2).1
    have hv_lt : ‖v‖ < T.radius := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos T.radius_pos]
      have hnorm : ‖projVec hN (p.1.2 : TautFiber k N (g p.1.1)).1‖ = ‖(p.1.2 : TautFiber k N (g p.1.1)).1‖ := by
        rw [← norm_padVec hN, (normalPullback_vec_mem_normal he himm hN p.1.1 p.1.2).2]
      have hp2 : ‖(p.1.2 : TautFiber k N (g p.1.1)).1‖ < 1 := p.2
      rw [hnorm]; nlinarith [T.radius_pos]
    ⟨iEuc (T.diffeo ⟨⟨(p.1.1, v), hv_mem⟩, hv_lt⟩).1, ⟨(T.diffeo ⟨⟨(p.1.1, v), hv_mem⟩, hv_lt⟩).1,
      (T.diffeo ⟨⟨(p.1.1, v), hv_mem⟩, hv_lt⟩).2, rfl⟩⟩
  have hleft : ∀ z : ↥U_T, hT_bwd (hT_fwd z) = z := fun z => by
    let y0 := Classical.choose z.2; have hy0 := (Classical.choose_spec z.2).1; have hyz := (Classical.choose_spec z.2).2
    apply Subtype.ext; change iEuc (T.diffeo _).1 = z.1; rw [← hyz]; congr 1
    have hv_eq : T.radius • projVec hN (T.radius⁻¹ • padVec hN (T.fiberVec ⟨y0, hy0⟩)) = T.fiberVec ⟨y0, hy0⟩ := by
      rw [map_smul, projVec_padVec, smul_smul, mul_inv_cancel₀ T.radius_pos.ne', one_smul]
    rw [T.diffeo_val]
    change e (T.retract ⟨y0, hy0⟩) + T.radius • projVec hN (T.radius⁻¹ • padVec hN (T.fiberVec ⟨y0, hy0⟩)) = y0
    rw [hv_eq]; exact (T.val_eq_emb_add_fiberVec ⟨y0, hy0⟩).symm
  have hright : ∀ p : ↥W, hT_fwd (hT_bwd p) = p := fun p => by
    let v := T.radius • projVec hN (p.1.2 : TautFiber k N (g p.1.1)).1
    have hv_mem : v ∈ normalSubspace n e p.1.1 := Submodule.smul_mem _ _ (normalPullback_vec_mem_normal he himm hN p.1.1 p.1.2).1
    have hv_lt : ‖v‖ < T.radius := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos T.radius_pos]
      have hnorm : ‖projVec hN (p.1.2 : TautFiber k N (g p.1.1)).1‖ = ‖(p.1.2 : TautFiber k N (g p.1.1)).1‖ := by
        rw [← norm_padVec hN, (normalPullback_vec_mem_normal he himm hN p.1.1 p.1.2).2]
      have hp2 : ‖(p.1.2 : TautFiber k N (g p.1.1)).1‖ < 1 := p.2
      rw [hnorm]; nlinarith [T.radius_pos]
    let q : NormalOpenDiskBundle n e T.radius := ⟨⟨(p.1.1, v), hv_mem⟩, hv_lt⟩
    have hy0 : Classical.choose (hT_bwd p).2 = (T.diffeo q).1 := hiEuc.injective (Classical.choose_spec (hT_bwd p).2).2
    have hret : (hT_fwd (hT_bwd p)).1.1 = p.1.1 := by
      let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
      change T.retract ⟨Classical.choose (hT_bwd p).2, (Classical.choose_spec (hT_bwd p).2).1⟩ = p.1.1
      rw [show (⟨Classical.choose (hT_bwd p).2, (Classical.choose_spec (hT_bwd p).2).1⟩ : T.nbhd) = T.diffeo q from Subtype.ext hy0,
        TubularNeighborhood.retract, T.diffeo.symm_apply_apply]; rfl
    have hfv : T.fiberVec ⟨Classical.choose (hT_bwd p).2, (Classical.choose_spec (hT_bwd p).2).1⟩ = v := by
      let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
      rw [show (⟨Classical.choose (hT_bwd p).2, (Classical.choose_spec (hT_bwd p).2).1⟩ : T.nbhd) = T.diffeo q from Subtype.ext hy0,
        TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]
    apply Subtype.ext; refine Bundle.TotalSpace.ext hret ?_
    refine (Subtype.heq_iff_coe_eq (fun _ => by rw [hret])).mpr ?_
    change T.radius⁻¹ • padVec hN (T.fiberVec _) = (p.1.2 : TautFiber k N (g p.1.1)).1
    rw [hfv, map_smul, smul_smul, inv_mul_cancel₀ T.radius_pos.ne', one_smul,
      (normalPullback_vec_mem_normal he himm hN p.1.1 p.1.2).2]
  have hfwd_cont : Continuous hT_fwd := by
    let eUN : C(↥U_T, ↥T.nbhd) := ⟨fun z => ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩, by
      have hne : ∀ z : ↥U_T, z.1 ≠ smoothSphereBasepoint (n + k) := fun z => by
        rw [← (Classical.choose_spec z.2).2]; exact onePointEuclideanHomeoSphere_coe_ne_basepoint (n + k) _
      have heq : (fun z : ↥U_T => Classical.choose z.2) =
          fun z => puncturedSphereHomeoEuclidean (n + k) ⟨z.1, hne z⟩ := funext fun z => by
        symm
        rw [show (⟨z.1, hne z⟩ : {x : SmoothSphere (n + k) // x ≠ smoothSphereBasepoint (n + k)}) =
          (puncturedSphereHomeoEuclidean (n + k)).symm (Classical.choose z.2) from Subtype.ext (Classical.choose_spec z.2).2.symm,
          (puncturedSphereHomeoEuclidean (n + k)).apply_symm_apply]
      exact continuous_induced_rng.mpr (by
        change Continuous (fun z : ↥U_T => Classical.choose z.2); rw [heq]
        exact (puncturedSphereHomeoEuclidean (n + k)).continuous.comp (continuous_subtype_val.subtype_mk _))⟩
    refine Continuous.subtype_mk ?_ _
    rw [(inducing_pullbackTotalSpaceEmbedding F (TautFiber k N) g).continuous_iff]
    refine (T.contMDiff_retract.continuous.comp eUN.continuous).prodMk ?_
    rw [(isInducing_tautEmbed k N).continuous_iff]
    refine (g.continuous.comp (T.contMDiff_retract.continuous.comp eUN.continuous)).prodMk ?_
    exact (continuous_const (y := T.radius⁻¹)).smul ((padVec hN).continuous.comp (T.contMDiff_fiberVec.continuous.comp eUN.continuous))
  have hbwd_cont : Continuous hT_bwd := by
    let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
    refine Continuous.subtype_mk (hiEuc.continuous.comp (continuous_subtype_val.comp (T.diffeo.continuous.comp ?_))) _
    have hvec : Continuous (fun p : ↥W => T.radius • projVec hN (p.1.2 : TautFiber k N (g p.1.1)).1) :=
      (continuous_const (y := T.radius)).smul ((projVec hN).continuous.comp
        (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
          ((Pullback.continuous_lift F (TautFiber k N) g).comp continuous_subtype_val))))
    have hbase : Continuous (fun p : ↥W => p.1.1) := (Pullback.continuous_proj F (TautFiber k N) g).comp continuous_subtype_val
    exact (continuous_induced_rng.mpr (hbase.prodMk hvec)).subtype_mk _
  exact ⟨⟨hT_fwd, hT_bwd, hleft, hright⟩, hfwd_cont, hbwd_cont⟩

lemma tubularSphereHomeo_apply_proj (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (z : ↥(sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k)))))) :
    (tubularSphereHomeo T hN z).1.1 = T.retract ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩ := rfl

lemma tubularSphereHomeo_apply_vec (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (z : ↥(sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k)))))) :
    ((tubularSphereHomeo T hN z).1.2 : TautFiber k N _).1 =
      T.radius⁻¹ • padVec hN (T.fiberVec ⟨Classical.choose z.2, (Classical.choose_spec z.2).1⟩) := rfl

lemma tubularSphereHomeo_symm_zero (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (x₀ : M) (h0 : Bundle.TotalSpace.mk x₀ (0 : NormalPullback he himm hN x₀) ∈ normalOpenUnitDisk he himm hN) :
    ((tubularSphereHomeo T hN).symm ⟨Bundle.TotalSpace.mk x₀ 0, h0⟩).1 = sphereEucIncl (n + k) (e x₀) := by
  change sphereEucIncl (n + k) (T.diffeo _).1 = sphereEucIncl (n + k) (e x₀)
  rw [T.diffeo_val]
  simp [normalExp, show ((0 : NormalPullback he himm hN x₀) : TautFiber k N _).1 = 0 from rfl]

lemma tubularSphereHomeo_nonzero (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N)
    (z : ↥(sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k)))))) :
    z ∈ Subtype.val ⁻¹' (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k))) ↔
      tubularSphereHomeo T hN z ∈ Subtype.val ⁻¹' nonzeroSet (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN) := by
  let y0 := Classical.choose z.2; have hy0 := (Classical.choose_spec z.2).1; have hyz := (Classical.choose_spec z.2).2
  change z.1 ∉ (sphereEucIncl (n + k) ∘ e) '' Set.univ ↔ (tubularSphereHomeo T hN z).1.2 ≠ 0
  rw [show (tubularSphereHomeo T hN z).1.2 ≠ 0 ↔ ((tubularSphereHomeo T hN z).1.2 : TautFiber k N _).1 ≠ 0 from
      ⟨fun h h0 => h (Subtype.ext h0), fun h h0 => h (congrArg Subtype.val h0)⟩,
    tubularSphereHomeo_apply_vec, ne_eq, smul_eq_zero, or_iff_right (inv_ne_zero T.radius_pos.ne'),
    show padVec hN (T.fiberVec ⟨y0, hy0⟩) = 0 ↔ T.fiberVec ⟨y0, hy0⟩ = 0 from
      ⟨fun h => (padVec_injective hN) (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩,
    not_iff_not]
  constructor
  · rintro ⟨x, _, hxz⟩
    have hyx : y0 = e x := (isOpenEmbedding_sphereEucIncl (n + k)).injective (hyz.trans hxz.symm)
    let q0 : NormalOpenDiskBundle n e T.radius :=
      ⟨normalZeroSection n e x, by change ‖(0 : EuclideanSpace ℝ (Fin (n + k)))‖ < T.radius; rw [norm_zero]; exact T.radius_pos⟩
    let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he himm
    have hdq : T.diffeo q0 = ⟨y0, hy0⟩ := Subtype.ext (by rw [T.diffeo_val]; simp [q0, normalZeroSection, normalExp, hyx])
    rw [← hdq, TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]; rfl
  · intro hfv0
    refine ⟨T.retract ⟨y0, hy0⟩, trivial, ?_⟩
    change sphereEucIncl (n + k) (e (T.retract ⟨y0, hy0⟩)) = z.1
    rw [← hyz]; congr 1
    have := T.val_eq_emb_add_fiberVec ⟨y0, hy0⟩; rw [hfv0, add_zero] at this; exact this.symm

/-- Excision isomorphism `H^m(E_ν, E_ν \ 0) ≃ₗ H^m(S^{n+k}, (iEuc(e(M)))ᶜ)`. -/
def ptThomEquiv [CompactSpace M] (T : TubularNeighborhood (Nat.le_add_right n k) he himm) (hN : n + k ≤ N) (m : ℕ) :
    topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN))
        (nonzeroSet (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN)) m ≃ₗ[ZMod 2]
      topRelCohomology (SmoothSphere (n + k)) (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k))) m :=
  have hU_open : IsOpen (sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k))))) :=
    (isOpenEmbedding_sphereEucIncl (n + k)).isOpenMap _ T.nbhd.isOpen
  have hM_open : IsOpen (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k))) :=
    (isCompact_univ.image ((sphereEucIncl (n + k)).continuous.comp he.continuous)).isClosed.isOpen_compl
  have hU_exc : (sphereEucIncl (n + k) '' (T.nbhd : Set (EuclideanSpace ℝ (Fin (n + k)))))ᶜ ⊆
      interior (((sphereEucIncl (n + k) ∘ e) '' Set.univ)ᶜ : Set (SmoothSphere (n + k))) := by
    rw [hM_open.interior_eq]; rintro z hz ⟨x, _, rfl⟩; exact hz ⟨e x, T.mem_nbhd_of_mem_range x, rfl⟩
  have hW_exc : (normalOpenUnitDisk he himm hN)ᶜ ⊆
      interior (nonzeroSet (EuclideanSpace ℝ (Fin k)) (NormalPullback he himm hN)) := by
    rw [isOpen_nonzeroSet.interior_eq]; intro p hp h0; apply hp
    change ‖(p.2 : TautFiber k N (normalGaussCont he himm hN p.1)).1‖ < 1
    rw [show (p.2 : TautFiber k N (normalGaussCont he himm hN p.1)).1 = 0 from congrArg Subtype.val h0, norm_zero]
    exact zero_lt_one
  (topRelCohomology_excision_open (isOpen_normalOpenUnitDisk (he := he) (himm := himm) hN) hW_exc m).trans
    ((topPairHomeomorphEquiv (tubularSphereHomeo T hN) (tubularSphereHomeo_nonzero T hN) m).trans
      (topRelCohomology_excision_open hU_open hU_exc m).symm)

end TubularSetup

/-- Concrete non-vacuous sanity check: `exists_moZeroCompl_lift` produces a nonzero class in
`H¹(MO(1, 2), (zeroSection 1 2)ᶜ; 𝔽₂)` lifting `thomClass 1 (TautFiber 1 2)`. -/
theorem ptCollapseSetup_sanity :
    ∃ z' : topRelCohomology (MO 1 2) (PontryaginThom.zeroSection 1 2)ᶜ 1, z' ≠ 0 := by
  obtain ⟨z', hz', _⟩ := exists_moZeroCompl_lift 1 2 1 (thomClass 1 (TautFiber 1 2))
  refine ⟨z', fun h0 => ?_⟩
  rw [h0, map_zero] at hz'
  have hU0 : thomClass 1 (TautFiber 1 2) = 0 :=
    (thomSpaceRelCohomologyEquiv (TautFiber 1 2) (continuous_tautFiber_norm 1 2) 1).symm.injective
      (hz'.symm.trans (map_zero _).symm)
  let P₀ : Grassmannian 1 2 := ⟨Matrix.diagonal ![1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal],
    by simp [Matrix.trace, Fin.sum_univ_two, Matrix.diagonal]⟩
  have hne := thomClassGen_fiber_ne_zero (E := TautFiber 1 2) (eucEquivFin 1) (eucEquivFin_nonzero 1) P₀
  exact hne (by change fiberRestrict (TautFiber 1 2) P₀ (thomClass 1 (TautFiber 1 2)) = 0; rw [hU0, map_zero])

end SymmetryPhysics.Topology.GeometricBordism.PTCollapseEval
