/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilGLIsomorphism
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SmoothConnectionExistence

/-!
# Smooth Immersion, Orthonormal Frames, and Inward Normal Field on 5-Manifolds with Boundary

Provides the geometric bundle data on any compact Hausdorff smooth oriented 5-manifold with
boundary `W : OrientedCompactManifoldWithBoundary 4`:

1. `mfderiv_boundary_val`: the manifold derivative of `Subtype.val : ∂W → W` sends `v ↦ (v, 0)`
   in the preferred boundary chart.
2. `exists_smooth_immersion_bdy`: constructs a global `C^∞` immersion `f : W → ℝ^N` via a finite
   smooth partition of unity subordinate to `W.orientedAtlas`.
3. `BoundaryTangentFrameData` and `exists_boundaryTangentFrameData`: equips `TW` with smooth
   Gram–Schmidt orthonormal frames `eW` inside `ℝ^N`, a rank-5 orthogonal bundle connection `CW`
   via `exists_connection_of_atlas`, and a global smooth inward normal vector field `V_norm` along
   `∂W` with strictly positive normal coordinate via `fderivWithin_coordChange_normal_pos`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-- Model with corners `(𝓡 4) × (𝓡∂ 1)` for smooth 5-manifolds with boundary. -/
abbrev Model5Bdy := (𝓡 4).prod (𝓡∂ 1)

/-- Tangent model space `ℝ^4 × ℝ^1` for smooth 5-manifolds with boundary. -/
abbrev Space5Bdy := EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)

/-! ### 1. Smooth Gram–Schmidt and Boundary Inclusion Derivative -/

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {N : ℕ}

lemma contMDiff_inner_euclid_bd {u v : X → EuclideanSpace ℝ (Fin N)}
    (hu : ContMDiff I (𝓡 N) ∞ u) (hv : ContMDiff I (𝓡 N) ∞ v) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (u x) (v x)) := by
  rw [show (fun x ↦ inner ℝ (u x) (v x)) = fun x ↦ ∑ a : Fin N, v x a * u x a from
    funext fun x ↦ by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl]
  exact ContMDiff.sum fun a _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hv).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hu)

private lemma contMDiff_normalize_bd {v : X → EuclideanSpace ℝ (Fin N)}
    (hv : ContMDiff I (𝓡 N) ∞ v) (hne : ∀ x, v x ≠ 0) :
    ContMDiff I (𝓡 N) ∞ (fun x ↦ (‖v x‖⁻¹ : ℝ) • v x) := by
  have hnorm_sq : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖v x‖ ^ 2) := by
    rw [show (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ ∑ a : Fin N, (v x a) ^ 2 from funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs]]
    exact ContMDiff.sum fun a _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hv).pow 2
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖v x‖) := fun x ↦
    ((Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x)))).contMDiffAt.comp x (hnorm_sq x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (v y))).symm)
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (‖v x‖⁻¹ : ℝ)) := fun x ↦
    ((contDiffAt_inv ℝ (norm_ne_zero_iff.mpr (hne x))).contMDiffAt).comp x (hnorm x)
  exact hinv.smul hv

private lemma smooth_gram_schmidt_bd {d : ℕ} (w : Fin d → X → EuclideanSpace ℝ (Fin N))
    (hw_smooth : ∀ i, ContMDiff I (𝓡 N) ∞ (w i)) (hw_indep : ∀ x, LinearIndependent ℝ (fun i ↦ w i x)) :
    ∀ k (hk : k ≤ d), ∃ e : Fin k → X → EuclideanSpace ℝ (Fin N),
      (∀ i, ContMDiff I (𝓡 N) ∞ (e i)) ∧ (∀ x i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) ∧
      (∀ x, Submodule.span ℝ (Set.range (fun i : Fin k ↦ e i x)) =
        Submodule.span ℝ (Set.range (fun i : Fin k ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩ x)))
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0, fun _ ↦ by simp [Set.range_eq_empty]⟩
  | k + 1, hk => by
    obtain ⟨ePrev, hPrev_sm, hPrev_orth, hPrev_span⟩ :=
      smooth_gram_schmidt_bd w hw_smooth hw_indep k (Nat.le_of_succ_le hk)
    let wk := w ⟨k, hk⟩
    let u : X → EuclideanSpace ℝ (Fin N) := fun x ↦ wk x - ∑ j : Fin k, inner ℝ (wk x) (ePrev j x) • ePrev j x
    have hu_sm : ContMDiff I (𝓡 N) ∞ u := (hw_smooth ⟨k, hk⟩).sub (ContMDiff.sum fun j _ ↦
      (contMDiff_inner_euclid_bd (hw_smooth ⟨k, hk⟩) (hPrev_sm j)).smul (hPrev_sm j))
    have hu_ne : ∀ x, u x ≠ 0 := fun x h0 ↦ by
      have hwk_mem : wk x ∈ Submodule.span ℝ (Set.range (fun j : Fin k ↦ ePrev j x)) := by
        rw [sub_eq_zero.mp h0]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hPrev_span x] at hwk_mem
      exact (hw_indep x).notMem_span_image
        (show (⟨k, hk⟩ : Fin d) ∉ Set.range (fun j : Fin k ↦ (⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ : Fin d)) from
          fun ⟨j, hj⟩ ↦ (Nat.ne_of_lt j.2) (congrArg Fin.val hj)) (by rwa [← Set.range_comp])
    let ek : X → EuclideanSpace ℝ (Fin N) := fun x ↦ (‖u x‖⁻¹ : ℝ) • u x
    have hek_orth : ∀ x (j : Fin k), inner ℝ (ek x) (ePrev j x) = 0 := fun x j ↦ by
      simp [ek, real_inner_smul_left, u, inner_sub_left, sum_inner, hPrev_orth x]
    have hek_norm : ∀ x, inner ℝ (ek x) (ek x) = 1 := fun x ↦ by
      rw [real_inner_self_eq_norm_sq, show ‖ek x‖ = 1 by
        simp only [ek, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne x)), one_pow]
    let e : Fin (k + 1) → X → EuclideanSpace ℝ (Fin N) := Fin.snoc ePrev ek
    refine ⟨e, fun i ↦ Fin.lastCases (by simpa [e] using contMDiff_normalize_bd hu_sm hu_ne)
      (fun i' ↦ by simpa [e] using hPrev_sm i') i, fun x i j ↦ ?_, fun x ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [e] using hek_norm x
      · simp [e, hek_orth x j', (Fin.castSucc_lt_last j').ne']
      · rw [real_inner_comm]; simp [e, hek_orth x i', (Fin.castSucc_lt_last i').ne]
      · simp [e, hPrev_orth x i' j']
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hprev_sub : ∀ j : Fin k, ePrev j x ∈ Submodule.span ℝ (Set.range (fun a : Fin (k + 1) ↦ w ⟨a.1, lt_of_lt_of_le a.2 hk⟩ x)) := fun j ↦ by
          have hmem : ePrev j x ∈ Submodule.span ℝ (Set.range (fun a : Fin k ↦ ePrev a x)) := Submodule.subset_span ⟨j, rfl⟩
          rw [hPrev_span x] at hmem; exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.castSucc, rfl⟩) hmem
        refine Fin.lastCases ?_ (fun i' ↦ by simpa [e] using hprev_sub i') i
        simp only [e, Fin.snoc_last, ek, u]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hprev_sub j)))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hwk_eq : wk x = ‖u x‖ • ek x + ∑ j : Fin k, inner ℝ (wk x) (ePrev j x) • ePrev j x := by
            simp only [ek, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu_ne x)), one_smul, u]; abel
          change wk x ∈ _; rw [hwk_eq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, by simp [e]⟩))
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, by simp [e]⟩))
        · have hmem : w ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_succ_le hk)⟩ x ∈
              Submodule.span ℝ (Set.range (fun a : Fin k ↦ ePrev a x)) := by
            rw [hPrev_span x]; exact Submodule.subset_span ⟨i', rfl⟩
          exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.castSucc, by simp [e]⟩) hmem

lemma eq_sum_inner_of_orthonormal_span_bd {d N : ℕ} {e : Fin d → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ Submodule.span ℝ (Set.range e)) :
    v = ∑ j : Fin d, inner ℝ (e j) v • e j := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • e i) (fun _ ↦ zero_smul _ _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sum]; simp [inner_smul_right, horth]

/-- The manifold derivative of the boundary inclusion `∂W → W` sends `v` to `(v, 0)` in the
preferred boundary chart. -/
lemma mfderiv_boundary_val {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) W]
    [IsManifold Model5Bdy ∞ W]
    (q : Model5Bdy.boundary W) (v : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡 4) Model5Bdy (Subtype.val : Model5Bdy.boundary W → W) q v = (v, 0) := by
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) q.1
  have he : e ∈ atlas _ W := chart_mem_atlas _ q.1
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 4) |
      ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target} :=
    e.open_target.preimage (continuous_id.prodMk continuous_const)
  have hq_mem : (e q.1).1 ∈ {x : EuclideanSpace ℝ (Fin 4) |
      ((x, (0 : EuclideanHalfSpace 1)) : ModelProd _ _) ∈ e.target} := by
    have h0 : (e q.1).2 = 0 := (isBoundaryPoint_iff_chart_snd_eq_zero he (mem_chart_source _ q.1)).mp q.2
    have hpair : ((e q.1).1, (0 : EuclideanHalfSpace 1)) = e q.1 := Prod.ext rfl h0.symm
    change ((e q.1).1, (0 : EuclideanHalfSpace 1)) ∈ e.target
    rw [hpair]; exact e.map_source (mem_chart_source _ q.1)
  have hev : writtenInExtChartAt (𝓡 4) Model5Bdy q (Subtype.val : Model5Bdy.boundary W → W) =ᶠ[𝓝 (extChartAt (𝓡 4) q q)]
      fun x : EuclideanSpace ℝ (Fin 4) ↦ (x, (0 : EuclideanSpace ℝ (Fin 1))) := by
    filter_upwards [hopen.mem_nhds hq_mem] with x hx
    change Model5Bdy (e ((boundaryChartOf q e he).symm x).1) = (x, 0)
    rw [boundaryChartOf_symm_val q e he hx, e.right_inv hx]; rfl
  have hmd : MDifferentiableAt (𝓡 4) Model5Bdy (Subtype.val : Model5Bdy.boundary W → W) q :=
    (contMDiff_boundary_val q).mdifferentiableAt (by simp)
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x, (0 : EuclideanSpace ℝ (Fin 1))))
      ((ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 1)))
      (extChartAt (𝓡 4) q q) := (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hmf : mfderiv (𝓡 4) Model5Bdy (Subtype.val : Model5Bdy.boundary W → W) q =
      (ContinuousLinearMap.id ℝ _).prod (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    simp only [mfderiv, hmd, ↓reduceIte, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
      (hfd.congr_of_eventuallyEq hev).fderiv]; rfl
  rw [hmf]; rfl

private lemma contMDiff_extend_chart {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) W]
    [IsManifold Model5Bdy ∞ W]
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) :
    ContMDiffOn Model5Bdy 𝓘(ℝ, Space5Bdy) ∞ (e.extend Model5Bdy) e.source := by
  intro w hw
  have hcd := Model5Bdy.contDiffOn_extendCoordChange
    (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ w))
    (subset_maximalAtlas (I := Model5Bdy) (n := ∞) he)
  have hmem : extChartAt Model5Bdy w w ∈ (Model5Bdy.extendCoordChange (chartAt _ w) e).source := by
    refine ⟨mem_extChartAt_target w, ?_⟩
    change (extChartAt Model5Bdy w).symm (extChartAt Model5Bdy w w) ∈ (e.extend Model5Bdy).source
    rw [(extChartAt Model5Bdy w).left_inv (mem_extChartAt_source w), e.extend_source]; exact hw
  have hnhds : (Model5Bdy.extendCoordChange (chartAt _ w) e).source ∈ 𝓝[Set.range Model5Bdy] (extChartAt Model5Bdy w w) :=
    Model5Bdy.extendCoordChange_source_mem_nhdsWithin' (mem_chart_source _ w) hw
  rw [contMDiffWithinAt_iff]
  refine ⟨by simpa [e.extend_source] using (e.continuousOn_extend (I := Model5Bdy)).continuousWithinAt (by rw [e.extend_source]; exact hw), ?_⟩
  exact ((hcd _ hmem).mono_of_mem_nhdsWithin hnhds).mono (by rintro _ ⟨z, _, rfl⟩; exact mem_range_self _)

private lemma contMDiff_chart_coord_mul {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) W]
    [IsManifold Model5Bdy ∞ W]
    (ρ : C^∞⟮Model5Bdy, W; 𝓘(ℝ), ℝ⟯)
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) (hsupp : tsupport ρ ⊆ e.source) (L : Space5Bdy →L[ℝ] ℝ) :
    ContMDiff Model5Bdy 𝓘(ℝ) ∞ (fun w ↦ if w ∈ e.source then ρ w * L (e.extend Model5Bdy w) else 0) := fun w ↦ by
  by_cases hw : w ∈ e.source
  · exact ((ρ.contMDiff w).mul ((L.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp w
      ((contMDiff_extend_chart he w hw).contMDiffAt (e.open_source.mem_nhds hw)))).congr_of_eventuallyEq
        (by filter_upwards [e.open_source.mem_nhds hw] with z hz; simp [hz])
  · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h ↦ hw (hsupp h)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz])

private def space5Coord (k : Fin 5) : Space5Bdy →L[ℝ] ℝ :=
  match finSumFinEquiv.symm k with
  | Sum.inl j => (EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr a => (EuclideanSpace.proj (𝕜 := ℝ) a).comp (ContinuousLinearMap.snd ℝ _ _)

private lemma space5Coord_eq_zero_iff (v : Space5Bdy) :
    (∀ k : Fin 5, space5Coord k v = 0) ↔ v = 0 :=
  ⟨fun h ↦ Prod.ext (by ext j; simpa [space5Coord] using h (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j)))
    (by ext a; simpa [space5Coord] using h (finSumFinEquiv (m := 4) (n := 1) (Sum.inr a))),
   by rintro rfl k; simp [space5Coord]⟩

/-- Smooth POU immersion of a compact Hausdorff oriented 5-manifold with boundary into `ℝ^N`. -/
theorem exists_smooth_immersion_bdy (W : OrientedCompactManifoldWithBoundary 4) :
    ∃ (N : ℕ) (f : W.carrier → EuclideanSpace ℝ (Fin N)),
      ContMDiff Model5Bdy (𝓡 N) ∞ f ∧ ∀ w : W.carrier, Function.Injective (mfderiv Model5Bdy (𝓡 N) f w) := by
  let O := W.orientedAtlas
  let ρ := Classical.choose (exists_pou_subordinate Model5Bdy O)
  have hρ := Classical.choose_spec (exists_pou_subordinate Model5Bdy O)
  let S := (finite_nonempty_support_pou Model5Bdy O ρ).toFinset
  let m := Fintype.card ↥S
  let eS : Fin m ≃ S := (Fintype.equivFin ↥S).symm
  let N := m * 6
  let coord : Fin m → Fin 6 → W.carrier → ℝ := fun a k w ↦
    Fin.cases (ρ (eS a).1 w)
      (fun j : Fin 5 ↦ if w ∈ (O.chart (eS a).1).source then ρ (eS a).1 w * space5Coord j ((O.chart (eS a).1).extend Model5Bdy w) else 0) k
  have hcoord_sm : ∀ a k, ContMDiff Model5Bdy 𝓘(ℝ) ∞ (coord a k) := fun a k ↦
    Fin.cases (ρ (eS a).1).contMDiff
      (fun j ↦ contMDiff_chart_coord_mul (ρ (eS a).1) (O.mem_atlas (eS a).1) (hρ (eS a).1) (space5Coord j)) k
  let f : W.carrier → EuclideanSpace ℝ (Fin N) := fun w ↦
    ∑ idx : Fin N, coord (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 w • stdBasis N idx
  have hf_sm : ContMDiff Model5Bdy (𝓡 N) ∞ f :=
    ContMDiff.sum fun idx _ ↦ (hcoord_sm _ _).smul contMDiff_const
  refine ⟨N, f, hf_sm, fun w v₁ v₂ hv ↦ ?_⟩
  have hsub : mfderiv Model5Bdy (𝓡 N) f w (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  suffices h0 : v₁ - v₂ = 0 from sub_eq_zero.mp h0
  set v := v₁ - v₂
  have hsum1 : ∑ i ∈ S, ρ i w = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun i hi ↦ by rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨w, hi⟩]
    exact ρ.sum_eq_one (mem_univ w)
  obtain ⟨i₀, hi₀S, hρ_ne⟩ : ∃ i ∈ S, ρ i w ≠ 0 := by
    by_contra hall; push Not at hall; linarith [Finset.sum_eq_zero hall]
  let a₀ : Fin m := eS.symm ⟨i₀, hi₀S⟩
  have ha₀ : (eS a₀).1 = i₀ := congrArg Subtype.val (eS.apply_symm_apply ⟨i₀, hi₀S⟩)
  have hw_src : w ∈ (O.chart i₀).source := hρ i₀ (subset_tsupport _ hρ_ne)
  have hproj_zero : ∀ k : Fin 6, mfderiv Model5Bdy 𝓘(ℝ) (coord a₀ k) w v = 0 := fun k ↦ by
    let idx := finProdFinEquiv (a₀, k)
    have hcomp : coord a₀ k = (EuclideanSpace.proj (𝕜 := ℝ) idx) ∘ f := funext fun z ↦ by
      change coord a₀ k z = (f z) idx
      simp only [f, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      change coord a₀ k z = coord (finProdFinEquiv.symm (finProdFinEquiv (a₀, k))).1 (finProdFinEquiv.symm (finProdFinEquiv (a₀, k))).2 z
      rw [Equiv.symm_apply_apply]
    rw [hcomp, mfderiv_comp (I := Model5Bdy) (I' := 𝓡 N) (I'' := 𝓘(ℝ)) w
      (((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp))
      ((hf_sm w).mdifferentiableAt (by simp))]
    simp only [ContinuousLinearMap.comp_apply, hsub, map_zero]
  have hdρ0 : mfderiv Model5Bdy 𝓘(ℝ) (ρ i₀) w v = 0 := by
    have h0 : coord a₀ 0 = ρ i₀ := funext fun z ↦ by simp [coord, ha₀]
    rw [← h0]; exact hproj_zero 0
  have hdchart : ∀ j : Fin 5,
      mfderiv Model5Bdy 𝓘(ℝ) (⇑(space5Coord j) ∘ (O.chart i₀).extend Model5Bdy) w v = 0 := fun j ↦ by
    have hev : coord a₀ j.succ =ᶠ[𝓝 w] (⇑(ρ i₀) * (⇑(space5Coord j) ∘ (O.chart i₀).extend Model5Bdy)) := by
      filter_upwards [(O.chart i₀).open_source.mem_nhds hw_src] with z hz; simp [coord, ha₀, hz]
    have h1 : mfderiv Model5Bdy 𝓘(ℝ) (⇑(ρ i₀) * (⇑(space5Coord j) ∘ (O.chart i₀).extend Model5Bdy)) w v = 0 := by
      rw [← hev.mfderiv_eq]; exact hproj_zero j.succ
    have hmd1 := (((ρ i₀).contMDiff w).mdifferentiableAt (by simp)).hasMFDerivAt
    have hmd2 := ((((space5Coord j).contDiff (n := ∞)).contDiffAt.contMDiffAt.comp w
      ((contMDiff_extend_chart (O.mem_atlas i₀) w hw_src).contMDiffAt
        ((O.chart i₀).open_source.mem_nhds hw_src))).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [(hmd1.mul hmd2).mfderiv] at h1
    let d1 : ℝ := mfderiv Model5Bdy 𝓘(ℝ) (ρ i₀) w v
    let d2 : ℝ := mfderiv Model5Bdy 𝓘(ℝ) (⇑(space5Coord j) ∘ (O.chart i₀).extend Model5Bdy) w v
    have h1' : ρ i₀ w * d2 + space5Coord j ((O.chart i₀).extend Model5Bdy w) * d1 = 0 := h1
    have hd1 : d1 = 0 := hdρ0
    rw [hd1, mul_zero, add_zero] at h1'
    exact (mul_eq_zero.mp h1').resolve_left hρ_ne
  have hmd_ext : MDifferentiableAt Model5Bdy 𝓘(ℝ, Space5Bdy) ((O.chart i₀).extend Model5Bdy) w :=
    ((contMDiff_extend_chart (O.mem_atlas i₀) w hw_src).contMDiffAt
      ((O.chart i₀).open_source.mem_nhds hw_src)).mdifferentiableAt (by simp)
  have hmf_ext_zero : (mfderiv Model5Bdy 𝓘(ℝ, Space5Bdy) ((O.chart i₀).extend Model5Bdy) w v : Space5Bdy) = 0 := by
    let u : Space5Bdy := mfderiv Model5Bdy 𝓘(ℝ, Space5Bdy) ((O.chart i₀).extend Model5Bdy) w v
    change u = 0; rw [← space5Coord_eq_zero_iff]; intro j
    have hcomp := mfderiv_comp (I := Model5Bdy) (I' := 𝓘(ℝ, Space5Bdy)) (I'' := 𝓘(ℝ)) w
      (((space5Coord j).contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt (by simp)) hmd_ext
    have h1 := congrArg (fun L : Space5Bdy →L[ℝ] ℝ ↦ L v) hcomp
    have hlin : mfderiv 𝓘(ℝ, Space5Bdy) 𝓘(ℝ) (space5Coord j) ((O.chart i₀).extend Model5Bdy w) = space5Coord j := by
      rw [mfderiv_eq_fderiv]; exact (space5Coord j).fderiv
    rw [hlin] at h1; exact h1.symm.trans (hdchart j)
  have hmf_eq : mfderiv Model5Bdy 𝓘(ℝ, Space5Bdy) ((O.chart i₀).extend Model5Bdy) w =
      fderivWithin ℝ (Model5Bdy.extendCoordChange (chartAt _ w) (O.chart i₀)) (Set.range Model5Bdy)
        (extChartAt Model5Bdy w w) := by
    simp only [mfderiv, hmd_ext, ↓reduceIte]; rfl
  rw [hmf_eq] at hmf_ext_zero
  have hsrc_cc : extChartAt Model5Bdy w w ∈ (Model5Bdy.extendCoordChange (chartAt _ w) (O.chart i₀)).source := by
    refine ⟨mem_extChartAt_target w, ?_⟩
    change (extChartAt Model5Bdy w).symm (extChartAt Model5Bdy w w) ∈ ((O.chart i₀).extend Model5Bdy).source
    rw [(extChartAt Model5Bdy w).left_inv (mem_extChartAt_source w), (O.chart i₀).extend_source]; exact hw_src
  have hinv := Model5Bdy.isInvertible_fderivWithin_extendCoordChange (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
    (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ w))
    (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (O.mem_atlas i₀)) hsrc_cc
  have hfd_sub : fderivWithin ℝ (Model5Bdy.extendCoordChange (chartAt _ w) (O.chart i₀))
      (Model5Bdy.extendCoordChange (chartAt _ w) (O.chart i₀)).source (extChartAt Model5Bdy w w) =
      fderivWithin ℝ (Model5Bdy.extendCoordChange (chartAt _ w) (O.chart i₀)) (Set.range Model5Bdy)
        (extChartAt Model5Bdy w w) := by
    have hnhds := Model5Bdy.extendCoordChange_source_mem_nhdsWithin' (mem_chart_source _ w) hw_src
    have hcd := Model5Bdy.contDiffOn_extendCoordChange
      (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ w))
      (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (O.mem_atlas i₀))
    exact fderivWithin_subset (fun z hz ↦ (chartAt _ w).extend_target_subset_range hz.1)
      ((Model5Bdy.uniqueDiffOn _ (mem_range_self _)).mono_nhds (nhdsWithin_le_iff.mpr hnhds))
      ((hcd.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0) _ hsrc_cc).mono_of_mem_nhdsWithin hnhds)
  rw [hfd_sub] at hinv
  exact hinv.injective (hmf_ext_zero.trans (map_zero _).symm)

/-- Chain rule relating chart derivatives of `f` to `mfderiv f ∘ chartTangentDeriv`. -/
lemma fderivWithin_comp_chart_eq {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) W]
    [IsManifold Model5Bdy ∞ W] {N' : ℕ}
    {f : W → EuclideanSpace ℝ (Fin N')} (hf : ContMDiff Model5Bdy (𝓡 N') ∞ f)
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas _ W) {w : W} (hw : w ∈ e.source) (v : Space5Bdy) :
    fderivWithin ℝ (f ∘ (e.extend Model5Bdy).symm) (Set.range Model5Bdy) (e.extend Model5Bdy w) v =
      mfderiv Model5Bdy (𝓡 N') f w (chartTangentDeriv Model5Bdy e (e.extend Model5Bdy w) v) := by
  let p := e.extend Model5Bdy w
  have hp_left : (e.extend Model5Bdy).symm p = w :=
    (e.extend Model5Bdy).left_inv (by rw [e.extend_source]; exact hw)
  have hp_rg : p ∈ Set.range Model5Bdy :=
    e.extend_target_subset_range ((e.extend Model5Bdy).map_source (by rw [e.extend_source]; exact hw))
  have huniq : UniqueDiffWithinAt ℝ (Set.range Model5Bdy) p := Model5Bdy.uniqueDiffOn p hp_rg
  let τ := Model5Bdy.extendCoordChange e (chartAt _ w)
  have hτ_nhds : τ.source ∈ 𝓝[Set.range Model5Bdy] p :=
    Model5Bdy.extendCoordChange_source_mem_nhdsWithin' hw (mem_chart_source _ w)
  have hp_src : p ∈ τ.source := mem_of_mem_nhdsWithin hp_rg hτ_nhds
  have hτ_val : τ p = extChartAt Model5Bdy w w := by
    change extChartAt Model5Bdy w ((e.extend Model5Bdy).symm p) = _; rw [hp_left]
  have hτ_diff : HasFDerivWithinAt τ (fderivWithin ℝ τ (Set.range Model5Bdy) p) (Set.range Model5Bdy) p :=
    (((Model5Bdy.contDiffOn_extendCoordChange (subset_maximalAtlas (I := Model5Bdy) (n := ∞) he)
      (subset_maximalAtlas (I := Model5Bdy) (n := ∞) (chart_mem_atlas _ w))).differentiableOn
      (by simp : (∞ : WithTop ℕ∞) ≠ 0) p hp_src).mono_of_mem_nhdsWithin hτ_nhds).hasFDerivWithinAt
  have hmd : MDifferentiableAt Model5Bdy (𝓡 N') f w := (hf w).mdifferentiableAt (by simp)
  let dfw : Space5Bdy →L[ℝ] EuclideanSpace ℝ (Fin N') := mfderiv Model5Bdy (𝓡 N') f w
  have hf_diff : HasFDerivWithinAt (f ∘ (extChartAt Model5Bdy w).symm) dfw (Set.range Model5Bdy) (extChartAt Model5Bdy w w) := by
    have h1 := hmd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
    have hmf : dfw = fderivWithin ℝ (f ∘ (extChartAt Model5Bdy w).symm) (Set.range Model5Bdy) (extChartAt Model5Bdy w w) := by
      dsimp only [dfw]; simp only [mfderiv, hmd, ↓reduceIte]; rfl
    rwa [hmf]
  have hcomp : HasFDerivWithinAt ((f ∘ (extChartAt Model5Bdy w).symm) ∘ τ)
      (dfw.comp (fderivWithin ℝ τ (Set.range Model5Bdy) p)) (Set.range Model5Bdy) p :=
    (hτ_val.symm ▸ hf_diff).comp p hτ_diff (fun _ _ ↦ mem_range_self _)
  have hev : ((f ∘ (extChartAt Model5Bdy w).symm) ∘ τ) =ᶠ[𝓝[Set.range Model5Bdy] p]
      (f ∘ (e.extend Model5Bdy).symm) := by
    filter_upwards [hτ_nhds] with z hz
    have hz2 : (e.extend Model5Bdy).symm z ∈ (chartAt (ModelProd (EuclideanSpace ℝ (Fin 4)) (EuclideanHalfSpace 1)) w).source := by
      have h := hz.2; rwa [OpenPartialHomeomorph.extend_source] at h
    change f ((extChartAt Model5Bdy w).symm (extChartAt Model5Bdy w ((e.extend Model5Bdy).symm z))) = _
    rw [(extChartAt Model5Bdy w).left_inv (by rw [extChartAt_source]; exact hz2)]; rfl
  have hval_eq : ((f ∘ (extChartAt Model5Bdy w).symm) ∘ τ) p = (f ∘ (e.extend Model5Bdy).symm) p := by
    change f ((extChartAt Model5Bdy w).symm (extChartAt Model5Bdy w ((e.extend Model5Bdy).symm p))) = f ((e.extend Model5Bdy).symm p)
    rw [hp_left, (extChartAt Model5Bdy w).left_inv (mem_extChartAt_source w)]
  have hfd := (hcomp.congr_of_eventuallyEq hev.symm hval_eq.symm).fderivWithin huniq
  have hctd : chartTangentDeriv Model5Bdy e p v = fderivWithin ℝ τ (Set.range Model5Bdy) p v := by
    dsimp only [chartTangentDeriv]; rw [hp_left]; rfl
  rw [hctd]; exact congrArg (fun L : Space5Bdy →L[ℝ] EuclideanSpace ℝ (Fin N') ↦ L v) hfd

end Helpers

/-! ### 2. Smooth Orthonormal Tangent Frames, Connection `CW`, and Inward Normal `V_norm` -/

section TangentFrameData

/-- Bundled immersion, smooth Gram–Schmidt orthonormal frames, rank-5 orthogonal bundle connection
on `TW`, and global smooth inward normal field along `∂W`. -/
structure BoundaryTangentFrameData (W : OrientedCompactManifoldWithBoundary 4) where
  N : ℕ
  f : W.carrier → EuclideanSpace ℝ (Fin N)
  f_smooth : ContMDiff Model5Bdy (𝓡 N) ∞ f
  f_imm : ∀ w : W.carrier, Function.Injective (mfderiv Model5Bdy (𝓡 N) f w)
  eW : ∀ α : W.orientedAtlas.ι, Fin 5 → ↥(⟨(W.orientedAtlas.chart α).source, (W.orientedAtlas.chart α).open_source⟩ : Opens W.carrier) → EuclideanSpace ℝ (Fin N)
  eW_smooth : ∀ α i, ContMDiff Model5Bdy (𝓡 N) ∞ (eW α i)
  eW_orth : ∀ α x i j, inner ℝ (eW α i x) (eW α j x) = if i = j then 1 else 0
  eW_span : ∀ α x, Submodule.span ℝ (Set.range (fun i ↦ eW α i x)) =
    LinearMap.range (mfderiv Model5Bdy (𝓡 N) f x.1).toLinearMap
  CW : SmoothOrthogonalBundleConnection Model5Bdy W.carrier 5
  CW_ι : CW.atlas.ι = W.orientedAtlas.ι
  CW_U : ∀ α : W.orientedAtlas.ι, CW.atlas.U (CW_ι.symm ▸ α) = ⟨(W.orientedAtlas.chart α).source, (W.orientedAtlas.chart α).open_source⟩
  CW_g : ∀ β α i j (w : W.carrier) (hα : w ∈ (W.orientedAtlas.chart α).source) (hβ : w ∈ (W.orientedAtlas.chart β).source),
    CW.atlas.g (CW_ι.symm ▸ β) (CW_ι.symm ▸ α) i j
      ⟨w, by rw [CW_U α]; exact hα, by rw [CW_U β]; exact hβ⟩ =
      inner ℝ (eW β i ⟨w, hβ⟩) (eW α j ⟨w, hα⟩)
  V_norm : W.carrier → EuclideanSpace ℝ (Fin N)
  V_norm_smooth : ContMDiff Model5Bdy (𝓡 N) ∞ V_norm
  u_norm : W.carrier → Space5Bdy
  V_eq_df : ∀ w : W.carrier, V_norm w = mfderiv Model5Bdy (𝓡 N) f w (u_norm w)
  u_norm_pos : ∀ q : (boundaryOf W).carrier, 0 < (u_norm q.1).2 0

/-- Constructs `BoundaryTangentFrameData W` for any compact Hausdorff smooth oriented 5-manifold
with boundary `W`. -/
theorem exists_boundaryTangentFrameData (W : OrientedCompactManifoldWithBoundary 4) :
    Nonempty (BoundaryTangentFrameData W) := by
  let O := W.orientedAtlas; let J := Model5Bdy
  obtain ⟨N, f, hf_sm, hf_imm⟩ := exists_smooth_immersion_bdy W
  let df (w : W.carrier) : Space5Bdy →L[ℝ] EuclideanSpace ℝ (Fin N) := mfderiv J (𝓡 N) f w
  let U_W : O.ι → Opens W.carrier := fun α ↦ ⟨(O.chart α).source, (O.chart α).open_source⟩
  let w_raw (α : O.ι) (k : Fin 5) (w : W.carrier) : EuclideanSpace ℝ (Fin N) :=
    fderivWithin ℝ (f ∘ ((O.chart α).extend J).symm) (Set.range J) ((O.chart α).extend J w) (halfSpaceBasis 4 k)
  have hw_raw_on : ∀ α k, ContMDiffOn J (𝓡 N) ∞ (w_raw α k) (O.chart α).source := fun α k ↦ by
    let e := O.chart α
    have hF_cd : ContDiffOn ℝ ∞ (f ∘ (e.extend J).symm) ((e.extend J) '' e.source) := by
      simpa [chartAt_self_eq] using (contMDiffOn_iff_of_mem_maximalAtlas'
        (subset_maximalAtlas (I := J) (n := ∞) (O.mem_atlas α))
        (subset_maximalAtlas (I := 𝓡 N) (n := ∞) (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin N))))
        Subset.rfl (fun _ _ ↦ mem_univ _)).mp (hf_sm.contMDiffOn (s := e.source))
    have happ_cd : ContDiffOn ℝ ∞
        (fun z ↦ fderivWithin ℝ (f ∘ (e.extend J).symm) (Set.range J) z (halfSpaceBasis 4 k))
        ((e.extend J) '' e.source) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) (halfSpaceBasis 4 k)).contDiff (n := ∞)).contDiffOn.comp
        (contDiffOn_fderivWithin_range_of_open_image J e.open_source Subset.rfl hF_cd) (fun _ _ ↦ mem_univ _)
    exact happ_cd.contMDiffOn.comp (contMDiff_extend_chart (O.mem_atlas α)) (fun z hz ↦ ⟨z, hz, rfl⟩)
  let w_frame (α : O.ι) (k : Fin 5) (x : ↥(U_W α)) : EuclideanSpace ℝ (Fin N) := w_raw α k x.1
  have hw_frame_sm : ∀ α k, ContMDiff J (𝓡 N) ∞ (w_frame α k) := fun α k ↦
    (hw_raw_on α k).comp_contMDiff (contMDiff_opensVal (U_W α)) (fun x ↦ x.2)
  have hctd_bij : ∀ (α : O.ι) (x : ↥(U_W α)),
      Function.Bijective (chartTangentDeriv J (O.chart α) ((O.chart α).extend J x.1)) := fun α x ↦ by
    let e := O.chart α; let p := e.extend J x.1
    have hp_left : (e.extend J).symm p = x.1 := (e.extend J).left_inv (by rw [e.extend_source]; exact x.2)
    have hp_rg : p ∈ Set.range J := e.extend_target_subset_range ((e.extend J).map_source (by rw [e.extend_source]; exact x.2))
    have hτ_nhds : (J.extendCoordChange e (chartAt _ x.1)).source ∈ 𝓝[Set.range J] p :=
      J.extendCoordChange_source_mem_nhdsWithin' x.2 (mem_chart_source _ x.1)
    have hp_src : p ∈ (J.extendCoordChange e (chartAt _ x.1)).source := mem_of_mem_nhdsWithin hp_rg hτ_nhds
    have hinv := J.isInvertible_fderivWithin_extendCoordChange (WithTop.coe_ne_zero.mpr ENat.top_ne_zero)
      (subset_maximalAtlas (I := J) (n := ∞) (O.mem_atlas α))
      (subset_maximalAtlas (I := J) (n := ∞) (chart_mem_atlas _ x.1)) hp_src
    have hfd_sub : fderivWithin ℝ (J.extendCoordChange e (chartAt _ x.1))
        (J.extendCoordChange e (chartAt _ x.1)).source p =
        fderivWithin ℝ (J.extendCoordChange e (chartAt _ x.1)) (Set.range J) p :=
      fderivWithin_subset (fun z hz ↦ e.extend_target_subset_range hz.1)
        ((J.uniqueDiffOn _ hp_rg).mono_nhds (nhdsWithin_le_iff.mpr hτ_nhds))
        (((J.contDiffOn_extendCoordChange (subset_maximalAtlas (I := J) (n := ∞) (O.mem_atlas α))
          (subset_maximalAtlas (I := J) (n := ∞) (chart_mem_atlas _ x.1))).differentiableOn
          (by simp : (∞ : WithTop ℕ∞) ≠ 0) _ hp_src).mono_of_mem_nhdsWithin hτ_nhds)
    rw [hfd_sub] at hinv
    have hctd : chartTangentDeriv J e p = fderivWithin ℝ (J.extendCoordChange e (chartAt _ x.1)) (Set.range J) p :=
      ContinuousLinearMap.ext fun v ↦ by dsimp only [chartTangentDeriv]; rw [hp_left]; rfl
    rw [hctd]; exact ⟨hinv.injective, hinv.surjective⟩
  have hframe_W : ∀ α : O.ι, ∃ e : Fin 5 → ↥(U_W α) → EuclideanSpace ℝ (Fin N),
      (∀ i, ContMDiff J (𝓡 N) ∞ (e i)) ∧ (∀ x i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) ∧
      (∀ x, Submodule.span ℝ (Set.range (fun i ↦ e i x)) = LinearMap.range (df x.1).toLinearMap) := fun α ↦ by
    have hw_eq : ∀ (x : ↥(U_W α)) (k : Fin 5),
        w_frame α k x = df x.1 (chartTangentDeriv J (O.chart α) ((O.chart α).extend J x.1) (halfSpaceBasis 4 k)) :=
      fun x k ↦ fderivWithin_comp_chart_eq hf_sm (O.mem_atlas α) x.2 (halfSpaceBasis 4 k)
    have hw_indep : ∀ x : ↥(U_W α), LinearIndependent ℝ (fun k ↦ w_frame α k x) := fun x ↦ by
      rw [show (fun k ↦ w_frame α k x) =
          (fun k ↦ ((df x.1).comp (chartTangentDeriv J (O.chart α) ((O.chart α).extend J x.1))).toLinearMap
            (halfSpaceBasis 4 k)) from funext (hw_eq x)]
      exact (halfSpaceBasis 4).linearIndependent.map' _
        (LinearMap.ker_eq_bot.mpr ((hf_imm x.1).comp (hctd_bij α x).1))
    obtain ⟨e, he_sm, he_orth, he_span⟩ := smooth_gram_schmidt_bd (w_frame α) (hw_frame_sm α) hw_indep 5 le_rfl
    refine ⟨e, he_sm, he_orth, fun x ↦ ?_⟩
    rw [he_span x]
    let Lx : Space5Bdy →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (df x.1).comp (chartTangentDeriv J (O.chart α) ((O.chart α).extend J x.1))
    have hmap := Submodule.map_span Lx.toLinearMap (Set.range (halfSpaceBasis 4))
    rw [← Set.range_comp, (halfSpaceBasis 4).span_eq, Submodule.map_top] at hmap
    have hrange_w : Submodule.span ℝ (Set.range (fun k : Fin 5 ↦ w_frame α k x)) = LinearMap.range Lx.toLinearMap := by
      rw [hmap]; congr 1; ext u
      simp only [Set.mem_range, Function.comp_apply, ContinuousLinearMap.coe_coe]
      exact exists_congr fun k ↦ by rw [hw_eq x k]; rfl
    refine hrange_w.trans ?_; ext u; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨_, hv⟩, fun ⟨v, hv⟩ ↦ let ⟨y, hy⟩ := (hctd_bij α x).2 v; ⟨y, show df x.1 (chartTangentDeriv J (O.chart α) ((O.chart α).extend J x.1) y) = u by rw [hy, hv]⟩⟩
  choose eW heW_sm heW_orth heW_span using hframe_W
  have hparseval : ∀ (α : O.ι) (w : W.carrier) (hα : w ∈ U_W α) (u : EuclideanSpace ℝ (Fin N)),
      u ∈ LinearMap.range (df w).toLinearMap →
      u = ∑ s : Fin 5, inner ℝ (eW α s ⟨w, hα⟩) u • eW α s ⟨w, hα⟩ :=
    fun α w hα u hu ↦ eq_sum_inner_of_orthonormal_span_bd (heW_orth α ⟨w, hα⟩) (heW_span α ⟨w, hα⟩ ▸ hu)
  have heW_mem : ∀ (α : O.ι) (x : ↥(U_W α)) (i : Fin 5), eW α i x ∈ LinearMap.range (df x.1).toLinearMap :=
    fun α x i ↦ heW_span α x ▸ Submodule.subset_span ⟨i, rfl⟩
  let B_W : SmoothOrthogonalBundleAtlas J W.carrier 5 :=
    { ι := O.ι, U := U_W, covers := O.covers
      g := fun β α i j ↦
        ⟨fun x ↦ inner ℝ (eW β i ⟨x.1, x.2.2⟩) (eW α j ⟨x.1, x.2.1⟩),
          contMDiff_inner_euclid_bd ((heW_sm β i).comp (contMDiff_opensInterR _ _))
            ((heW_sm α j).comp (contMDiff_opensInterL _ _))⟩
      g_orth := fun β α x ↦ by
        have hxα : x.1 ∈ U_W α := x.2.1; have hxβ : x.1 ∈ U_W β := x.2.2
        constructor <;> ext i j
        · have h2 := congrArg (fun u ↦ inner ℝ (eW α i ⟨x.1, hxα⟩) u)
            (hparseval β x.1 hxβ (eW α j ⟨x.1, hxα⟩) (heW_mem α ⟨x.1, hxα⟩ j))
          rw [inner_sum] at h2; simp only [inner_smul_right] at h2
          change ∑ k : Fin 5, inner ℝ (eW β k ⟨x.1, hxβ⟩) (eW α i ⟨x.1, hxα⟩) *
            inner ℝ (eW β k ⟨x.1, hxβ⟩) (eW α j ⟨x.1, hxα⟩) = if i = j then 1 else 0
          rw [← heW_orth α ⟨x.1, hxα⟩ i j, h2]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (eW α i _)]; ring
        · have h2 := congrArg (fun u ↦ inner ℝ (eW β i ⟨x.1, hxβ⟩) u)
            (hparseval α x.1 hxα (eW β j ⟨x.1, hxβ⟩) (heW_mem β ⟨x.1, hxβ⟩ j))
          rw [inner_sum] at h2; simp only [inner_smul_right] at h2
          change ∑ k : Fin 5, inner ℝ (eW β i ⟨x.1, hxβ⟩) (eW α k ⟨x.1, hxα⟩) *
            inner ℝ (eW β j ⟨x.1, hxβ⟩) (eW α k ⟨x.1, hxα⟩) = if i = j then 1 else 0
          rw [← heW_orth β ⟨x.1, hxβ⟩ i j, h2]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (eW β j _)]; ring
      g_self := fun α x ↦ Matrix.ext fun i j ↦ heW_orth α ⟨x.1, x.2.1⟩ i j
      g_cocycle := fun γ β α w hα hβ hγ ↦ Matrix.ext fun i j ↦ by
        have h2 := congrArg (fun u ↦ inner ℝ (eW γ i ⟨w, hγ⟩) u)
          (hparseval β w hβ (eW α j ⟨w, hα⟩) (heW_mem α ⟨w, hα⟩ j))
        rw [inner_sum] at h2; simp only [inner_smul_right] at h2
        change ∑ k : Fin 5, inner ℝ (eW γ i ⟨w, hγ⟩) (eW β k ⟨w, hβ⟩) *
          inner ℝ (eW β k ⟨w, hβ⟩) (eW α j ⟨w, hα⟩) = inner ℝ (eW γ i ⟨w, hγ⟩) (eW α j ⟨w, hα⟩)
        rw [h2]; exact Finset.sum_congr rfl fun k _ ↦ by ring }
  obtain ⟨CW, hCW_atlas⟩ := exists_connection_of_atlas B_W
  rcases CW with ⟨atlasW, connW, skewW, lawW⟩
  dsimp only at hCW_atlas; subst hCW_atlas
  let ρ := Classical.choose (exists_pou_subordinate J O)
  have hρ := Classical.choose_spec (exists_pou_subordinate J O)
  let S := (finite_nonempty_support_pou J O ρ).toFinset
  let V_norm : W.carrier → EuclideanSpace ℝ (Fin N) := fun w ↦
    ∑ i ∈ S, if w ∈ (O.chart i).source then ρ i w • w_raw i (Fin.last 4) w else 0
  have hV_norm_sm : ContMDiff J (𝓡 N) ∞ V_norm := ContMDiff.sum fun i _ w ↦ by
    by_cases hw : w ∈ (O.chart i).source
    · exact ((ρ i).contMDiff w |>.smul ((hw_raw_on i (Fin.last 4) w hw).contMDiffAt
        ((O.chart i).open_source.mem_nhds hw))).congr_of_eventuallyEq (by
          filter_upwards [(O.chart i).open_source.mem_nhds hw] with z hz; simp [hz])
    · exact (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N)))).congr_of_eventuallyEq (by
        filter_upwards [(isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds fun h ↦ hw (hρ i h)] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz])
  let ctdVec (i : O.ι) (w : W.carrier) : Space5Bdy :=
    chartTangentDeriv J (O.chart i) ((O.chart i).extend J w) (0, unitVec1)
  let u_norm (w : W.carrier) : Space5Bdy :=
    ∑ i ∈ S, if w ∈ (O.chart i).source then ρ i w • ctdVec i w else 0
  have hV_eq_df : ∀ w : W.carrier, V_norm w = df w (u_norm w) := fun w ↦ by
    simp only [V_norm, u_norm, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : w ∈ (O.chart i).source
    · rw [if_pos h, if_pos h, map_smul]; congr 1
      have h1 := fderivWithin_comp_chart_eq hf_sm (O.mem_atlas i) h (0, unitVec1)
      change fderivWithin ℝ (f ∘ ((O.chart i).extend Model5Bdy).symm) (Set.range Model5Bdy)
        ((O.chart i).extend Model5Bdy w) (halfSpaceBasis 4 (Fin.last 4)) =
        mfderiv Model5Bdy (𝓡 N) f w (chartTangentDeriv Model5Bdy (O.chart i) ((O.chart i).extend Model5Bdy w) (0, unitVec1))
      rw [halfSpaceBasis_last 4]; exact h1
    · rw [if_neg h, if_neg h, map_zero]
  have hu_norm_pos : ∀ q : (boundaryOf W).carrier, 0 < (u_norm q.1).2 0 := fun q ↦ by
    have hsum1 : ∑ i ∈ S, ρ i q.1 = 1 := by
      rw [← finsum_eq_sum_of_support_subset _ fun i hi ↦ by rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨q.1, hi⟩]
      exact ρ.sum_eq_one (mem_univ q.1)
    obtain ⟨i₀, hi₀S, hi₀_pos⟩ : ∃ i ∈ S, 0 < ρ i q.1 := by
      by_contra hall; push Not at hall; linarith [Finset.sum_nonpos fun i hi ↦ hall i hi]
    have hterm_pos : ∀ i ∈ S, 0 < ρ i q.1 →
        0 < (if q.1 ∈ (O.chart i).source then ρ i q.1 • ctdVec i q.1 else 0).2 0 := fun i _ hpos ↦ by
      have hsrc : q.1 ∈ (O.chart i).source := hρ i (subset_tsupport _ hpos.ne')
      rw [if_pos hsrc]
      have hp_left : ((O.chart i).extend J).symm ((O.chart i).extend J q.1) = q.1 :=
        ((O.chart i).extend J).left_inv (by rw [(O.chart i).extend_source]; exact hsrc)
      have hnpos : 0 < (ctdVec i q.1).2 0 := by
        dsimp only [ctdVec, chartTangentDeriv]; rw [hp_left]
        exact fderivWithin_coordChange_normal_pos (O.mem_atlas i) (chart_mem_atlas _ q.1) hsrc (mem_chart_source _ q.1) q.2
      exact mul_pos hpos hnpos
    have hterm_nonneg : ∀ i ∈ S,
        0 ≤ (if q.1 ∈ (O.chart i).source then ρ i q.1 • ctdVec i q.1 else 0).2 0 := fun i hi ↦ by
      by_cases hpos : 0 < ρ i q.1
      · exact (hterm_pos i hi hpos).le
      · have h0 : ρ i q.1 = 0 := le_antisymm (not_lt.mp hpos) (ρ.nonneg i q.1)
        by_cases hsrc : q.1 ∈ (O.chart i).source
        · rw [if_pos hsrc, h0, zero_smul]; exact le_rfl
        · rw [if_neg hsrc]; exact le_rfl
    have heq : (u_norm q.1).2 0 = ∑ i ∈ S, (if q.1 ∈ (O.chart i).source then ρ i q.1 • ctdVec i q.1 else 0).2 0 := by
      simp only [u_norm, Prod.snd_sum, WithLp.ofLp_sum, Finset.sum_apply]
    rw [heq]; exact Finset.sum_pos' hterm_nonneg ⟨i₀, hi₀S, hterm_pos i₀ hi₀S hi₀_pos⟩
  exact ⟨{
    N := N, f := f, f_smooth := hf_sm, f_imm := hf_imm,
    eW := eW, eW_smooth := heW_sm, eW_orth := heW_orth, eW_span := heW_span,
    CW := ⟨B_W, connW, skewW, lawW⟩, CW_ι := rfl, CW_U := fun _ ↦ rfl, CW_g := fun _ _ _ _ _ _ _ ↦ rfl,
    V_norm := V_norm, V_norm_smooth := hV_norm_sm, u_norm := u_norm, V_eq_df := hV_eq_df, u_norm_pos := hu_norm_pos }⟩

end TangentFrameData

end SymmetryPhysics.Topology.GeometricBordism
