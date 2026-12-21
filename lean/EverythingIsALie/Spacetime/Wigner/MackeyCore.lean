/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.TranslationSpectralMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Shared Infrastructure for Intertwiners of Induced Poincaré Systems

1. **Systems of Imprimitivity & Orthogonal Projections:** Intertwiners, unitary equivalences,
   joint irreducibility, little-group irreducibility, and projection commutation lemmas.
2. **`L²` Indicator PVMs, Constant Multipliers & Pointwise Extraction:** `indMulOp`, `chartPVM`,
   `constMulCLM`, `constMulLIE`, generic irreducibility/equivalence reductions, and
   `intertwiner_eq_pointwise_of_comm_indMul` for finite-dimensional fibers.
3. **Iwasawa `AN` Subgroup `B ⊂ SL(2, ℂ)` & Fubini Constancy:** `volume_image_eq_zero_iff_of_det_pos`,
   3-parameter lower-triangular subgroup `bMat`/`bMul`, `ae_const_of_bMul_invariant`, and
   `eq_const_of_ae_eq_of_continuousAt`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: Systems of Imprimitivity & Orthogonal Projections -/

section Systems
variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Bounded intertwiner between two Poincaré systems of imprimitivity `(U₁, P₁)` and `(U₂, P₂)`. -/
def IntertwinesSystem {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (P₁ : CovariantMomentumPVM U₁) (P₂ : CovariantMomentumPVM U₂) (T : H₁ →L[ℂ] H₂) : Prop :=
  (∀ g : PoincareCover, T ∘L (U₁ g).toContinuousLinearMap = (U₂ g).toContinuousLinearMap ∘L T) ∧
  (∀ s : Set Momentum, MeasurableSet s → T ∘L P₁.E s = P₂.E s ∘L T)
/-- Unitary equivalence between two systems of imprimitivity `(U₁, P₁)` and `(U₂, P₂)`. -/
def IsSystemEquiv {U₁ : PoincareCover →* (H₁ →ₗᵢ[ℂ] H₁)} {U₂ : PoincareCover →* (H₂ →ₗᵢ[ℂ] H₂)}
    (P₁ : CovariantMomentumPVM U₁) (P₂ : CovariantMomentumPVM U₂) (W : H₁ ≃ₗᵢ[ℂ] H₂) : Prop :=
  IntertwinesSystem P₁ P₂ W.toLinearIsometry.toContinuousLinearMap
/-- Joint irreducibility of a system of imprimitivity `(U, P)` on closed subspaces. -/
def IsSystemIrreducible {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U) : Prop :=
  Nontrivial H ∧ ∀ (S : Submodule ℂ H), IsClosed (S : Set H) →
    (∀ g : PoincareCover, ∀ ψ ∈ S, U g ψ ∈ S) →
    (∀ s : Set Momentum, MeasurableSet s → ∀ ψ ∈ S, P.E s ψ ∈ S) → S = ⊥ ∨ S = ⊤
/-- Unitary irreducibility of a group representation `σ : G →* (K →ₗᵢ[ℂ] K)` on closed subspaces. -/
def IsUnitaryIrreducible {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ : G →* (K →ₗᵢ[ℂ] K)) : Prop :=
  Nontrivial K ∧ ∀ (S : Submodule ℂ K), IsClosed (S : Set K) → (∀ g : G, ∀ v ∈ S, σ g v ∈ S) → S = ⊥ ∨ S = ⊤
/-- Little-group intertwiner between unitary representations `σ₁, σ₂` of `G`. -/
def IntertwinesRep {G K₁ K₂ : Type*} [Group G] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (σ₁ : G →* (K₁ →ₗᵢ[ℂ] K₁)) (σ₂ : G →* (K₂ →ₗᵢ[ℂ] K₂)) (T₀ : K₁ →L[ℂ] K₂) : Prop :=
  ∀ g : G, T₀ ∘L (σ₁ g).toContinuousLinearMap = (σ₂ g).toContinuousLinearMap ∘L T₀
/-- Unitary equivalence between unitary representations `σ₁, σ₂` of `G`. -/
def IsUnitaryEquiv {G K₁ K₂ : Type*} [Group G] [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (σ₁ : G →* (K₁ →ₗᵢ[ℂ] K₁)) (σ₂ : G →* (K₂ →ₗᵢ[ℂ] K₂)) (W₀ : K₁ ≃ₗᵢ[ℂ] K₂) : Prop :=
  IntertwinesRep σ₁ σ₂ W₀.toLinearIsometry.toContinuousLinearMap

private lemma starProjection_zero_of_mem_orth {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : Submodule ℂ K) [S.HasOrthogonalProjection] {y : K} (hy : y ∈ Sᗮ) : S.starProjection y = 0 :=
  (Submodule.mem_bot ℂ).mp (Submodule.inf_orthogonal_eq_bot (K := S) ▸
    ⟨Submodule.starProjection_apply_mem S y, by simpa using Sᗮ.sub_mem hy (Submodule.sub_starProjection_mem_orthogonal (K := S) y)⟩)

lemma starProjection_selfAdj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : Submodule ℂ K) [S.HasOrthogonalProjection] :
    ContinuousLinearMap.adjoint S.starProjection = S.starProjection :=
  ((ContinuousLinearMap.eq_adjoint_iff S.starProjection S.starProjection).mpr fun x y => by
    have h1 : ⟪S.starProjection x, Sᗮ.starProjection y⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem S x) (Submodule.starProjection_apply_mem Sᗮ y)
    have h2 : ⟪Sᗮ.starProjection x, S.starProjection y⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem S y) (Submodule.starProjection_apply_mem Sᗮ x)
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := S) y, inner_add_right, h1, add_zero]
    conv_rhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := S) x, inner_add_left, h2, add_zero]).symm

private lemma starProjection_comm_of_inv_orth {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (S : Submodule ℂ K) [S.HasOrthogonalProjection] {A : K →L[ℂ] K}
    (hS : ∀ v ∈ S, A v ∈ S) (hO : ∀ y ∈ Sᗮ, A y ∈ Sᗮ) : S.starProjection ∘L A = A ∘L S.starProjection :=
  ContinuousLinearMap.ext fun v => by
    conv_lhs => rw [ContinuousLinearMap.comp_apply, ← Submodule.starProjection_add_starProjection_orthogonal (K := S) v, map_add, map_add]
    rw [Submodule.starProjection_eq_self_iff.mpr (hS _ (Submodule.starProjection_apply_mem S v)),
      starProjection_zero_of_mem_orth S (hO _ (Submodule.starProjection_apply_mem Sᗮ v)), add_zero]; rfl

lemma starProjection_comm_unitary {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (σ : G →* (K →ₗᵢ[ℂ] K)) (S : Submodule ℂ K) [S.HasOrthogonalProjection] :
    (∀ g : G, ∀ v ∈ S, σ g v ∈ S) ↔
      ∀ g : G, S.starProjection ∘L (σ g).toContinuousLinearMap = (σ g).toContinuousLinearMap ∘L S.starProjection :=
  ⟨fun hinv g => starProjection_comm_of_inv_orth S (hinv g) fun y hy => by
      rw [Submodule.mem_orthogonal] at hy ⊢; intro x hx
      have h1 : σ g (σ g⁻¹ x) = x := by simpa using congr_arg (fun L : K →ₗᵢ[ℂ] K => L x) (by rw [← map_mul, mul_inv_cancel, map_one] : σ g * σ g⁻¹ = 1)
      rw [← h1]; change ⟪σ g (σ g⁻¹ x), σ g y⟫_ℂ = 0; rw [(σ g).inner_map_map]; exact hy (σ g⁻¹ x) (hinv g⁻¹ x hx),
   fun hcomm g v hv => Submodule.starProjection_eq_self_iff.mp (by simpa [Submodule.starProjection_eq_self_iff.mpr hv] using congr_arg (fun L : K →L[ℂ] K => L v) (hcomm g))⟩

lemma starProjection_comm_selfAdj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {E : K →L[ℂ] K} (hE : ContinuousLinearMap.adjoint E = E) (S : Submodule ℂ K) [S.HasOrthogonalProjection] :
    (∀ v ∈ S, E v ∈ S) ↔ S.starProjection ∘L E = E ∘L S.starProjection :=
  ⟨fun hinv => starProjection_comm_of_inv_orth S hinv fun y hy => by
      rw [Submodule.mem_orthogonal] at hy ⊢; intro x hx; rw [← ContinuousLinearMap.adjoint_inner_left E, hE]; exact hy (E x) (hinv x hx),
   fun hcomm v hv => Submodule.starProjection_eq_self_iff.mp (by simpa [Submodule.starProjection_eq_self_iff.mpr hv] using congr_arg (fun L : K →L[ℂ] K => L v) hcomm)⟩

lemma range_proj_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : K →L[ℂ] K} (hidem : Q ∘L Q = Q) (hsa : ContinuousLinearMap.adjoint Q = Q) :
    IsClosed (LinearMap.range Q.toLinearMap : Set K) ∧
      ∀ (_ : (LinearMap.range Q.toLinearMap).HasOrthogonalProjection), (LinearMap.range Q.toLinearMap).starProjection = Q := by
  let S := LinearMap.range Q.toLinearMap
  have hmem (v : K) : v ∈ S ↔ Q v = v := ⟨fun ⟨x, hx⟩ => by rw [← hx]; exact congr_arg (fun L : K →L[ℂ] K => L x) hidem, fun h => ⟨v, h⟩⟩
  refine ⟨by rw [show (S : Set K) = {v | Q v = v} from Set.ext hmem]; exact isClosed_eq Q.continuous continuous_id,
    fun _ => ContinuousLinearMap.ext fun v => ?_⟩
  have hperp : v - Q v ∈ Sᗮ := (Submodule.mem_orthogonal _ _).mpr fun u hu => by rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left Q, hsa, (hmem u).mp hu, sub_self]
  conv_lhs => rw [show v = Q v + (v - Q v) by abel, map_add, Submodule.starProjection_eq_self_iff.mpr (⟨v, rfl⟩ : Q v ∈ S), starProjection_zero_of_mem_orth S hperp, add_zero]

end Systems

/-! ### Section 2: `L²` Chart PVMs, Constant Fiber Multipliers & Pointwise Extraction -/

section L2Ops
variable {E K₁ K₂ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
  {μ : Measure (Fin 3 → ℝ)}

omit [InnerProductSpace ℂ E] in
private lemma memLp_ind {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) (ψ : Lp E 2 μ) : MemLp (t.indicator ψ) 2 μ :=
  ⟨(Lp.aestronglyMeasurable ψ).indicator ht,
    (eLpNorm_mono_ae (ae_of_all _ fun q => by by_cases hq : q ∈ t <;> simp [Set.indicator, hq])).trans_lt (Lp.eLpNorm_lt_top ψ)⟩

/-- Pointwise multiplication by the indicator of a measurable set on `Lp E 2 μ`. -/
def indMulOp (μ : Measure (Fin 3 → ℝ)) (t : Set (Fin 3 → ℝ)) : Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  open Classical in if ht : MeasurableSet t then LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_ind ht ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext (by
        filter_upwards [(memLp_ind ht (ψ₁ + ψ₂)).coeFn_toLp, (memLp_ind ht ψ₁).coeFn_toLp, (memLp_ind ht ψ₂).coeFn_toLp,
          Lp.coeFn_add ψ₁ ψ₂, Lp.coeFn_add ((memLp_ind ht ψ₁).toLp _) ((memLp_ind ht ψ₂).toLp _)] with q h12 h1 h2 ha1 ha2
        rw [h12, ha2, Pi.add_apply, h1, h2]; by_cases hq : q ∈ t <;> [exact (by simp only [Set.indicator_of_mem hq]; exact ha1); simp [Set.indicator_of_notMem hq]])
      map_smul' := fun c ψ => Lp.ext (by
        filter_upwards [(memLp_ind ht (c • ψ)).coeFn_toLp, (memLp_ind ht ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
          Lp.coeFn_smul c ((memLp_ind ht ψ).toLp _)] with q h1 h2 hs1 hs2
        rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2]; by_cases hq : q ∈ t <;> [exact (by simp only [Set.indicator_of_mem hq]; exact hs1); simp [Set.indicator_of_notMem hq]]) }
    1 (fun ψ => by rw [one_mul]; change ‖(memLp_ind ht ψ).toLp _‖ ≤ ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]
                   exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top ψ).ne (eLpNorm_mono_ae (ae_of_all _ fun q => by by_cases hq : q ∈ t <;> simp [Set.indicator, hq])))
  else 0

lemma indMulOp_coeFn {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) (ψ : Lp E 2 μ) :
    indMulOp (E := E) μ t ψ =ᵐ[μ] t.indicator ψ := by simp only [indMulOp, ht, ↓reduceDIte]; exact (memLp_ind ht ψ).coeFn_toLp

omit [InnerProductSpace ℂ E] in
private lemma coeFn_finset_sum_lp {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Lp E 2 μ) :
    (∑ i ∈ s, f i : Lp E 2 μ) =ᵐ[μ] fun q => ∑ i ∈ s, f i q := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero E 2 μ] with q hq; simpa using hq
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with q hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private lemma indMulOp_sUnion_hasSum (f : ℕ → Set (Fin 3 → ℝ)) (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Disjoint on f)) (ψ : Lp E 2 μ) :
    HasSum (fun n => indMulOp (E := E) μ (f n) ψ) (indMulOp (E := E) μ (⋃ n, f n) ψ) := by
  classical
  have hcoe (s : Finset ℕ) : (∑ n ∈ s, indMulOp (E := E) μ (f n) ψ : Lp E 2 μ) =ᵐ[μ] (⋃ n ∈ s, f n).indicator ψ := by
    filter_upwards [coeFn_finset_sum_lp s (fun n => indMulOp (E := E) μ (f n) ψ), ae_all_iff.mpr fun n => indMulOp_coeFn (hm n) ψ] with q hsum hall
    rw [hsum]; simp_rw [hall]; by_cases hq : q ∈ ⋃ n ∈ s, f n
    · obtain ⟨m, hm_s, hqm⟩ := Set.mem_iUnion₂.mp hq; rw [Set.indicator_of_mem hq, Finset.sum_eq_single m (fun k _ hkm => Set.indicator_of_notMem (Set.disjoint_left.mp (hd hkm.symm) hqm) _) (fun h => absurd hm_s h), Set.indicator_of_mem hqm]
    · rw [Set.indicator_of_notMem hq]; exact Finset.sum_eq_zero fun k hk => Set.indicator_of_notMem (fun hqk => hq (Set.mem_biUnion hk hqk)) _
  have hnorm_sq (s : Finset ℕ) : ‖(∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) - indMulOp (E := E) μ (⋃ n, f n) ψ‖ ^ 2 = ∫ q, ((⋃ n, f n) \ ⋃ n ∈ s, f n).indicator (fun q => ‖ψ q‖ ^ 2) q ∂μ := by
    let δ := (∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) - indMulOp (E := E) μ (⋃ n, f n) ψ
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi
    rw [show ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) (indMulOp (E := E) μ (⋃ n, f n) ψ), hcoe s, indMulOp_coeFn (MeasurableSet.iUnion hm) ψ] with q hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]; by_cases hU : q ∈ ⋃ n, f n
      · by_cases hS : q ∈ ⋃ n ∈ s, f n <;> simp [Set.indicator, hU, hS]
      · simp [Set.indicator, hU, show q ∉ ⋃ n ∈ s, f n from fun h => hU (let ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp h; Set.mem_iUnion.mpr ⟨n, hn⟩)])
  have hint : Integrable (fun q => ‖ψ q‖ ^ 2) μ := by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun N q => ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n).indicator (fun q => ‖ψ q‖ ^ 2) q
  have hFm (s : Finset ℕ) : MeasurableSet ((⋃ n, f n) \ ⋃ n ∈ s, f n) := (MeasurableSet.iUnion hm).diff (MeasurableSet.biUnion (Finset.countable_toSet _) fun n _ => hm n)
  have htend : Filter.Tendsto (fun N => ∫ q, F N q ∂μ) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ)) (fun q => ‖ψ q‖ ^ 2) (fun N => hint.aestronglyMeasurable.indicator (hFm (Finset.range N))) hint
      (fun N => ae_of_all _ fun q => by dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq, Real.norm_of_nonneg (sq_nonneg _)]); exact (by rw [Set.indicator_of_notMem hq, norm_zero]; exact sq_nonneg _)])
      (ae_of_all _ fun q => by
        by_cases hq : q ∈ ⋃ n, f n
        · obtain ⟨m, hm_q⟩ := Set.mem_iUnion.mp hq; exact tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN => Set.indicator_of_notMem (fun h => h.2 (Set.mem_biUnion (Finset.mem_range.mpr (by omega)) hm_q)) _
        · exact tendsto_const_nhds.congr fun N => (Set.indicator_of_notMem (fun h => hq h.1) _).symm)
  change Filter.Tendsto (fun s : Finset ℕ => ∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) Filter.atTop (nhds (indMulOp (E := E) μ (⋃ n, f n) ψ))
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨Finset.range N, fun s hs => ?_⟩; rw [dist_eq_norm]
  have hle : ‖(∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) - indMulOp (E := E) μ (⋃ n, f n) ψ‖ ^ 2 ≤ ∫ q, F N q ∂μ := by
    rw [hnorm_sq s]; have hsub : ((⋃ n, f n) \ ⋃ n ∈ s, f n) ⊆ ((⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n) := Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left hs)
    exact integral_mono (hint.indicator (hFm s)) (hint.indicator (hFm _)) fun q => by dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ s, f n <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hsub hq)]; (rw [Set.indicator_of_notMem hq]; by_cases hq2 : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq2]; exact sq_nonneg _); rw [Set.indicator_of_notMem hq2]])]
  have hlt : ∫ q, F N q ∂μ < ε ^ 2 := by
    have hnn : 0 ≤ ∫ q, F N q ∂μ := integral_nonneg fun q => by dsimp only [F]; by_cases hq : q ∈ (⋃ n, f n) \ ⋃ n ∈ Finset.range N, f n <;> [exact (by rw [Set.indicator_of_mem hq]; exact sq_nonneg _); exact (by rw [Set.indicator_of_notMem hq]; exact le_rfl)]
    have h1 := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  nlinarith [norm_nonneg ((∑ n ∈ s, indMulOp (E := E) μ (f n) ψ) - indMulOp (E := E) μ (⋃ n, f n) ψ)]

/-- Unified covariant momentum PVM on `Lp E 2 μ` induced by a measurable chart and boost action. -/
def chartPVM [CompleteSpace E] {U : PoincareCover →* (Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ)}
    (chart : (Fin 3 → ℝ) → Momentum) (hchart : Measurable chart)
    (boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    (fiber : PoincareCover → (Fin 3 → ℝ) → (E →ₗ[ℂ] E))
    (hU_coe : ∀ g (ψ : Lp E 2 μ), U g ψ =ᵐ[μ] fun q => fiber g q (ψ (boost g.rot⁻¹ q)))
    (hU_trans : ∀ a (ψ : Lp E 2 μ), U (poincareTrans a) ψ =ᵐ[μ] fun q => Complex.exp (I * (minkDot a (chart q) : ℂ)) • ψ q) :
    CovariantMomentumPVM U :=
  let base : MomentumPVM (Lp E 2 μ) :=
    { E := fun s => indMulOp (E := E) μ (chart ⁻¹' s)
      idem := fun {s} hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulOp_coeFn (hchart hs) (indMulOp (E := E) μ (chart ⁻¹' s) ψ), indMulOp_coeFn (hchart hs) ψ] with q h1 h2; change (indMulOp (E := E) μ (chart ⁻¹' s) (indMulOp (E := E) μ (chart ⁻¹' s) ψ)) q = (indMulOp (E := E) μ (chart ⁻¹' s) ψ) q; rw [h1, h2]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq, h2])
      selfAdj := fun {s} hs => ((ContinuousLinearMap.eq_adjoint_iff (indMulOp (E := E) μ (chart ⁻¹' s)) (indMulOp (E := E) μ (chart ⁻¹' s))).mpr fun ψ φ => by rw [L2.inner_def, L2.inner_def]; exact integral_congr_ae (by filter_upwards [indMulOp_coeFn (hchart hs) ψ, indMulOp_coeFn (hchart hs) φ] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq])).symm
      univ := ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulOp_coeFn MeasurableSet.univ ψ] with q hq; simpa [Set.indicator] using hq)
      empty := ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulOp_coeFn MeasurableSet.empty ψ, Lp.coeFn_zero E 2 μ] with q hq h0; change (indMulOp (E := E) μ ∅ ψ) q = (0 : Lp E 2 μ) q; rw [hq, h0]; simp)
      inter := fun {s t} hs ht => ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [indMulOp_coeFn ((hchart hs).inter (hchart ht)) ψ, indMulOp_coeFn (hchart hs) (indMulOp (E := E) μ (chart ⁻¹' t) ψ), indMulOp_coeFn (hchart ht) ψ] with q h12 h1 h2; change (indMulOp (E := E) μ (chart ⁻¹' s ∩ chart ⁻¹' t) ψ) q = (indMulOp (E := E) μ (chart ⁻¹' s) (indMulOp (E := E) μ (chart ⁻¹' t) ψ)) q; rw [h12, h1]; by_cases hq1 : q ∈ chart ⁻¹' s <;> by_cases hq2 : q ∈ chart ⁻¹' t <;> simp [Set.indicator, hq1, hq2, h2])
      sUnion_hasSum := fun f hm' hd ψ => by rw [Set.preimage_iUnion]; exact indMulOp_sUnion_hasSum _ (fun j => hchart (hm' j)) (fun _ _ hij => (hd hij).preimage _) ψ }
  { toMomentumPVM := base
    comm_trans := fun {s} hs a => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := hchart hs; let t := chart ⁻¹' s
      filter_upwards [indMulOp_coeFn hts (U (poincareTrans a) ψ), hU_trans a ψ, hU_trans a (indMulOp (E := E) μ t ψ), indMulOp_coeFn hts ψ] with q h1 h2 h3 h4
      change (indMulOp (E := E) μ t (U (poincareTrans a) ψ)) q = (U (poincareTrans a) (indMulOp (E := E) μ t ψ)) q
      rw [h1, h3, h4]; by_cases hq : q ∈ t <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h2]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, smul_zero]])
    covariant := fun A {s} hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := hchart hs; have htAs := hchart (measurableSet_sl2Act_image A hs); let t := chart ⁻¹' s; let tA := chart ⁻¹' (sl2Act A '' s)
      let φ := indMulOp (E := E) μ t (U (poincareRot A⁻¹) ψ)
      have hinv_id : U (poincareRot A) (U (poincareRot A⁻¹) ψ) = ψ := by
        have h1 : poincareRot A * poincareRot A⁻¹ = 1 := PoincareCover.ext (mul_inv_cancel A) (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : Lp E 2 μ →ₗᵢ[ℂ] Lp E 2 μ => L ψ) (by rw [← map_mul, h1, map_one] : U (poincareRot A) * U (poincareRot A⁻¹) = 1)
      filter_upwards [hU_coe (poincareRot A) φ, (hboost_mp A⁻¹).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn hts (U (poincareRot A⁻¹) ψ)),
        hU_coe (poincareRot A) (U (poincareRot A⁻¹) ψ), indMulOp_coeFn htAs ψ, hchart_cov A] with q h1 h2 h3 h4 hcov_q
      change (U (poincareRot A) φ) q = (indMulOp (E := E) μ tA ψ) q; rw [h1, h4]; simp only [Function.comp_apply] at h2
      have hbm : boost A⁻¹ q ∈ t ↔ q ∈ tA := by simp only [t, tA, Set.mem_preimage, hcov_q, sl2Act_image_eq_preimage]
      change fiber (poincareRot A) q (φ (boost A⁻¹ q)) = tA.indicator ψ q; rw [h2]
      change fiber (poincareRot A) q (t.indicator (U (poincareRot A⁻¹) ψ) (boost A⁻¹ q)) = tA.indicator ψ q
      by_cases hq : q ∈ tA
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hbm.mpr hq)]
        have h3' : fiber (poincareRot A) q ((U (poincareRot A⁻¹) ψ) (boost A⁻¹ q)) = (U (poincareRot A) (U (poincareRot A⁻¹) ψ)) q := h3.symm
        rw [h3']; exact congr_arg (fun χ : Lp E 2 μ => χ q) hinv_id
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hbm.mp h)), map_zero])
    trans_spectral := fun a ψ => by
      let ψm : (Fin 3 → ℝ) → E := (Lp.aestronglyMeasurable ψ).mk ψ; have hψm_eq : ψ =ᵐ[μ] ψm := (Lp.aestronglyMeasurable ψ).ae_eq_mk
      let ρ : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal (‖ψm q‖ ^ 2)
      have hρ_m : Measurable ρ := (((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.norm.measurable).pow_const 2).ennreal_ofReal
      have hint_ψ : Integrable (fun q => ‖ψm q‖ ^ 2) μ := (by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re : Integrable (fun q => ‖ψ q‖ ^ 2) μ).congr (hψm_eq.mono fun q hq => congr_arg (fun v : E => ‖v‖ ^ 2) hq)
      have hmeas_eq : base.spectralMeasure ψ = Measure.map chart (μ.withDensity ρ) := Measure.ext fun s hs => by
        rw [base.spectralMeasure_apply ψ hs, Measure.map_apply hchart hs, withDensity_apply _ (hchart hs),
          ← ofReal_integral_eq_lintegral_ofReal hint_ψ.integrableOn (ae_of_all _ fun _ => sq_nonneg _), ← integral_indicator (hchart hs)]
        congr 1; let φ := indMulOp (E := E) μ (chart ⁻¹' s) ψ
        have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) φ φ); rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) φ φ)] at hi
        rw [show ‖φ‖ ^ 2 = ∫ q, ‖φ q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
        refine integral_congr_ae ?_; filter_upwards [indMulOp_coeFn (hchart hs) ψ, hψm_eq] with q h1 h2; rw [h1]; by_cases hq : q ∈ chart ⁻¹' s <;> simp [Set.indicator, hq, h2]
      have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))
      rw [hmeas_eq, integral_map hchart.aemeasurable hcont_exp.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul hρ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
      refine integral_congr_ae ?_; filter_upwards [hU_trans a ψ, hψm_eq] with q h1 h2
      rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← h2]
      simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]; ring }

/-- Pointwise constant fiber operator `ψ ↦ (q ↦ T₀ (ψ q))` on `Lp`. -/
def constMulCLM (μ : Measure (Fin 3 → ℝ)) (T₀ : K₁ →L[ℂ] K₂) : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ := T₀.compLpL 2 μ
lemma constMulCLM_coeFn (μ : Measure (Fin 3 → ℝ)) (T₀ : K₁ →L[ℂ] K₂) (ψ : Lp K₁ 2 μ) : constMulCLM μ T₀ ψ =ᵐ[μ] fun q => T₀ (ψ q) := T₀.coeFn_compLp ψ
lemma constMulCLM_comp (μ : Measure (Fin 3 → ℝ)) {K₃ : Type*} [NormedAddCommGroup K₃] [InnerProductSpace ℂ K₃]
    (S₀ : K₂ →L[ℂ] K₃) (T₀ : K₁ →L[ℂ] K₂) : constMulCLM μ (S₀ ∘L T₀) = constMulCLM μ S₀ ∘L constMulCLM μ T₀ :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [constMulCLM_coeFn μ (S₀ ∘L T₀) ψ, constMulCLM_coeFn μ S₀ (constMulCLM μ T₀ ψ), constMulCLM_coeFn μ T₀ ψ] with q h1 h2 h3
    change (constMulCLM μ (S₀ ∘L T₀) ψ) q = (constMulCLM μ S₀ (constMulCLM μ T₀ ψ)) q; rw [h1, h2, h3]; rfl)
lemma constMulCLM_one (μ : Measure (Fin 3 → ℝ)) : constMulCLM μ (1 : K₁ →L[ℂ] K₁) = 1 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [constMulCLM_coeFn μ (1 : K₁ →L[ℂ] K₁) ψ] with q h; exact h)
lemma constMulCLM_zero (μ : Measure (Fin 3 → ℝ)) : constMulCLM μ (0 : K₁ →L[ℂ] K₂) = 0 :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by filter_upwards [constMulCLM_coeFn μ (0 : K₁ →L[ℂ] K₂) ψ, Lp.coeFn_zero K₂ 2 μ] with q h1 h2; change (constMulCLM μ (0 : K₁ →L[ℂ] K₂) ψ) q = (0 : Lp K₂ 2 μ) q; rw [h1, h2]; rfl)
lemma constMulCLM_adjoint [CompleteSpace K₁] [CompleteSpace K₂] (μ : Measure (Fin 3 → ℝ)) (T₀ : K₁ →L[ℂ] K₂) :
    ContinuousLinearMap.adjoint (constMulCLM μ T₀) = constMulCLM μ (ContinuousLinearMap.adjoint T₀) :=
  ((ContinuousLinearMap.eq_adjoint_iff (constMulCLM μ (ContinuousLinearMap.adjoint T₀)) (constMulCLM μ T₀)).mpr fun ψ φ => by
    rw [L2.inner_def, L2.inner_def]; exact integral_congr_ae (by filter_upwards [constMulCLM_coeFn μ (ContinuousLinearMap.adjoint T₀) ψ, constMulCLM_coeFn μ T₀ φ] with q h1 h2; rw [h1, h2, ContinuousLinearMap.adjoint_inner_left])).symm
lemma constMulCLM_comm_indMul (μ : Measure (Fin 3 → ℝ)) (T₀ : K₁ →L[ℂ] K₂) {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) :
    constMulCLM μ T₀ ∘L indMulOp (E := K₁) μ t = indMulOp (E := K₂) μ t ∘L constMulCLM μ T₀ :=
  ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [constMulCLM_coeFn μ T₀ (indMulOp (E := K₁) μ t ψ), indMulOp_coeFn ht ψ, indMulOp_coeFn ht (constMulCLM μ T₀ ψ), constMulCLM_coeFn μ T₀ ψ] with q h1 h2 h3 h4
    change (constMulCLM μ T₀ (indMulOp (E := K₁) μ t ψ)) q = (indMulOp (E := K₂) μ t (constMulCLM μ T₀ ψ)) q
    rw [h1, h2, h3]; by_cases hq : q ∈ t <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h4]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero]])
lemma constMulCLM_injective {μ : Measure (Fin 3 → ℝ)} {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B)
    (hBpos : 0 < μ B) (hBfin : μ B < ∞) {T₀ S₀ : K₁ →L[ℂ] K₂} (h : constMulCLM μ T₀ = constMulCLM μ S₀) : T₀ = S₀ :=
  ContinuousLinearMap.ext fun v => by
    let ψ := indicatorConstLp 2 hBm hBfin.ne v; by_contra hne
    exact hBpos.ne' (measure_mono_null (fun q hqB => show ¬(q ∈ B → T₀ v = S₀ v) from fun hf => hne (hf hqB)) (by
      filter_upwards [constMulCLM_coeFn μ T₀ ψ, constMulCLM_coeFn μ S₀ ψ, indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v)] with q h1 h2 hi hqB
      have hq : T₀ (ψ q) = S₀ (ψ q) := by rw [← h1, ← h2, h]
      rwa [hi, Set.indicator_of_mem hqB] at hq))
omit [InnerProductSpace ℂ E] in
lemma nontrivial_lp_iff {μ : Measure (Fin 3 → ℝ)} {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B)
    (hBpos : 0 < μ B) (hBfin : μ B < ∞) : Nontrivial (Lp E 2 μ) ↔ Nontrivial E :=
  ⟨fun ⟨⟨_, _, hne⟩⟩ => by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hne (Lp.ext (ae_of_all _ fun _ => Subsingleton.elim _ _)),
   fun ⟨⟨v, w, hne⟩⟩ => ⟨⟨indicatorConstLp 2 hBm hBfin.ne v, indicatorConstLp 2 hBm hBfin.ne w, fun heq => hBpos.ne' (measure_mono_null
     (fun q hqB => show ¬(q ∈ B → v = w) from fun hf => hne (hf hqB)) (by
       filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v), indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := w)] with q h1 h2 hqB
       have h0 : (indicatorConstLp 2 hBm hBfin.ne v) q = (indicatorConstLp 2 hBm hBfin.ne w) q := by rw [heq]
       rwa [h1, h2, Set.indicator_of_mem hqB, Set.indicator_of_mem hqB] at h0))⟩⟩⟩

/-- Pointwise unitary equivalence on `Lp` induced by a unitary fiber equivalence `W₀ : K₁ ≃ₗᵢ[ℂ] K₂`. -/
def constMulLIE (μ : Measure (Fin 3 → ℝ)) (W₀ : K₁ ≃ₗᵢ[ℂ] K₂) : Lp K₁ 2 μ ≃ₗᵢ[ℂ] Lp K₂ 2 μ where
  toLinearEquiv :=
    { toFun := constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap, invFun := constMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun ψ => by
        have h : constMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap ∘L constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap = 1 := by
          rw [← constMulCLM_comp, show W₀.symm.toLinearIsometry.toContinuousLinearMap ∘L W₀.toLinearIsometry.toContinuousLinearMap = 1 from ContinuousLinearMap.ext fun v => W₀.symm_apply_apply v, constMulCLM_one]
        exact congr_arg (fun L : Lp K₁ 2 μ →L[ℂ] Lp K₁ 2 μ => L ψ) h
      right_inv := fun ψ => by
        have h : constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ∘L constMulCLM μ W₀.symm.toLinearIsometry.toContinuousLinearMap = 1 := by
          rw [← constMulCLM_comp, show W₀.toLinearIsometry.toContinuousLinearMap ∘L W₀.symm.toLinearIsometry.toContinuousLinearMap = 1 from ContinuousLinearMap.ext fun v => W₀.apply_symm_apply v, constMulCLM_one]
        exact congr_arg (fun L : Lp K₂ 2 μ →L[ℂ] Lp K₂ 2 μ => L ψ) h }
  norm_map' ψ := by
    change ‖constMulCLM μ W₀.toLinearIsometry.toContinuousLinearMap ψ‖ = ‖ψ‖; rw [Lp.norm_def, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae ((constMulCLM_coeFn μ _ ψ).mono fun q hq => by rw [hq]; exact W₀.norm_map _))

lemma constMulCLM_unitary_iff [CompleteSpace K₁] [CompleteSpace K₂] {μ : Measure (Fin 3 → ℝ)}
    {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBpos : 0 < μ B) (hBfin : μ B < ∞) (T₀ : K₁ →L[ℂ] K₂) :
    (∃ W : Lp K₁ 2 μ ≃ₗᵢ[ℂ] Lp K₂ 2 μ, W.toLinearIsometry.toContinuousLinearMap = constMulCLM μ T₀) ↔
      ∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, W₀.toLinearIsometry.toContinuousLinearMap = T₀ := by
  refine ⟨fun ⟨W, hW⟩ => ?_, fun ⟨W₀, hW₀⟩ => ⟨constMulLIE μ W₀, hW₀ ▸ rfl⟩⟩
  have hWa : ContinuousLinearMap.adjoint W.toLinearIsometry.toContinuousLinearMap = W.symm.toLinearIsometry.toContinuousLinearMap :=
    ((ContinuousLinearMap.eq_adjoint_iff W.symm.toLinearIsometry.toContinuousLinearMap W.toLinearIsometry.toContinuousLinearMap).mpr fun x y => by simpa using (W.inner_map_map (W.symm x) y).symm).symm
  have hL : ContinuousLinearMap.adjoint T₀ ∘L T₀ = 1 := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_comp, constMulCLM_one, ← constMulCLM_adjoint, ← hW, hWa]; exact ContinuousLinearMap.ext fun x => W.symm_apply_apply x)
  have hR : T₀ ∘L ContinuousLinearMap.adjoint T₀ = 1 := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_comp, constMulCLM_one, ← constMulCLM_adjoint, ← hW, hWa]; exact ContinuousLinearMap.ext fun y => W.apply_symm_apply y)
  have hnorm (v : K₁) : ‖T₀ v‖ = ‖v‖ := by
    have hin : ⟪T₀ v, T₀ v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_right T₀]; exact congr_arg (⟪v, ·⟫_ℂ) (congr_arg (fun L : K₁ →L[ℂ] K₁ => L v) hL)
    have hsq : ‖T₀ v‖ ^ 2 = ‖v‖ ^ 2 := by simpa only [inner_self_eq_norm_sq] using congr_arg (RCLike.re (K := ℂ)) hin
    nlinarith [norm_nonneg (T₀ v), norm_nonneg v]
  exact ⟨⟨{ toFun := T₀, invFun := ContinuousLinearMap.adjoint T₀, map_add' := map_add T₀, map_smul' := map_smul T₀
            left_inv := fun v => congr_arg (fun L : K₁ →L[ℂ] K₁ => L v) hL, right_inv := fun w => congr_arg (fun L : K₂ →L[ℂ] K₂ => L w) hR }, hnorm⟩, rfl⟩

/-- Generic irreducibility equivalence from Mackey intertwiner classification. -/
lemma irreducible_iff_of_intertwiner_class {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {μ : Measure (Fin 3 → ℝ)} {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBpos : 0 < μ B) (hBfin : μ B < ∞)
    {σ : G →* (K →ₗᵢ[ℂ] K)} {U : PoincareCover →* (Lp K 2 μ →ₗᵢ[ℂ] Lp K 2 μ)} (P : CovariantMomentumPVM U)
    (hclass : ∀ T : Lp K 2 μ →L[ℂ] Lp K 2 μ, IntertwinesSystem P P T ↔ ∃ T₀ : K →L[ℂ] K, IntertwinesRep σ σ T₀ ∧ T = constMulCLM μ T₀) :
    IsSystemIrreducible P ↔ IsUnitaryIrreducible σ := by
  refine ⟨fun ⟨hnt, hirr⟩ => ⟨(nontrivial_lp_iff hBm hBpos hBfin).mp hnt, fun S hScl hSinv => ?_⟩,
    fun ⟨hnt, hirr⟩ => ⟨(nontrivial_lp_iff hBm hBpos hBfin).mpr hnt, fun S hScl hUinv hPinv => ?_⟩⟩
  · have : CompleteSpace S := hScl.completeSpace_coe; let Q₀ := S.starProjection; let Q := constMulCLM μ Q₀
    have hQi : IntertwinesSystem P P Q := (hclass Q).mpr ⟨Q₀, (starProjection_comm_unitary σ S).mp hSinv, rfl⟩
    have hQid : Q ∘L Q = Q := by rw [← constMulCLM_comp, show Q₀ ∘L Q₀ = Q₀ from ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)]
    obtain ⟨hcl, hproj⟩ := range_proj_eq hQid (by rw [constMulCLM_adjoint, starProjection_selfAdj S]); have : CompleteSpace (LinearMap.range Q.toLinearMap) := hcl.completeSpace_coe; have hQeq := hproj inferInstance
    rcases hirr (LinearMap.range Q.toLinearMap) hcl ((starProjection_comm_unitary U _).mpr (hQeq.symm ▸ hQi.1)) (fun s hs => (starProjection_comm_selfAdj (P.selfAdj hs) _).mpr (hQeq.symm ▸ hQi.2 s hs)) with hbot | htop
    · left; have h0 : Q₀ = 0 := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_zero]; exact ContinuousLinearMap.ext fun ψ => (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨ψ, rfl⟩ : Q ψ ∈ LinearMap.range Q.toLinearMap)))
      exact eq_bot_iff.mpr fun v hv => by simpa [Q₀, h0] using (Submodule.starProjection_eq_self_iff.mpr hv).symm
    · right; have h1 : Q₀ = 1 := constMulCLM_injective hBm hBpos hBfin (by
        rw [constMulCLM_one]; exact ContinuousLinearMap.ext fun ψ => by obtain ⟨x, hx⟩ : ψ ∈ LinearMap.range Q.toLinearMap := htop ▸ trivial; change Q ψ = ψ; rw [← hx]; exact congr_arg (fun L : Lp K 2 μ →L[ℂ] Lp K 2 μ => L x) hQid)
      exact eq_top_iff.mpr fun v _ => Submodule.starProjection_eq_self_iff.mp (congr_arg (fun L : K →L[ℂ] K => L v) h1)
  · have : CompleteSpace S := hScl.completeSpace_coe
    obtain ⟨Q₀, hQ₀r, hQ₀e⟩ := (hclass S.starProjection).mp ⟨(starProjection_comm_unitary U S).mp hUinv, fun s hs => (starProjection_comm_selfAdj (P.selfAdj hs) S).mp (hPinv s hs)⟩
    have hQ₀id : Q₀ ∘L Q₀ = Q₀ := constMulCLM_injective hBm hBpos hBfin (by rw [constMulCLM_comp, ← hQ₀e]; exact ContinuousLinearMap.ext fun ψ => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S ψ))
    obtain ⟨hcl, hproj⟩ := range_proj_eq hQ₀id (constMulCLM_injective hBm hBpos hBfin (by rw [← constMulCLM_adjoint, ← hQ₀e, starProjection_selfAdj S]))
    have : CompleteSpace (LinearMap.range Q₀.toLinearMap) := hcl.completeSpace_coe; have hQeq := hproj inferInstance
    rcases hirr (LinearMap.range Q₀.toLinearMap) hcl ((starProjection_comm_unitary σ _).mpr (hQeq.symm ▸ hQ₀r)) with hbot | htop
    · left; have h0 : Q₀ = 0 := ContinuousLinearMap.ext fun v => (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨v, rfl⟩ : Q₀ v ∈ LinearMap.range Q₀.toLinearMap))
      exact eq_bot_iff.mpr fun ψ hψ => by have h0' : S.starProjection ψ = 0 := (by rw [hQ₀e, h0, constMulCLM_zero]; rfl); simpa [h0'] using (Submodule.starProjection_eq_self_iff.mpr hψ).symm
    · right; have h1 : Q₀ = 1 := ContinuousLinearMap.ext fun v => by obtain ⟨x, hx⟩ : v ∈ LinearMap.range Q₀.toLinearMap := htop ▸ trivial; rw [← hx]; exact congr_arg (fun L : K →L[ℂ] K => L x) hQ₀id
      exact eq_top_iff.mpr fun ψ _ => Submodule.starProjection_eq_self_iff.mp (by rw [hQ₀e, h1, constMulCLM_one]; rfl)

/-- Generic unitary-equivalence iff from Mackey intertwiner classification. -/
lemma equiv_iff_of_intertwiner_class {G : Type*} [Group G] [CompleteSpace K₁] [CompleteSpace K₂]
    {μ : Measure (Fin 3 → ℝ)} {B : Set (Fin 3 → ℝ)} (hBm : MeasurableSet B) (hBpos : 0 < μ B) (hBfin : μ B < ∞)
    {σ₁ : G →* (K₁ →ₗᵢ[ℂ] K₁)} {σ₂ : G →* (K₂ →ₗᵢ[ℂ] K₂)}
    {U₁ : PoincareCover →* (Lp K₁ 2 μ →ₗᵢ[ℂ] Lp K₁ 2 μ)} {U₂ : PoincareCover →* (Lp K₂ 2 μ →ₗᵢ[ℂ] Lp K₂ 2 μ)}
    (P₁ : CovariantMomentumPVM U₁) (P₂ : CovariantMomentumPVM U₂)
    (hclass : ∀ T : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ, IntertwinesSystem P₁ P₂ T ↔ ∃ T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ ∧ T = constMulCLM μ T₀) :
    (∃ W : Lp K₁ 2 μ ≃ₗᵢ[ℂ] Lp K₂ 2 μ, IsSystemEquiv P₁ P₂ W) ↔ (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, IsUnitaryEquiv σ₁ σ₂ W₀) := by
  refine ⟨fun ⟨W, hW⟩ => ?_, fun ⟨W₀, hW₀⟩ => ⟨constMulLIE μ W₀, (hclass _).mpr ⟨W₀.toLinearIsometry.toContinuousLinearMap, hW₀, rfl⟩⟩⟩
  obtain ⟨T₀, hT₀, hEq⟩ := (hclass W.toLinearIsometry.toContinuousLinearMap).mp hW
  obtain ⟨W₀, rfl⟩ := (constMulCLM_unitary_iff hBm hBpos hBfin T₀).mp ⟨W, hEq⟩; exact ⟨W₀, hT₀⟩

/-- **Pointwise Operator Extraction:** Any bounded operator `T : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ`
on finite-dimensional fibers commuting with all measurable indicator multiplications is
pointwise multiplication by a strongly measurable operator field `M : (Fin 3 → ℝ) → (K₁ →L[ℂ] K₂)`. -/
theorem intertwiner_eq_pointwise_of_comm_indMul
    [CompleteSpace K₁] [FiniteDimensional ℂ K₁] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    {μ : Measure (Fin 3 → ℝ)} {D : ℕ → Set (Fin 3 → ℝ)} (hDm : ∀ n, MeasurableSet (D n))
    (hDd : Pairwise (Disjoint on D)) (hDfin : ∀ n, μ (D n) < ∞) (hDae : ∀ᵐ q ∂μ, ∃ n, q ∈ D n)
    (T : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ)
    (hcomm : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t → T ∘L indMulOp (E := K₁) μ t = indMulOp (E := K₂) μ t ∘L T) :
    ∃ M : (Fin 3 → ℝ) → (K₁ →L[ℂ] K₂), StronglyMeasurable M ∧ ∀ ψ : Lp K₁ 2 μ, T ψ =ᵐ[μ] fun q => M q (ψ q) := by
  classical
  let b := Module.finBasis ℂ K₁; let d := Module.finrank ℂ K₁
  let g : Fin d → ℕ → (Fin 3 → ℝ) → K₂ := fun i n => (Lp.aestronglyMeasurable (T (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i)))).mk _
  have hg_sm (i : Fin d) (n : ℕ) : StronglyMeasurable (g i n) := (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
  have hg_ae (i : Fin d) (n : ℕ) : T (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i)) =ᵐ[μ] g i n := (Lp.aestronglyMeasurable _).ae_eq_mk
  let f : Fin d → (Fin 3 → ℝ) → K₂ := fun i q => if h : ∃ n, q ∈ D n then g i (Nat.find h) q else 0
  have hf_eq (i : Fin d) (n : ℕ) {q : Fin 3 → ℝ} (hq : q ∈ D n) : f i q = g i n q := by
    have hex : ∃ k, q ∈ D k := ⟨n, hq⟩; simp [f, hex, show Nat.find hex = n by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hq]
  have hf_sm (i : Fin d) : StronglyMeasurable (f i) :=
    stronglyMeasurable_of_tendsto Filter.atTop (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => (hg_sm i n).indicator (hDm n))
      (tendsto_pi_nhds.mpr fun q => by
        by_cases hex : ∃ n, q ∈ D n
        · obtain ⟨n, hqn⟩ := hex; exact tendsto_atTop_of_eventually_const (i₀ := n + 1) fun N hN => by
            rw [Finset.sum_eq_single n (fun k _ hkn => Set.indicator_of_notMem (Set.disjoint_left.mp (hDd hkn.symm) hqn) _) (fun hn => absurd (Finset.mem_range.mpr (by omega)) hn), Set.indicator_of_mem hqn, hf_eq i n hqn]
        · exact tendsto_const_nhds.congr fun N => by simp only [f, hex, ↓reduceDIte]; exact (Finset.sum_eq_zero fun k _ => Set.indicator_of_notMem (fun hqk => hex ⟨k, hqk⟩) _).symm)
  let M : (Fin 3 → ℝ) → (K₁ →L[ℂ] K₂) := fun q => ∑ i : Fin d, (b.coord i).toContinuousLinearMap.smulRight (f i q)
  have hM_apply (q : Fin 3 → ℝ) (v : K₁) : M q v = ∑ i : Fin d, b.repr v i • f i q := by simp [M, ContinuousLinearMap.smulRight_apply]
  have hM_sm : StronglyMeasurable M := Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ =>
    (ContinuousLinearMap.smulRightL ℂ K₁ K₂ (b.coord i).toContinuousLinearMap).continuous.comp_stronglyMeasurable (hf_sm i)
  have hT_ind (A : Set (Fin 3 → ℝ)) (hAm : MeasurableSet A) (hAfin : μ A < ∞) (v : K₁) :
      T (indicatorConstLp 2 hAm hAfin.ne v) =ᵐ[μ] fun q => A.indicator (fun q => M q v) q := by
    have hbasis (i : Fin d) : T (indicatorConstLp 2 hAm hAfin.ne (b i)) =ᵐ[μ] fun q => A.indicator (f i) q := by
      let ψ := indicatorConstLp 2 hAm hAfin.ne (b i)
      have hpiece (n : ℕ) : (D n).indicator (T ψ) =ᵐ[μ] (A ∩ D n).indicator (f i) := by
        have hs1 : indMulOp (E := K₁) μ (D n) ψ = indMulOp (E := K₁) μ (A ∩ D n) (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i)) := Lp.ext (by
          filter_upwards [indMulOp_coeFn (hDm n) ψ, indMulOp_coeFn (hAm.inter (hDm n)) (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i)),
            indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAfin.ne) (c := b i), indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := b i)] with q h1 h2 h3 h4
          change (indMulOp (E := K₁) μ (D n) ψ) q = (indMulOp (E := K₁) μ (A ∩ D n) (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i))) q
          rw [h1, h2]; by_cases hqD : q ∈ D n <;> by_cases hqA : q ∈ A <;> simp [Set.indicator, hqD, hqA, ψ, h3, h4])
        have hs2 : indMulOp (E := K₂) μ (D n) (T ψ) = indMulOp (E := K₂) μ (A ∩ D n) (T (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i))) :=
          (congr_arg (fun L : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ => L ψ) (hcomm (D n) (hDm n))).symm.trans ((congr_arg T hs1).trans (congr_arg (fun L : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ => L _) (hcomm (A ∩ D n) (hAm.inter (hDm n)))))
        filter_upwards [indMulOp_coeFn (hDm n) (T ψ), indMulOp_coeFn (hAm.inter (hDm n)) (T (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i))), hg_ae i n] with q h1 h2 h3
        have heq : (D n).indicator (T ψ) q = (A ∩ D n).indicator (T (indicatorConstLp 2 (hDm n) (hDfin n).ne (b i))) q := by rw [← h1, ← h2, hs2]
        rw [heq]; by_cases hq : q ∈ A ∩ D n <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h3, hf_eq i n hq.2]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]]
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall
      have hn := hall n; rw [Set.indicator_of_mem hqn] at hn; rw [hn]; by_cases hqA : q ∈ A <;> simp [Set.indicator, hqA, hqn]
    have hv_sum : indicatorConstLp 2 hAm hAfin.ne v = ∑ i : Fin d, b.repr v i • indicatorConstLp 2 hAm hAfin.ne (b i) := Lp.ext (by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAfin.ne) (c := v), coeFn_finset_sum_lp Finset.univ fun i : Fin d => b.repr v i • indicatorConstLp 2 hAm hAfin.ne (b i),
        ae_all_iff.mpr fun i : Fin d => Lp.coeFn_smul (b.repr v i) (indicatorConstLp 2 hAm hAfin.ne (b i)), ae_all_iff.mpr fun i : Fin d => indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAfin.ne) (c := b i)] with q h1 h2 h3 h4
      rw [h1, h2]; simp_rw [h3, Pi.smul_apply, h4]; by_cases hqA : q ∈ A <;> simp [Set.indicator, hqA])
    rw [hv_sum, map_sum]; simp_rw [map_smul]
    filter_upwards [coeFn_finset_sum_lp Finset.univ fun i : Fin d => b.repr v i • T (indicatorConstLp 2 hAm hAfin.ne (b i)),
      ae_all_iff.mpr fun i : Fin d => Lp.coeFn_smul (b.repr v i) (T (indicatorConstLp 2 hAm hAfin.ne (b i))), ae_all_iff.mpr hbasis] with q h1 h2 h3
    rw [h1]; simp_rw [h2, Pi.smul_apply, h3]; by_cases hqA : q ∈ A <;> simp [Set.indicator, hqA, hM_apply]
  have hM_bound : ∀ᵐ q ∂μ, ‖M q‖ ≤ ‖T‖ := by
    obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense K₁
    have hv_bound (v : K₁) : ∀ᵐ q ∂μ, ‖M q v‖ ≤ ‖T‖ * ‖v‖ := by
      by_contra hnot
      have hpos : 0 < μ {q | ‖T‖ * ‖v‖ < ‖M q v‖} := by rw [ae_iff] at hnot; exact pos_iff_ne_zero.mpr (by simpa [not_le] using hnot)
      have hU : {q | ‖T‖ * ‖v‖ < ‖M q v‖} ⊆ (⋃ n, ⋃ k : ℕ, D n ∩ {q | ‖T‖ * ‖v‖ + 1 / ((k : ℝ) + 1) ≤ ‖M q v‖}) ∪ (⋃ n, D n)ᶜ := fun q hq => by
        by_cases hD : q ∈ ⋃ n, D n
        · have hq' : ‖T‖ * ‖v‖ < ‖M q v‖ := hq; obtain ⟨n, hqn⟩ := Set.mem_iUnion.mp hD; obtain ⟨k, hk⟩ := exists_nat_gt (1 / (‖M q v‖ - ‖T‖ * ‖v‖))
          have h1 : 1 / ((k : ℝ) + 1) < ‖M q v‖ - ‖T‖ * ‖v‖ := by rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ (sub_pos.mpr hq')] at hk; nlinarith
          exact Or.inl (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨k, hqn, show ‖T‖ * ‖v‖ + 1 / ((k : ℝ) + 1) ≤ ‖M q v‖ by linarith⟩⟩)
        · exact Or.inr hD
      obtain ⟨n, k, hnk_pos⟩ : ∃ n k : ℕ, 0 < μ (D n ∩ {q | ‖T‖ * ‖v‖ + 1 / ((k : ℝ) + 1) ≤ ‖M q v‖}) := by
        by_contra h0; push Not at h0
        exact hpos.ne' (measure_mono_null hU (measure_union_null (measure_iUnion_null fun n => measure_iUnion_null fun k => le_antisymm (h0 n k) bot_le) (by rw [ae_iff] at hDae; convert hDae using 2; ext q; simp)))
      let A := D n ∩ {q | ‖T‖ * ‖v‖ + 1 / ((k : ℝ) + 1) ≤ ‖M q v‖}
      have hAm : MeasurableSet A := (hDm n).inter (measurableSet_le measurable_const ((ContinuousLinearMap.apply ℂ K₂ v).continuous.comp_stronglyMeasurable hM_sm).norm.measurable)
      have hAfin : μ A < ∞ := (measure_mono Set.inter_subset_left).trans_lt (hDfin n)
      let ψ := indicatorConstLp 2 hAm hAfin.ne v; let c : ℝ := ‖T‖ * ‖v‖ + 1 / ((k : ℝ) + 1)
      have hle_lp : eLpNorm (A.indicator fun _ => c) 2 μ ≤ eLpNorm (T ψ) 2 μ :=
        eLpNorm_mono_ae ((hT_ind A hAm hAfin v).mono fun q hq => by
          rw [hq]; by_cases hqA : q ∈ A
          · simp only [Set.indicator_of_mem hqA, Real.norm_of_nonneg (show 0 ≤ c by positivity)]; exact hqA.2
          · simp [Set.indicator_of_notMem hqA])
      have h1 : c * μ.real A ^ (1 / (2 : ℝ≥0∞).toReal) ≤ ‖T ψ‖ := by
        rw [← show ‖indicatorConstLp 2 hAm hAfin.ne c‖ = c * μ.real A ^ (1 / (2 : ℝ≥0∞).toReal) by rw [norm_indicatorConstLp (by norm_num) (by norm_num), Real.norm_of_nonneg (by positivity)], Lp.norm_def, Lp.norm_def]
        exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top (T ψ)).ne ((eLpNorm_congr_ae (indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAfin.ne) (c := c))).trans_le hle_lp)
      have h2 := T.le_opNorm ψ; rw [norm_indicatorConstLp (by norm_num) (by norm_num), ← mul_assoc] at h2
      have hc_le : c ≤ ‖T‖ * ‖v‖ := le_of_mul_le_mul_right (h1.trans h2) (Real.rpow_pos_of_pos (ENNReal.toReal_pos hnk_pos.ne' hAfin.ne) _)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    filter_upwards [(ae_ball_iff hSc).mpr fun v _ => hv_bound v] with q hq
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v => (isClosed_le (M q).continuous.norm (continuous_const.mul continuous_norm)).closure_subset_iff.mpr (fun x hx => hq x hx) (hSd v)
  have heLp_le (ψ : Lp K₁ 2 μ) : eLpNorm (fun q => M q (ψ q)) 2 μ ≤ ‖T‖ₑ * eLpNorm ψ 2 μ := by
    have h1 : eLpNorm (fun q => M q (ψ q)) 2 μ ≤ eLpNorm (‖T‖ • fun q => ‖ψ q‖) 2 μ :=
      eLpNorm_mono_ae (hM_bound.mono fun q hq => by simp only [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg T) (norm_nonneg _))]; exact ((M q).le_opNorm (ψ q)).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
    rw [eLpNorm_const_smul, eLpNorm_norm, enorm_eq_nnnorm] at h1
    rwa [show (‖‖T‖‖₊ : ℝ≥0∞) = ‖T‖ₑ from by rw [enorm_eq_nnnorm]; exact congr_arg ENNReal.ofNNReal (nnnorm_norm T)] at h1
  have hmem_S (ψ : Lp K₁ 2 μ) : MemLp (fun q => M q (ψ q)) 2 μ :=
    ⟨by simp_rw [hM_apply]; exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ((b.coord i).toContinuousLinearMap.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)).smul (hf_sm i).aestronglyMeasurable,
     (heLp_le ψ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top ψ))⟩
  let S_op : Lp K₁ 2 μ →L[ℂ] Lp K₂ 2 μ := LinearMap.mkContinuous
    { toFun := fun ψ => (hmem_S ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext (by filter_upwards [(hmem_S (ψ₁ + ψ₂)).coeFn_toLp, (hmem_S ψ₁).coeFn_toLp, (hmem_S ψ₂).coeFn_toLp, Lp.coeFn_add ψ₁ ψ₂, Lp.coeFn_add ((hmem_S ψ₁).toLp _) ((hmem_S ψ₂).toLp _)] with q h12 h1 h2 ha1 ha2; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
      map_smul' := fun c ψ => Lp.ext (by filter_upwards [(hmem_S (c • ψ)).coeFn_toLp, (hmem_S ψ).coeFn_toLp, Lp.coeFn_smul c ψ, Lp.coeFn_smul c ((hmem_S ψ).toLp _)] with q h1 h2 hs1 hs2; rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
    ‖T‖ (fun ψ => by
      change ‖(hmem_S ψ).toLp _‖ ≤ ‖T‖ * ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]
      calc (eLpNorm (fun q => M q (ψ q)) 2 μ).toReal ≤ (‖T‖ₑ * eLpNorm ψ 2 μ).toReal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top ψ)).ne (heLp_le ψ)
        _ = ‖T‖ * (eLpNorm ψ 2 μ).toReal := by rw [ENNReal.toReal_mul, toReal_enorm])
  have hTS : T = S_op := ContinuousLinearMap.ext fun ψ =>
    Lp.induction (p := 2) (by norm_num) (motive := fun ψ => T ψ = S_op ψ)
      (fun v A hAm hAfin => Lp.ext (by
        filter_upwards [hT_ind A hAm hAfin v, (hmem_S (indicatorConstLp 2 hAm hAfin.ne v)).coeFn_toLp, indicatorConstLp_coeFn (p := 2) (hs := hAm) (hμs := hAfin.ne) (c := v)] with q h1 h2 h3
        change (T (indicatorConstLp 2 hAm hAfin.ne v)) q = ((hmem_S (indicatorConstLp 2 hAm hAfin.ne v)).toLp _) q; rw [h1, h2, h3]; by_cases hqA : q ∈ A <;> simp [Set.indicator, hqA]))
      (fun _ _ _ _ _ hf hg => by rw [map_add, map_add, hf, hg]) (isClosed_eq T.continuous S_op.continuous) ψ
  exact ⟨M, hM_sm, fun ψ => by rw [hTS]; exact (hmem_S ψ).coeFn_toLp⟩

end L2Ops

/-! ### Section 3: Iwasawa Subgroup `B ⊂ SL(2, ℂ)`, Jacobians & Fubini Constancy -/

lemma sl2_inv_val (B : SL2C) : (B⁻¹).1 = Matrix.adjugate B.1 := by
  have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
  calc (B⁻¹).1 = (B⁻¹).1 * (B.1 * Matrix.adjugate B.1) := by rw [h1, Matrix.mul_one]
    _ = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
lemma continuous_sl2_inv_val {X : Type*} [TopologicalSpace X] {f : X → SL2C} (hf : Continuous fun x => (f x).1) :
    Continuous fun x => (f x)⁻¹.1 := by
  simp_rw [sl2_inv_val]; have he (r c : Fin 2) : Continuous fun x => (f x).1 r c := (continuous_apply c).comp ((continuous_apply r).comp hf)
  refine continuous_pi fun i => continuous_pi fun j => ?_; fin_cases i <;> fin_cases j
  · exact (he 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
  · exact (he 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
  · exact (he 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
  · exact (he 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
/-- Positive-Jacobian `C¹` maps preserve Lebesgue null sets in `ℝ³`. -/
lemma volume_image_eq_zero_iff_of_det_pos {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hf_inj : Function.Injective f) (hf_deriv : ∀ x, HasFDerivAt f (Matrix.toLin' (J x)).toContinuousLinearMap x)
    (hdet_m : Measurable fun x => (J x).det) (hdet_pos : ∀ x, 0 < (J x).det)
    {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) : volume (f '' s) = 0 ↔ volume s = 0 := by
  have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs (fun x _ => (hf_deriv x).hasFDerivWithinAt) hf_inj.injOn (fun _ => (1 : ℝ≥0∞))
  simp only [setLIntegral_one, mul_one] at hchg
  have hdet (x : Fin 3 → ℝ) : ENNReal.ofReal |(Matrix.toLin' (J x)).toContinuousLinearMap.det| = ENNReal.ofReal (J x).det := by
    rw [show (Matrix.toLin' (J x)).toContinuousLinearMap.det = (J x).det from LinearMap.det_toLin' (J x), abs_of_pos (hdet_pos x)]
  rw [hchg]; simp_rw [hdet]
  exact ⟨fun h0 => measure_mono_null (fun x hxs => show ¬(x ∈ s → ENNReal.ofReal (J x).det = 0) from fun hf => (ENNReal.ofReal_pos.mpr (hdet_pos x)).ne' (hf hxs))
    ((ae_restrict_iff' hs).mp ((lintegral_eq_zero_iff hdet_m.ennreal_ofReal).mp h0)), fun h0 => by rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]⟩

/-- 3-parameter lower-triangular solvable subgroup `B ⊂ SL(2, ℂ)` with explicit group law `bMul`. -/
def bMat (x : Fin 3 → ℝ) : SL2C :=
  ⟨!![(Real.exp (x 0) : ℂ), 0; (x 1 : ℂ) + (x 2 : ℂ) * I, (Real.exp (-x 0) : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]⟩
def bMul (x y : Fin 3 → ℝ) : Fin 3 → ℝ := ![x 0 + y 0, x 1 * Real.exp (y 0) + Real.exp (-x 0) * y 1, x 2 * Real.exp (y 0) + Real.exp (-x 0) * y 2]
lemma bMat_zero : bMat 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [bMat])
lemma bMat_mul (x y : Fin 3 → ℝ) : bMat (bMul x y) = bMat x * bMat y := Subtype.ext (by
  change (bMat (bMul x y)).1 = (bMat x).1 * (bMat y).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [bMat, bMul, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, neg_add_rev] <;> ring)
lemma continuous_bMul : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => bMul p.1 p.2 :=
  continuous_pi fun i => by fin_cases i <;> dsimp [bMul] <;> fun_prop
lemma bMul_right_bijective (y : Fin 3 → ℝ) : Function.Bijective (fun x => bMul x y) := by
  let inv : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun z => ![z 0 - y 0, Real.exp (-y 0) * (z 1 - Real.exp (-(z 0 - y 0)) * y 1), Real.exp (-y 0) * (z 2 - Real.exp (-(z 0 - y 0)) * y 2)]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun x => ?_, fun z => ?_⟩
  · ext i; fin_cases i <;> simp [inv, bMul, Real.exp_neg] <;> field_simp [Real.exp_ne_zero]
  · ext i; fin_cases i <;> simp [inv, bMul, Real.exp_neg] <;> field_simp [Real.exp_ne_zero] <;> ring

/-- **Fubini Constancy under `bMul`:** A strongly measurable function on `ℝ³` that is a.e.
left-invariant under every `bMul x` is a.e. constant. -/
theorem ae_const_of_bMul_invariant {E : Type*} [NormedAddCommGroup E] {F : (Fin 3 → ℝ) → E}
    (hF : StronglyMeasurable F) (hinv : ∀ x : Fin 3 → ℝ, ∀ᵐ y ∂volume, F (bMul x y) = F y) :
    ∃ c : E, ∀ᵐ x ∂volume, F x = c := by
  have hS_m : MeasurableSet {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | F (bMul p.1 p.2) ≠ F p.2} := by
    have hsm : StronglyMeasurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => ‖F (bMul p.1 p.2) - F p.2‖ :=
      ((hF.comp_measurable continuous_bMul.measurable).sub (hF.comp_measurable measurable_snd)).norm
    convert (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable using 1; ext p; simp [sub_eq_zero]
  have hprod0 : (volume.prod volume) {p : (Fin 3 → ℝ) × (Fin 3 → ℝ) | F (bMul p.1 p.2) ≠ F p.2} = 0 := by
    rw [Measure.prod_apply hS_m]; exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS_m)).mpr (ae_of_all _ fun x => by simpa [ae_iff] using hinv x)
  rw [Measure.prod_apply_symm hS_m] at hprod0
  have hae_y : ∀ᵐ y ∂volume, volume {x : Fin 3 → ℝ | F (bMul x y) ≠ F y} = 0 := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_m)).mp hprod0
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, volume {x : Fin 3 → ℝ | F (bMul x y₀) ≠ F y₀} = 0 := by
    by_contra h; push Not at h; exact (Metric.measure_ball_pos (volume : Measure (Fin 3 → ℝ)) 0 one_pos).ne' (measure_mono_null (fun y _ => h y) hae_y)
  refine ⟨F y₀, ?_⟩
  let N₀ : Set (Fin 3 → ℝ) := {z | F z ≠ F y₀}
  have hN₀_m : MeasurableSet N₀ := by
    have hsm : StronglyMeasurable fun z : Fin 3 → ℝ => ‖F z - F y₀‖ := (hF.sub stronglyMeasurable_const).norm
    convert (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable using 1; ext z; simp [N₀, sub_eq_zero]
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x => !![1, 0, 0; -Real.exp (-x 0) * y₀ 1, Real.exp (y₀ 0), 0; -Real.exp (-x 0) * y₀ 2, 0, Real.exp (y₀ 0)]
  have hderiv (x : Fin 3 → ℝ) : HasFDerivAt (fun t => bMul t y₀) (Matrix.toLin' (J x)).toContinuousLinearMap x := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
    let L := (Matrix.toLin' (J x)).toContinuousLinearMap
    refine ((hasFDerivAt_pi (φ' := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L)).mpr fun i => ?_).congr_fderiv (by ext v i; rfl)
    fin_cases i
    · have h0 := (p0.hasFDerivAt (x := x)).add_const (y₀ 0)
      have heq : p0 = p0.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 0 + y₀ 0) (p0.comp L) x; rwa [← heq]
    · have h1 := ((p1.hasFDerivAt (x := x)).mul_const (Real.exp (y₀ 0))).add (((Real.hasDerivAt_exp (-x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)).neg).mul_const (y₀ 1))
      have heq : Real.exp (y₀ 0) • p1 + y₀ 1 • ((Real.exp (-x 0)) • (-p0)) = p1.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 1 * Real.exp (y₀ 0) + Real.exp (-t 0) * y₀ 1) (p1.comp L) x; rwa [← heq]
    · have h2 := ((p2.hasFDerivAt (x := x)).mul_const (Real.exp (y₀ 0))).add (((Real.hasDerivAt_exp (-x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x)).neg).mul_const (y₀ 2))
      have heq : Real.exp (y₀ 0) • p2 + y₀ 2 • ((Real.exp (-x 0)) • (-p0)) = p2.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => t 2 * Real.exp (y₀ 0) + Real.exp (-t 0) * y₀ 2) (p2.comp L) x; rwa [← heq]
  have hdet (x : Fin 3 → ℝ) : 0 < (J x).det := by rw [Matrix.det_fin_three]; simp [J]
  have hdet_m : Measurable fun x => (J x).det := by rw [show (fun x => (J x).det) = fun _ => Real.exp (y₀ 0) * Real.exp (y₀ 0) from funext fun x => by rw [Matrix.det_fin_three]; simp [J]]; exact measurable_const
  rw [ae_iff]; change volume N₀ = 0; rw [← Set.image_preimage_eq N₀ (bMul_right_bijective y₀).2]
  exact (volume_image_eq_zero_iff_of_det_pos (bMul_right_bijective y₀).1 hderiv hdet_m hdet ((continuous_bMul.comp (continuous_id.prodMk continuous_const)).measurable hN₀_m)).mpr hy₀

/-- Continuity at a point of positive-measure neighborhoods upgrades a.e. constancy to pointwise equality. -/
lemma eq_const_of_ae_eq_of_continuousAt {E : Type*} [TopologicalSpace E] [T2Space E]
    {μ : Measure (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → E} {q₀ : Fin 3 → ℝ} {c : E}
    (hcont : ContinuousAt f q₀) (hae : ∀ᵐ q ∂μ, f q = c)
    (hopen : ∀ U : Set (Fin 3 → ℝ), IsOpen U → q₀ ∈ U → 0 < μ U) : f q₀ = c := by
  by_contra hne
  obtain ⟨U, hU_sub, hU_open, hq₀U⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hne))
  exact (hopen U hU_open hq₀U).ne' (measure_mono_null (fun q hqU => hU_sub hqU) hae)
end
end EverythingIsALie.Spacetime.Wigner