/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.PeriodicPartition4D

/-!
# Fréchet Completeness, Series Convergence, and Product Seminorm Bounds on Schwartz Spaces

1. **Fréchet Completeness (`completeSpace_schwartzMap`):**
   Every complex Schwartz space `SchwartzMap E ℂ` is a complete uniform space.
2. **Seminorm-Summable Series Convergence (`hasSum_schwartz_of_seminorm_summable`):**
   Any family `u : ι → SchwartzMap E ℂ` summable in every Schwartz seminorm with pointwise sum `f`
   satisfies `HasSum u f` in the Schwartz topology.
3. **Quantitative Tensor-Product Seminorm Bounds (`seminorm_prodSchwartz_le`,
   `seminorm_prodSchwartz_fourierBoxTestFn_le`):**
   Bounds every Schwartz seminorm of `prodSchwartz f` by products of factor seminorms and derives
   polynomial growth in `(1 + ‖K j‖)(1 + ‖M j‖)` for the periodic-box tensor basis.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex
open scoped Uniformity

noncomputable section

/-! ### Section 1: Fréchet Completeness and Series Convergence in `SchwartzMap E ℂ` -/

private lemma schwartzMap_cauchySeq_seminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → SchwartzMap E ℂ} (hu : CauchySeq u) (k n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, SchwartzMap.seminorm ℂ k n (u p - u q) < ε := by
  have hmem : {f : SchwartzMap E ℂ | SchwartzMap.seminorm ℂ k n f < ε} ∈ 𝓝 (0 : SchwartzMap E ℂ) :=
    (isOpen_lt ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k, n)) continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq, map_zero] using hε)
  have hu' : ∀ V ∈ 𝓤 (SchwartzMap E ℂ), ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, (u p, u q) ∈ V :=
    cauchySeq_iff.mp hu
  have hV : {pq : SchwartzMap E ℂ × SchwartzMap E ℂ |
      pq.2 - pq.1 ∈ {f : SchwartzMap E ℂ | SchwartzMap.seminorm ℂ k n f < ε}} ∈
      𝓤 (SchwartzMap E ℂ) := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.preimage_mem_comap hmem
  obtain ⟨N, hN⟩ := hu' _ hV
  exact ⟨N, fun p hp q hq => by simpa only [Set.mem_ofPred_eq] using hN q hq p hp⟩

/-- `SchwartzMap E ℂ` is a complete uniform (Fréchet) space for every real normed space `E`. -/
theorem completeSpace_schwartzMap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (SchwartzMap E ℂ) := by
  have hcg : (𝓤 (SchwartzMap E ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huc : ∀ n : ℕ,
      ∃ g : E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℂ,
        TendstoUniformly (fun p => iteratedFDeriv ℝ n (⇑(u p))) g atTop := fun n => by
    have hcs : UniformCauchySeqOn (fun p => iteratedFDeriv ℝ n (⇑(u p))) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := schwartzMap_cauchySeq_seminorm hu 0 n hε
      refine ⟨N, fun p hp q hq x _ => ?_⟩
      rw [dist_eq_norm, ← iteratedFDeriv_sub_apply ((u p).smooth n).contDiffAt ((u q).smooth n).contDiffAt]
      have h1 : ‖x‖ ^ 0 * ‖iteratedFDeriv ℝ n (⇑(u p) - ⇑(u q)) x‖ ≤ SchwartzMap.seminorm ℂ 0 n (u p - u q) :=
        SchwartzMap.le_seminorm ℂ 0 n (u p - u q) x
      simpa only [pow_zero, one_mul] using h1.trans_lt (hN p hp q hq)
    have hpt : ∀ x : E, ∃ y, Tendsto (fun p => iteratedFDeriv ℝ n (⇑(u p)) x) atTop (𝓝 y) :=
      fun x => cauchySeq_tendsto_of_complete (hcs.cauchySeq (Set.mem_univ x))
    choose g hg using hpt
    refine ⟨g, ?_⟩
    rw [← tendstoUniformlyOn_univ]
    exact hcs.tendstoUniformlyOn_of_tendsto fun x _ => hg x
  choose g hg using huc
  let f₀ : E → ℂ := fun x => g 0 x Fin.elim0
  have hderiv_step : ∀ n : ℕ, ∀ x : E,
      HasFDerivAt (g n)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ (g (n + 1) x)) x := by
    intro n x
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℂ
    have htu : TendstoUniformly (fun p y => e (iteratedFDeriv ℝ (n + 1) (⇑(u p)) y))
        (fun y => e (g (n + 1) y)) atTop :=
      e.isometry.uniformContinuous.comp_tendstoUniformly (hg (n + 1))
    refine hasFDerivAt_of_tendstoUniformly htu (fun p y => ?_) (fun y => (hg n).tendsto_at y) x
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n (⇑(u p))) y :=
      ((u p).smooth (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) y
    have heq : fderiv ℝ (iteratedFDeriv ℝ n (⇑(u p))) y = e (iteratedFDeriv ℝ (n + 1) (⇑(u p)) y) := by
      have h := congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := (u p : E → ℂ)) (n := n)) y
      dsimp only [Function.comp_apply] at h
      rw [h]; exact (e.apply_symm_apply _).symm
    rw [← heq]; exact hdiff.hasFDerivAt
  have hiter_eq : ∀ n : ℕ, iteratedFDeriv ℝ n f₀ = g n := by
    intro n; induction n with
    | zero => ext x v; simp [f₀, iteratedFDeriv_zero_apply, Subsingleton.elim v Fin.elim0]
    | succ n ih =>
      ext x v; rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hderiv_step n x).fderiv]; simp
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f₀ :=
    contDiff_of_differentiable_iteratedFDeriv fun n _ => by
      rw [hiter_eq n]; exact fun x => (hderiv_step n x).differentiableAt
  have htail : ∀ (k n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, ∀ p ≥ N, ∀ x : E,
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n f₀ x‖ ≤ ε := by
    intro k n ε hε
    obtain ⟨N, hN⟩ := schwartzMap_cauchySeq_seminorm hu k n hε
    refine ⟨N, fun p hp x => ?_⟩
    have htend : Tendsto (fun q => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n (⇑(u q)) x‖)
        atTop (𝓝 (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n f₀ x‖)) := by
      rw [hiter_eq n]
      exact (continuous_const.mul (continuous_const.sub continuous_id).norm).continuousAt.tendsto.comp
        ((hg n).tendsto_at x)
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun q hq => by
      rw [← iteratedFDeriv_sub_apply ((u p).smooth n).contDiffAt ((u q).smooth n).contDiffAt]
      exact (SchwartzMap.le_seminorm ℂ k n (u p - u q) x).trans (hN p hp q hq).le⟩)
  let f : SchwartzMap E ℂ :=
    { toFun := f₀
      smooth' := hsmooth
      decay' := fun k n => by
        obtain ⟨N, hN⟩ := htail k n zero_lt_one
        refine ⟨SchwartzMap.seminorm ℂ k n (u N) + 1, fun x => ?_⟩
        have htri : ‖iteratedFDeriv ℝ n f₀ x‖ ≤
            ‖iteratedFDeriv ℝ n (⇑(u N)) x‖ + ‖iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x‖ := by
          simpa using norm_sub_le (iteratedFDeriv ℝ n (⇑(u N)) x)
            (iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x)
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f₀ x‖
            ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u N)) x‖ +
              ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x‖ := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg x) k)
          _ ≤ SchwartzMap.seminorm ℂ k n (u N) + 1 :=
              add_le_add (SchwartzMap.le_seminorm ℂ k n (u N) x) (hN N le_rfl x) }
  refine ⟨f, ?_⟩
  rw [(schwartz_withSeminorms ℂ E ℂ).tendsto_nhds_atTop u f]
  intro kn ε hε
  obtain ⟨N, hN⟩ := htail kn.1 kn.2 (half_pos hε)
  refine ⟨N, fun p hp => ?_⟩
  have hle : SchwartzMap.seminorm ℂ kn.1 kn.2 (u p - f) ≤ ε / 2 :=
    SchwartzMap.seminorm_le_bound ℂ kn.1 kn.2 (u p - f) (half_pos hε).le fun x => by
      change ‖x‖ ^ kn.1 * ‖iteratedFDeriv ℝ kn.2 (⇑(u p) - ⇑f) x‖ ≤ ε / 2
      rw [iteratedFDeriv_sub_apply ((u p).smooth kn.2).contDiffAt (f.smooth kn.2).contDiffAt]
      exact hN p hp x
  exact hle.trans_lt (half_lt_self hε)

/-- Point evaluation `f ↦ f x` is continuous on `SchwartzMap E ℂ`. -/
lemma continuous_eval_schwartzMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    Continuous (fun f : SchwartzMap E ℂ => f x) := by
  let L : SchwartzMap E ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun f => f x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : (normSeminorm ℂ ℂ).comp L ≤ SchwartzMap.seminorm ℂ 0 0 := fun f => by
    change ‖f x‖ ≤ SchwartzMap.seminorm ℂ 0 0 f
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 f x
  exact WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ) (norm_withSeminorms ℂ ℂ) L
    fun _ => ⟨{(0, 0)}, 1, fun f => by simpa using hle f⟩

/-- Any family `u : ι → SchwartzMap E ℂ` summable in every Schwartz seminorm with pointwise sum `f`
satisfies `HasSum u f` in the Fréchet topology of `SchwartzMap E ℂ`. -/
theorem hasSum_schwartz_of_seminorm_summable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ι → SchwartzMap E ℂ} {f : SchwartzMap E ℂ}
    (hsem : ∀ k n : ℕ, Summable (fun i : ι => SchwartzMap.seminorm ℂ k n (u i)))
    (hpt : ∀ x : E, HasSum (fun i : ι => u i x) (f x)) :
    HasSum u f := by
  have : CompleteSpace (SchwartzMap E ℂ) := completeSpace_schwartzMap E
  classical
  let S : Finset ι → SchwartzMap E ℂ := fun s => ∑ i ∈ s, u i
  have hcauchy : Cauchy (Filter.map S Filter.atTop) := by
    rw [cauchy_map_iff]
    refine ⟨Filter.atTop_neBot, fun V hV => ?_⟩
    rw [uniformity_eq_comap_nhds_zero] at hV
    rcases Filter.mem_comap.mp hV with ⟨W, hW_nhds, hW_sub⟩
    rcases ((schwartz_withSeminorms ℂ E ℂ).hasBasis_zero_ball.mem_iff).mp hW_nhds with ⟨⟨F, r⟩, hr, hFr⟩
    have hvan : ∀ km : ℕ × ℕ, ∃ s₀ : Finset ι, ∀ t : Finset ι, Disjoint t s₀ →
        ∑ i ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 (u i) < r / 2 := fun km => by
      obtain ⟨s₀, hs₀⟩ := (hsem km.1 km.2).vanishing (Metric.ball_mem_nhds 0 (half_pos hr))
      refine ⟨s₀, fun t ht => ?_⟩
      have hmem := hs₀ t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)] at hmem
      exact hmem
    choose s_km hs_km using hvan
    let s₀ : Finset ι := F.biUnion s_km
    refine Filter.mem_prod_iff.mpr ⟨Set.Ici s₀, Filter.Ici_mem_atTop s₀,
      Set.Ici s₀, Filter.Ici_mem_atTop s₀, fun pq hpq => hW_sub (hFr ?_)⟩
    rcases hpq with ⟨hs₁, hs₂⟩
    simp only [Set.mem_Ici] at hs₁ hs₂
    rw [Seminorm.mem_ball_zero]
    change (F.sup (schwartzSeminormFamily ℂ E ℂ)) (S pq.2 - S pq.1) < r
    refine Seminorm.finset_sup_apply_lt hr fun km hkm => ?_
    have hdiff : S pq.2 - S pq.1 = (∑ i ∈ pq.2 \ pq.1, u i) - ∑ i ∈ pq.1 \ pq.2, u i := by
      dsimp only [S]
      have h2 : ∑ i ∈ pq.2, u i = (∑ i ∈ pq.2 \ pq.1, u i) + ∑ i ∈ pq.2 ∩ pq.1, u i := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter pq.2 pq.1), Finset.sdiff_union_inter]
      have h1 : ∑ i ∈ pq.1, u i = (∑ i ∈ pq.1 \ pq.2, u i) + ∑ i ∈ pq.1 ∩ pq.2, u i := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter pq.1 pq.2), Finset.sdiff_union_inter]
      rw [h2, h1, Finset.inter_comm pq.1 pq.2]; abel
    rw [hdiff]
    have hdisj1 : Disjoint (pq.2 \ pq.1) (s_km km) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp hi1).2
        (hs₁ (Finset.mem_biUnion.mpr ⟨km, hkm, hi2⟩))
    have hdisj2 : Disjoint (pq.1 \ pq.2) (s_km km) :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp hi1).2
        (hs₂ (Finset.mem_biUnion.mpr ⟨km, hkm, hi2⟩))
    have hsum_le (t : Finset ι) :
        SchwartzMap.seminorm ℂ km.1 km.2 (∑ i ∈ t, u i) ≤
          ∑ i ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 (u i) := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (map_add_le_add _ _ _).trans (add_le_add le_rfl ih)
    calc SchwartzMap.seminorm ℂ km.1 km.2 ((∑ i ∈ pq.2 \ pq.1, u i) - ∑ i ∈ pq.1 \ pq.2, u i)
        ≤ SchwartzMap.seminorm ℂ km.1 km.2 (∑ i ∈ pq.2 \ pq.1, u i) +
            SchwartzMap.seminorm ℂ km.1 km.2 (∑ i ∈ pq.1 \ pq.2, u i) := map_sub_le_add _ _ _
      _ ≤ (∑ i ∈ pq.2 \ pq.1, SchwartzMap.seminorm ℂ km.1 km.2 (u i)) +
            (∑ i ∈ pq.1 \ pq.2, SchwartzMap.seminorm ℂ km.1 km.2 (u i)) :=
          add_le_add (hsum_le _) (hsum_le _)
      _ < r / 2 + r / 2 := add_lt_add (hs_km km _ hdisj1) (hs_km km _ hdisj2)
      _ = r := add_halves r
  obtain ⟨g, hg⟩ := CompleteSpace.complete hcauchy
  have hsum_g : HasSum u g := hg
  have hgf : g = f := by
    ext x
    have hpt_g : HasSum (fun i : ι => u i x) (g x) := by
      let ev : SchwartzMap E ℂ →L[ℂ] ℂ :=
        { toFun := fun h => h x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
          cont := continuous_eval_schwartzMap x }
      exact ev.hasSum hsum_g
    exact hpt_g.unique (hpt x)
  rwa [← hgf]

/-! ### Section 2: Quantitative Seminorm Bounds on `prodSchwartz` -/

lemma one_add_pow_le_two_pow (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    (1 + u) ^ k ≤ (2 : ℝ) ^ k * (1 + u ^ k) := by
  rcases le_total 1 u with h | h
  · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + u ≤ 2 * u) k).trans_eq (mul_pow 2 u k)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]
  · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + u ≤ 2) k
    nlinarith [pow_nonneg hu k, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) k]

private lemma norm_iteratedFDeriv_comp_opNorm_le_one' {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {g : E₂ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) (i : ℕ) (x : E₁) :
    ‖iteratedFDeriv ℝ i (fun y => g (L y)) x‖ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ := by
  rw [show (fun y => g (L y)) = g ∘ L from rfl,
    L.iteratedFDeriv_comp_right (hg.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hL)
      (norm_nonneg _)).trans_eq (by simp))

private lemma weighted_prodSchwartz_bound :
    ∀ (n a b : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Fin n → TestFn4D) (x : Fin n → Momentum),
      (∏ j : Fin n, (1 + ‖x j‖) ^ a) * ‖iteratedFDeriv ℝ b (⇑(prodSchwartz f)) x‖ ≤
        C * ∏ j : Fin n, ∑ i ∈ Finset.range (b + 1),
          (SchwartzMap.seminorm ℂ 0 i (f j) + SchwartzMap.seminorm ℂ a i (f j))
  | 0, _, b => ⟨1, zero_le_one, fun f x => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one]
      have hconst : (⇑(prodSchwartz f) : (Fin 0 → Momentum) → ℂ) = fun _ => (1 : ℂ) :=
        funext fun y => by change ∏ k : Fin 0, f k (y k) = 1; simp
      rw [hconst]
      cases b with
      | zero => rw [norm_iteratedFDeriv_zero]; simp
      | succ b' => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero b'), Pi.zero_apply, norm_zero]; exact zero_le_one⟩
  | n + 1, a, b => by
    choose Ct hCt_nn hCt using fun r : ℕ => weighted_prodSchwartz_bound n a r
    let C : ℝ := (2 : ℝ) ^ a * ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * Ct (b - i)
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hCt_nn (b - i)))
    refine ⟨C, hC_nn, fun f x => ?_⟩
    let P0 : (Fin (n + 1) → Momentum) →L[ℝ] Momentum :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Momentum) 0
    have hP0 : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [P0, one_mul] using norm_le_pi_norm v 0
    let tailCLM : (Fin (n + 1) → Momentum) →L[ℝ] (Fin n → Momentum) := LinearMap.toContinuousLinearMap
      { toFun := fun y k => y k.succ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have htail_norm : ‖tailCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => norm_le_pi_norm v k.succ
    let ft : Fin n → TestFn4D := fun k => f k.succ
    have hsplit : (⇑(prodSchwartz f) : (Fin (n + 1) → Momentum) → ℂ) =
        fun y => f 0 (P0 y) * prodSchwartz ft (tailCLM y) := funext fun y => by
      change ∏ k : Fin (n + 1), f k (y k) = _
      rw [Fin.prod_univ_succ]; rfl
    rw [hsplit, Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := b) (N := (⊤ : ℕ∞))
      (((f 0).smooth ⊤).comp P0.contDiff) (((prodSchwartz ft).smooth ⊤).comp tailCLM.contDiff)
      x (WithTop.coe_le_coe.mpr le_top)
    have hsum_nn (g : TestFn4D) (r : ℕ) : 0 ≤ ∑ i ∈ Finset.range (r + 1),
        (SchwartzMap.seminorm ℂ 0 i g + SchwartzMap.seminorm ℂ a i g) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
    set S0 : ℝ := ∑ r ∈ Finset.range (b + 1),
      (SchwartzMap.seminorm ℂ 0 r (f 0) + SchwartzMap.seminorm ℂ a r (f 0))
    set St : ℝ := ∏ k : Fin n, ∑ r ∈ Finset.range (b + 1),
      (SchwartzMap.seminorm ℂ 0 r (ft k) + SchwartzMap.seminorm ℂ a r (ft k))
    calc (1 + ‖x 0‖) ^ a * (∏ k : Fin n, (1 + ‖x k.succ‖) ^ a) *
          ‖iteratedFDeriv ℝ b (fun y => f 0 (P0 y) * prodSchwartz ft (tailCLM y)) x‖
        ≤ (1 + ‖x 0‖) ^ a * (∏ k : Fin n, (1 + ‖x k.succ‖) ^ a) *
            ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y => f 0 (P0 y)) x‖ *
              ‖iteratedFDeriv ℝ (b - i) (fun y => prodSchwartz ft (tailCLM y)) x‖ :=
          mul_le_mul_of_nonneg_left hleib (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      _ = ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) *
            ((1 + ‖x 0‖) ^ a * ‖iteratedFDeriv ℝ i (fun y => f 0 (P0 y)) x‖) *
            ((∏ k : Fin n, (1 + ‖x k.succ‖) ^ a) *
              ‖iteratedFDeriv ℝ (b - i) (fun y => prodSchwartz ft (tailCLM y)) x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ((2 : ℝ) ^ a * S0) * (Ct (b - i) * St) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h1 : (1 + ‖x 0‖) ^ a * ‖iteratedFDeriv ℝ i (fun y => f 0 (P0 y)) x‖ ≤ (2 : ℝ) ^ a * S0 := by
            have hcomp := norm_iteratedFDeriv_comp_opNorm_le_one' ((f 0).smooth ⊤) P0 hP0 i x
            have h1x := one_add_pow_le_two_pow ‖x 0‖ (norm_nonneg _) a
            calc (1 + ‖x 0‖) ^ a * ‖iteratedFDeriv ℝ i (fun y => f 0 (P0 y)) x‖
                ≤ ((2 : ℝ) ^ a * (1 + ‖x 0‖ ^ a)) * ‖iteratedFDeriv ℝ i (f 0) (x 0)‖ :=
                  mul_le_mul h1x hcomp (norm_nonneg _) (by positivity)
              _ = (2 : ℝ) ^ a * (‖x 0‖ ^ 0 * ‖iteratedFDeriv ℝ i (f 0) (x 0)‖ +
                    ‖x 0‖ ^ a * ‖iteratedFDeriv ℝ i (f 0) (x 0)‖) := by simp; ring
              _ ≤ (2 : ℝ) ^ a * (SchwartzMap.seminorm ℂ 0 i (f 0) + SchwartzMap.seminorm ℂ a i (f 0)) :=
                  mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.le_seminorm ℂ 0 i (f 0) (x 0))
                    (SchwartzMap.le_seminorm ℂ a i (f 0) (x 0))) (by positivity)
              _ ≤ (2 : ℝ) ^ a * S0 := mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun r => SchwartzMap.seminorm ℂ 0 r (f 0) + SchwartzMap.seminorm ℂ a r (f 0))
                    (fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) hi) (by positivity)
          have h2 : (∏ k : Fin n, (1 + ‖x k.succ‖) ^ a) *
              ‖iteratedFDeriv ℝ (b - i) (fun y => prodSchwartz ft (tailCLM y)) x‖ ≤ Ct (b - i) * St := by
            have hcomp := norm_iteratedFDeriv_comp_opNorm_le_one' ((prodSchwartz ft).smooth ⊤) tailCLM htail_norm (b - i) x
            refine ((mul_le_mul_of_nonneg_left hcomp (Finset.prod_nonneg fun _ _ => by positivity)).trans
              (hCt (b - i) ft (tailCLM x))).trans (mul_le_mul_of_nonneg_left ?_ (hCt_nn (b - i)))
            exact Finset.prod_le_prod (fun k _ => hsum_nn (ft k) (b - i)) fun k _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right (Nat.sub_le b i) 1))
                fun _ _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
            (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (hsum_nn (f 0) b)))
      _ = C * (S0 * St) := by
          dsimp only [C]
          calc ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * ((2 : ℝ) ^ a * S0) * (Ct (b - i) * St)
              = ∑ i ∈ Finset.range (b + 1), ((2 : ℝ) ^ a * ((b.choose i : ℝ) * Ct (b - i))) * (S0 * St) :=
                Finset.sum_congr rfl fun _ _ => by ring
            _ = ((2 : ℝ) ^ a * ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * Ct (b - i)) * (S0 * St) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Quantitative Schwartz seminorm bound for `prodSchwartz f` in terms of the factor seminorms. -/
theorem seminorm_prodSchwartz_le (n a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Fin n → TestFn4D,
      SchwartzMap.seminorm ℂ a b (prodSchwartz f) ≤
        C * ∏ j : Fin n, ∑ i ∈ Finset.range (b + 1),
          (SchwartzMap.seminorm ℂ 0 i (f j) + SchwartzMap.seminorm ℂ a i (f j)) := by
  obtain ⟨C, hC_nn, hC⟩ := weighted_prodSchwartz_bound n a b
  refine ⟨C, hC_nn, fun f => SchwartzMap.seminorm_le_bound ℂ a b _
    (mul_nonneg hC_nn (Finset.prod_nonneg fun j _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) fun x => ?_⟩
  have hnorm_le : ‖x‖ ^ a ≤ ∏ j : Fin n, (1 + ‖x j‖) ^ a := by
    rw [show (∏ j : Fin n, (1 + ‖x j‖) ^ a) = (∏ j : Fin n, (1 + ‖x j‖)) ^ a from Finset.prod_pow _ _ _]
    refine pow_le_pow_left₀ (norm_nonneg x)
      ((pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)).mpr fun j => ?_) a
    calc ‖x j‖ ≤ 1 + ‖x j‖ := by linarith
      _ ≤ ∏ k : Fin n, (1 + ‖x k‖) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k : Fin n => 1 + ‖x k‖) (Finset.mem_univ j)]
        exact le_mul_of_one_le_right (by linarith [norm_nonneg (x j)])
          (Finset.one_le_prod fun k _ => by linarith [norm_nonneg (x k)])
  exact (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)).trans (hC f x)

/-- Polynomial Schwartz seminorm bound for the tensor product `prodSchwartz (fun j => fourierBoxTestFn (K j) (M j))`. -/
theorem seminorm_prodSchwartz_fourierBoxTestFn_le (n a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K M : Fin n → Lat4,
      SchwartzMap.seminorm ℂ a b (prodSchwartz fun j => fourierBoxTestFn (K j) (M j)) ≤
        C * ∏ j : Fin n, (1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := seminorm_prodSchwartz_le n a b
  choose C0 hC0_nn hC0 using fun i : ℕ => seminorm_fourierBoxTestFn_le 0 i
  choose Ca hCa_nn hCa using fun i : ℕ => seminorm_fourierBoxTestFn_le a i
  let Cf : ℝ := ∑ i ∈ Finset.range (b + 1), (C0 i + Ca i)
  have hCf_nn : 0 ≤ Cf := Finset.sum_nonneg fun i _ => add_nonneg (hC0_nn i) (hCa_nn i)
  refine ⟨Cp * Cf ^ n, by positivity, fun K M => ?_⟩
  refine (hCp _).trans ?_
  have hfac (j : Fin n) :
      ∑ i ∈ Finset.range (b + 1),
        (SchwartzMap.seminorm ℂ 0 i (fourierBoxTestFn (K j) (M j)) +
          SchwartzMap.seminorm ℂ a i (fourierBoxTestFn (K j) (M j))) ≤
      Cf * ((1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b) := by
    dsimp only [Cf]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hK_ge : 1 ≤ (1 + ‖K j‖) ^ a := one_le_pow₀ (by linarith [norm_nonneg (K j)])
    have hM_le : (1 + ‖M j‖) ^ i ≤ (1 + ‖M j‖) ^ b :=
      pow_le_pow_right₀ (by linarith [norm_nonneg (M j)]) hi_le
    have h1 : SchwartzMap.seminorm ℂ 0 i (fourierBoxTestFn (K j) (M j)) ≤
        C0 i * ((1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b) := by
      have h := hC0 i (K j) (M j)
      simp only [pow_zero, mul_one] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (hM_le.trans (le_mul_of_one_le_left (by positivity) hK_ge)) (hC0_nn i))
    have h2 : SchwartzMap.seminorm ℂ a i (fourierBoxTestFn (K j) (M j)) ≤
        Ca i * ((1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b) :=
      (hCa i (K j) (M j)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (by positivity)) (hCa_nn i))
    linarith
  calc Cp * ∏ j : Fin n, ∑ i ∈ Finset.range (b + 1),
        (SchwartzMap.seminorm ℂ 0 i (fourierBoxTestFn (K j) (M j)) +
          SchwartzMap.seminorm ℂ a i (fourierBoxTestFn (K j) (M j)))
      ≤ Cp * ∏ j : Fin n, (Cf * ((1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b)) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun j _ => Finset.sum_nonneg fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
            fun j _ => hfac j) hCp_nn
    _ = Cp * Cf ^ n * ∏ j : Fin n, (1 + ‖K j‖) ^ a * (1 + ‖M j‖) ^ b := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
