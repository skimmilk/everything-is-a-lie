/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975SemigroupBound

/-!
# Unconditional 4D OS 1975 Self-Adjoint Positive Contraction Semigroup

For EVERY exact 1975 Osterwalder–Schrader system `E : OS1975SchwingerSystem4D` (defined only on
`𝒮₀(ℝ^{4n})` with strictly time-ordered reflection positivity `0 < t₁ < … < t_k`), lifts the
contraction bound `osTimeAlgAct1975_norm_le` from `OS1975SemigroupBound.lean` to the bounded
Euclidean time-translation contraction semigroup `osTimeT1975 E t ht : OSHilbert1975 E →L[ℂ] OSHilbert1975 E`
(`t ≥ 0`), establishing `‖osTimeT1975 E t ht‖ ≤ 1`, `osTimeT1975_zero`, `osTimeT1975_add`,
`osTimeT1975_selfAdj`, `osTimeT1975_pos`, `osTimeT1975_vac`, `osTimeT1975_comm_spaceU`, and
strong right-continuity `osTimeT1975_tendsto_zero`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

section OS1975Semigroup

variable (E : OS1975SchwingerSystem4D)

private def osTimeTQuot1975 (t : ℝ) (ht : 0 ≤ t) : OSGNSQuot1975 E →L[ℂ] OSGNSQuot1975 E :=
  let hker : osNullSpace1975 E ≤ LinearMap.ker ((osQuotMk1975 E).comp (osTimeAlgAct1975 t ht)) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, osQuotMk1975_eq_zero_iff, mem_osNullSpace1975_iff]
    have hbd := osTimeAlgAct1975_norm_le E ht x
    have hx0 : ‖osEmbed1975 E x‖ = 0 := by
      rw [← sq_eq_zero_iff, osEmbed1975_norm_sq, (mem_osNullSpace1975_iff E x).mp hx]; simp
    rw [hx0] at hbd
    have h0 : ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ = 0 := le_antisymm hbd (norm_nonneg _)
    have hre : (osInner1975 E (osTimeAlgAct1975 t ht x) (osTimeAlgAct1975 t ht x)).re = 0 := by
      rw [← osEmbed1975_norm_sq, h0]; simp
    exact Complex.ext hre (osInner1975_self_im_re E _).1
  let T₀LM : OSGNSQuot1975 E →ₗ[ℂ] OSGNSQuot1975 E :=
    Submodule.liftQ (osNullSpace1975 E) ((osQuotMk1975 E).comp (osTimeAlgAct1975 t ht)) hker
  T₀LM.mkContinuous 1 fun q => by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E q
    rw [one_mul]
    have h1 := osTimeAlgAct1975_norm_le E ht x
    change ‖osQuotMk1975 E (osTimeAlgAct1975 t ht x)‖ ≤ ‖osQuotMk1975 E x‖
    simpa only [osEmbed1975, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, (osToHilbert1975 E).norm_map] using h1

private lemma osTimeTQuot1975_norm_le (t : ℝ) (ht : 0 ≤ t) : ‖osTimeTQuot1975 E t ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E q
  rw [one_mul]
  change ‖osQuotMk1975 E (osTimeAlgAct1975 t ht x)‖ ≤ ‖osQuotMk1975 E x‖
  have h1 := osTimeAlgAct1975_norm_le E ht x
  simpa only [osEmbed1975, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, (osToHilbert1975 E).norm_map] using h1

/-- **OS 1975 Contraction Semigroup Operator `T_t = e^{-t H}` (`t ≥ 0`):**
Bounded linear contraction on `OSHilbert1975 E` with `‖osTimeT1975 E t ht‖ ≤ 1`. -/
def osTimeT1975 (t : ℝ) (ht : 0 ≤ t) : OSHilbert1975 E →L[ℂ] OSHilbert1975 E :=
  let T₀ := osTimeTQuot1975 E t ht
  let extT : OSHilbert1975 E → OSHilbert1975 E := UniformSpace.Completion.map T₀
  have hcont : Continuous extT := UniformSpace.Completion.continuous_map
  have hcoe (q : OSGNSQuot1975 E) : extT (q : OSHilbert1975 E) = (T₀ q : OSHilbert1975 E) :=
    UniformSpace.Completion.map_coe T₀.uniformContinuous q
  let TLM : OSHilbert1975 E →ₗ[ℂ] OSHilbert1975 E :=
    { toFun := extT
      map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
        (isClosed_eq (hcont.comp continuous_add) ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
        fun x y => by
          change extT ((x : OSHilbert1975 E) + (y : OSHilbert1975 E)) = extT x + extT y
          rw [← UniformSpace.Completion.coe_add, hcoe, hcoe, hcoe, map_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c u => UniformSpace.Completion.induction_on u
        (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
        fun x => by
          change extT (c • (x : OSHilbert1975 E)) = c • extT x
          rw [← UniformSpace.Completion.coe_smul, hcoe, hcoe, map_smul, UniformSpace.Completion.coe_smul] }
  TLM.mkContinuous 1 fun u => UniformSpace.Completion.induction_on u
    (isClosed_le (continuous_norm.comp hcont) (continuous_const.mul continuous_norm)) fun q => by
      change ‖extT q‖ ≤ 1 * ‖(q : OSHilbert1975 E)‖
      rw [hcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, one_mul]
      exact (T₀.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg q) (osTimeTQuot1975_norm_le E t ht))

lemma osTimeT1975_congr {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : t₁ = t₂) :
    osTimeT1975 E t₁ ht₁ = osTimeT1975 E t₂ ht₂ := by
  subst h; rfl

lemma osTimeT1975_embed {t : ℝ} (ht : 0 ≤ t) (x : OrderedBorchersAlg) :
    osTimeT1975 E t ht (osEmbed1975 E x) = osEmbed1975 E (osTimeAlgAct1975 t ht x) :=
  UniformSpace.Completion.map_coe (osTimeTQuot1975 E t ht).uniformContinuous (osQuotMk1975 E x)

theorem osTimeT1975_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖osTimeT1975 E t ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  exact UniformSpace.Completion.induction_on u
    (isClosed_le (continuous_norm.comp (osTimeT1975 E t ht).continuous) (continuous_const.mul continuous_norm)) fun q => by
      obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E q
      change ‖osTimeT1975 E t ht (osEmbed1975 E x)‖ ≤ 1 * ‖osEmbed1975 E x‖
      rw [osTimeT1975_embed, one_mul]; exact osTimeAlgAct1975_norm_le E ht x

theorem osTimeT1975_zero (ψ : OSHilbert1975 E) : osTimeT1975 E 0 le_rfl ψ = ψ := by
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq (osTimeT1975 E 0 le_rfl).continuous continuous_id) fun x => ?_
  rw [osTimeT1975_embed]; refine congr_arg (osEmbed1975 E) ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c => rw [osTimeAlgAct1975_single, orderedShiftTime_zero]

theorem osTimeT1975_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ψ : OSHilbert1975 E) :
    osTimeT1975 E (t₁ + t₂) (add_nonneg ht₁ ht₂) ψ = osTimeT1975 E t₁ ht₁ (osTimeT1975 E t₂ ht₂ ψ) := by
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq (osTimeT1975 E (t₁ + t₂) _).continuous
      ((osTimeT1975 E t₁ ht₁).continuous.comp (osTimeT1975 E t₂ ht₂).continuous))
    fun x => by rw [osTimeT1975_embed, osTimeT1975_embed, osTimeT1975_embed, osTimeAlgAct1975_add]

theorem osTimeT1975_selfAdj {t : ℝ} (ht : 0 ≤ t) (φ ψ : OSHilbert1975 E) :
    ⟪osTimeT1975 E t ht φ, ψ⟫_ℂ = ⟪φ, osTimeT1975 E t ht ψ⟫_ℂ := by
  refine (denseRange_osEmbed1975 E).induction_on φ
    (isClosed_eq ((osTimeT1975 E t ht).continuous.inner continuous_const) (continuous_id.inner continuous_const)) fun x => ?_
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner (osTimeT1975 E t ht).continuous)) fun y => ?_
  rw [osTimeT1975_embed, osTimeT1975_embed, osEmbed1975_inner, osEmbed1975_inner, osInner1975_osTimeAlgAct_symm]

theorem osTimeT1975_pos {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert1975 E) :
    0 ≤ (⟪ψ, osTimeT1975 E t ht ψ⟫_ℂ).re := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hsplit : osTimeT1975 E t ht ψ = osTimeT1975 E (t / 2) ht2 (osTimeT1975 E (t / 2) ht2 ψ) := by
    rw [osTimeT1975_congr E ht (add_nonneg ht2 ht2) (by ring)]
    exact osTimeT1975_add E ht2 ht2 ψ
  rw [hsplit, ← osTimeT1975_selfAdj E ht2, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem osTimeT1975_vac {t : ℝ} (ht : 0 ≤ t) : osTimeT1975 E t ht (osVac1975 E) = osVac1975 E := by
  rw [osVac1975, osTimeT1975_embed, osWordSingle1975, osTimeAlgAct1975_single]
  have hnil : orderedShiftTime t ht orderedNil = orderedNil := Subtype.ext (by simp [orderedShiftTime, orderedNil])
  rw [hnil]

private lemma osTimeAlgAct1975_comm_space {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ) (x : OrderedBorchersAlg) :
    osTimeAlgAct1975 t ht (osSpaceAlgAct1975 a x) = osSpaceAlgAct1975 a (osTimeAlgAct1975 t ht x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osSpaceAlgAct1975_single, osTimeAlgAct1975_single, osTimeAlgAct1975_single,
      osSpaceAlgAct1975_single, orderedShiftTime_space_comm]

theorem osTimeT1975_comm_spaceU {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ) (ψ : OSHilbert1975 E) :
    osTimeT1975 E t ht (osSpaceU1975 E a ψ) = osSpaceU1975 E a (osTimeT1975 E t ht ψ) := by
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq ((osTimeT1975 E t ht).continuous.comp (osSpaceU1975 E a).continuous)
      ((osSpaceU1975 E a).continuous.comp (osTimeT1975 E t ht).continuous)) fun x => ?_
  rw [osSpaceU1975_embed, osTimeT1975_embed, osTimeT1975_embed, osSpaceU1975_embed, osTimeAlgAct1975_comm_space]

/-- Strong right-continuity of `t ↦ osTimeT1975 E t ht ψ` at `0⁺`. -/
theorem osTimeT1975_tendsto_zero (ψ : OSHilbert1975 E) :
    Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT1975 E t.1 t.2 ψ) (𝓝 ⟨0, le_rfl⟩) (𝓝 ψ) := by
  have hword_inner (w : OrderedOSWord) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => ⟪osEmbed1975 E (osWordSingle1975 w),
          osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ)
        (𝓝 ⟨0, le_rfl⟩) (𝓝 ⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ) := by
    let n : ℕ := w.1.length
    let f (t : ℝ) : Fin (n + n) → TestFn4D :=
      Fin.append (fun i => thetaTestFn (w.1[n - 1 - i.1]'(by omega)).1)
        (fun j => euclidTransTestFn (euclidTimeVec t) (w.1[j.1]).1)
    have hlen (t : {s : ℝ // 0 ≤ s}) :
        (osWordReflect w.1 ++ (orderedShiftTime t.1 t.2 w).1.map Subtype.val).length = n + n := by
      simp only [orderedShiftTime, List.length_append, List.length_map, osWordReflect, List.length_reverse, n]
    have hslot (t : {s : ℝ // 0 ≤ s})
        (i : Fin (osWordReflect w.1 ++ (orderedShiftTime t.1 t.2 w).1.map Subtype.val).length) :
        (osWordReflect w.1 ++ (orderedShiftTime t.1 t.2 w).1.map Subtype.val)[i.1] = f t.1 (i.cast (hlen t)) := by
      by_cases hi : i.1 < n
      · have hlu : i.1 < (osWordReflect w.1).length := by simp [osWordReflect]; exact hi
        rw [List.getElem_append_left hlu, show i.cast (hlen t) = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl]
        dsimp only [f]; rw [Fin.append_left]; simp [osWordReflect, n]
      · have hge : (osWordReflect w.1).length ≤ i.1 := by simp [osWordReflect]; omega
        have hi_lt : i.1 < n + n := (hlen t) ▸ i.2
        rw [List.getElem_append_right hge,
          show i.cast (hlen t) = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by simp; omega)]
        dsimp only [f]; rw [Fin.append_right]
        have hlen_ref : (osWordReflect w.1).length = n := by simp [osWordReflect, n]
        simp only [List.getElem_map, orderedShiftTime, hlen_ref, posShiftTime]
    have hmem (t : {s : ℝ // 0 ≤ s}) : prodSchwartz (f t.1) ∈ ZeroAtCoincidences (n + n) :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq (hlen t)
        (orderedReflectAppend_mem_zeroAtCoincidences w (orderedShiftTime t.1 t.2 w)) (hslot t)
    have heq (t : {s : ℝ // 0 ≤ s}) :
        ⟪osEmbed1975 E (osWordSingle1975 w), osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ =
          E.S (n + n) ⟨prodSchwartz (f t.1), hmem t⟩ := by
      rw [osTimeT1975_embed, osWordSingle1975, osTimeAlgAct1975_single, osEmbed1975_inner,
        osInner1975_single_single, star_one, one_mul, one_mul]
      unfold evalOrderedPair
      exact evalS0List_eq_of_len_eq E.S (hlen t) _ (f t.1) _ (hmem t) (hslot t)
    have hval0 : ⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ =
        E.S (n + n) ⟨prodSchwartz (f 0), hmem ⟨0, le_rfl⟩⟩ := by
      rw [← heq ⟨0, le_rfl⟩, osTimeT1975_zero]
    rw [hval0]; simp_rw [heq]
    have hvec_cont : Continuous euclidTimeVec := continuous_pi fun μ => by
      fin_cases μ; exact continuous_id; all_goals exact continuous_const
    have hf_cont : Continuous f := continuous_pi fun k =>
      Fin.addCases (fun i => by simpa only [f, Fin.append_left] using continuous_const)
        (fun j => by
          simp only [f, Fin.append_right, euclidTransTestFn]
          exact (continuous_poincareTrans_testFn (w.1[j.1]).1).comp hvec_cont) k
    have hsub_cont : Continuous (fun t : {s : ℝ // 0 ≤ s} => (⟨prodSchwartz (f t.1), hmem t⟩ : S0Config (n + n))) :=
      (continuous_prodSchwartz.comp (hf_cont.comp continuous_subtype_val)).subtype_mk hmem
    exact ((E.S (n + n)).continuous.comp hsub_cont).tendsto ⟨0, le_rfl⟩
  have hword_tend (w : OrderedOSWord) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w)))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (osEmbed1975 E (osWordSingle1975 w))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle_sq (t : {s : ℝ // 0 ≤ s}) :
        ‖osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w)) - osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 ≤
          2 * (‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 -
            (⟪osEmbed1975 E (osWordSingle1975 w),
              osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ).re) := by
      have h := norm_sub_sq (𝕜 := ℂ) (osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w)))
        (osEmbed1975 E (osWordSingle1975 w))
      have hbd : ‖osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))‖ ≤ ‖osEmbed1975 E (osWordSingle1975 w)‖ := by
        rw [osTimeT1975_embed]; exact osTimeAlgAct1975_norm_le E t.2 _
      have hsq_le : ‖osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))‖ ^ 2 ≤
          ‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re] at h
      linarith
    have hre : Tendsto (fun t : {s : ℝ // 0 ≤ s} =>
        2 * (‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 -
          (⟪osEmbed1975 E (osWordSingle1975 w),
            osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ).re))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 0) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hword_inner w)
      have hself : (⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ).re =
          ‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hself] at h1
      have h2 := ((tendsto_const_nhds (x := ‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2)).sub h1).const_mul (2 : ℝ)
      rw [sub_self, mul_zero] at h2
      exact h2
    rw [Metric.tendsto_nhds] at hre ⊢
    intro ε hε
    filter_upwards [hre (ε ^ 2) (sq_pos_of_pos hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero] at ht
    have hlt := lt_of_le_of_lt (le_abs_self _) ht
    have hsq := (hle_sq t).trans_lt hlt
    nlinarith [norm_nonneg (osTimeT1975 E t.1 t.2 (osEmbed1975 E (osWordSingle1975 w)) -
      osEmbed1975 E (osWordSingle1975 w))]
  have halg_tend (x : OrderedBorchersAlg) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT1975 E t.1 t.2 (osEmbed1975 E x))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (osEmbed1975 E x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | single w c =>
      rw [show Finsupp.single w c = c • osWordSingle1975 w by simp [osWordSingle1975]]
      simpa only [map_smul] using (hword_tend w).const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, hdist, ⟨x, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed1975 E) ψ (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hdist
  filter_upwards [Metric.tendsto_nhds.mp (halg_tend x) (ε / 3) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub (osTimeT1975 E t.1 t.2 ψ) (osTimeT1975 E t.1 t.2 (osEmbed1975 E x)) ψ
  have h2 := norm_sub_le_norm_sub_add_norm_sub (osTimeT1975 E t.1 t.2 (osEmbed1975 E x)) (osEmbed1975 E x) ψ
  have hbd : ‖osTimeT1975 E t.1 t.2 (ψ - osEmbed1975 E x)‖ ≤ ‖ψ - osEmbed1975 E x‖ :=
    ((osTimeT1975 E t.1 t.2).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (osTimeT1975_norm_le E t.2))
  rw [← map_sub] at h1
  rw [norm_sub_rev (osEmbed1975 E x) ψ] at h2
  linarith

end OS1975Semigroup

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
