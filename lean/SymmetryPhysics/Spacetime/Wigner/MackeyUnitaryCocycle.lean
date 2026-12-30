/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.MackeyIwasawaMeasure
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Unitary-Operator-Valued Measurable Cocycle Reduction on `SL(2, ℂ) = H_m⁺ · SU(2)`

Generalizes scalar measurable cocycle reduction to any separable complex Hilbert space `K`
(`[NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]`), using
`StronglyMeasurable` with no `MeasurableSpace K` assumption:
1. Strong-operator measurability closure (`stronglyMeasurable_unitary_apply`, `_mul`, `_inv`, `measurableSet_unitary_eq`).
2. Jointly SOT-measurable cocycle extraction (`continuous_lp_joint_measurable_hilb`, `exists_joint_measurable_unitary_cocycle`).
3. Non-abelian `SU(2)` a.e.-homomorphism lift and strong continuity (`su2_ae_hom_unitary_continuous`).
4. Massive unitary cocycle reduction (`massive_unitary_cocycle_reduction`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar
noncomputable section

/-! ### Section 1: Countable Hilbert Basis & Strong-Operator Measurability -/

lemma poincareCover_eq_trans_mul_rot (g : PoincareCover) :
    g = poincareTrans g.trans * poincareRot g.rot :=
  PoincareCover.ext (by change g.rot = 1 * g.rot; rw [one_mul])
    (by change g.trans = g.trans + sl2Act 1 0; rw [sl2Act_zero, add_zero])

lemma linearIsometryEquiv_adjoint {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (W : H₁ ≃ₗᵢ[ℂ] H₂) :
    ContinuousLinearMap.adjoint W.toLinearIsometry.toContinuousLinearMap =
      W.symm.toLinearIsometry.toContinuousLinearMap :=
  ((ContinuousLinearMap.eq_adjoint_iff W.symm.toLinearIsometry.toContinuousLinearMap
    W.toLinearIsometry.toContinuousLinearMap).mpr fun x y => by
      simpa using (W.inner_map_map (W.symm x) y).symm).symm

section SOTMeasurable
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

omit [CompleteSpace K] in
lemma countable_of_orthonormal {ι : Type*} {v : ι → K} (hv : Orthonormal ℂ v) : Countable ι := by
  have : Nonempty K := ⟨0⟩
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  have hex (i : ι) : ∃ n : ℕ, d n ∈ Metric.ball (v i) (1 / 2) :=
    hd.exists_mem_open Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
  let f : ι → ℕ := fun i => (hex i).choose
  refine Function.Injective.countable (f := f) fun i j hij => ?_
  by_contra hne
  have hdist : dist (v i) (v j) < 1 := by
    calc dist (v i) (v j) ≤ dist (v i) (d (f i)) + dist (d (f i)) (v j) := dist_triangle _ _ _
      _ = dist (d (f i)) (v i) + dist (d (f j)) (v j) := by rw [dist_comm (v i), hij]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp (hex i).choose_spec) (Metric.mem_ball.mp (hex j).choose_spec)
      _ = 1 := by norm_num
  have hnorm_sq : ‖v i - v j‖ ^ 2 = 2 := by rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hne]; norm_num
  rw [dist_eq_norm] at hdist; nlinarith [norm_nonneg (v i - v j)]

lemma hasSum_encodable_tendsto {ι : Type*} [Encodable ι] {E : Type*} [NormedAddCommGroup E]
    {g : ι → E} {a : E} (hg : HasSum g a) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Option.elim (Encodable.decode₂ ι n) 0 g) atTop (nhds a) := by
  classical
  let S : ℕ → Finset ι := fun N => (Finset.range N).biUnion fun n => (Encodable.decode₂ ι n).toFinset
  have hS_tend : Tendsto S atTop atTop := Filter.tendsto_atTop_atTop.mpr fun t =>
    ⟨t.sup Encodable.encode + 1, fun N hN i hi => Finset.mem_biUnion.mpr
      ⟨Encodable.encode i, Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup hi) hN), by simp [Encodable.decode₂_encode]⟩⟩
  refine (hg.comp hS_tend).congr fun N => ?_
  induction N with
  | zero => simp [S]
  | succ N ih =>
    change ∑ i ∈ S (N + 1), g i = _
    rw [Finset.sum_range_succ, ← ih]; cases hdec : Encodable.decode₂ ι N with
    | none =>
      have hSeq : S (N + 1) = S N := by
        ext i; simp only [S, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
        exact ⟨fun ⟨k, hk, hki⟩ => ⟨k, by rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl; exact h; simp [hdec] at hki, hki⟩,
          fun ⟨k, hk, hki⟩ => ⟨k, Nat.lt_succ_of_lt hk, hki⟩⟩
      simp [hSeq]
    | some j =>
      have hj_not : j ∉ S N := fun hj => by
        obtain ⟨k, hk, hkj⟩ := Finset.mem_biUnion.mp hj
        exact (Finset.mem_range.mp hk).ne ((Encodable.decode₂_eq_some.mp (Option.mem_toFinset.mp hkj)).symm.trans (Encodable.decode₂_eq_some.mp hdec))
      have hSeq : S (N + 1) = insert j (S N) := by
        ext i; simp only [S, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
        exact ⟨fun ⟨k, hk, hki⟩ => by rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl; exact Or.inr ⟨k, h, hki⟩; rw [hdec] at hki; exact Or.inl (Option.some.inj hki.symm),
          fun h => h.elim (fun hi => ⟨N, Nat.lt_succ_self N, hi ▸ hdec⟩) (fun ⟨k, hk, hki⟩ => ⟨k, Nat.lt_succ_of_lt hk, hki⟩)⟩
      rw [hSeq, Finset.sum_insert hj_not, add_comm]; rfl

omit [CompleteSpace K] [SeparableSpace K] in
lemma stronglyMeasurable_unitary_apply {X : Type*} [MeasurableSpace X] {f : X → (K ≃ₗᵢ[ℂ] K)}
    (hf : ∀ v : K, StronglyMeasurable fun x => f x v) {h : X → K} (hh : StronglyMeasurable h) :
    StronglyMeasurable fun x => f x (h x) := by
  classical
  let s : ℕ → SimpleFunc X K := hh.approx
  have hstep (k : ℕ) : StronglyMeasurable fun x => f x (s k x) := by
    have heq : (fun x => f x (s k x)) = fun x => ∑ y ∈ (s k).range, ((s k ⁻¹' {y}).indicator fun x => f x y) x := funext fun x => by
      rw [Finset.sum_eq_single (s k x) (fun y _ hy => Set.indicator_of_notMem (fun hx => hy hx.symm) _)
        (fun hnot => absurd (SimpleFunc.mem_range_self _ x) hnot), Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton _))]
    rw [heq]; exact Finset.stronglyMeasurable_fun_sum _ fun y _ => (hf y).indicator ((s k).measurableSet_fiber y)
  exact stronglyMeasurable_of_tendsto atTop hstep (tendsto_pi_nhds.mpr fun x => ((f x).continuous.tendsto (h x)).comp (hh.tendsto_approx x))

omit [CompleteSpace K] [SeparableSpace K] in
lemma stronglyMeasurable_unitary_mul {X : Type*} [MeasurableSpace X] {f g : X → (K ≃ₗᵢ[ℂ] K)}
    (hf : ∀ v : K, StronglyMeasurable fun x => f x v) (hg : ∀ v : K, StronglyMeasurable fun x => g x v) :
    ∀ v : K, StronglyMeasurable fun x => (f x * g x) v :=
  fun v => stronglyMeasurable_unitary_apply hf (hg v)

lemma stronglyMeasurable_unitary_inv {X : Type*} [MeasurableSpace X] {f : X → (K ≃ₗᵢ[ℂ] K)}
    (hf : ∀ v : K, StronglyMeasurable fun x => f x v) :
    ∀ v : K, StronglyMeasurable fun x => (f x)⁻¹ v := fun v => by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ K
  have : Countable w := countable_of_orthonormal b.orthonormal
  let _ : Encodable w := Encodable.ofCountable w
  let term : ℕ → X → K := fun n x => Option.elim (Encodable.decode₂ w n) 0 fun i => ⟪f x (b i), v⟫_ℂ • b i
  have hterm_m (n : ℕ) : StronglyMeasurable (term n) := by
    dsimp [term]; cases Encodable.decode₂ w n with
    | none => exact stronglyMeasurable_const
    | some i => exact ((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hf (b i)).prodMk stronglyMeasurable_const)).smul stronglyMeasurable_const
  refine stronglyMeasurable_of_tendsto atTop (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => hterm_m n) (tendsto_pi_nhds.mpr fun x => ?_)
  have hhas : HasSum (fun i : w => ⟪f x (b i), v⟫_ℂ • b i) ((f x)⁻¹ v) := (b.hasSum_repr ((f x)⁻¹ v)).congr_fun fun i => by
    rw [b.repr_apply_apply]; congr 1; change ⟪f x (b i), v⟫_ℂ = ⟪b i, (f x).symm v⟫_ℂ
    conv_rhs => rw [← (f x).inner_map_map (b i) ((f x).symm v), (f x).apply_symm_apply]
  exact hasSum_encodable_tendsto hhas

omit [CompleteSpace K] in
lemma measurableSet_unitary_eq {X : Type*} [MeasurableSpace X] {f g : X → (K ≃ₗᵢ[ℂ] K)}
    (hf : ∀ v : K, StronglyMeasurable fun x => f x v) (hg : ∀ v : K, StronglyMeasurable fun x => g x v) :
    MeasurableSet {x : X | f x = g x} := by
  have : Nonempty K := ⟨0⟩; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  have heq : {x : X | f x = g x} = ⋂ n : ℕ, (fun x => ‖f x (d n) - g x (d n)‖) ⁻¹' {0} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, norm_eq_zero, sub_eq_zero]
    exact ⟨fun h n => by rw [h], fun h => LinearIsometryEquiv.ext fun v => congr_fun (hd.equalizer (f x).continuous (g x).continuous (funext h)) v⟩
  rw [heq]; exact MeasurableSet.iInter fun n => (measurableSet_singleton 0).preimage ((hf (d n)).sub (hg (d n))).norm.measurable

/-! ### Section 2: Jointly SOT-Measurable Cocycle Representative -/

omit [InnerProductSpace ℂ K] [SeparableSpace K] in
/-- Generalization of `continuous_lp_joint_measurable` from `ℂ` to any Hilbert space `K`. -/
theorem continuous_lp_joint_measurable_hilb
    {X Y : Type*} [TopologicalSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] {μ : Measure Y}
    {Φ : X → Lp K 2 μ} (hΦ : Continuous Φ) :
    ∃ F : X × Y → K, StronglyMeasurable F ∧ ∀ x : X, (fun y => F (x, y)) =ᵐ[μ] Φ x := by
  classical
  obtain ⟨seq, hseq⟩ := TopologicalSpace.exists_dense_seq X
  let rad (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k + 1)
  have hrad_pos (k : ℕ) : 0 < rad k := by positivity
  let U : ℕ → ℕ → Set X := fun k n => (fun x => ‖Φ x - Φ (seq n)‖) ⁻¹' Set.Iio (rad k)
  have hU_open (k n : ℕ) : IsOpen (U k n) := isOpen_Iio.preimage ((hΦ.sub continuous_const).norm)
  have hex (k : ℕ) (x : X) : ∃ n : ℕ, x ∈ U k n := by
    let V : Set X := (fun z => ‖Φ z - Φ x‖) ⁻¹' Set.Iio (rad k)
    have hV_open : IsOpen V := isOpen_Iio.preimage ((hΦ.sub continuous_const).norm)
    obtain ⟨n, hn⟩ := hseq.exists_mem_open hV_open ⟨x, by simp [V, hrad_pos k]⟩
    exact ⟨n, by simpa [U, V, norm_sub_rev] using hn⟩
  let idx : ℕ → X → ℕ := fun k x => Nat.find (hex k x)
  have hidx_spec (k : ℕ) (x : X) : ‖Φ x - Φ (seq (idx k x))‖ < rad k := Nat.find_spec (hex k x)
  have hidx_m (k : ℕ) : Measurable (idx k) := measurable_to_countable' fun n => by
    rw [show idx k ⁻¹' {n} = U k n ∩ ⋂ j : ℕ, ⋂ (_ : j < n), (U k j)ᶜ by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
      exact Nat.find_eq_iff (hex k x)]
    exact (hU_open k n).measurableSet.inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hU_open k j).measurableSet.compl)
  let fn : ℕ → Y → K := fun n => (Lp.aestronglyMeasurable (Φ (seq n))).mk (Φ (seq n))
  have hfn_sm (n : ℕ) : StronglyMeasurable (fn n) := (Lp.aestronglyMeasurable _).stronglyMeasurable_mk
  have hfn_ae (n : ℕ) : Φ (seq n) =ᵐ[μ] fn n := (Lp.aestronglyMeasurable _).ae_eq_mk
  let Fseq : ℕ → X × Y → K := fun k p => fn (idx k p.1) p.2
  have hFseq_sm (k : ℕ) : StronglyMeasurable (Fseq k) := by
    let part : ℕ → X × Y → K := fun N p => ∑ n ∈ Finset.range N, (((idx k ⁻¹' {n}) ×ˢ (Set.univ : Set Y)).indicator fun q => fn n q.2) p
    refine stronglyMeasurable_of_tendsto atTop (fun N => Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ =>
      ((hfn_sm n).comp_measurable measurable_snd).indicator (((hidx_m k) (measurableSet_singleton n)).prod MeasurableSet.univ))
      (tendsto_pi_nhds.mpr fun p => tendsto_atTop_of_eventually_const (i₀ := idx k p.1 + 1) fun N hN => by
        dsimp [part, Fseq]
        rw [Finset.sum_eq_single (idx k p.1) (fun n _ hn => Set.indicator_of_notMem (fun hp => hn hp.1.symm) _)
          (fun hnot => absurd (Finset.mem_range.mpr (by omega)) hnot),
          Set.indicator_of_mem (show p ∈ (idx k ⁻¹' {idx k p.1}) ×ˢ Set.univ from ⟨rfl, trivial⟩)]; rfl)
  let F : X × Y → K := fun p => limUnder atTop (fun k => Fseq k p)
  refine ⟨F, StronglyMeasurable.limUnder hFseq_sm, fun x => ?_⟩
  have hterm (k : ℕ) : ∫⁻ y, ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1)) := by
    let n := idx k x
    have hae : (fun y => ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2) =ᵐ[μ] fun y => ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2 := by
      filter_upwards [hfn_ae n, Lp.coeFn_sub (Φ (seq n)) (Φ x)] with y hy1 hy2
      change ‖fn n y - Φ x y‖ₑ ^ 2 = ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2; rw [← hy1, hy2, Pi.sub_apply]
    rw [lintegral_congr_ae hae]
    have hnorm_sq : ∫⁻ y, ‖(Φ (seq n) - Φ x) y‖ₑ ^ 2 ∂μ = (eLpNorm (Φ (seq n) - Φ x) 2 μ) ^ 2 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
      simp_rw [ENNReal.rpow_two]; rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [hnorm_sq, show eLpNorm (Φ (seq n) - Φ x) 2 μ = ENNReal.ofReal ‖Φ (seq n) - Φ x‖ by rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)],
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_sub_rev]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖Φ x - Φ (seq n)‖ ^ 2 ≤ (rad k) ^ 2 := by nlinarith [hidx_spec k x, norm_nonneg (Φ x - Φ (seq n))]
      _ = (1 / 4 : ℝ) ^ (k + 1) := by dsimp [rad]; rw [one_div, inv_pow, ← pow_mul, mul_comm (k + 1) 2, pow_mul, one_div, inv_pow]; norm_num
  have hterm_m (k : ℕ) : AEMeasurable (fun y => ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2) μ :=
    (((hFseq_sm k).comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable (Φ x))).enorm.pow_const 2
  have hsum_lt : ∫⁻ y, ∑' k : ℕ, ‖Fseq k (x, y) - Φ x y‖ₑ ^ 2 ∂μ < ∞ := by
    rw [lintegral_tsum hterm_m]; refine (ENNReal.tsum_le_tsum hterm).trans_lt ?_
    have hgeom : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hgeom]; exact ENNReal.ofReal_lt_top
  refine (ae_lt_top' (AEMeasurable.tsum hterm_m) hsum_lt.ne).mono fun y hy => ?_
  have hsum_nn : Summable (fun k : ℕ => ‖Fseq k (x, y) - Φ x y‖₊ ^ 2) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [enorm_eq_nnnorm, ENNReal.coe_pow] using hy.ne)
  have hsum_real : Summable (fun k : ℕ => ‖Fseq k (x, y) - Φ x y‖ ^ 2) := by simpa [NNReal.coe_pow] using NNReal.summable_coe.mpr hsum_nn
  have hnorm0 : Tendsto (fun k => ‖Fseq k (x, y) - Φ x y‖) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp hsum_real.tendsto_atTop_zero
  exact (tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0).limUnder_eq

lemma parseval_tsum_enorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {w : Type*} (bH : HilbertBasis w ℂ H) (x : H) {c : w → ℂ} (hc : ∀ i, ⟪bH i, x⟫_ℂ = c i) :
    ∑' i : w, ‖c i‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hre := Complex.reCLM.hasSum (bH.hasSum_inner_mul_inner x x)
  rw [show Complex.reCLM ⟪x, x⟫_ℂ = ‖x‖ ^ 2 by change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2; rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]] at hre
  have hpars : HasSum (fun i : w => ‖c i‖ ^ 2) (‖x‖ ^ 2) := hre.congr_fun fun i => by
    change ‖c i‖ ^ 2 = (⟪x, bH i⟫_ℂ * ⟪bH i, x⟫_ℂ).re
    rw [← inner_conj_symm x (bH i), hc i, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hpars.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpars.summable]
  exact tsum_congr fun i => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

omit [SeparableSpace K] in
lemma orthonormal_complete_of_parseval {w : Type*} (b : HilbertBasis w ℂ K) {v : w → K}
    (hv : Orthonormal ℂ v) (hp : ∀ j : w, ∑' i : w, ‖⟪v i, b j⟫_ℂ‖ₑ ^ 2 = 1) :
    ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
  let S : Submodule ℂ K := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have hS_closed : IsClosed (S : Set K) := (Submodule.span ℂ (Set.range v)).isClosed_topologicalClosure
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let vS : w → S := fun i => ⟨v i, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hspS : ⊤ ≤ (Submodule.span ℂ (Set.range vS)).topologicalClosure := by
    intro ⟨x, hx⟩ _; change (⟨x, hx⟩ : S) ∈ closure (Submodule.span ℂ (Set.range vS) : Set S)
    rw [mem_closure_iff]; intro U hU hxU; obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨y, hyV, hy_span⟩ := mem_closure_iff.mp hx V hV hxU
    have hyS : y ∈ S := Submodule.le_topologicalClosure _ hy_span
    rw [show Submodule.span ℂ (Set.range v) = (Submodule.span ℂ (Set.range vS)).map S.subtype by rw [Submodule.map_span, ← Set.range_comp]; rfl] at hy_span
    obtain ⟨z, hz, hzy⟩ := hy_span; exact ⟨⟨y, hyS⟩, hyV, (show (⟨y, hyS⟩ : S) = z from Subtype.ext hzy.symm) ▸ hz⟩
  let bS : HilbertBasis w ℂ S := HilbertBasis.mk ⟨fun i => hv.1 i, fun {i j} hij => hv.2 hij⟩ hspS
  have hbj_mem (j : w) : b j ∈ S := by
    let p : S := ⟨S.starProjection (b j), Submodule.starProjection_apply_mem S (b j)⟩
    have hinner (i : w) : ⟪bS i, p⟫_ℂ = ⟪v i, b j⟫_ℂ := by
      have hbi : (bS i : K) = v i := congr_arg Subtype.val (congr_fun (HilbertBasis.coe_mk _ hspS) i)
      have horth : ⟪v i, b j - (p : K)⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal
        (Submodule.le_topologicalClosure (Submodule.span ℂ (Set.range v)) (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.sub_starProjection_mem_orthogonal (K := S) (b j))
      change ⟪(bS i : K), (p : K)⟫_ℂ = ⟪v i, b j⟫_ℂ; rw [hbi]; rw [inner_sub_right] at horth; exact (sub_eq_zero.mp horth).symm
    have hp_sq : ‖(p : K)‖ ^ 2 = 1 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) zero_le_one).mp
      (by simpa [hp j] using (parseval_tsum_enorm bS p hinner).symm)
    have hpyth : ‖b j‖ ^ 2 = ‖(p : K)‖ ^ 2 + ‖b j - (p : K)‖ ^ 2 := by
      have horth : ⟪(p : K), b j - (p : K)⟫_ℂ = 0 :=
        Submodule.inner_right_of_mem_orthogonal p.2 (Submodule.sub_starProjection_mem_orthogonal (K := S) (b j))
      conv_lhs => rw [show b j = (p : K) + (b j - (p : K)) by abel, norm_add_sq (𝕜 := ℂ), horth]; simp
    have hdiff0 : b j - (p : K) = 0 := norm_eq_zero.mp (by nlinarith [b.orthonormal.1 j, norm_nonneg (b j - (p : K))])
    rw [sub_eq_zero.mp hdiff0]; exact p.2
  calc (⊤ : Submodule ℂ K) ≤ (Submodule.span ℂ (Set.range b)).topologicalClosure := by rw [b.dense_span]
    _ ≤ S.topologicalClosure := Submodule.topologicalClosure_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hbj_mem))
    _ = S := hS_closed.submodule_topologicalClosure_eq

private lemma exists_joint_measurable_unitary_cocycle {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => α A q (φ (boostSpatial hm A⁻¹ q))) :
    ∃ αm : SL2C × (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K),
      (∀ v : K, StronglyMeasurable fun p => αm p v) ∧ ∀ A : SL2C, ∀ᵐ q ∂lorentzInvMeasure m, αm (A, q) = α A q := by
  classical
  let μ := lorentzInvMeasure m; obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ K
  have : Countable w := countable_of_orthonormal b.orthonormal; let _ : Encodable w := Encodable.ofCountable w
  let gR : (Fin 3 → ℝ) → ℝ := fun q => Real.exp (-(∑ i : Fin 3, q i ^ 2))
  have hgR_cont : Continuous gR := Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg
  have hgauss (i : w) : MemLp (fun q => (gR q : ℂ) • b i) 2 μ := by
    refine ⟨((Complex.continuous_ofReal.comp hgR_cont).smul continuous_const).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_congr_norm_ae (g := gaussianWaveFn) (ae_of_all _ fun q => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, b.orthonormal.1 i, mul_one, ← gaussianWaveFn_norm])]
    exact (gaussianWaveFn_memLp hm).2
  have hex_V (i : w) : ∃ Vi : SL2C × (Fin 3 → ℝ) → K, StronglyMeasurable Vi ∧ ∀ A : SL2C, ∀ᵐ q ∂μ, Vi (A, q) = α A q (b i) := by
    obtain ⟨F, hF_sm, hF_ae⟩ := continuous_lp_joint_measurable_hilb (hU'_cont ((hgauss i).toLp _))
    have hden_sm : StronglyMeasurable fun p : SL2C × (Fin 3 → ℝ) => ((gR (boostSpatial hm p.1⁻¹ p.2))⁻¹ : ℂ) :=
      (Complex.continuous_ofReal.comp (hgR_cont.comp ((continuous_boostSpatial_joint hm).comp
        ((continuous_inv.comp continuous_fst).prodMk continuous_snd)))).measurable.inv.stronglyMeasurable
    refine ⟨fun p => ((gR (boostSpatial hm p.1⁻¹ p.2))⁻¹ : ℂ) • F p, hden_sm.smul hF_sm, fun A => ?_⟩
    filter_upwards [hF_ae A, hU'_rot A ((hgauss i).toLp _),
      (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp (hgauss i).coeFn_toLp] with q h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3, map_smul, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), one_smul]
  choose V hV_sm hV_ae using hex_V
  let Good : Set (SL2C × (Fin 3 → ℝ)) :=
    {p | (∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0) ∧ ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1}
  have hGood_m : MeasurableSet Good := by
    refine (?_ : MeasurableSet {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0}).inter
      (?_ : MeasurableSet {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1})
    · rw [show {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} = ⋂ i : w, ⋂ j : w, {p | ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} by ext p; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk (hV_sm j))).measurable measurable_const
    · rw [show {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} = ⋂ j : w, {p | ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} by ext p; simp]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        (Measurable.tsum fun i => (((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk stronglyMeasurable_const)).enorm).pow_const 2) measurable_const
  let bp (p : SL2C × (Fin 3 → ℝ)) (hp : p ∈ Good) : HilbertBasis w ℂ K :=
    HilbertBasis.mk (orthonormal_iff_ite.mpr hp.1) (orthonormal_complete_of_parseval b (orthonormal_iff_ite.mpr hp.1) hp.2)
  let αm : SL2C × (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K) := fun p => if hp : p ∈ Good then b.repr.trans (bp p hp).repr.symm else 1
  have hαm_on_good (p : SL2C × (Fin 3 → ℝ)) (hp : p ∈ Good) (v : K) : HasSum (fun i : w => b.repr v i • V i p) (αm p v) := by
    have h1 : αm p v = (bp p hp).repr.symm (b.repr v) := by simp [αm, hp]
    refine ((bp p hp).hasSum_repr (αm p v)).congr_fun fun i => ?_
    rw [h1, (bp p hp).repr.apply_symm_apply, congr_fun (HilbertBasis.coe_mk (orthonormal_iff_ite.mpr hp.1) _) i]
  refine ⟨αm, fun v => ?_, fun A => ?_⟩
  · let part : ℕ → SL2C × (Fin 3 → ℝ) → K := fun N p =>
      if p ∈ Good then ∑ n ∈ Finset.range N, Option.elim (Encodable.decode₂ w n) 0 fun i => b.repr v i • V i p else v
    have hpart_sm (N : ℕ) : StronglyMeasurable (part N) :=
      StronglyMeasurable.ite hGood_m (Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => by
        cases Encodable.decode₂ w n with | none => exact stronglyMeasurable_const | some i => exact stronglyMeasurable_const.smul (hV_sm i))
        stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop hpart_sm (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : p ∈ Good
    · simp only [part, if_pos hp]; exact hasSum_encodable_tendsto (hαm_on_good p hp v)
    · simp only [part, if_neg hp, αm, dif_neg hp, LinearIsometryEquiv.coe_one, id_eq]; exact tendsto_const_nhds
  · filter_upwards [ae_all_iff.mpr fun i => hV_ae i A] with q hq
    have hgood : (A, q) ∈ Good := by
      refine ⟨fun i j => by rw [hq i, hq j, (α A q).inner_map_map]; exact orthonormal_iff_ite.mp b.orthonormal i j, fun j => ?_⟩
      have hi (i : w) : ⟪b i, (α A q).symm (b j)⟫_ℂ = ⟪V i (A, q), b j⟫_ℂ := by
        rw [hq i]; conv_lhs => rw [← (α A q).inner_map_map (b i) ((α A q).symm (b j)), (α A q).apply_symm_apply]
      rw [parseval_tsum_enorm b ((α A q).symm (b j)) hi, (α A q).symm.norm_map, b.orthonormal.1 j]; simp
    refine LinearIsometryEquiv.ext fun v => (hαm_on_good (A, q) hgood v).unique
      (((b.hasSum_repr v).map (α A q).toLinearIsometry.toContinuousLinearMap (α A q).continuous).congr_fun fun i => by simp [hq i])

/-! ### Section 3: Non-Abelian `SU(2)` A.E.-Homomorphism Lift & Strong Continuity -/

/-- **Non-Abelian `SU(2)` A.E.-Homomorphism Lift & Automatic Strong Continuity:** Every
SOT-measurable map `σ : SU2 → (K ≃ₗᵢ[ℂ] K)` satisfying `σ (u * v) = σ u * σ v` a.e. agrees a.e.
with a strongly continuous unitary representation `σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K)`. -/
theorem su2_ae_hom_unitary_continuous
    {σ : SU2 → (K ≃ₗᵢ[ℂ] K)} (hσ_sm : ∀ v : K, StronglyMeasurable fun g : SU2 => σ g v)
    (hσ_hom : ∀ᵐ p ∂(su2Haar.prod su2Haar), σ (p.1 * p.2) = σ p.1 * σ p.2) :
    ∃ σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K),
      (∀ᵐ g ∂su2Haar, σ₀ g = σ g) ∧ (∀ v : K, Continuous fun g : SU2 => σ₀ g v) := by
  have : Nonempty K := ⟨0⟩
  let E : Set SU2 := {u : SU2 | ∀ᵐ v ∂su2Haar, σ (u * v) = σ u * σ v}
  have hE_ae : ∀ᵐ u ∂su2Haar, u ∈ E := Measure.ae_ae_of_ae_prod hσ_hom
  have hshift (g : SU2) : ∀ᵐ x ∂su2Haar, g * x ∈ E := (measurePreserving_mul_left su2Haar g).quasiMeasurePreserving.ae hE_ae
  have hex (g : SU2) : ∃ x : SU2, x ∈ E ∧ g * x ∈ E := (hE_ae.and (hshift g)).exists
  have hwd (g x₁ x₂ : SU2) (hx₁ : x₁ ∈ E) (hgx₁ : g * x₁ ∈ E) (hx₂ : x₂ ∈ E) (hgx₂ : g * x₂ ∈ E) :
      σ (g * x₁) * (σ x₁)⁻¹ = σ (g * x₂) * (σ x₂)⁻¹ := by
    have hx₁' : ∀ᵐ v ∂su2Haar, σ (x₁ * v) = σ x₁ * σ v := hx₁
    have hgx₁' : ∀ᵐ v ∂su2Haar, σ (g * x₁ * v) = σ (g * x₁) * σ v := hgx₁
    have h2 := (measurePreserving_mul_left su2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hx₂
    have hg2 := (measurePreserving_mul_left su2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hgx₂
    obtain ⟨y, hy1, hgy1, hy2, hgy2⟩ := (hx₁'.and (hgx₁'.and (h2.and hg2))).exists
    rw [show x₂ * (x₂⁻¹ * x₁ * y) = x₁ * y by group] at hy2
    rw [show g * x₂ * (x₂⁻¹ * x₁ * y) = g * x₁ * y by group] at hgy2
    calc σ (g * x₁) * (σ x₁)⁻¹ = (σ (g * x₁) * σ y) * (σ x₁ * σ y)⁻¹ := by group
      _ = σ (g * x₁ * y) * (σ (x₁ * y))⁻¹ := by rw [← hgy1, ← hy1]
      _ = (σ (g * x₂) * σ (x₂⁻¹ * x₁ * y)) * (σ x₂ * σ (x₂⁻¹ * x₁ * y))⁻¹ := by rw [hgy2, hy2]
      _ = σ (g * x₂) * (σ x₂)⁻¹ := by group
  let σ₀Fun (g : SU2) : K ≃ₗᵢ[ℂ] K := σ (g * (hex g).choose) * (σ (hex g).choose)⁻¹
  have hσ₀_eq (g x : SU2) (hx : x ∈ E) (hgx : g * x ∈ E) : σ₀Fun g = σ (g * x) * (σ x)⁻¹ :=
    hwd g (hex g).choose x (hex g).choose_spec.1 (hex g).choose_spec.2 hx hgx
  let σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K) :=
    { toFun := σ₀Fun
      map_one' := by obtain ⟨x, hx⟩ := hE_ae.exists; rw [hσ₀_eq 1 x hx (by simpa using hx), one_mul, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨x, hx, hg₂x, hg₁₂x⟩ := (hE_ae.and ((hshift g₂).and (hshift (g₁ * g₂)))).exists
        rw [hσ₀_eq (g₁ * g₂) x hx hg₁₂x, hσ₀_eq g₁ (g₂ * x) hg₂x (by simpa [mul_assoc] using hg₁₂x), hσ₀_eq g₂ x hx hg₂x, mul_assoc]; group }
  have hσ₀_ae : ∀ᵐ g ∂su2Haar, σ₀ g = σ g := hE_ae.mono fun g hg => by
    obtain ⟨x, hx, hgx, hmul⟩ := (hE_ae.and ((hshift g).and hg)).exists
    change σ₀Fun g = σ g; rw [hσ₀_eq g x hx hgx, hmul, mul_inv_cancel_right]
  have hσ₀_aem (v : K) : AEStronglyMeasurable (fun h : SU2 => σ₀ h v) su2Haar :=
    (hσ_sm v).aestronglyMeasurable.congr (hσ₀_ae.mono fun h hh => by dsimp only; rw [hh])
  let Vc : Submodule ℂ K :=
    { carrier := {w : K | Continuous fun g : SU2 => σ₀ g w}
      add_mem' := fun {a b} ha hb => by change Continuous fun g : SU2 => σ₀ g (a + b); simp_rw [map_add]; exact ha.add hb
      zero_mem' := by change Continuous fun g : SU2 => σ₀ g 0; simp_rw [map_zero]; exact continuous_const
      smul_mem' := fun c {a} ha => by change Continuous fun g : SU2 => σ₀ g (c • a); simp_rw [map_smul]; exact continuous_const.smul ha }
  have hVc_closed : IsClosed (Vc : Set K) := isSeqClosed_iff_isClosed.mp fun u w hu hlim => by
    have hunif : TendstoUniformly (fun n (g : SU2) => σ₀ g (u n)) (fun g : SU2 => σ₀ g w) atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn g => ?_⟩
        rw [dist_eq_norm, ← map_sub, (σ₀ g).norm_map, ← dist_eq_norm, dist_comm]; exact hN n hn
    exact hunif.continuous (Filter.Eventually.of_forall fun n => hu n).frequently
  have hconv_mem (f : C(SU2, ℂ)) (v : K) : (∫ h : SU2, f h • σ₀ h v ∂su2Haar) ∈ Vc := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have hint_f (g : SU2) : Integrable (fun h : SU2 => f (g⁻¹ * h) • σ₀ h v) su2Haar :=
      (integrable_const (C * ‖v‖)).mono' ((f.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul (hσ₀_aem v))
        (ae_of_all _ fun h => by rw [norm_smul, (σ₀ h).norm_map]; exact mul_le_mul_of_nonneg_right (hC _ (Set.mem_univ _)) (norm_nonneg v))
    have hact (g : SU2) : σ₀ g (∫ h : SU2, f h • σ₀ h v ∂su2Haar) = ∫ h : SU2, f (g⁻¹ * h) • σ₀ h v ∂su2Haar := by
      have hcomm := (σ₀ g).toLinearIsometry.toContinuousLinearMap.integral_comp_comm (by simpa using hint_f 1)
      change ∫ h : SU2, σ₀ g (f h • σ₀ h v) ∂su2Haar = σ₀ g (∫ h : SU2, f h • σ₀ h v ∂su2Haar) at hcomm
      rw [← hcomm, ← integral_mul_left_eq_self (fun h : SU2 => f (g⁻¹ * h) • σ₀ h v) g]
      refine integral_congr_ae (ae_of_all _ fun h => ?_); dsimp only; rw [inv_mul_cancel_left, map_smul]; congr 1; rw [map_mul]; rfl
    change Continuous fun g : SU2 => σ₀ g (∫ h : SU2, f h • σ₀ h v ∂su2Haar); simp_rw [hact]
    refine continuous_iff_seqContinuous.mpr fun g g₀ hg =>
      tendsto_integral_of_dominated_convergence (fun _ => C * ‖v‖) (fun n => (hint_f (g n)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun h => by rw [norm_smul, (σ₀ h).norm_map]; exact mul_le_mul_of_nonneg_right (hC _ (Set.mem_univ _)) (norm_nonneg v))
        (ae_of_all _ fun h => ((f.continuous.comp (continuous_inv.mul continuous_const)).tendsto g₀ |>.comp hg).smul tendsto_const_nhds)
  have : CompleteSpace Vc := hVc_closed.completeSpace_coe
  have : Vc.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vc
  have hVc_orth : Vcᗮ = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    have hae_inner (v : K) : ∀ᵐ h ∂su2Haar, ⟪u, σ₀ h v⟫_ℂ = 0 := by
      let φ : SU2 → ℂ := fun h => ⟪u, σ₀ h v⟫_ℂ
      have hφ_mem : MemLp φ 2 su2Haar := MemLp.of_bound
        ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk (hσ₀_aem v)))
        (‖u‖ * ‖v‖) (ae_of_all _ fun h => by simpa [(σ₀ h).norm_map] using norm_inner_le_norm u (σ₀ h v))
      have horth_c (f : C(SU2, ℂ)) : ⟪ContinuousMap.toLp 2 su2Haar ℂ f, hφ_mem.toLp φ⟫_ℂ = 0 := by
        let fs : C(SU2, ℂ) := ⟨fun h => star (f h), continuous_star.comp f.continuous⟩
        have h0 : ⟪u, ∫ h : SU2, fs h • σ₀ h v ∂su2Haar⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal (hconv_mem fs v) hu
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn fs.continuous.continuousOn
        have hint_fs : Integrable (fun h : SU2 => fs h • σ₀ h v) su2Haar :=
          (integrable_const (C * ‖v‖)).mono' (fs.continuous.aestronglyMeasurable.smul (hσ₀_aem v))
            (ae_of_all _ fun h => by rw [norm_smul, (σ₀ h).norm_map]; exact mul_le_mul_of_nonneg_right (hC _ (Set.mem_univ _)) (norm_nonneg v))
        have hcomm := (innerSL ℂ u).integral_comp_comm hint_fs
        simp only [innerSL_apply_apply, inner_smul_right] at hcomm
        rw [L2.inner_def, ← h0, ← hcomm]; refine integral_congr_ae ?_
        filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) su2Haar f, hφ_mem.coeFn_toLp] with h h1 h2
        rw [h1, h2]; simp only [RCLike.inner_apply, Complex.star_def, fs, φ, ContinuousMap.coe_mk, mul_comm]
      have hlp0 : hφ_mem.toLp φ = 0 := by
        have hd := ContinuousMap.toLp_denseRange (E := ℂ) (p := 2) (μ := su2Haar) (𝕜 := ℂ) (by norm_num)
        have hfn : (fun ψ : Lp ℂ 2 su2Haar => ⟪ψ, hφ_mem.toLp φ⟫_ℂ) = 0 :=
          hd.equalizer (Continuous.inner continuous_id continuous_const) continuous_const (funext horth_c)
        exact inner_self_eq_zero.mp (congr_fun hfn (hφ_mem.toLp φ))
      filter_upwards [hφ_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 su2Haar] with h h1 h2; rw [hlp0] at h1; exact h1.symm.trans h2
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    obtain ⟨h₀, hh₀⟩ := (ae_all_iff.mpr fun n => hae_inner (d n)).exists
    have hall : (fun w : K => ⟪u, σ₀ h₀ w⟫_ℂ) = 0 :=
      hd.equalizer (Continuous.inner continuous_const (σ₀ h₀).continuous) continuous_const (funext hh₀)
    simpa [(σ₀ h₀).apply_symm_apply] using congr_fun hall ((σ₀ h₀).symm u)
  have hVc_top : Vc = ⊤ := by rw [← Vc.orthogonal_orthogonal, hVc_orth, Submodule.bot_orthogonal_eq_top]
  exact ⟨σ₀, hσ₀_ae, fun v => show v ∈ Vc by rw [hVc_top]; trivial⟩

/-! ### Section 4: Non-Abelian Massive Unitary Cocycle Reduction -/

private lemma measurePreserving_reassoc_sl2_su2' {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (fun p : SL2C × (SU2 × SL2C) => (p.2.1, (p.1, p.2.2)))
      ((sl2Measure hm).prod (su2Haar.prod (sl2Measure hm))) (su2Haar.prod ((sl2Measure hm).prod (sl2Measure hm))) := by
  have : SigmaFinite (sl2Measure hm) := sigmaFinite_sl2Measure hm; let μS := sl2Measure hm
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    (measurePreserving_prodAssoc su2Haar μS μS).comp (((Measure.measurePreserving_swap (μ := μS) (ν := su2Haar)).prod (MeasurePreserving.id μS)).comp (measurePreserving_prodAssoc μS su2Haar μS).symm)

private lemma measurePreserving_reassoc_su2_mom' (m : ℝ) :
    MeasurePreserving (fun p : SU2 × ((Fin 3 → ℝ) × SU2) => ((p.2.1, p.1), p.2.2))
      (su2Haar.prod ((lorentzInvMeasure m).prod su2Haar)) (((lorentzInvMeasure m).prod su2Haar).prod su2Haar) := by
  let μ := lorentzInvMeasure m
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    ((Measure.measurePreserving_swap (μ := su2Haar) (ν := μ)).prod (MeasurePreserving.id su2Haar)).comp (measurePreserving_prodAssoc su2Haar μ su2Haar).symm

private lemma qmp_prod_left' {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {f : α → α} (hf : Measure.QuasiMeasurePreserving f μ μ) :
    Measure.QuasiMeasurePreserving (fun p : α × β => (f p.1, p.2)) (μ.prod ν) (μ.prod ν) :=
  ⟨hf.measurable.prodMap measurable_id, by
    rw [show (fun p : α × β => (f p.1, p.2)) = Prod.map f id from rfl, ← Measure.map_prod_map μ ν hf.measurable measurable_id, Measure.map_id]
    exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl⟩

/-- **Unitary-Operator Measurable Cocycle Reduction on `SL(2, ℂ) = H_m⁺ · SU(2)`:** For ANY
separable complex Hilbert space `K`, every strongly continuous unitary-operator `SL(2, ℂ)` cocycle
`α` on `Lp K 2 (lorentzInvMeasure m)` (`m > 0`) reduces via a SOT-measurable unitary gauge field
`u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)` to a strongly continuous unitary `SU(2)` representation `σ₀`. -/
theorem massive_unitary_cocycle_reduction {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => α A q (φ (boostSpatial hm A⁻¹ q)))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q)) :
    ∃ (σ₀ : SU2 →* (K ≃ₗᵢ[ℂ] K)) (u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K)),
      (∀ v : K, Continuous fun R : SU2 => σ₀ R v) ∧ (∀ v : K, StronglyMeasurable fun q => u q v) ∧
      (∀ A : SL2C, ∀ᵐ q ∂lorentzInvMeasure m, α A q = u q * σ₀ (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q))) * (u (boostSpatial hm A⁻¹ q))⁻¹) := by
  let μ := lorentzInvMeasure m; let μS := sl2Measure hm
  have : SigmaFinite μS := sigmaFinite_sl2Measure hm; have : NeZero μS := neZero_sl2Measure hm
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2Measure hm; have : NeZero μ := ⟨lorentzInvMeasure_ne_zero hm⟩
  obtain ⟨αm, hαm_sm, hαm_eq⟩ := exists_joint_measurable_unitary_cocycle hm hU'_cont hU'_rot
  have hαm_coc (A B : SL2C) : ∀ᵐ q ∂μ, αm (A * B, q) = αm (A, q) * αm (B, boostSpatial hm A⁻¹ q) := by
    filter_upwards [hαm_eq (A * B), hαm_eq A, hα_coc A B, (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp (hαm_eq B)] with q h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h4, h3]
  let Scoc : Set ((SL2C × SL2C) × (Fin 3 → ℝ)) := {p | αm (p.1.1 * p.1.2, p.2) = αm (p.1.1, p.2) * αm (p.1.2, boostSpatial hm p.1.1⁻¹ p.2)}
  have hScoc_m : MeasurableSet Scoc := measurableSet_unitary_eq
    (fun v => (hαm_sm v).comp_measurable ((continuous_mul.comp continuous_fst).prodMk continuous_snd).measurable)
    (stronglyMeasurable_unitary_mul (fun v => (hαm_sm v).comp_measurable ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable)
      (fun v => (hαm_sm v).comp_measurable ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_boostSpatial_joint hm).comp ((continuous_inv.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))).measurable))
  obtain ⟨q₀, hq₀⟩ := ((Measure.ae_ae_comm (μ := μS.prod μS) (ν := μ) hScoc_m).mp (ae_of_all _ fun p => hαm_coc p.1 p.2)).exists
  let b₀ : SL2C := massiveBoost hm (massShellChart hm q₀)
  have hb₀_zero : boostSpatial hm b₀ 0 = q₀ := by rw [boostSpatial, massShellChart_zero_eq_restPoint hm, sl2ActMassShell_massiveBoost hm, spatialOfMassShell_massShellChart hm]
  let F : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => αm (b₀ * C⁻¹, q₀)
  have hF_sm (v : K) : StronglyMeasurable fun C : SL2C => F C v := (hαm_sm v).comp_measurable (((continuous_const.mul continuous_inv).prodMk continuous_const).measurable)
  have hF_rel : ∀ᵐ p ∂(μS.prod μS), αm (p.2, boostSpatial hm p.1 0) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1) := by
    refine ((qmp_prod_left' (ν := μS) ((measurePreserving_mul_left μS b₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS))).ae hq₀).mono fun p hp => ?_
    have hact : boostSpatial hm (b₀ * p.1⁻¹)⁻¹ q₀ = boostSpatial hm p.1 0 := by
      rw [← hb₀_zero, ← Function.comp_apply (f := boostSpatial hm _), ← boostSpatial_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    have hp' : αm (b₀ * p.1⁻¹ * p.2, q₀) = αm (b₀ * p.1⁻¹, q₀) * αm (p.2, boostSpatial hm (b₀ * p.1⁻¹)⁻¹ q₀) := hp
    rw [hact] at hp'; dsimp [F]; rw [show b₀ * (p.2⁻¹ * p.1)⁻¹ = b₀ * p.1⁻¹ * p.2 by rw [_root_.mul_inv_rev, inv_inv, mul_assoc], hp', inv_mul_cancel_left]
  let G : SL2C → SU2 → (K ≃ₗᵢ[ℂ] K) := fun D v => F (D * v.1) * (F D)⁻¹
  have hG_inv (v : SU2) : ∀ᵐ p ∂(μS.prod μS), G p.2 v = G p.1 v := by
    have hboth : ∀ᵐ p ∂(μS.prod μS), G (p.2⁻¹ * p.1) v = G p.1 v := by
      filter_upwards [hF_rel, (qmp_prod_left' (ν := μS) (quasiMeasurePreserving_mul_right μS v.1)).ae hF_rel] with p h1 h2
      rw [show boostSpatial hm (p.1 * v.1) 0 = boostSpatial hm p.1 0 by rw [boostSpatial_mul, Function.comp_apply, boostSpatial_su2_zero hm v]] at h2
      have heq : (F p.1)⁻¹ * F (p.2⁻¹ * p.1) = (F (p.1 * v.1))⁻¹ * F (p.2⁻¹ * (p.1 * v.1)) := h1.symm.trans h2
      dsimp [G]; rw [mul_assoc]
      calc F (p.2⁻¹ * (p.1 * v.1)) * (F (p.2⁻¹ * p.1))⁻¹ = F (p.1 * v.1) * ((F (p.1 * v.1))⁻¹ * F (p.2⁻¹ * (p.1 * v.1))) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [mul_inv_cancel_left]
        _ = F (p.1 * v.1) * ((F p.1)⁻¹ * F (p.2⁻¹ * p.1)) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [← heq]
        _ = F (p.1 * v.1) * (F p.1)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    have hGv_sm := stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable (continuous_mul_const v.1).measurable) (stronglyMeasurable_unitary_inv hF_sm)
    have hmeas_G : MeasurableSet {p : SL2C × SL2C | G p.2 v = G p.1 v} :=
      measurableSet_unitary_eq (fun w => (hGv_sm w).comp_measurable measurable_snd) (fun w => (hGv_sm w).comp_measurable measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hmeas_G).mpr ((Measure.ae_ae_of_ae_prod hboth).mono fun C hC =>
      (((measurePreserving_mul_left μS C).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hC).mono fun D hD => ?_)
    have hsimp : (C * D⁻¹)⁻¹ * C = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change G ((C * D⁻¹)⁻¹ * C) v = G C v at hD; rwa [hsimp] at hD
  have hSG_m : MeasurableSet {p : SU2 × (SL2C × SL2C) | G p.2.2 p.1 = G p.2.1 p.1} := measurableSet_unitary_eq
    (stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable ((continuous_snd.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)).measurable)
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_snd.comp measurable_snd)))
    (stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable ((continuous_fst.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)).measurable)
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_fst.comp measurable_snd)))
  obtain ⟨C₀, hC₀⟩ := (Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_sl2_su2' hm).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hSG_m).mpr (ae_of_all _ hG_inv)))).exists
  let σ : SU2 → (K ≃ₗᵢ[ℂ] K) := fun v => (G C₀ v)⁻¹
  have hσ_sm : ∀ w : K, StronglyMeasurable fun v : SU2 => σ v w :=
    stronglyMeasurable_unitary_inv (stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable (continuous_const.mul continuous_subtype_val).measurable) fun _ => stronglyMeasurable_const)
  have hF_σ : ∀ᵐ v ∂su2Haar, ∀ᵐ D ∂μS, F (D * v.1) = (σ v)⁻¹ * F D :=
    (Measure.ae_ae_of_ae_prod hC₀).mono fun v hv => hv.mono fun D hD => by
      have : F (D * v.1) * (F D)⁻¹ = (σ v)⁻¹ := by simpa [σ] using hD
      rw [← this, mul_assoc, inv_mul_cancel, mul_one]
  have hσ_hom : ∀ᵐ p ∂(su2Haar.prod su2Haar), σ (p.1 * p.2) = σ p.1 * σ p.2 := by
    filter_upwards [(quasiMeasurePreserving_mul (μ := su2Haar) (ν := su2Haar)).ae hF_σ,
      (Measure.quasiMeasurePreserving_fst (μ := su2Haar) (ν := su2Haar)).ae hF_σ,
      (Measure.quasiMeasurePreserving_snd (μ := su2Haar) (ν := su2Haar)).ae hF_σ] with p hpm hp1 hp2
    obtain ⟨D, hDm, hD1, hD2⟩ := (hpm.and (hp1.and ((quasiMeasurePreserving_mul_right μS p.1.1).ae hp2))).exists
    exact inv_injective (mul_right_cancel (b := F D) (calc (σ (p.1 * p.2))⁻¹ * F D = F (D * (p.1.1 * p.2.1)) := hDm.symm
      _ = F ((D * p.1.1) * p.2.1) := by rw [mul_assoc]
      _ = (σ p.2)⁻¹ * F (D * p.1.1) := hD2
      _ = (σ p.2)⁻¹ * ((σ p.1)⁻¹ * F D) := by rw [hD1]
      _ = (σ p.1 * σ p.2)⁻¹ * F D := by rw [_root_.mul_inv_rev, mul_assoc]))
  obtain ⟨σ₀, hσ₀_ae, hσ₀_cont⟩ := su2_ae_hom_unitary_continuous hσ_sm hσ_hom
  let H : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => σ₀ ((polarEquiv hm).symm C).2 * F C
  have hH_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => H C w :=
    stronglyMeasurable_unitary_mul (fun w => ((hσ₀_cont w).comp (continuous_snd.comp (polarEquiv hm).symm.continuous)).stronglyMeasurable) hF_sm
  have hH_right : ∀ᵐ v ∂su2Haar, ∀ᵐ p ∂(μ.prod su2Haar), H (polarEquiv hm (p.1, p.2 * v)) = H (polarEquiv hm p) := by
    filter_upwards [hF_σ, hσ₀_ae] with v hv hσv
    refine ((measurePreserving_polarEquiv hm).quasiMeasurePreserving.ae hv).mono fun p hp => ?_
    have hp' : F (polarEquiv hm (p.1, p.2 * v)) = (σ₀ v)⁻¹ * F (polarEquiv hm p) := by simpa [polarEquiv_mul_right_su2 hm, hσv] using hp
    dsimp [H]; rw [(polarEquiv hm).symm_apply_apply, (polarEquiv hm).symm_apply_apply, hp', map_mul, mul_assoc, ← mul_assoc (σ₀ v), mul_inv_cancel, one_mul]
  have hS1_m : MeasurableSet {x : SU2 × ((Fin 3 → ℝ) × SU2) | H (polarEquiv hm (x.2.1, x.2.2 * x.1)) = H (polarEquiv hm x.2)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable ((polarEquiv hm).continuous.comp ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).mul continuous_fst))).measurable)
      (fun w => (hH_sm w).comp_measurable ((polarEquiv hm).continuous.comp continuous_snd).measurable)
  have hH_swap : ∀ᵐ p ∂(μ.prod su2Haar), ∀ᵐ w ∂su2Haar, H (polarEquiv hm (p.1, w)) = H (polarEquiv hm p) :=
    ((Measure.ae_ae_comm (μ := su2Haar) (ν := μ.prod su2Haar) hS1_m).mp hH_right).mono fun p hp =>
      ((measurePreserving_mul_left su2Haar p.2⁻¹).quasiMeasurePreserving.ae hp).mono fun w hw => by simpa [mul_inv_cancel_left] using hw
  have hS2_m : MeasurableSet {x : ((Fin 3 → ℝ) × SU2) × SU2 | H (polarEquiv hm (x.1.1, x.2)) = H (polarEquiv hm x.1)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable ((polarEquiv hm).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).measurable)
      (fun w => (hH_sm w).comp_measurable ((polarEquiv hm).continuous.comp continuous_fst).measurable)
  obtain ⟨u₀, hu₀⟩ := (Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_su2_mom' m).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hS2_m).mpr hH_swap))).exists
  let u : (Fin 3 → ℝ) → (K ≃ₗᵢ[ℂ] K) := fun q => (H (polarEquiv hm (q, u₀)))⁻¹
  have hu_sm : ∀ w : K, StronglyMeasurable fun q => u q w :=
    stronglyMeasurable_unitary_inv (fun w => (hH_sm w).comp_measurable ((polarEquiv hm).continuous.measurable.comp (measurable_id.prodMk measurable_const)))
  have hF_eq_u : ∀ᵐ C ∂μS, F C = (σ₀ ((polarEquiv hm).symm C).2)⁻¹ * (u (boostSpatial hm C 0))⁻¹ :=
    ((measurePreserving_polarEquiv_symm hm).quasiMeasurePreserving.ae hu₀).mono fun C hC => by
      have hpol : polarEquiv hm ((polarEquiv hm).symm C) = C := (polarEquiv hm).apply_symm_apply C
      rw [hpol, polarEquiv_symm_fst hm] at hC
      have hHC : σ₀ ((polarEquiv hm).symm C).2 * F C = (u (boostSpatial hm C 0))⁻¹ := by simpa [u, H] using hC
      rw [← hHC, inv_mul_cancel_left]
  let Good : Set SL2C := {A | ∀ᵐ q ∂μ, α A q = u q * σ₀ (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q))) * (u (boostSpatial hm A⁻¹ q))⁻¹}
  have hGood_ae : ∀ᵐ B ∂μS, B ∈ Good := by
    refine (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μS) (ν := μS)).quasiMeasurePreserving.ae hF_rel)).mono fun B hB => ?_
    have hC_both : ∀ᵐ C ∂μS, αm (B, boostSpatial hm C 0) = u (boostSpatial hm C 0) * σ₀ (wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ (boostSpatial hm C 0)))) * (u (boostSpatial hm B⁻¹ (boostSpatial hm C 0)))⁻¹ := by
      filter_upwards [hB, hF_eq_u, (measurePreserving_mul_left μS B⁻¹).quasiMeasurePreserving.ae hF_eq_u] with C h1 h2 h3
      simp only [Prod.swap_prod_mk] at h1
      set q := boostSpatial hm C 0; set r := ((polarEquiv hm).symm C).2
      have hBC_pol : B⁻¹ * C = polarEquiv hm (boostSpatial hm B⁻¹ q, wignerRotSU2 hm B⁻¹ (massShellChart hm q) * r) := by
        conv_lhs => rw [((polarEquiv hm).apply_symm_apply C).symm]; exact polarEquiv_mul_left hm B⁻¹ q r
      have hBC_snd : ((polarEquiv hm).symm (B⁻¹ * C)).2 = wignerRotSU2 hm B⁻¹ (massShellChart hm q) * r := by rw [hBC_pol, (polarEquiv hm).symm_apply_apply]
      have hBC_fst : boostSpatial hm (B⁻¹ * C) 0 = boostSpatial hm B⁻¹ q := by rw [boostSpatial_mul]; rfl
      have hwig_inv : (wignerRotSU2 hm B⁻¹ (massShellChart hm q))⁻¹ = wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ q)) := by
        have hch : massShellChart hm (boostSpatial hm B⁻¹ q) = sl2ActMassShell B⁻¹ (massShellChart hm q) := by rw [boostSpatial, massShellChart_spatialOfMassShell]
        have hmul := wignerRotSU2_mul hm B B⁻¹ (massShellChart hm q); rw [mul_inv_cancel, wignerRotSU2_one, ← hch] at hmul
        exact inv_eq_of_mul_eq_one_left hmul.symm
      rw [h1, h2, h3, hBC_snd, hBC_fst, _root_.mul_inv_rev, inv_inv, inv_inv, map_mul, _root_.mul_inv_rev,
        ← map_inv σ₀ (wignerRotSU2 hm B⁻¹ (massShellChart hm q)), hwig_inv]; group
    have hprod_ae : ∀ᵐ p ∂(μ.prod su2Haar), αm (B, p.1) = u p.1 * σ₀ (wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ p.1))) * (u (boostSpatial hm B⁻¹ p.1))⁻¹ :=
      ((measurePreserving_polarEquiv hm).quasiMeasurePreserving.ae hC_both).mono fun p hp => by simpa [boostSpatial_polarEquiv_zero hm] using hp
    have hq_ae : ∀ᵐ q ∂μ, αm (B, q) = u q * σ₀ (wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ q))) * (u (boostSpatial hm B⁻¹ q))⁻¹ :=
      (Measure.ae_ae_of_ae_prod hprod_ae).mono fun q hq => hq.exists.choose_spec
    filter_upwards [hαm_eq B, hq_ae] with q h1 h2; exact h1.symm.trans h2
  have hGood_mul {A B : SL2C} (hA : A ∈ Good) (hB : B ∈ Good) : A * B ∈ Good := by
    filter_upwards [hα_coc A B, hA, (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp hB] with q hc ha hb
    simp only [Function.comp_apply] at hb
    have hpt : boostSpatial hm (A * B)⁻¹ q = boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q) := by rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
    have hwig : wignerRotSU2 hm (A * B) (massShellChart hm (boostSpatial hm (A * B)⁻¹ q)) =
        wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q)) * wignerRotSU2 hm B (massShellChart hm (boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q))) := by
      rw [hpt, wignerRotSU2_mul, show sl2ActMassShell B (massShellChart hm (boostSpatial hm B⁻¹ (boostSpatial hm A⁻¹ q))) = massShellChart hm (boostSpatial hm A⁻¹ q) by
        rw [boostSpatial, massShellChart_spatialOfMassShell, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]]
    rw [hc, ha, hb, hwig, hpt, map_mul]; group
  refine ⟨σ₀, u, hσ₀_cont, hu_sm, fun A => ?_⟩
  obtain ⟨B, hB, hAB⟩ := (hGood_ae.and (((measurePreserving_mul_left μS A).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hGood_ae)).exists
  rw [show A = A * B⁻¹ * B by group]; exact hGood_mul hAB hB

end SOTMeasurable

end
end SymmetryPhysics.Spacetime.Wigner