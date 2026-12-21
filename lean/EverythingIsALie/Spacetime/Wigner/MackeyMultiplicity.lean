/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyCyclicDecomp

/-!
# Variable-Rank `ℓ²`-Embedding and Lorentz-Invariance of Spectral Multiplicity

1. **Variable-Rank `ℓ²`-Embedding (`exists_variable_rank_embedding`):** Combines the countable
   orthogonal PVM-cyclic decomposition (`exists_orth_cyclic_decomp`) with universal Lorentz
   absolute continuity to embed any separable orbit-concentrated covariant system `(U, P)`
   isometrically into `Lp (lp (fun _ : ℕ => ℂ) 2) 2 μ` with measurable coordinate supports `S n`
   and orthogonal range projection `projSupportOp S hSm`.
2. **Lorentz-Invariance of Multiplicity (`multFn`, `exists_const_mult_embedding`):** Proves via
   Bessel's inequality (`bessel_finset`) and `ENNReal.tsum_comm` that the measurable multiplicity
   function `multFn S q = ∑' n, (S n).indicator 1 q` is `SL(2, ℂ)`-invariant almost everywhere,
   hence equals a single nonzero constant `d : ℕ∞` almost everywhere by orbit ergodicity.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-- Shorthand for the separable sequence Hilbert space `ℓ²(ℕ, ℂ)` (= `FiberHilb ⊤`). -/
abbrev L2Seq := lp (fun _ : ℕ => ℂ) 2

/-- Measurable spectral multiplicity function `q ↦ ∑' n, 1_{S n}(q)` taking values in `ℝ≥0∞`. -/
def multFn (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (S n).indicator (fun _ => (1 : ℝ≥0∞)) q

lemma measurable_multFn {S : ℕ → Set (Fin 3 → ℝ)} (hSm : ∀ n, MeasurableSet (S n)) : Measurable (multFn S) :=
  Measurable.tsum fun n => measurable_const.indicator (hSm n)

lemma summable_of_ennreal_tsum_lt_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hlt : ∑' n, ENNReal.ofReal (f n) < ∞) : Summable f := by
  have hnn : Summable fun n => Real.toNNReal (f n) := ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa only [ENNReal.ofReal] using hlt.ne)
  simpa only [Real.coe_toNNReal _ (hf _)] using NNReal.summable_coe.mpr hnn

lemma lp_norm_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure (Fin 3 → ℝ)} (φ : Lp E 2 μ) :
    ENNReal.ofReal (‖φ‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖φ q‖ ^ 2) ∂μ := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  exact lintegral_congr_ae (ae_of_all _ fun q => by dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])

lemma l2Seq_summable (v : L2Seq) : Summable fun n : ℕ => ‖v n‖ ^ 2 := by
  simpa using (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

lemma ae_eq_zero_of_forall_setIntegral_zero_complex {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {f : (Fin 3 → ℝ) → ℂ} (hf : Integrable f μ) (h : ∀ t : Set (Fin 3 → ℝ), MeasurableSet t → ∫ x in t, f x ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hre := ae_eq_zero_of_forall_setIntegral_zero hf.re fun t ht => by
    have h1 := Complex.reCLM.integral_comp_comm (hf.integrableOn (s := t)); rw [h t ht, map_zero] at h1; exact h1
  have him := ae_eq_zero_of_forall_setIntegral_zero hf.im fun t ht => by
    have h1 := Complex.imCLM.integral_comp_comm (hf.integrableOn (s := t)); rw [h t ht, map_zero] at h1; exact h1
  filter_upwards [hre, him] with x hr hi; exact Complex.ext hr hi

lemma l2Seq_norm_sq_eq_tsum (v : L2Seq) : ENNReal.ofReal (‖v‖ ^ 2) = ∑' n : ℕ, ENNReal.ofReal (‖v n‖ ^ 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (l2Seq_summable v)]
  congr 1; simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

private lemma multFn_of_finite {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} (hfin : ({n : ℕ | q ∈ S n}).Finite) :
    multFn S q = (hfin.toFinset.card : ℝ≥0∞) := by
  rw [multFn, tsum_eq_sum (s := hfin.toFinset) fun n hn => Set.indicator_of_notMem (by simpa using hn) _,
    Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (by simpa using hn) _, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma multFn_eq_top_iff (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) : multFn S q = ⊤ ↔ ({n : ℕ | q ∈ S n}).Infinite :=
  ⟨fun h hfin => ENNReal.natCast_ne_top _ (multFn_of_finite hfin ▸ h), fun hinf => eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc => by
    obtain ⟨k, hk⟩ := exists_nat_gt c.toReal; obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
    calc c ≤ (k : ℝ≥0∞) := by rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk.le
      _ = ∑ n ∈ F, (S n).indicator (fun _ => (1 : ℝ≥0∞)) q := by
          rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (show q ∈ S n from hFsub hn) _, Finset.sum_const, hFcard, nsmul_eq_mul, mul_one]
      _ ≤ multFn S q := ENNReal.sum_le_tsum F)⟩

lemma multFn_eq_fin_iff (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (n₀ : ℕ) :
    multFn S q = (n₀ : ℝ≥0∞) ↔ ∃ hf : ({n : ℕ | q ∈ S n}).Finite, hf.toFinset.card = n₀ := by
  classical
  refine ⟨fun h => ?_, fun ⟨hfin, hcard⟩ => by rw [multFn_of_finite hfin, hcard]⟩
  have hfin : ({n : ℕ | q ∈ S n}).Finite := by by_contra hinf; rw [(multFn_eq_top_iff S q).mpr hinf] at h; exact ENNReal.top_ne_natCast n₀ h
  exact ⟨hfin, Nat.cast_injective ((multFn_of_finite hfin).symm.trans h)⟩

/-! ### Section 1: Orthogonal Support Projection & Variable-Rank `ℓ²`-Embedding -/

private def projSupportPt (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (v : L2Seq) : L2Seq := open Classical in
  ⟨fun n => if q ∈ S n then v n else 0, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
    simpa using (l2Seq_summable v).of_nonneg_of_le (fun _ => sq_nonneg _) fun n => by split_ifs <;> [exact le_rfl; simp])⟩

private lemma projSupportPt_apply (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (v : L2Seq) (n : ℕ) :
    (projSupportPt S q v) n = open Classical in if q ∈ S n then v n else 0 := rfl

private lemma projSupportPt_norm_le (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (v : L2Seq) : ‖projSupportPt S q v‖ ≤ ‖v‖ := by
  classical
  have hsq : ENNReal.ofReal (‖projSupportPt S q v‖ ^ 2) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
    rw [l2Seq_norm_sq_eq_tsum, l2Seq_norm_sq_eq_tsum]; exact ENNReal.tsum_le_tsum fun n => by rw [projSupportPt_apply]; split_ifs <;> [exact le_rfl; simp]
  nlinarith [(ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖v‖)).mp hsq, norm_nonneg (projSupportPt S q v), norm_nonneg v]

private lemma projSupportPt_memLp {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (φ : Lp L2Seq 2 μ) :
    MemLp (fun q => projSupportPt S q ((Lp.aestronglyMeasurable φ).mk φ q)) 2 μ := by
  classical
  let φm := (Lp.aestronglyMeasurable φ).mk φ
  have hsm : StronglyMeasurable fun q => projSupportPt S q (φm q) := stronglyMeasurable_fiberHilb_of_coord ⊤ fun n : ℕ => by
    have hcn : Measurable fun q => (φm q) n := by
      rw [show (fun q => (φm q) n) = fun q => ⟪lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ), φm q⟫_ℂ from funext fun q => by rw [lp.inner_single_left]; simp]
      exact ((innerSL ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))).continuous.comp_stronglyMeasurable (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).measurable
    change Measurable fun q => (projSupportPt S q (φm q)) n; simp_rw [projSupportPt_apply]; exact Measurable.ite (hSm n) hcn measurable_const
  exact ⟨hsm.aestronglyMeasurable, (eLpNorm_mono_ae ((Lp.aestronglyMeasurable φ).ae_eq_mk.mono fun q hq => by rw [hq]; exact projSupportPt_norm_le S q _)).trans_lt (Lp.eLpNorm_lt_top φ)⟩

private lemma projSupportPt_toLp_norm_le {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (φ : Lp L2Seq 2 μ) :
    ‖(projSupportPt_memLp S hSm φ).toLp _‖ ≤ ‖φ‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top φ).ne (eLpNorm_mono_ae ((Lp.aestronglyMeasurable φ).ae_eq_mk.mono fun q hq => by rw [hq]; exact projSupportPt_norm_le S q _))

private def projSupportLM {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) : Lp L2Seq 2 μ →ₗ[ℂ] Lp L2Seq 2 μ where
  toFun φ := (projSupportPt_memLp S hSm φ).toLp _
  map_add' φ₁ φ₂ := Lp.ext (by
    classical
    filter_upwards [(projSupportPt_memLp S hSm (φ₁ + φ₂)).coeFn_toLp, Lp.coeFn_add ((projSupportPt_memLp S hSm φ₁).toLp _) ((projSupportPt_memLp S hSm φ₂).toLp _),
      (projSupportPt_memLp S hSm φ₁).coeFn_toLp, (projSupportPt_memLp S hSm φ₂).coeFn_toLp,
      (Lp.aestronglyMeasurable (φ₁ + φ₂)).ae_eq_mk, Lp.coeFn_add φ₁ φ₂, (Lp.aestronglyMeasurable φ₁).ae_eq_mk, (Lp.aestronglyMeasurable φ₂).ae_eq_mk] with q h1 h2 h3 h4 ha hb hc hd
    rw [h1, h2, Pi.add_apply, h3, h4]; refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_add, Pi.add_apply, projSupportPt_apply, projSupportPt_apply, projSupportPt_apply, ← ha, hb, Pi.add_apply, hc, hd, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
  map_smul' c φ := Lp.ext (by
    classical
    filter_upwards [(projSupportPt_memLp S hSm (c • φ)).coeFn_toLp, Lp.coeFn_smul c ((projSupportPt_memLp S hSm φ).toLp _), (projSupportPt_memLp S hSm φ).coeFn_toLp,
      (Lp.aestronglyMeasurable (c • φ)).ae_eq_mk, Lp.coeFn_smul c φ, (Lp.aestronglyMeasurable φ).ae_eq_mk] with q h1 h2 h3 ha hb hc
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; refine lp.ext (funext fun n => ?_)
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, projSupportPt_apply, projSupportPt_apply, ← ha, hb, Pi.smul_apply, hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp)

/-- Pointwise orthogonal projection onto `{φ ∈ Lp L2Seq 2 μ | ∀ n, ∀ᵐ q ∉ S n, (φ q) n = 0}`. -/
def projSupportOp {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) : Lp L2Seq 2 μ →L[ℂ] Lp L2Seq 2 μ :=
  (projSupportLM S hSm).mkContinuous 1 fun φ => by rw [one_mul]; exact projSupportPt_toLp_norm_le S hSm φ

lemma projSupportOp_coeFn {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (φ : Lp L2Seq 2 μ) :
    ∀ᵐ q ∂μ, ∀ n : ℕ, (projSupportOp S hSm φ q) n = open Classical in if q ∈ S n then (φ q) n else 0 := by
  classical
  filter_upwards [(projSupportPt_memLp S hSm φ).coeFn_toLp, (Lp.aestronglyMeasurable φ).ae_eq_mk] with q h1 h2 n
  change ((projSupportPt_memLp S hSm φ).toLp _ q) n = _; rw [h1, projSupportPt_apply, h2]

lemma projSupportOp_norm_le {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (φ : Lp L2Seq 2 μ) :
    ‖projSupportOp S hSm φ‖ ≤ ‖φ‖ := projSupportPt_toLp_norm_le S hSm φ

lemma projSupportOp_comm_indMul {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) {t : Set (Fin 3 → ℝ)} (ht : MeasurableSet t) :
    projSupportOp S hSm ∘L indMulOp (E := L2Seq) μ t = indMulOp (E := L2Seq) μ t ∘L projSupportOp S hSm :=
  ContinuousLinearMap.ext fun φ => Lp.ext (by
    classical
    filter_upwards [projSupportOp_coeFn S hSm (indMulOp (E := L2Seq) μ t φ), indMulOp_coeFn ht φ,
      indMulOp_coeFn ht (projSupportOp S hSm φ), projSupportOp_coeFn S hSm φ] with q h1 h2 h3 h4
    refine lp.ext (funext fun n => ?_)
    change (projSupportOp S hSm (indMulOp (E := L2Seq) μ t φ) q) n = (indMulOp (E := L2Seq) μ t (projSupportOp S hSm φ) q) n
    rw [h1 n, h3]; by_cases hqt : q ∈ t <;> [rw [Set.indicator_of_mem hqt, h2, Set.indicator_of_mem hqt, h4 n]; simp [Set.indicator_of_notMem hqt, h2]])

section Embedding
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_summand_embedding {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {orbit : Set Momentum} (horb_m : MeasurableSet orbit) (horb : P.E orbit = 1) {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart) (hinv : ∀ q, spatialProj (chart q) = q)
    (hright : ∀ p ∈ orbit, chart (spatialProj p) = p) (v : H) (hac : P.toMomentumPVM.spectralMeasure v ≪ Measure.map chart μ) :
    ∃ (S : Set (Fin 3 → ℝ)) (ι : cyclicSubspace P.toMomentumPVM v →ₗᵢ[ℂ] Lp ℂ 2 μ),
      MeasurableSet S ∧ (∀ x, ∀ᵐ q ∂μ, q ∉ S → (ι x) q = 0) ∧ (∀ g : Lp ℂ 2 μ, (∀ᵐ q ∂μ, q ∉ S → g q = 0) → ∃ x, ι x = g) ∧
      (∀ s (hs : MeasurableSet s) (x : cyclicSubspace P.toMomentumPVM v),
        ι ⟨P.E s x.1, cyclicSubspace_pvm_invariant P.toMomentumPVM v hs x.2⟩ = indMulOp (E := ℂ) μ (chart ⁻¹' s) (ι x)) := by
  classical
  obtain ⟨Φ, hΦ_E⟩ := exists_cyclicSubspaceEquiv P.toMomentumPVM v
  let μ₀ := P.toMomentumPVM.spectralMeasure v; let ν₀ : Measure (Fin 3 → ℝ) := Measure.map spatialProj μ₀
  have : IsFiniteMeasure ν₀ := Measure.isFiniteMeasure_map μ₀ spatialProj
  have hmp_proj : MeasurePreserving spatialProj μ₀ ν₀ := ⟨continuous_spatialProj.measurable, rfl⟩
  have horb_ae : ∀ᵐ p ∂μ₀, p ∈ orbit := by
    rw [ae_iff]; change μ₀ orbitᶜ = 0; rw [P.toMomentumPVM.spectralMeasure_apply v horb_m.compl, pvm_compl P horb_m, horb, sub_self]; simp
  have hmp_chart : MeasurePreserving chart ν₀ μ₀ := ⟨hchart, Measure.ext fun s hs => by
    rw [Measure.map_apply hchart hs, Measure.map_apply continuous_spatialProj.measurable (hchart hs)]
    exact measure_congr (horb_ae.mono fun p hp => propext (by change p ∈ spatialProj ⁻¹' (chart ⁻¹' s) ↔ p ∈ s; simp [hright p hp]))⟩
  let Ψ₁ : Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj).toLinearMap
        (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart).toLinearMap
        (LinearMap.ext fun g => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart g) hmp_proj,
            hmp_proj.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp_chart), horb_ae] with p h1 h2 hp
          simp only [Function.comp_apply] at h2; change (Lp.compMeasurePreserving spatialProj hmp_proj (Lp.compMeasurePreservingₗᵢ ℂ chart hmp_chart g)) p = g p
          rw [h1, Function.comp_apply]; exact h2.trans (by rw [hright p hp])))
        (LinearMap.ext fun f => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj f) hmp_chart,
            hmp_chart.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp_proj)] with q h1 h2
          simp only [Function.comp_apply] at h2; change (Lp.compMeasurePreserving chart hmp_chart (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj f)) q = f q
          rw [h1, Function.comp_apply]; exact h2.trans (by rw [hinv q])))
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ spatialProj hmp_proj).norm_map }
  have hν_ac_μ : ν₀ ≪ μ := fun t ht0 => by
    obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null ht0; refine measure_mono_null hTsub ?_
    rw [Measure.map_apply continuous_spatialProj.measurable hTm]; refine hac ?_
    rw [Measure.map_apply hchart (continuous_spatialProj.measurable hTm)]
    simpa only [show chart ⁻¹' (spatialProj ⁻¹' T) = T from Set.ext fun q => by simp [hinv q]] using hT0
  let ρ := ν₀.rnDeriv μ; have hρ_m : Measurable ρ := Measure.measurable_rnDeriv ν₀ μ
  have hν_eq : μ.withDensity ρ = ν₀ := by
    have hdec := Measure.haveLebesgueDecomposition_add ν₀ μ; rw [(Measure.singularPart_eq_zero ν₀ μ).mpr hν_ac_μ, zero_add] at hdec; exact hdec.symm
  let S : Set (Fin 3 → ℝ) := {q | ρ q ≠ 0}; have hSm : MeasurableSet S := (hρ_m (measurableSet_singleton 0)).compl
  let r : (Fin 3 → ℝ) → ℝ := fun q => Real.sqrt (ρ q).toReal
  have hr_m : Measurable r := Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp hρ_m)
  have hρ_fin : ∀ᵐ q ∂μ, ρ q < ∞ := Measure.rnDeriv_lt_top ν₀ μ
  have hr_sq_μ : ∀ᵐ q ∂μ, ENNReal.ofReal (r q ^ 2) = ρ q := hρ_fin.mono fun q hlt => by rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  have hnorm_fwd_fn (fm : (Fin 3 → ℝ) → ℂ) (hfm : Measurable fm) : eLpNorm (fun q => (r q : ℂ) * fm q) 2 μ = eLpNorm fm 2 ν₀ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    congr 1; rw [← hν_eq, lintegral_withDensity_eq_lintegral_mul₀ hρ_m.aemeasurable (hfm.aestronglyMeasurable.enorm.pow_const 2)]
    refine lintegral_congr_ae (hr_sq_μ.mono fun q hsq => ?_)
    simp only [Pi.mul_apply, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.rpow_two]
    rw [show ‖(r q : ℂ)‖ₑ ^ 2 = ρ q by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hsq]]
  have hnorm_fwd (f : Lp ℂ 2 ν₀) : eLpNorm (fun q => (r q : ℂ) * (Lp.aestronglyMeasurable f).mk f q) 2 μ = eLpNorm f 2 ν₀ :=
    (hnorm_fwd_fn _ (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable).trans (eLpNorm_congr_ae (Lp.aestronglyMeasurable f).ae_eq_mk.symm)
  have hmem_fwd (f : Lp ℂ 2 ν₀) : MemLp (fun q => (r q : ℂ) * (Lp.aestronglyMeasurable f).mk f q) 2 μ :=
    ⟨(Complex.continuous_ofReal.measurable.comp hr_m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.aestronglyMeasurable,
     by rw [hnorm_fwd f]; exact Lp.eLpNorm_lt_top f⟩
  have hfwd_ae {c₁ c₂ : (Fin 3 → ℝ) → ℂ} (h1 : Measurable c₁) (h2 : Measurable c₂) (h : c₁ =ᵐ[ν₀] c₂) :
      (fun q => (r q : ℂ) * c₁ q) =ᵐ[μ] fun q => (r q : ℂ) * c₂ q := by
    let N := {q | c₁ q ≠ c₂ q}; have hNm : MeasurableSet N := (measurableSet_eq_fun h1 h2).compl
    have hN0 : ν₀ N = 0 := ae_iff.mp h; rw [← hν_eq, withDensity_apply _ hNm] at hN0
    refine ((ae_restrict_iff' hNm).mp ((lintegral_eq_zero_iff hρ_m).mp hN0)).mono fun q hq => ?_
    dsimp only; by_cases hqN : q ∈ N <;> [exact (by have hρ0 : ρ q = 0 := hq hqN; simp [r, hρ0]); rw [not_not.mp hqN]]
  let Ψ₂ : Lp ℂ 2 ν₀ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearMap :=
        { toFun := fun f => (hmem_fwd f).toLp _
          map_add' := fun f₁ f₂ => Lp.ext (by
            have hadd : (Lp.aestronglyMeasurable (f₁ + f₂)).mk (f₁ + f₂) =ᵐ[ν₀] fun q => (Lp.aestronglyMeasurable f₁).mk f₁ q + (Lp.aestronglyMeasurable f₂).mk f₂ q := by
              filter_upwards [(Lp.aestronglyMeasurable (f₁ + f₂)).ae_eq_mk, Lp.coeFn_add f₁ f₂, (Lp.aestronglyMeasurable f₁).ae_eq_mk, (Lp.aestronglyMeasurable f₂).ae_eq_mk] with q ha hb hc hd; rw [← ha, hb, Pi.add_apply, hc, hd]
            filter_upwards [(hmem_fwd (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((hmem_fwd f₁).toLp _) ((hmem_fwd f₂).toLp _), (hmem_fwd f₁).coeFn_toLp, (hmem_fwd f₂).coeFn_toLp,
              hfwd_ae (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable ((Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk.measurable.add (Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk.measurable) hadd] with q h1 h2 h3 h4 h5
            rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add])
          map_smul' := fun c f => Lp.ext (by
            have hsm : (Lp.aestronglyMeasurable (c • f)).mk (c • f) =ᵐ[ν₀] fun q => c * (Lp.aestronglyMeasurable f).mk f q := by
              filter_upwards [(Lp.aestronglyMeasurable (c • f)).ae_eq_mk, Lp.coeFn_smul c f, (Lp.aestronglyMeasurable f).ae_eq_mk] with q ha hb hc; rw [← ha, hb, Pi.smul_apply, smul_eq_mul, hc]
            filter_upwards [(hmem_fwd (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem_fwd f).toLp _), (hmem_fwd f).coeFn_toLp,
              hfwd_ae (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable (measurable_const.mul (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable) hsm] with q h1 h2 h3 h4
            rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.mul_apply]; ring) }
      norm_map' := fun f => by change ‖(hmem_fwd f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def, hnorm_fwd f] }
  let ι : cyclicSubspace P.toMomentumPVM v →ₗᵢ[ℂ] Lp ℂ 2 μ := Ψ₂.comp (Ψ₁.symm.toLinearIsometry.comp Φ.symm.toLinearIsometry)
  refine ⟨S, ι, hSm, fun x => ?_, fun g hg => ?_, fun s hs x => ?_⟩
  · filter_upwards [(hmem_fwd (Ψ₁.symm (Φ.symm x))).coeFn_toLp] with q hq hqS
    change ((hmem_fwd (Ψ₁.symm (Φ.symm x))).toLp _) q = 0; rw [hq]; have hρ0 : ρ q = 0 := not_not.mp hqS; simp [r, hρ0]
  · let gm : (Fin 3 → ℝ) → ℂ := (Lp.aestronglyMeasurable g).mk g; let invF : (Fin 3 → ℝ) → ℂ := fun q => if q ∈ S then (((r q)⁻¹ : ℝ) : ℂ) * gm q else 0
    have hinvF_m : Measurable invF := Measurable.ite hSm ((Complex.continuous_ofReal.measurable.comp hr_m.inv).mul (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable) measurable_const
    have hcancel : (fun q => (r q : ℂ) * invF q) =ᵐ[μ] g := by
      filter_upwards [hρ_fin, hg, (Lp.aestronglyMeasurable g).ae_eq_mk] with q hlt hg0 hga
      by_cases hqS : q ∈ S
      · have hrp : 0 < r q := Real.sqrt_pos.mpr (ENNReal.toReal_pos hqS hlt.ne)
        simp only [invF, hqS, ↓reduceIte]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrp.ne', Complex.ofReal_one, one_mul]; exact hga.symm
      · simp [invF, hqS, hg0 hqS]
    have hmem_invF : MemLp invF 2 ν₀ := ⟨hinvF_m.aestronglyMeasurable, by rw [← hnorm_fwd_fn invF hinvF_m, eLpNorm_congr_ae hcancel]; exact Lp.eLpNorm_lt_top g⟩
    let f : Lp ℂ 2 ν₀ := hmem_invF.toLp invF; refine ⟨Φ (Ψ₁ f), Lp.ext ?_⟩
    have hfwd_eq := hfwd_ae (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable hinvF_m ((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans hmem_invF.coeFn_toLp)
    rw [show ι (Φ (Ψ₁ f)) = Ψ₂ f by simp [ι]]; filter_upwards [(hmem_fwd f).coeFn_toLp, hfwd_eq, hcancel] with q h1 h2 h3; change ((hmem_fwd f).toLp _) q = g q; rw [h1, h2, h3]
  · refine Lp.ext ?_; let f₁ := Ψ₁.symm (Φ.symm ⟨P.E s x.1, cyclicSubspace_pvm_invariant P.toMomentumPVM v hs x.2⟩); let f₂ := Ψ₁.symm (Φ.symm x)
    have h12 : (Lp.aestronglyMeasurable f₁).mk f₁ =ᵐ[ν₀] (chart ⁻¹' s).indicator ((Lp.aestronglyMeasurable f₂).mk f₂) := by
      filter_upwards [(Lp.aestronglyMeasurable f₁).ae_eq_mk, Lp.coeFn_compMeasurePreserving (Φ.symm ⟨P.E s x.1, _⟩) hmp_chart,
        hmp_chart.quasiMeasurePreserving.ae_eq_comp (hΦ_E s hs x), Lp.coeFn_compMeasurePreserving (Φ.symm x) hmp_chart, (Lp.aestronglyMeasurable f₂).ae_eq_mk] with q ha hb hc hd he
      simp only [Function.comp_apply] at hc; have hb' : f₁ q = (Φ.symm ⟨P.E s x.1, _⟩) (chart q) := hb; have hd' : f₂ q = (Φ.symm x) (chart q) := hd
      rw [← ha, hb', hc]; by_cases hq : q ∈ chart ⁻¹' s <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem (show chart q ∈ s from hq), ← hd', he]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (show chart q ∉ s from hq)]]
    have hfwd := hfwd_ae (Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk.measurable ((Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk.measurable.indicator (hchart hs)) h12
    filter_upwards [(hmem_fwd f₁).coeFn_toLp, hfwd, indMulOp_coeFn (hchart hs) (ι x), (hmem_fwd f₂).coeFn_toLp] with q ha hb hc hd
    change ((hmem_fwd f₁).toLp _) q = (indMulOp (E := ℂ) μ (chart ⁻¹' s) (ι x)) q; have hd' : (ι x) q = (r q : ℂ) * (Lp.aestronglyMeasurable f₂).mk f₂ q := hd
    rw [ha, hb, hc]; by_cases hq : q ∈ chart ⁻¹' s <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hd']; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero]]

private lemma exists_assemble_lp_l2 {μ : Measure (Fin 3 → ℝ)} (g : ℕ → Lp ℂ 2 μ) (hsum : Summable fun n => ‖g n‖ ^ 2) :
    ∃ φ : Lp L2Seq 2 μ, (∀ n : ℕ, ∀ᵐ q ∂μ, (φ q) n = g n q) ∧ ‖φ‖ ^ 2 = ∑' n, ‖g n‖ ^ 2 := by
  let gm : ℕ → (Fin 3 → ℝ) → ℂ := fun n => (Lp.aestronglyMeasurable (g n)).mk (g n)
  have hgm_m (n : ℕ) : Measurable (gm n) := (Lp.aestronglyMeasurable (g n)).stronglyMeasurable_mk.measurable
  have hgm_ae (n : ℕ) : g n =ᵐ[μ] gm n := (Lp.aestronglyMeasurable (g n)).ae_eq_mk
  let tot : (Fin 3 → ℝ) → ℝ≥0∞ := fun q => ∑' n, ENNReal.ofReal (‖gm n q‖ ^ 2)
  have htot_m : Measurable tot := Measurable.tsum fun n => ((hgm_m n).norm.pow_const 2).ennreal_ofReal
  have hint_tot : ∫⁻ q, tot q ∂μ = ENNReal.ofReal (∑' n, ‖g n‖ ^ 2) := by
    rw [lintegral_tsum fun n => ((hgm_m n).norm.pow_const 2).ennreal_ofReal.aemeasurable, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
    exact tsum_congr fun n => by rw [lp_norm_sq_eq_lintegral (g n)]; exact lintegral_congr_ae ((hgm_ae n).symm.mono fun q hq => by dsimp only; rw [hq])
  let Ssum : Set (Fin 3 → ℝ) := {q | tot q < ∞}
  have hSsum_m : MeasurableSet Ssum := measurableSet_lt htot_m measurable_const
  have hSsum_ae : ∀ᵐ q ∂μ, q ∈ Ssum := ae_lt_top htot_m (hint_tot ▸ ENNReal.ofReal_lt_top).ne
  let F : (Fin 3 → ℝ) → L2Seq := fun q =>
    if h : q ∈ Ssum then ⟨fun n => gm n q, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using summable_of_ennreal_tsum_lt_top (fun _ => sq_nonneg _) h)⟩ else 0
  have hF_coord (n : ℕ) (q : Fin 3 → ℝ) : (F q) n = if q ∈ Ssum then gm n q else 0 := by dsimp only [F]; split_ifs with h <;> [rfl; simp]
  have hF_sm : StronglyMeasurable F := stronglyMeasurable_fiberHilb_of_coord ⊤ fun n : ℕ => by
    change Measurable fun q => (F q) n; simp_rw [hF_coord n]; exact Measurable.ite hSsum_m (hgm_m n) measurable_const
  have hF_el : eLpNorm F 2 μ = ENNReal.ofReal (Real.sqrt (∑' n, ‖g n‖ ^ 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    have hlint : ∫⁻ q, ‖F q‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∑' n, ‖g n‖ ^ 2) := by
      rw [← hint_tot]; refine lintegral_congr_ae (hSsum_ae.mono fun q hq => ?_)
      dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), l2Seq_norm_sq_eq_tsum (F q)]
      exact tsum_congr fun n => by rw [hF_coord n q, if_pos hq]
    rw [hlint, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by norm_num), show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
  have hF_mem : MemLp F 2 μ := ⟨hF_sm.aestronglyMeasurable, by rw [hF_el]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hF_mem.toLp F, fun n => by filter_upwards [hF_mem.coeFn_toLp, hSsum_ae, hgm_ae n] with q h1 h2 h3; rw [h1, hF_coord n q, if_pos h2, h3],
    by rw [Lp.norm_toLp, hF_el, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]⟩

private lemma exists_variable_rank_embedding [SeparableSpace H] {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {orbit : Set Momentum} (horb_m : MeasurableSet orbit) (horb : P.E orbit = 1) {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart) (hinv : ∀ q, spatialProj (chart q) = q)
    (hright : ∀ p ∈ orbit, chart (spatialProj p) = p) (hac : ∀ ψ : H, P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map chart μ) :
    ∃ (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ) (W₀_inv : Lp L2Seq 2 μ →L[ℂ] H),
      (∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) ∧ (∀ ψ, W₀_inv (W₀ ψ) = ψ) ∧
      (∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s = indMulOp (E := L2Seq) μ (chart ⁻¹' s) ∘L W₀.toContinuousLinearMap) := by
  obtain ⟨v, hsum⟩ := exists_orth_cyclic_decomp P.toMomentumPVM
  have : ∀ n, CompleteSpace (cyclicSubspace P.toMomentumPVM (v n)) := fun n => (isClosed_cyclicSubspace _ _).completeSpace_coe
  let E_sum : H ≃ₗᵢ[ℂ] lp (fun n => cyclicSubspace P.toMomentumPVM (v n)) 2 := hsum.linearIsometryEquiv
  choose S ι hSm hι_supp hι_surj hι_E using fun n => exists_summand_embedding P horb_m horb hchart hinv hright (v n) (hac (v n))
  have hW_ex (ψ : H) : ∃ φ : Lp L2Seq 2 μ, (∀ n : ℕ, ∀ᵐ q ∂μ, (φ q) n = (ι n (E_sum ψ n)) q) ∧ ‖φ‖ = ‖ψ‖ := by
    have hsm : Summable fun n => ‖ι n (E_sum ψ n)‖ ^ 2 := by
      simp_rw [(ι _).norm_map]; simpa using (lp.memℓp (E_sum ψ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    obtain ⟨φ, hφ_c, hφ_n⟩ := exists_assemble_lp_l2 (fun n => ι n (E_sum ψ n)) hsm
    refine ⟨φ, hφ_c, ?_⟩
    have hsq : ‖ψ‖ ^ 2 = ∑' n, ‖ι n (E_sum ψ n)‖ ^ 2 := by
      rw [← E_sum.norm_map ψ]; simp_rw [(ι _).norm_map]; simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (E_sum ψ)
    nlinarith [norm_nonneg φ, norm_nonneg ψ]
  choose Wfun hW_coord hW_norm using hW_ex
  let W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ :=
    { toLinearMap :=
        { toFun := Wfun
          map_add' := fun ψ₁ ψ₂ => Lp.ext (by
            filter_upwards [ae_all_iff.mpr fun n => hW_coord (ψ₁ + ψ₂) n, ae_all_iff.mpr fun n => hW_coord ψ₁ n, ae_all_iff.mpr fun n => hW_coord ψ₂ n,
              Lp.coeFn_add (Wfun ψ₁) (Wfun ψ₂), ae_all_iff.mpr fun n => Lp.coeFn_add (ι n (E_sum ψ₁ n)) (ι n (E_sum ψ₂ n))] with q h12 h1 h2 ha hb
            refine lp.ext (funext fun n => ?_); rw [h12 n, ha, Pi.add_apply, lp.coeFn_add, Pi.add_apply, h1 n, h2 n, ← Pi.add_apply, ← hb n]
            exact congr_arg (fun f : Lp ℂ 2 μ => f q) (by rw [map_add]; exact map_add (ι n) (E_sum ψ₁ n) (E_sum ψ₂ n)))
          map_smul' := fun c ψ => Lp.ext (by
            filter_upwards [ae_all_iff.mpr fun n => hW_coord (c • ψ) n, ae_all_iff.mpr fun n => hW_coord ψ n, Lp.coeFn_smul c (Wfun ψ),
              ae_all_iff.mpr fun n => Lp.coeFn_smul c (ι n (E_sum ψ n))] with q hc h1 hs1 hs2
            refine lp.ext (funext fun n => ?_); rw [hc n, RingHom.id_apply, hs1, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, h1 n, ← Pi.smul_apply, ← hs2 n]
            exact congr_arg (fun f : Lp ℂ 2 μ => f q) (by rw [map_smul]; exact map_smul (ι n) c (E_sum ψ n))) }
      norm_map' := hW_norm }
  have hQ_surj (φ : Lp L2Seq 2 μ) : ∃ ψ : H, W₀ ψ = projSupportOp S hSm φ := by
    let Qφ := projSupportOp S hSm φ; let fn : ℕ → Lp ℂ 2 μ := fun n => constMulCLM μ (innerSL ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))) Qφ
    have hfn_ae (n : ℕ) : fn n =ᵐ[μ] fun q => (Qφ q) n := (constMulCLM_coeFn μ _ Qφ).mono fun q hq => hq.trans (by simp [lp.inner_single_left])
    have hfn_supp (n : ℕ) : ∀ᵐ q ∂μ, q ∉ S n → fn n q = 0 := by filter_upwards [hfn_ae n, projSupportOp_coeFn S hSm φ] with q h1 h2 hqS; rw [h1, h2 n, if_neg hqS]
    choose xn hxn using fun n => hι_surj n (fn n) (hfn_supp n)
    have hxn_sum : Summable fun n => ‖xn n‖ ^ 2 := by
      have htot : ∑' n, ENNReal.ofReal (‖xn n‖ ^ 2) = ENNReal.ofReal (‖Qφ‖ ^ 2) := by
        have h1 : ∀ n, ENNReal.ofReal (‖xn n‖ ^ 2) = ∫⁻ q, ENNReal.ofReal (‖(Qφ q) n‖ ^ 2) ∂μ := fun n => by
          rw [← (ι n).norm_map (xn n), hxn n, lp_norm_sq_eq_lintegral]; exact lintegral_congr_ae ((hfn_ae n).mono fun q hq => by dsimp only; rw [hq])
        have hmeas (n : ℕ) : AEMeasurable (fun q => ENNReal.ofReal (‖(Qφ q) n‖ ^ 2)) μ :=
          (((Lp.aestronglyMeasurable (fn n)).norm.aemeasurable.pow_const 2).ennreal_ofReal).congr ((hfn_ae n).mono fun q hq => by dsimp only; rw [hq])
        simp_rw [h1]; rw [← lintegral_tsum hmeas, lp_norm_sq_eq_lintegral Qφ]; exact lintegral_congr_ae (ae_of_all _ fun q => (l2Seq_norm_sq_eq_tsum (Qφ q)).symm)
      exact summable_of_ennreal_tsum_lt_top (fun _ => sq_nonneg _) (htot ▸ ENNReal.ofReal_lt_top)
    let x : lp (fun n => cyclicSubspace P.toMomentumPVM (v n)) 2 := ⟨xn, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hxn_sum)⟩
    refine ⟨E_sum.symm x, Lp.ext ?_⟩; filter_upwards [ae_all_iff.mpr fun n => hW_coord (E_sum.symm x) n, ae_all_iff.mpr hfn_ae] with q h1 h2
    refine lp.ext (funext fun n => ?_); change (Wfun (E_sum.symm x) q) n = (Qφ q) n; rw [h1 n, E_sum.apply_symm_apply]; exact (congr_arg (fun f : Lp ℂ 2 μ => f q) (hxn n)).trans (h2 n)
  choose WinvFun hWinv_eq using hQ_surj
  let WinvLM : Lp L2Seq 2 μ →ₗ[ℂ] H :=
    { toFun := WinvFun
      map_add' := fun φ₁ φ₂ => W₀.injective (by rw [map_add, hWinv_eq, hWinv_eq, hWinv_eq, map_add])
      map_smul' := fun c φ => W₀.injective (by rw [RingHom.id_apply, map_smul, hWinv_eq, hWinv_eq, map_smul]) }
  let W₀_inv : Lp L2Seq 2 μ →L[ℂ] H := WinvLM.mkContinuous 1 fun φ => by rw [one_mul]; change ‖WinvFun φ‖ ≤ ‖φ‖; rw [← W₀.norm_map, hWinv_eq]; exact projSupportOp_norm_le S hSm φ
  have hQ_W (ψ : H) : projSupportOp S hSm (W₀ ψ) = W₀ ψ := Lp.ext (by
    classical
    filter_upwards [projSupportOp_coeFn S hSm (W₀ ψ), ae_all_iff.mpr fun n => hW_coord ψ n, ae_all_iff.mpr fun n => hι_supp n (E_sum ψ n)] with q h1 h2 h3
    refine lp.ext (funext fun n => ?_); rw [h1 n]; by_cases hq : q ∈ S n <;> [rw [if_pos hq]; (rw [if_neg hq]; change 0 = (Wfun ψ q) n; rw [h2 n, h3 n hq])])
  have hE_comp (s : Set Momentum) (hs : MeasurableSet s) (ψ : H) (n : ℕ) :
      E_sum (P.E s ψ) n = ⟨P.E s (E_sum ψ n).1, cyclicSubspace_pvm_invariant P.toMomentumPVM (v n) hs (E_sum ψ n).2⟩ := by
    have hsum1 := (P.E s).hasSum (hsum.hasSum_linearIsometryEquiv_symm (E_sum ψ)); rw [E_sum.symm_apply_apply] at hsum1
    let yk (k : ℕ) : cyclicSubspace P.toMomentumPVM (v k) := ⟨P.E s (E_sum ψ k).1, cyclicSubspace_pvm_invariant P.toMomentumPVM (v k) hs (E_sum ψ k).2⟩
    have hle (k : ℕ) : ‖yk k‖ ≤ ‖E_sum ψ k‖ := by
      let x : H := (E_sum ψ k).1; change ‖P.E s x‖ ≤ ‖x‖
      have hre := congr_arg Complex.re (by rw [← ContinuousLinearMap.adjoint_inner_right (P.E s), P.selfAdj hs, ← ContinuousLinearMap.comp_apply, P.idem hs] : ⟪P.E s x, P.E s x⟫_ℂ = ⟪x, P.E s x⟫_ℂ)
      simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hre
      nlinarith [hre.le.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (P.E s x))), norm_nonneg (P.E s x), norm_nonneg x]
    have hsm : Summable fun k => ‖yk k‖ ^ 2 :=
      (by simpa using (lp.memℓp (E_sum ψ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) : Summable fun k => ‖E_sum ψ k‖ ^ 2).of_nonneg_of_le
        (fun _ => sq_nonneg _) (fun k => by nlinarith [hle k, norm_nonneg (E_sum ψ k), norm_nonneg (yk k)])
    let y : lp (fun k => cyclicSubspace P.toMomentumPVM (v k)) 2 := ⟨yk, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hsm)⟩
    exact congr_arg (fun z : lp _ 2 => z n) (by rw [← (hsum.hasSum_linearIsometryEquiv_symm y).unique hsum1, E_sum.apply_symm_apply] : E_sum (P.E s ψ) = y)
  refine ⟨S, hSm, W₀, W₀_inv, hWinv_eq, fun ψ => W₀.injective ((hWinv_eq (W₀ ψ)).trans (hQ_W ψ)), fun s hs => ContinuousLinearMap.ext fun ψ => Lp.ext ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => hW_coord (P.E s ψ) n, indMulOp_coeFn (hchart hs) (W₀ ψ),
    ae_all_iff.mpr fun n => hW_coord ψ n, ae_all_iff.mpr fun n => indMulOp_coeFn (E := ℂ) (hchart hs) (ι n (E_sum ψ n))] with q h1 h2 h3 h4
  refine lp.ext (funext fun n => ?_); change (Wfun (P.E s ψ) q) n = ((indMulOp (E := L2Seq) μ (chart ⁻¹' s) (W₀ ψ)) q) n
  rw [h1 n, hE_comp s hs ψ n, hι_E n s hs (E_sum ψ n), h4 n, h2]
  by_cases hq : q ∈ chart ⁻¹' s <;> [exact (by rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]; exact (h3 n).symm); simp [Set.indicator_of_notMem hq]]

/-! ### Section 2: Lorentz-Invariance of `multFn` & Constant Rank `d : ℕ∞` -/

private lemma multFn_boost_ae_eq {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U) {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart) (hinv : ∀ q, spatialProj (chart q) = q)
    {boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hboost_invL : ∀ A q, boost A (boost A⁻¹ q) = q) (hboost_invR : ∀ A q, boost A⁻¹ (boost A q) = q)
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    {D : ℕ → Set (Fin 3 → ℝ)} (hDm : ∀ n, MeasurableSet (D n)) (hDd : Pairwise (Disjoint on D)) (hDfin : ∀ n, μ (D n) < ∞) (hDae : ∀ᵐ q ∂μ, ∃ n, q ∈ D n)
    {S : ℕ → Set (Fin 3 → ℝ)} (hSm : ∀ n, MeasurableSet (S n)) (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ) (W₀_inv : Lp L2Seq 2 μ →L[ℂ] H)
    (hWW : ∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) (hW_inv : ∀ ψ, W₀_inv (W₀ ψ) = ψ)
    (hW_P : ∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s = indMulOp (E := L2Seq) μ (chart ⁻¹' s) ∘L W₀.toContinuousLinearMap) :
    ∀ A : SL2C, ∀ᵐ q ∂μ, multFn S (boost A⁻¹ q) = multFn S q := by
  classical
  let e : ℕ → L2Seq := fun n => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)
  have he_inner (i j : ℕ) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
    rw [lp.inner_single_left, lp.single_apply]; by_cases h : i = j <;> simp [h]
  have hle : ∀ A : SL2C, ∀ᵐ q ∂μ, multFn S (boost A⁻¹ q) ≤ multFn S q := fun A => by
    let C_A : Lp L2Seq 2 μ →ₗᵢ[ℂ] Lp L2Seq 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (boost A) (hboost_mp A)
    let M_A : Lp L2Seq 2 μ →L[ℂ] Lp L2Seq 2 μ := W₀.toContinuousLinearMap ∘L (U (poincareRot A)).toContinuousLinearMap ∘L W₀_inv ∘L C_A.toContinuousLinearMap
    have hM_comm (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : M_A ∘L indMulOp (E := L2Seq) μ t = indMulOp (E := L2Seq) μ t ∘L M_A := by
      let s := spatialProj ⁻¹' t; have hs : MeasurableSet s := continuous_spatialProj.measurable ht; have hpre : chart ⁻¹' s = t := Set.ext fun q => by simp [s, hinv q]
      have hC_comm : C_A.toContinuousLinearMap ∘L indMulOp (E := L2Seq) μ t = indMulOp (E := L2Seq) μ (chart ⁻¹' (sl2Act A⁻¹ '' s)) ∘L C_A.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun φ => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (indMulOp (E := L2Seq) μ t φ) (hboost_mp A), (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indMulOp_coeFn ht φ),
            indMulOp_coeFn (hchart (measurableSet_sl2Act_image A⁻¹ hs)) (C_A φ), Lp.coeFn_compMeasurePreserving φ (hboost_mp A), (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (hchart_cov A)] with q h1 h2 h3 h4 hcov
          simp only [Function.comp_apply] at h2 hcov
          change (Lp.compMeasurePreserving (boost A) (hboost_mp A) (indMulOp (E := L2Seq) μ t φ)) q = (indMulOp (E := L2Seq) μ _ (C_A φ)) q
          rw [h1, Function.comp_apply, h2, h3]; have h4' : (C_A φ) q = φ (boost A q) := h4
          have hmem : boost A q ∈ t ↔ q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s) := by
            rw [Set.mem_preimage, sl2Act_image_eq_preimage, inv_inv, Set.mem_preimage]
            have hqA : sl2Act A (chart q) = chart (boost A q) := by have := congr_arg (sl2Act A) hcov; rw [hboost_invR A q, ← sl2Act_mul, mul_inv_cancel, sl2Act_one] at this; exact this
            rw [hqA]; simp [s, hinv]
          by_cases hq : q ∈ chart ⁻¹' (sl2Act A⁻¹ '' s) <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem.mpr hq), h4']; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (mt hmem.mp hq)]])
      have hW_inv_ind (u : Set Momentum) (hu : MeasurableSet u) (φ : Lp L2Seq 2 μ) : W₀_inv (indMulOp (E := L2Seq) μ (chart ⁻¹' u) φ) = P.E u (W₀_inv φ) := W₀.injective (by
        have h1 := congr_arg (fun L : H →L[ℂ] Lp L2Seq 2 μ => L (W₀_inv φ)) (hW_P u hu); have h2 := congr_arg (fun L => L φ) (projSupportOp_comm_indMul S hSm (hchart hu))
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h1 h2; rw [hWW, h1, hWW, h2])
      have hss : sl2Act A '' (sl2Act A⁻¹ '' s) = s := by rw [← Set.image_comp]; ext p; simp [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      refine ContinuousLinearMap.ext fun φ => ?_
      change W₀ (U (poincareRot A) (W₀_inv (C_A (indMulOp (E := L2Seq) μ t φ)))) = indMulOp (E := L2Seq) μ t (W₀ (U (poincareRot A) (W₀_inv (C_A φ))))
      have hC := congr_arg (fun L => L φ) hC_comm; simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hC
      rw [hC, hW_inv_ind _ (measurableSet_sl2Act_image A⁻¹ hs)]
      have hPcov := congr_arg (fun L : H →L[ℂ] H => L (U (poincareRot A) (W₀_inv (C_A φ)))) (P.covariant A (measurableSet_sl2Act_image A⁻¹ hs))
      have hU_inv : U (poincareRot A⁻¹) (U (poincareRot A) (W₀_inv (C_A φ))) = W₀_inv (C_A φ) := by
        have h1 : poincareRot A⁻¹ * poincareRot A = 1 := PoincareCover.ext (inv_mul_cancel A) (by change 0 + sl2Act A⁻¹ 0 = 0; rw [sl2Act_zero, add_zero])
        simpa using congr_arg (fun L : H →ₗᵢ[ℂ] H => L (W₀_inv (C_A φ))) (by rw [← map_mul, h1, map_one] : U (poincareRot A⁻¹) * U (poincareRot A) = 1)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hU_inv, hss] at hPcov
      rw [hPcov]; simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hpre] using congr_arg (fun L : H →L[ℂ] Lp L2Seq 2 μ => L (U (poincareRot A) (W₀_inv (C_A φ)))) (hW_P s hs)
    let g_k (j k : ℕ) : (Fin 3 → ℝ) → L2Seq := (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)))).mk _
    let g (j : ℕ) (q : Fin 3 → ℝ) : L2Seq := if h : ∃ k, q ∈ D k then g_k j (Nat.find h) q else 0
    have hg_eq (j k : ℕ) {q : Fin 3 → ℝ} (hq : q ∈ D k) : g j q = g_k j k q := by
      have hex : ∃ m, q ∈ D m := ⟨k, hq⟩; simp [g, hex, show Nat.find hex = k by by_contra hne; exact Set.disjoint_left.mp (hDd hne) (Nat.find_spec hex) hq]
    have hM_ind (j k : ℕ) {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hED : E ⊆ D k) : M_A (indicatorConstLp 2 hEm ((measure_mono hED).trans_lt (hDfin k)).ne (e j)) =ᵐ[μ] E.indicator (g j) := by
      have hEfin : μ E < ∞ := (measure_mono hED).trans_lt (hDfin k)
      have h1 : indicatorConstLp 2 hEm hEfin.ne (e j) = indMulOp (E := L2Seq) μ E (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)) := Lp.ext (by
        filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := e j), indMulOp_coeFn hEm (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)),
          indicatorConstLp_coeFn (p := 2) (hs := hDm k) (hμs := (hDfin k).ne) (c := e j)] with q ha hb hc
        rw [ha, hb]; by_cases hq : q ∈ E <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hc, Set.indicator_of_mem (hED hq)]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]])
      have h2 := congr_arg (fun L => L (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))) (hM_comm E hEm); simp only [ContinuousLinearMap.comp_apply] at h2; rw [h1, h2]
      filter_upwards [indMulOp_coeFn hEm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))), (Lp.aestronglyMeasurable (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)))).ae_eq_mk] with q ha hb
      rw [ha]; by_cases hq : q ∈ E <;> [rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hb, hg_eq j k (hED hq)]; rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]]
    have hq_basis {E : Set (Fin 3 → ℝ)} (hEm : MeasurableSet E) (hEfin : μ E < ∞) (j : ℕ) :
        ∀ᵐ q ∂μ, projSupportOp S hSm (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))) q = if boost A q ∈ E ∧ q ∈ S j then e j else 0 := by
      filter_upwards [projSupportOp_coeFn S hSm (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))), Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hEm hEfin.ne (e j)) (hboost_mp A),
        (hboost_mp A).quasiMeasurePreserving.ae_eq_comp (indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := hEfin.ne) (c := e j))] with q hp hc hi
      simp only [Function.comp_apply] at hi; refine lp.ext (funext fun n => ?_)
      have hc' : (C_A (indicatorConstLp 2 hEm hEfin.ne (e j))) q = (indicatorConstLp 2 hEm hEfin.ne (e j)) (boost A q) := hc; rw [hp n, hc', hi]
      by_cases hqE : boost A q ∈ E
      · by_cases hnj : n = j
        · subst hnj; by_cases hqS : q ∈ S n <;> simp [hqE, hqS]
        · by_cases hqS : q ∈ S n <;> simp [hqE, hqS, hnj, e, lp.single_apply] <;> split_ifs <;> simp [hnj]
      · simp [hqE]
    have hinner_ae (j j' : ℕ) : ∀ᵐ q ∂μ, ⟪g j q, g j' q⟫_ℂ = if j = j' ∧ boost A⁻¹ q ∈ S j then 1 else 0 := by
      have hpiece (k : ℕ) : ∀ᵐ q ∂μ, q ∈ D k → ⟪g j q, g j' q⟫_ℂ = if j = j' ∧ boost A⁻¹ q ∈ S j then 1 else 0 := by
        let φ1 := M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)); let φ2 := M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j'))
        have hint1 : Integrable (fun q => (D k).indicator (fun q => ⟪g j q, g j' q⟫_ℂ) q) μ :=
          (L2.integrable_inner (𝕜 := ℂ) φ1 φ2).congr (by filter_upwards [hM_ind j k (hDm k) Set.Subset.rfl, hM_ind j' k (hDm k) Set.Subset.rfl] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ D k <;> simp [Set.indicator, hq])
        let tgt : (Fin 3 → ℝ) → ℂ := fun q => if j = j' ∧ boost A⁻¹ q ∈ S j then 1 else 0
        have htgt_m : Measurable tgt := Measurable.ite ((MeasurableSet.const (j = j')).inter ((hboost_mp A⁻¹).measurable (hSm j))) measurable_const measurable_const
        have hint2 : Integrable ((D k).indicator tgt) μ :=
          ((integrableOn_const (C := (1 : ℝ)) (hDfin k).ne).integrable_indicator (hDm k)).mono' (htgt_m.aestronglyMeasurable.indicator (hDm k))
            (ae_of_all _ fun q => by by_cases hq : q ∈ D k <;> [simp [Set.indicator, hq, tgt]; simp [Set.indicator, hq]]; split_ifs <;> norm_num)
        have hzero (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : ∫ q in t, ((D k).indicator (fun q => ⟪g j q, g j' q⟫_ℂ) q - (D k).indicator tgt q) ∂μ = 0 := by
          let E := t ∩ D k; have hEm : MeasurableSet E := ht.inter (hDm k); have hEfin : μ E < ∞ := (measure_mono Set.inter_subset_right).trans_lt (hDfin k)
          let ψ1 := indicatorConstLp 2 hEm hEfin.ne (e j); let ψ2 := indicatorConstLp 2 hEm hEfin.ne (e j')
          have hL : ∫ q in E, ⟪g j q, g j' q⟫_ℂ ∂μ = ⟪M_A ψ1, M_A ψ2⟫_ℂ := by
            rw [L2.inner_def, ← integral_indicator hEm]; refine integral_congr_ae ?_
            filter_upwards [hM_ind j k hEm Set.inter_subset_right, hM_ind j' k hEm Set.inter_subset_right] with q h1 h2; rw [h1, h2]; by_cases hq : q ∈ E <;> simp [Set.indicator, hq]
          have hiso : ⟪M_A ψ1, M_A ψ2⟫_ℂ = ⟪projSupportOp S hSm (C_A ψ1), projSupportOp S hSm (C_A ψ2)⟫_ℂ := by
            change ⟪W₀ (U (poincareRot A) (W₀_inv (C_A ψ1))), W₀ (U (poincareRot A) (W₀_inv (C_A ψ2)))⟫_ℂ = _
            rw [W₀.inner_map_map, (U (poincareRot A)).inner_map_map, ← W₀.inner_map_map, hWW, hWW]
          have hR : ⟪projSupportOp S hSm (C_A ψ1), projSupportOp S hSm (C_A ψ2)⟫_ℂ = ∫ q in E, tgt q ∂μ := by
            rw [L2.inner_def, ← integral_indicator hEm, show ∫ q, E.indicator tgt q ∂μ = ∫ q, E.indicator tgt (boost A q) ∂μ by
              conv_lhs => rw [← (hboost_mp A).map_eq]; exact integral_map (hboost_mp A).measurable.aemeasurable (htgt_m.indicator hEm).aestronglyMeasurable]
            refine integral_congr_ae ?_; filter_upwards [hq_basis hEm hEfin j, hq_basis hEm hEfin j'] with q hq1 hq2
            rw [hq1, hq2]; by_cases hqE : boost A q ∈ E
            · rw [Set.indicator_of_mem hqE]; dsimp only [tgt]; rw [hboost_invR A q]
              by_cases hjj : j = j'
              · subst hjj; by_cases hqS : q ∈ S j <;> [simp only [hqE, hqS, and_self, ↓reduceIte, he_inner]; simp [hqE, hqS]]
              · by_cases h1 : q ∈ S j <;> by_cases h2 : q ∈ S j' <;> simp [hqE, h1, h2, hjj, he_inner]
            · simp [hqE]
          have hte : t.indicator (fun q => (D k).indicator (fun q => ⟪g j q, g j' q⟫_ℂ) q - (D k).indicator tgt q) = E.indicator (fun q => ⟪g j q, g j' q⟫_ℂ - tgt q) :=
            funext fun q => by by_cases h1 : q ∈ t <;> by_cases h2 : q ∈ D k <;> simp [E, Set.indicator, h1, h2]
          rw [← integral_indicator ht, hte, integral_indicator hEm, integral_sub (((integrable_indicator_iff (hDm k)).mp hint1).mono_set Set.inter_subset_right) (((integrable_indicator_iff (hDm k)).mp hint2).mono_set Set.inter_subset_right), hL, hiso, hR, sub_self]
        filter_upwards [ae_eq_zero_of_forall_setIntegral_zero_complex (hint1.sub hint2) hzero] with q hq hqk
        simpa [Set.indicator_of_mem hqk, sub_eq_zero] using hq
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨k, hqk⟩ hall; exact hall k hqk
    have hsupp_ae (j : ℕ) : ∀ᵐ q ∂μ, ∀ i : ℕ, q ∉ S i → (g j q) i = 0 := by
      have hpiece (k : ℕ) : ∀ᵐ q ∂μ, q ∈ D k → ∀ i : ℕ, q ∉ S i → (g j q) i = 0 := by
        have hQ : projSupportOp S hSm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))) = M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j)) := by
          change projSupportOp S hSm (W₀ _) = W₀ _; rw [← hWW (W₀ _), hW_inv]
        filter_upwards [projSupportOp_coeFn S hSm (M_A (indicatorConstLp 2 (hDm k) (hDfin k).ne (e j))), hM_ind j k (hDm k) Set.Subset.rfl] with q h1 h2 hqk i hqi
        have h1' := h1 i; rw [hQ, h2, Set.indicator_of_mem hqk, if_neg hqi] at h1'; exact h1'
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨k, hqk⟩ hall; exact hall k hqk
    filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr fun j' => hinner_ae j j', ae_all_iff.mpr hsupp_ae] with q horth hsupp
    have hrow (i : ℕ) : ∑' j : ℕ, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2) ≤ 1 := by
      refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
      let F := (Finset.range N).filter (fun j => boost A⁻¹ q ∈ S j)
      have hbes := bessel_finset F (fun j hj j' _ => by rw [horth j j']; simp [(Finset.mem_filter.mp hj).2]) (e i)
      rw [show ‖e i‖ ^ 2 = 1 by have h := congr_arg Complex.re (he_inner i i); simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h; exact h] at hbes
      have hsum_eq : ∑ j ∈ Finset.range N, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2) = ENNReal.ofReal (∑ j ∈ F, ‖⟪g j q, e i⟫_ℂ‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_; by_cases hj : boost A⁻¹ q ∈ S j
        · rw [Set.indicator_of_mem hj, if_pos hj, one_mul, ← inner_conj_symm, norm_conj, lp.inner_single_left]; simp
        · rw [Set.indicator_of_notMem hj, if_neg hj, zero_mul]
      rw [hsum_eq]; exact ENNReal.ofReal_le_one.mpr hbes
    have hcol (j : ℕ) : (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) =
        ∑' i : ℕ, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2)) := by
      by_cases hj : boost A⁻¹ q ∈ S j
      · rw [Set.indicator_of_mem hj]; simp_rw [one_mul]
        have hgj : ‖g j q‖ ^ 2 = 1 := by have h := congr_arg Complex.re (horth j j); simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, true_and, hj, ↓reduceIte] at h; exact h
        conv_lhs => rw [← ENNReal.ofReal_one, ← hgj, l2Seq_norm_sq_eq_tsum (g j q)]
        exact tsum_congr fun i => by by_cases hi : q ∈ S i <;> [simp [Set.indicator_of_mem hi]; simp [Set.indicator_of_notMem hi, hsupp j i hi]]
      · rw [Set.indicator_of_notMem hj]; simp
    calc multFn S (boost A⁻¹ q) = ∑' j, ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2)) := tsum_congr hcol
      _ = ∑' i, ∑' j, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q * ((S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2)) := ENNReal.tsum_comm
      _ = ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q * ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) (boost A⁻¹ q) * ENNReal.ofReal (‖(g j q) i‖ ^ 2) := tsum_congr fun i => ENNReal.tsum_mul_left
      _ ≤ ∑' i, (S i).indicator (fun _ => (1 : ℝ≥0∞)) q * 1 := ENNReal.tsum_le_tsum fun i => by gcongr; exact hrow i
      _ = multFn S q := tsum_congr fun i => mul_one _
  intro A; filter_upwards [hle A, (hboost_mp A⁻¹).quasiMeasurePreserving.ae (hle A⁻¹)] with q h1 h2
  have h2' : multFn S (boost A⁻¹⁻¹ (boost A⁻¹ q)) ≤ multFn S (boost A⁻¹ q) := h2; rw [inv_inv, hboost_invL A q] at h2'; exact le_antisymm h1 h2'

/-- **Constant-Multiplicity `ℓ²`-Embedding:** Any nontrivial separable orbit-concentrated covariant
system on an ergodic Lorentz orbit embeds isometrically into `Lp L2Seq 2 μ` with measurable
coordinate supports `S n` whose multiplicity function `multFn S` equals a single nonzero constant
`d : ℕ∞` almost everywhere. -/
theorem exists_const_mult_embedding [SeparableSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {orbit : Set Momentum} (horb_m : MeasurableSet orbit) (horb : P.E orbit = 1)
    {μ : Measure (Fin 3 → ℝ)} [SigmaFinite μ]
    {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart)
    (hinv : ∀ q, spatialProj (chart q) = q) (hright : ∀ p ∈ orbit, chart (spatialProj p) = p)
    {boost : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hboost_mp : ∀ A, MeasurePreserving (boost A) μ μ)
    (hboost_invL : ∀ A q, boost A (boost A⁻¹ q) = q) (hboost_invR : ∀ A q, boost A⁻¹ (boost A q) = q)
    (hchart_cov : ∀ A, ∀ᵐ q ∂μ, chart (boost A⁻¹ q) = sl2Act A⁻¹ (chart q))
    {D : ℕ → Set (Fin 3 → ℝ)} (hDm : ∀ n, MeasurableSet (D n)) (hDd : Pairwise (Disjoint on D))
    (hDfin : ∀ n, μ (D n) < ∞) (hDae : ∀ᵐ q ∂μ, ∃ n, q ∈ D n)
    (hac : ∀ ψ : H, P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map chart μ)
    (herg : ∀ E : Set (Fin 3 → ℝ), MeasurableSet E → (∀ A : SL2C, μ (symmDiff E (boost A '' E)) = 0) → μ E = 0 ∨ μ Eᶜ = 0) :
    ∃ (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n)) (d : ℕ∞) (_ : d ≠ 0)
      (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ) (W₀_inv : Lp L2Seq 2 μ →L[ℂ] H),
      (∀ᵐ q ∂μ, multFn S q = (d : ℝ≥0∞)) ∧ (∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) ∧
      (∀ ψ, W₀_inv (W₀ ψ) = ψ) ∧
      (∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s = indMulOp (E := L2Seq) μ (chart ⁻¹' s) ∘L W₀.toContinuousLinearMap) := by
  classical
  obtain ⟨S, hSm, W₀, W₀_inv, hWW, hW_inv, hW_P⟩ := exists_variable_rank_embedding P horb_m horb hchart hinv hright hac
  have hmult_inv := multFn_boost_ae_eq P hchart hinv hboost_mp hboost_invL hboost_invR hchart_cov hDm hDd hDfin hDae hSm W₀ W₀_inv hWW hW_inv hW_P
  have hlevel (n : ℕ) : μ {q | multFn S q ≤ (n : ℝ≥0∞)} = 0 ∨ μ {q | multFn S q ≤ (n : ℝ≥0∞)}ᶜ = 0 := by
    let E := {q : Fin 3 → ℝ | multFn S q ≤ (n : ℝ≥0∞)}
    refine herg E (measurableSet_le (measurable_multFn hSm) measurable_const) fun A => ?_
    rw [congr_fun (Set.image_eq_preimage_of_inverse (hboost_invR A) (hboost_invL A)) E, Set.symmDiff_def]
    have hae : ∀ᵐ q ∂μ, q ∈ E ↔ boost A⁻¹ q ∈ E := (hmult_inv A).mono fun q h1 => by change multFn S q ≤ _ ↔ multFn S (boost A⁻¹ q) ≤ _; rw [h1]
    refine measure_mono_null (fun q hq => ?_) (ae_iff.mp hae)
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact fun hiff => h2 (hiff.mp h1); exact fun hiff => h2 (hiff.mpr h1)]
  have hnot0 : μ {q | multFn S q ≤ (0 : ℝ≥0∞)}ᶜ ≠ 0 := fun h0 => by
    have hae0 : ∀ᵐ q ∂μ, ∀ n, q ∉ S n := (ae_iff.mpr (show μ {q | ¬multFn S q ≤ 0} = 0 from h0)).mono fun q hq n hqn =>
      absurd (((Set.indicator_of_mem hqn (fun _ => (1 : ℝ≥0∞))).symm.trans_le (ENNReal.le_tsum n)).trans hq) (by norm_num)
    obtain ⟨ψ, hψ⟩ := exists_ne (0 : H)
    have hW0 : W₀ ψ = 0 := by
      rw [show W₀ ψ = projSupportOp S hSm (W₀ ψ) by rw [← hWW, hW_inv]]
      refine Lp.ext ?_; filter_upwards [projSupportOp_coeFn S hSm (W₀ ψ), hae0, Lp.coeFn_zero L2Seq 2 μ] with q h1 h2 h3
      rw [h3, Pi.zero_apply]; exact lp.ext (funext fun n => by rw [h1 n, if_neg (h2 n)]; rfl)
    exact hψ (W₀.injective (hW0.trans (map_zero W₀).symm))
  have hd_ex : ∃ d : ℕ∞, d ≠ 0 ∧ ∀ᵐ q ∂μ, multFn S q = (d : ℝ≥0∞) := by
    by_cases hfin : ∃ n : ℕ, μ {q | multFn S q ≤ (n : ℝ≥0∞)}ᶜ = 0
    · let n₀ := Nat.find hfin; have hn₀_c : μ {q | multFn S q ≤ (n₀ : ℝ≥0∞)}ᶜ = 0 := Nat.find_spec hfin
      have hn₀_pos : n₀ ≠ 0 := fun h0 => hnot0 (by simpa [h0] using hn₀_c)
      have hprev : μ {q | multFn S q ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞)} = 0 := (hlevel (n₀ - 1)).resolve_right (Nat.find_min hfin (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_pos) one_pos))
      refine ⟨(n₀ : ℕ∞), by exact_mod_cast hn₀_pos, ?_⟩
      filter_upwards [ae_iff.mpr (show μ {q | ¬multFn S q ≤ (n₀ : ℝ≥0∞)} = 0 from hn₀_c),
        ae_iff.mpr (by convert hprev using 2; ext q; simp : μ {q | ¬¬multFn S q ≤ ((n₀ - 1 : ℕ) : ℝ≥0∞)} = 0)] with q hle hgt
      have hfinq : ({n | q ∈ S n}).Finite := by by_contra hinf; rw [(multFn_eq_top_iff S q).mpr hinf] at hle; exact absurd hle (by simp)
      have hcard := (multFn_eq_fin_iff S q hfinq.toFinset.card).mpr ⟨hfinq, rfl⟩; rw [hcard] at hle hgt ⊢; norm_cast at hle hgt ⊢; omega
    · push Not at hfin; refine ⟨⊤, by simp, ?_⟩
      have hall : ∀ n : ℕ, ∀ᵐ q ∂μ, (n : ℝ≥0∞) < multFn S q := fun n => ae_iff.mpr (by simpa only [not_lt] using (hlevel n).resolve_right (hfin n))
      filter_upwards [ae_all_iff.mpr hall] with q hq
      refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun c hc => ?_); obtain ⟨k, hk⟩ := exists_nat_gt c.toReal
      exact (by rw [← ENNReal.ofReal_toReal hc.ne, ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hk.le : c ≤ (k : ℝ≥0∞)).trans (hq k).le
  obtain ⟨d, hd, hmult⟩ := hd_ex; exact ⟨S, hSm, d, hd, W₀, W₀_inv, hmult, hWW, hW_inv, hW_P⟩

end Embedding

end
end EverythingIsALie.Spacetime.Wigner