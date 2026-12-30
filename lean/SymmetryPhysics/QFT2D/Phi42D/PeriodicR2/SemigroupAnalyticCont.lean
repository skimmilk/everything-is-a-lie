/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SemigroupAnalyticKernels
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Holomorphic Analytic Continuation of Self-Adjoint Contraction Semigroups

Given any strongly continuous self-adjoint contraction semigroup `T_t` (`t ≥ 0`) on a complex
Hilbert space `E`, uses the continuous functional calculus on `T_1` in the `C⋆`-algebra
`E →L[ℂ] E` to prove `spectrum ℂ (T_1) ⊆ [0, 1]`, `Function.Injective T_1`, and `DenseRange T_1`,
and constructs:

1. **Holomorphic Contraction Semigroup (`holOp`):** `T_z = cfc (x ↦ x^z) T_1` on
   `{z : ℂ | 0 < z.re}`, norm-holomorphic (`holOp_hasDerivAt`, `holOp_differentiableOn`),
   contractive (`‖T_z‖ ≤ 1`), multiplicative (`T_{z₁ + z₂} = T_{z₁} ∘ T_{z₂}`), adjoint-covariant
   (`T_z† = T_{star z}`), and agreeing identically with `T_t` on `(0, ∞)`.
2. **Strongly Continuous Boundary Unitary Group (`unitaryOp`):** `e^{-i t H} : E ≃ₗᵢ[ℂ] E` on
   `ℝ`, obtained by unique isometric extension of `T_1 v ↦ T_{1 + i t} v` from dense `Range T_1`.
3. **Closed Right Half-Plane Extension (`closedOp`):** `T_z = T_{Re z} ∘ e^{-i Im(z) H}` on
   `{z : ℂ | 0 ≤ z.re}`, strongly continuous up to the imaginary axis, with boundary-value limits
   and transfer of vacuum invariance and commuting symmetries via the 1D identity theorem.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real InnerProductSpace Topology
open Filter Topology Complex

noncomputable section

/-- A strongly continuous self-adjoint contraction semigroup `T_t` (`t ≥ 0`) on a complex Hilbert
space `E`. -/
structure SelfAdjointContractionSemigroup (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] where
  op : ∀ t : ℝ, 0 ≤ t → E →L[ℂ] E
  op_zero : op 0 le_rfl = 1
  op_add : ∀ {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t),
    op (s + t) (add_nonneg hs ht) = (op s hs).comp (op t ht)
  op_selfAdjoint : ∀ {t : ℝ} (ht : 0 ≤ t), IsSelfAdjoint (op t ht)
  op_norm_le : ∀ {t : ℝ} (ht : 0 ≤ t), ‖op t ht‖ ≤ 1
  op_strongContinuous : ∀ u : E, Continuous (fun t : {t : ℝ // 0 ≤ t} => op t.1 t.2 u)

namespace SelfAdjointContractionSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (S : SelfAdjointContractionSemigroup E)

/-- Unit-time semigroup operator `A = T_1`. -/
def genOp : E →L[ℂ] E := S.op 1 zero_le_one

lemma op_congr {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s = t) : S.op s hs = S.op t ht := by
  subst h; rfl

lemma op_eq_sq_half {t : ℝ} (ht : 0 ≤ t) :
    S.op t ht = S.op (t / 2) (by positivity) * S.op (t / 2) (by positivity) :=
  (S.op_congr ht (by positivity) (add_halves t).symm).trans (S.op_add (by positivity) (by positivity))

omit [CompleteSpace E] in
private lemma norm_sq_eq_inner_re (u : E) : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := by
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

lemma spectrum_op_subset_Icc {t : ℝ} (ht : 0 ≤ t) :
    ∀ w ∈ spectrum ℂ (S.op t ht), 0 ≤ w.re ∧ w.re ≤ 1 ∧ w.im = 0 := by
  intro w hw
  obtain _ | _ := subsingleton_or_nontrivial E
  · exfalso; exact hw (isUnit_of_subsingleton _)
  let C := S.op (t / 2) (by positivity)
  have hC_sa : IsSelfAdjoint C := S.op_selfAdjoint (by positivity)
  have hC_norm : IsStarNormal C := hC_sa.isStarNormal
  have hsq : S.op t ht = cfc (fun u : ℂ => u ^ 2) C := by
    rw [S.op_eq_sq_half ht, cfc_pow_id (R := ℂ) C 2 (ha := hC_norm), sq]
  rw [hsq, cfc_map_spectrum (ha := hC_norm) (hf := (continuous_pow 2).continuousOn)] at hw
  rcases hw with ⟨μ, hμ, rfl⟩
  obtain ⟨r, -, hr⟩ := hC_sa.spectrumRestricts.algebraMap_image.symm ▸ hμ
  have hμ_im : μ.im = 0 := by rw [← hr]; simp
  have hre_sq : (μ ^ 2).re = μ.re ^ 2 := by simp [sq, hμ_im]
  have him_sq : (μ ^ 2).im = 0 := by simp [sq, hμ_im]
  have hmem : μ ^ 2 ∈ spectrum ℂ (S.op t ht) := by
    rw [hsq, cfc_map_spectrum (ha := hC_norm) (hf := (continuous_pow 2).continuousOn)]; exact ⟨μ, hμ, rfl⟩
  have hnorm : ‖μ ^ 2‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hmem).trans (S.op_norm_le ht)
  exact ⟨by rw [hre_sq]; exact sq_nonneg _, (Complex.re_le_norm _).trans hnorm, him_sq⟩

lemma genOp_injective : Function.Injective S.genOp := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hpow : ∀ n : ℕ, S.op ((1 / 2 : ℝ) ^ n) (by positivity) u = 0 := by
    intro n; induction n with
    | zero => simpa [genOp] using hu
    | succ n ih =>
      have hhalf : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by ring
      have hsq : ‖S.op ((1 / 2 : ℝ) ^ (n + 1)) (by positivity) u‖ ^ 2 = 0 := by
        rw [norm_sq_eq_inner_re, ← (S.op ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)).adjoint_inner_right,
          (S.op_selfAdjoint (by positivity)).adjoint_eq, ← ContinuousLinearMap.comp_apply,
          ← S.op_add (by positivity) (by positivity), S.op_congr _ (by positivity) hhalf, ih,
          inner_zero_right, Complex.zero_re]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have htend : Tendsto (fun n : ℕ => (⟨(1 / 2 : ℝ) ^ n, by positivity⟩ : {t : ℝ // 0 ≤ t}))
      atTop (𝓝 ⟨0, le_rfl⟩) :=
    tendsto_subtype_rng.mpr (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hlim := ((S.op_strongContinuous u).tendsto ⟨0, le_rfl⟩).comp htend
  have h0 : S.op 0 le_rfl u = u := by rw [S.op_zero]; rfl
  rw [h0] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hpow n).symm)

lemma genOp_denseRange : DenseRange S.genOp := by
  have hker : S.genOp.ker = ⊥ := LinearMap.ker_eq_bot.mpr S.genOp_injective
  have hadj : S.genOp.adjoint = S.genOp := (S.op_selfAdjoint zero_le_one).adjoint_eq
  have horth : S.genOp.rangeᗮ = ⊥ := by rw [S.genOp.orthogonal_range, hadj, hker]
  have hcl : S.genOp.range.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  intro u; have hmem : u ∈ (S.genOp.range.topologicalClosure : Set E) := by rw [hcl]; trivial
  exact hmem

lemma genOp_sq_denseRange : DenseRange (S.genOp.comp S.genOp) :=
  S.genOp_denseRange.comp S.genOp_denseRange S.genOp.continuous

/-- Holomorphic contraction semigroup `T_z = cfc (x ↦ x^z) T_1` on `{z : ℂ | 0 < z.re}`. -/
def holOp (z : ℂ) : E →L[ℂ] E := cfc (cpowSpec z) S.genOp

theorem holOp_norm_le {z : ℂ} (hz : 0 < z.re) : ‖S.holOp z‖ ≤ 1 :=
  norm_cfc_le zero_le_one fun w hw => norm_cpowSpec_le_one hz (S.spectrum_op_subset_Icc zero_le_one w hw).2.1

theorem holOp_add {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    S.holOp (z₁ + z₂) = (S.holOp z₁).comp (S.holOp z₂) := by
  change cfc (cpowSpec (z₁ + z₂)) S.genOp = cfc (cpowSpec z₁) S.genOp * cfc (cpowSpec z₂) S.genOp
  rw [← cfc_mul (cpowSpec z₁) (cpowSpec z₂) S.genOp
    (continuous_cpowSpec hz₁).continuousOn (continuous_cpowSpec hz₂).continuousOn]
  exact cfc_congr fun w _ => cpowSpec_add z₁ z₂ w

theorem holOp_adjoint {z : ℂ} (_hz : 0 < z.re) :
    (S.holOp z).adjoint = S.holOp (star z) := by
  change star (cfc (cpowSpec z) S.genOp) = cfc (cpowSpec (star z)) S.genOp
  rw [← cfc_star (cpowSpec z) S.genOp]
  exact cfc_congr fun w _ => cpowSpec_star z w

theorem holOp_one : S.holOp 1 = S.genOp := by
  have hnorm : IsStarNormal S.genOp := (S.op_selfAdjoint zero_le_one).isStarNormal
  unfold holOp
  calc cfc (cpowSpec 1) S.genOp = cfc (id : ℂ → ℂ) S.genOp :=
        cfc_congr fun w hw => cpowSpec_one_eq (S.spectrum_op_subset_Icc zero_le_one w hw).1
          (S.spectrum_op_subset_Icc zero_le_one w hw).2.2
    _ = S.genOp := cfc_id ℂ S.genOp (ha := hnorm)

private lemma holOp_inv_two_pow (k : ℕ) :
    S.holOp (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) = S.op ((1 / 2 : ℝ) ^ k) (by positivity) := by
  induction k with
  | zero => simpa [genOp] using S.holOp_one
  | succ k ih =>
    let B := S.op ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
    have hB_norm : IsStarNormal B := (S.op_selfAdjoint (by positivity)).isStarNormal
    have hA_norm : IsStarNormal S.genOp := (S.op_selfAdjoint zero_le_one).isStarNormal
    have hhalf : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by ring
    have hsq : S.op ((1 / 2 : ℝ) ^ k) (by positivity) = cfc (fun u : ℂ => u ^ 2) B := by
      rw [cfc_pow_id (R := ℂ) B 2 (ha := hB_norm), sq]
      exact (S.op_congr _ (by positivity) hhalf.symm).trans (S.op_add (by positivity) (by positivity))
    have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hcomp_eq : S.holOp (((1 / 2 : ℝ) ^ (k + 1) : ℝ) : ℂ) =
        cfc (cpowSpec ((1 / 2 : ℝ) : ℂ)) (S.holOp (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) := by
      unfold holOp
      rw [← cfc_comp (cpowSpec ((1 / 2 : ℝ) : ℂ)) (cpowSpec (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)) S.genOp
        (ha := hA_norm) (continuous_cpowSpec (by rw [Complex.ofReal_re]; positivity)).continuousOn
        (continuous_cpowSpec (by rw [Complex.ofReal_re]; exact hk_pos)).continuousOn]
      refine cfc_congr fun w hw => ?_
      dsimp only [Function.comp_apply]
      rcases eq_or_lt_of_le (S.spectrum_op_subset_Icc zero_le_one w hw).1 with h0 | hpos
      · simp [cpowSpec, ← h0]
      · have hval : cpowSpec (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) w = ((w.re ^ ((1 / 2 : ℝ) ^ k) : ℝ) : ℂ) := by
          rw [cpowSpec, if_pos hpos, ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hpos]
        rw [cpowSpec, if_pos hpos, hval, cpowSpec,
          if_pos (by rw [Complex.ofReal_re]; exact Real.rpow_pos_of_pos hpos _),
          Complex.ofReal_re, Real.log_rpow hpos]
        congr 1; push_cast; ring
    rw [hcomp_eq, ih, hsq,
      ← cfc_comp (cpowSpec ((1 / 2 : ℝ) : ℂ)) (fun u : ℂ => u ^ 2) B (ha := hB_norm)
        (continuous_cpowSpec (by rw [Complex.ofReal_re]; positivity)).continuousOn (continuous_pow 2).continuousOn]
    calc cfc (cpowSpec ((1 / 2 : ℝ) : ℂ) ∘ fun u : ℂ => u ^ 2) B
        = cfc (id : ℂ → ℂ) B := cfc_congr fun w hw =>
            cpowSpec_half_sq (S.spectrum_op_subset_Icc (by positivity) w hw).1
              (S.spectrum_op_subset_Icc (by positivity) w hw).2.2
      _ = B := cfc_id ℂ B (ha := hB_norm)

private lemma holOp_dyadic (m k : ℕ) (hm : 0 < m) :
    S.holOp (((m : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) = S.op ((m : ℝ) * (1 / 2 : ℝ) ^ k) (by positivity) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using S.holOp_inv_two_pow k
    · have haddR : ((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k = (n : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := by
        push_cast; ring
      have haddC : ((((n + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) =
          (((n : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) + (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) := by exact_mod_cast haddR
      rw [haddC, S.holOp_add (by rw [Complex.ofReal_re]; positivity) (by rw [Complex.ofReal_re]; positivity),
        ih hn, S.holOp_inv_two_pow k, ← S.op_add (by positivity) (by positivity)]
      exact S.op_congr _ (by positivity) haddR.symm

/-- `z ↦ S.holOp z` is norm-holomorphic (`HasDerivAt`) on `{z : ℂ | 0 < z.re}`. -/
theorem holOp_hasDerivAt {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt S.holOp (cfc (cpowDerivSpec z₀) S.genOp) z₀ := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  let δ : ℝ := z₀.re / 2; have hδ : 0 < δ := half_pos hz₀
  let K : ℝ := 2 / δ ^ 2; have hK : 0 < K := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ (lt_min hδ (div_pos hc hK))) fun z hz => ?_
  have hdist : ‖z - z₀‖ < min δ (c / K) := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hdist_δ : ‖z - z₀‖ ≤ z₀.re / 2 := hdist.le.trans (min_le_left _ _)
  have hz_pos : 0 < z.re := by
    have hre : |z.re - z₀.re| ≤ ‖z - z₀‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    linarith [(abs_le.mp hre).1, hdist_δ]
  have hrew : S.holOp z - S.holOp z₀ - (z - z₀) • cfc (cpowDerivSpec z₀) S.genOp =
      cfc (fun w : ℂ => cpowSpec z w - cpowSpec z₀ w - (z - z₀) * cpowDerivSpec z₀ w) S.genOp := by
    unfold holOp
    rw [← cfc_smul (z - z₀) (cpowDerivSpec z₀) S.genOp (continuous_cpowDerivSpec hz₀).continuousOn,
      ← cfc_sub (cpowSpec z) (cpowSpec z₀) S.genOp (continuous_cpowSpec hz_pos).continuousOn
        (continuous_cpowSpec hz₀).continuousOn,
      ← cfc_sub (fun w => cpowSpec z w - cpowSpec z₀ w) (fun w => (z - z₀) • cpowDerivSpec z₀ w) S.genOp
        ((continuous_cpowSpec hz_pos).sub (continuous_cpowSpec hz₀)).continuousOn
        ((continuous_cpowDerivSpec hz₀).const_smul (z - z₀)).continuousOn]
    rfl
  rw [hrew]
  have hle : ‖cfc (fun w : ℂ => cpowSpec z w - cpowSpec z₀ w - (z - z₀) * cpowDerivSpec z₀ w) S.genOp‖ ≤
      K * ‖z - z₀‖ ^ 2 :=
    norm_cfc_le (by positivity) fun w hw =>
      cpowSpec_taylor_bound hz₀ hdist_δ (S.spectrum_op_subset_Icc zero_le_one w hw).2.1
  calc _ ≤ K * ‖z - z₀‖ ^ 2 := hle
    _ = (K * ‖z - z₀‖) * ‖z - z₀‖ := by ring
    _ ≤ c * ‖z - z₀‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (hdist.le.trans (min_le_right _ _)) hK.le).trans_eq
          (mul_div_cancel₀ c hK.ne')) (norm_nonneg _)

/-- `S.holOp` is holomorphic on the open right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem holOp_differentiableOn : DifferentiableOn ℂ S.holOp {z : ℂ | 0 < z.re} :=
  fun _ hz => (S.holOp_hasDerivAt hz).differentiableAt.differentiableWithinAt

/-- `S.holOp` agrees with `S.op t ht` on the entire positive real axis `t > 0`. -/
theorem holOp_ofReal {t : ℝ} (ht : 0 < t) : S.holOp (t : ℂ) = S.op t ht.le := by
  obtain ⟨m, hm, hq_tend⟩ := exists_dyadic_tendsto ht
  have hq_nn : ∀ k : ℕ, 0 ≤ (m k : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by positivity
  have hq_sub : Tendsto (fun k : ℕ => (⟨(m k : ℝ) * (1 / 2 : ℝ) ^ k, hq_nn k⟩ : {r : ℝ // 0 ≤ r}))
      atTop (𝓝 ⟨t, ht.le⟩) := tendsto_subtype_rng.mpr hq_tend
  have hhol_op : Tendsto (fun k : ℕ => S.holOp (((m k : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ))
      atTop (𝓝 (S.holOp (t : ℂ))) :=
    (S.holOp_hasDerivAt (z₀ := (t : ℂ)) (by simpa using ht)).continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.tendsto t).comp hq_tend)
  ext u
  have h1 : Tendsto (fun k : ℕ => S.holOp (((m k : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) u)
      atTop (𝓝 (S.holOp (t : ℂ) u)) :=
    ((ContinuousLinearMap.apply ℂ E u).continuous.tendsto (S.holOp (t : ℂ))).comp hhol_op
  have h2 : Tendsto (fun k : ℕ => S.op ((m k : ℝ) * (1 / 2 : ℝ) ^ k) (hq_nn k) u)
      atTop (𝓝 (S.op t ht.le u)) :=
    ((S.op_strongContinuous u).tendsto ⟨t, ht.le⟩).comp hq_sub
  have heq : ∀ k : ℕ, S.holOp (((m k : ℝ) * (1 / 2 : ℝ) ^ k : ℝ) : ℂ) u =
      S.op ((m k : ℝ) * (1 / 2 : ℝ) ^ k) (hq_nn k) u := fun k =>
    congrArg (fun L : E →L[ℂ] E => L u) (S.holOp_dyadic (m k) k (hm k))
  exact tendsto_nhds_unique (h1.congr heq) h2

/-! ### Boundary Unitary Group `e^{-i t H}` and Closed Right Half-Plane Extension -/

private lemma holOp_one_add_mul_I_norm (t : ℝ) (v : E) :
    ‖S.holOp (1 + Complex.I * (t : ℂ)) v‖ = ‖S.genOp v‖ := by
  have hpos1 : 0 < (1 + Complex.I * (t : ℂ)).re := by simp
  have hpos2 : 0 < (1 - Complex.I * (t : ℂ)).re := by simp
  have hadj : S.genOp.adjoint = S.genOp := (S.op_selfAdjoint zero_le_one).adjoint_eq
  have hsq : ‖S.holOp (1 + Complex.I * (t : ℂ)) v‖ ^ 2 = ‖S.genOp v‖ ^ 2 := by
    rw [norm_sq_eq_inner_re, norm_sq_eq_inner_re,
      ← (S.holOp (1 + Complex.I * (t : ℂ))).adjoint_inner_right,
      ← S.genOp.adjoint_inner_right, S.holOp_adjoint hpos1, hadj]
    have hstar : star (1 + Complex.I * (t : ℂ)) = 1 - Complex.I * (t : ℂ) := by simp [sub_eq_add_neg]
    rw [hstar, ← ContinuousLinearMap.comp_apply, ← S.holOp_add hpos2 hpos1,
      show (1 - Complex.I * (t : ℂ)) + (1 + Complex.I * (t : ℂ)) = (1 : ℂ) + 1 by ring,
      S.holOp_add (by simp) (by simp), S.holOp_one, ContinuousLinearMap.comp_apply]
  nlinarith [norm_nonneg (S.holOp (1 + Complex.I * (t : ℂ)) v), norm_nonneg (S.genOp v)]

private def unitaryPre (t : ℝ) : S.genOp.range →ₗᵢ[ℂ] E where
  toLinearMap :=
    { toFun := fun x => S.holOp (1 + Complex.I * (t : ℂ)) x.2.choose
      map_add' := fun x y => by
        have hx : S.genOp x.2.choose = x.1 := x.2.choose_spec
        have hy : S.genOp y.2.choose = y.1 := y.2.choose_spec
        have hxy : S.genOp (x + y).2.choose = (x + y).1 := (x + y).2.choose_spec
        have h1 : S.genOp (x.2.choose + y.2.choose) = S.genOp (x + y).2.choose := by
          rw [map_add, hx, hy, hxy]; rfl
        rw [← map_add, S.genOp_injective h1]
      map_smul' := fun c x => by
        have hx : S.genOp x.2.choose = x.1 := x.2.choose_spec
        have hcx : S.genOp (c • x).2.choose = (c • x).1 := (c • x).2.choose_spec
        have h1 : S.genOp (c • x.2.choose) = S.genOp (c • x).2.choose := by
          rw [map_smul, hx, hcx]; rfl
        simp only [RingHom.id_apply]; rw [← map_smul, S.genOp_injective h1] }
  norm_map' := fun x => by
    change ‖S.holOp (1 + Complex.I * (t : ℂ)) x.2.choose‖ = ‖(x : E)‖
    have hx : S.genOp x.2.choose = x.1 := x.2.choose_spec
    rw [S.holOp_one_add_mul_I_norm t x.2.choose, hx]

/-- Boundary Minkowski time-evolution CLM `e^{-i t H}` constructed as the unique isometric
extension of `T_1 v ↦ T_{1 + i t} v` from the dense range of `T_1`. -/
def unitaryCLM (t : ℝ) : E →L[ℂ] E :=
  (S.unitaryPre t).toContinuousLinearMap.extend S.genOp.range.subtypeL

theorem unitaryCLM_apply_genOp (t : ℝ) (v : E) :
    S.unitaryCLM t (S.genOp v) = S.holOp (1 + Complex.I * (t : ℂ)) v := by
  let x : S.genOp.range := ⟨S.genOp v, v, rfl⟩
  have hdense : DenseRange (S.genOp.range.subtypeL : S.genOp.range →L[ℂ] E) := by
    intro u
    have hmem := S.genOp_denseRange u
    rw [show Set.range (S.genOp.range.subtypeL : S.genOp.range → E) = Set.range S.genOp by
      ext y; exact ⟨fun ⟨z, hz⟩ => by rw [← hz]; exact z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩]
    exact hmem
  have hiso : IsUniformInducing (S.genOp.range.subtypeL : S.genOp.range →L[ℂ] E) :=
    isometry_subtype_coe.isUniformInducing
  have hext := (S.unitaryPre t).toContinuousLinearMap.extend_eq hdense hiso x
  have hchoose : x.2.choose = v := S.genOp_injective x.2.choose_spec
  change S.unitaryCLM t (S.genOp.range.subtypeL x) = _
  rw [unitaryCLM, hext]; change S.holOp (1 + Complex.I * (t : ℂ)) x.2.choose = _; rw [hchoose]

theorem unitaryCLM_norm (t : ℝ) (u : E) : ‖S.unitaryCLM t u‖ = ‖u‖ := by
  refine S.genOp_denseRange.induction_on u
    (isClosed_eq (S.unitaryCLM t).continuous.norm continuous_norm) fun v => ?_
  rw [S.unitaryCLM_apply_genOp, S.holOp_one_add_mul_I_norm]

theorem unitaryCLM_zero : S.unitaryCLM 0 = 1 := by
  ext u
  refine S.genOp_denseRange.induction_on u
    (isClosed_eq (S.unitaryCLM 0).continuous continuous_id) fun v => ?_
  rw [S.unitaryCLM_apply_genOp]; simp [S.holOp_one]

theorem unitaryCLM_add (s t : ℝ) :
    S.unitaryCLM (s + t) = (S.unitaryCLM s).comp (S.unitaryCLM t) := by
  ext u
  refine S.genOp_sq_denseRange.induction_on u
    (isClosed_eq (S.unitaryCLM (s + t)).continuous
      ((S.unitaryCLM s).comp (S.unitaryCLM t)).continuous) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [S.unitaryCLM_apply_genOp t (S.genOp v), S.unitaryCLM_apply_genOp (s + t) (S.genOp v)]
  have hcomm : S.holOp (1 + Complex.I * (t : ℂ)) (S.genOp v) =
      S.genOp (S.holOp (1 + Complex.I * (t : ℂ)) v) := by
    rw [← S.holOp_one, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← S.holOp_add (by simp) (by simp), ← S.holOp_add (by simp) (by simp), add_comm]
  rw [hcomm, S.unitaryCLM_apply_genOp s _, ← S.holOp_one, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, ← S.holOp_add (by simp) (by simp),
    ← S.holOp_add (by simp) (by simp)]
  exact congrArg (fun z : ℂ => S.holOp z v) (by push_cast; ring)

/-- Boundary Minkowski time-evolution unitary equivalence `e^{-i t H} : E ≃ₗᵢ[ℂ] E`. -/
def unitaryOp (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toLinearEquiv :=
    { toLinearMap := (S.unitaryCLM t).toLinearMap
      invFun := S.unitaryCLM (-t)
      left_inv := fun u => by
        change S.unitaryCLM (-t) (S.unitaryCLM t u) = u
        rw [← ContinuousLinearMap.comp_apply, ← S.unitaryCLM_add, neg_add_cancel, S.unitaryCLM_zero]; rfl
      right_inv := fun u => by
        change S.unitaryCLM t (S.unitaryCLM (-t) u) = u
        rw [← ContinuousLinearMap.comp_apply, ← S.unitaryCLM_add, add_neg_cancel, S.unitaryCLM_zero]; rfl }
  norm_map' := S.unitaryCLM_norm t

@[simp] theorem unitaryOp_apply (t : ℝ) (u : E) : S.unitaryOp t u = S.unitaryCLM t u := rfl
theorem unitaryOp_zero (u : E) : S.unitaryOp 0 u = u := by rw [unitaryOp_apply, S.unitaryCLM_zero]; rfl
theorem unitaryOp_add (s t : ℝ) (u : E) : S.unitaryOp (s + t) u = S.unitaryOp s (S.unitaryOp t u) := by
  simp only [unitaryOp_apply, S.unitaryCLM_add, ContinuousLinearMap.comp_apply]

theorem unitaryCLM_adjoint (t : ℝ) : (S.unitaryCLM t).adjoint = S.unitaryCLM (-t) := by
  ext u; refine ext_inner_right ℂ fun v => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hiso := (S.unitaryOp t).inner_map_map (S.unitaryCLM (-t) u) v
  rw [unitaryOp_apply, unitaryOp_apply, ← ContinuousLinearMap.comp_apply,
    ← S.unitaryCLM_add, add_neg_cancel, S.unitaryCLM_zero] at hiso
  simpa using hiso

theorem unitaryOp_strongContinuous (u : E) : Continuous (fun t : ℝ => S.unitaryOp t u) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨v, hv⟩ := Metric.mem_closure_range_iff.mp (S.genOp_denseRange u) (ε / 3) (by positivity)
  have hcont_v : Continuous (fun t : ℝ => S.unitaryCLM t (S.genOp v)) := by
    have heq : (fun t : ℝ => S.unitaryCLM t (S.genOp v)) =
        fun t : ℝ => S.holOp (1 + Complex.I * (t : ℂ)) v := funext fun t => S.unitaryCLM_apply_genOp t v
    rw [heq]; refine continuous_iff_continuousAt.mpr fun t => ?_
    have h1 : ContinuousAt (fun z : ℂ => S.holOp z v) (1 + Complex.I * (t : ℂ)) :=
      (S.holOp_hasDerivAt (by simp)).continuousAt.clm_apply continuousAt_const
    have h2 : Continuous (fun r : ℝ => (1 : ℂ) + Complex.I * (r : ℂ)) :=
      continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
    exact h1.comp (f := fun r : ℝ => (1 : ℂ) + Complex.I * (r : ℂ)) h2.continuousAt
  obtain ⟨δ, hδ, hδ_v⟩ := Metric.continuousAt_iff.mp (hcont_v.continuousAt (x := t₀)) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  rw [unitaryOp_apply, unitaryOp_apply]
  have htri1 : dist (S.unitaryCLM t u) (S.unitaryCLM t (S.genOp v)) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub, S.unitaryCLM_norm, ← dist_eq_norm]; exact hv
  have htri3 : dist (S.unitaryCLM t₀ (S.genOp v)) (S.unitaryCLM t₀ u) < ε / 3 := by
    rw [dist_comm, dist_eq_norm, ← map_sub, S.unitaryCLM_norm, ← dist_eq_norm]; exact hv
  have htri2 := hδ_v ht
  linarith [dist_triangle (S.unitaryCLM t u) (S.unitaryCLM t (S.genOp v)) (S.unitaryCLM t₀ u),
    dist_triangle (S.unitaryCLM t (S.genOp v)) (S.unitaryCLM t₀ (S.genOp v)) (S.unitaryCLM t₀ u)]

theorem holOp_eq_op_comp_unitaryCLM {z : ℂ} (hz : 0 < z.re) :
    S.holOp z = (S.op z.re hz.le).comp (S.unitaryCLM z.im) := by
  ext u
  refine S.genOp_denseRange.induction_on u
    (isClosed_eq (S.holOp z).continuous ((S.op z.re hz.le).comp (S.unitaryCLM z.im)).continuous) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [S.unitaryCLM_apply_genOp z.im v, ← S.holOp_ofReal hz, ← S.holOp_one,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← S.holOp_add hz (by simp), ← S.holOp_add (by simp [hz]) (by simp)]
  exact congrArg (fun w : ℂ => S.holOp w v) (Complex.ext (by simp [add_comm]) (by simp))

theorem holOp_eq_unitaryCLM_comp_op {z : ℂ} (hz : 0 < z.re) :
    S.holOp z = (S.unitaryCLM z.im).comp (S.op z.re hz.le) := by
  ext u
  refine S.genOp_denseRange.induction_on u
    (isClosed_eq (S.holOp z).continuous ((S.unitaryCLM z.im).comp (S.op z.re hz.le)).continuous) fun v => ?_
  simp only [ContinuousLinearMap.comp_apply]
  have hcomm : S.op z.re hz.le (S.genOp v) = S.genOp (S.op z.re hz.le v) := by
    rw [← S.holOp_ofReal hz, ← S.holOp_one, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, ← S.holOp_add (by simp [hz]) (by simp),
      ← S.holOp_add (by simp) (by simp [hz]), add_comm]
  rw [hcomm, S.unitaryCLM_apply_genOp z.im _, ← S.holOp_ofReal hz, ← S.holOp_one,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← S.holOp_add hz (by simp), ← S.holOp_add (by simp) (by simp [hz])]
  exact congrArg (fun w : ℂ => S.holOp w v) (Complex.ext (by simp [add_comm]) (by simp))

/-- Strongly continuous closed right half-plane extension `T_z = T_{Re z} ∘ e^{-i Im(z) H}` on
`{z : ℂ | 0 ≤ z.re}`. -/
def closedOp (z : ℂ) (hz : 0 ≤ z.re) : E →L[ℂ] E :=
  (S.op z.re hz).comp (S.unitaryCLM z.im)

theorem closedOp_eq_holOp {z : ℂ} (hz : 0 < z.re) : S.closedOp z hz.le = S.holOp z :=
  (S.holOp_eq_op_comp_unitaryCLM hz).symm

theorem closedOp_ofReal {t : ℝ} (ht : 0 ≤ t) : S.closedOp (t : ℂ) (by simpa using ht) = S.op t ht := by
  ext u; simp [closedOp, S.unitaryCLM_zero]

theorem closedOp_mul_I (t : ℝ) : S.closedOp (Complex.I * (t : ℂ)) (by simp) = S.unitaryCLM t := by
  ext u; simp [closedOp, S.op_zero]

theorem closedOp_norm_le {z : ℂ} (hz : 0 ≤ z.re) : ‖S.closedOp z hz‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]; unfold closedOp; simp only [ContinuousLinearMap.comp_apply]
  calc ‖S.op z.re hz (S.unitaryCLM z.im u)‖
      ≤ ‖S.op z.re hz‖ * ‖S.unitaryCLM z.im u‖ := (S.op z.re hz).le_opNorm _
    _ ≤ 1 * ‖u‖ := by rw [S.unitaryCLM_norm]; exact mul_le_mul_of_nonneg_right (S.op_norm_le hz) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

theorem closedOp_strongContinuous (u : E) :
    Continuous (fun z : {z : ℂ // 0 ≤ z.re} => S.closedOp z.1 z.2 u) := by
  rw [continuous_iff_continuousAt]; intro z₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp
    ((S.unitaryOp_strongContinuous u).continuousAt (x := z₀.1.im)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp
    ((S.op_strongContinuous (S.unitaryCLM z₀.1.im u)).continuousAt (x := ⟨z₀.1.re, z₀.2⟩)) (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz => ?_⟩
  have hz_dist : ‖z.1 - z₀.1‖ < min δ₁ δ₂ := by simpa [Subtype.dist_eq, dist_eq_norm] using hz
  have him_lt : dist z.1.im z₀.1.im < δ₁ := by
    rw [Real.dist_eq]; exact ((Complex.abs_im_le_norm (z.1 - z₀.1)).trans_lt hz_dist).trans_le (min_le_left _ _)
  have hre_lt : dist (⟨z.1.re, z.2⟩ : {t : ℝ // 0 ≤ t}) ⟨z₀.1.re, z₀.2⟩ < δ₂ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact ((Complex.abs_re_le_norm (z.1 - z₀.1)).trans_lt hz_dist).trans_le (min_le_right _ _)
  unfold closedOp; simp only [ContinuousLinearMap.comp_apply]
  have hA : dist (S.op z.1.re z.2 (S.unitaryCLM z.1.im u))
      (S.op z.1.re z.2 (S.unitaryCLM z₀.1.im u)) < ε / 2 := by
    rw [dist_eq_norm, ← map_sub]
    calc ‖S.op z.1.re z.2 (S.unitaryCLM z.1.im u - S.unitaryCLM z₀.1.im u)‖
        ≤ ‖S.op z.1.re z.2‖ * ‖S.unitaryCLM z.1.im u - S.unitaryCLM z₀.1.im u‖ := (S.op z.1.re z.2).le_opNorm _
      _ ≤ 1 * ‖S.unitaryCLM z.1.im u - S.unitaryCLM z₀.1.im u‖ :=
          mul_le_mul_of_nonneg_right (S.op_norm_le z.2) (norm_nonneg _)
      _ = dist (S.unitaryOp z.1.im u) (S.unitaryOp z₀.1.im u) := by rw [one_mul, dist_eq_norm]; rfl
      _ < ε / 2 := h1 him_lt
  exact (dist_triangle _ _ _).trans_lt (by linarith [h2 hre_lt])

/-- Boundary-value convergence to Minkowski evolution `e^{-i t H}` as `z → i t` inside `{Re z > 0}`. -/
theorem holOp_tendsto_unitaryOp (t : ℝ) (u : E) :
    Tendsto (fun z : ℂ => S.holOp z u) (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
      (𝓝 (S.unitaryOp t u)) := by
  let f : {z : ℂ // 0 ≤ z.re} → E := fun z => S.closedOp z.1 z.2 u
  have hcont : ContinuousAt f ⟨Complex.I * (t : ℂ), by simp⟩ := (S.closedOp_strongContinuous u).continuousAt
  have hf_val : f ⟨Complex.I * (t : ℂ), by simp⟩ = S.unitaryOp t u := by dsimp [f]; rw [S.closedOp_mul_I]
  rw [← hf_val, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun z hz hdist => ?_⟩
  simpa [f, S.closedOp_eq_holOp hz] using hball (x := ⟨z, hz.le⟩) (by simpa [Subtype.dist_eq] using hdist)

/-- Radial boundary-value convergence `T_{σ + i t} u → e^{-i t H} u` as `σ → 0⁺`. -/
theorem holOp_tendsto_unitaryOp_radial (t : ℝ) (u : E) :
    Tendsto (fun σ : ℝ => S.holOp ((σ : ℂ) + Complex.I * (t : ℂ)) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (S.unitaryOp t u)) := by
  have hmap : Tendsto (fun σ : ℝ => (σ : ℂ) + Complex.I * (t : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun σ (hσ : 0 < σ) => by simp [hσ]⟩
    have hc : Continuous (fun σ : ℝ => (σ : ℂ) + Complex.I * (t : ℂ)) :=
      Complex.continuous_ofReal.add continuous_const
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact (S.holOp_tendsto_unitaryOp t u).comp hmap

/-! ### Transfer of Vacuum Invariance and Commuting Symmetries via Identity Theorem -/

theorem holOp_fixed {Ω : E} (hΩ : ∀ (t : ℝ) (ht : 0 ≤ t), S.op t ht Ω = Ω)
    {z : ℂ} (hz : 0 < z.re) : S.holOp z Ω = Ω := by
  refine ext_inner_left ℂ fun v => ?_
  have hdiff : DifferentiableOn ℂ (fun w => ⟪v, S.holOp w Ω - Ω⟫_ℂ) {w : ℂ | 0 < w.re} := fun w hw => by
    have h1 : DifferentiableAt ℂ (fun u => S.holOp u Ω - Ω) w :=
      ((S.holOp_hasDerivAt hw).differentiableAt.clm_apply (differentiableAt_const Ω)).sub (differentiableAt_const Ω)
    exact ((innerSL ℂ v).differentiableAt.comp w h1).differentiableWithinAt
  have h0 : ⟪v, S.holOp z Ω - Ω⟫_ℂ = 0 :=
    eq_zero_of_differentiableOn_rightHalfPlane_of_real_pos hdiff
      (fun t ht => by rw [S.holOp_ofReal ht, hΩ t ht.le, sub_self, inner_zero_right]) hz
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0

theorem unitaryOp_fixed {Ω : E} (hΩ : ∀ (t : ℝ) (ht : 0 ≤ t), S.op t ht Ω = Ω) (t : ℝ) :
    S.unitaryOp t Ω = Ω := by
  have h1 : S.genOp Ω = Ω := hΩ 1 zero_le_one
  rw [unitaryOp_apply, ← h1, S.unitaryCLM_apply_genOp, h1]
  exact S.holOp_fixed hΩ (by simp)

theorem closedOp_fixed {Ω : E} (hΩ : ∀ (t : ℝ) (ht : 0 ≤ t), S.op t ht Ω = Ω)
    {z : ℂ} (hz : 0 ≤ z.re) : S.closedOp z hz Ω = Ω := by
  unfold closedOp; simp only [ContinuousLinearMap.comp_apply]
  rw [← unitaryOp_apply, S.unitaryOp_fixed hΩ, hΩ z.re hz]

theorem holOp_comm {B : E →L[ℂ] E}
    (hB : ∀ (t : ℝ) (ht : 0 ≤ t) (u : E), S.op t ht (B u) = B (S.op t ht u))
    {z : ℂ} (hz : 0 < z.re) (u : E) : S.holOp z (B u) = B (S.holOp z u) := by
  refine ext_inner_left ℂ fun v => ?_
  have hdiff : DifferentiableOn ℂ (fun w => ⟪v, S.holOp w (B u) - B (S.holOp w u)⟫_ℂ) {w : ℂ | 0 < w.re} := fun w hw => by
    have h1 : DifferentiableAt ℂ (fun s => S.holOp s (B u)) w :=
      (S.holOp_hasDerivAt hw).differentiableAt.clm_apply (differentiableAt_const (B u))
    have h2 : DifferentiableAt ℂ (fun s => B (S.holOp s u)) w :=
      B.differentiableAt.comp w ((S.holOp_hasDerivAt hw).differentiableAt.clm_apply (differentiableAt_const u))
    exact ((innerSL ℂ v).differentiableAt.comp w (h1.sub h2)).differentiableWithinAt
  have h0 : ⟪v, S.holOp z (B u) - B (S.holOp z u)⟫_ℂ = 0 :=
    eq_zero_of_differentiableOn_rightHalfPlane_of_real_pos hdiff (fun t ht => by
      rw [S.holOp_ofReal ht, hB t ht.le u, sub_self, inner_zero_right]) hz
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0

theorem unitaryOp_comm {B : E →L[ℂ] E}
    (hB : ∀ (t : ℝ) (ht : 0 ≤ t) (u : E), S.op t ht (B u) = B (S.op t ht u))
    (t : ℝ) (u : E) : S.unitaryOp t (B u) = B (S.unitaryOp t u) := by
  refine S.genOp_denseRange.induction_on u
    (isClosed_eq ((S.unitaryOp t).continuous.comp B.continuous)
      (B.continuous.comp (S.unitaryOp t).continuous)) fun v => ?_
  have h1 : B (S.genOp v) = S.genOp (B v) := (hB 1 zero_le_one v).symm
  rw [unitaryOp_apply, unitaryOp_apply, h1, S.unitaryCLM_apply_genOp, S.unitaryCLM_apply_genOp]
  exact S.holOp_comm hB (by simp) v

theorem closedOp_comm {B : E →L[ℂ] E}
    (hB : ∀ (t : ℝ) (ht : 0 ≤ t) (u : E), S.op t ht (B u) = B (S.op t ht u))
    {z : ℂ} (hz : 0 ≤ z.re) (u : E) : S.closedOp z hz (B u) = B (S.closedOp z hz u) := by
  unfold closedOp; simp only [ContinuousLinearMap.comp_apply]
  rw [← unitaryOp_apply, S.unitaryOp_comm hB z.im u, hB z.re hz]; rfl

end SelfAdjointContractionSemigroup

end

end SymmetryPhysics.QFT2D.Phi42D
