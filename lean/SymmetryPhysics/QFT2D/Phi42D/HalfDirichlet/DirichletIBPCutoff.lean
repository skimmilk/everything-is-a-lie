/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletIBPMode

/-!
# UV-Cutoff Half-Dirichlet Mode-by-Mode and Summed Stein Identities

Derives the exact UV-cutoff Half-Dirichlet Stein identities for `dirHDActionCutoff` at every
`m > 0`, `lam ≥ 0`, `L > 0`, `K : ℕ`, Wick degree `n ≤ 3`, and linear power `p : ℕ`:
- `dirHDActionCutoff_stein_mode`: mode-by-mode Stein identity for `j ∈ posBox2D K`.
- `dirHD_cutoff_stein_summed`: summed identity against `dirPullback 0 (0, 0) L g` ready for the
  `K → ∞` continuum limit.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

theorem dirWick_dep_posBox2D (m : ℝ) (K d : ℕ) (f : ℝ × ℝ → ℝ) {ω₁ ω₂ : GFFSample}
    (h : ∀ k ∈ posBox2D K, ω₁ k = ω₂ k) : dirWick m K d f ω₁ = dirWick m K d f ω₂ := by
  unfold dirWick phiDir linMode; congr 1; ext x; congr 2
  exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem measurable_dirWick_L1 (m : ℝ) (K d : ℕ) {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f unitSquare volume) :
    Measurable (dirWick m K d f) := by
  obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K d hf_int
  rw [show dirWick m K d f = fun ω => ∑ α ∈ I, c α * ∏ k : posBox2D K, (ω k.1) ^ (α k) from funext he]
  exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)

private lemma poly_bound_dirWick_update (m : ℝ) (K d : ℕ) (j : ℤ × ℤ) {f : ℝ × ℝ → ℝ}
    (hf_int : IntegrableOn f unitSquare volume) (ω : GFFSample) :
    Continuous (fun s => dirWick m K d f (Function.update ω j s)) ∧
    ∃ C ≥ 0, ∃ r : ℕ, ∀ t : ℝ, |dirWick m K d f (Function.update ω j t)| ≤ C * (1 + |t|) ^ r := by
  obtain ⟨I, c, _, he⟩ := isModePoly_dirWick m K d hf_int
  have hrew : (fun s => dirWick m K d f (Function.update ω j s)) =
      fun s => ∑ α ∈ I, c α * ∏ k : posBox2D K, (Function.update ω j s k.1) ^ (α k) := funext fun s => he _
  refine ⟨?_, ∑ α ∈ I, |c α| * ∏ k : posBox2D K, (1 + |ω k.1|) ^ (α k),
      Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity),
      I.sup fun α => ∑ k : posBox2D K, α k, fun t => ?_⟩
  · rw [hrew]
    refine continuous_finsetSum I fun α _ => continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkj : k.1 = j
    · simp only [hkj, Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hkj]; exact continuous_const
  · rw [he (Function.update ω j t), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α hα => ?_)
    rw [abs_mul, Finset.abs_prod, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hprod : ∏ k : posBox2D K, |Function.update ω j t k.1 ^ α k| ≤
        ∏ k : posBox2D K, ((1 + |ω k.1|) ^ (α k) * (1 + |t|) ^ (α k)) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun k _ => by
      rw [abs_pow]
      by_cases hkj : k.1 = j
      · simp only [hkj, Function.update_self]
        calc |t| ^ α k ≤ (1 + |t|) ^ α k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ (1 + |ω j|) ^ α k * (1 + |t|) ^ α k := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [abs_nonneg (ω j)]))
      · simp only [Function.update_of_ne hkj]
        calc |ω k.1| ^ α k ≤ (1 + |ω k.1|) ^ α k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ (1 + |ω k.1|) ^ α k * (1 + |t|) ^ α k := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg t]))
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [abs_nonneg t])
      (Finset.le_sup (f := fun β => ∑ k : posBox2D K, β k) hα)) (Finset.prod_nonneg fun _ _ => by positivity))

/-- **Exact Mode-by-Mode UV-Cutoff Half-Dirichlet Stein Identity** for any `m > 0`, `α ≥ 0`,
`K : ℕ`, `j ∈ posBox2D K`, `n ≤ 3`, `p : ℕ`, and `L¹` weights `f, v` on `unitSquare`. -/
theorem dirHDActionCutoff_stein_mode (m : ℝ) (hm : 0 < m) {α : ℝ} (hα : 0 ≤ α)
    (K : ℕ) {j : ℤ × ℤ} (hj : j ∈ posBox2D K) {n : ℕ} (hn : n ≤ 3) (p : ℕ)
    {f v : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f unitSquare volume) (hv_int : IntegrableOn v unitSquare volume) :
    let μ := gffMeasure (2 * m) (by positivity)
    let E := fun ω => Real.exp (-α * dirHDActionCutoff m K ω)
    let ej := sin2D (j.1.toNat, j.2.toNat)
    let D_j := fun ω => dirWick m K 3 ej ω - 3 * dirWick m K 1 (fun x => dirWickShiftUnit m x * ej x) ω
    gffEig (2 * m) j * ∫ ω, E ω * ω j * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p ∂μ +
      8 * α * ∫ ω, E ω * D_j ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p ∂μ =
    2 * (n : ℝ) * ∫ ω, E ω * dirWick m K (n - 1) (fun x => f x * ej x) ω * (dirWick m K 1 v ω) ^ p ∂μ +
    2 * (p : ℝ) * dirCoeff v j * ∫ ω, E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ (p - 1) ∂μ := by
  intro μ E ej D_j
  have h2m : 0 < 2 * m := by positivity
  have hej_int : IntegrableOn ej unitSquare volume :=
    (continuous_sin2D _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hδej_int : IntegrableOn (fun x => dirWickShiftUnit m x * ej x) unitSquare volume := by
    have h := integrableOn_cont_mul_L1 (continuous_sin2D (j.1.toNat, j.2.toNat)) (dirWickShiftUnit_integrableOn_sq hm).2.1
    exact h.congr_fun (fun x _ => by dsimp only [ej]; ring) measurableSet_unitSquare
  have hfej_int : IntegrableOn (fun x => f x * ej x) unitSquare volume := by
    have h := integrableOn_cont_mul_L1 (continuous_sin2D (j.1.toNat, j.2.toNat)) hf_int
    exact h.congr_fun (fun x _ => by dsimp only [ej]; ring) measurableSet_unitSquare
  let B : ℝ := Real.exp (α * (dirHDLogConst m * (1 + Real.log ((K : ℝ) + 1)) ^ 2))
  have hE_bd : ∀ ω, 0 < E ω ∧ E ω ≤ B := fun ω =>
    ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by nlinarith [dirHDActionCutoff_ge_log m hm K ω])⟩
  have hE_m : Measurable E := Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff m hm K).const_mul (-α))
  have hWf_m : Measurable (dirWick m K n f) := measurable_dirWick_L1 m K n hf_int
  have hWfp_m : Measurable (dirWick m K (n - 1) (fun x => f x * ej x)) := measurable_dirWick_L1 m K (n - 1) hfej_int
  have hWv_m : Measurable (dirWick m K 1 v) := measurable_dirWick_L1 m K 1 hv_int
  have hD_m : Measurable D_j := (measurable_dirWick_L1 m K 3 hej_int).sub ((measurable_dirWick_L1 m K 1 hδej_int).const_mul 3)
  have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E q μ := fun q _ =>
    MemLp.of_bound hE_m.aestronglyMeasurable B (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (hE_bd ω).1]; exact (hE_bd ω).2)
  have hD_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp D_j q μ := fun q hq =>
    (memLp_dirWick m hm K 3 hej_int q hq).sub ((memLp_dirWick m hm K 1 hδej_int q hq).const_mul 3)
  have hWv_mem : ∀ r : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (dirWick m K 1 v ω) ^ r) q μ := fun r =>
    memLp_pow_of_memLp_all (memLp_dirWick m hm K 1 hv_int) r
  let F : GFFSample → ℝ := fun ω => E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p
  let F' : GFFSample → ℝ := fun ω =>
    (-8 * α * D_j ω) * E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p +
    E ω * (2 * (n : ℝ) * dirWick m K (n - 1) (fun x => f x * ej x) ω) * (dirWick m K 1 v ω) ^ p +
    E ω * dirWick m K n f ω * ((p : ℝ) * (dirWick m K 1 v ω) ^ (p - 1) * (2 * dirCoeff v j))
  have hint_D : Integrable (fun ω => E ω * D_j ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p) μ :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem hD_mem r hr)
      (memLp_dirWick m hm K n hf_int) q hq) (hWv_mem p) 1 (by simp))
  have hint_fp : Integrable (fun ω => E ω * dirWick m K (n - 1) (fun x => f x * ej x) ω * (dirWick m K 1 v ω) ^ p) μ :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem (memLp_dirWick m hm K (n - 1) hfej_int) q hq)
      (hWv_mem p) 1 (by simp))
  have hint_vp : Integrable (fun ω => E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ (p - 1)) μ :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem (memLp_dirWick m hm K n hf_int) q hq)
      (hWv_mem (p - 1)) 1 (by simp))
  have hint_jF : Integrable (fun ω => ω j * F ω) μ :=
    memLp_one_iff_integrable.mp (memLp_mul_of_all (memLp_gff_eval (2 * m) h2m j)
      (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem (memLp_dirWick m hm K n hf_int) r hr) (hWv_mem p) q hq) 1 (by simp))
  have hint_F' : Integrable F' μ :=
    (((hint_D.const_mul (-8 * α)).add (hint_fp.const_mul (2 * (n : ℝ)))).add (hint_vp.const_mul (2 * (p : ℝ) * dirCoeff v j))).congr
      (Eventually.of_forall fun ω => by dsimp only [Pi.add_apply, F']; ring)
  have hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω j s)) (F' (Function.update ω j t)) t := fun ω t => by
    have hdE : HasDerivAt (fun s => E (Function.update ω j s))
        ((-8 * α * D_j (Function.update ω j t)) * E (Function.update ω j t)) t :=
      (((hasDerivAt_dirHDActionCutoff m hm K hj ω t).const_mul (-α)).exp).congr_deriv (by dsimp only [D_j, ej]; ring)
    have hdWf := hasDerivAt_dirWick_le_three m K hj hn hf_int ω t
    have hdWv1 : HasDerivAt (fun s => dirWick m K 1 v (Function.update ω j s)) (2 * dirCoeff v j) t := by
      have h1 := hasDerivAt_dirWick_le_three m K hj (by omega : 1 ≤ 3) hv_int ω t
      refine h1.congr_deriv ?_; unfold dirWick dirCoeff; simp [wickPoly]
    have hdWvp : HasDerivAt (fun s => (dirWick m K 1 v (Function.update ω j s)) ^ p)
        ((p : ℝ) * (dirWick m K 1 v (Function.update ω j t)) ^ (p - 1) * (2 * dirCoeff v j)) t :=
      (hasDerivAt_pow p _).comp t hdWv1
    exact ((hdE.mul hdWf).mul hdWvp).congr_deriv (by simp only [F', ej, Pi.mul_apply]; ring)
  have hpb_V := fun ω => poly_bound_dirWick_update m K 4 j (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) ω
  have hpb_V2 := fun ω => poly_bound_dirWick_update m K 2 j (dirWickShiftUnit_integrableOn_sq hm).2.1 ω
  have hpb_Wf := fun ω => poly_bound_dirWick_update m K n j hf_int ω
  have hpb_Wfp := fun ω => poly_bound_dirWick_update m K (n - 1) j hfej_int ω
  have hpb_Wv := fun ω => poly_bound_dirWick_update m K 1 j hv_int ω
  have hpb_D3 := fun ω => poly_bound_dirWick_update m K 3 j hej_int ω
  have hpb_D1 := fun ω => poly_bound_dirWick_update m K 1 j hδej_int ω
  have hcont' : ∀ ω, Continuous (fun s => F' (Function.update ω j s)) := fun ω => by
    have hEc : Continuous (fun s => E (Function.update ω j s)) :=
      Real.continuous_exp.comp (continuous_const.mul ((((hpb_V ω).1.sub (continuous_const.mul (hpb_V2 ω).1)).add continuous_const)))
    have hDc : Continuous (fun s => D_j (Function.update ω j s)) := (hpb_D3 ω).1.sub (continuous_const.mul (hpb_D1 ω).1)
    exact ((((continuous_const.mul hDc).mul hEc).mul (hpb_Wf ω).1).mul ((hpb_Wv ω).1.pow p)).add
      ((hEc.mul (continuous_const.mul (hpb_Wfp ω).1)).mul ((hpb_Wv ω).1.pow p)) |>.add
      ((hEc.mul (hpb_Wf ω).1).mul ((continuous_const.mul ((hpb_Wv ω).1.pow (p - 1))).mul continuous_const))
  have hpoly : ∀ ω, ∃ C ≥ 0, ∃ d : ℕ, ∀ t,
      |F (Function.update ω j t)| ≤ C * (1 + |t|) ^ d ∧ |F' (Function.update ω j t)| ≤ C * (1 + |t|) ^ d := fun ω => by
    obtain ⟨Kf, hKf, df, hbdf⟩ := (hpb_Wf ω).2
    obtain ⟨Kfp, hKfp, dfp, hbdfp⟩ := (hpb_Wfp ω).2
    obtain ⟨Kv, hKv, dv, hbdv⟩ := (hpb_Wv ω).2
    obtain ⟨K3, hK3, d3, hbd3⟩ := (hpb_D3 ω).2
    obtain ⟨K1, hK1, d1, hbd1⟩ := (hpb_D1 ω).2
    let KD := K3 + 3 * K1; let dD := max d3 d1
    let dMax := max (df + p * dv) (max (dD + df + p * dv) (max (dfp + p * dv) (df + (p - 1) * dv)))
    have hB : 0 ≤ B := (Real.exp_pos _).le
    let C := B * Kf * Kv ^ p + 8 * α * B * KD * Kf * Kv ^ p + 2 * (n : ℝ) * B * Kfp * Kv ^ p +
      2 * (p : ℝ) * |dirCoeff v j| * B * Kf * Kv ^ (p - 1)
    refine ⟨C, by positivity, dMax, fun t => ?_⟩
    have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
    have hpow : ∀ a b : ℕ, a ≤ b → (1 + |t|) ^ a ≤ (1 + |t|) ^ b := fun a b hab => pow_le_pow_right₀ h1t hab
    have hD_t : |D_j (Function.update ω j t)| ≤ KD * (1 + |t|) ^ dD := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have h3 : |dirWick m K 3 ej (Function.update ω j t)| ≤ K3 * (1 + |t|) ^ dD :=
        (hbd3 t).trans (mul_le_mul_of_nonneg_left (hpow _ _ (le_max_left _ _)) hK3)
      have h1 : |dirWick m K 1 (fun x => dirWickShiftUnit m x * ej x) (Function.update ω j t)| ≤ K1 * (1 + |t|) ^ dD :=
        (hbd1 t).trans (mul_le_mul_of_nonneg_left (hpow _ _ (le_max_right _ _)) hK1)
      dsimp only [KD]; linarith
    have hv_pow : ∀ r : ℕ, |dirWick m K 1 v (Function.update ω j t)| ^ r ≤ Kv ^ r * (1 + |t|) ^ (r * dv) := fun r => by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hbdv t) r; rwa [mul_pow, ← pow_mul, mul_comm dv r] at h
    have hFt : |F (Function.update ω j t)| ≤ B * Kf * Kv ^ p * (1 + |t|) ^ dMax := by
      dsimp only [F]; rw [abs_mul, abs_mul, abs_of_pos (hE_bd _).1, abs_pow]
      calc E _ * |dirWick m K n f _| * |dirWick m K 1 v _| ^ p
          ≤ B * (Kf * (1 + |t|) ^ df) * (Kv ^ p * (1 + |t|) ^ (p * dv)) :=
            mul_le_mul (mul_le_mul (hE_bd _).2 (hbdf t) (abs_nonneg _) hB) (hv_pow p) (by positivity) (by positivity)
        _ = B * Kf * Kv ^ p * (1 + |t|) ^ (df + p * dv) := by rw [pow_add]; ring
        _ ≤ B * Kf * Kv ^ p * (1 + |t|) ^ dMax := mul_le_mul_of_nonneg_left (hpow _ _ (le_max_left _ _)) (by positivity)
    have hF't : |F' (Function.update ω j t)| ≤
        (8 * α * B * KD * Kf * Kv ^ p + 2 * (n : ℝ) * B * Kfp * Kv ^ p +
          2 * (p : ℝ) * |dirCoeff v j| * B * Kf * Kv ^ (p - 1)) * (1 + |t|) ^ dMax := by
      have ht1 : |(-8 * α * D_j (Function.update ω j t) * E (Function.update ω j t)) *
            dirWick m K n f (Function.update ω j t) * (dirWick m K 1 v (Function.update ω j t)) ^ p| ≤
          8 * α * B * KD * Kf * Kv ^ p * (1 + |t|) ^ dMax := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (a := (8 : ℝ)) (by norm_num),
          abs_of_nonneg hα, abs_of_pos (hE_bd _).1, abs_pow]
        calc 8 * α * |D_j _| * E _ * |dirWick m K n f _| * |dirWick m K 1 v _| ^ p
            ≤ 8 * α * (KD * (1 + |t|) ^ dD) * B * (Kf * (1 + |t|) ^ df) * (Kv ^ p * (1 + |t|) ^ (p * dv)) := by
              refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD_t (by positivity)) (hE_bd _).2
                (hE_bd _).1.le (by positivity)) (hbdf t) (abs_nonneg _) (by positivity)) (hv_pow p) (by positivity) (by positivity)
          _ = 8 * α * B * KD * Kf * Kv ^ p * (1 + |t|) ^ (dD + df + p * dv) := by rw [pow_add, pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ _ (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity)
      have ht2 : |E (Function.update ω j t) * (2 * (n : ℝ) * dirWick m K (n - 1) (fun x => f x * ej x) (Function.update ω j t)) *
            (dirWick m K 1 v (Function.update ω j t)) ^ p| ≤
          2 * (n : ℝ) * B * Kfp * Kv ^ p * (1 + |t|) ^ dMax := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (hE_bd _).1, abs_of_nonneg (a := (2 : ℝ)) (by norm_num),
          abs_of_nonneg (a := (n : ℝ)) (Nat.cast_nonneg n), abs_pow]
        calc E _ * (2 * (n : ℝ) * |dirWick m K (n - 1) _ _|) * |dirWick m K 1 v _| ^ p
            ≤ B * (2 * (n : ℝ) * (Kfp * (1 + |t|) ^ dfp)) * (Kv ^ p * (1 + |t|) ^ (p * dv)) :=
              mul_le_mul (mul_le_mul (hE_bd _).2 (mul_le_mul_of_nonneg_left (hbdfp t) (by positivity)) (by positivity) hB)
                (hv_pow p) (by positivity) (by positivity)
          _ = 2 * (n : ℝ) * B * Kfp * Kv ^ p * (1 + |t|) ^ (dfp + p * dv) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ _ (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by positivity)
      have ht3 : |E (Function.update ω j t) * dirWick m K n f (Function.update ω j t) *
            ((p : ℝ) * (dirWick m K 1 v (Function.update ω j t)) ^ (p - 1) * (2 * dirCoeff v j))| ≤
          2 * (p : ℝ) * |dirCoeff v j| * B * Kf * Kv ^ (p - 1) * (1 + |t|) ^ dMax := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (hE_bd _).1,
          abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p), abs_of_nonneg (a := (2 : ℝ)) (by norm_num), abs_pow]
        calc E _ * |dirWick m K n f _| * ((p : ℝ) * |dirWick m K 1 v _| ^ (p - 1) * (2 * |dirCoeff v j|))
            ≤ B * (Kf * (1 + |t|) ^ df) * ((p : ℝ) * (Kv ^ (p - 1) * (1 + |t|) ^ ((p - 1) * dv)) * (2 * |dirCoeff v j|)) :=
              mul_le_mul (mul_le_mul (hE_bd _).2 (hbdf t) (abs_nonneg _) hB)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv_pow (p - 1)) (Nat.cast_nonneg p)) (by positivity))
                (by positivity) (by positivity)
          _ = 2 * (p : ℝ) * |dirCoeff v j| * B * Kf * Kv ^ (p - 1) * (1 + |t|) ^ (df + (p - 1) * dv) := by rw [pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ _ (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by positivity)
      dsimp only [F']
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
      linarith
    exact ⟨hFt.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [show 0 ≤ 8 * α * B * KD * Kf * Kv ^ p +
        2 * (n : ℝ) * B * Kfp * Kv ^ p + 2 * (p : ℝ) * |dirCoeff v j| * B * Kf * Kv ^ (p - 1) by positivity]) (by positivity)),
      hF't.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [show 0 ≤ B * Kf * Kv ^ p by positivity]) (by positivity))⟩
  have hstein := gffMeasure_stein_ibp_posBox2D (2 * m) h2m K hj (F := F) (F' := F')
    ((hE_m.mul hWf_m).mul (hWv_m.pow_const p))
    (((((hD_m.const_mul (-8 * α)).mul hE_m).mul hWf_m).mul (hWv_m.pow_const p)).add
      ((hE_m.mul (hWfp_m.const_mul (2 * (n : ℝ)))).mul (hWv_m.pow_const p)) |>.add
      ((hE_m.mul hWf_m).mul (((hWv_m.pow_const (p - 1)).const_mul (p : ℝ)).mul_const (2 * dirCoeff v j))))
    (fun ω₁ ω₂ h => by
      dsimp only [F, E, dirHDActionCutoff]
      rw [dirWick_dep_posBox2D m K 4 _ h, dirWick_dep_posBox2D m K 2 _ h, dirWick_dep_posBox2D m K n _ h, dirWick_dep_posBox2D m K 1 _ h])
    (fun ω₁ ω₂ h => by
      dsimp only [F', E, D_j, dirHDActionCutoff]
      rw [dirWick_dep_posBox2D m K 4 _ h, dirWick_dep_posBox2D m K 2 _ h, dirWick_dep_posBox2D m K 3 _ h,
        dirWick_dep_posBox2D m K 1 _ h, dirWick_dep_posBox2D m K n _ h, dirWick_dep_posBox2D m K (n - 1) _ h,
        dirWick_dep_posBox2D m K 1 _ h])
    hderiv hcont' hpoly hint_jF hint_F'
  have hF'_eq : ∫ ω, F' ω ∂μ =
      (-8 * α) * (∫ ω, E ω * D_j ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p ∂μ) +
      2 * (n : ℝ) * (∫ ω, E ω * dirWick m K (n - 1) (fun x => f x * ej x) ω * (dirWick m K 1 v ω) ^ p ∂μ) +
      2 * (p : ℝ) * dirCoeff v j * (∫ ω, E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ (p - 1) ∂μ) := by
    let g1 : GFFSample → ℝ := fun ω => (-8 * α) * (E ω * D_j ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p)
    let g2 : GFFSample → ℝ := fun ω => (2 * (n : ℝ)) * (E ω * dirWick m K (n - 1) (fun x => f x * ej x) ω * (dirWick m K 1 v ω) ^ p)
    let g3 : GFFSample → ℝ := fun ω => (2 * (p : ℝ) * dirCoeff v j) * (E ω * dirWick m K n f ω * (dirWick m K 1 v ω) ^ (p - 1))
    have hg1 : Integrable g1 μ := hint_D.const_mul (-8 * α)
    have hg2 : Integrable g2 μ := hint_fp.const_mul (2 * (n : ℝ))
    have hg3 : Integrable g3 μ := hint_vp.const_mul (2 * (p : ℝ) * dirCoeff v j)
    have hg12 : Integrable (fun ω => g1 ω + g2 ω) μ := hg1.add hg2
    have hrew : F' = fun ω => (g1 ω + g2 ω) + g3 ω := funext fun ω => by dsimp only [F', g1, g2, g3]; ring
    rw [hrew]; dsimp only
    rw [integral_add hg12 hg3, integral_add hg1 hg2]
    dsimp only [g1, g2, g3]; rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hLHS_eq : ∫ ω, ω j * F ω ∂μ = ∫ ω, E ω * ω j * dirWick m K n f ω * (dirWick m K 1 v ω) ^ p ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω => by dsimp only [F]; ring)
  rw [hLHS_eq, hF'_eq] at hstein
  have heig : gffEig (2 * m) j ≠ 0 := (gffEig_pos h2m j).ne'
  have hmul := congrArg (gffEig (2 * m) j * ·) hstein
  simp only [← mul_assoc, mul_inv_cancel₀ heig, one_mul] at hmul
  linarith

private lemma sum_dirCoeff_mul_dirWick (m : ℝ) (K d : ℕ) (u : ℝ × ℝ → ℝ)
    {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f unitSquare volume) (ω : GFFSample) :
    ∑ j ∈ posBox2D K, dirCoeff u j * dirWick m K d (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω =
      dirWick m K d (fun x => f x * dirPartialSum K u x) ω := by
  unfold dirWick dirPartialSum
  have hcont_w : Continuous (fun x => wickPoly d (dirVar m K x) (phiDir K ω x)) := by
    have hphi_c : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hW_c : ∀ r : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly r q.1 q.2) := fun r => by
      induction r using Nat.strong_induction_on with
      | h r ih => match r with
        | 0 => exact continuous_const | 1 => exact continuous_snd
        | s + 2 => exact (continuous_snd.mul (ih (s + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih s (by omega)))
    exact (hW_c d).comp ((continuous_dirVar m K).prodMk hphi_c)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum (μ := volume.restrict unitSquare) (posBox2D K)
    (f := fun j x => dirCoeff u j * (wickPoly d (dirVar m K x) (phiDir K ω x) * (f x * sin2D (j.1.toNat, j.2.toNat) x))) fun j _ =>
    (integrableOn_cont_mul_L1 (q := fun x => dirCoeff u j * (wickPoly d (dirVar m K x) (phiDir K ω x) * sin2D (j.1.toNat, j.2.toNat) x))
      (continuous_const.mul (hcont_w.mul (continuous_sin2D _))) hf_int).congr_fun (fun x _ => by ring) measurableSet_unitSquare]
  refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Summed UV-Cutoff Half-Dirichlet Stein Identity** on `dirSquare 0 (0, 0) L` (`R < L / 2`)
for any `L¹` weight `f` on `unitSquare`, `g : TestFnR2` supported in `R`, `n ≤ 3`, and `p : ℕ`. -/
theorem dirHD_cutoff_stein_summed {L : ℝ} (hL : 0 < L) (R : ℕ) (hLR : (R : ℝ) < L / 2)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (K : ℕ) {n : ℕ} (hn : n ≤ 3) (p : ℕ)
    {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f unitSquare volume)
    (g : TestFnR2) (hg : g.SupportedIn R) :
    let mL := L * m
    let μ := gffMeasure (2 * mL) (by positivity)
    let E := fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionCutoff mL K ω)
    let u := dirPullback 0 (0, 0) L g
    let h := g.massiveLap m
    let LLh := fun x => L ^ 2 * dirPullback 0 (0, 0) L h x
    let D_K := fun ω => L ^ 2 * (dirWick mL K 3 (dirPartialSum K u) ω -
        3 * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * dirPartialSum K u x) ω)
    ∫ ω, (E ω * (dirWick mL K 1 LLh ω) ^ (p + 1)) * dirWick mL K n f ω ∂μ +
      4 * lam * ∫ ω, ((E ω * (dirWick mL K 1 LLh ω) ^ p) * dirWick mL K n f ω) * D_K ω ∂μ =
    (n : ℝ) * ∫ ω, (E ω * (dirWick mL K 1 LLh ω) ^ p) *
        dirWick mL K (n - 1) (fun x => f x * dirPartialSum K u x) ω ∂μ +
    (p : ℝ) * (L ^ 2 * ∑ j ∈ posBox2D K, dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j) *
        ∫ ω, (E ω * (dirWick mL K 1 LLh ω) ^ (p - 1)) * dirWick mL K n f ω ∂μ := by
  intro mL μ E u h LLh D_K
  have hmL : 0 < mL := mul_pos hL hm
  have h2mL : 0 < 2 * mL := by positivity
  have hLLh_m : Measurable LLh := (measurable_dirPullback 0 (0, 0) L h).const_mul (L ^ 2)
  have hLLh_int : IntegrableOn LLh unitSquare volume := (integrableOn_dirPullback 0 (0, 0) L h).1.const_mul (L ^ 2)
  have hE_m : Measurable E := Real.continuous_exp.measurable.comp ((measurable_dirHDActionCutoff mL hmL K).const_mul (-(L ^ 2 * lam)))
  let B : ℝ := Real.exp ((L ^ 2 * lam) * (dirHDLogConst mL * (1 + Real.log ((K : ℝ) + 1)) ^ 2))
  have hE_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp E q μ := fun q _ =>
    MemLp.of_bound hE_m.aestronglyMeasurable B (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [dirHDActionCutoff_ge_log mL hmL K ω, mul_nonneg (sq_nonneg L) hlam]))
  have hWv_mem : ∀ r : ℕ, ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => (dirWick mL K 1 LLh ω) ^ r) q μ := fun r =>
    memLp_pow_of_memLp_all (memLp_dirWick mL hmL K 1 hLLh_int) r
  have hmode : ∀ j ∈ posBox2D K,
      ∫ ω, E ω * (2 * ω j * dirCoeff LLh j) * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ +
        4 * lam * ∫ ω, E ω * (L ^ 2 * (dirCoeff u j * dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
          3 * (dirCoeff u j * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω))) *
          dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ =
      (n : ℝ) * ∫ ω, E ω * (dirCoeff u j * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
          (dirWick mL K 1 LLh ω) ^ p ∂μ +
      (p : ℝ) * (L ^ 2 * (dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j)) *
          ∫ ω, E ω * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ (p - 1) ∂μ := fun j hj => by
    have hj_nn : 0 ≤ j.1 ∧ 0 ≤ j.2 := by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hj; omega
    have hibp := dirCoeff_dirPullback_massiveLap_gffEig hL R hLR m g hg hj_nn.1 hj_nn.2
    have hcoeff_LLh : dirCoeff LLh j = L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L h) j := by
      unfold dirCoeff LLh; rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by ring
    have hst := dirHDActionCutoff_stein_mode mL hmL (mul_nonneg (sq_nonneg L) hlam) K hj hn p hf_int hLLh_int
    have hmul := congrArg ((1 / 2 : ℝ) * dirCoeff u j * ·) hst
    have h1 : (1 / 2 : ℝ) * dirCoeff u j * (gffEig (2 * mL) j * ∫ ω, E ω * ω j * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ) =
        ∫ ω, E ω * (2 * ω j * dirCoeff LLh j) * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ := by
      let I1 := ∫ ω, E ω * ω j * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ
      have hsc : (1 / 2 : ℝ) * dirCoeff u j * (gffEig (2 * mL) j * I1) = (2 * dirCoeff LLh j) * I1 := by
        have h1' : (1 / 2 : ℝ) * (gffEig (2 * mL) j * dirCoeff u j) = 2 * dirCoeff LLh j := by
          change (1 / 2 : ℝ) * (gffEig (2 * (L * m)) j * dirCoeff (dirPullback 0 (0, 0) L g) j) = _
          rw [← hibp]; change (1 / 2 : ℝ) * (4 * L ^ 2 * dirCoeff (dirPullback 0 (0, 0) L h) j) = _; rw [hcoeff_LLh]; ring
        calc (1 / 2 : ℝ) * dirCoeff u j * (gffEig (2 * mL) j * I1)
            = ((1 / 2 : ℝ) * (gffEig (2 * mL) j * dirCoeff u j)) * I1 := by ring
          _ = (2 * dirCoeff LLh j) * I1 := by rw [h1']
      change (1 / 2 : ℝ) * dirCoeff u j * (gffEig (2 * mL) j * I1) = _
      rw [hsc]; dsimp only [I1]; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
    have h2 : (1 / 2 : ℝ) * dirCoeff u j * (8 * (L ^ 2 * lam) *
          ∫ ω, E ω * (dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
            3 * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
            dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ) =
        4 * lam * ∫ ω, E ω * (L ^ 2 * (dirCoeff u j * dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
          3 * (dirCoeff u j * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω))) *
          dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ := by
      let I2 := ∫ ω, E ω * (dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
          3 * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
          dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ
      change (1 / 2 : ℝ) * dirCoeff u j * (8 * (L ^ 2 * lam) * I2) = _
      rw [show (1 / 2 : ℝ) * dirCoeff u j * (8 * (L ^ 2 * lam) * I2) = (4 * lam) * ((L ^ 2 * dirCoeff u j) * I2) from by ring]
      dsimp only [I2]; rw [← integral_const_mul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
    have h3 : (1 / 2 : ℝ) * dirCoeff u j * (2 * (n : ℝ) *
          ∫ ω, E ω * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω * (dirWick mL K 1 LLh ω) ^ p ∂μ) =
        (n : ℝ) * ∫ ω, E ω * (dirCoeff u j * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
          (dirWick mL K 1 LLh ω) ^ p ∂μ := by
      let I3 := ∫ ω, E ω * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω * (dirWick mL K 1 LLh ω) ^ p ∂μ
      change (1 / 2 : ℝ) * dirCoeff u j * (2 * (n : ℝ) * I3) = _
      rw [show (1 / 2 : ℝ) * dirCoeff u j * (2 * (n : ℝ) * I3) = (n : ℝ) * (dirCoeff u j * I3) from by ring]
      dsimp only [I3]; rw [← integral_const_mul]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
    have h4 : (1 / 2 : ℝ) * dirCoeff u j * (2 * (p : ℝ) * dirCoeff LLh j *
          ∫ ω, E ω * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ (p - 1) ∂μ) =
        (p : ℝ) * (L ^ 2 * (dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j)) *
          ∫ ω, E ω * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ (p - 1) ∂μ := by
      rw [hcoeff_LLh]; ring
    rw [mul_add, mul_add, h1, h2, h3, h4] at hmul; exact hmul
  have hsum := Finset.sum_congr rfl hmode
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hs1 : ∑ j ∈ posBox2D K, ∫ ω, E ω * (2 * ω j * dirCoeff LLh j) * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ =
      ∫ ω, (E ω * (dirWick mL K 1 LLh ω) ^ (p + 1)) * dirWick mL K n f ω ∂μ := by
    rw [← integral_finsetSum (posBox2D K)
      (f := fun j ω => E ω * (2 * ω j * dirCoeff LLh j) * dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p) fun j _ =>
      memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem
        (fun s hs => ((memLp_gff_eval (2 * mL) h2mL j s hs).const_mul 2).mul_const (dirCoeff LLh j)) r hr)
        (memLp_dirWick mL hmL K n hf_int) q hq) (hWv_mem p) 1 (by simp))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [pow_succ]; conv_rhs => arg 1; arg 2; arg 2; rw [dirWick_one_eq_sum mL K hLLh_m hLLh_int]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs2 : ∑ j ∈ posBox2D K, ∫ ω, E ω * (L ^ 2 * (dirCoeff u j * dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
        3 * (dirCoeff u j * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω))) *
        dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p ∂μ =
      ∫ ω, ((E ω * (dirWick mL K 1 LLh ω) ^ p) * dirWick mL K n f ω) * D_K ω ∂μ := by
    rw [← integral_finsetSum (posBox2D K)
      (f := fun j ω => E ω * (L ^ 2 * (dirCoeff u j * dirWick mL K 3 (sin2D (j.1.toNat, j.2.toNat)) ω -
        3 * (dirCoeff u j * dirWick mL K 1 (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) ω))) *
        dirWick mL K n f ω * (dirWick mL K 1 LLh ω) ^ p) fun j _ => by
      have hej : IntegrableOn (sin2D (j.1.toNat, j.2.toNat)) unitSquare volume :=
        (continuous_sin2D _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hδej : IntegrableOn (fun x => dirWickShiftUnit mL x * sin2D (j.1.toNat, j.2.toNat) x) unitSquare volume :=
        (integrableOn_cont_mul_L1 (continuous_sin2D _) (dirWickShiftUnit_integrableOn_sq hmL).2.1).congr_fun
          (fun _ _ => by ring) measurableSet_unitSquare
      exact memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all (fun r hr => memLp_mul_of_all hE_mem
        (fun s hs => (((memLp_dirWick mL hmL K 3 hej s hs).const_mul (dirCoeff u j)).sub
          (((memLp_dirWick mL hmL K 1 hδej s hs).const_mul (dirCoeff u j)).const_mul 3)).const_mul (L ^ 2)) r hr)
        (memLp_dirWick mL hmL K n hf_int) q hq) (hWv_mem p) 1 (by simp))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have hD3 := sum_dirCoeff_mul_dirWick mL K 3 u (f := fun _ => (1 : ℝ))
      (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) ω
    have hD1 := sum_dirCoeff_mul_dirWick mL K 1 u (dirWickShiftUnit_integrableOn_sq hmL).2.1 ω
    simp only [one_mul] at hD3
    dsimp only [D_K]
    rw [← hD3, ← hD1, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs3 : ∑ j ∈ posBox2D K, ∫ ω, E ω * (dirCoeff u j * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
        (dirWick mL K 1 LLh ω) ^ p ∂μ =
      ∫ ω, (E ω * (dirWick mL K 1 LLh ω) ^ p) * dirWick mL K (n - 1) (fun x => f x * dirPartialSum K u x) ω ∂μ := by
    rw [← integral_finsetSum (posBox2D K)
      (f := fun j ω => E ω * (dirCoeff u j * dirWick mL K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) ω) *
        (dirWick mL K 1 LLh ω) ^ p) fun j _ => by
      have hfej : IntegrableOn (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) unitSquare volume :=
        (integrableOn_cont_mul_L1 (continuous_sin2D _) hf_int).congr_fun (fun _ _ => by ring) measurableSet_unitSquare
      exact memLp_one_iff_integrable.mp (memLp_mul_of_all (fun q hq => memLp_mul_of_all hE_mem
        (fun r hr => (memLp_dirWick mL hmL K (n - 1) hfej r hr).const_mul (dirCoeff u j)) q hq) (hWv_mem p) 1 (by simp))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [← sum_dirCoeff_mul_dirWick mL K (n - 1) u hf_int ω, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs4 : ∑ j ∈ posBox2D K, (p : ℝ) * (L ^ 2 * (dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j)) =
      (p : ℝ) * (L ^ 2 * ∑ j ∈ posBox2D K, dirCoeff u j * dirCoeff (dirPullback 0 (0, 0) L h) j) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hs1, hs2, hs3, hs4] at hsum
  exact hsum.trans (by ring_nf; congr 2; exact integral_congr_ae (Eventually.of_forall fun _ => by ring))

end

end SymmetryPhysics.QFT2D.Phi42D
