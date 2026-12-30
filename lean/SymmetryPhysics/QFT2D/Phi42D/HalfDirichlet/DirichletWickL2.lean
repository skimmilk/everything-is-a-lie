/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHeatKernel
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.WickContraction

/-!
# Continuum `L²` Dirichlet Wick Powers with General `L²` Weights

Establishes the exact `O((K₁ + 1)⁻¹)` `L²` UV convergence rate and continuum `L²` limits for
smeared Dirichlet Wick powers `dirWick m K d g` on `(0, 1)²` for every `m > 0`, `d ≥ 1`, and
measurable `g ∈ L²([0, 1]²)` (covering both smooth compactly supported test functions and the
unbounded Half-Dirichlet Wick shift `dirWickShiftUnit m`):

1. **Exact cross-cutoff `L²` inner product (`integral_dirWick_mul_eq`):**
   `E[dirWick m A d g * dirWick m B d g] = d! ∬ (dirCov m A x y)^d g(x) g(y) dx dy`.
2. **General `L²` `O((K₁ + 1)⁻¹)` UV tail bound (`integral_dirWick_sub_sq_le`):**
   `E[(dirWick m K₂ d g - dirWick m K₁ d g)²] ≤ 4^d * wickConvConst (2 * m) d * (∫ g²) * (K₁ + 1)⁻¹`.
3. **Continuum `L²` limits (`dirWickLp`, `dirWickLimit`, `tendsto_dirWickLp`, `dirWickLimitRep`):**
   Cauchy convergence in `L²(gffMeasure (2 * m))`, canonical measurable representatives, and
   exact linearity/homogeneity of the continuum smeared Dirichlet field `phiDirSmeared`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. General `L²` Convolution Tail Bound and Dirichlet `L²` Wick Tail Rate -/

private lemma convSum_tail_le_L2 (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {d : ℕ} (hd : 1 ≤ d)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) (hf_int : IntegrableOn f unitSquare volume)
    (hf_sq : IntegrableOn (fun x => (f x) ^ 2) unitSquare volume) :
    (d.factorial : ℝ) * ∑ q ∈ Fintype.piFinset (fun _ : Fin d => box2D K₂) \
        Fintype.piFinset (fun _ : Fin d => box2D K₁),
      (∏ i : Fin d, (gffEig m (q i))⁻¹) * ‖fHat f (∑ i : Fin d, q i)‖ ^ 2 ≤
      wickConvConst m d * (∫ x in unitSquare, (f x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
  let P₁ := Fintype.piFinset (fun _ : Fin d => box2D K₁)
  let P₂ := Fintype.piFinset (fun _ : Fin d => box2D K₂)
  have hsub : P₁ ⊆ P₂ := fun q hq => Fintype.mem_piFinset.mpr fun i => box2D_mono hK (Fintype.mem_piFinset.mp hq i)
  let trunc : ℕ → ℝ × ℝ → ℝ := fun M x => max (-(M : ℝ)) (min (M : ℝ) (f x))
  have htr_meas : ∀ M, Measurable (trunc M) := fun M => measurable_const.max (measurable_const.min hf_meas)
  have htr_bdM : ∀ M x, |trunc M x| ≤ (M : ℝ) := fun M x => by
    dsimp only [trunc]; rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
  have htr_le_f : ∀ M x, |trunc M x| ≤ |f x| := fun M x => by
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp only [trunc]
    rcases le_total (f x) (-(M : ℝ)) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_nonneg hM0]
      linarith [neg_le_abs (f x)]
    · rcases le_total (f x) (M : ℝ) with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1]
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hM0]
        exact h2.trans (le_abs_self (f x))
  have htr_tendsto : ∀ x, Tendsto (fun M : ℕ => trunc M x) atTop (nhds (f x)) := fun x =>
    tendsto_atTop_of_eventually_const (i₀ := ⌈|f x|⌉₊) fun M hM => by
      have hMx : |f x| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      have ⟨h1, h2⟩ := abs_le.mp hMx
      dsimp only [trunc]; rw [min_eq_right h2, max_eq_right h1]
  have hfHat_lim : ∀ K : ℤ × ℤ, Tendsto (fun M : ℕ => fHat (trunc M) K) atTop (nhds (fHat f K)) := fun K => by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|) (fun M => ?_) hf_int.norm (fun M => ?_) ?_
    · exact ((Complex.continuous_ofReal.measurable.comp (htr_meas M)).mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [norm_mul, show 2 * Real.pi * Complex.I * ((K.1 : ℂ) * x.1 + (K.2 : ℂ) * x.2) =
          ((2 * Real.pi * ((K.1 : ℝ) * x.1 + (K.2 : ℝ) * x.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact htr_le_f M x
    · exact Eventually.of_forall fun x =>
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (htr_tendsto x)).mul tendsto_const_nhds
  have hsum_lim : Tendsto (fun M : ℕ => (d.factorial : ℝ) * ∑ q ∈ P₂ \ P₁,
        (∏ i : Fin d, (gffEig m (q i))⁻¹) * ‖fHat (trunc M) (∑ i : Fin d, q i)‖ ^ 2) atTop
      (nhds ((d.factorial : ℝ) * ∑ q ∈ P₂ \ P₁,
        (∏ i : Fin d, (gffEig m (q i))⁻¹) * ‖fHat f (∑ i : Fin d, q i)‖ ^ 2)) :=
    (tendsto_finsetSum _ fun q _ => (((hfHat_lim (∑ i : Fin d, q i)).norm).pow 2).const_mul _).const_mul _
  refine le_of_tendsto hsum_lim (Eventually.of_forall fun M => ?_)
  have hper_eq : (d.factorial : ℝ) * ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig m (q i))⁻¹) * ‖fHat (trunc M) (∑ i : Fin d, q i)‖ ^ 2 =
      ∫ ω, (wickSmeared m K₂ d (trunc M) ω - wickSmeared m K₁ d (trunc M) ω) ^ 2 ∂gffMeasure m hm := by
    rw [integral_wickSmeared_sub_sq m hm hK d (htr_meas M) (Nat.cast_nonneg M) (fun x _ => htr_bdM M x),
      integral_gffCov_pow_mul_eq_convSum m K₂ d (htr_meas M) (Nat.cast_nonneg M) (fun x _ => htr_bdM M x),
      integral_gffCov_pow_mul_eq_convSum m K₁ d (htr_meas M) (Nat.cast_nonneg M) (fun x _ => htr_bdM M x),
      ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hL2_le : ∫ x in unitSquare, (trunc M x) ^ 2 ≤ ∫ x in unitSquare, (f x) ^ 2 := by
    have hiM : IntegrableOn (fun x => (trunc M x) ^ 2) unitSquare volume :=
      hf_sq.mono' ((htr_meas M).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (trunc M x), ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (htr_le_f M x) 2)
    exact setIntegral_mono_on hiM hf_sq measurableSet_unitSquare fun x _ => by
      rw [← sq_abs (trunc M x), ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (htr_le_f M x) 2
  rw [hper_eq]
  exact (integral_wickSmeared_sub_sq_le m hm hK hd (htr_meas M) (Nat.cast_nonneg M) (fun x _ => htr_bdM M x)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2_le (wickConvConst_nonneg m hm d)) (by positivity))

private lemma dirWick_pointwise_dom (m : ℝ) (hm : 0 < m) (K d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω x, |wickPoly d (dirVar m K x) (phiDir K ω x)| ≤ C * (1 + 4 * ∑ k ∈ posBox2D K, |ω k|) ^ d := by
  have h2m : 0 < 2 * m := by positivity
  have hv_nn : 0 ≤ 4 * gffVar (2 * m) K :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (gffEig_pos h2m k).le)
  obtain ⟨C, hC, hW⟩ := wickPoly_bound_uniform d hv_nn
  refine ⟨C, hC, fun ω x => (hW (dirVar m K x) (phiDir K ω x) (by
      rw [abs_of_nonneg (dirVar_nonneg hm K x)]; exact dirVar_le_four_gffVar m hm K x)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hC)⟩
  have hcut : |phiDir K ω x| ≤ 4 * ∑ k ∈ posBox2D K, |ω k| := by
    unfold phiDir linMode
    calc |∑ k ∈ posBox2D K, 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k|
        ≤ ∑ k ∈ posBox2D K, |2 * sin2D (k.1.toNat, k.2.toNat) x * ω k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ posBox2D K, 4 * |ω k| := Finset.sum_le_sum fun k _ => by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          nlinarith [abs_sin2D_le (k.1.toNat, k.2.toNat) x, abs_nonneg (ω k)]
      _ = 4 * ∑ k ∈ posBox2D K, |ω k| := (Finset.mul_sum _ _ _).symm
  linarith

/-- Exact cross-cutoff `L²` inner product of smeared Dirichlet Wick powers for any `L¹` weight `g`. -/
theorem integral_dirWick_mul_eq (m : ℝ) (hm : 0 < m) {A B : ℕ} (hAB : A ≤ B) (d : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume) :
    ∫ ω, dirWick m A d g ω * dirWick m B d g ω ∂gffMeasure (2 * m) (by positivity) =
      (d.factorial : ℝ) * ∫ x in unitSquare, ∫ y in unitSquare, (dirCov m A x y) ^ d * (g x * g y) := by
  have h2m : 0 < 2 * m := by positivity
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  let H : GFFSample → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω z =>
    (wickPoly d (dirVar m A z.1) (phiDir A ω z.1) * g z.1) *
      (wickPoly d (dirVar m B z.2) (phiDir B ω z.2) * g z.2)
  obtain ⟨CA, hCA, hbdA⟩ := dirWick_pointwise_dom m hm A d
  obtain ⟨CB, hCB, hbdB⟩ := dirWick_pointwise_dom m hm B d
  have hmem_dom : ∀ K, MemLp (fun ω : GFFSample => (1 + 4 * ∑ k ∈ posBox2D K, |ω k|) ^ d) 2 (gffMeasure (2 * m) h2m) := fun K =>
    memLp_pow_of_memLp_all (fun q hq => (memLp_const (1 : ℝ)).add
      (((memLp_finsetSum' (posBox2D K) fun k _ => (memLp_gff_eval (2 * m) h2m k q hq).norm).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul 4)) d 2 (by simp)
  have hcont_w : ∀ K, Continuous (fun p : GFFSample × (ℝ × ℝ) => wickPoly d (dirVar m K p.2) (phiDir K p.1 p.2)) := fun K => by
    have hphi_c : Continuous (fun p : GFFSample × (ℝ × ℝ) => phiDir K p.1 p.2) :=
      continuous_finsetSum _ fun k _ => ((continuous_const.mul ((continuous_sin2D _).comp continuous_snd)).mul ((continuous_apply k).comp continuous_fst))
    have hW_c : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly n q.1 q.2) := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih => match n with
        | 0 => exact continuous_const | 1 => exact continuous_snd
        | r + 2 => exact (continuous_snd.mul (ih (r + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih r (by omega)))
    exact (hW_c d).comp (((continuous_dirVar m K).comp continuous_snd).prodMk hphi_c)
  have hH_meas : Measurable (Function.uncurry H) :=
    (((hcont_w A).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (hg_meas.comp (measurable_fst.comp measurable_snd))).mul
    (((hcont_w B).measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul (hg_meas.comp (measurable_snd.comp measurable_snd)))
  have hdom_ω : Integrable (fun ω : GFFSample => (CA * (1 + 4 * ∑ k ∈ posBox2D A, |ω k|) ^ d) *
      (CB * (1 + 4 * ∑ k ∈ posBox2D B, |ω k|) ^ d)) (gffMeasure (2 * m) h2m) :=
    ((hmem_dom A).const_mul CA).integrable_mul ((hmem_dom B).const_mul CB)
  have hdom_z : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |g z.1| * |g z.2|) (ν.prod ν) :=
    hg_int.norm.mul_prod hg_int.norm
  have hH_int : Integrable (Function.uncurry H) ((gffMeasure (2 * m) h2m).prod (ν.prod ν)) :=
    (hdom_ω.mul_prod hdom_z).mono' hH_meas.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, H]; rw [abs_mul, abs_mul, abs_mul]
      calc |wickPoly d (dirVar m A p.2.1) (phiDir A p.1 p.2.1)| * |g p.2.1| *
            (|wickPoly d (dirVar m B p.2.2) (phiDir B p.1 p.2.2)| * |g p.2.2|)
          = (|wickPoly d (dirVar m A p.2.1) (phiDir A p.1 p.2.1)| * |wickPoly d (dirVar m B p.2.2) (phiDir B p.1 p.2.2)|) *
              (|g p.2.1| * |g p.2.2|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (hbdA p.1 p.2.1) (hbdB p.1 p.2.2) (abs_nonneg _) (by positivity))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [show ∫ ω, dirWick m A d g ω * dirWick m B d g ω ∂gffMeasure (2 * m) h2m = ∫ ω, ∫ z, H ω z ∂(ν.prod ν) ∂gffMeasure (2 * m) h2m from
    integral_congr_ae (Eventually.of_forall fun ω => (integral_prod_mul (f := fun x => wickPoly d (dirVar m A x) (phiDir A ω x) * g x)
      (g := fun y => wickPoly d (dirVar m B y) (phiDir B ω y) * g y)).symm), integral_integral_swap hH_int]
  have hpt : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), ∫ ω, H ω z ∂gffMeasure (2 * m) h2m =
      (d.factorial : ℝ) * ((dirCov m A z.1 z.2) ^ d * (g z.1 * g z.2)) := fun z => by
    dsimp only [H]
    rw [show (fun ω => (wickPoly d (dirVar m A z.1) (phiDir A ω z.1) * g z.1) * (wickPoly d (dirVar m B z.2) (phiDir B ω z.2) * g z.2)) =
      fun ω => (g z.1 * g z.2) * (wickPoly d (dirVar m A z.1) (phiDir A ω z.1) * wickPoly d (dirVar m B z.2) (phiDir B ω z.2)) from funext fun _ => by ring,
      integral_const_mul]
    let a : ℤ × ℤ → ℝ := fun k => if k ∈ posBox2D A then 2 * sin2D (k.1.toNat, k.2.toNat) z.1 else 0
    let b : ℤ × ℤ → ℝ := fun k => 2 * sin2D (k.1.toNat, k.2.toNat) z.2
    have hlinA : ∀ ω, phiDir A ω z.1 = linMode (posBox2D B) a ω := fun ω => by
      unfold phiDir linMode; rw [← Finset.sum_subset (posBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, hk]
    have hvA : dirVar m A z.1 = ∑ k ∈ posBox2D B, (a k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
      unfold dirVar dirCov; rw [← Finset.sum_subset (posBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, hk, sq]
    have hvB : dirVar m B z.2 = ∑ k ∈ posBox2D B, (b k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
      unfold dirVar dirCov; exact Finset.sum_congr rfl fun k _ => by simp [b, sq]
    have hcov : dirCov m A z.1 z.2 = ∑ k ∈ posBox2D B, a k * b k * (gffEig (2 * m) k)⁻¹ := by
      unfold dirCov; rw [← Finset.sum_subset (posBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, b, hk]
    simp_rw [hlinA, hvA, hvB, phiDir]; rw [integral_wickPoly_linMode_mul (2 * m) h2m (posBox2D B) a b d d, if_pos rfl, ← hcov]; ring
  simp_rw [hpt, integral_const_mul]
  rw [integral_prod (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m A z.1 z.2) ^ d * (g z.1 * g z.2))]
  have hcont_c : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (dirCov m A z.1 z.2) ^ d) :=
    (continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_sin2D _).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_sin2D _).comp continuous_snd))).mul continuous_const)).pow d
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (unitSquare ×ˢ unitSquare)).exists_bound_of_continuousOn hcont_c.continuousOn
  have hae_z : ∀ᵐ z ∂(ν.prod ν), z.1 ∈ unitSquare ∧ z.2 ∈ unitSquare :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_unitSquare.prod measurableSet_unitSquare)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
          filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy; exact ⟨hx, hy⟩)
  refine (hdom_z.const_mul (max C 0)).mono' (hcont_c.measurable.mul ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [hae_z] with z ⟨hx, hy⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hC z ⟨hx, hy⟩ : |_| ≤ C).trans (le_max_left _ _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Exact `O((K₁ + 1)⁻¹)` `L²` tail bound for Dirichlet Wick powers `dirWick m K d g`**
for EVERY `m > 0`, `K₁ ≤ K₂`, `d ≥ 1`, and measurable `g ∈ L²([0, 1]²)`. -/
theorem integral_dirWick_sub_sq_le (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    ∫ ω, (dirWick m K₂ d g ω - dirWick m K₁ d g ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) ≤
      (4 : ℝ) ^ d * wickConvConst (2 * m) d * (∫ x in unitSquare, (g x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
  have h2m : 0 < 2 * m := by positivity
  have hsub_eq : ∫ ω, (dirWick m K₂ d g ω - dirWick m K₁ d g ω) ^ 2 ∂gffMeasure (2 * m) h2m =
      (d.factorial : ℝ) * ((∫ x in unitSquare, ∫ y in unitSquare, (dirCov m K₂ x y) ^ d * (g x * g y)) -
        (∫ x in unitSquare, ∫ y in unitSquare, (dirCov m K₁ x y) ^ d * (g x * g y))) := by
    have hm1 := memLp_dirWick m hm K₁ d hg_int 2 (by simp)
    have hm2 := memLp_dirWick m hm K₂ d hg_int 2 (by simp)
    have h22 : Integrable (fun ω => dirWick m K₂ d g ω * dirWick m K₂ d g ω) (gffMeasure (2 * m) h2m) := hm2.integrable_mul hm2
    have h12 : Integrable (fun ω => 2 * (dirWick m K₁ d g ω * dirWick m K₂ d g ω)) (gffMeasure (2 * m) h2m) := (hm1.integrable_mul hm2).const_mul 2
    have h11 : Integrable (fun ω => dirWick m K₁ d g ω * dirWick m K₁ d g ω) (gffMeasure (2 * m) h2m) := hm1.integrable_mul hm1
    have hsub1 : Integrable (fun ω => dirWick m K₂ d g ω * dirWick m K₂ d g ω - 2 * (dirWick m K₁ d g ω * dirWick m K₂ d g ω)) (gffMeasure (2 * m) h2m) := h22.sub h12
    rw [show (fun ω => (dirWick m K₂ d g ω - dirWick m K₁ d g ω) ^ 2) =
        fun ω => (dirWick m K₂ d g ω * dirWick m K₂ d g ω - 2 * (dirWick m K₁ d g ω * dirWick m K₂ d g ω)) +
          dirWick m K₁ d g ω * dirWick m K₁ d g ω from funext fun _ => by ring,
      integral_add hsub1 h11, integral_sub h22 h12, integral_const_mul,
      integral_dirWick_mul_eq m hm le_rfl d hg_meas hg_int,
      integral_dirWick_mul_eq m hm hK d hg_meas hg_int,
      integral_dirWick_mul_eq m hm le_rfl d hg_meas hg_int]; ring
  let J : (Fin d → ℤ × ℤ) → ℝ := fun p =>
    ∫ x in unitSquare, (∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x
  have hI_eq : ∀ K : ℕ, ∫ x in unitSquare, ∫ y in unitSquare, (dirCov m K x y) ^ d * (g x * g y) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K), (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := fun K => by
    have htrig_int : ∀ p : Fin d → ℤ × ℤ, IntegrableOn (fun x : ℝ × ℝ =>
        (∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) unitSquare volume := fun p =>
      hg_int.norm.mono' ((by fun_prop : Continuous _).measurable.mul hg_meas).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          refine mul_le_of_le_one_left (abs_nonneg _) ?_
          rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
    have hIy : ∀ x : ℝ × ℝ, ∫ y in unitSquare, (dirCov m K x y) ^ d * (g x * g y) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K), ((∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * J p) *
          ((∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) := fun x => by
      have hrew : (fun y : ℝ × ℝ => (dirCov m K x y) ^ d * (g x * g y)) = fun y =>
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K),
            ((∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) *
              ((∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x)) *
            ((∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * y.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * y.2)) * g y) := funext fun y => by
        rw [dirCov_eq_box_sin, Finset.sum_pow', Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_; simp_rw [Finset.prod_mul_distrib]; ring
      rw [hrew, integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
      exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
    simp_rw [hIy]
    rw [integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
  let gFold : ℝ × ℝ → ℝ := if Even d then gEven g else gOdd g
  have hgFold_meas : Measurable gFold := by
    dsimp only [gFold]; split_ifs
    · exact hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd))
    · exact ((measurable_signFold1D.comp measurable_fst).mul (measurable_signFold1D.comp measurable_snd)).mul
        (hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd)))
  have hgFold_abs : ∀ u, |gFold u| = |gEven g u| := fun u => by
    dsimp only [gFold]; split_ifs
    · rfl
    · simp only [gOdd, abs_mul, abs_signFold1D, one_mul]
  have hgEven_int := (integral_unitSquare_gEven_L1 hg_int).1
  have hgEven_sq := integral_unitSquare_gEven_L1 hg_sq
  have hgFold_int : IntegrableOn gFold unitSquare volume :=
    hgEven_int.norm.mono' hgFold_meas.aestronglyMeasurable (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, Real.norm_eq_abs, hgFold_abs])
  have hgFold_sq : IntegrableOn (fun u => (gFold u) ^ 2) unitSquare volume ∧
      ∫ u in unitSquare, (gFold u) ^ 2 = ∫ x in unitSquare, (g x) ^ 2 := by
    have hsq_eq : (fun u => (gFold u) ^ 2) = gEven (fun x => (g x) ^ 2) := funext fun u => by
      rw [← sq_abs, hgFold_abs, sq_abs]; rfl
    rw [hsq_eq]; exact hgEven_sq
  let sgn : Bool → ℤ := fun b => if b then 1 else -1
  let sgnC : Bool → ℂ := fun b => if b then 1 else -1
  let signApp : (Bool × Bool) → (ℤ × ℤ) → ℤ × ℤ := fun ε k => (sgn ε.1 * k.1, sgn ε.2 * k.2)
  have hJ_bd : ∀ p : Fin d → ℤ × ℤ, (J p) ^ 2 ≤
      ((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := fun p => by
    have hpow_sgn : ∀ u : ℝ × ℝ, (signFold1D u.1 * signFold1D u.2) ^ d * gEven g u = gFold u := fun u => by
      have hsq : (signFold1D u.1 * signFold1D u.2) ^ 2 = 1 := by rw [mul_pow, signFold1D_sq, signFold1D_sq, one_mul]
      dsimp only [gFold]; split_ifs with hev
      · obtain ⟨k, rfl⟩ := hev; rw [show k + k = 2 * k by omega, pow_mul, hsq, one_pow, one_mul]
      · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hev
        rw [pow_succ, pow_mul, hsq, one_pow, one_mul]; rfl
    have hJ_fold : J p = ∫ u in unitSquare,
        (∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) * Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u := by
      have hfn : (fun u : ℝ × ℝ => (∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u) =
          gEven (fun x => (∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) *
            Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) := funext fun u => by
        have hpr : ∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * fold1D u.1) * Real.sin (Real.pi * ((p i).2 : ℝ) * fold1D u.2) =
            (signFold1D u.1 * signFold1D u.2) ^ d *
              ∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) * Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2) := by
          simp_rw [sin_pi_mul_fold1D]
          have hpair : ∀ i : Fin d, signFold1D u.1 * Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
              (signFold1D u.2 * Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) =
              (signFold1D u.1 * signFold1D u.2) *
                (Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) * Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) := fun _ => by ring
          simp_rw [hpair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
        change _ = (∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * fold1D u.1) *
          Real.sin (Real.pi * ((p i).2 : ℝ) * fold1D u.2)) * gEven g u
        rw [hpr, ← hpow_sgn u]; ring
      rw [hfn]
      have hint_base : IntegrableOn (fun x => (∏ i : Fin d, Real.sin (Real.pi * ((p i).1 : ℝ) * x.1) *
          Real.sin (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) unitSquare volume :=
        hg_int.norm.mono' ((by fun_prop : Continuous _).measurable.mul hg_meas).aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
              rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
      exact (integral_unitSquare_gEven_L1 hint_base).2.symm
    have hJC : ((J p : ℝ) : ℂ) = ((-4 : ℂ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool,
        (∏ i : Fin d, sgnC (σ i).1 * sgnC (σ i).2) * fHat gFold (∑ i : Fin d, signApp (σ i) (p i)) := by
      have hint_J : IntegrableOn (fun u : ℝ × ℝ => (∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
          Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u) unitSquare volume :=
        hgFold_int.norm.mono' ((by fun_prop : Continuous _).measurable.mul hgFold_meas).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; refine mul_le_of_le_one_left (abs_nonneg _) ?_
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
              rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _))
      rw [hJ_fold, show ((∫ u in unitSquare, (∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
          Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u : ℝ) : ℂ) =
          ∫ u in unitSquare, (((∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hint_J).symm]
      have hsin_c : ∀ (k : ℤ × ℤ) (u : ℝ × ℝ),
          ((Real.sin (2 * Real.pi * (k.1 : ℝ) * u.1) * Real.sin (2 * Real.pi * (k.2 : ℝ) * u.2) : ℝ) : ℂ) =
          (-4 : ℂ)⁻¹ * ∑ ε : Bool × Bool, (sgnC ε.1 * sgnC ε.2) *
            Complex.exp (2 * Real.pi * Complex.I * (((signApp ε k).1 : ℂ) * u.1 + ((signApp ε k).2 : ℂ) * u.2)) := fun k u => by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, signApp, sgn, sgnC, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
          Complex.ofReal_mul, Complex.ofReal_sin, Complex.sin]
        push_cast
        have h1 : Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * u.1 + (k.2 : ℂ) * u.2)) =
            Complex.exp (2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I) * Complex.exp (2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * u.1 + -((k.2 : ℂ) * u.2))) =
            Complex.exp (2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I) * Complex.exp (-(2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h3 : Complex.exp (2 * Real.pi * Complex.I * (-((k.1 : ℂ) * u.1) + (k.2 : ℂ) * u.2)) =
            Complex.exp (-(2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I)) * Complex.exp (2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; ring
        have h4 : Complex.exp (2 * Real.pi * Complex.I * (-((k.1 : ℂ) * u.1) + -((k.2 : ℂ) * u.2))) =
            Complex.exp (-(2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I)) * Complex.exp (-(2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I)) := by
          rw [← Complex.exp_add]; congr 1; ring
        simp only [neg_mul] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4]
        set E1 := Complex.exp (2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I)
        set E1n := Complex.exp (-(2 * Real.pi * (k.1 : ℂ) * u.1 * Complex.I))
        set E2 := Complex.exp (2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I)
        set E2n := Complex.exp (-(2 * Real.pi * (k.2 : ℂ) * u.2 * Complex.I))
        linear_combination (E1n - E1) * (E2n - E2) / 4 * Complex.I_sq
      have hrew : (fun u : ℝ × ℝ => (((∏ i : Fin d, Real.sin (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.sin (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gFold u : ℝ) : ℂ)) =
          fun u => ((-4 : ℂ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, (∏ i : Fin d, sgnC (σ i).1 * sgnC (σ i).2) *
            ((gFold u : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((∑ i : Fin d, signApp (σ i) (p i)).1 : ℂ) * u.1 +
              ((∑ i : Fin d, signApp (σ i) (p i)).2 : ℂ) * u.2))) := funext fun u => by
        rw [Complex.ofReal_mul, Complex.ofReal_prod]; simp_rw [hsin_c, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum]
        rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
        have harg : ∑ i : Fin d, 2 * Real.pi * Complex.I * (((signApp (σ i) (p i)).1 : ℂ) * u.1 + ((signApp (σ i) (p i)).2 : ℂ) * u.2) =
            2 * Real.pi * Complex.I * (((∑ i : Fin d, signApp (σ i) (p i)).1 : ℂ) * u.1 + ((∑ i : Fin d, signApp (σ i) (p i)).2 : ℂ) * u.2) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
        rw [harg]; rw [← Finset.prod_mul_distrib]; ring
      have hint_σ : ∀ σ : Fin d → Bool × Bool, IntegrableOn (fun u : ℝ × ℝ => (gFold u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((∑ i : Fin d, signApp (σ i) (p i)).1 : ℂ) * u.1 +
            ((∑ i : Fin d, signApp (σ i) (p i)).2 : ℂ) * u.2))) unitSquare volume := fun σ =>
        hgFold_int.norm.mono' ((Complex.continuous_ofReal.measurable.comp hgFold_meas).mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable
          (Eventually.of_forall fun u => by
            rw [norm_mul, show 2 * Real.pi * Complex.I * (((∑ i, signApp (σ i) (p i)).1 : ℂ) * u.1 +
                ((∑ i, signApp (σ i) (p i)).2 : ℂ) * u.2) =
              ((2 * Real.pi * (((∑ i, signApp (σ i) (p i)).1 : ℝ) * u.1 + ((∑ i, signApp (σ i) (p i)).2 : ℝ) * u.2) : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs])
      rw [hrew, integral_const_mul, integral_finsetSum _ fun σ _ => (hint_σ σ).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun σ _ => by rw [integral_const_mul]; rfl
    have hnsq : (J p) ^ 2 = ‖((J p : ℝ) : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm4 : ‖(-4 : ℂ)‖ = 4 := by rw [norm_neg, Complex.norm_ofNat]
    have hsgn_norm : ∀ σ : Fin d → Bool × Bool, ‖∏ i : Fin d, sgnC (σ i).1 * sgnC (σ i).2‖ = 1 := fun σ => by
      rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by
        rw [norm_mul]; cases (σ i).1 <;> cases (σ i).2 <;> simp [sgnC]
    rw [hnsq, hJC, norm_mul, norm_inv, norm_pow, hnorm4, mul_pow, inv_pow]
    have hcs : (∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖) ^ 2 ≤
        (4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool × Bool))
        (fun _ => (1 : ℝ)) (fun σ => ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖)
      have hcard : ((Finset.univ : Finset (Fin d → Bool × Bool)).card : ℝ) = (4 : ℝ) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; norm_num
      simpa [hcard] using h1
    have htri : ‖∑ σ : Fin d → Bool × Bool, (∏ i : Fin d, sgnC (σ i).1 * sgnC (σ i).2) *
          fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 ≤
        (4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2).trans hcs
      exact Finset.sum_congr rfl fun σ _ => by rw [norm_mul, hsgn_norm σ, one_mul]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    calc (((4 : ℝ) ^ d) ^ 2)⁻¹ * ‖_‖ ^ 2
        ≤ (((4 : ℝ) ^ d) ^ 2)⁻¹ * ((4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
          field_simp [h4pos.ne']
  rw [hsub_eq, hI_eq K₂, hI_eq K₁]
  let P₁ := Fintype.piFinset (fun _ : Fin d => box2D K₁)
  let P₂ := Fintype.piFinset (fun _ : Fin d => box2D K₂)
  have hsub : P₁ ⊆ P₂ := fun p hp => Fintype.mem_piFinset.mpr fun i => box2D_mono hK (Fintype.mem_piFinset.mp hp i)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hterm_le : ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 ≤
      ∑ σ : Fin d → Bool × Bool, ∑ p ∈ P₂ \ P₁,
        (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    calc (4 : ℝ) ^ d * (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2
        ≤ (4 : ℝ) ^ d * (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) *
            (((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hJ_bd p) (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos h2m _).le))
      _ = (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ∑ σ : Fin d → Bool × Bool, ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
          field_simp [h4pos.ne']
  have hσ_eq : ∀ σ : Fin d → Bool × Bool,
      ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ‖fHat gFold (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 =
      ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) * ‖fHat gFold (∑ i : Fin d, q i)‖ ^ 2 := fun σ => by
    have hinv : ∀ ε k, signApp ε (signApp ε k) = k := fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ => by cases b₁ <;> cases b₂ <;> simp [signApp, sgn]
    have hbox : ∀ K ε k, k ∈ box2D K → signApp ε k ∈ box2D K := fun K ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ hk => by
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; cases b₁ <;> cases b₂ <;> simp [signApp, sgn] <;> omega
    have heig : ∀ ε k, gffEig (2 * m) (signApp ε k) = gffEig (2 * m) k := fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ => by
      unfold gffEig; cases b₁ <;> cases b₂ <;> simp [signApp, sgn]
    refine Finset.sum_nbij (fun p i => signApp (σ i) (p i)) (fun p hp => ?_) (fun p₁ _ p₂ _ h => funext fun i => by
        have := congrFun h i; simpa [hinv] using congrArg (signApp (σ i)) this)
      (fun q hq => ⟨fun i => signApp (σ i) (q i), ?_, funext fun i => hinv (σ i) (q i)⟩) fun p _ => ?_
    · rw [Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp ⊢
      exact ⟨fun i => hbox K₂ (σ i) (p i) (hp.1 i), fun h1 => hp.2 fun i => by simpa [hinv] using hbox K₁ (σ i) _ (h1 i)⟩
    · rw [Finset.mem_coe, Finset.mem_sdiff, Fintype.mem_piFinset, Fintype.mem_piFinset] at hq ⊢
      exact ⟨fun i => hbox K₂ (σ i) (q i) (hq.1 i), fun h1 => hq.2 fun i => by simpa [hinv] using hbox K₁ (σ i) _ (h1 i)⟩
    · congr 1; exact Finset.prod_congr rfl fun i _ => by rw [heig]
  simp_rw [hσ_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul] at hterm_le
  have hconv := convSum_tail_le_L2 (2 * m) h2m hK hd hgFold_meas hgFold_int hgFold_sq.1
  rw [hgFold_sq.2] at hconv
  calc (d.factorial : ℝ) * ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2
      ≤ (d.factorial : ℝ) * (((2 * 2) ^ d : ℕ) * ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) *
          ‖fHat gFold (∑ i : Fin d, q i)‖ ^ 2) := mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ d * ((d.factorial : ℝ) * ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) *
          ‖fHat gFold (∑ i : Fin d, q i)‖ ^ 2) := by norm_num; ring
    _ ≤ (4 : ℝ) ^ d * (wickConvConst (2 * m) d * (∫ x in unitSquare, (g x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = _ := by ring

/-! ### 2. Continuum `L²` Dirichlet Wick Limits -/

/-- The `L²(gffMeasure (2 * m))` equivalence class of `dirWick m K d g`. -/
def dirWickLp (m : ℝ) (hm : 0 < m) (K d : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_int : IntegrableOn g unitSquare volume) : Lp ℝ 2 (gffMeasure (2 * m) (by positivity)) :=
  (memLp_dirWick m hm K d hg_int 2 (by simp)).toLp (dirWick m K d g)

theorem norm_sq_dirWickLp_sub_le (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    ‖dirWickLp m hm K₂ d hg_int - dirWickLp m hm K₁ d hg_int‖ ^ 2 ≤
      (4 : ℝ) ^ d * wickConvConst (2 * m) d * (∫ x in unitSquare, (g x) ^ 2) * ((K₁ : ℝ) + 1)⁻¹ := by
  have hsq : ‖dirWickLp m hm K₂ d hg_int - dirWickLp m hm K₁ d hg_int‖ ^ 2 =
      ∫ ω, (dirWick m K₂ d g ω - dirWick m K₁ d g ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (dirWickLp m hm K₂ d hg_int) (dirWickLp m hm K₁ d hg_int),
      MemLp.coeFn_toLp (memLp_dirWick m hm K₂ d hg_int 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick m hm K₁ d hg_int 2 (by simp))] with ω hsub h2 h1
    rw [hsub, Pi.sub_apply]; dsimp only [dirWickLp]; rw [h2, h1, RCLike.inner_apply, conj_trivial, sq]
  rw [hsq]; exact integral_dirWick_sub_sq_le m hm hK hd hg_meas hg_int hg_sq

theorem exists_tendsto_dirWickLp (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    ∃ L : Lp ℝ 2 (gffMeasure (2 * m) (by positivity)),
      Tendsto (fun K : ℕ => dirWickLp m hm K d hg_int) atTop (nhds L) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]; intro ε hε
  set C : ℝ := (4 : ℝ) ^ d * wickConvConst (2 * m) d * (∫ x in unitSquare, (g x) ^ 2)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by positivity) (wickConvConst_nonneg (2 * m) (by positivity) d))
    (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε ^ 2)
  refine ⟨N₀, fun a ha b hb => ?_⟩
  have hpair : ∀ {u v : ℕ}, N₀ ≤ u → u ≤ v →
      dist (dirWickLp m hm v d hg_int) (dirWickLp m hm u d hg_int) < ε := fun {u v} hu huv => by
    rw [dist_eq_norm]
    have hle := norm_sq_dirWickLp_sub_le m hm huv hd hg_meas hg_int hg_sq
    have h1 : C / ε ^ 2 < (u : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ u + 1))
    have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
    have hC_lt : C * ((u : ℝ) + 1)⁻¹ < ε ^ 2 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
    have hsq_lt : ‖dirWickLp m hm v d hg_int - dirWickLp m hm u d hg_int‖ ^ 2 < ε ^ 2 := lt_of_le_of_lt hle hC_lt
    nlinarith [norm_nonneg (dirWickLp m hm v d hg_int - dirWickLp m hm u d hg_int)]
  rcases le_total a b with hab | hba
  · rw [dist_comm]; exact hpair ha hab
  · exact hpair hb hba

/-- Unique continuum `L²` limit of `dirWick m K d g` for `d ≥ 1` and `g ∈ L²([0, 1]²)`. -/
def dirWickLimit (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    Lp ℝ 2 (gffMeasure (2 * m) (by positivity)) :=
  Classical.choose (exists_tendsto_dirWickLp m hm hd hg_meas hg_int hg_sq)

theorem tendsto_dirWickLp (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    Tendsto (fun K : ℕ => dirWickLp m hm K d hg_int) atTop
      (nhds (dirWickLimit m hm hd hg_meas hg_int hg_sq)) :=
  Classical.choose_spec (exists_tendsto_dirWickLp m hm hd hg_meas hg_int hg_sq)

/-- Canonical measurable representative of `dirWickLimit`. -/
def dirWickLimitRep (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) : GFFSample → ℝ :=
  (Lp.aestronglyMeasurable (dirWickLimit m hm hd hg_meas hg_int hg_sq)).mk _

theorem measurable_dirWickLimitRep (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    Measurable (dirWickLimitRep m hm hd hg_meas hg_int hg_sq) :=
  (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable

theorem dirWickLimitRep_ae_eq (m : ℝ) (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_int : IntegrableOn g unitSquare volume)
    (hg_sq : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    dirWickLimitRep m hm hd hg_meas hg_int hg_sq =ᵐ[gffMeasure (2 * m) (by positivity)]
      (dirWickLimit m hm hd hg_meas hg_int hg_sq : GFFSample → ℝ) :=
  (Lp.aestronglyMeasurable _).ae_eq_mk.symm

end

end SymmetryPhysics.QFT2D.Phi42D
