/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DNeumannBase

/-!
# Uniform Single-Square Quartic+Cubic Neumann Nelson Estimate

Establishes the uniform Nelson exponential integrability bound for the combined quartic+cubic
Neumann interaction `lam * ∫ :φ_{Neu, K}⁴: - β * ∫ :φ_{Neu, K}³: g` on `[0, 1]²`:

1. **`O((K + 1)⁻¹)` `L²` tail rate (`integral_neuWick_sub_sq_le`):** reduces the Neumann Wick tail
   error to `integral_wickSmeared_sub_sq_le` for the even-folded test function `gEven g`.
2. **Uniform Neumann Nelson estimate (`integrable_exp_neuQuarticCubic_uniform`):** combines
   `IsModePoly` hypercontractivity (`gff_hypercontractivity_modePoly`) with
   `nelson_exp_integrable_abstract` to bound `∫ exp (-(lam V_{Neu,K} - β W_{Neu,K}^{(3)}(g)))`
   by `neuExpBound m lam β`, uniformly in `K : ℕ` and every measurable `|g| ≤ 1`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. `O((K + 1)⁻¹)` `L²` Tail Rate for Smeared Neumann Wick Powers -/

private lemma integral_neuWick_mul_eq (m : ℝ) (hm : 0 < m) {A B : ℕ} (hAB : A ≤ B) (d : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ 1) :
    ∫ ω, neuWick m A d g ω * neuWick m B d g ω ∂gffMeasure (2 * m) (by positivity) =
      (d.factorial : ℝ) * ∫ x in unitSquare, ∫ y in unitSquare, (neuCov m A x y) ^ d * (g x * g y) := by
  have h2m : 0 < 2 * m := by positivity
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  let H : GFFSample → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω z =>
    (wickPoly d (neuVar m A z.1) (phiNeu A ω z.1) * g z.1) *
      (wickPoly d (neuVar m B z.2) (phiNeu B ω z.2) * g z.2)
  have hdom_bd : ∀ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ ω x,
      |wickPoly d (neuVar m K x) (phiNeu K ω x)| ≤ C * (1 + 4 * ∑ k ∈ natBox2D K, |ω k|) ^ d := fun K => by
    have hv_nn : 0 ≤ 4 * gffVar (2 * m) K :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (gffEig_pos h2m k).le)
    have hv_bd : ∀ x, |neuVar m K x| ≤ 4 * gffVar (2 * m) K := fun x => by
      rw [abs_of_nonneg (neuVar_nonneg hm K x)]; exact neuVar_le_four_gffVar m hm K x
    have hW_bd : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ v t : ℝ, |v| ≤ 4 * gffVar (2 * m) K → |wickPoly n v t| ≤ C * (1 + |t|) ^ n := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih => match n with
        | 0 => exact ⟨1, zero_le_one, fun _ _ _ => by simp [wickPoly]⟩
        | 1 => exact ⟨1, zero_le_one, fun _ t _ => by simp [wickPoly]⟩
        | r + 2 =>
          obtain ⟨C₁, hC₁, h1⟩ := ih (r + 1) (by omega); obtain ⟨C₂, hC₂, h2⟩ := ih r (by omega)
          refine ⟨C₁ + ((r + 1 : ℕ) : ℝ) * (4 * gffVar (2 * m) K) * C₂,
            add_nonneg hC₁ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv_nn) hC₂), fun v t hv => ?_⟩
          rw [wickPoly]
          have h1t : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
          have h1p : (1 + |t|) ^ r ≤ (1 + |t|) ^ (r + 2) := pow_le_pow_right₀ h1t (by omega)
          have h2p : |t| * (1 + |t|) ^ (r + 1) ≤ (1 + |t|) ^ (r + 2) :=
            (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith [abs_nonneg t]) _)).trans_eq
              (pow_succ' _ _).symm
          have hsub : |t * wickPoly (r + 1) v t - ((r + 1 : ℕ) : ℝ) * v * wickPoly r v t| ≤
              |t| * |wickPoly (r + 1) v t| + ((r + 1 : ℕ) : ℝ) * |v| * |wickPoly r v t| :=
            (abs_sub _ _).trans_eq (by
              congr 1
              · exact abs_mul _ _
              · rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (r + 1))])
          have ha := mul_le_mul_of_nonneg_left (h1 v t hv) (abs_nonneg t)
          have hb := mul_le_mul (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) (r + 1))) (h2 v t hv)
            (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg (α := ℝ) (r + 1)) hv_nn)
          have ha' : |t| * (C₁ * (1 + |t|) ^ (r + 1)) ≤ C₁ * (1 + |t|) ^ (r + 2) := by
            rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h2p hC₁
          have hb' : ((r + 1 : ℕ) : ℝ) * (4 * gffVar (2 * m) K) * (C₂ * (1 + |t|) ^ r) ≤
              ((r + 1 : ℕ) : ℝ) * (4 * gffVar (2 * m) K) * C₂ * (1 + |t|) ^ (r + 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left h1p (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hv_nn) hC₂)
          linarith
    obtain ⟨C, hC, hb⟩ := hW_bd d
    refine ⟨C, hC, fun ω x => (hb (neuVar m K x) (phiNeu K ω x) (hv_bd x)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hC)⟩
    have hcut : |phiNeu K ω x| ≤ 4 * ∑ k ∈ natBox2D K, |ω k| := by
      unfold phiNeu linMode
      calc |∑ k ∈ natBox2D K, 2 * cos2D (k.1.toNat, k.2.toNat) x * ω k|
          ≤ ∑ k ∈ natBox2D K, |2 * cos2D (k.1.toNat, k.2.toNat) x * ω k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ natBox2D K, 4 * |ω k| := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            nlinarith [abs_cos2D_le (k.1.toNat, k.2.toNat) x, abs_nonneg (ω k)]
        _ = 4 * ∑ k ∈ natBox2D K, |ω k| := (Finset.mul_sum _ _ _).symm
    linarith
  obtain ⟨CA, hCA, hbdA⟩ := hdom_bd A; obtain ⟨CB, hCB, hbdB⟩ := hdom_bd B
  have hmem_dom : ∀ K, MemLp (fun ω : GFFSample => (1 + 4 * ∑ k ∈ natBox2D K, |ω k|) ^ d) 2 (gffMeasure (2 * m) h2m) := fun K => by
    have hsum_all : ∀ (s : Finset (ℤ × ℤ)) (q : ℝ≥0∞), q ≠ ∞ →
        MemLp (fun ω : GFFSample => ∑ k ∈ s, |ω k|) q (gffMeasure (2 * m) h2m) := fun s q hq => by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact memLp_const (0 : ℝ)
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((memLp_gff_eval (2 * m) h2m a q hq).norm.ae_eq
          (Eventually.of_forall fun _ => Real.norm_eq_abs _)).add ih
    exact memLp_pow_of_memLp_all (fun q hq => (memLp_const (1 : ℝ)).add ((hsum_all (natBox2D K) q hq).const_mul 4)) d 2 (by simp)
  have hcont_w : ∀ K, Continuous (fun p : GFFSample × (ℝ × ℝ) => wickPoly d (neuVar m K p.2) (phiNeu K p.1 p.2)) := fun K => by
    have hphi_c : Continuous (fun p : GFFSample × (ℝ × ℝ) => phiNeu K p.1 p.2) :=
      continuous_finsetSum _ fun k _ => ((continuous_const.mul ((continuous_cos2D _).comp continuous_snd)).mul ((continuous_apply k).comp continuous_fst))
    have hW_c : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly n q.1 q.2) := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ih => match n with
        | 0 => exact continuous_const
        | 1 => exact continuous_snd
        | r + 2 => exact (continuous_snd.mul (ih (r + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih r (by omega)))
    exact (hW_c d).comp (((continuous_neuVar m K).comp continuous_snd).prodMk hphi_c)
  have hH_meas : Measurable (Function.uncurry H) :=
    (((hcont_w A).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (hg_meas.comp (measurable_fst.comp measurable_snd))).mul
    (((hcont_w B).measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul (hg_meas.comp (measurable_snd.comp measurable_snd)))
  have hae_z : ∀ᵐ z ∂(ν.prod ν), z.1 ∈ unitSquare ∧ z.2 ∈ unitSquare :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_unitSquare.prod measurableSet_unitSquare)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
          filter_upwards [ae_restrict_mem measurableSet_unitSquare] with y hy; exact ⟨hx, hy⟩)
  have hH_int : Integrable (Function.uncurry H) ((gffMeasure (2 * m) h2m).prod (ν.prod ν)) := by
    refine ((((hmem_dom A).const_mul CA).integrable_mul ((hmem_dom B).const_mul CB)).comp_fst (ν := ν.prod ν)).mono'
      hH_meas.aestronglyMeasurable ?_
    filter_upwards [(Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod (measurableSet_unitSquare.prod measurableSet_unitSquare))).mpr
      (Eventually.of_forall fun ω => hae_z.mono fun z hz => ⟨trivial, hz⟩)] with p ⟨_, hx, hy⟩
    rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, H]; rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hg_bd p.2.1 hx)).trans (hbdA p.1 p.2.1))
      ((mul_le_of_le_one_right (abs_nonneg _) (hg_bd p.2.2 hy)).trans (hbdB p.1 p.2.2)) (by positivity) (by positivity)
  rw [show ∫ ω, neuWick m A d g ω * neuWick m B d g ω ∂gffMeasure (2 * m) h2m = ∫ ω, ∫ z, H ω z ∂(ν.prod ν) ∂gffMeasure (2 * m) h2m from
    integral_congr_ae (Eventually.of_forall fun ω => (integral_prod_mul (f := fun x => wickPoly d (neuVar m A x) (phiNeu A ω x) * g x)
      (g := fun y => wickPoly d (neuVar m B y) (phiNeu B ω y) * g y)).symm), integral_integral_swap hH_int]
  have hpt : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), ∫ ω, H ω z ∂gffMeasure (2 * m) h2m =
      (d.factorial : ℝ) * ((neuCov m A z.1 z.2) ^ d * (g z.1 * g z.2)) := fun z => by
    dsimp only [H]
    rw [show (fun ω => (wickPoly d (neuVar m A z.1) (phiNeu A ω z.1) * g z.1) * (wickPoly d (neuVar m B z.2) (phiNeu B ω z.2) * g z.2)) =
      fun ω => (g z.1 * g z.2) * (wickPoly d (neuVar m A z.1) (phiNeu A ω z.1) * wickPoly d (neuVar m B z.2) (phiNeu B ω z.2)) from funext fun _ => by ring,
      integral_const_mul]
    let a : ℤ × ℤ → ℝ := fun k => if k ∈ natBox2D A then 2 * cos2D (k.1.toNat, k.2.toNat) z.1 else 0
    let b : ℤ × ℤ → ℝ := fun k => 2 * cos2D (k.1.toNat, k.2.toNat) z.2
    have hlinA : ∀ ω, phiNeu A ω z.1 = linMode (natBox2D B) a ω := fun ω => by
      unfold phiNeu linMode; rw [← Finset.sum_subset (natBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, hk]
    have hvA : neuVar m A z.1 = ∑ k ∈ natBox2D B, (a k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
      unfold neuVar neuCov; rw [← Finset.sum_subset (natBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, hk, sq]
    have hvB : neuVar m B z.2 = ∑ k ∈ natBox2D B, (b k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
      unfold neuVar neuCov; exact Finset.sum_congr rfl fun k _ => by simp [b, sq]
    have hcov : neuCov m A z.1 z.2 = ∑ k ∈ natBox2D B, a k * b k * (gffEig (2 * m) k)⁻¹ := by
      unfold neuCov; rw [← Finset.sum_subset (natBox2D_mono hAB) fun k _ hk => by simp [a, hk]]
      exact Finset.sum_congr rfl fun k hk => by simp [a, b, hk]
    simp_rw [hlinA, hvA, hvB, phiNeu]; rw [integral_wickPoly_linMode_mul (2 * m) h2m (natBox2D B) a b d d, if_pos rfl, ← hcov]; ring
  simp_rw [hpt, integral_const_mul]
  rw [integral_prod (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => (neuCov m A z.1 z.2) ^ d * (g z.1 * g z.2))]
  have hcont_c : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (neuCov m A z.1 z.2) ^ d) :=
    (continuous_finsetSum _ fun _ _ => (((continuous_const.mul ((continuous_cos2D _).comp continuous_fst)).mul
      (continuous_const.mul ((continuous_cos2D _).comp continuous_snd))).mul continuous_const)).pow d
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc) :
    IsCompact (unitSquare ×ˢ unitSquare)).exists_bound_of_continuousOn hcont_c.continuousOn
  refine (integrable_const (max C 0)).mono' (hcont_c.measurable.mul ((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards [hae_z] with z ⟨hx, hy⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ (hg_bd z.1 hx) (abs_nonneg _) (hg_bd z.2 hy))).trans
    ((by simpa [Real.norm_eq_abs] using hC z ⟨hx, hy⟩ : |_| ≤ C).trans (le_max_left _ _))

/-- **Exact `O((K₁ + 1)⁻¹)` `L²` tail bound for Neumann Wick powers `neuWick m K d g` (`d ≥ 1`).** -/
theorem integral_neuWick_sub_sq_le (m : ℝ) (hm : 0 < m) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {d : ℕ} (hd : 1 ≤ d)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ 1) :
    ∫ ω, (neuWick m K₂ d g ω - neuWick m K₁ d g ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) ≤
      (4 : ℝ) ^ d * wickConvConst (2 * m) d * ((K₁ : ℝ) + 1)⁻¹ := by
  have h2m : 0 < 2 * m := by positivity
  have hsub_eq : ∫ ω, (neuWick m K₂ d g ω - neuWick m K₁ d g ω) ^ 2 ∂gffMeasure (2 * m) h2m =
      (d.factorial : ℝ) * ((∫ x in unitSquare, ∫ y in unitSquare, (neuCov m K₂ x y) ^ d * (g x * g y)) -
        (∫ x in unitSquare, ∫ y in unitSquare, (neuCov m K₁ x y) ^ d * (g x * g y))) := by
    have hm1 := memLp_neuWick m hm K₁ d hg_meas hg_bd 2 (by simp)
    have hm2 := memLp_neuWick m hm K₂ d hg_meas hg_bd 2 (by simp)
    have h22 : Integrable (fun ω => neuWick m K₂ d g ω * neuWick m K₂ d g ω) (gffMeasure (2 * m) h2m) := hm2.integrable_mul hm2
    have h12 : Integrable (fun ω => 2 * (neuWick m K₁ d g ω * neuWick m K₂ d g ω)) (gffMeasure (2 * m) h2m) := (hm1.integrable_mul hm2).const_mul 2
    have h11 : Integrable (fun ω => neuWick m K₁ d g ω * neuWick m K₁ d g ω) (gffMeasure (2 * m) h2m) := hm1.integrable_mul hm1
    have h22_sub : Integrable (fun ω => neuWick m K₂ d g ω * neuWick m K₂ d g ω - 2 * (neuWick m K₁ d g ω * neuWick m K₂ d g ω)) (gffMeasure (2 * m) h2m) := h22.sub h12
    rw [show (fun ω => (neuWick m K₂ d g ω - neuWick m K₁ d g ω) ^ 2) =
        fun ω => (neuWick m K₂ d g ω * neuWick m K₂ d g ω - 2 * (neuWick m K₁ d g ω * neuWick m K₂ d g ω)) +
          neuWick m K₁ d g ω * neuWick m K₁ d g ω from funext fun _ => by ring,
      integral_add h22_sub h11, integral_sub h22 h12, integral_const_mul,
      integral_neuWick_mul_eq m hm le_rfl d hg_meas hg_bd,
      integral_neuWick_mul_eq m hm hK d hg_meas hg_bd,
      integral_neuWick_mul_eq m hm le_rfl d hg_meas hg_bd]; ring
  let J : (Fin d → ℤ × ℤ) → ℝ := fun p =>
    ∫ x in unitSquare, (∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) * Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)) * g x
  have hI_eq : ∀ K : ℕ, ∫ x in unitSquare, ∫ y in unitSquare, (neuCov m K x y) ^ d * (g x * g y) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K), (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 := fun K => by
    have htrig_int : ∀ p : Fin d → ℤ × ℤ, IntegrableOn (fun x : ℝ × ℝ =>
        (∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) * Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) unitSquare volume := fun p =>
      (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        ((by fun_prop : Continuous fun x : ℝ × ℝ => ∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) *
          Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)).measurable.mul hg_meas).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_of_le_one_right (abs_nonneg _) (hg_bd x hx)).trans ?_
          rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
            rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
    have hIy : ∀ x : ℝ × ℝ, ∫ y in unitSquare, (neuCov m K x y) ^ d * (g x * g y) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K), ((∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * J p) *
          ((∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) * Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) := fun x => by
      have hrew : (fun y : ℝ × ℝ => (neuCov m K x y) ^ d * (g x * g y)) = fun y =>
          ∑ p ∈ Fintype.piFinset (fun _ : Fin d => box2D K),
            ((∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) *
              ((∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) * Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)) * g x)) *
            ((∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * y.1) * Real.cos (Real.pi * ((p i).2 : ℝ) * y.2)) * g y) := funext fun y => by
        rw [neuCov_eq_box_cos, Finset.sum_pow', Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_; simp_rw [Finset.prod_mul_distrib]; ring
      rw [hrew, integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
      exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
    simp_rw [hIy]
    rw [integral_finsetSum _ fun p _ => (htrig_int p).const_mul _]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul]; dsimp only [J]; ring
  let sgn : Bool → ℤ := fun b => if b then 1 else -1
  let signApp : (Bool × Bool) → (ℤ × ℤ) → ℤ × ℤ := fun ε k => (sgn ε.1 * k.1, sgn ε.2 * k.2)
  have hJ_bd : ∀ p : Fin d → ℤ × ℤ, (J p) ^ 2 ≤
      ((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := fun p => by
    have hJ_even : J p = ∫ u in unitSquare,
        (∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) * Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u := by
      have hfn : (fun u : ℝ × ℝ => (∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u) =
          gEven (fun x => (∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) *
            Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)) * g x) := funext fun u => by
        dsimp only [gEven]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [cos_pi_mul_fold1D, cos_pi_mul_fold1D]
      rw [hfn]; exact (integral_unitSquare_gEven
        ((by fun_prop : Continuous fun x : ℝ × ℝ => ∏ i : Fin d, Real.cos (Real.pi * ((p i).1 : ℝ) * x.1) *
          Real.cos (Real.pi * ((p i).2 : ℝ) * x.2)).measurable.mul hg_meas) (M := 1) fun x hx => by
            dsimp only [Pi.mul_apply]; rw [abs_mul]
            refine (mul_le_of_le_one_right (abs_nonneg _) (hg_bd x hx)).trans ?_
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
              rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)).symm
    have hJC : ((J p : ℝ) : ℂ) = ((4 : ℂ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool,
        fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i)) := by
      have hint_J : IntegrableOn (fun u : ℝ × ℝ => (∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
          Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u) unitSquare volume :=
        (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((by fun_prop : Continuous fun u : ℝ × ℝ => ∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)).measurable.mul
            (hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd)))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun u hu => by
            rw [Real.norm_eq_abs, abs_mul]
            refine (mul_le_of_le_one_right (abs_nonneg _) (hg_bd _ ⟨fold1D_mem_Icc hu.1, fold1D_mem_Icc hu.2⟩)).trans ?_
            rw [Finset.abs_prod]; exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun i _ => by
              rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _))
      rw [hJ_even, show ((∫ u in unitSquare, (∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
          Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u : ℝ) : ℂ) =
          ∫ u in unitSquare, (((∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
          Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u : ℝ) : ℂ) from
          (Complex.ofRealCLM.integral_comp_comm hint_J).symm]
      have hcos_c : ∀ (k : ℤ × ℤ) (u : ℝ × ℝ),
          ((Real.cos (2 * Real.pi * (k.1 : ℝ) * u.1) * Real.cos (2 * Real.pi * (k.2 : ℝ) * u.2) : ℝ) : ℂ) =
          (4 : ℂ)⁻¹ * ∑ ε : Bool × Bool,
            Complex.exp (2 * Real.pi * Complex.I * (((signApp ε k).1 : ℂ) * u.1 + ((signApp ε k).2 : ℂ) * u.2)) := fun k u => by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, signApp, sgn, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
          Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
        have hadd : ∀ a b : ℂ, Complex.exp (2 * Real.pi * Complex.I * (a + b)) =
            Complex.exp (2 * Real.pi * a * Complex.I) * Complex.exp (2 * Real.pi * b * Complex.I) := fun a b => by
          rw [← Complex.exp_add]; congr 1; ring
        have hneg : ∀ a : ℂ, Complex.exp (2 * Real.pi * (-a) * Complex.I) =
            Complex.exp (-(2 * Real.pi * a * Complex.I)) := fun a => by congr 1; ring
        push_cast; simp_rw [hadd, neg_mul, hneg, ← mul_assoc]; ring
      have hrew : (fun u : ℝ × ℝ => (((∏ i : Fin d, Real.cos (2 * Real.pi * ((p i).1 : ℝ) * u.1) *
            Real.cos (2 * Real.pi * ((p i).2 : ℝ) * u.2)) * gEven g u : ℝ) : ℂ)) =
          fun u => ((4 : ℂ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, (gEven g u : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((∑ i : Fin d, signApp (σ i) (p i)).1 : ℂ) * u.1 +
              ((∑ i : Fin d, signApp (σ i) (p i)).2 : ℂ) * u.2)) := funext fun u => by
        rw [Complex.ofReal_mul, Complex.ofReal_prod]; simp_rw [hcos_c, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, Fintype.prod_sum]
        rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [mul_comm, ← Complex.exp_sum]; congr 2
        rw [← Finset.mul_sum]; congr 1
        simp only [Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_add_distrib]
      have hg_even_m : Measurable (gEven g) :=
        hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd))
      have hint_σ : ∀ σ : Fin d → Bool × Bool, IntegrableOn (fun u : ℝ × ℝ => (gEven g u : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((∑ i : Fin d, signApp (σ i) (p i)).1 : ℂ) * u.1 +
            ((∑ i : Fin d, signApp (σ i) (p i)).2 : ℂ) * u.2))) unitSquare volume := fun σ =>
        (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((Complex.continuous_ofReal.measurable.comp hg_even_m).mul (by fun_prop : Continuous _).measurable).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_unitSquare).mono fun u hu => by
            rw [norm_mul, show 2 * Real.pi * Complex.I * (((∑ i, signApp (σ i) (p i)).1 : ℂ) * u.1 +
                ((∑ i, signApp (σ i) (p i)).2 : ℂ) * u.2) =
              ((2 * Real.pi * (((∑ i, signApp (σ i) (p i)).1 : ℝ) * u.1 + ((∑ i, signApp (σ i) (p i)).2 : ℝ) * u.2) : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact hg_bd _ ⟨fold1D_mem_Icc hu.1, fold1D_mem_Icc hu.2⟩)
      rw [hrew, integral_const_mul, integral_finsetSum _ fun σ _ => hint_σ σ]; rfl
    have hnsq : (J p) ^ 2 = ‖((J p : ℝ) : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnsq, hJC, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, mul_pow, inv_pow]
    have hcs : (∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖) ^ 2 ≤
        (4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d → Bool × Bool))
        (fun _ => (1 : ℝ)) (fun σ => ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖)
      have hcard : ((Finset.univ : Finset (Fin d → Bool × Bool)).card : ℝ) = (4 : ℝ) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; norm_num
      simpa [hcard] using h1
    have htri : ‖∑ σ : Fin d → Bool × Bool, fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 ≤
        (4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    calc (((4 : ℝ) ^ d) ^ 2)⁻¹ * ‖∑ σ : Fin d → Bool × Bool, fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2
        ≤ (((4 : ℝ) ^ d) ^ 2)⁻¹ * ((4 : ℝ) ^ d * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
          field_simp [h4pos.ne']
  rw [hsub_eq, hI_eq K₂, hI_eq K₁]
  let P₁ := Fintype.piFinset (fun _ : Fin d => box2D K₁)
  let P₂ := Fintype.piFinset (fun _ : Fin d => box2D K₂)
  have hsub : P₁ ⊆ P₂ := fun p hp => Fintype.mem_piFinset.mpr fun i => box2D_mono hK (Fintype.mem_piFinset.mp hp i)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hterm_le : ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2 ≤
      ∑ σ : Fin d → Bool × Bool, ∑ p ∈ P₂ \ P₁,
        (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ d := by positivity
    calc (4 : ℝ) ^ d * (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2
        ≤ (4 : ℝ) ^ d * (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) *
            (((4 : ℝ) ^ d)⁻¹ * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hJ_bd p) (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (gffEig_pos h2m _).le))
      _ = (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ∑ σ : Fin d → Bool × Bool, ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 := by
          field_simp [h4pos.ne']
  have hσ_eq : ∀ σ : Fin d → Bool × Bool,
      ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (p i))⁻¹) * ‖fHat (gEven g) (∑ i : Fin d, signApp (σ i) (p i))‖ ^ 2 =
      ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) * ‖fHat (gEven g) (∑ i : Fin d, q i)‖ ^ 2 := fun σ => by
    have hinv : ∀ ε k, signApp ε (signApp ε k) = k := fun ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ => by
      cases b₁ <;> cases b₂ <;> simp [signApp, sgn]
    have hbox : ∀ K ε k, k ∈ box2D K → signApp ε k ∈ box2D K := fun K ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ hk => by
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢
      cases b₁ <;> cases b₂ <;> simp [signApp, sgn] <;> omega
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
  have hg_even_m : Measurable (gEven g) :=
    hg_meas.comp ((measurable_fold1D.comp measurable_fst).prodMk (measurable_fold1D.comp measurable_snd))
  have hg_even_bd : ∀ u ∈ unitSquare, |gEven g u| ≤ 1 := fun u hu => hg_bd _ ⟨fold1D_mem_Icc hu.1, fold1D_mem_Icc hu.2⟩
  have hper_eq : (d.factorial : ℝ) * ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) * ‖fHat (gEven g) (∑ i : Fin d, q i)‖ ^ 2 =
      ∫ ω, (wickSmeared (2 * m) K₂ d (gEven g) ω - wickSmeared (2 * m) K₁ d (gEven g) ω) ^ 2 ∂gffMeasure (2 * m) h2m := by
    rw [integral_wickSmeared_sub_sq (2 * m) h2m hK d hg_even_m zero_le_one hg_even_bd,
      integral_gffCov_pow_mul_eq_convSum (2 * m) K₂ d hg_even_m zero_le_one hg_even_bd,
      integral_gffCov_pow_mul_eq_convSum (2 * m) K₁ d hg_even_m zero_le_one hg_even_bd,
      ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hper_le := integral_wickSmeared_sub_sq_le (2 * m) h2m hK hd hg_even_m zero_le_one hg_even_bd
  have hL2_le : ∫ u in unitSquare, (gEven g u) ^ 2 ≤ 1 :=
    (setIntegral_mono_on ((integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hg_even_m.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun u hu => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hg_even_bd u hu)))
      (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) measurableSet_unitSquare fun u hu => by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg_even_bd u hu)).trans_eq (by simp [Measure.real_def])
  calc (d.factorial : ℝ) * ∑ p ∈ P₂ \ P₁, (∏ i : Fin d, 4 * (gffEig (2 * m) (p i))⁻¹) * (J p) ^ 2
      ≤ (d.factorial : ℝ) * (((2 * 2) ^ d : ℕ) * ∑ q ∈ P₂ \ P₁, (∏ i : Fin d, (gffEig (2 * m) (q i))⁻¹) *
          ‖fHat (gEven g) (∑ i : Fin d, q i)‖ ^ 2) := mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ d * ∫ ω, (wickSmeared (2 * m) K₂ d (gEven g) ω - wickSmeared (2 * m) K₁ d (gEven g) ω) ^ 2 ∂gffMeasure (2 * m) h2m := by
        rw [← hper_eq]; norm_num; ring
    _ ≤ (4 : ℝ) ^ d * (wickConvConst (2 * m) d * (∫ u in unitSquare, (gEven g u) ^ 2) * ((K₁ : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left hper_le (by positivity)
    _ ≤ (4 : ℝ) ^ d * (wickConvConst (2 * m) d * 1 * ((K₁ : ℝ) + 1)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL2_le (wickConvConst_nonneg (2 * m) h2m d)) (by positivity)) (by positivity)
    _ = (4 : ℝ) ^ d * wickConvConst (2 * m) d * ((K₁ : ℝ) + 1)⁻¹ := by ring

/-! ### 2. Uniform Single-Square Quartic+Cubic Neumann Nelson Bound -/

/-- Explicit logarithmic lower-bound constant `A_{Neu}(m, lam, β)` for `lam V_{Neu,K} - β W_{Neu,K}^{(3)}(g)`. -/
def neuLogConst (m lam β : ℝ) : ℝ :=
  (33 * lam + 9 / 2 * |β| ^ 2) * (4 * (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2)) ^ 2 +
    (27 * |β| ^ 4 / (32 * lam ^ 3) + 1 / (4 * lam))

/-- Explicit fourth-chaos tail constant `B_{Neu}(m, lam, β)` for `lam V_{Neu,K} - β W_{Neu,K}^{(3)}(g)`. -/
def neuTailConst (m lam β : ℝ) : ℝ :=
  max (2 * (lam ^ 2 * (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 + β ^ 2 * (4 : ℝ) ^ 3 * wickConvConst (2 * m) 3)) 1

/-- Explicit uniform upper bound `neuExpBound m lam β` on the single-square Neumann integral
`∫ exp (-(lam V_{Neu,K} - β W_{Neu,K}^{(3)}(g))) ∂gffMeasure (2 * m)`. -/
def neuExpBound (m lam β : ℝ) : ℝ :=
  nelsonExpBound (neuLogConst m lam β) (neuTailConst m lam β) 1

theorem neuLogConst_pos {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (β : ℝ) : 0 < neuLogConst m lam β := by
  unfold neuLogConst; positivity

theorem neuExpBound_pos (m lam β : ℝ) : 0 < neuExpBound m lam β := by
  unfold neuExpBound nelsonExpBound
  exact add_pos_of_pos_of_nonneg (Real.exp_pos _) (tsum_nonneg fun _ => by positivity)

/-- **Uniform Single-Square Neumann Nelson Estimate (Quartic + Cubic):**
for every `m > 0`, `lam > 0`, `β : ℝ`, `K : ℕ`, and measurable `|g| ≤ 1`,
`exp (-(lam * neuWick m K 4 1 - β * neuWick m K 3 g))` is integrable under `gffMeasure (2 * m)`
with integral bounded by `neuExpBound m lam β`, completely independent of `K` and `g`. -/
theorem integrable_exp_neuQuarticCubic_uniform (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    (K : ℕ) {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) (hg_bd : ∀ x ∈ unitSquare, |g x| ≤ 1) :
    Integrable (fun ω => Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 g ω)))
        (gffMeasure (2 * m) (by positivity)) ∧
      ∫ ω, Real.exp (-(lam * neuWick m K 4 (fun _ => 1) ω - β * neuWick m K 3 g ω))
        ∂gffMeasure (2 * m) (by positivity) ≤ neuExpBound m lam β := by
  have h2m : 0 < 2 * m := by positivity
  let X : ℕ → GFFSample → ℝ := fun r ω => lam * neuWick m r 4 (fun _ => 1) ω - β * neuWick m r 3 g ω
  have hX_meas : ∀ r, Measurable (X r) := fun r => by
    have hm1 : Measurable (neuWick m r 4 (fun _ => 1)) := by
      obtain ⟨I, c, _, he⟩ := isModePoly_neuWick m r 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num)
      rw [show neuWick m r 4 (fun _ => 1) = fun ω => ∑ α ∈ I, c α * ∏ k : natBox2D r, (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
    have hm2 : Measurable (neuWick m r 3 g) := by
      obtain ⟨I, c, _, he⟩ := isModePoly_neuWick m r 3 hg_meas hg_bd
      rw [show neuWick m r 3 g = fun ω => ∑ α ∈ I, c α * ∏ k : natBox2D r, (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun _ _ => measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const _)
    exact (measurable_const.mul hm1).sub (measurable_const.mul hm2)
  have hX_lb : ∀ (r : ℕ) ω, -(neuLogConst m lam β * (1 + Real.log ((r : ℝ) + 1)) ^ 2) ≤ X r ω := fun r ω => by
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log ((r : ℝ) + 1)) ^ 2 := by nlinarith
    have hv_le : ∀ x, neuVar m r x ≤ 4 * (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2) * (1 + Real.log ((r : ℝ) + 1)) := fun x => by
      have h1 := neuVar_le_four_gffVar m hm r x
      have h2 := gffVar_le_log (2 * m) h2m r
      nlinarith [inv_nonneg.mpr (sq_nonneg (2 * m)), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
    have hpt : ∀ x ∈ unitSquare, -(neuLogConst m lam β * (1 + Real.log ((r : ℝ) + 1)) ^ 2) ≤
        lam * wickPoly 4 (neuVar m r x) (phiNeu r ω x) - β * g x * wickPoly 3 (neuVar m r x) (phiNeu r ω x) := fun x hx => by
      have hab : |β * g x| ≤ |β| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg β) (hg_bd x hx)
      have h1 := wickPoly_four_cubic_ge hlam (abs_nonneg β) (neuVar_nonneg hm r x) hab (phiNeu r ω x)
      have hv2 : (neuVar m r x) ^ 2 ≤ (4 * (((2 * m) ^ 2)⁻¹ + 2 / Real.pi ^ 2)) ^ 2 * (1 + Real.log ((r : ℝ) + 1)) ^ 2 := by
        have hsq := pow_le_pow_left₀ (neuVar_nonneg hm r x) (hv_le x) 2; rwa [mul_pow] at hsq
      unfold neuLogConst; nlinarith [show (0 : ℝ) ≤ 33 * lam + 9 / 2 * |β| ^ 2 by positivity,
        show (0 : ℝ) ≤ 27 * |β| ^ 4 / (32 * lam ^ 3) + 1 / (4 * lam) by positivity]
    have hcont_w : ∀ d, Continuous (fun x : ℝ × ℝ => wickPoly d (neuVar m r x) (phiNeu r ω x)) := fun d => by
      have hphi_c : Continuous (phiNeu r ω) := continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_cos2D _)).mul continuous_const
      have hW_c : ∀ n : ℕ, Continuous (fun q : ℝ × ℝ => wickPoly n q.1 q.2) := fun n => by
        induction n using Nat.strong_induction_on with
        | h n ih => match n with
          | 0 => exact continuous_const
          | 1 => exact continuous_snd
          | k + 2 => exact (continuous_snd.mul (ih (k + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih k (by omega)))
      exact (hW_c d).comp ((continuous_neuVar m r).prodMk hphi_c)
    have hi4 : IntegrableOn (fun x => lam * (wickPoly 4 (neuVar m r x) (phiNeu r ω x) * 1)) unitSquare volume :=
      (by fun_prop : Continuous _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi3 : IntegrableOn (fun x => β * (wickPoly 3 (neuVar m r x) (phiNeu r ω x) * g x)) unitSquare volume := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn (hcont_w 3).continuousOn
      refine (integrableOn_const (C := |β| * max C 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (measurable_const.mul ((hcont_w 3).measurable.mul hg_meas)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) (hg_bd x hx)).trans
            ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))) (abs_nonneg β))
    have hX_int : X r ω = ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m r x) (phiNeu r ω x) -
        β * g x * wickPoly 3 (neuVar m r x) (phiNeu r ω x)) := by
      dsimp only [X]; unfold neuWick; rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hi4 hi3]
      exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [hX_int]
    calc -(neuLogConst m lam β * (1 + Real.log ((r : ℝ) + 1)) ^ 2)
        = ∫ _x in unitSquare, -(neuLogConst m lam β * (1 + Real.log ((r : ℝ) + 1)) ^ 2) := by simp [Measure.real_def]
      _ ≤ ∫ x in unitSquare, (lam * wickPoly 4 (neuVar m r x) (phiNeu r ω x) -
            β * g x * wickPoly 3 (neuVar m r x) (phiNeu r ω x)) :=
          setIntegral_mono_on (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            ((hi4.sub hi3).congr (Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)) measurableSet_unitSquare hpt
  unfold neuExpBound
  simpa only [neg_one_mul, X] using nelson_exp_integrable_abstract (2 * m) h2m (neuLogConst_pos hm hlam β)
    (show 1 ≤ neuTailConst m lam β from le_max_right _ _) (hX_meas K) (fun N => by
      by_cases hNK : N ≤ K
      · refine ⟨X N, hX_lb N, fun p hp => ?_⟩
        have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => X K ω - X N ω) q (gffMeasure (2 * m) h2m) := fun q hq =>
          (((memLp_neuWick m hm K 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num) q hq).const_mul lam).sub
            ((memLp_neuWick m hm K 3 hg_meas hg_bd q hq).const_mul β)).sub
          (((memLp_neuWick m hm N 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num) q hq).const_mul lam).sub
            ((memLp_neuWick m hm N 3 hg_meas hg_bd q hq).const_mul β))
        refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
        have hpoly_d : IsModePoly (natBox2D K) 4 (fun ω => X K ω - X N ω) := by
          have h4K := isModePoly_neuWick m K 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num)
          have h4N := isModePoly_mono_set (natBox2D_mono hNK) (isModePoly_neuWick m N 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num))
          have h3K : IsModePoly (natBox2D K) 4 (neuWick m K 3 g) := by
            obtain ⟨I, c, hd, he⟩ := isModePoly_neuWick m K 3 hg_meas hg_bd
            exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
          have h3N : IsModePoly (natBox2D K) 4 (neuWick m N 3 g) := by
            obtain ⟨I, c, hd, he⟩ := isModePoly_mono_set (natBox2D_mono hNK) (isModePoly_neuWick m N 3 hg_meas hg_bd)
            exact ⟨I, c, fun α hα => (hd α hα).trans (by omega), he⟩
          simpa [X, sub_eq_add_neg, neg_mul] using isModePoly_linear_comb 1 (-1)
            (isModePoly_linear_comb lam (-β) h4K h3K) (isModePoly_linear_comb lam (-β) h4N h3N)
        have hhc := gff_hypercontractivity_modePoly (2 * m) h2m (natBox2D K) 4 p hp hpoly_d
        have hL2_4 := integral_neuWick_sub_sq_le m hm hNK (by omega : 1 ≤ 4) (g := fun _ => 1) measurable_const (fun _ _ => by norm_num)
        have hL2_3 := integral_neuWick_sub_sq_le m hm hNK (by omega : 1 ≤ 3) hg_meas hg_bd
        have hL2 : ∫ ω, (X K ω - X N ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤ neuTailConst m lam β * ((N : ℝ) + 1)⁻¹ := by
          have hi4 : Integrable (fun ω => lam ^ 2 * (neuWick m K 4 (fun _ => 1) ω - neuWick m N 4 (fun _ => 1) ω) ^ 2)
              (gffMeasure (2 * m) h2m) :=
            ((memLp_neuWick m hm K 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num) 2 (by simp)).sub
              (memLp_neuWick m hm N 4 (g := fun _ => 1) measurable_const (fun _ _ => by norm_num) 2 (by simp))).integrable_sq.const_mul (lam ^ 2)
          have hi3 : Integrable (fun ω => β ^ 2 * (neuWick m K 3 g ω - neuWick m N 3 g ω) ^ 2)
              (gffMeasure (2 * m) h2m) :=
            ((memLp_neuWick m hm K 3 hg_meas hg_bd 2 (by simp)).sub
              (memLp_neuWick m hm N 3 hg_meas hg_bd 2 (by simp))).integrable_sq.const_mul (β ^ 2)
          have hle1 : ∫ ω, (X K ω - X N ω) ^ 2 ∂gffMeasure (2 * m) h2m ≤
              2 * (lam ^ 2 * ∫ ω, (neuWick m K 4 (fun _ => 1) ω - neuWick m N 4 (fun _ => 1) ω) ^ 2 ∂gffMeasure (2 * m) h2m +
                β ^ 2 * ∫ ω, (neuWick m K 3 g ω - neuWick m N 3 g ω) ^ 2 ∂gffMeasure (2 * m) h2m) := by
            rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi4 hi3, ← integral_const_mul]
            exact integral_mono (hdiff_mem 2 (by simp)).integrable_sq ((hi4.add hi3).const_mul 2) fun ω => by
              dsimp only [X]; nlinarith [sq_nonneg (lam * (neuWick m K 4 (fun _ => 1) ω - neuWick m N 4 (fun _ => 1) ω) +
                β * (neuWick m K 3 g ω - neuWick m N 3 g ω))]
          have hle2 : 2 * (lam ^ 2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((N : ℝ) + 1)⁻¹) +
              β ^ 2 * ((4 : ℝ) ^ 3 * wickConvConst (2 * m) 3 * ((N : ℝ) + 1)⁻¹)) ≤ neuTailConst m lam β * ((N : ℝ) + 1)⁻¹ := by
            have h1 := le_max_left (2 * (lam ^ 2 * (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 + β ^ 2 * (4 : ℝ) ^ 3 * wickConvConst (2 * m) 3)) 1
            unfold neuTailConst
            have hN1 : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
            calc 2 * (lam ^ 2 * ((4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 * ((N : ℝ) + 1)⁻¹) +
                    β ^ 2 * ((4 : ℝ) ^ 3 * wickConvConst (2 * m) 3 * ((N : ℝ) + 1)⁻¹))
                = 2 * (lam ^ 2 * (4 : ℝ) ^ 4 * wickConvConst (2 * m) 4 + β ^ 2 * (4 : ℝ) ^ 3 * wickConvConst (2 * m) 3) * ((N : ℝ) + 1)⁻¹ := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right h1 hN1
          nlinarith [sq_nonneg lam, sq_nonneg β]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        have h2p1_nn : (0 : ℝ) ≤ (2 * (p : ℝ) - 1) ^ 4 := pow_nonneg (by linarith) 4
        exact hhc.trans (pow_le_pow_left₀ (mul_nonneg h2p1_nn (integral_nonneg fun _ => sq_nonneg _))
          (mul_le_mul_of_nonneg_left hL2 h2p1_nn) p)
      · refine ⟨X K, fun ω => ?_, fun p hp => ?_⟩
        · have hlog_mono : 1 + Real.log ((K : ℝ) + 1) ≤ 1 + Real.log ((N : ℝ) + 1) := by
            linarith [Real.log_le_log (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ N + 1) : (K : ℝ) + 1 ≤ (N : ℝ) + 1)]
          have hsq := pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1)]) hlog_mono 2
          exact (by nlinarith [neuLogConst_pos hm hlam β] : -(neuLogConst m lam β * (1 + Real.log ((N : ℝ) + 1)) ^ 2) ≤
            -(neuLogConst m lam β * (1 + Real.log ((K : ℝ) + 1)) ^ 2)).trans (hX_lb K ω)
        · rw [show (fun ω => (X K ω - X K ω) ^ (2 * p)) = fun _ => 0 from funext fun _ => by rw [sub_self, zero_pow (by omega)], integral_zero]
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          exact ⟨integrable_zero _ _ _, pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4)
            (mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (by positivity))) p⟩) zero_le_one

end

end EverythingIsALie.Bridge.Phi42D
