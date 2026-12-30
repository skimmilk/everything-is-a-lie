/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletHalfSymmetry
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.OSPositivity

/-!
# Continuum Dirichlet Free GFF Reflected Covariance Factorization

Establishes the spectral reflection-positivity ingredients for the continuum 2D massive Dirichlet
Gaussian Free Field on `(0, 1)²` with time-reflection plane `x₁ = 1 / 2`:

1. **Exact Rank-1 1D Dirichlet Green Kernel Reflection Factorization (`hasSum_dirGreen1D_reflected`):**
   for `ω > 0` and `u, v ∈ [0, 1/2]`,
   `∑_{n ≥ 1} (4 / ((2π n)² + (2ω)²)) sin1D n u sin1D n (1 - v) = dirGreen1DPhi ω u * dirGreen1DPhi ω v`.
2. **Exact Reflected 2-Point Covariance Factorization
   (`DirPosTimeTest`, `phiDirPos`, `dirReflectedFeat`,
   `hasSum_integral_phiDirPos_timeReflect_mul`, `summable_dirReflectedFeat_sq`):**
   factorizes `E[φ_D(f)(dirTimeReflect ω) φ_D(g)(ω)] = ∑_{k₂ ≥ 1} F_{k₂}(f) F_{k₂}(g)` for
   positive-time `DirPosTimeTest` functions supported on `[1/2, 1] × [0, 1]`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma tsum_int_nat_negSucc {f : ℤ → ℝ} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (Int.negSucc n) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun z => match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun z => by cases z <;> rfl }
  have h1 : Summable (f ∘ e) := hf.comp_injective e.injective
  rw [← e.tsum_eq f]
  change ∑' c : ℕ ⊕ ℕ, (f ∘ e) c = _
  rw [(h1.comp_injective Sum.inl_injective).tsum_sum (h1.comp_injective Sum.inr_injective)]; rfl

/-! ### 1. Exact Rank-1 Factorization of the Reflected 1D Dirichlet Green Kernel -/

/-- Exact rank-1 reflection factor `ψ_ω(u) = e^{-ω/2} (e^{ω u} - e^{-ω u}) / √(2 ω (1 - e^{-2ω}))`. -/
def dirGreen1DPhi (ω u : ℝ) : ℝ :=
  Real.exp (-ω / 2) * (Real.exp (ω * u) - Real.exp (-ω * u)) /
    Real.sqrt (2 * ω * (1 - Real.exp (-2 * ω)))

/-- 1D frequency `ω(m, k₂) = √((π k₂)² + m²) > 0` for spatial Dirichlet mode `k₂`. -/
def dirFreq (m : ℝ) (k₂ : ℕ) : ℝ :=
  Real.sqrt ((Real.pi * (k₂ : ℝ)) ^ 2 + m ^ 2)

theorem dirFreq_pos {m : ℝ} (hm : 0 < m) (k₂ : ℕ) : 0 < dirFreq m k₂ :=
  Real.sqrt_pos.mpr (by positivity)

theorem dirFreq_sq (m : ℝ) (k₂ : ℕ) : (dirFreq m k₂) ^ 2 = (Real.pi * (k₂ : ℝ)) ^ 2 + m ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem gffEig_eq_dirFreq (m : ℝ) (k₁ k₂ : ℕ) :
    gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)) = (2 * Real.pi * (k₁ : ℝ)) ^ 2 + (2 * dirFreq m k₂) ^ 2 := by
  unfold gffEig; rw [mul_pow 2 (dirFreq m k₂) 2, dirFreq_sq]; simp only [Int.cast_natCast]; ring

theorem dirGreen1DPhi_bound {ω u : ℝ} (hω : 0 < ω) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |dirGreen1DPhi ω u| ≤ (Real.sqrt (2 * ω * (1 - Real.exp (-2 * ω))))⁻¹ := by
  have hden : 0 < Real.sqrt (2 * ω * (1 - Real.exp (-2 * ω))) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))))
  have hnn : 0 ≤ Real.exp (ω * u) - Real.exp (-ω * u) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  unfold dirGreen1DPhi
  rw [abs_div, abs_of_pos hden, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), div_eq_mul_inv]
  refine mul_le_of_le_one_left (inv_nonneg.mpr hden.le) ?_
  calc Real.exp (-ω / 2) * (Real.exp (ω * u) - Real.exp (-ω * u))
      ≤ Real.exp (-ω / 2) * Real.exp (ω * u) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (ω * (u - 1 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

/-- **Exact Rank-1 Factorization of the Reflected 1D Dirichlet Green Kernel:**
for `ω > 0` and `u, v ∈ [0, 1/2]`,
`∑_{n ≥ 1} (4 / ((2π n)² + (2ω)²)) sin1D n u sin1D n (1 - v) = dirGreen1DPhi ω u * dirGreen1DPhi ω v`. -/
theorem hasSum_dirGreen1D_reflected {ω u v : ℝ} (hω : 0 < ω)
    (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) (hv : v ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasSum (fun n : ℕ => if n = 0 then 0 else
        (4 / ((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)) * sin1D n u * sin1D n (1 - v))
      (dirGreen1DPhi ω u * dirGreen1DPhi ω v) := by
  have h2ω : 0 < 2 * ω := by positivity
  set s₁ : ℝ := (1 - u - v) / 2
  set s₂ : ℝ := (1 + u - v) / 2
  have hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [s₁]; linarith [hu.2, hv.2], by dsimp only [s₁]; linarith [hu.1, hv.1]⟩
  have hs₂ : s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp only [s₂]; linarith [hu.1, hv.2], by dsimp only [s₂]; linarith [hu.2, hv.1]⟩
  have hsub := ((hasSum_green1D h2ω hs₁).sub (hasSum_green1D h2ω hs₂)).mul_left (2 : ℝ)
  have halg : 2 * (green1D (2 * ω) s₁ - green1D (2 * ω) s₂) = dirGreen1DPhi ω u * dirGreen1DPhi ω v := by
    have hden : 0 < 2 * ω * (1 - Real.exp (-2 * ω)) :=
      mul_pos h2ω (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    unfold green1D dirGreen1DPhi
    rw [div_mul_div_comm, Real.mul_self_sqrt hden.le]
    have h1 : -(2 * ω) * s₁ = -ω + ω * u + ω * v := by dsimp only [s₁]; ring
    have h2 : -(2 * ω) * (1 - s₁) = -ω - ω * u - ω * v := by dsimp only [s₁]; ring
    have h3 : -(2 * ω) * s₂ = -ω - ω * u + ω * v := by dsimp only [s₂]; ring
    have h4 : -(2 * ω) * (1 - s₂) = -ω + ω * u - ω * v := by dsimp only [s₂]; ring
    rw [h1, h2, h3, h4]
    have hnum : (Real.exp (-ω + ω * u + ω * v) + Real.exp (-ω - ω * u - ω * v)) -
        (Real.exp (-ω - ω * u + ω * v) + Real.exp (-ω + ω * u - ω * v)) =
        Real.exp (-ω / 2) * (Real.exp (ω * u) - Real.exp (-ω * u)) *
          (Real.exp (-ω / 2) * (Real.exp (ω * v) - Real.exp (-ω * v))) := by
      have ea : Real.exp (-ω / 2) * Real.exp (-ω / 2) = Real.exp (-ω) := by rw [← Real.exp_add]; congr 1; ring
      have e1 : Real.exp (-ω + ω * u + ω * v) = Real.exp (-ω) * (Real.exp (ω * u) * Real.exp (ω * v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-ω - ω * u - ω * v) = Real.exp (-ω) * (Real.exp (-ω * u) * Real.exp (-ω * v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-ω - ω * u + ω * v) = Real.exp (-ω) * (Real.exp (-ω * u) * Real.exp (ω * v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e4 : Real.exp (-ω + ω * u - ω * v) = Real.exp (-ω) * (Real.exp (ω * u) * Real.exp (-ω * v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e1, e2, e3, e4]; linear_combination -((Real.exp (ω * u) - Real.exp (-ω * u)) * (Real.exp (ω * v) - Real.exp (-ω * v))) * ea
    rw [← sub_div, hnum, show -(2 * ω) = -2 * ω by ring]
    field_simp [hden.ne']
  rw [halg] at hsub
  have hterm_eq : ∀ n : ℕ, (if n = 0 then (0 : ℝ) else
        (4 / ((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)) * sin1D n u * sin1D n (1 - v)) =
      2 * (2 * (((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ * Real.cos (2 * Real.pi * (n : ℝ) * s₁) -
        ((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ * Real.cos (2 * Real.pi * (n : ℝ) * s₂))) := fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn]; unfold sin1D; rw [if_neg hn, if_neg hn]
      have htrig : 2 * Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * (1 - v)) =
          Real.cos (2 * Real.pi * (n : ℝ) * s₁) - Real.cos (2 * Real.pi * (n : ℝ) * s₂) := by
        have h1 : 2 * Real.pi * (n : ℝ) * s₁ = Real.pi * (n : ℝ) * (1 - v) - Real.pi * (n : ℝ) * u := by dsimp only [s₁]; ring
        have h2 : 2 * Real.pi * (n : ℝ) * s₂ = Real.pi * (n : ℝ) * (1 - v) + Real.pi * (n : ℝ) * u := by dsimp only [s₂]; ring
        rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      rw [div_eq_mul_inv]
      calc 4 * ((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ *
            (Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * u)) *
            (Real.sqrt 2 * Real.sin (Real.pi * (n : ℝ) * (1 - v)))
          = 2 * ((2 * Real.pi * (n : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) *
            (2 * Real.sin (Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * (n : ℝ) * (1 - v))) := by ring
        _ = _ := by rw [hsq2, htrig]; ring
  let gZ : ℤ → ℝ := fun k => 2 * (((2 * Real.pi * (k : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ * Real.cos (2 * Real.pi * (k : ℝ) * s₁) -
    ((2 * Real.pi * (k : ℝ)) ^ 2 + (2 * ω) ^ 2)⁻¹ * Real.cos (2 * Real.pi * (k : ℝ) * s₂))
  have hgZ_even : ∀ k : ℤ, gZ (-k) = gZ k := fun k => by
    simp only [gZ, Int.cast_neg, mul_neg, neg_sq, neg_mul, Real.cos_neg]
  have hgZ_zero : gZ 0 = 0 := by simp [gZ]
  have hgZ_sum : Summable gZ := hsub.summable
  have hnat_sum : Summable (fun n : ℕ => gZ (n : ℤ)) := hgZ_sum.comp_injective Int.ofNat_injective
  have htot : ∑' k : ℤ, gZ k = 2 * ∑' n : ℕ, gZ (n : ℤ) := by
    have hsplit := tsum_int_nat_negSucc hgZ_sum
    have hneg : ∑' n : ℕ, gZ (Int.negSucc n) = ∑' n : ℕ, gZ (n : ℤ) := by
      have h1 : (fun n : ℕ => gZ (Int.negSucc n)) = fun n => gZ ((n + 1 : ℕ) : ℤ) := funext fun n => by
        rw [Int.negSucc_eq, hgZ_even]; push_cast; ring
      rw [h1, hnat_sum.tsum_eq_zero_add, show gZ ((0 : ℕ) : ℤ) = 0 from hgZ_zero, zero_add]
    rw [hsplit, hneg, two_mul]
  have hfinal : HasSum (fun n : ℕ => 2 * gZ (n : ℤ)) (dirGreen1DPhi ω u * dirGreen1DPhi ω v) := by
    rw [← hsub.tsum_eq, htot]; exact (hnat_sum.hasSum).mul_left 2
  exact hfinal.congr_fun fun n => hterm_eq n

/-! ### 2. Positive-Time Dirichlet Test Functions, Characteristic Functional, and Reflected Covariance -/

/-- Positive-time `L²` test function on `[0, 1]²` supported on `[1/2, 1] × [0, 1]`
(corresponding to `x₁ ≥ 0` on centered squares `dirSquare 0 (0, 0) L`). -/
structure DirPosTimeTest where
  toFun : ℝ × ℝ → ℝ
  measurable : Measurable toFun
  integrable : IntegrableOn toFun unitSquare volume
  integrable_sq : IntegrableOn (fun x => (toFun x) ^ 2) unitSquare volume
  support_pos : ∀ x ∈ unitSquare, x.1 < 1 / 2 → toFun x = 0

/-- Continuum smeared Dirichlet field evaluated on a `DirPosTimeTest`. -/
def phiDirPos (m : ℝ) (hm : 0 < m) (f : DirPosTimeTest) : GFFSample → ℝ :=
  phiDirUnit m hm f.measurable f.integrable f.integrable_sq

/-- Reflected feature functional `F_{k₂}(f) = ∫_{[0, 1]²} ψ_{ω(m,k₂)}(1 - x₁) sin1D k₂ x₂ f(x) dx`. -/
def dirReflectedFeat (m : ℝ) (k₂ : ℕ) (f : DirPosTimeTest) : ℝ :=
  ∫ x in unitSquare, dirGreen1DPhi (dirFreq m k₂) (1 - x.1) * sin1D k₂ x.2 * f.toFun x

lemma integrableOn_sin2D_mul {g : ℝ × ℝ → ℝ} (hg_m : Measurable g)
    (hg_i : IntegrableOn g unitSquare volume) (k : ℕ × ℕ) (c : ℝ) :
    IntegrableOn (fun x => (2 * sin2D k x * c) * g x) unitSquare volume :=
  (hg_i.norm.const_mul (4 * |c|)).mono'
    (((continuous_const.mul (continuous_sin2D k)).mul continuous_const).measurable.mul hg_m).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h1 := mul_le_mul_of_nonneg_right (abs_sin2D_le k x) (mul_nonneg (abs_nonneg c) (abs_nonneg (g x)))
      linarith)

lemma dirWick_one_eq_sum_nat (m : ℝ) (K : ℕ) {g : ℝ × ℝ → ℝ}
    (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume) (ω : GFFSample) :
    dirWick m K 1 g ω =
      ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
        (2 * ∫ x in unitSquare, sin2D k x * g x) * ω ((k.1 : ℤ), (k.2 : ℤ)) := by
  unfold dirWick phiDir linMode; simp_rw [wickPoly_one, Finset.sum_mul]
  rw [integral_finsetSum (posBox2D K) fun k _ => integrableOn_sin2D_mul hg_m hg_i (k.1.toNat, k.2.toNat) (ω k)]
  refine (Finset.sum_nbij (fun k : ℕ × ℕ => ((k.1 : ℤ), (k.2 : ℤ)))
    (fun k hk => by simp only [posBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega)
    (fun a _ b _ h => Prod.ext (Int.ofNat.inj (congrArg Prod.fst h)) (Int.ofNat.inj (congrArg Prod.snd h)))
    (fun k hk => by
      simp only [Finset.mem_coe, posBox2D, Finset.mem_product, Finset.mem_Icc] at hk
      exact ⟨(k.1.toNat, k.2.toNat), Finset.mem_coe.mpr (by simp only [Finset.mem_product, Finset.mem_Icc]; omega),
        Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩)
    fun k _ => by
      simp only [Int.toNat_natCast]
      rw [show (fun x => 2 * sin2D k x * ω ((k.1 : ℤ), (k.2 : ℤ)) * g x) =
        fun x => (2 * ω ((k.1 : ℤ), (k.2 : ℤ))) * (sin2D k x * g x) from funext fun _ => by ring,
        integral_const_mul]; ring).symm

private lemma dirModeCoeff_sq_sum_le (m : ℝ) (hm : 0 < m) {g : ℝ × ℝ → ℝ}
    (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume)
    (hg_s : IntegrableOn (fun x => (g x) ^ 2) unitSquare volume) :
    Summable (fun k : ℕ × ℕ => if k.1 = 0 ∨ k.2 = 0 then 0 else
      4 * (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹ * (∫ x in unitSquare, sin2D k x * g x) ^ 2) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let c : ℕ × ℕ → ℝ := fun k => ∫ x in unitSquare, sin2D k x * g x
  let a : ℕ × ℕ → ℝ := fun k => if k.1 = 0 ∨ k.2 = 0 then 0 else
    4 * (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹ * (c k) ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by
    dsimp only [a]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (gffEig_pos h2m _).le)) (sq_nonneg _)
  have hK_eq : ∀ K : ℕ, ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ =
      ∑ k ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K), a k := fun K => by
    simp_rw [dirWick_one_eq_sum_nat m K hg_m hg_i, sq, Finset.sum_mul_sum]
    have hint_kl : ∀ k l : ℕ × ℕ, Integrable (fun ω : GFFSample => (2 * c k * ω ((k.1 : ℤ), (k.2 : ℤ))) *
        (2 * c l * ω ((l.1 : ℤ), (l.2 : ℤ)))) μ := fun k l =>
      (((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _).integrable_mul
        ((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _)).congr (Eventually.of_forall fun _ => rfl)
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun l _ => hint_kl k l]
    have hterm : ∀ l ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
        ∫ ω, (2 * c k * ω ((k.1 : ℤ), (k.2 : ℤ))) * (2 * c l * ω ((l.1 : ℤ), (l.2 : ℤ))) ∂μ =
          if l = k then a k else 0 := fun l _ => by
      rw [show (fun ω : GFFSample => (2 * c k * ω ((k.1 : ℤ), (k.2 : ℤ))) * (2 * c l * ω ((l.1 : ℤ), (l.2 : ℤ)))) =
        fun ω => (4 * c k * c l) * (ω ((k.1 : ℤ), (k.2 : ℤ)) * ω ((l.1 : ℤ), (l.2 : ℤ))) from funext fun _ => by ring,
        integral_const_mul]
      by_cases hlk : l = k
      · subst hlk; rw [if_pos rfl]
        have hk0 : ¬(l.1 = 0 ∨ l.2 = 0) := by simp only [Finset.mem_product, Finset.mem_Icc] at hk; omega
        rw [show (fun ω : GFFSample => ω ((l.1 : ℤ), (l.2 : ℤ)) * ω ((l.1 : ℤ), (l.2 : ℤ))) =
          fun ω => (ω ((l.1 : ℤ), (l.2 : ℤ))) ^ 2 from funext fun _ => (sq _).symm, integral_gff_eval_sq]
        dsimp only [a]; rw [if_neg hk0]; ring
      · rw [if_neg hlk]
        have hne : ((k.1 : ℤ), (k.2 : ℤ)) ≠ ((l.1 : ℤ), (l.2 : ℤ)) := fun h => hlk
          (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h).symm) (Int.ofNat.inj (congrArg Prod.snd h).symm))
        rw [integral_gff_eval_mul (2 * m) h2m hne, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk]
  have hlim_L2 : Tendsto (fun K : ℕ => ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ)) := by
    have h1 : ∀ K, ∫ ω, (dirWick m K 1 g ω) ^ 2 ∂μ = ‖dirWickLp m hm K 1 hg_i‖ ^ 2 := fun K => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_dirWick m hm K 1 hg_i 2 (by simp))] with ω hω
      dsimp only [dirWickLp]; rw [hω, RCLike.inner_apply, conj_trivial, sq]
    have h2 : ∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ = ‖dirWickLimit m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s] with ω hω
      unfold phiDirUnit; rw [hω, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [h1, h2]
    exact ((tendsto_dirWickLp m hm (by omega : 1 ≤ 1) hg_m hg_i hg_s).norm).pow 2
  refine summable_of_sum_le (c := ∫ ω, (phiDirUnit m hm hg_m hg_i hg_s ω) ^ 2 ∂μ) ha_nn fun s => ?_
  let K := s.sup (fun k => max k.1 k.2)
  have hsub : ∑ k ∈ s, a k ≤ ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, a k := by
    calc ∑ k ∈ s, a k = ∑ k ∈ s.filter (fun k => ¬(k.1 = 0 ∨ k.2 = 0)), a k := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by dsimp only [a]; split_ifs <;> rfl
      _ ≤ ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, a k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
            simp only [Finset.mem_filter] at hk
            have hle := Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hk.1
            simp only [Finset.mem_product, Finset.mem_Icc]
            exact ⟨⟨by omega, (le_max_left _ _).trans hle⟩, ⟨by omega, (le_max_right _ _).trans hle⟩⟩)
            fun k _ _ => ha_nn k
  have hmono : ∀ M ≥ K, ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, a k ≤ ∑ k ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, a k :=
    fun M hM => Finset.sum_le_sum_of_subset_of_nonneg (Finset.product_subset_product (Finset.Icc_subset_Icc_right hM)
      (Finset.Icc_subset_Icc_right hM)) fun _ _ _ => ha_nn _
  exact hsub.trans (ge_of_tendsto (hlim_L2.congr hK_eq) ((eventually_ge_atTop K).mono fun M hM => hmono M hM))

/-- Exact reflected 2-point covariance factorization for positive-time Dirichlet test functions:
`E[φ_D(f)(Θ ω) φ_D(g)(ω)] = ∑'_{k₂ ≥ 1} dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g`. -/
theorem hasSum_integral_phiDirPos_timeReflect_mul (m : ℝ) (hm : 0 < m) (f g : DirPosTimeTest) :
    HasSum (fun k₂ : ℕ => if k₂ = 0 then 0 else dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g)
      (∫ ω, phiDirPos m hm f (dirTimeReflect ω) * phiDirPos m hm g ω ∂gffMeasure (2 * m) (by positivity)) := by
  have h2m : 0 < 2 * m := by positivity
  let μ := gffMeasure (2 * m) h2m
  let c : ℕ × ℕ → DirPosTimeTest → ℝ := fun k h => ∫ x in unitSquare, sin2D k x * h.toFun x
  let term : ℕ × ℕ → ℝ := fun k => if k.1 = 0 ∨ k.2 = 0 then 0 else
    (if Even k.1 then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹) * c k f * c k g
  have hsf := dirModeCoeff_sq_sum_le m hm f.measurable f.integrable f.integrable_sq
  have hsg := dirModeCoeff_sq_sum_le m hm g.measurable g.integrable g.integrable_sq
  have hterm_summ : Summable term := by
    refine Summable.of_norm_bounded (g := fun k => ((if k.1 = 0 ∨ k.2 = 0 then 0 else
        4 * (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹ * (c k f) ^ 2) +
      (if k.1 = 0 ∨ k.2 = 0 then 0 else 4 * (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹ * (c k g) ^ 2)))
      (hsf.add hsg) fun k => ?_
    dsimp only [term]; by_cases h0 : k.1 = 0 ∨ k.2 = 0
    · simp [h0]
    · simp only [h0, if_false, Real.norm_eq_abs, abs_mul]
      have hs1 : |if Even k.1 then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
      have heig : 0 ≤ (gffEig (2 * m) ((k.1 : ℤ), (k.2 : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos h2m _).le
      rw [hs1, one_mul, show |(4 : ℝ)| = 4 by norm_num, abs_of_nonneg heig]
      nlinarith [sq_nonneg (|c k f| - |c k g|), sq_abs (c k f), sq_abs (c k g)]
  have hrow : ∀ k₂ : ℕ, k₂ ≠ 0 → HasSum (fun k₁ : ℕ => term (k₁, k₂)) (dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g) := fun k₂ hk₂ => by
    let ω₀ := dirFreq m k₂
    have hω₀ : 0 < ω₀ := dirFreq_pos hm k₂
    have h1d_sum : ∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
        HasSum (fun k₁ : ℕ => if k₁ = 0 then 0 else
          (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
            (sin2D (k₁, k₂) x * f.toFun x) * (sin2D (k₁, k₂) y * g.toFun y))
          ((dirGreen1DPhi ω₀ (1 - x.1) * sin1D k₂ x.2 * f.toFun x) * (dirGreen1DPhi ω₀ (1 - y.1) * sin1D k₂ y.2 * g.toFun y)) := by
      intro x hx y hy
      by_cases hfx : x.1 < 1 / 2
      · simp [f.support_pos x hx hfx]
      · by_cases hgy : y.1 < 1 / 2
        · simp [g.support_pos y hy hgy]
        · push Not at hfx hgy
          have hu : (1 - x.1) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.1.2], by linarith⟩
          have hv : (1 - y.1) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hy.1.2], by linarith⟩
          have hbase := (hasSum_dirGreen1D_reflected hω₀ hu hv).mul_right ((sin1D k₂ x.2 * f.toFun x) * (sin1D k₂ y.2 * g.toFun y))
          have hfeq : (fun k₁ : ℕ => (if k₁ = 0 then (0 : ℝ) else
              (4 / ((2 * Real.pi * (k₁ : ℝ)) ^ 2 + (2 * ω₀) ^ 2)) * sin1D k₁ (1 - x.1) * sin1D k₁ (1 - (1 - y.1))) *
              ((sin1D k₂ x.2 * f.toFun x) * (sin1D k₂ y.2 * g.toFun y))) =
              fun k₁ : ℕ => if k₁ = 0 then 0 else
                (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
                  (sin2D (k₁, k₂) x * f.toFun x) * (sin2D (k₁, k₂) y * g.toFun y) := funext fun k₁ => by
            by_cases hk₁ : k₁ = 0
            · subst hk₁; simp
            · rw [if_neg hk₁, if_neg hk₁, gffEig_eq_dirFreq, div_eq_mul_inv]
              unfold sin2D
              have hs_x : sin1D k₁ (1 - x.1) = (if Even k₁ then (-1 : ℝ) else 1) * sin1D k₁ x.1 := sin1D_one_sub k₁ x.1
              have hs_y : sin1D k₁ (1 - (1 - y.1)) = sin1D k₁ y.1 := by congr 1; ring
              rw [hs_x, hs_y]; ring
          rw [hfeq] at hbase
          exact (by ring : dirGreen1DPhi ω₀ (1 - x.1) * dirGreen1DPhi ω₀ (1 - y.1) *
            (sin1D k₂ x.2 * f.toFun x * (sin1D k₂ y.2 * g.toFun y)) =
            dirGreen1DPhi ω₀ (1 - x.1) * sin1D k₂ x.2 * f.toFun x * (dirGreen1DPhi ω₀ (1 - y.1) * sin1D k₂ y.2 * g.toFun y)) ▸ hbase
    have hdom_k₁ : Summable (fun k₁ : ℕ => if k₁ = 0 then (0 : ℝ) else 16 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := by
      have hs := (summable_inv_two_pi_sq_add (by positivity : 0 < 2 * ω₀)).comp_injective Int.ofNat_injective
      refine Summable.of_nonneg_of_le (fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))
        (fun k₁ => ?_) (hs.mul_left 16)
      split_ifs
      · exact mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity))
      · rw [gffEig_eq_dirFreq]; exact le_rfl
    have hprod_int : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |f.toFun p.1| * |g.toFun p.2|) (unitSquare ×ˢ unitSquare) volume := by
      unfold IntegrableOn; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact (f.integrable.norm).mul_prod (g.integrable.norm)
    have hpt_bd : ∀ (k₁ : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)),
        |if k₁ = 0 then (0 : ℝ) else (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
          (sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)| ≤
        (if k₁ = 0 then (0 : ℝ) else 16 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) * (|f.toFun p.1| * |g.toFun p.2|) := fun k₁ p => by
      by_cases hk₁ : k₁ = 0
      · simp [hk₁]
      · simp only [hk₁, if_false, abs_mul]
        have hs1 : |if Even k₁ then (-1 : ℝ) else 1| = 1 := by split_ifs <;> norm_num
        have henn : 0 ≤ (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ := inv_nonneg.mpr (gffEig_pos h2m _).le
        rw [hs1, one_mul, show |(4 : ℝ)| = 4 by norm_num, abs_of_nonneg henn]
        have h4 : |sin2D (k₁, k₂) p.1| * |sin2D (k₁, k₂) p.2| ≤ 4 := by
          nlinarith [abs_sin2D_le (k₁, k₂) p.1, abs_sin2D_le (k₁, k₂) p.2, abs_nonneg (sin2D (k₁, k₂) p.1), abs_nonneg (sin2D (k₁, k₂) p.2)]
        have hpnn : 0 ≤ |f.toFun p.1| * |g.toFun p.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) henn) hpnn)
        linarith
    have hstep_int : ∀ k₁ : ℕ, term (k₁, k₂) = ∫ p in unitSquare ×ˢ unitSquare,
        (if k₁ = 0 then (0 : ℝ) else
          (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
            (sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)) := fun k₁ => by
      by_cases hk₁ : k₁ = 0
      · subst hk₁; simp [term]
      · simp only [term, hk₁, hk₂, or_self, if_false]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        rw [show (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
            (sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)) =
            fun p => ((if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹)) *
              ((sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)) from funext fun _ => by ring,
          integral_const_mul, integral_prod_mul (f := fun x => sin2D (k₁, k₂) x * f.toFun x) (g := fun y => sin2D (k₁, k₂) y * g.toFun y)]
        dsimp only [c]; ring
    have hF_eq : dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g = ∫ p in unitSquare ×ˢ unitSquare,
        ((dirGreen1DPhi ω₀ (1 - p.1.1) * sin1D k₂ p.1.2 * f.toFun p.1) *
          (dirGreen1DPhi ω₀ (1 - p.2.1) * sin1D k₂ p.2.2 * g.toFun p.2)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_mul (f := fun x => dirGreen1DPhi ω₀ (1 - x.1) * sin1D k₂ x.2 * f.toFun x)
          (g := fun y => dirGreen1DPhi ω₀ (1 - y.1) * sin1D k₂ y.2 * g.toFun y)]; rfl
    have hrow_summ : Summable (fun k₁ : ℕ => ‖term (k₁, k₂)‖) :=
      (hterm_summ.comp_injective (fun a b (h : (a, k₂) = (b, k₂)) => congrArg Prod.fst h)).norm
    rw [hF_eq, hasSum_iff_tendsto_nat_of_summable_norm hrow_summ]
    simp_rw [hstep_int]
    have hsum_int : ∀ N : ℕ, ∑ k₁ ∈ Finset.range N, ∫ p in unitSquare ×ˢ unitSquare,
        (if k₁ = 0 then (0 : ℝ) else (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
          (sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)) =
        ∫ p in unitSquare ×ˢ unitSquare, ∑ k₁ ∈ Finset.range N,
          (if k₁ = 0 then (0 : ℝ) else (if Even k₁ then (-1 : ℝ) else 1) * (4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) *
            (sin2D (k₁, k₂) p.1 * f.toFun p.1) * (sin2D (k₁, k₂) p.2 * g.toFun p.2)) := fun N => by
      refine (integral_finsetSum (Finset.range N) fun k₁ _ => ?_).symm
      refine (hprod_int.const_mul (if k₁ = 0 then (0 : ℝ) else 16 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹)).mono' ?_
        (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hpt_bd k₁ p)
      by_cases hk₁ : k₁ = 0
      · simp [hk₁]; exact aestronglyMeasurable_const
      · simp only [hk₁, if_false]
        exact ((measurable_const.mul (((continuous_sin2D (k₁, k₂)).measurable.comp measurable_fst).mul (f.measurable.comp measurable_fst))).mul
          (((continuous_sin2D (k₁, k₂)).measurable.comp measurable_snd).mul (g.measurable.comp measurable_snd))).aestronglyMeasurable
    simp_rw [hsum_int]
    refine tendsto_integral_of_dominated_convergence (fun p => (∑' k₁ : ℕ, if k₁ = 0 then (0 : ℝ) else 16 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) * (|f.toFun p.1| * |g.toFun p.2|))
      (fun N => (Finset.measurable_sum _ fun k₁ _ => by
        by_cases hk₁ : k₁ = 0
        · simp [hk₁]
        · simp only [hk₁, if_false]
          exact (measurable_const.mul (((continuous_sin2D (k₁, k₂)).measurable.comp measurable_fst).mul (f.measurable.comp measurable_fst))).mul
            (((continuous_sin2D (k₁, k₂)).measurable.comp measurable_snd).mul (g.measurable.comp measurable_snd))).aestronglyMeasurable)
      (hprod_int.const_mul _) (fun N => Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k₁ _ => hpt_bd k₁ p).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hdom_k₁.sum_le_tsum _ fun k₁ _ => by
            by_cases hk₁ : k₁ = 0
            · simp [hk₁]
            · simp only [hk₁, if_false]; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m _).le))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_unitSquare.prod measurableSet_unitSquare)] with p hp
      exact (h1d_sum p.1 hp.1 p.2 hp.2).tendsto_sum_nat
  have hcol_sum : HasSum (fun k₂ : ℕ => if k₂ = 0 then 0 else dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g)
      (∑' k : ℕ × ℕ, term k) := by
    have hsw : Summable (fun p : ℕ × ℕ => term (p.2, p.1)) :=
      hterm_summ.comp_injective (Equiv.prodComm ℕ ℕ).injective
    have hsw_norm : Summable (fun p : ℕ × ℕ => ‖term (p.2, p.1)‖) := hsw.norm
    have hsum_k₂_norm : Summable (fun k₂ : ℕ => ∑' k₁ : ℕ, ‖term (k₁, k₂)‖) := by
      refine summable_of_sum_le (c := ∑' p : ℕ × ℕ, ‖term (p.2, p.1)‖)
        (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun s => ?_
      have hfin : ∀ N : ℕ, ∑ k₂ ∈ s, ∑ k₁ ∈ Finset.range N, ‖term (k₁, k₂)‖ ≤ ∑' p : ℕ × ℕ, ‖term (p.2, p.1)‖ := fun N => by
        rw [← Finset.sum_product']
        exact hsw_norm.sum_le_tsum (s ×ˢ Finset.range N) fun _ _ => norm_nonneg _
      have htend : Tendsto (fun N => ∑ k₂ ∈ s, ∑ k₁ ∈ Finset.range N, ‖term (k₁, k₂)‖) atTop
          (𝓝 (∑ k₂ ∈ s, ∑' k₁ : ℕ, ‖term (k₁, k₂)‖)) :=
        tendsto_finsetSum s fun k₂ _ => (hsw_norm.prod_factor k₂).hasSum.tendsto_sum_nat
      exact le_of_tendsto htend (Eventually.of_forall hfin)
    have hsum_k₂ : Summable (fun k₂ : ℕ => ∑' k₁ : ℕ, term (k₁, k₂)) :=
      Summable.of_norm_bounded hsum_k₂_norm fun k₂ => norm_tsum_le_tsum_norm (hsw_norm.prod_factor k₂)
    have hrow_eq : (fun k₂ : ℕ => ∑' k₁ : ℕ, term (k₁, k₂)) =
        fun k₂ => if k₂ = 0 then 0 else dirReflectedFeat m k₂ f * dirReflectedFeat m k₂ g := funext fun k₂ => by
      by_cases hk₂ : k₂ = 0
      · subst hk₂; simp [term]
      · rw [if_neg hk₂, (hrow k₂ hk₂).tsum_eq]
    rw [← hrow_eq]
    have heq_tot : ∑' k₂, ∑' k₁, term (k₁, k₂) = ∑' k : ℕ × ℕ, term k := by
      rw [← hsw.tsum_prod' (fun b => hsw.prod_factor b)]; exact Equiv.tsum_eq (Equiv.prodComm ℕ ℕ) term
    rw [← heq_tot]; exact hsum_k₂.hasSum
  have htot_eq : ∑' k : ℕ × ℕ, term k = ∫ ω, phiDirPos m hm f (dirTimeReflect ω) * phiDirPos m hm g ω ∂μ := by
    have hK_cov : ∀ K : ℕ, ∫ ω, dirWick m K 1 f.toFun (dirTimeReflect ω) * dirWick m K 1 g.toFun ω ∂μ =
        ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, term k := fun K => by
      have hlin_f : ∀ ω, dirWick m K 1 f.toFun (dirTimeReflect ω) =
          ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, ((if Even k.1 then (-1 : ℝ) else 1) * (2 * c k f)) * ω ((k.1 : ℤ), (k.2 : ℤ)) := fun ω => by
        rw [dirWick_one_eq_sum_nat m K f.measurable f.integrable (dirTimeReflect ω)]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold dirTimeReflect; simp only [Int.toNat_natCast]; dsimp only [c]; ring
      have hlin_g : ∀ ω, dirWick m K 1 g.toFun ω =
          ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, (2 * c k g) * ω ((k.1 : ℤ), (k.2 : ℤ)) :=
        fun ω => dirWick_one_eq_sum_nat m K g.measurable g.integrable ω
      simp_rw [hlin_f, hlin_g, Finset.sum_mul_sum]
      have hint_kl : ∀ k l : ℕ × ℕ, Integrable (fun ω : GFFSample =>
          ((if Even k.1 then (-1 : ℝ) else 1) * (2 * c k f) * ω ((k.1 : ℤ), (k.2 : ℤ))) * (2 * c l g * ω ((l.1 : ℤ), (l.2 : ℤ)))) μ := fun k l =>
        (((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _).integrable_mul
          ((memLp_gff_eval (2 * m) h2m _ 2 (by simp)).const_mul _)).congr (Eventually.of_forall fun _ => rfl)
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_kl k l]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [integral_finsetSum _ fun l _ => hint_kl k l]
      have hterm : ∀ l ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K,
          ∫ ω, ((if Even k.1 then (-1 : ℝ) else 1) * (2 * c k f) * ω ((k.1 : ℤ), (k.2 : ℤ))) *
            (2 * c l g * ω ((l.1 : ℤ), (l.2 : ℤ))) ∂μ = if l = k then term k else 0 := fun l _ => by
        rw [show (fun ω : GFFSample => ((if Even k.1 then (-1 : ℝ) else 1) * (2 * c k f) * ω ((k.1 : ℤ), (k.2 : ℤ))) *
            (2 * c l g * ω ((l.1 : ℤ), (l.2 : ℤ)))) =
          fun ω => ((if Even k.1 then (-1 : ℝ) else 1) * 4 * c k f * c l g) * (ω ((k.1 : ℤ), (k.2 : ℤ)) * ω ((l.1 : ℤ), (l.2 : ℤ))) from funext fun _ => by ring,
          integral_const_mul]
        by_cases hlk : l = k
        · subst hlk; rw [if_pos rfl]
          have hk0 : ¬(l.1 = 0 ∨ l.2 = 0) := by simp only [Finset.mem_product, Finset.mem_Icc] at hk; omega
          rw [show (fun ω : GFFSample => ω ((l.1 : ℤ), (l.2 : ℤ)) * ω ((l.1 : ℤ), (l.2 : ℤ))) =
            fun ω => (ω ((l.1 : ℤ), (l.2 : ℤ))) ^ 2 from funext fun _ => (sq _).symm, integral_gff_eval_sq]
          dsimp only [term]; rw [if_neg hk0]; ring
        · rw [if_neg hlk]
          have hne : ((k.1 : ℤ), (k.2 : ℤ)) ≠ ((l.1 : ℤ), (l.2 : ℤ)) := fun h => hlk
            (Prod.ext (Int.ofNat.inj (congrArg Prod.fst h).symm) (Int.ofNat.inj (congrArg Prod.snd h).symm))
          rw [integral_gff_eval_mul (2 * m) h2m hne, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk]
    have hlim_sum : Tendsto (fun K : ℕ => ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, term k) atTop (𝓝 (∑' k : ℕ × ℕ, term k)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp hterm_summ.hasSum ε hε
      let K₀ := s.sup (fun k => max k.1 k.2)
      refine ⟨K₀, fun K hK => ?_⟩
      have hsub : s.filter (fun k => ¬(k.1 = 0 ∨ k.2 = 0)) ⊆ Finset.Icc 1 K ×ˢ Finset.Icc 1 K := fun k hk => by
        simp only [Finset.mem_filter] at hk
        have hle := (Finset.le_sup (f := fun p : ℕ × ℕ => max p.1 p.2) hk.1).trans hK
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨by omega, (le_max_left _ _).trans hle⟩, ⟨by omega, (le_max_right _ _).trans hle⟩⟩
      have heq_s : ∑ k ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, term k =
          ∑ k ∈ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ∪ s, term k := by
        refine Finset.sum_subset Finset.subset_union_left fun k hk hnot => ?_
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact absurd h1 hnot
        · by_cases h0 : k.1 = 0 ∨ k.2 = 0
          · simp [term, h0]
          · exact absurd (hsub (Finset.mem_filter.mpr ⟨h2, h0⟩)) hnot
      rw [heq_s]; exact hs ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ∪ s) Finset.subset_union_right
    have hlim_int : Tendsto (fun K : ℕ => ∫ ω, dirWick m K 1 f.toFun (dirTimeReflect ω) * dirWick m K 1 g.toFun ω ∂μ)
        atTop (𝓝 (∫ ω, phiDirPos m hm f (dirTimeReflect ω) * phiDirPos m hm g ω ∂μ)) := by
      let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
        Lp.compMeasurePreservingₗᵢ ℝ dirTimeReflect (measurePreserving_dirTimeReflect m hm)
      have h1 : ∀ K, ∫ ω, dirWick m K 1 f.toFun (dirTimeReflect ω) * dirWick m K 1 g.toFun ω ∂μ =
          inner ℝ (U (dirWickLp m hm K 1 f.integrable)) (dirWickLp m hm K 1 g.integrable) := fun K => by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (dirWickLp m hm K 1 f.integrable) (measurePreserving_dirTimeReflect m hm),
          (measurePreserving_dirTimeReflect m hm).quasiMeasurePreserving.ae (MemLp.coeFn_toLp (memLp_dirWick m hm K 1 f.integrable 2 (by simp))),
          MemLp.coeFn_toLp (memLp_dirWick m hm K 1 g.integrable 2 (by simp))] with ω hU hfK hgK
        change _ = inner ℝ ((Lp.compMeasurePreserving dirTimeReflect (measurePreserving_dirTimeReflect m hm) (dirWickLp m hm K 1 f.integrable)) ω) (dirWickLp m hm K 1 g.integrable ω)
        rw [hU, Function.comp_apply]; dsimp only [dirWickLp] at hfK hgK ⊢
        rw [hfK, hgK, RCLike.inner_apply, conj_trivial, mul_comm]
      have h2 : ∫ ω, phiDirPos m hm f (dirTimeReflect ω) * phiDirPos m hm g ω ∂μ =
          inner ℝ (U (dirWickLimit m hm (by omega : 1 ≤ 1) f.measurable f.integrable f.integrable_sq))
            (dirWickLimit m hm (by omega : 1 ≤ 1) g.measurable g.integrable g.integrable_sq) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_compMeasurePreserving (dirWickLimit m hm (by omega : 1 ≤ 1) f.measurable f.integrable f.integrable_sq) (measurePreserving_dirTimeReflect m hm),
          (measurePreserving_dirTimeReflect m hm).quasiMeasurePreserving.ae (dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) f.measurable f.integrable f.integrable_sq),
          dirWickLimitRep_ae_eq m hm (by omega : 1 ≤ 1) g.measurable g.integrable g.integrable_sq] with ω hU hfL hgL
        change _ = inner ℝ ((Lp.compMeasurePreserving dirTimeReflect (measurePreserving_dirTimeReflect m hm) _) ω) _
        rw [hU, Function.comp_apply]; unfold phiDirPos phiDirUnit
        rw [hfL, hgL, RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [h1, h2]
      exact (U.continuous.tendsto _ |>.comp (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) f.measurable f.integrable f.integrable_sq)).inner
        (tendsto_dirWickLp m hm (by omega : 1 ≤ 1) g.measurable g.integrable g.integrable_sq)
    exact tendsto_nhds_unique hlim_sum (hlim_int.congr hK_cov)
  exact htot_eq ▸ hcol_sum

theorem summable_dirReflectedFeat_sq (m : ℝ) (hm : 0 < m) (f : DirPosTimeTest) :
    Summable (fun k₂ : ℕ => (if k₂ = 0 then 0 else dirReflectedFeat m k₂ f) ^ 2) := by
  have h := (hasSum_integral_phiDirPos_timeReflect_mul m hm f f).summable
  exact h.congr fun k₂ => by split_ifs <;> simp [sq]

end

end SymmetryPhysics.QFT2D.Phi42D
