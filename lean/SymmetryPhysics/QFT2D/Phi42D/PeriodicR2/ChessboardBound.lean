/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.CubicPosTime

/-!
# 2D Fröhlich–Simon Chessboard Inequality on Periodic Tori `T²_{2^k}`

Proves the 2D Chessboard Inequality on growing periodic tori `T²_{2^k}` for both the smeared
field `φ` and the smeared cubic Wick power `:φ³:` for every `m > 0`, `lam > 0`:

1. **OS Cauchy–Schwarz for Exponentials (`lintegral_exp_os_cauchy_schwarz`):**
   for any measurable `X ∈ InPosTimeL2Closure m hm`,
   `(∫⁻ exp X ∂phi4Measure)² ≤ ∫⁻ exp (X ∘ Θ + X) ∂phi4Measure` via monotone bounded Lipschitz
   truncation `exp (min X R)`.
2. **Axis-1 Doubling & Coordinate Swap (`doubleAxis1`, `lintegral_exp_wickLimit_double`,
   `lintegral_exp_wickLimit_swap`):** reflects and translates test functions supported in
   `[0, w] × [0, 1]` to `[0, 2w] × [0, 1]` while preserving their `L^∞` bound.
3. **Unit-Cell Chessboard Bounds (`chessboard_exp_phi_unitCell`,
   `chessboard_exp_cubic_unitCell`):** iterates `k` doublings along axis 1, swaps axes, and
   iterates `k` doublings along axis 2, combining with `one_le_torusPartition`,
   `torus_nelson_source_le`, and `torus_nelson_quartic_cubic_le` to obtain exact `k`-independent
   exponential bounds on every unit cell `[0, 2^{-k}]²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Absolute Continuity, `Lp` Sum Helper, and Exponential OS Cauchy–Schwarz -/

theorem ae_phi4_of_ae_gff {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) {p : GFFSample → Prop}
    (hp : ∀ᵐ ω ∂gffMeasure m hm, p ω) : ∀ᵐ ω ∂phi4Measure m hm lam hlam, p ω := by
  have hac : phi4Measure m hm lam hlam ≪ gffMeasure m hm := by
    unfold phi4Measure
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  exact Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hac) hp

theorem ae_torus_of_ae_gff {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {p : GFFSample → Prop} (hp : ∀ᵐ ω ∂torusGFFMeasure L hL m hm, p ω) :
    ∀ᵐ ω ∂torusMeasure L hL m hm lam hlam, p ω :=
  ae_phi4_of_ae_gff (by unfold torusMass; positivity) (by unfold torusCoupling; positivity) hp

theorem lp_coeFn_finset_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Lp ℝ p μ) :
    ((∑ i ∈ s, f i : Lp ℝ p μ) : α → ℝ) =ᵐ[μ] fun x => ∑ i ∈ s, (f i : α → ℝ) x := by
  induction s using Finset.induction_on with
  | empty => exact (Lp.coeFn_zero ℝ p μ).mono fun x hx => by simpa using hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
    simp only [Pi.add_apply, Finset.sum_insert ha] at hadd ⊢
    rw [hadd, hih]

/-- **OS Cauchy–Schwarz for Exponentials in `ℝ≥0∞`:**
for every measurable `X ∈ InPosTimeL2Closure m hm`,
`(∫⁻ exp X ∂phi4Measure)² ≤ ∫⁻ exp (X ∘ Θ + X) ∂phi4Measure`. -/
theorem lintegral_exp_os_cauchy_schwarz {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {X : GFFSample → ℝ} (hX_meas : Measurable X) (hX_pos : InPosTimeL2Closure m hm X) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂phi4Measure m hm lam hlam) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X (gffTimeReflect ω) + X ω)) ∂phi4Measure m hm lam hlam := by
  let μ := phi4Measure m hm lam hlam
  let B := (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm
  have hB_symm : B.IsSymm := (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
  have hB_pos : ∀ v, 0 ≤ B v v := (phi4OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
  let F : ℕ → GFFSample → ℝ := fun R ω => Real.exp (min (X ω) (R : ℝ))
  have hF_step : ∀ R : ℕ, (∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (X (gffTimeReflect ω) + X ω)) ∂μ := fun R => by
    have hlip : ∀ a b : ℝ, |Real.exp (min a (R : ℝ)) - Real.exp (min b (R : ℝ))| ≤ Real.exp (R : ℝ) * |a - b| := by
      have hone : ∀ u v : ℝ, u ≤ v → v ≤ (R : ℝ) → Real.exp v - Real.exp u ≤ Real.exp (R : ℝ) * (v - u) := fun u v huv hv => by
        rw [show Real.exp v - Real.exp u = Real.exp v * (1 - Real.exp (u - v)) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
        exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (u - v)]) (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hv) (by linarith))
      have hexp : ∀ u v : ℝ, u ≤ (R : ℝ) → v ≤ (R : ℝ) → |Real.exp u - Real.exp v| ≤ Real.exp (R : ℝ) * |u - v| := fun u v hu hv => by
        rcases le_total u v with huv | hvu
        · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr huv)), abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
          exact hone u v huv hv
        · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)), abs_of_nonneg (sub_nonneg.mpr hvu)]
          exact hone v u hvu hu
      intro a b
      refine (hexp (min a (R : ℝ)) (min b (R : ℝ)) (min_le_right _ _) (min_le_right _ _)).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      have hmin : ∀ u v : ℝ, min u (R : ℝ) - min v (R : ℝ) ≤ |u - v| := fun u v => by
        simp only [min_def]; split_ifs <;> linarith [le_abs_self (u - v), abs_nonneg (u - v)]
      exact abs_le.mpr ⟨by linarith [hmin b a, abs_sub_comm b a], hmin a b⟩
    have hF_bd : ∀ ω, |F R ω| ≤ Real.exp (R : ℝ) := fun ω => by
      dsimp only [F]; rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (min_le_right _ _)
    have hF_in : InPosTimeL2Closure m hm (F R) :=
      inPosTimeL2Closure_comp_lipschitz_bdd m hm hX_pos (Real.exp_pos _).le hlip fun x => by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (min_le_right _ _)
    let uF : PosTimeObs m hm := ⟨F R, hF_in, ⟨Real.exp (R : ℝ), hF_bd⟩⟩
    let u1 : PosTimeObs m hm := ⟨fun _ => 1, inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm 1), ⟨1, fun _ => by norm_num⟩⟩
    have hcs := bilinForm_cauchy_schwarz B hB_symm hB_pos u1 uF
    have hB11 : B u1 u1 = 1 := by change ∫ _ω, (1 : ℝ) * 1 ∂μ = 1; simp
    have hB1F : B u1 uF = ∫ ω, F R ω ∂μ := by change ∫ ω, (1 : ℝ) * F R ω ∂μ = _; simp
    have hBFF : B uF uF = ∫ ω, F R (gffTimeReflect ω) * F R ω ∂μ := rfl
    rw [hB11, hB1F, hBFF, one_mul] at hcs
    have hF_meas : Measurable (F R) := Real.continuous_exp.measurable.comp (hX_meas.min measurable_const)
    have hF_int : Integrable (F R) μ := (integrable_const (Real.exp (R : ℝ))).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hF_bd ω)
    have hFF_int : Integrable (fun ω => F R (gffTimeReflect ω) * F R ω) μ :=
      (integrable_const (Real.exp (R : ℝ) * Real.exp (R : ℝ))).mono'
        ((hF_meas.comp measurable_gffTimeReflect).mul hF_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hF_bd _) (hF_bd _) (abs_nonneg _) (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ => (Real.exp_pos _).le)]
    refine (ENNReal.ofReal_le_ofReal hcs).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hFF_int (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
    dsimp only [F]; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (add_le_add (min_le_left _ _) (min_le_left _ _))
  have hsup : (fun ω => ENNReal.ofReal (Real.exp (X ω))) = fun ω => ⨆ R : ℕ, ENNReal.ofReal (F R ω) := funext fun ω => by
    refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_left _ _)))
    obtain ⟨R, hR⟩ := exists_nat_gt (X ω)
    exact le_iSup_of_le R (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by rw [min_eq_left hR.le])))
  have hmono : Monotone fun R : ℕ => fun ω => ENNReal.ofReal (F R ω) := fun R₁ R₂ hle ω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (min_le_min_left _ (by exact_mod_cast hle)))
  change (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ) ^ 2 ≤ _
  rw [hsup, lintegral_iSup (f := fun R ω => ENNReal.ofReal (F R ω))
    (fun R => ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hX_meas.min measurable_const))) hmono]
  have hpow_sup : (⨆ R : ℕ, ∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 = ⨆ R : ℕ, (∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) ^ 2 := by
    refine le_antisymm ?_ (iSup_le fun R => pow_le_pow_left' (le_iSup (fun R => ∫⁻ ω, ENNReal.ofReal (F R ω) ∂μ) R) 2)
    rw [sq, ENNReal.iSup_mul]
    refine iSup_le fun R₁ => ?_; rw [ENNReal.mul_iSup]
    refine iSup_le fun R₂ => le_iSup_of_le (max R₁ R₂) ?_
    rw [sq]; exact mul_le_mul' (lintegral_mono fun ω => hmono (le_max_left R₁ R₂) ω) (lintegral_mono fun ω => hmono (le_max_right R₁ R₂) ω)
  rw [hpow_sup]; exact iSup_le hF_step

/-! ### 2. Axis-1 Doubling, `wickSmearedLimit` Equivariance, and Coordinate Swap -/

/-- Axis-1 reflected-and-shifted doubling of a test function supported in `[0, w] × [0, 1]`. -/
def doubleAxis1 (w : ℝ) (h : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  if y.1 ≤ w then h (w - y.1, y.2) else h (y.1 - w, y.2)

theorem measurable_doubleAxis1 (w : ℝ) {h : ℝ × ℝ → ℝ} (hh : Measurable h) : Measurable (doubleAxis1 w h) :=
  Measurable.ite (measurableSet_Iic.preimage measurable_fst)
    (hh.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
    (hh.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd))

theorem abs_doubleAxis1_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {h : ℝ × ℝ → ℝ} {M : ℝ}
    (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) (y : ℝ × ℝ) (hy : y ∈ unitSquare) :
    |doubleAxis1 w h y| ≤ M := by
  unfold doubleAxis1; split_ifs with hle
  · exact hh_bd _ ⟨⟨by linarith, by linarith [hy.1.1]⟩, hy.2⟩
  · push Not at hle; exact hh_bd _ ⟨⟨by linarith, by linarith [hy.1.2]⟩, hy.2⟩

theorem doubleAxis1_support {w : ℝ} (hw0 : 0 ≤ w) {h : ℝ × ℝ → ℝ}
    (hh_supp : ∀ y ∈ unitSquare, w < y.1 → h y = 0) {y : ℝ × ℝ} (hy : y ∈ unitSquare) (hy2 : 2 * w < y.1) :
    doubleAxis1 w h y = 0 := by
  unfold doubleAxis1; rw [if_neg (by linarith)]
  exact hh_supp _ ⟨⟨by linarith, by linarith [hy.1.2]⟩, hy.2⟩ (by linarith)

theorem doubleAxis1_support_snd {w : ℝ} {h : ℝ × ℝ → ℝ} {b : ℝ}
    (hh_supp2 : ∀ y ∈ unitSquare, b < y.2 → h y = 0) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    {y : ℝ × ℝ} (hy : y ∈ unitSquare) (hy2 : b < y.2) :
    doubleAxis1 w h y = 0 := by
  unfold doubleAxis1; split_ifs with hle
  · exact hh_supp2 _ ⟨⟨by linarith, by linarith [hy.1.1]⟩, hy.2⟩ hy2
  · push Not at hle; exact hh_supp2 _ ⟨⟨by linarith, by linarith [hy.1.2]⟩, hy.2⟩ hy2

private lemma doubleAxis1_ae_eq_sum {w : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 1 / 2) {h : ℝ × ℝ → ℝ}
    (hh_supp : ∀ y ∈ unitSquare, w < y.1 → h y = 0) :
    ∀ᵐ y ∂(volume.restrict unitSquare),
      doubleAxis1 w h y =
        h (fractPt (y.1 - w, y.2)) + h (timeReflect (fractPt (y.1 - w, y.2))) := by
  have hz : ∀ c : ℝ, volume {y : ℝ × ℝ | y.1 = c} = 0 := fun c => by
    rw [show {y : ℝ × ℝ | y.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz w : ∀ᵐ y : ℝ × ℝ, y.1 ≠ w),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy h0 hne h1 hy2
  have hy2_f : Int.fract y.2 = y.2 := Int.fract_eq_self.mpr ⟨hy.2.1, lt_of_le_of_ne hy.2.2 hy2⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1' : y.1 - w = (y.1 - w + 1) + ((-1 : ℤ) : ℝ) := by push_cast; ring
    have hf1 : Int.fract (y.1 - w) = y.1 - w + 1 := by
      conv_lhs => rw [h1']
      rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hy.1.1], by linarith⟩]
    have hzero : h (fractPt (y.1 - w, y.2)) = 0 :=
      hh_supp _ (fractPt_mem_unitSquare _) (by dsimp only [fractPt]; rw [hf1]; linarith [lt_of_le_of_ne hy.1.1 (Ne.symm h0)])
    unfold doubleAxis1; rw [if_pos hlt.le, hzero, zero_add]; congr 1
    unfold fractPt timeReflect; rw [hf1, hy2_f]; refine Prod.ext (by dsimp; ring) rfl
  · have hf1 : Int.fract (y.1 - w) = y.1 - w := Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1.2]⟩
    have hzero : h (timeReflect (fractPt (y.1 - w, y.2))) = 0 :=
      hh_supp _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _))
        (by unfold fractPt timeReflect; rw [hf1]; linarith [lt_of_le_of_ne hy.1.2 h1])
    unfold doubleAxis1; rw [if_neg (not_le.mpr hgt), hzero, add_zero]; congr 1
    unfold fractPt; rw [hf1, hy2_f]

theorem wickSmearedLimit_ae_eq_of_ae_test {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ y ∈ unitSquare, |f₁ y| ≤ M₁) (hb₂ : ∀ y ∈ unitSquare, |f₂ y| ≤ M₂)
    (hae : f₁ =ᵐ[volume.restrict unitSquare] f₂) :
    wickSmearedLimit m hm hd hf₁ hM₁ hb₁ = wickSmearedLimit m hm hd hf₂ hM₂ hb₂ := by
  refine tendsto_nhds_unique (tendsto_wickSmearedLp m hm hd hf₁ hM₁ hb₁)
    ((tendsto_wickSmearedLp m hm hd hf₂ hM₂ hb₂).congr fun N => Lp.ext ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₁ hM₁ hb₁ 2 (by simp)),
    MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₂ hM₂ hb₂ 2 (by simp))] with ω h1 h2
  dsimp only [wickSmearedLp] at h1 h2 ⊢; rw [h1, h2]; unfold wickSmeared
  exact integral_congr_ae (hae.symm.mono fun x hx => by dsimp only at hx ⊢; rw [hx])

theorem wickSmearedLimit_comp_mp {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    (e : GFFSample ≃ᵐ GFFSample) (he : MeasurePreserving e (gffMeasure m hm) (gffMeasure m hm))
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ y ∈ unitSquare, |f₁ y| ≤ M₁) (hb₂ : ∀ y ∈ unitSquare, |f₂ y| ≤ M₂)
    (hN : ∀ N ω, wickSmeared m N d f₁ (e ω) = wickSmeared m N d f₂ ω) :
    (fun ω => (wickSmearedLimit m hm hd hf₁ hM₁ hb₁ : GFFSample → ℝ) (e ω)) =ᵐ[gffMeasure m hm]
      (wickSmearedLimit m hm hd hf₂ hM₂ hb₂ : GFFSample → ℝ) := by
  have hmem : MemLp (fun ω => (wickSmearedLimit m hm hd hf₁ hM₁ hb₁ : GFFSample → ℝ) (e ω)) 2 (gffMeasure m hm) :=
    (Lp.memLp _).comp_measurePreserving he
  have hL2 : Tendsto (fun N => ‖wickSmearedLp m hm N d hf₂ hM₂ hb₂ - hmem.toLp _‖ ^ 2) atTop (nhds 0) := by
    have heq : ∀ N, ‖wickSmearedLp m hm N d hf₂ hM₂ hb₂ - hmem.toLp _‖ ^ 2 =
        ‖wickSmearedLp m hm N d hf₁ hM₁ hb₁ - wickSmearedLimit m hm hd hf₁ hM₁ hb₁‖ ^ 2 := fun N => by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      trans ∫ ω, (wickSmeared m N d f₁ (e ω) - (wickSmearedLimit m hm hd hf₁ hM₁ hb₁ : GFFSample → ℝ) (e ω)) ^ 2 ∂gffMeasure m hm
      · refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N d hf₂ hM₂ hb₂) (hmem.toLp _),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₂ hM₂ hb₂ 2 (by simp)), hmem.coeFn_toLp] with ω hsub ha hb
        dsimp only [wickSmearedLp] at hsub ha hb ⊢; rw [hsub, Pi.sub_apply, ha, hb, RCLike.inner_apply, conj_trivial, sq, hN N ω]
      · rw [he.integral_comp' (f := e) (fun ω => (wickSmeared m N d f₁ ω - (wickSmearedLimit m hm hd hf₁ hM₁ hb₁ : GFFSample → ℝ) ω) ^ 2)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N d hf₁ hM₁ hb₁) (wickSmearedLimit m hm hd hf₁ hM₁ hb₁),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₁ hM₁ hb₁ 2 (by simp))] with ω hsub ha
        dsimp only [wickSmearedLp] at hsub ha ⊢; rw [hsub, Pi.sub_apply, ha, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [heq]
    simpa [sub_self] using (((tendsto_wickSmearedLp m hm hd hf₁ hM₁ hb₁).sub (tendsto_const_nhds (x := wickSmearedLimit m hm hd hf₁ hM₁ hb₁))).norm).pow 2
  have ht : Tendsto (fun N => wickSmearedLp m hm N d hf₂ hM₂ hb₂) atTop (nhds (hmem.toLp _)) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL2 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
    have hlt := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    nlinarith [norm_nonneg (wickSmearedLp m hm N d hf₂ hM₂ hb₂ - hmem.toLp _)]
  exact hmem.coeFn_toLp.symm.trans (by rw [tendsto_nhds_unique ht (tendsto_wickSmearedLp m hm hd hf₂ hM₂ hb₂)])

theorem wickSmearedLimit_add_ae {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {f₁ f₂ : ℝ × ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ y ∈ unitSquare, |f₁ y| ≤ M₁) (hb₂ : ∀ y ∈ unitSquare, |f₂ y| ≤ M₂) :
    (wickSmearedLimit m hm hd (hf₁.add hf₂) (add_nonneg hM₁ hM₂)
        (fun y hy => (abs_add_le _ _).trans (add_le_add (hb₁ y hy) (hb₂ y hy))) : GFFSample → ℝ) =ᵐ[gffMeasure m hm]
      fun ω => (wickSmearedLimit m hm hd hf₁ hM₁ hb₁ : GFFSample → ℝ) ω +
        (wickSmearedLimit m hm hd hf₂ hM₂ hb₂ : GFFSample → ℝ) ω := by
  have hLp_eq : wickSmearedLimit m hm hd (hf₁.add hf₂) (add_nonneg hM₁ hM₂)
      (fun y hy => (abs_add_le _ _).trans (add_le_add (hb₁ y hy) (hb₂ y hy))) =
      wickSmearedLimit m hm hd hf₁ hM₁ hb₁ + wickSmearedLimit m hm hd hf₂ hM₂ hb₂ := by
    refine tendsto_nhds_unique (tendsto_wickSmearedLp m hm hd _ _ _)
      (((tendsto_wickSmearedLp m hm hd hf₁ hM₁ hb₁).add (tendsto_wickSmearedLp m hm hd hf₂ hM₂ hb₂)).congr fun N => Lp.ext ?_)
    filter_upwards [Lp.coeFn_add (wickSmearedLp m hm N d hf₁ hM₁ hb₁) (wickSmearedLp m hm N d hf₂ hM₂ hb₂),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₁ hM₁ hb₁ 2 (by simp)),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf₂ hM₂ hb₂ 2 (by simp)),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N d (hf₁.add hf₂) (add_nonneg hM₁ hM₂)
        (fun y hy => (abs_add_le _ _).trans (add_le_add (hb₁ y hy) (hb₂ y hy))) 2 (by simp))] with ω hadd h1 h2 h12
    dsimp only [wickSmearedLp] at hadd h1 h2 h12 ⊢; rw [hadd, Pi.add_apply, h1, h2, h12]; unfold wickSmeared
    have hcont : Continuous fun x : ℝ × ℝ => wickPoly d (gffVar m N) (gffCutoff N ω x) :=
      (continuous_wickPoly d _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
    have hint : ∀ (u : ℝ × ℝ → ℝ) (Mu : ℝ), Measurable u → (∀ x ∈ unitSquare, |u x| ≤ Mu) →
        IntegrableOn (fun x => wickPoly d (gffVar m N) (gffCutoff N ω x) * u x) unitSquare volume := fun u Mu hu hbu =>
      (integrableOn_const (C := max C 0 * max Mu 0) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hcont.measurable.mul hu).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
            ((hbu x hx).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
    rw [← integral_add (hint f₁ M₁ hf₁ hb₁) (hint f₂ M₂ hf₂ hb₂)]
    exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by dsimp only [Pi.add_apply]; ring
  rw [hLp_eq]; exact Lp.coeFn_add _ _

theorem wickSmearedLimit_const_mul {m : ℝ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d) (c : ℝ)
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y ∈ unitSquare, |f y| ≤ M) :
    wickSmearedLimit m hm hd (hf.const_mul c) (mul_nonneg (abs_nonneg c) hM)
        (fun y hy => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y hy) (abs_nonneg c)) =
      c • wickSmearedLimit m hm hd hf hM hb := by
  refine tendsto_nhds_unique (tendsto_wickSmearedLp m hm hd _ _ _)
    (((tendsto_wickSmearedLp m hm hd hf hM hb).const_smul c).congr fun N => Lp.ext ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared m hm N d (hf.const_mul c) (mul_nonneg (abs_nonneg c) hM)
      (fun y hy => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y hy) (abs_nonneg c)) 2 (by simp)),
    Lp.coeFn_smul c (wickSmearedLp m hm N d hf hM hb),
    MemLp.coeFn_toLp (memLp_wickSmeared m hm N d hf hM hb 2 (by simp))] with ω h1 h2 h3
  dsimp only [wickSmearedLp] at h1 h2 h3 ⊢; rw [h2, Pi.smul_apply, smul_eq_mul, h3, h1]
  unfold wickSmeared; rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_unitSquare fun _ _ => by ring

private lemma lintegral_exp_wickLimit_double {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {w : ℝ} (hw0 : 0 < w) (hw2 : w ≤ 1 / 2)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_supp : ∀ y ∈ unitSquare, w < y.1 → h y = 0)
    (X : GFFSample → ℝ) (hX_meas : Measurable X) (hX_pos : InPosTimeL2Closure m hm X)
    (hX_ae : X =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm hd hh_meas hM hh_bd : GFFSample → ℝ) ω)
    (Xd : GFFSample → ℝ)
    (hXd_ae : Xd =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm hd (measurable_doubleAxis1 w hh_meas) hM
        (abs_doubleAxis1_le hw0.le (by linarith) hh_bd) : GFFSample → ℝ) ω) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂phi4Measure m hm lam hlam) ^ 2 ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Xd ω)) ∂phi4Measure m hm lam hlam := by
  refine (lintegral_exp_os_cauchy_schwarz hm hlam hX_meas hX_pos).trans_eq ?_
  rw [← (measurePreserving_gffTranslate_phi4 m hm hlam (w, 0)).lintegral_comp_emb (gffTranslateEquiv (w, 0)).measurableEmbedding]
  refine lintegral_congr_ae (ae_phi4_of_ae_gff hm hlam ?_)
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hfr_m : Measurable (fun y : ℝ × ℝ => fractPt (y.1 - w, y.2)) :=
    measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have h1 := wickSmearedLimit_comp_mp hm hd gffTimeReflectEquiv (measurePreserving_gffTimeReflect m hm)
    hh_meas (hh_meas.comp htr_m) hM hM hh_bd (fun y hy => hh_bd _ (timeReflect_mem_unitSquare.mpr hy))
    (fun N ω => wickSmeared_timeReflect m N d hh_meas hM hh_bd ω)
  have hsum_ae := wickSmearedLimit_add_ae hm hd hh_meas (hh_meas.comp htr_m) hM hM hh_bd
    (fun y hy => hh_bd _ (timeReflect_mem_unitSquare.mpr hy))
  have h2 := wickSmearedLimit_comp_mp hm hd (gffTranslateEquiv (w, 0)) (measurePreserving_gffTranslate m hm (w, 0))
    (hh_meas.add (hh_meas.comp htr_m))
    ((hh_meas.comp hfr_m).add (hh_meas.comp (htr_m.comp hfr_m)))
    (add_nonneg hM hM) (add_nonneg hM hM)
    (fun y hy => (abs_add_le _ _).trans (add_le_add (hh_bd y hy) (hh_bd _ (timeReflect_mem_unitSquare.mpr hy))))
    (fun y _ => (abs_add_le _ _).trans (add_le_add (hh_bd _ (fractPt_mem_unitSquare _))
      (hh_bd _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _)))))
    (fun N ω => by
      have ht := wickSmeared_translate m N d (w, 0) (hh_meas.add (hh_meas.comp htr_m)) (add_nonneg hM hM)
        (fun y hy => (abs_add_le _ _).trans (add_le_add (hh_bd y hy) (hh_bd _ (timeReflect_mem_unitSquare.mpr hy)))) ω
      have hfn : (fun x : ℝ × ℝ => (h + h ∘ timeReflect) (fractPt (x.1 - w, x.2 - 0))) =
          ((h ∘ fun y => fractPt (y.1 - w, y.2)) + (h ∘ timeReflect ∘ fun y => fractPt (y.1 - w, y.2))) := by
        funext x; simp only [sub_zero, Pi.add_apply, Function.comp_apply]
      exact ht.trans (by rw [hfn]))
  have h3 := wickSmearedLimit_ae_eq_of_ae_test hm hd (measurable_doubleAxis1 w hh_meas)
    ((hh_meas.comp hfr_m).add (hh_meas.comp (htr_m.comp hfr_m))) hM (add_nonneg hM hM)
    (abs_doubleAxis1_le hw0.le (by linarith) hh_bd)
    (fun y _ => (abs_add_le _ _).trans (add_le_add (hh_bd _ (fractPt_mem_unitSquare _))
      (hh_bd _ (timeReflect_mem_unitSquare.mpr (fractPt_mem_unitSquare _)))))
    (doubleAxis1_ae_eq_sum hw0 hw2 hh_supp)
  have hX_tr := (measurePreserving_gffTimeReflect m hm).quasiMeasurePreserving.ae hX_ae
  have hX_tr_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hX_tr
  have hX_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hX_ae
  have h1_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae h1
  have hsum_t := (measurePreserving_gffTranslate m hm (w, 0)).quasiMeasurePreserving.ae hsum_ae
  filter_upwards [hX_tr_t, hX_t, h1_t, hsum_t, h2, hXd_ae] with ω ha hb hc hd_ae he hf
  change (wickSmearedLimit m hm hd hh_meas hM hh_bd : GFFSample → ℝ) (gffTimeReflect (gffTranslate (w, 0) ω)) = _ at hc
  change (wickSmearedLimit m hm hd _ _ _ : GFFSample → ℝ) (gffTranslate (w, 0) ω) = _ at he
  rw [ha, hb, hc, ← mul_add, add_comm, ← hd_ae, he, ← h3, hf]

private lemma lintegral_exp_wickLimit_swap {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {d : ℕ} (hd : 1 ≤ d) (c : ℝ) {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M)
    (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M) (X Xs : GFFSample → ℝ)
    (hX_ae : X =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm hd hh_meas hM hh_bd : GFFSample → ℝ) ω)
    (hXs_ae : Xs =ᵐ[gffMeasure m hm] fun ω => c * (wickSmearedLimit m hm hd (hh_meas.comp measurable_swap) hM
        (fun _ hy => hh_bd _ ⟨hy.2, hy.1⟩) : GFFSample → ℝ) ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂phi4Measure m hm lam hlam =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (Xs ω)) ∂phi4Measure m hm lam hlam := by
  rw [← (measurePreserving_gffSwap_phi4 m hm hlam).lintegral_comp_emb gffSwapEquiv.measurableEmbedding]
  refine lintegral_congr_ae (ae_phi4_of_ae_gff hm hlam ?_)
  have hsw := wickSmearedLimit_comp_mp hm hd gffSwapEquiv (measurePreserving_gffSwap m hm)
    hh_meas (hh_meas.comp measurable_swap) hM hM hh_bd (fun _ hy => hh_bd _ ⟨hy.2, hy.1⟩)
    (fun N ω => wickSmeared_swap m N d ω)
  filter_upwards [(measurePreserving_gffSwap m hm).quasiMeasurePreserving.ae hX_ae, hsw, hXs_ae] with ω ha hb hc
  change (wickSmearedLimit m hm hd hh_meas hM hh_bd : GFFSample → ℝ) (gffSwap ω) = _ at hb
  rw [ha, hb, hc]

private lemma ennreal_pow_le_pow_imp {a b : ℝ≥0∞} {n : ℕ} (hn : 0 < n) (h : a ^ n ≤ b ^ n) : a ≤ b := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (a ^ n) ^ ((n : ℝ)⁻¹) ≤ (b ^ n) ^ ((n : ℝ)⁻¹) := ENNReal.rpow_le_rpow h (by positivity)
  simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hn'.ne', ENNReal.rpow_one] using h1

/-! ### 3. Unit-Cell 2D Chessboard Bounds for `φ` and `:φ³:` -/

/-- **2D Chessboard Inequality for `exp(φ)` on a Unit Cell of `T²_{2^k}`:**
for every `k : ℕ`, `m > 0`, `lam > 0`, and bounded measurable `h` supported on `[0, 2^{-k}]²`
with `|h| ≤ M`, `∫⁻ exp(φ((2^k)² h)) ∂torusMeasure ≤ √(neuExpBound m (2*lam) 0) * exp((M/m)²)`,
completely independent of `k`. -/
theorem chessboard_exp_phi_unitCell (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) {M : ℝ} (hM : 0 ≤ M) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ M)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0) :
    let hL : 0 < 2 ^ k := by positivity
    let hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
    let f : ℝ × ℝ → ℝ := fun y => ((2 ^ k : ℕ) : ℝ) ^ 2 * h y
    let hf_meas : Measurable f := hh_meas.const_mul _
    let hf_bd : ∀ y ∈ unitSquare, |f y| ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 * M := fun y hy => by
      dsimp only [f]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_left (hh_bd y hy) (sq_nonneg _)
    ∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ k) m) hLm hf_meas (by positivity) hf_bd ω))
      ∂torusMeasure (2 ^ k) hL m hm lam hlam.le ≤
      ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) := by
  intro hL hLm f hf_meas hf_bd
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  let c : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hc0 : 0 ≤ c := by positivity
  have hscale_ae : ∀ (v : ℝ × ℝ → ℝ) (hv_m : Measurable v) (hv_bd : ∀ y ∈ unitSquare, |v y| ≤ M),
      phiSmeared (torusMass (2 ^ k) m) hLm (hv_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hv_bd y hy) hc0) =ᵐ[gffMeasure (torusMass (2 ^ k) m) hLm]
      fun ω => c * (wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1) hv_m hM hv_bd : GFFSample → ℝ) ω := fun v hv_m hv_bd => by
    have hLp : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1) (hv_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hv_bd y hy) hc0) =
        c • wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1) hv_m hM hv_bd := by
      have := wickSmearedLimit_const_mul hLm (by omega : 1 ≤ 1) c hv_m hM hv_bd
      simpa [abs_of_nonneg hc0] using this
    filter_upwards [phiSmeared_ae_eq _ _ _ _ _, Lp.coeFn_smul c (wickSmearedLimit _ _ (by omega : 1 ≤ 1) hv_m hM hv_bd)] with ω h1 h2
    rw [h1, hLp, h2, Pi.smul_apply, smul_eq_mul]
  have h1d : ∀ (r : ℕ) (u : ℝ × ℝ → ℝ) (hu_m : Measurable u) (hu_bd : ∀ y ∈ unitSquare, |u y| ≤ M)
      (hu_s1 : ∀ y ∈ unitSquare, ((2 ^ r : ℕ) : ℝ)⁻¹ < y.1 → u y = 0),
      ∃ (u' : ℝ × ℝ → ℝ) (hu'_m : Measurable u') (hu'_bd : ∀ y ∈ unitSquare, |u' y| ≤ M),
        (∀ b : ℝ, (∀ y ∈ unitSquare, b < y.2 → u y = 0) → ∀ y ∈ unitSquare, b < y.2 → u' y = 0) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ k) m) hLm (hu_m.const_mul c) (mul_nonneg hc0 hM)
          (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu_bd y hy) hc0) ω)) ∂μ) ^ (2 ^ r) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ k) m) hLm (hu'_m.const_mul c) (mul_nonneg hc0 hM)
          (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu'_bd y hy) hc0) ω)) ∂μ := by
    intro r
    induction r with
    | zero => intro u hu_m hu_bd _; exact ⟨u, hu_m, hu_bd, fun _ h => h, by simp⟩
    | succ s ih =>
      intro u hu_m hu_bd hu_s1
      let w : ℝ := ((2 ^ (s + 1) : ℕ) : ℝ)⁻¹
      have hw0 : 0 < w := by dsimp [w]; positivity
      have hw2 : w ≤ 1 / 2 := by
        dsimp [w]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        have : (2 : ℕ) ≤ 2 ^ (s + 1) := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      let ud := doubleAxis1 w u
      have hud_m : Measurable ud := measurable_doubleAxis1 w hu_m
      have hud_bd : ∀ y ∈ unitSquare, |ud y| ≤ M := abs_doubleAxis1_le hw0.le (by linarith) hu_bd
      have hud_s1 : ∀ y ∈ unitSquare, ((2 ^ s : ℕ) : ℝ)⁻¹ < y.1 → ud y = 0 := fun y hy hy1 =>
        doubleAxis1_support hw0.le hu_s1 hy (by
          have heq : 2 * w = ((2 ^ s : ℕ) : ℝ)⁻¹ := by dsimp [w]; rw [pow_succ]; push_cast; field_simp
          linarith)
      obtain ⟨u', hu'_m, hu'_bd, hu'_s2, hpow_s⟩ := ih ud hud_m hud_bd hud_s1
      refine ⟨u', hu'_m, hu'_bd, fun b hb => hu'_s2 b (fun y hy hy2 => doubleAxis1_support_snd hb hw0.le (by linarith) hy hy2), ?_⟩
      let pt : PosTimeTest :=
        ⟨fun y => c * u y, hu_m.const_mul c, c * M, mul_nonneg hc0 hM,
          fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hu_bd y hy) hc0,
          fun y hy hy1 => by rw [hu_s1 y hy (lt_of_le_of_lt hw2 hy1), mul_zero]⟩
      have hX_pos : InPosTimeL2Closure (torusMass (2 ^ k) m) hLm (phiSmeared (torusMass (2 ^ k) m) hLm pt.measurable pt.bound_nonneg pt.abs_le) := by
        simpa [phiSmearedPos, pow_one] using inPosTimeL2Closure_phiSmearedPos_pow (torusMass (2 ^ k) m) hLm pt 1
      have hstep := lintegral_exp_wickLimit_double hLm hlamL (by omega : 1 ≤ 1) c hw0 hw2 hu_m hM hu_bd hu_s1
        _ (measurable_phiSmeared _ _ _ _ _) hX_pos (hscale_ae u hu_m hu_bd) _ (hscale_ae ud hud_m hud_bd)
      rw [pow_succ', pow_mul]
      exact (pow_le_pow_left' hstep (2 ^ s)).trans hpow_s
  obtain ⟨h₁, hh₁_m, hh₁_bd, hh₁_s2, hpow₁⟩ := h1d k h hh_meas hh_bd hh_s1
  have hh₁_s2' := hh₁_s2 ((2 ^ k : ℕ) : ℝ)⁻¹ hh_s2
  let h₁s : ℝ × ℝ → ℝ := fun y => h₁ (y.2, y.1)
  have hh₁s_m : Measurable h₁s := hh₁_m.comp measurable_swap
  have hh₁s_bd : ∀ y ∈ unitSquare, |h₁s y| ≤ M := fun y hy => hh₁_bd _ ⟨hy.2, hy.1⟩
  have hh₁s_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h₁s y = 0 := fun y hy hy1 => hh₁_s2' _ ⟨hy.2, hy.1⟩ hy1
  obtain ⟨h₂, hh₂_m, hh₂_bd, _, hpow₂⟩ := h1d k h₁s hh₁s_m hh₁s_bd hh₁s_s1
  have hswap_eq := lintegral_exp_wickLimit_swap hLm hlamL (by omega : 1 ≤ 1) c hh₁_m hM hh₁_bd _ _
    (hscale_ae h₁ hh₁_m hh₁_bd) (hscale_ae h₁s hh₁s_m hh₁s_bd)
  have hfinal_bd : ∫⁻ ω, ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ k) m) hLm (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
      (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0) ω)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) ^ ((2 ^ k) ^ 2) := by
    have hZ1 : 1 ≤ torusPartition (2 ^ k) hL m hm lam := one_le_torusPartition (2 ^ k) hL m hm hlam.le
    have hnel := torus_nelson_source_le hL hm hlam hh₂_m hM hh₂_bd
    dsimp only [μ, torusMeasure, phi4Measure]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
      (f := fun ω => ENNReal.ofReal (Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω)))
      (g := fun ω => ENNReal.ofReal (Real.exp (phiSmeared (torusMass (2 ^ k) m) hLm (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0) ω)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep _ _).const_mul _)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_phiSmeared (torusMass (2 ^ k) m) hLm (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
        (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0))))]
    have hZinv : ENNReal.ofReal (phi4Partition (torusMass (2 ^ k) m) hLm (torusCoupling (2 ^ k) lam))⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hZ1)
    calc _ ≤ 1 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω) +
              phiSmeared (torusMass (2 ^ k) m) hLm (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
                (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0) ω)) ∂gffMeasure (torusMass (2 ^ k) m) hLm := by
            refine mul_le_mul' hZinv (le_of_eq (lintegral_congr fun ω => ?_))
            dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul]
      _ = ENNReal.ofReal (∫ ω, Real.exp (-(torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω) +
            phiSmeared (torusMass (2 ^ k) m) hLm (hh₂_m.const_mul c) (mul_nonneg hc0 hM)
              (fun y hy => by rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left (hh₂_bd y hy) hc0) ω) ∂torusGFFMeasure (2 ^ k) hL m hm) := by
            rw [one_mul]; exact (ofReal_integral_eq_lintegral_ofReal hnel.1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal ((Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) ^ ((2 ^ k) ^ 2)) := ENNReal.ofReal_le_ofReal hnel.2
      _ = ENNReal.ofReal (Real.sqrt (neuExpBound m (2 * lam) 0) * Real.exp ((M / m) ^ 2)) ^ ((2 ^ k) ^ 2) :=
            ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) _
  refine ennreal_pow_le_pow_imp (n := (2 ^ k) ^ 2) (by positivity) ?_
  have hexp : (2 ^ k) ^ 2 = (2 ^ k) * (2 ^ k) := sq _
  conv_lhs => rw [hexp, pow_mul]
  exact ((pow_le_pow_left' hpow₁ (2 ^ k)).trans (by dsimp only [μ, torusMeasure]; rw [hswap_eq]; exact hpow₂)).trans hfinal_bd

/-- **2D Chessboard Inequality for `exp(β L² :φ³:)` on a Unit Cell of `T²_{2^k}`:**
for every `k : ℕ`, `m > 0`, `lam > 0`, `β : ℝ`, and bounded measurable `h` supported on
`[0, 2^{-k}]²` with `|h| ≤ 1`, `∫⁻ exp(β (2^k)² :φ³:(h)) ∂torusMeasure ≤ neuExpBound m lam β`,
completely independent of `k`. -/
theorem chessboard_exp_cubic_unitCell (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (β : ℝ)
    {h : ℝ × ℝ → ℝ} (hh_meas : Measurable h) (hh_bd : ∀ y ∈ unitSquare, |h y| ≤ 1)
    (hh_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h y = 0)
    (hh_s2 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.2 → h y = 0) :
    let hL : 0 < 2 ^ k := by positivity
    let hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
    ∫⁻ ω, ENNReal.ofReal (Real.exp (β * ((2 ^ k : ℕ) : ℝ) ^ 2 *
        wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh_meas zero_le_one hh_bd ω))
      ∂torusMeasure (2 ^ k) hL m hm lam hlam.le ≤ ENNReal.ofReal (neuExpBound m lam β) := by
  intro hL hLm
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  let μ := torusMeasure (2 ^ k) hL m hm lam hlam.le
  let c : ℝ := β * ((2 ^ k : ℕ) : ℝ) ^ 2
  have h1d : ∀ (r : ℕ) (u : ℝ × ℝ → ℝ) (hu_m : Measurable u) (hu_bd : ∀ y ∈ unitSquare, |u y| ≤ 1)
      (hu_s1 : ∀ y ∈ unitSquare, ((2 ^ r : ℕ) : ℝ)⁻¹ < y.1 → u y = 0),
      ∃ (u' : ℝ × ℝ → ℝ) (hu'_m : Measurable u') (hu'_bd : ∀ y ∈ unitSquare, |u' y| ≤ 1),
        (∀ b : ℝ, (∀ y ∈ unitSquare, b < y.2 → u y = 0) → ∀ y ∈ unitSquare, b < y.2 → u' y = 0) ∧
        (∫⁻ ω, ENNReal.ofReal (Real.exp (c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hu_m zero_le_one hu_bd ω)) ∂μ) ^ (2 ^ r) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hu'_m zero_le_one hu'_bd ω)) ∂μ := by
    intro r
    induction r with
    | zero => intro u hu_m hu_bd _; exact ⟨u, hu_m, hu_bd, fun _ h => h, by simp⟩
    | succ s ih =>
      intro u hu_m hu_bd hu_s1
      let w : ℝ := ((2 ^ (s + 1) : ℕ) : ℝ)⁻¹
      have hw0 : 0 < w := by dsimp [w]; positivity
      have hw2 : w ≤ 1 / 2 := by
        dsimp [w]; rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
        have : (2 : ℕ) ≤ 2 ^ (s + 1) := by calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast this
      let ud := doubleAxis1 w u
      have hud_m : Measurable ud := measurable_doubleAxis1 w hu_m
      have hud_bd : ∀ y ∈ unitSquare, |ud y| ≤ 1 := abs_doubleAxis1_le hw0.le (by linarith) hu_bd
      have hud_s1 : ∀ y ∈ unitSquare, ((2 ^ s : ℕ) : ℝ)⁻¹ < y.1 → ud y = 0 := fun y hy hy1 =>
        doubleAxis1_support hw0.le hu_s1 hy (by
          have heq : 2 * w = ((2 ^ s : ℕ) : ℝ)⁻¹ := by dsimp [w]; rw [pow_succ]; push_cast; field_simp
          linarith)
      obtain ⟨u', hu'_m, hu'_bd, hu'_s2, hpow_s⟩ := ih ud hud_m hud_bd hud_s1
      refine ⟨u', hu'_m, hu'_bd, fun b hb => hu'_s2 b (fun y hy hy2 => doubleAxis1_support_snd hb hw0.le (by linarith) hy hy2), ?_⟩
      have hX_pos : InPosTimeL2Closure (torusMass (2 ^ k) m) hLm
          (fun ω => c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hu_m zero_le_one hu_bd ω) :=
        inPosTimeL2Closure_smul _ hLm c (wickSmeared3_posTime_inPosTimeL2Closure _ hLm hu_m zero_le_one hu_bd
          fun y hy hy1 => hu_s1 y hy (lt_of_le_of_lt hw2 hy1))
      have hstep := lintegral_exp_wickLimit_double hLm hlamL (by omega : 1 ≤ 3) c hw0 hw2 hu_m zero_le_one hu_bd hu_s1
        (fun ω => c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hu_m zero_le_one hu_bd ω)
        ((measurable_wickSmeared3LimitRep _ _ _ _ _).const_mul c) hX_pos
        ((wickSmeared3LimitRep_ae_eq _ hLm hu_m zero_le_one hu_bd).mono fun ω hω => by dsimp only; rw [hω])
        (fun ω => c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hud_m zero_le_one hud_bd ω)
        ((wickSmeared3LimitRep_ae_eq _ hLm hud_m zero_le_one hud_bd).mono fun ω hω => by dsimp only; rw [hω])
      rw [pow_succ', pow_mul]
      exact (pow_le_pow_left' hstep (2 ^ s)).trans hpow_s
  obtain ⟨h₁, hh₁_m, hh₁_bd, hh₁_s2, hpow₁⟩ := h1d k h hh_meas hh_bd hh_s1
  have hh₁_s2' := hh₁_s2 ((2 ^ k : ℕ) : ℝ)⁻¹ hh_s2
  let h₁s : ℝ × ℝ → ℝ := fun y => h₁ (y.2, y.1)
  have hh₁s_m : Measurable h₁s := hh₁_m.comp measurable_swap
  have hh₁s_bd : ∀ y ∈ unitSquare, |h₁s y| ≤ 1 := fun y hy => hh₁_bd _ ⟨hy.2, hy.1⟩
  have hh₁s_s1 : ∀ y ∈ unitSquare, ((2 ^ k : ℕ) : ℝ)⁻¹ < y.1 → h₁s y = 0 := fun y hy hy1 => hh₁_s2' _ ⟨hy.2, hy.1⟩ hy1
  obtain ⟨h₂, hh₂_m, hh₂_bd, _, hpow₂⟩ := h1d k h₁s hh₁s_m hh₁s_bd hh₁s_s1
  have hswap_eq := lintegral_exp_wickLimit_swap hLm hlamL (by omega : 1 ≤ 3) c hh₁_m zero_le_one hh₁_bd
    (fun ω => c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₁_m zero_le_one hh₁_bd ω)
    (fun ω => c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₁s_m zero_le_one hh₁s_bd ω)
    ((wickSmeared3LimitRep_ae_eq _ hLm hh₁_m zero_le_one hh₁_bd).mono fun ω hω => by dsimp only; rw [hω])
    ((wickSmeared3LimitRep_ae_eq _ hLm hh₁s_m zero_le_one hh₁s_bd).mono fun ω hω => by dsimp only; rw [hω])
  have hfinal_bd : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₂_m zero_le_one hh₂_bd ω)) ∂μ ≤
      ENNReal.ofReal (neuExpBound m lam β) ^ ((2 ^ k) ^ 2) := by
    have hZ1 : 1 ≤ torusPartition (2 ^ k) hL m hm lam := one_le_torusPartition (2 ^ k) hL m hm hlam.le
    have hnel := torus_nelson_quartic_cubic_le hL hm hlam β hh₂_m hh₂_bd
    dsimp only [μ, torusMeasure, phi4Measure]
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _
      (f := fun ω => ENNReal.ofReal (Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω)))
      (g := fun ω => ENNReal.ofReal (Real.exp (c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₂_m zero_le_one hh₂_bd ω)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_wickActionLimitRep _ _).const_mul _)))
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ((measurable_wickSmeared3LimitRep _ _ _ _ _).const_mul c)))]
    have hZinv : ENNReal.ofReal (phi4Partition (torusMass (2 ^ k) m) hLm (torusCoupling (2 ^ k) lam))⁻¹ ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hZ1)
    calc _ ≤ 1 * ∫⁻ ω, ENNReal.ofReal (Real.exp (-(torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω -
              c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₂_m zero_le_one hh₂_bd ω))) ∂gffMeasure (torusMass (2 ^ k) m) hLm := by
            refine mul_le_mul' hZinv (le_of_eq (lintegral_congr fun ω => ?_))
            dsimp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      _ = ENNReal.ofReal (∫ ω, Real.exp (-(torusCoupling (2 ^ k) lam * wickActionLimitRep (torusMass (2 ^ k) m) hLm ω -
            c * wickSmeared3LimitRep (torusMass (2 ^ k) m) hLm hh₂_m zero_le_one hh₂_bd ω)) ∂torusGFFMeasure (2 ^ k) hL m hm) := by
            rw [one_mul]; exact (ofReal_integral_eq_lintegral_ofReal hnel.1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ ≤ ENNReal.ofReal ((neuExpBound m lam β) ^ ((2 ^ k) ^ 2)) := ENNReal.ofReal_le_ofReal hnel.2
      _ = ENNReal.ofReal (neuExpBound m lam β) ^ ((2 ^ k) ^ 2) := ENNReal.ofReal_pow (neuExpBound_pos m lam β).le _
  refine ennreal_pow_le_pow_imp (n := (2 ^ k) ^ 2) (by positivity) ?_
  have hexp : (2 ^ k) ^ 2 = (2 ^ k) * (2 ^ k) := sq _
  conv_lhs => rw [hexp, pow_mul]
  exact ((pow_le_pow_left' hpow₁ (2 ^ k)).trans (by dsimp only [μ, torusMeasure]; rw [hswap_eq]; exact hpow₂)).trans hfinal_bd

end

end SymmetryPhysics.QFT2D.Phi42D
