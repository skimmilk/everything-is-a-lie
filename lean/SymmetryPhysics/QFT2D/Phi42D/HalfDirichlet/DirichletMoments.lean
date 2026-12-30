/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsShift

/-!
# Volume-Uniform Half-Dirichlet Linear Moments and Local Wick-Moment Interface

Establishes:
1. **Unconditional volume-uniform `φ(g_ε³)` moment bound (`dirHD_moment_phi_cube_le`):**
   for all `m > 0`, `lam > 0`, `L ≥ 4`, and `ε ∈ (0, 1]`,
   `∫ (phiDirSquare (g_ε³))² ∂dirHDMeasure ≤ momentConst1 m lam * ε ^ (-8 - 1/6)`.
2. **Unconditional volume-uniform `φ((-Δ + m²) g_ε)` moment bound (`dirHD_moment_phi_massiveLap_le`):**
   decomposes `h_ε = h_+ - h_-` into two nonnegative reflection-symmetric smooth bumps supported
   in `[1/4, 3/4]²` and compares against `torusMeasure` to prove for all `m > 0`, `lam > 0`,
   `L ≥ 4`, and `ε ∈ (0, 1/2]`,
   `∫ (phiDirSquare h_ε)⁴ ∂dirHDMeasure ≤ dirMomentConstH m lam * ε ^ (-8 - 1/3)`.
3. **Local Wick-moment hypothesis bundle (`DirichletLocalWickMoments`):**
   explicitly packages the `L`-uniform `L⁴` moment bounds for `quadDirSquare (g_ε²)` and
   `cubicDirSquare g_ε` across integer side lengths `L ≥ 4` and `ε ∈ (0, 1/2]`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Unconditional Volume-Uniform `φ(g_ε³)` Moment Bound -/

/-- **Unconditional volume-uniform `φ(g_ε³)` moment bound on `dirHDMeasure`:**
for every `m > 0`, `lam > 0`, `L ≥ 4`, and `ε ∈ (0, 1]`,
`∫ (phiDirSquare (g_ε³))² ∂dirHDMeasure ≤ momentConst1 m lam * ε ^ (-8 - 1/6)`. -/
theorem dirHD_moment_phi_cube_le {m lam L ε : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hL4 : 4 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let hL : 0 < L := by linarith
    let g := scaledBumpR2 ε hε0
    ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL (g * g * g) ω) ^ 2 ∂dirHDMeasure m hm L hL lam hlam.le ≤
      momentConst1 m lam * ε ^ (-(8 : ℝ) - 1 / 6) := by
  intro hL g
  let f : TestFnR2 := g * g * g
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * L)
  let k : ℕ := max k₀ 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hk_R : 4 * 1 + 2 ≤ 2 ^ k := by
    have : 8 ≤ 2 ^ k := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  have hLk : L < ((2 ^ k : ℕ) : ℝ) / 2 := by
    have h1 : 2 * L < (k₀ : ℝ) := hk₀
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 3
    have h3 : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hf_nn : ∀ x, 0 ≤ f.toFun x := fun x =>
    mul_nonneg (mul_nonneg (scaledBumpR2_nonneg hε0 x) (scaledBumpR2_nonneg hε0 x)) (scaledBumpR2_nonneg hε0 x)
  have hf_supp : f.SupportedIn 1 := TestFnR2.supportedIn_mul (TestFnR2.supportedIn_mul (scaledBumpR2_supportedIn hε0 hε1))
  have hrew_HD : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 2 ∂dirHDMeasure m hm L hL lam hlam.le =
      dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 2 ![f, f] := by
    unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hrew_T : torusSchwinger k hm hlam 2 ![f, f] =
      ∫ ω, (phiTorusFn k hm f ω) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le := by
    unfold torusSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only; rw [Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hle := dirHDSchwinger_le_torusSchwinger hm hlam hL (n := 2) hk_R hLk ![f, f]
    (fun j x => by fin_cases j <;> exact hf_nn x)
    (fun j => by fin_cases j <;> exact hf_supp)
  rw [← hrew_HD, hrew_T] at hle
  exact hle.trans (torus_moment_phi_cube_le hk3 hm hlam hε0 hε1)

/-! ### 2. Unconditional Volume-Uniform `φ((-Δ + m²) g_ε)` Moment Bound -/

private def domBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
private def domSymm1D (t : ℝ) : ℝ := domBump1D t + domBump1D (-t)

private lemma domSymm1D_nonneg (t : ℝ) : 0 ≤ domSymm1D t :=
  add_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)

private lemma domSymm1D_le_two (t : ℝ) : domSymm1D t ≤ 2 := by
  unfold domSymm1D; linarith [domBump1D.le_one (x := t), domBump1D.le_one (x := -t)]

private lemma domSymm1D_neg (t : ℝ) : domSymm1D (-t) = domSymm1D t := by
  unfold domSymm1D; rw [neg_neg, add_comm]

private lemma domSymm1D_eq_two_of_abs {t : ℝ} (ht : |t| ≤ 1 / 4) : domSymm1D t = 2 := by
  unfold domSymm1D
  have h1 : domBump1D t = 1 := domBump1D.one_of_mem_closedBall (by simpa [domBump1D, Real.dist_eq] using ht)
  have h2 : domBump1D (-t) = 1 := domBump1D.one_of_mem_closedBall (by simpa [domBump1D, Real.dist_eq, abs_neg] using ht)
  linarith

private lemma domSymm1D_eq_zero_of_abs {t : ℝ} (ht : 3 / 8 ≤ |t|) : domSymm1D t = 0 := by
  unfold domSymm1D
  rw [domBump1D.zero_of_le_dist (by simpa [domBump1D, Real.dist_eq] using ht),
    domBump1D.zero_of_le_dist (by simpa [domBump1D, Real.dist_eq, abs_neg] using ht), add_zero]

/-- Smooth nonnegative reflection-symmetric plateau bump equal to `4` on `[-1/4, 1/4]²` and
vanishing outside `[-3/8, 3/8]²`. -/
def domBumpR2 : TestFnR2 where
  toFun := fun x => domSymm1D x.1 * domSymm1D x.2
  contDiff := ((domBump1D.contDiff.comp contDiff_fst).add (domBump1D.contDiff.comp contDiff_fst.neg)).mul
    ((domBump1D.contDiff.comp contDiff_snd).add (domBump1D.contDiff.comp contDiff_snd.neg))
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-(3 / 8 : ℝ)) (3 / 8) ×ˢ Set.Icc (-(3 / 8 : ℝ)) (3 / 8)))
    fun x hx => by
      by_contra hnot; simp only [Set.mem_prod, Set.mem_Icc] at hnot
      by_cases h1 : 3 / 8 ≤ |x.1|
      · exact hx (by simp [domSymm1D_eq_zero_of_abs h1])
      · by_cases h2 : 3 / 8 ≤ |x.2|
        · exact hx (by simp [domSymm1D_eq_zero_of_abs h2])
        · push Not at h1 h2; exact hnot ⟨abs_le.mp h1.le, abs_le.mp h2.le⟩

/-- Positive `L¹(ℝ²)` norm of `domBumpR2`. -/
def domBumpL1 : ℝ := ∫ x : ℝ × ℝ, domBumpR2.toFun x

theorem domBumpL1_pos : 0 < domBumpL1 := by
  have hnn : ∀ x : ℝ × ℝ, 0 ≤ domBumpR2.toFun x := fun x => mul_nonneg (domSymm1D_nonneg x.1) (domSymm1D_nonneg x.2)
  have h0 : domBumpR2.toFun (0, 0) = 4 := by
    change domSymm1D 0 * domSymm1D 0 = 4
    rw [domSymm1D_eq_two_of_abs (by norm_num)]; norm_num
  exact (integral_pos_iff_support_of_nonneg hnn domBumpR2.integrable).mpr
    ((domBumpR2.continuous.isOpen_support).measure_pos volume ⟨(0, 0), show domBumpR2.toFun (0, 0) ≠ 0 by rw [h0]; norm_num⟩)

private def domScaledBumpR2 (ε : ℝ) (hε : 0 < ε) : TestFnR2 where
  toFun := fun x => domBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  contDiff := domBumpR2.contDiff.comp
    (((contDiff_fst.sub contDiff_const).div_const ε).prodMk ((contDiff_snd.sub contDiff_const).div_const ε))
  hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 / 2 - 3 * ε / 8) (1 / 2 + 3 * ε / 8) ×ˢ
      Set.Icc (1 / 2 - 3 * ε / 8) (1 / 2 + 3 * ε / 8)))
    fun x hx => by
      by_contra hnot; simp only [Set.mem_prod, Set.mem_Icc] at hnot
      by_cases h1 : 3 / 8 ≤ |(x.1 - 1 / 2) / ε|
      · exact hx (by change domSymm1D _ * domSymm1D _ = 0; rw [domSymm1D_eq_zero_of_abs h1, zero_mul])
      · by_cases h2 : 3 / 8 ≤ |(x.2 - 1 / 2) / ε|
        · exact hx (by change domSymm1D _ * domSymm1D _ = 0; rw [domSymm1D_eq_zero_of_abs h2, mul_zero])
        · push Not at h1 h2; rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at h1 h2
          have ha1 := abs_le.mp h1.le; have ha2 := abs_le.mp h2.le
          exact hnot ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma integral_domScaledBumpR2 {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ × ℝ, (domScaledBumpR2 ε hε).toFun x = ε ^ 2 * domBumpL1 := by
  have hint : Integrable (fun x : ℝ × ℝ => domBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) volume :=
    (domScaledBumpR2 ε hε).integrable
  change ∫ x : ℝ × ℝ, domBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) ∂(volume.prod volume) = _
  rw [MeasureTheory.integral_prod _ hint]
  have h1 : ∀ x₁ : ℝ, ∫ x₂ : ℝ, domBumpR2.toFun ((x₁ - 1 / 2) / ε, (x₂ - 1 / 2) / ε) =
      ε * ∫ v : ℝ, domBumpR2.toFun ((x₁ - 1 / 2) / ε, v) := fun x₁ => by
    have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (f := fun t => domBumpR2.toFun ((x₁ - 1 / 2) / ε, t / ε)) (1 / 2 : ℝ)
    rw [htr, Measure.integral_comp_div (fun v => domBumpR2.toFun ((x₁ - 1 / 2) / ε, v)) ε, abs_of_pos hε, smul_eq_mul]
  simp_rw [h1, integral_const_mul]
  have h2 : ∫ x₁ : ℝ, ∫ v : ℝ, domBumpR2.toFun ((x₁ - 1 / 2) / ε, v) =
      ε * ∫ u : ℝ, ∫ v : ℝ, domBumpR2.toFun (u, v) := by
    have htr := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (f := fun t => ∫ v : ℝ, domBumpR2.toFun (t / ε, v)) (1 / 2 : ℝ)
    rw [htr, Measure.integral_comp_div (fun u => ∫ v : ℝ, domBumpR2.toFun (u, v)) ε, abs_of_pos hε, smul_eq_mul]
  rw [h2, ← MeasureTheory.integral_prod _ (show Integrable domBumpR2.toFun (volume.prod volume) from domBumpR2.integrable)]
  unfold domBumpL1; change ε * (ε * ∫ x : ℝ × ℝ, domBumpR2.toFun x) = _; ring

private lemma scaled_partial1_eq {ε : ℝ} (_hε : 0 < ε) (f g : TestFnR2) (c : ℝ)
    (hg : ∀ x, g.toFun x = c * f.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (x : ℝ × ℝ) :
    g.partial1.toFun x = (c * ε⁻¹) * f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := by
  have hlin : HasDerivAt (fun s : ℝ => (s - 1 / 2) / ε) ε⁻¹ x.1 := by
    simpa [one_div] using ((hasDerivAt_id x.1).sub_const (1 / 2 : ℝ)).div_const ε
  have hf1 := f.hasDerivAt_fst ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  have hmul : HasDerivAt (fun s => c * f.toFun ((s - 1 / 2) / ε, (x.2 - 1 / 2) / ε))
      (c * (f.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.1 := by
    simpa only [Function.comp_def] using (hf1.comp x.1 hlin).const_mul c
  have hmul' := hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => hg (s, x.2))
  rw [(g.hasDerivAt_fst x).unique hmul']; ring

private lemma scaled_partial2_eq {ε : ℝ} (_hε : 0 < ε) (f g : TestFnR2) (c : ℝ)
    (hg : ∀ x, g.toFun x = c * f.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) (x : ℝ × ℝ) :
    g.partial2.toFun x = (c * ε⁻¹) * f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := by
  have hlin : HasDerivAt (fun s : ℝ => (s - 1 / 2) / ε) ε⁻¹ x.2 := by
    simpa [one_div] using ((hasDerivAt_id x.2).sub_const (1 / 2 : ℝ)).div_const ε
  have hf2 := f.hasDerivAt_snd ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
  have hmul : HasDerivAt (fun s => c * f.toFun ((x.1 - 1 / 2) / ε, (s - 1 / 2) / ε))
      (c * (f.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) * ε⁻¹)) x.2 := by
    simpa only [Function.comp_def] using (hf2.comp x.2 hlin).const_mul c
  have hmul' := hmul.congr_of_eventuallyEq (Eventually.of_forall fun s => hg (x.1, s))
  rw [(g.hasDerivAt_snd x).unique hmul']; ring

private lemma partial1_eq_zero_of_outside {f : TestFnR2}
    (hf : ∀ u : ℝ × ℝ, 1 / 4 < |u.1| ∨ 1 / 4 < |u.2| → f.toFun u = 0)
    {u : ℝ × ℝ} (hu : 1 / 4 < |u.1| ∨ 1 / 4 < |u.2|) : f.partial1.toFun u = 0 := by
  have hev : (fun s : ℝ => f.toFun (s, u.2)) =ᶠ[𝓝 u.1] fun _ => (0 : ℝ) := by
    rcases hu with h1 | h2
    · have hopen : IsOpen {s : ℝ | 1 / 4 < |s|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds h1, fun s hs => hf (s, u.2) (Or.inl hs)⟩
    · exact Eventually.of_forall fun s => hf (s, u.2) (Or.inr h2)
  exact (f.hasDerivAt_fst u).unique ((hasDerivAt_const u.1 (0 : ℝ)).congr_of_eventuallyEq hev)

private lemma partial2_eq_zero_of_outside {f : TestFnR2}
    (hf : ∀ u : ℝ × ℝ, 1 / 4 < |u.1| ∨ 1 / 4 < |u.2| → f.toFun u = 0)
    {u : ℝ × ℝ} (hu : 1 / 4 < |u.1| ∨ 1 / 4 < |u.2|) : f.partial2.toFun u = 0 := by
  have hev : (fun s : ℝ => f.toFun (u.1, s)) =ᶠ[𝓝 u.2] fun _ => (0 : ℝ) := by
    rcases hu with h1 | h2
    · exact Eventually.of_forall fun s => hf (u.1, s) (Or.inl h1)
    · have hopen : IsOpen {s : ℝ | 1 / 4 < |s|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds h2, fun s hs => hf (u.1, s) (Or.inr hs)⟩
  exact (f.hasDerivAt_snd u).unique ((hasDerivAt_const u.2 (0 : ℝ)).congr_of_eventuallyEq hev)

theorem sub_pow_four_le (a b : ℝ) : (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h1 : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ((a + b) ^ 2) ^ 2 := sq_nonneg _
  linarith [show 8 * (a ^ 4 + b ^ 4) - (a - b) ^ 4 = 6 * (a ^ 2 - b ^ 2) ^ 2 + ((a + b) ^ 2) ^ 2 by ring]

private lemma add_pow_four_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := by
  have h := sub_pow_four_le a (-b)
  have h1 : (a - -b) ^ 4 = (a + b) ^ 4 := by ring
  have h2 : (-b) ^ 4 = b ^ 4 := by ring
  linarith

/-- Explicit positive `L∞` amplitude constant for `(-Δ + m²) g_ε`. -/
def dirMassiveLapAmp (m : ℝ) : ℝ :=
  1 + unitBumpR2.partial1.partial1.supNorm + unitBumpR2.partial2.partial2.supNorm + m ^ 2 * unitBumpR2.supNorm

theorem dirMassiveLapAmp_pos (m : ℝ) : 0 < dirMassiveLapAmp m := by
  unfold dirMassiveLapAmp
  have h1 := unitBumpR2.partial1.partial1.supNorm_nonneg
  have h2 := unitBumpR2.partial2.partial2.supNorm_nonneg
  have h3 := unitBumpR2.supNorm_nonneg
  nlinarith [sq_nonneg m]

/-- Explicit constant for the `L`-uniform `L⁴` bound on `phiDirSquare ((-Δ + m²) g_ε)`. -/
def dirMomentConstH (m lam : ℝ) : ℝ :=
  64 * momentConstH m lam +
    72 * (Real.sqrt (neuExpBound m (2 * lam) 0) * (dirMassiveLapAmp m * domBumpL1) ^ 4 *
      (8 * (diagBumpConst m (4 / domBumpL1) + farCellSumConst m)) ^ 2)

theorem dirMomentConstH_nonneg {m : ℝ} (hm : 0 < m) (lam : ℝ) : 0 ≤ dirMomentConstH m lam := by
  have h1 := momentConstH_nonneg m lam
  have h2 := diagBumpConst_pos hm (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) domBumpL1_pos.le)
  have h3 := farCellSumConst_pos hm
  have h4 := dirMassiveLapAmp_pos m
  have h5 := domBumpL1_pos
  unfold dirMomentConstH; positivity

/-- **Unconditional volume-uniform `φ((-Δ + m²) g_ε)` moment bound on `dirHDMeasure`:**
for every `m > 0`, `lam > 0`, `L ≥ 4`, and `ε ∈ (0, 1/2]`,
`∫ (phiDirSquare ((-Δ + m²) g_ε))⁴ ∂dirHDMeasure ≤ dirMomentConstH m lam * ε ^ (-8 - 1/3)`. -/
theorem dirHD_moment_phi_massiveLap_le {m lam L ε : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hL4 : 4 ≤ L) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let hL : 0 < L := by linarith
    let h := (scaledBumpR2 ε hε0).massiveLap m
    ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂dirHDMeasure m hm L hL lam hlam.le ≤
      dirMomentConstH m lam * ε ^ (-(8 : ℝ) - 1 / 3) := by
  intro hL h
  have hε1' : ε ≤ 1 := by linarith
  let g := scaledBumpR2 ε hε0
  let μ := dirHDMeasure m hm L hL lam hlam.le
  let Mh : ℝ := dirMassiveLapAmp m
  have hMh_pos : 0 < Mh := dirMassiveLapAmp_pos m
  let h_minus : TestFnR2 := (Mh / ε ^ 4) • domScaledBumpR2 ε hε0
  let h_plus : TestFnR2 := h_minus + h
  have hp11 : ∀ x, g.partial1.partial1.toFun x =
      (ε ^ 4)⁻¹ * unitBumpR2.partial1.partial1.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := fun x => by
    rw [scaled_partial1_eq hε0 unitBumpR2.partial1 g.partial1 ((ε ^ 2)⁻¹ * ε⁻¹)
      (scaled_partial1_eq hε0 unitBumpR2 g (ε ^ 2)⁻¹ fun _ => rfl) x]; field_simp [hε0.ne']
  have hp22 : ∀ x, g.partial2.partial2.toFun x =
      (ε ^ 4)⁻¹ * unitBumpR2.partial2.partial2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := fun x => by
    rw [scaled_partial2_eq hε0 unitBumpR2.partial2 g.partial2 ((ε ^ 2)⁻¹ * ε⁻¹)
      (scaled_partial2_eq hε0 unitBumpR2 g (ε ^ 2)⁻¹ fun _ => rfl) x]; field_simp [hε0.ne']
  have h_minus_nn : ∀ x, 0 ≤ h_minus.toFun x := fun x =>
    mul_nonneg (div_nonneg hMh_pos.le (by positivity)) (mul_nonneg (domSymm1D_nonneg _) (domSymm1D_nonneg _))
  have h_dom : ∀ x, |h.toFun x| ≤ h_minus.toFun x := fun x => by
    let u : ℝ × ℝ := ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)
    by_cases hu : 1 / 4 < |u.1| ∨ 1 / 4 < |u.2|
    · have hu0 : ∀ z : ℝ × ℝ, 1 / 4 < |z.1| ∨ 1 / 4 < |z.2| → unitBumpR2.toFun z = 0 := fun z hz =>
        unitBumpR2_eq_zero_of_abs (hz.elim (fun h1 => Or.inl h1.le) (fun h2 => Or.inr h2.le))
      have h11 : unitBumpR2.partial1.partial1.toFun u = 0 :=
        partial1_eq_zero_of_outside (fun z hz => partial1_eq_zero_of_outside hu0 hz) hu
      have h22 : unitBumpR2.partial2.partial2.toFun u = 0 :=
        partial2_eq_zero_of_outside (fun z hz => partial2_eq_zero_of_outside hu0 hz) hu
      have h0 : unitBumpR2.toFun u = 0 := hu0 u hu
      have hh0 : h.toFun x = 0 := by
        change -(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x) + m ^ 2 * g.toFun x = 0
        rw [hp11, hp22]; change -((ε ^ 4)⁻¹ * unitBumpR2.partial1.partial1.toFun u +
          (ε ^ 4)⁻¹ * unitBumpR2.partial2.partial2.toFun u) + m ^ 2 * ((ε ^ 2)⁻¹ * unitBumpR2.toFun u) = 0
        rw [h11, h22, h0]; ring
      rw [hh0, abs_zero]; exact h_minus_nn x
    · push Not at hu
      have hdm : (domScaledBumpR2 ε hε0).toFun x = 4 := by
        change domSymm1D u.1 * domSymm1D u.2 = 4
        rw [domSymm1D_eq_two_of_abs hu.1, domSymm1D_eq_two_of_abs hu.2]; norm_num
      have hhm : h_minus.toFun x = 4 * (Mh / ε ^ 4) := by
        change (Mh / ε ^ 4) * (domScaledBumpR2 ε hε0).toFun x = _; rw [hdm]; ring
      have hε24 : (ε ^ 2)⁻¹ ≤ (ε ^ 4)⁻¹ := inv_anti₀ (by positivity) (by
        have : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ε])
      have habs : |h.toFun x| ≤ Mh / ε ^ 4 := by
        change |-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x) + m ^ 2 * g.toFun x| ≤ _
        calc |-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x) + m ^ 2 * g.toFun x|
            ≤ |g.partial1.partial1.toFun x| + |g.partial2.partial2.toFun x| + m ^ 2 * |g.toFun x| := by
              calc _ ≤ |-(g.partial1.partial1.toFun x + g.partial2.partial2.toFun x)| + |m ^ 2 * g.toFun x| := abs_add_le _ _
                _ = |g.partial1.partial1.toFun x + g.partial2.partial2.toFun x| + m ^ 2 * |g.toFun x| := by
                    rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg m)]
                _ ≤ |g.partial1.partial1.toFun x| + |g.partial2.partial2.toFun x| + m ^ 2 * |g.toFun x| := by
                    linarith [abs_add_le (g.partial1.partial1.toFun x) (g.partial2.partial2.toFun x)]
          _ ≤ (ε ^ 4)⁻¹ * unitBumpR2.partial1.partial1.supNorm +
                (ε ^ 4)⁻¹ * unitBumpR2.partial2.partial2.supNorm +
                m ^ 2 * ((ε ^ 4)⁻¹ * unitBumpR2.supNorm) := by
              have ha : |g.partial1.partial1.toFun x| ≤ (ε ^ 4)⁻¹ * unitBumpR2.partial1.partial1.supNorm := by
                rw [hp11, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ε ^ 4)⁻¹)]
                exact mul_le_mul_of_nonneg_left (unitBumpR2.partial1.partial1.abs_le_supNorm _) (by positivity)
              have hb : |g.partial2.partial2.toFun x| ≤ (ε ^ 4)⁻¹ * unitBumpR2.partial2.partial2.supNorm := by
                rw [hp22, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ε ^ 4)⁻¹)]
                exact mul_le_mul_of_nonneg_left (unitBumpR2.partial2.partial2.abs_le_supNorm _) (by positivity)
              have hc : |g.toFun x| ≤ (ε ^ 4)⁻¹ * unitBumpR2.supNorm := by
                change |(ε ^ 2)⁻¹ * unitBumpR2.toFun u| ≤ _
                rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (ε ^ 2)⁻¹)]
                exact (mul_le_mul_of_nonneg_left (unitBumpR2.abs_le_supNorm _) (by positivity)).trans
                  (mul_le_mul_of_nonneg_right hε24 unitBumpR2.supNorm_nonneg)
              nlinarith [sq_nonneg m]
          _ ≤ Mh / ε ^ 4 := by
              rw [div_eq_mul_inv]; unfold Mh dirMassiveLapAmp
              have hinv : 0 < (ε ^ 4)⁻¹ := by positivity
              nlinarith
      rw [hhm]; linarith [show 0 ≤ Mh / ε ^ 4 by positivity]
  have h_plus_nn : ∀ x, 0 ≤ h_plus.toFun x := fun x => by
    change 0 ≤ h_minus.toFun x + h.toFun x
    linarith [(abs_le.mp (h_dom x)).1]
  have h_minus_out : ∀ x, x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) → h_minus.toFun x = 0 := fun x hx => by
    change (Mh / ε ^ 4) * (domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε)) = 0
    simp only [Set.mem_prod, Set.mem_Icc] at hx
    by_cases h1 : 3 / 8 ≤ |(x.1 - 1 / 2) / ε|
    · rw [domSymm1D_eq_zero_of_abs h1, zero_mul, mul_zero]
    · by_cases h2 : 3 / 8 ≤ |(x.2 - 1 / 2) / ε|
      · rw [domSymm1D_eq_zero_of_abs h2, mul_zero, mul_zero]
      · push Not at h1 h2; exfalso
        rw [abs_div, abs_of_pos hε0, div_lt_iff₀ hε0] at h1 h2
        have ha1 := abs_le.mp h1.le; have ha2 := abs_le.mp h2.le
        exact hx ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have h_minus_supp : h_minus.SupportedIn 1 := fun x hx =>
    h_minus_out x fun hm' => by
      simp only [Set.mem_prod, Set.mem_Icc] at hm'; simp only [Nat.cast_one] at hx
      rcases hx with h' | h' | h' | h' <;> linarith [hm'.1.1, hm'.1.2, hm'.2.1, hm'.2.2]
  have h_plus_supp : h_plus.SupportedIn 1 := fun x hx => by
    change h_minus.toFun x + h.toFun x = 0
    rw [h_minus_supp x hx, TestFnR2.massiveLap_supportedIn m (scaledBumpR2_supportedIn hε0 hε1') x hx, add_zero]
  -- Choose enclosing dyadic torus `2 ^ k`
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * L)
  let k : ℕ := max k₀ 3
  have hk3 : 3 ≤ k := le_max_right _ _
  have hk_R : 4 * 1 + 2 ≤ 2 ^ k := by
    have : 8 ≤ 2 ^ k := by calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
    omega
  have hLk : L < ((2 ^ k : ℕ) : ℝ) / 2 := by
    have h1 : 2 * L < (k₀ : ℝ) := hk₀
    have h2 : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left k₀ 3
    have h3 : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  let μ_T := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  -- Bound `∫ (phiDirSquare h)⁴ ∂μ ≤ 8 * (∫ (phiTorusFn h_+)⁴ ∂μ_T + ∫ (phiTorusFn h_-)⁴ ∂μ_T)`
  have hh_eq : h = h_plus - h_minus := by
    ext x; change h.toFun x = (h_minus.toFun x + h.toFun x) - h_minus.toFun x; ring
  have hHD_split : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4 ∂μ ≤
      8 * (∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h_plus ω) ^ 4 ∂μ +
        ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL h_minus ω) ^ 4 ∂μ) := by
    have hae := ae_dirHD_of_ae_gff m hm L hL hlam.le (phiDirSquare_sub_ae m hm 0 (0, 0) L hL h_plus h_minus)
    have hint_p := integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h_plus 4
    have hint_m := integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h_minus 4
    have hint_h := integrable_dirHDMeasure_pow_phiDirSquare hm hL hlam.le h 4
    have hpt : (fun ω => (phiDirSquare m hm 0 (0, 0) L hL h ω) ^ 4) ≤ᵐ[μ]
        fun ω => 8 * ((phiDirSquare m hm 0 (0, 0) L hL h_plus ω) ^ 4 + (phiDirSquare m hm 0 (0, 0) L hL h_minus ω) ^ 4) :=
      hae.mono fun ω hω => by dsimp only; rw [hh_eq, hω]; exact sub_pow_four_le _ _
    refine (integral_mono_ae hint_h ((hint_p.add hint_m).const_mul 8) hpt).trans_eq ?_
    rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hint_p hint_m]
  have hcomp : ∀ f : TestFnR2, (∀ x, 0 ≤ f.toFun x) → f.SupportedIn 1 →
      ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 4 ∂μ ≤ ∫ ω, (phiTorusFn k hm f ω) ^ 4 ∂μ_T := fun f hf_nn hf_s => by
    have h1 := dirHDSchwinger_le_torusSchwinger hm hlam hL (n := 4) hk_R hLk ![f, f, f, f]
      (fun j x => by fin_cases j <;> exact hf_nn x) (fun j => by fin_cases j <;> exact hf_s)
    have hrew1 : ∫ ω, (phiDirSquare m hm 0 (0, 0) L hL f ω) ^ 4 ∂μ =
        dirHDSchwinger m hm lam hlam.le 0 (0, 0) L hL 4 ![f, f, f, f] := by
      unfold dirHDSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    have hrew2 : torusSchwinger k hm hlam 4 ![f, f, f, f] = ∫ ω, (phiTorusFn k hm f ω) ^ 4 ∂μ_T := by
      unfold torusSchwinger; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hrew1, ← hrew2]; exact h1
  -- Bound `∫ (phiTorusFn h_+)⁴ ∂μ_T ≤ 8 * (∫ (phiTorusFn h_-)⁴ ∂μ_T + ∫ (phiTorusFn h)⁴ ∂μ_T)`
  have hT_split : ∫ ω, (phiTorusFn k hm h_plus ω) ^ 4 ∂μ_T ≤
      8 * (∫ ω, (phiTorusFn k hm h_minus ω) ^ 4 ∂μ_T + ∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ_T) := by
    have hae := ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_add_ae k hm h_minus h)
    have hint_p := integrable_phiTorusFn_pow k hm hlam.le h_plus 4
    have hint_m := integrable_phiTorusFn_pow k hm hlam.le h_minus 4
    have hint_h := integrable_phiTorusFn_pow k hm hlam.le h 4
    have hpt : (fun ω => (phiTorusFn k hm h_plus ω) ^ 4) ≤ᵐ[μ_T]
        fun ω => 8 * ((phiTorusFn k hm h_minus ω) ^ 4 + (phiTorusFn k hm h ω) ^ 4) :=
      hae.mono fun ω hω => by dsimp only; rw [show h_plus = h_minus + h from rfl, hω]; exact add_pow_four_le _ _
    refine (integral_mono_ae hint_p ((hint_m.add hint_h).const_mul 8) hpt).trans_eq ?_
    rw [integral_const_mul]; dsimp only [Pi.add_apply]; rw [integral_add hint_m hint_h]
  -- Bound `∫ (phiTorusFn h_-)⁴ ∂μ_T` via `torus_scaled_phi4_moment_le`
  have hT_minus : ∫ ω, (phiTorusFn k hm h_minus ω) ^ 4 ∂μ_T ≤
      (Real.sqrt (neuExpBound m (2 * lam) 0) * (Mh * domBumpL1) ^ 4 *
        (8 * (diagBumpConst m (4 / domBumpL1) + farCellSumConst m)) ^ 2) * ε ^ (-(8 : ℝ) - 1 / 3) := by
    let α : ℝ := (Mh * domBumpL1) / ε ^ 2
    have hα : 0 < α := div_pos (mul_pos hMh_pos domBumpL1_pos) (sq_pos_of_pos hε0)
    have h_int : ∫ x : ℝ × ℝ, h_minus.toFun x = α := by
      change ∫ x : ℝ × ℝ, (Mh / ε ^ 4) * (domScaledBumpR2 ε hε0).toFun x = α
      rw [integral_const_mul, integral_domScaledBumpR2 hε0]; dsimp only [α]; field_simp [hε0.ne']
    have h_bd : ∀ x, h_minus.toFun x ≤ α * ((4 / domBumpL1) / ε ^ 2) := fun x => by
      change (Mh / ε ^ 4) * (domSymm1D _ * domSymm1D _) ≤ _
      have h4 : domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε) ≤ 4 := by
        have ha := domSymm1D_le_two ((x.1 - 1 / 2) / ε)
        have hb := domSymm1D_le_two ((x.2 - 1 / 2) / ε)
        have ha0 := domSymm1D_nonneg ((x.1 - 1 / 2) / ε)
        have hb0 := domSymm1D_nonneg ((x.2 - 1 / 2) / ε)
        nlinarith
      calc (Mh / ε ^ 4) * (domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε))
          ≤ (Mh / ε ^ 4) * 4 := mul_le_mul_of_nonneg_left h4 (div_nonneg hMh_pos.le (by positivity))
        _ = α * ((4 / domBumpL1) / ε ^ 2) := by dsimp only [α]; field_simp [hε0.ne', domBumpL1_pos.ne']
    have hsym1 : ∀ x, h_minus.toFun (1 - x.1, x.2) = h_minus.toFun x := fun x => by
      change (Mh / ε ^ 4) * (domSymm1D (((1 - x.1) - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε)) =
        (Mh / ε ^ 4) * (domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε))
      rw [show ((1 - x.1) - 1 / 2) / ε = -((x.1 - 1 / 2) / ε) by ring, domSymm1D_neg]
    have hsym2 : ∀ x, h_minus.toFun (x.1, 1 - x.2) = h_minus.toFun x := fun x => by
      change (Mh / ε ^ 4) * (domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D (((1 - x.2) - 1 / 2) / ε)) =
        (Mh / ε ^ 4) * (domSymm1D ((x.1 - 1 / 2) / ε) * domSymm1D ((x.2 - 1 / 2) / ε))
      rw [show ((1 - x.2) - 1 / 2) / ε = -((x.2 - 1 / 2) / ε) by ring, domSymm1D_neg]
    have htor := torus_scaled_phi4_moment_le hk3 hm hlam (div_nonneg (by norm_num) domBumpL1_pos.le)
      hα hε0 hε1' h_minus_nn h_minus_out hsym1 hsym2 h_int h_bd
    refine htor.trans_eq ?_
    have hpow : α ^ 4 * ε ^ (-(1 : ℝ) / 3) = (Mh * domBumpL1) ^ 4 * ε ^ (-(8 : ℝ) - 1 / 3) := by
      dsimp only [α]; rw [div_pow, div_eq_mul_inv, mul_assoc, ← pow_mul,
        show (ε ^ (2 * 4))⁻¹ = ε ^ (-(8 : ℝ)) by
          rw [Real.rpow_neg hε0.le, show (8 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
        ← Real.rpow_add hε0]; ring_nf
    calc Real.sqrt (neuExpBound m (2 * lam) 0) * α ^ 4 *
            (8 * (diagBumpConst m (4 / domBumpL1) + farCellSumConst m)) ^ 2 * ε ^ (-(1 : ℝ) / 3)
        = Real.sqrt (neuExpBound m (2 * lam) 0) *
            (8 * (diagBumpConst m (4 / domBumpL1) + farCellSumConst m)) ^ 2 * (α ^ 4 * ε ^ (-(1 : ℝ) / 3)) := by ring
      _ = _ := by rw [hpow]; ring
  have hT_h : ∫ ω, (phiTorusFn k hm h ω) ^ 4 ∂μ_T ≤ momentConstH m lam * ε ^ (-(8 : ℝ) - 1 / 3) := by
    refine (torus_moment_phi_massiveLap_le hk3 hm hlam hε0 hε1').trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε0 hε1' (by norm_num)) (momentConstH_nonneg m lam)
  have h_comb := hHD_split.trans (mul_le_mul_of_nonneg_left
    (add_le_add (hcomp h_plus h_plus_nn h_plus_supp) (hcomp h_minus h_minus_nn h_minus_supp)) (by norm_num))
  unfold dirMomentConstH; dsimp only [Mh] at hT_minus; linarith

/-! ### 3. Local Wick-Moment Hypothesis Bundle -/

/-- Explicit volume-uniform `L⁴` moment bounds for the local quadratic and cubic Dirichlet Wick
powers `:φ_D²:(g_ε²)` and `:φ_D³:(g_ε)` across integer side lengths `L ≥ 4` and `ε ∈ (0, 1/2]`. -/
structure DirichletLocalWickMoments (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) where
  C2 : ℝ
  C3 : ℝ
  hC2_nonneg : 0 ≤ C2
  hC3_nonneg : 0 ≤ C3
  quad_moment_le : ∀ (L : ℕ) (hL4 : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2),
    let hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let g := scaledBumpR2 ε hε0
    ∫ ω, (quadDirSquare m hm (L : ℝ) hL (g * g) ω) ^ 4 ∂dirHDMeasure m hm (L : ℝ) hL lam hlam ≤
      C2 * ε ^ (-(8 : ℝ) - 2 / 3)
  cubic_moment_le : ∀ (L : ℕ) (hL4 : 4 ≤ L) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2),
    let hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    let g := scaledBumpR2 ε hε0
    ∫ ω, (cubicDirSquare m hm (L : ℝ) hL g ω) ^ 4 ∂dirHDMeasure m hm (L : ℝ) hL lam hlam ≤
      C3 * ε ^ (-(1 : ℝ))

end

end SymmetryPhysics.QFT2D.Phi42D
