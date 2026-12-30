/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.YukawaGreen2D

/-!
# Periodic Massive Yukawa Green's Function on `T²(L₁, L₂)` & Infinite-Volume Limit

Constructs the periodic massive 2D Yukawa Green's function `torusMassiveGreen L₁ L₂ m d` as the
image sum `∑_{n ∈ ℤ²} Δ_m(d + (n₁ L₁, n₂ L₂))`, proves its exact heat-kernel proper-time integral
representation `∫₀^∞ e^{-m² t} torusHeatKernel L₁ L₂ d t dt` for every `d ∉ L₁ ℤ × L₂ ℤ`, and
proves exponential infinite-volume convergence `torusMassiveGreen (s L₁) (s L₂) m d → Δ_m(d)` as
`s → ∞` for every fixed `d ≠ (0, 0)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- Periodic massive 2D Yukawa Green's function on `T²(L₁, L₂)` defined as the image sum over `ℤ²`:
`G_m^{T²}(L₁, L₂; d) = ∑_{n ∈ ℤ²} Δ_m(d + (n₁ L₁, n₂ L₂))`. -/
def torusMassiveGreen (L₁ L₂ m : ℝ) (d : ℝ × ℝ) : ℝ :=
  ∑' n : ℤ × ℤ, yukawaGreen2D m (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂)

/-- Predicate stating that `d ∈ ℝ²` is not in the torus period lattice `L₁ ℤ × L₂ ℤ`. -/
def NotInTorusLattice (L₁ L₂ : ℝ) (d : ℝ × ℝ) : Prop :=
  ∀ n : ℤ × ℤ, (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) ≠ (0, 0)

lemma notInTorusLattice_of_ne_zero_large {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {d : ℝ × ℝ} (hd : d ≠ (0, 0)) {s : ℝ}
    (hs : 2 * (|d.1| + |d.2|) < s * min L₁ L₂) :
    NotInTorusLattice (s * L₁) (s * L₂) d := by
  intro n h0
  have h1 : d.1 + (n.1 : ℝ) * (s * L₁) = 0 := congrArg Prod.fst h0
  have h2 : d.2 + (n.2 : ℝ) * (s * L₂) = 0 := congrArg Prod.snd h0
  by_cases hn : n = (0, 0)
  · subst hn; simp at h0; exact hd h0
  · have hne : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
      by_contra h; push Not at h; exact hn (Prod.ext h.1 h.2)
    have hs_pos : 0 < s := by
      have hmin : 0 < min L₁ L₂ := lt_min hL₁ hL₂
      have hnn : 0 ≤ 2 * (|d.1| + |d.2|) := by positivity
      nlinarith
    rcases hne with hn1 | hn2
    · have hge : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs hn1
      have hle : |d.1| = |(n.1 : ℝ)| * (s * L₁) := by
        have : d.1 = -((n.1 : ℝ) * (s * L₁)) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos (mul_pos hs_pos hL₁)]
      have h1' : s * min L₁ L₂ ≤ s * L₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) hs_pos.le
      have h2' : s * L₁ ≤ |(n.1 : ℝ)| * (s * L₁) := le_mul_of_one_le_left (mul_pos hs_pos hL₁).le hge
      linarith [abs_nonneg d.1, abs_nonneg d.2]
    · have hge : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hn2
      have hle : |d.2| = |(n.2 : ℝ)| * (s * L₂) := by
        have : d.2 = -((n.2 : ℝ) * (s * L₂)) := by linarith
        rw [this, abs_neg, abs_mul, abs_of_pos (mul_pos hs_pos hL₂)]
      have h1' : s * min L₁ L₂ ≤ s * L₂ := mul_le_mul_of_nonneg_left (min_le_right _ _) hs_pos.le
      have h2' : s * L₂ ≤ |(n.2 : ℝ)| * (s * L₂) := le_mul_of_one_le_left (mul_pos hs_pos hL₂).le hge
      linarith [abs_nonneg d.1, abs_nonneg d.2]

lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * |(k : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).congr fun n => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩

lemma integrableOn_yukawa_integrand {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    IntegrableOn (fun t : ℝ => (1 / t) * Real.exp (-(m ^ 2) * t - (d.1 ^ 2 + d.2 ^ 2) / (4 * t)))
      (Set.Ioi (0 : ℝ)) volume := by
  set r2 : ℝ := d.1 ^ 2 + d.2 ^ 2
  have hr2 : 0 < r2 := by
    dsimp [r2]; rw [← euclidDist2D_sq]; exact sq_pos_of_pos (euclidDist2D_pos hd)
  have hdom : IntegrableOn (fun t : ℝ => (4 / r2) * Real.exp (-(m ^ 2) * t)) (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by nlinarith [sq_pos_of_pos hm] : -(m ^ 2) < 0) 0).const_mul (4 / r2)
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h4t : 4 * t ≠ 0 := mul_ne_zero four_ne_zero ht0
    exact ((continuousAt_const.div continuousAt_id ht0).mul
      (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul continuousAt_id).sub
          (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h4t)))).continuousWithinAt
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht => ?_
    have ht_pos : 0 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg zero_le_one ht_pos.le) (Real.exp_pos _).le)]
    have hexp_le : (1 / t) * Real.exp (-r2 / (4 * t)) ≤ 4 / r2 := by
      have h1 : r2 / (4 * t) ≤ Real.exp (r2 / (4 * t)) :=
        (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp (r2 / (4 * t)))).le
      have h2 : Real.exp (-r2 / (4 * t)) = (Real.exp (r2 / (4 * t)))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      rw [h2]
      have hinv : (Real.exp (r2 / (4 * t)))⁻¹ ≤ (r2 / (4 * t))⁻¹ :=
        inv_anti₀ (by positivity) h1
      calc (1 / t) * (Real.exp (r2 / (4 * t)))⁻¹
          ≤ (1 / t) * (r2 / (4 * t))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = 4 / r2 := by field_simp [ht_pos.ne', hr2.ne']
    have hsplit : Real.exp (-(m ^ 2) * t - r2 / (4 * t)) =
        Real.exp (-r2 / (4 * t)) * Real.exp (-(m ^ 2) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le

lemma summable_torusMassiveGreen_terms {L₁ L₂ m : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hm : 0 < m) {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    Summable (fun n : ℤ × ℤ => yukawaGreen2D m (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂)) := by
  set Lmin : ℝ := min L₁ L₂
  have hLmin : 0 < Lmin := lt_min hL₁ hL₂
  let R : ℕ := Nat.ceil (4 * (|d.1| + |d.2|) / Lmin) + 1
  let B : Finset (ℤ × ℤ) := Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ)
  set c : ℝ := m * Lmin / 4
  have hc : 0 < c := by dsimp [c]; positivity
  set M : ℝ := 1 / Real.sqrt (8 * Real.pi * m * (Lmin / 2))
  have hdom_tail : Summable (fun n : ℤ × ℤ => M * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
    ((summable_exp_neg_abs_int hc).mul_of_nonneg (summable_exp_neg_abs_int hc)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left M
  have hdom_all : Summable (fun n : ℤ × ℤ =>
      (if n ∈ B then yukawaGreen2D m (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) else 0) +
        M * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
    (summable_of_ne_finset_zero (s := B) fun _ hn => if_neg hn).add hdom_tail
  refine Summable.of_nonneg_of_le (fun _ => yukawaGreen2D_nonneg _ _) (fun n => ?_) hdom_all
  by_cases hn : n ∈ B
  · rw [if_pos hn]; linarith [show 0 ≤ M * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) by positivity]
  · rw [if_neg hn, zero_add]
    have hgt : (R : ℝ) < |(n.1 : ℝ)| ∨ (R : ℝ) < |(n.2 : ℝ)| := by
      by_contra hall; push Not at hall
      apply hn
      have h1 : |n.1| ≤ (R : ℤ) := by exact_mod_cast hall.1
      have h2 : |n.2| ≤ (R : ℤ) := by exact_mod_cast hall.2
      simp only [B, Finset.mem_product, Finset.mem_Icc]
      exact ⟨abs_le.mp h1, abs_le.mp h2⟩
    have hR1 : 4 * (|d.1| + |d.2|) / Lmin + 1 ≤ (R : ℝ) := by
      dsimp [R]; push_cast; linarith [Nat.le_ceil (4 * (|d.1| + |d.2|) / Lmin)]
    have hsum_n : (R : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
      rcases hgt with h1 | h2
      · linarith [abs_nonneg (n.2 : ℝ)]
      · linarith [abs_nonneg (n.1 : ℝ)]
    have hLmin_mul : 4 * (|d.1| + |d.2|) + Lmin ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin := by
      have h := mul_le_mul_of_nonneg_right (hR1.trans hsum_n.le) hLmin.le
      rw [add_mul, div_mul_cancel₀ _ hLmin.ne', one_mul] at h; exact h
    have htri : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin - (|d.1| + |d.2|) ≤
        |d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂| := by
      have h1 : |(n.1 : ℝ)| * L₁ - |d.1| ≤ |d.1 + (n.1 : ℝ) * L₁| := by
        have := abs_sub_abs_le_abs_sub ((n.1 : ℝ) * L₁) (-d.1)
        rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL₁] at this; exact this
      have h2 : |(n.2 : ℝ)| * L₂ - |d.2| ≤ |d.2 + (n.2 : ℝ) * L₂| := by
        have := abs_sub_abs_le_abs_sub ((n.2 : ℝ) * L₂) (-d.2)
        rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hL₂] at this; exact this
      have hm1 : |(n.1 : ℝ)| * Lmin ≤ |(n.1 : ℝ)| * L₁ :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
      have hm2 : |(n.2 : ℝ)| * Lmin ≤ |(n.2 : ℝ)| * L₂ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
      linarith
    have hlin_ge : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin / 2 ≤
        |d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂| := by
      have hd_le : |d.1| + |d.2| ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin / 4 := by linarith
      have hnn : 0 ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin := by positivity
      linarith
    have hl1_le_l2 : (|d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂|) / 2 ≤
        euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) := by
      have hsq : ((|d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂|) / 2) ^ 2 ≤
          (d.1 + (n.1 : ℝ) * L₁) ^ 2 + (d.2 + (n.2 : ℝ) * L₂) ^ 2 := by
        have h := sq_nonneg (|d.1 + (n.1 : ℝ) * L₁| - |d.2 + (n.2 : ℝ) * L₂|)
        nlinarith [sq_abs (d.1 + (n.1 : ℝ) * L₁), sq_abs (d.2 + (n.2 : ℝ) * L₂)]
      calc (|d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂|) / 2
          = Real.sqrt (((|d.1 + (n.1 : ℝ) * L₁| + |d.2 + (n.2 : ℝ) * L₂|) / 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) := Real.sqrt_le_sqrt hsq
    have hdist_ge : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * Lmin / 4 ≤
        euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) := by linarith
    have hdist_min : Lmin / 2 ≤ euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂) := by
      have h1 : (2 : ℝ) ≤ |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
        have : (1 : ℝ) ≤ (R : ℝ) := by dsimp [R]; push_cast; linarith [Nat.zero_le (Nat.ceil (4 * (|d.1| + |d.2|) / Lmin))]
        have hnz : 1 ≤ |n.1| + |n.2| := by
          have : (1 : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := lt_of_le_of_lt this hsum_n
          have : (1 : ℤ) < |n.1| + |n.2| := by exact_mod_cast this
          omega
        have : (2 : ℤ) ≤ |n.1| + |n.2| := by
          have : (1 : ℝ) < |(n.1 : ℝ)| + |(n.2 : ℝ)| := lt_of_le_of_lt this hsum_n
          have : (1 : ℤ) < |n.1| + |n.2| := by exact_mod_cast this
          omega
        exact_mod_cast this
      nlinarith
    have hbd := yukawaGreen2D_le_exp_div_sqrt hm (hd n)
    have hden : Real.sqrt (8 * Real.pi * m * (Lmin / 2)) ≤
        Real.sqrt (8 * Real.pi * m * euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist_min (by positivity))
    calc yukawaGreen2D m (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂)
        ≤ Real.exp (-(m * euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂))) /
            Real.sqrt (8 * Real.pi * m * (Lmin / 2)) :=
          hbd.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (by positivity)) hden)
      _ = M * Real.exp (-(m * euclidDist2D (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂))) := by
          dsimp [M]; ring
      _ ≤ M * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by
          rw [← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          dsimp [c]; nlinarith [hdist_ge]

/-- **Exact Heat-Kernel Proper-Time Representation of `torusMassiveGreen`:**
for every `L₁, L₂, m > 0` and every `d ∉ L₁ ℤ × L₂ ℤ`,
`torusMassiveGreen L₁ L₂ m d = ∫ t in Set.Ioi 0, exp(-m² t) torusHeatKernel L₁ L₂ d t`. -/
theorem torusMassiveGreen_eq_heat_integral {L₁ L₂ m : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hm : 0 < m) {d : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ d) :
    torusMassiveGreen L₁ L₂ m d =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(m ^ 2) * t) * torusHeatKernel L₁ L₂ d t := by
  let f : ℤ × ℤ → ℝ → ℝ := fun n t =>
    (1 / (4 * Real.pi)) * ((1 / t) *
      Real.exp (-(m ^ 2) * t - ((d.1 + (n.1 : ℝ) * L₁) ^ 2 + (d.2 + (n.2 : ℝ) * L₂) ^ 2) / (4 * t)))
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(m ^ 2) * t) * torusHeatKernel L₁ L₂ d t = ∑' n : ℤ × ℤ, f n t := fun t ht => by
    rw [torusHeatKernel_eq_poisson hL₁ hL₂ d ht, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp [f]
    rw [show Real.exp (-(m ^ 2) * t) * (1 / (4 * Real.pi * t)) *
        Real.exp (-((d.1 + (n.1 : ℝ) * L₁) ^ 2 + (d.2 + (n.2 : ℝ) * L₂) ^ 2) / (4 * t)) =
      (1 / (4 * Real.pi)) * ((1 / t) *
        (Real.exp (-(m ^ 2) * t) *
          Real.exp (-((d.1 + (n.1 : ℝ) * L₁) ^ 2 + (d.2 + (n.2 : ℝ) * L₂) ^ 2) / (4 * t)))) by ring,
      ← Real.exp_add]
    congr 3; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpoint]
  have hf_int : ∀ n : ℤ × ℤ, IntegrableOn (f n) (Set.Ioi (0 : ℝ)) volume := fun n =>
    (integrableOn_yukawa_integrand hm (hd n)).const_mul (1 / (4 * Real.pi))
  have hf_lint : ∀ n : ℤ × ℤ,
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖f n t‖ₑ =
        ENNReal.ofReal (yukawaGreen2D m (d.1 + (n.1 : ℝ) * L₁, d.2 + (n.2 : ℝ) * L₂)) := fun n => by
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hf_int n)]
    congr 1
    have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f n t‖ = f n t := fun t ht =>
      Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (div_nonneg zero_le_one ht.le) (Real.exp_pos _).le))
    rw [setIntegral_congr_fun measurableSet_Ioi hnn]
    dsimp [f]; rw [integral_const_mul]; rfl
  rw [integral_tsum (fun n => (hf_int n).aestronglyMeasurable) (by
    simp_rw [hf_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => yukawaGreen2D_nonneg _ _)
      (summable_torusMassiveGreen_terms hL₁ hL₂ hm hd)]
    exact ENNReal.ofReal_ne_top)]
  unfold torusMassiveGreen
  refine tsum_congr fun n => ?_
  dsimp [f]; rw [integral_const_mul]; rfl

/-- **Exact Infinite-Volume Limit of the Torus Periodic Massive Green's Function (`s → ∞`):**
for every fixed `L₁, L₂, m > 0` and every fixed nonzero separation `d ≠ (0, 0)`,
`torusMassiveGreen (s L₁) (s L₂) m d → yukawaGreen2D m d` exponentially fast as `s → ∞`. -/
theorem tendsto_torusMassiveGreen_atTop {L₁ L₂ m : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (hm : 0 < m) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    Tendsto (fun s : ℝ => torusMassiveGreen (s * L₁) (s * L₂) m d)
      atTop (nhds (yukawaGreen2D m d)) := by
  set Lmin : ℝ := min L₁ L₂
  have hLmin : 0 < Lmin := lt_min hL₁ hL₂
  set s₀ : ℝ := max 1 (4 * (|d.1| + |d.2|) / Lmin + 1)
  set c : ℝ := m * Lmin / 8
  have hc : 0 < c := by dsimp [c]; positivity
  set M : ℝ := 1 / Real.sqrt (8 * Real.pi * m * (Lmin / 4))
  set C : ℝ := M * ∑' n : ℤ × ℤ, (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))
  have htail_sum : Summable (fun n : ℤ × ℤ => Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) :=
    (summable_exp_neg_abs_int hc).mul_of_nonneg (summable_exp_neg_abs_int hc)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hbound : ∀ᶠ s : ℝ in atTop,
      yukawaGreen2D m d ≤ torusMassiveGreen (s * L₁) (s * L₂) m d ∧
      torusMassiveGreen (s * L₁) (s * L₂) m d ≤ yukawaGreen2D m d + C * Real.exp (-c * s) := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
    have hs_pos : 0 < s := by linarith
    have hs_d : 4 * (|d.1| + |d.2|) / Lmin + 1 ≤ s := le_trans (le_max_right _ _) hs
    have hlat : NotInTorusLattice (s * L₁) (s * L₂) d := by
      refine notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd ?_
      have hmul := mul_le_mul_of_nonneg_right hs_d hLmin.le
      rw [add_mul, div_mul_cancel₀ _ hLmin.ne', one_mul] at hmul
      nlinarith [abs_nonneg d.1, abs_nonneg d.2]
    have hsum := summable_torusMassiveGreen_terms (mul_pos hs_pos hL₁) (mul_pos hs_pos hL₂) hm hlat
    have h0_eq : yukawaGreen2D m (d.1 + ((0 : ℤ) : ℝ) * (s * L₁), d.2 + ((0 : ℤ) : ℝ) * (s * L₂)) =
        yukawaGreen2D m d := by simp
    have hlo : yukawaGreen2D m d ≤ torusMassiveGreen (s * L₁) (s * L₂) m d := by
      rw [← h0_eq]
      exact hsum.le_tsum (0, 0) fun _ _ => yukawaGreen2D_nonneg _ _
    have hsplit : torusMassiveGreen (s * L₁) (s * L₂) m d =
        yukawaGreen2D m d + ∑' n : ℤ × ℤ,
          if n = (0, 0) then 0 else yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)) := by
      have hsingle : Summable (fun n : ℤ × ℤ => if n = (0, 0) then yukawaGreen2D m d else 0) :=
        summable_of_ne_finset_zero (s := {(0, 0)}) fun n hn => if_neg (by simpa using hn)
      have hrest : Summable (fun n : ℤ × ℤ =>
          if n = (0, 0) then 0 else yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂))) :=
        hsum.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact yukawaGreen2D_nonneg _ _])
          (fun n => by split_ifs <;> [exact yukawaGreen2D_nonneg _ _; exact le_rfl])
      have hadd := hsingle.tsum_add hrest
      rw [tsum_eq_single (0, 0) (fun n hn => if_neg hn), if_pos rfl] at hadd
      rw [← hadd]; unfold torusMassiveGreen
      refine tsum_congr fun n => ?_
      by_cases hn : n = (0, 0)
      · subst hn; simp
      · simp [hn]
    have hhi : torusMassiveGreen (s * L₁) (s * L₂) m d ≤ yukawaGreen2D m d + C * Real.exp (-c * s) := by
      rw [hsplit]
      refine add_le_add le_rfl ?_
      have hdom_s : Summable (fun n : ℤ × ℤ =>
          M * Real.exp (-c * s) * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) :=
        htail_sum.mul_left (M * Real.exp (-c * s))
      have hrest : Summable (fun n : ℤ × ℤ =>
          if n = (0, 0) then 0 else yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂))) :=
        hsum.of_nonneg_of_le (fun n => by split_ifs <;> [exact le_rfl; exact yukawaGreen2D_nonneg _ _])
          (fun n => by split_ifs <;> [exact yukawaGreen2D_nonneg _ _; exact le_rfl])
      have hle_sum : (∑' n : ℤ × ℤ, if n = (0, 0) then 0 else
            yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂))) ≤
          ∑' n : ℤ × ℤ, M * Real.exp (-c * s) * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by
        refine hrest.tsum_le_tsum (fun n => ?_) hdom_s
        by_cases hn : n = (0, 0)
        · rw [if_pos hn]; positivity
        · rw [if_neg hn]
          have hne : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
            by_contra h; push Not at h; exact hn (Prod.ext h.1 h.2)
          have hge1 : (1 : ℝ) ≤ |(n.1 : ℝ)| + |(n.2 : ℝ)| := by
            rcases hne with h1 | h2
            · have : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h1
              linarith [abs_nonneg (n.2 : ℝ)]
            · have : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h2
              linarith [abs_nonneg (n.1 : ℝ)]
          have h4d : 4 * (|d.1| + |d.2|) ≤ s * Lmin := by
            have hmul := mul_le_mul_of_nonneg_right hs_d hLmin.le
            rw [add_mul, div_mul_cancel₀ _ hLmin.ne', one_mul] at hmul; linarith
          have htri : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) - (|d.1| + |d.2|) ≤
              |d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)| := by
            have h1 : |(n.1 : ℝ)| * (s * L₁) - |d.1| ≤ |d.1 + (n.1 : ℝ) * (s * L₁)| := by
              have := abs_sub_abs_le_abs_sub ((n.1 : ℝ) * (s * L₁)) (-d.1)
              rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos (mul_pos hs_pos hL₁)] at this; exact this
            have h2 : |(n.2 : ℝ)| * (s * L₂) - |d.2| ≤ |d.2 + (n.2 : ℝ) * (s * L₂)| := by
              have := abs_sub_abs_le_abs_sub ((n.2 : ℝ) * (s * L₂)) (-d.2)
              rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos (mul_pos hs_pos hL₂)] at this; exact this
            have hm1 : |(n.1 : ℝ)| * (s * Lmin) ≤ |(n.1 : ℝ)| * (s * L₁) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hs_pos.le) (abs_nonneg _)
            have hm2 : |(n.2 : ℝ)| * (s * Lmin) ≤ |(n.2 : ℝ)| * (s * L₂) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hs_pos.le) (abs_nonneg _)
            linarith
          have hlin_ge : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) / 2 ≤
              |d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)| := by
            have h1 : s * Lmin ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) :=
              le_mul_of_one_le_left (mul_pos hs_pos hLmin).le hge1
            have hnn : 0 ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) := by positivity
            linarith
          have hl1_le_l2 : (|d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)|) / 2 ≤
              euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)) := by
            have hsq : ((|d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)|) / 2) ^ 2 ≤
                (d.1 + (n.1 : ℝ) * (s * L₁)) ^ 2 + (d.2 + (n.2 : ℝ) * (s * L₂)) ^ 2 := by
              have := sq_nonneg (|d.1 + (n.1 : ℝ) * (s * L₁)| - |d.2 + (n.2 : ℝ) * (s * L₂)|)
              nlinarith [sq_abs (d.1 + (n.1 : ℝ) * (s * L₁)), sq_abs (d.2 + (n.2 : ℝ) * (s * L₂))]
            calc (|d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)|) / 2
                = Real.sqrt (((|d.1 + (n.1 : ℝ) * (s * L₁)| + |d.2 + (n.2 : ℝ) * (s * L₂)|) / 2) ^ 2) :=
                  (Real.sqrt_sq (by positivity)).symm
              _ ≤ euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)) := Real.sqrt_le_sqrt hsq
          have hdist_ge : (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) / 4 ≤
              euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)) := by linarith
          have hdist_min : Lmin / 4 ≤ euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)) := by
            have : Lmin ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * (s * Lmin) := by
              have h1 : 1 ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * s := by nlinarith
              nlinarith
            linarith
          have hsplit_sk : (s + (|(n.1 : ℝ)| + |(n.2 : ℝ)|)) / 2 ≤ (|(n.1 : ℝ)| + |(n.2 : ℝ)|) * s := by
            nlinarith
          have hbd := yukawaGreen2D_le_exp_div_sqrt hm (hlat n)
          have hden : Real.sqrt (8 * Real.pi * m * (Lmin / 4)) ≤
              Real.sqrt (8 * Real.pi * m * euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂))) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist_min (by positivity))
          calc yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂))
              ≤ Real.exp (-(m * euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)))) /
                  Real.sqrt (8 * Real.pi * m * (Lmin / 4)) :=
                hbd.trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.sqrt_pos.mpr (by positivity)) hden)
            _ = M * Real.exp (-(m * euclidDist2D (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)))) := by
                dsimp [M]; ring
            _ ≤ M * (Real.exp (-c * s) * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|))) := by
                rw [← Real.exp_add, ← Real.exp_add]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                dsimp [c]
                have hmul := mul_le_mul_of_nonneg_left hsplit_sk (by positivity : 0 ≤ m * Lmin / 4)
                have hmul2 := mul_le_mul_of_nonneg_left hdist_ge hm.le
                linarith
            _ = M * Real.exp (-c * s) * (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) := by ring
      rw [tsum_mul_left] at hle_sum
      calc (∑' n : ℤ × ℤ, if n = (0, 0) then 0 else
            yukawaGreen2D m (d.1 + (n.1 : ℝ) * (s * L₁), d.2 + (n.2 : ℝ) * (s * L₂)))
          ≤ M * Real.exp (-c * s) * ∑' n : ℤ × ℤ, (Real.exp (-c * |(n.1 : ℝ)|) * Real.exp (-c * |(n.2 : ℝ)|)) :=
            hle_sum
        _ = C * Real.exp (-c * s) := by dsimp [C]; ring
    exact ⟨hlo, hhi⟩
  have hupper : Tendsto (fun s : ℝ => yukawaGreen2D m d + C * Real.exp (-c * s)) atTop
      (nhds (yukawaGreen2D m d)) := by
    have hexp : Tendsto (fun s : ℝ => Real.exp (-c * s)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa [mul_zero, add_zero] using (tendsto_const_nhds (x := yukawaGreen2D m d)).add (hexp.const_mul C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
