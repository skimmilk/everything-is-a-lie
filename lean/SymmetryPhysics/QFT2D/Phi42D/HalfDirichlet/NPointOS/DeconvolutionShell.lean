/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.GevreyBump
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionDeriv

/-!
# Dyadic Shell Partition of Unity and Uniform Deconvolution Multiplier Bounds

Constructs the compactly supported smooth dyadic partition of unity `shellCut r` on the
forward lightcone orthant `[0, ∞)^{2k}`, the exact convolution multiplier `regMultiplier k ε hε`,
its uniform lower bound `Re (regMultiplier k ε hε u) ≥ 1 / 2` on `{u | ∑ ι, |u ι| ≤ (4 * ε)⁻¹}`,
uniform derivative bounds on `(regMultiplier k ε hε)⁻¹`, and the smooth compactly supported
deconvolution kernel `shellKernel k r z u`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Uniform Reciprocal Derivative Bound on Open Non-Vanishing Sets -/

/-- **Uniform Reciprocal Derivative Bound:** if `Ψ` is smooth on an open set `s`, bounded below
by `c > 0` on `s`, and its mixed derivatives up to order `α` at `u ∈ s` are bounded by
`M : ℕ → ℝ`, then `‖lcMultiDeriv α (fun v => (Ψ v)⁻¹) u‖` is bounded by a constant depending ONLY
on `k`, `c`, `M`, and `∑ ι, α ι`. -/
theorem lcMultiDeriv_inv_norm_bound (k : ℕ) {c : ℝ} (hc : 0 < c) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ {s : Set (LCIdx k → ℝ)} (_hs : IsOpen s) {Ψ : (LCIdx k → ℝ) → ℂ} {u : LCIdx k → ℝ}
        (α : LCIdx k → ℕ),
        u ∈ s →
        (∑ ι : LCIdx k, α ι) ≤ N →
        ContDiffOn ℝ (⊤ : ℕ∞) Ψ s →
        (∀ v ∈ s, c ≤ ‖Ψ v‖) →
        (∀ β : LCIdx k → ℕ, (∀ ι, β ι ≤ α ι) → ‖lcMultiDeriv β Ψ u‖ ≤ M (∑ ι, β ι)) →
        ‖lcMultiDeriv α (fun v => (Ψ v)⁻¹) u‖ ≤ B := by
  intro N
  induction N with
  | zero =>
    refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun {_} _ {Ψ u} α hu hα _ hcΨ _ => ?_⟩
    have hα0 : α = 0 := by
      ext ι; exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)).trans hα)
    subst hα0
    rw [lcMultiDeriv_zero_order, norm_inv]
    exact inv_anti₀ hc (hcΨ u hu)
  | succ N ih =>
    obtain ⟨B_prev, hBp, hprev⟩ := ih
    let Mmax : ℝ := ∑ j ∈ Finset.range (N + 2), M j
    let C_step : ℝ := c⁻¹ * (((N + 1) + 1 : ℕ) : ℝ) ^ (2 * k) * ((N + 1).factorial : ℝ) ^ (2 * k) * Mmax * B_prev
    refine ⟨max B_prev C_step, le_trans hBp (le_max_left _ _), fun {s} hs {Ψ u} α hu hα hΨ hcΨ hbd => ?_⟩
    by_cases hleN : (∑ ι : LCIdx k, α ι) ≤ N
    · exact (hprev hs α hu hleN hΨ hcΨ hbd).trans (le_max_left _ _)
    · have hsum_eq : (∑ ι : LCIdx k, α ι) = N + 1 := by omega
      have hΨ_ne (v : LCIdx k → ℝ) (hv : v ∈ s) : Ψ v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc (hcΨ v hv))
      have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => (Ψ v)⁻¹) s := hΨ.inv hΨ_ne
      have hprod_eq : (fun v => Ψ v * (Ψ v)⁻¹) =ᶠ[𝓝 u] fun _ => (1 : ℂ) := by
        filter_upwards [hs.mem_nhds hu] with v hv
        exact mul_inv_cancel₀ (hΨ_ne v hv)
      have h0_one : lcMultiDeriv α (fun _ => (1 : ℂ)) u = 0 := by
        have hpos : 0 < ∑ ι : LCIdx k, α ι := by omega
        rw [lcMultiDeriv_comp_sum α (h := fun _ => (1 : ℂ)) contDiff_const u]
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm', iteratedDeriv_succ']
        have hd0 : deriv (fun _ : ℝ => (1 : ℂ)) = 0 := by ext t; simp
        rw [hd0, iteratedDeriv_const_zero]
      have hmul_zero : lcMultiDeriv α (fun v => Ψ v * (Ψ v)⁻¹) u = 0 := by
        rw [lcMultiDeriv_congr_of_eventuallyEq α hprod_eq, h0_one]
      rw [lcMultiDeriv_mul α hs hu hΨ hinv_cd] at hmul_zero
      let S := Fintype.piFinset (fun ι : LCIdx k => Finset.range (α ι + 1))
      have h0_mem : (0 : LCIdx k → ℕ) ∈ S := by simp [S]
      rw [← Finset.add_sum_erase S _ h0_mem] at hmul_zero
      simp only [Pi.zero_apply] at hmul_zero
      have hlead : (∏ ι : LCIdx k, ((α ι).choose 0 : ℂ)) * lcMultiDeriv 0 Ψ u *
          lcMultiDeriv (fun ι => α ι - 0) (fun v => (Ψ v)⁻¹) u =
          Ψ u * lcMultiDeriv α (fun v => (Ψ v)⁻¹) u := by
        simp [lcMultiDeriv_zero_order]
      rw [hlead] at hmul_zero
      have hsol : lcMultiDeriv α (fun v => (Ψ v)⁻¹) u =
          -(Ψ u)⁻¹ * ∑ β ∈ S.erase 0, (∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)) *
            lcMultiDeriv β Ψ u * lcMultiDeriv (fun ι => α ι - β ι) (fun v => (Ψ v)⁻¹) u := by
        have h1 : Ψ u * lcMultiDeriv α (fun v => (Ψ v)⁻¹) u =
            -(∑ β ∈ S.erase 0, (∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)) *
              lcMultiDeriv β Ψ u * lcMultiDeriv (fun ι => α ι - β ι) (fun v => (Ψ v)⁻¹) u) :=
          eq_neg_of_add_eq_zero_left hmul_zero
        calc lcMultiDeriv α (fun v => (Ψ v)⁻¹) u
            = (Ψ u)⁻¹ * (Ψ u * lcMultiDeriv α (fun v => (Ψ v)⁻¹) u) := by rw [inv_mul_cancel_left₀ (hΨ_ne u hu)]
          _ = _ := by rw [h1]; ring
      rw [hsol, norm_mul, norm_neg, norm_inv]
      refine (mul_le_mul (inv_anti₀ hc (hcΨ u hu)) (norm_sum_le _ _) (norm_nonneg _) (inv_nonneg.mpr hc.le)).trans ?_
      have hterm (β : LCIdx k → ℕ) (hβ : β ∈ S.erase 0) :
          ‖(∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)) * lcMultiDeriv β Ψ u *
              lcMultiDeriv (fun ι => α ι - β ι) (fun v => (Ψ v)⁻¹) u‖ ≤
            ((N + 1).factorial : ℝ) ^ (2 * k) * Mmax * B_prev := by
        rcases Finset.mem_erase.mp hβ with ⟨hβ0, hβS⟩
        have hβ_le (ι : LCIdx k) : β ι ≤ α ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβS ι))
        have hβ_pos : 0 < ∑ ι : LCIdx k, β ι := by
          by_contra h0; push Not at h0
          apply hβ0; ext ι
          exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)).trans h0)
        have hsub_le : (∑ ι : LCIdx k, (α ι - β ι)) ≤ N := by
          have hadd : (∑ ι : LCIdx k, (α ι - β ι)) + (∑ ι : LCIdx k, β ι) = ∑ ι : LCIdx k, α ι := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun ι _ => Nat.sub_add_cancel (hβ_le ι)
          omega
        have hch_le : ‖∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)‖ ≤ ((N + 1).factorial : ℝ) ^ (2 * k) := by
          rw [norm_prod]
          calc ∏ ι : LCIdx k, ‖((α ι).choose (β ι) : ℂ)‖
              ≤ ∏ _ι : LCIdx k, ((N + 1).factorial : ℝ) := by
                refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => ?_
                rw [Complex.norm_natCast]
                have hle1 : (α ι).choose (β ι) ≤ (α ι).factorial := by
                  have h1 := Nat.choose_mul_factorial_mul_factorial (hβ_le ι)
                  have h2 : 1 ≤ (β ι).factorial * (α ι - β ι).factorial :=
                    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
                  nlinarith
                have hle2 : (α ι).factorial ≤ (N + 1).factorial :=
                  Nat.factorial_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)).trans hsum_eq.le)
                exact_mod_cast hle1.trans hle2
            _ = ((N + 1).factorial : ℝ) ^ (2 * k) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
        have hM_le : ‖lcMultiDeriv β Ψ u‖ ≤ Mmax := by
          refine (hbd β hβ_le).trans ?_
          have hsumβ : (∑ ι : LCIdx k, β ι) < N + 2 := by
            have := Finset.sum_le_sum (s := Finset.univ) fun ι _ => hβ_le ι
            omega
          exact Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr hsumβ)
        have hinv_le : ‖lcMultiDeriv (fun ι => α ι - β ι) (fun v => (Ψ v)⁻¹) u‖ ≤ B_prev :=
          hprev hs (fun ι => α ι - β ι) hu hsub_le hΨ hcΨ fun γ hγ => hbd γ fun ι => (hγ ι).trans (Nat.sub_le _ _)
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hch_le hM_le (norm_nonneg _) (by positivity)) hinv_le (norm_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hM j))
      have hcard : ((S.erase 0).card : ℝ) ≤ (((N + 1) + 1 : ℕ) : ℝ) ^ (2 * k) := by
        have h1 : (S.erase 0).card ≤ S.card := Finset.card_erase_le
        have h2 : S.card = ∏ ι : LCIdx k, (α ι + 1) := by simp [S, Fintype.card_piFinset]
        have h3 : (∏ ι : LCIdx k, (α ι + 1)) ≤ ((N + 1) + 1) ^ (2 * k) := by
          calc ∏ ι : LCIdx k, (α ι + 1)
              ≤ ∏ _ι : LCIdx k, ((N + 1) + 1) := Finset.prod_le_prod' fun ι _ => by
                have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ι)).trans hsum_eq.le
                omega
            _ = ((N + 1) + 1) ^ (2 * k) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
        exact_mod_cast h1.trans (h2.le.trans h3)
      have hsum_le : ∑ β ∈ S.erase 0, ‖(∏ ι : LCIdx k, ((α ι).choose (β ι) : ℂ)) * lcMultiDeriv β Ψ u *
            lcMultiDeriv (fun ι => α ι - β ι) (fun v => (Ψ v)⁻¹) u‖ ≤
          (((N + 1) + 1 : ℕ) : ℝ) ^ (2 * k) * (((N + 1).factorial : ℝ) ^ (2 * k) * Mmax * B_prev) := by
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hM j)) hBp)
      refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hc.le)).trans ?_
      refine le_trans ?_ (le_max_right B_prev C_step)
      dsimp only [C_step]; linarith

/-! ### 2. Smooth Compactly Supported Dyadic Partition of Unity on `[0, ∞)^{2k}` -/

/-- 1D telescoping smooth dyadic shell on `[0, ∞)` using `dyadicCutoff`. -/
def dyadicShell1D : ℕ → ℝ → ℝ
  | 0, t => dyadicCutoff t
  | r + 1, t => dyadicCutoff (t / (2 : ℝ) ^ (r + 1)) - dyadicCutoff (t / (2 : ℝ) ^ r)

lemma dyadicShell1D_contDiff (r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dyadicShell1D r) := by
  cases r with
  | zero => exact dyadicCutoff_contDiff
  | succ r =>
    exact (dyadicCutoff_contDiff.comp (contDiff_id.div_const _)).sub
      (dyadicCutoff_contDiff.comp (contDiff_id.div_const _))

lemma dyadicShell1D_sum (N : ℕ) (t : ℝ) :
    ∑ r ∈ Finset.range (N + 1), dyadicShell1D r t = dyadicCutoff (t / (2 : ℝ) ^ N) := by
  induction N with
  | zero => simp [dyadicShell1D]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp [dyadicShell1D]

lemma dyadicShell1D_sum_eq_one {N : ℕ} {t : ℝ} (ht : t ≤ (2 : ℝ) ^ N) :
    ∑ r ∈ Finset.range (N + 1), dyadicShell1D r t = 1 := by
  rw [dyadicShell1D_sum]; exact dyadicCutoff_eq_one ((div_le_one (by positivity)).mpr ht)

lemma dyadicShell1D_eq_zero_of_ge {r : ℕ} {t : ℝ} (ht : 2 * (2 : ℝ) ^ r ≤ t) :
    dyadicShell1D r t = 0 := by
  cases r with
  | zero => exact dyadicCutoff_eq_zero (by linarith)
  | succ r =>
    change dyadicCutoff (t / (2 : ℝ) ^ (r + 1)) - dyadicCutoff (t / (2 : ℝ) ^ r) = 0
    have h1 : 2 ≤ t / (2 : ℝ) ^ (r + 1) := (le_div_iff₀ (by positivity)).mpr ht
    have h2 : 2 ≤ t / (2 : ℝ) ^ r := (le_div_iff₀ (by positivity)).mpr (by
      have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)
      linarith)
    rw [dyadicCutoff_eq_zero h1, dyadicCutoff_eq_zero h2, sub_self]

lemma dyadicShell1D_succ_eq_zero_of_le {r : ℕ} {t : ℝ} (ht : t ≤ (2 : ℝ) ^ r) :
    dyadicShell1D (r + 1) t = 0 := by
  change dyadicCutoff (t / (2 : ℝ) ^ (r + 1)) - dyadicCutoff (t / (2 : ℝ) ^ r) = 0
  have h1 : t / (2 : ℝ) ^ r ≤ 1 := (div_le_one (by positivity)).mpr ht
  have h2 : t / (2 : ℝ) ^ (r + 1) ≤ 1 := (div_le_one (by positivity)).mpr (ht.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ r)))
  rw [dyadicCutoff_eq_one h2, dyadicCutoff_eq_one h1, sub_self]

lemma two_pow_le_of_dyadicShell1D_ne_zero {r : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (hne : dyadicShell1D r t ≠ 0) :
    (2 : ℝ) ^ r ≤ 2 * (1 + t) := by
  cases r with
  | zero => simp; linarith
  | succ r =>
    have hgt : (2 : ℝ) ^ r < t := by
      by_contra hle; exact hne (dyadicShell1D_succ_eq_zero_of_le (not_lt.mp hle))
    rw [pow_succ]; linarith

lemma dyadicShell1D_iteratedDeriv_bdd (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : ℕ) (t : ℝ), |iteratedDeriv n (dyadicShell1D r) t| ≤ M := by
  obtain ⟨M₀, hM₀, hbd⟩ := dyadicCutoff_iteratedDeriv_bdd n
  have hscale (s : ℕ) (t : ℝ) :
      |iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ s)) t| ≤ M₀ := by
    have heq : (fun x : ℝ => dyadicCutoff (x / (2 : ℝ) ^ s)) = fun x => dyadicCutoff (((2 : ℝ) ^ s)⁻¹ * x) := by
      ext x; rw [div_eq_inv_mul]
    rw [heq, iteratedDeriv_comp_const_mul (dyadicCutoff_contDiff.of_le (by exact_mod_cast le_top)),
      abs_mul, abs_pow, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hinv_le : (((2 : ℝ) ^ s)⁻¹) ^ n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by positivity))
      (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    calc (((2 : ℝ) ^ s)⁻¹) ^ n * |iteratedDeriv n dyadicCutoff (((2 : ℝ) ^ s)⁻¹ * t)|
        ≤ 1 * M₀ := mul_le_mul hinv_le (hbd _) (abs_nonneg _) zero_le_one
      _ = M₀ := one_mul M₀
  refine ⟨2 * M₀, by linarith, fun r t => ?_⟩
  cases r with
  | zero => exact (hbd t).trans (by linarith)
  | succ r =>
    have hsub : iteratedDeriv n (dyadicShell1D (r + 1)) t =
        iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ (r + 1))) t -
        iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ r)) t := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => dyadicCutoff (x / (2 : ℝ) ^ (r + 1))) :=
        dyadicCutoff_contDiff.comp (contDiff_id.div_const _)
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => dyadicCutoff (x / (2 : ℝ) ^ r)) :=
        dyadicCutoff_contDiff.comp (contDiff_id.div_const _)
      exact iteratedDeriv_sub (h1.contDiffAt.of_le (by exact_mod_cast le_top))
        (h2.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hsub]
    calc |iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ (r + 1))) t -
            iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ r)) t|
        ≤ |iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ (r + 1))) t| +
          |iteratedDeriv n (fun x => dyadicCutoff (x / (2 : ℝ) ^ r)) t| := abs_sub _ _
      _ ≤ M₀ + M₀ := add_le_add (hscale (r + 1) t) (hscale r t)
      _ = 2 * M₀ := by ring

/-- Smooth orthant cutoff equal to `1` on `{u | ∀ ι, -1 ≤ u ι}` and `0` where `∃ ι, u ι ≤ -2`. -/
def orthCut {k : ℕ} (u : LCIdx k → ℝ) : ℝ :=
  ∏ ι : LCIdx k, dyadicCutoff (-(u ι))

lemma orthCut_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (orthCut (k := k)) := by
  suffices ∀ s : Finset (LCIdx k), ContDiff ℝ (⊤ : ℕ∞) (fun u : LCIdx k → ℝ => ∏ ι ∈ s, dyadicCutoff (-(u ι))) from
    this Finset.univ
  intro s; induction s using Finset.induction with
  | empty => simp [contDiff_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (dyadicCutoff_contDiff.comp (contDiff_apply ℝ ℝ a).neg).mul ih

lemma orthCut_eq_one {k : ℕ} {u : LCIdx k → ℝ} (hu : ∀ ι, -1 ≤ u ι) : orthCut u = 1 :=
  Finset.prod_eq_one fun ι _ => dyadicCutoff_eq_one (by linarith [hu ι])

lemma orthCut_eq_zero_of_le {k : ℕ} {u : LCIdx k → ℝ} {ι : LCIdx k} (hι : u ι ≤ -2) :
    orthCut u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ι) (dyadicCutoff_eq_zero (by linarith))

/-- Compactly supported smooth dyadic shell cutoff on `LCIdx k → ℝ`. -/
def shellCut {k : ℕ} (r : ℕ) (u : LCIdx k → ℝ) : ℝ :=
  orthCut u * dyadicShell1D r (∑ ι : LCIdx k, u ι)

lemma shellCut_contDiff (k r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (shellCut (k := k) r) :=
  (orthCut_contDiff k).mul ((dyadicShell1D_contDiff r).comp (ContDiff.sum fun ι _ => contDiff_apply ℝ ℝ ι))

lemma shellCut_eq_dyadic_of_ge {k r : ℕ} {u : LCIdx k → ℝ} (hu : ∀ ι, -1 ≤ u ι) :
    shellCut r u = dyadicShell1D r (∑ ι : LCIdx k, u ι) := by
  rw [shellCut, orthCut_eq_one hu, one_mul]

lemma shellCut_hasCompactSupport (k r : ℕ) : HasCompactSupport (shellCut (k := k) r) := by
  let B : ℝ := 2 * (2 : ℝ) ^ r + 4 * (k : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : LCIdx k => isCompact_Icc (a := -2) (b := B)) fun u hu => ?_
  intro ι _
  have horth_ne : orthCut u ≠ 0 := left_ne_zero_of_mul hu
  have hsh_ne : dyadicShell1D r (∑ κ : LCIdx k, u κ) ≠ 0 := right_ne_zero_of_mul hu
  have hlow (κ : LCIdx k) : -2 < u κ := by
    by_contra hle; exact horth_ne (orthCut_eq_zero_of_le (not_lt.mp hle))
  have hsum_lt : ∑ κ : LCIdx k, u κ < 2 * (2 : ℝ) ^ r := by
    by_contra hge; exact hsh_ne (dyadicShell1D_eq_zero_of_ge (not_lt.mp hge))
  refine ⟨(hlow ι).le, ?_⟩
  have herase : -(4 * (k : ℝ)) ≤ ∑ κ ∈ Finset.univ.erase ι, u κ := by
    calc -(4 * (k : ℝ)) = ∑ _κ : LCIdx k, (-2 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
            push_cast; ring
      _ ≤ ∑ _κ ∈ Finset.univ.erase ι, (-2 : ℝ) := by
            rw [← Finset.add_sum_erase Finset.univ (fun _ : LCIdx k => (-2 : ℝ)) (Finset.mem_univ ι)]
            linarith
      _ ≤ ∑ κ ∈ Finset.univ.erase ι, u κ := Finset.sum_le_sum fun κ _ => (hlow κ).le
  have hsplit := Finset.add_sum_erase Finset.univ u (Finset.mem_univ ι)
  dsimp only [B]; linarith

/-- Dyadic mollifier scale `shellEps k r ∈ (0, 1]` chosen so `∑ |u ι| ≤ (4 * shellEps k r)⁻¹`
on an open neighborhood of `tsupport (shellCut r)`. -/
def shellEps (k r : ℕ) : ℝ :=
  ((2 : ℝ) ^ (r + 5) + 64 * (k : ℝ) + 64)⁻¹

lemma shellEps_pos (k r : ℕ) : 0 < shellEps k r := by
  unfold shellEps; positivity

lemma shellEps_le_one (k r : ℕ) : shellEps k r ≤ 1 := by
  unfold shellEps
  refine inv_le_one_of_one_le₀ ?_
  have : (0 : ℝ) < (2 : ℝ) ^ (r + 5) := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Open neighborhood of `tsupport (shellCut r)` on which `∑ ι, |u ι| ≤ (4 * shellEps k r)⁻¹`. -/
def shellOpen (k r : ℕ) : Set (LCIdx k → ℝ) :=
  {u | (∀ ι : LCIdx k, -3 < u ι) ∧ (∑ ι : LCIdx k, u ι) < 2 ^ (r + 2)}

lemma shellOpen_isOpen (k r : ℕ) : IsOpen (shellOpen k r) := by
  have heq : shellOpen k r = (⋂ ι : LCIdx k, {u : LCIdx k → ℝ | -3 < u ι}) ∩
      {u : LCIdx k → ℝ | (∑ ι : LCIdx k, u ι) < 2 ^ (r + 2)} := by ext u; simp [shellOpen]
  rw [heq]
  exact (isOpen_iInter_of_finite fun ι : LCIdx k => isOpen_lt continuous_const (continuous_apply ι)).inter
    (isOpen_lt (continuous_finsetSum Finset.univ fun ι _ => continuous_apply ι) continuous_const)

lemma support_shellCut_subset_shellOpen (k r : ℕ) :
    Function.support (shellCut (k := k) r) ⊆ shellOpen k r := fun u hu => by
  have horth_ne : orthCut u ≠ 0 := left_ne_zero_of_mul hu
  have hsh_ne : dyadicShell1D r (∑ κ : LCIdx k, u κ) ≠ 0 := right_ne_zero_of_mul hu
  refine ⟨fun ι => ?_, ?_⟩
  · have hlow : -2 < u ι := by by_contra hle; exact horth_ne (orthCut_eq_zero_of_le (not_lt.mp hle))
    linarith
  · have hlt : ∑ κ : LCIdx k, u κ < 2 * (2 : ℝ) ^ r := by
      by_contra hge; exact hsh_ne (dyadicShell1D_eq_zero_of_ge (not_lt.mp hge))
    have hpow : 2 * (2 : ℝ) ^ r < (2 : ℝ) ^ (r + 2) := by rw [pow_add]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r]
    linarith

lemma sum_abs_le_of_mem_shellOpen {k r : ℕ} {u : LCIdx k → ℝ} (hu : u ∈ shellOpen k r) :
    ∑ ι : LCIdx k, |u ι| ≤ (4 * shellEps k r)⁻¹ := by
  have hterm (ι : LCIdx k) : |u ι| ≤ u ι + 6 := by
    have h1 := hu.1 ι
    rcases le_total 0 (u ι) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  have hsum1 : ∑ ι : LCIdx k, |u ι| ≤ (∑ ι : LCIdx k, u ι) + 12 * (k : ℝ) := by
    calc ∑ ι : LCIdx k, |u ι| ≤ ∑ ι : LCIdx k, (u ι + 6) := Finset.sum_le_sum fun ι _ => hterm ι
      _ = (∑ ι : LCIdx k, u ι) + ∑ _ι : LCIdx k, (6 : ℝ) := Finset.sum_add_distrib
      _ = (∑ ι : LCIdx k, u ι) + 12 * (k : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
  have hinv : (4 * shellEps k r)⁻¹ = 8 * (2 : ℝ) ^ r + 16 * (k : ℝ) + 16 := by
    unfold shellEps
    rw [mul_inv, inv_inv, pow_add]
    ring
  rw [hinv]
  have h2 : (2 : ℝ) ^ (r + 2) = 4 * (2 : ℝ) ^ r := by rw [pow_add]; ring
  linarith [hu.2, pow_pos (by norm_num : (0 : ℝ) < 2) r, Nat.cast_nonneg (α := ℝ) k]

lemma inv_shellEps_le_of_shellCut_ne_zero {k r : ℕ} {u : LCIdx k → ℝ}
    (hu : ∀ ι, 0 ≤ u ι) (hne : shellCut r u ≠ 0) :
    (shellEps k r)⁻¹ ≤ (128 + 64 * (k : ℝ)) * (1 + ∑ ι : LCIdx k, u ι) := by
  have hsh_ne : dyadicShell1D r (∑ ι : LCIdx k, u ι) ≠ 0 := right_ne_zero_of_mul hne
  have h2r := two_pow_le_of_dyadicShell1D_ne_zero (Finset.sum_nonneg fun ι _ => hu ι) hsh_ne
  have hsum_nn : 0 ≤ ∑ ι : LCIdx k, u ι := Finset.sum_nonneg fun ι _ => hu ι
  unfold shellEps
  rw [inv_inv, pow_add]
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

lemma lcMultiDeriv_shellCut_bdd (k : ℕ) (α : LCIdx k → ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (r : ℕ) (u : LCIdx k → ℝ), (∀ ι, 0 ≤ u ι) →
      ‖lcMultiDeriv α (fun v => ((shellCut r v : ℝ) : ℂ)) u‖ ≤ M := by
  obtain ⟨M₀, hM₀, hbd⟩ := dyadicShell1D_iteratedDeriv_bdd (∑ ι : LCIdx k, α ι)
  refine ⟨M₀, hM₀, fun r u hu => ?_⟩
  have hopen : IsOpen {v : LCIdx k → ℝ | ∀ ι, -1 < v ι} := by
    have heq : {v : LCIdx k → ℝ | ∀ ι, -1 < v ι} = ⋂ ι : LCIdx k, {v : LCIdx k → ℝ | -1 < v ι} := by ext v; simp
    rw [heq]; exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (continuous_apply ι)
  have hev : (fun v => ((shellCut r v : ℝ) : ℂ)) =ᶠ[𝓝 u]
      fun v => ((dyadicShell1D r (∑ ι : LCIdx k, v ι) : ℝ) : ℂ) := by
    filter_upwards [hopen.mem_nhds fun ι => by linarith [hu ι]] with v hv
    rw [shellCut_eq_dyadic_of_ge fun ι => (hv ι).le]
  rw [lcMultiDeriv_congr_of_eventuallyEq α hev]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((dyadicShell1D r t : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (dyadicShell1D_contDiff r)
  rw [lcMultiDeriv_comp_sum α hcd u]
  have hofReal : ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ t : ℝ, iteratedDeriv n (fun x : ℝ => ((f x : ℝ) : ℂ)) t = ((iteratedDeriv n f t : ℝ) : ℂ) := by
    intro n; induction n with
    | zero => intro f _ t; simp [iteratedDeriv_zero]
    | succ n ih =>
      intro f hf t
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfn : (iteratedDeriv n (fun x : ℝ => ((f x : ℝ) : ℂ))) = fun x => ((iteratedDeriv n f x : ℝ) : ℂ) :=
        funext (ih f hf)
      rw [hfn]
      have hd1 : DifferentiableAt ℝ (iteratedDeriv n f) t := by
        have hcd_n : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n f) := by
          clear ih hfn t; induction n with
          | zero => simpa [iteratedDeriv_zero] using hf
          | succ m ihm =>
            rw [iteratedDeriv_succ]
            have h2 : deriv (iteratedDeriv m f) = fun x => fderiv ℝ (iteratedDeriv m f) x (1 : ℝ) := by
              ext x; rw [fderiv_eq_smul_deriv (1 : ℝ), one_smul]
            rw [h2]; exact (ihm.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const
        exact hcd_n.differentiable (by simp) t
      exact ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1.hasDerivAt).deriv)
  rw [hofReal _ _ (dyadicShell1D_contDiff r), Complex.norm_real, Real.norm_eq_abs]
  exact hbd r (∑ ι : LCIdx k, u ι)

/-! ### 3. Deconvolution Multiplier `regMultiplier` and Uniform Derivative Bounds -/

/-- Lightcone shift induced by Euclidean mollification coordinates `x : Fin (k + 1) → ℝ × ℝ`. -/
def regShiftLC {k : ℕ} (ε : ℝ) (x : Fin (k + 1) → ℝ × ℝ) (ι : LCIdx k) : ℂ :=
  tubeToLC (fun j : Fin k =>
    (((ε + (x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
     (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ))) ι

/-- Exact Laplace–Fourier convolution multiplier `Ψ_ε(u)` relating `regTube_ε` to `uncondTube`. -/
def regMultiplier (k : ℕ) (ε : ℝ) (hε : 0 < ε) (u : LCIdx k → ℝ) : ℂ :=
  ∫ x : Fin (k + 1) → ℝ × ℝ,
    (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
      Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))

lemma gevreyScaledBump_abs_le_half {ε : ℝ} (hε : 0 < ε) {x : ℝ × ℝ}
    (hne : (gevreyScaledBump ε hε).fn.toFun x ≠ 0) :
    |x.1| ≤ ε / 2 ∧ |x.2| ≤ ε / 2 := by
  have hraw (t : ℝ) (h : ε / 2 < |t|) : gevreyRaw1D (ε⁻¹ * t) = 0 := by
    apply gevreyRaw1D_eq_zero_of_abs_ge
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul, le_div_iff₀ hε]
    linarith
  constructor
  · by_contra hgt; push Not at hgt
    apply hne
    change (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * x.1) * gevreyBump1D (ε⁻¹ * x.2)) = 0
    simp [gevreyBump1D, hraw x.1 hgt]
  · by_contra hgt; push Not at hgt
    apply hne
    change (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * x.1) * gevreyBump1D (ε⁻¹ * x.2)) = 0
    simp [gevreyBump1D, hraw x.2 hgt]

lemma regShiftLC_bounds {k : ℕ} {ε : ℝ} (_hε : 0 < ε) {x : Fin (k + 1) → ℝ × ℝ}
    (hx : ∀ i : Fin (k + 1), |((x i).1)| ≤ ε / 2 ∧ |((x i).2)| ≤ ε / 2) (ι : LCIdx k) :
    0 ≤ (regShiftLC ε x ι).re ∧ (regShiftLC ε x ι).re ≤ ε ∧
      |(regShiftLC ε x ι).im| ≤ ε / 2 ∧ ‖regShiftLC ε x ι‖ ≤ (3 / 2) * ε := by
  rcases ι with ⟨j, b⟩
  have h1a := abs_le.mp (hx j.succ).1; have h1b := abs_le.mp (hx j.castSucc).1
  have h2a := abs_le.mp (hx j.succ).2; have h2b := abs_le.mp (hx j.castSucc).2
  have hre_eq : (regShiftLC ε x (j, b)).re = (ε + (x j.succ).1 - (x j.castSucc).1) / 2 := by
    cases b <;> simp [regShiftLC, tubeToLC]
  have him_abs : |(regShiftLC ε x (j, b)).im| = |(x j.succ).2 - (x j.castSucc).2| / 2 := by
    cases b
    · simp only [regShiftLC, tubeToLC, Bool.false_eq_true, ↓reduceIte, Complex.div_ofNat_im,
        Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, zero_sub, abs_div, abs_neg, abs_of_pos (zero_lt_two (α := ℝ))]
    · simp only [regShiftLC, tubeToLC, ↓reduceIte, Complex.div_ofNat_im,
        Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_add, abs_div, abs_of_pos (zero_lt_two (α := ℝ))]
  have hre0 : 0 ≤ (regShiftLC ε x (j, b)).re := by rw [hre_eq]; linarith
  have hre1 : (regShiftLC ε x (j, b)).re ≤ ε := by rw [hre_eq]; linarith
  have him1 : |(regShiftLC ε x (j, b)).im| ≤ ε / 2 := by
    rw [him_abs]; have : |(x j.succ).2 - (x j.castSucc).2| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hnorm : ‖regShiftLC ε x (j, b)‖ ≤ (3 / 2) * ε := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (regShiftLC ε x (j, b))
    rw [abs_of_nonneg hre0] at h1
    linarith
  exact ⟨hre0, hre1, him1, hnorm⟩

/-- **Uniform Lower Bound on `Re(regMultiplier k ε hε u)`:**
for EVERY `k : ℕ`, `0 < ε`, and `u` with `∑ ι, |u ι| ≤ (4 * ε)⁻¹`,
`1 / 2 ≤ (regMultiplier k ε hε u).re` (hence `1 / 2 ≤ ‖regMultiplier k ε hε u‖`). -/
theorem regMultiplier_re_ge_half (k : ℕ) {ε : ℝ} (hε : 0 < ε) {u : LCIdx k → ℝ}
    (hu : ∑ ι : LCIdx k, |u ι| ≤ (4 * ε)⁻¹) :
    1 / 2 ≤ (regMultiplier k ε hε u).re := by
  let f : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
      Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))
  have hf_int : Integrable f volume := by
    have hcont : Continuous f := by
      refine (continuous_finsetProd Finset.univ fun i _ =>
        Complex.continuous_ofReal.comp ((gevreyScaledBump ε hε).fn.continuous.comp (continuous_apply i))).mul ?_
      refine Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ⟨j, b⟩ _ => ?_).neg
      cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hcomp : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_univ_pi fun _ : Fin (k + 1) =>
          (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)).prod (isCompact_Icc (a := -(ε / 2)) (b := ε / 2)))
        fun x hx i _ => ?_
      have hne : (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0 := by
        intro h0; apply hx
        have hp : (∏ j : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
        simp [f, hp]
      have habs := gevreyScaledBump_abs_le_half hε hne
      exact ⟨abs_le.mp habs.1, abs_le.mp habs.2⟩
    exact hcont.integrable_of_hasCompactSupport hcomp
  have hre_int : (regMultiplier k ε hε u).re = ∫ x : Fin (k + 1) → ℝ × ℝ, (f x).re :=
    (Complex.reCLM.integral_comp_comm hf_int).symm
  rw [hre_int]
  have hprod_int : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) = 1 := by
    change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
    rw [integral_fintype_prod_eq_prod fun _ y => (gevreyScaledBump ε hε).fn.toFun y]
    exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral hε
  have hlb_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
      (1 / 2 : ℝ) * ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) volume :=
    (Integrable.fintype_prod fun _ =>
      (gevreyScaledBump ε hε).fn.continuous.integrable_of_hasCompactSupport (gevreyScaledBump ε hε).fn.hasCompactSupport).const_mul _
  calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) := by
        rw [hprod_int, mul_one]
    _ = ∫ x : Fin (k + 1) → ℝ × ℝ, (1 / 2 : ℝ) * ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (f x).re := by
        refine integral_mono hlb_int (Complex.reCLM.integrable_comp hf_int) fun x => ?_
        have hprod_cast : (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) =
            ((∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) : ℝ) : ℂ) := by push_cast; rfl
        have hre_f : (f x).re = (∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) *
            (Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))).re := by
          dsimp only [f]; rw [hprod_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hre_f, mul_comm (1 / 2 : ℝ)]
        by_cases h0 : (∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i)) = 0
        · simp [h0]
        · have hne (i : Fin (k + 1)) : (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0 := fun hi =>
            h0 (Finset.prod_eq_zero (Finset.mem_univ i) hi)
          have hx := fun i => gevreyScaledBump_abs_le_half hε (hne i)
          have hnn : 0 ≤ ∏ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) :=
            Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg hε (x i)
          refine mul_le_mul_of_nonneg_left ?_ hnn
          rw [Complex.exp_re]
          have hre_bd : -(1 / 4 : ℝ) ≤ (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).re := by
            rw [Complex.neg_re, Complex.re_sum]
            have h1 : |∑ ι : LCIdx k, (regShiftLC ε x ι * (u ι : ℂ)).re| ≤ 1 / 4 := by
              calc |∑ ι : LCIdx k, (regShiftLC ε x ι * (u ι : ℂ)).re|
                  ≤ ∑ ι : LCIdx k, |(regShiftLC ε x ι * (u ι : ℂ)).re| := Finset.abs_sum_le_sum_abs _ _
                _ = ∑ ι : LCIdx k, |(regShiftLC ε x ι).re| * |u ι| := by
                    refine Finset.sum_congr rfl fun ι _ => by simp [abs_mul]
                _ ≤ ∑ ι : LCIdx k, ε * |u ι| := Finset.sum_le_sum fun ι _ => by
                    have hb := regShiftLC_bounds hε hx ι
                    rw [abs_of_nonneg hb.1]
                    exact mul_le_mul_of_nonneg_right hb.2.1 (abs_nonneg _)
                _ = ε * ∑ ι : LCIdx k, |u ι| := (Finset.mul_sum ..).symm
                _ ≤ ε * (4 * ε)⁻¹ := mul_le_mul_of_nonneg_left hu hε.le
                _ = 1 / 4 := by field_simp [hε.ne']
            linarith [(abs_le.mp h1).2]
          have him_bd : |(-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).im| ≤ 1 / 8 := by
            rw [Complex.neg_im, abs_neg, Complex.im_sum]
            calc |∑ ι : LCIdx k, (regShiftLC ε x ι * (u ι : ℂ)).im|
                ≤ ∑ ι : LCIdx k, |(regShiftLC ε x ι * (u ι : ℂ)).im| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ ι : LCIdx k, |(regShiftLC ε x ι).im| * |u ι| := by
                  refine Finset.sum_congr rfl fun ι _ => by simp [abs_mul]
              _ ≤ ∑ ι : LCIdx k, (ε / 2) * |u ι| := Finset.sum_le_sum fun ι _ =>
                  mul_le_mul_of_nonneg_right (regShiftLC_bounds hε hx ι).2.2.1 (abs_nonneg _)
              _ = (ε / 2) * ∑ ι : LCIdx k, |u ι| := (Finset.mul_sum ..).symm
              _ ≤ (ε / 2) * (4 * ε)⁻¹ := mul_le_mul_of_nonneg_left hu (half_pos hε).le
              _ = 1 / 8 := by field_simp [hε.ne']; ring
          have hexp_ge : 3 / 4 ≤ Real.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).re := by
            calc (3 / 4 : ℝ) = -(1 / 4 : ℝ) + 1 := by norm_num
              _ ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
              _ ≤ Real.exp _ := Real.exp_le_exp.mpr hre_bd
          have hcos_ge : 3 / 4 ≤ Real.cos (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).im := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).im)
            have hsq : ((-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ)).im) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_bd 2
            nlinarith
          nlinarith

lemma regMultiplier_norm_ge_half (k : ℕ) {ε : ℝ} (hε : 0 < ε) {u : LCIdx k → ℝ}
    (hu : ∑ ι : LCIdx k, |u ι| ≤ (4 * ε)⁻¹) :
    1 / 2 ≤ ‖regMultiplier k ε hε u‖ :=
  (regMultiplier_re_ge_half k hε hu).trans (Complex.re_le_norm _)

end

end SymmetryPhysics.QFT2D.Phi42D
