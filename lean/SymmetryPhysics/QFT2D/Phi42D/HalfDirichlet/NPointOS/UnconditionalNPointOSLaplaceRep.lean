/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointBridge
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionTubeConv

/-!
# Exact Euclidean Schwinger Match for `uncondTube`

Proves `uncondTube_euclid_match`: for EVERY `k : ℕ`, EVERY `m > 0`, EVERY `lam ≥ 0`, and EVERY
strictly time-ordered tuple `g : Fin (k + 1) → TestFnR2`, integrating `uncondTube hm hlam k` on
Euclidean differences reproduces `phi4R2HDSchwinger (k + 1) g` identically.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section UnconditionalNPointOS

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Exact Euclidean Schwinger Match `uncondTube_euclid_match` -/

/-- **Exact Euclidean Schwinger Match:** for ALL strictly time-ordered `g : Fin (k + 1) → TestFnR2`,
integrating `uncondTube hm hlam k` on Euclidean differences reproduces `phi4R2HDSchwinger (k + 1) g`. -/
theorem uncondTube_euclid_match (k : ℕ) (g : Fin (k + 1) → TestFnR2)
    (hord : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
      ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1) :
    ((phi4R2HDSchwinger m hm lam hlam (k + 1) g : ℝ) : ℂ) =
      ∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
        uncondTube hm hlam k (fun j : Fin k =>
          ((((y j.succ).1 - (y j.castSucc).1 : ℝ) : ℂ),
            (((y j.succ).2 - (y j.castSucc).2 : ℝ) : ℂ))) := by
  let S : Set (Fin (k + 1) → ℝ × ℝ) := Set.univ.pi fun i => tsupport (g i).toFun
  have hS_comp : IsCompact S := isCompact_univ_pi fun i => (g i).hasCompactSupport
  let diffC (y : Fin (k + 1) → ℝ × ℝ) : Fin k → ℂ × ℂ := fun j =>
    ((((y j.succ).1 - (y j.castSucc).1 : ℝ) : ℂ), (((y j.succ).2 - (y j.castSucc).2 : ℝ) : ℂ))
  have hdiffC_cont : Continuous diffC := continuous_pi fun j =>
    (Complex.continuous_ofReal.comp ((continuous_fst.comp (continuous_apply j.succ)).sub
      (continuous_fst.comp (continuous_apply j.castSucc)))).prodMk
    (Complex.continuous_ofReal.comp ((continuous_snd.comp (continuous_apply j.succ)).sub
      (continuous_snd.comp (continuous_apply j.castSucc))))
  have hdiffC_mem : ∀ y ∈ S, diffC y ∈ ForwardTube2D k := fun y hy j => by
    change |(((y j.succ).2 - (y j.castSucc).2 : ℝ) : ℂ).im| < (((y j.succ).1 - (y j.castSucc).1 : ℝ) : ℂ).re
    simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, sub_pos]
    exact hord y (fun i => hy i (Set.mem_univ i)) j
  let εSeq (n : ℕ) : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < εSeq n := by dsimp only [εSeq]; positivity
  have hε_le1 (n : ℕ) : εSeq n ≤ 1 := by
    dsimp only [εSeq]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  let g_n (n : ℕ) (i : Fin (k + 1)) : TestFnR2 :=
    ((g i).conv (gevreyScaledBump (εSeq n) (hε_pos n)).fn).translate ((i.1 : ℝ) * εSeq n, 0)
  -- Step A: For each `n`, the smeared `regTube (εSeq n)` equals `phi4R2HDSchwinger (g_n n)`
  have hreg_eq (n : ℕ) :
      (phi4R2HDSchwinger m hm lam hlam (k + 1) (g_n n) : ℂ) =
        ∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
          regTube hm hlam k (εSeq n) (hε_pos n) (diffC y) := by
    let f_n (i : Fin (k + 1)) : TestFnR2 :=
      (gevreyScaledBump (εSeq n) (hε_pos n)).fn.translate ((i.1 : ℝ) * εSeq n, 0)
    have hgn_eq : g_n n = fun i => (f_n i).conv (g i) := funext fun i => by
      dsimp only [g_n, f_n]
      rw [TestFnR2.conv_translate_left, TestFnR2.conv_comm]
    rw [hgn_eq, ← phi4R2HDSchwinger_conv_eq_integral hm hlam f_n g]
    have hcast : ((∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (g i).toFun (y i)) *
          phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => (f_n i).translate (y i)) : ℝ) : ℂ) =
        ∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
          (phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => (f_n i).translate (y i)) : ℂ) := by
      change Complex.ofRealCLM (∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (g i).toFun (y i)) *
          phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => (f_n i).translate (y i))) = _
      rw [← Complex.ofRealCLM.integral_comp_comm]
      · exact integral_congr_ae (ae_of_all _ fun y => by simp [Complex.ofRealCLM_apply])
      · exact ((continuous_finsetProd Finset.univ fun i _ => (g i).continuous.comp (continuous_apply i)).mul
          (phi4R2HDSchwinger_translate_continuous hm hlam f_n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hS_comp fun y hy i _ =>
            subset_tsupport _ fun h0 => hy (by
              change (∏ j : Fin (k + 1), (g j).toFun (y j)) * _ = 0
              rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]))
    rw [hcast]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ S
    · congr 1
      let τ (j : Fin k) : ℝ := (y j.succ).1 - (y j.castSucc).1
      let ys (j : Fin k) : ℝ := (y j.succ).2 - (y j.castSucc).2
      have hτ (j : Fin k) : 0 < τ j := sub_pos.mpr (hord y (fun i => hy i (Set.mem_univ i)) j)
      rw [show diffC y = fun j => ((τ j : ℂ), (ys j : ℂ)) from rfl,
        regTube_euclid hm hlam k (hε_pos n) (hε_le1 n) τ hτ ys]
      refine congr_arg (fun r : ℝ => (r : ℂ)) ?_
      have htele1 (i : Fin (k + 1)) : (∑ j : Fin k, if j.1 < i.1 then τ j else 0) = (y i).1 - (y 0).1 := by
        rcases i with ⟨r, hr⟩; induction r with
        | zero => simp
        | succ r ih =>
          have hlt : r < k := by omega
          let j₀ : Fin k := ⟨r, hlt⟩
          have hstep : (∑ j : Fin k, if j.1 < r + 1 then τ j else 0) =
              (∑ j : Fin k, if j.1 < r then τ j else 0) + τ j₀ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have h1 : (if j₀.1 < r + 1 then τ j₀ else 0) = τ j₀ := by simp [j₀]
            have h2 : (if j₀.1 < r then τ j₀ else 0) = 0 := by simp [j₀]
            rw [h1, h2, zero_add, add_comm]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j.1 ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : (j.1 < r + 1) ↔ (j.1 < r) := by omega
            simp [hiff]
          rw [hstep, ih (by omega)]; dsimp only [τ]
          have hs : j₀.succ = ⟨r + 1, hr⟩ := Fin.ext rfl
          have hc : j₀.castSucc = ⟨r, by omega⟩ := Fin.ext rfl
          rw [hs, hc]; ring
      have htele2 (i : Fin (k + 1)) : (∑ j : Fin k, if j.1 < i.1 then ys j else 0) = (y i).2 - (y 0).2 := by
        rcases i with ⟨r, hr⟩; induction r with
        | zero => simp
        | succ r ih =>
          have hlt : r < k := by omega
          let j₀ : Fin k := ⟨r, hlt⟩
          have hstep : (∑ j : Fin k, if j.1 < r + 1 then ys j else 0) =
              (∑ j : Fin k, if j.1 < r then ys j else 0) + ys j₀ := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have h1 : (if j₀.1 < r + 1 then ys j₀ else 0) = ys j₀ := by simp [j₀]
            have h2 : (if j₀.1 < r then ys j₀ else 0) = 0 := by simp [j₀]
            rw [h1, h2, zero_add, add_comm]; congr 1
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : j.1 ≠ r := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            have hiff : (j.1 < r + 1) ↔ (j.1 < r) := by omega
            simp [hiff]
          rw [hstep, ih (by omega)]; dsimp only [ys]
          have hs : j₀.succ = ⟨r + 1, hr⟩ := Fin.ext rfl
          have hc : j₀.castSucc = ⟨r, by omega⟩ := Fin.ext rfl
          rw [hs, hc]; ring
      have hsh := phi4R2HDSchwinger_translate hm hlam (-(y 0)) (k + 1) (fun i => (f_n i).translate (y i))
      rw [← hsh]
      refine congr_arg (phi4R2HDSchwinger m hm lam hlam (k + 1)) (funext fun i => ?_)
      ext z; simp only [f_n, TestFnR2.translate_toFun, Prod.fst_neg, Prod.snd_neg, htele1 i, htele2 i]
      congr 1; ext <;> ring
    · have : ∃ i, y i ∉ tsupport (g i).toFun := by
        by_contra hall; push Not at hall; exact hy fun i _ => hall i
      rcases this with ⟨i, hi⟩
      have h0 : (∏ j : Fin (k + 1), ((g j).toFun (y j) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
      simp [h0]
  -- Step B: `phi4R2HDSchwinger (g_n n) → phi4R2HDSchwinger g` as `n → ∞`
  have hlim_lhs : Tendsto (fun n : ℕ => (phi4R2HDSchwinger m hm lam hlam (k + 1) (g_n n) : ℂ))
      atTop (𝓝 (phi4R2HDSchwinger m hm lam hlam (k + 1) g : ℂ)) := by
    refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hrg (i : Fin (k + 1)) := (g i).exists_suppRadius
    let Rg : ℕ := max 1 (Finset.univ.sup fun i : Fin (k + 1) => (hrg i).choose)
    let R : ℕ := Rg + (k + 3)
    obtain ⟨A, hA, htel⟩ := phi4R2HDSchwinger_telescoping_le hm hlam (n := k + 1) (R := R) (by omega)
    have hg_supp (i : Fin (k + 1)) : (g i).SupportedIn Rg := fun z hz => by
      apply (hrg i).choose_spec.2 z
      have hle : ((hrg i).choose : ℝ) ≤ (Rg : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun j : Fin (k + 1) => (hrg j).choose) (Finset.mem_univ i)).trans (le_max_right 1 _)
      rcases hz with h | h | h | h
      · exact le_trans hle (by rw [le_max_iff]; left; linarith [neg_le_abs z.1])
      · exact le_trans hle (by rw [le_max_iff]; left; linarith [le_abs_self z.1])
      · exact le_trans hle (by rw [le_max_iff]; right; linarith [neg_le_abs z.2])
      · exact le_trans hle (by rw [le_max_iff]; right; linarith [le_abs_self z.2])
    have hg_suppR (i : Fin (k + 1)) : (g i).SupportedIn R := fun z hz =>
      hg_supp i z (by
        have hle : (Rg : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show Rg ≤ R by omega)
        rcases hz with h | h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
    have hgn_suppR (n : ℕ) (i : Fin (k + 1)) : (g_n n i).SupportedIn R := by
      have hrho_supp : (gevreyScaledBump (εSeq n) (hε_pos n)).fn.SupportedIn 1 := fun z hz => by
        by_contra hne
        have habs := gevreyScaledBump_abs_le_half (hε_pos n) hne
        have hle : εSeq n / 2 ≤ 1 / 2 := by linarith [hε_le1 n]
        rcases hz with h | h | h | h <;> push_cast at h <;> linarith [(abs_le.mp habs.1).1, (abs_le.mp habs.1).2,
          (abs_le.mp habs.2).1, (abs_le.mp habs.2).2]
      have hconv_supp : ((g i).conv (gevreyScaledBump (εSeq n) (hε_pos n)).fn).SupportedIn (Rg + 1) :=
        TestFnR2.conv_supportedIn (hg_supp i) hrho_supp
      have htr := supportedIn_translate_box hconv_supp (a := ((i.1 : ℝ) * εSeq n, 0)) (B := k + 2)
        (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hε_pos n).le)]
            have hi : (i.1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.2
            have h1 : (i.1 : ℝ) * εSeq n ≤ (i.1 : ℝ) * 1 := mul_le_mul_of_nonneg_left (hε_le1 n) (Nat.cast_nonneg _)
            push_cast; linarith)
        (by simp; positivity)
      have hReq : Rg + 1 + (k + 2) = R := by omega
      rwa [hReq] at htr
    have hdiff_i (n : ℕ) (i : Fin (k + 1)) :
        (g_n n i - g i).supNorm ≤ εSeq n * ((1 + (i.1 : ℝ)) * (g i).partial1.supNorm + (g i).partial2.supNorm) := by
      let ρ := (gevreyScaledBump (εSeq n) (hε_pos n)).fn
      have hsplit : g_n n i - g i =
          (((g i).conv ρ - g i).translate ((i.1 : ℝ) * εSeq n, 0)) + ((g i).translate ((i.1 : ℝ) * εSeq n, 0) - g i) := by
        ext z; simp only [g_n, TestFnR2.sub_toFun, TestFnR2.add_toFun, TestFnR2.translate_toFun]; ring
      rw [hsplit]
      refine (TestFnR2.supNorm_add_le _ _).trans ?_
      rw [TestFnR2.supNorm_translate]
      have h1 := TestFnR2.conv_gevreyScaledBump_supNorm_le (g i) (hε_pos n)
      have h2 := TestFnR2.supNorm_translate_sub_self_le (g i) ((i.1 : ℝ) * εSeq n, 0)
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hε_pos n).le), abs_zero, zero_mul, add_zero] at h2
      linarith
    have hgn_sup (n : ℕ) (j : Fin (k + 1)) : (g_n n j).supNorm ≤ (g j).supNorm := by
      dsimp only [g_n]; rw [TestFnR2.supNorm_translate]
      refine TestFnR2.supNorm_le _ fun z => ?_
      rw [TestFnR2.conv_comm, TestFnR2.conv_toFun]
      calc |∫ x : ℝ × ℝ, (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun x * (g j).toFun (z - x)|
          ≤ ∫ x : ℝ × ℝ, |(gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun x * (g j).toFun (z - x)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x : ℝ × ℝ, (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun x * (g j).supNorm := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable.mul_const _) (ae_of_all _ fun x => ?_)
            dsimp only; rw [abs_mul, abs_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) x)]
            exact mul_le_mul_of_nonneg_left ((g j).abs_le_supNorm _) (gevreyScaledBump_nonneg (hε_pos n) x)
        _ = (g j).supNorm := by rw [integral_mul_const, gevreyScaledBump_integral (hε_pos n), one_mul]
    let C_t : ℝ := ((k + 1).factorial : ℝ) * A ^ (k + 1) * ∑ i : Fin (k + 1),
      ((1 + (i.1 : ℝ)) * (g i).partial1.supNorm + (g i).partial2.supNorm) *
        ∏ j ∈ Finset.univ.erase i, (g j).supNorm
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa [εSeq] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C_t))
    rw [Real.norm_eq_abs]
    refine (htel (g_n n) g (hgn_suppR n) hg_suppR).trans ?_
    have hsum_le : ∑ i : Fin (k + 1), (g_n n i - g i).supNorm *
          (∏ j ∈ Finset.univ.erase i, max (g_n n j).supNorm (g j).supNorm) ≤
        εSeq n * ∑ i : Fin (k + 1),
          ((1 + (i.1 : ℝ)) * (g i).partial1.supNorm + (g i).partial2.supNorm) *
            ∏ j ∈ Finset.univ.erase i, (g j).supNorm := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hprod : ∏ j ∈ Finset.univ.erase i, max (g_n n j).supNorm (g j).supNorm =
          ∏ j ∈ Finset.univ.erase i, (g j).supNorm :=
        Finset.prod_congr rfl fun j _ => max_eq_right (hgn_sup n j)
      rw [hprod]
      calc (g_n n i - g i).supNorm * ∏ j ∈ Finset.univ.erase i, (g j).supNorm
          ≤ (εSeq n * ((1 + (i.1 : ℝ)) * (g i).partial1.supNorm + (g i).partial2.supNorm)) *
              ∏ j ∈ Finset.univ.erase i, (g j).supNorm :=
            mul_le_mul_of_nonneg_right (hdiff_i n i) (Finset.prod_nonneg fun _ _ => TestFnR2.supNorm_nonneg _)
        _ = _ := by ring
    calc ((k + 1).factorial : ℝ) * A ^ (k + 1) * _ ≤ ((k + 1).factorial : ℝ) * A ^ (k + 1) * (εSeq n * _) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C_t * ((n : ℝ) + 1)⁻¹ := by dsimp only [C_t, εSeq]; ring
  -- Step C: `∫ y, (∏ g_i(y_i)) * regTube (εSeq n) (diffC y) → ∫ y, (∏ g_i(y_i)) * uncondTube (diffC y)`
  have hlim_rhs : Tendsto (fun n : ℕ => ∫ y : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) * regTube hm hlam k (εSeq n) (hε_pos n) (diffC y))
      atTop (𝓝 (∫ y : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
        uncondTube hm hlam k (diffC y))) := by
    let K_in : Set ((Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ × ℝ) × ℝ) :=
      S ×ˢ (Set.univ.pi fun _ : Fin (k + 1) => Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ×ˢ Set.Icc (0 : ℝ) 1
    -- Compact set of tube points `regTubeShift ε (ε • z) (diffC y)` for `y ∈ S, z ∈ [-1/2, 1/2]²^{k+1}, ε ∈ [0, 1]`
    let Φ_sh : (Fin (k + 1) → ℝ × ℝ) × (Fin (k + 1) → ℝ × ℝ) × ℝ → (Fin k → ℂ × ℂ) := fun p =>
      regTubeShift p.2.2 (fun i => (p.2.2 * (p.2.1 i).1, p.2.2 * (p.2.1 i).2)) (diffC p.1)
    have hΦ_cont : Continuous Φ_sh :=
      continuous_pi fun j => by unfold Φ_sh regTubeShift diffC; fun_prop
    have hK_in_comp : IsCompact K_in :=
      hS_comp.prod ((isCompact_univ_pi fun _ => isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    have hΦ_mem : ∀ p ∈ K_in, Φ_sh p ∈ ForwardTube2D k := fun p hp => by
      have hε_nn : 0 ≤ p.2.2 := hp.2.2.1
      refine regTubeShift_mem_forwardTube (fun i => ?_) (hdiffC_mem p.1 hp.1)
      change |p.2.2 * (p.2.1 i).1| ≤ p.2.2 / 2
      rw [abs_mul, abs_of_nonneg hε_nn]
      have h1 : |(p.2.1 i).1| ≤ 1 / 2 := abs_le.mpr (hp.2.1 i (Set.mem_univ i)).1
      nlinarith
    have hW_comp_cont : ContinuousOn (fun p => uncondTube hm hlam k (Φ_sh p)) K_in :=
      (uncondTube_differentiableOn hm hlam k).continuousOn.comp hΦ_cont.continuousOn hΦ_mem
    obtain ⟨M_K, hMK⟩ := hK_in_comp.exists_bound_of_continuousOn hW_comp_cont
    let M' : ℝ := max M_K 0
    have hbd_int : Integrable (fun y : Fin (k + 1) → ℝ × ℝ => (∏ i : Fin (k + 1), |(g i).toFun (y i)|) * M') volume :=
      (Integrable.fintype_prod fun i => (g i).continuous.abs.integrable_of_hasCompactSupport
        ((g i).hasCompactSupport.comp_left abs_zero)).mul_const M'
    refine tendsto_integral_of_dominated_convergence
      (bound := fun y => (∏ i : Fin (k + 1), |(g i).toFun (y i)|) * M')
      (fun n => by
        have hcont_on : ContinuousOn (fun y => (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
            regTube hm hlam k (εSeq n) (hε_pos n) (diffC y)) S :=
          (continuous_finsetProd Finset.univ fun i _ =>
            Complex.continuous_ofReal.comp ((g i).continuous.comp (continuous_apply i))).continuousOn.mul
          ((regTube_differentiableOn hm hlam k (hε_pos n) (hε_le1 n)).continuousOn.comp hdiffC_cont.continuousOn hdiffC_mem)
        have hind : (fun y => (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
              regTube hm hlam k (εSeq n) (hε_pos n) (diffC y)) =
            S.indicator (fun y => (∏ i : Fin (k + 1), ((g i).toFun (y i) : ℂ)) *
              regTube hm hlam k (εSeq n) (hε_pos n) (diffC y)) := funext fun y => by
          by_cases hy : y ∈ S
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]
            have : ∃ i, y i ∉ tsupport (g i).toFun := by
              by_contra hall; push Not at hall; exact hy fun i _ => hall i
            rcases this with ⟨i, hi⟩
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi]), zero_mul]
        rw [hind]
        exact (aestronglyMeasurable_indicator_iff hS_comp.isClosed.measurableSet).mpr
          (hcont_on.aestronglyMeasurable hS_comp.isClosed.measurableSet))
      hbd_int
      (fun n => ae_of_all _ fun y => by
        by_cases hy : y ∈ S
        · rw [norm_mul, norm_prod]
          have hpn : (∏ i : Fin (k + 1), ‖((g i).toFun (y i) : ℂ)‖) = ∏ i : Fin (k + 1), |(g i).toFun (y i)| :=
            Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]
          rw [hpn, ← uncondTube_conv_eq_regTube hm hlam k (hε_pos n) (hε_le1 n) (hdiffC_mem y hy)]
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          have hdom_x : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
              (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * M') volume :=
            (Integrable.fintype_prod fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const M'
          calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                  uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y))‖
              ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖(∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                  uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y))‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * M' := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_x (ae_of_all _ fun x => ?_)
                dsimp only
                by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ≠ 0
                · rw [norm_mul, norm_prod]
                  have hpx : (∏ i : Fin (k + 1), ‖((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)‖) =
                      ∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) :=
                    Finset.prod_congr rfl fun i _ => by
                      rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) (x i))]
                  rw [hpx]
                  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg (hε_pos n) (x i))
                  let z : Fin (k + 1) → ℝ × ℝ := fun i => ((εSeq n)⁻¹ * (x i).1, (εSeq n)⁻¹ * (x i).2)
                  have hz_mem : z ∈ Set.univ.pi (fun _ : Fin (k + 1) =>
                      Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := fun i _ => by
                    have habs := gevreyScaledBump_abs_le_half (hε_pos n) (hx i)
                    have h1 : |(εSeq n)⁻¹ * (x i).1| ≤ 1 / 2 := by
                      rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.1]
                    have h2 : |(εSeq n)⁻¹ * (x i).2| ≤ 1 / 2 := by
                      rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.2]
                    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
                  have hΦ_eq : Φ_sh (y, z, εSeq n) = regTubeShift (εSeq n) x (diffC y) := by
                    funext j; dsimp only [Φ_sh, regTubeShift, z]
                    have hcancel (r : ℝ) : εSeq n * ((εSeq n)⁻¹ * r) = r := mul_inv_cancel_left₀ (hε_pos n).ne' r
                    simp only [hcancel]
                  rw [← hΦ_eq]
                  exact (hMK (y, z, εSeq n) ⟨hy, hz_mem, (hε_pos n).le, hε_le1 n⟩).trans (le_max_left _ _)
                · push Not at hx; rcases hx with ⟨i, hi⟩
                  have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j) : ℂ)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                  have h0r : (∏ j : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) hi
                  simp [h0c, h0r]
            _ = M' := by
                rw [integral_mul_const]
                have hint1 : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                    (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) = 1 := by
                  change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                    (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
                  rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
                    (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u]
                  exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral (hε_pos n)
                rw [hint1, one_mul]
        · have : ∃ i, y i ∉ tsupport (g i).toFun := by
            by_contra hall; push Not at hall; exact hy fun i _ => hall i
          rcases this with ⟨i, hi⟩
          have h0c : (∏ j : Fin (k + 1), ((g j).toFun (y j) : ℂ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
          have h0r : (∏ j : Fin (k + 1), |(g j).toFun (y j)|) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
          simp [h0c, h0r])
      (ae_of_all _ fun y => by
        by_cases hy : y ∈ S
        · refine tendsto_const_nhds.mul ?_
          rw [Metric.tendsto_atTop]
          intro δ hδ
          have hcont_at : ContinuousAt (uncondTube hm hlam k) (diffC y) :=
            (uncondTube_differentiableOn hm hlam k).continuousOn.continuousAt
              ((isOpen_forwardTube2D k).mem_nhds (hdiffC_mem y hy))
          obtain ⟨η, hη, hball_η⟩ := Metric.continuousAt_iff.mp hcont_at (δ / 2) (half_pos hδ)
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / η)
          refine ⟨N, fun n hn => ?_⟩
          rw [← uncondTube_conv_eq_regTube hm hlam k (hε_pos n) (hε_le1 n) (hdiffC_mem y hy)]
          have hint1 : (∫ x : Fin (k + 1) → ℝ × ℝ,
              (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                uncondTube hm hlam k (diffC y)) = uncondTube hm hlam k (diffC y) := by
            rw [integral_mul_const]
            have h1 : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) = 1 := by
              change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ) ∂Measure.pi fun _ => volume) = 1
              rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
                ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℂ)]
              refine Finset.prod_eq_one fun _ _ => ?_
              have hc : (∫ u : ℝ × ℝ, ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℂ)) =
                  ((∫ u : ℝ × ℝ, (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u : ℝ) : ℂ) :=
                (Complex.ofRealCLM.integral_comp_comm (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable)
              rw [hc, gevreyScaledBump_integral (hε_pos n), Complex.ofReal_one]
            rw [h1, one_mul]
          have hsub_int : (∫ x : Fin (k + 1) → ℝ × ℝ,
                (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                  uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y))) -
                uncondTube hm hlam k (diffC y) =
              ∫ x : Fin (k + 1) → ℝ × ℝ,
                (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                  (uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y)) - uncondTube hm hlam k (diffC y)) := by
            conv_lhs => rw [← hint1]
            rw [← integral_sub]
            · exact integral_congr_ae (ae_of_all _ fun x => by ring)
            · have hK_x : IsCompact (Set.univ.pi fun _ : Fin (k + 1) => tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun) :=
                isCompact_univ_pi fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.hasCompactSupport
              have hdom : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
                  (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * M') volume :=
                (Integrable.fintype_prod fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const M'
              refine hdom.mono' ?_ (ae_of_all _ fun x => by
                by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ≠ 0
                · rw [norm_mul, norm_prod]
                  have hpx : (∏ i : Fin (k + 1), ‖((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)‖) =
                      ∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) :=
                    Finset.prod_congr rfl fun i _ => by
                      rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) (x i))]
                  rw [hpx]
                  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg (hε_pos n) (x i))
                  let z : Fin (k + 1) → ℝ × ℝ := fun i => ((εSeq n)⁻¹ * (x i).1, (εSeq n)⁻¹ * (x i).2)
                  have hz_mem : z ∈ Set.univ.pi (fun _ : Fin (k + 1) =>
                      Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := fun i _ => by
                    have habs := gevreyScaledBump_abs_le_half (hε_pos n) (hx i)
                    have h1 : |(εSeq n)⁻¹ * (x i).1| ≤ 1 / 2 := by
                      rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.1]
                    have h2 : |(εSeq n)⁻¹ * (x i).2| ≤ 1 / 2 := by
                      rw [abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n)), inv_mul_le_iff₀ (hε_pos n)]; linarith [habs.2]
                    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
                  have hΦ_eq : Φ_sh (y, z, εSeq n) = regTubeShift (εSeq n) x (diffC y) := by
                    funext j; dsimp only [Φ_sh, regTubeShift, z]
                    have hcancel (r : ℝ) : εSeq n * ((εSeq n)⁻¹ * r) = r := mul_inv_cancel_left₀ (hε_pos n).ne' r
                    simp only [hcancel]
                  rw [← hΦ_eq]
                  exact (hMK (y, z, εSeq n) ⟨hy, hz_mem, (hε_pos n).le, hε_le1 n⟩).trans (le_max_left _ _)
                · push Not at hx; rcases hx with ⟨i, hi⟩
                  have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j) : ℂ)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                  have h0r : (∏ j : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j)) = 0 :=
                    Finset.prod_eq_zero (Finset.mem_univ i) hi
                  simp [h0c, h0r])
              have hcont_x : ContinuousOn (fun x => (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                  uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y)))
                  (Set.univ.pi fun _ : Fin (k + 1) => tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun) :=
                (continuous_finsetProd Finset.univ fun i _ =>
                  Complex.continuous_ofReal.comp ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.continuous.comp (continuous_apply i))).continuousOn.mul
                ((uncondTube_differentiableOn hm hlam k).continuousOn.comp
                  ((regTubeShift_continuous (εSeq n)).comp (continuous_id.prodMk continuous_const)).continuousOn fun x hx =>
                    regTubeShift_mem_forwardTube (fun i => by
                      have hsub : tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun ⊆
                          Set.Icc (-(εSeq n / 2)) (εSeq n / 2) ×ˢ Set.Icc (-(εSeq n / 2)) (εSeq n / 2) :=
                        closure_minimal (fun u hu => ⟨abs_le.mp (gevreyScaledBump_abs_le_half (hε_pos n) hu).1,
                          abs_le.mp (gevreyScaledBump_abs_le_half (hε_pos n) hu).2⟩) (isClosed_Icc.prod isClosed_Icc)
                      exact abs_le.mpr (hsub (hx i (Set.mem_univ i))).1) (hdiffC_mem y hy))
              have hind_x : (fun x => (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                    uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y))) =
                  (Set.univ.pi fun _ : Fin (k + 1) => tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun).indicator
                    (fun x => (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                      uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y))) := funext fun x => by
                by_cases hx : x ∈ Set.univ.pi (fun _ : Fin (k + 1) => tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun)
                · rw [Set.indicator_of_mem hx]
                · rw [Set.indicator_of_notMem hx]
                  have : ∃ i, x i ∉ tsupport (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun := by
                    by_contra hall; push Not at hall; exact hx fun i _ => hall i
                  rcases this with ⟨i, hi⟩
                  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi]), zero_mul]
              rw [hind_x]
              exact (aestronglyMeasurable_indicator_iff hK_x.isClosed.measurableSet).mpr
                (hcont_x.aestronglyMeasurable hK_x.isClosed.measurableSet)
            · exact (Integrable.fintype_prod fun _ =>
                Complex.ofRealCLM.integrable_comp (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const _
          rw [dist_eq_norm, hsub_int]
          have h2ε : 2 * εSeq n < η := by
            have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h2 : 2 / η < (n : ℝ) + 1 := by linarith
            have h3 := (div_lt_iff₀ hη).mp h2
            dsimp only [εSeq]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
          have hdom_δ : Integrable (fun x : Fin (k + 1) → ℝ × ℝ =>
              (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * (δ / 2)) volume :=
            (Integrable.fintype_prod fun _ => (gevreyScaledBump (εSeq n) (hε_pos n)).fn.integrable).mul_const _
          have hbound_δ : ‖∫ x : Fin (k + 1) → ℝ × ℝ,
              (∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                (uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y)) - uncondTube hm hlam k (diffC y))‖ ≤ δ / 2 := by
            calc ‖∫ x : Fin (k + 1) → ℝ × ℝ, _‖
                ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, ‖(∏ i : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)) *
                    (uncondTube hm hlam k (regTubeShift (εSeq n) x (diffC y)) - uncondTube hm hlam k (diffC y))‖ :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) * (δ / 2) := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom_δ (ae_of_all _ fun x => ?_)
                  dsimp only
                  by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ≠ 0
                  · rw [norm_mul, norm_prod]
                    have hpx : (∏ i : Fin (k + 1), ‖((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) : ℂ)‖) =
                        ∏ i : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) :=
                      Finset.prod_congr rfl fun i _ => by
                        rw [Complex.norm_real, Real.norm_of_nonneg (gevreyScaledBump_nonneg (hε_pos n) (x i))]
                    rw [hpx]
                    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ => gevreyScaledBump_nonneg (hε_pos n) (x i))
                    have hdist : dist (regTubeShift (εSeq n) x (diffC y)) (diffC y) < η := by
                      rw [dist_pi_lt_iff hη]; intro j
                      rw [Prod.dist_eq, max_lt_iff]
                      have h1 := gevreyScaledBump_abs_le_half (hε_pos n) (hx j.succ)
                      have h2 := gevreyScaledBump_abs_le_half (hε_pos n) (hx j.castSucc)
                      constructor
                      · rw [dist_eq_norm]; simp only [regTubeShift, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
                        have hle : |εSeq n + (x j.succ).1 - (x j.castSucc).1| ≤ 2 * εSeq n :=
                          abs_le.mpr ⟨by linarith [(abs_le.mp h1.1).1, (abs_le.mp h2.1).2, hε_pos n],
                            by linarith [(abs_le.mp h1.1).2, (abs_le.mp h2.1).1]⟩
                        linarith
                      · rw [dist_eq_norm]; simp only [regTubeShift, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
                        have hle : |(x j.succ).2 - (x j.castSucc).2| ≤ εSeq n :=
                          abs_le.mpr ⟨by linarith [(abs_le.mp h1.2).1, (abs_le.mp h2.2).2],
                            by linarith [(abs_le.mp h1.2).2, (abs_le.mp h2.2).1]⟩
                        linarith [hε_pos n]
                    have hbd := hball_η hdist; rw [dist_eq_norm] at hbd; exact hbd.le
                  · push Not at hx; rcases hx with ⟨i, hi⟩
                    have h0c : (∏ j : Fin (k + 1), ((gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j) : ℂ)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
                    have h0r : (∏ j : Fin (k + 1), (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x j)) = 0 :=
                      Finset.prod_eq_zero (Finset.mem_univ i) hi
                    simp [h0c, h0r]
              _ = δ / 2 := by
                  rw [integral_mul_const]
                  have hint1r : (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                      (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i)) = 1 := by
                    change (∫ x : Fin (k + 1) → ℝ × ℝ, ∏ i : Fin (k + 1),
                      (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun (x i) ∂Measure.pi fun _ => volume) = 1
                    rw [integral_fintype_prod_eq_prod fun (_ : Fin (k + 1)) (u : ℝ × ℝ) =>
                      (gevreyScaledBump (εSeq n) (hε_pos n)).fn.toFun u]
                    exact Finset.prod_eq_one fun _ _ => gevreyScaledBump_integral (hε_pos n)
                  rw [hint1r, one_mul]
          linarith
        · have : ∃ i, y i ∉ tsupport (g i).toFun := by
            by_contra hall; push Not at hall; exact hy fun i _ => hall i
          rcases this with ⟨i, hi⟩
          have h0c : (∏ j : Fin (k + 1), ((g j).toFun (y j) : ℂ)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
          simp [h0c])
  exact tendsto_nhds_unique (hlim_lhs.congr hreg_eq) hlim_rhs

end UnconditionalNPointOS

end

end SymmetryPhysics.QFT2D.Phi42D
