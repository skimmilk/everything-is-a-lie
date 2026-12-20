/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DWickConvolution

/-!
# 2D Massive `P(φ)₂` / `φ⁴₂` Wick-Power UV Convergence in `L²(dμ_C)` and Master Theorem

Establishes the explicit `O((N + 1)⁻¹)` algebraic UV convergence rate for spatially smeared Wick
powers `∫_{[0,1]²} :φ_N^n(x): f(x) dx` of EVERY order `n ≥ 1`, constructs the unique continuum
`L²(gffMeasure m hm)` limits `wickSmearedLimit` and `wickActionLimit` (including `n = 1, 2, 3, 4`
for `P(φ)₂` / `φ⁴₂`), and packages the entire 2D massive GFF and Wick-ordering theory into
`phi4_2d_gff_and_wick_master`:

1. **Explicit `O((N₁ + 1)⁻¹)` algebraic UV rate (`integral_wickSmeared_sub_sq_le`):** splits the
   maximal Fourier mode `i₀ : Fin (d + 1)` into `(N₁ + 1)⁻¹` and a product of `(modeWeight)^{-(1+α)}`
   factors summed via `summable_modeWeight_rpow` and `bessel_unitSquare`.
2. **Continuum `L²(gffMeasure m hm)` limits (`wickSmearedLimit`, `wickActionLimit`):** proves
   `CauchySeq`, existence and uniqueness via `CompleteSpace (Lp ℝ 2 (gffMeasure m hm))`, and
   the explicit `O((N + 1)⁻¹)` rate to the continuum limit.
3. **Master Theorem (`phi4_2d_gff_and_wick_master`):** exports the full GFF probability space,
   sharp `H^{-s}` regularity, logarithmic UV variance `Θ(log(N + 1))`, all-orders Wick
   orthogonality, explicit `:φ²:` / `:φ⁴:` formulas, and `L²` UV convergence for all `n ≥ 1`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
open EverythingIsALie.Bridge.YangMills2DWhiteNoise

noncomputable section

/-! ### 1. Explicit `O((N₁ + 1)⁻¹)` Algebraic UV Convergence Rate for Every `n ≥ 1` -/

/-- Explicit UV convergence constant `C_{m, n}` for the `n`-th Wick power of the 2D massive GFF. -/
def wickConvConst (m : ℝ) (n : ℕ) : ℝ :=
  if n ≤ 1 then (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹
  else (n.factorial : ℝ) * (n : ℝ) * (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ ^ n *
    (∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + 1 / (2 * ((n - 1 : ℕ) : ℝ))))) ^ (n - 1)

theorem wickConvConst_nonneg (m : ℝ) (hm : 0 < m) (n : ℕ) : 0 ≤ wickConvConst m n := by
  unfold wickConvConst
  have hc : 0 < min (m ^ 2) ((2 * Real.pi) ^ 2) := lt_min (sq_pos_of_pos hm) (by positivity)
  split_ifs
  · positivity
  · exact mul_nonneg (by positivity)
      (pow_nonneg (tsum_nonneg fun k => modeWeight_rpow_nonneg k _) _)

private lemma modeWeight_ge_sq_of_notMem_box2D {N : ℕ} {k : ℤ × ℤ} (hk : k ∉ box2D N) :
    ((N + 1 : ℕ) : ℝ) ^ 2 ≤ modeWeight k := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
  have hcases : k.1 ≤ -((N + 1 : ℕ) : ℤ) ∨ ((N + 1 : ℕ) : ℤ) ≤ k.1 ∨
      k.2 ≤ -((N + 1 : ℕ) : ℤ) ∨ ((N + 1 : ℕ) : ℤ) ≤ k.2 := by omega
  unfold modeWeight
  rcases hcases with h | h | h | h
  · have hr : (k.1 : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.2 : ℝ)]
  · have hr : ((N + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.2 : ℝ)]
  · have hr : (k.2 : ℝ) ≤ -((N + 1 : ℕ) : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.1 : ℝ)]
  · have hr : ((N + 1 : ℕ) : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast h
    nlinarith [sq_nonneg (k.1 : ℝ)]

private lemma modeWeight_prod_bound (N₁ d : ℕ) (hd : 1 ≤ d)
    (g : Fin (d + 1) → ℤ × ℤ) (i₀ : Fin (d + 1))
    (hge_sq : ((N₁ : ℝ) + 1) ^ 2 ≤ modeWeight (g i₀))
    (himax : ∀ i : Fin (d + 1), modeWeight (g i) ≤ modeWeight (g i₀)) :
    ∏ i : Fin (d + 1), (modeWeight (g i))⁻¹ ≤
      ((N₁ : ℝ) + 1)⁻¹ * ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα : (0 : ℝ) < 1 / (2 * (d : ℝ)) := one_div_pos.mpr (mul_pos two_pos hd_pos)
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N₁) zero_lt_one
  have hhalf1 : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) ≤ ((N₁ : ℝ) + 1)⁻¹ := by
    have hle := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hN1_pos) hge_sq (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hsimp : (((N₁ : ℝ) + 1) ^ 2) ^ (-(1 / 2 : ℝ)) = ((N₁ : ℝ) + 1)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN1_pos.le,
        show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rwa [hsimp] at hle
  have hhalf2 : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) ≤
      ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 / (2 * (d : ℝ)))) := by
    have hconst : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) =
        ∏ _j : Fin d, (modeWeight (g i₀)) ^ (-(1 / (2 * (d : ℝ)))) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (modeWeight_pos _).le]
      congr 1; field_simp [hd_pos.ne']
    rw [hconst]
    exact Finset.prod_le_prod (fun _ _ => modeWeight_rpow_nonneg _ _) fun j _ =>
      Real.rpow_le_rpow_of_nonpos (modeWeight_pos _) (himax _) (neg_nonpos.mpr hα.le)
  rw [Fin.prod_univ_succAbove _ i₀]
  have hsplit : (modeWeight (g i₀))⁻¹ =
      (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) * (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add (modeWeight_pos _), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  rw [hsplit]
  have hstep1 : (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) * (modeWeight (g i₀)) ^ (-(1 / 2 : ℝ)) *
        ∏ j : Fin d, (modeWeight (g (i₀.succAbove j)))⁻¹ ≤
      ((N₁ : ℝ) + 1)⁻¹ * (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 / (2 * (d : ℝ))))) *
        ∏ j : Fin d, (modeWeight (g (i₀.succAbove j)))⁻¹ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul hhalf1 hhalf2 (modeWeight_rpow_nonneg _ _) (inv_nonneg.mpr hN1_pos.le))
      (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (modeWeight_pos _).le)
  refine hstep1.trans_eq ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_neg_one, ← Real.rpow_add (modeWeight_pos _)]
  congr 1; ring

private lemma exists_max_fin (d : ℕ) (f : Fin (d + 1) → ℝ) :
    ∃ i₀ : Fin (d + 1), ∀ i : Fin (d + 1), f i ≤ f i₀ := by
  induction d with
  | zero => exact ⟨0, fun i => by fin_cases i; exact le_rfl⟩
  | succ k ih =>
    obtain ⟨j₀, hj₀⟩ := ih (fun i => f i.succ)
    rcases le_total (f 0) (f j₀.succ) with h | h
    · exact ⟨j₀.succ, fun i => Fin.cases h (fun j => hj₀ j) i⟩
    · exact ⟨0, fun i => Fin.cases le_rfl (fun j => (hj₀ j).trans h) i⟩

private lemma wick_conv_pointwise_bound {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c)
    (hle_c : ∀ k : ℤ × ℤ, (gffEig m k)⁻¹ ≤ c * (modeWeight k)⁻¹) (N₁ d : ℕ) (hd : 1 ≤ d)
    (g : Fin (d + 1) → ℤ × ℤ) (hex : ∃ j₀ : Fin (d + 1), g j₀ ∉ box2D N₁) (w : ℝ) (hw : 0 ≤ w) :
    (∏ i : Fin (d + 1), (gffEig m (g i))⁻¹) * w ≤
      (c ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
        ∑ i₀ : Fin (d + 1),
          (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) * w := by
  have hc_pow : 0 ≤ c ^ (d + 1) := pow_nonneg hc _
  have hN1_inv : 0 ≤ ((N₁ : ℝ) + 1)⁻¹ := inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg N₁) zero_le_one)
  obtain ⟨j₀, hj₀⟩ := hex
  obtain ⟨i₀, himax⟩ := exists_max_fin d (fun i => modeWeight (g i))
  have hge_sq : ((N₁ : ℝ) + 1) ^ 2 ≤ modeWeight (g i₀) := by
    have h1 := modeWeight_ge_sq_of_notMem_box2D hj₀
    rw [Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans (himax j₀)
  have hprod_mw := modeWeight_prod_bound N₁ d hd g i₀ hge_sq himax
  have hprod_eig : ∏ i : Fin (d + 1), (gffEig m (g i))⁻¹ ≤
      c ^ (d + 1) * ∏ i : Fin (d + 1), (modeWeight (g i))⁻¹ := by
    have hle := Finset.prod_le_prod (s := Finset.univ)
      (fun i _ => inv_nonneg.mpr (gffEig_pos hm (g i)).le) (fun i _ => hle_c (g i))
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  let term : Fin (d + 1) → ℝ := fun i' =>
    (∏ j : Fin d, (modeWeight (g (i'.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) * w
  have hsingle : term i₀ ≤ ∑ i' : Fin (d + 1), term i' :=
    Finset.single_le_sum (f := term)
      (fun i' _ => mul_nonneg (Finset.prod_nonneg fun j _ =>
        modeWeight_rpow_nonneg (g (i'.succAbove j)) (-(1 + 1 / (2 * (d : ℝ))))) hw)
      (Finset.mem_univ i₀)
  have h0 : ∏ i : Fin (d + 1), (gffEig m (g i))⁻¹ ≤
      (c ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
        ∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ)))) := by
    rw [mul_assoc]
    exact hprod_eig.trans (mul_le_mul_of_nonneg_left hprod_mw hc_pow)
  have h1 := mul_le_mul_of_nonneg_right h0 hw
  rw [mul_assoc] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hsingle (mul_nonneg hc_pow hN1_inv))

private lemma wick_conv_slice_bound (N₂ d : ℕ) (hd : 1 ≤ d) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M)
    (i₀ : Fin (d + 1)) :
    ∑ g ∈ Fintype.piFinset (fun _ : Fin (d + 1) => box2D N₂),
        (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) *
          ‖fHat f (∑ i, g i)‖ ^ 2 ≤
      (∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + 1 / (2 * (d : ℝ))))) ^ d * ∫ x in unitSquare, (f x) ^ 2 := by
  set α : ℝ := 1 / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα : 0 < α := one_div_pos.mpr (mul_pos two_pos hd_pos)
  have h1α : 1 < 1 + α := by linarith
  have hSα_sum : Summable (fun k : ℤ × ℤ => (modeWeight k) ^ (-(1 + α))) := summable_modeWeight_rpow h1α
  let e : (Fin (d + 1) → ℤ × ℤ) ≃ (ℤ × ℤ) × (Fin d → ℤ × ℤ) :=
    { toFun := fun g => (g i₀, fun j => g (i₀.succAbove j))
      invFun := fun p => Fin.insertNth (α := fun _ => ℤ × ℤ) i₀ p.1 p.2
      left_inv := fun g => funext fun i => by
        by_cases hi : i = i₀
        · rw [hi]; exact Fin.insertNth_apply_same (α := fun _ => ℤ × ℤ) i₀ _ _
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          exact Fin.insertNth_apply_succAbove (α := fun _ => ℤ × ℤ) i₀ _ _ j
      right_inv := fun ⟨k, h⟩ => Prod.ext (Fin.insertNth_apply_same (α := fun _ => ℤ × ℤ) i₀ k h)
        (funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => ℤ × ℤ) i₀ k h j) }
  have hbij : ∑ g ∈ Fintype.piFinset (fun _ : Fin (d + 1) => box2D N₂),
        (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + α))) * ‖fHat f (∑ i, g i)‖ ^ 2 =
      ∑ h ∈ Fintype.piFinset (fun _ : Fin d => box2D N₂),
        (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) *
          ∑ k ∈ box2D N₂, ‖fHat f (k + ∑ j : Fin d, h j)‖ ^ 2 := by
    have hmul : ∑ h ∈ Fintype.piFinset (fun _ : Fin d => box2D N₂),
        (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) * ∑ k ∈ box2D N₂, ‖fHat f (k + ∑ j : Fin d, h j)‖ ^ 2 =
        ∑ p ∈ box2D N₂ ×ˢ Fintype.piFinset (fun _ : Fin d => box2D N₂),
          (∏ j : Fin d, (modeWeight (p.2 j)) ^ (-(1 + α))) * ‖fHat f (p.1 + ∑ j : Fin d, p.2 j)‖ ^ 2 := by
      rw [Finset.sum_product_right]
      exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    rw [hmul]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro g hg; rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨Fintype.mem_piFinset.mp hg i₀, fun j => Fintype.mem_piFinset.mp hg (i₀.succAbove j)⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
      refine ⟨e.symm p, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_), e.apply_symm_apply p⟩
      by_cases hi : i = i₀
      · subst hi; simpa [e] using hp.1
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simpa [e] using hp.2 j
    · intro g _; simp only [e, Fin.sum_univ_succAbove _ i₀]
  rw [hbij]
  have hbess : ∀ h : Fin d → ℤ × ℤ,
      ∑ k ∈ box2D N₂, ‖fHat f (k + ∑ j : Fin d, h j)‖ ^ 2 ≤ ∫ x in unitSquare, (f x) ^ 2 := fun h => by
    rw [← Finset.sum_image (f := fun K => ‖fHat f K‖ ^ 2) (g := fun k => k + ∑ j : Fin d, h j)
      (fun _ _ _ _ heq => add_right_cancel heq)]
    exact bessel_unitSquare hf_meas hM hf_bd _
  calc
    ∑ h ∈ Fintype.piFinset (fun _ : Fin d => box2D N₂),
        (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) *
          ∑ k ∈ box2D N₂, ‖fHat f (k + ∑ j : Fin d, h j)‖ ^ 2
      ≤ ∑ h ∈ Fintype.piFinset (fun _ : Fin d => box2D N₂),
          (∏ j : Fin d, (modeWeight (h j)) ^ (-(1 + α))) * (∫ x in unitSquare, (f x) ^ 2) :=
        Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_left (hbess h) (Finset.prod_nonneg fun _ _ => modeWeight_rpow_nonneg _ _)
    _ = (∑ k ∈ box2D N₂, (modeWeight k) ^ (-(1 + α))) ^ d * (∫ x in unitSquare, (f x) ^ 2) := by
        rw [← Finset.sum_mul, Finset.sum_pow']
    _ ≤ (∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + α))) ^ d * (∫ x in unitSquare, (f x) ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
          modeWeight_rpow_nonneg _ _) (hSα_sum.sum_le_tsum (box2D N₂) fun k _ =>
            modeWeight_rpow_nonneg k _) d) (integral_nonneg fun _ => sq_nonneg _)

/-- **Explicit `O((N₁ + 1)⁻¹)` algebraic UV convergence rate for EVERY `n ≥ 1`:**
for all `N₁ ≤ N₂` and every bounded measurable test function `f` on `[0, 1]²`,
`E[(wickSmeared m N₂ n f - wickSmeared m N₁ n f)²] ≤ wickConvConst m n * (∫_{[0,1]²} f²) * (N₁ + 1)⁻¹`. -/
theorem integral_wickSmeared_sub_sq_le (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∫ ω, (wickSmeared m N₂ n f ω - wickSmeared m N₁ n f ω) ^ 2 ∂gffMeasure m hm ≤
      wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) * ((N₁ : ℝ) + 1)⁻¹ := by
  rw [integral_wickSmeared_sub_sq m hm hN n hf_meas hM hf_bd,
    integral_gffCov_pow_mul_eq_convSum m N₂ n hf_meas hM hf_bd,
    integral_gffCov_pow_mul_eq_convSum m N₁ n hf_meas hM hf_bd]
  let P₁ := Fintype.piFinset (fun _ : Fin n => box2D N₁)
  let P₂ := Fintype.piFinset (fun _ : Fin n => box2D N₂)
  have hsub : P₁ ⊆ P₂ := fun g hg =>
    Fintype.mem_piFinset.mpr fun i => box2D_mono hN (Fintype.mem_piFinset.mp hg i)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  set c_m : ℝ := (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹
  have hcm : 0 < c_m := inv_pos.mpr (lt_min (sq_pos_of_pos hm) (by positivity))
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
  by_cases hn1 : n = 1
  · subst hn1
    have hconst : wickConvConst m 1 = c_m := by simp [wickConvConst, c_m]
    rw [hconst, Nat.factorial_one, Nat.cast_one, one_mul]
    have himg : (P₂ \ P₁).image (fun g => g 0) = box2D N₂ \ box2D N₁ := by
      ext k; simp only [Finset.mem_image, Finset.mem_sdiff, Fintype.mem_piFinset, P₁, P₂]
      constructor
      · rintro ⟨g, ⟨hg2, hg1⟩, rfl⟩
        exact ⟨hg2 0, fun hk => hg1 fun i => by fin_cases i; exact hk⟩
      · rintro ⟨hk2, hk1⟩
        exact ⟨fun _ => k, ⟨fun _ => hk2, fun h => hk1 (h 0)⟩, rfl⟩
    have hsum_eq : ∑ g ∈ P₂ \ P₁, (∏ i : Fin 1, (gffEig m (g i))⁻¹) * ‖fHat f (∑ i : Fin 1, g i)‖ ^ 2 =
        ∑ k ∈ box2D N₂ \ box2D N₁, (gffEig m k)⁻¹ * ‖fHat f k‖ ^ 2 := by
      rw [← himg, Finset.sum_image (fun g₁ _ g₂ _ h => funext fun i => by fin_cases i; exact h)]
      exact Finset.sum_congr rfl fun g _ => by simp
    rw [hsum_eq]
    have hterm : ∀ k ∈ box2D N₂ \ box2D N₁,
        (gffEig m k)⁻¹ * ‖fHat f k‖ ^ 2 ≤ (c_m * ((N₁ : ℝ) + 1)⁻¹) * ‖fHat f k‖ ^ 2 := fun k hk => by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hmw : ((N₁ : ℝ) + 1) ≤ modeWeight k := by
        have hsq := modeWeight_ge_sq_of_notMem_box2D (Finset.mem_sdiff.mp hk).2
        have h1 : (1 : ℝ) ≤ (N₁ : ℝ) + 1 := by linarith
        push_cast at hsq; nlinarith
      exact (gffEig_inv_le_modeWeight hm k).trans
        (mul_le_mul_of_nonneg_left (inv_anti₀ hN1_pos hmw) hcm.le)
    calc
      ∑ k ∈ box2D N₂ \ box2D N₁, (gffEig m k)⁻¹ * ‖fHat f k‖ ^ 2
        ≤ ∑ k ∈ box2D N₂ \ box2D N₁, (c_m * ((N₁ : ℝ) + 1)⁻¹) * ‖fHat f k‖ ^ 2 := Finset.sum_le_sum hterm
      _ = (c_m * ((N₁ : ℝ) + 1)⁻¹) * ∑ k ∈ box2D N₂ \ box2D N₁, ‖fHat f k‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (c_m * ((N₁ : ℝ) + 1)⁻¹) * ∫ x in unitSquare, (f x) ^ 2 :=
          mul_le_mul_of_nonneg_left (bessel_unitSquare hf_meas hM hf_bd _) (by positivity)
      _ = c_m * (∫ x in unitSquare, (f x) ^ 2) * ((N₁ : ℝ) + 1)⁻¹ := by ring
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
    have hd1 : 1 ≤ d := by omega
    set Sα : ℝ := ∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + 1 / (2 * (d : ℝ))))
    have hconst : wickConvConst m (d + 1) =
        ((d + 1).factorial : ℝ) * ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d := by
      unfold wickConvConst; rw [if_neg (by omega)]; rfl
    rw [hconst]
    have htot : ∑ g ∈ P₂ \ P₁, (∏ i : Fin (d + 1), (gffEig m (g i))⁻¹) * ‖fHat f (∑ i, g i)‖ ^ 2 ≤
        ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d * (∫ x in unitSquare, (f x) ^ 2) * ((N₁ : ℝ) + 1)⁻¹ := by
      calc
        ∑ g ∈ P₂ \ P₁, (∏ i : Fin (d + 1), (gffEig m (g i))⁻¹) * ‖fHat f (∑ i, g i)‖ ^ 2
          ≤ ∑ g ∈ P₂ \ P₁, (c_m ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
              ∑ i₀ : Fin (d + 1),
                (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) *
                  ‖fHat f (∑ i, g i)‖ ^ 2 := Finset.sum_le_sum fun g hg =>
            wick_conv_pointwise_bound hm hcm.le (gffEig_inv_le_modeWeight hm) N₁ d hd1 g (by
              have hg1 : g ∉ P₁ := (Finset.mem_sdiff.mp hg).2
              by_contra h; push Not at h; exact hg1 (Fintype.mem_piFinset.mpr h)) _ (sq_nonneg _)
        _ = (c_m ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
              ∑ i₀ : Fin (d + 1), ∑ g ∈ P₂ \ P₁,
                (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) *
                  ‖fHat f (∑ i, g i)‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (c_m ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
              ∑ i₀ : Fin (d + 1), ∑ g ∈ P₂,
                (∏ j : Fin d, (modeWeight (g (i₀.succAbove j))) ^ (-(1 + 1 / (2 * (d : ℝ))))) *
                  ‖fHat f (∑ i, g i)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₀ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
                mul_nonneg (Finset.prod_nonneg fun _ _ => modeWeight_rpow_nonneg _ _) (sq_nonneg _)) (by positivity)
        _ ≤ (c_m ^ (d + 1) * ((N₁ : ℝ) + 1)⁻¹) *
              ∑ _i₀ : Fin (d + 1), (Sα ^ d * ∫ x in unitSquare, (f x) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₀ _ =>
              wick_conv_slice_bound N₂ d hd1 hf_meas hM hf_bd i₀) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) * c_m ^ (d + 1) * Sα ^ d * (∫ x in unitSquare, (f x) ^ 2) * ((N₁ : ℝ) + 1)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq (by ring)

/-! ### 2. `L²(gffMeasure m hm)` Continuum Limit, `P(φ)₂` Specializations, and Master Theorem -/

/-- The `L²(gffMeasure m hm)` equivalence class of the smeared Wick power `wickSmeared m N n f`. -/
def wickSmearedLp (m : ℝ) (hm : 0 < m) (N n : ℕ) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) : Lp ℝ 2 (gffMeasure m hm) :=
  (memLp_wickSmeared m hm N n hf_meas hM hf_bd 2 (by simp)).toLp (wickSmeared m N n f)

theorem norm_sq_wickSmearedLp_sub_le (m : ℝ) (hm : 0 < m) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ‖wickSmearedLp m hm N₂ n hf_meas hM hf_bd - wickSmearedLp m hm N₁ n hf_meas hM hf_bd‖ ^ 2 ≤
      wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) * ((N₁ : ℝ) + 1)⁻¹ := by
  have hsq : ‖wickSmearedLp m hm N₂ n hf_meas hM hf_bd - wickSmearedLp m hm N₁ n hf_meas hM hf_bd‖ ^ 2 =
      ∫ ω, (wickSmeared m N₂ n f ω - wickSmeared m N₁ n f ω) ^ 2 ∂gffMeasure m hm := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (wickSmearedLp m hm N₂ n hf_meas hM hf_bd)
      (wickSmearedLp m hm N₁ n hf_meas hM hf_bd),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N₂ n hf_meas hM hf_bd 2 (by simp)),
      MemLp.coeFn_toLp (memLp_wickSmeared m hm N₁ n hf_meas hM hf_bd 2 (by simp))] with ω hsub h2 h1
    rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]
    rw [h2, h1, RCLike.inner_apply, conj_trivial, sq]
  rw [hsq]; exact integral_wickSmeared_sub_sq_le m hm hN hn hf_meas hM hf_bd

/-- **Cauchy sequence theorem in `L²(gffMeasure m hm)`** for smeared Wick powers of every order `n ≥ 1`. -/
theorem cauchySeq_wickSmearedLp (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    CauchySeq (fun N : ℕ => wickSmearedLp m hm N n hf_meas hM hf_bd) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set K : ℝ := wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2)
  have hK : 0 ≤ K := mul_nonneg (wickConvConst_nonneg m hm n) (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / ε ^ 2)
  refine ⟨N₀, fun a ha b hb => ?_⟩
  have hpair : ∀ {u v : ℕ}, N₀ ≤ u → u ≤ v →
      dist (wickSmearedLp m hm v n hf_meas hM hf_bd) (wickSmearedLp m hm u n hf_meas hM hf_bd) < ε := by
    intro u v hu huv
    rw [dist_eq_norm]
    have hle := norm_sq_wickSmearedLp_sub_le m hm huv hn hf_meas hM hf_bd
    have hu_pos : (0 : ℝ) < (u : ℝ) + 1 := by positivity
    have hK_lt : K * ((u : ℝ) + 1)⁻¹ < ε ^ 2 := by
      have h1 : K / ε ^ 2 < (u : ℝ) + 1 := lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ u + 1))
      have h2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h1
      rw [mul_inv_lt_iff₀ hu_pos]; linarith
    have hsq_lt : ‖wickSmearedLp m hm v n hf_meas hM hf_bd - wickSmearedLp m hm u n hf_meas hM hf_bd‖ ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt hle hK_lt
    nlinarith [norm_nonneg (wickSmearedLp m hm v n hf_meas hM hf_bd - wickSmearedLp m hm u n hf_meas hM hf_bd)]
  rcases le_total a b with hab | hba
  · rw [dist_comm]; exact hpair ha hab
  · exact hpair hb hba

theorem exists_tendsto_wickSmearedLp (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ∃ L : Lp ℝ 2 (gffMeasure m hm),
      Tendsto (fun N : ℕ => wickSmearedLp m hm N n hf_meas hM hf_bd) atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_wickSmearedLp m hm hn hf_meas hM hf_bd)

/-- Unique continuum `L²(gffMeasure m hm)` limit of the smeared Wick power `∫_{[0,1]²} :φ_N^n(x): f(x) dx`. -/
def wickSmearedLimit (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) : Lp ℝ 2 (gffMeasure m hm) :=
  Classical.choose (exists_tendsto_wickSmearedLp m hm hn hf_meas hM hf_bd)

theorem tendsto_wickSmearedLp (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    Tendsto (fun N : ℕ => wickSmearedLp m hm N n hf_meas hM hf_bd) atTop
      (nhds (wickSmearedLimit m hm hn hf_meas hM hf_bd)) :=
  Classical.choose_spec (exists_tendsto_wickSmearedLp m hm hn hf_meas hM hf_bd)

/-- Explicit `O((N + 1)⁻¹)` continuum `L²` convergence rate for `wickSmearedLp N → wickSmearedLimit`. -/
theorem norm_sq_wickSmearedLp_sub_limit_le (m : ℝ) (hm : 0 < m) (N : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M)
    (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) :
    ‖wickSmearedLp m hm N n hf_meas hM hf_bd - wickSmearedLimit m hm hn hf_meas hM hf_bd‖ ^ 2 ≤
      wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) * ((N : ℝ) + 1)⁻¹ := by
  have ht : Tendsto (fun N₂ : ℕ =>
      ‖wickSmearedLp m hm N₂ n hf_meas hM hf_bd - wickSmearedLp m hm N n hf_meas hM hf_bd‖ ^ 2)
      atTop (nhds (‖wickSmearedLimit m hm hn hf_meas hM hf_bd - wickSmearedLp m hm N n hf_meas hM hf_bd‖ ^ 2)) :=
    (((tendsto_wickSmearedLp m hm hn hf_meas hM hf_bd).sub tendsto_const_nhds).norm).pow 2
  have hle : ‖wickSmearedLimit m hm hn hf_meas hM hf_bd - wickSmearedLp m hm N n hf_meas hM hf_bd‖ ^ 2 ≤
      wickConvConst m n * (∫ x in unitSquare, (f x) ^ 2) * ((N : ℝ) + 1)⁻¹ :=
    le_of_tendsto ht (by filter_upwards [eventually_ge_atTop N] with N₂ hN₂
                         exact norm_sq_wickSmearedLp_sub_le m hm hN₂ hn hf_meas hM hf_bd)
  rwa [norm_sub_rev] at hle

/-- The `L²(gffMeasure m hm)` equivalence class of the spatially integrated Wick action `∫ :φ_N^n:`. -/
def wickActionLp (m : ℝ) (hm : 0 < m) (N n : ℕ) : Lp ℝ 2 (gffMeasure m hm) :=
  wickSmearedLp m hm N n (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)

/-- Unique continuum `L²(gffMeasure m hm)` limit of the Wick action `∫_{[0,1]²} :φ_N^n(x): dx`. -/
def wickActionLimit (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) : Lp ℝ 2 (gffMeasure m hm) :=
  wickSmearedLimit m hm hn (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)

theorem tendsto_wickActionLp (m : ℝ) (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun N : ℕ => wickActionLp m hm N n) atTop (nhds (wickActionLimit m hm hn)) :=
  tendsto_wickSmearedLp m hm hn (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp)

theorem norm_sq_wickActionLp_sub_limit_le (m : ℝ) (hm : 0 < m) (N : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖wickActionLp m hm N n - wickActionLimit m hm hn‖ ^ 2 ≤ wickConvConst m n * ((N : ℝ) + 1)⁻¹ := by
  simpa [wickActionLp, wickActionLimit, setIntegral_const, Measure.real_def, volume_unitSquare] using
    norm_sq_wickSmearedLp_sub_limit_le m hm N hn (f := fun _ => 1) measurable_const zero_le_one
      (fun _ _ => by simp)

/-- **Master Theorem: 2D Massive Euclidean GFF and All-Orders `P(φ)₂` / `φ⁴₂` Wick Powers.**
Packages:
1. GFF probability measure, exact mode marginals, zero mean, exact variance, and orthogonality;
2. Sharp negative-order Sobolev regularity (`φ ∈ H^{-s}(T²)` a.s. iff `s > 0`, diverging at `s = 0`);
3. Constant pointwise UV variance `gffVar m N = Θ(log(N + 1))` and exact 2-point covariance;
4. Exact all-orders cross-cutoff Wick orthogonality and explicit `:φ²:` / `:φ⁴:` polynomials;
5. Exact `L²(gffMeasure m hm)` UV convergence of `∫_{[0,1]²} :φ_N^n(x): f(x) dx` at rate
   `O((N + 1)⁻¹)` for every `n ≥ 1`, and continuum Wick action limits for `n = 1, 2, 3, 4`. -/
theorem phi4_2d_gff_and_wick_master (m : ℝ) (hm : 0 < m) :
    (∀ k : ℤ × ℤ, (gffMeasure m hm).map (fun ω => ω k) = gaussianReal 0 (gffModeVar m hm k) ∧
        ∫ ω, ω k ∂gffMeasure m hm = 0 ∧
        ∫ ω, (ω k) ^ 2 ∂gffMeasure m hm = (gffEig m k)⁻¹) ∧
    (∀ {k l : ℤ × ℤ}, k ≠ l → ∫ ω, ω k * ω l ∂gffMeasure m hm = 0) ∧
    (∀ s : ℝ, 0 < s → ∀ᵐ ω ∂gffMeasure m hm, gffSobolevNegNormSq s ω < ⊤) ∧
    (∫⁻ ω, gffSobolevNegNormSq 0 ω ∂gffMeasure m hm = ⊤) ∧
    (∀ N : ℕ, (∀ x : ℝ × ℝ, ∫ ω, (gffCutoff N ω x) ^ 2 ∂gffMeasure m hm = gffVar m N) ∧
        (8 / (2 * (2 * Real.pi) ^ 2 + m ^ 2)) * Real.log (N + 1 : ℝ) ≤ gffVar m N ∧
        gffVar m N ≤ (m ^ 2)⁻¹ + (2 / Real.pi ^ 2) * (1 + Real.log (N + 1 : ℝ))) ∧
    (∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → ∀ (n k : ℕ) (x y : ℝ × ℝ),
        ∫ ω, wickPoly n (gffVar m N₁) (gffCutoff N₁ ω x) *
            wickPoly k (gffVar m N₂) (gffCutoff N₂ ω y) ∂gffMeasure m hm =
          if n = k then (n.factorial : ℝ) * (gffCov m N₁ x y) ^ n else 0) ∧
    (∀ v t : ℝ, wickPoly 2 v t = t ^ 2 - v ∧ wickPoly 4 v t = t ^ 4 - 6 * v * t ^ 2 + 3 * v ^ 2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
        Tendsto (fun N : ℕ => wickActionLp m hm N n) atTop (nhds (wickActionLimit m hm hn)) ∧
        ∀ N : ℕ, ‖wickActionLp m hm N n - wickActionLimit m hm hn‖ ^ 2 ≤
          wickConvConst m n * ((N : ℝ) + 1)⁻¹) ∧
    (Tendsto (fun N : ℕ => wickActionLp m hm N 1) atTop (nhds (wickActionLimit m hm (by omega : 1 ≤ 1))) ∧
     Tendsto (fun N : ℕ => wickActionLp m hm N 2) atTop (nhds (wickActionLimit m hm (by omega : 1 ≤ 2))) ∧
     Tendsto (fun N : ℕ => wickActionLp m hm N 3) atTop (nhds (wickActionLimit m hm (by omega : 1 ≤ 3))) ∧
     Tendsto (fun N : ℕ => wickActionLp m hm N 4) atTop (nhds (wickActionLimit m hm (by omega : 1 ≤ 4)))) :=
  ⟨fun k => ⟨gffMeasure_map_eval m hm k, integral_gff_eval m hm k, integral_gff_eval_sq m hm k⟩,
   fun hkl => integral_gff_eval_mul m hm hkl,
   fun _ hs => gff_in_sobolev_ae m hm hs,
   lintegral_gffSobolevNegNormSq_zero_eq_top m hm,
   fun N => ⟨fun x => integral_gffCutoff_sq m hm N x, gffVar_ge_log m hm N, gffVar_le_log m hm N⟩,
   fun hN n k x y => integral_wickPoly_gffCutoff_mul m hm hN n k x y,
   fun v t => ⟨wickPoly_two v t, wickPoly_four v t⟩,
   fun n hn => ⟨tendsto_wickActionLp m hm hn, fun N => norm_sq_wickActionLp_sub_limit_le m hm N hn⟩,
   ⟨tendsto_wickActionLp m hm (by omega), tendsto_wickActionLp m hm (by omega),
    tendsto_wickActionLp m hm (by omega), tendsto_wickActionLp m hm (by omega)⟩⟩

end

end EverythingIsALie.Bridge.Phi42D
