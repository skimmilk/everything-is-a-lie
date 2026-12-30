/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellOS

/-!
# Torus Strip Symmetry Algebra and Heterogeneous 1D Chessboard Inequality

Establishes the exact torus strip-reflection algebra on `GFFSample` and proves the
heterogeneous 1D chessboard inequality for continuum double-well `φ⁴₂`:

1. **Cutoff Extensionality & Symmetry Algebra (`gffSample_ext_of_gffCutoff`,
   `gffTranslate_add_int`, `gffTranslate_timeReflect`, `gffSwap_gffTranslate`,
   `stripMap`, `stripReflect0`, `tileMap`):** exact periodicity, reflection-translation
   commutation, and axis-1/axis-2 tile-map identities on `GFFSample`.
2. **Heterogeneous 1D Chessboard Inequality (`dw_chessboard_1d_hetero`):** for any even
   `N = 2 * h` (`h ≥ 1`) and bounded nonnegative strip observables `H : Fin N → GFFSample → ℝ`,
   `(∫ ∏_i H_i (θ_i ω) dμ)^N ≤ ∏_a ∫ ∏_i H_a (θ_i ω) dμ`, proved by maximizing over the
   finite set `Fin N → Fin N` with longest-constant-run tie-breaking.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Cutoff Extensionality and Torus Symmetry Algebra on `GFFSample` -/

/-- Two Fourier-mode samples with identical UV-cutoff fields are identical. -/
theorem gffSample_ext_of_gffCutoff {ω₁ ω₂ : GFFSample}
    (h : ∀ N x, gffCutoff N ω₁ x = gffCutoff N ω₂ x) : ω₁ = ω₂ := by
  funext k
  let N : ℕ := max k.1.natAbs k.2.natAbs
  have hk : k ∈ box2D N := by
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]
    have h1 : k.1.natAbs ≤ N := le_max_left _ _
    have h2 : k.2.natAbs ≤ N := le_max_right _ _
    omega
  have hproj : ∀ ω : GFFSample, ∫ x in unitSquare, gffCutoff N ω x * fourierBasis2D k x = ω k := fun ω => by
    have hrew : (fun x : ℝ × ℝ => gffCutoff N ω x * fourierBasis2D k x) =
        fun x => ∑ l ∈ box2D N, ω l * (fourierBasis2D l x * fourierBasis2D k x) := funext fun x => by
      unfold gffCutoff; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    have hint : ∀ l, IntegrableOn (fun x => ω l * (fourierBasis2D l x * fourierBasis2D k x)) unitSquare volume := fun l =>
      (continuous_const.mul ((continuous_fourierBasis2D l).mul (continuous_fourierBasis2D k))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [hrew, integral_finsetSum _ fun l _ => hint l]
    simp_rw [integral_const_mul, integral_unitSquare_fourierBasis2D_mul]
    rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg hlk, mul_zero]) (fun h' => absurd hk h'),
      if_pos rfl, mul_one]
  rw [← hproj ω₁, ← hproj ω₂]; exact setIntegral_congr_fun measurableSet_unitSquare fun x _ => by rw [h N x]

private lemma fourierBasis2D_add_int (k : ℤ × ℤ) (x : ℝ × ℝ) (n m : ℤ) :
    fourierBasis2D k (x.1 + (n : ℝ), x.2 + (m : ℝ)) = fourierBasis2D k x := by
  have hang : ∀ a b : ℤ, 2 * Real.pi * ((a : ℝ) * (x.1 + (n : ℝ)) + (b : ℝ) * (x.2 + (m : ℝ))) =
      2 * Real.pi * ((a : ℝ) * x.1 + (b : ℝ) * x.2) + ((a * n + b * m : ℤ) : ℝ) * (2 * Real.pi) := fun a b => by
    push_cast; ring
  unfold fourierBasis2D; split_ifs
  · congr 1; rw [hang k.1 k.2, Real.cos_add_int_mul_two_pi]
  · congr 1; rw [hang (-k).1 (-k).2, Real.sin_add_int_mul_two_pi]
  · rfl

theorem gffCutoff_add_int (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) (n m : ℤ) :
    gffCutoff N ω (x.1 + (n : ℝ), x.2 + (m : ℝ)) = gffCutoff N ω x := by
  unfold gffCutoff; exact Finset.sum_congr rfl fun k _ => by rw [fourierBasis2D_add_int]

theorem gffTranslate_add_int (a : ℝ × ℝ) (n m : ℤ) (ω : GFFSample) :
    gffTranslate (a.1 + (n : ℝ), a.2 + (m : ℝ)) ω = gffTranslate a ω := by
  refine gffSample_ext_of_gffCutoff fun N x => ?_
  rw [gffCutoff_translate, gffCutoff_translate,
    show (x.1 + (a.1 + (n : ℝ)), x.2 + (a.2 + (m : ℝ))) =
      ((x.1 + a.1, x.2 + a.2).1 + (n : ℝ), (x.1 + a.1, x.2 + a.2).2 + (m : ℝ)) by
      exact Prod.ext (by ring) (by ring)]
  exact gffCutoff_add_int N ω (x.1 + a.1, x.2 + a.2) n m

theorem gffTranslate_add_int1 (a : ℝ) (n : ℤ) (ω : GFFSample) :
    gffTranslate (a + (n : ℝ), 0) ω = gffTranslate (a, 0) ω := by
  simpa using gffTranslate_add_int (a, 0) n 0 ω

theorem gffTranslate_timeReflect (a : ℝ) (ω : GFFSample) :
    gffTranslate (a, 0) (gffTimeReflect ω) = gffTimeReflect (gffTranslate (-a, 0) ω) := by
  refine gffSample_ext_of_gffCutoff fun N x => ?_
  rw [gffCutoff_translate, gffCutoff_timeReflect, gffCutoff_timeReflect, gffCutoff_translate]
  congr 1; unfold timeReflect; exact Prod.ext (by dsimp; ring) rfl

theorem gffSwap_gffTranslate (a : ℝ × ℝ) (ω : GFFSample) :
    gffSwap (gffTranslate a ω) = gffTranslate (a.2, a.1) (gffSwap ω) := by
  refine gffSample_ext_of_gffCutoff fun N x => ?_
  rw [gffCutoff_swap, gffCutoff_translate, gffCutoff_translate, gffCutoff_swap]

/-! ### 2. Reflected 1D Strip Maps `stripMap` and 2D Tile Maps `tileMap` -/

/-- Axis-1 reflected strip map moving `[0, 1/N] × [0, 1]` onto `[i/N, (i+1)/N] × [0, 1]`
with alternating orientation. -/
def stripMap (N i : ℕ) (ω : GFFSample) : GFFSample :=
  if i % 2 = 0 then gffTranslate ((i : ℝ) / (N : ℝ), 0) ω
  else gffTimeReflect (gffTranslate (((i : ℝ) + 1) / (N : ℝ), 0) ω)

/-- Reflection across the midpoint `x₁ = 1 / (2 * N)` of strip `0`. -/
def stripReflect0 (N : ℕ) (ω : GFFSample) : GFFSample :=
  gffTimeReflect (gffTranslate ((N : ℝ)⁻¹, 0) ω)

/-- 2D reflected tile map moving `[0, 1/N₁] × [0, 1/N₂]` onto tile `(i, j)`. -/
def tileMap (N₁ N₂ i j : ℕ) (ω : GFFSample) : GFFSample :=
  stripMap N₁ i (gffSwap (stripMap N₂ j (gffSwap ω)))

theorem measurable_stripMap (N i : ℕ) : Measurable (stripMap N i) := by
  unfold stripMap; split_ifs
  · exact measurable_gffTranslate _
  · exact measurable_gffTimeReflect.comp (measurable_gffTranslate _)

theorem measurable_stripReflect0 (N : ℕ) : Measurable (stripReflect0 N) :=
  measurable_gffTimeReflect.comp (measurable_gffTranslate _)

theorem measurable_tileMap (N₁ N₂ i j : ℕ) : Measurable (tileMap N₁ N₂ i j) :=
  (measurable_stripMap N₁ i).comp (measurable_gffSwap.comp ((measurable_stripMap N₂ j).comp measurable_gffSwap))

theorem gffCutoff_stripMap (K N r : ℕ) (z : GFFSample) (y : ℝ × ℝ) :
    gffCutoff K (stripMap N r z) y =
      if r % 2 = 0 then gffCutoff K z (y.1 + (r : ℝ) / (N : ℝ), y.2)
      else gffCutoff K z (1 - y.1 + ((r : ℝ) + 1) / (N : ℝ), y.2) := by
  unfold stripMap; split_ifs
  · rw [gffCutoff_translate]; simp
  · rw [gffCutoff_timeReflect, gffCutoff_translate]; unfold timeReflect; simp

theorem stripMap_mod {N : ℕ} (hNpos : 1 ≤ N) (hNeven : N % 2 = 0) (i : ℕ) (ω : GFFSample) :
    stripMap N (i % N) ω = stripMap N i ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpar : (i % N) % 2 = i % 2 := Nat.mod_mod_of_dvd i (Nat.dvd_of_mod_eq_zero hNeven)
  have hdiv : (i : ℝ) = (N : ℝ) * (i / N : ℕ) + (i % N : ℕ) := by exact_mod_cast (Nat.div_add_mod i N).symm
  have hqN : (((i / N : ℕ) : ℤ) : ℝ) = ((i / N : ℕ) : ℝ) := Int.cast_natCast _
  unfold stripMap; rw [hpar]; split_ifs
  · rw [show (i : ℝ) / (N : ℝ) = ((i % N : ℕ) : ℝ) / (N : ℝ) + (((i / N : ℕ) : ℤ) : ℝ) by
        rw [hqN, hdiv]; field_simp [hN0]; ring,
      gffTranslate_add_int1]
  · rw [show ((i : ℝ) + 1) / (N : ℝ) = (((i % N : ℕ) : ℝ) + 1) / (N : ℝ) + (((i / N : ℕ) : ℤ) : ℝ) by
        rw [hqN, hdiv]; field_simp [hN0]; ring,
      gffTranslate_add_int1]

theorem stripMap_timeReflect {N : ℕ} (hNpos : 1 ≤ N) (hNeven : N % 2 = 0) {i : ℕ} (hi : i < N) (ω : GFFSample) :
    stripMap N i (gffTimeReflect ω) = stripMap N (N - 1 - i) ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((N - 1 - i : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℝ) := by
    have : N - 1 - i + i + 1 = N := by omega
    have h' : ((N - 1 - i : ℕ) : ℝ) + (i : ℝ) + 1 = (N : ℝ) := by exact_mod_cast this
    linarith
  unfold stripMap
  by_cases hp : i % 2 = 0
  · have hp' : (N - 1 - i) % 2 ≠ 0 := by omega
    rw [if_pos hp, if_neg hp', gffTranslate_timeReflect]
    congr 1
    rw [show (((N - 1 - i : ℕ) : ℝ) + 1) / (N : ℝ) = -((i : ℝ) / (N : ℝ)) + ((1 : ℤ) : ℝ) by
        rw [hcast]; push_cast; field_simp [hN0]; ring,
      gffTranslate_add_int1]
  · have hp' : (N - 1 - i) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp', gffTranslate_timeReflect, gffTimeReflect_involutive]
    rw [show ((N - 1 - i : ℕ) : ℝ) / (N : ℝ) = -(((i : ℝ) + 1) / (N : ℝ)) + ((1 : ℤ) : ℝ) by
        rw [hcast]; push_cast; field_simp [hN0]; ring,
      gffTranslate_add_int1]

theorem stripMap_translate_even {N : ℕ} (hNpos : 1 ≤ N) {k : ℕ} (hk : k % 2 = 0) (i : ℕ) (ω : GFFSample) :
    stripMap N i (gffTranslate ((k : ℝ) / (N : ℝ), 0) ω) = stripMap N (i + k) ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpar : (i + k) % 2 = i % 2 := by omega
  unfold stripMap; rw [hpar]; split_ifs
  · rw [gffTranslate_add]; congr 1; refine Prod.ext ?_ (by ring); push_cast; field_simp [hN0]
  · rw [gffTranslate_add]; congr 2; refine Prod.ext ?_ (by ring); push_cast; field_simp [hN0]; ring

theorem stripReflect0_stripMap_translate_odd {N : ℕ} (hNpos : 1 ≤ N) {k : ℕ} (hk : k % 2 = 1) (i : ℕ) (ω : GFFSample) :
    stripReflect0 N (stripMap N i (gffTranslate ((k : ℝ) / (N : ℝ), 0) ω)) = stripMap N (i + k) ω := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold stripReflect0 stripMap
  by_cases hp : i % 2 = 0
  · have hp' : (i + k) % 2 ≠ 0 := by omega
    rw [if_pos hp, if_neg hp', gffTranslate_add, gffTranslate_add]
    congr 2; refine Prod.ext ?_ (by ring); push_cast; field_simp [hN0]; ring
  · have hp' : (i + k) % 2 = 0 := by omega
    rw [if_neg hp, if_pos hp', gffTranslate_timeReflect, gffTimeReflect_involutive, gffTranslate_add, gffTranslate_add]
    congr 1; refine Prod.ext ?_ (by ring); push_cast; field_simp [hN0]; ring

theorem tileMap_swap_comm (N₁ N₂ i j : ℕ) (ω : GFFSample) :
    gffSwap (tileMap N₁ N₂ i j ω) = tileMap N₂ N₁ j i (gffSwap ω) := by
  unfold tileMap
  refine gffSample_ext_of_gffCutoff fun K x => ?_
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp only [gffCutoff_swap, gffCutoff_stripMap, hi, hj, ↓reduceIte]

theorem tileMap_stripMapX (N₁ N₂ i j : ℕ) (ω : GFFSample) :
    tileMap N₁ N₂ i j ω = tileMap N₁ N₂ 0 j (stripMap N₁ i ω) := by
  unfold tileMap
  refine gffSample_ext_of_gffCutoff fun K x => ?_
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp only [gffCutoff_stripMap, gffCutoff_swap, hi, hj, Nat.zero_mod, ↓reduceIte,
      Nat.cast_zero, zero_div, add_zero]

/-! ### 3. Modular Arithmetic Helper and Heterogeneous 1D Chessboard Inequality -/

private lemma mod_sub_add_mod {N : ℕ} (hN : 0 < N) (k j : ℕ) (hj : j < N) :
    ((k + j) % N + N - k % N) % N = j := by
  have hkN := Nat.mod_lt k hN
  have h1 : (k + j) % N = (k % N + j) % N := by rw [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [h1]
  by_cases hlt : k % N + j < N
  · rw [Nat.mod_eq_of_lt hlt, show k % N + j + N - k % N = j + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · rw [show (k % N + j) % N = k % N + j - N by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
      show k % N + j - N + N - k % N = j by omega, Nat.mod_eq_of_lt hj]

private lemma mod_add_sub_cancel {N : ℕ} (hN : 0 < N) (k i : ℕ) (hi : i < N) :
    (k + (i + N - k % N) % N) % N = i := by
  have hkN := Nat.mod_lt k hN
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show k % N + (i + N - k % N) = i + N by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hi]

private lemma dw_chessboard_1d_normalized (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {h : ℕ} (hh : 1 ≤ h) (H : Fin (2 * h) → GFFSample → ℝ) {B : ℝ} (_hB : 0 ≤ B)
    (_hH_m : ∀ a, Measurable (H a))
    (hH_nn : ∀ a ω, 0 ≤ H a ω)
    (hH_bd : ∀ a ω, H a ω ≤ B)
    (hH_pos : ∀ a (j : Fin h), InPosTimeL2Closure m hm (fun ω => H a (stripMap (2 * h) j.1 ω)))
    (hH_posR : ∀ a (j : Fin h), InPosTimeL2Closure m hm (fun ω => H a (stripReflect0 (2 * h) (stripMap (2 * h) j.1 ω))))
    (hnorm : ∀ a : Fin (2 * h),
      ∫ ω, ∏ i : Fin (2 * h), H a (stripMap (2 * h) i.1 ω) ∂dwMeasure m hm lam hlam b c = 1) :
    ∀ f : Fin (2 * h) → Fin (2 * h),
      ∫ ω, ∏ i : Fin (2 * h), H (f i) (stripMap (2 * h) i.1 ω) ∂dwMeasure m hm lam hlam b c ≤ 1 := by
  let N := 2 * h
  have hNpos : 1 ≤ N := by omega
  have hN0 : 0 < N := by omega
  have hNeven : N % 2 = 0 := by omega
  let μ := dwMeasure m hm lam hlam b c
  let V : (Fin N → Fin N) → ℝ := fun f => ∫ ω, ∏ i : Fin N, H (f i) (stripMap N i.1 ω) ∂μ
  have hV_nn : ∀ f, 0 ≤ V f := fun f =>
    integral_nonneg fun ω => Finset.prod_nonneg fun i _ => hH_nn (f i) _
  -- Reflection step across any boundary `k : ℕ`: `V(f)² ≤ V(f_R) * V(f_L)`
  have hreflect : ∀ (f : Fin N → Fin N) (k : ℕ),
      let idx : ℕ → Fin N := fun r => ⟨r % N, Nat.mod_lt r hN0⟩
      let fR : Fin N → Fin N := fun i =>
        let d := (i.1 + N - k % N) % N
        if d < h then f (idx (k + d)) else f (idx (k + (N - 1 - d)))
      let fL : Fin N → Fin N := fun i =>
        let d := (i.1 + N - k % N) % N
        if d < h then f (idx (k + (N - 1 - d))) else f (idx (k + d))
      (V f) ^ 2 ≤ V fR * V fL := fun f k => by
    intro idx fR fL
    let τ : GFFSample → GFFSample := gffTranslate ((k : ℝ) / (N : ℝ), 0)
    have hτ_mp : MeasurePreserving τ μ μ := measurePreserving_gffTranslate_dw m hm hlam b c _
    let τe : GFFSample ≃ᵐ GFFSample := gffTranslateEquiv ((k : ℝ) / (N : ℝ), 0)
    let oddFlag : Bool := decide (k % 2 = 1)
    let wrap : GFFSample → GFFSample := fun z => if oddFlag then stripReflect0 N z else z
    let F : GFFSample → ℝ := fun z => ∏ j : Fin h, H (f (idx (k + j.1))) (wrap (stripMap N j.1 z))
    let G : GFFSample → ℝ := fun z => ∏ j : Fin h, H (f (idx (k + (N - 1 - j.1)))) (wrap (stripMap N j.1 z))
    have hF_in : InPosTimeL2Closure m hm F := by
      refine inPosTimeL2Closure_finset_prod_bdd m hm Finset.univ _ (fun _ => B) (fun j _ => ?_) (fun j _ ω => ?_)
      · dsimp only [wrap]; split_ifs
        · exact hH_posR _ j
        · exact hH_pos _ j
      · rw [abs_of_nonneg (hH_nn _ _)]; exact hH_bd _ _
    have hG_in : InPosTimeL2Closure m hm G := by
      refine inPosTimeL2Closure_finset_prod_bdd m hm Finset.univ _ (fun _ => B) (fun j _ => ?_) (fun j _ ω => ?_)
      · dsimp only [wrap]; split_ifs
        · exact hH_posR _ j
        · exact hH_pos _ j
      · rw [abs_of_nonneg (hH_nn _ _)]; exact hH_bd _ _
    have hF_bd : ∀ ω, |F ω| ≤ B ^ h := fun ω => by
      dsimp only [F]; rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => hH_nn _ _)]
      exact (Finset.prod_le_prod (fun _ _ => hH_nn _ _) (fun _ _ => hH_bd _ _)).trans_eq (by simp)
    have hG_bd : ∀ ω, |G ω| ≤ B ^ h := fun ω => by
      dsimp only [G]; rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => hH_nn _ _)]
      exact (Finset.prod_le_prod (fun _ _ => hH_nn _ _) (fun _ _ => hH_bd _ _)).trans_eq (by simp)
    have hcs := dw_os_cauchy_schwarz_bdd m hm hlam b c hG_in hF_in hG_bd hF_bd
    have hstep_pos : ∀ (j : Fin h) (ω : GFFSample),
        wrap (stripMap N j.1 (τ ω)) = stripMap N (k + j.1) ω := fun j ω => by
      dsimp only [wrap, oddFlag, τ]; by_cases hko : k % 2 = 1
      · simp only [hko, decide_true, ↓reduceIte]
        rw [stripReflect0_stripMap_translate_odd hNpos hko, add_comm]
      · have hke : k % 2 = 0 := by omega
        simp only [hko, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [stripMap_translate_even hNpos hke, add_comm]
    have hstep_neg : ∀ (j : Fin h) (ω : GFFSample),
        wrap (stripMap N j.1 (gffTimeReflect (τ ω))) = stripMap N (k + (N - 1 - j.1)) ω := fun j ω => by
      have hjN : j.1 < N := by omega
      rw [stripMap_timeReflect hNpos hNeven hjN]
      dsimp only [wrap, oddFlag, τ]; by_cases hko : k % 2 = 1
      · simp only [hko, decide_true, ↓reduceIte]
        rw [stripReflect0_stripMap_translate_odd hNpos hko, add_comm]
      · have hke : k % 2 = 0 := by omega
        simp only [hko, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [stripMap_translate_even hNpos hke, add_comm]
    have hprod_split : ∀ (g : Fin N → Fin N) (ω : GFFSample),
        (∏ j : Fin h, H (g (idx (k + (N - 1 - j.1)))) (stripMap N (k + (N - 1 - j.1)) ω)) *
        (∏ j : Fin h, H (g (idx (k + j.1))) (stripMap N (k + j.1) ω)) =
        ∏ i : Fin N, H (g i) (stripMap N i.1 ω) := fun g ω => by
      rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun i => (i.1 + N - k % N) % N < h)]
      congr 1
      · refine Finset.prod_nbij (fun j : Fin h => idx (k + j.1))
          (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, idx]; rw [mod_sub_add_mod hN0 k j.1 (by omega)]; exact j.2)
          (fun a _ b _ hab => by
            have h1 := congrArg (fun x : Fin N => (x.1 + N - k % N) % N) hab
            dsimp only [idx] at h1
            rw [mod_sub_add_mod hN0 k a.1 (by omega), mod_sub_add_mod hN0 k b.1 (by omega)] at h1
            exact Fin.ext h1)
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨(i.1 + N - k % N) % N, hi⟩, Finset.mem_univ _, Fin.ext (mod_add_sub_cancel hN0 k i.1 i.2)⟩)
          (fun j _ => by rw [stripMap_mod hNpos hNeven])
      · refine Finset.prod_nbij (fun j : Fin h => idx (k + (N - 1 - j.1)))
          (fun j _ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, idx]
            rw [mod_sub_add_mod hN0 k (N - 1 - j.1) (by omega)]; omega)
          (fun a _ b _ hab => by
            have h1 := congrArg (fun x : Fin N => (x.1 + N - k % N) % N) hab
            dsimp only [idx] at h1
            rw [mod_sub_add_mod hN0 k (N - 1 - a.1) (by omega), mod_sub_add_mod hN0 k (N - 1 - b.1) (by omega)] at h1
            exact Fin.ext (by omega))
          (fun i hi => by
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            have hdlt : (i.1 + N - k % N) % N < N := Nat.mod_lt _ hN0
            refine ⟨⟨N - 1 - (i.1 + N - k % N) % N, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp only [idx]; rw [show N - 1 - (N - 1 - (i.1 + N - k % N) % N) = (i.1 + N - k % N) % N by omega]
            exact mod_add_sub_cancel hN0 k i.1 i.2)
          (fun j _ => by rw [stripMap_mod hNpos hNeven])
    have hGF : ∫ z, G (gffTimeReflect z) * F z ∂μ = V f := by
      rw [← hτ_mp.integral_comp' (f := τe) (fun z => G (gffTimeReflect z) * F z)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change (∏ j : Fin h, H (f (idx (k + (N - 1 - j.1)))) (wrap (stripMap N j.1 (gffTimeReflect (τ ω))))) *
          (∏ j : Fin h, H (f (idx (k + j.1))) (wrap (stripMap N j.1 (τ ω)))) = _
      simp_rw [hstep_neg, hstep_pos]; exact hprod_split f ω
    have hFF : ∫ z, F (gffTimeReflect z) * F z ∂μ = V fR := by
      rw [← hτ_mp.integral_comp' (f := τe) (fun z => F (gffTimeReflect z) * F z)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change (∏ j : Fin h, H (f (idx (k + j.1))) (wrap (stripMap N j.1 (gffTimeReflect (τ ω))))) *
          (∏ j : Fin h, H (f (idx (k + j.1))) (wrap (stripMap N j.1 (τ ω)))) = _
      simp_rw [hstep_neg, hstep_pos]; rw [← hprod_split fR ω]; congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [fR, idx]; rw [mod_sub_add_mod hN0 k (N - 1 - j.1) (by omega), if_neg (by omega),
          show N - 1 - (N - 1 - j.1) = j.1 by omega]
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [fR, idx]; rw [mod_sub_add_mod hN0 k j.1 (by omega), if_pos j.2]
    have hGG : ∫ z, G (gffTimeReflect z) * G z ∂μ = V fL := by
      rw [← hτ_mp.integral_comp' (f := τe) (fun z => G (gffTimeReflect z) * G z)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      change (∏ j : Fin h, H (f (idx (k + (N - 1 - j.1)))) (wrap (stripMap N j.1 (gffTimeReflect (τ ω))))) *
          (∏ j : Fin h, H (f (idx (k + (N - 1 - j.1)))) (wrap (stripMap N j.1 (τ ω)))) = _
      simp_rw [hstep_neg, hstep_pos]; rw [← hprod_split fL ω]; congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [fL, idx]; rw [mod_sub_add_mod hN0 k (N - 1 - j.1) (by omega), if_neg (by omega)]
      · refine Finset.prod_congr rfl fun j _ => ?_
        dsimp only [fL, idx]; rw [mod_sub_add_mod hN0 k j.1 (by omega), if_pos j.2]
    rw [hGF, hGG, hFF, mul_comm] at hcs; exact hcs
  -- Maximize `V` over `Fin N → Fin N` with longest-constant-run tie-breaking
  classical
  have hne : (Finset.univ : Finset (Fin N → Fin N)).Nonempty := ⟨fun _ => ⟨0, hN0⟩, Finset.mem_univ _⟩
  obtain ⟨f_any, _, hf_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N → Fin N)) V hne
  let M : ℝ := V f_any
  have hle_M : ∀ f, V f ≤ M := fun f => hf_max f (Finset.mem_univ f)
  suffices hM1 : M ≤ 1 from fun f => (hle_M f).trans hM1
  by_contra hMgt; push Not at hMgt
  have hMpos : 0 < M := by linarith
  let S_max : Finset (Fin N → Fin N) := Finset.univ.filter fun f => V f = M
  have hS_ne : S_max.Nonempty := ⟨f_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let hasRun (f : Fin N → Fin N) (r : ℕ) : Prop :=
    r ≤ N ∧ ∃ k : Fin N, ∀ j < r, f ⟨(k.1 + j) % N, Nat.mod_lt _ hN0⟩ = f k
  have hrun1 : ∀ f : Fin N → Fin N, 1 ∈ (Finset.range (N + 1)).filter fun r => hasRun f r := fun f =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ⟨0, hN0⟩, fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simp⟩
  let runLen (f : Fin N → Fin N) : ℕ :=
    ((Finset.range (N + 1)).filter fun r => hasRun f r).max' ⟨1, hrun1 f⟩
  obtain ⟨f₀, hf₀_mem, hf₀_max⟩ := Finset.exists_max_image S_max runLen hS_ne
  have hf₀_V : V f₀ = M := (Finset.mem_filter.mp hf₀_mem).2
  set r := runLen f₀
  have hr_mem : r ∈ (Finset.range (N + 1)).filter fun s => hasRun f₀ s := Finset.max'_mem _ _
  have hr_ge1 : 1 ≤ r := Finset.le_max' _ 1 (hrun1 f₀)
  obtain ⟨hr_leN, k, hk_run⟩ := (Finset.mem_filter.mp hr_mem).2
  have hcs := hreflect f₀ k.1
  dsimp only at hcs
  set fR : Fin N → Fin N := fun i =>
    let d := (i.1 + N - k.1 % N) % N
    if d < h then f₀ ⟨(k.1 + d) % N, Nat.mod_lt _ hN0⟩
    else f₀ ⟨(k.1 + (N - 1 - d)) % N, Nat.mod_lt _ hN0⟩
  set fL : Fin N → Fin N := fun i =>
    let d := (i.1 + N - k.1 % N) % N
    if d < h then f₀ ⟨(k.1 + (N - 1 - d)) % N, Nat.mod_lt _ hN0⟩
    else f₀ ⟨(k.1 + d) % N, Nat.mod_lt _ hN0⟩
  rw [hf₀_V] at hcs
  by_cases hrh : h ≤ r
  · have hfR_const : ∀ i : Fin N, fR i = f₀ k := fun i => by
      dsimp only [fR]; set d := (i.1 + N - k.1 % N) % N
      have hdlt : d < N := Nat.mod_lt _ hN0
      split_ifs with hlt
      · exact hk_run d (lt_of_lt_of_le hlt hrh)
      · exact hk_run (N - 1 - d) (by omega)
    have hVfR : V fR = 1 := by dsimp only [V]; simp_rw [hfR_const]; exact hnorm (f₀ k)
    rw [hVfR, one_mul] at hcs; have := hle_M fL; nlinarith
  · push Not at hrh
    have hVfR_eq : V fR = M := by
      have h1 := hle_M fR; have h2 := hle_M fL; have h3 := hV_nn fR; have h4 := hV_nn fL
      nlinarith
    have hfR_in : fR ∈ S_max := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hVfR_eq⟩
    have h2r_run : hasRun fR (2 * r) := by
      refine ⟨by omega, ⟨(k.1 + (N - r)) % N, Nat.mod_lt _ hN0⟩, fun j hj => ?_⟩
      have hbase : fR ⟨(k.1 + (N - r)) % N, Nat.mod_lt _ hN0⟩ = f₀ k := by
        dsimp only [fR]; rw [mod_sub_add_mod hN0 k.1 (N - r) (by omega), if_neg (by omega)]
        exact hk_run (N - 1 - (N - r)) (by omega)
      rw [hbase]; dsimp only [fR]
      have hmod1 : (((k.1 + (N - r)) % N + j) % N) = (k.1 + (N - r + j) % N) % N := by
        rw [Nat.mod_add_mod, add_assoc, Nat.add_mod_mod]
      have hmod2 : ((((k.1 + (N - r)) % N + j) % N) + N - k.1 % N) % N = (N - r + j) % N := by
        rw [hmod1, mod_sub_add_mod hN0 k.1 ((N - r + j) % N) (Nat.mod_lt _ hN0)]
      simp only [hmod2]
      by_cases hjr : j < r
      · simp only [Nat.mod_eq_of_lt (by omega : N - r + j < N),
          show ¬ (N - r + j < h) by omega, ↓reduceIte]
        exact hk_run (N - 1 - (N - r + j)) (by omega)
      · have hmod3 : (N - r + j) % N = j - r := by
          rw [show N - r + j = (j - r) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod3, show j - r < h by omega, ↓reduceIte]
        exact hk_run (j - r) (by omega)
    have h2r_le : 2 * r ≤ runLen fR :=
      Finset.le_max' _ (2 * r) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2r_run⟩)
    have hle_r := hf₀_max fR hfR_in
    omega

/-- **Heterogeneous 1D Chessboard Inequality for Continuum Double-Well `φ⁴₂`:**
for any even `N = 2 * h` (`h ≥ 1`) and bounded nonnegative strip observables
`H : Fin N → GFFSample → ℝ`,
`(∫ ∏_i H_i (θ_i ω) dμ)^N ≤ ∏_a ∫ ∏_i H_a (θ_i ω) dμ`. -/
theorem dw_chessboard_1d_hetero (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (b c : ℝ)
    {h : ℕ} (hh : 1 ≤ h) (H : Fin (2 * h) → GFFSample → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH_m : ∀ a, Measurable (H a))
    (hH_nn : ∀ a ω, 0 ≤ H a ω)
    (hH_bd : ∀ a ω, H a ω ≤ B)
    (hH_pos : ∀ a (j : Fin h), InPosTimeL2Closure m hm (fun ω => H a (stripMap (2 * h) j.1 ω)))
    (hH_posR : ∀ a (j : Fin h), InPosTimeL2Closure m hm (fun ω => H a (stripReflect0 (2 * h) (stripMap (2 * h) j.1 ω)))) :
    (∫ ω, ∏ i : Fin (2 * h), H i (stripMap (2 * h) i.1 ω) ∂dwMeasure m hm lam hlam b c) ^ (2 * h) ≤
      ∏ a : Fin (2 * h), ∫ ω, ∏ i : Fin (2 * h), H a (stripMap (2 * h) i.1 ω) ∂dwMeasure m hm lam hlam b c := by
  let N := 2 * h
  have hNpos : 0 < N := by omega
  let μ := dwMeasure m hm lam hlam b c
  have hstep : ∀ ε : ℝ, 0 < ε →
      (∫ ω, ∏ i : Fin N, H i (stripMap N i.1 ω) ∂μ) ^ N ≤
        ∏ a : Fin N, ∫ ω, ∏ i : Fin N, (H a (stripMap N i.1 ω) + ε) ∂μ := fun ε hε => by
    let Hε : Fin N → GFFSample → ℝ := fun a ω => H a ω + ε
    let Eε : Fin N → ℝ := fun a => ∫ ω, ∏ i : Fin N, Hε a (stripMap N i.1 ω) ∂μ
    have hEε_pos : ∀ a, 0 < Eε a := fun a => by
      have hint : Integrable (fun ω => ∏ i : Fin N, Hε a (stripMap N i.1 ω)) μ :=
        (integrable_const ((B + ε) ^ N)).mono'
          (Finset.measurable_prod _ fun i _ => ((hH_m a).comp (measurable_stripMap N i.1)).add measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => by dsimp [Hε]; linarith [hH_nn a (stripMap N i.1 ω)])]
            exact (Finset.prod_le_prod (g := fun _ : Fin N => B + ε)
              (fun i _ => by dsimp only [Hε]; linarith [hH_nn a (stripMap N i.1 ω)])
              (fun i _ => by dsimp only [Hε]; linarith [hH_bd a (stripMap N i.1 ω)])).trans_eq (by simp [N]))
      have hge : ε ^ N ≤ Eε a := by
        calc ε ^ N = ∫ _ω, ε ^ N ∂μ := by simp
          _ ≤ ∫ ω, ∏ i : Fin N, Hε a (stripMap N i.1 ω) ∂μ :=
              integral_mono (integrable_const _) hint fun ω =>
                (by simp : ε ^ N = ∏ _i : Fin N, ε).trans_le
                  (Finset.prod_le_prod (fun _ _ => hε.le) fun i _ => by dsimp [Hε]; linarith [hH_nn a (stripMap N i.1 ω)])
      exact lt_of_lt_of_le (pow_pos hε N) hge
    let scale : Fin N → ℝ := fun a => (Eε a) ^ (-(1 / (N : ℝ)))
    have hscale_pos : ∀ a, 0 < scale a := fun a => Real.rpow_pos_of_pos (hEε_pos a) _
    let Htilde : Fin N → GFFSample → ℝ := fun a ω => scale a * Hε a ω
    have hsc_pow : ∀ a, (scale a) ^ N = (Eε a)⁻¹ := fun a => by
      dsimp only [scale]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hEε_pos a).le, neg_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hNpos.ne'),
        Real.rpow_neg_one]
    have hnorm : ∀ a, ∫ ω, ∏ i : Fin N, Htilde a (stripMap N i.1 ω) ∂μ = 1 := fun a => by
      have hfac : ∀ ω, (∏ i : Fin N, Htilde a (stripMap N i.1 ω)) = (scale a) ^ N * ∏ i : Fin N, Hε a (stripMap N i.1 ω) := fun ω => by
        dsimp only [Htilde]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hfac]; rw [integral_const_mul, hsc_pow a]; exact inv_mul_cancel₀ (hEε_pos a).ne'
    let Bmax : ℝ := (Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ scale) * (B + ε)
    have hBmax_nn : 0 ≤ Bmax := mul_nonneg (le_trans (hscale_pos ⟨0, hNpos⟩).le (Finset.le_sup' scale (Finset.mem_univ _))) (by linarith)
    have hle1 := dw_chessboard_1d_normalized m hm hlam b c hh Htilde hBmax_nn
      (fun a => measurable_const.mul ((hH_m a).add measurable_const))
      (fun a ω => mul_nonneg (hscale_pos a).le (by dsimp [Hε]; linarith [hH_nn a ω]))
      (fun a ω => mul_le_mul (Finset.le_sup' scale (Finset.mem_univ a)) (by dsimp [Hε]; linarith [hH_bd a ω])
        (by dsimp [Hε]; linarith [hH_nn a ω]) (le_trans (hscale_pos a).le (Finset.le_sup' scale (Finset.mem_univ a))))
      (fun a j => inPosTimeL2Closure_smul m hm (scale a)
        (inPosTimeL2Closure_add m hm (hH_pos a j) (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm ε))))
      (fun a j => inPosTimeL2Closure_smul m hm (scale a)
        (inPosTimeL2Closure_add m hm (hH_posR a j) (inPosTimeL2Closure_of_trig m hm (isPosTimeTrig_const m hm ε))))
      hnorm id
    have hfac_id : ∫ ω, ∏ i : Fin N, Htilde i (stripMap N i.1 ω) ∂μ =
        (∏ a : Fin N, scale a) * ∫ ω, ∏ i : Fin N, Hε i (stripMap N i.1 ω) ∂μ := by
      have : ∀ ω, (∏ i : Fin N, Htilde i (stripMap N i.1 ω)) = (∏ i : Fin N, scale i) * ∏ i : Fin N, Hε i (stripMap N i.1 ω) := fun ω => by
        dsimp only [Htilde]; exact Finset.prod_mul_distrib
      simp_rw [this]; exact integral_const_mul _ _
    dsimp only [id_eq] at hle1; rw [hfac_id] at hle1
    have hprod_pos : 0 < ∏ a : Fin N, Eε a := Finset.prod_pos fun a _ => hEε_pos a
    have hpow_le : (∫ ω, ∏ i : Fin N, Hε i (stripMap N i.1 ω) ∂μ) ^ N ≤ ∏ a : Fin N, Eε a := by
      have h1 := pow_le_pow_left₀ (mul_nonneg (Finset.prod_nonneg fun a _ => (hscale_pos a).le)
        (integral_nonneg fun ω => Finset.prod_nonneg fun i _ => by dsimp [Hε]; linarith [hH_nn i (stripMap N i.1 ω)])) hle1 N
      rw [mul_pow, ← Finset.prod_pow, one_pow] at h1
      simp_rw [hsc_pow] at h1; rw [Finset.prod_inv_distrib] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul, mul_one] at h2
    have hmono_int : ∫ ω, ∏ i : Fin N, H i (stripMap N i.1 ω) ∂μ ≤
        ∫ ω, ∏ i : Fin N, Hε i (stripMap N i.1 ω) ∂μ := by
      have hint0 : Integrable (fun ω => ∏ i : Fin N, H i (stripMap N i.1 ω)) μ :=
        (integrable_const (B ^ N)).mono'
          (Finset.measurable_prod _ fun i _ => (hH_m i).comp (measurable_stripMap N i.1)).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hH_nn i _)]
            exact (Finset.prod_le_prod (fun i _ => hH_nn i _) (fun i _ => hH_bd i _)).trans_eq (by simp [N]))
      have hintε : Integrable (fun ω => ∏ i : Fin N, Hε i (stripMap N i.1 ω)) μ :=
        (integrable_const ((B + ε) ^ N)).mono'
          (Finset.measurable_prod _ fun i _ => ((hH_m i).comp (measurable_stripMap N i.1)).add measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => by dsimp only [Hε]; linarith [hH_nn i (stripMap N i.1 ω)])]
            exact (Finset.prod_le_prod (g := fun _ : Fin N => B + ε)
              (fun i _ => by dsimp only [Hε]; linarith [hH_nn i (stripMap N i.1 ω)])
              (fun i _ => by dsimp only [Hε]; linarith [hH_bd i (stripMap N i.1 ω)])).trans_eq (by simp [N]))
      exact integral_mono hint0 hintε fun ω =>
        Finset.prod_le_prod (fun i _ => hH_nn i _) (fun i _ => by dsimp [Hε]; linarith)
    exact (pow_le_pow_left₀ (integral_nonneg fun ω => Finset.prod_nonneg fun i _ => hH_nn i _) hmono_int N).trans hpow_le
  have hlim_a : ∀ a : Fin N,
      Tendsto (fun n : ℕ => ∫ ω, ∏ i : Fin N, (H a (stripMap N i.1 ω) + ((n : ℝ) + 1)⁻¹) ∂μ)
        atTop (nhds (∫ ω, ∏ i : Fin N, H a (stripMap N i.1 ω) ∂μ)) := fun a => by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + 1) ^ N)
      (fun n => (Finset.measurable_prod _ fun i _ => ((hH_m a).comp (measurable_stripMap N i.1)).add measurable_const).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => by linarith [hH_nn a (stripMap N i.1 ω), show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])]
      exact (Finset.prod_le_prod (g := fun _ : Fin N => B + 1)
        (fun i _ => by linarith [hH_nn a (stripMap N i.1 ω), show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity])
        (fun i _ => by linarith [hH_bd a (stripMap N i.1 ω)])).trans_eq (by simp)
    · have hinv0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_finsetProd Finset.univ fun i _ => by
        simpa [add_zero] using (tendsto_const_nhds (x := H a (stripMap N i.1 ω))).add hinv0
  have hlim_prod : Tendsto (fun n : ℕ => ∏ a : Fin N, ∫ ω, ∏ i : Fin N, (H a (stripMap N i.1 ω) + ((n : ℝ) + 1)⁻¹) ∂μ)
      atTop (nhds (∏ a : Fin N, ∫ ω, ∏ i : Fin N, H a (stripMap N i.1 ω) ∂μ)) :=
    tendsto_finsetProd Finset.univ fun a _ => hlim_a a
  exact ge_of_tendsto hlim_prod (Eventually.of_forall fun n => hstep (((n : ℝ) + 1)⁻¹) (by positivity))

end

end SymmetryPhysics.QFT2D.Phi42D
