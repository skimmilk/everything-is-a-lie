/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointDistributionalCPT
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzFrechet
import Mathlib.Analysis.PSeries

/-!
# Smooth 4D Lattice Partition of Unity, Periodic-Box Basis Test Functions, and Lattice Summability

Constructs the smooth `ℤ⁴`-periodic partition of unity and companion cutoffs on `ℝ⁴`, together with
the periodic-box Fourier basis test functions `fourierBoxTestFn k m : TestFn4D` and their explicit
polynomial Schwartz seminorm bounds:

1. **1D and 4D Smooth Periodic Partition of Unity (`psi1D`, `eta1D`, `psi0_4D`, `eta0_4D`,
   `psiLat`, `etaLat`):**
   `supp(psi0_4D) ⊆ (-2, 2)⁴ ⊂ (-π, π)⁴`, `supp(eta0_4D) ⊆ (-3, 3)⁴ ⊂ (-π, π)⁴`,
   `etaLat k = 1` on `supp(psiLat k)`, and `∑'_k psiLat k x = 1` with finite local support.
2. **Periodic-Box Fourier Basis Test Functions (`fourierBoxTestFn`, `seminorm_fourierBoxTestFn_le`):**
   `φ_{k, m}(y) = η_k(y) · exp(i ⟨m, y - k⟩) ∈ TestFn4D` with explicit polynomial bound
   `C_{a, b} · (1 + ‖k‖)^a · (1 + ‖m‖)^b` on every Schwartz seminorm `(a, b)`.
3. **Lattice Inverse-Square Summability (`summable_fin_int_inv_sq`, `summable_configLat_inv_sq`):**
   Summability of `∏ i, ((1 + |v i|)^2)⁻¹` over `Fin D → ℤ` and `(Fin n → Lat4) × (Fin n → Lat4)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex

noncomputable section

/-- Integer 4D lattice index type `ℤ⁴`. -/
abbrev Lat4 := Fin 4 → ℤ

/-- Cast a 4D lattice point `k : Lat4` to `Momentum = Fin 4 → ℝ`. -/
def lat4ToMom (k : Lat4) : Momentum := fun μ => (k μ : ℝ)

lemma norm_lat4ToMom (k : Lat4) : ‖lat4ToMom k‖ = ‖k‖ := by
  have h1 : ∀ μ : Fin 4, ‖lat4ToMom k μ‖₊ = ‖k μ‖₊ := fun μ =>
    NNReal.eq (by simp [lat4ToMom, Real.norm_eq_abs, Int.norm_eq_abs])
  simp only [Pi.norm_def, h1]

/-! ### Section 1: 1D Smooth Periodic Partition of Unity and Companion Cutoff -/

private def bump1D (u : ℝ) : ℝ := Real.smoothTransition (2 - 4 * u ^ 2)

private lemma contDiff_bump1D : ContDiff ℝ (⊤ : ℕ∞) bump1D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private lemma bump1D_nonneg (u : ℝ) : 0 ≤ bump1D u := Real.smoothTransition.nonneg _

private lemma bump1D_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : bump1D u = 1 := by
  unfold bump1D
  have hsq : u ^ 2 ≤ 1 / 4 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
  exact Real.smoothTransition.one_of_one_le (by linarith)

private lemma bump1D_eq_zero {u : ℝ} (hu : 3 / 4 ≤ |u|) : bump1D u = 0 := by
  unfold bump1D
  have hsq : 9 / 16 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private def periodSum1D (t : ℝ) : ℝ := ∑' j : ℤ, bump1D (t - (j : ℝ))

private lemma bump1D_sub_eq_zero_of_not_mem {n : ℤ} {t : ℝ} (ht : |t - (n : ℝ)| < 1)
    {j : ℤ} (hj : j ∉ Finset.Icc (n - 2) (n + 2)) : bump1D (t - (j : ℝ)) = 0 := by
  refine bump1D_eq_zero ?_
  rw [Finset.mem_Icc] at hj
  have hcase : j < n - 2 ∨ n + 2 < j := by omega
  rcases hcase with hlt | hgt
  · have h1 : (j : ℝ) ≤ (n : ℝ) - 3 := by exact_mod_cast (by omega : j ≤ n - 3)
    have h2 : (n : ℝ) - 1 < t := by linarith [(abs_lt.mp ht).1]
    rw [abs_of_pos (by linarith)]; linarith
  · have h1 : (n : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ j)
    have h2 : t < (n : ℝ) + 1 := by linarith [(abs_lt.mp ht).2]
    rw [abs_of_neg (by linarith)]; linarith

private lemma periodSum1D_eq_finset {n : ℤ} {t : ℝ} (ht : |t - (n : ℝ)| < 1) :
    periodSum1D t = ∑ j ∈ Finset.Icc (n - 2) (n + 2), bump1D (t - (j : ℝ)) :=
  tsum_eq_sum fun _j hj => bump1D_sub_eq_zero_of_not_mem ht hj

private lemma contDiff_periodSum1D : ContDiff ℝ (⊤ : ℕ∞) periodSum1D := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let n : ℤ := ⌊t⌋
  have ht : |t - (n : ℝ)| < 1 := by
    have h1 : (n : ℝ) ≤ t := Int.floor_le t
    have h2 : t < (n : ℝ) + 1 := Int.lt_floor_add_one t
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hopen : IsOpen { u : ℝ | |u - (n : ℝ)| < 1 } :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hev : periodSum1D =ᶠ[𝓝 t] fun u => ∑ j ∈ Finset.Icc (n - 2) (n + 2), bump1D (u - (j : ℝ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds ht) fun u hu => periodSum1D_eq_finset hu
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun u : ℝ => ∑ j ∈ Finset.Icc (n - 2) (n + 2), bump1D (u - (j : ℝ))) t :=
    (ContDiff.sum fun _j _ => contDiff_bump1D.comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact hcd.congr_of_eventuallyEq hev

private lemma periodSum1D_ge_one (t : ℝ) : 1 ≤ periodSum1D t := by
  let n : ℤ := ⌊t⌋
  have ht : |t - (n : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  rw [periodSum1D_eq_finset ht]
  let j₀ : ℤ := ⌊t + 1 / 2⌋
  have hj₀_le : (j₀ : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
  have hj₀_lt : t + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (t + 1 / 2)
  have hj₀_diff : |t - (j₀ : ℝ)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hj₀_mem : j₀ ∈ Finset.Icc (n - 2) (n + 2) := by
    rw [Finset.mem_Icc]
    have h1 : (n : ℝ) - 2 ≤ (j₀ : ℝ) := by linarith [Int.floor_le t, (abs_le.mp hj₀_diff).2]
    have h2 : (j₀ : ℝ) ≤ (n : ℝ) + 2 := by linarith [Int.lt_floor_add_one t, (abs_le.mp hj₀_diff).1]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  calc (1 : ℝ) = bump1D (t - (j₀ : ℝ)) := (bump1D_eq_one hj₀_diff).symm
    _ ≤ ∑ j ∈ Finset.Icc (n - 2) (n + 2), bump1D (t - (j : ℝ)) :=
        Finset.single_le_sum (f := fun j : ℤ => bump1D (t - (j : ℝ)))
          (fun _ _ => bump1D_nonneg _) hj₀_mem

private lemma periodSum1D_sub_int (t : ℝ) (k : ℤ) : periodSum1D (t - (k : ℝ)) = periodSum1D t := by
  unfold periodSum1D
  let e : ℤ ≃ ℤ := Equiv.addRight k
  rw [← e.tsum_eq fun j : ℤ => bump1D (t - (j : ℝ))]
  congr 1; funext j; dsimp [e]; push_cast; ring_nf

/-- 1D smooth periodic partition-of-unity generator `ψ₁` supported inside `(-3/4, 3/4)`. -/
def psi1D (t : ℝ) : ℝ := bump1D t / periodSum1D t

lemma contDiff_psi1D : ContDiff ℝ (⊤ : ℕ∞) psi1D :=
  contDiff_bump1D.div contDiff_periodSum1D fun t => (lt_of_lt_of_le zero_lt_one (periodSum1D_ge_one t)).ne'

lemma psi1D_eq_zero {t : ℝ} (ht : 3 / 4 ≤ |t|) : psi1D t = 0 := by
  unfold psi1D; rw [bump1D_eq_zero ht, zero_div]

lemma psi1D_sub_eq_zero_of_not_mem {n : ℤ} {t : ℝ} (ht : |t - (n : ℝ)| < 1)
    {j : ℤ} (hj : j ∉ Finset.Icc (n - 2) (n + 2)) : psi1D (t - (j : ℝ)) = 0 := by
  unfold psi1D; rw [bump1D_sub_eq_zero_of_not_mem ht hj, zero_div]

lemma sum_psi1D_finset {n : ℤ} {t : ℝ} (ht : |t - (n : ℝ)| < 1) :
    ∑ j ∈ Finset.Icc (n - 2) (n + 2), psi1D (t - (j : ℝ)) = 1 := by
  have hrew : ∀ j : ℤ, psi1D (t - (j : ℝ)) = bump1D (t - (j : ℝ)) / periodSum1D t := fun j => by
    unfold psi1D; rw [periodSum1D_sub_int]
  simp_rw [hrew, ← Finset.sum_div, ← periodSum1D_eq_finset ht]
  exact div_self (lt_of_lt_of_le zero_lt_one (periodSum1D_ge_one t)).ne'

lemma tsum_psi1D (t : ℝ) : ∑' j : ℤ, psi1D (t - (j : ℝ)) = 1 := by
  let n : ℤ := ⌊t⌋
  have ht : |t - (n : ℝ)| < 1 := abs_lt.mpr ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
  rw [tsum_eq_sum (s := Finset.Icc (n - 2) (n + 2)) fun j hj => psi1D_sub_eq_zero_of_not_mem ht hj]
  exact sum_psi1D_finset ht

/-- 1D smooth companion cutoff `η₁`: equals `1` on `[-1, 1]` and vanishes outside `(-2, 2)`. -/
def eta1D (t : ℝ) : ℝ := Real.smoothTransition (4 - t ^ 2)

lemma contDiff_eta1D : ContDiff ℝ (⊤ : ℕ∞) eta1D :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (contDiff_id.pow 2))

lemma eta1D_eq_one {t : ℝ} (ht : |t| ≤ 1) : eta1D t = 1 := by
  unfold eta1D
  have hsq : t ^ 2 ≤ 1 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma eta1D_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : eta1D t = 0 := by
  unfold eta1D
  have hsq : 4 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma eta1D_mul_psi1D (t : ℝ) : eta1D t * psi1D t = psi1D t := by
  by_cases ht : |t| ≤ 1
  · rw [eta1D_eq_one ht, one_mul]
  · push Not at ht
    rw [psi1D_eq_zero (by linarith), mul_zero]

/-! ### Section 2: 4D Smooth Lattice Partition of Unity and Companion Cutoff -/

/-- 4D smooth partition-of-unity generator `ψ₀(x) = ∏_μ ψ₁(x_μ)`, supported in `(-3/4, 3/4)⁴ ⊂ (-2, 2)⁴`. -/
def psi0_4D (x : Momentum) : ℂ := ((∏ μ : Fin 4, psi1D (x μ) : ℝ) : ℂ)

/-- 4D smooth companion cutoff `η₀(x) = ∏_μ η₁(x_μ)`, equal to `1` on `[-1, 1]⁴` and supported in `(-2, 2)⁴ ⊂ (-3, 3)⁴`. -/
def eta0_4D (x : Momentum) : ℂ := ((∏ μ : Fin 4, eta1D (x μ) : ℝ) : ℂ)

/-- Shifted 4D lattice partition function `ψ_k(x) = ψ₀(x - k)`. -/
def psiLat (k : Lat4) (x : Momentum) : ℂ := psi0_4D (x - lat4ToMom k)

/-- Shifted 4D lattice companion cutoff `η_k(x) = η₀(x - k)`. -/
def etaLat (k : Lat4) (x : Momentum) : ℂ := eta0_4D (x - lat4ToMom k)

lemma contDiff_psi0_4D : ContDiff ℝ (⊤ : ℕ∞) psi0_4D := by
  have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => psi1D (x μ)) :=
    contDiff_psi1D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have heq : (fun x : Momentum => ∏ μ : Fin 4, psi1D (x μ)) =
      fun x => psi1D (x 0) * psi1D (x 1) * psi1D (x 2) * psi1D (x 3) := by
    funext x; rw [Fin.prod_univ_four]
  exact Complex.ofRealCLM.contDiff.comp (heq ▸ (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3))

lemma contDiff_eta0_4D : ContDiff ℝ (⊤ : ℕ∞) eta0_4D := by
  have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => eta1D (x μ)) :=
    contDiff_eta1D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
  have heq : (fun x : Momentum => ∏ μ : Fin 4, eta1D (x μ)) =
      fun x => eta1D (x 0) * eta1D (x 1) * eta1D (x 2) * eta1D (x 3) := by
    funext x; rw [Fin.prod_univ_four]
  exact Complex.ofRealCLM.contDiff.comp (heq ▸ (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3))

lemma psi0_4D_eq_zero_of_norm_ge {x : Momentum} (hx : 3 / 4 ≤ ‖x‖) : psi0_4D x = 0 := by
  have hex : ∃ μ : Fin 4, 3 / 4 ≤ |x μ| := by
    by_contra hall; push Not at hall
    have hlt : ‖x‖ < 3 / 4 := (pi_norm_lt_iff (by norm_num)).mpr fun μ => by
      simpa [Real.norm_eq_abs] using hall μ
    linarith
  rcases hex with ⟨μ, hμ⟩
  unfold psi0_4D
  rw [Finset.prod_eq_zero (Finset.mem_univ μ) (psi1D_eq_zero hμ), Complex.ofReal_zero]

lemma eta0_4D_eq_zero_of_norm_ge {x : Momentum} (hx : 2 ≤ ‖x‖) : eta0_4D x = 0 := by
  have hex : ∃ μ : Fin 4, 2 ≤ |x μ| := by
    by_contra hall; push Not at hall
    have hlt : ‖x‖ < 2 := (pi_norm_lt_iff (by norm_num)).mpr fun μ => by
      simpa [Real.norm_eq_abs] using hall μ
    linarith
  rcases hex with ⟨μ, hμ⟩
  unfold eta0_4D
  rw [Finset.prod_eq_zero (Finset.mem_univ μ) (eta1D_eq_zero hμ), Complex.ofReal_zero]

lemma eta0_4D_eq_one_of_norm_le {x : Momentum} (hx : ‖x‖ ≤ 1) : eta0_4D x = 1 := by
  unfold eta0_4D
  have h1 : ∏ μ : Fin 4, eta1D (x μ) = 1 := Finset.prod_eq_one fun μ _ =>
    eta1D_eq_one (by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x μ).trans hx)
  rw [h1, Complex.ofReal_one]

lemma eta0_4D_mul_psi0_4D (x : Momentum) : eta0_4D x * psi0_4D x = psi0_4D x := by
  unfold eta0_4D psi0_4D
  rw [← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  simp_rw [eta1D_mul_psi1D]

lemma etaLat_mul_psiLat (k : Lat4) (x : Momentum) : etaLat k x * psiLat k x = psiLat k x :=
  eta0_4D_mul_psi0_4D (x - lat4ToMom k)

lemma hasCompactSupport_psi0_4D : HasCompactSupport psi0_4D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 1) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hx (psi0_4D_eq_zero_of_norm_ge (by linarith))

lemma hasCompactSupport_eta0_4D : HasCompactSupport eta0_4D :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 2) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt
    exact hx (eta0_4D_eq_zero_of_norm_ge hlt.le)

lemma psiLat_finite_sum (x : Momentum) :
    ∃ s : Finset Lat4, (∀ k ∉ s, psiLat k x = 0) ∧ ∑ k ∈ s, psiLat k x = 1 := by
  let n : Lat4 := fun μ => ⌊x μ⌋
  let I : Fin 4 → Finset ℤ := fun μ => Finset.Icc (n μ - 2) (n μ + 2)
  let s : Finset Lat4 := Fintype.piFinset I
  have hxt (μ : Fin 4) : |x μ - (n μ : ℝ)| < 1 :=
    abs_lt.mpr ⟨by linarith [Int.floor_le (x μ)], by linarith [Int.lt_floor_add_one (x μ)]⟩
  refine ⟨s, fun k hk => ?_, ?_⟩
  · have hex : ∃ μ : Fin 4, k μ ∉ I μ := by
      by_contra hall; push Not at hall
      exact hk (Fintype.mem_piFinset.mpr hall)
    rcases hex with ⟨μ, hμ⟩
    unfold psiLat psi0_4D
    have h0 : psi1D (x μ - (k μ : ℝ)) = 0 := psi1D_sub_eq_zero_of_not_mem (hxt μ) hμ
    rw [Finset.prod_eq_zero (Finset.mem_univ μ) h0, Complex.ofReal_zero]
  · unfold psiLat psi0_4D
    rw [← Complex.ofReal_sum]
    have hprod : ∑ k ∈ s, ∏ μ : Fin 4, psi1D ((x - lat4ToMom k) μ) =
        ∏ μ : Fin 4, ∑ j ∈ I μ, psi1D (x μ - (j : ℝ)) :=
      (Finset.prod_univ_sum (t := I) (f := fun μ j => psi1D (x μ - (j : ℝ)))).symm
    rw [hprod, Finset.prod_eq_one fun μ _ => sum_psi1D_finset (hxt μ), Complex.ofReal_one]

lemma hasSum_psiLat (x : Momentum) : HasSum (fun k : Lat4 => psiLat k x) 1 := by
  obtain ⟨s, hzero, hsum⟩ := psiLat_finite_sum x
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

/-! ### Section 3: Periodic-Box Fourier Basis Test Functions `fourierBoxTestFn` -/

private def eucDotMomCLM (m : Lat4) : Momentum →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ∑ μ : Fin 4, (m μ : ℝ) * v μ
      map_add' := fun u v => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }

private lemma opNorm_eucDotMomCLM_le (m : Lat4) : ‖eucDotMomCLM m‖ ≤ 4 * ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    change ‖∑ μ : Fin 4, (m μ : ℝ) * v μ‖ ≤ 4 * ‖m‖ * ‖v‖
    calc ‖∑ μ : Fin 4, (m μ : ℝ) * v μ‖
        ≤ ∑ μ : Fin 4, ‖(m μ : ℝ) * v μ‖ := norm_sum_le _ _
      _ ≤ ∑ _μ : Fin 4, (‖m‖ * ‖v‖) := Finset.sum_le_sum fun μ _ => by
          rw [norm_mul]
          have hm : ‖(m μ : ℝ)‖ ≤ ‖m‖ := by
            simpa [Real.norm_eq_abs, Int.norm_eq_abs] using norm_le_pi_norm m μ
          exact mul_le_mul hm (norm_le_pi_norm v μ) (norm_nonneg _) (norm_nonneg _)
      _ = 4 * ‖m‖ * ‖v‖ := by simp; ring

private lemma norm_iteratedFDeriv_planeWave_le (m : Lat4) (k : Lat4) (j : ℕ) (x : Momentum) :
    ‖iteratedFDeriv ℝ j (fun y : Momentum =>
      Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ))) x‖ ≤
      (4 * ‖m‖) ^ j := by
  let c : ℝ := eucDotMomCLM m (lat4ToMom k)
  let e : ℝ → ℂ := fun t => Complex.exp (I * ((t - c : ℝ) : ℂ))
  have he_diff : ContDiff ℝ (⊤ : ℕ∞) e :=
    Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)))
  have he_iter : ∀ r (t : ℝ), iteratedDeriv r e t = I ^ r * e t := by
    intro r; induction r with
    | zero => intro t; simp
    | succ r ih =>
      intro t
      have h1 : HasDerivAt (fun s : ℝ => I * ((s - c : ℝ) : ℂ)) I t := by
        simpa using (((hasDerivAt_id t).sub_const c).ofReal_comp.const_mul I)
      have hd : HasDerivAt e (I * e t) t := by simpa [e, mul_comm] using h1.cexp
      rw [iteratedDeriv_succ, show iteratedDeriv r e = fun s => I ^ r * e s from funext ih,
        (hd.const_mul (I ^ r)).deriv, pow_succ']; ring
  have hfn : (fun y : Momentum => Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ))) =
      e ∘ eucDotMomCLM m := funext fun y => by
    simp [e, c, map_sub]
  rw [hfn, (eucDotMomCLM m).iteratedFDeriv_comp_right
    (he_diff.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    he_iter j _, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    show ‖e (eucDotMomCLM m x)‖ = 1 by dsimp only [e]; rw [mul_comm I, Complex.norm_exp_ofReal_mul_I],
    one_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_eucDotMomCLM_le m) j

/-- Periodic-box Fourier basis function `φ_{k, m}(y) = η_k(y) · exp(i ∑_μ m_μ (y_μ - k_μ))`
as an element of `TestFn4D`. -/
def fourierBoxTestFn (k m : Lat4) : TestFn4D :=
  HasCompactSupport.toSchwartzMap
    (f := fun y : Momentum => etaLat k y * Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ)))
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (lat4ToMom k) 2) fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hlt; push Not at hlt
      exact hy (by simp [etaLat, eta0_4D_eq_zero_of_norm_ge hlt.le]))
    ((contDiff_eta0_4D.comp (contDiff_id.sub contDiff_const)).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((eucDotMomCLM m).contDiff.comp (contDiff_id.sub contDiff_const))))))

lemma fourierBoxTestFn_apply (k m : Lat4) (y : Momentum) :
    fourierBoxTestFn k m y =
      etaLat k y * Complex.exp (I * ((∑ μ : Fin 4, (m μ : ℝ) * (y μ - (k μ : ℝ)) : ℝ) : ℂ)) := rfl

/-- Explicit polynomial-in-`(1 + ‖k‖)(1 + ‖m‖)` Schwartz seminorm bound for `fourierBoxTestFn k m`. -/
theorem seminorm_fourierBoxTestFn_le (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k m : Lat4,
      SchwartzMap.seminorm ℂ a b (fourierBoxTestFn k m) ≤
        C * (1 + ‖k‖) ^ a * (1 + ‖m‖) ^ b := by
  have hη_bd (i : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Momentum, ‖iteratedFDeriv ℝ i eta0_4D x‖ ≤ B := by
    have hcont : Continuous fun x : Momentum => ‖iteratedFDeriv ℝ i eta0_4D x‖ :=
      (contDiff_eta0_4D.continuous_iteratedFDeriv (m := i) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport
      ((hasCompactSupport_eta0_4D.iteratedFDeriv i).norm)
    exact ⟨‖iteratedFDeriv ℝ i eta0_4D x₀‖, norm_nonneg _, hx₀⟩
  choose B hB_nn hB using hη_bd
  let C : ℝ := (2 : ℝ) ^ a * ∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * B i * (4 : ℝ) ^ (b - i)
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (by positivity))
  refine ⟨C, hC_nn, fun k m => ?_⟩
  refine SchwartzMap.seminorm_le_bound ℂ a b _ (by positivity) fun x => ?_
  by_cases hx : 2 < ‖x - lat4ToMom k‖
  · have hopen : IsOpen { y : Momentum | 2 < ‖y - lat4ToMom k‖ } :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hev : (⇑(fourierBoxTestFn k m) : Momentum → ℂ) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => by
        change etaLat k y * _ = 0
        rw [etaLat, eta0_4D_eq_zero_of_norm_ge hy.le, zero_mul]
    rw [(hev.iteratedFDeriv ℝ b).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  · push Not at hx
    have hnx : ‖x‖ ≤ 2 * (1 + ‖k‖) := by
      have htri : ‖x‖ ≤ ‖x - lat4ToMom k‖ + ‖lat4ToMom k‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - lat4ToMom k) (lat4ToMom k)
      rw [norm_lat4ToMom] at htri
      have hk_nn : 0 ≤ ‖k‖ := norm_nonneg k
      linarith
    have hpow_x : ‖x‖ ^ a ≤ (2 : ℝ) ^ a * (1 + ‖k‖) ^ a :=
      (pow_le_pow_left₀ (norm_nonneg x) hnx a).trans_eq (mul_pow 2 (1 + ‖k‖) a)
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := b) (N := (⊤ : ℕ∞))
      (f := fun y : Momentum => etaLat k y)
      (g := fun y : Momentum => Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ)))
      (contDiff_eta0_4D.comp (contDiff_id.sub (contDiff_const (c := lat4ToMom k))))
      (Complex.contDiff_exp.comp ((contDiff_const (c := I)).mul (Complex.ofRealCLM.contDiff.comp
        ((eucDotMomCLM m).contDiff.comp (contDiff_id.sub (contDiff_const (c := lat4ToMom k)))))))
      x (WithTop.coe_le_coe.mpr le_top)
    have hderiv_le : ‖iteratedFDeriv ℝ b (⇑(fourierBoxTestFn k m)) x‖ ≤
        (∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * B i * (4 : ℝ) ^ (b - i)) * (1 + ‖m‖) ^ b := by
      refine hleib.trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hη_shift : iteratedFDeriv ℝ i (fun y : Momentum => eta0_4D (y - lat4ToMom k)) x =
          iteratedFDeriv ℝ i eta0_4D (x - lat4ToMom k) := by
        simpa [sub_eq_add_neg] using iteratedFDeriv_comp_add_right (f := eta0_4D) i (-lat4ToMom k) x
      have h1 : ‖iteratedFDeriv ℝ i (fun y : Momentum => etaLat k y) x‖ ≤ B i := by
        change ‖iteratedFDeriv ℝ i (fun y : Momentum => eta0_4D (y - lat4ToMom k)) x‖ ≤ B i
        rw [hη_shift]; exact hB i (x - lat4ToMom k)
      have h2 : ‖iteratedFDeriv ℝ (b - i) (fun y : Momentum =>
          Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ))) x‖ ≤
          (4 : ℝ) ^ (b - i) * (1 + ‖m‖) ^ b := by
        refine (norm_iteratedFDeriv_planeWave_le m k (b - i) x).trans ?_
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (pow_le_pow_left₀ (norm_nonneg m) (by linarith : ‖m‖ ≤ 1 + ‖m‖) (b - i)).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg m]) (Nat.sub_le b i))
      calc (b.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => etaLat k y) x‖ *
            ‖iteratedFDeriv ℝ (b - i) (fun y => Complex.exp (I * ((eucDotMomCLM m (y - lat4ToMom k) : ℝ) : ℂ))) x‖
          ≤ (b.choose i : ℝ) * B i * ((4 : ℝ) ^ (b - i) * (1 + ‖m‖) ^ b) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
              (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
        _ = (b.choose i : ℝ) * B i * (4 : ℝ) ^ (b - i) * (1 + ‖m‖) ^ b := by ring
    calc ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (⇑(fourierBoxTestFn k m)) x‖
        ≤ ((2 : ℝ) ^ a * (1 + ‖k‖) ^ a) *
            ((∑ i ∈ Finset.range (b + 1), (b.choose i : ℝ) * B i * (4 : ℝ) ^ (b - i)) * (1 + ‖m‖) ^ b) :=
          mul_le_mul hpow_x hderiv_le (norm_nonneg _) (by positivity)
      _ = C * (1 + ‖k‖) ^ a * (1 + ‖m‖) ^ b := by dsimp only [C]; ring

/-! ### Section 4: Lattice Inverse-Square Summability -/

lemma summable_int_inv_one_add_sq : Summable (fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have h := (Real.summable_nat_pow_inv.mpr (show 1 < 2 by norm_num)).comp_injective Nat.succ_injective
    refine h.congr fun n => ?_
    simp [Nat.cast_succ, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · exact hnat.congr fun n => by
      simp [Int.cast_neg, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_prod_mul {ι ι' : Type*} {f : ι → ℝ} {g : ι' → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) :
    Summable (fun p : ι × ι' => f p.1 * g p.2) := by
  refine (summable_prod_of_nonneg (f := fun p : ι × ι' => f p.1 * g p.2)
    fun p => mul_nonneg (hf0 p.1) (hg0 p.2)).2 ⟨fun x => hg.mul_left (f x), ?_⟩
  have heq : (fun x : ι => ∑' y : ι', f x * g y) = fun x => f x * ∑' y : ι', g y :=
    funext fun x => tsum_mul_left
  rw [heq]
  exact hf.mul_right (∑' y : ι', g y)

lemma summable_fin_int_inv_sq (D : ℕ) :
    Summable (fun v : Fin D → ℤ => ∏ i : Fin D, ((1 + |(v i : ℝ)|) ^ 2)⁻¹) := by
  induction D with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ D ih =>
    let e : (ℤ × (Fin D → ℤ)) ≃ (Fin (D + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun j => v j.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun v => Fin.cons_self_tail v }
    have hnn1 : ∀ m : ℤ, 0 ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := fun _ => inv_nonneg.mpr (sq_nonneg _)
    have hnn2 : ∀ v : Fin D → ℤ, 0 ≤ ∏ j : Fin D, ((1 + |(v j : ℝ)|) ^ 2)⁻¹ := fun _ =>
      Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)
    have hprod : Summable (fun p : ℤ × (Fin D → ℤ) =>
        ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * ∏ j : Fin D, ((1 + |(p.2 j : ℝ)|) ^ 2)⁻¹) :=
      summable_prod_mul (f := fun m : ℤ => ((1 + |(m : ℝ)|) ^ 2)⁻¹)
        (g := fun v : Fin D → ℤ => ∏ j : Fin D, ((1 + |(v j : ℝ)|) ^ 2)⁻¹)
        summable_int_inv_one_add_sq ih hnn1 hnn2
    let F : (Fin (D + 1) → ℤ) → ℝ := fun v => ∏ i : Fin (D + 1), ((1 + |(v i : ℝ)|) ^ 2)⁻¹
    have hcomp : Summable (F ∘ e) := hprod.congr fun p => by
      have h1 : F (e p) = ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * ∏ j : Fin D, ((1 + |(p.2 j : ℝ)|) ^ 2)⁻¹ := by
        dsimp only [F]
        rw [Fin.prod_univ_succ]
        have h0 : e p 0 = p.1 := rfl
        have hs (j : Fin D) : e p j.succ = p.2 j := rfl
        simp only [h0, hs]
      exact h1.symm
    exact (Equiv.summable_iff e).mp hcomp

lemma summable_lat4_inv_sq :
    Summable (fun k : Lat4 => ∏ μ : Fin 4, ((1 + |(k μ : ℝ)|) ^ 2)⁻¹) :=
  summable_fin_int_inv_sq 4

lemma summable_configLat_inv_sq (n : ℕ) :
    Summable (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
      (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
      (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹)) := by
  let e1 : (Fin n → Lat4) ≃ (Fin (n * 4) → ℤ) :=
    { toFun := fun K i => K (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      invFun := fun v j μ => v (finProdFinEquiv (j, μ))
      left_inv := fun K => by funext j μ; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun v => by funext i; dsimp only; rw [Equiv.apply_symm_apply] }
  have hsingle : Summable (fun K : Fin n → Lat4 =>
      ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(K j μ : ℝ)|) ^ 2)⁻¹) :=
    e1.symm.summable_iff.mp ((summable_fin_int_inv_sq (n * 4)).congr fun v => by
      change ∏ i : Fin (n * 4), ((1 + |(v i : ℝ)|) ^ 2)⁻¹ =
        ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(e1.symm v j μ : ℝ)|) ^ 2)⁻¹
      calc ∏ i : Fin (n * 4), ((1 + |(v i : ℝ)|) ^ 2)⁻¹
          = ∏ p : Fin n × Fin 4, ((1 + |(v (finProdFinEquiv p) : ℝ)|) ^ 2)⁻¹ :=
            (Equiv.prod_comp finProdFinEquiv _).symm
        _ = ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(e1.symm v j μ : ℝ)|) ^ 2)⁻¹ :=
            Fintype.prod_prod_type _)
  have hnn : ∀ K : Fin n → Lat4, 0 ≤ ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(K j μ : ℝ)|) ^ 2)⁻¹ :=
    fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)
  exact summable_prod_mul
    (f := fun K : Fin n → Lat4 => ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(K j μ : ℝ)|) ^ 2)⁻¹)
    (g := fun K : Fin n → Lat4 => ∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(K j μ : ℝ)|) ^ 2)⁻¹)
    hsingle hsingle hnn hnn

lemma one_add_norm_lat4_le_prod (k : Lat4) :
    1 + ‖k‖ ≤ ∏ μ : Fin 4, (1 + |(k μ : ℝ)|) := by
  have hprod_ge1 : (1 : ℝ) ≤ ∏ μ : Fin 4, (1 + |(k μ : ℝ)|) :=
    Finset.one_le_prod fun μ _ => by linarith [abs_nonneg (k μ : ℝ)]
  have hle : ‖k‖ ≤ (∏ μ : Fin 4, (1 + |(k μ : ℝ)|)) - 1 := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun μ => ?_
    have hge : 1 + |(k μ : ℝ)| ≤ ∏ ν : Fin 4, (1 + |(k ν : ℝ)|) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun ν : Fin 4 => 1 + |(k ν : ℝ)|) (Finset.mem_univ μ)]
      exact le_mul_of_one_le_right (by linarith [abs_nonneg (k μ : ℝ)])
        (Finset.one_le_prod fun ν _ => by linarith [abs_nonneg (k ν : ℝ)])
    have hnorm : ‖k μ‖ = |(k μ : ℝ)| := by simp [Int.norm_eq_abs]
    linarith
  linarith

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
