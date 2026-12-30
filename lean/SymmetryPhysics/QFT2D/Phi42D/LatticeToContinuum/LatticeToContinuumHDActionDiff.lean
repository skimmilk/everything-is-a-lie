/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDActionCoeff

/-!
# Full `L²` Action Approximation Between Lattice and Continuum Cutoff Half-Dirichlet Actions

Bridges the exact-variance projected action `latHDActionProjVar` to the pulled-back continuum
cutoff action `L² * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj ... φ))` at fixed
UV cutoff `K`, then combines with `eventually_latDir_action_sub_projVar_L2_le` to prove:

1. `tendsto_latDir_projVar_sub_exact_L2`: for every fixed `K : ℕ`,
   `∫ (V_{r, K}^{var} - L² V_{D, K}^{HD}(η_r))² ∂μ_{D, r} → 0` as `r → ∞`.
2. `eventually_latDir_action_diff_L2_le`: for every `ε > 0`, there exists `K₀` such that for all
   `K ≥ K₀` and eventually all `r`,
   `∫ (V_r - L² V_{D, K}^{HD}(η_r))² ∂μ_{D, r} ≤ ε`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma abs_poly_diff_le {K : ℕ} (η : ↥(posBox2D K) → ℝ)
    (a4_r a4_c : (Fin 4 → ℤ × ℤ) → ℝ)
    (a2p_r a2p_c a2w_r a2w_c : (Fin 2 → ℤ × ℤ) → ℝ)
    (a0p2_r a0p2_c a0pw_r a0pw_c a0w2_r a0w2_c : ℝ) :
    let P := posBox2D K
    let I4 := Fintype.piFinset (fun _ : Fin 4 => P)
    let I2 := Fintype.piFinset (fun _ : Fin 2 => P)
    let ω := extendPosBox K η
    let S := 1 + ∑ k : ↥P, |η k|
    |((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * a4_r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2p_r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2w_r p) +
        3 * a0p2_r + 6 * a0pw_r + 3 * a0w2_r) -
      ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * a4_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2p_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2w_c p) +
        3 * a0p2_c + 6 * a0pw_c + 3 * a0w2_c)| ≤
      ((∑ p ∈ I4, |a4_r p - a4_c p|) + 6 * (∑ p ∈ I2, |a2p_r p - a2p_c p|) +
        6 * (∑ p ∈ I2, |a2w_r p - a2w_c p|) +
        3 * |a0p2_r - a0p2_c| + 6 * |a0pw_r - a0pw_c| + 3 * |a0w2_r - a0w2_c|) * S ^ 4 := by
  intro P I4 I2 ω S
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hω_le : ∀ k : ℤ × ℤ, |ω k| ≤ S := fun k => by
    dsimp only [ω, extendPosBox]; split_ifs with hk
    · exact (Finset.single_le_sum (f := fun j : ↥P => |η j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ ⟨k, hk⟩)).trans
        (le_add_of_nonneg_left zero_le_one)
    · rw [abs_zero]; linarith
  have hp4 : ∀ p : Fin 4 → ℤ × ℤ, |∏ i : Fin 4, ω (p i)| ≤ S ^ 4 := fun p => by
    rw [Finset.abs_prod, show S ^ 4 = ∏ _i : Fin 4, S by simp]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hω_le (p i)
  have hp2 : ∀ p : Fin 2 → ℤ × ℤ, |∏ i : Fin 2, ω (p i)| ≤ S ^ 4 := fun p => by
    calc |∏ i : Fin 2, ω (p i)| ≤ S ^ 2 := by
          rw [Finset.abs_prod, show S ^ 2 = ∏ _i : Fin 2, S by simp]
          exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => hω_le (p i)
      _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have h1_le : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
  have hsplit : ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * a4_r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2p_r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2w_r p) +
        3 * a0p2_r + 6 * a0pw_r + 3 * a0w2_r) -
      ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * a4_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2p_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * a2w_c p) +
        3 * a0p2_c + 6 * a0pw_c + 3 * a0w2_c) =
      (∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p)) +
      3 * (a0p2_r - a0p2_c) + 6 * (a0pw_r - a0pw_c) + 3 * (a0w2_r - a0w2_c) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have ht1 : |∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)| ≤ (∑ p ∈ I4, |a4_r p - a4_c p|) * S ^ 4 := by
    rw [Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hp4 p) (abs_nonneg _)
  have ht2 : |(-6) * ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)| ≤ 6 * (∑ p ∈ I2, |a2p_r p - a2p_c p|) * S ^ 4 := by
    rw [abs_mul, show |(-6 : ℝ)| = 6 by norm_num, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (by norm_num)
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hp2 p) (abs_nonneg _)
  have ht3 : |(-6) * ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p)| ≤ 6 * (∑ p ∈ I2, |a2w_r p - a2w_c p|) * S ^ 4 := by
    rw [abs_mul, show |(-6 : ℝ)| = 6 by norm_num, mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (by norm_num)
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (hp2 p) (abs_nonneg _)
  have ht4 : |3 * (a0p2_r - a0p2_c)| ≤ 3 * |a0p2_r - a0p2_c| * S ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; exact le_mul_of_one_le_right (by positivity) h1_le
  have ht5 : |6 * (a0pw_r - a0pw_c)| ≤ 6 * |a0pw_r - a0pw_c| * S ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]; exact le_mul_of_one_le_right (by positivity) h1_le
  have ht6 : |3 * (a0w2_r - a0w2_c)| ≤ 3 * |a0w2_r - a0w2_c| * S ^ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]; exact le_mul_of_one_le_right (by positivity) h1_le
  have htri1 := abs_add_le
    ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p)) +
      3 * (a0p2_r - a0p2_c) + 6 * (a0pw_r - a0pw_c)) (3 * (a0w2_r - a0w2_c))
  have htri2 := abs_add_le
    ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p)) +
      3 * (a0p2_r - a0p2_c)) (6 * (a0pw_r - a0pw_c))
  have htri3 := abs_add_le
    ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p))) (3 * (a0p2_r - a0p2_c))
  have htri4 := abs_add_le
    ((∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p)) +
      (-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)))
    ((-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2w_r p - a2w_c p)))
  have htri5 := abs_add_le
    (∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * (a4_r p - a4_c p))
    ((-6) * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (a2p_r p - a2p_c p)))
  linarith

/-- Fixed-`K` convergence `∫ (V_{r, K}^{var} - L² V_{D, K}^{HD}(η_r))² ∂μ_{D, r} → 0` as `r → ∞`. -/
theorem tendsto_latDir_projVar_sub_exact_L2 {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0)) (K : ℕ) :
    let Ωq := fun r => latQuarterSites L_T (N r) (dirSquare θ a L)
    let μD := fun r => latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) (Ωq r)
    Tendsto (fun r => ∫ φ,
        (latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
          L ^ 2 * dirHDActionCutoff (L * m) K
            (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) ^ 2 ∂μD r)
      atTop (nhds 0) := by
  intro Ωq μD
  have hLm : 0 < L * m := mul_pos hL hm
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  have hδp : ∀ r, 0 < latSpacing L_T (N r) := fun r => latSpacing_pos hLT (hN1 r)
  have hΩb : Bornology.IsBounded (dirSquare θ a L) :=
    ((Metric.isBounded_Ioo (0 : ℝ) (L_T / 2)).prod (Metric.isBounded_Ioo (0 : ℝ) (L_T / 2))).subset hΩsub
  let P : Finset (ℤ × ℤ) := posBox2D K
  let I4 : Finset (Fin 4 → ℤ × ℤ) := Fintype.piFinset (fun _ : Fin 4 => P)
  let I2 : Finset (Fin 2 → ℤ × ℤ) := Fintype.piFinset (fun _ : Fin 2 => P)
  let Λ : ℕ → Finset (ℤ × ℤ) := fun r => latticeSites (latSpacing L_T (N r)) (dirSquare θ a L)
  let u_r : ℕ → ℤ × ℤ → ℝ × ℝ := fun r z => dirSquareToUnit θ a L (latticeScale (latSpacing L_T (N r)) z)
  let w_r : ℕ → ℤ × ℤ → ℝ := fun r z => latticeWickShift (latSpacing L_T (N r)) m (Λ r) z
  let p_r : ℕ → ℤ × ℤ → ℝ := fun r z => latProjCov (latSpacing L_T (N r)) m θ a L K z z
  let b : (ℤ × ℤ) → (ℝ × ℝ) → ℝ := fun k u => 2 * sin2D (k.1.toNat, k.2.toNat) u
  let c4_r : ℕ → (Fin 4 → ℤ × ℤ) → ℝ := fun r p =>
    (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, ∏ i : Fin 4, b (p i) (u_r r z)
  let c4_c : (Fin 4 → ℤ × ℤ) → ℝ := fun p => L ^ 2 * ∫ u in unitSquare, ∏ i : Fin 4, b (p i) u
  let c2p_r : ℕ → (Fin 2 → ℤ × ℤ) → ℝ := fun r p =>
    (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, p_r r z * ∏ i : Fin 2, b (p i) (u_r r z)
  let c2p_c : (Fin 2 → ℤ × ℤ) → ℝ := fun p =>
    L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * ∏ i : Fin 2, b (p i) u
  let c2w_r : ℕ → (Fin 2 → ℤ × ℤ) → ℝ := fun r p =>
    (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, w_r r z * ∏ i : Fin 2, b (p i) (u_r r z)
  let c2w_c : (Fin 2 → ℤ × ℤ) → ℝ := fun p =>
    L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * ∏ i : Fin 2, b (p i) u
  let c0p2_r : ℕ → ℝ := fun r => (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, (p_r r z) ^ 2
  let c0p2_c : ℝ := L ^ 2 * ∫ u in unitSquare, (dirVar (L * m) K u) ^ 2
  let c0pw_r : ℕ → ℝ := fun r => (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, p_r r z * w_r r z
  let c0pw_c : ℝ := L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * dirWickShiftUnit (L * m) u
  let c0w2_r : ℕ → ℝ := fun r => (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, (w_r r z) ^ 2
  let c0w2_c : ℝ := L ^ 2 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2
  have hpow4 : ∀ (ω : GFFSample) (u : ℝ × ℝ),
      (phiDir K ω u) ^ 4 = ∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * ∏ i : Fin 4, b (p i) u := fun ω u => by
    unfold phiDir linMode; rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  have hpow2 : ∀ (ω : GFFSample) (u : ℝ × ℝ),
      (phiDir K ω u) ^ 2 = ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * ∏ i : Fin 2, b (p i) u := fun ω u => by
    unfold phiDir linMode; rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => mul_comm _ _
  have hvar_exp : ∀ (r : ℕ) (φ : ↥(Ωq r) → ℝ),
      let ω := extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ)
      latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ =
        (∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * c4_r r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2p_r r p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2w_r r p) +
        3 * c0p2_r r + 6 * c0pw_r r + 3 * c0w2_r r := fun r φ => by
    intro ω
    let e := latQuarterSitesEquiv hLT (hN4 r) (hNeven r) hΩb hΩsub
    have hsum_e : ∀ F : ℤ × ℤ → ℝ, ∑ i : ↥(Ωq r), F (finToInt2D i.1) = ∑ z ∈ Λ r, F z := fun F => by
      calc ∑ i : ↥(Ωq r), F (finToInt2D i.1) = ∑ z : ↥(Λ r), F z.1 := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = ∑ z ∈ Λ r, F z := by rw [Finset.univ_eq_attach]; exact Finset.sum_attach (Λ r) F
    have hψ : ∀ i : ↥(Ωq r), ∑ j : ↥(Ωq r), latProjFieldVec L_T (N r) θ a L K (Ωq r) i j * φ j =
        phiDir K ω (u_r r (finToInt2D i.1)) := fun i =>
      latProjFieldVec_dot_eq L_T (N r) θ a L K (Ωq r) i φ
    unfold latHDActionProjVar
    simp_rw [hψ, wickPoly_four, wickPoly_two]
    have h1 : (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(Ωq r),
          ((phiDir K ω (u_r r (finToInt2D i.1))) ^ 4 -
            6 * p_r r (finToInt2D i.1) * (phiDir K ω (u_r r (finToInt2D i.1))) ^ 2 +
            3 * (p_r r (finToInt2D i.1)) ^ 2 -
            6 * w_r r (finToInt2D i.1) * ((phiDir K ω (u_r r (finToInt2D i.1))) ^ 2 - p_r r (finToInt2D i.1)) +
            3 * (w_r r (finToInt2D i.1)) ^ 2) =
        (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r,
          ((phiDir K ω (u_r r z)) ^ 4 - 6 * (p_r r z * (phiDir K ω (u_r r z)) ^ 2) -
            6 * (w_r r z * (phiDir K ω (u_r r z)) ^ 2) +
            3 * (p_r r z) ^ 2 + 6 * (p_r r z * w_r r z) + 3 * (w_r r z) ^ 2) := by
      rw [hsum_e (fun z => (phiDir K ω (u_r r z)) ^ 4 - 6 * p_r r z * (phiDir K ω (u_r r z)) ^ 2 +
        3 * (p_r r z) ^ 2 - 6 * w_r r z * ((phiDir K ω (u_r r z)) ^ 2 - p_r r z) + 3 * (w_r r z) ^ 2)]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    change (latSpacing L_T (N r)) ^ 2 * ∑ i : ↥(Ωq r), _ = _
    rw [h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hS4 : (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, (phiDir K ω (u_r r z)) ^ 4 =
        ∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * c4_r r p := by
      simp_rw [hpow4]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [c4_r]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hS2p : (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, p_r r z * (phiDir K ω (u_r r z)) ^ 2 =
        ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2p_r r p := by
      have hr : ∀ z ∈ Λ r, p_r r z * (phiDir K ω (u_r r z)) ^ 2 =
          ∑ p ∈ I2, p_r r z * ((∏ i : Fin 2, ω (p i)) * ∏ i : Fin 2, b (p i) (u_r r z)) := fun z _ => by
        rw [hpow2, Finset.mul_sum]
      rw [Finset.sum_congr rfl hr, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [c2p_r]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hS2w : (latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, w_r r z * (phiDir K ω (u_r r z)) ^ 2 =
        ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2w_r r p := by
      have hr : ∀ z ∈ Λ r, w_r r z * (phiDir K ω (u_r r z)) ^ 2 =
          ∑ p ∈ I2, w_r r z * ((∏ i : Fin 2, ω (p i)) * ∏ i : Fin 2, b (p i) (u_r r z)) := fun z _ => by
        rw [hpow2, Finset.mul_sum]
      rw [Finset.sum_congr rfl hr, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [c2w_r]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [c0p2_r, c0pw_r, c0w2_r]
    rw [mul_add, mul_add, mul_add, mul_sub, mul_sub,
      show (latSpacing L_T (N r)) ^ 2 * (6 * ∑ z ∈ Λ r, p_r r z * (phiDir K ω (u_r r z)) ^ 2) =
        6 * ((latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, p_r r z * (phiDir K ω (u_r r z)) ^ 2) by ring,
      show (latSpacing L_T (N r)) ^ 2 * (6 * ∑ z ∈ Λ r, w_r r z * (phiDir K ω (u_r r z)) ^ 2) =
        6 * ((latSpacing L_T (N r)) ^ 2 * ∑ z ∈ Λ r, w_r r z * (phiDir K ω (u_r r z)) ^ 2) by ring,
      hS4, hS2p, hS2w]; ring
  have hcont_exp : ∀ ω : GFFSample,
      L ^ 2 * dirHDActionCutoff (L * m) K ω =
        (∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * c4_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2p_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2w_c p) +
        3 * c0p2_c + 6 * c0pw_c + 3 * c0w2_c := fun ω => by
    have hcont_phi : Continuous (phiDir K ω) :=
      continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
    have hcont_var : Continuous (dirVar (L * m) K) :=
      continuous_finsetSum _ fun _ _ => (((continuous_const.mul (continuous_sin2D _)).mul
        (continuous_const.mul (continuous_sin2D _))).mul continuous_const)
    have hδ1 := (dirWickShiftUnit_integrableOn_sq hLm).2.1
    have hIntC : ∀ {F : ℝ × ℝ → ℝ}, Continuous F → IntegrableOn F unitSquare volume := fun hF =>
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hIntW : ∀ {F : ℝ × ℝ → ℝ}, Continuous F →
        IntegrableOn (fun u => dirWickShiftUnit (L * m) u * F u) unitSquare volume := fun {F} hF => by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
      refine (hδ1.norm.const_mul B).mono' ((dirWickShiftUnit_integrableOn_sq hLm).1.mul hF.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with u hu
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB u hu) (abs_nonneg _)
    have hW4 : L ^ 2 * dirWick (L * m) K 4 (fun _ => 1) ω =
        (∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * c4_c p) -
        6 * (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2p_c p) + 3 * c0p2_c := by
      unfold dirWick; simp_rw [mul_one, wickPoly_four]
      have i1 : IntegrableOn (fun u => (phiDir K ω u) ^ 4) unitSquare volume := hIntC (hcont_phi.pow 4)
      have i2 : IntegrableOn (fun u => 6 * dirVar (L * m) K u * (phiDir K ω u) ^ 2) unitSquare volume :=
        hIntC ((continuous_const.mul hcont_var).mul (hcont_phi.pow 2))
      have i12 : IntegrableOn (fun u => (phiDir K ω u) ^ 4 - 6 * dirVar (L * m) K u * (phiDir K ω u) ^ 2) unitSquare volume :=
        i1.sub i2
      have i3 : IntegrableOn (fun u => 3 * (dirVar (L * m) K u) ^ 2) unitSquare volume :=
        hIntC (continuous_const.mul (hcont_var.pow 2))
      rw [integral_add i12 i3, integral_sub i1 i2]
      have hA : L ^ 2 * ∫ u in unitSquare, (phiDir K ω u) ^ 4 = ∑ p ∈ I4, (∏ i : Fin 4, ω (p i)) * c4_c p := by
        simp_rw [hpow4]
        have hi : ∀ p ∈ I4, IntegrableOn (fun u => (∏ i : Fin 4, ω (p i)) * ∏ i : Fin 4, b (p i) u) unitSquare volume :=
          fun p _ => hIntC (continuous_const.mul (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _)))
        rw [integral_finsetSum I4 hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_; rw [integral_const_mul]; dsimp only [c4_c]; ring
      have hB : L ^ 2 * ∫ u in unitSquare, 6 * dirVar (L * m) K u * (phiDir K ω u) ^ 2 =
          6 * ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2p_c p := by
        have hr : (fun u => 6 * dirVar (L * m) K u * (phiDir K ω u) ^ 2) =
            fun u => 6 * ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (dirVar (L * m) K u * ∏ i : Fin 2, b (p i) u) :=
          funext fun u => by rw [hpow2, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hr, integral_const_mul]
        have hi : ∀ p ∈ I2, IntegrableOn (fun u => (∏ i : Fin 2, ω (p i)) * (dirVar (L * m) K u * ∏ i : Fin 2, b (p i) u)) unitSquare volume :=
          fun p _ => hIntC (continuous_const.mul (hcont_var.mul (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _))))
        rw [integral_finsetSum I2 hi, ← mul_assoc, mul_comm (L ^ 2) 6, mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_; rw [integral_const_mul]; dsimp only [c2p_c]; ring
      have hC : L ^ 2 * ∫ u in unitSquare, 3 * (dirVar (L * m) K u) ^ 2 = 3 * c0p2_c := by
        rw [integral_const_mul]; dsimp only [c0p2_c]; ring
      rw [mul_add, mul_sub, hA, hB, hC]
    have hW2 : L ^ 2 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω =
        (∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * c2w_c p) - c0pw_c := by
      unfold dirWick; simp_rw [wickPoly_two]
      have hr : (fun u => ((phiDir K ω u) ^ 2 - dirVar (L * m) K u) * dirWickShiftUnit (L * m) u) =
          fun u => dirWickShiftUnit (L * m) u * (phiDir K ω u) ^ 2 - dirWickShiftUnit (L * m) u * dirVar (L * m) K u :=
        funext fun _ => by ring
      have hi_phi2 : IntegrableOn (fun u => dirWickShiftUnit (L * m) u * (phiDir K ω u) ^ 2) unitSquare volume :=
        hIntW (F := fun u => (phiDir K ω u) ^ 2) (hcont_phi.pow 2)
      rw [hr, integral_sub hi_phi2 (hIntW hcont_var), mul_sub]
      congr 1
      · have hr2 : (fun u => dirWickShiftUnit (L * m) u * (phiDir K ω u) ^ 2) =
            fun u => ∑ p ∈ I2, (∏ i : Fin 2, ω (p i)) * (dirWickShiftUnit (L * m) u * ∏ i : Fin 2, b (p i) u) :=
          funext fun u => by rw [hpow2, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hr2]
        have hi : ∀ p ∈ I2, IntegrableOn (fun u => (∏ i : Fin 2, ω (p i)) * (dirWickShiftUnit (L * m) u * ∏ i : Fin 2, b (p i) u)) unitSquare volume :=
          fun p _ => (hIntW (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _))).const_mul _
        rw [integral_finsetSum I2 hi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_; rw [integral_const_mul]; dsimp only [c2w_c]; ring
      · dsimp only [c0pw_c]; congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
    unfold dirHDActionCutoff; dsimp only [c0w2_c]
    rw [mul_add, mul_sub, show L ^ 2 * (6 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω) =
        6 * (L ^ 2 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) ω) by ring, hW4, hW2]; ring
  let D : ℕ → ℝ := fun r =>
    (∑ p ∈ I4, |c4_r r p - c4_c p|) + 6 * (∑ p ∈ I2, |c2p_r r p - c2p_c p|) +
    6 * (∑ p ∈ I2, |c2w_r r p - c2w_c p|) +
    3 * |c0p2_r r - c0p2_c| + 6 * |c0pw_r r - c0pw_c| + 3 * |c0w2_r r - c0w2_c|
  have hD_zero : Tendsto D atTop (nhds 0) := by
    have hc4 : ∀ p ∈ I4, Tendsto (fun r => |c4_r r p - c4_c p|) atTop (nhds 0) := fun p _ => by
      have h : Tendsto (fun r => c4_r r p) atTop (nhds (c4_c p)) :=
        tendsto_latSum_cont_unit hL (F := fun u => ∏ i : Fin 4, b (p i) u)
          (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c4_c p))).abs
    have hc2p : ∀ p ∈ I2, Tendsto (fun r => |c2p_r r p - c2p_c p|) atTop (nhds 0) := fun p _ => by
      have h : Tendsto (fun r => c2p_r r p) atTop (nhds (c2p_c p)) :=
        tendsto_latCoeff_c2p hm θ a hL K (F := fun u => ∏ i : Fin 2, b (p i) u)
          (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c2p_c p))).abs
    have hc2w : ∀ p ∈ I2, Tendsto (fun r => |c2w_r r p - c2w_c p|) atTop (nhds 0) := fun p _ => by
      have h : Tendsto (fun r => c2w_r r p) atTop (nhds (c2w_c p)) :=
        tendsto_latSum_wickShift_unit hm θ a hL (F := fun u => ∏ i : Fin 2, b (p i) u)
          (continuous_finsetProd _ fun _ _ => continuous_const.mul (continuous_sin2D _)) hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c2w_c p))).abs
    have hc0p2 : Tendsto (fun r => |c0p2_r r - c0p2_c|) atTop (nhds 0) := by
      have h : Tendsto c0p2_r atTop (nhds c0p2_c) := tendsto_latCoeff_c0p2 hm θ a hL K hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c0p2_c))).abs
    have hc0pw : Tendsto (fun r => |c0pw_r r - c0pw_c|) atTop (nhds 0) := by
      have h : Tendsto c0pw_r atTop (nhds c0pw_c) := tendsto_latCoeff_c0pw hm θ a hL K hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c0pw_c))).abs
    have hc0w2 : Tendsto (fun r => |c0w2_r r - c0w2_c|) atTop (nhds 0) := by
      have h : Tendsto c0w2_r atTop (nhds c0w2_c) := tendsto_latSum_wickShift_sq hm θ a hL hδp hδ0
      simpa [sub_self] using (h.sub (tendsto_const_nhds (x := c0w2_c))).abs
    have hsum1 : Tendsto (fun r => ∑ p ∈ I4, |c4_r r p - c4_c p|) atTop (nhds 0) := by
      simpa using tendsto_finsetSum I4 hc4
    have hsum2 : Tendsto (fun r => ∑ p ∈ I2, |c2p_r r p - c2p_c p|) atTop (nhds 0) := by
      simpa using tendsto_finsetSum I2 hc2p
    have hsum3 : Tendsto (fun r => ∑ p ∈ I2, |c2w_r r p - c2w_c p|) atTop (nhds 0) := by
      simpa using tendsto_finsetSum I2 hc2w
    simpa [D] using (((((hsum1.add (hsum2.const_mul 6)).add (hsum3.const_mul 6)).add
      (hc0p2.const_mul 3)).add (hc0pw.const_mul 6)).add (hc0w2.const_mul 3))
  let S : (↥P → ℝ) → ℝ := fun η => 1 + ∑ k : ↥P, |η k|
  have hpt : ∀ (r : ℕ) (φ : ↥(Ωq r) → ℝ),
      |latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
        L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))| ≤
      D r * (S (latModeProj L_T (N r) θ a L K (Ωq r) φ)) ^ 4 := fun r φ => by
    rw [hvar_exp r φ, hcont_exp (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))]
    exact abs_poly_diff_le (latModeProj L_T (N r) θ a L K (Ωq r) φ)
      (c4_r r) c4_c (c2p_r r) c2p_c (c2w_r r) c2w_c (c0p2_r r) c0p2_c (c0pw_r r) c0pw_c (c0w2_r r) c0w2_c
  have hS8_cont : Continuous (fun η : ↥P → ℝ => (S η) ^ 8) :=
    (continuous_const.add (continuous_finsetSum _ fun k _ => (continuous_apply k).abs)).pow 8
  have hS8_lim := tendsto_latDir_modeProj_integral hLT hm a hL hΩsub hN4 hNeven hδ0 K
    (F := fun η : ↥P → ℝ => (S η) ^ 8) hS8_cont (C := 1) (d := 8)
    (fun η => by rw [abs_of_nonneg (by positivity), one_mul])
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun r => ?_)
    (by simpa using (hD_zero.pow 2).mul hS8_lim)
  have hS8_int : Integrable (fun φ : ↥(Ωq r) → ℝ => (D r) ^ 2 * (S (latModeProj L_T (N r) θ a L K (Ωq r) φ)) ^ 8) (μD r) :=
    (integrable_latDir_one_add_sum_abs_pow_eight hLT hm (hN1 r) (Ωq r)
      (fun k j => latModeMat L_T (N r) θ a L K (Ωq r) k j)).const_mul ((D r) ^ 2)
  have hcont_diff : Continuous (fun φ : ↥(Ωq r) → ℝ =>
      (latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
        L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) ^ 2) := by
    have hc1 : Continuous (latHDActionProjVar L_T m (N r) θ a L K (Ωq r)) := by
      unfold latHDActionProjVar
      exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
        (((continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))).sub
          (continuous_const.mul ((continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))))).add
          continuous_const)
    have hc2 : Continuous (fun φ : ↥(Ωq r) → ℝ =>
        L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) :=
      continuous_const.mul ((continuous_dirHDActionCutoff_extendPosBox hLm K).comp
        (continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)))
    exact (hc1.sub hc2).pow 2
  have hsq_le : ∀ φ : ↥(Ωq r) → ℝ,
      (latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
        L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) ^ 2 ≤
      (D r) ^ 2 * (S (latModeProj L_T (N r) θ a L K (Ωq r) φ)) ^ 8 := fun φ => by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hpt r φ) 2).trans_eq (by ring)
  have hdiff_int : Integrable (fun φ : ↥(Ωq r) → ℝ =>
      (latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
        L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) ^ 2) (μD r) :=
    hS8_int.mono' hcont_diff.aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_le φ)
  calc ∫ φ, (latHDActionProjVar L_T m (N r) θ a L K (Ωq r) φ -
          L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K (Ωq r) φ))) ^ 2 ∂μD r
      ≤ ∫ φ, (D r) ^ 2 * (S (latModeProj L_T (N r) θ a L K (Ωq r) φ)) ^ 8 ∂μD r :=
        integral_mono hdiff_int hS8_int hsq_le
    _ = (D r) ^ 2 * ∫ φ, (S (latModeProj L_T (N r) θ a L K (Ωq r) φ)) ^ 8 ∂μD r := integral_const_mul _ _

/-- **Full `L²` Action Approximation:** for every `ε > 0`, there exists `K₀` such that for every
`K ≥ K₀` and eventually all `r`,
`∫ (V_r - L² V_{D, K}^{HD}(η_r))² ∂μ_{D, r} ≤ ε`. -/
theorem eventually_latDir_action_diff_L2_le {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L)
    (hΩsub : dirSquare θ a L ⊆ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2))
    {N : ℕ → ℕ} (hN4 : ∀ r, 4 ≤ N r) (hNeven : ∀ r, N r % 2 = 0)
    (hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ r in atTop,
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      ∫ φ, (latDirWickActionHD L_T m (N r) Δc Ωq φ -
          L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K Ωq φ))) ^ 2
        ∂latDirGFFMeasure L_T hLT m hm (N r) (le_trans (by norm_num) (hN4 r)) Ωq ≤ ε := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hN1 : ∀ r, 1 ≤ N r := fun r => le_trans (by norm_num) (hN4 r)
  obtain ⟨K₀, hK₀⟩ := eventually_latDir_action_sub_projVar_L2_le hLT hm a hL hΩsub hN4 hNeven hδ0 (by linarith : 0 < ε / 4)
  refine ⟨K₀, fun K hK => ?_⟩
  have h1 := hK₀ K hK
  have h2 := (tendsto_latDir_projVar_sub_exact_L2 hLT hm a hL hΩsub hN4 hNeven hδ0 K).eventually
    (gt_mem_nhds (by linarith : 0 < ε / 4))
  filter_upwards [h1, h2] with r hr1 hr2
  set δ := latSpacing L_T (N r)
  set Ωq := latQuarterSites L_T (N r) (dirSquare θ a L)
  set Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
  set μD := latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) Ωq
  let V1 : (↥Ωq → ℝ) → ℝ := latDirWickActionHD L_T m (N r) Δc Ωq
  let V2 : (↥Ωq → ℝ) → ℝ := latHDActionProjVar L_T m (N r) θ a L K Ωq
  let V3 : (↥Ωq → ℝ) → ℝ := fun φ =>
    L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T (N r) θ a L K Ωq φ))
  have hc1 : Continuous V1 := continuous_latDirWickActionHD _ _ _ _ _
  have hc2 : Continuous V2 := by
    unfold V2 latHDActionProjVar
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      (((continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))).sub
        (continuous_const.mul ((continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))))).add
        continuous_const)
  have hc3 : Continuous V3 :=
    continuous_const.mul ((continuous_dirHDActionCutoff_extendPosBox hLm K).comp
      (continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)))
  have hV1_sq : Integrable (fun φ => (V1 φ) ^ 2) μD := integrable_sq_latDirWickActionHD hLT hm (hN1 r) Δc Ωq
  have hV2_sq : Integrable (fun φ => (V2 φ) ^ 2) μD := integrable_sq_latHDActionProjVar hLT hm a (hN1 r) K Ωq
  have hV3_sq : Integrable (fun φ => (V3 φ) ^ 2) μD := integrable_sq_dirHDActionCutoff_modeProj hLT hm a hL (hN1 r) K Ωq
  have h12_sq : Integrable (fun φ => (V1 φ - V2 φ) ^ 2) μD :=
    ((hV1_sq.add hV2_sq).const_mul 2).mono' ((hc1.sub hc2).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (V1 φ + V2 φ)])
  have h23_sq : Integrable (fun φ => (V2 φ - V3 φ) ^ 2) μD :=
    ((hV2_sq.add hV3_sq).const_mul 2).mono' ((hc2.sub hc3).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (V2 φ + V3 φ)])
  have h13_sq : Integrable (fun φ => (V1 φ - V3 φ) ^ 2) μD :=
    ((hV1_sq.add hV3_sq).const_mul 2).mono' ((hc1.sub hc3).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (V1 φ + V3 φ)])
  calc ∫ φ, (V1 φ - V3 φ) ^ 2 ∂μD
      ≤ ∫ φ, (2 * (V1 φ - V2 φ) ^ 2 + 2 * (V2 φ - V3 φ) ^ 2) ∂μD :=
        integral_mono h13_sq ((h12_sq.const_mul 2).add (h23_sq.const_mul 2)) fun φ => by
          nlinarith [sq_nonneg ((V1 φ - V2 φ) - (V2 φ - V3 φ))]
    _ = 2 * (∫ φ, (V1 φ - V2 φ) ^ 2 ∂μD) + 2 * (∫ φ, (V2 φ - V3 φ) ^ 2 ∂μD) := by
        rw [integral_add (h12_sq.const_mul 2) (h23_sq.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ ε := by linarith [hr1, hr2]

end

end SymmetryPhysics.QFT2D.Phi42D
