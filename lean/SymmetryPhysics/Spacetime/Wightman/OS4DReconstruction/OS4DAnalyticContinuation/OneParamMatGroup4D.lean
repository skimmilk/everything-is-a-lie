/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.MatGenOps4D

/-!
# Differentiability of Smooth One-Parameter Matrix Groups on `SchwartzConfig m`

Establishes strong Schwartz-topology differentiability for smooth one-parameter subgroups
`A : ℝ → Matrix (Fin 4) (Fin 4) ℝ` (`A 0 = 1`, `A (s + t) = A s * A t`, `A'(0) = X`) acting
diagonally on `SchwartzConfig m` via `(G.act m t Φ) x = Φ (fun j => G.A t *ᵥ x j)`:

1. `OneParamMatGroup4D`: structure bundling `A`, `X`, the group law, continuity, and `HasDerivAt`
   at `0`, with pullback action `OneParamMatGroup4D.act`.
2. `OneParamMatGroup4D.tendsto_act_deriv`: proves `(t : ℂ)⁻¹ • (G.act m t Φ - Φ) → matGenCLM m G.X Φ`
   as `t → 0` in the Schwartz topology of `SchwartzConfig m`.
3. `OneParamMatGroup4D.hasDerivAt_comp`: exact chain rule
   `d/dt [T (G.act m t Φ)] = T (matGenCLM m G.X (G.act m t Φ))` for every tempered distribution
   `T : SchwartzConfig m →L[ℂ] ℂ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-- A smooth one-parameter subgroup of `GL(4, ℝ)` with generator `X = A'(0)`. -/
structure OneParamMatGroup4D where
  A : ℝ → Matrix (Fin 4) (Fin 4) ℝ
  X : Matrix (Fin 4) (Fin 4) ℝ
  A_zero : A 0 = 1
  A_add : ∀ s t : ℝ, A (s + t) = A s * A t
  A_cont : ∀ i j : Fin 4, Continuous (fun t : ℝ => A t i j)
  A_deriv_zero : ∀ i j : Fin 4, HasDerivAt (fun t : ℝ => A t i j) (X i j) 0

namespace OneParamMatGroup4D

variable (G : OneParamMatGroup4D)

lemma A_mul_neg (t : ℝ) : G.A (-t) * G.A t = 1 := by
  rw [← G.A_add, neg_add_cancel, G.A_zero]

lemma A_neg_mul (t : ℝ) : G.A t * G.A (-t) = 1 := by
  rw [← G.A_add, add_neg_cancel, G.A_zero]

/-- Pullback action of `G.A t` on `SchwartzConfig m`. -/
def act (m : ℕ) (t : ℝ) : SchwartzConfig m ≃L[ℂ] SchwartzConfig m :=
  matConfigSchwartz m (G.A t) (G.A (-t)) (G.A_mul_neg t) (G.A_neg_mul t)

lemma act_apply {m : ℕ} (t : ℝ) (Φ : SchwartzConfig m) (x : Fin m → Momentum) :
    G.act m t Φ x = Φ (fun j => G.A t *ᵥ x j) := rfl

lemma act_zero {m : ℕ} (Φ : SchwartzConfig m) : G.act m 0 Φ = Φ := by
  ext x; simp [act_apply, G.A_zero]

lemma act_add {m : ℕ} (s t : ℝ) (Φ : SchwartzConfig m) :
    G.act m (s + t) Φ = G.act m s (G.act m t Φ) := by
  ext x; simp only [act_apply, Matrix.mulVec_mulVec, ← G.A_add, add_comm]

lemma hasDerivAt_mulVec {m : ℕ} (x : Fin m → Momentum) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => (fun j => G.A s *ᵥ x j)) (fun j => G.X *ᵥ (G.A s₀ *ᵥ x j)) s₀ := by
  rw [hasDerivAt_pi]
  intro j
  rw [hasDerivAt_pi]
  intro ν
  have hrew : (fun s : ℝ => (G.A s *ᵥ x j) ν) =
      fun s => ∑ ρ : Fin 4, G.A (s - s₀) ν ρ * (G.A s₀ *ᵥ x j) ρ := funext fun s => by
    have hsplit : G.A s = G.A (s - s₀) * G.A s₀ := by rw [← G.A_add, sub_add_cancel]
    rw [hsplit, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
  rw [hrew]
  have hd : HasDerivAt (fun s : ℝ => ∑ ρ : Fin 4, G.A (s - s₀) ν ρ * (G.A s₀ *ᵥ x j) ρ)
      (∑ ρ : Fin 4, G.X ν ρ * (G.A s₀ *ᵥ x j) ρ) s₀ := by
    refine HasDerivAt.fun_sum fun ρ _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => s - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
    have h2 : HasDerivAt (fun s : ℝ => G.A (s - s₀) ν ρ) (G.X ν ρ) s₀ := by
      have hA0 : HasDerivAt (fun t : ℝ => G.A t ν ρ) (G.X ν ρ) (s₀ - s₀) := by
        simpa [sub_self] using G.A_deriv_zero ν ρ
      exact (HasDerivAt.comp (h := fun s : ℝ => s - s₀) s₀ hA0 h1).congr_deriv (mul_one _)
    exact h2.mul_const _
  simpa [Matrix.mulVec, dotProduct] using hd

lemma hasDerivAt_act_pointwise {m : ℕ} (Φ : SchwartzConfig m) (x : Fin m → Momentum) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ => G.act m s Φ x) (G.act m s₀ (matGenCLM m G.X Φ) x) s₀ := by
  have h1 := ((Φ.smooth ⊤).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s₀
    (G.hasDerivAt_mulVec x s₀)
  refine h1.congr_deriv ?_
  rw [act_apply, matGenCLM_apply_eq_fderiv]

private lemma uniform_matrix_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      (∀ i j : Fin 4, |G.A t i j| ≤ C) ∧
      ∀ (m : ℕ) (x : Fin m → Momentum), ‖x‖ ≤ C * ‖fun j => G.A t *ᵥ x j‖ := by
  have hIcc : IsCompact (Set.Icc (-1 : ℝ) 1) := isCompact_Icc
  choose B hB using fun p : Fin 4 × Fin 4 =>
    hIcc.exists_bound_of_continuousOn (G.A_cont p.1 p.2).continuousOn
  let Bmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × Fin 4 => max (B p) 0)
  let C : ℝ := max 1 (4 * Bmax)
  have hBmax_nn : 0 ≤ Bmax := le_trans (le_max_right _ _)
    (Finset.le_sup' (f := fun p : Fin 4 × Fin 4 => max (B p) 0) (Finset.mem_univ (0, 0)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hA_le (t : ℝ) (ht : |t| ≤ 1) (i j : Fin 4) : |G.A t i j| ≤ Bmax := by
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht
    have h1 : |G.A t i j| ≤ B (i, j) := by simpa [Real.norm_eq_abs] using hB (i, j) t htI
    exact h1.trans ((le_max_left _ _).trans (Finset.le_sup'
      (f := fun p : Fin 4 × Fin 4 => max (B p) 0) (Finset.mem_univ (i, j))))
  refine ⟨C, hC1, fun t ht => ⟨fun i j => (hA_le t ht i j).trans
    (by dsimp only [C]; linarith [le_max_right (1 : ℝ) (4 * Bmax)]), fun m x => ?_⟩⟩
  have hneg : |-t| ≤ 1 := by rwa [abs_neg]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr fun μ => ?_
  have hinv : x j = G.A (-t) *ᵥ (G.A t *ᵥ x j) := by
    rw [Matrix.mulVec_mulVec, G.A_mul_neg, Matrix.one_mulVec]
  rw [hinv, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hterm (ρ : Fin 4) : |G.A (-t) μ ρ * (G.A t *ᵥ x j) ρ| ≤ Bmax * ‖fun k => G.A t *ᵥ x k‖ := by
    rw [abs_mul]
    have hcoord : |(G.A t *ᵥ x j) ρ| ≤ ‖fun k => G.A t *ᵥ x k‖ := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (G.A t *ᵥ x j) ρ).trans
        (norm_le_pi_norm (fun k => G.A t *ᵥ x k) j)
    exact mul_le_mul (hA_le (-t) hneg μ ρ) hcoord (abs_nonneg _) hBmax_nn
  calc |∑ ρ : Fin 4, G.A (-t) μ ρ * (G.A t *ᵥ x j) ρ|
      ≤ ∑ ρ : Fin 4, |G.A (-t) μ ρ * (G.A t *ᵥ x j) ρ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ρ : Fin 4, Bmax * ‖fun k => G.A t *ᵥ x k‖ := Finset.sum_le_sum fun ρ _ => hterm ρ
    _ = 4 * Bmax * ‖fun k => G.A t *ᵥ x k‖ := by simp [Finset.sum_const, mul_assoc]
    _ ≤ C * ‖fun k => G.A t *ᵥ x k‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma uniform_weighted_act_bound {m : ℕ} (k : ℕ) (Φ : SchwartzConfig m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ x : Fin m → Momentum,
      ‖x‖ ^ k * ‖G.act m t Φ x‖ ≤ M := by
  obtain ⟨C, hC1, hC⟩ := G.uniform_matrix_bound
  refine ⟨C ^ k * SchwartzMap.seminorm ℂ k 0 Φ, mul_nonneg (by positivity) (apply_nonneg _ _),
    fun t ht x => ?_⟩
  have hx := (hC t ht).2 m x
  have hsem := SchwartzMap.le_seminorm ℂ k 0 Φ (fun j => G.A t *ᵥ x j)
  rw [norm_iteratedFDeriv_zero] at hsem
  calc ‖x‖ ^ k * ‖G.act m t Φ x‖
      ≤ (C * ‖fun j => G.A t *ᵥ x j‖) ^ k * ‖Φ (fun j => G.A t *ᵥ x j)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx k) (norm_nonneg _)
    _ = C ^ k * (‖fun j => G.A t *ᵥ x j‖ ^ k * ‖Φ (fun j => G.A t *ᵥ x j)‖) := by rw [mul_pow]; ring
    _ ≤ C ^ k * SchwartzMap.seminorm ℂ k 0 Φ := mul_le_mul_of_nonneg_left hsem (by positivity)

private lemma uniform_weighted_iterCoordDeriv_act_bound {m : ℕ} :
    ∀ {N : ℕ} (α : Fin N → Fin m × Fin 4) (k : ℕ) (Φ : SchwartzConfig m),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ x : Fin m → Momentum,
        ‖x‖ ^ k * ‖iterCoordDeriv m α (G.act m t Φ) x‖ ≤ M
  | 0, _, k, Φ => G.uniform_weighted_act_bound k Φ
  | N + 1, α, k, Φ => by
    obtain ⟨C, hC1, hC⟩ := G.uniform_matrix_bound
    choose M_ν hM_nn hM using fun ν : Fin 4 =>
      uniform_weighted_iterCoordDeriv_act_bound (Fin.init α) k
        (coordDerivCLM m (α (Fin.last N)).1 ν Φ)
    refine ⟨C * ∑ ν : Fin 4, M_ν ν, mul_nonneg (by linarith) (Finset.sum_nonneg fun ν _ => hM_nn ν),
      fun t ht x => ?_⟩
    rw [iterCoordDeriv_succ]
    rw [show G.act m t Φ = matConfigSchwartz m (G.A t) (G.A (-t)) (G.A_mul_neg t) (G.A_neg_mul t) Φ from rfl,
      coordDerivCLM_matConfigSchwartz, map_sum, _root_.sum_apply]
    calc ‖x‖ ^ k * ‖∑ ν : Fin 4, iterCoordDeriv m (Fin.init α)
            (((G.A t ν (α (Fin.last N)).2 : ℝ) : ℂ) • G.act m t (coordDerivCLM m (α (Fin.last N)).1 ν Φ)) x‖
        ≤ ‖x‖ ^ k * ∑ ν : Fin 4, ‖iterCoordDeriv m (Fin.init α)
            (((G.A t ν (α (Fin.last N)).2 : ℝ) : ℂ) • G.act m t (coordDerivCLM m (α (Fin.last N)).1 ν Φ)) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg _) k)
      _ = ∑ ν : Fin 4, |G.A t ν (α (Fin.last N)).2| *
            (‖x‖ ^ k * ‖iterCoordDeriv m (Fin.init α) (G.act m t (coordDerivCLM m (α (Fin.last N)).1 ν Φ)) x‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
          rw [map_smul, _root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]; ring
      _ ≤ ∑ ν : Fin 4, C * M_ν ν := Finset.sum_le_sum fun ν _ =>
          mul_le_mul ((hC t ht).1 ν (α (Fin.last N)).2) (hM ν t ht x) (by positivity) (by linarith)
      _ = C * ∑ ν : Fin 4, M_ν ν := by rw [← Finset.mul_sum]

private lemma base_diffQuot_bound {m : ℕ} (k : ℕ) (Φ : SchwartzConfig m) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 → ∀ x : Fin m → Momentum,
      ‖x‖ ^ k * ‖((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) x‖ ≤ |t| * M := by
  obtain ⟨M, hM_nn, hM⟩ := G.uniform_weighted_act_bound k (matGenCLM m G.X (matGenCLM m G.X Φ))
  refine ⟨M, hM_nn, fun t ht0 ht1 x => ?_⟩
  let f : ℝ → ℂ := fun s => G.act m s Φ x
  let f' : ℝ → ℂ := fun s => G.act m s (matGenCLM m G.X Φ) x
  have hf_deriv (s : ℝ) : HasDerivAt f (f' s) s := G.hasDerivAt_act_pointwise Φ x s
  have hf'_deriv (s : ℝ) : HasDerivAt f' (G.act m s (matGenCLM m G.X (matGenCLM m G.X Φ)) x) s :=
    G.hasDerivAt_act_pointwise (matGenCLM m G.X Φ) x s
  have hf'_lip (s : ℝ) (hs : s ∈ segment ℝ (0 : ℝ) t) :
      ‖x‖ ^ k * ‖f' s - f' 0‖ ≤ |s| * M := by
    by_cases hxk : ‖x‖ ^ k = 0
    · rw [hxk, zero_mul]; positivity
    · have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) k) (Ne.symm hxk)
      have hmv := (convex_segment (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => (hf'_deriv u).differentiableAt)
        (fun u hu => by
          have hu1 : |u| ≤ 1 := by
            rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
            rcases hs with ⟨c, d, hc, hd, hcd, rfl⟩
            simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hb, abs_of_nonneg hd]
            have hbd : b * d ≤ 1 := mul_le_one₀ (by linarith) hd (by linarith)
            calc b * (d * |t|) = (b * d) * |t| := by ring
              _ ≤ 1 * 1 := mul_le_mul hbd ht1 (abs_nonneg t) zero_le_one
              _ = 1 := one_mul 1
          rw [(hf'_deriv u).deriv]
          exact (le_inv_mul_iff₀ hpos).mpr (hM u hu1 x))
        (left_mem_segment ℝ 0 s) (right_mem_segment ℝ 0 s)
      rw [Real.norm_eq_abs, sub_zero] at hmv
      calc ‖x‖ ^ k * ‖f' s - f' 0‖ ≤ ‖x‖ ^ k * ((‖x‖ ^ k)⁻¹ * M * |s|) :=
            mul_le_mul_of_nonneg_left hmv hpos.le
        _ = |s| * M := by field_simp [hxk]
  let g : ℝ → ℂ := fun s => f s - (s : ℂ) * f' 0
  have hg_deriv (s : ℝ) : HasDerivAt g (f' s - f' 0) s := by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * f' 0) (f' 0) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (f' 0)
    exact (hf_deriv s).sub hlin
  by_cases hxk : ‖x‖ ^ k = 0
  · rw [hxk, zero_mul]; positivity
  · have hpos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) k) (Ne.symm hxk)
    have hmv2 := (convex_segment (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hg_deriv s).differentiableAt)
      (fun s hs => by
        rw [(hg_deriv s).deriv]
        have hs_le : |s| ≤ |t| := by
          rcases hs with ⟨a, b, ha, hb, hab, rfl⟩
          simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
          exact mul_le_of_le_one_left (abs_nonneg t) (by linarith)
        exact (le_inv_mul_iff₀ hpos).mpr ((hf'_lip s hs).trans (mul_le_mul_of_nonneg_right hs_le hM_nn)))
      (left_mem_segment ℝ 0 t) (right_mem_segment ℝ 0 t)
    rw [Real.norm_eq_abs, sub_zero] at hmv2
    have hpt : ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) x = (t : ℂ)⁻¹ * (g t - g 0) := by
      simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, g, f, f', G.act_zero,
        Complex.ofReal_zero, zero_mul, sub_zero]
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      field_simp [htC]; ring
    rw [hpt, norm_mul, norm_inv, Complex.norm_real]
    have ht_pos : 0 < |t| := abs_pos.mpr ht0
    calc ‖x‖ ^ k * (|t|⁻¹ * ‖g t - g 0‖)
        ≤ ‖x‖ ^ k * (|t|⁻¹ * ((‖x‖ ^ k)⁻¹ * (|t| * M) * |t|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmv2 (inv_nonneg.mpr ht_pos.le)) hpos.le
      _ = |t| * M := by field_simp [hxk, ht_pos.ne']

private lemma coordDeriv_diffQuot_split {m : ℕ} (j : Fin m) (μ : Fin 4)
    (Φ : SchwartzConfig m) {t : ℝ} (ht0 : t ≠ 0) :
    coordDerivCLM m j μ ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) =
      ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
        matGenCLM m G.X (coordDerivCLM m j μ Φ)) +
      (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
        G.act m t (coordDerivCLM m j ν Φ)) +
      (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
        (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) := by
  rw [map_sub, map_smul, map_sub, coordDerivCLM_matGenCLM]
  rw [show coordDerivCLM m j μ (G.act m t Φ) =
      ∑ ν : Fin 4, ((G.A t ν μ : ℝ) : ℂ) • G.act m t (coordDerivCLM m j ν Φ) from
    coordDerivCLM_matConfigSchwartz (G.A t) (G.A (-t)) (G.A_mul_neg t) (G.A_neg_mul t) j μ Φ]
  ext y
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.sum_apply, smul_eq_mul]
  have hμ_sum : G.act m t (coordDerivCLM m j μ Φ) y =
      ∑ ν : Fin 4, (((if ν = μ then (1 : ℝ) else 0) : ℝ) : ℂ) * G.act m t (coordDerivCLM m j ν Φ) y := by
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (fun h => absurd (Finset.mem_univ μ) h)]
    simp
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hcomb : (∑ ν : Fin 4, (((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ) *
        G.act m t (coordDerivCLM m j ν Φ) y) +
      (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) *
        (G.act m t (coordDerivCLM m j ν Φ) y - coordDerivCLM m j ν Φ y)) =
      (t : ℂ)⁻¹ * (∑ ν : Fin 4, ((G.A t ν μ : ℝ) : ℂ) * G.act m t (coordDerivCLM m j ν Φ) y) -
      (t : ℂ)⁻¹ * G.act m t (coordDerivCLM m j μ Φ) y -
      ∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) * coordDerivCLM m j ν Φ y := by
    rw [hμ_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    push_cast; field_simp [htC]; ring
  rw [add_assoc, hcomb]; ring

private lemma tendsto_iterCoordDeriv_diffQuot {m : ℕ} :
    ∀ (N : ℕ) (α : Fin N → Fin m × Fin 4) (k : ℕ) (Φ : SchwartzConfig m) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ≠ 0 → |t| < δ → ∀ x : Fin m → Momentum,
        ‖x‖ ^ k * ‖iterCoordDeriv m α ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) x‖ ≤ ε
  | 0, _, k, Φ, ε, hε => by
    obtain ⟨M, hM_nn, hM⟩ := G.base_diffQuot_bound k Φ
    refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by linarith)), fun t ht0 htδ x => ?_⟩
    have ht1 : |t| ≤ 1 := htδ.le.trans (min_le_left _ _)
    have htε : |t| < ε / (M + 1) := lt_of_lt_of_le htδ (min_le_right _ _)
    calc ‖x‖ ^ k * ‖((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) x‖
        ≤ |t| * M := hM t ht0 ht1 x
      _ ≤ (ε / (M + 1)) * (M + 1) := by nlinarith [abs_nonneg t]
      _ = ε := div_mul_cancel₀ ε (by linarith)
  | N + 1, α, k, Φ, ε, hε => by
    let j : Fin m := (α (Fin.last N)).1
    let μ : Fin 4 := (α (Fin.last N)).2
    let α' : Fin N → Fin m × Fin 4 := Fin.init α
    obtain ⟨δ₁, hδ₁, h1⟩ := tendsto_iterCoordDeriv_diffQuot N α' k (coordDerivCLM m j μ Φ) (ε / 3) (by positivity)
    choose M₂ hM₂_nn hM₂ using fun ν : Fin 4 =>
      uniform_weighted_iterCoordDeriv_act_bound G α' k (coordDerivCLM m j ν Φ)
    let M₂_sum : ℝ := ∑ ν : Fin 4, M₂ ν
    have hM₂_sum_nn : 0 ≤ M₂_sum := Finset.sum_nonneg fun ν _ => hM₂_nn ν
    have hA_dq (ν : Fin 4) :
        ∃ δ > 0, ∀ t : ℝ, t ≠ 0 → |t| < δ →
          |(G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ| ≤ (ε / 3) / (M₂_sum + 1) := by
      have hlim := hasDerivAt_iff_tendsto_slope.mp (G.A_deriv_zero ν μ)
      have hA0 : G.A 0 ν μ = if ν = μ then 1 else 0 := by rw [G.A_zero, Matrix.one_apply]
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ((ε / 3) / (M₂_sum + 1)) (by positivity)
      refine ⟨δ, hδ, fun t ht0 htδ => ?_⟩
      have hdist := hδ_prop ht0 (by simpa [Real.dist_eq] using htδ)
      rw [Real.dist_eq, slope_def_field, sub_zero, hA0] at hdist
      exact hdist.le
    choose δ₂_ν hδ₂_ν_pos hδ₂_ν using hA_dq
    let δ₂ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δ₂_ν)
    have hδ₂ : 0 < δ₂ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun ν _ => hδ₂_ν_pos ν)
    choose δ₃_ν hδ₃_ν_pos hδ₃_ν using fun ν : Fin 4 =>
      tendsto_iterCoordDeriv_diffQuot N α' k (coordDerivCLM m j ν Φ) 1 zero_lt_one
    let C₃_ν (ν : Fin 4) : ℝ := |G.X ν μ| *
      (1 + SchwartzMap.seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X (coordDerivCLM m j ν Φ))))
    let C₃ : ℝ := ∑ ν : Fin 4, C₃_ν ν
    have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun ν _ => by
      have h0 : 0 ≤ SchwartzMap.seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X (coordDerivCLM m j ν Φ))) :=
        apply_nonneg _ _
      exact mul_nonneg (abs_nonneg _) (by linarith)
    let δ₃ : ℝ := min (Finset.univ.inf' Finset.univ_nonempty δ₃_ν) ((ε / 3) / (C₃ + 1))
    have hδ₃ : 0 < δ₃ := lt_min ((Finset.lt_inf'_iff _).mpr fun ν _ => hδ₃_ν_pos ν) (by positivity)
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht0 htδ x => ?_⟩
    have ht1 : |t| < δ₁ := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : |t| < δ₂ := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : |t| < δ₃ := lt_of_lt_of_le htδ ((min_le_right _ _).trans (min_le_right _ _))
    rw [iterCoordDeriv_succ]
    change ‖x‖ ^ k * ‖iterCoordDeriv m α' (coordDerivCLM m j μ ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ)) x‖ ≤ ε
    rw [G.coordDeriv_diffQuot_split j μ Φ ht0, map_add, map_add, _root_.add_apply, _root_.add_apply]
    have htri : ‖x‖ ^ k * ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
          matGenCLM m G.X (coordDerivCLM m j μ Φ)) x +
        iterCoordDeriv m α' (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
          G.act m t (coordDerivCLM m j ν Φ)) x +
        iterCoordDeriv m α' (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
          (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ ≤
        ‖x‖ ^ k * ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
          matGenCLM m G.X (coordDerivCLM m j μ Φ)) x‖ +
        ‖x‖ ^ k * ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
          G.act m t (coordDerivCLM m j ν Φ)) x‖ +
        ‖x‖ ^ k * ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
          (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ := by
      have hn : ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
            matGenCLM m G.X (coordDerivCLM m j μ Φ)) x +
          iterCoordDeriv m α' (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
            G.act m t (coordDerivCLM m j ν Φ)) x +
          iterCoordDeriv m α' (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
            (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ ≤
          ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
            matGenCLM m G.X (coordDerivCLM m j μ Φ)) x‖ +
          ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
            G.act m t (coordDerivCLM m j ν Φ)) x‖ +
          ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
            (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      calc ‖x‖ ^ k * _ ≤ ‖x‖ ^ k * (_ + _ + _) := mul_le_mul_of_nonneg_left hn (pow_nonneg (norm_nonneg x) k)
        _ = _ := by ring
    refine htri.trans ?_
    have hb1 : ‖x‖ ^ k * ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t (coordDerivCLM m j μ Φ) - coordDerivCLM m j μ Φ) -
        matGenCLM m G.X (coordDerivCLM m j μ Φ)) x‖ ≤ ε / 3 := h1 t ht0 ht1 x
    have hb2 : ‖x‖ ^ k * ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
        G.act m t (coordDerivCLM m j ν Φ)) x‖ ≤ ε / 3 := by
      rw [map_sum, _root_.sum_apply]
      calc ‖x‖ ^ k * ‖∑ ν : Fin 4, iterCoordDeriv m α'
              (((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
                G.act m t (coordDerivCLM m j ν Φ)) x‖
          ≤ ‖x‖ ^ k * ∑ ν : Fin 4, ‖iterCoordDeriv m α'
              (((((G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ : ℝ) : ℂ)) •
                G.act m t (coordDerivCLM m j ν Φ)) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg x) k)
        _ = ∑ ν : Fin 4, |(G.A t ν μ - (if ν = μ then 1 else 0)) / t - G.X ν μ| *
              (‖x‖ ^ k * ‖iterCoordDeriv m α' (G.act m t (coordDerivCLM m j ν Φ)) x‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
            rw [map_smul, _root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ ∑ ν : Fin 4, ((ε / 3) / (M₂_sum + 1)) * M₂ ν := Finset.sum_le_sum fun ν _ =>
            mul_le_mul (hδ₂_ν ν t ht0 (lt_of_lt_of_le ht2 ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ ν)))))
              (hM₂ ν t (ht2.le.trans (min_le_left _ _)) x) (by positivity) (by positivity)
        _ = ((ε / 3) / (M₂_sum + 1)) * M₂_sum := by rw [← Finset.mul_sum]
        _ ≤ ((ε / 3) / (M₂_sum + 1)) * (M₂_sum + 1) := by
            nlinarith [div_nonneg (by linarith : 0 ≤ ε / 3) (by linarith : 0 ≤ M₂_sum + 1)]
        _ = ε / 3 := div_mul_cancel₀ (ε / 3) (by linarith)
    have hb3 : ‖x‖ ^ k * ‖iterCoordDeriv m α' (∑ ν : Fin 4, ((G.X ν μ : ℝ) : ℂ) •
        (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ ≤ ε / 3 := by
      rw [map_sum, _root_.sum_apply]
      have ht_bd : |t| < (ε / 3) / (C₃ + 1) := lt_of_lt_of_le ht3 (min_le_right _ _)
      calc ‖x‖ ^ k * ‖∑ ν : Fin 4, iterCoordDeriv m α' (((G.X ν μ : ℝ) : ℂ) •
              (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖
          ≤ ‖x‖ ^ k * ∑ ν : Fin 4, ‖iterCoordDeriv m α' (((G.X ν μ : ℝ) : ℂ) •
              (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ)) x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (norm_nonneg x) k)
        _ = ∑ ν : Fin 4, |G.X ν μ| * (‖x‖ ^ k * ‖iterCoordDeriv m α' (G.act m t (coordDerivCLM m j ν Φ) - coordDerivCLM m j ν Φ) x‖) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ => ?_
            rw [map_smul, _root_.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ ∑ ν : Fin 4, |t| * C₃_ν ν := Finset.sum_le_sum fun ν _ => by
            let Ψ := coordDerivCLM m j ν Φ
            have hrew : G.act m t Ψ - Ψ =
                (t : ℂ) • (((t : ℂ)⁻¹ • (G.act m t Ψ - Ψ) - matGenCLM m G.X Ψ) + matGenCLM m G.X Ψ) := by
              rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht0), one_smul, sub_add_cancel]
            have hstep : ‖x‖ ^ k * ‖iterCoordDeriv m α' (G.act m t Ψ - Ψ) x‖ ≤
                |t| * (1 + SchwartzMap.seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X Ψ))) := by
              rw [hrew, map_smul, map_add, _root_.smul_apply, _root_.add_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
              have hsem := SchwartzMap.le_seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X Ψ)) x
              rw [norm_iteratedFDeriv_zero] at hsem
              have hih := hδ₃_ν ν t ht0 (lt_of_lt_of_le ht3 ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ ν)))) x
              calc ‖x‖ ^ k * (|t| * ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t Ψ - Ψ) - matGenCLM m G.X Ψ) x +
                      iterCoordDeriv m α' (matGenCLM m G.X Ψ) x‖)
                  ≤ |t| * (‖x‖ ^ k * ‖iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t Ψ - Ψ) - matGenCLM m G.X Ψ) x‖ +
                      ‖x‖ ^ k * ‖iterCoordDeriv m α' (matGenCLM m G.X Ψ) x‖) := by
                    have hna := norm_add_le (iterCoordDeriv m α' ((t : ℂ)⁻¹ • (G.act m t Ψ - Ψ) - matGenCLM m G.X Ψ) x)
                      (iterCoordDeriv m α' (matGenCLM m G.X Ψ) x)
                    have hm := mul_le_mul_of_nonneg_left hna (mul_nonneg (pow_nonneg (norm_nonneg x) k) (abs_nonneg t))
                    linarith
                _ ≤ |t| * (1 + SchwartzMap.seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X Ψ))) :=
                    mul_le_mul_of_nonneg_left (add_le_add hih hsem) (abs_nonneg t)
            calc |G.X ν μ| * (‖x‖ ^ k * ‖iterCoordDeriv m α' (G.act m t Ψ - Ψ) x‖)
                ≤ |G.X ν μ| * (|t| * (1 + SchwartzMap.seminorm ℂ k 0 (iterCoordDeriv m α' (matGenCLM m G.X Ψ)))) :=
                  mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
              _ = |t| * C₃_ν ν := by dsimp only [C₃_ν, Ψ]; ring
        _ = |t| * C₃ := by rw [← Finset.mul_sum]
        _ ≤ ((ε / 3) / (C₃ + 1)) * (C₃ + 1) := by nlinarith [abs_nonneg t]
        _ = ε / 3 := div_mul_cancel₀ (ε / 3) (by linarith)
    linarith

/-- Strong Schwartz-topology differentiability of a smooth one-parameter matrix group at `t = 0`. -/
theorem tendsto_act_deriv {m : ℕ} (Φ : SchwartzConfig m) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (G.act m t Φ - Φ)) (𝓝[≠] (0 : ℝ))
      (𝓝 (matGenCLM m G.X Φ)) := by
  rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
  intro ⟨k, N⟩ r hr
  let cnt : ℕ := Fintype.card (Fin N → Fin m × Fin 4)
  let ε : ℝ := r / (2 * ((cnt : ℝ) + 1))
  have hε : 0 < ε := by positivity
  choose δ_α hδ_α_pos hδ_α using fun α : Fin N → Fin m × Fin 4 =>
    tendsto_iterCoordDeriv_diffQuot G N α k Φ ε hε
  let δ : ℝ := if hne : (Finset.univ : Finset (Fin N → Fin m × Fin 4)).Nonempty then
    Finset.univ.inf' hne δ_α else 1
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun α _ => hδ_α_pos α
    · exact zero_lt_one
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) hδ)) fun t ht => ?_
  have ht0 : t ≠ 0 := ht.1
  have htδ : |t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht.2
  have hsem : SchwartzMap.seminorm ℂ k N ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) ≤ (cnt : ℝ) * ε := by
    refine SchwartzMap.seminorm_le_bound ℂ k N _ (by positivity) fun x => ?_
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_le_sum_iterCoordDeriv N _ x)
      (pow_nonneg (norm_nonneg x) k)).trans ?_
    rw [Finset.mul_sum]
    calc ∑ α : Fin N → Fin m × Fin 4, ‖x‖ ^ k * ‖iterCoordDeriv m α ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ) x‖
        ≤ ∑ _α : Fin N → Fin m × Fin 4, ε := Finset.sum_le_sum fun α _ => by
          have hne : (Finset.univ : Finset (Fin N → Fin m × Fin 4)).Nonempty := ⟨α, Finset.mem_univ α⟩
          have htα : |t| < δ_α α := lt_of_lt_of_le htδ (by dsimp only [δ]; rw [dif_pos hne]; exact Finset.inf'_le δ_α (Finset.mem_univ α))
          exact hδ_α α t ht0 htα x
      _ = (cnt : ℝ) * ε := by simp [cnt]
  calc SchwartzMap.seminorm ℂ k N ((t : ℂ)⁻¹ • (G.act m t Φ - Φ) - matGenCLM m G.X Φ)
      ≤ (cnt : ℝ) * ε := hsem
    _ < r := by
      dsimp only [ε]
      have hpos : (0 : ℝ) < 2 * ((cnt : ℝ) + 1) := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [Nat.cast_nonneg (α := ℝ) cnt]

/-- **Chain Rule for Tempered Distributions under One-Parameter Matrix Groups:**
For every `T : SchwartzConfig m →L[ℂ] ℂ`, `Φ : SchwartzConfig m`, and `t₀ : ℝ`,
`d/dt [T (G.act m t Φ)]|_{t = t₀} = T (matGenCLM m G.X (G.act m t₀ Φ))`. -/
theorem hasDerivAt_comp {m : ℕ} (T : SchwartzConfig m →L[ℂ] ℂ) (Φ : SchwartzConfig m) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => T (G.act m t Φ)) (T (matGenCLM m G.X (G.act m t₀ Φ))) t₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h0 : Tendsto (fun h : ℝ => T ((h : ℂ)⁻¹ • (G.act m h (G.act m t₀ Φ) - G.act m t₀ Φ)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (T (matGenCLM m G.X (G.act m t₀ Φ)))) :=
    (T.continuous.tendsto _).comp (G.tendsto_act_deriv (G.act m t₀ Φ))
  have hshift : Tendsto (fun t : ℝ => t - t₀) (𝓝[≠] t₀) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_sub_right t₀).tendsto t₀ |>.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t (ht : t ≠ t₀) => sub_ne_zero.mpr ht
  refine (h0.comp hshift).congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  dsimp only [Function.comp_apply, slope_def_module]
  rw [map_smul, map_sub, ← G.act_add, sub_add_cancel, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]

end OneParamMatGroup4D

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
