/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.LatticeIntegralAsymptotic

/-!
# Exact Bare Massive Dirac Log-Divergence Asymptotic on the Antiperiodic Torus `T²(L₁, L₂)`

Proves the exact leading logarithmic UV divergence of the unrenormalized massive/massless Dirac
determinant ratio `Z_N^{bare}(m) = ∏_{k ∈ box2D N} (1 + m² / λ_k)` on `T²(L₁, L₂)` with
antiperiodic spin structure `ν = (1/2, 1/2)`:

1. **Exact antiperiodic lattice-sum asymptotic (`exists_apLapEig_inv_sum_asymptotic`):**
   by monotone unit-square integral comparison (`discrete_vs_rect_integral`,
   `rect_integral_asymptotic`) and 4-quadrant reflection symmetry, proves
   `∑_{k ∈ box2D N} (apLapEig L₁ L₂ k)⁻¹ = (L₁ L₂ / (2π)) log N + O(1)`.
2. **Exact bare log-determinant asymptotic & divergence (`exists_bareDetCutoff_log_asymptotic`,
   `tendsto_bareDetCutoff_atTop`):** proves for every `L₁, L₂ > 0` and every `m ∈ ℝ`,
   `log Z_N^{bare}(m) = (m² L₁ L₂ / (2π)) log N + O(1) = (m² L₁ L₂ / (4π)) log(N²) + O(1)`,
   and `Z_N^{bare}(m) → +∞` as `N → ∞` for every `m ≠ 0`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-- **Exact `(L₁ * L₂ / (2π)) log N + O(1)` Asymptotic for the Antiperiodic Lattice Sum:**
for every `L₁, L₂ > 0`, there exists `C(L₁, L₂)` such that for all `N ≥ 1`,
`|∑_{k ∈ box2D N} (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2π)) log N| ≤ C`. -/
theorem exists_apLapEig_inv_sum_asymptotic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ)| ≤ C := by
  let f : ℝ → ℝ → ℝ := fun x y => ((2 * Real.pi * x / L₁) ^ 2 + (2 * Real.pi * y / L₂) ^ 2)⁻¹
  have hLmin : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  have hLmax : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  set c_axis : ℝ := ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * (4 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
  have hsum_p2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
  have h1d_bd : ∀ (x : ℝ) (M : ℕ), 1 / 2 ≤ x →
      ∑ n ∈ Finset.range M, f x ((n : ℝ) + 1 / 2) ≤ c_axis ∧
      ∑ n ∈ Finset.range M, f ((n : ℝ) + 1 / 2) x ≤ c_axis ∧
      ∑ n ∈ Finset.Ico 1 M, f x (n : ℝ) ≤ c_axis ∧
      ∑ n ∈ Finset.Ico 1 M, f (n : ℝ) x ≤ c_axis := by
    intro x M hx
    have hcoeff : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
        f a b ≤ ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * (a ^ 2 + b ^ 2)⁻¹ := fun a b ha hb hpos => by
      dsimp [f]
      have h1 : (2 * Real.pi / max L₁ L₂) ^ 2 * a ^ 2 ≤ (2 * Real.pi * a / L₁) ^ 2 := by
        rw [show (2 * Real.pi * a / L₁) ^ 2 = (2 * Real.pi / L₁) ^ 2 * a ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hL₁ (le_max_left _ _)) 2) (sq_nonneg a)
      have h2 : (2 * Real.pi / max L₁ L₂) ^ 2 * b ^ 2 ≤ (2 * Real.pi * b / L₂) ^ 2 := by
        rw [show (2 * Real.pi * b / L₂) ^ 2 = (2 * Real.pi / L₂) ^ 2 * b ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by positivity) hL₂ (le_max_right _ _)) 2) (sq_nonneg b)
      have hab : 0 < a ^ 2 + b ^ 2 := by
        have : 0 < a ∨ 0 < b := by by_contra h; push Not at h; linarith
        rcases this with h | h <;> positivity
      rw [← mul_inv]
      exact inv_anti₀ (by positivity) (by linarith)
    have hpart_half : ∀ M : ℕ, ∑ n ∈ Finset.range M, (x ^ 2 + ((n : ℝ) + 1 / 2) ^ 2)⁻¹ ≤
        4 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun M => by
      have htsum_nn : 0 ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
        tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg ((n + 1 : ℕ) : ℝ))
      cases M with
      | zero => rw [Finset.sum_range_zero]; linarith
      | succ k =>
        rw [Finset.sum_range_succ']
        have h0 : (x ^ 2 + ((0 : ℕ) + 1 / 2) ^ 2)⁻¹ ≤ 4 := by
          rw [show (4 : ℝ) = (1 / 4)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) (by nlinarith)
        have hrest : ∑ n ∈ Finset.range k, (x ^ 2 + (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)⁻¹ ≤
            ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          calc ∑ n ∈ Finset.range k, (x ^ 2 + (((n + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)⁻¹
              ≤ ∑ n ∈ Finset.range k, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun n _ =>
                inv_anti₀ (by positivity) (by nlinarith [sq_nonneg x, Nat.cast_nonneg (α := ℝ) (n + 1)])
            _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := hsum_p2.sum_le_tsum _ fun _ _ => by positivity
        linarith
    have hpart_ico : ∀ M : ℕ, ∑ n ∈ Finset.Ico 1 M, (x ^ 2 + (n : ℝ) ^ 2)⁻¹ ≤
        4 + ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := fun M => by
      have h1 : ∑ n ∈ Finset.Ico 1 M, (x ^ 2 + (n : ℝ) ^ 2)⁻¹ ≤
          ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        calc ∑ n ∈ Finset.Ico 1 M, (x ^ 2 + (n : ℝ) ^ 2)⁻¹
            ≤ ∑ n ∈ Finset.Ico 1 M, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum fun n hn =>
              inv_anti₀ (pow_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hn).1) 2) (by nlinarith [sq_nonneg x])
          _ ≤ ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
              cases M with
              | zero => simp
              | succ k =>
                have hbi : ∑ n ∈ Finset.Ico 1 (k + 1), ((n : ℝ) ^ 2)⁻¹ =
                    ∑ n ∈ Finset.range k, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
                  Finset.sum_nbij' (fun n => n - 1) (fun m => m + 1)
                    (fun n hn => by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
                    (fun m hm => by simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢; omega)
                    (fun n hn => by simp only [Finset.mem_Ico] at hn; omega)
                    (fun _ _ => by omega)
                    (fun n hn => by
                      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
                      have : (n - 1 + 1 : ℕ) = n := by omega
                      rw [this])
                rw [hbi, Finset.sum_range_succ]; linarith [show (0 : ℝ) ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]
      linarith [hsum_p2.sum_le_tsum (Finset.range M) fun _ _ => by positivity]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ∑ n ∈ Finset.range M, f x ((n : ℝ) + 1 / 2)
          ≤ ∑ n ∈ Finset.range M, ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * (x ^ 2 + ((n : ℝ) + 1 / 2) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n _ => hcoeff x ((n : ℝ) + 1 / 2) (by linarith) (by positivity) (by positivity)
        _ = ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ∑ n ∈ Finset.range M, (x ^ 2 + ((n : ℝ) + 1 / 2) ^ 2)⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ c_axis := mul_le_mul_of_nonneg_left (hpart_half M) (by positivity)
    · calc ∑ n ∈ Finset.range M, f ((n : ℝ) + 1 / 2) x
          ≤ ∑ n ∈ Finset.range M, ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * (((n : ℝ) + 1 / 2) ^ 2 + x ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n _ => hcoeff ((n : ℝ) + 1 / 2) x (by positivity) (by linarith) (by positivity)
        _ = ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ∑ n ∈ Finset.range M, (x ^ 2 + ((n : ℝ) + 1 / 2) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ c_axis := mul_le_mul_of_nonneg_left (hpart_half M) (by positivity)
    · calc ∑ n ∈ Finset.Ico 1 M, f x (n : ℝ)
          ≤ ∑ n ∈ Finset.Ico 1 M, ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * (x ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n hn => hcoeff x (n : ℝ) (by linarith) (by positivity) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
        _ = ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ∑ n ∈ Finset.Ico 1 M, (x ^ 2 + (n : ℝ) ^ 2)⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ c_axis := mul_le_mul_of_nonneg_left (hpart_ico M) (by positivity)
    · calc ∑ n ∈ Finset.Ico 1 M, f (n : ℝ) x
          ≤ ∑ n ∈ Finset.Ico 1 M, ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ((n : ℝ) ^ 2 + x ^ 2)⁻¹ :=
            Finset.sum_le_sum fun n hn => hcoeff (n : ℝ) x (by positivity) (by linarith) (by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
        _ = ((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ∑ n ∈ Finset.Ico 1 M, (x ^ 2 + (n : ℝ) ^ 2)⁻¹ := by
            rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun n _ => by ring
        _ ≤ c_axis := mul_le_mul_of_nonneg_left (hpart_ico M) (by positivity)
  have hsym_quad : ∀ N : ℕ, 1 ≤ N →
      ∑ k ∈ symAPBox (N - 1), (apLapEig L₁ L₂ k)⁻¹ =
        4 * ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) := fun N hN => by
    have hIcc : Finset.Icc (-((N - 1 : ℕ) : ℤ) - 1) ((N - 1 : ℕ) : ℤ) =
        Finset.Ico (-(N : ℤ)) 0 ∪ Finset.Ico 0 (N : ℤ) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) 0) (Finset.Ico 0 (N : ℤ)) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Ico] at hm1 hm2; omega
    have h1d : ∀ g : ℤ → ℝ, (∀ m : ℤ, g (-1 - m) = g m) →
        ∑ m ∈ Finset.Icc (-((N - 1 : ℕ) : ℤ) - 1) ((N - 1 : ℕ) : ℤ), g m =
          2 * ∑ a ∈ Finset.range N, g (a : ℤ) := fun g hge => by
      rw [hIcc, Finset.sum_union hdisj]
      have hneg : ∑ m ∈ Finset.Ico (-(N : ℤ)) 0, g m = ∑ a ∈ Finset.range N, g (a : ℤ) :=
        Finset.sum_nbij' (fun m => (-1 - m).toNat) (fun a => -1 - (a : ℤ))
          (fun m hm => by simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
          (fun a ha => by simp only [Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega)
          (fun m hm => by simp only [Finset.mem_Ico] at hm; omega)
          (fun a _ => by omega)
          (fun m hm => by
            simp only [Finset.mem_Ico] at hm
            have hcast : (((-1 - m).toNat : ℕ) : ℤ) = -1 - m := by omega
            rw [hcast, hge])
      have hpos : ∑ m ∈ Finset.Ico 0 (N : ℤ), g m = ∑ a ∈ Finset.range N, g (a : ℤ) :=
        Finset.sum_nbij' (fun m => m.toNat) (fun a => (a : ℤ))
          (fun m hm => by simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega)
          (fun a ha => by simp only [Finset.mem_range, Finset.mem_Ico] at ha ⊢; omega)
          (fun m hm => by simp only [Finset.mem_Ico] at hm; omega)
          (fun _ _ => by omega)
          (fun m hm => by
            simp only [Finset.mem_Ico] at hm
            have : ((m.toNat : ℕ) : ℤ) = m := by omega
            rw [this])
      rw [hneg, hpos]; ring
    unfold symAPBox
    rw [Finset.sum_product]
    have hinner_eq : ∀ k₁ : ℤ,
        ∑ k₂ ∈ Finset.Icc (-((N - 1 : ℕ) : ℤ) - 1) ((N - 1 : ℕ) : ℤ), (apLapEig L₁ L₂ (k₁, k₂))⁻¹ =
          2 * ∑ b ∈ Finset.range N, (apLapEig L₁ L₂ (k₁, (b : ℤ)))⁻¹ := fun k₁ =>
      h1d (fun k₂ => (apLapEig L₁ L₂ (k₁, k₂))⁻¹) fun m => by
        congr 1; unfold apLapEig torusLapEig apTwist; push_cast; ring
    simp_rw [hinner_eq, ← Finset.mul_sum]
    rw [h1d (fun k₁ => ∑ b ∈ Finset.range N, (apLapEig L₁ L₂ (k₁, (b : ℤ)))⁻¹) fun m =>
      Finset.sum_congr rfl fun b _ => by
        congr 1; unfold apLapEig torusLapEig apTwist; push_cast; ring]
    have hrew : ∀ a b : ℕ, (apLapEig L₁ L₂ ((a : ℤ), (b : ℤ)))⁻¹ = f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) :=
      fun a b => by unfold apLapEig torusLapEig apTwist; dsimp [f]; push_cast; rfl
    simp_rw [hrew]; ring
  have hbdry : ∀ N : ℕ, 1 ≤ N →
      0 ≤ (∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹) - ∑ k ∈ symAPBox (N - 1), (apLapEig L₁ L₂ k)⁻¹ ∧
      (∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹) - ∑ k ∈ symAPBox (N - 1), (apLapEig L₁ L₂ k)⁻¹ ≤
        5 / (2 * Real.pi / max L₁ L₂) ^ 2 := fun N hN => by
    have hsub : symAPBox (N - 1) ⊆ box2D N := fun k hk => by
      simp only [symAPBox, box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine ⟨Finset.sum_nonneg fun k _ => inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le, ?_⟩
    have hcard : (box2D N \ symAPBox (N - 1)).card = 4 * N + 1 := by
      have hc1 : (box2D N).card = (2 * N + 1) ^ 2 := by
        have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [box2D, Finset.card_product, Int.card_Icc, h1, sq]
      have hc2 : (symAPBox (N - 1)).card = (2 * N) ^ 2 := by
        have h1 : (((N - 1 : ℕ) : ℤ) + 1 - (-((N - 1 : ℕ) : ℤ) - 1)).toNat = 2 * N := by omega
        rw [symAPBox, Finset.card_product, Int.card_Icc, h1, sq]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc1, hc2]
      have : (2 * N + 1) ^ 2 = (2 * N) ^ 2 + (4 * N + 1) := by ring
      omega
    have hterm : ∀ k ∈ box2D N \ symAPBox (N - 1),
        (apLapEig L₁ L₂ k)⁻¹ ≤ ((2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2)⁻¹ := fun k hk => by
      rw [Finset.mem_sdiff] at hk
      simp only [box2D, symAPBox, Finset.mem_product, Finset.mem_Icc] at hk
      have hcases : k.1 = (N : ℤ) ∨ k.2 = (N : ℤ) := by omega
      have hge : (2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2 ≤ apLapEig L₁ L₂ k := by
        unfold apLapEig torusLapEig apTwist
        rcases hcases with h | h
        · rw [h]; push_cast
          have h1 : (2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2 ≤ (2 * Real.pi * ((N : ℝ) + 1 / 2) / L₁) ^ 2 := by
            rw [show (2 * Real.pi * ((N : ℝ) + 1 / 2) / L₁) ^ 2 = (2 * Real.pi / L₁) ^ 2 * ((N : ℝ) + 1 / 2) ^ 2 by ring]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hL₁ (le_max_left _ _)) 2)
              (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]) (sq_nonneg _) (by positivity)
          linarith [sq_nonneg (2 * Real.pi * ((k.2 : ℝ) + 1 / 2) / L₂)]
        · rw [h]; push_cast
          have h2 : (2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2 ≤ (2 * Real.pi * ((N : ℝ) + 1 / 2) / L₂) ^ 2 := by
            rw [show (2 * Real.pi * ((N : ℝ) + 1 / 2) / L₂) ^ 2 = (2 * Real.pi / L₂) ^ 2 * ((N : ℝ) + 1 / 2) ^ 2 by ring]
            exact mul_le_mul (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hL₂ (le_max_right _ _)) 2)
              (by nlinarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]) (sq_nonneg _) (by positivity)
          linarith [sq_nonneg (2 * Real.pi * ((k.1 : ℝ) + 1 / 2) / L₁)]
      exact inv_anti₀ (by positivity) hge
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc ∑ k ∈ box2D N \ symAPBox (N - 1), (apLapEig L₁ L₂ k)⁻¹
        ≤ ∑ _k ∈ box2D N \ symAPBox (N - 1), ((2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = ((4 * N + 1 : ℕ) : ℝ) * ((2 * Real.pi / max L₁ L₂) ^ 2 * (N : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ 5 / (2 * Real.pi / max L₁ L₂) ^ 2 := by
          rw [mul_inv, show ((4 * N + 1 : ℕ) : ℝ) * (((2 * Real.pi / max L₁ L₂) ^ 2)⁻¹ * ((N : ℝ) ^ 2)⁻¹) =
              (((4 * N + 1 : ℕ) : ℝ) / (N : ℝ) ^ 2) / (2 * Real.pi / max L₁ L₂) ^ 2 by ring]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN))]
          push_cast; nlinarith
  set C_log : ℝ := (L₁ * L₂ / (2 * Real.pi)) *
    (|Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| + |Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| + Real.log 2) +
    (L₁ * L₂ / (Real.pi ^ 2)) * 2 + 20 * c_axis + 5 / (2 * Real.pi / max L₁ L₂) ^ 2 +
    ∑ k ∈ box2D 2, (apLapEig L₁ L₂ k)⁻¹ + (L₁ * L₂ / (2 * Real.pi)) * Real.log 2
  refine ⟨C_log, fun N hN => ?_⟩
  have hL_coeff : 4 * (L₁ * L₂ / (4 * Real.pi ^ 2)) * (Real.pi / 2) = L₁ * L₂ / (2 * Real.pi) := by
    field_simp [Real.pi_ne_zero]
  have hc_axis_nn : 0 ≤ c_axis := by
    dsimp [c_axis]
    exact mul_nonneg (by positivity) (add_nonneg (by norm_num)
      (tsum_nonneg fun n => inv_nonneg.mpr (sq_nonneg ((n + 1 : ℕ) : ℝ))))
  by_cases hN3 : 3 ≤ N
  · have hQ_bounds :
        (∫ x in (1 : ℝ)..(N : ℝ), ∫ y in (1 : ℝ)..(N : ℝ), f x y) - 2 * c_axis ≤
          ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ∧
        ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ≤
          (∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), ∫ y in (1 : ℝ)..((N - 1 : ℕ) : ℝ), f x y) + 4 * c_axis := by
      have hf_anti : ∀ {x₁ x₂ y₁ y₂ : ℝ}, 0 < x₁ → x₁ ≤ x₂ → 0 < y₁ → y₁ ≤ y₂ → f x₂ y₂ ≤ f x₁ y₁ :=
        fun {x₁ x₂ y₁ y₂} hx1 hx hy1 hy => by
          dsimp [f]; refine inv_anti₀ (by positivity) ?_
          have h1 := pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hL₁.le) 2
          have h2 := pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hL₂.le) 2
          linarith
      constructor
      · have hsub1 : ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) ≤
            ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) := by
          have h1 : Finset.Ico 1 N ⊆ Finset.range N := fun n hn => by
            simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
          calc ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ)
              ≤ ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                  hf_anti (by positivity) (by push_cast; linarith) (by positivity) (by push_cast; linarith)
            _ ≤ ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => Finset.sum_nonneg fun _ _ => by dsimp [f]; positivity)
                  |>.trans' (Finset.sum_le_sum fun a _ =>
                    Finset.sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by dsimp [f]; positivity)
        have hshift : ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) =
            ∑ a ∈ Finset.Ico 2 (N + 1), ∑ b ∈ Finset.Ico 2 (N + 1), f (a : ℝ) (b : ℝ) := by
          refine Finset.sum_nbij' (fun a => a + 1) (fun a => a - 1)
            (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
            (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
            (fun _ _ => by omega) (fun a ha => by simp only [Finset.mem_Ico] at ha; omega) fun a _ => ?_
          exact Finset.sum_nbij' (fun b => b + 1) (fun b => b - 1)
            (fun b hb => by simp only [Finset.mem_Ico] at hb ⊢; omega)
            (fun b hb => by simp only [Finset.mem_Ico] at hb ⊢; omega)
            (fun _ _ => by omega) (fun b hb => by simp only [Finset.mem_Ico] at hb; omega) fun _ _ => rfl
        have hfull : ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f (a : ℝ) (b : ℝ) ≤
            (∑ a ∈ Finset.Ico 2 (N + 1), ∑ b ∈ Finset.Ico 2 (N + 1), f (a : ℝ) (b : ℝ)) +
            (∑ b ∈ Finset.Ico 1 N, f (1 : ℝ) (b : ℝ)) + (∑ a ∈ Finset.Ico 1 N, f (a : ℝ) (1 : ℝ)) := by
          have hI1 : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hsub2 : Finset.Ico 2 N ⊆ Finset.Ico 2 (N + 1) := fun x hx => by
            simp only [Finset.mem_Ico] at hx ⊢; omega
          have houter : ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f (a : ℝ) (b : ℝ) =
              (∑ b ∈ Finset.Ico 1 N, f (1 : ℝ) (b : ℝ)) +
              ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 1 N, f (a : ℝ) (b : ℝ) := by
            conv_lhs => arg 1; rw [hI1]
            rw [Finset.sum_insert (by simp), Nat.cast_one]
          have hinner_split : ∀ a ∈ Finset.Ico 2 N,
              ∑ b ∈ Finset.Ico 1 N, f (a : ℝ) (b : ℝ) =
                f (a : ℝ) (1 : ℝ) + ∑ b ∈ Finset.Ico 2 N, f (a : ℝ) (b : ℝ) := fun a _ => by
            rw [hI1, Finset.sum_insert (by simp), Nat.cast_one]
          rw [houter, Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib]
          have h22 : ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f (a : ℝ) (b : ℝ) ≤
              ∑ a ∈ Finset.Ico 2 (N + 1), ∑ b ∈ Finset.Ico 2 (N + 1), f (a : ℝ) (b : ℝ) :=
            (Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by dsimp [f]; positivity).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => Finset.sum_nonneg fun _ _ => by dsimp [f]; positivity)
          have ha1 : ∑ a ∈ Finset.Ico 2 N, f (a : ℝ) (1 : ℝ) ≤ ∑ a ∈ Finset.Ico 1 N, f (a : ℝ) (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_Ico] at hx ⊢; omega)
              fun _ _ _ => by dsimp [f]; positivity
          linarith
        have hax := h1d_bd 1 N (by norm_num)
        have hrect_hi : ∫ x in (1 : ℝ)..(N : ℝ), ∫ y in (1 : ℝ)..(N : ℝ), f x y ≤
            ∑ a ∈ Finset.Ico 1 N, ∑ b ∈ Finset.Ico 1 N, f (a : ℝ) (b : ℝ) :=
          (discrete_vs_rect_integral hL₁ hL₂ (by omega : 2 ≤ N)).2
        linarith [hax.2.2.1, hax.2.2.2]
      · have hsplit0 : Finset.range N = insert 0 (insert 1 (Finset.Ico 2 N)) := by
          ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 N) := by simp
        have h1_not : (1 : ℕ) ∉ Finset.Ico 2 N := by simp
        have h22 : ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ≤
            ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), ∫ y in (1 : ℝ)..((N - 1 : ℕ) : ℝ), f x y := by
          have h1 : ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ≤
              ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f (a : ℝ) (b : ℝ) :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
              hf_anti (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp ha).1; omega)) (by linarith)
                (Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hb).1; omega)) (by linarith)
          have hshift : ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f (a : ℝ) (b : ℝ) =
              ∑ a ∈ Finset.Ico 1 (N - 1), ∑ b ∈ Finset.Ico 1 (N - 1), f ((a + 1 : ℕ) : ℝ) ((b + 1 : ℕ) : ℝ) := by
            refine Finset.sum_nbij' (fun a => a - 1) (fun a => a + 1)
              (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
              (fun a ha => by simp only [Finset.mem_Ico] at ha ⊢; omega)
              (fun a ha => by simp only [Finset.mem_Ico] at ha; omega) (fun _ _ => by omega) fun a ha => ?_
            have ha1 : (a - 1 + 1 : ℕ) = a := by have := (Finset.mem_Ico.mp ha).1; omega
            rw [ha1]
            exact Finset.sum_nbij' (fun b => b - 1) (fun b => b + 1)
              (fun b hb => by simp only [Finset.mem_Ico] at hb ⊢; omega)
              (fun b hb => by simp only [Finset.mem_Ico] at hb ⊢; omega)
              (fun b hb => by simp only [Finset.mem_Ico] at hb; omega) (fun _ _ => by omega) fun b hb => by
                have hb1 : (b - 1 + 1 : ℕ) = b := by have := (Finset.mem_Ico.mp hb).1; omega
                rw [hb1]
          exact (h1.trans_eq hshift).trans (discrete_vs_rect_integral hL₁ hL₂ (by omega : 2 ≤ N - 1)).1
        have hstep : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) ≤
            (∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.Ico 2 N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2)) +
            (∑ b ∈ Finset.range N, f (1 / 2) ((b : ℝ) + 1 / 2)) +
            (∑ b ∈ Finset.range N, f (3 / 2) ((b : ℝ) + 1 / 2)) +
            (∑ a ∈ Finset.range N, f ((a : ℝ) + 1 / 2) (1 / 2)) +
            (∑ a ∈ Finset.range N, f ((a : ℝ) + 1 / 2) (3 / 2)) := by
          have h0eq : ((0 : ℕ) : ℝ) + 1 / 2 = 1 / 2 := by norm_num
          have h1eq : ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 := by norm_num
          have houter : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) =
              (∑ b ∈ Finset.range N, f (1 / 2) ((b : ℝ) + 1 / 2)) +
              (∑ b ∈ Finset.range N, f (3 / 2) ((b : ℝ) + 1 / 2)) +
              ∑ a ∈ Finset.Ico 2 N, ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) := by
            conv_lhs => arg 1; rw [hsplit0]
            rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, h0eq, h1eq]; ring
          have hinner_split : ∀ a ∈ Finset.Ico 2 N,
              ∑ b ∈ Finset.range N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) =
                f ((a : ℝ) + 1 / 2) (1 / 2) + f ((a : ℝ) + 1 / 2) (3 / 2) +
                ∑ b ∈ Finset.Ico 2 N, f ((a : ℝ) + 1 / 2) ((b : ℝ) + 1 / 2) := fun a _ => by
            conv_lhs => arg 1; rw [hsplit0]
            rw [Finset.sum_insert h0_not, Finset.sum_insert h1_not, h0eq, h1eq]; ring
          rw [houter, Finset.sum_congr rfl hinner_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hsubI : Finset.Ico 2 N ⊆ Finset.range N := fun x hx => by
            simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
          have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsubI
            (f := fun a : ℕ => f ((a : ℝ) + 1 / 2) (1 / 2)) fun _ _ _ => by dsimp [f]; positivity
          have h4 := Finset.sum_le_sum_of_subset_of_nonneg hsubI
            (f := fun a : ℕ => f ((a : ℝ) + 1 / 2) (3 / 2)) fun _ _ _ => by dsimp [f]; positivity
          linarith
        have hax1 := h1d_bd (1 / 2) N le_rfl
        have hax2 := h1d_bd (3 / 2) N (by norm_num)
        linarith [hax1.1, hax1.2.1, hax2.1, hax2.2.1]
    have hrectN : (L₁ * L₂ / (4 * Real.pi ^ 2)) *
        ((Real.pi / 2) * Real.log (((N : ℝ) / max L₁ L₂) / max (1 / L₁) (1 / L₂)) - 2) ≤
        ∫ x in (1 : ℝ)..(N : ℝ), ∫ y in (1 : ℝ)..(N : ℝ), f x y :=
      (rect_integral_asymptotic hL₁ hL₂ (by omega : 2 ≤ N)).1
    have hrectNm1 : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), ∫ y in (1 : ℝ)..((N - 1 : ℕ) : ℝ), f x y ≤
        (L₁ * L₂ / (4 * Real.pi ^ 2)) *
          ((Real.pi / 2) * Real.log ((((N - 1 : ℕ) : ℝ) / min L₁ L₂) / min (1 / L₁) (1 / L₂))) :=
      (rect_integral_asymptotic hL₁ hL₂ (by omega : 2 ≤ N - 1)).2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hlog_lo : Real.log (((N : ℝ) / max L₁ L₂) / max (1 / L₁) (1 / L₂)) =
        Real.log (N : ℝ) - Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂)) := by
      rw [div_div, Real.log_div hNpos.ne' (by positivity)]
    have hlog_hi : Real.log ((((N - 1 : ℕ) : ℝ) / min L₁ L₂) / min (1 / L₁) (1 / L₂)) ≤
        Real.log (N : ℝ) - Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂)) := by
      rw [div_div, Real.log_div hNm1_pos.ne' (by positivity)]
      have : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hNm1_pos hNm1_le
      linarith
    rw [hlog_lo] at hrectN
    have hrectNm1' : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), ∫ y in (1 : ℝ)..((N - 1 : ℕ) : ℝ), f x y ≤
        (L₁ * L₂ / (4 * Real.pi ^ 2)) *
          ((Real.pi / 2) * (Real.log (N : ℝ) - Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂)))) :=
      hrectNm1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_hi (by positivity)) (by positivity))
    have hbd := hbdry N hN
    have hsq := hsym_quad N hN
    have h3 : 0 ≤ ∑ k ∈ box2D 2, (apLapEig L₁ L₂ k)⁻¹ :=
      Finset.sum_nonneg fun k _ => inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le
    have h4 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h5a : 0 ≤ |Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| := abs_nonneg _
    have h5b : 0 ≤ |Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| := abs_nonneg _
    have h6a : 0 ≤ 5 / (2 * Real.pi / max L₁ L₂) ^ 2 := by positivity
    have h6b : 0 ≤ L₁ * L₂ / (Real.pi ^ 2) * 2 := by positivity
    have h7 : 0 ≤ L₁ * L₂ / (2 * Real.pi) := by positivity
    rw [abs_le]
    have hlo_all : (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ) - C_log ≤
        ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ := by
      have h1 : 4 * ((L₁ * L₂ / (4 * Real.pi ^ 2)) *
          ((Real.pi / 2) * (Real.log (N : ℝ) - Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))) - 2)) =
          (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ) -
          (L₁ * L₂ / (2 * Real.pi)) * Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂)) -
          (L₁ * L₂ / (Real.pi ^ 2)) * 2 := by
        field_simp [Real.pi_ne_zero]
      have hmul_max : (L₁ * L₂ / (2 * Real.pi)) * Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂)) ≤
          (L₁ * L₂ / (2 * Real.pi)) * |Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) h7
      have hC_lo : (L₁ * L₂ / (2 * Real.pi)) * |Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| +
          (L₁ * L₂ / (Real.pi ^ 2)) * 2 + 8 * c_axis ≤ C_log := by
        dsimp [C_log]
        have hpos_m : 0 ≤ (L₁ * L₂ / (2 * Real.pi)) * (|Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| + Real.log 2) :=
          mul_nonneg h7 (add_nonneg h5b h4)
        have hpos_l : 0 ≤ (L₁ * L₂ / (2 * Real.pi)) * Real.log 2 := mul_nonneg h7 h4
        linarith
      linarith [hrectN, hQ_bounds.1, hbd.1, hsq, h1, hmul_max, hC_lo]
    have hhi_all : ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ≤
        (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ) + C_log := by
      have h1 : 4 * ((L₁ * L₂ / (4 * Real.pi ^ 2)) *
          ((Real.pi / 2) * (Real.log (N : ℝ) - Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))))) =
          (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ) -
          (L₁ * L₂ / (2 * Real.pi)) * Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂)) := by
        field_simp [Real.pi_ne_zero]
      have hmul_min : -((L₁ * L₂ / (2 * Real.pi)) * Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))) ≤
          (L₁ * L₂ / (2 * Real.pi)) * |Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂)))) h7
        linarith
      have hC_hi : (L₁ * L₂ / (2 * Real.pi)) * |Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| +
          16 * c_axis + 5 / (2 * Real.pi / max L₁ L₂) ^ 2 ≤ C_log := by
        dsimp [C_log]
        have hpos_m : 0 ≤ (L₁ * L₂ / (2 * Real.pi)) * (|Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| + Real.log 2) :=
          mul_nonneg h7 (add_nonneg h5a h4)
        have hpos_l : 0 ≤ (L₁ * L₂ / (2 * Real.pi)) * Real.log 2 := mul_nonneg h7 h4
        linarith
      linarith [hrectNm1', hQ_bounds.2, hbd.2, hsq, h1, hmul_min, hC_hi]
    constructor <;> linarith
  · have hN2 : N ≤ 2 := by omega
    have hsum_le : ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ≤ ∑ k ∈ box2D 2, (apLapEig L₁ L₂ k)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (box2D_mono hN2) fun k _ _ => inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le
    have hsum_nn : 0 ≤ ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ :=
      Finset.sum_nonneg fun k _ => inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    have hlog_le : Real.log (N : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by exact_mod_cast hN2)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hC_ge : ∑ k ∈ box2D 2, (apLapEig L₁ L₂ k)⁻¹ + (L₁ * L₂ / (2 * Real.pi)) * Real.log 2 ≤ C_log := by
      dsimp [C_log]
      have h1 : 0 ≤ (L₁ * L₂ / (2 * Real.pi)) *
          (|Real.log ((max L₁ L₂) * max (1 / L₁) (1 / L₂))| + |Real.log ((min L₁ L₂) * min (1 / L₁) (1 / L₂))| + Real.log 2) :=
        mul_nonneg (by positivity) (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) hlog2_nn)
      have h2 : 0 ≤ L₁ * L₂ / Real.pi ^ 2 * 2 := by positivity
      have h3 : 0 ≤ 5 / (2 * Real.pi / max L₁ L₂) ^ 2 := by positivity
      linarith
    rw [abs_le]
    have hcoeff : 0 ≤ L₁ * L₂ / (2 * Real.pi) := by positivity
    constructor <;> nlinarith

/-- **Exact Bare Log-Determinant Asymptotic on the Antiperiodic Torus `T²(L₁, L₂)`:**
for every `L₁, L₂ > 0` and every `m ∈ ℝ`, there exists `C(L₁, L₂, m)` such that for all `N ≥ 1`,
`|log Z_N^{bare}(m) - (m² L₁ L₂ / (2π)) log N| ≤ C`
(equivalently `|log Z_N^{bare}(m) - (m² L₁ L₂ / (4π)) log(N²)| ≤ C`). -/
theorem exists_bareDetCutoff_log_asymptotic {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (m : ℝ) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
          (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ)| ≤ C ∧
      |Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
          (m ^ 2 * (L₁ * L₂) / (4 * Real.pi)) * Real.log ((N : ℝ) ^ 2)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_apLapEig_inv_sum_asymptotic hL₁ hL₂
  let R : ℝ := (m ^ 4 / 2) * ∑' k : ℤ × ℤ, (apLapEig L₁ L₂ k)⁻¹ ^ 2
  refine ⟨m ^ 2 * C₀ + R, fun N hN => ?_⟩
  have hlog_eq : Real.log (bareDetCutoff L₁ L₂ apTwist N m) =
      vacuumCounterterm L₁ L₂ apTwist N m + ∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k := by
    have hpos : ∀ k ∈ box2D N, 0 < torusLapEig L₁ L₂ apTwist k := fun k _ => apLapEig_pos hL₁ hL₂ k
    have h1 := carlemanDetCutoff_eq_bare_mul_exp L₁ L₂ apTwist N m
    have h2 := carlemanDetCutoff_eq_exp_sum hpos m
    have hlog := congrArg Real.log (h1.symm.trans h2)
    rw [Real.log_mul (bareDetCutoff_pos hpos m).ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp] at hlog
    linarith
  have hrem : |∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k| ≤ R := by
    have hterm_le : ∀ k : ℤ × ℤ, |carlemanLogTerm L₁ L₂ apTwist m k| ≤
        (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := fun k => by
      have hu : 0 ≤ m ^ 2 / apLapEig L₁ L₂ k := div_nonneg (sq_nonneg m) (apLapEig_pos hL₁ hL₂ k).le
      have hb := log_one_add_sub_bounds hu
      change |Real.log (1 + m ^ 2 / apLapEig L₁ L₂ k) - m ^ 2 / apLapEig L₁ L₂ k| ≤ _
      rw [abs_of_nonpos hb.2]
      have hsq : (m ^ 2 / apLapEig L₁ L₂ k) ^ 2 / 2 = (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
        rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_pow]; ring
      linarith
    calc |∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k|
        ≤ ∑ k ∈ box2D N, |carlemanLogTerm L₁ L₂ apTwist m k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ box2D N, (m ^ 4 / 2) * (apLapEig L₁ L₂ k)⁻¹ ^ 2 := Finset.sum_le_sum fun k _ => hterm_le k
      _ = (m ^ 4 / 2) * ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ R := mul_le_mul_of_nonneg_left
          ((summable_apLapEig_inv_sq hL₁ hL₂).sum_le_tsum (box2D N) fun _ _ => sq_nonneg _) (by positivity)
  have hct : vacuumCounterterm L₁ L₂ apTwist N m = m ^ 2 * ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ := by
    unfold vacuumCounterterm apLapEig; simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  have hmain : |Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
      (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ)| ≤ m ^ 2 * C₀ + R := by
    have hsplit : Real.log (bareDetCutoff L₁ L₂ apTwist N m) -
        (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ) =
        m ^ 2 * (∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ)) +
        ∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k := by
      rw [hlog_eq, hct]; ring
    rw [hsplit]
    calc |m ^ 2 * (∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ)) +
            ∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k|
        ≤ |m ^ 2 * (∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ))| +
          |∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k| := abs_add_le _ _
      _ = m ^ 2 * |∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ - (L₁ * L₂ / (2 * Real.pi)) * Real.log (N : ℝ)| +
          |∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ apTwist m k| := by rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
      _ ≤ m ^ 2 * C₀ + R := add_le_add (mul_le_mul_of_nonneg_left (hC₀ N hN) (sq_nonneg m)) hrem
  have heq4 : (m ^ 2 * (L₁ * L₂) / (4 * Real.pi)) * Real.log ((N : ℝ) ^ 2) =
      (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ) := by
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  exact ⟨hmain, by rwa [heq4]⟩

/-- **Divergence of the Unrenormalized Massive Dirac Determinant Ratio for Every `m ≠ 0`:**
`Z_N^{bare}(m) = ∏_{k ∈ box2D N} (1 + m² / λ_k) → +∞` as `N → ∞`. -/
theorem tendsto_bareDetCutoff_atTop {L₁ L₂ m : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hm : m ≠ 0) :
    Tendsto (fun N : ℕ => bareDetCutoff L₁ L₂ apTwist N m) atTop atTop := by
  obtain ⟨C, hC⟩ := exists_bareDetCutoff_log_asymptotic hL₁ hL₂ m
  have hc_pos : 0 < m ^ 2 * (L₁ * L₂) / (2 * Real.pi) := div_pos (mul_pos (sq_pos_of_ne_zero hm) (mul_pos hL₁ hL₂)) (by positivity)
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (bareDetCutoff L₁ L₂ apTwist N m)) atTop atTop := by
    have hlow : Tendsto (fun N : ℕ => (m ^ 2 * (L₁ * L₂) / (2 * Real.pi)) * Real.log (N : ℝ) - C) atTop atTop := by
      have h1 := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos).atTop_add
        (tendsto_const_nhds (x := -C))
      simpa [sub_eq_add_neg] using h1
    exact tendsto_atTop_mono' atTop
      (eventually_ge_atTop 1 |>.mono fun N hN => by
        linarith [(abs_le.mp (hC N hN).1).1]) hlow
  have hexp := Real.tendsto_exp_atTop.comp hlog_atTop
  refine hexp.congr fun N => ?_
  exact Real.exp_log (bareDetCutoff_pos (fun k _ => apLapEig_pos hL₁ hL₂ k) m)

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
