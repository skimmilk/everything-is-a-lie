/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.AntiperiodicSzegoFredholm
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.CriticalThreshold4Pi

/-!
# Carleman (`det_2`) Regularization Definitions, Global Log Bounds & `O(1 / N²)` Spectral Tail

Defines the bare finite-cutoff massive Dirac determinant ratio, local vacuum-energy counterterm,
and Carleman-regularized determinant on `T²(L₁, L₂)`, and proves the global elementary Carleman
bounds and `O(1 / N²)` antiperiodic spectral UV tail estimate:

1. **Bare determinant, vacuum counterterm & Carleman factor (`bareDetCutoff`, `vacuumCounterterm`,
   `carlemanFactor`, `carlemanLogTerm`, `carlemanDetCutoff`, `carlemanDetCutoff_eq_bare_mul_exp`,
   `carlemanDetCutoff_eq_exp_sum`):** exact multiplicative/additive identities on `box2D N`.
2. **Global Carleman logarithm bound (`log_one_add_sub_bounds`):**
   `-(u² / 2) ≤ log(1 + u) - u ≤ 0` for ALL `u ≥ 0` (no small-`u` restriction).
3. **Antiperiodic `O(1 / N²)` UV tail (`apLapEig_ge_modeWeight`, `summable_apLapEig_inv_sq`,
   `apTailConst`, `tsum_apLapEig_inv_sq_tail_le`):** proves
   `∑'_{k ∉ box2D N} (apLapEig L₁ L₂ k)⁻² ≤ apTailConst L₁ L₂ / N²` for all `N ≥ 1`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Bare Determinant, Vacuum-Energy Counterterm & Carleman Factor -/

/-- Unrenormalized finite-cutoff massive/massless Dirac determinant ratio on `box2D N`:
`Z_N^{bare}(m; β) = ∏_{k ∈ box2D N} (1 + m² / λ_k(β))`. -/
def bareDetCutoff (L₁ L₂ : ℝ) (β : ℝ × ℝ) (N : ℕ) (m : ℝ) : ℝ :=
  ∏ k ∈ box2D N, (1 + m ^ 2 / torusLapEig L₁ L₂ β k)

/-- Exact local vacuum-energy counterterm on `box2D N`:
`E_N^{ct}(m; β) = ∑_{k ∈ box2D N} (m² / λ_k(β))`. -/
def vacuumCounterterm (L₁ L₂ : ℝ) (β : ℝ × ℝ) (N : ℕ) (m : ℝ) : ℝ :=
  ∑ k ∈ box2D N, m ^ 2 / torusLapEig L₁ L₂ β k

/-- Single-mode Carleman (`det_2`) regularized factor `(1 + m² / λ_k(β)) exp(-m² / λ_k(β))`. -/
def carlemanFactor (L₁ L₂ : ℝ) (β : ℝ × ℝ) (m : ℝ) (k : ℤ × ℤ) : ℝ :=
  (1 + m ^ 2 / torusLapEig L₁ L₂ β k) * Real.exp (-(m ^ 2 / torusLapEig L₁ L₂ β k))

/-- Single-mode Carleman log term `log(1 + m² / λ_k(β)) - m² / λ_k(β)`. -/
def carlemanLogTerm (L₁ L₂ : ℝ) (β : ℝ × ℝ) (m : ℝ) (k : ℤ × ℤ) : ℝ :=
  Real.log (1 + m ^ 2 / torusLapEig L₁ L₂ β k) - m ^ 2 / torusLapEig L₁ L₂ β k

/-- Carleman-regularized finite-cutoff massive Dirac determinant on `box2D N`:
`Z_N^{ren}(m; β) = ∏_{k ∈ box2D N} (1 + m² / λ_k(β)) exp(-m² / λ_k(β))`. -/
def carlemanDetCutoff (L₁ L₂ : ℝ) (β : ℝ × ℝ) (N : ℕ) (m : ℝ) : ℝ :=
  ∏ k ∈ box2D N, carlemanFactor L₁ L₂ β m k

/-- **Global Elementary Carleman Logarithm Bound (valid for ALL `u ≥ 0`):**
`-(u² / 2) ≤ log(1 + u) - u ≤ 0`. -/
theorem log_one_add_sub_bounds {u : ℝ} (hu : 0 ≤ u) :
    -(u ^ 2 / 2) ≤ Real.log (1 + u) - u ∧ Real.log (1 + u) - u ≤ 0 := by
  constructor
  · let g : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := fun t ht => by
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t
      have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using this
      refine ((hd1.sub (hasDerivAt_id t)).add hd2).congr_deriv ?_
      field_simp [h1t]; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have ht0 : 0 ≤ t := interior_subset ht
          positivity)
    have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    dsimp [g] at hge
    rw [show Real.log (1 + 0) - 0 + 0 ^ 2 / 2 = 0 by simp] at hge
    linarith
  · have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
    linarith

theorem carlemanDetCutoff_eq_bare_mul_exp (L₁ L₂ : ℝ) (β : ℝ × ℝ) (N : ℕ) (m : ℝ) :
    carlemanDetCutoff L₁ L₂ β N m =
      bareDetCutoff L₁ L₂ β N m * Real.exp (-vacuumCounterterm L₁ L₂ β N m) := by
  unfold carlemanDetCutoff carlemanFactor bareDetCutoff vacuumCounterterm
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]

theorem carlemanFactor_eq_exp_carlemanLogTerm {L₁ L₂ : ℝ} {β : ℝ × ℝ} {k : ℤ × ℤ}
    (hpos : 0 < torusLapEig L₁ L₂ β k) (m : ℝ) :
    carlemanFactor L₁ L₂ β m k = Real.exp (carlemanLogTerm L₁ L₂ β m k) := by
  unfold carlemanFactor carlemanLogTerm
  have h1 : 0 < 1 + m ^ 2 / torusLapEig L₁ L₂ β k := by positivity
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log h1]

theorem carlemanDetCutoff_eq_exp_sum {L₁ L₂ : ℝ} {β : ℝ × ℝ} {N : ℕ}
    (hpos : ∀ k ∈ box2D N, 0 < torusLapEig L₁ L₂ β k) (m : ℝ) :
    carlemanDetCutoff L₁ L₂ β N m = Real.exp (∑ k ∈ box2D N, carlemanLogTerm L₁ L₂ β m k) := by
  unfold carlemanDetCutoff
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk => carlemanFactor_eq_exp_carlemanLogTerm (hpos k hk) m

theorem bareDetCutoff_pos {L₁ L₂ : ℝ} {β : ℝ × ℝ} {N : ℕ}
    (hpos : ∀ k ∈ box2D N, 0 < torusLapEig L₁ L₂ β k) (m : ℝ) :
    0 < bareDetCutoff L₁ L₂ β N m :=
  Finset.prod_pos fun k hk => by have := hpos k hk; positivity

/-! ### 2. Antiperiodic Spectral Lower Bound & Exact `O(1 / N²)` Tail Estimate -/

/-- Exact comparison `c(L₁, L₂) * (1 + k₁² + k₂²) ≤ apLapEig L₁ L₂ k` on `ℤ × ℤ`. -/
theorem apLapEig_ge_modeWeight {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (k : ℤ × ℤ) :
    ((2 * Real.pi / max L₁ L₂) ^ 2 / 8) * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ≤ apLapEig L₁ L₂ k := by
  have hint : ∀ n : ℤ, ((n : ℝ) ^ 2 + 1) / 8 ≤ ((n : ℝ) + 1 / 2) ^ 2 := fun n => by
    have hprod : (0 : ℝ) ≤ (7 * (n : ℝ) + 1) * ((n : ℝ) + 1) := by
      by_cases hn : 0 ≤ n
      · have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        positivity
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        nlinarith
    nlinarith
  have hLmax : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  have hc1 : (2 * Real.pi / max L₁ L₂) ^ 2 ≤ (2 * Real.pi / L₁) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div_of_nonneg_left (by positivity) hL₁ (le_max_left L₁ L₂)
  have hc2 : (2 * Real.pi / max L₁ L₂) ^ 2 ≤ (2 * Real.pi / L₂) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact div_le_div_of_nonneg_left (by positivity) hL₂ (le_max_right L₁ L₂)
  unfold apLapEig torusLapEig apTwist
  have heq1 : (2 * Real.pi * ((k.1 : ℝ) + 1 / 2) / L₁) ^ 2 =
      (2 * Real.pi / L₁) ^ 2 * ((k.1 : ℝ) + 1 / 2) ^ 2 := by ring
  have heq2 : (2 * Real.pi * ((k.2 : ℝ) + 1 / 2) / L₂) ^ 2 =
      (2 * Real.pi / L₂) ^ 2 * ((k.2 : ℝ) + 1 / 2) ^ 2 := by ring
  rw [heq1, heq2]
  have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ((k.1 : ℝ) + 1 / 2))
  have h2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ((k.2 : ℝ) + 1 / 2))
  nlinarith [hint k.1, hint k.2, sq_nonneg (2 * Real.pi / max L₁ L₂)]

/-- Global summability of `(apLapEig L₁ L₂ k)⁻²` (`O(|k|⁻⁴)`) on `ℤ × ℤ`. -/
theorem summable_apLapEig_inv_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    Summable (fun k : ℤ × ℤ => (apLapEig L₁ L₂ k)⁻¹ ^ 2) := by
  have hLmax : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  set c : ℝ := (2 * Real.pi / max L₁ L₂) ^ 2 / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have h1d_nat : Summable (fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun n : ℕ => (((n : ℝ) ^ 2)⁻¹)) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hp.add (summable_of_ne_finset_zero (s := {0}) (f := fun n : ℕ => if n = 0 then (1 : ℝ) else 0)
        (fun b hb => by simp at hb; simp [hb])))
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) 2) (by linarith)
  have h1d_int : Summable (fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨by simpa using h1d_nat, ?_⟩
    simpa using h1d_nat
  have h2d : Summable (fun k : ℤ × ℤ => (1 + (k.1 : ℝ) ^ 2)⁻¹ * (1 + (k.2 : ℝ) ^ 2)⁻¹) :=
    h1d_int.mul_of_nonneg h1d_int (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (h2d.mul_left (c⁻¹ ^ 2))
  have hwpos : 0 < 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by positivity
  have hinv : (apLapEig L₁ L₂ k)⁻¹ ≤ (c * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos hc hwpos) (apLapEig_ge_modeWeight hL₁ hL₂ k)
  have hprod_le : (1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2) ≤ (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ), sq_nonneg ((k.1 : ℝ) ^ 2), sq_nonneg ((k.2 : ℝ) ^ 2)]
  calc (apLapEig L₁ L₂ k)⁻¹ ^ 2
      ≤ (c * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))⁻¹ ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le) hinv 2
    _ = c⁻¹ ^ 2 * ((1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ := by rw [mul_inv, mul_pow, ← inv_pow]
    _ ≤ c⁻¹ ^ 2 * ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hprod_le) (sq_nonneg _)
    _ = c⁻¹ ^ 2 * ((1 + (k.1 : ℝ) ^ 2)⁻¹ * (1 + (k.2 : ℝ) ^ 2)⁻¹) := by rw [mul_inv]

/-- Explicit `O(1 / N²)` constant for the UV tail `∑'_{k ∉ box2D N} (apLapEig L₁ L₂ k)⁻²`. -/
def apTailConst (L₁ L₂ : ℝ) : ℝ :=
  512 / (2 * Real.pi / max L₁ L₂) ^ 4

theorem apTailConst_pos {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (_hL₂ : 0 < L₂) : 0 < apTailConst L₁ L₂ := by
  have : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  unfold apTailConst; positivity

private lemma card_box2D_sdiff_asym (r : ℕ) : (box2D (r + 1) \ box2D r).card = 8 * (r + 1) := by
  have hcard : ∀ N : ℕ, (box2D N).card = (2 * N + 1) ^ 2 := fun N => by
    have h1 : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [box2D, Finset.card_product, Int.card_Icc, h1, sq]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (box2D_mono (Nat.le_succ r)), hcard, hcard]
  have h1 : (2 * (r + 1) + 1) ^ 2 = (2 * r + 1) ^ 2 + 8 * (r + 1) := by ring
  omega

/-- **Exact `O(1 / N²)` UV Tail Bound on `∑'_{k ∉ box2D N} (apLapEig L₁ L₂ k)⁻²`:**
for every `L₁, L₂ > 0` and every `N ≥ 1`,
`∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2 ≤ apTailConst L₁ L₂ / (N : ℝ) ^ 2`. -/
theorem tsum_apLapEig_inv_sq_tail_le {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2) ≤
      apTailConst L₁ L₂ / (N : ℝ) ^ 2 := by
  have hLmax : 0 < max L₁ L₂ := lt_max_of_lt_left hL₁
  set c : ℝ := (2 * Real.pi / max L₁ L₂) ^ 2 / 8
  have hc : 0 < c := by dsimp [c]; positivity
  have hshell : ∀ r : ℕ,
      ∑ k ∈ box2D (r + 1) \ box2D r, (apLapEig L₁ L₂ k)⁻¹ ^ 2 ≤
        apTailConst L₁ L₂ * (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun r => by
    have hterm : ∀ k ∈ box2D (r + 1) \ box2D r,
        (apLapEig L₁ L₂ k)⁻¹ ^ 2 ≤ (c * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 := fun k hk => by
      rw [Finset.mem_sdiff] at hk
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk
      have hsq : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        have hcases : k.1 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.1 ∨
            k.2 ≤ -((r + 1 : ℕ) : ℤ) ∨ ((r + 1 : ℕ) : ℤ) ≤ k.2 := by omega
        rcases hcases with h | h | h | h
        · have hr : (k.1 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.2 : ℝ)]
        · have hr : (k.2 : ℝ) ≤ -((r + 1 : ℕ) : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
        · have hr : ((r + 1 : ℕ) : ℝ) ≤ (k.2 : ℝ) := by exact_mod_cast h
          nlinarith [sq_nonneg (k.1 : ℝ)]
      have hge : c * ((r + 1 : ℕ) : ℝ) ^ 2 ≤ apLapEig L₁ L₂ k :=
        (mul_le_mul_of_nonneg_left hsq hc.le).trans (apLapEig_ge_modeWeight hL₁ hL₂ k)
      exact pow_le_pow_left₀ (inv_nonneg.mpr (apLapEig_pos hL₁ hL₂ k).le)
        (inv_anti₀ (by positivity) hge) 2
    calc ∑ k ∈ box2D (r + 1) \ box2D r, (apLapEig L₁ L₂ k)⁻¹ ^ 2
        ≤ ∑ _k ∈ box2D (r + 1) \ box2D r, (c * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 := Finset.sum_le_sum hterm
      _ = (8 * (r + 1 : ℕ) : ℝ) * (c * ((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ^ 2 := by
          rw [Finset.sum_const, card_box2D_sdiff_asym, nsmul_eq_mul]; push_cast; ring
      _ = apTailConst L₁ L₂ * (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
          unfold apTailConst; dsimp [c]
          field_simp [hLmax.ne', Real.pi_ne_zero, (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0)]; ring
  have hpart : ∀ K : ℕ, ∑ k ∈ box2D (N + K) \ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 ≤
      apTailConst L₁ L₂ / (N : ℝ) ^ 2 := fun K => by
    have hrec : ∑ k ∈ box2D (N + K) \ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 ≤
        apTailConst L₁ L₂ * ∑ r ∈ Finset.Ico N (N + K), (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
      induction K with
      | zero => simp
      | succ k ih =>
        have hdisj : Disjoint (box2D (N + k + 1) \ box2D (N + k)) (box2D (N + k) \ box2D N) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
        have hunion : box2D (N + (k + 1)) \ box2D N =
            (box2D (N + k + 1) \ box2D (N + k)) ∪ (box2D (N + k) \ box2D N) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · intro ⟨h1, h2⟩
            by_cases hmid : z ∈ box2D (N + k)
            · exact Or.inr ⟨hmid, h2⟩
            · exact Or.inl ⟨by simpa [Nat.add_assoc] using h1, hmid⟩
          · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
            · refine ⟨by simpa [Nat.add_assoc] using h1, fun hNmem => ?_⟩
              exact absurd (box2D_mono (Nat.le_add_right N k) hNmem) (by tauto)
            · exact ⟨box2D_mono (by omega : N + k ≤ N + (k + 1)) h1, h2⟩
        rw [hunion, Finset.sum_union hdisj, show N + (k + 1) = (N + k) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : N ≤ N + k), mul_add]
        linarith [hshell (N + k), ih]
    exact hrec.trans ((mul_le_mul_of_nonneg_left (sum_inv_cube_tail_le hN K)
      (apTailConst_pos hL₁ hL₂).le).trans_eq (div_eq_mul_inv _ _).symm)
  have hsum := summable_apLapEig_inv_sq hL₁ hL₂
  have heq : (∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2) =
      (∑' k : ℤ × ℤ, (apLapEig L₁ L₂ k)⁻¹ ^ 2) - ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 := by
    have hsplit := hsum.sum_add_tsum_compl (s := box2D N)
    have hsub : (∑' k : ↑(box2D N : Set (ℤ × ℤ))ᶜ, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2) =
        ∑' k : {k : ℤ × ℤ // k ∉ box2D N}, (apLapEig L₁ L₂ k.1)⁻¹ ^ 2 := rfl
    linarith
  rw [heq]
  have hlim : Tendsto (fun K : ℕ => ∑ k ∈ box2D (N + K) \ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2) atTop
      (nhds ((∑' k : ℤ × ℤ, (apLapEig L₁ L₂ k)⁻¹ ^ 2) - ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2)) := by
    have hsub_eq : ∀ K : ℕ, ∑ k ∈ box2D (N + K) \ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 =
        (∑ k ∈ box2D (N + K), (apLapEig L₁ L₂ k)⁻¹ ^ 2) - ∑ k ∈ box2D N, (apLapEig L₁ L₂ k)⁻¹ ^ 2 := fun K => by
      rw [← Finset.sum_sdiff (box2D_mono (Nat.le_add_right N K))]; ring
    simp_rw [hsub_eq]
    have hbox : Tendsto (fun K : ℕ => ∑ k ∈ box2D (N + K), (apLapEig L₁ L₂ k)⁻¹ ^ 2) atTop
        (nhds (∑' k : ℤ × ℤ, (apLapEig L₁ L₂ k)⁻¹ ^ 2)) := by
      refine hsum.hasSum.comp (tendsto_atTop_atTop.mpr fun s => ?_)
      refine ⟨s.sup (fun k => max k.1.natAbs k.2.natAbs), fun K hK k hk => ?_⟩
      have hle : max k.1.natAbs k.2.natAbs ≤ K :=
        (Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hk).trans hK
      simp only [box2D, Finset.mem_product, Finset.mem_Icc]
      have h1 : k.1.natAbs ≤ K := (le_max_left _ _).trans hle
      have h2 : k.2.natAbs ≤ K := (le_max_right _ _).trans hle
      omega
    exact hbox.sub_const _
  exact le_of_tendsto hlim (Eventually.of_forall hpart)

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
