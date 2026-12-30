/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetAlgebra

/-!
# 2D Schwinger Model (`QED₂`): Tail Decay, Boundary Telescoping & All-Orders (`n ≥ 3`) Loop Vanishing

Proves that every higher-order (`n ≥ 3`) Schwinger-model fermion loop trace vanishes in the UV
cutoff limit `K → ∞`, directly from `diracModeMat` on `box2D K`:

1. **Uniform Momentum Lower Bounds & Operator Tail Decay (`pi_le_norm_pC`,
   `pi_mul_infNorm_le_norm_pC`, `norm_Tpow_le`, `norm_chiralTMat_pow_le`):**
   Establishes `π * max(|k₁|, |k₂|) ≤ ‖pC k‖` and `O((L - m R)^{-m})` entry decay for both
   `Tpow R Ahat m` and `(chiralTMat K Ahat)^m`.
2. **Exact Interior Agreement (`chiralTMat_pow_eq_Tpow_interior`):**
   On `box2D (K - m * R)`, finite-box matrix powers agree identically with infinite-lattice powers.
3. **All-Orders (`n ≥ 3`) Loop Vanishing (`tendsto_chiralTMat_trace_pow_zero`,
   `tendsto_diracPropPert_trace_pow_zero`):**
   Telescopes `(n - 1) T^n = [M, T^{n - 1}]` on `box2D (K - n R)` to a boundary strip of `O(K)`
   points with entries `O(K^{-(n - 1)})`, yielding `Tr((D_K(0)⁻¹ V_K(A))^n) → 0` for every `n ≥ 3`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open Filter Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Uniform lower bounds `π ≤ ‖pC k‖` and `π * max(|k₁|, |k₂|) ≤ ‖pC k‖` on `ℤ²`. -/
theorem pi_le_norm_pC (k : ℤ × ℤ) : Real.pi ≤ ‖pC k‖ := by
  have h1 := pi_sq_le_normSq2D_antiperiodic k
  have hns : ‖pC k‖ ^ 2 = normSq2D (diracMomentum antiperiodicTwist k) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pC, normSq2D]; ring
  nlinarith [Real.pi_pos, norm_nonneg (pC k)]

theorem pi_mul_infNorm_le_norm_pC (k : ℤ × ℤ) :
    Real.pi * (max k.1.natAbs k.2.natAbs : ℝ) ≤ ‖pC k‖ := by
  have hre : Real.pi * (k.1.natAbs : ℝ) ≤ ‖pC k‖ := by
    have h1 : (k.1.natAbs : ℤ) ≤ |2 * k.1 - 1| := by
      rcases le_or_gt k.1 0 with h | h
      · rw [Int.ofNat_natAbs_of_nonpos h, abs_of_nonpos (by omega)]; omega
      · rw [Int.natAbs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
    have h2 : (k.1.natAbs : ℝ) ≤ |2 * (k.1 : ℝ) - 1| := by
      have h1' : ((k.1.natAbs : ℤ) : ℝ) ≤ ((|2 * k.1 - 1| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa [Int.cast_abs] using h1'
    have h3 : Real.pi * (k.1.natAbs : ℝ) ≤ |(pC k).re| := by
      have hre_eq : (pC k).re = Real.pi * (2 * (k.1 : ℝ) - 1) := by
        simp [pC, diracMomentum, antiperiodicTwist]; ring
      rw [hre_eq, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    exact h3.trans (Complex.abs_re_le_norm _)
  have him : Real.pi * (k.2.natAbs : ℝ) ≤ ‖pC k‖ := by
    have h3 : Real.pi * (k.2.natAbs : ℝ) ≤ |(pC k).im| := by
      have him_eq : (pC k).im = 2 * Real.pi * (k.2 : ℝ) := by
        simp [pC, diracMomentum, antiperiodicTwist]
      have habs : |(k.2 : ℝ)| = (k.2.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [him_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), habs]
      nlinarith [Real.pi_pos]
    exact h3.trans (Complex.abs_im_le_norm _)
  rcases le_total (k.1.natAbs : ℝ) (k.2.natAbs : ℝ) with h | h
  · rw [max_eq_right h]; exact him
  · rw [max_eq_left h]; exact hre

/-- Tail decay bound: for `max(|k₁|, |k₂|) ≥ L > m * R`, `‖Tpow R Ahat m k l‖ ≤ (C_A / (π (L - m R)))^m`. -/
theorem norm_Tpow_le (R : ℕ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    ∀ (m L : ℕ), m * R < L → ∀ k l : ℤ × ℤ, L ≤ max k.1.natAbs k.2.natAbs →
      ‖Tpow R Ahat m k l‖ ≤
        ((∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖) / (Real.pi * ((L - m * R : ℕ) : ℝ))) ^ m := by
  intro m
  induction m with
  | zero => intro L _ k l _; simp only [Tpow, pow_zero]; split_ifs <;> simp
  | succ m ih =>
    intro L hL k l hk
    let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
    have hmR : (m + 1) * R = m * R + R := by ring
    have hL_sub : m * R < L - R := by omega
    have hpos_sub : (0 : ℝ) < Real.pi * ((L - (m + 1) * R : ℕ) : ℝ) :=
      mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
    have hp_ge : Real.pi * ((L - (m + 1) * R : ℕ) : ℝ) ≤ ‖pC k‖ := by
      have h1 : ((L - (m + 1) * R : ℕ) : ℝ) ≤ (max k.1.natAbs k.2.natAbs : ℝ) := by
        exact_mod_cast (show L - (m + 1) * R ≤ max k.1.natAbs k.2.natAbs by omega)
      exact (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le).trans (by
        simpa [Nat.cast_max] using pi_mul_infNorm_le_norm_pC k)
    have hstep : ∀ r ∈ box2D R, ‖kerT Ahat k (k - r) * Tpow R Ahat m (k - r) l‖ ≤
        (‖chiralAPlus Ahat r‖ / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) *
          (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ m := fun r hr => by
      have hkr : L - R ≤ max (k - r).1.natAbs (k - r).2.natAbs := by
        simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hr
        simp only [Prod.fst_sub, Prod.snd_sub]; omega
      have hih := ih (L - R) hL_sub (k - r) l hkr
      rw [show L - R - m * R = L - (m + 1) * R by omega] at hih
      rw [norm_mul, kerT, sub_sub_cancel, norm_div]
      exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hpos_sub hp_ge) hih
        (norm_nonneg _) (div_nonneg (norm_nonneg _) hpos_sub.le)
    unfold Tpow kProd
    calc ‖∑ r ∈ box2D R, kerT Ahat k (k - r) * Tpow R Ahat m (k - r) l‖
        ≤ ∑ r ∈ box2D R, ‖kerT Ahat k (k - r) * Tpow R Ahat m (k - r) l‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ box2D R, (‖chiralAPlus Ahat r‖ / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) *
            (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ m := Finset.sum_le_sum hstep
      _ = (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ (m + 1) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, pow_succ']

theorem sum_chiralAPlus_row_le {K R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) (k : ℤ × ℤ) :
    ∑ j : box2D K, ‖chiralAPlus Ahat (k - j.1)‖ ≤ ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖ := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (box2D K) (fun j => ‖chiralAPlus Ahat (k - j)‖)]
  rw [← Finset.sum_filter_of_ne (p := fun j => k - j ∈ box2D R) fun j _ hne => by
    by_contra hnot
    exact hne (by simp [chiralAPlus, hsupp 0 _ hnot, hsupp 1 _ hnot])]
  have hle : ∑ j ∈ (box2D K).filter (fun j => k - j ∈ box2D R), ‖chiralAPlus Ahat (k - j)‖ =
      ∑ r ∈ (box2D R).filter (fun r => k - r ∈ box2D K), ‖chiralAPlus Ahat r‖ :=
    Finset.sum_nbij' (fun j => k - j) (fun r => k - r)
      (fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.2, by simpa [sub_sub_cancel] using hj.1⟩)
      (fun r hr => by
        simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.2, by simpa [sub_sub_cancel] using hr.1⟩)
      (fun j _ => sub_sub_cancel k j) (fun r _ => sub_sub_cancel k r) (fun _ _ => rfl)
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _

theorem sum_chiralAPlus_col_le {K R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) (l : ℤ × ℤ) :
    ∑ j : box2D K, ‖chiralAPlus Ahat (j.1 - l)‖ ≤ ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖ := by
  rw [Finset.univ_eq_attach, Finset.sum_attach (box2D K) (fun j => ‖chiralAPlus Ahat (j - l)‖)]
  rw [← Finset.sum_filter_of_ne (p := fun j => j - l ∈ box2D R) fun j _ hne => by
    by_contra hnot
    exact hne (by simp [chiralAPlus, hsupp 0 _ hnot, hsupp 1 _ hnot])]
  have hle : ∑ j ∈ (box2D K).filter (fun j => j - l ∈ box2D R), ‖chiralAPlus Ahat (j - l)‖ =
      ∑ r ∈ (box2D R).filter (fun r => r + l ∈ box2D K), ‖chiralAPlus Ahat r‖ :=
    Finset.sum_nbij' (fun j => j - l) (fun r => r + l)
      (fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.2, by simpa [sub_add_cancel] using hj.1⟩)
      (fun r hr => by
        simp only [Finset.mem_filter] at hr ⊢; exact ⟨hr.2, by simpa [add_sub_cancel_right] using hr.1⟩)
      (fun j _ => sub_add_cancel j l) (fun r _ => add_sub_cancel_right r l) (fun _ _ => rfl)
  rw [hle]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _

/-- Same tail decay bound for the finite-box matrix power `(chiralTMat K Ahat)^m`. -/
theorem norm_chiralTMat_pow_le {R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ∀ (m K L : ℕ), m * R < L → ∀ (k l : box2D K), L ≤ max k.1.1.natAbs k.1.2.natAbs →
      ‖(chiralTMat K Ahat ^ m) k l‖ ≤
        ((∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖) / (Real.pi * ((L - m * R : ℕ) : ℝ))) ^ m := by
  intro m
  induction m with
  | zero => intro K L _ k l _; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    intro K L hL k l hk
    let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
    have hmR : (m + 1) * R = m * R + R := by ring
    have hL_sub : m * R < L - R := by omega
    have hpos_sub : (0 : ℝ) < Real.pi * ((L - (m + 1) * R : ℕ) : ℝ) :=
      mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega))
    have hp_ge : Real.pi * ((L - (m + 1) * R : ℕ) : ℝ) ≤ ‖pC k.1‖ := by
      have h1 : ((L - (m + 1) * R : ℕ) : ℝ) ≤ (max k.1.1.natAbs k.1.2.natAbs : ℝ) := by
        exact_mod_cast (show L - (m + 1) * R ≤ max k.1.1.natAbs k.1.2.natAbs by omega)
      exact (mul_le_mul_of_nonneg_left h1 Real.pi_pos.le).trans (by
        simpa [Nat.cast_max] using pi_mul_infNorm_le_norm_pC k.1)
    rw [pow_succ', Matrix.mul_apply]
    calc ‖∑ j : box2D K, chiralTMat K Ahat k j * (chiralTMat K Ahat ^ m) j l‖
        ≤ ∑ j : box2D K, ‖chiralTMat K Ahat k j * (chiralTMat K Ahat ^ m) j l‖ := norm_sum_le _ _
      _ ≤ ∑ j : box2D K, (‖chiralAPlus Ahat (k.1 - j.1)‖ / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) *
            (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ m := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hkj : k.1 - j.1 ∈ box2D R
          · have hj : L - R ≤ max j.1.1.natAbs j.1.2.natAbs := by
              simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hkj
              simp only [Prod.fst_sub, Prod.snd_sub] at hkj; omega
            have hih := ih K (L - R) hL_sub j l hj
            rw [show L - R - m * R = L - (m + 1) * R by omega] at hih
            rw [norm_mul, chiralTMat, Matrix.of_apply, norm_div]
            exact mul_le_mul (div_le_div_of_nonneg_left (norm_nonneg _) hpos_sub hp_ge) hih
              (norm_nonneg _) (div_nonneg (norm_nonneg _) hpos_sub.le)
          · have hz : chiralAPlus Ahat (k.1 - j.1) = 0 := by
              simp [chiralAPlus, hsupp 0 _ hkj, hsupp 1 _ hkj]
            simp [chiralTMat, hz]
      _ = (∑ j : box2D K, ‖chiralAPlus Ahat (k.1 - j.1)‖) /
            (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ)) *
            (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ m := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ (CA / (Real.pi * ((L - (m + 1) * R : ℕ) : ℝ))) ^ (m + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (sum_chiralAPlus_row_le hsupp k.1) hpos_sub.le) (by positivity)

/-- Exact interior agreement: for `k ∈ box2D (K - m * R)`, finite-box powers equal infinite-lattice powers. -/
theorem chiralTMat_pow_eq_Tpow_interior {R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ∀ (m K : ℕ), m * R ≤ K → ∀ (k l : box2D K), k.1 ∈ box2D (K - m * R) →
      (chiralTMat K Ahat ^ m) k l = Tpow R Ahat m k.1 l.1 := by
  intro m
  induction m with
  | zero =>
    intro K _ k l _
    simp only [pow_zero, Matrix.one_apply, Tpow]
    by_cases h : k = l
    · subst h; simp
    · simp [h, Subtype.ext_iff.not.mp h]
  | succ m ih =>
    intro K hK k l hk
    have hmR : (m + 1) * R = m * R + R := by ring
    rw [pow_succ', Matrix.mul_apply]
    unfold Tpow kProd
    have hmem : ∀ r ∈ box2D R, k.1 - r ∈ box2D K ∧ k.1 - r ∈ box2D (K - m * R) := fun r hr => by
      simp only [box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub] at hk hr ⊢
      omega
    rw [← Finset.sum_filter_of_ne (p := fun j : box2D K => k.1 - j.1 ∈ box2D R) fun j _ hne => by
      by_contra hnot
      exact hne (by simp [chiralTMat, chiralAPlus, hsupp 0 _ hnot, hsupp 1 _ hnot])]
    refine Finset.sum_nbij'
      (fun j => k.1 - j.1)
      (fun r => if hr : r ∈ box2D R then ⟨k.1 - r, (hmem r hr).1⟩ else k)
      (fun j hj => (Finset.mem_filter.mp hj).2)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, dif_pos hr]
        rwa [sub_sub_cancel])
      (fun j hj => by
        have hr : k.1 - j.1 ∈ box2D R := (Finset.mem_filter.mp hj).2
        simp only [dif_pos hr]; exact Subtype.ext (sub_sub_cancel k.1 j.1))
      (fun r hr => by simp only [dif_pos hr, sub_sub_cancel])
      (fun j hj => by
        have hr : k.1 - j.1 ∈ box2D R := (Finset.mem_filter.mp hj).2
        have hj_int : j.1 ∈ box2D (K - m * R) := by
          have := (hmem (k.1 - j.1) hr).2; rwa [sub_sub_cancel] at this
        rw [ih K (by omega) j l hj_int, sub_sub_cancel]
        rfl)

private lemma card_box2D_sdiff_le (a b : ℕ) (hab : b ≤ a) :
    ((box2D a \ box2D b).card : ℝ) ≤ 8 * ((a - b : ℕ) : ℝ) * ((a : ℝ) + 1) := by
  have hsub : box2D b ⊆ box2D a := fun x hx => by
    simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hx ⊢; omega
  have hcard : ∀ n : ℕ, (box2D n).card = (2 * n + 1) ^ 2 := fun n => by
    simp only [box2D, Finset.card_product, Int.card_Icc, sq]; congr 1 <;> omega
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard a, hcard b]
  have hdiff : ((2 * a + 1) ^ 2 - (2 * b + 1) ^ 2 : ℕ) = 4 * (a - b) * (a + b + 1) := by
    zify [hab, show (2 * b + 1) ^ 2 ≤ (2 * a + 1) ^ 2 by nlinarith]; ring
  rw [hdiff]; push_cast
  have hba : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
  nlinarith

private lemma card_box2D_shift_sdiff_le (L R : ℕ) {m : ℤ × ℤ} (hm : m ∈ box2D R) :
    (((box2D L).image (fun k => k - m) \ box2D L).card : ℝ) ≤
      8 * (R : ℝ) * ((L + R : ℕ) : ℝ) + 8 * (R : ℝ) := by
  have hsub : (box2D L).image (fun k => k - m) \ box2D L ⊆ box2D (L + R) \ box2D L := by
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_image] at hx ⊢
    rcases hx with ⟨⟨k, hk, rfl⟩, hxnot⟩
    refine ⟨?_, hxnot⟩
    simp only [box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub] at hk hm ⊢
    omega
  have hle : (((box2D L).image (fun k => k - m) \ box2D L).card : ℝ) ≤
      ((box2D (L + R) \ box2D L).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
  refine hle.trans ((card_box2D_sdiff_le (L + R) L (by omega)).trans_eq ?_)
  rw [Nat.add_sub_cancel_left]; ring

private lemma collar_trace_bound {n K R : ℕ} (hn : 3 ≤ n)
    (hK : 4 * (n + 1) * R + 4 ≤ K) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    let L := K - n * R
    let CA := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
    ‖∑ k ∈ (Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L),
        (chiralTMat K Ahat ^ n) k k‖ ≤
      16 * (n : ℝ) * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ n / (K : ℝ) := by
  intro L CA
  have h4nR : 4 * (n + 1) * R = 4 * (n * R) + 4 * R := by ring
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK4_le : (K : ℝ) / 4 ≤ ((L - n * R : ℕ) : ℝ) := by
    have : K ≤ 4 * (L - n * R) := by omega
    have h1 : (K : ℝ) ≤ 4 * ((L - n * R : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hcard : (((Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L)).card : ℝ) ≤
      16 * (n : ℝ) * ((R : ℝ) + 1) * (K : ℝ) := by
    have hle_sdiff : ((Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L)).card ≤
        (box2D K \ box2D L).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨k.2, (Finset.mem_filter.mp hk).2⟩
    have h1 : (((Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L)).card : ℝ) ≤
        8 * ((K - L : ℕ) : ℝ) * ((K : ℝ) + 1) :=
      (by exact_mod_cast hle_sdiff : _ ≤ ((box2D K \ box2D L).card : ℝ)).trans
        (card_box2D_sdiff_le K L (by omega))
    have hKL : ((K - L : ℕ) : ℝ) = (n : ℝ) * (R : ℝ) := by
      have : K - L = n * R := by omega
      exact_mod_cast this
    have hK1 : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      linarith
    rw [hKL] at h1
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity, show (0 : ℝ) ≤ (K : ℝ) by positivity]
  have hpt : ∀ k ∈ (Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L),
      ‖(chiralTMat K Ahat ^ n) k k‖ ≤ (4 * CA / (Real.pi * (K : ℝ))) ^ n := fun k hk => by
    have hkL : L ≤ max k.1.1.natAbs k.1.2.natAbs := by
      have hnot := (Finset.mem_filter.mp hk).2
      simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hnot; omega
    refine (norm_chiralTMat_pow_le hsupp n K L (by omega) k k hkL).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ n
    rw [show 4 * CA / (Real.pi * (K : ℝ)) = CA / (Real.pi * ((K : ℝ) / 4)) by
      field_simp [Real.pi_ne_zero, hKpos.ne']]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_pos Real.pi_pos (by linarith)) (mul_le_mul_of_nonneg_left hK4_le Real.pi_pos.le)
  have hinv : (K : ℝ) / (K : ℝ) ^ n ≤ (K : ℝ)⁻¹ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hK2 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ n := pow_le_pow_right₀ hK1 (by omega)
    rw [← one_div, div_le_div_iff₀ (pow_pos hKpos n) hKpos]; nlinarith
  calc ‖∑ k ∈ (Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L),
          (chiralTMat K Ahat ^ n) k k‖
      ≤ ∑ k ∈ (Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L),
          (4 * CA / (Real.pi * (K : ℝ))) ^ n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ = (((Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L)).card : ℝ) *
          ((4 * CA / Real.pi) ^ n / (K : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          show 4 * CA / (Real.pi * (K : ℝ)) = (4 * CA / Real.pi) / (K : ℝ) by ring, div_pow]
    _ ≤ (16 * (n : ℝ) * ((R : ℝ) + 1) * (K : ℝ)) * ((4 * CA / Real.pi) ^ n / (K : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (16 * (n : ℝ) * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ n) * ((K : ℝ) / (K : ℝ) ^ n) := by ring
    _ ≤ (16 * (n : ℝ) * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ n) * (K : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = 16 * (n : ℝ) * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ n / (K : ℝ) := by ring

private lemma interior_commutator_bound {n K R : ℕ} (hn : 3 ≤ n)
    (hK : 4 * (n + 1) * R + 4 ≤ K) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (h0 : ∀ μ, Ahat μ (0, 0) = 0)
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    let L := K - n * R
    let CA := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
    let CM := ∑ r ∈ box2D R, ‖chiralPotential Ahat r‖
    ‖∑ k ∈ box2D L, Tpow R Ahat n k k‖ ≤
      32 * CM * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ) := by
  intro L CA CM
  have h4nR : 4 * (n + 1) * R = 4 * (n * R) + 4 * R := by ring
  have hn1R : (n - 1) * R + R = n * R := by
    have : n - 1 + 1 = n := by omega
    calc (n - 1) * R + R = (n - 1 + 1) * R := by ring
      _ = n * R := by rw [this]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK4_le2 : (K : ℝ) / 4 ≤ ((L - R - (n - 1) * R : ℕ) : ℝ) := by
    have : K ≤ 4 * (L - R - (n - 1) * R) := by omega
    have h1 : (K : ℝ) ≤ 4 * ((L - R - (n - 1) * R : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hcomm : ((n - 1 : ℕ) : ℂ) * ∑ k ∈ box2D L, Tpow R Ahat n k k =
      ∑ r ∈ box2D R, chiralPotential Ahat r *
        ((∑ k ∈ (box2D L).image (fun k => k - r) \ box2D L, Tpow R Ahat (n - 1) k (k + r)) -
         (∑ k ∈ box2D L \ (box2D L).image (fun k => k - r), Tpow R Ahat (n - 1) k (k + r))) := by
    rw [Finset.mul_sum]
    have hterm : ∀ k ∈ box2D L, ((n - 1 : ℕ) : ℂ) * Tpow R Ahat n k k =
        (∑ r ∈ box2D R, chiralPotential Ahat r * Tpow R Ahat (n - 1) (k - r) k) -
        (∑ r ∈ box2D R, chiralPotential Ahat r * Tpow R Ahat (n - 1) k (k + r)) := fun k _ => by
      have hr := Tpow_commutator_recursion h0 hsupp (n - 1) (by omega) k k
      rw [show n - 1 + 1 = n by omega] at hr
      rw [hr]; congr 1
      · unfold kProd kerM; exact Finset.sum_congr rfl fun r _ => by rw [sub_sub_cancel]
      · unfold kProd kerM
        rw [← Finset.sum_filter_of_ne (p := fun s => -s ∈ box2D R) fun s _ hne => by
          by_contra hnot
          have hks : k - s - k = -s := by abel
          have hz : chiralPotential Ahat (k - s - k) = 0 := by
            rw [hks]; unfold chiralPotential; split_ifs with h0'
            · rfl
            · simp [chiralAPlus, hsupp 0 _ hnot, hsupp 1 _ hnot]
          exact hne (by rw [hz, mul_zero])]
        refine Finset.sum_nbij' (fun s => -s) (fun r => -r)
          (fun s hs => (Finset.mem_filter.mp hs).2)
          (fun r hr => by
            simp only [Finset.mem_filter, neg_neg]
            refine ⟨?_, hr⟩
            have hneg := neg_mem_box2D hr
            simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hneg ⊢
            have h1R : R ≤ (n - 1) * R := Nat.le_mul_of_pos_left R (by omega)
            omega)
          (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
          (fun s _ => by rw [show k - s - k = -s by abel, show k + (-s) = k - s by abel, mul_comm])
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm,
      Finset.sum_comm (s := box2D L), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    congr 1
    have himg : ∑ k ∈ box2D L, Tpow R Ahat (n - 1) (k - r) k =
        ∑ j ∈ (box2D L).image (fun k => k - r), Tpow R Ahat (n - 1) j (j + r) := by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)]
      exact Finset.sum_congr rfl fun k _ => by rw [sub_add_cancel]
    rw [himg]
    set A := (box2D L).image (fun k => k - r)
    set B := box2D L
    rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := A) (s₂ := B)),
      ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := A) (s₂ := B)),
      Finset.sdiff_inter_self_right, Finset.sdiff_inter_self_left]
    ring
  have hinv : (K : ℝ) / (K : ℝ) ^ (n - 1) ≤ (K : ℝ)⁻¹ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
    have hK2 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ (n - 1) := pow_le_pow_right₀ hK1 (by omega)
    rw [← one_div, div_le_div_iff₀ (pow_pos hKpos (n - 1)) hKpos]; nlinarith
  have hterm_bd : ∀ r ∈ box2D R,
      ‖chiralPotential Ahat r *
        ((∑ k ∈ (box2D L).image (fun k => k - r) \ box2D L, Tpow R Ahat (n - 1) k (k + r)) -
         (∑ k ∈ box2D L \ (box2D L).image (fun k => k - r), Tpow R Ahat (n - 1) k (k + r)))‖ ≤
      ‖chiralPotential Ahat r‖ *
        (32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ)) := fun r hr => by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hpt_bd : ∀ k : ℤ × ℤ, L - R ≤ max k.1.natAbs k.2.natAbs →
        ‖Tpow R Ahat (n - 1) k (k + r)‖ ≤ (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) := fun k hk => by
      refine (norm_Tpow_le R Ahat (n - 1) (L - R) (by omega) k (k + r) hk).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ (n - 1)
      rw [show 4 * CA / (Real.pi * (K : ℝ)) = CA / (Real.pi * ((K : ℝ) / 4)) by
        field_simp [Real.pi_ne_zero, hKpos.ne']]
      exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (mul_pos Real.pi_pos (by linarith)) (mul_le_mul_of_nonneg_left hK4_le2 Real.pi_pos.le)
    have hcard1 : (((box2D L).image (fun k => k - r) \ box2D L).card : ℝ) ≤
        16 * ((R : ℝ) + 1) * (K : ℝ) := by
      have h1 := card_box2D_shift_sdiff_le L R hr
      have hLR : ((L + R : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show L + R ≤ K by omega)
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      nlinarith [show (0 : ℝ) ≤ (R : ℝ) by positivity]
    have hcard2 : ((box2D L \ (box2D L).image (fun k => k - r)).card : ℝ) ≤
        16 * ((R : ℝ) + 1) * (K : ℝ) := by
      have heq : (box2D L \ (box2D L).image (fun k => k - r)).card =
          ((box2D L).image (fun k => k - r) \ box2D L).card := by
        have hsame : ((box2D L).image (fun k => k - r)).card = (box2D L).card :=
          Finset.card_image_of_injective _ (fun a b h => sub_left_injective h)
        have h1 := Finset.card_sdiff_add_card_inter (box2D L) ((box2D L).image (fun k => k - r))
        have h2 := Finset.card_sdiff_add_card_inter ((box2D L).image (fun k => k - r)) (box2D L)
        rw [Finset.inter_comm] at h2; omega
      rw [heq]; exact hcard1
    have hsum1 : ‖∑ k ∈ (box2D L).image (fun k => k - r) \ box2D L, Tpow R Ahat (n - 1) k (k + r)‖ ≤
        16 * ((R : ℝ) + 1) * (K : ℝ) * (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) := by
      calc _ ≤ ∑ _k ∈ (box2D L).image (fun k => k - r) \ box2D L,
              (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hpt_bd k (by
              have hnot := (Finset.mem_sdiff.mp hk).2
              simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hnot; omega))
        _ = (((box2D L).image (fun k => k - r) \ box2D L).card : ℝ) *
              (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard1 (by positivity)
    have hsum2 : ‖∑ k ∈ box2D L \ (box2D L).image (fun k => k - r), Tpow R Ahat (n - 1) k (k + r)‖ ≤
        16 * ((R : ℝ) + 1) * (K : ℝ) * (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) := by
      calc _ ≤ ∑ _k ∈ box2D L \ (box2D L).image (fun k => k - r),
              (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hpt_bd k (by
              have hnot := (Finset.mem_sdiff.mp hk).2
              have hnot' : k + r ∉ box2D L := fun h =>
                hnot (Finset.mem_image.mpr ⟨k + r, h, add_sub_cancel_right k r⟩)
              simp only [box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_add,
                Prod.snd_add] at hr hnot'; omega))
        _ = ((box2D L \ (box2D L).image (fun k => k - r)).card : ℝ) *
              (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard2 (by positivity)
    have hrew : 16 * ((R : ℝ) + 1) * (K : ℝ) * (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) +
        16 * ((R : ℝ) + 1) * (K : ℝ) * (4 * CA / (Real.pi * (K : ℝ))) ^ (n - 1) =
        (32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1)) * ((K : ℝ) / (K : ℝ) ^ (n - 1)) := by
      rw [show 4 * CA / (Real.pi * (K : ℝ)) = (4 * CA / Real.pi) / (K : ℝ) by ring, div_pow]; ring
    calc ‖_ - _‖ ≤ _ + _ := (norm_sub_le _ _).trans (add_le_add hsum1 hsum2)
      _ = (32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1)) * ((K : ℝ) / (K : ℝ) ^ (n - 1)) := hrew
      _ ≤ (32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1)) * (K : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ) := by ring
  have hnorm_comm : ‖((n - 1 : ℕ) : ℂ) * ∑ k ∈ box2D L, Tpow R Ahat n k k‖ ≤
      32 * CM * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ) := by
    rw [hcomm]
    calc ‖∑ r ∈ box2D R, _‖ ≤ ∑ r ∈ box2D R, _ := norm_sum_le _ _
      _ ≤ ∑ r ∈ box2D R, ‖chiralPotential Ahat r‖ *
            (32 * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ)) :=
          Finset.sum_le_sum hterm_bd
      _ = 32 * CM * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1) / (K : ℝ) := by
          rw [← Finset.sum_mul]; ring
  rw [norm_mul, Complex.norm_natCast] at hnorm_comm
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
  nlinarith [norm_nonneg (∑ k ∈ box2D L, Tpow R Ahat n k k)]

/-- **Exact All-Orders (`n ≥ 3`) Vanishing of the Chiral Fermion Loop Trace:**
for every `n ≥ 3` and every finite-mode gauge field `A` with zero harmonic mode (`Â_μ(0) = 0`),
`Tr((chiralTMat K Ahat)^n) → 0` as `K → ∞`. -/
theorem tendsto_chiralTMat_trace_pow_zero {n : ℕ} (hn : 3 ≤ n) (R : ℕ)
    {Ahat : Fin 2 → (ℤ × ℤ) → ℂ} (h0 : ∀ μ, Ahat μ (0, 0) = 0)
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    Tendsto (fun K : ℕ => Matrix.trace (chiralTMat K Ahat ^ n)) atTop (nhds 0) := by
  let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
  let CM : ℝ := ∑ r ∈ box2D R, ‖chiralPotential Ahat r‖
  let D : ℝ := 16 * (n : ℝ) * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ n +
    32 * CM * ((R : ℝ) + 1) * (4 * CA / Real.pi) ^ (n - 1)
  have hbound : ∀ᶠ K : ℕ in atTop,
      ‖Matrix.trace (chiralTMat K Ahat ^ n)‖ ≤ D / (K : ℝ) := by
    filter_upwards [eventually_ge_atTop (4 * (n + 1) * R + 4)] with K hK
    have h4nR : 4 * (n + 1) * R = 4 * (n * R) + 4 * R := by ring
    let L : ℕ := K - n * R
    have hsplit : Matrix.trace (chiralTMat K Ahat ^ n) =
        (∑ k ∈ box2D L, Tpow R Ahat n k k) +
        (∑ k ∈ (Finset.univ : Finset (box2D K)).filter (fun k => k.1 ∉ box2D L),
          (chiralTMat K Ahat ^ n) k k) := by
      unfold Matrix.trace
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (box2D K)) (fun k => k.1 ∈ box2D L)]
      congr 1
      refine Finset.sum_nbij' (fun k => k.1)
        (fun k => if hk : k ∈ box2D K then ⟨k, hk⟩ else ⟨(0, 0), zero_mem_box2D K⟩)
        (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun k hk => by
          have hkK : k ∈ box2D K := by
            simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
          simp [hkK, hk])
        (fun k _ => by simp [k.2])
        (fun k hk => by
          have hkK : k ∈ box2D K := by
            simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; omega
          simp [hkK])
        (fun k hk => chiralTMat_pow_eq_Tpow_interior hsupp n K (by omega) k k (Finset.mem_filter.mp hk).2)
    rw [hsplit]
    exact (norm_add_le _ _).trans
      ((add_le_add (interior_commutator_bound hn hK h0 hsupp)
        (collar_trace_bound hn hK hsupp)).trans_eq (by dsimp only [D]; ring))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- **Exact All-Orders (`n ≥ 3`) Vanishing of Schwinger-Model Fermion Loops on `T²`:**
for every `n ≥ 3`, every `e : ℝ`, every finite `F ⊆ ℤ² \ {(0, 0)}`, and every real finite-mode
gauge field `Ahat` supported on `F` (including all Hodge potentials `A = dχ + *dφ`),
`Tr((D_K(0)⁻¹ V_K(A))^n) → 0` as `K → ∞`. -/
theorem tendsto_diracPropPert_trace_pow_zero {n : ℕ} (hn : 3 ≤ n) (e : ℝ)
    (F : Finset (ℤ × ℤ)) (hF0 : (0, 0) ∉ F) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ F → Ahat μ m = 0)
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    Tendsto (fun K : ℕ =>
        Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ n))
      atTop (nhds 0) := by
  let R : ℕ := F.sup fun m => max m.1.natAbs m.2.natAbs
  have hFsub : ∀ m ∈ F, m ∈ box2D R := fun m hm => by
    have hle : max m.1.natAbs m.2.natAbs ≤ R :=
      Finset.le_sup (f := fun m : ℤ × ℤ => max m.1.natAbs m.2.natAbs) hm
    simp only [box2D, Finset.mem_product, Finset.mem_Icc]; omega
  have hsuppR : ∀ μ m, m ∉ box2D R → Ahat μ m = 0 := fun μ m hm =>
    hsupp μ m fun h => hm (hFsub m h)
  have h0 : ∀ μ, Ahat μ (0, 0) = 0 := fun μ => hsupp μ (0, 0) hF0
  simp_rw [trace_diracPropPert_pow _ n e hreal]
  have hlim := tendsto_chiralTMat_trace_pow_zero hn R h0 hsuppR
  have hre : Tendsto (fun K : ℕ => ((Matrix.trace (chiralTMat K Ahat ^ n)).re : ℂ)) atTop (nhds 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp ((Complex.continuous_re.tendsto 0).comp hlim)
    simpa [Function.comp_def] using h1
  simpa using (hre.const_mul (2 : ℂ)).const_mul ((-(e : ℂ)) ^ n)

end

end SymmetryPhysics.QFT2D.Schwinger2D
