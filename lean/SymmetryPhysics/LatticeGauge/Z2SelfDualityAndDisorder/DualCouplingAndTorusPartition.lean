/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Dualities.WegnerDuality4DZ2

/-!
# 4D `ℤ₂` Dual Coupling Properties, Flat-Sector Counting, and Torus Partition Sandwich

Extends `WegnerDuality4DZ2.lean` with:

1. **Dual Coupling Monotonicity & Self-Dual Point Bounds:**
   Strict antitone monotonicity of `dualBeta β = -(1/2) log(tanh β)` on `(0, ∞)` and explicit
   numerical enclosure `0.44 < betaCrit < 0.45` for the unique self-dual coupling
   `betaCrit = (1/2) log(1 + √2)`.
2. **Exact Flat-Sector Counting & Finite-Torus Partition-Function Sandwich (`∀ L, ∀ β > 0`):**
   - `|H¹(T⁴; ℤ₂)| = 16`, `|H²(T⁴; ℤ₂)| = 64`, and `|ker d₁| = 16 * 2^(|V| - 1)`.
   - Universal twisted bound `0 < Z_T4 L β B ≤ Z_T4 L β 0` for every `β ≥ 0` and `B : C2 L`.
   - Exact periodic-torus partition-function self-duality sandwich
     `(1 / 8) * Z_T4 L β 0 ≤ (sinh (2 * β)) ^ (3 * |V|) * Z_T4 L (dualBeta β) 0 ≤ 8 * Z_T4 L β 0`,
     relating the untwisted periodic 4-torus partition function at `β` to the untwisted periodic
     4-torus partition function at `dualBeta β` via the `64` twisted `H²(T⁴; ℤ₂)` sectors.
3. **Reusable Torus Fourier Helpers:**
   Character orthogonality on `H²(T⁴; ℤ₂)`, coset fiber counting over `ker(d₁)`, and dual
   Boltzmann-weight conversion.
-/

namespace SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder

open scoped BigOperators
open SymmetryPhysics.LatticeGauge
open SymmetryPhysics.LatticeGauge.WegnerDuality4D

/-! ### 1. Strict Antitone Monotonicity of `dualBeta` and Enclosure `0.44 < betaCrit < 0.45` -/

lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_lt_div_iff₀ (Real.cosh_pos a) (Real.cosh_pos b)]
  have hsub : Real.sinh b * Real.cosh a - Real.sinh a * Real.cosh b = Real.sinh (b - a) := by
    rw [Real.sinh_sub]; ring
  have hpos : 0 < Real.sinh (b - a) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_lt_exp.mpr (show -(b - a) < b - a by linarith)]
  linarith

lemma tanh_pos_of_pos' {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  have := tanh_strictMono hβ
  rwa [Real.tanh_zero] at this

/-- `dualBeta` is strictly antitone on `(0, ∞)`. -/
theorem dualBeta_strictAntiOn : StrictAntiOn dualBeta (Set.Ioi 0) := by
  intro a ha b hb hab
  unfold dualBeta
  have hta : 0 < Real.tanh a := tanh_pos_of_pos' ha
  have hlt : Real.log (Real.tanh a) < Real.log (Real.tanh b) :=
    Real.log_lt_log hta (tanh_strictMono hab)
  linarith

theorem dualBeta_lt_dualBeta {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (h : β₁ < β₂) :
    dualBeta β₂ < dualBeta β₁ :=
  dualBeta_strictAntiOn hβ₁ (lt_trans hβ₁ h) h

theorem dualBeta_le_dualBeta {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (h : β₁ ≤ β₂) :
    dualBeta β₂ ≤ dualBeta β₁ := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact (dualBeta_lt_dualBeta hβ₁ hlt).le

theorem dualBeta_lt_iff {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    dualBeta β₁ < β₂ ↔ dualBeta β₂ < β₁ := by
  constructor
  · intro h
    have := dualBeta_lt_dualBeta (dualBeta_pos hβ₁) h
    rwa [dualBeta_involutive hβ₁] at this
  · intro h
    have := dualBeta_lt_dualBeta (dualBeta_pos hβ₂) h
    rwa [dualBeta_involutive hβ₂] at this

/-- Explicit numerical enclosure `0.44 < betaCrit < 0.45` for `betaCrit = (1/2) log(1 + √2)`. -/
theorem betaCrit_bounds : (0.44 : ℝ) < betaCrit ∧ betaCrit < 0.45 := by
  have hsq2_lo : (1.4142 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4142)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < 1.4143 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4143)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hLo : Real.exp 0.88 < 1 + Real.sqrt 2 := by
    have hb := Real.exp_bound (x := (0.88 : ℝ)) (by norm_num) (n := 7) (by norm_num)
    rw [abs_le] at hb
    have hsum : (∑ m ∈ Finset.range 7, (0.88 : ℝ) ^ m / (m.factorial : ℝ)) +
        |(0.88 : ℝ)| ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) < 2.4142 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
      norm_num
    linarith [hb.2]
  have hHi : 1 + Real.sqrt 2 < Real.exp 0.90 := by
    have hS := Real.sum_le_exp_of_nonneg (x := (0.90 : ℝ)) (by norm_num) 6
    have hval : (2.4143 : ℝ) < ∑ m ∈ Finset.range 6, (0.90 : ℝ) ^ m / (m.factorial : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    linarith
  have h1 : (0.88 : ℝ) < Real.log (1 + Real.sqrt 2) := by
    rw [← Real.log_exp 0.88]
    exact Real.log_lt_log (Real.exp_pos 0.88) hLo
  have h2 : Real.log (1 + Real.sqrt 2) < 0.90 := by
    rw [← Real.log_exp 0.90]
    exact Real.log_lt_log (by linarith) hHi
  unfold betaCrit
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Exact Flat-Sector Counting and Finite-Torus Partition-Function Sandwich -/

noncomputable instance instFintypeH1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Fintype (H1 L) :=
  Fintype.ofEquiv (Dir 1 → ZMod 2) (h1Equiv L).symm.toEquiv

/-- Exact number of flat `ℤ₂` holonomy sectors on `T⁴(L)`: `|H¹(T⁴; ℤ₂)| = 2⁴ = 16`. -/
theorem card_H1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Fintype.card (H1 L) = 16 := by
  rw [Fintype.card_congr (h1Equiv L).toEquiv, Fintype.card_fun, ZMod.card, card_dir_1]
  norm_num

/-- Exact factorization of flat configurations into gauge orbits times `16` holonomy sectors:
`|ker d₁| = 16 * 2^(|V| - 1)`. -/
theorem card_ker_d1_eq_16_mul (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Nat.card (LinearMap.ker (d1 L)) = 16 * 2 ^ (Fintype.card (Vertex L) - 1) := by
  have hV : 1 ≤ Fintype.card (Vertex L) := Fintype.card_pos
  rw [card_ker_d1 L]
  calc 2 ^ (Fintype.card (Vertex L) + 3)
      = 2 ^ (4 + (Fintype.card (Vertex L) - 1)) := by congr 1; omega
    _ = 16 * 2 ^ (Fintype.card (Vertex L) - 1) := by rw [pow_add]; norm_num

/-- For every `β ≥ 0` and every background 2-cochain `B : C2 L`, turning on `B` can only
decrease the periodic-torus partition function: `0 < Z_T4 L β B ≤ Z_T4 L β 0`. -/
theorem Z_T4_le_untwisted (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) (B : C2 L) :
    Z_T4 L β B ≤ Z_T4 L β 0 := by
  rw [Z_T4_high_temp_expansion, Z_T4_high_temp_expansion]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (pow_nonneg (Real.cosh_pos β).le _)
  have ht0 : 0 ≤ Real.tanh β := by
    rcases eq_or_lt_of_le hβ with rfl | hlt
    · simp
    · exact (tanh_pos_of_pos' hlt).le
  have hspin : z2Spin (dot L 2 S.1 B) ≤ 1 := by
    rcases z2_cases (dot L 2 S.1 B) with h | h <;> simp [z2Spin, h]
  have h0 : dot L 2 S.1 0 = 0 := by simp [dot]
  rw [h0, z2Spin_zero, one_mul]
  exact mul_le_of_le_one_left (pow_nonneg ht0 _) hspin

lemma Z_T4_H2_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : H2 L) :
    0 < Z_T4_H2 L β B := by
  induction B using Submodule.Quotient.induction_on with | _ Bsub =>
  exact Z_T4_pos L β Bsub.1

lemma Z_T4_H2_le_untwisted (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) (B : H2 L) :
    Z_T4_H2 L β B ≤ Z_T4 L β 0 := by
  induction B using Submodule.Quotient.induction_on with | _ Bsub =>
  exact Z_T4_le_untwisted L hβ Bsub.1

/-- **Exact Finite-Torus `T⁴(L)` Partition-Function Self-Duality Sandwich (`∀ L, ∀ β > 0`):**
combining `wegner_4d_gauging_identity` (which sums over all `64` twisted `H²(T⁴; ℤ₂)` sectors at
`β` to obtain the untwisted periodic-torus partition function at `dualBeta β`) with
`0 < Z_T4_H2 L β B ≤ Z_T4 L β 0` sandwiches `(sinh (2 * β)) ^ (3 * |V|) * Z_T4 L (dualBeta β) 0`
within a constant factor of `8` of `Z_T4 L β 0`, uniformly in `L` and `β > 0`. -/
theorem Z_T4_self_duality_sandwich (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) :
    (1 / 8 : ℝ) * Z_T4 L β 0 ≤
      (Real.sinh (2 * β)) ^ (3 * Fintype.card (Vertex L)) * Z_T4 L (dualBeta β) 0 ∧
    (Real.sinh (2 * β)) ^ (3 * Fintype.card (Vertex L)) * Z_T4 L (dualBeta β) 0 ≤
      8 * Z_T4 L β 0 := by
  have hC2half : Fintype.card (Cell L 2) / 2 = 3 * Fintype.card (Vertex L) := by
    have := card_cell_2_eq L; omega
  have hG := wegner_4d_gauging_identity L hβ
  rw [hC2half] at hG
  rw [← hG]
  have hLo : Z_T4 L β 0 ≤ ∑ B : H2 L, Z_T4_H2 L β B := by
    have h0 : Z_T4_H2 L β 0 = Z_T4 L β 0 := rfl
    rw [← h0]
    exact Finset.single_le_sum (fun B _ => (Z_T4_H2_pos L β B).le) (Finset.mem_univ (0 : H2 L))
  have hHi : ∑ B : H2 L, Z_T4_H2 L β B ≤ 64 * Z_T4 L β 0 := by
    calc ∑ B : H2 L, Z_T4_H2 L β B
        ≤ ∑ _B : H2 L, Z_T4 L β 0 := Finset.sum_le_sum fun B _ => Z_T4_H2_le_untwisted L hβ.le B
      _ = 64 * Z_T4 L β 0 := by
          rw [Finset.sum_const, Finset.card_univ, card_H2 L, nsmul_eq_mul]; norm_num
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Reusable Torus Fourier and Coset-Counting Helpers -/

lemma sum_z2Spin_h2Pairing_all (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (x : H2 L) :
    ∑ y : H2 L, z2Spin (h2Pairing L y x) = if x = 0 then 64 else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero, z2Spin_zero, Finset.sum_const, Finset.card_univ, card_H2, nsmul_eq_mul,
      mul_one, ↓reduceIte, Nat.cast_ofNat]
  · rw [if_neg hx]
    have hex : ∃ y₀ : H2 L, h2Pairing L x y₀ ≠ 0 := by
      by_contra hall; exact hx (h2Pairing_nondegenerate L (fun y => not_not.mp (not_exists.mp hall y)))
    rcases hex with ⟨y₀, hy₀⟩
    have hval : h2Pairing L y₀ x = 1 := by
      rw [h2Pairing_symm]; exact (z2_cases (h2Pairing L x y₀)).resolve_left hy₀
    let S := ∑ y : H2 L, z2Spin (h2Pairing L y x)
    have hneg : S = -S := by
      calc S = ∑ y : H2 L, z2Spin (h2Pairing L (y + y₀) x) :=
            (Fintype.sum_equiv (Equiv.addRight y₀) _ _ fun _ => rfl).symm
        _ = ∑ y : H2 L, -z2Spin (h2Pairing L y x) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [map_add, LinearMap.add_apply, hval, z2Spin_add, z2Spin_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

lemma sum_coset_eq_inv_card_ker_d1_all (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (B' : C2 L) (hB' : d2 L B' = 0) (f : C2 L → ℝ) :
    (∑ C : LinearMap.ker (d2 L), if mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'
        then f C.1 else 0) =
      (1 / (2 : ℝ) ^ (Fintype.card (Vertex L) + 3)) * ∑ a : C1 L, f (d1 L a + B') := by
  classical
  let φ : C1 L → LinearMap.ker (d2 L) := fun a =>
    ⟨d1 L a + B', by
      rw [LinearMap.mem_ker, map_add, hB', add_zero]
      exact congrFun (congrArg DFunLike.coe (d2_comp_d1 L)) a⟩
  have hfib : (∑ a : C1 L, f (d1 L a + B')) =
      ∑ C : LinearMap.ker (d2 L), ∑ a ∈ Finset.univ.filter (fun a : C1 L => φ a = C), f C.1 := by
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset (C1 L))) (g := φ) (f := fun a => f (φ a).1)]
    exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun a ha => by
      rw [(Finset.mem_filter.mp ha).2]
  have hcard_fib : ∀ C : LinearMap.ker (d2 L),
      (∑ a ∈ Finset.univ.filter (fun a : C1 L => φ a = C), f C.1) =
        (2 : ℝ) ^ (Fintype.card (Vertex L) + 3) *
          (if mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB' then f C.1 else 0) := by
    intro C
    by_cases hC : mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'
    · rw [if_pos hC, Finset.sum_const, nsmul_eq_mul]
      have hq : (Submodule.Quotient.mk C : H2 L) = Submodule.Quotient.mk ⟨B', hB'⟩ := hC
      rw [Submodule.Quotient.eq] at hq
      rcases hq with ⟨a₀, ha₀⟩
      have ha₀' : d1 L a₀ = C.1 - B' := ha₀
      have hφa₀ : φ a₀ = C := Subtype.ext (by
        change d1 L a₀ + B' = C.1; rw [ha₀', z2fun_sub_eq_add, add_assoc, z2fun_add_self, add_zero])
      have hcard : (Finset.univ.filter (fun a : C1 L => φ a = C)).card =
          2 ^ (Fintype.card (Vertex L) + 3) := by
        rw [← card_ker_d1 L, ← Fintype.card_eq_nat_card]
        refine Finset.card_bij (fun a ha => ⟨a + a₀, ?_⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => add_right_cancel (congrArg Subtype.val h)) ?_
        · rw [LinearMap.mem_ker, map_add]
          have hEq : d1 L a + B' = d1 L a₀ + B' :=
            congrArg Subtype.val ((Finset.mem_filter.mp ha).2.trans hφa₀.symm)
          rw [add_right_cancel hEq, z2fun_add_self]
        · intro k _
          refine ⟨k.1 + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ?_⟩, Subtype.ext ?_⟩
          · change d1 L (k.1 + a₀) + B' = C.1
            rw [map_add, LinearMap.mem_ker.mp k.2, zero_add]; exact congrArg Subtype.val hφa₀
          · change k.1 + a₀ + a₀ = k.1; rw [add_assoc, z2fun_add_self, add_zero]
      rw [hcard]; norm_cast
    · rw [if_neg hC, mul_zero]
      have hempty : Finset.univ.filter (fun a : C1 L => φ a = C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro a _ hφa; apply hC
        change (Submodule.Quotient.mk C : H2 L) = Submodule.Quotient.mk ⟨B', hB'⟩
        rw [Submodule.Quotient.eq]
        refine ⟨a, ?_⟩
        change d1 L a = C.1 - B'
        have hEq : d1 L a + B' = C.1 := congrArg Subtype.val hφa
        rw [← hEq, z2fun_sub_eq_add, add_assoc, z2fun_add_self, add_zero]
      rw [hempty, Finset.sum_empty]
  rw [hfib]; simp_rw [hcard_fib, ← Finset.mul_sum]
  have h2ne : (2 : ℝ) ^ (Fintype.card (Vertex L) + 3) ≠ 0 := by positivity
  field_simp [h2ne]

lemma tanh_pow_hammingWeight_eq_dual_boltzmann_all (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (F : C2 L) :
    (Real.tanh β) ^ hammingWeight F =
      Real.exp (-dualBeta β * Fintype.card (Cell L 2)) *
        ∏ p : Cell L 2, Real.exp (dualBeta β * z2Spin (F p)) := by
  have hexp_card : Real.exp (-dualBeta β * Fintype.card (Cell L 2)) =
      ∏ _p : Cell L 2, Real.exp (-dualBeta β) := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring
  have hprod_ite : ∏ p : Cell L 2, (if F p = 1 then Real.tanh β else 1) =
      (Real.tanh β) ^ hammingWeight F := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]
  rw [hexp_card, ← Finset.prod_mul_distrib, ← hprod_ite]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.exp_add]
  rcases z2_cases (F p) with h | h
  · simp [h, z2Spin_zero]
  · simp only [h, ↓reduceIte, z2Spin_one]
    have harg : -dualBeta β + dualBeta β * -1 = -2 * dualBeta β := by ring
    rw [harg, exp_neg_two_mul_dualBeta hβ]

lemma exp_z2Spin_char_all (β : ℝ) (x : ZMod 2) :
    Real.exp (β * z2Spin x) =
      Real.cosh β * ∑ s : ZMod 2, (if s = 1 then Real.tanh β else 1) * z2Spin (s * x) := by
  rw [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have hne : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
  simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_mul, z2Spin_zero, mul_one, one_mul]
  rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; field_simp [hne]

lemma sum_z2Spin_dot1_all (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (u : C1 L) :
    ∑ a : C1 L, z2Spin (dot L 1 u a) = if u = 0 then (2 : ℝ) ^ Fintype.card (Cell L 1) else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, z2Spin_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hu]
    rcases Function.ne_iff.mp hu with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (z2_cases (u i₀)).resolve_left hi₀
    let δ : C1 L := Pi.single (M := fun _ => ZMod 2) i₀ 1
    let S := ∑ a : C1 L, z2Spin (dot L 1 u a)
    have hneg : S = -S := by
      calc S = ∑ a : C1 L, z2Spin (dot L 1 u (a + δ)) :=
            (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl).symm
        _ = ∑ a : C1 L, -z2Spin (dot L 1 u a) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hδ : dot L 1 u δ = 1 := by
              unfold dot; rw [Finset.sum_eq_single i₀]
              · simp [δ, hui]
              · intro i _ hi; simp [δ, Pi.single_eq_of_ne hi]
              · intro hm; exact absurd (Finset.mem_univ i₀) hm
            rw [dot_add_right, hδ, z2Spin_add, z2Spin_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

lemma tor_duality_prefactor_alg (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β) (S_dual : ℝ) :
    (1 / 8 : ℝ) * ((Real.cosh β) ^ Fintype.card (Cell L 2) *
      (64 * (1 / (2 : ℝ) ^ (Fintype.card (Vertex L) + 3) *
        (Real.exp (-dualBeta β * Fintype.card (Cell L 2)) * S_dual)))) =
      (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) *
        ((1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) * S_dual) := by
  set V := Fintype.card (Vertex L)
  have hC1 : Fintype.card (Cell L 1) = 4 * V := by rw [card_cell]; rfl
  have hC2 : Fintype.card (Cell L 2) = 2 * (3 * V) := card_cell_2_eq L
  have hC2half : Fintype.card (Cell L 2) / 2 = 3 * V := by omega
  have hpair : (Real.cosh β * Real.exp (-dualBeta β)) ^ 2 = Real.sinh (2 * β) / 2 := by
    have hsq : Real.exp (-dualBeta β) ^ 2 = Real.tanh β := by
      rw [sq, ← Real.exp_add]
      have : -dualBeta β + -dualBeta β = -2 * dualBeta β := by ring
      rw [this, exp_neg_two_mul_dualBeta hβ]
    rw [mul_pow, hsq, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    field_simp [(Real.cosh_pos β).ne']
  have hcomb : (Real.cosh β) ^ Fintype.card (Cell L 2) *
      Real.exp (-dualBeta β * Fintype.card (Cell L 2)) =
      (Real.sinh (2 * β)) ^ (3 * V) / (2 : ℝ) ^ (3 * V) := by
    have hexp_pow : Real.exp (-dualBeta β * Fintype.card (Cell L 2)) =
        (Real.exp (-dualBeta β)) ^ Fintype.card (Cell L 2) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow, ← mul_pow, hC2, pow_mul, hpair, div_pow]
  have hpow2 : (1 / 8 : ℝ) * 64 * (1 / (2 : ℝ) ^ (V + 3)) * ((2 : ℝ) ^ (4 * V) / (2 : ℝ) ^ (3 * V)) = 1 := by
    have h1 : (2 : ℝ) ^ (4 * V) = (2 : ℝ) ^ V * (2 : ℝ) ^ (3 * V) := by rw [← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ (V + 3) = (2 : ℝ) ^ V * 8 := by rw [pow_add]; norm_num
    rw [h1, h2]
    have hne1 : (2 : ℝ) ^ V ≠ 0 := by positivity
    have hne2 : (2 : ℝ) ^ (3 * V) ≠ 0 := by positivity
    field_simp [hne1, hne2]; ring
  rw [hC2half, hC1]
  have h2ne : (2 : ℝ) ^ (4 * V) ≠ 0 := by positivity
  have hden : (2 : ℝ) ^ (3 * V) ≠ 0 := by positivity
  calc (1 / 8 : ℝ) * ((Real.cosh β) ^ Fintype.card (Cell L 2) *
        (64 * (1 / (2 : ℝ) ^ (V + 3) * (Real.exp (-dualBeta β * Fintype.card (Cell L 2)) * S_dual))))
      = (1 / 8 : ℝ) * 64 * (1 / (2 : ℝ) ^ (V + 3)) *
        ((Real.cosh β) ^ Fintype.card (Cell L 2) * Real.exp (-dualBeta β * Fintype.card (Cell L 2))) * S_dual := by ring
    _ = ((1 / 8 : ℝ) * 64 * (1 / (2 : ℝ) ^ (V + 3)) * ((2 : ℝ) ^ (4 * V) / (2 : ℝ) ^ (3 * V))) *
        ((Real.sinh (2 * β)) ^ (3 * V) * ((1 / (2 : ℝ) ^ (4 * V)) * S_dual)) := by
        rw [hcomb]; field_simp [h2ne, hden]
    _ = (Real.sinh (2 * β)) ^ (3 * V) * ((1 / (2 : ℝ) ^ (4 * V)) * S_dual) := by rw [hpow2, one_mul]

end SymmetryPhysics.LatticeGauge.Z2SelfDualityAndDisorder
