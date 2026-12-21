/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Dualities.Torus4DCohomologyAndHodge
import EverythingIsALie.LatticeGauge.AbelianAndCluster.FiniteLatticeGaugeMeasure

/-!
# Wegner's Exact 4D Electric–Magnetic 1-Form Gauging Self-Duality for `ℤ₂` Lattice Gauge Theory

Formalizes **4D `ℤ₂` Wegner lattice gauge theory** coupled to flat background 2-form gauge
fields `B ∈ Z²(T⁴; ℤ₂)` on arbitrary periodic 4-tori `T⁴(L₀, L₁, L₂, L₃)` (`L : Fin 4 → ℕ`,
`∀ μ, NeZero (L μ)`, in particular `∀ μ, 2 ≤ L μ`):

1. **Twisted Partition Function & 1-Form Gauge Invariance:**
   `Z_T4 L β B := (1 / 2^|C¹|) * ∑_{a : C¹} ∏_{p : C²} exp(β * z2Spin (d₁ a p + B p))`,
   proving `Z_T4 L β (B + d₁ λ) = Z_T4 L β B`, so `Z_T4` descends cleanly to `H²(T⁴; ℤ₂)`.
2. **Exact High-Temperature / Character Expansion:**
   `Z_T4 L β B = (cosh β)^|C²| * ∑_{S ∈ ker(d₁ᵀ)} z2Spin ⟨S, B⟩ * (tanh β)^|S|`,
   rewritten via the Hodge star `hodge22 : ker(d₁ᵀ) ≃ₗ ker(d₂)` as a sum over flat 2-cocycles.
3. **Exact Wegner Dual Coupling & Unique Self-Dual Critical Point:**
   `dualBeta β := -(1/2) * log (tanh β)` satisfies `sinh(2β) * sinh(2β*) = 1`,
   `dualBeta (dualBeta β) = β` on `(0, ∞)`, and has unique fixed point
   `betaCrit = (1/2) * log (1 + √2)` where `sinh(2 * betaCrit) = 1`.
4. **Wegner's Exact 4D Electric–Magnetic 1-Form Gauging Self-Duality (`wegner_4d_twisted_duality`):**
   On every periodic 4-torus `T⁴(L)`, every `β > 0`, and every `[B'] ∈ H²(T⁴; ℤ₂)`:
   `(1 / 8) * ∑_{[B] ∈ H²} (-1)^⟨B, B'⟩_{T⁴} Z_{T⁴}(β; B) = (sinh (2β))^(|C²|/2) * Z_{T⁴}(β*; B')`.
   At `β = betaCrit`, `sinh(2 β_c) = 1`, so `Z_{T⁴}(β_c; ·)` is an exact eigenvector of the
   4D 1-form gauging Fourier transform with eigenvalue `1`.
-/

namespace EverythingIsALie.LatticeGauge.WegnerDuality4D

open scoped BigOperators
open EverythingIsALie.LatticeGauge

private instance instDecidableMemKerD1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidablePred (· ∈ LinearMap.ker (d1 L)) :=
  fun a => decidable_of_iff (d1 L a = 0) LinearMap.mem_ker.symm

private instance instDecidableMemKerD1T (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidablePred (· ∈ LinearMap.ker (d1T L)) :=
  fun S => decidable_of_iff (d1T L S = 0) LinearMap.mem_ker.symm

private instance instDecidableMemKerD2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidablePred (· ∈ LinearMap.ker (d2 L)) :=
  fun B => decidable_of_iff (d2 L B = 0) LinearMap.mem_ker.symm

noncomputable instance instDecidableEqH2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    DecidableEq (H2 L) :=
  Classical.decEq _

/-! ### 1. Hamming Weight, Twisted Partition Function, and 1-Form Gauge Invariance -/

/-- Hamming weight (number of `1`-entries) of a `ZMod 2`-valued function. -/
def hammingWeight {α : Type*} [Fintype α] (f : α → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x => f x = 1).card

lemma hammingWeight_hodge22 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (B : C2 L) :
    hammingWeight (hodge22 L B) = hammingWeight B := by
  unfold hammingWeight
  let e : Cell L 2 → Cell L 2 := fun c => (dirCompl2 c.1, -c.2)
  have he : ∀ c, e (e c) = c := fun ⟨I, x⟩ => by simp [e, dirCompl2_involutive]
  refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
  · intro c hc; rw [Finset.mem_filter] at hc ⊢; exact ⟨Finset.mem_univ _, hc.2⟩
  · intro c₁ _ c₂ _ h; rw [← he c₁, ← he c₂, h]
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨e c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he c⟩
    change B (e (e c)) = 1; rw [he c]; exact hc.2

/-- Normalized twisted 4D `ℤ₂` lattice gauge theory partition function on `T⁴(L)`
in the presence of a background 2-form gauge field `B : C²(T⁴)`. -/
noncomputable def Z_T4 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : C2 L) : ℝ :=
  (1 / (2 : ℝ) ^ Fintype.card (Cell L 1)) *
    ∑ a : C1 L, ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + B p))

theorem Z_T4_pos (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : C2 L) :
    0 < Z_T4 L β B := by
  unfold Z_T4
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩)

/-- **Exact Background 1-Form Gauge Invariance:** shifting `B ↦ B + d₁ λ` leaves `Z_T4` unchanged. -/
theorem Z_T4_gauge_invariant (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ)
    (B : C2 L) (lam : C1 L) :
    Z_T4 L β (B + d1 L lam) = Z_T4 L β B := by
  unfold Z_T4; congr 1
  refine Fintype.sum_equiv (Equiv.addRight lam) _ _ fun a =>
    Finset.prod_congr rfl fun p _ => ?_
  have harg : d1 L a p + (B + d1 L lam) p = d1 L (a + lam) p + B p := by
    simp only [Pi.add_apply, map_add]; ring
  change Real.exp (β * z2Spin (d1 L a p + (B + d1 L lam) p)) =
    Real.exp (β * z2Spin (d1 L (a + lam) p + B p))
  rw [harg]

/-- Twisted 4D `ℤ₂` partition function descended to flat background classes `[B] ∈ H²(T⁴; ℤ₂)`. -/
noncomputable def Z_T4_H2 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) : H2 L → ℝ :=
  Quotient.lift (fun B : LinearMap.ker (d2 L) => Z_T4 L β B.1) (by
    intro B₁ B₂ hrel
    rcases (Submodule.quotientRel_def (coboundarySubmodule L 1)).mp hrel with ⟨lam, hlam⟩
    have hEq : B₁.1 = B₂.1 + d1 L lam := by
      have h1 : B₁.1 + B₂.1 = d1 L lam := by simpa [z2fun_sub_eq_add] using hlam.symm
      calc B₁.1 = B₂.1 + (B₁.1 + B₂.1) := by
            rw [add_comm B₁.1 B₂.1, ← add_assoc, z2fun_add_self, zero_add]
        _ = B₂.1 + d1 L lam := by rw [h1]
    rw [hEq, Z_T4_gauge_invariant])

@[simp]
lemma Z_T4_H2_mk (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : C2 L) (hB : d2 L B = 0) :
    Z_T4_H2 L β (mkH2 L B hB) = Z_T4 L β B := rfl

/-! ### 2. Exact High-Temperature / Character Expansion on `T⁴` -/

private lemma exp_z2Spin_char_expansion (β : ℝ) (x : ZMod 2) :
    Real.exp (β * z2Spin x) =
      Real.cosh β * ∑ s : ZMod 2, (if s = 1 then Real.tanh β else 1) * z2Spin (s * x) := by
  rw [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  have hne : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
  simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_mul, z2Spin_zero, mul_one, one_mul]
  rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]
  field_simp [hne]

private lemma prod_ite_tanh {α : Type*} [Fintype α] (β : ℝ) (S : α → ZMod 2) :
    ∏ p : α, (if S p = 1 then Real.tanh β else 1) = (Real.tanh β) ^ hammingWeight S := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight]

private lemma sum_z2Spin_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → ZMod 2) :
    ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i) =
      if u = 0 then (2 : ℝ) ^ Fintype.card ι else 0 := by
  by_cases hu : u = 0
  · subst hu
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, z2Spin_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte,
      Nat.cast_pow, Nat.cast_ofNat]
  · rw [if_neg hu]
    rcases Function.ne_iff.mp hu with ⟨i₀, hi₀⟩
    have hui : u i₀ = 1 := (z2_cases (u i₀)).resolve_left hi₀
    let δ : ι → ZMod 2 := Pi.single (M := fun _ => ZMod 2) i₀ 1
    let S := ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * a i)
    have hneg : S = -S := by
      calc S = ∑ a : ι → ZMod 2, z2Spin (∑ i : ι, u i * (a + δ) i) :=
            (Fintype.sum_equiv (Equiv.addRight δ) _ _ fun _ => rfl).symm
        _ = ∑ a : ι → ZMod 2, -z2Spin (∑ i : ι, u i * a i) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            have hsum : (∑ i : ι, u i * (a + δ) i) = (∑ i : ι, u i * a i) + 1 := by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; congr 1
              rw [Finset.sum_eq_single i₀]
              · simp [δ, hui]
              · intro i _ hi; simp [δ, Pi.single_eq_of_ne hi]
              · intro hm; exact absurd (Finset.mem_univ i₀) hm
            rw [hsum, z2Spin_add, z2Spin_one]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- **Exact High-Temperature / Character Expansion on `T⁴(L)`:**
summing over link configurations `a ∈ C¹` projects onto closed 2-surfaces `S ∈ ker(d₁ᵀ)`. -/
theorem Z_T4_high_temp_expansion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : C2 L) :
    Z_T4 L β B =
      (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ S : LinearMap.ker (d1T L), z2Spin (dot L 2 S.1 B) * (Real.tanh β) ^ hammingWeight S.1 := by
  unfold Z_T4
  have hprod : ∀ a : C1 L,
      ∏ p : Cell L 2, Real.exp (β * z2Spin (d1 L a p + B p)) =
        (Real.cosh β) ^ Fintype.card (Cell L 2) *
          ∑ S : C2 L, (Real.tanh β) ^ hammingWeight S *
            z2Spin (dot L 2 S B) * z2Spin (dot L 1 (d1T L S) a) := fun a => by
    simp_rw [exp_z2Spin_char_expansion]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
    congr 1; refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib, prod_ite_tanh, ← z2Spin_sum]
    have hdot : (∑ p : Cell L 2, S p * (d1 L a p + B p)) = dot L 2 S B + dot L 1 (d1T L S) a := by
      have h1 : (∑ p : Cell L 2, S p * (d1 L a p + B p)) = dot L 2 S (d1 L a) + dot L 2 S B := by
        simp [dot, mul_add, Finset.sum_add_distrib]
      rw [h1, dot_comm L 2 S (d1 L a), dot_coboundary, dot_comm L 1 a (d1T L S), add_comm]
    rw [hdot, z2Spin_add]; ring
  simp_rw [hprod, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ S : C2 L,
      (∑ a : C1 L, (Real.tanh β) ^ hammingWeight S * z2Spin (dot L 2 S B) *
          z2Spin (dot L 1 (d1T L S) a)) =
        if d1T L S = 0 then
          (2 : ℝ) ^ Fintype.card (Cell L 1) * (z2Spin (dot L 2 S B) * (Real.tanh β) ^ hammingWeight S)
        else 0 := fun S => by
    rw [← Finset.mul_sum]
    change _ * (∑ a : C1 L, z2Spin (∑ i : Cell L 1, d1T L S i * a i)) = _
    rw [sum_z2Spin_dot (d1T L S)]
    split_ifs <;> ring
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : C2 L => d1T L S = 0),
          z2Spin (dot L 2 S B) * (Real.tanh β) ^ hammingWeight S) =
        ∑ S : LinearMap.ker (d1T L), z2Spin (dot L 2 S.1 B) * (Real.tanh β) ^ hammingWeight S.1 := by
    refine Finset.sum_bij (fun S hS => ⟨S, LinearMap.mem_ker.mpr (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) ?_ (fun _ _ => rfl)
    intro S _; exact ⟨S.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, LinearMap.mem_ker.mp S.2⟩, rfl⟩
  rw [hbij]
  have h2ne : (2 : ℝ) ^ Fintype.card (Cell L 1) ≠ 0 := by positivity
  field_simp [h2ne]

/-- Dual-cocycle form of the high-temperature expansion via Hodge star `★ : ker(d₁ᵀ) ≃ₗ ker(d₂)`. -/
theorem Z_T4_dual_cocycle_expansion (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (B : C2 L) :
    Z_T4 L β B =
      (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ C : LinearMap.ker (d2 L),
          z2Spin (dot L 2 (hodge22 L C.1) B) * (Real.tanh β) ^ hammingWeight C.1 := by
  rw [Z_T4_high_temp_expansion]; congr 1
  refine Fintype.sum_equiv (hodge22KerEquiv L).toEquiv _ _ fun S => ?_
  change z2Spin (dot L 2 S.1 B) * (Real.tanh β) ^ hammingWeight S.1 =
    z2Spin (dot L 2 (hodge22 L (hodge22 L S.1)) B) * (Real.tanh β) ^ hammingWeight (hodge22 L S.1)
  rw [hodge22_involutive, hammingWeight_hodge22]

/-! ### 3. Exact Wegner Dual Coupling `dualBeta` and Unique Self-Dual Critical Coupling `betaCrit` -/

/-- Exact 4D Wegner / Kramers–Wannier dual coupling `β* = -(1/2) log (tanh β)`. -/
noncomputable def dualBeta (β : ℝ) : ℝ := -(1 / 2) * Real.log (Real.tanh β)

/-- Exact self-dual critical coupling `β_c = (1/2) log (1 + √2)`. -/
noncomputable def betaCrit : ℝ := (1 / 2) * Real.log (1 + Real.sqrt 2)

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_of_pos hβ) (Real.cosh_pos β)
private lemma tanh_lt_one (β : ℝ) : Real.tanh β < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos β), Real.sinh_eq, Real.cosh_eq]
  linarith [Real.exp_pos (-β)]

theorem dualBeta_pos {β : ℝ} (hβ : 0 < β) : 0 < dualBeta β := by
  unfold dualBeta
  linarith [Real.log_neg (tanh_pos_of_pos hβ) (tanh_lt_one β)]

theorem exp_neg_two_mul_dualBeta {β : ℝ} (hβ : 0 < β) :
    Real.exp (-2 * dualBeta β) = Real.tanh β := by
  have harg : -2 * dualBeta β = Real.log (Real.tanh β) := by unfold dualBeta; ring
  rw [harg, Real.exp_log (tanh_pos_of_pos hβ)]

/-- **Wegner / Kramers–Wannier Duality Relation:** `sinh(2β) * sinh(2β*) = 1` for all `β > 0`. -/
theorem sinh_two_mul_dualBeta {β : ℝ} (hβ : 0 < β) :
    Real.sinh (2 * β) * Real.sinh (2 * dualBeta β) = 1 := by
  have hspos : 0 < Real.sinh β := sinh_pos_of_pos hβ
  have hcpos : 0 < Real.cosh β := Real.cosh_pos β
  have hexp_neg : Real.exp (-(2 * dualBeta β)) = Real.tanh β := by
    have : -(2 * dualBeta β) = -2 * dualBeta β := by ring
    rw [this, exp_neg_two_mul_dualBeta hβ]
  have hexp_pos : Real.exp (2 * dualBeta β) = (Real.tanh β)⁻¹ := by
    rw [← inv_inv (Real.exp (2 * dualBeta β)), ← Real.exp_neg, hexp_neg]
  rw [Real.sinh_eq (2 * dualBeta β), hexp_pos, hexp_neg, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_two_mul]
  have hcs := Real.cosh_sq_sub_sinh_sq β
  have hsn : Real.sinh β ≠ 0 := ne_of_gt hspos
  have hcn : Real.cosh β ≠ 0 := ne_of_gt hcpos
  field_simp [hsn, hcn]; nlinarith

private lemma tanh_eq_one_sub_exp_neg_two (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp (-(x * 2)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hprod : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hden1 : Real.exp x + Real.exp (-x) ≠ 0 := ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  have hden2 : 1 + Real.exp (-2 * x) ≠ 0 := ne_of_gt (add_pos one_pos (Real.exp_pos _))
  field_simp [hden1, hden2]
  rw [hexp]; linear_combination (2 * Real.exp (-x)) * hprod

theorem tanh_dualBeta {β : ℝ} (hβ : 0 < β) :
    Real.tanh (dualBeta β) = Real.exp (-2 * β) := by
  rw [tanh_eq_one_sub_exp_neg_two (dualBeta β), exp_neg_two_mul_dualBeta hβ,
    tanh_eq_one_sub_exp_neg_two β]
  have hden : 1 + Real.exp (-2 * β) ≠ 0 := ne_of_gt (add_pos one_pos (Real.exp_pos _))
  field_simp [hden]; ring

/-- `dualBeta` is an exact involution on `(0, ∞)`. -/
theorem dualBeta_involutive {β : ℝ} (hβ : 0 < β) : dualBeta (dualBeta β) = β := by
  change -(1 / 2) * Real.log (Real.tanh (dualBeta β)) = β
  rw [tanh_dualBeta hβ, Real.log_exp]; ring

theorem betaCrit_pos : 0 < betaCrit := by
  unfold betaCrit
  have hgt : 1 < 1 + Real.sqrt 2 := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.log_pos hgt]

theorem sinh_two_mul_betaCrit : Real.sinh (2 * betaCrit) = 1 := by
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hexp : Real.exp (2 * betaCrit) = 1 + Real.sqrt 2 := by
    have h2 : 2 * betaCrit = Real.log (1 + Real.sqrt 2) := by unfold betaCrit; ring
    rw [h2, Real.exp_log hpos]
  have hinv : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
  have hneg : Real.exp (-(2 * betaCrit)) = Real.sqrt 2 - 1 := by
    rw [Real.exp_neg, hexp]; exact (eq_inv_of_mul_eq_one_right hinv).symm
  rw [Real.sinh_eq, hexp, hneg]; ring

private lemma sinh_injective {a b : ℝ} (h : Real.sinh a = Real.sinh b) : a = b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have h1 := Real.exp_lt_exp.mpr hlt; have h2 := Real.exp_lt_exp.mpr (show -b < -a by linarith)
    rw [Real.sinh_eq, Real.sinh_eq] at h; linarith
  · rfl
  · have h1 := Real.exp_lt_exp.mpr hgt; have h2 := Real.exp_lt_exp.mpr (show -a < -b by linarith)
    rw [Real.sinh_eq, Real.sinh_eq] at h; linarith

theorem dualBeta_betaCrit : dualBeta betaCrit = betaCrit := by
  have h := sinh_two_mul_dualBeta betaCrit_pos
  rw [sinh_two_mul_betaCrit, one_mul] at h
  have hinj := sinh_injective (h.trans sinh_two_mul_betaCrit.symm)
  linarith

/-- **Uniqueness of the Self-Dual Critical Coupling:** `β* = β ↔ β = (1/2) log (1 + √2)`. -/
theorem dualBeta_eq_self_iff {β : ℝ} (hβ : 0 < β) : dualBeta β = β ↔ β = betaCrit := by
  constructor
  · intro h
    have h1 := sinh_two_mul_dualBeta hβ; rw [h] at h1
    have hpos : 0 < Real.sinh (2 * β) := sinh_pos_of_pos (by linarith)
    have hsinh : Real.sinh (2 * β) = 1 := by nlinarith
    linarith [sinh_injective (hsinh.trans sinh_two_mul_betaCrit.symm)]
  · rintro rfl; exact dualBeta_betaCrit

/-! ### 4. Wegner's Exact 4D Electric–Magnetic 1-Form Gauging Self-Duality Theorem -/

private lemma sum_z2Spin_h2Pairing (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (x : H2 L) :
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

/-- Fiber-counting identity: summing over `a : C¹` overcounts the cohomology coset
`[B'] ∈ H²` by exactly `|ker d₁| = 2^(|V| + 3)`. -/
private lemma sum_coset_eq_inv_card_ker_d1 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (B' : C2 L) (hB' : d2 L B' = 0) (f : C2 L → ℝ) :
    (∑ C : LinearMap.ker (d2 L), if mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'
        then f C.1 else 0) =
      (1 / (2 : ℝ) ^ (Fintype.card (Vertex L) + 3)) * ∑ a : C1 L, f (d1 L a + B') := by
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

private lemma tanh_pow_hammingWeight_eq_dual_boltzmann (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (F : C2 L) :
    (Real.tanh β) ^ hammingWeight F =
      Real.exp (-dualBeta β * Fintype.card (Cell L 2)) *
        ∏ p : Cell L 2, Real.exp (dualBeta β * z2Spin (F p)) := by
  have hexp_card : Real.exp (-dualBeta β * Fintype.card (Cell L 2)) =
      ∏ _p : Cell L 2, Real.exp (-dualBeta β) := by
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; ring
  rw [hexp_card, ← Finset.prod_mul_distrib, ← prod_ite_tanh]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.exp_add]
  rcases z2_cases (F p) with h | h
  · simp [h, z2Spin_zero]
  · simp only [h, ↓reduceIte, z2Spin_one]
    have harg : -dualBeta β + dualBeta β * -1 = -2 * dualBeta β := by ring
    rw [harg, exp_neg_two_mul_dualBeta hβ]

/-- **Wegner's Exact 4D Electric–Magnetic 1-Form Gauging Self-Duality Theorem:**
on EVERY periodic 4-torus `T⁴(L₀, L₁, L₂, L₃)`, for EVERY coupling `β > 0` and EVERY
flat 2-form background class `[B'] ∈ H²(T⁴; ℤ₂)`, gauging the 1-form symmetry `ℤ₂^{(1)}`
with the exact Poincaré pairing `h2Pairing` maps `Z_{T⁴}(β; ·)` to `Z_{T⁴}(β*; ·)` with
exact prefactor `(sinh(2β))^(|C²|/2)` and ZERO stray powers of `2`. -/
theorem wegner_4d_twisted_duality (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) (B' : H2 L) :
    (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * Z_T4_H2 L β B =
      (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4_H2 L (dualBeta β) B' := by
  induction B' using Submodule.Quotient.induction_on with | _ B'sub =>
  rcases B'sub with ⟨B', hB'⟩
  have hB'0 : d2 L B' = 0 := LinearMap.mem_ker.mp hB'
  change (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) * Z_T4_H2 L β B =
    (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L (dualBeta β) B'
  have hexp : ∀ B : H2 L,
      Z_T4_H2 L β B = (Real.cosh β) ^ Fintype.card (Cell L 2) *
        ∑ C : LinearMap.ker (d2 L),
          z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight C.1 := fun B => by
    induction B using Submodule.Quotient.induction_on with | _ Bsub =>
    rcases Bsub with ⟨B0, hB0⟩
    change Z_T4 L β B0 = _
    rw [Z_T4_dual_cocycle_expansion]; congr 1
    refine Finset.sum_congr rfl fun C _ => ?_
    congr 2; change dot L 2 (hodge22 L C.1) B0 = dot L 2 B0 (hodge22 L C.1); rw [dot_comm]
  simp_rw [hexp, mul_left_comm (z2Spin _) ((Real.cosh β) ^ _), ← Finset.mul_sum]
  have hswap : (∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
      ∑ C : LinearMap.ker (d2 L), z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
          (Real.tanh β) ^ hammingWeight C.1) =
    ∑ C : LinearMap.ker (d2 L), ∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
        (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
          (Real.tanh β) ^ hammingWeight C.1) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hswap]
  have hinner : ∀ C : LinearMap.ker (d2 L),
      (∑ B : H2 L, z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
          (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight C.1)) =
        64 * (if mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0
              then (Real.tanh β) ^ hammingWeight C.1 else 0) := fun C => by
    have hrewrite : ∀ B : H2 L,
        z2Spin (h2Pairing L B (mkH2 L B' hB'0)) *
          (z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2))) *
            (Real.tanh β) ^ hammingWeight C.1) =
        z2Spin (h2Pairing L B (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0)) *
          (Real.tanh β) ^ hammingWeight C.1 := fun B => by rw [map_add, z2Spin_add]; ring
    simp_rw [hrewrite, ← Finset.sum_mul, sum_z2Spin_h2Pairing]
    have hself : mkH2 L B' hB'0 + mkH2 L B' hB'0 = 0 := by
      change Submodule.Quotient.mk (⟨B', hB'⟩ + ⟨B', hB'⟩ : LinearMap.ker (d2 L)) = 0
      rw [show (⟨B', hB'⟩ + ⟨B', hB'⟩ : LinearMap.ker (d2 L)) = 0 from Subtype.ext (z2fun_add_self B')]; rfl
    have hzero : (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0 = 0) ↔
        mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0 :=
      ⟨fun h => by
        calc mkH2 L C.1 (LinearMap.mem_ker.mp C.2)
            = mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + (mkH2 L B' hB'0 + mkH2 L B' hB'0) := by rw [hself, add_zero]
          _ = (mkH2 L C.1 (LinearMap.mem_ker.mp C.2) + mkH2 L B' hB'0) + mkH2 L B' hB'0 := by abel
          _ = mkH2 L B' hB'0 := by rw [h, zero_add],
       fun h => by rw [h, hself]⟩
    by_cases hC : mkH2 L C.1 (LinearMap.mem_ker.mp C.2) = mkH2 L B' hB'0
    · rw [if_pos (hzero.mpr hC), if_pos hC]
    · rw [if_neg (mt hzero.mp hC), if_neg hC]; ring
  rw [Finset.sum_congr rfl (fun C _ => hinner C), ← Finset.mul_sum]
  rw [sum_coset_eq_inv_card_ker_d1 L B' hB'0 (fun F => (Real.tanh β) ^ hammingWeight F)]
  simp_rw [tanh_pow_hammingWeight_eq_dual_boltzmann L hβ, ← Finset.mul_sum]
  unfold Z_T4
  set V := Fintype.card (Vertex L)
  set S_dual := ∑ a : C1 L, ∏ p : Cell L 2, Real.exp (dualBeta β * z2Spin (d1 L a p + B' p))
  have hC1 : Fintype.card (Cell L 1) = 4 * V := by rw [card_cell]; rfl
  have hC2 : Fintype.card (Cell L 2) = 2 * (3 * V) := card_cell_2_eq L
  have hC2half : Fintype.card (Cell L 2) / 2 = 3 * V := by omega
  have hpair : (Real.cosh β * Real.exp (-dualBeta β)) ^ 2 = Real.sinh (2 * β) / 2 := by
    have hsq : Real.exp (-dualBeta β) ^ 2 = Real.tanh β := by
      rw [sq, ← Real.exp_add]
      have : -dualBeta β + -dualBeta β = -2 * dualBeta β := by ring
      rw [this, exp_neg_two_mul_dualBeta hβ]
    rw [mul_pow, hsq, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    have hcn : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β)
    field_simp [hcn]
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
        ((Real.sinh (2 * β)) ^ (3 * V) * ((1 / (2 : ℝ) ^ (4 * V)) * S_dual)) := by rw [hcomb]; field_simp [h2ne, hden]
    _ = (Real.sinh (2 * β)) ^ (3 * V) * ((1 / (2 : ℝ) ^ (4 * V)) * S_dual) := by rw [hpow2, one_mul]

/-- **Untwisted 1-Form Gauging Identity (`B' = 0`):** gauging `ℤ₂^{(1)}` maps `Z(β)` to `Z(β*)`. -/
theorem wegner_4d_gauging_identity (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 < β) :
    (1 / 8 : ℝ) * ∑ B : H2 L, Z_T4_H2 L β B =
      (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4 L (dualBeta β) 0 := by
  have h := wegner_4d_twisted_duality L hβ (0 : H2 L)
  have h0 : (0 : H2 L) = mkH2 L 0 (map_zero _) := rfl
  simp only [map_zero, z2Spin_zero, one_mul] at h
  rwa [h0, Z_T4_H2_mk] at h

/-- **Exact Self-Duality at the Critical Coupling `β_c = (1/2) log(1 + √2)`:**
`Z_{T⁴}(β_c; ·)` is an exact eigenvector with eigenvalue `1` of the 4D 1-form gauging
Fourier transform on `H²(T⁴; ℤ₂)`. -/
theorem wegner_4d_self_dual_at_critical (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (B' : H2 L) :
    (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * Z_T4_H2 L betaCrit B =
      Z_T4_H2 L betaCrit B' := by
  have h := wegner_4d_twisted_duality L betaCrit_pos B'
  rwa [sinh_two_mul_betaCrit, one_pow, one_mul, dualBeta_betaCrit] at h

/-- **Untwisted Self-Duality at `β_c`:** `(1 / 8) ∑_{[B] ∈ H²} Z(β_c; B) = Z(β_c; 0)`. -/
theorem wegner_4d_self_dual_untwisted_at_critical (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (1 / 8 : ℝ) * ∑ B : H2 L, Z_T4_H2 L betaCrit B = Z_T4 L betaCrit 0 := by
  have h := wegner_4d_gauging_identity L betaCrit_pos
  rwa [sinh_two_mul_betaCrit, one_pow, one_mul, dualBeta_betaCrit] at h

/-! ### 5. Concrete `T⁴(2, 2, 2, 2)` Sanity Check and Master Summary Theorem -/

/-- The minimal periodic 4-torus `T⁴(2, 2, 2, 2)`. -/
def L2222 : Fin 4 → ℕ := ![2, 2, 2, 2]

lemma L2222_two_le : ∀ μ : Fin 4, 2 ≤ L2222 μ := fun μ => by fin_cases μ <;> decide
instance instNeZeroL2222 : ∀ μ : Fin 4, NeZero (L2222 μ) := neZero_of_two_le L2222_two_le

/-- Concrete sanity check on `T⁴(2, 2, 2, 2)`: cell counts `(16, 64, 96, 64, 16)`,
`|H²| = 64`, positive partition function, and nontrivial hyperbolic pairing. -/
theorem sanity_T4_2222 :
    Fintype.card (Cell L2222 0) = 16 ∧ Fintype.card (Cell L2222 1) = 64 ∧
    Fintype.card (Cell L2222 2) = 96 ∧ Fintype.card (Cell L2222 3) = 64 ∧
    Fintype.card (Cell L2222 4) = 16 ∧ Fintype.card (H2 L2222) = 64 ∧
    Fintype.card (Cell L2222 2) / 2 = 48 ∧ 0 < Z_T4 L2222 betaCrit 0 ∧
    (∃ x y : H2 L2222, h2Pairing L2222 x y = 1) := by
  have hV : Fintype.card (Vertex L2222) = 16 := by rw [card_vertex, Fin.prod_univ_four]; decide
  have hc0 : Fintype.card (Cell L2222 0) = 16 := by rw [card_cell, hV]; decide
  have hc1 : Fintype.card (Cell L2222 1) = 64 := by rw [card_cell, hV]; decide
  have hc2 : Fintype.card (Cell L2222 2) = 96 := by rw [card_cell, hV]; decide
  have hc3 : Fintype.card (Cell L2222 3) = 64 := by rw [card_cell, hV]; decide
  have hc4 : Fintype.card (Cell L2222 4) = 16 := by rw [card_cell, hV]; decide
  let I01 : Dir 2 := ⟨{0, 1}, by decide⟩
  exact ⟨hc0, hc1, hc2, hc3, hc4, card_H2 L2222, by omega, Z_T4_pos L2222 betaCrit 0,
    ⟨canonH2 L2222 I01, canonH2 L2222 (dirCompl2 I01), by rw [h2Pairing_canonH2, if_pos rfl]⟩⟩

/-- **Master Summary Theorem:** for every periodic 4-torus `T⁴(L₀, L₁, L₂, L₃)` with `L_μ ≥ 2`,
bundles exact `ℤ₂` Betti numbers `(1, 4, 6, 4, 1)`, `|H²| = 64`, nondegenerate hyperbolic
Poincaré pairing, Wegner's coupling duality `sinh(2β) sinh(2β*) = 1` with unique self-dual
point `β_c = (1/2) log(1 + √2)`, exact 4D 1-form gauging self-duality on `H²(T⁴; ℤ₂)`, and
critical self-duality at `β = β_c`. -/
theorem wegner_4d_duality_and_torus_cohomology_master (L : Fin 4 → ℕ) (hL : ∀ μ, 2 ≤ L μ) :
    letI : ∀ μ, NeZero (L μ) := neZero_of_two_le hL
    (Module.finrank (ZMod 2) (H0 L) = 1 ∧ Module.finrank (ZMod 2) (H1 L) = 4 ∧
     Module.finrank (ZMod 2) (H2 L) = 6 ∧ Module.finrank (ZMod 2) (H3 L) = 4 ∧
     Module.finrank (ZMod 2) (H4 L) = 1 ∧ Fintype.card (H2 L) = 64) ∧
    (∀ x : H2 L, (∀ y : H2 L, h2Pairing L x y = 0) → x = 0) ∧
    (∀ β : ℝ, 0 < β → Real.sinh (2 * β) * Real.sinh (2 * dualBeta β) = 1 ∧
      dualBeta (dualBeta β) = β ∧ (dualBeta β = β ↔ β = betaCrit)) ∧
    (∀ β : ℝ, 0 < β → ∀ B' : H2 L,
      (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * Z_T4_H2 L β B =
        (Real.sinh (2 * β)) ^ (Fintype.card (Cell L 2) / 2) * Z_T4_H2 L (dualBeta β) B') ∧
    (∀ B' : H2 L,
      (1 / 8 : ℝ) * ∑ B : H2 L, z2Spin (h2Pairing L B B') * Z_T4_H2 L betaCrit B =
        Z_T4_H2 L betaCrit B') := by
  let _ : ∀ μ, NeZero (L μ) := neZero_of_two_le hL
  have hb := betti_T4 L
  exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, card_H2 L⟩,
    fun _ hx => h2Pairing_nondegenerate L hx,
    fun β hβ => ⟨sinh_two_mul_dualBeta hβ, dualBeta_involutive hβ, dualBeta_eq_self_iff hβ⟩,
    fun β hβ B' => wegner_4d_twisted_duality L hβ B',
    fun B' => wegner_4d_self_dual_at_critical L B'⟩

end EverythingIsALie.LatticeGauge.WegnerDuality4D
