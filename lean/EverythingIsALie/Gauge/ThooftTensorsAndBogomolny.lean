/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# 4D Euclidean Hodge Star, 't Hooft Tensors, and Bogomolny Bounds

First-principles formalization of the self-dual / anti-self-dual 2-form geometry
on four-dimensional Euclidean space `Fin 4 → ℝ`:

1. 3D and 4D Levi-Civita symbols `eps3`, `eps4` and the 4D Euclidean Hodge star
   `hodgeStar2` on 2-forms: skew-symmetry, involution `⋆⋆ = id`, isometry,
   and orthogonal self-dual / anti-self-dual decomposition `F = F⁺ + F⁻`.
2. Explicit 't Hooft tensors `thooftEta` (`η^a_{μν}`) and `thooftEtaBar` (`η̄^a_{μν}`):
   skew-symmetry, exact self-duality and anti-self-duality, `su(2)` contraction
   identities, mutual orthogonality, Frobenius norm `12`, and the quadratic
   cancellation identity needed for BPST instanton curvature.
3. Pointwise and 4D Lebesgue-integral Bogomolny bounds `S_YM ≥ 8 π² |Q|` for any
   finite-index Lie-algebra-valued skew 2-form `F : ι → Fin 4 → Fin 4 → ℝ`,
   exact equality iff everywhere self-dual or anti-self-dual, and a strict mixed
   field sanity check.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSTInstanton4D

open scoped BigOperators
open MeasureTheory Real

/-! ## Section 1: Levi-Civita Symbols and 4D Euclidean Hodge Star -/

private def sgn3 (x y : Fin 3) : ℤ := if x < y then 1 else if y < x then -1 else 0
private def sgn4 (x y : Fin 4) : ℤ := if x < y then 1 else if y < x then -1 else 0

/-- 3D Levi-Civita symbol with integer values. -/
def eps3Int (a b c : Fin 3) : ℤ := sgn3 a b * sgn3 a c * sgn3 b c

/-- 4D Levi-Civita symbol with integer values. -/
def eps4Int (a b c d : Fin 4) : ℤ :=
  sgn4 a b * sgn4 a c * sgn4 a d * sgn4 b c * sgn4 b d * sgn4 c d

/-- 3D Levi-Civita symbol `ε_{abc}` over `ℝ`. -/
def eps3 (a b c : Fin 3) : ℝ := (eps3Int a b c : ℝ)

/-- 4D Levi-Civita symbol `ε_{μνρσ}` over `ℝ`. -/
def eps4 (μ ν ρ σ : Fin 4) : ℝ := (eps4Int μ ν ρ σ : ℝ)

/-- Skew-symmetry predicate for a 4D 2-form represented as a `4 × 4` matrix. -/
def IsSkew2Form (F : Fin 4 → Fin 4 → ℝ) : Prop := ∀ μ ν : Fin 4, F ν μ = -F μ ν

/-- 4D Euclidean Hodge star `⋆` on 2-forms:
`(⋆F)_{μν} = (1 / 2) ∑_{ρ,σ} ε_{μνρσ} F_{ρσ}`. -/
def hodgeStar2 (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * F ρ σ

/-- Self-dual projection `F⁺ = (1 / 2) (F + ⋆F)`. -/
def selfDualPart (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (F μ ν + hodgeStar2 F μ ν)

/-- Anti-self-dual projection `F⁻ = (1 / 2) (F - ⋆F)`. -/
def antiSelfDualPart (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * (F μ ν - hodgeStar2 F μ ν)

private lemma eps4_swap12 (μ ν ρ σ : Fin 4) : eps4 ν μ ρ σ = -eps4 μ ν ρ σ := by
  have h : ∀ μ ν ρ σ : Fin 4, eps4Int ν μ ρ σ = -eps4Int μ ν ρ σ := by decide
  unfold eps4; rw [h μ ν ρ σ, Int.cast_neg]

private lemma eps4_symm_pair (μ ν ρ σ : Fin 4) : eps4 μ ν ρ σ = eps4 ρ σ μ ν := by
  have h : ∀ μ ν ρ σ : Fin 4, eps4Int μ ν ρ σ = eps4Int ρ σ μ ν := by decide
  unfold eps4; rw [h μ ν ρ σ]

private lemma eps4_contract_pair (μ ν α β : Fin 4) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * eps4 ρ σ α β =
      2 * ((if μ = α ∧ ν = β then (1 : ℝ) else 0) -
           (if μ = β ∧ ν = α then (1 : ℝ) else 0)) := by
  have h : ∀ μ ν α β : Fin 4,
      ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * eps4Int ρ σ α β =
        2 * ((if μ = α ∧ ν = β then (1 : ℤ) else 0) -
             (if μ = β ∧ ν = α then (1 : ℤ) else 0)) := by decide
  have hR := congrArg (Int.cast (R := ℝ)) (h μ ν α β)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
    Int.cast_ite, Int.cast_one, Int.cast_zero] at hR
  exact hR

theorem hodgeStar2_skew (F : Fin 4 → Fin 4 → ℝ) : IsSkew2Form (hodgeStar2 F) := by
  intro μ ν
  unfold hodgeStar2
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun σ _ => by rw [eps4_swap12, neg_mul]

theorem hodgeStar2_involution {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) :
    hodgeStar2 (hodgeStar2 F) = F := by
  funext μ ν
  have hsum :
      hodgeStar2 (hodgeStar2 F) μ ν =
        (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * eps4 ρ σ α β) * F α β := by
    unfold hodgeStar2
    have hL :
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
            eps4 μ ν ρ σ * ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, eps4 ρ σ α β * F α β) =
          (1 / 4 : ℝ) * ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
            eps4 μ ν p.1 p.2 * eps4 p.1 p.2 q.1 q.2 * F q.1 q.2 := by
      simp only [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hR :
        (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
            (∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * eps4 ρ σ α β) * F α β =
          (1 / 4 : ℝ) * ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
            eps4 μ ν p.1 p.2 * eps4 p.1 p.2 q.1 q.2 * F q.1 q.2 := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
    rw [hL, hR, Finset.sum_comm]
  rw [hsum]
  simp_rw [eps4_contract_pair]
  have h1 :
      ∑ α : Fin 4, ∑ β : Fin 4, (if μ = α ∧ ν = β then (1 : ℝ) else 0) * F α β = F μ ν := by
    rw [Finset.sum_eq_single μ (fun α _ hα => by simp [Ne.symm hα]) (by simp),
        Finset.sum_eq_single ν (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]; simp
  have h2 :
      ∑ α : Fin 4, ∑ β : Fin 4, (if μ = β ∧ ν = α then (1 : ℝ) else 0) * F α β = F ν μ := by
    rw [Finset.sum_eq_single ν (fun α _ hα => by simp [Ne.symm hα]) (by simp),
        Finset.sum_eq_single μ (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]; simp
  have hsplit :
      ∑ α : Fin 4, ∑ β : Fin 4,
          2 * ((if μ = α ∧ ν = β then (1 : ℝ) else 0) -
               (if μ = β ∧ ν = α then (1 : ℝ) else 0)) * F α β =
        2 * F μ ν - 2 * F ν μ := by
    calc _ = 2 * (∑ α : Fin 4, ∑ β : Fin 4, (if μ = α ∧ ν = β then (1 : ℝ) else 0) * F α β) -
             2 * (∑ α : Fin 4, ∑ β : Fin 4, (if μ = β ∧ ν = α then (1 : ℝ) else 0) * F α β) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      _ = 2 * F μ ν - 2 * F ν μ := by rw [h1, h2]
  rw [hsplit, hF μ ν]; ring

theorem hodgeStar2_add (F G : Fin 4 → Fin 4 → ℝ) :
    hodgeStar2 (fun μ ν => F μ ν + G μ ν) = fun μ ν => hodgeStar2 F μ ν + hodgeStar2 G μ ν := by
  funext μ ν; simp only [hodgeStar2, mul_add, Finset.sum_add_distrib]

theorem hodgeStar2_sub (F G : Fin 4 → Fin 4 → ℝ) :
    hodgeStar2 (fun μ ν => F μ ν - G μ ν) = fun μ ν => hodgeStar2 F μ ν - hodgeStar2 G μ ν := by
  funext μ ν; simp only [hodgeStar2, mul_sub, Finset.sum_sub_distrib]

theorem hodgeStar2_smul (c : ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    hodgeStar2 (fun μ ν => c * F μ ν) = fun μ ν => c * hodgeStar2 F μ ν := by
  funext μ ν
  unfold hodgeStar2
  calc (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * (c * F ρ σ)
      = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, c * (eps4 μ ν ρ σ * F ρ σ) := by
          congr 1; exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    _ = c * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * F ρ σ) := by
          simp only [← Finset.mul_sum]; ring

theorem hodgeStar2_neg (F : Fin 4 → Fin 4 → ℝ) :
    hodgeStar2 (-F) = -hodgeStar2 F := by
  have hF : (-F) = fun μ ν => (-1 : ℝ) * F μ ν := by funext μ ν; simp
  rw [hF, hodgeStar2_smul]; funext μ ν; simp

theorem hodgeStar2_inner_symm (F G : Fin 4 → Fin 4 → ℝ) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν * hodgeStar2 G μ ν =
      ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeStar2 F μ ν * G μ ν := by
  unfold hodgeStar2
  have hL :
      ∑ μ : Fin 4, ∑ ν : Fin 4,
          F μ ν * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4 μ ν ρ σ * G ρ σ) =
        ∑ p : Fin 4 × Fin 4, ∑ q : Fin 4 × Fin 4,
          (1 / 2 : ℝ) * eps4 p.1 p.2 q.1 q.2 * F p.1 p.2 * G q.1 q.2 := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have hR :
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
          ((1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, eps4 ρ σ μ ν * F μ ν) * G ρ σ =
        ∑ q : Fin 4 × Fin 4, ∑ p : Fin 4 × Fin 4,
          (1 / 2 : ℝ) * eps4 q.1 q.2 p.1 p.2 * F p.1 p.2 * G q.1 q.2 := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [eps4_symm_pair p.1 p.2 q.1 q.2]

theorem hodgeStar2_isometry {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, (hodgeStar2 F μ ν) ^ 2 =
      ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by
  calc ∑ μ : Fin 4, ∑ ν : Fin 4, (hodgeStar2 F μ ν) ^ 2
      = ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeStar2 F μ ν * hodgeStar2 F μ ν := by simp_rw [sq]
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, hodgeStar2 (hodgeStar2 F) μ ν * F μ ν :=
          hodgeStar2_inner_symm (hodgeStar2 F) F
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 := by rw [hodgeStar2_involution hF]; simp_rw [sq]

theorem selfDualPart_add_antiSelfDualPart (F : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    selfDualPart F μ ν + antiSelfDualPart F μ ν = F μ ν := by
  simp only [selfDualPart, antiSelfDualPart]; ring

theorem hodgeStar2_selfDualPart {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) :
    hodgeStar2 (selfDualPart F) = selfDualPart F := by
  unfold selfDualPart; rw [hodgeStar2_smul, hodgeStar2_add, hodgeStar2_involution hF]
  funext μ ν; ring

theorem hodgeStar2_antiSelfDualPart {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) :
    hodgeStar2 (antiSelfDualPart F) = -antiSelfDualPart F := by
  unfold antiSelfDualPart; rw [hodgeStar2_smul, hodgeStar2_sub, hodgeStar2_involution hF]
  funext μ ν; simp only [Pi.neg_apply]; ring

theorem inner_selfDualPart_antiSelfDualPart {F : Fin 4 → Fin 4 → ℝ} (hF : IsSkew2Form F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, selfDualPart F μ ν * antiSelfDualPart F μ ν = 0 := by
  have h1 :
      ∑ μ : Fin 4, ∑ ν : Fin 4, selfDualPart F μ ν * antiSelfDualPart F μ ν =
        (1 / 4 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, (F μ ν) ^ 2 -
          ∑ μ : Fin 4, ∑ ν : Fin 4, (hodgeStar2 F μ ν) ^ 2) := by
    simp only [selfDualPart, antiSelfDualPart, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [h1, hodgeStar2_isometry hF, sub_self, mul_zero]

/-! ## Section 2: 't Hooft Self-Dual and Anti-Self-Dual Tensors -/

/-- Integer-valued 't Hooft tensor: `sd = true` gives `η^a_{μν}` (self-dual),
`sd = false` gives `η̄^a_{μν}` (anti-self-dual). -/
def thooftInt (sd : Bool) (a : Fin 3) (μ ν : Fin 4) : ℤ :=
  let s : ℤ := if sd then 1 else -1
  if hμ : μ.val < 3 then
    if hν : ν.val < 3 then eps3Int a ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩
    else if a.val = μ.val then s else 0
  else
    if ν.val < 3 then (if a.val = ν.val then -s else 0)
    else 0

/-- Real-valued 't Hooft tensor (`sd = true` for `η`, `sd = false` for `η̄`). -/
def thooftTensor (sd : Bool) (a : Fin 3) (μ ν : Fin 4) : ℝ := (thooftInt sd a μ ν : ℝ)
/-- Self-dual 't Hooft tensor `η^a_{μν}`. -/
def thooftEta (a : Fin 3) (μ ν : Fin 4) : ℝ := thooftTensor true a μ ν
/-- Anti-self-dual 't Hooft tensor `η̄^a_{μν}`. -/
def thooftEtaBar (a : Fin 3) (μ ν : Fin 4) : ℝ := thooftTensor false a μ ν

theorem thooftTensor_skew (sd : Bool) (a : Fin 3) : IsSkew2Form (thooftTensor sd a) := by
  have h : ∀ sd : Bool, ∀ a : Fin 3, ∀ μ ν : Fin 4,
      thooftInt sd a ν μ = -thooftInt sd a μ ν := by decide
  intro μ ν; unfold thooftTensor; rw [h sd a μ ν, Int.cast_neg]

theorem thooftEta_skew (a : Fin 3) : IsSkew2Form (thooftEta a) := thooftTensor_skew true a
theorem thooftEtaBar_skew (a : Fin 3) : IsSkew2Form (thooftEtaBar a) := thooftTensor_skew false a

theorem hodgeStar2_thooftTensor (sd : Bool) (a : Fin 3) :
    hodgeStar2 (thooftTensor sd a) =
      fun μ ν => (if sd then (1 : ℝ) else -1) * thooftTensor sd a μ ν := by
  have h : ∀ sd : Bool, ∀ a : Fin 3, ∀ μ ν : Fin 4,
      ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * thooftInt sd a ρ σ =
        2 * ((if sd then (1 : ℤ) else -1) * thooftInt sd a μ ν) := by decide
  funext μ ν
  have hR := congrArg (Int.cast (R := ℝ)) (h sd a μ ν)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Int.cast_ite,
    Int.cast_one, Int.cast_neg] at hR
  unfold hodgeStar2 eps4 thooftTensor; rw [hR]; ring

theorem hodgeStar2_thooftEta (a : Fin 3) : hodgeStar2 (thooftEta a) = thooftEta a := by
  have heq : thooftEta a = thooftTensor true a := rfl
  rw [heq, hodgeStar2_thooftTensor]; funext μ ν; simp

theorem hodgeStar2_thooftEtaBar (a : Fin 3) : hodgeStar2 (thooftEtaBar a) = -thooftEtaBar a := by
  have heq : thooftEtaBar a = thooftTensor false a := rfl
  rw [heq, hodgeStar2_thooftTensor]; funext μ ν; simp

theorem thooftTensor_contraction (sd : Bool) (a b : Fin 3) (μ ν : Fin 4) :
    ∑ l : Fin 4, thooftTensor sd a μ l * thooftTensor sd b ν l =
      (if a = b then (1 : ℝ) else 0) * (if μ = ν then (1 : ℝ) else 0) +
        ∑ c : Fin 3, eps3 a b c * thooftTensor sd c μ ν := by
  have h : ∀ sd : Bool, ∀ a b : Fin 3, ∀ μ ν : Fin 4,
      ∑ l : Fin 4, thooftInt sd a μ l * thooftInt sd b ν l =
        (if a = b then (1 : ℤ) else 0) * (if μ = ν then (1 : ℤ) else 0) +
          ∑ c : Fin 3, eps3Int a b c * thooftInt sd c μ ν := by decide
  have hR := congrArg (Int.cast (R := ℝ)) (h sd a b μ ν)
  simp only [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ite,
    Int.cast_one, Int.cast_zero] at hR
  exact hR

theorem thooftEta_contraction (a b : Fin 3) (μ ν : Fin 4) :
    ∑ l : Fin 4, thooftEta a μ l * thooftEta b ν l =
      (if a = b then (1 : ℝ) else 0) * (if μ = ν then (1 : ℝ) else 0) +
        ∑ c : Fin 3, eps3 a b c * thooftEta c μ ν :=
  thooftTensor_contraction true a b μ ν

theorem thooftEtaBar_contraction (a b : Fin 3) (μ ν : Fin 4) :
    ∑ l : Fin 4, thooftEtaBar a μ l * thooftEtaBar b ν l =
      (if a = b then (1 : ℝ) else 0) * (if μ = ν then (1 : ℝ) else 0) +
        ∑ c : Fin 3, eps3 a b c * thooftEtaBar c μ ν :=
  thooftTensor_contraction false a b μ ν

theorem thooftEta_thooftEtaBar_orthogonal (a b : Fin 3) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * thooftEtaBar b μ ν = 0 := by
  have h : ∀ a b : Fin 3,
      ∑ μ : Fin 4, ∑ ν : Fin 4, thooftInt true a μ ν * thooftInt false b μ ν = 0 := by decide
  have hR := congrArg (Int.cast (R := ℝ)) (h a b)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hR
  exact hR

theorem thooftTensor_sq_sum (sd : Bool) :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftTensor sd a μ ν) ^ 2 = 12 := by
  have h : ∀ sd : Bool,
      ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftInt sd a μ ν) ^ 2 = 12 := by decide
  have hR := congrArg (Int.cast (R := ℝ)) (h sd)
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hR
  exact hR

theorem thooftEta_sq_sum :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftEta a μ ν) ^ 2 = 12 := thooftTensor_sq_sum true

theorem thooftEtaBar_sq_sum :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftEtaBar a μ ν) ^ 2 = 12 := thooftTensor_sq_sum false

/-- Quadratic 't Hooft contraction identity canceling the `O(r²)` terms in BPST curvature. -/
theorem thooft_quadratic_cancel (sd : Bool) (a : Fin 3) (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    ∑ b : Fin 3, ∑ c : Fin 3,
        eps3 a b c * (∑ α : Fin 4, thooftTensor sd b μ α * x α) *
          (∑ β : Fin 4, thooftTensor sd c ν β * x β) =
      thooftTensor sd a μ ν * (∑ α : Fin 4, (x α) ^ 2) +
        x μ * (∑ α : Fin 4, thooftTensor sd a ν α * x α) -
        x ν * (∑ α : Fin 4, thooftTensor sd a μ α * x α) := by
  have hM : ∀ sd : Bool, ∀ a : Fin 3, ∀ μ ν α β : Fin 4,
      (∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * thooftInt sd b μ α * thooftInt sd c ν β) +
      (∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * thooftInt sd b μ β * thooftInt sd c ν α) =
      2 * (if α = β then thooftInt sd a μ ν else 0) +
      ((if μ = α then thooftInt sd a ν β else 0) + (if μ = β then thooftInt sd a ν α else 0)) -
      ((if ν = α then thooftInt sd a μ β else 0) + (if ν = β then thooftInt sd a μ α else 0)) := by
    decide
  have hcoeff : ∀ α β : Fin 4,
      (∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * thooftTensor sd b μ α * thooftTensor sd c ν β) +
      (∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * thooftTensor sd b μ β * thooftTensor sd c ν α) =
      2 * (if α = β then thooftTensor sd a μ ν else 0) +
      ((if μ = α then thooftTensor sd a ν β else 0) + (if μ = β then thooftTensor sd a ν α else 0)) -
      ((if ν = α then thooftTensor sd a μ β else 0) + (if ν = β then thooftTensor sd a μ α else 0)) := by
    intro α β
    have hR := congrArg (Int.cast (R := ℝ)) (hM sd a μ ν α β)
    simp only [Int.cast_sum, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_ite, Int.cast_zero] at hR
    exact hR
  set L : ℝ := ∑ b : Fin 3, ∑ c : Fin 3,
      eps3 a b c * (∑ α : Fin 4, thooftTensor sd b μ α * x α) *
        (∑ β : Fin 4, thooftTensor sd c ν β * x β)
  have hL : L = ∑ α : Fin 4, ∑ β : Fin 4,
      (∑ b : Fin 3, ∑ c : Fin 3,
        eps3 a b c * thooftTensor sd b μ α * thooftTensor sd c ν β) * (x α * x β) := by
    have hbc : ∀ b c : Fin 3,
        eps3 a b c * (∑ α : Fin 4, thooftTensor sd b μ α * x α) *
            (∑ β : Fin 4, thooftTensor sd c ν β * x β) =
          ∑ α : Fin 4, ∑ β : Fin 4,
            eps3 a b c * thooftTensor sd b μ α * thooftTensor sd c ν β * (x α * x β) := by
      intro b c
      have hα : eps3 a b c * (∑ α : Fin 4, thooftTensor sd b μ α * x α) =
          ∑ α : Fin 4, eps3 a b c * (thooftTensor sd b μ α * x α) := Finset.mul_sum _ _ _
      rw [hα, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    have h1 : L = ∑ p : Fin 3 × Fin 3, ∑ q : Fin 4 × Fin 4,
        eps3 a p.1 p.2 * thooftTensor sd p.1 μ q.1 * thooftTensor sd p.2 ν q.2 * (x q.1 * x q.2) := by
      dsimp only [L]; simp_rw [hbc, Fintype.sum_prod_type]
    have h2 : ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ b : Fin 3, ∑ c : Fin 3,
            eps3 a b c * thooftTensor sd b μ α * thooftTensor sd c ν β) * (x α * x β) =
        ∑ q : Fin 4 × Fin 4, ∑ p : Fin 3 × Fin 3,
          eps3 a p.1 p.2 * thooftTensor sd p.1 μ q.1 * thooftTensor sd p.2 ν q.2 * (x q.1 * x q.2) := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul]
    rw [h1, h2, Finset.sum_comm]
  have hswap : L = ∑ α : Fin 4, ∑ β : Fin 4,
      (∑ b : Fin 3, ∑ c : Fin 3,
        eps3 a b c * thooftTensor sd b μ β * thooftTensor sd c ν α) * (x α * x β) := by
    rw [hL, Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h2L : 2 * L = ∑ α : Fin 4, ∑ β : Fin 4,
      ((∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * thooftTensor sd b μ α * thooftTensor sd c ν β) +
       (∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * thooftTensor sd b μ β * thooftTensor sd c ν α)) *
      (x α * x β) := by
    calc 2 * L = L + L := by ring
      _ = _ := by nth_rw 1 [hL]; nth_rw 1 [hswap]; simp only [← Finset.sum_add_distrib, ← add_mul]
  have hRHS : ∑ α : Fin 4, ∑ β : Fin 4,
      (2 * (if α = β then thooftTensor sd a μ ν else 0) +
       ((if μ = α then thooftTensor sd a ν β else 0) + (if μ = β then thooftTensor sd a ν α else 0)) -
       ((if ν = α then thooftTensor sd a μ β else 0) + (if ν = β then thooftTensor sd a μ α else 0))) *
      (x α * x β) =
      2 * (thooftTensor sd a μ ν * (∑ α : Fin 4, (x α) ^ 2) +
        x μ * (∑ α : Fin 4, thooftTensor sd a ν α * x α) -
        x ν * (∑ α : Fin 4, thooftTensor sd a μ α * x α)) := by
    simp only [sub_mul, add_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    have hdiag : ∀ k : Fin 4, ∀ g : Fin 4 → ℝ,
        ∑ α : Fin 4, ∑ β : Fin 4, (if k = α then g β * (x α * x β) else 0) =
          x k * ∑ β : Fin 4, g β * x β := fun k g => by
      rw [Finset.sum_eq_single k (fun α _ hα => by simp [Ne.symm hα]) (by simp), Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by simp; ring
    have hdiag2 : ∀ k : Fin 4, ∀ g : Fin 4 → ℝ,
        ∑ α : Fin 4, ∑ β : Fin 4, (if k = β then g α * (x α * x β) else 0) =
          x k * ∑ α : Fin 4, g α * x α := fun k g => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_eq_single k (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]; simp; ring
    have s1 : ∑ α : Fin 4, ∑ β : Fin 4, (if α = β then thooftTensor sd a μ ν * (x α * x β) else 0) =
        thooftTensor sd a μ ν * ∑ α : Fin 4, (x α) ^ 2 := by simp [sq, Finset.mul_sum]
    rw [s1, hdiag μ, hdiag2 μ, hdiag ν, hdiag2 ν]; ring
  simp_rw [hcoeff] at h2L
  linarith [h2L, hRHS]

/-! ## Section 3: Pointwise and 4D Integral Bogomolny Bounds -/

/-- Yang-Mills Euclidean action density `(1 / 4) ∑_{a,μ,ν} (F^a_{μν})²`. -/
def ymActionDensity {ι : Type*} [Fintype ι] (F : ι → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2

/-- Instanton topological charge density
`(1 / (32 π²)) ∑_{a,μ,ν} F^a_{μν} (⋆F^a)_{μν}`. -/
def topChargeDensity {ι : Type*} [Fintype ι] (F : ι → Fin 4 → Fin 4 → ℝ) : ℝ :=
  (1 / 32 / Real.pi ^ 2) * ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν

private lemma triple_sum_sq_nonneg {ι : Type*} [Fintype ι] (G : ι → Fin 4 → Fin 4 → ℝ) :
    0 ≤ ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, (G a μ ν) ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma bogomolny_sq_identity {ι : Type*} [Fintype ι]
    (F : ι → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a, IsSkew2Form (F a)) (s : ℝ) (hs : s ^ 2 = 1) :
    ymActionDensity F - 8 * Real.pi ^ 2 * (s * topChargeDensity F) =
      (1 / 8 : ℝ) * ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 := by
  have hRHS :
      ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 =
        2 * (∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2) -
          2 * s * (∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν) := by
    have hpt : ∀ a : ι,
        ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 =
          2 * (∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2) -
            2 * s * (∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν) := by
      intro a
      calc ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2
          = ∑ μ : Fin 4, ∑ ν : Fin 4,
              ((F a μ ν) ^ 2 - 2 * s * (F a μ ν * hodgeStar2 (F a) μ ν) +
                s ^ 2 * (hodgeStar2 (F a) μ ν) ^ 2) :=
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
        _ = (∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2) -
              2 * s * (∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν) +
              s ^ 2 * (∑ μ : Fin 4, ∑ ν : Fin 4, (hodgeStar2 (F a) μ ν) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 2 * (∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2) -
              2 * s * (∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν) := by
              rw [hs, one_mul, hodgeStar2_isometry (hskew a)]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hRHS]; simp only [ymActionDensity, topChargeDensity]
  field_simp [Real.pi_ne_zero]; ring

/-- Pointwise Bogomolny bound: `S_YM(F) ≥ 8 π² |Q(F)|` for any skew 2-form `F`. -/
theorem bogomolny_pointwise {ι : Type*} [Fintype ι]
    (F : ι → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a, IsSkew2Form (F a)) :
    0 ≤ ymActionDensity F - 8 * Real.pi ^ 2 * |topChargeDensity F| := by
  have h1 : 0 ≤ ymActionDensity F - 8 * Real.pi ^ 2 * topChargeDensity F := by
    rw [← one_mul (topChargeDensity F), bogomolny_sq_identity F hskew 1 (by norm_num)]
    exact mul_nonneg (by norm_num) (triple_sum_sq_nonneg _)
  have h2 : 0 ≤ ymActionDensity F + 8 * Real.pi ^ 2 * topChargeDensity F := by
    have : ymActionDensity F + 8 * Real.pi ^ 2 * topChargeDensity F =
        ymActionDensity F - 8 * Real.pi ^ 2 * (-1 * topChargeDensity F) := by ring
    rw [this, bogomolny_sq_identity F hskew (-1) (by norm_num)]
    exact mul_nonneg (by norm_num) (triple_sum_sq_nonneg _)
  rcases le_or_gt 0 (topChargeDensity F) with hQ | hQ
  · rw [abs_of_nonneg hQ]; exact h1
  · rw [abs_of_neg hQ]; linarith

theorem topChargeDensity_nonneg_of_selfDual {ι : Type*} [Fintype ι]
    {F : ι → Fin 4 → Fin 4 → ℝ} (hsd : ∀ a, hodgeStar2 (F a) = F a) :
    0 ≤ topChargeDensity F := by
  simp only [topChargeDensity, hsd, ← sq]
  exact mul_nonneg (by positivity) (triple_sum_sq_nonneg F)

theorem topChargeDensity_nonpos_of_antiSelfDual {ι : Type*} [Fintype ι]
    {F : ι → Fin 4 → Fin 4 → ℝ} (hasd : ∀ a, hodgeStar2 (F a) = -(F a)) :
    topChargeDensity F ≤ 0 := by
  have hsum :
      ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, F a μ ν * hodgeStar2 (F a) μ ν =
        -(∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2) := by
    simp only [hasd, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ← sq]
  simp only [topChargeDensity, hsum, mul_neg]
  exact neg_nonpos.mpr (mul_nonneg (by positivity) (triple_sum_sq_nonneg F))

/-- Exact equality characterization for the pointwise Bogomolny bound:
`S_YM(F) = 8 π² |Q(F)|` iff `F` is everywhere self-dual or everywhere anti-self-dual. -/
theorem bogomolny_pointwise_eq_iff {ι : Type*} [Fintype ι]
    (F : ι → Fin 4 → Fin 4 → ℝ) (hskew : ∀ a, IsSkew2Form (F a)) :
    ymActionDensity F = 8 * Real.pi ^ 2 * |topChargeDensity F| ↔
      (∀ a, hodgeStar2 (F a) = F a) ∨ (∀ a, hodgeStar2 (F a) = -(F a)) := by
  have hsum_zero_iff : ∀ (s : ℝ),
      (1 / 8 : ℝ) * ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4,
        (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 = 0 ↔
      ∀ a, ∀ μ ν, F a μ ν = s * hodgeStar2 (F a) μ ν := by
    intro s
    constructor
    · intro h0 a μ ν
      have hsum0 : ∑ a : ι, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 = 0 := by linarith
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => sq_nonneg _)).mp
        hsum0 a (Finset.mem_univ a)
      have hμ0 := (Finset.sum_eq_zero_iff_of_nonneg (fun μ _ =>
        Finset.sum_nonneg fun ν _ => sq_nonneg _)).mp ha0 μ (Finset.mem_univ μ)
      have hν0 := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => sq_nonneg _)).mp
        hμ0 ν (Finset.mem_univ ν)
      linarith [sq_eq_zero_iff.mp hν0]
    · intro h
      have : ∀ a μ ν, (F a μ ν - s * hodgeStar2 (F a) μ ν) ^ 2 = 0 := fun a μ ν => by
        rw [h a μ ν, sub_self, zero_pow two_ne_zero]
      simp [this]
  constructor
  · intro heq
    rcases le_or_gt 0 (topChargeDensity F) with hQ | hQ
    · left
      rw [abs_of_nonneg hQ] at heq
      have h0 : ymActionDensity F - 8 * Real.pi ^ 2 * (1 * topChargeDensity F) = 0 := by linarith
      rw [bogomolny_sq_identity F hskew 1 (by norm_num), hsum_zero_iff 1] at h0
      intro a; funext μ ν; linarith [h0 a μ ν]
    · right
      rw [abs_of_neg hQ] at heq
      have h0 : ymActionDensity F - 8 * Real.pi ^ 2 * (-1 * topChargeDensity F) = 0 := by linarith
      rw [bogomolny_sq_identity F hskew (-1) (by norm_num), hsum_zero_iff (-1)] at h0
      intro a; funext μ ν; simp only [Pi.neg_apply]; linarith [h0 a μ ν]
  · rintro (hsd | hasd)
    · rw [abs_of_nonneg (topChargeDensity_nonneg_of_selfDual hsd)]
      have h0 := bogomolny_sq_identity F hskew 1 (by norm_num)
      have hR := (hsum_zero_iff 1).mpr (fun a μ ν => by rw [hsd a, one_mul])
      linarith
    · rw [abs_of_nonpos (topChargeDensity_nonpos_of_antiSelfDual hasd)]
      have h0 := bogomolny_sq_identity F hskew (-1) (by norm_num)
      have hR := (hsum_zero_iff (-1)).mpr (fun a μ ν => by rw [hasd a]; simp)
      linarith

/-- 4D Lebesgue-integral Bogomolny bound for any integrable skew-symmetric field strength `F`. -/
theorem bogomolny_integral {ι : Type*} [Fintype ι]
    (F : (Fin 4 → ℝ) → ι → Fin 4 → Fin 4 → ℝ)
    (hskew : ∀ x a, IsSkew2Form (F x a))
    (hS : Integrable (fun x => ymActionDensity (F x)))
    (hQ : Integrable (fun x => topChargeDensity (F x))) :
    8 * Real.pi ^ 2 * |∫ x : Fin 4 → ℝ, topChargeDensity (F x)| ≤
      ∫ x : Fin 4 → ℝ, ymActionDensity (F x) := by
  have hpi : 0 ≤ 8 * Real.pi ^ 2 := by positivity
  have hle1 : 8 * Real.pi ^ 2 * (∫ x : Fin 4 → ℝ, topChargeDensity (F x)) ≤
      ∫ x : Fin 4 → ℝ, ymActionDensity (F x) := by
    rw [← integral_const_mul]
    refine integral_mono (hQ.const_mul _) hS (fun x => ?_)
    nlinarith [bogomolny_pointwise (F x) (hskew x), le_abs_self (topChargeDensity (F x))]
  have hle2 : -(8 * Real.pi ^ 2 * (∫ x : Fin 4 → ℝ, topChargeDensity (F x))) ≤
      ∫ x : Fin 4 → ℝ, ymActionDensity (F x) := by
    have : -(8 * Real.pi ^ 2 * (∫ x : Fin 4 → ℝ, topChargeDensity (F x))) =
        ∫ x : Fin 4 → ℝ, -(8 * Real.pi ^ 2 * topChargeDensity (F x)) := by
      rw [integral_neg, integral_const_mul]
    rw [this]
    refine integral_mono (hQ.const_mul _).neg hS (fun x => ?_)
    nlinarith [bogomolny_pointwise (F x) (hskew x), neg_le_abs (topChargeDensity (F x))]
  rcases le_or_gt 0 (∫ x : Fin 4 → ℝ, topChargeDensity (F x)) with h | h
  · rw [abs_of_nonneg h]; exact hle1
  · rw [abs_of_neg h]; linarith

/-- Sanity check: a mixed self-dual + anti-self-dual field (`η + η̄`) is skew-symmetric and
strictly exceeds the pointwise Bogomolny bound (`S_YM = 6 > 0 = 8 π² |Q|`). -/
theorem bogomolny_strict_mixed_sanity :
    let F : Fin 3 → Fin 4 → Fin 4 → ℝ := fun a μ ν => thooftEta a μ ν + thooftEtaBar a μ ν
    (∀ a, IsSkew2Form (F a)) ∧
    8 * Real.pi ^ 2 * |topChargeDensity F| < ymActionDensity F := by
  intro F
  refine ⟨fun a μ ν => by simp only [F, thooftEta_skew a μ ν, thooftEtaBar_skew a μ ν]; ring, ?_⟩
  have hQ0 : topChargeDensity F = 0 := by
    have hstar : ∀ a, hodgeStar2 (F a) = fun μ ν => thooftEta a μ ν - thooftEtaBar a μ ν := by
      intro a
      simp only [F, hodgeStar2_add, hodgeStar2_thooftEta, hodgeStar2_thooftEtaBar]
      funext μ ν; simp [sub_eq_add_neg]
    simp only [topChargeDensity, hstar]
    have hterm : ∀ a : Fin 3, ∀ μ ν : Fin 4,
        F a μ ν * (thooftEta a μ ν - thooftEtaBar a μ ν) =
          (thooftEta a μ ν) ^ 2 - (thooftEtaBar a μ ν) ^ 2 := fun a μ ν => by simp only [F]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [thooftEta_sq_sum, thooftEtaBar_sq_sum, sub_self, mul_zero]
  have hS : ymActionDensity F = 6 := by
    simp only [ymActionDensity]
    have hexp : ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (F a μ ν) ^ 2 =
        (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftEta a μ ν) ^ 2) +
        2 * (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, thooftEta a μ ν * thooftEtaBar a μ ν) +
        (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, (thooftEtaBar a μ ν) ^ 2) := by
      simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by ring
    rw [hexp, thooftEta_sq_sum, thooftEtaBar_sq_sum]
    simp only [thooftEta_thooftEtaBar_orthogonal, Finset.sum_const_zero]; norm_num
  rw [hQ0, abs_zero, mul_zero, hS]; norm_num

end EverythingIsALie.Gauge.BPSTInstanton4D
