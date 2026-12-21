/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylAnomalyComplete

/-!
# Concrete Exceptional `F₄` Root System, `CartanMatrix.F₄`, Geck Simple Lie Algebra, & Unconditional All-Rep Anomaly Freedom

Realizes the 48-root system `F₄` on `Fin 4 → K` (`§1`), proves `(f4Base K).cartanMatrix = CartanMatrix.F₄` and `-1 ∈ W(F₄)` (`§2`), constructs `F4LieAlgebra := GeckConstruction.lieAlgebra (f4Base ℂ)` with `[IsKilling]` and `[IsSimple]`, and proves unconditional cubic and odd-Cartan anomaly vanishing for every finite-dimensional representation (`§3`).
-/
namespace EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open scoped Matrix
open LieAlgebra RootPairing
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Concrete 48-Root System `F₄` on `Fin 4 → K` -/
section F4RootSystem
/-- Doubled integer-lattice characterization of the 48 roots `2α ∈ ℤ⁴` of `F₄`. -/
def f4IsRootInt (v : Fin 4 → ℤ) : Prop := (∀ k : Fin 4, (v k - v 0) % 2 = 0) ∧ (v ⬝ᵥ v = 4 ∨ v ⬝ᵥ v = 8)
instance : DecidablePred f4IsRootInt := fun _ => inferInstanceAs (Decidable (_ ∧ _))
/-- The 24 positive doubled roots `2α ∈ ℤ⁴` of `F₄` (`0..3` simple, `4..6` axis, `7..16` long, `17..23` spinor). -/
def f4PosRootInt : Fin 24 → (Fin 4 → ℤ) :=
  ![![0, 2, -2, 0],  ![0, 0, 2, -2],  ![0, 0, 0, 2],    ![1, -1, -1, -1],
    ![2, 0, 0, 0],   ![0, 2, 0, 0],   ![0, 0, 2, 0],    ![2, 2, 0, 0],
    ![2, -2, 0, 0],  ![2, 0, 2, 0],   ![2, 0, -2, 0],   ![2, 0, 0, 2],
    ![2, 0, 0, -2],  ![0, 2, 2, 0],   ![0, 2, 0, 2],    ![0, 2, 0, -2],
    ![0, 0, 2, 2],   ![1, 1, 1, 1],   ![1, 1, 1, -1],   ![1, 1, -1, 1],
    ![1, 1, -1, -1], ![1, -1, 1, 1],  ![1, -1, 1, -1],  ![1, -1, -1, 1]]
/-- All 48 doubled roots `2α ∈ ℤ⁴` of `F₄` (`0..23` positive, `24..47` negative) and left inverse `f4Index`. -/
def f4RootInt (i : Fin 48) : Fin 4 → ℤ := if h : i.1 < 24 then f4PosRootInt ⟨i.1, h⟩ else -f4PosRootInt ⟨i.1 - 24, by omega⟩
def f4Index (v : Fin 4 → ℤ) : Fin 48 :=
  ((List.finRange 48).find? fun i => f4RootInt i 0 == v 0 && f4RootInt i 1 == v 1 && f4RootInt i 2 == v 2 && f4RootInt i 3 == v 3).getD 0

private lemma f4Index_f4RootInt (i : Fin 48) : f4Index (f4RootInt i) = i := by revert i; decide
lemma f4RootInt_injective : Function.Injective f4RootInt := Function.LeftInverse.injective f4Index_f4RootInt
private lemma f4RootInt_isRoot (i : Fin 48) : f4IsRootInt (f4RootInt i) := by revert i; decide
private lemma f4RootInt_f4Index_odd : ∀ a b c d : Bool,
    let v : Fin 4 → ℤ := ![if a then 1 else -1, if b then 1 else -1, if c then 1 else -1, if d then 1 else -1]
    f4RootInt (f4Index v) = v := by decide
private lemma f4RootInt_f4Index_even : ∀ a b c d : Fin 3,
    let v : Fin 4 → ℤ := ![2 * (a.1 : ℤ) - 2, 2 * (b.1 : ℤ) - 2, 2 * (c.1 : ℤ) - 2, 2 * (d.1 : ℤ) - 2]
    (v ⬝ᵥ v = 4 ∨ v ⬝ᵥ v = 8) → f4RootInt (f4Index v) = v := by decide
private lemma f4RootInt_f4Index {v : Fin 4 → ℤ} (hv : f4IsRootInt v) : f4RootInt (f4Index v) = v := by
  have hnorm : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 ≤ 8 := by
    have := hv.2; simp only [dotProduct, Fin.sum_univ_four] at this; omega
  have hbnd : ∀ k : Fin 4, -2 ≤ v k ∧ v k ≤ 2 := fun k => by
    have hsq : v k * v k ≤ 8 := by
      fin_cases k <;> dsimp <;>
        nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2), mul_self_nonneg (v 3)]
    exact ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩
  by_cases h0 : v 0 % 2 = 0
  · have hev : ∀ k : Fin 4, v k = -2 ∨ v k = 0 ∨ v k = 2 := fun k => by have := hv.1 k; have := hbnd k; omega
    let g : Fin 4 → Fin 3 := fun k => ⟨((v k + 2) / 2).toNat, by have := hev k; omega⟩
    have hveq : v = ![2 * ((g 0).1 : ℤ) - 2, 2 * ((g 1).1 : ℤ) - 2, 2 * ((g 2).1 : ℤ) - 2, 2 * ((g 3).1 : ℤ) - 2] := by
      have := hev 0; have := hev 1; have := hev 2; have := hev 3; ext k; fin_cases k <;> simp [g] <;> omega
    rw [hveq]; exact f4RootInt_f4Index_even (g 0) (g 1) (g 2) (g 3) (hveq ▸ hv.2)
  · have hodd : ∀ k : Fin 4, v k = 1 ∨ v k = -1 := fun k => by have := hv.1 k; have := hbnd k; omega
    let b : Fin 4 → Bool := fun k => decide (v k = 1)
    have hveq : v = ![if b 0 then 1 else -1, if b 1 then 1 else -1, if b 2 then 1 else -1, if b 3 then 1 else -1] := by
      have := hodd 0; have := hodd 1; have := hodd 2; have := hodd 3; ext k; fin_cases k <;> simp [b] <;> split_ifs <;> omega
    rw [hveq]; exact f4RootInt_f4Index_odd (b 0) (b 1) (b 2) (b 3)

private lemma f4Int_pairing_dvd {v w : Fin 4 → ℤ} (hv : f4IsRootInt v) (hw : f4IsRootInt w) : (v ⬝ᵥ v) ∣ 2 * (w ⬝ᵥ v) := by
  set a1 := (v 1 - v 0) / 2; set a2 := (v 2 - v 0) / 2; set a3 := (v 3 - v 0) / 2
  set b1 := (w 1 - w 0) / 2; set b2 := (w 2 - w 0) / 2; set b3 := (w 3 - w 0) / 2
  have h1 : v 1 = v 0 + 2 * a1 ∧ v 2 = v 0 + 2 * a2 ∧ v 3 = v 0 + 2 * a3 ∧
      w 1 = w 0 + 2 * b1 ∧ w 2 = w 0 + 2 * b2 ∧ w 3 = w 0 + 2 * b3 := by
    have := hv.1 1; have := hv.1 2; have := hv.1 3; have := hw.1 1; have := hw.1 2; have := hw.1 3; omega
  have hdot : w ⬝ᵥ v = 4 * (w 0 * v 0) + 2 * (w 0 * (a1 + a2 + a3) + v 0 * (b1 + b2 + b3) + 2 * (a1 * b1 + a2 * b2 + a3 * b3)) := by
    simp only [dotProduct, Fin.sum_univ_four, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2]; ring
  rcases hv.2 with hv4 | hv8
  · rw [hv4, hdot]; exact ⟨2 * (w 0 * v 0) + w 0 * (a1 + a2 + a3) + v 0 * (b1 + b2 + b3) + 2 * (a1 * b1 + a2 * b2 + a3 * b3), by ring⟩
  · have hq : v 0 * v 0 + v 0 * (a1 + a2 + a3) + a1 * a1 + a2 * a2 + a3 * a3 = 2 := by
      simp only [dotProduct, Fin.sum_univ_four, h1.1, h1.2.1, h1.2.2.1] at hv8; linarith
    have hev : ∀ x : ℤ, (x * x - x) % 2 = 0 := fun x => by rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [Int.sub_emod, Int.mul_emod, h]
    have hprod : ((v 0 + 1) * (a1 + a2 + a3 + 1)) % 2 = 1 := by
      have : (v 0 + 1) * (a1 + a2 + a3 + 1) = 3 - (v 0 * v 0 - v 0) - (a1 * a1 - a1) - (a2 * a2 - a2) - (a3 * a3 - a3) := by linarith
      have := hev (v 0); have := hev a1; have := hev a2; have := hev a3; omega
    have hpar : v 0 % 2 = 0 ∧ (a1 + a2 + a3) % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one (v 0) with hx | hx <;> rcases Int.emod_two_eq_zero_or_one (a1 + a2 + a3) with hy | hy <;>
        simp [Int.mul_emod, Int.add_emod, hx, hy] at hprod ⊢
    have hr : v 0 = 2 * (v 0 / 2) := by omega
    have hs : a1 + a2 + a3 = 2 * ((a1 + a2 + a3) / 2) := by omega
    rw [hv8, hdot]
    exact ⟨w 0 * v 0 + w 0 * ((a1 + a2 + a3) / 2) + (v 0 / 2) * (b1 + b2 + b3) + (a1 * b1 + a2 * b2 + a3 * b3),
      by linear_combination 4 * w 0 * hs + 4 * (b1 + b2 + b3) * hr⟩
private lemma f4Int_refl_isRoot {v w : Fin 4 → ℤ} (hv : f4IsRootInt v) (hw : f4IsRootInt w) :
    f4IsRootInt (w - ((2 * (w ⬝ᵥ v)) / (v ⬝ᵥ v)) • v) := by
  set k : ℤ := (2 * (w ⬝ᵥ v)) / (v ⬝ᵥ v)
  have hk : k * (v ⬝ᵥ v) = 2 * (w ⬝ᵥ v) := Int.ediv_mul_cancel (f4Int_pairing_dvd hv hw)
  refine ⟨fun j => by
    change (w j - k * v j - (w 0 - k * v 0)) % 2 = 0
    rw [show w j - k * v j - (w 0 - k * v 0) = (w j - w 0) - k * (v j - v 0) by ring, Int.sub_emod, hw.1 j, Int.mul_emod, hv.1 j]; simp, ?_⟩
  have hid : (w - k • v) ⬝ᵥ (w - k • v) - w ⬝ᵥ w = k * (k * (v ⬝ᵥ v) - 2 * (w ⬝ᵥ v)) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  rw [hk, sub_self, mul_zero] at hid; rw [show (w - k • v) ⬝ᵥ (w - k • v) = w ⬝ᵥ w by linarith]; exact hw.2
variable (K : Type*) [Field K]
/-- Standard nondegenerate dot-product pairing on `Fin 4 → K`. -/
def f4DotBilin : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] K :=
  LinearMap.mk₂ K (· ⬝ᵥ ·) (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
    (fun _ _ _ => dotProduct_add _ _ _) (fun _ _ _ => dotProduct_smul _ _ _)
instance f4DotBilin_isPerfPair : (f4DotBilin K).IsPerfPair := by
  have hbij : Function.Bijective (f4DotBilin K) := Function.bijective_iff_has_inverse.mpr
    ⟨fun φ k => φ (Pi.single k 1), fun x => funext fun k => by change x ⬝ᵥ Pi.single k 1 = x k; simp [dotProduct_single],
      fun φ => LinearMap.ext fun x => by
        change (fun k => φ (Pi.single k 1)) ⬝ᵥ x = φ x; conv_rhs => rw [← Finset.univ_sum_single x]
        rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [show Pi.single k (x k) = x k • Pi.single k (1 : K) by ext m; by_cases h : m = k <;> simp [h], map_smul, smul_eq_mul, mul_comm]⟩
  exact ⟨hbij, by rwa [show (f4DotBilin K).flip = f4DotBilin K from LinearMap.ext fun x => LinearMap.ext fun y => dotProduct_comm y x]⟩
/-- The `i`-th root `α_i`, coroot `α_i^∨`, and short axis indices `e_k` of `F₄`. -/
def f4RootVec (i : Fin 48) : Fin 4 → K := fun k => (f4RootInt i k : K) / 2
def f4CorootVec (i : Fin 48) : Fin 4 → K := fun k => (4 / ((f4RootInt i ⬝ᵥ f4RootInt i : ℤ) : K)) * (f4RootInt i k : K)
def f4AxisIdx : Fin 4 → Fin 48 := ![4, 5, 6, 2]

private lemma f4Root_coroot_dot [CharZero K] (i j : Fin 48) :
    f4DotBilin K (f4RootVec K i) (f4CorootVec K j) = (((2 * (f4RootInt i ⬝ᵥ f4RootInt j)) / (f4RootInt j ⬝ᵥ f4RootInt j) : ℤ) : K) := by
  have hj := f4RootInt_isRoot j
  have hne : ((f4RootInt j ⬝ᵥ f4RootInt j : ℤ) : K) ≠ 0 := by rcases hj.2 with h | h <;> rw [h] <;> norm_num
  rw [(eq_div_iff hne).mpr (by exact_mod_cast Int.ediv_mul_cancel (f4Int_pairing_dvd hj (f4RootInt_isRoot i)) :
    (((2 * (f4RootInt i ⬝ᵥ f4RootInt j)) / (f4RootInt j ⬝ᵥ f4RootInt j) : ℤ) : K) *
      ((f4RootInt j ⬝ᵥ f4RootInt j : ℤ) : K) = (2 : K) * ((f4RootInt i ⬝ᵥ f4RootInt j : ℤ) : K))]
  change f4RootVec K i ⬝ᵥ f4CorootVec K j = _
  simp only [f4RootVec, f4CorootVec, dotProduct, Fin.sum_univ_four, Int.cast_add, Int.cast_mul]; field_simp [hne]; ring
private lemma f4RootVec_injective [CharZero K] : Function.Injective (f4RootVec K) := fun i j hij =>
  f4RootInt_injective <| funext fun k => Int.cast_injective <| show (f4RootInt i k : K) = (f4RootInt j k : K) by
    simpa [f4RootVec, div_mul_cancel₀ _ (two_ne_zero (α := K))] using congr_arg (· * (2 : K)) (congr_fun hij k)
private lemma f4CorootVec_injective [CharZero K] : Function.Injective (f4CorootVec K) := fun i j hij => by
  have hcalc : ∀ m : Fin 48, f4CorootVec K m ⬝ᵥ f4CorootVec K m = (16 : K) / ((f4RootInt m ⬝ᵥ f4RootInt m : ℤ) : K) := fun m => by
    have hm : ((f4RootInt m ⬝ᵥ f4RootInt m : ℤ) : K) ≠ 0 := by rcases (f4RootInt_isRoot m).2 with h | h <;> rw [h] <;> norm_num
    simp only [f4CorootVec, dotProduct, Fin.sum_univ_four, Int.cast_add, Int.cast_mul]; field_simp [hm]; ring
  have hnorm : f4RootInt i ⬝ᵥ f4RootInt i = f4RootInt j ⬝ᵥ f4RootInt j := by
    have hsq : f4CorootVec K i ⬝ᵥ f4CorootVec K i = f4CorootVec K j ⬝ᵥ f4CorootVec K j := by rw [hij]
    rw [hcalc i, hcalc j] at hsq
    rcases (f4RootInt_isRoot i).2 with h1 | h1 <;> rcases (f4RootInt_isRoot j).2 with h2 | h2 <;>
      rw [h1, h2] at hsq ⊢ <;> first | rfl | norm_num at hsq
  refine f4RootInt_injective <| funext fun k => Int.cast_injective (α := K) ?_
  have hk := congr_fun hij k; simp only [f4CorootVec, hnorm] at hk
  exact mul_left_cancel₀ (by rcases (f4RootInt_isRoot j).2 with h | h <;> rw [h] <;> norm_num) hk
private lemma f4RootVec_span_top [CharZero K] : Submodule.span K (Set.range (f4RootVec K)) = ⊤ := by
  have hax : ∀ k : Fin 4, f4RootVec K (f4AxisIdx k) = Pi.single k (1 : K) := fun k => by
    ext m; fin_cases k <;> fin_cases m <;> simp [f4RootVec, f4AxisIdx, f4RootInt, f4PosRootInt]
  rw [eq_top_iff]; intro x _; rw [← Finset.univ_sum_single x]; refine Submodule.sum_mem _ fun k _ => ?_
  rw [show Pi.single k (x k) = x k • Pi.single k (1 : K) by ext m; by_cases h : m = k <;> simp [h], ← hax k]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f4AxisIdx k, rfl⟩)

/-- **Concrete Native Mathlib `RootPairing` of Type `F₄` on `Fin 4 → K`**. -/
noncomputable def f4RootPairing [CharZero K] : RootPairing (Fin 48) K (Fin 4 → K) (Fin 4 → K) :=
  RootPairing.mk'' (f4DotBilin K) ⟨f4RootVec K, f4RootVec_injective K⟩ ⟨f4CorootVec K, f4CorootVec_injective K⟩
    (fun i => by change f4DotBilin K (f4RootVec K i) (f4CorootVec K i) = 2
                 rw [f4Root_coroot_dot]; rcases (f4RootInt_isRoot i).2 with h | h <;> rw [h] <;> norm_num)
    (fun i => by
      rintro - ⟨j, rfl⟩; set k : ℤ := (2 * (f4RootInt j ⬝ᵥ f4RootInt i)) / (f4RootInt i ⬝ᵥ f4RootInt i)
      refine ⟨f4Index (f4RootInt j - k • f4RootInt i), ?_⟩
      change f4RootVec K (f4Index (f4RootInt j - k • f4RootInt i)) =
        f4RootVec K j - (f4DotBilin K (f4RootVec K j) (f4CorootVec K i)) • f4RootVec K i
      rw [f4Root_coroot_dot]; ext m
      simp only [f4RootVec, f4RootInt_f4Index (f4Int_refl_isRoot (f4RootInt_isRoot i) (f4RootInt_isRoot j)),
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul, k]; ring)
    (f4RootVec_span_top K)

instance f4RootPairing_isCrystallographic [CharZero K] : (f4RootPairing K).IsCrystallographic where
  exists_value i j := ⟨(2 * (f4RootInt i ⬝ᵥ f4RootInt j)) / (f4RootInt j ⬝ᵥ f4RootInt j), (f4Root_coroot_dot K i j).symm⟩
instance f4RootPairing_isRootSystem [CharZero K] : (f4RootPairing K).IsRootSystem :=
  RootPairing.isRootSystem_mk'' fun i j => ⟨(2 * (f4RootInt i ⬝ᵥ f4RootInt j)) / (f4RootInt j ⬝ᵥ f4RootInt j), (f4Root_coroot_dot K i j).symm⟩
instance f4RootPairing_isReduced [CharZero K] : (f4RootPairing K).IsReduced where
  eq_or_eq_neg i j hdep := by
    rw [LinearIndependent.pair_iff] at hdep; push Not at hdep; obtain ⟨a, b, hab, hne⟩ := hdep
    have ha0 : a ≠ 0 := fun h0 => by
      subst h0; simp only [zero_smul, zero_add] at hab; exact (smul_eq_zero.mp hab).elim (hne rfl) ((f4RootPairing K).ne_zero j)
    set v := f4RootInt i; set w := f4RootInt j
    have hminor : ∀ m n : Fin 4, v m * w n = v n * w m := fun m n => Int.cast_injective (α := K) <| mul_left_cancel₀ ha0 <| by
      have hm : a * ((v m : K) / 2) + b * ((w m : K) / 2) = 0 := congr_fun hab m
      have hn : a * ((v n : K) / 2) + b * ((w n : K) / 2) = 0 := congr_fun hab n
      push_cast; linear_combination 2 * (w n : K) * hm - 2 * (w m : K) * hn
    have hcs : (v ⬝ᵥ w) * (v ⬝ᵥ w) = (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
      simp only [dotProduct, Fin.sum_univ_four]
      have := hminor 0 1; have := hminor 0 2; have := hminor 0 3; have := hminor 1 2; have := hminor 1 3; have := hminor 2 3; nlinarith
    have hdot0 : ∀ u : Fin 4 → ℤ, u ⬝ᵥ u = 0 → ∀ m, u m = 0 := fun u hu m => by
      simp only [dotProduct, Fin.sum_univ_four] at hu
      fin_cases m <;> dsimp <;> nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1), mul_self_nonneg (u 2), mul_self_nonneg (u 3)]
    have hno32 : ∀ t : ℤ, t * t ≠ 32 := fun t ht => by rcases (by omega : t ≤ -6 ∨ (-5 ≤ t ∧ t ≤ 5) ∨ 6 ≤ t) with h | ⟨_, _⟩ | h <;> nlinarith
    have hs : ∀ s : ℤ, v ⬝ᵥ v = s → w ⬝ᵥ w = s → (v - w) ⬝ᵥ (v - w) = 0 ∨ (v + w) ⬝ᵥ (v + w) = 0 := fun s h1 h2 => by
      rw [h1, h2] at hcs
      have : (v - w) ⬝ᵥ (v - w) = 2 * s - 2 * (v ⬝ᵥ w) ∧ (v + w) ⬝ᵥ (v + w) = 2 * s + 2 * (v ⬝ᵥ w) := by
        simp only [dotProduct, Pi.sub_apply, Pi.add_apply, Fin.sum_univ_four] at h1 h2 ⊢; constructor <;> linarith
      rcases mul_eq_zero.mp (show (v ⬝ᵥ w - s) * (v ⬝ᵥ w + s) = 0 by linarith) with h | h <;> [left; right] <;> linarith
    have hvw : (v - w) ⬝ᵥ (v - w) = 0 ∨ (v + w) ⬝ᵥ (v + w) = 0 := by
      rcases (f4RootInt_isRoot i).2 with hi | hi <;> rcases (f4RootInt_isRoot j).2 with hj | hj
      · exact hs 4 hi hj
      · exact absurd (by rw [hi, hj] at hcs; exact hcs) (hno32 _)
      · exact absurd (by rw [hi, hj] at hcs; exact hcs) (hno32 _)
      · exact hs 8 hi hj
    rcases hvw with h | h
    · left; ext m; change (v m : K) / 2 = (w m : K) / 2; rw [sub_eq_zero.mp (hdot0 _ h m)]
    · right; ext m; change (v m : K) / 2 = -((w m : K) / 2); rw [eq_neg_of_add_eq_zero_left (hdot0 _ h m)]; push_cast; ring
private lemma f4_reflection_axis [CharZero K] (k : Fin 4) (x : Fin 4 → K) :
    (f4RootPairing K).reflection (f4AxisIdx k) x = fun j => if j = k then -(x k) else x j := by
  ext j; change x j - (x ⬝ᵥ f4CorootVec K (f4AxisIdx k)) * f4RootVec K (f4AxisIdx k) j = _
  fin_cases k <;> fin_cases j <;> simp [f4AxisIdx, f4CorootVec, f4RootVec, f4RootInt, f4PosRootInt, dotProduct, Fin.sum_univ_four] <;> ring
instance f4RootPairing_isIrreducible [CharZero K] : (f4RootPairing K).IsIrreducible := by
  refine IsIrreducible.mk' (f4RootPairing K) fun q hq hne => ?_
  have extract : ∀ z ∈ q, ∀ j : Fin 4, z j ≠ 0 → Pi.single j (1 : K) ∈ q := fun z hz j hzj => by
    have hsub : z - (f4RootPairing K).reflection (f4AxisIdx j) z ∈ q := q.sub_mem hz (hq (f4AxisIdx j) hz)
    have heq : z - (f4RootPairing K).reflection (f4AxisIdx j) z = (2 * z j) • Pi.single j (1 : K) := by
      ext m; rw [Pi.sub_apply, f4_reflection_axis]; by_cases h : m = j
      · subst h; simp; ring
      · simp [h]
    rw [heq] at hsub; exact (q.smul_mem_iff (mul_ne_zero two_ne_zero hzj)).mp hsub
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k, hxk⟩ : ∃ k : Fin 4, x k ≠ 0 := by by_contra h; push Not at h; exact hx0 (funext h)
  have hspin : (f4RootPairing K).reflection 17 (Pi.single k (1 : K)) ∈ q := hq 17 (extract x hx k hxk)
  have hspin_ne : ∀ j : Fin 4, (f4RootPairing K).reflection 17 (Pi.single k (1 : K)) j ≠ 0 := fun j => by
    change (Pi.single k (1 : K) : Fin 4 → K) j - ((Pi.single k (1 : K) : Fin 4 → K) ⬝ᵥ f4CorootVec K 17) * f4RootVec K 17 j ≠ 0
    fin_cases k <;> fin_cases j <;> simp [f4CorootVec, f4RootVec, f4RootInt, f4PosRootInt, dotProduct, Fin.sum_univ_four] <;> norm_num
  rw [eq_top_iff]; intro y _; rw [← Finset.univ_sum_single y]; refine Submodule.sum_mem _ fun j _ => ?_
  rw [show Pi.single j (y j) = y j • Pi.single j (1 : K) by ext m; by_cases h : m = j <;> simp [h]]
  exact Submodule.smul_mem _ _ (extract _ hspin j (hspin_ne j))
end F4RootSystem

/-! ### 2. Explicit Base `f4Base K`, `CartanMatrix.F₄`, & `-1 ∈ W(F₄)` -/
section F4BaseAndWeyl
variable (K : Type*) [Field K] [CharZero K]
private def f4RootSimpleCoeff (v : Fin 4 → ℤ) : Fin 4 → ℤ
  | 0 => (v 0 + v 1) / 2 | 1 => v 0 + (v 1 + v 2) / 2 | 2 => (3 * v 0 + v 1 + v 2 + v 3) / 2 | 3 => v 0
private def f4CorootSimpleCoeff (i : Fin 48) : Fin 4 → ℤ :=
  let v := f4RootInt i; let c := f4RootSimpleCoeff v; if v ⬝ᵥ v = 4 then ![2 * c 0, 2 * c 1, c 2, c 3] else ![c 0, c 1, c 2 / 2, c 3 / 2]
private lemma f4RootSimpleCoeff_spec (i : Fin 48) :
    (∀ k : Fin 4, f4RootInt i k = ∑ j : Fin 4, f4RootSimpleCoeff (f4RootInt i) j * f4RootInt ⟨j.1, by omega⟩ k) ∧
    ((∀ j : Fin 4, 0 ≤ f4RootSimpleCoeff (f4RootInt i) j) ∨ (∀ j : Fin 4, f4RootSimpleCoeff (f4RootInt i) j ≤ 0)) := by revert i; decide
private lemma f4CorootSimpleCoeff_spec (i : Fin 48) :
    (∀ k : Fin 4, (8 / (f4RootInt i ⬝ᵥ f4RootInt i)) * f4RootInt i k =
      ∑ j : Fin 4, f4CorootSimpleCoeff i j * ((8 / (f4RootInt ⟨j.1, by omega⟩ ⬝ᵥ f4RootInt ⟨j.1, by omega⟩)) * f4RootInt ⟨j.1, by omega⟩ k)) ∧
    ((∀ j : Fin 4, 0 ≤ f4CorootSimpleCoeff i j) ∨ (∀ j : Fin 4, f4CorootSimpleCoeff i j ≤ 0)) := by revert i; decide
private lemma linearIndepOn_f4SimpleRoot : LinearIndepOn K (f4RootPairing K).root (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48)) := by
  rw [linearIndepOn_iff']; intro s g hs hsum i hi
  have hs' : s ⊆ ({0, 1, 2, 3} : Finset (Fin 48)) := fun x hx => by simpa [Finset.mem_coe] using hs hx
  let a : Fin 48 → K := fun j => if j ∈ s then g j else 0
  have hsum4 : a 0 • f4RootVec K 0 + a 1 • f4RootVec K 1 + a 2 • f4RootVec K 2 + a 3 • f4RootVec K 3 = 0 := by
    have hsub : ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 48)), a j • f4RootVec K j = 0 := by
      change ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 48)), a j • (f4RootPairing K).root j = 0
      rw [← Finset.sum_subset hs' (fun _ _ h => by simp [a, h])]; exact (Finset.sum_congr rfl fun j hj => by simp [a, hj]).trans hsum
    simpa only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Fin.reduceEq, or_self, not_false_eq_true, add_assoc] using hsub
  have h0 := congr_fun hsum4 0; have h1 := congr_fun hsum4 1; have h2 := congr_fun hsum4 2; have h3 := congr_fun hsum4 3
  simp [f4RootVec, f4RootInt, f4PosRootInt] at h0 h1 h2 h3
  have ha0 : a 0 = 0 := by linear_combination h1 + (1 / 2 : K) * h0
  have ha1 : a 1 = 0 := by linear_combination h2 + ha0 + (1 / 2 : K) * h0
  have ha2 : a 2 = 0 := by linear_combination h3 + ha1 + (1 / 2 : K) * h0
  have hi4 := hs' hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi4
  rcases hi4 with rfl | rfl | rfl | rfl; · simpa [a, hi] using ha0
  · simpa [a, hi] using ha1
  · simpa [a, hi] using ha2
  · simpa [a, hi] using h0
private lemma linearIndepOn_f4SimpleCoroot : LinearIndepOn K (f4RootPairing K).coroot (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48)) := by
  rw [linearIndepOn_iff']; intro s g hs hsum i hi
  let sc : Fin 48 → K := fun j => 8 / ((f4RootInt j ⬝ᵥ f4RootInt j : ℤ) : K)
  have hsum' : ∑ j ∈ s, (g j * sc j) • (f4RootPairing K).root j = 0 := by
    convert hsum using 2 with j; change (g j * sc j) • f4RootVec K j = g j • f4CorootVec K j
    ext m; simp only [f4CorootVec, f4RootVec, sc, Pi.smul_apply, smul_eq_mul]; ring
  exact (mul_eq_zero.mp (linearIndepOn_iff'.mp (linearIndepOn_f4SimpleRoot K) s (fun j => g j * sc j) hs hsum' i hi)).resolve_right
    (by rcases (f4RootInt_isRoot i).2 with h | h <;> simp [sc, h])
private lemma addSubmonoid_mem_or_neg_mem_of_int {M : Type*} [AddCommGroup M] [Module K M]
    (f : Fin 48 → M) (i : Fin 48) (c : Fin 4 → ℤ) (hsum : f i = ∑ j : Fin 4, (c j : K) • f ⟨j.1, by omega⟩)
    (hsign : (∀ j : Fin 4, 0 ≤ c j) ∨ (∀ j : Fin 4, c j ≤ 0)) :
    f i ∈ AddSubmonoid.closure (f '' (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48))) ∨
      -f i ∈ AddSubmonoid.closure (f '' (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48))) := by
  have hmem : ∀ j : Fin 4, f ⟨j.1, by omega⟩ ∈ AddSubmonoid.closure (f '' (({0, 1, 2, 3} : Finset (Fin 48)) : Set (Fin 48))) :=
    fun j => AddSubmonoid.subset_closure ⟨⟨j.1, by omega⟩, by fin_cases j <;> simp, rfl⟩
  rcases hsign with hpos | hneg
  · left; rw [hsum, show ∑ j : Fin 4, (c j : K) • f ⟨j.1, by omega⟩ = ∑ j : Fin 4, (c j).toNat • f ⟨j.1, by omega⟩ from
      Finset.sum_congr rfl fun j _ => by rw [← Nat.cast_smul_eq_nsmul K]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (hpos j)).symm]
    exact sum_mem fun j _ => nsmul_mem (hmem j) _
  · right; rw [hsum, ← Finset.sum_neg_distrib, show ∑ j : Fin 4, -((c j : K) • f ⟨j.1, by omega⟩) =
        ∑ j : Fin 4, (-c j).toNat • f ⟨j.1, by omega⟩ from Finset.sum_congr rfl fun j _ => by
      rw [← neg_smul, ← Nat.cast_smul_eq_nsmul K]; congr 1; exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr (hneg j))).symm]
    exact sum_mem fun j _ => nsmul_mem (hmem j) _

/-- Explicit simple base `{α₀, α₁, α₂, α₃}` of `f4RootPairing K`. -/
noncomputable def f4Base : (f4RootPairing K).Base where
  support := {0, 1, 2, 3}
  linearIndepOn_root := linearIndepOn_f4SimpleRoot K
  linearIndepOn_coroot := linearIndepOn_f4SimpleCoroot K
  root_mem_or_neg_mem i := by
    obtain ⟨hsum, hsign⟩ := f4RootSimpleCoeff_spec i
    refine addSubmonoid_mem_or_neg_mem_of_int K (f4RootPairing K).root i (f4RootSimpleCoeff (f4RootInt i)) ?_ hsign
    ext k; change (f4RootInt i k : K) / 2 = _; rw [hsum k, Finset.sum_apply]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (f4RootSimpleCoeff (f4RootInt i) j : K) * ((f4RootInt ⟨j.1, by omega⟩ k : K) / 2); ring
  coroot_mem_or_neg_mem i := by
    obtain ⟨hsum, hsign⟩ := f4CorootSimpleCoeff_spec i
    have hcor : ∀ m : Fin 48, ∀ k : Fin 4, (f4RootPairing K).coroot m k = (((8 / (f4RootInt m ⬝ᵥ f4RootInt m)) * f4RootInt m k : ℤ) : K) / 2 :=
      fun m k => by change (4 / ((f4RootInt m ⬝ᵥ f4RootInt m : ℤ) : K)) * (f4RootInt m k : K) = _
                    rcases (f4RootInt_isRoot m).2 with h | h <;> rw [h] <;> push_cast <;> ring
    refine addSubmonoid_mem_or_neg_mem_of_int K (f4RootPairing K).coroot i (f4CorootSimpleCoeff i) ?_ hsign
    ext k; rw [hcor i k, hsum k, Finset.sum_apply]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = (f4CorootSimpleCoeff i j : K) * (f4RootPairing K).coroot ⟨j.1, by omega⟩ k; rw [hcor ⟨j.1, by omega⟩ k]; push_cast; ring

/-- Canonical equivalence `(f4Base K).support ≃ Fin 4`. -/
def f4BaseSupportEquiv : (f4Base K).support ≃ Fin 4 where
  toFun i := ⟨i.1.1, by have hi : i.1 ∈ ({0, 1, 2, 3} : Finset (Fin 48)) := i.2
                        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with h | h | h | h <;> rw [h] <;> decide⟩
  invFun j := ⟨⟨j.1, by omega⟩, by change (⟨j.1, by omega⟩ : Fin 48) ∈ ({0, 1, 2, 3} : Finset (Fin 48)); fin_cases j <;> simp⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
private lemma f4CartanInt_eq (a b : Fin 4) :
    (2 * (f4RootInt ⟨a.1, by omega⟩ ⬝ᵥ f4RootInt ⟨b.1, by omega⟩)) / (f4RootInt ⟨b.1, by omega⟩ ⬝ᵥ f4RootInt ⟨b.1, by omega⟩) = CartanMatrix.F₄ a b := by
  fin_cases a <;> fin_cases b <;> decide
/-- **Exact Cartan Matrix Identification:** `(f4Base K).cartanMatrix` equals `CartanMatrix.F₄`. -/
theorem f4Base_cartanMatrix_eq :
    (f4Base K).cartanMatrix.reindex (f4BaseSupportEquiv K) (f4BaseSupportEquiv K) = CartanMatrix.F₄ := by
  ext i j; apply Int.cast_injective (α := K)
  have hpair : ((f4Base K).cartanMatrix ((f4BaseSupportEquiv K).symm i) ((f4BaseSupportEquiv K).symm j) : K) =
      (f4RootPairing K).pairing ((f4BaseSupportEquiv K).symm i).1 ((f4BaseSupportEquiv K).symm j).1 := by
    simpa using (f4Base K).algebraMap_cartanMatrixIn_apply ℤ ((f4BaseSupportEquiv K).symm i) ((f4BaseSupportEquiv K).symm j)
  change ((f4Base K).cartanMatrix ((f4BaseSupportEquiv K).symm i) ((f4BaseSupportEquiv K).symm j) : K) = _
  rw [hpair]; change f4DotBilin K (f4RootVec K ⟨i.1, by omega⟩) (f4CorootVec K ⟨j.1, by omega⟩) = _
  rw [f4Root_coroot_dot]; exact_mod_cast f4CartanInt_eq i j
/-- **`-1 ∈ W(F₄)`:** product `s_{e₀} * s_{e₁} * s_{e₂} * s_{e₃}` of the 4 orthogonal axis reflections. -/
theorem f4_neg_one_in_weylGroup : ∃ w ∈ (f4RootPairing K).weylGroup, ∀ x : Fin 4 → K, w • x = -x := by
  let P := f4RootPairing K; let s : Fin 4 → P.Aut := fun k => RootPairing.Equiv.reflection P (f4AxisIdx k)
  refine ⟨s 0 * s 1 * s 2 * s 3, mul_mem (mul_mem (mul_mem (P.reflection_mem_weylGroup _) (P.reflection_mem_weylGroup _))
    (P.reflection_mem_weylGroup _)) (P.reflection_mem_weylGroup _), fun x => ?_⟩
  simp only [mul_smul, s, RootPairing.Equiv.reflection_smul, P, f4_reflection_axis]; ext j; fin_cases j <;> simp
end F4BaseAndWeyl

/-! ### 3. `GeckConstruction` Simple Lie Algebra `F₄` & Unconditional All-Rep Anomaly Freedom -/
section GeckF4AnomalyFreedom
section EquivTransport
variable {ι₁ ι₂ K M₁ N₁ M₂ N₂ : Type*} [Field K] [AddCommGroup M₁] [Module K M₁] [AddCommGroup N₁] [Module K N₁]
  [AddCommGroup M₂] [Module K M₂] [AddCommGroup N₂] [Module K N₂] {P : RootPairing ι₁ K M₁ N₁} {Q : RootPairing ι₂ K M₂ N₂}
private lemma rootPairing_equiv_reflection_apply (e : P.Equiv Q) (i : ι₁) (x : M₁) :
    e.weightMap (P.reflection i x) = Q.reflection (e.indexEquiv i) (e.weightMap x) := by
  have hcor : Q.coroot' (e.indexEquiv i) (e.weightMap x) = P.coroot' i x := by
    have ht := LinearMap.congr_fun (e.toHom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv i))) x
    have hc := e.toHom.coroot_coweightMap_apply P Q (e.indexEquiv i); rw [Equiv.symm_apply_apply] at hc; simpa [hc] using ht
  simp only [RootPairing.reflection_apply, map_sub, map_smul, hcor, e.toHom.root_weightMap_apply P Q i]
private lemma rootPairing_equiv_isIrreducible (e : P.Equiv Q) [P.IsIrreducible] : Q.IsIrreducible := by
  obtain ⟨x₁, x₂, hxne⟩ := (RootPairing.IsIrreducible.nontrivial P).exists_pair_ne
  have : Nontrivial M₂ := ⟨⟨e.weightMap x₁, e.weightMap x₂, fun h => hxne (e.weightEquiv.injective h)⟩⟩
  refine RootPairing.IsIrreducible.mk' Q fun q hq hne => ?_
  let q' : Submodule K M₁ := q.comap e.weightMap
  have hq' : ∀ i, q' ∈ Module.End.invtSubmodule (P.reflection i) := fun i => by
    rw [Module.End.mem_invtSubmodule]; intro x hx; change e.weightMap (P.reflection i x) ∈ q
    rw [rootPairing_equiv_reflection_apply]; exact hq (e.indexEquiv i) hx
  have hne' : q' ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; intro hbot
    have hmem : e.weightEquiv.symm y ∈ q' := by change e.weightMap (e.weightEquiv.symm y) ∈ q; simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem; exact hy0 (by simpa [hmem] using (e.weightEquiv.apply_symm_apply y).symm)
  rw [eq_top_iff]; intro y _
  have : e.weightEquiv.symm y ∈ q' := (RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q' hq' hne') ▸ Submodule.mem_top
  simpa [q'] using this
private lemma rootPairing_equiv_neg_one_in_weylGroup (e : P.Equiv Q)
    (hNeg : ∃ w ∈ P.weylGroup, ∀ x : M₁, w • x = -x) : ∃ w ∈ Q.weylGroup, ∀ y : M₂, w • y = -y := by
  let conj : P.Aut → Q.Aut := fun w => RootPairing.Equiv.comp (RootPairing.Equiv.comp e w) (RootPairing.Equiv.symm P Q e)
  have hconj : ∀ w ∈ P.weylGroup, conj w ∈ Q.weylGroup := fun w hw => by
    induction hw using RootPairing.weylGroup.induction with
    | mem i =>
      rw [show conj (RootPairing.Equiv.reflection P i) = RootPairing.Equiv.reflection Q (e.indexEquiv i) by
        apply RootPairing.Equiv.weightHom_injective Q; ext y
        change e.weightMap (P.reflection i (e.weightEquiv.symm y)) = Q.reflection (e.indexEquiv i) y
        rw [rootPairing_equiv_reflection_apply, RootPairing.Equiv.weightMap_weightEquiv_symm]]
      exact Q.reflection_mem_weylGroup (e.indexEquiv i)
    | one =>
      have h1 : conj 1 = 1 := by
        apply RootPairing.Equiv.weightHom_injective Q; ext y
        change e.weightMap (e.weightEquiv.symm y) = y; exact RootPairing.Equiv.weightMap_weightEquiv_symm P Q e y
      rw [h1]; exact one_mem _
    | mul w₁ w₂ _ _ ih₁ ih₂ =>
      rw [show conj (w₁ * w₂) = conj w₁ * conj w₂ by
        apply RootPairing.Equiv.weightHom_injective Q; ext y
        change e.weightMap (w₁ • (w₂ • e.weightEquiv.symm y)) =
          e.weightMap (w₁ • e.weightEquiv.symm (e.weightMap (w₂ • e.weightEquiv.symm y))); simp]
      exact mul_mem ih₁ ih₂
  obtain ⟨w, hwW, hwNeg⟩ := hNeg
  refine ⟨conj w, hconj w hwW, fun y => ?_⟩
  change e.weightMap (w • e.weightEquiv.symm y) = -y; rw [hwNeg, map_neg, RootPairing.Equiv.weightMap_weightEquiv_symm]
end EquivTransport

/-- Concrete exceptional simple Lie algebra `F₄` over `ℂ` and Cartan subalgebra `𝔥 ⊂ F₄` via `GeckConstruction`. -/
noncomputable abbrev F4LieAlgebra := RootPairing.GeckConstruction.lieAlgebra (f4Base ℂ)
noncomputable abbrev F4Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (f4Base ℂ)
instance f4LieAlgebra_isKilling : LieAlgebra.IsKilling ℂ F4LieAlgebra := LieAlgebra.HasTrivialRadical.instIsKilling ℂ F4LieAlgebra
instance f4LieAlgebra_isSimple : LieAlgebra.IsSimple ℂ F4LieAlgebra := by
  have : (LieAlgebra.IsKilling.rootSystem F4Cartan).IsIrreducible :=
    rootPairing_equiv_isIrreducible (RootPairing.GeckConstruction.equivRootSystem (f4Base ℂ))
  exact (LieAlgebra.IsKilling.isSimple_iff_isIrreducible (H := F4Cartan)).mp this
/-- `-1 ∈ W(F₄)` inside Mathlib's native `(IsKilling.rootSystem F4Cartan).weylGroup`. -/
theorem f4LieAlgebra_neg_one_in_weylGroup :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem F4Cartan).weylGroup, ∀ α : Module.Dual ℂ F4Cartan, w • α = -α :=
  rootPairing_equiv_neg_one_in_weylGroup (RootPairing.GeckConstruction.equivRootSystem (f4Base ℂ)) (f4_neg_one_in_weylGroup ℂ)
/-- **Unconditional All-Rep Anomaly Freedom of `F₄` (Lie-Hom Form).** -/
theorem f4_all_fin_dim_reps_anomaly_free_hom {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : F4LieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : F4LieAlgebra, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : F4LieAlgebra, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) :=
  isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_isAlgClosed F4Cartan f4LieAlgebra_neg_one_in_weylGroup ρ
/-- **Unconditional All-Rep Anomaly Freedom of `F₄` (Lie-Module Form):** every finite-dimensional `F4LieAlgebra`-module has vanishing cubic anomaly trace. -/
theorem f4_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule F4LieAlgebra V] [LieModule ℂ F4LieAlgebra V] (x y z : F4LieAlgebra) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ F4LieAlgebra V) x y z = 0 :=
  (f4_all_fin_dim_reps_anomaly_free_hom (LieModule.toEnd ℂ F4LieAlgebra V)).1 x y z
/-- **All Odd-Power Cartan Traces Vanish on Every Finite-Dimensional `F₄`-Representation.** -/
theorem f4_all_fin_dim_reps_odd_cartan_trace_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule F4LieAlgebra V] [LieModule ℂ F4LieAlgebra V] (k : ℕ) (h : F4Cartan) :
    LinearMap.trace ℂ V ((LieModule.toEnd ℂ F4LieAlgebra V (h : F4LieAlgebra)) ^ (2 * k + 1)) = 0 :=
  isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl F4Cartan
    f4LieAlgebra_neg_one_in_weylGroup (LieModule.toEnd ℂ F4LieAlgebra V) k h
/-- Non-vacuity witness: Geck's concrete 52-dimensional irreducible representation of `F4LieAlgebra`. -/
theorem f4_geck_52d_rep_anomaly_free :
    Module.finrank ℂ ((f4Base ℂ).support ⊕ Fin 48 → ℂ) = 52 ∧ LieModule.IsIrreducible ℂ F4LieAlgebra ((f4Base ℂ).support ⊕ Fin 48 → ℂ) ∧
      (∀ x y z : F4LieAlgebra, repSymCubicTraceK ℂ (LieModule.toEnd ℂ F4LieAlgebra ((f4Base ℂ).support ⊕ Fin 48 → ℂ)) x y z = 0) :=
  ⟨by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      have h4 : (f4Base ℂ).support.card = 4 := by decide
      simp [h4],
   inferInstance, fun x y z => f4_all_fin_dim_reps_anomaly_free x y z⟩
end GeckF4AnomalyFreedom
end EverythingIsALie.Lie.Algebras