/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Data.ZMod.Basic

/-!
# Concrete Rank-6 Exceptional `E₆` Weight Lattice, `ℤ₃` Center, and Weyl Group `W(E₆)`

Constructs the concrete `E₆` weight lattice `P(E₆) ≅ ℤ⁶`, Bourbaki Cartan matrix `CartanMatrix.E₆`,
symmetrized inverse Gram matrix `e6Gram = 3 · C_{E₆}⁻¹`, orthogonal `D₅ × U(1)` embedding
`e6ToU : P(E₆) ↪ ℤ⁶`, exact `ℤ₃` center isomorphism `e6CenterEquiv : P(E₆)/Q(E₆) ≃+ ZMod 3`, the
`27` weights of the fundamental representation `V(ω₀)`, and the concrete Weyl group
`E6Weyl ⊂ GL₆(ℤ)` with orbit–stabilizer bijection `E6CosetIdx × EvenSignedPerm 5 ≃ E6Weyl`
proving `|W(E₆)| = 27 × 1920 = 51840`.
-/

namespace EverythingIsALie.CompactLie.E6
open EverythingIsALie.Lie
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. `E₆` Weight Lattice `P(E₆) ≅ ℤ⁶`, Root Lattice `Q(E₆)`, and `ℤ₃` Center -/

/-- Bourbaki `E₆` Cartan matrix and symmetrized inverse Gram matrix `e6Gram = 3 · C_{E₆}⁻¹`. -/
def e6Cartan : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![2, 0, -1, 0, 0, 0], ![0, 2, 0, -1, 0, 0], ![-1, 0, 2, -1, 0, 0],
    ![0, -1, -1, 2, -1, 0], ![0, 0, 0, -1, 2, -1], ![0, 0, 0, 0, -1, 2]]
def e6Gram : Matrix (Fin 6) (Fin 6) ℤ :=
  ![![4, 3, 5, 6, 4, 2], ![3, 6, 6, 9, 6, 3], ![5, 6, 10, 12, 8, 4],
    ![6, 9, 12, 18, 12, 6], ![4, 6, 8, 12, 10, 5], ![2, 3, 4, 6, 5, 4]]
theorem e6Cartan_eq_mathlib : e6Cartan = CartanMatrix.E₆ := by decide
theorem e6Gram_mul_e6Cartan : e6Gram * e6Cartan = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide
theorem e6Cartan_mul_e6Gram : e6Cartan * e6Gram = (3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by decide

/-- Simple roots `α₀, …, α₅` in fundamental-weight coordinates (rows of `e6Cartan`), and simple coroots. -/
def e6SimpleRoot (i : Fin 6) : Fin 6 → ℤ := fun j => e6Cartan i j
def e6SimpleCoroots (i : Fin 6) : Fin 6 → ℤ := Pi.single i 1
def e6Omega0 : Fin 6 → ℤ := ![1, 0, 0, 0, 0, 0]

/-- Orthogonal `D₅ × U(1)` embedding `e6ToU : P(E₆) ↪ ℤ⁶`, left inverse `e6ToC`, and weighted dot product `e6UDot`. -/
def e6ToU (c : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![c 1 - c 2, c 1 + c 2, c 1 + c 2 + 2 * c 3, c 1 + c 2 + 2 * c 3 + 2 * c 4,
    c 1 + c 2 + 2 * c 3 + 2 * c 4 + 2 * c 5, 4 * c 0 + 3 * c 1 + 5 * c 2 + 6 * c 3 + 4 * c 4 + 2 * c 5]
def e6ToC (u : Fin 6 → ℤ) : Fin 6 → ℤ :=
  ![(u 0 - u 1 - u 2 - u 3 - u 4 + u 5) / 4, (u 0 + u 1) / 2, (u 1 - u 0) / 2,
    (u 2 - u 1) / 2, (u 3 - u 2) / 2, (u 4 - u 3) / 2]
def e6UDot (u v : Fin 6 → ℤ) : ℤ := 3 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4) + u 5 * v 5
def isE6U (u : Fin 6 → ℤ) : Prop := (∀ k : Fin 5, u k.castSucc % 2 = u 0 % 2) ∧ 4 ∣ (u 0 + u 1 + u 2 + u 3 + u 4 + u 5)

lemma e6ToC_e6ToU (c : Fin 6 → ℤ) : e6ToC (e6ToU c) = c := by ext i; fin_cases i <;> simp [e6ToC, e6ToU] <;> omega
lemma e6ToU_injective : Function.Injective e6ToU := Function.LeftInverse.injective e6ToC_e6ToU
lemma e6ToU_add (x y : Fin 6 → ℤ) : e6ToU (x + y) = e6ToU x + e6ToU y := by ext i; fin_cases i <;> simp [e6ToU] <;> ring
lemma e6ToU_smul (a : ℤ) (x : Fin 6 → ℤ) : e6ToU (a • x) = a • e6ToU x := by ext i; fin_cases i <;> simp [e6ToU] <;> ring
lemma e6ToU_zero : e6ToU 0 = 0 := by ext i; fin_cases i <;> rfl
lemma e6ToU_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℤ) : e6ToU (∑ i ∈ s, f i) = ∑ i ∈ s, e6ToU (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e6ToU_zero]
  | insert a t ha ih => rw [Finset.sum_insert ha, e6ToU_add, ih, Finset.sum_insert ha]
lemma e6UDot_e6ToU (x y : Fin 6 → ℤ) : e6UDot (e6ToU x) (e6ToU y) = 4 * (x ⬝ᵥ (e6Gram *ᵥ y)) := by
  simp [e6UDot, e6ToU, e6Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_six]; ring
lemma isE6U_e6ToU (c : Fin 6 → ℤ) : isE6U (e6ToU c) :=
  ⟨fun k => by fin_cases k <;> simp [e6ToU] <;> omega, ⟨c 0 + 2 * c 1 + 2 * c 2 + 3 * c 3 + 2 * c 4 + c 5, by simp [e6ToU]; ring⟩⟩
lemma e6ToU_e6ToC_of_isE6U {u : Fin 6 → ℤ} (hu : isE6U u) : e6ToU (e6ToC u) = u := by
  have h1 : u 1 % 2 = u 0 % 2 := hu.1 1; have h2 : u 2 % 2 = u 0 % 2 := hu.1 2
  have h3 : u 3 % 2 = u 0 % 2 := hu.1 3; have h4 : u 4 % 2 = u 0 % 2 := hu.1 4
  obtain ⟨m, hm⟩ := hu.2; ext i; fin_cases i <;> simp [e6ToU, e6ToC] <;> omega

/-- Exact `ℤ₃` center charge homomorphism `e6CenterCharge : P(E₆) →+ ZMod 3`. -/
def e6CenterCharge : (Fin 6 → ℤ) →+ ZMod 3 where
  toFun c := ((c 0 - c 2 + c 4 - c 5 : ℤ) : ZMod 3)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; push_cast; ring

lemma e6CenterCharge_eq_u5 (c : Fin 6 → ℤ) : e6CenterCharge c = ((e6ToU c 5 : ℤ) : ZMod 3) := by
  change ((c 0 - c 2 + c 4 - c 5 : ℤ) : ZMod 3) = ((4 * c 0 + 3 * c 1 + 5 * c 2 + 6 * c 3 + 4 * c 4 + 2 * c 5 : ℤ) : ZMod 3)
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨-(c 0 + c 1 + 2 * c 2 + 2 * c 3 + c 4 + c 5), by ring⟩

/-- Root lattice `Q(E₆) ⊂ P(E₆)` generated by the six simple roots, and exact center isomorphism `P(E₆)/Q(E₆) ≃+ ZMod 3`. -/
def e6RootLattice : AddSubgroup (Fin 6 → ℤ) := AddSubgroup.closure (Set.range e6SimpleRoot)
lemma e6CenterCharge_simpleRoot (i : Fin 6) : e6CenterCharge (e6SimpleRoot i) = 0 := by fin_cases i <;> decide
lemma e6RootLattice_eq_ker : e6RootLattice = e6CenterCharge.ker := by
  refine le_antisymm ((AddSubgroup.closure_le _).2 fun _ ⟨i, hi⟩ => hi ▸ e6CenterCharge_simpleRoot i) fun c hc => ?_
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hc; push_cast at ht
  have hdvd (k : Fin 6) : (3 : ℤ) ∣ (e6Gram *ᵥ c) k := by
    have hrow : (e6Gram *ᵥ c) k = e6Gram k 0 * c 0 + e6Gram k 1 * c 1 + e6Gram k 2 * c 2 + e6Gram k 3 * c 3 + e6Gram k 4 * c 4 + e6Gram k 5 * c 5 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    rw [hrow]; fin_cases k
    · exact ⟨t + c 0 + c 1 + 2 * c 2 + 2 * c 3 + c 4 + c 5, by change 4 * c 0 + 3 * c 1 + 5 * c 2 + 6 * c 3 + 4 * c 4 + 2 * c 5 = _; linarith⟩
    · exact ⟨c 0 + 2 * c 1 + 2 * c 2 + 3 * c 3 + 2 * c 4 + c 5, by change 3 * c 0 + 6 * c 1 + 6 * c 2 + 9 * c 3 + 6 * c 4 + 3 * c 5 = _; ring⟩
    · exact ⟨-t + 2 * c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 + 3 * c 4 + c 5, by change 5 * c 0 + 6 * c 1 + 10 * c 2 + 12 * c 3 + 8 * c 4 + 4 * c 5 = _; linarith⟩
    · exact ⟨2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 4 * c 4 + 2 * c 5, by change 6 * c 0 + 9 * c 1 + 12 * c 2 + 18 * c 3 + 12 * c 4 + 6 * c 5 = _; ring⟩
    · exact ⟨t + c 0 + 2 * c 1 + 3 * c 2 + 4 * c 3 + 3 * c 4 + 2 * c 5, by change 4 * c 0 + 6 * c 1 + 8 * c 2 + 12 * c 3 + 10 * c 4 + 5 * c 5 = _; linarith⟩
    · exact ⟨-t + c 0 + c 1 + c 2 + 2 * c 3 + 2 * c 4 + c 5, by change 2 * c 0 + 3 * c 1 + 4 * c 2 + 6 * c 3 + 5 * c 4 + 4 * c 5 = _; linarith⟩
  have hdecomp : c = ∑ k : Fin 6, ((e6Gram *ᵥ c) k / 3) • e6SimpleRoot k := by
    have h3c (j : Fin 6) : 3 * c j = ∑ k : Fin 6, (e6Gram *ᵥ c) k * e6SimpleRoot k j := by
      have hm := congrFun (congrArg (· *ᵥ c) e6Cartan_mul_e6Gram) j; rw [← Matrix.mulVec_mulVec] at hm
      have h3 : (((3 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ)) *ᵥ c) j = 3 * c j := by simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      have hsym : ∀ a b : Fin 6, e6Cartan a b = e6Cartan b a := by intro a b; fin_cases a <;> fin_cases b <;> decide
      rw [h3] at hm; simpa [e6SimpleRoot, Matrix.mulVec, dotProduct, mul_comm, hsym] using hm.symm
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hdiv : (3 : ℤ) * ∑ k : Fin 6, (e6Gram *ᵥ c) k / 3 * e6SimpleRoot k j = ∑ k : Fin 6, (e6Gram *ᵥ c) k * e6SimpleRoot k j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, Int.mul_ediv_cancel' (hdvd k)]
    linarith [h3c j]
  rw [hdecomp]; exact sum_mem fun k _ => zsmul_mem (AddSubgroup.subset_closure (show e6SimpleRoot k ∈ Set.range e6SimpleRoot from ⟨k, rfl⟩)) _

/-- **`P(E₆) / Q(E₆) ≃+ ZMod 3`:** the center of simply-connected `E₆` is canonically `ℤ₃`. -/
def e6CenterEquiv : ((Fin 6 → ℤ) ⧸ e6RootLattice) ≃+ ZMod 3 :=
  have hsurj : Function.Surjective e6CenterCharge := fun z => ⟨![(z.val : ℤ), 0, 0, 0, 0, 0], by simp [e6CenterCharge]⟩
  (QuotientAddGroup.quotientAddEquivOfEq e6RootLattice_eq_ker).trans (QuotientAddGroup.quotientKerEquivOfSurjective e6CenterCharge hsurj)

/-! ### 2. Fundamental `27`-plet Weights and Shared `E₆*` Norm-Classification Lemmas -/

def e6TenU (j : Fin 5) (b : Bool) : Fin 6 → ℤ := Fin.lastCases (-2) (fun k => if k = j then (if b then -2 else 2) else 0)
def e6EvenBools5 : List (Fin 5 → Bool) :=
  ([false, true] : List Bool).flatMap fun b1 => ([false, true] : List Bool).flatMap fun b2 =>
  ([false, true] : List Bool).flatMap fun b3 => ([false, true] : List Bool).map fun b4 =>
    ![xor (xor b1 b2) (xor b3 b4), b1, b2, b3, b4]
private def e6Weights27UList : List (Fin 6 → ℤ) :=
  [![0, 0, 0, 0, 0, 4]] ++ ((List.finRange 5).flatMap fun j => [e6TenU j false, e6TenU j true]) ++
  (e6EvenBools5.map fun ε => Fin.lastCases 1 (fun k => if ε k then (if k = 0 then 1 else -1) else (if k = 0 then -1 else 1)))
def e6Weights27List : List (Fin 6 → ℤ) := e6Weights27UList.map e6ToC
def e6Weights27 : Finset (Fin 6 → ℤ) := e6Weights27List.toFinset
def e6Key (c : Fin 6 → ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ := (c 0, c 1, c 2, c 3, c 4, c 5)

lemma e6Weights27List_nodup : e6Weights27List.Nodup := List.Nodup.of_map e6Key (by decide : (e6Weights27List.map e6Key).Nodup)
lemma card_e6Weights27 : e6Weights27.card = 27 := by rw [e6Weights27, List.toFinset_card_of_nodup e6Weights27List_nodup]; decide
lemma e6Weights27_props (μ : Fin 6 → ℤ) (hμ : μ ∈ e6Weights27) : μ ⬝ᵥ (e6Gram *ᵥ μ) = 4 ∧ e6CenterCharge μ = 1 :=
  (show ∀ x ∈ e6Weights27List, x ⬝ᵥ (e6Gram *ᵥ x) = 4 ∧ e6CenterCharge x = 1 by decide) μ (List.mem_toFinset.mp hμ)

private lemma mem_e6EvenBools5 (b1 b2 b3 b4 : Bool) : ![xor (xor b1 b2) (xor b3 b4), b1, b2, b3, b4] ∈ e6EvenBools5 := by
  unfold e6EvenBools5; simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨b1, by cases b1 <;> simp, b2, by cases b2 <;> simp, b3, by cases b3 <;> simp, b4, by cases b4 <;> simp, rfl⟩
private lemma e6_sq_le_of_sum5_le {u : Fin 6 → ℤ} {B : ℤ} (h : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 + u 4 * u 4 ≤ B) (k : Fin 5) :
    u k.castSucc * u k.castSucc ≤ B := by
  have n0 := mul_self_nonneg (u 0); have n1 := mul_self_nonneg (u 1); have n2 := mul_self_nonneg (u 2); have n3 := mul_self_nonneg (u 3); have n4 := mul_self_nonneg (u 4)
  have s0 : u 0 * u 0 ≤ B := by linarith
  have s1 : u 1 * u 1 ≤ B := by linarith
  have s2 : u 2 * u 2 ≤ B := by linarith
  have s3 : u 3 * u 3 ≤ B := by linarith
  have s4 : u 4 * u 4 ≤ B := by linarith
  fin_cases k <;> assumption

private lemma e6_spinor_bit0 : ∀ (b0 b1 b2 b3 b4 sb flip0 : Bool) (z : ZMod 4),
    let s : ℤ := if sb then -1 else 1; let v (b : Bool) : ℤ := if b then -s else s
    (z + (((if flip0 then (1 : ℤ) else -1) * s : ℤ) : ZMod 4)) = 2 →
    (((v b0 + v b1 + v b2 + v b3 + v b4 : ℤ) : ZMod 4) + z) = 0 →
    b0 = xor flip0 (xor (xor b1 b2) (xor b3 b4)) := by decide

lemma e6_odd_spinor_mem {u : Fin 6 → ℤ} (hu : isE6U u) (z : ℤ) (hz : u 5 = z)
    (hsq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 + u 4 * u 4 = 5)
    (sb flip0 : Bool) (hmod : ((z : ZMod 4) + (((if flip0 then (1 : ℤ) else -1) * (if sb then -1 else 1) : ℤ) : ZMod 4)) = 2) :
    let s : ℤ := if sb then -1 else 1
    ∃ ε ∈ e6EvenBools5, u = Fin.lastCases z (fun k => if ε k then (if flip0 && k == 0 then s else -s) else (if flip0 && k == 0 then -s else s)) := by
  intro s
  have hodd (k : Fin 5) : u k.castSucc = -1 ∨ u k.castSucc = 1 := by
    have h0odd : u 0 % 2 = 1 := by
      by_contra he
      have hd4 (m : Fin 5) : 4 ∣ u m.castSucc * u m.castSucc := by
        have hm := hu.1 m; obtain ⟨q, hq⟩ : 2 ∣ u m.castSucc := Int.dvd_of_emod_eq_zero (by omega); exact ⟨q * q, by rw [hq]; ring⟩
      have h45 : (4 : ℤ) ∣ 5 := by rw [← hsq]; exact dvd_add (dvd_add (dvd_add (dvd_add (hd4 0) (hd4 1)) (hd4 2)) (hd4 3)) (hd4 4)
      omega
    have hk := hu.1 k; have hle := e6_sq_le_of_sum5_le (le_of_eq hsq) k
    have hb : -2 ≤ u k.castSucc ∧ u k.castSucc ≤ 2 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
  let b (k : Fin 5) : Bool := decide (u k.castSucc = -s)
  have hb_eq (k : Fin 5) : u k.castSucc = if b k then -s else s := by have hk := hodd k; dsimp only [b, s]; cases sb <;> rcases hk with h | h <;> simp [h]
  let ε : Fin 5 → Bool := ![xor (xor (b 1) (b 2)) (xor (b 3) (b 4)), b 1, b 2, b 3, b 4]
  have hz4 : (((u 0 + u 1 + u 2 + u 3 + u 4 : ℤ) : ZMod 4) + (z : ZMod 4)) = 0 := by rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa [hz] using hu.2
  have hb0 : b 0 = xor flip0 (xor (xor (b 1) (b 2)) (xor (b 3) (b 4))) :=
    e6_spinor_bit0 (b 0) (b 1) (b 2) (b 3) (b 4) sb flip0 (z : ZMod 4) hmod (by
      have e0 : u 0 = if b 0 then -s else s := hb_eq 0; have e1 : u 1 = if b 1 then -s else s := hb_eq 1
      have e2 : u 2 = if b 2 then -s else s := hb_eq 2; have e3 : u 3 = if b 3 then -s else s := hb_eq 3
      have e4 : u 4 = if b 4 then -s else s := hb_eq 4; simpa [e0, e1, e2, e3, e4, s] using hz4)
  refine ⟨ε, mem_e6EvenBools5 (b 1) (b 2) (b 3) (b 4), ?_⟩
  ext i; refine Fin.lastCases hz (fun k => ?_) i; simp only [Fin.lastCases_castSucc]; rw [hb_eq k]
  fin_cases k
  · change (if b 0 = true then -s else s) = _; rw [hb0]; cases flip0 <;> cases hxor : xor (xor (b 1) (b 2)) (xor (b 3) (b 4)) <;> simp [ε, hxor]
  all_goals simp [ε]

lemma e6_even_support {u : Fin 6 → ℤ} (hu : isE6U u) (m : ℕ) (hm : m = 1 ∨ m = 2)
    (hsq : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 + u 4 * u 4 = 4 * (m : ℤ)) :
    (∀ k : Fin 5, u k.castSucc = -2 ∨ u k.castSucc = 0 ∨ u k.castSucc = 2) ∧ (Finset.univ.filter fun k : Fin 5 => u k.castSucc ≠ 0).card = m := by
  have hle8 : 4 * (m : ℤ) ≤ 8 := by rcases hm with rfl | rfl <;> norm_num
  have h0ev : u 0 % 2 = 0 := by
    by_contra ho
    have h4m (j : Fin 5) : (u j.castSucc * u j.castSucc) % 4 = 1 := by
      obtain ⟨q, hq⟩ : 2 ∣ u j.castSucc - 1 := Int.dvd_of_emod_eq_zero (by have := hu.1 j; omega)
      have : u j.castSucc * u j.castSucc = 4 * (q * q + q) + 1 := by nlinarith
      omega
    have m0 : (u 0 * u 0) % 4 = 1 := h4m 0; have m1 : (u 1 * u 1) % 4 = 1 := h4m 1; have m2 : (u 2 * u 2) % 4 = 1 := h4m 2
    have m3 : (u 3 * u 3) % 4 = 1 := h4m 3; have m4 : (u 4 * u 4) % 4 = 1 := h4m 4; omega
  have hev (k : Fin 5) : u k.castSucc = -2 ∨ u k.castSucc = 0 ∨ u k.castSucc = 2 := by
    have hk := hu.1 k; have hle := e6_sq_le_of_sum5_le (hsq.le.trans hle8) k
    have hb : -2 ≤ u k.castSucc ∧ u k.castSucc ≤ 2 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
  refine ⟨hev, ?_⟩; set S : Finset (Fin 5) := Finset.univ.filter fun k => u k.castSucc ≠ 0
  have h4 : ∑ k ∈ S, u k.castSucc * u k.castSucc = 4 * (S.card : ℤ) := by
    rw [Finset.sum_congr (g := fun _ => (4 : ℤ)) rfl fun k hk => by rcases hev k with h | h | h <;> [simp [h]; exact absurd h (Finset.mem_filter.mp hk).2; simp [h]], Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsum : ∑ k ∈ S, u k.castSucc * u k.castSucc = 4 * (m : ℤ) := by
    rw [← hsq, show u 0 * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 + u 4 * u 4 = ∑ k : Fin 5, u k.castSucc * u k.castSucc by simp [Fin.sum_univ_five]]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => by simp [show u k.castSucc = 0 by simpa [S] using hk]
  omega

private lemma e6_mem_weights27_of_norm16_z1 {c : Fin 6 → ℤ} (hn : e6UDot (e6ToU c) (e6ToU c) = 16) (hz : e6CenterCharge c = 1) :
    c ∈ e6Weights27 := by
  have hu := isE6U_e6ToU c; have hzu : ((e6ToU c 5 : ℤ) : ZMod 3) = 1 := (e6CenterCharge_eq_u5 c).symm.trans hz
  have hu5 : e6ToU c 5 = -2 ∨ e6ToU c 5 = 1 ∨ e6ToU c 5 = 4 := by
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp (show ((e6ToU c 5 - 1 : ℤ) : ZMod 3) = 0 by push_cast; rw [hzu, sub_self])
    have hle : e6ToU c 5 * e6ToU c 5 ≤ 16 := by unfold e6UDot at hn; nlinarith [mul_self_nonneg (e6ToU c 0), mul_self_nonneg (e6ToU c 1), mul_self_nonneg (e6ToU c 2), mul_self_nonneg (e6ToU c 3), mul_self_nonneg (e6ToU c 4)]
    have hb : -4 ≤ e6ToU c 5 ∧ e6ToU c 5 ≤ 4 := ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩; omega
  rw [(e6ToC_e6ToU c).symm, e6Weights27, List.mem_toFinset, e6Weights27List]; refine List.mem_map_of_mem (f := e6ToC) ?_
  rcases hu5 with h5 | h5 | h5
  · obtain ⟨hev, hSc⟩ := e6_even_support hu 1 (Or.inl rfl) (by unfold e6UDot at hn; rw [h5] at hn; push_cast; linarith)
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hSc
    have hjeq : e6ToU c = e6TenU j (decide (e6ToU c j.castSucc = -2)) := by
      ext i; refine Fin.lastCases h5 (fun k => ?_) i; simp only [e6TenU, Fin.lastCases_castSucc]
      by_cases hkj : k = j
      · subst hkj; have hkS : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := by rw [hj]; exact Finset.mem_singleton_self k
        have hne := (Finset.mem_filter.mp hkS).2; rcases hev k with h | h | h; simp [h]; exact absurd h hne; simp [h]
      · have hk0 : e6ToU c k.castSucc = 0 := by by_contra hne; have : k ∈ Finset.univ.filter (fun m : Fin 5 => e6ToU c m.castSucc ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩; rw [hj] at this; exact hkj (Finset.mem_singleton.mp this)
        simp [hkj, hk0]
    rw [hjeq]; refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨j, by cases decide (e6ToU c j.castSucc = -2) <;> simp⟩
  · obtain ⟨ε, hε, heq⟩ := e6_odd_spinor_mem hu 1 h5 (by unfold e6UDot at hn; rw [h5] at hn; linarith) false true (by decide)
    rw [heq]; refine List.mem_append_right _ (List.mem_map.mpr ⟨ε, hε, ?_⟩); ext i; refine Fin.lastCases rfl (fun k => by simp) i
  · have h0 : e6ToU c 0 = 0 ∧ e6ToU c 1 = 0 ∧ e6ToU c 2 = 0 ∧ e6ToU c 3 = 0 ∧ e6ToU c 4 = 0 := by unfold e6UDot at hn; rw [h5] at hn; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    rw [show e6ToU c = ![0, 0, 0, 0, 0, 4] by ext i; fin_cases i <;> simp [h0, h5]]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))

/-! ### 3. Concrete Rank-6 Weyl Group `W(E₆)` (`|W(E₆)| = 51840 = 27 × 1920`) -/

/-- **Concrete Rank-6 Weyl Group `W(E₆) ⊂ GL₆(ℤ)`** preserving `e6Gram` and acting trivially on the `ℤ₃` center. -/
@[ext] structure E6Weyl where
  val : Matrix (Fin 6) (Fin 6) ℤ
  orth : valᵀ * e6Gram * val = e6Gram
  center : ∀ j : Fin 6, e6CenterCharge (fun i => val i j) = e6CenterCharge (Pi.single j 1)
instance : DecidableEq E6Weyl := fun a b => decidable_of_iff (a.val = b.val) ⟨E6Weyl.ext, congrArg E6Weyl.val⟩

private lemma e6Gram_det_ne_zero : e6Gram.det ≠ 0 := by
  intro h0; have hm := congrArg Matrix.det e6Gram_mul_e6Cartan
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin] at hm; norm_num at hm
private lemma e6Weyl_det_pm1 (M : E6Weyl) : M.val.det = 1 ∨ M.val.det = -1 := by
  have hd : M.val.det * e6Gram.det * M.val.det = e6Gram.det := by simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det M.orth
  exact Int.eq_one_or_neg_one_of_mul_eq_one (sub_eq_zero.mp ((mul_eq_zero.mp (show (M.val.det * M.val.det - 1) * e6Gram.det = 0 by linarith)).resolve_right e6Gram_det_ne_zero))
private lemma e6Weyl_det_sq (M : E6Weyl) : M.val.det * M.val.det = 1 := by rcases e6Weyl_det_pm1 M with h | h <;> simp [h]

lemma e6Weyl_center_mulVec (M : E6Weyl) (c : Fin 6 → ℤ) : e6CenterCharge (M.val *ᵥ c) = e6CenterCharge c := by
  have hc : c = ∑ j : Fin 6, c j • (Pi.single j (1 : ℤ) : Fin 6 → ℤ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc, Matrix.mulVec_sum]
  conv_rhs => rw [hc]
  simp only [map_sum, Matrix.mulVec_smul, map_zsmul]
  exact Finset.sum_congr rfl fun j _ => by congr 1; rw [show M.val *ᵥ Pi.single j 1 = fun i => M.val i j from funext fun i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]]; exact M.center j

instance : Group E6Weyl where
  one := ⟨1, by decide, by decide⟩
  mul A B := ⟨A.val * B.val,
    by have h := congrArg (fun X => B.valᵀ * X * B.val) A.orth; simpa [Matrix.transpose_mul, Matrix.mul_assoc, B.orth] using h,
    fun j => by rw [show (fun i => (A.val * B.val) i j) = A.val *ᵥ (fun i => B.val i j) from funext fun i => by simp [Matrix.mul_apply, Matrix.mulVec, dotProduct], e6Weyl_center_mulVec A, B.center j]⟩
  inv A := ⟨A.val.det • A.val.adjugate,
    by
      have hR : A.val * (A.val.det • A.val.adjugate) = 1 := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, e6Weyl_det_sq A, one_smul]
      have h := congrArg (fun X => (A.val.det • A.val.adjugate)ᵀ * X * (A.val.det • A.val.adjugate)) A.orth
      have hL : (A.val.det • A.val.adjugate)ᵀ * (A.valᵀ * e6Gram * A.val) * (A.val.det • A.val.adjugate) = e6Gram := by
        calc _ = (A.val * (A.val.det • A.val.adjugate))ᵀ * e6Gram * (A.val * (A.val.det • A.val.adjugate)) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = e6Gram := by rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      exact h.symm.trans hL,
    fun j => by
      have hR : A.val * (A.val.det • A.val.adjugate) = 1 := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, e6Weyl_det_sq A, one_smul]
      have hcol : A.val *ᵥ (fun i => (A.val.det • A.val.adjugate) i j) = Pi.single j 1 := by
        rw [show (fun i => (A.val.det • A.val.adjugate) i j) = (A.val.det • A.val.adjugate) *ᵥ Pi.single j 1 from funext fun i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply],
          Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
      rw [← e6Weyl_center_mulVec A, hcol]⟩
  mul_assoc A B C := E6Weyl.ext (Matrix.mul_assoc A.val B.val C.val)
  one_mul A := E6Weyl.ext (Matrix.one_mul A.val); mul_one A := E6Weyl.ext (Matrix.mul_one A.val)
  inv_mul_cancel A := E6Weyl.ext <| by change (A.val.det • A.val.adjugate) * A.val = 1; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, e6Weyl_det_sq A, one_smul]

def e6WeylSign : E6Weyl →* ℤˣ where
  toFun M := if M.val.det = 1 then 1 else -1
  map_one' := by change (if (1 : Matrix (Fin 6) (Fin 6) ℤ).det = 1 then (1 : ℤˣ) else -1) = 1; simp
  map_mul' A B := by
    change (if (A.val * B.val).det = 1 then (1 : ℤˣ) else -1) = (if A.val.det = 1 then (1 : ℤˣ) else -1) * (if B.val.det = 1 then (1 : ℤˣ) else -1)
    rw [Matrix.det_mul]; rcases e6Weyl_det_pm1 A with hA | hA <;> rcases e6Weyl_det_pm1 B with hB | hB <;> simp [hA, hB]

instance e6MulAction : MulAction E6Weyl (Fin 6 → ℤ) where
  smul M c := M.val *ᵥ c; one_smul c := Matrix.one_mulVec c; mul_smul A B c := (Matrix.mulVec_mulVec c A.val B.val).symm

lemma e6Gram_smul_dot (M : E6Weyl) (x y : Fin 6 → ℤ) : (M • x) ⬝ᵥ (e6Gram *ᵥ (M • y)) = x ⬝ᵥ (e6Gram *ᵥ y) := by
  change (M.val *ᵥ x) ⬝ᵥ (e6Gram *ᵥ (M.val *ᵥ y)) = _
  rw [Matrix.dotProduct_mulVec, show (M.val *ᵥ x) ᵥ* e6Gram = (x ᵥ* M.valᵀ) ᵥ* e6Gram by rw [Matrix.vecMul_transpose],
    Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, M.orth, ← Matrix.dotProduct_mulVec]
lemma e6UDot_smul (M : E6Weyl) (x y : Fin 6 → ℤ) : e6UDot (e6ToU (M • x)) (e6ToU (M • y)) = e6UDot (e6ToU x) (e6ToU y) := by
  rw [e6UDot_e6ToU, e6UDot_e6ToU, e6Gram_smul_dot]
lemma e6Weyl_mem_weights27 (M : E6Weyl) {μ : Fin 6 → ℤ} (hμ : μ ∈ e6Weights27) : M • μ ∈ e6Weights27 :=
  e6_mem_weights27_of_norm16_z1 (by rw [e6UDot_smul, e6UDot_e6ToU, (e6Weights27_props μ hμ).1]; norm_num)
    ((e6Weyl_center_mulVec M μ).trans (e6Weights27_props μ hμ).2)

/-- The six simple reflections `s₀, …, s₅ ∈ W(E₆)` (`det = -1`) and `10_{-2}` coset element `e6G10`. -/
def e6ReflMat (k : Fin 6) : Matrix (Fin 6) (Fin 6) ℤ := Matrix.of fun i j => (if i = j then 1 else 0) - if j = k then e6Cartan k i else 0
def e6Refl (k : Fin 6) : E6Weyl := ⟨e6ReflMat k, by fin_cases k <;> decide, by fin_cases k <;> decide⟩
lemma e6Refl_det (k : Fin 6) : (e6Refl k).val.det = -1 := by
  change (e6ReflMat k).det = -1; rw [Matrix.det_apply', Finset.sum_eq_single 1]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, Equiv.Perm.coe_one, id_eq, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), show e6ReflMat k k k = -1 by fin_cases k <;> decide,
      Finset.prod_eq_one fun i hi => by simp [e6ReflMat, (Finset.mem_erase.mp hi).1], mul_one]
  · intro σ _ hσ; suffices h0 : ∏ i : Fin 6, e6ReflMat k (σ i) i = 0 by simp [h0]
    obtain ⟨j, hj⟩ : ∃ j : Fin 6, σ j ≠ j := by by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    by_cases hjk : j = k
    · subst hjk; exact Finset.prod_eq_zero (Finset.mem_univ (σ j)) (by simp [e6ReflMat, hj, show σ (σ j) ≠ σ j from fun h => hj (σ.injective h)])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e6ReflMat, hj, hjk])
  · intro h; exact (h (Finset.mem_univ 1)).elim
lemma e6Refl_sign (k : Fin 6) : e6WeylSign (e6Refl k) = -1 := by simp [e6WeylSign, e6Refl_det k]
lemma e6Refl_mulVec (k : Fin 6) (c : Fin 6 → ℤ) : (e6Refl k) • c = c - c k • e6SimpleRoot k := by
  ext i; change ∑ j : Fin 6, e6ReflMat k i j * c j = c i - c k * e6Cartan k i
  simp only [e6ReflMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']; ring

private def e6G10 : E6Weyl :=
  ⟨![![-1, -1, -2, -2, -1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0],
     ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![1, 0, 1, 1, 1, 1]], by decide, by decide⟩

/-! ### 4. Stabilizer `W(D₅) ≅ EvenSignedPerm 5` and Orbit–Stabilizer Bijection (`|W(E₆)| = 51840`) -/

def e6UStabAct (w : EvenSignedPerm 5) (u : Fin 6 → ℤ) : Fin 6 → ℤ :=
  Fin.lastCases (u 5) (fun k => (if w.1.2 k then -1 else 1) * u (w.1.1.symm k).castSucc)
private lemma e6UStabAct_add (w : EvenSignedPerm 5) (u v : Fin 6 → ℤ) : e6UStabAct w (u + v) = e6UStabAct w u + e6UStabAct w v := by
  ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, Fin.lastCases_castSucc, mul_add]) i
private lemma e6UStabAct_smul (w : EvenSignedPerm 5) (a : ℤ) (u : Fin 6 → ℤ) : e6UStabAct w (a • u) = a • e6UStabAct w u := by
  ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, Fin.lastCases_castSucc]; try ring) i
private lemma e6UStabAct_sum {ι : Type*} (w : EvenSignedPerm 5) (s : Finset ι) (f : ι → Fin 6 → ℤ) :
    e6UStabAct w (∑ i ∈ s, f i) = ∑ i ∈ s, e6UStabAct w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i; refine Fin.lastCases rfl (fun k => by simp [e6UStabAct, Fin.lastCases_castSucc]) i
  | insert a t ha ih => rw [Finset.sum_insert ha, e6UStabAct_add, ih, Finset.sum_insert ha]
private lemma e6UDot_uStabAct (w : EvenSignedPerm 5) (u v : Fin 6 → ℤ) : e6UDot (e6UStabAct w u) (e6UStabAct w v) = e6UDot u v := by
  have h5 (x y : Fin 6 → ℤ) : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 + x 4 * y 4 = ∑ k : Fin 5, x k.castSucc * y k.castSucc := by simp [Fin.sum_univ_five]
  unfold e6UDot; rw [h5, h5, show e6UStabAct w u 5 * e6UStabAct w v 5 = u 5 * v 5 from rfl]; congr 2
  rw [← Equiv.sum_comp w.1.1.symm (fun k : Fin 5 => u k.castSucc * v k.castSucc)]
  exact Finset.sum_congr rfl fun k _ => by simp only [e6UStabAct, Fin.lastCases_castSucc]; cases w.1.2 k <;> (simp; try ring)

private lemma isE6U_uStabAct (w : EvenSignedPerm 5) {u : Fin 6 → ℤ} (hu : isE6U u) : isE6U (e6UStabAct w u) := by
  have hpar (k : Fin 5) : e6UStabAct w u k.castSucc % 2 = u 0 % 2 := by
    simp only [e6UStabAct, Fin.lastCases_castSucc]; have hm := hu.1 (w.1.1.symm k); cases w.1.2 k <;> simp <;> omega
  refine ⟨fun k => (hpar k).trans (hpar 0).symm, ?_⟩
  have hsum : e6UStabAct w u 0 + e6UStabAct w u 1 + e6UStabAct w u 2 + e6UStabAct w u 3 + e6UStabAct w u 4 + e6UStabAct w u 5 =
      (u 0 + u 1 + u 2 + u 3 + u 4 + u 5) - 2 * ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true), u (w.1.1.symm k).castSucc := by
    have hL : e6UStabAct w u 0 + e6UStabAct w u 1 + e6UStabAct w u 2 + e6UStabAct w u 3 + e6UStabAct w u 4 = ∑ k : Fin 5, e6UStabAct w u k.castSucc := by simp [Fin.sum_univ_five]
    have hR : u 0 + u 1 + u 2 + u 3 + u 4 = ∑ k : Fin 5, u (w.1.1.symm k).castSucc := by rw [Equiv.sum_comp w.1.1.symm (fun k : Fin 5 => u k.castSucc)]; simp [Fin.sum_univ_five]
    have hdiff : ∑ k : Fin 5, e6UStabAct w u k.castSucc = (∑ k : Fin 5, u (w.1.1.symm k).castSucc) -
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true), u (w.1.1.symm k).castSucc := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [e6UStabAct, Fin.lastCases_castSucc]; cases w.1.2 k <;> (simp; try ring)
    change _ + u 5 = _; linarith
  rw [hsum]; refine dvd_sub hu.2 ?_; set r : ℤ := u 0 % 2
  have hsplit : ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true), u (w.1.1.symm k).castSucc =
      (∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true), (u (w.1.1.symm k).castSucc - r)) + ((Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true)).card : ℤ) * r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsplit, mul_add]
  refine dvd_add ?_ (by obtain ⟨m, hm⟩ := w.2; exact ⟨(m : ℤ) * r, by rw [hm]; push_cast; ring⟩)
  obtain ⟨q, hq⟩ : 2 ∣ ∑ k ∈ Finset.univ.filter (fun k : Fin 5 => w.1.2 k = true), (u (w.1.1.symm k).castSucc - r) :=
    Finset.dvd_sum fun k _ => Int.dvd_of_emod_eq_zero (by have := hu.1 (w.1.1.symm k); omega)
  exact ⟨q, by linarith⟩

def e6StabMat (w : EvenSignedPerm 5) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => e6ToC (e6UStabAct w (e6ToU (Pi.single j 1))) i
lemma e6ToU_stabMat (w : EvenSignedPerm 5) (c : Fin 6 → ℤ) : e6ToU (e6StabMat w *ᵥ c) = e6UStabAct w (e6ToU c) := by
  have hc : c = ∑ j : Fin 6, c j • (Pi.single j (1 : ℤ) : Fin 6 → ℤ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hc, Matrix.mulVec_sum, e6ToU_sum]
  conv_rhs => rw [hc, e6ToU_sum, e6UStabAct_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, e6ToU_smul, e6ToU_smul, e6UStabAct_smul]; congr 1
  rw [show e6StabMat w *ᵥ Pi.single j 1 = e6ToC (e6UStabAct w (e6ToU (Pi.single j 1))) from funext fun i => by simp [e6StabMat, Matrix.mulVec_single],
    e6ToU_e6ToC_of_isE6U (isE6U_uStabAct w (isE6U_e6ToU _))]

def e6Stab (w : EvenSignedPerm 5) : E6Weyl where
  val := e6StabMat w
  orth := by
    ext i j
    have hdot (x y : Fin 6 → ℤ) : x ⬝ᵥ (((e6StabMat w)ᵀ * e6Gram * e6StabMat w) *ᵥ y) = x ⬝ᵥ (e6Gram *ᵥ y) := by
      have h4 : 4 * (x ⬝ᵥ (((e6StabMat w)ᵀ * e6Gram * e6StabMat w) *ᵥ y)) = 4 * (x ⬝ᵥ (e6Gram *ᵥ y)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← e6UDot_e6ToU, ← e6UDot_e6ToU,
          e6ToU_stabMat, e6ToU_stabMat, e6UDot_uStabAct]
      linarith
    simpa [Matrix.mulVec_single, dotProduct_single] using hdot (Pi.single i 1) (Pi.single j 1)
  center j := by
    rw [show (fun i => e6StabMat w i j) = e6StabMat w *ᵥ Pi.single j 1 from funext fun i => by simp [Matrix.mulVec_single],
      e6CenterCharge_eq_u5, e6CenterCharge_eq_u5, e6ToU_stabMat]; rfl

lemma e6Stab_fix_omega0 (w : EvenSignedPerm 5) : (e6Stab w) • e6Omega0 = e6Omega0 :=
  e6ToU_injective <| by
    change e6ToU (e6StabMat w *ᵥ e6Omega0) = e6ToU e6Omega0; rw [e6ToU_stabMat]
    ext i; refine Fin.lastCases rfl (fun k => ?_) i
    simp only [e6UStabAct, Fin.lastCases_castSucc]
    have hz : ∀ m : Fin 5, e6ToU e6Omega0 m.castSucc = 0 := by decide
    rw [hz (w.1.1.symm k), mul_zero, hz k]

lemma e6Weyl_eq_stab_of_fix_omega0 {N : E6Weyl} (hN : N • e6Omega0 = e6Omega0) : ∃ w : EvenSignedPerm 5, N = e6Stab w := by
  let vj (j : Fin 5) : Fin 6 → ℤ := e6ToC (e6TenU j false)
  have hv_mem (j : Fin 5) : vj j ∈ e6Weights27 := by fin_cases j <;> exact List.mem_toFinset.mpr (by decide)
  have hv_u (j : Fin 5) : e6ToU (vj j) = e6TenU j false := by fin_cases j <;> decide
  have hoU : e6ToU e6Omega0 = ![0, 0, 0, 0, 0, 4] := by decide
  have he (j : Fin 5) : ∃ (p : Fin 5) (b : Bool), e6ToU (N • vj j) = e6TenU p b := by
    have hu5 : e6ToU (N • vj j) 5 = -2 := by
      have hd : e6UDot (e6ToU (N • vj j)) (e6ToU (N • e6Omega0)) = -8 := by rw [e6UDot_smul]; fin_cases j <;> decide
      rw [hN, hoU] at hd; simp [e6UDot] at hd; omega
    exact (show ∀ c ∈ e6Weights27List, e6ToU c 5 = -2 → ∃ p b, e6ToU c = e6TenU p b by decide) _ (List.mem_toFinset.mp (e6Weyl_mem_weights27 N (hv_mem j))) hu5
  choose p b hp using he
  have hpinj : Function.Injective p := fun j₁ j₂ h => by
    by_contra hne
    have h4 : e6UDot (e6ToU (N • vj j₁)) (e6ToU (N • vj j₂)) = 4 := by rw [e6UDot_smul]; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
    rw [hp j₁, hp j₂, h] at h4
    exact (show ∀ q : Fin 5, ∀ b₁ b₂ : Bool, e6UDot (e6TenU q b₁) (e6TenU q b₂) ≠ 4 by decide) (p j₂) (b j₁) (b j₂) h4
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj)
  let ε : Fin 5 → Bool := fun k => b (σ.symm k)
  have hε : Even (Finset.univ.filter fun k : Fin 5 => ε k = true).card := by
    let s₀ : Fin 6 → ℤ := (e6Refl 0) • e6Omega0
    have hlin : (2 : ℤ) • s₀ = -vj 0 + vj 1 + vj 2 + vj 3 + vj 4 + (2 : ℤ) • e6Omega0 := by decide
    have hNlin : (2 : ℤ) • e6ToU (N • s₀) = -e6ToU (N • vj 0) + e6ToU (N • vj 1) + e6ToU (N • vj 2) + e6ToU (N • vj 3) + e6ToU (N • vj 4) + (2 : ℤ) • e6ToU e6Omega0 := by
      have h1 : (2 : ℤ) • (N • s₀) = -(N • vj 0) + (N • vj 1) + (N • vj 2) + (N • vj 3) + (N • vj 4) + (2 : ℤ) • e6Omega0 := by
        change (2 : ℤ) • (N.val *ᵥ s₀) = _; rw [← Matrix.mulVec_smul, hlin]; simp only [Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_smul]; exact congrArg (_ + (2 : ℤ) • ·) hN
      simpa only [e6ToU_add, e6ToU_smul, show ∀ x, e6ToU (-x) = -e6ToU x from fun x => by simpa using e6ToU_smul (-1) x] using congrArg e6ToU h1
    set t : Fin 5 → Bool := fun k => xor (decide (σ.symm k = 0)) (ε k)
    have ho0 (k : Fin 5) : e6ToU e6Omega0 k.castSucc = 0 := by fin_cases k <;> decide
    have hu_k (k : Fin 5) : e6ToU (N • s₀) k.castSucc = if t k then -1 else 1 := by
      have hk := congrFun hNlin k.castSucc; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at hk
      rw [hp 0, hp 1, hp 2, hp 3, hp 4, ho0 k] at hk
      have hterm (j : Fin 5) : e6TenU (p j) (b j) k.castSucc = if σ.symm k = j then (if ε k then -2 else 2) else 0 := by
        simp only [e6TenU, Fin.lastCases_castSucc]
        by_cases hkj : σ.symm k = j
        · subst hkj; rw [if_pos (show k = p (σ.symm k) from (σ.apply_symm_apply k).symm), if_pos rfl]
        · simp [show k ≠ p j from fun h => hkj (by simpa [σ] using congrArg σ.symm h), hkj]
      rw [hterm 0, hterm 1, hterm 2, hterm 3, hterm 4] at hk; generalize hm : σ.symm k = m at hk ⊢
      fin_cases m <;> cases hεk : ε k <;> simp [t, hm, hεk] at hk ⊢ <;> omega
    have hu5 : e6ToU (N • s₀) 5 = 1 := by
      have h5 := congrFun hNlin 5; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at h5
      rw [hp 0, hp 1, hp 2, hp 3, hp 4, hoU] at h5
      have ht5 (j : Fin 5) : e6TenU (p j) (b j) 5 = -2 := rfl; simp only [ht5] at h5; simp at h5; omega
    have h4 := (isE6U_e6ToU (N • s₀)).2
    have hsumt : e6ToU (N • s₀) 0 + e6ToU (N • s₀) 1 + e6ToU (N • s₀) 2 + e6ToU (N • s₀) 3 + e6ToU (N • s₀) 4 + e6ToU (N • s₀) 5 =
        6 - 2 * ((Finset.univ.filter fun k : Fin 5 => t k = true).card : ℤ) := by
      have hcard : ∑ k : Fin 5, (if t k then (-1 : ℤ) else 1) = 5 - 2 * ((Finset.univ.filter fun k : Fin 5 => t k = true).card : ℤ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum, show (5 : ℤ) = ∑ _k : Fin 5, (1 : ℤ) by simp, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by cases t k <;> simp
      rw [show e6ToU (N • s₀) 0 = if t 0 then -1 else 1 from hu_k 0, show e6ToU (N • s₀) 1 = if t 1 then -1 else 1 from hu_k 1,
        show e6ToU (N • s₀) 2 = if t 2 then -1 else 1 from hu_k 2, show e6ToU (N • s₀) 3 = if t 3 then -1 else 1 from hu_k 3,
        show e6ToU (N • s₀) 4 = if t 4 then -1 else 1 from hu_k 4, hu5,
        show (if t 0 then (-1 : ℤ) else 1) + (if t 1 then -1 else 1) + (if t 2 then -1 else 1) + (if t 3 then -1 else 1) + (if t 4 then -1 else 1) = ∑ k : Fin 5, (if t k then (-1 : ℤ) else 1) by simp [Fin.sum_univ_five], hcard]; ring
    rw [hsumt] at h4; obtain ⟨q, hq⟩ := h4
    have hodd_t : Odd (Finset.univ.filter fun k : Fin 5 => t k = true).card := ⟨(1 - q).toNat, by omega⟩
    have hdiff : (Finset.univ.filter fun k : Fin 5 => t k = true).card + (if ε (σ 0) then 1 else 0) = (Finset.univ.filter fun k : Fin 5 => ε k = true).card + (if t (σ 0) then 1 else 0) := by
      have hs : ∀ f : Fin 5 → Bool, (Finset.univ.filter fun k : Fin 5 => f k = true).card = ∑ k : Fin 5, if f k then 1 else 0 := fun _ => by simp [Finset.sum_boole]
      rw [hs, hs, ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ 0)), ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ 0))]
      have heq : ∑ k ∈ Finset.univ.erase (σ 0), (if t k then 1 else 0) = ∑ k ∈ Finset.univ.erase (σ 0), (if ε k then 1 else 0) :=
        Finset.sum_congr rfl fun k hk => by simp [t, show σ.symm k ≠ 0 from fun h => (Finset.mem_erase.mp hk).1 (by rw [← h, σ.apply_symm_apply])]
      rw [heq]; ring
    rw [show t (σ 0) = !(ε (σ 0)) by simp [t]] at hdiff; rcases hodd_t with ⟨r, hr⟩
    cases h0 : ε (σ 0)
    · simp [h0] at hdiff; exact ⟨r, by omega⟩
    · simp [h0] at hdiff; exact ⟨r + 1, by omega⟩
  let w : EvenSignedPerm 5 := ⟨(σ, ε), hε⟩; refine ⟨w, E6Weyl.ext ?_⟩
  have hcol_v (j : Fin 5) : N.val *ᵥ vj j = (e6Stab w).val *ᵥ vj j := e6ToU_injective <| by
    change e6ToU (N • vj j) = e6ToU (e6StabMat w *ᵥ vj j); rw [hp j, e6ToU_stabMat, hv_u j]; ext i
    refine Fin.lastCases rfl (fun k => ?_) i; simp only [e6UStabAct, e6TenU, Fin.lastCases_castSucc]
    by_cases hkj : k = p j
    · subst hkj; simp [show σ.symm (p j) = j from σ.symm_apply_apply j, ε, w]
    · have hne : w.1.1.symm k ≠ j := fun h => hkj (by simpa [w, σ] using congrArg σ h); simp [hkj, hne]
  have hcol_o : N.val *ᵥ e6Omega0 = (e6Stab w).val *ᵥ e6Omega0 := hN.trans (e6Stab_fix_omega0 w).symm
  have hcol (i : Fin 6) : N.val *ᵥ Pi.single i 1 = (e6Stab w).val *ᵥ Pi.single i 1 := by
    have h2 : (2 : ℤ) • (N.val *ᵥ Pi.single i 1) = (2 : ℤ) • ((e6Stab w).val *ᵥ Pi.single i 1) := by
      have hdecomp : ∃ a0 a1 a2 a3 a4 ao : ℤ, (2 : ℤ) • (Pi.single i (1 : ℤ) : Fin 6 → ℤ) = a0 • vj 0 + a1 • vj 1 + a2 • vj 2 + a3 • vj 3 + a4 • vj 4 + ao • e6Omega0 := by
        fin_cases i
        · exact ⟨0, 0, 0, 0, 0, 2, by decide⟩
        · exact ⟨1, 1, 1, 1, 1, 4, by decide⟩
        · exact ⟨-1, 1, 1, 1, 1, 4, by decide⟩
        · exact ⟨0, 0, 2, 2, 2, 6, by decide⟩
        · exact ⟨0, 0, 0, 2, 2, 4, by decide⟩
        · exact ⟨0, 0, 0, 0, 2, 2, by decide⟩
      obtain ⟨a0, a1, a2, a3, a4, ao, hdec⟩ := hdecomp
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hdec]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hcol_v, hcol_o]
    ext r; have := congrFun h2 r; simp only [Pi.smul_apply, smul_eq_mul] at this; omega
  ext r c; simpa [Matrix.mulVec_single] using congrFun (hcol c) r

/-- Coset index `E6CosetIdx` of size `1 + 16 + 10 = 27` for the `W(E₆) / W(D₅)` orbit of `ω₀`. -/
abbrev E6CosetIdx := Unit ⊕ (Fin 4 → Bool) ⊕ (Fin 5 × Bool)
private def e6EvenSignOf4 (f : Fin 4 → Bool) : EvenSignedPerm 5 :=
  ⟨(1, Fin.cons (decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card)) f), by
    have hc : (Finset.univ.filter fun i : Fin 5 => (Fin.cons (decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card)) f : Fin 5 → Bool) i = true).card =
        (if decide (Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card) = true then 1 else 0) + (Finset.univ.filter fun j : Fin 4 => f j = true).card := by
      have hs : ∀ {n : ℕ} (g : Fin n → Bool), (Finset.univ.filter fun i : Fin n => g i = true).card = ∑ i : Fin n, if g i = true then 1 else 0 := fun _ => by simp [Finset.sum_boole]
      rw [hs, hs, Fin.sum_univ_succ]; rfl
    rw [hc]; by_cases ho : Odd (Finset.univ.filter fun j : Fin 4 => f j = true).card
    · rw [decide_eq_true ho, if_pos rfl]; exact Odd.add_odd odd_one ho
    · rw [decide_eq_false ho]; simpa using Nat.not_odd_iff_even.mp ho⟩
private def e6TenStab (j : Fin 5) (b : Bool) : EvenSignedPerm 5 :=
  ⟨(Equiv.swap (4 : Fin 5) j, if b then fun k => decide (k = j ∨ k = if j = 0 then 1 else 0) else fun _ => false), by fin_cases j <;> cases b <;> decide⟩
private def e6Coset : E6CosetIdx → E6Weyl
  | Sum.inl () => 1 | Sum.inr (Sum.inl f) => e6Stab (e6EvenSignOf4 f) * e6Refl 0 | Sum.inr (Sum.inr (j, b)) => e6Stab (e6TenStab j b) * e6G10

private lemma e6Coset_orbit_u (idx : E6CosetIdx) :
    match idx with
    | Sum.inl () => e6ToU (e6Coset idx • e6Omega0) = ![0, 0, 0, 0, 0, 4]
    | Sum.inr (Sum.inl f) => e6ToU (e6Coset idx • e6Omega0) 5 = 1 ∧ ∀ j : Fin 4, e6ToU (e6Coset idx • e6Omega0) j.succ.castSucc = if f j then -1 else 1
    | Sum.inr (Sum.inr (j, b)) => e6ToU (e6Coset idx • e6Omega0) = e6TenU j b := by
  cases idx with
  | inl u => cases u; decide
  | inr r => cases r with
    | inl f =>
      have hs0 : e6ToU ((e6Refl 0) • e6Omega0) = ![-1, 1, 1, 1, 1, 1] := by decide
      simp only [e6Coset, mul_smul]
      change e6ToU (e6StabMat (e6EvenSignOf4 f) *ᵥ _) 5 = 1 ∧ ∀ j : Fin 4, e6ToU (e6StabMat (e6EvenSignOf4 f) *ᵥ _) j.succ.castSucc = if f j then -1 else 1
      rw [e6ToU_stabMat, hs0]; refine ⟨rfl, fun j => ?_⟩
      simp only [e6UStabAct, Fin.lastCases_castSucc, e6EvenSignOf4, Fin.cons_succ]
      rw [show (1 : Equiv.Perm (Fin 5)).symm j.succ = j.succ from rfl]; fin_cases j <;> cases f _ <;> simp
    | inr p =>
      rcases p with ⟨j, b⟩; have hg : e6ToU (e6G10 • e6Omega0) = ![0, 0, 0, 0, 2, -2] := by decide
      simp only [e6Coset, mul_smul]; change e6ToU (e6StabMat (e6TenStab j b) *ᵥ _) = e6TenU j b
      rw [e6ToU_stabMat, hg]; ext i; fin_cases j <;> cases b <;> fin_cases i <;> decide

private lemma e6Coset_orbit_inj {a b : E6CosetIdx} (h : e6Coset a • e6Omega0 = e6Coset b • e6Omega0) : a = b := by
  have hu := congrArg e6ToU h; have ha := e6Coset_orbit_u a; have hb := e6Coset_orbit_u b
  rcases a with ⟨⟩ | (fa | ⟨ja, sa⟩) <;> rcases b with ⟨⟩ | (fb | ⟨jb, sb⟩)
  · rfl
  · have h5 := congrFun hu 5; rw [ha, hb.1] at h5; simp at h5
  · have h5 := congrFun hu 5; rw [ha, hb] at h5; change (4 : ℤ) = -2 at h5; norm_num at h5
  · have h5 := congrFun hu 5; rw [ha.1, hb] at h5; simp at h5
  · congr 2; funext j; have hj := congrFun hu j.succ.castSucc; rw [ha.2 j, hb.2 j] at hj; cases h1 : fa j <;> cases h2 : fb j <;> simp [h1, h2] at hj ⊢
  · have h5 := congrFun hu 5; rw [ha.1, hb] at h5; change (1 : ℤ) = -2 at h5; norm_num at h5
  · have h5 := congrFun hu 5; rw [ha, hb] at h5; change (-2 : ℤ) = 4 at h5; norm_num at h5
  · have h5 := congrFun hu 5; rw [ha, hb.1] at h5; change (-2 : ℤ) = 1 at h5; norm_num at h5
  · rw [ha, hb] at hu; have hja := congrFun hu ja.castSucc; simp only [e6TenU, Fin.lastCases_castSucc, ↓reduceIte] at hja
    have hjeq : ja = jb := by by_contra hne; simp [hne] at hja; cases sa <;> norm_num at hja
    subst hjeq; simp only [↓reduceIte] at hja; have hseq : sa = sb := by cases sa <;> cases sb <;> first | rfl | norm_num at hja
    subst hseq; rfl

private lemma e6Coset_orbit_surj {c : Fin 6 → ℤ} (hc : c ∈ e6Weights27) : ∃ idx : E6CosetIdx, e6Coset idx • e6Omega0 = c := by
  have hcases : ∀ x ∈ e6Weights27List, e6ToU x = ![0, 0, 0, 0, 0, 4] ∨
      (e6ToU x 5 = 1 ∧ ∀ k : Fin 5, e6ToU x k.castSucc = -1 ∨ e6ToU x k.castSucc = 1) ∨ (∃ j b, e6ToU x = e6TenU j b) := by decide
  rcases hcases c (List.mem_toFinset.mp hc) with h4 | ⟨h1, hpm⟩ | ⟨j, b, hj⟩
  · exact ⟨Sum.inl (), e6ToU_injective ((e6Coset_orbit_u (Sum.inl ())).trans h4.symm)⟩
  · let f : Fin 4 → Bool := fun j => decide (e6ToU c j.succ.castSucc = -1)
    refine ⟨Sum.inr (Sum.inl f), e6ToU_injective ?_⟩
    have hco : e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 5 = 1 ∧
        ∀ j : Fin 4, e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) j.succ.castSucc = if f j then -1 else 1 := e6Coset_orbit_u (Sum.inr (Sum.inl f))
    have hrest (j : Fin 4) : e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) j.succ.castSucc = e6ToU c j.succ.castSucc := by
      rw [hco.2 j]; exact (show ∀ x : ℤ, x = -1 ∨ x = 1 → (if decide (x = -1) = true then -1 else 1) = x from fun _ hx => by rcases hx with rfl | rfl <;> decide) _ (hpm j.succ)
    have h0pm : e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 0 = -1 ∨ e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 0 = 1 := by
      have hm := e6Weyl_mem_weights27 (e6Coset (Sum.inr (Sum.inl f))) (List.mem_toFinset.mpr (by decide) : e6Omega0 ∈ e6Weights27)
      rcases hcases _ (List.mem_toFinset.mp hm) with h4' | ⟨_, hp'⟩ | ⟨j', b', hj'⟩
      · have h5 := congrFun h4' 5; rw [hco.1] at h5; simp at h5
      · exact hp' 0
      · have h5 := congrFun hj' 5; rw [hco.1] at h5; change (1 : ℤ) = -2 at h5; norm_num at h5
    have h0 : e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 0 = e6ToU c 0 := by
      obtain ⟨q1, hq1⟩ := (isE6U_e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0)).2
      obtain ⟨q2, hq2⟩ := (isE6U_e6ToU c).2; have hc0 : e6ToU c 0 = -1 ∨ e6ToU c 0 = 1 := hpm 0
      rw [show e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 1 = e6ToU c 1 from hrest 0,
        show e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 2 = e6ToU c 2 from hrest 1,
        show e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 3 = e6ToU c 3 from hrest 2,
        show e6ToU (e6Coset (Sum.inr (Sum.inl f)) • e6Omega0) 4 = e6ToU c 4 from hrest 3, hco.1] at hq1
      rw [h1] at hq2; rcases h0pm with ha | ha <;> rcases hc0 with hb | hb <;> omega
    ext i; fin_cases i; exact h0; exact hrest 0; exact hrest 1; exact hrest 2; exact hrest 3; exact hco.1.trans h1.symm
  · exact ⟨Sum.inr (Sum.inr (j, b)), e6ToU_injective ((e6Coset_orbit_u (Sum.inr (Sum.inr (j, b)))).trans hj.symm)⟩

/-- **Orbit–Stabilizer Bijection `E6CosetIdx × EvenSignedPerm 5 ≃ E6Weyl`** and **`|W(E₆)| = 51840`**. -/
def e6WeylEquiv : E6CosetIdx × EvenSignedPerm 5 ≃ E6Weyl :=
  Equiv.ofBijective (fun p => e6Coset p.1 * e6Stab p.2) ⟨by
    rintro ⟨a, w₁⟩ ⟨b, w₂⟩ h
    have hab : a = b := e6Coset_orbit_inj <| by simpa [mul_smul, e6Stab_fix_omega0] using congrArg (· • e6Omega0) h
    subst hab; have hst : e6Stab w₁ = e6Stab w₂ := mul_left_cancel h
    have hw : w₁ = w₂ := by
      have hu (j : Fin 5) : e6UStabAct w₁ (e6TenU j false) = e6UStabAct w₂ (e6TenU j false) := by
        have hv : e6ToU (e6ToC (e6TenU j false)) = e6TenU j false := by fin_cases j <;> decide
        have h1 := congrArg (fun M : E6Weyl => e6ToU (M • e6ToC (e6TenU j false))) hst
        change e6ToU (e6StabMat w₁ *ᵥ _) = e6ToU (e6StabMat w₂ *ᵥ _) at h1; rwa [e6ToU_stabMat, e6ToU_stabMat, hv] at h1
      have hσ : w₁.1.1 = w₂.1.1 := Equiv.ext fun j => by
        have hk := congrFun (hu j) (w₁.1.1 j).castSucc
        simp only [e6UStabAct, e6TenU, Fin.lastCases_castSucc, Equiv.symm_apply_apply, ↓reduceIte] at hk
        by_contra hne
        have : w₂.1.1.symm (w₁.1.1 j) ≠ j := fun h => hne (by simpa using congrArg w₂.1.1 h)
        simp only [this, ↓reduceIte, mul_zero] at hk
        cases h1 : w₁.1.2 (w₁.1.1 j) <;> simp [h1] at hk
      have hε : w₁.1.2 = w₂.1.2 := funext fun k => by
        have hk := congrFun (hu (w₁.1.1.symm k)) k.castSucc
        simp only [e6UStabAct, e6TenU, Fin.lastCases_castSucc, hσ, ↓reduceIte] at hk
        cases h1 : w₁.1.2 k <;> cases h2 : w₂.1.2 k <;> simp [h1, h2] at hk ⊢
      exact Subtype.ext (Prod.ext hσ hε)
    subst hw; rfl,
    fun M => by
      obtain ⟨idx, hidx⟩ := e6Coset_orbit_surj (e6Weyl_mem_weights27 M (List.mem_toFinset.mpr (by decide) : e6Omega0 ∈ e6Weights27))
      obtain ⟨w, hN⟩ := e6Weyl_eq_stab_of_fix_omega0 (N := (e6Coset idx)⁻¹ * M) (by rw [mul_smul, ← hidx, inv_smul_smul])
      exact ⟨(idx, w), by dsimp only; rw [← hN, mul_inv_cancel_left]⟩⟩

instance : Fintype E6Weyl := Fintype.ofEquiv _ e6WeylEquiv
theorem card_e6Weyl : Fintype.card E6Weyl = 51840 := by
  rw [Fintype.card_congr e6WeylEquiv.symm, Fintype.card_prod, card_evenSignedPerm 5 (by decide)]
  simp only [E6CosetIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod]
  norm_num

end
end EverythingIsALie.CompactLie.E6
