/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Topology.AdamsBordism.SpinBordismAnomalies

/-!
# First-Principles Dirac Spectrum & `η`-Invariant on `ℝℙ⁵ = S⁵/ℤ₂` and `L₅(4) = S⁵/ℤ₄`

Derives the Wang–Wen–Witten `ℤ₁₆` anomaly lower bound directly from the Dirac spectrum on `S⁵`,
`ℝℙ⁵ = S⁵/ℤ₂` (`Spin-ℤ₄`, generator of `Ω₅^{Spin-ℤ₄} ≅ ℤ₁₆`), and `L₅(4) = S⁵/ℤ₄` (`Spin-ℤ₈`):
1. 3-mode Fock space `Δ₆ = Δ₆⁺ ⊕ Δ₆⁻` (`dim Δ₆^± = 4`), `Cl(6)` relations, `spinLift (-1) = -I₈`, supertrace `(ζ⁻¹ - ζ)³`.
2. Explicit Euclidean Dirac operator `𝒟` on `P_k(ℂ³) ⊗ Δ₆^±`, surjectivity, `dim K_k^± = 4 * Nat.choose (k + 4) 4`, equivariant trace asymmetry.
3. Exact `HasSum` series (`|t| < 1`) and `Filter.Tendsto` Abel limits (`t → 1⁻`) on `ℝℙ⁵` (`±1/8`, `η_DF = -1/16`) and `L₅(4)` (`±5/16, ±3/16`),
   giving `(∃ k : ℤ, (15 * nGen + nNuR) * η_DF(ℝℙ⁵) = k) ↔ nNuR ≡ nGen [MOD 16]` with no encoded table.
   Proving that `Ω₅^{Spin-ℤ₄}` has no additional generators beyond `ℝℙ⁵` remains open.
-/

namespace EverythingIsALie.Topology
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.Lie
noncomputable section
open scoped Matrix ComplexOrder _root_.Topology
open Filter

/-! ### 1. 3-Mode Fock Space, `Cl(6)` Gamma Matrices & `Spin(6)` Lift -/

abbrev Fock3 : Type := Fin 3 → Bool
def hammingWeight3 (b : Fock3) : ℕ := (Finset.univ.filter (fun k : Fin 3 => b k = true)).card
def jwCount3 (j : Fin 3) (b : Fock3) : ℕ := (Finset.univ.filter (fun k : Fin 3 => k < j ∧ b k = true)).card
private def fLadder3Int (j : Fin 3) (target : Bool) : Matrix Fock3 Fock3 ℤ :=
  Matrix.of fun a b => if b j = !target ∧ a = Function.update b j target then (-1 : ℤ) ^ jwCount3 j b else 0
def fCreate3 (j : Fin 3) : Matrix Fock3 Fock3 ℂ := (fLadder3Int j true).map Int.cast
def fAnnih3 (j : Fin 3) : Matrix Fock3 Fock3 ℂ := (fLadder3Int j false).map Int.cast

theorem fAnnih3_eq_transpose (j : Fin 3) : fAnnih3 j = (fCreate3 j)ᵀ := by
  have h : fLadder3Int j false = (fLadder3Int j true)ᵀ := by revert j; decide
  ext a b; simp [fAnnih3, fCreate3, h]
theorem fCreate3_anticomm (j k : Fin 3) : fCreate3 j * fCreate3 k + fCreate3 k * fCreate3 j = 0 := by
  have h : fLadder3Int j true * fLadder3Int k true + fLadder3Int k true * fLadder3Int j true = 0 := by revert j k; decide
  ext a b; have hab := congrFun (congrFun h a) b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, fCreate3, Matrix.map_apply] at hab ⊢; exact_mod_cast hab
theorem fAnnih3_anticomm (j k : Fin 3) : fAnnih3 j * fAnnih3 k + fAnnih3 k * fAnnih3 j = 0 := by
  rw [fAnnih3_eq_transpose, fAnnih3_eq_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add, add_comm, fCreate3_anticomm, Matrix.transpose_zero]
theorem fCreate3_fAnnih3_anticomm (j k : Fin 3) : fCreate3 j * fAnnih3 k + fAnnih3 k * fCreate3 j = if j = k then 1 else 0 := by
  have h : fLadder3Int j true * fLadder3Int k false + fLadder3Int k false * fLadder3Int j true = if j = k then 1 else 0 := by revert j k; decide
  ext a b; have hab := congrFun (congrFun h a) b
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, fCreate3, fAnnih3, Matrix.map_apply] at hab ⊢; split_ifs at hab ⊢ <;> exact_mod_cast hab
  · simp only [hjk, ↓reduceIte, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, fCreate3, fAnnih3, Matrix.map_apply] at hab ⊢; exact_mod_cast hab

private lemma card_filter3_update_true {k : Fin 3} {b : Fock3} (hb : b k = false) :
    hammingWeight3 (Function.update b k true) = hammingWeight3 b + 1 := by
  have hset : Finset.univ.filter (fun i : Fin 3 => Function.update b k true i = true) = insert k (Finset.univ.filter (fun i : Fin 3 => b i = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; by_cases h : i = k <;> [subst h; skip] <;> simp_all
  unfold hammingWeight3; rw [hset, Finset.card_insert_of_notMem]; simp [hb]
private lemma fCreate3_parity {j : Fin 3} {a b : Fock3} (h : fCreate3 j a b ≠ 0) : hammingWeight3 a = hammingWeight3 b + 1 := by
  have h1 : b j = false ∧ a = Function.update b j true := by by_contra hc; exact h (by simp [fCreate3, fLadder3Int, hc])
  rw [h1.2]; exact card_filter3_update_true h1.1
private lemma fAnnih3_parity {j : Fin 3} {a b : Fock3} (h : fAnnih3 j a b ≠ 0) : hammingWeight3 a + 1 = hammingWeight3 b := by
  have h1 : b j = true ∧ a = Function.update b j false := by by_contra hc; exact h (by simp [fAnnih3, fLadder3Int, hc])
  have h2 := card_filter3_update_true (k := j) (b := a) (by rw [h1.2]; simp)
  rw [show Function.update a j true = b from funext fun i => by by_cases hi : i = j <;> [subst hi; skip] <;> simp_all] at h2; exact h2.symm

def gamma6 : Fin 3 ⊕ Fin 3 → Matrix Fock3 Fock3 ℂ
  | Sum.inl j => fCreate3 j + fAnnih3 j
  | Sum.inr j => Complex.I • (fCreate3 j - fAnnih3 j)

theorem clifford_cl6_anticomm (μ ν : Fin 3 ⊕ Fin 3) :
    gamma6 μ * gamma6 ν + gamma6 ν * gamma6 μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix Fock3 Fock3 ℂ) := by
  have hlin : ∀ (j k : Fin 3) (s t : ℂ), (fCreate3 j + s • fAnnih3 j) * (fCreate3 k + t • fAnnih3 k) +
      (fCreate3 k + t • fAnnih3 k) * (fCreate3 j + s • fAnnih3 j) = (if j = k then s + t else 0) • (1 : Matrix Fock3 Fock3 ℂ) := fun j k s t => by
    rw [show (fCreate3 j + s • fAnnih3 j) * (fCreate3 k + t • fAnnih3 k) + (fCreate3 k + t • fAnnih3 k) * (fCreate3 j + s • fAnnih3 j) =
        (fCreate3 j * fCreate3 k + fCreate3 k * fCreate3 j) + (s * t) • (fAnnih3 j * fAnnih3 k + fAnnih3 k * fAnnih3 j) +
        t • (fCreate3 j * fAnnih3 k + fAnnih3 k * fCreate3 j) + s • (fCreate3 k * fAnnih3 j + fAnnih3 j * fCreate3 k) by
          simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm t s]; abel,
      fCreate3_anticomm, fAnnih3_anticomm, fCreate3_fAnnih3_anticomm j k, fCreate3_fAnnih3_anticomm k j, smul_zero, zero_add, zero_add]
    by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*, add_smul, add_comm, Ne.symm]
  rcases μ with j | j <;> rcases ν with k | k
  · have := hlin j k 1 1; simp only [one_smul] at this; simpa [gamma6, show (1 : ℂ) + 1 = 2 by norm_num] using this
  · have := hlin j k 1 (-1); simp only [one_smul, neg_smul, ← sub_eq_add_neg] at this; simp [gamma6, ← smul_add, this]
  · have := hlin j k (-1) 1; simp only [one_smul, neg_smul, ← sub_eq_add_neg] at this; simp [gamma6, ← smul_add, this]
  · have := hlin j k (-1) (-1); simp only [neg_smul, one_smul, ← sub_eq_add_neg] at this
    simp only [gamma6, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.I_mul_I, ← smul_add, this, Sum.inr.injEq]
    split_ifs <;> simp; norm_num

abbrev Chiral3 (s : Bool) : Type := { b : Fock3 // decide (Even (hammingWeight3 b)) = s }
theorem chiral3_card (s : Bool) : Fintype.card (Chiral3 s) = 4 := by cases s <;> decide
def spinPhase (ζ : ℂ) (b : Fock3) : ℂ := ζ ^ (3 - 2 * (hammingWeight3 b : ℤ))
def spinLift (ζ : ℂ) : Matrix Fock3 Fock3 ℂ := Matrix.diagonal (spinPhase ζ)

theorem spinLift_neg_one : spinLift (-1) = -(1 : Matrix Fock3 Fock3 ℂ) := by
  ext a b; simp only [spinLift, spinPhase, Matrix.diagonal_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, if_pos rfl, show (3 - 2 * (hammingWeight3 a : ℤ)) = 1 + 2 * (1 - (hammingWeight3 a : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  · simp [hab]

theorem trace_spinLift_neg_sub_pos {ζ : ℂ} (hζ : ζ ≠ 0) :
    (∑ b : Chiral3 false, spinPhase ζ b.val) - (∑ b : Chiral3 true, spinPhase ζ b.val) = (ζ⁻¹ - ζ) ^ 3 := by
  have hW : ∀ w : Fin 4, ∑ b ∈ Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = w.1), spinPhase ζ b = (Nat.choose 3 w.1 : ℂ) * ζ ^ (3 - 2 * (w.1 : ℤ)) := fun w => by
    rw [Finset.sum_congr rfl (g := fun _ => ζ ^ (3 - 2 * (w.1 : ℤ))) fun b hb => by simp [spinPhase, (Finset.mem_filter.mp hb).2],
      Finset.sum_const, show (Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = w.1)).card = Nat.choose 3 w.1 by fin_cases w <;> decide, nsmul_eq_mul]
  rw [← Finset.sum_subtype _ (fun _ => by simp : ∀ b : Fock3, b ∈ Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = false) ↔ _),
    ← Finset.sum_subtype _ (fun _ => by simp : ∀ b : Fock3, b ∈ Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = true) ↔ _),
    show Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = true) = Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = (0 : Fin 4).1) ∪ Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = (2 : Fin 4).1) by decide,
    show Finset.univ.filter (fun b : Fock3 => decide (Even (hammingWeight3 b)) = false) = Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = (1 : Fin 4).1) ∪ Finset.univ.filter (fun b : Fock3 => hammingWeight3 b = (3 : Fin 4).1) by decide,
    Finset.sum_union (by decide), Finset.sum_union (by decide), hW 0, hW 1, hW 2, hW 3]
  norm_num [zpow_neg, zpow_ofNat]; field_simp [hζ]; ring

/-! ### 2. Homogeneous Polynomials `P_k(ℂ³)`, Euclidean Dirac Operator `𝒟` & Surjectivity -/

abbrev MultiIdx6 (k : ℕ) : Type := Sym (Fin 3 ⊕ Fin 3) k
theorem card_multiIdx6 (k : ℕ) : Fintype.card (MultiIdx6 k) = Nat.choose (k + 5) 5 := by
  rw [Sym.card_sym_eq_choose]; simp only [Fintype.card_sum, Fintype.card_fin]
  rw [show 3 + 3 + k - 1 = k + 5 by omega, ← Nat.choose_symm (by omega : 5 ≤ k + 5)]; exact congrArg (Nat.choose (k + 5)) (by omega)

private def decIdx {k : ℕ} (μ : Fin 3 ⊕ Fin 3) (α : MultiIdx6 (k + 1)) (h : μ ∈ α.1) : MultiIdx6 k :=
  ⟨α.1.erase μ, by rw [Multiset.card_erase_of_mem h, α.2]; rfl⟩
private lemma decIdx_cons {k : ℕ} (μ : Fin 3 ⊕ Fin 3) (β : MultiIdx6 k) : decIdx μ (μ ::ₛ β) (Multiset.mem_cons_self μ β.1) = β := Subtype.ext (Multiset.erase_cons_head μ β.1)
private lemma cons_decIdx {k : ℕ} (μ : Fin 3 ⊕ Fin 3) (α : MultiIdx6 (k + 1)) (h : μ ∈ α.1) : μ ::ₛ decIdx μ α h = α := Subtype.ext (Multiset.cons_erase h)
abbrev PolySpinor (k : ℕ) : Type := MultiIdx6 k × Fock3 → ℂ
abbrev PolySpinorChiral (s : Bool) (k : ℕ) : Type := MultiIdx6 k × Chiral3 s → ℂ

private def spinMat (k : ℕ) (M : Matrix Fock3 Fock3 ℂ) : PolySpinor k →ₗ[ℂ] PolySpinor k where
  toFun f p := ∑ b : Fock3, M p.2 b * f (p.1, b)
  map_add' _ _ := by ext p; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext p; simp [Finset.mul_sum, mul_left_comm]
private def deriv6 (k : ℕ) (μ : Fin 3 ⊕ Fin 3) : PolySpinor (k + 1) →ₗ[ℂ] PolySpinor k where
  toFun f p := ((p.1.1.count μ + 1 : ℕ) : ℂ) * f (μ ::ₛ p.1, p.2)
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]
private def mulVar6 (k : ℕ) (μ : Fin 3 ⊕ Fin 3) : PolySpinor k →ₗ[ℂ] PolySpinor (k + 1) where
  toFun g p := if h : μ ∈ p.1.1 then g (decIdx μ p.1 h, p.2) else 0
  map_add' _ _ := funext fun p => by by_cases h : μ ∈ p.1.1 <;> [simp only [Pi.add_apply, dif_pos h]; simp only [Pi.add_apply, dif_neg h, add_zero]]
  map_smul' _ _ := funext fun p => by by_cases h : μ ∈ p.1.1 <;> [simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_pos h]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dif_neg h, mul_zero]]

private lemma spinMat_comp (k : ℕ) (A B : Matrix Fock3 Fock3 ℂ) : (spinMat k A).comp (spinMat k B) = spinMat k (A * B) := by
  ext f p; simp only [LinearMap.comp_apply, spinMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma spinMat_add (k : ℕ) (A B : Matrix Fock3 Fock3 ℂ) : spinMat k A + spinMat k B = spinMat k (A + B) := by ext f p; simp [spinMat, add_mul, Finset.sum_add_distrib]
private lemma spinMat_comp_mulVar6 (k : ℕ) (M : Matrix Fock3 Fock3 ℂ) (μ : Fin 3 ⊕ Fin 3) :
    (spinMat (k + 1) M).comp (mulVar6 k μ) = (mulVar6 k μ).comp (spinMat k M) := LinearMap.ext fun g => funext fun p => by
  simp only [LinearMap.comp_apply, spinMat, mulVar6, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : μ ∈ p.1.1 <;> [simp only [dif_pos h]; simp only [dif_neg h, mul_zero, Finset.sum_const_zero]]
private lemma mulVar6_comm (k : ℕ) (μ ν : Fin 3 ⊕ Fin 3) : (mulVar6 (k + 1) μ).comp (mulVar6 k ν) = (mulVar6 (k + 1) ν).comp (mulVar6 k μ) :=
  LinearMap.ext fun g => funext fun p => by
    simp only [LinearMap.comp_apply, mulVar6, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · have hm : ∀ a b (m : Multiset (Fin 3 ⊕ Fin 3)), a ≠ b → (b ∈ m.erase a ↔ b ∈ m) := fun _ _ _ hab => Multiset.mem_erase_of_ne (Ne.symm hab)
      by_cases h1 : μ ∈ p.1.1 <;> by_cases h2 : ν ∈ p.1.1
      · have h2' : ν ∈ (decIdx μ p.1 h1).1 := (hm _ _ _ hμν).mpr h2; have h1' : μ ∈ (decIdx ν p.1 h2).1 := (hm _ _ _ (Ne.symm hμν)).mpr h1
        rw [dif_pos h1, dif_pos h2', dif_pos h2, dif_pos h1', show decIdx ν (decIdx μ p.1 h1) h2' = decIdx μ (decIdx ν p.1 h2) h1' from Subtype.ext (Multiset.erase_comm p.1.1 μ ν)]
      · rw [dif_pos h1, dif_neg (mt (hm _ _ _ hμν).mp h2 : ¬ ν ∈ (decIdx μ p.1 h1).1), dif_neg h2]
      · rw [dif_neg h1, dif_pos h2, dif_neg (mt (hm _ _ _ (Ne.symm hμν)).mp h1 : ¬ μ ∈ (decIdx ν p.1 h2).1)]
      · rw [dif_neg h1, dif_neg h2]

def diracOp (k : ℕ) : PolySpinor (k + 1) →ₗ[ℂ] PolySpinor k :=
  ∑ j : Fin 3, ((spinMat k (fCreate3 j)).comp (deriv6 k (Sum.inr j)) + (spinMat k (fAnnih3 j)).comp (deriv6 k (Sum.inl j)))
def diracAdj (k : ℕ) : PolySpinor k →ₗ[ℂ] PolySpinor (k + 1) :=
  ∑ j : Fin 3, ((spinMat (k + 1) (fAnnih3 j)).comp (mulVar6 k (Sum.inr j)) + (spinMat (k + 1) (fCreate3 j)).comp (mulVar6 k (Sum.inl j)))
private def fischerWt {k : ℕ} (α : MultiIdx6 k) : ℝ := ∏ i : Fin 3 ⊕ Fin 3, ((α.1.count i).factorial : ℝ)
private def fischerInner {k : ℕ} (u v : PolySpinor k) : ℂ := ∑ p : MultiIdx6 k × Fock3, (fischerWt p.1 : ℂ) * star (u p) * v p

private lemma fischerInner_dirac_adj {k : ℕ} (u : PolySpinor (k + 1)) (v : PolySpinor k) :
    fischerInner (diracOp k u) v = fischerInner u (diracAdj k v) := by
  have hwt : ∀ (μ : Fin 3 ⊕ Fin 3) (β : MultiIdx6 k), fischerWt (μ ::ₛ β) = ((β.1.count μ + 1 : ℕ) : ℝ) * fischerWt β := fun μ β => by
    unfold fischerWt; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), ← Finset.mul_prod_erase _ (fun i => ((β.1.count i).factorial : ℝ)) (Finset.mem_univ μ),
      Finset.prod_congr rfl fun i hi => by change ((Multiset.count i (μ ::ₘ β.1)).factorial : ℝ) = _; rw [Multiset.count_cons, if_neg (Finset.ne_of_mem_erase hi), add_zero]]
    change (((Multiset.count μ (μ ::ₘ β.1)).factorial : ℝ) * _) = _; rw [Multiset.count_cons, if_pos rfl, Nat.factorial_succ]; push_cast; ring
  have hspin : ∀ m (M : Matrix Fock3 Fock3 ℂ) (_ : ∀ a b, star (M a b) = M a b) (x y : PolySpinor m), fischerInner (spinMat m M x) y = fischerInner x (spinMat m Mᵀ y) := fun m M hM x y => by
    unfold fischerInner; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun _ _ => ?_
    simp only [spinMat, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul', hM, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hdm : ∀ (μ : Fin 3 ⊕ Fin 3) (x : PolySpinor (k + 1)) (y : PolySpinor k), fischerInner (deriv6 k μ x) y = fischerInner x (mulVar6 k μ y) := fun μ x y => by
    unfold fischerInner; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : MultiIdx6 (k + 1) => μ ∈ α.1),
      show ∑ α ∈ Finset.univ.filter (fun α : MultiIdx6 (k + 1) => ¬ μ ∈ α.1), ∑ b : Fock3, (fischerWt α : ℂ) * star (x (α, b)) * mulVar6 k μ y (α, b) = 0 from
        Finset.sum_eq_zero fun α hα => Finset.sum_eq_zero fun _ _ => by simp only [mulVar6, LinearMap.coe_mk, AddHom.coe_mk, dif_neg (Finset.mem_filter.mp hα).2, mul_zero], add_zero]
    refine Finset.sum_bij (fun α hα => decIdx μ α (Finset.mem_filter.mp hα).2) (fun _ _ => Finset.mem_univ _)
      (fun α₁ h₁ α₂ h₂ heq => by have := congrArg (Sym.cons μ) heq; rwa [cons_decIdx _ _ (Finset.mem_filter.mp h₁).2, cons_decIdx _ _ (Finset.mem_filter.mp h₂).2] at this)
      (fun β _ => ⟨μ ::ₛ β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.mem_cons_self μ β.1⟩, decIdx_cons μ β⟩)
      (fun α hα => Finset.sum_congr rfl fun _ _ => by
        have hp := (Finset.mem_filter.mp hα).2
        have hwα : fischerWt α = (((decIdx μ α hp).1.count μ + 1 : ℕ) : ℝ) * fischerWt (decIdx μ α hp) := by simpa [cons_decIdx μ α hp] using hwt μ (decIdx μ α hp)
        simp only [deriv6, mulVar6, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hp, cons_decIdx _ _ hp]; rw [hwα]; simp only [Complex.ofReal_mul, Complex.ofReal_natCast, star_mul', star_natCast]; ring)
  simp only [diracOp, diracAdj, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    show ∀ F : Fin 3 → PolySpinor k, fischerInner (∑ j, F j) v = ∑ j, fischerInner (F j) v from fun _ => by simp [fischerInner, star_sum, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm],
    show ∀ F : Fin 3 → PolySpinor (k + 1), fischerInner u (∑ j, F j) = ∑ j, fischerInner u (F j) from fun _ => by simp [fischerInner, Finset.mul_sum]; rw [Finset.sum_comm]]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ∀ a b : PolySpinor k, fischerInner (a + b) v = fischerInner a v + fischerInner b v from fun _ _ => by simp [fischerInner, mul_add, add_mul, Finset.sum_add_distrib],
    show ∀ a b : PolySpinor (k + 1), fischerInner u (a + b) = fischerInner u a + fischerInner u b from fun _ _ => by simp [fischerInner, mul_add, Finset.sum_add_distrib],
    hspin _ _ (fun _ _ => by simp [fCreate3]), hspin _ _ (fun _ _ => by simp [fAnnih3]), hdm, hdm, ← fAnnih3_eq_transpose, fAnnih3_eq_transpose, Matrix.transpose_transpose,
    ← LinearMap.comp_apply (mulVar6 k (Sum.inr j)), ← spinMat_comp_mulVar6, LinearMap.comp_apply, ← LinearMap.comp_apply (mulVar6 k (Sum.inl j)), ← spinMat_comp_mulVar6, LinearMap.comp_apply]

private lemma diracAdj_sq (k : ℕ) : (diracAdj (k + 1)).comp (diracAdj k) = ∑ j : Fin 3, (mulVar6 (k + 1) (Sum.inl j)).comp (mulVar6 k (Sum.inr j)) := by
  have hcsum : ∀ (f : PolySpinor (k + 1) →ₗ[ℂ] PolySpinor (k + 2)) (g : Fin 3 → PolySpinor k →ₗ[ℂ] PolySpinor (k + 1)), f.comp (∑ j, g j) = ∑ j, f.comp (g j) := fun _ _ => by ext _ _; simp
  have hsumc : ∀ (f : Fin 3 → PolySpinor (k + 1) →ₗ[ℂ] PolySpinor (k + 2)) (g : PolySpinor k →ₗ[ℂ] PolySpinor (k + 1)), (∑ j, f j).comp g = ∑ j, (f j).comp g := fun _ _ => by ext _ _; simp
  have hterm : ∀ (A B : Matrix Fock3 Fock3 ℂ) (μ ν : Fin 3 ⊕ Fin 3),
      ((spinMat (k + 1 + 1) A).comp (mulVar6 (k + 1) μ)).comp ((spinMat (k + 1) B).comp (mulVar6 k ν)) = (spinMat (k + 1 + 1) (A * B)).comp ((mulVar6 (k + 1) μ).comp (mulVar6 k ν)) := fun A B μ ν => by
    rw [LinearMap.comp_assoc, show (mulVar6 (k + 1) μ).comp ((spinMat (k + 1) B).comp (mulVar6 k ν)) = (spinMat (k + 1 + 1) B).comp ((mulVar6 (k + 1) μ).comp (mulVar6 k ν)) by rw [← LinearMap.comp_assoc, ← spinMat_comp_mulVar6, LinearMap.comp_assoc], ← LinearMap.comp_assoc, spinMat_comp]
  have hpair : ∀ (F : Fin 3 → Matrix Fock3 Fock3 ℂ) (_ : ∀ j l, F j * F l + F l * F j = 0) (s : Fin 3 → Fin 3 ⊕ Fin 3),
      ∑ j : Fin 3, ∑ l : Fin 3, (spinMat (k + 1 + 1) (F j * F l)).comp ((mulVar6 (k + 1) (s j)).comp (mulVar6 k (s l))) = 0 := fun F hF s => by
    set S := ∑ j : Fin 3, ∑ l : Fin 3, (spinMat (k + 1 + 1) (F j * F l)).comp ((mulVar6 (k + 1) (s j)).comp (mulVar6 k (s l)))
    have hS : S + S = 0 := calc
      S + S = S + ∑ j, ∑ l, (spinMat (k + 1 + 1) (F l * F j)).comp ((mulVar6 (k + 1) (s j)).comp (mulVar6 k (s l))) := by
            congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mulVar6_comm]
        _ = ∑ j, ∑ l, (spinMat (k + 1 + 1) (F j * F l + F l * F j)).comp ((mulVar6 (k + 1) (s j)).comp (mulVar6 k (s l))) := by simp only [S, ← Finset.sum_add_distrib, ← LinearMap.add_comp, spinMat_add]
        _ = 0 := Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [hF, show spinMat (k + 1 + 1) 0 = 0 by ext _ _; simp [spinMat], LinearMap.zero_comp]
    refine LinearMap.ext fun g => funext fun p => ?_
    have h0 := congrFun (LinearMap.congr_fun hS g) p; simp only [LinearMap.add_apply, LinearMap.zero_apply, Pi.add_apply, Pi.zero_apply] at h0 ⊢
    exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by linear_combination h0)
  rw [diracAdj, diracAdj, hsumc]; simp_rw [hcsum, LinearMap.add_comp, LinearMap.comp_add, hterm, Finset.sum_add_distrib]
  rw [hpair fAnnih3 fAnnih3_anticomm Sum.inr, hpair fCreate3 fCreate3_anticomm Sum.inl, zero_add, add_zero, add_comm (∑ x : Fin 3, ∑ x_1 : Fin 3, _)]
  conv_lhs => arg 2; rw [Finset.sum_comm]; arg 2; ext j; arg 2; ext l; rw [mulVar6_comm]
  simp only [← Finset.sum_add_distrib, ← LinearMap.add_comp, spinMat_add]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_eq_single j]
  · rw [fCreate3_fAnnih3_anticomm, if_pos rfl, show spinMat (k + 1 + 1) 1 = LinearMap.id by ext _ _; simp [spinMat, Matrix.one_apply], LinearMap.id_comp]
  · intro l _ hlj; rw [fCreate3_fAnnih3_anticomm, if_neg (Ne.symm hlj), show spinMat (k + 1 + 1) 0 = 0 by ext _ _; simp [spinMat], LinearMap.zero_comp]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem diracOp_surjective (k : ℕ) : Function.Surjective (diracOp k) := by
  have hadj_inj : Function.Injective (diracAdj k) := by
    rw [injective_iff_map_eq_zero]; intro g hg; by_contra hne
    obtain ⟨⟨_, b⟩, hgb⟩ : ∃ p : MultiIdx6 k × Fock3, g p ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨β, hβS, hβmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun β : MultiIdx6 k => g (β, b) ≠ 0)) (fun γ => γ.1.count (Sum.inl 0)) ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgb⟩⟩
    let α : MultiIdx6 (k + 2) := Sum.inl 0 ::ₛ (Sum.inr 0 ::ₛ β)
    have h0 : ((diracAdj (k + 1)).comp (diracAdj k)) g (α, b) = 0 := by simp [hg]
    rw [diracAdj_sq] at h0; simp only [LinearMap.sum_apply, LinearMap.comp_apply, mulVar6, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] at h0
    have hsum : (∑ j : Fin 3, if h1 : Sum.inl j ∈ α.1 then if h2 : Sum.inr j ∈ (decIdx (Sum.inl j) α h1).1 then g (decIdx (Sum.inr j) (decIdx (Sum.inl j) α h1) h2, b) else 0 else 0) = g (β, b) := by
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · have h1 : Sum.inl 0 ∈ α.1 := Multiset.mem_cons_self _ _; have h2 : Sum.inr 0 ∈ (decIdx (Sum.inl 0) α h1).1 := by rw [decIdx_cons]; exact Multiset.mem_cons_self _ _
        rw [dif_pos h1, dif_pos h2]; congr 1; exact Prod.ext (by simp only [α, decIdx_cons]) rfl
      · intro j _ hj0; split_ifs with h1 h2
        · by_contra hgne; set γ := decIdx (Sum.inr j) (decIdx (Sum.inl j) α h1) h2
          have hle := hβmax γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgne⟩)
          have hγ0 : γ.1.count (Sum.inl 0) = β.1.count (Sum.inl 0) + 1 := by
            change ((α.1.erase (Sum.inl j)).erase (Sum.inr j)).count (Sum.inl 0) = _
            rw [Multiset.count_erase_of_ne (by simp), Multiset.count_erase_of_ne (by simp [Ne.symm hj0])]
            change (Sum.inl 0 ::ₘ (Sum.inr 0 ::ₘ β.1)).count (Sum.inl 0) = _; rw [Multiset.count_cons, if_pos rfl, Multiset.count_cons, if_neg (by simp), add_zero]
          omega
        all_goals rfl
      · intro h; exact absurd (Finset.mem_univ 0) h
    exact (Finset.mem_filter.mp hβS).2 (hsum.symm.trans h0)
  have hcomp_inj : Function.Injective ((diracOp k).comp (diracAdj k)) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hinner : fischerInner (diracAdj k v) (diracAdj k v) = 0 := by rw [← fischerInner_dirac_adj]; simp [LinearMap.comp_apply] at hv; rw [hv]; simp [fischerInner]
    have hre : ∑ p : MultiIdx6 (k + 1) × Fock3, fischerWt p.1 * Complex.normSq (diracAdj k v p) = 0 := by
      have h0 := congrArg Complex.re hinner; simp only [fischerInner, Complex.re_sum, Complex.zero_re] at h0; convert h0 using 2 with p
      rw [mul_assoc, show star (diracAdj k v p) * diracAdj k v p = (Complex.normSq (diracAdj k v p) : ℂ) by simpa [mul_comm] using Complex.mul_conj (diracAdj k v p), ← Complex.ofReal_mul, Complex.ofReal_re]
    have hpos : ∀ α : MultiIdx6 (k + 1), 0 < fischerWt α := fun _ => Finset.prod_pos fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact hadj_inj (by rw [map_zero]; exact funext fun p => Complex.normSq_eq_zero.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_nonneg (le_of_lt (hpos q.1)) (Complex.normSq_nonneg _)).mp hre p (Finset.mem_univ p))).resolve_left (ne_of_gt (hpos p.1))))
  exact Function.Surjective.of_comp (LinearMap.surjective_of_injective hcomp_inj)

/-! ### 3. Chiral Restriction, Harmonic Spinors `K_k^±` & Equivariant Trace Formula -/

private def extChiral (s : Bool) (k : ℕ) (f : PolySpinorChiral s k) : PolySpinor k :=
  fun q => if h : decide (Even (hammingWeight3 q.2)) = s then f (q.1, ⟨q.2, h⟩) else 0
def diracChiral (s : Bool) (k : ℕ) : PolySpinorChiral s (k + 1) →ₗ[ℂ] PolySpinorChiral (!s) k where
  toFun f p := diracOp k (extChiral s (k + 1) f) (p.1, p.2.val)
  map_add' f g := funext fun _ => by rw [show extChiral s (k + 1) (f + g) = extChiral s (k + 1) f + extChiral s (k + 1) g from funext fun q => by by_cases hc : decide (Even (hammingWeight3 q.2)) = s <;> simp [extChiral, hc], map_add]; rfl
  map_smul' c f := funext fun _ => by rw [show extChiral s (k + 1) (c • f) = c • extChiral s (k + 1) f from funext fun q => by by_cases hc : decide (Even (hammingWeight3 q.2)) = s <;> simp [extChiral, hc], map_smul]; rfl

theorem diracChiral_surjective (s : Bool) (k : ℕ) : Function.Surjective (diracChiral s k) := by
  intro w; obtain ⟨u, hu⟩ := diracOp_surjective k (extChiral (!s) k w)
  refine ⟨fun q => u (q.1, q.2.val), funext fun p => ?_⟩
  have hp := congrFun hu (p.1, p.2.val); simp only [extChiral, dif_pos p.2.property] at hp; rw [← hp]
  simp only [diracChiral, diracOp, spinMat, deriv6, extChiral, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  have hflip : ∀ a b : Fock3, (hammingWeight3 a = hammingWeight3 b + 1 ∨ hammingWeight3 a + 1 = hammingWeight3 b) → decide (Even (hammingWeight3 a)) = !s → decide (Even (hammingWeight3 b)) = s := fun a b hab ha => by
    have hiff : Even (hammingWeight3 a) ↔ ¬ Even (hammingWeight3 b) := by rcases hab with h | h <;> [rw [h, Nat.even_add_one]; rw [← h, Nat.even_add_one, not_not]]
    cases hs : s <;> simp_all
  refine Finset.sum_congr rfl fun j _ => ?_; simp only [Pi.add_apply]; congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_; by_cases h0 : fCreate3 j p.2.val b = 0 <;> [simp [h0]; simp [dif_pos (hflip _ _ (Or.inl (fCreate3_parity h0)) p.2.property)]]
  · refine Finset.sum_congr rfl fun b _ => ?_; by_cases h0 : fAnnih3 j p.2.val b = 0 <;> [simp [h0]; simp [dif_pos (hflip _ _ (Or.inr (fAnnih3_parity h0)) p.2.property)]]

def harmSpinor (s : Bool) : (k : ℕ) → Submodule ℂ (PolySpinorChiral s k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (diracChiral s k)

theorem finrank_harmSpinor (s : Bool) (k : ℕ) : Module.finrank ℂ (harmSpinor s k) = 4 * Nat.choose (k + 4) 4 := by
  cases k with
  | zero => rw [harmSpinor, finrank_top, Module.finrank_pi, Fintype.card_prod, card_multiIdx6, chiral3_card]; decide
  | succ k =>
    have hrn := LinearMap.finrank_range_add_finrank_ker (diracChiral s k)
    rw [LinearMap.range_eq_top.mpr (diracChiral_surjective s k), finrank_top] at hrn
    simp only [Module.finrank_pi, Fintype.card_prod, card_multiIdx6, chiral3_card] at hrn
    have hpas : Nat.choose (k + 1 + 5) 5 = Nat.choose (k + 5) 4 + Nat.choose (k + 5) 5 := by rw [show k + 1 + 5 = k + 5 + 1 by omega]; exact Nat.choose_succ_succ (k + 5) 4
    change Module.finrank ℂ (LinearMap.ker (diracChiral s k)) = 4 * Nat.choose (k + 5) 4; omega

private def leftMs (m : Multiset (Fin 3 ⊕ Fin 3)) : Multiset (Fin 3) := m.filterMap Sum.getLeft?
private def rightMs (m : Multiset (Fin 3 ⊕ Fin 3)) : Multiset (Fin 3) := m.filterMap Sum.getRight?
def holDeg {k : ℕ} (α : MultiIdx6 k) : ℕ := (leftMs α.1).card
def antiDeg {k : ℕ} (α : MultiIdx6 k) : ℕ := (rightMs α.1).card
def polyPhase (ζ : ℂ) {k : ℕ} (α : MultiIdx6 k) : ℂ := ζ ^ (2 * ((holDeg α : ℤ) - (antiDeg α : ℤ)))
def polyTrace (ζ : ℂ) (k : ℕ) : ℂ := ∑ α : MultiIdx6 k, polyPhase ζ α
def actionChiral (s : Bool) (ζ u : ℂ) (k : ℕ) : PolySpinorChiral s k →ₗ[ℂ] PolySpinorChiral s k where
  toFun f p := (u * polyPhase ζ p.1 * spinPhase ζ p.2.val) * f p
  map_add' _ _ := by ext p; simp [mul_add]
  map_smul' _ _ := by ext p; simp [mul_left_comm]

theorem diracChiral_equivariant (s : Bool) {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) (k : ℕ) :
    (diracChiral s k).comp (actionChiral s ζ u (k + 1)) = (actionChiral (!s) ζ u k).comp (diracChiral s k) := by
  have hdeg : ∀ (j : Fin 3) (β : MultiIdx6 k), (holDeg (Sum.inl j ::ₛ β) = holDeg β + 1 ∧ antiDeg (Sum.inl j ::ₛ β) = antiDeg β) ∧ (holDeg (Sum.inr j ::ₛ β) = holDeg β ∧ antiDeg (Sum.inr j ::ₛ β) = antiDeg β + 1) := fun j β =>
    ⟨⟨by change (Multiset.filterMap Sum.getLeft? (Sum.inl j ::ₘ β.1)).card = _; rw [Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl j) β.1 rfl, Multiset.card_cons]; rfl,
      by change (Multiset.filterMap Sum.getRight? (Sum.inl j ::ₘ β.1)).card = _; rw [Multiset.filterMap_cons_none _ β.1 rfl]; rfl⟩,
     ⟨by change (Multiset.filterMap Sum.getLeft? (Sum.inr j ::ₘ β.1)).card = _; rw [Multiset.filterMap_cons_none _ β.1 rfl]; rfl,
      by change (Multiset.filterMap Sum.getRight? (Sum.inr j ::ₘ β.1)).card = _; rw [Multiset.filterMap_cons_some Sum.getRight? (Sum.inr j) β.1 rfl, Multiset.card_cons]; rfl⟩⟩
  refine LinearMap.ext fun f => funext fun p => ?_
  simp only [LinearMap.comp_apply, diracChiral, diracOp, actionChiral, spinMat, deriv6, extChiral, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.add_apply, Finset.mul_sum]
  have hstep : ∀ (M : Matrix Fock3 Fock3 ℂ) (μ : Fin 3 ⊕ Fin 3) (_ : ∀ b, M p.2.val b ≠ 0 → polyPhase ζ (μ ::ₛ p.1) * spinPhase ζ b = polyPhase ζ p.1 * spinPhase ζ p.2.val),
      ∑ b : Fock3, M p.2.val b * (((p.1.1.count μ + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then u * polyPhase ζ (μ ::ₛ p.1) * spinPhase ζ b * f (μ ::ₛ p.1, ⟨b, h⟩) else 0) =
      u * polyPhase ζ p.1 * spinPhase ζ p.2.val * ∑ b : Fock3, M p.2.val b * (((p.1.1.count μ + 1 : ℕ) : ℂ) * if h : decide (Even (hammingWeight3 b)) = s then f (μ ::ₛ p.1, ⟨b, h⟩) else 0) := fun M μ hM => by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h0 : M p.2.val b = 0
    · simp [h0]
    · split_ifs <;> [linear_combination (M p.2.val b * ((p.1.1.count μ + 1 : ℕ) : ℂ) * u * f _) * hM b h0; simp]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [mul_add]; congr 1
  · exact hstep (fCreate3 j) (Sum.inr j) fun b h0 => by unfold polyPhase spinPhase; rw [← zpow_add₀ hζ, ← zpow_add₀ hζ, (hdeg j p.1).2.1, (hdeg j p.1).2.2, fCreate3_parity h0]; congr 1; push_cast; ring
  · exact hstep (fAnnih3 j) (Sum.inl j) fun b h0 => by unfold polyPhase spinPhase; rw [← zpow_add₀ hζ, ← zpow_add₀ hζ, (hdeg j p.1).1.1, (hdeg j p.1).1.2, ← fAnnih3_parity h0]; congr 1; push_cast; ring

private lemma diracChiral_ker_inv (s : Bool) {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) (k : ℕ) :
    ∀ x ∈ LinearMap.ker (diracChiral s k), actionChiral s ζ u (k + 1) x ∈ LinearMap.ker (diracChiral s k) := fun x hx => by
  change diracChiral s k (actionChiral s ζ u (k + 1) x) = 0; have heq := LinearMap.congr_fun (diracChiral_equivariant s hζ u k) x; simp only [LinearMap.comp_apply] at heq; rw [heq, hx, map_zero]
def harmAction (s : Bool) {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) : (k : ℕ) → harmSpinor s k →ₗ[ℂ] harmSpinor s k
  | 0 => (actionChiral s ζ u 0).restrict (fun _ _ => trivial)
  | k + 1 => (actionChiral s ζ u (k + 1)).restrict (diracChiral_ker_inv s hζ u k)
/-- The power of the harmonic-spinor action raises both phases to that power. -/
lemma harmAction_pow (s : Bool) {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) (k n : ℕ) : harmAction s hζ u k ^ n = harmAction s (pow_ne_zero n hζ) (u ^ n) k := by
  induction n with
  | zero => cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; simp [harmAction, actionChiral, polyPhase, spinPhase])
  | succ n ih => rw [pow_succ, ih]; cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; simp [harmAction, actionChiral, polyPhase, spinPhase, pow_succ, mul_zpow]; ring)
/-- The two minus signs from the spin lift and auxiliary phase cancel. -/
lemma harmAction_neg_one (s : Bool) (k : ℕ) : harmAction s (neg_ne_zero.mpr one_ne_zero) (-1) k = 1 := by
  have h1 : ∀ (α : MultiIdx6 k) (b : Fock3), (-1 : ℂ) * polyPhase (-1) α * spinPhase (-1) b = 1 := fun α b => by
    unfold polyPhase spinPhase; rw [zpow_mul, show (3 - 2 * (hammingWeight3 b : ℤ)) = 1 + 2 * (1 - (hammingWeight3 b : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_mul]; norm_num
  cases k <;> (refine LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext <| funext fun p => ?_; change (_ * x p) = x p; rw [h1, one_mul])

private lemma trace_ker_add_codomain {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (D : V →ₗ[ℂ] W) (hD : Function.Surjective D) (TV : V →ₗ[ℂ] V) (TW : W →ₗ[ℂ] W) (hcomm : D.comp TV = TW.comp D)
    (hinv : ∀ x ∈ LinearMap.ker D, TV x ∈ LinearMap.ker D) : LinearMap.trace ℂ (LinearMap.ker D) (TV.restrict hinv) + LinearMap.trace ℂ W TW = LinearMap.trace ℂ V TV := by
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl (LinearMap.ker D); let eVC := Submodule.prodEquivOfIsCompl (LinearMap.ker D) C hKC
  have hDC_bij : Function.Bijective (D.domRestrict C) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun ⟨c, hcC⟩ hc0 => Subtype.ext (by have h0 : c ∈ (⊥ : Submodule ℂ V) := hKC.inf_eq_bot ▸ ⟨hc0, hcC⟩; exact h0), fun w => ?_⟩
    obtain ⟨v, rfl⟩ := hD w; obtain ⟨⟨k, c⟩, hkc⟩ := eVC.surjective v; refine ⟨c, ?_⟩; change D c.val = D v; rw [← hkc]; change D c.val = D (k.val + c.val); rw [map_add, k.property, zero_add]
  let eCW : C ≃ₗ[ℂ] W := LinearEquiv.ofBijective (D.domRestrict C) hDC_bij; let M := eVC.symm.conj TV
  have hprod : LinearMap.trace ℂ (LinearMap.ker D × C) M = LinearMap.trace ℂ (LinearMap.ker D) ((LinearMap.fst ℂ (LinearMap.ker D) C).comp (M.comp (LinearMap.inl ℂ (LinearMap.ker D) C))) + LinearMap.trace ℂ C ((LinearMap.snd ℂ (LinearMap.ker D) C).comp (M.comp (LinearMap.inr ℂ (LinearMap.ker D) C))) := by
    let bA := Module.finBasis ℂ (LinearMap.ker D); let bB := Module.finBasis ℂ C
    rw [LinearMap.trace_eq_matrix_trace ℂ (bA.prod bB), LinearMap.trace_eq_matrix_trace ℂ bA, LinearMap.trace_eq_matrix_trace ℂ bB]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, LinearMap.toMatrix_apply, Module.Basis.prod_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  rw [← LinearMap.trace_conj' TV eVC.symm, hprod]
  have h1 : (LinearMap.fst ℂ (LinearMap.ker D) C).comp (M.comp (LinearMap.inl ℂ (LinearMap.ker D) C)) = TV.restrict hinv := LinearMap.ext fun k => by
    simp only [M, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.fst_apply, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearEquiv.coe_coe, LinearMap.restrict_apply]
    have hsymm := congrArg eVC.symm (show eVC (⟨TV k.val, hinv k.val k.property⟩, (0 : C)) = TV (eVC (k, 0)) by change TV k.val + 0 = TV (k.val + 0); simp)
    rw [eVC.symm_apply_apply] at hsymm; exact congrArg Prod.fst hsymm.symm
  have h2 : (LinearMap.snd ℂ (LinearMap.ker D) C).comp (M.comp (LinearMap.inr ℂ (LinearMap.ker D) C)) = eCW.symm.conj TW := LinearMap.ext fun c => by
    simp only [M, LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.snd_apply, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearEquiv.coe_coe]
    apply eCW.injective; rw [eCW.apply_symm_apply]; set p := eVC.symm (TV (eVC (0, c)))
    have hp : p.1.val + p.2.val = TV c.val := by
      have h0 : eVC (0, c) = c.val := by change 0 + c.val = c.val; simp
      have ha := eVC.apply_symm_apply (TV (eVC (0, c))); rw [h0] at ha; change eVC p = TV c.val; simp [p, h0, ha]
    change D p.2.val = TW (D c.val); rw [← show D (p.1.val + p.2.val) = D p.2.val by rw [map_add, p.1.property, zero_add], hp]; exact LinearMap.congr_fun hcomm c.val
  rw [h1, h2, LinearMap.trace_conj']

theorem finrank_invariant_eq_reynolds_trace {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {n : ℕ} (hn : 0 < n) (T : V →ₗ[ℂ] V) (hTn : T ^ n = 1) :
    (Module.finrank ℂ (LinearMap.ker (T - 1)) : ℂ) = ((n : ℂ)⁻¹) * ∑ j ∈ Finset.range n, LinearMap.trace ℂ V (T ^ j) := by
  let S : V →ₗ[ℂ] V := ∑ j ∈ Finset.range n, T ^ j; let P : V →ₗ[ℂ] V := ((n : ℂ)⁻¹) • S; have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hTS : T * S = S := by
    have h2 := Finset.sum_range_succ' (fun j => T ^ j) n; have h3 := Finset.sum_range_succ (fun j => T ^ j) n
    rw [hTn, ← pow_zero T] at h3; rw [show T * S = ∑ j ∈ Finset.range n, T ^ (j + 1) by simp [S, Finset.mul_sum, pow_succ']]; exact add_right_cancel (h2.symm.trans h3)
  have hTpowS : ∀ j : ℕ, T ^ j * S = S := fun j => by induction j with | zero => simp | succ j ih => rw [pow_succ', mul_assoc, ih, hTS]
  have hPP : P.comp P = P := by
    have hSS : S * S = (n : ℂ) • S := by rw [show S * S = ∑ j ∈ Finset.range n, T ^ j * S from Finset.sum_mul _ _ _, Finset.sum_congr rfl fun j _ => hTpowS j, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
    change P * P = P; simp only [P, smul_mul_smul_comm, hSS, smul_smul]; rw [show (n : ℂ)⁻¹ * (n : ℂ)⁻¹ * (n : ℂ) = (n : ℂ)⁻¹ by field_simp [hn0]]
  have hrange : LinearMap.range P = LinearMap.ker (T - 1) := by
    ext v; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]
    refine ⟨fun ⟨w, hw⟩ => by rw [← hw]; exact LinearMap.congr_fun (by simp [P, hTS] : T * P = P) w, fun hTv => ⟨v, ?_⟩⟩
    have hTj : ∀ j : ℕ, (T ^ j) v = v := fun j => by induction j with | zero => simp | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, hTv]
    simp only [P, S, LinearMap.smul_apply, LinearMap.sum_apply, hTj, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn0, one_smul]
  have hinv : ∀ x ∈ LinearMap.ker P.rangeRestrict, P x ∈ LinearMap.ker P.rangeRestrict := fun x hx => by have hx0 : P x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx); simp [hx0]
  have htrP := trace_ker_add_codomain P.rangeRestrict P.surjective_rangeRestrict P 1 (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hPP v)) hinv
  have hzero : P.restrict hinv = 0 := LinearMap.ext fun ⟨x, hx⟩ => by have hx0 : P x = 0 := congrArg Subtype.val (LinearMap.mem_ker (f := P.rangeRestrict).mp hx); exact Subtype.ext hx0
  rw [hzero, map_zero, zero_add, LinearMap.trace_one, hrange] at htrP; rw [htrP]; simp only [P, S, map_smul, map_sum, smul_eq_mul]

/-- **Exact Bär–Gilkey Equivariant Asymmetry on `S⁵`:**
`Tr_{K_k⁻}(g) - Tr_{K_k⁺}(g) = (Tr_{P_k}(g) + Tr_{P_{k-1}}(g)) · u · (ζ⁻¹ - ζ)³`. -/
theorem trace_harmAction_asymmetry {ζ : ℂ} (hζ : ζ ≠ 0) (u : ℂ) (k : ℕ) :
    LinearMap.trace ℂ (harmSpinor false k) (harmAction false hζ u k) - LinearMap.trace ℂ (harmSpinor true k) (harmAction true hζ u k) =
      (polyTrace ζ k + (match k with | 0 => 0 | k' + 1 => polyTrace ζ k')) * (u * (ζ⁻¹ - ζ) ^ 3) := by
  have htr : ∀ (s : Bool) (m : ℕ), LinearMap.trace ℂ (PolySpinorChiral s m) (actionChiral s ζ u m) = u * polyTrace ζ m * ∑ b : Chiral3 s, spinPhase ζ b.val := fun s m => by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (MultiIdx6 m × Chiral3 s))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, actionChiral, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, ↓reduceIte, mul_one, Fintype.sum_prod_type, polyTrace]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
  cases k with
  | zero =>
    have h0 : ∀ s : Bool, LinearMap.trace ℂ (harmSpinor s 0) (harmAction s hζ u 0) = LinearMap.trace ℂ (PolySpinorChiral s 0) (actionChiral s ζ u 0) := fun s => by
      have hc : (Submodule.topEquiv (R := ℂ) (M := PolySpinorChiral s 0)).symm.conj (actionChiral s ζ u 0) = harmAction s hζ u 0 := LinearMap.ext fun _ => rfl
      change LinearMap.trace ℂ (⊤ : Submodule ℂ (PolySpinorChiral s 0)) (harmAction s hζ u 0) = _; rw [← hc, LinearMap.trace_conj']
    rw [h0 false, h0 true, htr, htr, add_zero, ← trace_spinLift_neg_sub_pos hζ]; ring
  | succ k =>
    have hP := trace_ker_add_codomain (diracChiral true k) (diracChiral_surjective true k) (actionChiral true ζ u (k + 1)) (actionChiral false ζ u k) (diracChiral_equivariant true hζ u k) (diracChiral_ker_inv true hζ u k)
    have hN := trace_ker_add_codomain (diracChiral false k) (diracChiral_surjective false k) (actionChiral false ζ u (k + 1)) (actionChiral true ζ u k) (diracChiral_equivariant false hζ u k) (diracChiral_ker_inv false hζ u k)
    change LinearMap.trace ℂ (harmSpinor true (k + 1)) (harmAction true hζ u (k + 1)) + LinearMap.trace ℂ (PolySpinorChiral false k) (actionChiral false ζ u k) = _ at hP
    change LinearMap.trace ℂ (harmSpinor false (k + 1)) (harmAction false hζ u (k + 1)) + LinearMap.trace ℂ (PolySpinorChiral true k) (actionChiral true ζ u k) = _ at hN
    rw [htr, htr] at hP hN
    rw [show LinearMap.trace ℂ (harmSpinor false (k + 1)) (harmAction false hζ u (k + 1)) - LinearMap.trace ℂ (harmSpinor true (k + 1)) (harmAction true hζ u (k + 1)) =
        (polyTrace ζ (k + 1) + polyTrace ζ k) * (u * ((∑ b : Chiral3 false, spinPhase ζ b.val) - ∑ b : Chiral3 true, spinPhase ζ b.val)) by linear_combination hN - hP, trace_spinLift_neg_sub_pos hζ]

/-! ### 4. Generating Series (`HasSum`) & Exact Abel Limits on `ℝℙ⁵` and `L₅(4)` -/

theorem polyTrace_eq_range {ζ : ℂ} (hζ : ζ ≠ 0) (k : ℕ) :
    polyTrace ζ k = ∑ a ∈ Finset.range (k + 1), ((Nat.choose (a + 2) 2 : ℂ) * (ζ ^ 2) ^ a) * ((Nat.choose (k - a + 2) 2 : ℂ) * (ζ⁻¹ ^ 2) ^ (k - a)) := by
  have hsplit : ∀ m : Multiset (Fin 3 ⊕ Fin 3), (leftMs m).map Sum.inl + (rightMs m).map Sum.inr = m := fun m => by
    induction m using Multiset.induction_on with | empty => simp [leftMs, rightMs] | cons x s ih =>
      unfold leftMs rightMs at ih ⊢; cases x with
      | inl j => rw [Multiset.filterMap_cons_some Sum.getLeft? (Sum.inl j) s rfl, Multiset.filterMap_cons_none _ s rfl, Multiset.map_cons, Multiset.cons_add, ih]
      | inr j => rw [Multiset.filterMap_cons_none _ s rfl, Multiset.filterMap_cons_some Sum.getRight? (Sum.inr j) s rfl, Multiset.map_cons, Multiset.add_cons, ih]
  have hcard_sum : ∀ m : Multiset (Fin 3 ⊕ Fin 3), (leftMs m).card + (rightMs m).card = m.card := fun m => by simpa using congrArg Multiset.card (hsplit m)
  have hnone : ∀ (s : Multiset (Fin 3)), Multiset.filterMap (fun _ : Fin 3 => (none : Option (Fin 3))) s = 0 := fun _ => Multiset.eq_zero_iff_forall_notMem.mpr fun _ ha => by simp at ha
  have hlr : ∀ (s₁ s₂ : Multiset (Fin 3)), leftMs (s₁.map Sum.inl + s₂.map Sum.inr) = s₁ ∧ rightMs (s₁.map Sum.inl + s₂.map Sum.inr) = s₂ := fun s₁ s₂ =>
    ⟨by unfold leftMs; rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map]; simp [Function.comp_def, hnone],
     by unfold rightMs; rw [Multiset.filterMap_add, Multiset.filterMap_map, Multiset.filterMap_map]; simp [Function.comp_def, hnone]⟩
  have hcard3 : ∀ n, Fintype.card (Sym (Fin 3) n) = Nat.choose (n + 2) 2 := fun n => by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + n - 1 = n + 2 by omega, ← Nat.choose_symm (by omega : 2 ≤ n + 2)]; exact congrArg (Nat.choose (n + 2)) (by omega)
  have hfiber : ∀ a ∈ Finset.range (k + 1), (Finset.univ.filter (fun α : MultiIdx6 k => holDeg α = a)).card = Nat.choose (a + 2) 2 * Nat.choose (k - a + 2) 2 := fun a ha => by
    have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    let e : { α : MultiIdx6 k // holDeg α = a } ≃ Sym (Fin 3) a × Sym (Fin 3) (k - a) :=
      { toFun := fun ⟨α, hα⟩ => have hsum : holDeg α + antiDeg α = k := by simpa [holDeg, antiDeg, α.2] using hcard_sum α.1
          (⟨leftMs α.1, hα⟩, ⟨rightMs α.1, by change antiDeg α = k - a; omega⟩)
        invFun := fun ⟨s₁, s₂⟩ => ⟨⟨s₁.1.map Sum.inl + s₂.1.map Sum.inr, by rw [Multiset.card_add, Multiset.card_map, Multiset.card_map, s₁.2, s₂.2]; omega⟩, by change (leftMs _).card = a; rw [(hlr s₁.1 s₂.1).1, s₁.2]⟩
        left_inv := fun ⟨α, _⟩ => Subtype.ext (Subtype.ext (hsplit α.1)), right_inv := fun ⟨⟨s₁, _⟩, ⟨s₂, _⟩⟩ => Prod.ext (Subtype.ext (hlr s₁ s₂).1) (Subtype.ext (hlr s₁ s₂).2) }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, hcard3, hcard3]
  unfold polyTrace; rw [← Finset.sum_fiberwise_of_maps_to (g := holDeg) (t := Finset.range (k + 1)) (fun α _ => Finset.mem_range.mpr (by have := hcard_sum α.1; simp only [holDeg, α.2] at *; omega))]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (ζ ^ 2) ^ a * (ζ⁻¹ ^ 2) ^ (k - a)) fun α hα => by
      have ha' : holDeg α = a := (Finset.mem_filter.mp hα).2; have hsum : holDeg α + antiDeg α = k := by simpa [holDeg, antiDeg, α.2] using hcard_sum α.1
      rw [show (k - a : ℕ) = antiDeg α by omega, ← ha', polyPhase, inv_pow, ← zpow_natCast ζ 2, ← zpow_natCast, ← zpow_neg, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ]; congr 1; ring,
    Finset.sum_const, hfiber a ha, nsmul_eq_mul]; push_cast; ring

private lemma hasSum_choose_add_two {w : ℂ} (hw : ‖w‖ < 1) : HasSum (fun n : ℕ => (Nat.choose (n + 2) 2 : ℂ) * w ^ n) (((1 - w) ^ 3)⁻¹) := by
  have h0n : Summable fun n : ℕ => ‖w ^ n‖ := by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
  have h0 := hasSum_geometric_of_norm_lt_one hw; have h1 := hasSum_sum_range_mul_of_summable_norm h0n h0n; rw [h0.tsum_eq] at h1
  have h1eq : (fun n => ∑ i ∈ Finset.range (n + 1), w ^ i * w ^ (n - i)) = fun n => ((n + 1 : ℕ) : ℂ) * w ^ n := funext fun n => by
    rw [Finset.sum_congr rfl (g := fun _ => w ^ n) fun i hi => by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h1eq] at h1; have h1n : Summable fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * w ^ n‖ := (summable_norm_sum_mul_range_of_summable_norm h0n h0n).congr fun n => by rw [congrFun h1eq n]
  have h2 := hasSum_sum_range_mul_of_summable_norm h1n h0n; rw [h1.tsum_eq, h0.tsum_eq] at h2
  have h2eq : (fun n => ∑ i ∈ Finset.range (n + 1), (((i + 1 : ℕ) : ℂ) * w ^ i) * w ^ (n - i)) = fun n => (Nat.choose (n + 2) 2 : ℂ) * w ^ n := funext fun n => by
    have htri : ∑ i ∈ Finset.range (n + 1), (i + 1) = Nat.choose (n + 2) 2 := by
      induction n with | zero => decide | succ n ih =>
        rw [Finset.sum_range_succ, ih, show n + 1 + 2 = (n + 2) + 1 by omega]; have h : Nat.choose ((n + 2) + 1) 2 = Nat.choose (n + 2) 1 + Nat.choose (n + 2) 2 := Nat.choose_succ_succ (n + 2) 1; simp only [Nat.choose_one_right] at h; omega
    rw [Finset.sum_congr rfl (g := fun i => ((i + 1 : ℕ) : ℂ) * w ^ n) fun i hi => by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))], ← Finset.sum_mul, ← Nat.cast_sum, htri]
  rw [h2eq, show ((1 - w)⁻¹ * (1 - w)⁻¹) * (1 - w)⁻¹ = ((1 - w) ^ 3)⁻¹ by rw [← mul_inv, ← mul_inv, pow_three, mul_assoc]] at h2; exact h2
def eqAsymTerm (ζ u : ℂ) (t : ℝ) : ℂ := (1 + (t : ℂ)) * (u * (ζ⁻¹ - ζ) ^ 3) / ((1 - (t : ℂ) * ζ ^ 2) ^ 3 * (1 - (t : ℂ) * ζ⁻¹ ^ 2) ^ 3)
theorem hasSum_equivariant_asymmetry {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) (u : ℂ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => (LinearMap.trace ℂ (harmSpinor false k) (harmAction false (norm_ne_zero_iff.mp (by rw [hζ1]; exact one_ne_zero)) u k) -
      LinearMap.trace ℂ (harmSpinor true k) (harmAction true (norm_ne_zero_iff.mp (by rw [hζ1]; exact one_ne_zero)) u k)) * (t : ℂ) ^ k) (eqAsymTerm ζ u t) := by
  have hζ : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ1]; exact one_ne_zero)
  have hw1 : ‖(t : ℂ) * ζ ^ 2‖ < 1 := by simp [norm_pow, hζ1, ht]
  have hw2 : ‖(t : ℂ) * ζ⁻¹ ^ 2‖ < 1 := by simp [norm_pow, hζ1, ht]
  have hns : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n : ℕ => ‖(Nat.choose (n + 2) 2 : ℂ) * w ^ n‖ := fun w hw =>
    (Complex.reCLM.summable (hasSum_choose_add_two (w := (‖w‖ : ℂ)) (by rwa [Complex.norm_real, norm_norm])).summable).congr fun n => by
      simp only [Complex.reCLM_apply, norm_mul, Complex.norm_natCast, norm_pow]; rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hP : HasSum (fun k : ℕ => polyTrace ζ k * (t : ℂ) ^ k) (((1 - (t : ℂ) * ζ ^ 2) ^ 3)⁻¹ * ((1 - (t : ℂ) * ζ⁻¹ ^ 2) ^ 3)⁻¹) := by
    have hc := hasSum_sum_range_mul_of_summable_norm (hns _ hw1) (hns _ hw2); rw [(hasSum_choose_add_two hw1).tsum_eq, (hasSum_choose_add_two hw2).tsum_eq] at hc
    refine hc.congr_fun fun k => ?_; rw [polyTrace_eq_range hζ k, Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [show (t : ℂ) ^ k = (t : ℂ) ^ a * (t : ℂ) ^ (k - a) by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))], mul_pow, mul_pow]; ring
  have hPshift : HasSum (fun k : ℕ => (match k with | 0 => 0 | k' + 1 => polyTrace ζ k') * (t : ℂ) ^ k) ((t : ℂ) * (((1 - (t : ℂ) * ζ ^ 2) ^ 3)⁻¹ * ((1 - (t : ℂ) * ζ⁻¹ ^ 2) ^ 3)⁻¹)) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, zero_mul, sub_zero]; exact (hP.mul_left (t : ℂ)).congr_fun fun k => by rw [pow_succ']; ring
  have hsum := (hP.add hPshift).mul_right (u * (ζ⁻¹ - ζ) ^ 3)
  rw [show (((1 - (t : ℂ) * ζ ^ 2) ^ 3)⁻¹ * ((1 - (t : ℂ) * ζ⁻¹ ^ 2) ^ 3)⁻¹ + (t : ℂ) * (((1 - (t : ℂ) * ζ ^ 2) ^ 3)⁻¹ * ((1 - (t : ℂ) * ζ⁻¹ ^ 2) ^ 3)⁻¹)) * (u * (ζ⁻¹ - ζ) ^ 3) = eqAsymTerm ζ u t by unfold eqAsymTerm; rw [div_eq_mul_inv, mul_inv]; ring] at hsum
  exact hsum.congr_fun fun k => by rw [trace_harmAction_asymmetry hζ u k]; ring

def multRP5 (s : Bool) (q k : ℕ) : ℕ := Module.finrank ℂ (LinearMap.ker (harmAction s Complex.I_ne_zero (Complex.I ^ q) k - 1))
def zeta8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)
private lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  unfold zeta8; rw [div_pow, h2]; field_simp [hne]; linear_combination Complex.I_sq
private lemma zeta8_pow_four : zeta8 ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, zeta8_sq, Complex.I_sq]
private lemma norm_zeta8 : ‖zeta8‖ = 1 := by
  have hsq : ‖zeta8‖ ^ 2 = 1 := by rw [← norm_pow, zeta8_sq, Complex.norm_I]
  nlinarith [norm_nonneg zeta8]
private lemma zeta8_ne_zero : zeta8 ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_zeta8]; exact one_ne_zero)
def multL54 (s : Bool) (q k : ℕ) : ℕ := Module.finrank ℂ (LinearMap.ker (harmAction s zeta8_ne_zero (zeta8 ^ q) k - 1))
def rp5GeneratingFn (q : ℕ) (t : ℝ) : ℂ := (Complex.I ^ q * Complex.I) * (4 / (1 + (t : ℂ)) ^ 5)
def l54GeneratingFn (s1 s2 : ℂ) (t : ℝ) : ℂ := s1 * ((1 + (t : ℂ)) / (1 + (t : ℂ) ^ 2) ^ 3) + s2 * (2 / (1 + (t : ℂ)) ^ 5)

theorem hasSum_rp5_spectral_asymmetry (q : ℕ) (hq : Odd q) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => ((multRP5 false q k : ℂ) - (multRP5 true q k : ℂ)) * (t : ℂ) ^ k) (rp5GeneratingFn q t) := by
  have hu2 : (Complex.I ^ q) ^ 2 = -1 := by rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]; exact hq.neg_one_pow
  have hterm : ∀ k : ℕ, (multRP5 false q k : ℂ) - (multRP5 true q k : ℂ) =
      (2 : ℂ)⁻¹ * (LinearMap.trace ℂ (harmSpinor false k) (harmAction false Complex.I_ne_zero (Complex.I ^ q) k) - LinearMap.trace ℂ (harmSpinor true k) (harmAction true Complex.I_ne_zero (Complex.I ^ q) k)) := fun k => by
    have h2 : ∀ s, harmAction s Complex.I_ne_zero (Complex.I ^ q) k ^ 2 = 1 := fun s => by rw [harmAction_pow]; simp only [Complex.I_sq, hu2]; exact harmAction_neg_one s k
    rw [multRP5, multRP5, finrank_invariant_eq_reynolds_trace (by omega) _ (h2 false), finrank_invariant_eq_reynolds_trace (by omega) _ (h2 true)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, LinearMap.trace_one, finrank_harmSpinor]; ring
  have h1 := (hasSum_equivariant_asymmetry (ζ := Complex.I) Complex.norm_I (Complex.I ^ q) ht).mul_left (2 : ℂ)⁻¹
  have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h0 => by have hre := congrArg Complex.re h0; simp at hre; linarith [(abs_lt.mp ht).1]
  rw [show (2 : ℂ)⁻¹ * eqAsymTerm Complex.I (Complex.I ^ q) t = rp5GeneratingFn q t by
    unfold eqAsymTerm rp5GeneratingFn; rw [Complex.inv_I, show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq, Complex.I_sq,
      show (-Complex.I - Complex.I) ^ 3 = 8 * Complex.I by linear_combination -8 * Complex.I * Complex.I_sq]; field_simp [h1t]; ring] at h1
  exact h1.congr_fun fun k => by rw [hterm k]; ring

theorem hasSum_l54_spectral_asymmetry (q : ℕ) (hq : q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 7) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => ((multL54 false q k : ℂ) - (multL54 true q k : ℂ)) * (t : ℂ) ^ k)
      (l54GeneratingFn (if q = 1 ∨ q = 3 then -1 else 1) (if q = 1 ∨ q = 5 then -1 else 1) t) := by
  have hodd : Odd q := by rcases hq with rfl | rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩]
  have hu4 : (zeta8 ^ q) ^ 4 = -1 := by rw [← pow_mul, mul_comm, pow_mul, zeta8_pow_four]; exact hodd.neg_one_pow
  have hterm : ∀ k : ℕ, (multL54 false q k : ℂ) - (multL54 true q k : ℂ) = (4 : ℂ)⁻¹ * (
      (LinearMap.trace ℂ (harmSpinor false k) (harmAction false zeta8_ne_zero (zeta8 ^ q) k) - LinearMap.trace ℂ (harmSpinor true k) (harmAction true zeta8_ne_zero (zeta8 ^ q) k)) +
      (LinearMap.trace ℂ (harmSpinor false k) (harmAction false (pow_ne_zero 2 zeta8_ne_zero) ((zeta8 ^ q) ^ 2) k) - LinearMap.trace ℂ (harmSpinor true k) (harmAction true (pow_ne_zero 2 zeta8_ne_zero) ((zeta8 ^ q) ^ 2) k)) +
      (LinearMap.trace ℂ (harmSpinor false k) (harmAction false (pow_ne_zero 3 zeta8_ne_zero) ((zeta8 ^ q) ^ 3) k) - LinearMap.trace ℂ (harmSpinor true k) (harmAction true (pow_ne_zero 3 zeta8_ne_zero) ((zeta8 ^ q) ^ 3) k))) := fun k => by
    have h4 : ∀ s, harmAction s zeta8_ne_zero (zeta8 ^ q) k ^ 4 = 1 := fun s => by rw [harmAction_pow]; simp only [zeta8_pow_four, hu4]; exact harmAction_neg_one s k
    have hsum4 : ∀ f : ℕ → ℂ, ∑ j ∈ Finset.range 4, f j = f 0 + f 1 + f 2 + f 3 := fun _ => by simp [Finset.sum_range_succ]
    rw [multL54, multL54, finrank_invariant_eq_reynolds_trace (by omega) _ (h4 false), finrank_invariant_eq_reynolds_trace (by omega) _ (h4 true), hsum4, hsum4]
    simp only [pow_zero, pow_one, LinearMap.trace_one, finrank_harmSpinor, harmAction_pow]; ring
  have hsum := (((hasSum_equivariant_asymmetry norm_zeta8 (zeta8 ^ q) ht).add
    (hasSum_equivariant_asymmetry (by rw [norm_pow, norm_zeta8, one_pow] : ‖zeta8 ^ 2‖ = 1) ((zeta8 ^ q) ^ 2) ht)).add
    (hasSum_equivariant_asymmetry (by rw [norm_pow, norm_zeta8, one_pow] : ‖zeta8 ^ 3‖ = 1) ((zeta8 ^ q) ^ 3) ht)).mul_left (4 : ℂ)⁻¹
  have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := fun h0 => by have hre := congrArg Complex.re h0; simp at hre; linarith [(abs_lt.mp ht).1]
  have h1t2 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := fun h0 => by have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.one_re, Complex.zero_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre; nlinarith [sq_nonneg t]
  have hzinv : zeta8⁻¹ = -Complex.I * zeta8 := mul_left_cancel₀ zeta8_ne_zero <| by rw [mul_inv_cancel₀ zeta8_ne_zero, show zeta8 * (-Complex.I * zeta8) = -Complex.I * zeta8 ^ 2 by ring, zeta8_sq]; linear_combination Complex.I_sq
  have hz3 : zeta8 ^ 3 = Complex.I * zeta8 := by rw [pow_succ', zeta8_sq, mul_comm]
  have hz3inv : (zeta8 ^ 3)⁻¹ = -zeta8 := mul_left_cancel₀ (pow_ne_zero 3 zeta8_ne_zero) <| by rw [mul_inv_cancel₀ (pow_ne_zero 3 zeta8_ne_zero), mul_neg, ← pow_succ, zeta8_pow_four, neg_neg]
  have hc13 : (zeta8⁻¹ - zeta8) ^ 3 = (2 + 2 * Complex.I) * zeta8 := by
    rw [hzinv, show (-Complex.I * zeta8 - zeta8) ^ 3 = (-1 - Complex.I) ^ 3 * zeta8 ^ 3 by ring, hz3]
    have hi2 := Complex.I_sq; linear_combination (-3 * zeta8) * hi2 + (-3 * zeta8) * (by linear_combination Complex.I * hi2 : Complex.I ^ 3 = -Complex.I) + (-zeta8) * (by linear_combination (Complex.I ^ 2 - 1) * hi2 : Complex.I ^ 4 = 1)
  have hT13 : ∀ u : ℂ, eqAsymTerm zeta8 u t = (1 + (t : ℂ)) * (u * ((2 + 2 * Complex.I) * zeta8)) / (1 + (t : ℂ) ^ 2) ^ 3 ∧ eqAsymTerm (zeta8 ^ 3) u t = (1 + (t : ℂ)) * (u * ((2 + 2 * Complex.I) * zeta8)) / (1 + (t : ℂ) ^ 2) ^ 3 := fun _ =>
    ⟨by unfold eqAsymTerm; rw [hc13, hzinv, mul_pow, zeta8_sq, show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq, ← mul_pow]; congr 2; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq,
     by unfold eqAsymTerm; rw [show (zeta8 ^ 3)⁻¹ - zeta8 ^ 3 = zeta8⁻¹ - zeta8 by rw [hz3inv, hz3, hzinv]; ring, hc13, hz3inv, hz3, mul_pow, neg_sq, zeta8_sq, Complex.I_sq, ← mul_pow]; congr 2; linear_combination -(t : ℂ) ^ 2 * Complex.I_sq⟩
  have hT2 : eqAsymTerm (zeta8 ^ 2) ((zeta8 ^ q) ^ 2) t = (1 + (t : ℂ)) * ((zeta8 ^ q) ^ 2 * (8 * Complex.I)) / (1 + (t : ℂ)) ^ 6 := by
    unfold eqAsymTerm; rw [zeta8_sq, Complex.inv_I, show (-Complex.I - Complex.I) ^ 3 = 8 * Complex.I by linear_combination -8 * Complex.I * Complex.I_sq, show (-Complex.I) ^ 2 = -1 by linear_combination Complex.I_sq, Complex.I_sq]; ring
  have hnum : zeta8 ^ q * ((2 + 2 * Complex.I) * zeta8) + (zeta8 ^ q) ^ 3 * ((2 + 2 * Complex.I) * zeta8) = (if q = 1 ∨ q = 3 then (-4 : ℂ) else 4) ∧ (zeta8 ^ q) ^ 2 * (8 * Complex.I) = (if q = 1 ∨ q = 5 then (-8 : ℂ) else 8) := by
    rcases hodd with ⟨r, rfl⟩; have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    have hpow : ∀ m, zeta8 ^ (2 * m) = Complex.I ^ m := fun _ => by rw [pow_mul, zeta8_sq]
    rw [show zeta8 ^ (2 * r + 1) * ((2 + 2 * Complex.I) * zeta8) + (zeta8 ^ (2 * r + 1)) ^ 3 * ((2 + 2 * Complex.I) * zeta8) = (2 + 2 * Complex.I) * (Complex.I ^ (r + 1) + Complex.I ^ (3 * r + 2)) by rw [← hpow, ← hpow]; ring,
      show (zeta8 ^ (2 * r + 1)) ^ 2 * (8 * Complex.I) = Complex.I ^ (2 * r + 1) * (8 * Complex.I) by rw [← pow_mul, mul_comm (2 * r + 1), pow_mul, zeta8_sq]]
    rcases hr with rfl | rfl | rfl | rfl <;> constructor <;> (apply Complex.ext <;> simp [pow_succ, pow_zero] <;> norm_num)
  rw [show (4 : ℂ)⁻¹ * (eqAsymTerm zeta8 (zeta8 ^ q) t + eqAsymTerm (zeta8 ^ 2) ((zeta8 ^ q) ^ 2) t + eqAsymTerm (zeta8 ^ 3) ((zeta8 ^ q) ^ 3) t) =
      l54GeneratingFn (if q = 1 ∨ q = 3 then -1 else 1) (if q = 1 ∨ q = 5 then -1 else 1) t by
    rw [(hT13 _).1, hT2, (hT13 _).2,
      show (4 : ℂ)⁻¹ * ((1 + (t : ℂ)) * (zeta8 ^ q * ((2 + 2 * Complex.I) * zeta8)) / (1 + (t : ℂ) ^ 2) ^ 3 + (1 + (t : ℂ)) * ((zeta8 ^ q) ^ 2 * (8 * Complex.I)) / (1 + (t : ℂ)) ^ 6 +
          (1 + (t : ℂ)) * ((zeta8 ^ q) ^ 3 * ((2 + 2 * Complex.I) * zeta8)) / (1 + (t : ℂ) ^ 2) ^ 3) =
        (4 : ℂ)⁻¹ * ((1 + (t : ℂ)) * (zeta8 ^ q * ((2 + 2 * Complex.I) * zeta8) + (zeta8 ^ q) ^ 3 * ((2 + 2 * Complex.I) * zeta8)) / (1 + (t : ℂ) ^ 2) ^ 3 + (1 + (t : ℂ)) * ((zeta8 ^ q) ^ 2 * (8 * Complex.I)) / (1 + (t : ℂ)) ^ 6) by ring, hnum.1, hnum.2]
    unfold l54GeneratingFn; split_ifs <;> (field_simp [h1t, h1t2]; ring)] at hsum
  exact hsum.congr_fun fun k => by rw [hterm k]; ring

theorem rp5_eta_abel_limits : Tendsto (rp5GeneratingFn 1) (𝓝[<] (1 : ℝ)) (𝓝 (-(1 / 8 : ℂ))) ∧ Tendsto (rp5GeneratingFn 3) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 8 : ℂ)) := by
  have hcont : ∀ q, ContinuousAt (rp5GeneratingFn q) (1 : ℝ) := fun q => ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow 5) (by norm_num))
  exact ⟨by rw [← show rp5GeneratingFn 1 1 = -(1 / 8 : ℂ) by simp only [rp5GeneratingFn, pow_one, Complex.I_mul_I, Complex.ofReal_one]; norm_num]; exact (hcont 1).tendsto.mono_left nhdsWithin_le_nhds,
         by rw [← show rp5GeneratingFn 3 1 = (1 / 8 : ℂ) by simp only [rp5GeneratingFn, Complex.ofReal_one]; rw [show Complex.I ^ 3 * Complex.I = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num]; exact (hcont 3).tendsto.mono_left nhdsWithin_le_nhds⟩

theorem l54_eta_abel_limits :
    Tendsto (l54GeneratingFn (-1) (-1)) (𝓝[<] (1 : ℝ)) (𝓝 (-(5 / 16 : ℂ))) ∧ Tendsto (l54GeneratingFn (-1) 1) (𝓝[<] (1 : ℝ)) (𝓝 (-(3 / 16 : ℂ))) ∧
    Tendsto (l54GeneratingFn 1 (-1)) (𝓝[<] (1 : ℝ)) (𝓝 (3 / 16 : ℂ)) ∧ Tendsto (l54GeneratingFn 1 1) (𝓝[<] (1 : ℝ)) (𝓝 (5 / 16 : ℂ)) := by
  have hlim : ∀ s1 s2 : ℂ, Tendsto (l54GeneratingFn s1 s2) (𝓝[<] (1 : ℝ)) (𝓝 (s1 * (1 / 4 : ℂ) + s2 * (1 / 16 : ℂ))) := fun s1 s2 => by
    have hcont : ContinuousAt (l54GeneratingFn s1 s2) (1 : ℝ) :=
      ContinuousAt.add (ContinuousAt.mul continuousAt_const (ContinuousAt.div (continuousAt_const.add Complex.continuous_ofReal.continuousAt) ((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.pow 2)).pow 3) (by norm_num)))
        (ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow 5) (by norm_num)))
    rw [← show l54GeneratingFn s1 s2 1 = s1 * (1 / 4 : ℂ) + s2 * (1 / 16 : ℂ) by simp only [l54GeneratingFn, Complex.ofReal_one]; norm_num]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨by convert hlim (-1) (-1) using 2; norm_num, by convert hlim (-1) 1 using 2; norm_num, by convert hlim 1 (-1) using 2; norm_num, by convert hlim 1 1 using 2; norm_num⟩

/-! ### 5. First-Principles Wang–Wen–Witten `ℤ₁₆` Anomaly Theorem -/

def etaRP5 : ℚ := -(1 / 8 : ℚ)
def etaDaiFreedRP5 : ℚ := etaRP5 / 2
def wwwDaiFreedPhase (nFermions : ℕ) : ℚ := (nFermions : ℚ) * etaDaiFreedRP5
theorem etaDaiFreedRP5_eq : etaDaiFreedRP5 = -(1 / 16 : ℚ) := by unfold etaDaiFreedRP5 etaRP5; norm_num
theorem wwwDaiFreedPhase_int_iff (nFermions : ℕ) : (∃ k : ℤ, wwwDaiFreedPhase nFermions = (k : ℚ)) ↔ 16 ∣ nFermions := by
  unfold wwwDaiFreedPhase; rw [etaDaiFreedRP5_eq]; constructor
  · rintro ⟨k, hk⟩; have hz : (nFermions : ℤ) = -16 * k := by exact_mod_cast (show (nFermions : ℚ) = (-16 * k : ℤ) by push_cast; linarith)
    exact ⟨Int.natAbs (-k), by exact_mod_cast (show (nFermions : ℤ) = (16 * Int.natAbs (-k) : ℕ) by push_cast; rw [abs_of_nonneg (by omega)]; omega)⟩
  · rintro ⟨m, rfl⟩; exact ⟨-(m : ℤ), by push_cast; ring⟩
/-- The `Spin-ℤ₄` charge `X = 5(B - L) - 4Y` of every left-handed SM Weyl multiplet
(`Q_L, u_R^c, d_R^c, L_L, e_R^c`) and `ν_R^c` satisfies `X ≡ 1 (mod 4)`, and the five SM multiplets
total `3·2 + 3·1 + 3·1 + 1·2 + 1·1 = 15` Weyl fermions per generation, so each of the `15 nGen + nNuR`
fermions carries `ℤ₄` charge `q = 1` (`η_DF = -1/16`) on `ℝℙ⁵`. -/
def smXCharge (bMinusL Y : ℚ) : ℚ := 5 * bMinusL - 4 * Y
theorem sm_fermions_x_charge_mod4 :
    (smXCharge (1 / 3) (1 / 6) = (1 : ℤ) ∧ (1 : ℤ) % 4 = 1) ∧
    (smXCharge (-1 / 3) (-2 / 3) = (1 : ℤ) ∧ (1 : ℤ) % 4 = 1) ∧
    (smXCharge (-1 / 3) (1 / 3) = (-3 : ℤ) ∧ (-3 : ℤ) % 4 = 1) ∧
    (smXCharge (-1) (-1 / 2) = (-3 : ℤ) ∧ (-3 : ℤ) % 4 = 1) ∧
    (smXCharge 1 1 = (1 : ℤ) ∧ (1 : ℤ) % 4 = 1) ∧
    (smXCharge 1 0 = (5 : ℤ) ∧ (5 : ℤ) % 4 = 1) ∧
    (3 * 2 + 3 * 1 + 3 * 1 + 1 * 2 + 1 * 1 = 15) := by unfold smXCharge; norm_num
theorem www_z16_from_dirac_spectrum (nGen nNuR : ℕ) : (∃ k : ℤ, wwwDaiFreedPhase (15 * nGen + nNuR) = (k : ℚ)) ↔ 16 ∣ (15 * nGen + nNuR) := wwwDaiFreedPhase_int_iff (15 * nGen + nNuR)
theorem www_z16_modeq_from_dirac_spectrum (nGen nNuR : ℕ) : (∃ k : ℤ, wwwDaiFreedPhase (15 * nGen + nNuR) = (k : ℚ)) ↔ nNuR ≡ nGen [MOD 16] := by
  rw [www_z16_from_dirac_spectrum]; unfold Nat.ModEq; exact ⟨fun ⟨m, hm⟩ => by omega, fun h => Nat.dvd_of_mod_eq_zero (by omega)⟩
theorem www_z16_matches_encoded_index (nGen nNuR : ℕ) : (∃ k : ℤ, wwwDaiFreedPhase (15 * nGen + nNuR) = (k : ℚ)) ↔ wwwZ16Index nGen nNuR 0 = 0 := by
  rw [www_z16_modeq_from_dirac_spectrum]; simpa using (www_z16_anomaly_cancellation nGen nNuR 0).symm
theorem rp5_dai_freed_order_sixteen_lower_bound (m : ℕ) (hm1 : 1 ≤ m) (hm16 : m < 16) : ¬ ∃ k : ℤ, wwwDaiFreedPhase m = (k : ℚ) := by
  rw [wwwDaiFreedPhase_int_iff]; intro ⟨r, hr⟩; rcases r with _ | r <;> omega
theorem www_dirac_sanity_checks :
    (¬ ∃ k : ℤ, wwwDaiFreedPhase (15 * 1 + 0) = (k : ℚ)) ∧ (∃ k : ℤ, wwwDaiFreedPhase (15 * 1 + 1) = (k : ℚ)) ∧
    (¬ ∃ k : ℤ, wwwDaiFreedPhase (15 * 3 + 0) = (k : ℚ)) ∧ (¬ ∃ k : ℤ, wwwDaiFreedPhase (15 * 3 + 1) = (k : ℚ)) ∧
    (∃ k : ℤ, wwwDaiFreedPhase (15 * 3 + 3) = (k : ℚ)) := by simp only [www_z16_modeq_from_dirac_spectrum]; decide

theorem lens_space_dirac_eta_z16_master :
    (∀ μ ν, gamma6 μ * gamma6 ν + gamma6 ν * gamma6 μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix Fock3 Fock3 ℂ)) ∧
    (Fintype.card (Chiral3 true) = 4 ∧ Fintype.card (Chiral3 false) = 4) ∧
    (∀ s k, Module.finrank ℂ (harmSpinor s k) = 4 * Nat.choose (k + 4) 4) ∧
    Tendsto (rp5GeneratingFn 1) (𝓝[<] (1 : ℝ)) (𝓝 ((etaRP5 : ℚ) : ℂ)) ∧ etaDaiFreedRP5 = -(1 / 16 : ℚ) ∧
    (Tendsto (l54GeneratingFn (-1) (-1)) (𝓝[<] (1 : ℝ)) (𝓝 (-(5 / 16 : ℂ))) ∧ Tendsto (l54GeneratingFn (-1) 1) (𝓝[<] (1 : ℝ)) (𝓝 (-(3 / 16 : ℂ))) ∧
     Tendsto (l54GeneratingFn 1 (-1)) (𝓝[<] (1 : ℝ)) (𝓝 (3 / 16 : ℂ)) ∧ Tendsto (l54GeneratingFn 1 1) (𝓝[<] (1 : ℝ)) (𝓝 (5 / 16 : ℂ))) ∧
    (∀ nGen nNuR, (∃ k : ℤ, wwwDaiFreedPhase (15 * nGen + nNuR) = (k : ℚ)) ↔ nNuR ≡ nGen [MOD 16]) ∧
    (¬ ∃ k : ℤ, wwwDaiFreedPhase (15 * 3 + 0) = (k : ℚ)) ∧ (∃ k : ℤ, wwwDaiFreedPhase (15 * 3 + 3) = (k : ℚ)) :=
  ⟨clifford_cl6_anticomm, ⟨chiral3_card true, chiral3_card false⟩, finrank_harmSpinor, by simpa [etaRP5] using rp5_eta_abel_limits.1,
    etaDaiFreedRP5_eq, l54_eta_abel_limits, www_z16_modeq_from_dirac_spectrum, www_dirac_sanity_checks.2.2.1, www_dirac_sanity_checks.2.2.2.2⟩
end
end EverythingIsALie.Topology