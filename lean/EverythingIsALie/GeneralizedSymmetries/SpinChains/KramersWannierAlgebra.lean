/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible

/-!
# Concrete Lattice Kramers–Wannier Operator Algebra on the Periodic Spin Chain

Constructs the periodic `L`-site spin-`1/2` Hilbert space `Hilb L := (ZMod L → ZMod 2) → ℂ`,
its computational-basis adjoint, local Pauli operators `Z_j` and `X_j`, global `ℤ₂` spin-flip
`η = ∏_j X_j`, lattice translation `T`, and the concrete Seiberg–Shao non-invertible
Kramers–Wannier duality operator `D` for every `L ≥ 1`:

- `D η = η D = D`, `D T = T D`, `D† = D T⁻¹`, `D† D = D D† = 1 + η`, `D² = (1 + η) T`;
- strict non-invertibility (`ker D ≠ ⊥`, `¬ IsUnit D`, explicit `ℤ₂`-odd kernel witness);
- exact realization of the abstract `TY(ℤ₂)` fusion ring (`tyFusionCoeff`) on the
  translation-invariant subspace `T ψ = ψ`.

Ising Hamiltonian duality, product-state obstructions, and explicit `L = 2, 3` eigenstates live in
`KramersWannierNonInvertible.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.KramersWannier

open EverythingIsALie.Gauge

/-! ### 1. Spin-Chain Hilbert Space, Character Orthogonality, and Adjoint -/

/-- Spin configurations `s : ZMod L → ZMod 2` on a periodic chain of length `L`. -/
abbrev Config (L : ℕ) := ZMod L → ZMod 2
/-- Quantum Hilbert space `(ℂ²)^⊗L` realized as complex-valued functions on `Config L`. -/
abbrev Hilb (L : ℕ) := Config L → ℂ
/-- Linear operators on `Hilb L`. Multiplication is composition; `1` is the identity. -/
abbrev Op (L : ℕ) := Module.End ℂ (Hilb L)

/-- Computational basis vector `|s⟩`. -/
def basisVec {L : ℕ} [DecidableEq (Config L)] (s : Config L) : Hilb L := Pi.single s (1 : ℂ)
/-- Single-site bit-flip configuration `e_j` with `1` at site `j` and `0` elsewhere. -/
def basisFlip {L : ℕ} (j : ZMod L) : Config L := Pi.single j (1 : ZMod 2)
/-- All-ones configuration `1 = (1, …, 1)` generating the global `ℤ₂` spin flip. -/
def allOnes (L : ℕ) : Config L := fun _ => (1 : ZMod 2)
/-- Parity sign `(-1)^b ∈ {1, -1} ⊂ ℂ` for `b : ZMod 2`. -/
def signZ2 (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

lemma op_ext {L : ℕ} {A B : Op L}
    (h : ∀ (ψ : Hilb L) (s : Config L), A ψ s = B ψ s) : A = B :=
  LinearMap.ext fun ψ => funext (h ψ)
lemma op_mul_neg {L : ℕ} (A B : Op L) : A * (-B) = -(A * B) :=
  op_ext fun ψ s => by simp [Module.End.mul_apply]
lemma op_neg_mul {L : ℕ} (A B : Op L) : (-A) * B = -(A * B) :=
  op_ext fun ψ s => by simp [Module.End.mul_apply]
lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination h : (2 : ℂ) * z = 0)).resolve_left (by norm_num)
lemma signZ2_zero : signZ2 0 = 1 := rfl
lemma signZ2_one : signZ2 1 = -1 := by simp [signZ2]
lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [signZ2, zmod2_add_self]
private lemma signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
private lemma star_signZ2 (a : ZMod 2) : star (signZ2 a) = signZ2 a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [signZ2]
lemma signZ2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZ2 (∑ i ∈ s, f i) = ∏ i ∈ s, signZ2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signZ2_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signZ2_add, ih]
private lemma config_add_self {L : ℕ} (s : Config L) : s + s = 0 :=
  funext fun j => zmod2_add_self (s j)
lemma config_add_cancel_right {L : ℕ} (a b : Config L) : a + b + b = a := by
  rw [add_assoc, config_add_self, add_zero]
lemma allOnes_ne_zero {L : ℕ} [NeZero L] : allOnes L ≠ 0 := fun h => by
  have h0 := congrFun h 0; simp [allOnes] at h0
lemma sqrt2_sq_C : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
lemma sqrt2_ne_zero_C : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)

/-- Character orthogonality on `(ℤ₂)^L`: `∑_s (-1)^{s · v} = 2^L` if `v = 0` and `0` otherwise. -/
theorem sum_signZ2_dot {L : ℕ} [NeZero L] (v : Config L) :
    (∑ s : Config L, signZ2 (∑ j : ZMod L, s j * v j)) = if v = 0 then (2 : ℂ) ^ L else 0 := by
  split_ifs with hv
  · subst hv; simp [signZ2_zero, Config, ZMod.card]
  · have hex : ∃ j₀ : ZMod L, v j₀ = 1 := by
      by_contra hall; push Not at hall; apply hv; funext j
      rcases zmod2_eq_zero_or_one (v j) with h0 | h1
      · exact h0
      · exact False.elim (hall j h1)
    rcases hex with ⟨j₀, hj₀⟩
    set S : ℂ := ∑ s : Config L, signZ2 (∑ j : ZMod L, s j * v j)
    refine complex_eq_zero_of_eq_neg ?_
    calc S = ∑ s : Config L, signZ2 (∑ j : ZMod L, (s + basisFlip j₀) j * v j) :=
          (Fintype.sum_equiv (Equiv.addRight (basisFlip j₀)) _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, -signZ2 (∑ j : ZMod L, s j * v j) :=
          Finset.sum_congr rfl fun s _ => by
            have hexp : (∑ j : ZMod L, (s + basisFlip j₀) j * v j) =
                (∑ j : ZMod L, s j * v j) + 1 := by
              simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; congr 1
              rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [basisFlip, Pi.single_eq_of_ne hj])
                (by simp)]; simp [basisFlip, hj₀]
            rw [hexp, signZ2_add, signZ2_one, mul_neg_one]
      _ = -S := by rw [Finset.sum_neg_distrib]

/-- Connectedness of `ZMod L`: zero discrete derivative implies constant (`0` or `allOnes L`). -/
theorem constant_of_adjacent_sum_zero {L : ℕ} [NeZero L] (w : Config L) :
    (∀ j : ZMod L, w j + w (j + 1) = 0) ↔ w = 0 ∨ w = allOnes L := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) j; exacts [by simp, zmod2_add_self 1]⟩
  have hstep : ∀ j : ZMod L, w (j + 1) = w j := fun j => by
    have hj := h j
    rcases zmod2_eq_zero_or_one (w j) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (w (j + 1)) with h2 | h2 <;> simp_all
  have hnat : ∀ n : ℕ, w (n : ZMod L) = w 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hstep, ih]
  have hall : ∀ j : ZMod L, w j = w 0 := fun j => by simpa [ZMod.natCast_zmod_val] using hnat j.val
  rcases zmod2_eq_zero_or_one (w 0) with h0 | h1
  · exact Or.inl (funext fun j => (hall j).trans h0)
  · exact Or.inr (funext fun j => (hall j).trans h1)

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_s star (ψ s) * φ s` on `Hilb L`. -/
def innerProd {L : ℕ} [NeZero L] (ψ φ : Hilb L) : ℂ := ∑ s : Config L, star (ψ s) * φ s
/-- Matrix entry `A_{s, s'} = (A |s'⟩)(s)` in the computational basis. -/
def matEntry {L : ℕ} [NeZero L] (A : Op L) (s s' : Config L) : ℂ := A (basisVec s') s

private lemma op_apply_eq_sum_matEntry {L : ℕ} [NeZero L] (A : Op L) (ψ : Hilb L) (s : Config L) :
    A ψ s = ∑ s' : Config L, matEntry A s s' * ψ s' := by
  have hexp : ψ = ∑ s' : Config L, ψ s' • basisVec s' := funext fun t => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_eq_of_ne (Ne.symm hb)]) (by simp)]
    simp
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matEntry, mul_comm]

/-- Hermitian adjoint `A†` of a linear operator `A` on `Hilb L`. -/
def adjoint {L : ℕ} [NeZero L] (A : Op L) : Op L where
  toFun ψ s := ∑ s' : Config L, star (matEntry A s' s) * ψ s'
  map_add' ψ φ := by funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact defining inner-product identity `⟨A ψ, φ⟩ = ⟨ψ, A† φ⟩`. -/
theorem innerProd_adjoint {L : ℕ} [NeZero L] (A : Op L) (ψ φ : Hilb L) :
    innerProd (A ψ) φ = innerProd ψ (adjoint A φ) := by
  unfold innerProd adjoint; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ s : Config L, star (A ψ s) * φ s
      = ∑ s : Config L, ∑ s' : Config L, star (matEntry A s s') * star (ψ s') * φ s :=
          Finset.sum_congr rfl fun s _ => by
            rw [op_apply_eq_sum_matEntry A ψ s, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']
    _ = ∑ s' : Config L, ∑ s : Config L, star (matEntry A s s') * star (ψ s') * φ s := Finset.sum_comm
    _ = ∑ s' : Config L, star (ψ s') * ∑ s : Config L, star (matEntry A s s') * φ s :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Uniqueness of the adjoint characterized by `⟨A ψ, φ⟩ = ⟨ψ, B φ⟩`. -/
theorem adjoint_eq_of_innerProd {L : ℕ} [NeZero L] {A B : Op L}
    (h : ∀ ψ φ : Hilb L, innerProd (A ψ) φ = innerProd ψ (B φ)) : adjoint A = B :=
  op_ext fun ψ s => by
    have heq := (innerProd_adjoint A (basisVec s) ψ).symm.trans (h (basisVec s) ψ)
    unfold innerProd basisVec at heq
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
        Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at heq
    simpa using heq

/-! ### 2. Local Pauli Operators, Global Spin-Flip `η`, and Lattice Translation `T` -/

/-- Local Pauli `Z_j` operator: `(Z_j ψ)(s) = (-1)^{s_j} ψ(s)`. -/
def pauliZ (L : ℕ) (j : ZMod L) : Op L where
  toFun ψ s := signZ2 (s j) * ψ s
  map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' c ψ := by funext s; simp; ring
/-- Local Pauli `X_j` operator: `(X_j ψ)(s) = ψ(s + e_j)`. -/
def pauliX (L : ℕ) (j : ZMod L) : Op L where
  toFun ψ s := ψ (s + basisFlip j); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Global `ℤ₂` spin-flip symmetry `η`: `(η ψ)(s) = ψ(s + 1)`. -/
def etaOp (L : ℕ) : Op L where
  toFun ψ s := ψ (s + allOnes L); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Lattice translation `T` by one site: `(T ψ)(s) = ψ(j ↦ s (j - 1))`. -/
def shiftOp (L : ℕ) : Op L where
  toFun ψ s := ψ (fun j => s (j - 1)); map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Inverse lattice translation `T⁻¹`: `(T⁻¹ ψ)(s) = ψ(j ↦ s (j + 1))`. -/
def shiftInvOp (L : ℕ) : Op L where
  toFun ψ s := ψ (fun j => s (j + 1)); map_add' _ _ := rfl; map_smul' _ _ := rfl

theorem pauliZ_sq (L : ℕ) (j : ZMod L) : pauliZ L j * pauliZ L j = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliZ, ← mul_assoc, signZ2_mul_self]
theorem pauliX_sq (L : ℕ) (j : ZMod L) : pauliX L j * pauliX L j = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliX, config_add_cancel_right]
theorem pauliZ_comm (L : ℕ) (j k : ZMod L) : pauliZ L j * pauliZ L k = pauliZ L k * pauliZ L j :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliZ]; ring
theorem pauliX_comm (L : ℕ) (j k : ZMod L) : pauliX L j * pauliX L k = pauliX L k * pauliX L j :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, pauliX, add_right_comm]
theorem pauliX_pauliZ_anticomm (L : ℕ) (j : ZMod L) :
    pauliX L j * pauliZ L j = -(pauliZ L j * pauliX L j) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, pauliX, pauliZ,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, basisFlip, Pi.single_eq_same, signZ2_add,
      signZ2_one]; ring
theorem pauliX_pauliZ_comm_of_ne {L : ℕ} {j k : ZMod L} (hjk : j ≠ k) :
    pauliX L j * pauliZ L k = pauliZ L k * pauliX L j :=
  op_ext fun ψ s => by
    simp [Module.End.mul_apply, pauliX, pauliZ, basisFlip, Pi.single_eq_of_ne (Ne.symm hjk)]
theorem adjoint_pauliZ {L : ℕ} [NeZero L] (j : ZMod L) : adjoint (pauliZ L j) = pauliZ L j :=
  adjoint_eq_of_innerProd fun ψ φ => Finset.sum_congr rfl fun s _ => by
    simp only [pauliZ, LinearMap.coe_mk, AddHom.coe_mk, star_mul', star_signZ2]; ring
theorem adjoint_pauliX {L : ℕ} [NeZero L] (j : ZMod L) : adjoint (pauliX L j) = pauliX L j :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ s : Config L, star (ψ (s + basisFlip j)) * φ s
        = ∑ s : Config L, star (ψ (s + basisFlip j + basisFlip j)) * φ (s + basisFlip j) :=
            (Fintype.sum_equiv (Equiv.addRight (basisFlip j)) _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, star (ψ s) * φ (s + basisFlip j) := by simp [config_add_cancel_right]

private lemma pauliX_pairwise_comm (L : ℕ) (S : Finset (ZMod L)) :
    (S : Set (ZMod L)).Pairwise (Function.onFun Commute (pauliX L)) :=
  fun j _ k _ _ => pauliX_comm L j k

/-- Global spin-flip equals the commuting product `∏_j X_j` over all sites `j ∈ ZMod L`. -/
theorem etaOp_eq_prod_pauliX (L : ℕ) [NeZero L] :
    etaOp L = Finset.univ.noncommProd (pauliX L) (pauliX_pairwise_comm L Finset.univ) := by
  have hsub : ∀ (S : Finset (ZMod L)) (ψ : Hilb L) (s : Config L),
      S.noncommProd (pauliX L) (pauliX_pairwise_comm L S) ψ s = ψ (s + ∑ j ∈ S, basisFlip j) :=
    fun S => by
      induction S using Finset.induction_on with
      | empty => intro ψ s; rw [Finset.noncommProd_empty]; simp
      | insert a S ha ih =>
        intro ψ s
        rw [Finset.noncommProd_insert_of_notMem S a (pauliX L) (pauliX_pairwise_comm L _) ha,
          Module.End.mul_apply]
        change (S.noncommProd (pauliX L) (pauliX_pairwise_comm L S) ψ) (s + basisFlip a) = _
        rw [ih ψ (s + basisFlip a), Finset.sum_insert ha, add_assoc]
  refine op_ext fun ψ s => ?_
  rw [hsub Finset.univ ψ s]; change ψ (s + allOnes L) = _; congr 1; funext k
  simp only [Pi.add_apply, allOnes, Finset.sum_apply, basisFlip]
  rw [Finset.sum_eq_single k (fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _) (by simp)]; simp

theorem etaOp_sq (L : ℕ) : etaOp L * etaOp L = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, etaOp, config_add_cancel_right]
theorem adjoint_etaOp (L : ℕ) [NeZero L] : adjoint (etaOp L) = etaOp L :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ s : Config L, star (ψ (s + allOnes L)) * φ s
        = ∑ s : Config L, star (ψ (s + allOnes L + allOnes L)) * φ (s + allOnes L) :=
            (Fintype.sum_equiv (Equiv.addRight (allOnes L)) _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, star (ψ s) * φ (s + allOnes L) := by simp [config_add_cancel_right]
theorem etaOp_mul_pauliX (L : ℕ) (j : ZMod L) : etaOp L * pauliX L j = pauliX L j * etaOp L :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, etaOp, pauliX, add_right_comm]
theorem etaOp_mul_pauliZ (L : ℕ) (j : ZMod L) : etaOp L * pauliZ L j = -(pauliZ L j * etaOp L) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.neg_apply, Pi.neg_apply, etaOp, pauliZ,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, allOnes, signZ2_add, signZ2_one]; ring

private def shiftConfigEquiv (L : ℕ) : Config L ≃ Config L where
  toFun s j := s (j - 1); invFun s j := s (j + 1)
  left_inv s := by funext j; simp
  right_inv s := by funext j; simp

theorem shiftOp_pow_apply (L n : ℕ) (ψ : Hilb L) (s : Config L) :
    (shiftOp L ^ n) ψ s = ψ (fun j => s (j - (n : ZMod L))) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shiftOp L ^ n) ψ (fun j => s (j - 1)) = _
    rw [ih]; congr 1; funext j; congr 1; push_cast; ring

theorem shiftOp_pow_L (L : ℕ) : shiftOp L ^ L = 1 :=
  op_ext fun ψ s => by rw [shiftOp_pow_apply]; simp
theorem adjoint_shiftOp (L : ℕ) [NeZero L] : adjoint (shiftOp L) = shiftInvOp L :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd
    calc ∑ s : Config L, star (ψ (fun j => s (j - 1))) * φ s
        = ∑ s : Config L, star (ψ (fun j => (shiftConfigEquiv L).symm s (j - 1))) *
            φ ((shiftConfigEquiv L).symm s) :=
            (Fintype.sum_equiv (shiftConfigEquiv L).symm _ _ (fun _ => rfl)).symm
      _ = ∑ s : Config L, star (ψ s) * φ (fun j => s (j + 1)) :=
            Finset.sum_congr rfl fun s _ => by simp [shiftConfigEquiv]
theorem adjoint_shiftOp_mul_shiftOp (L : ℕ) [NeZero L] : adjoint (shiftOp L) * shiftOp L = 1 := by
  rw [adjoint_shiftOp]; exact op_ext fun ψ s => by simp [Module.End.mul_apply, shiftInvOp, shiftOp]
theorem shiftOp_mul_adjoint_shiftOp (L : ℕ) [NeZero L] : shiftOp L * adjoint (shiftOp L) = 1 := by
  rw [adjoint_shiftOp]; exact op_ext fun ψ s => by simp [Module.End.mul_apply, shiftInvOp, shiftOp]
theorem shiftOp_mul_etaOp (L : ℕ) : shiftOp L * etaOp L = etaOp L * shiftOp L :=
  op_ext fun _ _ => rfl
theorem shiftOp_mul_pauliX (L : ℕ) (j : ZMod L) :
    shiftOp L * pauliX L j = pauliX L (j - 1) * shiftOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, shiftOp, pauliX, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; funext k; simp only [Pi.add_apply, basisFlip]
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (fun h => hk (sub_left_inj.mp h))]
theorem shiftOp_mul_pauliZ (L : ℕ) (j : ZMod L) :
    shiftOp L * pauliZ L j = pauliZ L (j - 1) * shiftOp L :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, shiftOp, pauliZ]

/-! ### 3. Concrete Non-Invertible Kramers–Wannier Operator `D` and `TY(ℤ₂)` Bridge -/

/-- Exact Seiberg–Shao domain-wall bilinear exponent `Φ(s, s') = ∑_j s_j (s'_j + s'_{j+1})`. -/
def kwPhase {L : ℕ} [NeZero L] (s s' : Config L) : ZMod 2 :=
  ∑ j : ZMod L, s j * (s' j + s' (j + 1))
/-- Normalization prefactor `2^{-L/2} = ((√2)^L)⁻¹` ensuring `D† D = 1 + η`. -/
noncomputable def kwNorm (L : ℕ) : ℂ := ((Real.sqrt 2 : ℂ) ^ L)⁻¹

lemma kwNorm_sq (L : ℕ) : kwNorm L * kwNorm L = ((2 : ℂ) ^ L)⁻¹ := by
  unfold kwNorm; rw [← mul_inv, ← mul_pow, sqrt2_sq_C]
private lemma star_kwNorm (L : ℕ) : star (kwNorm L) = kwNorm L := by unfold kwNorm; simp

/-- Concrete lattice Kramers–Wannier non-invertible operator `D` on `Hilb L`. -/
noncomputable def kwOp (L : ℕ) [NeZero L] : Op L where
  toFun ψ s := kwNorm L * ∑ s' : Config L, signZ2 (kwPhase s s') * ψ s'
  map_add' ψ φ := by funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma kwPhase_summation_by_parts {L : ℕ} [NeZero L] (s s' : Config L) :
    kwPhase s s' = ∑ j : ZMod L, s' j * (s j + s (j - 1)) := by
  calc kwPhase s s'
      = (∑ j : ZMod L, s j * s' j) + ∑ j : ZMod L, s j * s' (j + 1) := by
          unfold kwPhase; simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ j : ZMod L, s j * s' j) + ∑ k : ZMod L, s (k - 1) * s' k := by
          congr 1; exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => by simp
    _ = ∑ j : ZMod L, s' j * (s j + s (j - 1)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma kwPhase_transpose {L : ℕ} [NeZero L] (s u : Config L) :
    kwPhase s (fun j => u (j - 1)) = kwPhase u s := by
  rw [kwPhase_summation_by_parts]; unfold kwPhase
  exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun j => by
    simp only [Equiv.subRight_apply, sub_add_cancel]; ring
private lemma kwPhase_shift_both {L : ℕ} [NeZero L] (s s' : Config L) :
    kwPhase (fun j => s (j - 1)) (fun j => s' (j - 1)) = kwPhase s s' :=
  Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => by simp
private lemma zmod2_add_one_add_one (a b : ZMod 2) : (a + 1) + (b + 1) = a + b := by
  calc (a + 1) + (b + 1) = a + b + (1 + 1) := by ring
    _ = a + b := by rw [zmod2_add_self, add_zero]
private lemma kwPhase_add_allOnes_right {L : ℕ} [NeZero L] (s s' : Config L) :
    kwPhase s (s' + allOnes L) = kwPhase s s' :=
  Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, allOnes, zmod2_add_one_add_one]
private lemma kwPhase_add_allOnes_left {L : ℕ} [NeZero L] (s s' : Config L) :
    kwPhase (s + allOnes L) s' = kwPhase s s' := by
  rw [kwPhase_summation_by_parts, kwPhase_summation_by_parts]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply, allOnes, zmod2_add_one_add_one]

theorem kwOp_mul_etaOp (L : ℕ) [NeZero L] : kwOp L * etaOp L = kwOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOp, etaOp, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
    calc ∑ s' : Config L, signZ2 (kwPhase s s') * ψ (s' + allOnes L)
        = ∑ s' : Config L, signZ2 (kwPhase s (s' + allOnes L)) * ψ (s' + allOnes L) :=
            Finset.sum_congr rfl fun s' _ => by rw [kwPhase_add_allOnes_right]
      _ = ∑ u : Config L, signZ2 (kwPhase s u) * ψ u :=
            Fintype.sum_equiv (Equiv.addRight (allOnes L)) _ _ (fun _ => rfl)

theorem etaOp_mul_kwOp (L : ℕ) [NeZero L] : etaOp L * kwOp L = kwOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOp, etaOp, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
    exact Finset.sum_congr rfl fun s' _ => by rw [kwPhase_add_allOnes_left]

theorem kwOp_mul_shiftOp (L : ℕ) [NeZero L] : kwOp L * shiftOp L = shiftOp L * kwOp L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOp, shiftOp, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
    calc ∑ s' : Config L, signZ2 (kwPhase s s') * ψ (fun j => s' (j - 1))
        = ∑ s' : Config L, signZ2 (kwPhase (fun j => s (j - 1)) (fun j => s' (j - 1))) *
            ψ (fun j => s' (j - 1)) :=
            Finset.sum_congr rfl fun s' _ => by rw [kwPhase_shift_both]
      _ = ∑ u : Config L, signZ2 (kwPhase (fun j => s (j - 1)) u) * ψ u :=
            Fintype.sum_equiv (shiftConfigEquiv L) _ _ (fun _ => rfl)

theorem kwOp_mul_adjoint_shiftOp (L : ℕ) [NeZero L] :
    kwOp L * adjoint (shiftOp L) = adjoint (shiftOp L) * kwOp L := by
  calc kwOp L * adjoint (shiftOp L)
      = adjoint (shiftOp L) * (shiftOp L * kwOp L) * adjoint (shiftOp L) := by
          rw [← mul_assoc (adjoint (shiftOp L)), adjoint_shiftOp_mul_shiftOp, one_mul]
    _ = adjoint (shiftOp L) * (kwOp L * shiftOp L) * adjoint (shiftOp L) := by rw [kwOp_mul_shiftOp]
    _ = adjoint (shiftOp L) * kwOp L := by
          rw [mul_assoc, mul_assoc, shiftOp_mul_adjoint_shiftOp, mul_one]

/-- Exact adjoint formula `D† = D T⁻¹`. -/
theorem adjoint_kwOp (L : ℕ) [NeZero L] : adjoint (kwOp L) = kwOp L * adjoint (shiftOp L) := by
  rw [adjoint_shiftOp]; refine adjoint_eq_of_innerProd fun ψ φ => ?_
  unfold innerProd; simp only [Module.End.mul_apply, kwOp, shiftInvOp, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : ∑ s : Config L, star (kwNorm L * ∑ s' : Config L, signZ2 (kwPhase s s') * ψ s') * φ s =
      ∑ s' : Config L, star (ψ s') * (kwNorm L * ∑ s : Config L, signZ2 (kwPhase s s') * φ s) := by
    calc ∑ s : Config L, star (kwNorm L * ∑ s' : Config L, signZ2 (kwPhase s s') * ψ s') * φ s
        = ∑ s : Config L, ∑ s' : Config L, kwNorm L * signZ2 (kwPhase s s') * star (ψ s') * φ s :=
            Finset.sum_congr rfl fun s _ => by
              rw [star_mul', star_kwNorm, star_sum, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_signZ2]; ring
      _ = ∑ s' : Config L, ∑ s : Config L, kwNorm L * signZ2 (kwPhase s s') * star (ψ s') * φ s :=
            Finset.sum_comm
      _ = ∑ s' : Config L, star (ψ s') * (kwNorm L * ∑ s : Config L, signZ2 (kwPhase s s') * φ s) :=
            Finset.sum_congr rfl fun _ _ => by
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL]; refine Finset.sum_congr rfl fun s' _ => ?_; congr 2
  calc ∑ u : Config L, signZ2 (kwPhase u s') * φ u
      = ∑ u : Config L, signZ2 (kwPhase s' (fun j => u (j - 1))) * φ u :=
          Finset.sum_congr rfl fun u _ => by rw [kwPhase_transpose]
    _ = ∑ s : Config L, signZ2 (kwPhase s' s) * φ (fun j => s (j + 1)) :=
          Fintype.sum_equiv (shiftConfigEquiv L) _ _ fun _ => by simp [shiftConfigEquiv]

/-- Exact Hermitian square `D† D = 1 + η` for every `L ≥ 1`. -/
theorem adjoint_kwOp_mul_kwOp (L : ℕ) [NeZero L] : adjoint (kwOp L) * kwOp L = 1 + etaOp L :=
  op_ext fun ψ a => by
    have hadj : ∀ φ : Hilb L, adjoint (kwOp L) φ a =
        kwNorm L * ∑ s : Config L, signZ2 (kwPhase s a) * φ s := fun φ => by
      rw [adjoint_kwOp, adjoint_shiftOp]
      simp only [Module.End.mul_apply, kwOp, shiftInvOp, LinearMap.coe_mk, AddHom.coe_mk]; congr 1
      calc ∑ s : Config L, signZ2 (kwPhase a s) * φ (fun j => s (j + 1))
          = ∑ u : Config L, signZ2 (kwPhase a (fun j => u (j - 1))) * φ u :=
              Fintype.sum_equiv (shiftConfigEquiv L).symm _ _ fun _ => by simp [shiftConfigEquiv]
        _ = ∑ u : Config L, signZ2 (kwPhase u a) * φ u :=
              Finset.sum_congr rfl fun u _ => by rw [kwPhase_transpose]
    rw [Module.End.mul_apply, hadj (kwOp L ψ)]
    simp only [kwOp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Module.End.one_apply,
      Pi.add_apply, etaOp]
    have hrearr :
        kwNorm L * ∑ s : Config L, signZ2 (kwPhase s a) *
          (kwNorm L * ∑ b : Config L, signZ2 (kwPhase s b) * ψ b) =
        ((2 : ℂ) ^ L)⁻¹ * ∑ b : Config L,
          (∑ s : Config L, signZ2 (∑ j : ZMod L, s j * ((a + b) j + (a + b) (j + 1)))) * ψ b := by
      rw [← kwNorm_sq]
      calc kwNorm L * ∑ s : Config L, signZ2 (kwPhase s a) *
              (kwNorm L * ∑ b : Config L, signZ2 (kwPhase s b) * ψ b)
          = ∑ s : Config L, ∑ b : Config L,
              (kwNorm L * kwNorm L) * (signZ2 (kwPhase s a + kwPhase s b) * ψ b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by rw [signZ2_add]; ring
        _ = (kwNorm L * kwNorm L) * ∑ b : Config L, ∑ s : Config L,
              signZ2 (kwPhase s a + kwPhase s b) * ψ b := by
              rw [Finset.sum_comm, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        _ = (kwNorm L * kwNorm L) * ∑ b : Config L,
              (∑ s : Config L, signZ2 (∑ j : ZMod L, s j * ((a + b) j + (a + b) (j + 1)))) * ψ b := by
              congr 1; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_
              congr 2; unfold kwPhase; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
    rw [hrearr]
    have hchar : ∀ b : Config L,
        (∑ s : Config L, signZ2 (∑ j : ZMod L, s j * ((a + b) j + (a + b) (j + 1)))) =
          if b = a ∨ b = a + allOnes L then (2 : ℂ) ^ L else 0 := fun b => by
      rw [sum_signZ2_dot (fun j => (a + b) j + (a + b) (j + 1))]
      have hiff : (fun j : ZMod L => (a + b) j + (a + b) (j + 1)) = 0 ↔
          b = a ∨ b = a + allOnes L :=
        (by simp [funext_iff] : _ ↔ ∀ j, (a + b) j + (a + b) (j + 1) = 0).trans
          ((constant_of_adjacent_sum_zero (a + b)).trans
            ⟨fun h => h.imp (fun h0 => by simpa [← add_assoc, config_add_self] using congrArg (a + ·) h0)
               (fun h1 => by simpa [← add_assoc, config_add_self] using congrArg (a + ·) h1),
             by rintro (rfl | rfl)
                · exact Or.inl (config_add_self _)
                · exact Or.inr (by rw [← add_assoc, config_add_self, zero_add])⟩)
      rw [if_congr hiff rfl rfl]
    simp_rw [hchar]
    have hne : a ≠ a + allOnes L := fun h => allOnes_ne_zero
      (by simpa [← add_assoc, config_add_self] using (congrArg (a + ·) h).symm)
    rw [← Finset.sum_subset (Finset.subset_univ ({a, a + allOnes L} : Finset (Config L)))
      (fun b _ hb => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb; simp [hb.1, hb.2]),
      Finset.sum_pair hne]
    simp only [true_or, or_true, ite_true, ← mul_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero L (by norm_num : (2 : ℂ) ≠ 0)), one_mul]

/-- Exact normal-operator identity `D D† = 1 + η`. -/
theorem kwOp_mul_adjoint_kwOp (L : ℕ) [NeZero L] : kwOp L * adjoint (kwOp L) = 1 + etaOp L := by
  calc kwOp L * adjoint (kwOp L)
      = kwOp L * (adjoint (shiftOp L) * kwOp L) := by rw [adjoint_kwOp, kwOp_mul_adjoint_shiftOp]
    _ = adjoint (kwOp L) * kwOp L := by rw [← mul_assoc, ← adjoint_kwOp]
    _ = 1 + etaOp L := adjoint_kwOp_mul_kwOp L

/-- **Exact Seiberg–Shao Lattice Non-Invertible Fusion Rule:** `D² = (1 + η) T` for all `L ≥ 1`. -/
theorem kwOp_sq (L : ℕ) [NeZero L] : kwOp L * kwOp L = (1 + etaOp L) * shiftOp L := by
  calc kwOp L * kwOp L
      = (kwOp L * (kwOp L * adjoint (shiftOp L))) * shiftOp L := by
          rw [mul_assoc, mul_assoc, adjoint_shiftOp_mul_shiftOp, mul_one]
    _ = (1 + etaOp L) * shiftOp L := by rw [← adjoint_kwOp, kwOp_mul_adjoint_kwOp]

/-- `D` annihilates the entire `ℤ₂`-odd sector `η ψ = -ψ`. -/
theorem kwOp_eq_zero_of_eta_neg {L : ℕ} [NeZero L] {ψ : Hilb L} (hψ : etaOp L ψ = -ψ) :
    kwOp L ψ = 0 := funext fun s => complex_eq_zero_of_eq_neg (congrFun (by
  calc kwOp L ψ = (kwOp L * etaOp L) ψ := by rw [kwOp_mul_etaOp]
    _ = -kwOp L ψ := by change kwOp L (etaOp L ψ) = _; rw [hψ, map_neg]) s)

/-- Explicit nonzero `ℤ₂`-odd vector `|0⟩ - |1⟩ ∈ ker D`. -/
def oddVec (L : ℕ) [NeZero L] : Hilb L := basisVec 0 - basisVec (allOnes L)
theorem oddVec_ne_zero (L : ℕ) [NeZero L] : oddVec L ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp [oddVec, basisVec, Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := L)))] at h0
theorem etaOp_oddVec (L : ℕ) [NeZero L] : etaOp L (oddVec L) = -oddVec L := funext fun s => by
  simp only [etaOp, LinearMap.coe_mk, AddHom.coe_mk, oddVec, Pi.sub_apply, Pi.neg_apply, basisVec]
  by_cases hs0 : s = 0
  · subst hs0; simp [Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := L))),
      Pi.single_eq_of_ne (allOnes_ne_zero (L := L))]
  · by_cases hs1 : s = allOnes L
    · subst hs1; simp [config_add_self, Pi.single_eq_of_ne (allOnes_ne_zero (L := L)),
        Pi.single_eq_of_ne (Ne.symm (allOnes_ne_zero (L := L)))]
    · have h1' : s + allOnes L ≠ 0 := fun h => hs1
        (by simpa [config_add_cancel_right] using congrArg (· + allOnes L) h)
      have h2' : s + allOnes L ≠ allOnes L := fun h => hs0
        (by simpa [config_add_cancel_right, config_add_self] using congrArg (· + allOnes L) h)
      simp [Pi.single_eq_of_ne h1', Pi.single_eq_of_ne h2',
        Pi.single_eq_of_ne hs0, Pi.single_eq_of_ne hs1]
theorem kwOp_oddVec (L : ℕ) [NeZero L] : kwOp L (oddVec L) = 0 :=
  kwOp_eq_zero_of_eta_neg (etaOp_oddVec L)

/-- **Strict Non-Invertibility of `D`:** `ker D ≠ ⊥` and `¬ IsUnit D` for every `L ≥ 1`. -/
theorem kwOp_noninvertible (L : ℕ) [NeZero L] :
    LinearMap.ker (kwOp L) ≠ ⊥ ∧ ¬ IsUnit (kwOp L) := by
  refine ⟨fun hker => oddVec_ne_zero L ?_, fun ⟨u, hu⟩ => oddVec_ne_zero L ?_⟩
  · have hmem : oddVec L ∈ LinearMap.ker (kwOp L) := kwOp_oddVec L
    rw [hker] at hmem; exact hmem
  · have h1 : (↑u⁻¹ : Op L) * kwOp L = 1 := by rw [← hu]; exact Units.inv_mul u
    calc oddVec L = ((↑u⁻¹ : Op L) * kwOp L) (oddVec L) := by rw [h1]; rfl
      _ = 0 := by change (↑u⁻¹ : Op L) (kwOp L (oddVec L)) = _; rw [kwOp_oddVec, map_zero]

/-- On the translation-invariant sector `T ψ = ψ`, `D` satisfies `D² ψ = ψ + η ψ`. -/
theorem kwOp_sq_on_translation_invariant {L : ℕ} [NeZero L] {ψ : Hilb L}
    (hT : shiftOp L ψ = ψ) : kwOp L (kwOp L ψ) = ψ + etaOp L ψ := by
  change (kwOp L * kwOp L) ψ = _; rw [kwOp_sq, Module.End.mul_apply, hT]; rfl

/-- Concrete lattice representation of the abstract `TY(ℤ₂)` fusion-ring objects `{1, η, 𝒟}`. -/
noncomputable def tyZ2Rep (L : ℕ) [NeZero L] : TYObj (ZMod 2) → Op L
  | some 0 => 1 | some 1 => etaOp L | none => kwOp L

lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ j : ZMod 2, f j = f 0 + f 1 := Fin.sum_univ_two f

/-- Exact bridge from abstract `TY(ℤ₂)` fusion coefficients (`tyFusionCoeff`) to the concrete
lattice operators `{1, η, D}` on every translation-invariant state `T ψ = ψ`. -/
theorem tyZ2Rep_fusion_on_translation_invariant {L : ℕ} [NeZero L]
    (x y : TYObj (ZMod 2)) {ψ : Hilb L} (hT : shiftOp L ψ = ψ) :
    (tyZ2Rep L x * tyZ2Rep L y) ψ =
      ∑ z : TYObj (ZMod 2), (tyFusionCoeff x y z : ℂ) • tyZ2Rep L z ψ := by
  rw [Fintype.sum_option, sum_zmod2]
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [tyZ2Rep, tyFusionCoeff, Nat.cast_zero, zero_smul, Nat.cast_one, one_smul, zero_add]
      exact kwOp_sq_on_translation_invariant hT
    | some b =>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        simp [tyZ2Rep, tyFusionCoeff, kwOp_mul_etaOp]
  | some a =>
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> cases y with
    | none => simp [tyZ2Rep, tyFusionCoeff, etaOp_mul_kwOp]
    | some b =>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        simp [tyZ2Rep, tyFusionCoeff, etaOp_sq, zmod2_add_self]
end EverythingIsALie.GeneralizedSymmetries.KramersWannier
