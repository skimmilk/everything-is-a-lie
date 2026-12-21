/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.GeneralizedSymmetries.TwoGroupAnd2Rep.GeneralizedTwoGroupAndNonInvertible

/-!
# Concrete Lattice `ℤ_N` Kramers–Wannier Operator Algebra on the Periodic Clock Chain

Constructs the periodic `L`-site `N`-state quantum clock / Potts Hilbert space
`Hilb N L := (ZMod L → ZMod N) → ℂ`, its computational-basis adjoint, local clock and shift
operators `Z_j` (`siteZ`) and `X_j` (`siteX`), global `ℤ_N` symmetry `η = ∏_j X_j` (`etaOp`),
charge conjugation `C` (`chargeConjOp`), lattice translation `T` (`shiftOp`), and the concrete
non-invertible `ℤ_N` Kramers–Wannier duality operator `D_N` (`kwOpN`) for all `N, L ≥ 1`:

- `Z_j^N = X_j^N = 1`, `Z_j† Z_j = X_j† X_j = 1`, `X_j Z_j = ω_N Z_j X_j`, `[X_j, Z_k] = 0` (`j ≠ k`);
- `η = ∏_j X_j`, `η^N = 1`, `C² = 1`, `T^L = 1`;
- `D_N η = η D_N = D_N` (annihilating all `N - 1` nontrivial `ℤ_N`-charged sectors),
  `D_N T = T D_N`, `D_N C = C D_N`, `D_N† = D_N T⁻¹`,
  `D_N† D_N = D_N D_N† = ∑_{k : ZMod N} η^{k.val}`, `D_N² = (∑_{k : ZMod N} η^{k.val}) T`;
- strict non-invertibility (`ker D_N ≠ ⊥`, `¬ IsUnit D_N` for every `N ≥ 2`);
- exact realization of the abstract `TY(ℤ_N)` fusion ring (`tyFusionCoeff`) on translation-invariant
  states `T ψ = ψ`.

Clock / Potts Hamiltonian duality, universal product-state obstructions, and explicit 3-state
Potts (`N = 3, L = 2`) witnesses live in `ClockChainKramersWannierZN.lean`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.ClockChainKW

open EverythingIsALie.Gauge

/-! ### 1. `ℤ_N` Phase Arithmetic, Character Orthogonality, and Hilbert Space Adjoint -/

/-- Spin configurations `s : ZMod L → ZMod N` on a periodic `N`-state clock chain of length `L`. -/
abbrev Config (N L : ℕ) := ZMod L → ZMod N
/-- Quantum Hilbert space `(ℂ^N)^⊗L` realized as complex-valued functions on `Config N L`. -/
abbrev Hilb (N L : ℕ) := Config N L → ℂ
/-- Linear operators on `Hilb N L`. Multiplication is composition; `1` is the identity. -/
abbrev Op (N L : ℕ) := Module.End ℂ (Hilb N L)
/-- Primitive `N`-th root of unity `ω_N = exp(2π i / N)`. -/
noncomputable def omegaN (N : ℕ) : ℂ := zmodPhase N 1
/-- Computational basis vector `|s⟩`. -/
def basisVec {N L : ℕ} [DecidableEq (Config N L)] (s : Config N L) : Hilb N L := Pi.single s (1 : ℂ)
/-- Single-site unit shift `e_j` with `1 ∈ ZMod N` at site `j` and `0` elsewhere. -/
def basisStep {N L : ℕ} (j : ZMod L) : Config N L := Pi.single j (1 : ZMod N)
/-- Spatially constant configuration `(a, …, a)`. -/
def constCfg {N L : ℕ} (a : ZMod N) : Config N L := fun _ => a
/-- All-ones configuration `1 = (1, …, 1)` generating the global `ℤ_N` shift `η`. -/
def allOnes (N L : ℕ) : Config N L := constCfg (1 : ZMod N)

lemma op_ext {N L : ℕ} {A B : Op N L} (h : ∀ ψ s, A ψ s = B ψ s) : A = B := LinearMap.ext fun ψ => funext (h ψ)
lemma op_mul_neg {N L : ℕ} (A B : Op N L) : A * (-B) = -(A * B) := op_ext fun _ _ => by simp [Module.End.mul_apply]
lemma op_neg_mul {N L : ℕ} (A B : Op N L) : (-A) * B = -(A * B) := op_ext fun _ _ => by simp [Module.End.mul_apply]
lemma one_ne_zero_zmod {M : ℕ} (hM : 2 ≤ M) : (1 : ZMod M) ≠ 0 := have : Fact (1 < M) := ⟨by omega⟩; one_ne_zero
lemma sqrt_nat_sq_C (N : ℕ) : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
  exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
lemma sqrt_nat_ne_zero_C {N : ℕ} [NeZero N] : (Real.sqrt N : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
lemma phaseN_zero (N : ℕ) : zmodPhase N 0 = 1 := by simp [zmodPhase]
lemma phaseN_intCast {N : ℕ} [NeZero N] (z : ℤ) :
    zmodPhase N (z : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * ((z : ℂ) / (N : ℂ))) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases (by rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp :
      (N : ℤ) ∣ (z - (((z : ZMod N).val : ℕ) : ℤ))) with ⟨q, hq⟩
  have hqC : (z : ℂ) = (((z : ZMod N).val : ℕ) : ℂ) + (N : ℂ) * (q : ℂ) := by
    exact_mod_cast (by linarith : z = (((z : ZMod N).val : ℕ) : ℤ) + (N : ℤ) * q)
  have hdiff : 2 * Real.pi * Complex.I * ((z : ℂ) / (N : ℂ)) =
      2 * Real.pi * Complex.I * ((((z : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hqC]; field_simp [hN0]
  unfold zmodPhase; rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
lemma phaseN_add {N : ℕ} [NeZero N] (a b : ZMod N) : zmodPhase N (a + b) = zmodPhase N a * zmodPhase N b := by
  rw [show a + b = (((a.val : ℤ) + (b.val : ℤ) : ℤ) : ZMod N) by simp, phaseN_intCast]
  unfold zmodPhase; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma phaseN_sub {N : ℕ} [NeZero N] (a b : ZMod N) : zmodPhase N (a - b) = zmodPhase N a * zmodPhase N (-b) := by
  rw [sub_eq_add_neg, phaseN_add]
lemma phaseN_star {N : ℕ} [NeZero N] (a : ZMod N) : star (zmodPhase N a) = zmodPhase N (-a) := by
  rw [show -a = ((-(a.val : ℤ) : ℤ) : ZMod N) by simp, phaseN_intCast]
  unfold zmodPhase; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]; push_cast; ring
lemma phaseN_mul_neg {N : ℕ} [NeZero N] (a : ZMod N) : zmodPhase N a * zmodPhase N (-a) = 1 := by
  rw [← phaseN_add, add_neg_cancel, phaseN_zero]
lemma phaseN_nsmul {N : ℕ} [NeZero N] (n : ℕ) (a : ZMod N) : zmodPhase N (n • a) = zmodPhase N a ^ n := by
  induction n with | zero => simp [phaseN_zero] | succ n ih => rw [succ_nsmul, phaseN_add, ih, pow_succ]
lemma phaseN_pow_N {N : ℕ} [NeZero N] (a : ZMod N) : zmodPhase N a ^ N = 1 := by
  rw [← phaseN_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, phaseN_zero]
lemma phaseN_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    zmodPhase N (∑ i ∈ s, f i) = ∏ i ∈ s, zmodPhase N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phaseN_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phaseN_add, ih]
lemma phaseN_eq_one_iff {N : ℕ} [NeZero N] (a : ZMod N) : zmodPhase N a = 1 ↔ a = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact phaseN_zero N⟩
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiv : ((a.val : ℂ) / (N : ℂ)) = (n : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hn)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hZ : (a.val : ℤ) = n * (N : ℤ) := by
    exact_mod_cast (by calc (a.val : ℂ) = ((a.val : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN0]
      _ = (n : ℂ) * (N : ℂ) := by rw [hdiv] : (a.val : ℂ) = (n : ℂ) * (N : ℂ))
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp ⟨n, by linarith⟩) (ZMod.val_lt a))
lemma omegaN_eq_exp (N : ℕ) [NeZero N] : omegaN N = Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) := by
  unfold omegaN; rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, phaseN_intCast]; congr 1; ring
lemma omegaN_isPrimitiveRoot (N : ℕ) [NeZero N] : IsPrimitiveRoot (omegaN N) N := by
  rw [omegaN_eq_exp]; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)
lemma exists_phaseN_of_pow_eq_one {N : ℕ} [NeZero N] {z : ℂ} (hz : z ^ N = 1) : ∃ k : ZMod N, z = zmodPhase N k := by
  rcases (omegaN_isPrimitiveRoot N).eq_pow_of_pow_eq_one hz with ⟨k, _, hk⟩
  exact ⟨(k : ZMod N), by rw [← hk, omegaN, ← phaseN_nsmul, nsmul_eq_mul, mul_one]⟩
lemma constCfg_injective {N L : ℕ} [NeZero L] : Function.Injective (constCfg (N := N) (L := L)) :=
  fun _ _ h => congrFun h 0

/-- Exact character orthogonality on `(ℤ_N)^L`: `∑_s ω^{s · v} = N^L` if `v = 0` and `0` otherwise. -/
theorem sum_phaseN_dot {N L : ℕ} [NeZero N] [NeZero L] (v : Config N L) :
    (∑ s : Config N L, zmodPhase N (∑ j : ZMod L, s j * v j)) = if v = 0 then (N : ℂ) ^ L else 0 := by
  split_ifs with hv
  · subst hv
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, phaseN_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Config, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  · rcases (by by_contra hall; push Not at hall; exact hv (funext hall) : ∃ j₀ : ZMod L, v j₀ ≠ 0) with ⟨j₀, hj₀⟩
    let f : Config N L → ℂ := fun s => zmodPhase N (∑ j : ZMod L, s j * v j)
    have hmul : (∑ s : Config N L, f s) = zmodPhase N (v j₀) * ∑ s : Config N L, f s := by
      calc ∑ s : Config N L, f s = ∑ s : Config N L, f (s + basisStep j₀) :=
              (Equiv.sum_comp (Equiv.addRight (basisStep j₀)) f).symm
        _ = ∑ s : Config N L, zmodPhase N (v j₀) * f s := Finset.sum_congr rfl fun s _ => by
              have hexp : (∑ j : ZMod L, (s + basisStep j₀ : Config N L) j * v j) =
                  v j₀ + ∑ j : ZMod L, s j * v j := by
                simp_rw [Pi.add_apply, add_mul, Finset.sum_add_distrib]; rw [add_comm]; congr 1
                rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [basisStep, Pi.single_eq_of_ne hj]) (by simp)]
                simp [basisStep]
              exact (by dsimp only [f]; rw [hexp, phaseN_add] : f (s + basisStep j₀) = zmodPhase N (v j₀) * f s)
        _ = zmodPhase N (v j₀) * ∑ s : Config N L, f s := (Finset.mul_sum ..).symm
    exact (mul_eq_zero.mp (by linear_combination hmul : (1 - zmodPhase N (v j₀)) * ∑ s : Config N L, f s = 0)).resolve_left
      (sub_ne_zero.mpr (Ne.symm (mt (phaseN_eq_one_iff (v j₀)).mp hj₀)))

/-- Connectedness of `ZMod L`: zero discrete derivative implies spatially constant `constCfg a`. -/
theorem constant_of_adjacent_sub_zero {N L : ℕ} [NeZero L] (w : Config N L) :
    (∀ j : ZMod L, w (j + 1) - w j = 0) ↔ ∃ a : ZMod N, w = constCfg a := by
  refine ⟨fun h => ⟨w 0, ?_⟩, fun ⟨a, ha⟩ j => by simp [ha, constCfg]⟩
  have hnat : ∀ n : ℕ, w (n : ZMod L) = w 0 := fun n => by
    induction n with | zero => simp | succ n ih => rw [Nat.cast_succ, sub_eq_zero.mp (h _), ih]
  exact funext fun j => by simpa [ZMod.natCast_zmod_val, constCfg] using hnat j.val

/-- Standard Hermitian inner product `⟨ψ, φ⟩ = ∑_s star (ψ s) * φ s` on `Hilb N L`. -/
def innerProd {N L : ℕ} [NeZero N] [NeZero L] (ψ φ : Hilb N L) : ℂ := ∑ s : Config N L, star (ψ s) * φ s
/-- Matrix entry `A_{s, s'} = (A |s'⟩)(s)` in the computational basis. -/
def matEntry {N L : ℕ} [NeZero N] [NeZero L] (A : Op N L) (s s' : Config N L) : ℂ := A (basisVec s') s

private lemma op_apply_eq_sum_matEntry {N L : ℕ} [NeZero N] [NeZero L] (A : Op N L) (ψ : Hilb N L) (s : Config N L) :
    A ψ s = ∑ s' : Config N L, matEntry A s s' * ψ s' := by
  have hexp : ψ = ∑ s' : Config N L, ψ s' • basisVec s' := funext fun t => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [Pi.single_eq_of_ne (Ne.symm hb)]) (by simp)]; simp
  conv_lhs => rw [hexp]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matEntry, mul_comm]

/-- Hermitian adjoint `A†` of a linear operator `A` on `Hilb N L`. -/
def adjoint {N L : ℕ} [NeZero N] [NeZero L] (A : Op N L) : Op N L where
  toFun ψ s := ∑ s' : Config N L, star (matEntry A s' s) * ψ s'
  map_add' ψ φ := by funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem innerProd_adjoint {N L : ℕ} [NeZero N] [NeZero L] (A : Op N L) (ψ φ : Hilb N L) :
    innerProd (A ψ) φ = innerProd ψ (adjoint A φ) := by
  unfold innerProd adjoint; simp only [LinearMap.coe_mk, AddHom.coe_mk]
  calc ∑ s : Config N L, star (A ψ s) * φ s
      = ∑ s : Config N L, ∑ s' : Config N L, star (matEntry A s s') * star (ψ s') * φ s :=
          Finset.sum_congr rfl fun s _ => by
            rw [op_apply_eq_sum_matEntry A ψ s, star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by rw [star_mul']
    _ = ∑ s' : Config N L, ∑ s : Config N L, star (matEntry A s s') * star (ψ s') * φ s := Finset.sum_comm
    _ = ∑ s' : Config N L, star (ψ s') * ∑ s : Config N L, star (matEntry A s s') * φ s :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem adjoint_eq_of_innerProd {N L : ℕ} [NeZero N] [NeZero L] {A B : Op N L}
    (h : ∀ ψ φ : Hilb N L, innerProd (A ψ) φ = innerProd ψ (B φ)) : adjoint A = B :=
  op_ext fun ψ s => by
    have heq := (innerProd_adjoint A (basisVec s) ψ).symm.trans (h (basisVec s) ψ)
    unfold innerProd basisVec at heq
    rw [Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp),
        Finset.sum_eq_single s (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)] at heq
    simpa using heq

/-! ### 2. `ℤ_N` Clock/Shift Operators, Global Symmetry `η`, Charge Conjugation `C`, and Shift `T` -/

private def permOp {N L : ℕ} (e : Config N L ≃ Config N L) : Op N L where
  toFun ψ s := ψ (e s); map_add' _ _ := rfl; map_smul' _ _ := rfl
private lemma adjoint_permOp {N L : ℕ} [NeZero N] [NeZero L] (e : Config N L ≃ Config N L) :
    adjoint (permOp e) = permOp e.symm :=
  adjoint_eq_of_innerProd fun ψ φ => by
    unfold innerProd; simp only [permOp, LinearMap.coe_mk, AddHom.coe_mk]
    exact Fintype.sum_equiv e _ _ fun s => by simp
private lemma permOp_mul_adjoint {N L : ℕ} [NeZero N] [NeZero L] (e : Config N L ≃ Config N L) :
    permOp e * adjoint (permOp e) = 1 := by
  rw [adjoint_permOp]; exact op_ext fun ψ s => by simp [Module.End.mul_apply, permOp]
private lemma adjoint_mul_permOp {N L : ℕ} [NeZero N] [NeZero L] (e : Config N L ≃ Config N L) :
    adjoint (permOp e) * permOp e = 1 := by
  rw [adjoint_permOp]; exact op_ext fun ψ s => by simp [Module.End.mul_apply, permOp]
private def shiftConfigEquiv (N L : ℕ) : Config N L ≃ Config N L where
  toFun s j := s (j - 1); invFun s j := s (j + 1)
  left_inv s := by funext j; simp
  right_inv s := by funext j; simp

/-- Local `ℤ_N` clock operator `Z_j`: `(Z_j ψ)(s) = ω_N^{s_j} ψ(s)`. -/
noncomputable def siteZ (N L : ℕ) (j : ZMod L) : Op N L where
  toFun ψ s := zmodPhase N (s j) * ψ s
  map_add' ψ φ := by funext s; simp [mul_add]
  map_smul' c ψ := by funext s; simp; ring
/-- Local `ℤ_N` shift operator `X_j`: `(X_j ψ)(s) = ψ(s + e_j)`. -/
def siteX (N L : ℕ) (j : ZMod L) : Op N L := permOp (Equiv.addRight (basisStep j))
/-- Global `ℤ_N` symmetry `η = ∏_j X_j`: `(η ψ)(s) = ψ(s + 1)`. -/
def etaOp (N L : ℕ) : Op N L := permOp (Equiv.addRight (allOnes N L))
/-- Charge conjugation `C`: `(C ψ)(s) = ψ(-s)`. -/
def chargeConjOp (N L : ℕ) : Op N L := permOp (Equiv.neg (Config N L))
/-- Lattice translation `T` by one site: `(T ψ)(s) = ψ(j ↦ s (j - 1))`. -/
def shiftOp (N L : ℕ) : Op N L := permOp (shiftConfigEquiv N L)
/-- Inverse lattice translation `T⁻¹`: `(T⁻¹ ψ)(s) = ψ(j ↦ s (j + 1))`. -/
def shiftInvOp (N L : ℕ) : Op N L := permOp (shiftConfigEquiv N L).symm

theorem siteZ_pow_apply {N L : ℕ} [NeZero N] (j : ZMod L) (n : ℕ) (ψ : Hilb N L) (s : Config N L) :
    (siteZ N L j ^ n) ψ s = zmodPhase N (n • s j) * ψ s := by
  induction n with
  | zero => simp [phaseN_zero]
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; change zmodPhase N (s j) * (siteZ N L j ^ n) ψ s = _
                 rw [ih, ← mul_assoc, ← phaseN_add, succ_nsmul, add_comm]
theorem siteZ_pow_N (N L : ℕ) [NeZero N] (j : ZMod L) : siteZ N L j ^ N = 1 :=
  op_ext fun ψ s => by rw [siteZ_pow_apply, phaseN_nsmul, phaseN_pow_N, one_mul]; rfl
theorem siteX_pow_apply {N L : ℕ} (j : ZMod L) (n : ℕ) (ψ : Hilb N L) (s : Config N L) :
    (siteX N L j ^ n) ψ s = ψ (s + n • basisStep j) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; change (siteX N L j ^ n) ψ (s + basisStep j) = _
                 rw [ih, succ_nsmul, add_assoc, add_comm (n • basisStep j)]
theorem siteX_pow_N (N L : ℕ) [NeZero N] (j : ZMod L) : siteX N L j ^ N = 1 :=
  op_ext fun ψ s => by
    rw [siteX_pow_apply]; change ψ (s + N • basisStep j) = ψ s; congr 1; funext k; simp [Pi.add_apply, nsmul_eq_mul]

theorem adjoint_siteZ_apply {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) (ψ : Hilb N L) (s : Config N L) :
    adjoint (siteZ N L j) ψ s = zmodPhase N (-(s j)) * ψ s := by
  let B : Op N L := ⟨⟨fun φ t => zmodPhase N (-(t j)) * φ t, fun _ _ => funext fun _ => by simp [mul_add]⟩,
    fun _ _ => funext fun _ => by simp; ring⟩
  have hadj : adjoint (siteZ N L j) = B := adjoint_eq_of_innerProd fun φ χ =>
    Finset.sum_congr rfl fun t _ => by simp only [siteZ, B, LinearMap.coe_mk, AddHom.coe_mk, star_mul', phaseN_star]; ring
  rw [hadj]; rfl
theorem adjoint_siteX_apply {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) (ψ : Hilb N L) (s : Config N L) :
    adjoint (siteX N L j) ψ s = ψ (s - basisStep j) := by
  rw [siteX, adjoint_permOp]; exact congrArg ψ (sub_eq_add_neg s (basisStep j)).symm
theorem adjoint_siteZ_mul_siteZ {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    adjoint (siteZ N L j) * siteZ N L j = 1 :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, adjoint_siteZ_apply]; simp only [siteZ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, mul_comm (zmodPhase N (-(s j))), phaseN_mul_neg, one_mul]; rfl
theorem siteZ_mul_adjoint_siteZ {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    siteZ N L j * adjoint (siteZ N L j) = 1 :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply]; change zmodPhase N (s j) * adjoint (siteZ N L j) ψ s = _
    rw [adjoint_siteZ_apply, ← mul_assoc, phaseN_mul_neg, one_mul]; rfl
theorem adjoint_siteX_mul_siteX {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    adjoint (siteX N L j) * siteX N L j = 1 := adjoint_mul_permOp _
theorem siteX_mul_adjoint_siteX {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    siteX N L j * adjoint (siteX N L j) = 1 := permOp_mul_adjoint _
theorem siteX_apply {N L : ℕ} (j : ZMod L) (ψ : Hilb N L) (s : Config N L) :
    siteX N L j ψ s = ψ (s + basisStep j) := rfl
theorem etaOp_apply {N L : ℕ} (ψ : Hilb N L) (s : Config N L) :
    etaOp N L ψ s = ψ (s + allOnes N L) := rfl
theorem shiftOp_apply {N L : ℕ} (ψ : Hilb N L) (s : Config N L) :
    shiftOp N L ψ s = ψ (fun j => s (j - 1)) := rfl
theorem siteZ_comm (N L : ℕ) (j k : ZMod L) : siteZ N L j * siteZ N L k = siteZ N L k * siteZ N L j :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, siteZ]; ring
theorem siteX_comm (N L : ℕ) (j k : ZMod L) : siteX N L j * siteX N L k = siteX N L k * siteX N L j :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, siteX, permOp, add_right_comm]
/-- Clock–shift Weyl relation `X_j Z_j = ω_N Z_j X_j`. -/
theorem siteX_mul_siteZ {N L : ℕ} [NeZero N] (j : ZMod L) :
    siteX N L j * siteZ N L j = omegaN N • (siteZ N L j * siteX N L j) :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, siteX, permOp, siteZ,
      LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_addRight, Pi.add_apply, basisStep, Pi.single_eq_same,
      phaseN_add, omegaN]; ring
theorem siteX_mul_siteZ_of_ne {N L : ℕ} {j k : ZMod L} (hjk : j ≠ k) :
    siteX N L j * siteZ N L k = siteZ N L k * siteX N L j :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, siteX, permOp, siteZ, basisStep, Pi.single_eq_of_ne (Ne.symm hjk)]

private lemma siteX_pairwise_comm (N L : ℕ) (S : Finset (ZMod L)) :
    (S : Set (ZMod L)).Pairwise (Function.onFun Commute (siteX N L)) := fun j _ k _ _ => siteX_comm N L j k

/-- Global `ℤ_N` symmetry `η` equals the commuting product `∏_j X_j` over all sites `j ∈ ZMod L`. -/
theorem etaOp_eq_prod_siteX (N L : ℕ) [NeZero L] :
    etaOp N L = Finset.univ.noncommProd (siteX N L) (siteX_pairwise_comm N L Finset.univ) := by
  have hsub : ∀ (S : Finset (ZMod L)) (ψ : Hilb N L) (s : Config N L),
      S.noncommProd (siteX N L) (siteX_pairwise_comm N L S) ψ s = ψ (s + ∑ j ∈ S, basisStep j) := fun S => by
    induction S using Finset.induction_on with
    | empty => intro ψ s; rw [Finset.noncommProd_empty]; simp
    | insert a S ha ih =>
      intro ψ s; rw [Finset.noncommProd_insert_of_notMem S a (siteX N L) (siteX_pairwise_comm N L _) ha, Module.End.mul_apply]
      change (S.noncommProd (siteX N L) (siteX_pairwise_comm N L S) ψ) (s + basisStep a) = _
      rw [ih ψ (s + basisStep a), Finset.sum_insert ha, add_assoc]
  refine op_ext fun ψ s => ?_
  rw [hsub Finset.univ ψ s]; change ψ (s + allOnes N L) = _; congr 1; funext k
  simp only [Pi.add_apply, allOnes, constCfg, Finset.sum_apply, basisStep]
  rw [Finset.sum_eq_single k (fun j _ hj => Pi.single_eq_of_ne (Ne.symm hj) _) (by simp)]; simp

theorem etaOp_pow_apply (N L n : ℕ) (ψ : Hilb N L) (s : Config N L) :
    (etaOp N L ^ n) ψ s = ψ (s + constCfg (n : ZMod N)) := by
  induction n generalizing s with
  | zero => simp only [pow_zero, Module.End.one_apply, Nat.cast_zero]; congr 1; funext j; simp [constCfg]
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; change (etaOp N L ^ n) ψ (s + allOnes N L) = _
                 rw [ih]; congr 1; funext j; simp [allOnes, constCfg]; ring
theorem etaOp_pow_N (N L : ℕ) : etaOp N L ^ N = 1 :=
  op_ext fun ψ s => by rw [etaOp_pow_apply, ZMod.natCast_self]; change ψ (s + constCfg 0) = ψ s; congr 1; funext j; simp [constCfg]
theorem etaOp_pow_mul_pow {N L : ℕ} [NeZero N] (a b : ZMod N) :
    etaOp N L ^ a.val * etaOp N L ^ b.val = etaOp N L ^ (a + b).val :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, etaOp_pow_apply, etaOp_pow_apply, etaOp_pow_apply]
    congr 1; funext j; simp [constCfg, add_assoc]
theorem adjoint_etaOp_apply {N L : ℕ} [NeZero N] [NeZero L] (ψ : Hilb N L) (s : Config N L) :
    adjoint (etaOp N L) ψ s = ψ (s - allOnes N L) := by
  rw [etaOp, adjoint_permOp]; exact congrArg ψ (sub_eq_add_neg s (allOnes N L)).symm

theorem chargeConjOp_sq (N L : ℕ) : chargeConjOp N L * chargeConjOp N L = 1 :=
  op_ext fun ψ s => by simp [Module.End.mul_apply, chargeConjOp, permOp]
theorem adjoint_chargeConjOp (N L : ℕ) [NeZero N] [NeZero L] : adjoint (chargeConjOp N L) = chargeConjOp N L := by
  rw [chargeConjOp, adjoint_permOp]; rfl
theorem chargeConjOp_mul_siteZ {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    chargeConjOp N L * siteZ N L j = adjoint (siteZ N L j) * chargeConjOp N L :=
  op_ext fun ψ s => by rw [Module.End.mul_apply, Module.End.mul_apply, adjoint_siteZ_apply]; rfl
theorem chargeConjOp_mul_siteX {N L : ℕ} [NeZero N] [NeZero L] (j : ZMod L) :
    chargeConjOp N L * siteX N L j = adjoint (siteX N L j) * chargeConjOp N L :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, Module.End.mul_apply, adjoint_siteX_apply]
    change ψ (-s + basisStep j) = ψ (-(s - basisStep j)); congr 1; abel
theorem chargeConjOp_mul_etaOp (N L : ℕ) [NeZero N] [NeZero L] :
    chargeConjOp N L * etaOp N L = adjoint (etaOp N L) * chargeConjOp N L :=
  op_ext fun ψ s => by
    rw [Module.End.mul_apply, Module.End.mul_apply, adjoint_etaOp_apply]
    change ψ (-s + allOnes N L) = ψ (-(s - allOnes N L)); congr 1; abel

theorem shiftOp_pow_apply (N L n : ℕ) (ψ : Hilb N L) (s : Config N L) :
    (shiftOp N L ^ n) ψ s = ψ (fun j => s (j - (n : ZMod L))) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; change (shiftOp N L ^ n) ψ (fun j => s (j - 1)) = _
                 rw [ih]; congr 1; funext j; congr 1; push_cast; ring
theorem shiftOp_pow_L (N L : ℕ) : shiftOp N L ^ L = 1 := op_ext fun ψ s => by rw [shiftOp_pow_apply]; simp
theorem adjoint_shiftOp (N L : ℕ) [NeZero N] [NeZero L] : adjoint (shiftOp N L) = shiftInvOp N L :=
  adjoint_permOp (shiftConfigEquiv N L)
theorem adjoint_shiftOp_mul_shiftOp (N L : ℕ) [NeZero N] [NeZero L] :
    adjoint (shiftOp N L) * shiftOp N L = 1 := adjoint_mul_permOp _
theorem shiftOp_mul_adjoint_shiftOp (N L : ℕ) [NeZero N] [NeZero L] :
    shiftOp N L * adjoint (shiftOp N L) = 1 := permOp_mul_adjoint _
theorem shiftOp_mul_etaOp (N L : ℕ) : shiftOp N L * etaOp N L = etaOp N L * shiftOp N L := op_ext fun _ _ => rfl
theorem shiftOp_mul_chargeConjOp (N L : ℕ) :
    shiftOp N L * chargeConjOp N L = chargeConjOp N L * shiftOp N L := op_ext fun _ _ => rfl

/-! ### 3. Concrete Non-Invertible `ℤ_N` Kramers–Wannier Operator `D_N` and `TY(ℤ_N)` Bridge -/

/-- Exact `ℤ_N` domain-wall bilinear exponent `Φ_N(s, s') = ∑_j s_j (s'_{j+1} - s'_j)`. -/
def kwPhaseN {N L : ℕ} [NeZero L] (s s' : Config N L) : ZMod N := ∑ j : ZMod L, s j * (s' (j + 1) - s' j)
/-- Normalization prefactor `N^{-L/2} = ((√N)^L)⁻¹` ensuring `D_N† D_N = ∑_k η^k`. -/
noncomputable def kwNormN (N L : ℕ) : ℂ := ((Real.sqrt N : ℂ) ^ L)⁻¹
lemma kwNormN_sq (N L : ℕ) : kwNormN N L * kwNormN N L = ((N : ℂ) ^ L)⁻¹ := by
  unfold kwNormN; rw [← mul_inv, ← mul_pow, sqrt_nat_sq_C]
private lemma star_kwNormN (N L : ℕ) : star (kwNormN N L) = kwNormN N L := by unfold kwNormN; simp

/-- Concrete lattice non-invertible `ℤ_N` Kramers–Wannier operator `D_N` on `Hilb N L`. -/
noncomputable def kwOpN (N L : ℕ) [NeZero N] [NeZero L] : Op N L where
  toFun ψ s := kwNormN N L * ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ s'
  map_add' ψ φ := by funext s; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

lemma kwPhaseN_summation_by_parts {N L : ℕ} [NeZero L] (s s' : Config N L) :
    kwPhaseN s s' = ∑ j : ZMod L, s' j * (s (j - 1) - s j) := by
  calc kwPhaseN s s' = (∑ j : ZMod L, s j * s' (j + 1)) - ∑ j : ZMod L, s j * s' j := by
          unfold kwPhaseN; simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ k : ZMod L, s (k - 1) * s' k) - ∑ j : ZMod L, s j * s' j := by
          congr 1; exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => by simp
    _ = ∑ j : ZMod L, s' j * (s (j - 1) - s j) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma kwPhaseN_neg_transpose {N L : ℕ} [NeZero L] (s u : Config N L) :
    -kwPhaseN u s = kwPhaseN s (fun j => u (j - 1)) := by
  rw [kwPhaseN_summation_by_parts]; unfold kwPhaseN; rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by simp only [add_sub_cancel_right]; ring
private lemma kwPhaseN_shift_both {N L : ℕ} [NeZero L] (s s' : Config N L) :
    kwPhaseN (fun j => s (j - 1)) (fun j => s' (j - 1)) = kwPhaseN s s' :=
  Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ fun _ => by simp
private lemma kwPhaseN_add_const_right {N L : ℕ} [NeZero L] (s s' : Config N L) (a : ZMod N) :
    kwPhaseN s (s' + constCfg a) = kwPhaseN s s' :=
  Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply, constCfg, add_sub_add_right_eq_sub]
private lemma kwPhaseN_add_const_left {N L : ℕ} [NeZero L] (s s' : Config N L) (a : ZMod N) :
    kwPhaseN (s + constCfg a) s' = kwPhaseN s s' := by
  rw [kwPhaseN_summation_by_parts, kwPhaseN_summation_by_parts]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply, constCfg, add_sub_add_right_eq_sub]

theorem kwOpN_mul_etaOp (N L : ℕ) [NeZero N] [NeZero L] : kwOpN N L * etaOp N L = kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOpN, etaOp, permOp, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_addRight]; congr 1
    calc ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (s' + allOnes N L)
        = ∑ s' : Config N L, zmodPhase N (kwPhaseN s (s' + allOnes N L)) * ψ (s' + allOnes N L) :=
            Finset.sum_congr rfl fun _ _ => by rw [allOnes, kwPhaseN_add_const_right]
      _ = ∑ u : Config N L, zmodPhase N (kwPhaseN s u) * ψ u :=
            Equiv.sum_comp (Equiv.addRight (allOnes N L)) (fun u => zmodPhase N (kwPhaseN s u) * ψ u)
theorem etaOp_mul_kwOpN (N L : ℕ) [NeZero N] [NeZero L] : etaOp N L * kwOpN N L = kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOpN, etaOp, permOp, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_addRight]; congr 1
    exact Finset.sum_congr rfl fun _ _ => by rw [allOnes, kwPhaseN_add_const_left]
theorem kwOpN_mul_etaOp_pow (N L n : ℕ) [NeZero N] [NeZero L] : kwOpN N L * etaOp N L ^ n = kwOpN N L := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, ← mul_assoc, ih, kwOpN_mul_etaOp]
theorem etaOp_pow_mul_kwOpN (N L n : ℕ) [NeZero N] [NeZero L] : etaOp N L ^ n * kwOpN N L = kwOpN N L := by
  induction n with | zero => simp | succ n ih => rw [pow_succ', mul_assoc, ih, etaOp_mul_kwOpN]
theorem kwOpN_mul_shiftOp (N L : ℕ) [NeZero N] [NeZero L] : kwOpN N L * shiftOp N L = shiftOp N L * kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOpN, shiftOp, permOp, shiftConfigEquiv, Equiv.coe_fn_mk, LinearMap.coe_mk,
      AddHom.coe_mk]; congr 1
    calc ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (fun j => s' (j - 1))
        = ∑ s' : Config N L, zmodPhase N (kwPhaseN (fun j => s (j - 1)) (fun j => s' (j - 1))) *
            ψ (fun j => s' (j - 1)) := Finset.sum_congr rfl fun _ _ => by rw [kwPhaseN_shift_both]
      _ = ∑ u : Config N L, zmodPhase N (kwPhaseN (fun j => s (j - 1)) u) * ψ u :=
            Equiv.sum_comp (shiftConfigEquiv N L) (fun u => zmodPhase N (kwPhaseN (fun j => s (j - 1)) u) * ψ u)
theorem kwOpN_mul_adjoint_shiftOp (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * adjoint (shiftOp N L) = adjoint (shiftOp N L) * kwOpN N L := by
  calc kwOpN N L * adjoint (shiftOp N L)
      = adjoint (shiftOp N L) * (shiftOp N L * kwOpN N L) * adjoint (shiftOp N L) := by
          rw [← mul_assoc (adjoint (shiftOp N L)), adjoint_shiftOp_mul_shiftOp, one_mul]
    _ = adjoint (shiftOp N L) * (kwOpN N L * shiftOp N L) * adjoint (shiftOp N L) := by rw [kwOpN_mul_shiftOp]
    _ = adjoint (shiftOp N L) * kwOpN N L := by rw [mul_assoc, mul_assoc, shiftOp_mul_adjoint_shiftOp, mul_one]
theorem kwOpN_mul_chargeConjOp (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * chargeConjOp N L = chargeConjOp N L * kwOpN N L :=
  op_ext fun ψ s => by
    simp only [Module.End.mul_apply, kwOpN, chargeConjOp, permOp, Equiv.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    calc ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ (-s')
        = ∑ s' : Config N L, zmodPhase N (kwPhaseN (-s) (-s')) * ψ (-s') :=
            Finset.sum_congr rfl fun _ _ => by congr 2; unfold kwPhaseN; exact Finset.sum_congr rfl fun _ _ => by simp; ring
      _ = ∑ u : Config N L, zmodPhase N (kwPhaseN (-s) u) * ψ u :=
            Equiv.sum_comp (Equiv.neg (Config N L)) (fun u => zmodPhase N (kwPhaseN (-s) u) * ψ u)

/-- Exact adjoint formula `D_N† = D_N T⁻¹` (no charge conjugation twist). -/
theorem adjoint_kwOpN (N L : ℕ) [NeZero N] [NeZero L] :
    adjoint (kwOpN N L) = kwOpN N L * adjoint (shiftOp N L) := by
  rw [adjoint_shiftOp]; refine adjoint_eq_of_innerProd fun ψ φ => ?_
  unfold innerProd; simp only [Module.End.mul_apply, kwOpN, shiftInvOp, permOp, shiftConfigEquiv,
    Equiv.coe_fn_symm_mk, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : ∑ s : Config N L, star (kwNormN N L * ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ s') * φ s =
      ∑ s' : Config N L, star (ψ s') * (kwNormN N L * ∑ s : Config N L, zmodPhase N (-kwPhaseN s s') * φ s) := by
    calc ∑ s : Config N L, star (kwNormN N L * ∑ s' : Config N L, zmodPhase N (kwPhaseN s s') * ψ s') * φ s
        = ∑ s : Config N L, ∑ s' : Config N L, kwNormN N L * zmodPhase N (-kwPhaseN s s') * star (ψ s') * φ s :=
            Finset.sum_congr rfl fun _ _ => by
              rw [star_mul', star_kwNormN, star_sum, Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', phaseN_star]; ring
      _ = ∑ s' : Config N L, ∑ s : Config N L, kwNormN N L * zmodPhase N (-kwPhaseN s s') * star (ψ s') * φ s :=
            Finset.sum_comm
      _ = ∑ s' : Config N L, star (ψ s') * (kwNormN N L * ∑ s : Config N L, zmodPhase N (-kwPhaseN s s') * φ s) :=
            Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL]; refine Finset.sum_congr rfl fun s' _ => ?_; congr 2
  calc ∑ u : Config N L, zmodPhase N (-kwPhaseN u s') * φ u
      = ∑ u : Config N L, zmodPhase N (kwPhaseN s' (fun j => u (j - 1))) * φ u :=
          Finset.sum_congr rfl fun u _ => by rw [kwPhaseN_neg_transpose]
    _ = ∑ s : Config N L, zmodPhase N (kwPhaseN s' s) * φ (fun j => s (j + 1)) :=
          Fintype.sum_equiv (shiftConfigEquiv N L) _ _ fun _ => by simp [shiftConfigEquiv]

/-- Exact Hermitian square `D_N† D_N = ∑_{k : ZMod N} η^{k.val}` for all `N, L ≥ 1`. -/
theorem adjoint_kwOpN_mul_kwOpN (N L : ℕ) [NeZero N] [NeZero L] :
    adjoint (kwOpN N L) * kwOpN N L = ∑ k : ZMod N, etaOp N L ^ k.val :=
  op_ext fun ψ a => by
    have hadj : ∀ φ : Hilb N L, adjoint (kwOpN N L) φ a =
        kwNormN N L * ∑ s : Config N L, zmodPhase N (-kwPhaseN s a) * φ s := fun φ => by
      rw [adjoint_kwOpN, adjoint_shiftOp]
      simp only [Module.End.mul_apply, kwOpN, shiftInvOp, permOp, shiftConfigEquiv, Equiv.coe_fn_symm_mk,
        LinearMap.coe_mk, AddHom.coe_mk]; congr 1
      calc ∑ s : Config N L, zmodPhase N (kwPhaseN a s) * φ (fun j => s (j + 1))
          = ∑ u : Config N L, zmodPhase N (kwPhaseN a (fun j => u (j - 1))) * φ u :=
              Fintype.sum_equiv (shiftConfigEquiv N L).symm _ _ fun _ => by simp [shiftConfigEquiv]
        _ = ∑ u : Config N L, zmodPhase N (-kwPhaseN u a) * φ u :=
              Finset.sum_congr rfl fun u _ => by rw [kwPhaseN_neg_transpose]
    rw [Module.End.mul_apply, hadj (kwOpN N L ψ)]
    simp only [kwOpN, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Finset.sum_apply]
    have hrearr : kwNormN N L * ∑ s : Config N L, zmodPhase N (-kwPhaseN s a) *
          (kwNormN N L * ∑ b : Config N L, zmodPhase N (kwPhaseN s b) * ψ b) =
        ((N : ℂ) ^ L)⁻¹ * ∑ b : Config N L,
          (∑ s : Config N L, zmodPhase N (∑ j : ZMod L, s j * ((b - a) (j + 1) - (b - a) j))) * ψ b := by
      rw [← kwNormN_sq]
      calc kwNormN N L * ∑ s : Config N L, zmodPhase N (-kwPhaseN s a) *
              (kwNormN N L * ∑ b : Config N L, zmodPhase N (kwPhaseN s b) * ψ b)
          = ∑ s : Config N L, ∑ b : Config N L,
              (kwNormN N L * kwNormN N L) * (zmodPhase N (kwPhaseN s b - kwPhaseN s a) * ψ b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by rw [phaseN_sub]; ring
        _ = (kwNormN N L * kwNormN N L) * ∑ b : Config N L, ∑ s : Config N L,
              zmodPhase N (kwPhaseN s b - kwPhaseN s a) * ψ b := by
              rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
        _ = (kwNormN N L * kwNormN N L) * ∑ b : Config N L,
              (∑ s : Config N L, zmodPhase N (∑ j : ZMod L, s j * ((b - a) (j + 1) - (b - a) j))) * ψ b := by
              congr 1; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => ?_; congr 2; unfold kwPhaseN
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring
    rw [hrearr]
    have hchar : ∀ b : Config N L,
        (∑ s : Config N L, zmodPhase N (∑ j : ZMod L, s j * ((b - a) (j + 1) - (b - a) j))) =
          if ∃ k : ZMod N, b = a + constCfg k then (N : ℂ) ^ L else 0 := fun b => by
      rw [sum_phaseN_dot (fun j => (b - a) (j + 1) - (b - a) j)]
      have hiff : (fun j : ZMod L => (b - a) (j + 1) - (b - a) j) = 0 ↔ ∃ k : ZMod N, b = a + constCfg k :=
        (by simp [funext_iff] : _ ↔ ∀ j, (b - a) (j + 1) - (b - a) j = 0).trans
          ((constant_of_adjacent_sub_zero (b - a)).trans
            ⟨fun ⟨k, hk⟩ => ⟨k, eq_add_of_sub_eq' (by simpa [add_comm] using hk)⟩,
             fun ⟨k, hk⟩ => ⟨k, by rw [hk, add_sub_cancel_left]⟩⟩)
      rw [if_congr hiff rfl rfl]
    simp_rw [hchar]
    let img : Finset (Config N L) := Finset.univ.image (fun k : ZMod N => a + constCfg k)
    have hsub : (∑ b : Config N L, (if ∃ k : ZMod N, b = a + constCfg k then (N : ℂ) ^ L else 0) * ψ b) =
        ∑ b ∈ img, (N : ℂ) ^ L * ψ b := by
      rw [← Finset.sum_subset (Finset.subset_univ img) (fun b _ hb => by
        have hne : ¬ ∃ k : ZMod N, b = a + constCfg k := by
          rintro ⟨k, rfl⟩; exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        simp [hne])]
      exact Finset.sum_congr rfl fun b hb => by rcases Finset.mem_image.mp hb with ⟨k, _, rfl⟩; simp
    rw [hsub, ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero L (Nat.cast_ne_zero.mpr (NeZero.ne N))), one_mul,
      Finset.sum_image (fun k₁ _ k₂ _ h => constCfg_injective (add_left_cancel h))]
    exact Finset.sum_congr rfl fun k _ => by rw [etaOp_pow_apply, ZMod.natCast_zmod_val]

theorem kwOpN_mul_adjoint_kwOpN (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * adjoint (kwOpN N L) = ∑ k : ZMod N, etaOp N L ^ k.val := by
  calc kwOpN N L * adjoint (kwOpN N L)
      = kwOpN N L * (adjoint (shiftOp N L) * kwOpN N L) := by rw [adjoint_kwOpN, kwOpN_mul_adjoint_shiftOp]
    _ = adjoint (kwOpN N L) * kwOpN N L := by rw [← mul_assoc, ← adjoint_kwOpN]
    _ = ∑ k : ZMod N, etaOp N L ^ k.val := adjoint_kwOpN_mul_kwOpN N L

/-- **Exact Lattice `ℤ_N` Non-Invertible Fusion Rule:** `D_N² = (∑_k η^k) T` for all `N, L ≥ 1`. -/
theorem kwOpN_sq (N L : ℕ) [NeZero N] [NeZero L] :
    kwOpN N L * kwOpN N L = (∑ k : ZMod N, etaOp N L ^ k.val) * shiftOp N L := by
  calc kwOpN N L * kwOpN N L
      = (kwOpN N L * (kwOpN N L * adjoint (shiftOp N L))) * shiftOp N L := by
          rw [mul_assoc, mul_assoc, adjoint_shiftOp_mul_shiftOp, mul_one]
    _ = (∑ k : ZMod N, etaOp N L ^ k.val) * shiftOp N L := by rw [← adjoint_kwOpN, kwOpN_mul_adjoint_kwOpN]

/-- `D_N` annihilates every nontrivial `ℤ_N`-charged sector `η ψ = ω_N^q ψ` (`q ≠ 0`). -/
theorem kwOpN_eq_zero_of_eta_eig {N L : ℕ} [NeZero N] [NeZero L] {q : ZMod N} (hq : q ≠ 0)
    {ψ : Hilb N L} (hψ : etaOp N L ψ = zmodPhase N q • ψ) : kwOpN N L ψ = 0 := by
  have heq : kwOpN N L ψ = zmodPhase N q • kwOpN N L ψ := by
    calc kwOpN N L ψ = (kwOpN N L * etaOp N L) ψ := by rw [kwOpN_mul_etaOp]
      _ = zmodPhase N q • kwOpN N L ψ := by change kwOpN N L (etaOp N L ψ) = _; rw [hψ, map_smul]
  funext s
  have hs : kwOpN N L ψ s = zmodPhase N q * kwOpN N L ψ s := by simpa [Pi.smul_apply] using congrFun heq s
  exact (mul_eq_zero.mp (by linear_combination hs : (1 - zmodPhase N q) * kwOpN N L ψ s = 0)).resolve_left
    (sub_ne_zero.mpr (Ne.symm (mt (phaseN_eq_one_iff q).mp hq)))

/-- Explicit nonzero vector in the `ω_N^q`-charged sector of `η`. -/
noncomputable def chargedVec (N L : ℕ) [NeZero N] [NeZero L] (q : ZMod N) : Hilb N L :=
  ∑ a : ZMod N, zmodPhase N (a * q) • basisVec (constCfg a)

theorem chargedVec_ne_zero (N L : ℕ) [NeZero N] [NeZero L] (q : ZMod N) : chargedVec N L q ≠ 0 := fun h => by
  have h0 := congrFun h 0
  simp only [chargedVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single (0 : ZMod N) (fun a _ ha => by
    have hne : (0 : Config N L) ≠ constCfg a := fun heq => ha (constCfg_injective heq).symm
    rw [Pi.single_eq_of_ne hne, mul_zero]) (by simp)] at h0
  have hz : (0 : Config N L) = constCfg (0 : ZMod N) := rfl
  rw [hz, Pi.single_eq_same, zero_mul, phaseN_zero, mul_one] at h0; exact one_ne_zero h0

theorem etaOp_chargedVec (N L : ℕ) [NeZero N] [NeZero L] (q : ZMod N) :
    etaOp N L (chargedVec N L q) = zmodPhase N q • chargedVec N L q := by
  funext s
  simp only [etaOp, permOp, Equiv.coe_addRight, LinearMap.coe_mk, AddHom.coe_mk, chargedVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  let g : ZMod N → ℂ := fun a => zmodPhase N (a * q) * basisVec (constCfg a) (s + allOnes N L)
  calc ∑ a : ZMod N, g a = ∑ b : ZMod N, g (b + 1) := (Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) g).symm
    _ = ∑ b : ZMod N, zmodPhase N q * (zmodPhase N (b * q) * basisVec (constCfg b) s) :=
          Finset.sum_congr rfl fun b _ => by
            have hsing : basisVec (constCfg (b + 1)) (s + allOnes N L) = basisVec (constCfg b) s := by
              unfold basisVec; by_cases hs : s = constCfg b
              · subst hs; have h1 : constCfg b + allOnes N L = constCfg (b + 1) := funext fun _ => rfl
                rw [h1, Pi.single_eq_same, Pi.single_eq_same]
              · have hne : s + allOnes N L ≠ constCfg (b + 1) := fun heq => hs (funext fun j =>
                  add_right_cancel (congrFun heq j))
                rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hs]
            change zmodPhase N ((b + 1) * q) * basisVec (constCfg (b + 1)) (s + allOnes N L) = _
            rw [hsing, add_mul, one_mul, phaseN_add]; ring

/-- **Strict Non-Invertibility of `D_N`:** `ker D_N ≠ ⊥` and `¬ IsUnit D_N` for all `N ≥ 2, L ≥ 1`. -/
theorem kwOpN_noninvertible {N L : ℕ} (hN : 2 ≤ N) [NeZero N] [NeZero L] :
    LinearMap.ker (kwOpN N L) ≠ ⊥ ∧ ¬ IsUnit (kwOpN N L) := by
  have hker_w : kwOpN N L (chargedVec N L 1) = 0 :=
    kwOpN_eq_zero_of_eta_eig (one_ne_zero_zmod hN) (etaOp_chargedVec N L 1)
  refine ⟨fun hker => chargedVec_ne_zero N L 1 ?_, fun ⟨u, hu⟩ => chargedVec_ne_zero N L 1 ?_⟩
  · have hmem : chargedVec N L 1 ∈ LinearMap.ker (kwOpN N L) := hker_w; rw [hker] at hmem; exact hmem
  · have h1 : (↑u⁻¹ : Op N L) * kwOpN N L = 1 := by rw [← hu]; exact Units.inv_mul u
    calc chargedVec N L 1 = ((↑u⁻¹ : Op N L) * kwOpN N L) (chargedVec N L 1) := by rw [h1]; rfl
      _ = 0 := by change (↑u⁻¹ : Op N L) (kwOpN N L (chargedVec N L 1)) = _; rw [hker_w, map_zero]

/-- On translation-invariant states `T ψ = ψ`, `D_N² ψ = ∑_{a : ZMod N} η^{a.val} ψ`. -/
theorem kwOpN_sq_on_translation_invariant {N L : ℕ} [NeZero N] [NeZero L] {ψ : Hilb N L}
    (hT : shiftOp N L ψ = ψ) : kwOpN N L (kwOpN N L ψ) = ∑ a : ZMod N, (etaOp N L ^ a.val) ψ := by
  change (kwOpN N L * kwOpN N L) ψ = _; rw [kwOpN_sq, Module.End.mul_apply, hT, LinearMap.sum_apply]

/-- Concrete lattice representation of the abstract `TY(ℤ_N)` fusion-ring objects `{η^a, 𝒟}`. -/
noncomputable def tyZNRep (N L : ℕ) [NeZero N] [NeZero L] : TYObj (ZMod N) → Op N L
  | some a => etaOp N L ^ a.val | none => kwOpN N L

/-- Exact bridge from abstract `TY(ℤ_N)` fusion coefficients (`tyFusionCoeff`) to the concrete
lattice operators `{η^a, D_N}` on every translation-invariant state `T ψ = ψ`. -/
theorem tyZNRep_fusion_on_translation_invariant {N L : ℕ} [NeZero N] [NeZero L]
    (x y : TYObj (ZMod N)) {ψ : Hilb N L} (hT : shiftOp N L ψ = ψ) :
    (tyZNRep N L x * tyZNRep N L y) ψ =
      ∑ z : TYObj (ZMod N), (tyFusionCoeff x y z : ℂ) • tyZNRep N L z ψ := by
  rw [Fintype.sum_option]
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [tyZNRep, tyFusionCoeff, Nat.cast_zero, zero_smul, Nat.cast_one, one_smul, zero_add]
      exact kwOpN_sq_on_translation_invariant hT
    | some b => simp [tyZNRep, tyFusionCoeff, kwOpN_mul_etaOp_pow]
  | some a =>
    cases y with
    | none => simp [tyZNRep, tyFusionCoeff, etaOp_pow_mul_kwOpN]
    | some b =>
      simp only [tyZNRep, tyFusionCoeff, Nat.cast_zero, zero_smul, zero_add, etaOp_pow_mul_pow]
      rw [Finset.sum_eq_single (a + b) (fun c _ hc => by simp [Ne.symm hc]) (by simp)]; simp

end EverythingIsALie.GeneralizedSymmetries.ClockChainKW
