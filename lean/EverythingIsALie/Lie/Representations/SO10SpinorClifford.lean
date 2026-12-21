/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Explicit `SO(10)` Chiral Spinor Representation `16_F` via `Cl(5, 5)` Clifford Gamma Matrices

Constructs the 32-dimensional Dirac spinor representation and 16-dimensional chiral Weyl spinor
representation `16_+` of `so(5, 5; ℚ)` (split rational form of `so(10, ℂ)`) on the 5-bit fermionic
Fock space `Fock5 := Fin 5 → Bool` (`Fintype.card Fock5 = 32`).

- **Section 1:** Jordan–Wigner operators `fCreate`, `fAnnih` and exact CAR (`fCreate_anticomm`,
  `fAnnih_anticomm`, `fCreate_fAnnih_anticomm`).
- **Section 2:** Split-signature `Cl(5, 5)` gamma matrices (`clifford_cl55_anticomm`), `so(5, 5)`
  spin generators (`so55_spinGen_bracket`), chirality `Γ_*` (`chiralityOp_sq`,
  `chiralityOp_anticomm_gamma`, `chiralityOp_comm_spinGen`), and the restricted `16 × 16` chiral
  Weyl representation (`so55_spinGenWeyl16_bracket`).
- **Section 3:** Cartan subalgebra (`cartanSpin_eq_neg_spinGen`, `cartanSpin_diagonal`),
  `16_+ = 1_{-5} ⊕ 10_{-1} ⊕ 5̄_{+3}` branching (`posChiralityStates_card`,
  `so10_16_su5_branching_from_fock_hamming`), and cubic anomaly vanishing
  (`so10_16_cubic_anomaly_zero_from_clifford_weights`, `cartanWeyl16_cubic_trace_zero`).
-/

namespace EverythingIsALie.Lie.Representations
open scoped Matrix

/-! ### 1. 5-Bit Fermionic Fock Space, Jordan–Wigner Signs & CAR -/

/-- 5-mode fermionic Fock basis `Fock5 := Fin 5 → Bool` of dimension `2^5 = 32`. -/
abbrev Fock5 : Type := Fin 5 → Bool

theorem fock5_card : Fintype.card Fock5 = 32 := by simp [Fock5]

/-- Hamming weight (occupied mode count) and Jordan–Wigner phase count/sign on `Fock5`. -/
def hammingWeight (b : Fock5) : ℕ := (Finset.univ.filter (fun k : Fin 5 => b k = true)).card
def jwCount (j : Fin 5) (b : Fock5) : ℕ :=
  (Finset.univ.filter (fun k : Fin 5 => k < j ∧ b k = true)).card
def jwSign (j : Fin 5) (b : Fock5) : ℚ := (-1 : ℚ) ^ (jwCount j b)

private lemma update_update_cancel {b : Fock5} {k : Fin 5} {v w : Bool} (hb : b k = w) :
    Function.update (Function.update b k v) k w = b := by
  funext i; by_cases h : i = k
  · subst h; simp [hb]
  · simp [Function.update_of_ne h]

private lemma card_filter_update_true (P : Fin 5 → Prop) [DecidablePred P]
    {k : Fin 5} {b : Fock5} (hPk : P k) (hb : b k = false) :
    (Finset.univ.filter (fun i : Fin 5 => P i ∧ Function.update b k true i = true)).card =
      (Finset.univ.filter (fun i : Fin 5 => P i ∧ b i = true)).card + 1 := by
  have hset : Finset.univ.filter (fun i : Fin 5 => P i ∧ Function.update b k true i = true) =
      insert k (Finset.univ.filter (fun i : Fin 5 => P i ∧ b i = true)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : i = k
    · subst h; simp [hPk, hb]
    · simp [h]
  rw [hset, Finset.card_insert_of_notMem]; simp [hb]
private lemma hammingWeight_update_true {k : Fin 5} {b : Fock5} (hb : b k = false) :
    hammingWeight (Function.update b k true) = hammingWeight b + 1 := by
  simpa [hammingWeight] using card_filter_update_true (fun _ => True) trivial hb
private lemma jwSign_sq (j : Fin 5) (b : Fock5) : jwSign j b * jwSign j b = 1 := by
  unfold jwSign; rw [← mul_pow]; norm_num
private lemma jwSign_update_ge {j k : Fin 5} (hjk : j ≤ k) (b : Fock5) (v : Bool) :
    jwSign j (Function.update b k v) = jwSign j b := by
  unfold jwSign jwCount; congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hij, hi⟩ <;>
    exact ⟨hij, by simpa [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hij hjk))] using hi⟩
private lemma jwSign_update_true_lt {j k : Fin 5} (hkj : k < j) {b : Fock5} (hb : b k = false) :
    jwSign j (Function.update b k true) = -jwSign j b := by
  unfold jwSign jwCount; rw [card_filter_update_true (fun i => i < j) hkj hb, pow_succ]; ring
private lemma jwSign_update_false_lt {j k : Fin 5} (hkj : k < j) {b : Fock5} (hb : b k = true) :
    jwSign j (Function.update b k false) = -jwSign j b := by
  have h := jwSign_update_true_lt hkj (b := Function.update b k false) (by simp)
  rw [update_update_cancel hb] at h; linarith

/-- Unified Jordan–Wigner fermionic ladder operator (`target = true` creates, `false` annihilates). -/
private def fLadder (j : Fin 5) (target : Bool) : Matrix Fock5 Fock5 ℚ :=
  Matrix.of fun a b => if b j = !target ∧ a = Function.update b j target then jwSign j b else 0

/-- Fermionic creation operator `c_j†` and annihilation operator `c_j` on `Fock5 → ℚ`. -/
def fCreate (j : Fin 5) : Matrix Fock5 Fock5 ℚ := fLadder j true
def fAnnih (j : Fin 5) : Matrix Fock5 Fock5 ℚ := fLadder j false

theorem fAnnih_eq_transpose (j : Fin 5) : fAnnih j = (fCreate j)ᵀ := by
  ext a b; simp only [fAnnih, fCreate, fLadder, Bool.not_false, Bool.not_true,
    Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : b j = true ∧ a = Function.update b j false
  · rcases h1 with ⟨hbj, rfl⟩
    rw [if_pos ⟨hbj, rfl⟩, if_pos ⟨by simp, (update_update_cancel hbj).symm⟩,
      jwSign_update_ge le_rfl]
  · rw [if_neg h1, if_neg (fun ⟨haj, hb⟩ => h1 ⟨by simp [hb], by rw [hb, update_update_cancel haj]⟩)]

private lemma fLadder_mul_apply (j k : Fin 5) (u v : Bool) (a b : Fock5) :
    (fLadder j u * fLadder k v) a b =
      if b k = !v ∧ Function.update b k v j = !u ∧
          a = Function.update (Function.update b k v) j u then
        jwSign j (Function.update b k v) * jwSign k b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update b k v)]
  · simp only [fLadder, Matrix.of_apply]; split_ifs <;> simp_all
  · intro c _ hne; simp [fLadder, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **CAR (1/3):** `{c_j†, c_k†} = 0` for all `j, k : Fin 5`. -/
theorem fCreate_anticomm (j k : Fin 5) :
    fCreate j * fCreate k + fCreate k * fCreate j = 0 := by
  ext a b; simp only [fCreate, Matrix.add_apply, Matrix.zero_apply, fLadder_mul_apply, Bool.not_true]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp only [Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk),
      Function.update_comm (Ne.symm hjk) true true b]
    by_cases hc : b j = false ∧ b k = false ∧
        a = Function.update (Function.update b j true) k true
    · rcases hc with ⟨hbj, hbk, rfl⟩
      rw [if_pos ⟨hbk, hbj, rfl⟩, if_pos ⟨hbj, hbk, rfl⟩]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [jwSign_update_ge (le_of_lt hlt), jwSign_update_true_lt hlt hbj]; ring
      · rw [jwSign_update_true_lt hgt hbk, jwSign_update_ge (le_of_lt hgt)]; ring
    · rw [if_neg (fun ⟨h1, h2, h3⟩ => hc ⟨h2, h1, h3⟩), if_neg hc, add_zero]

/-- **CAR (2/3):** `{c_j, c_k} = 0` for all `j, k : Fin 5`. -/
theorem fAnnih_anticomm (j k : Fin 5) :
    fAnnih j * fAnnih k + fAnnih k * fAnnih j = 0 := by
  rw [fAnnih_eq_transpose, fAnnih_eq_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
    ← Matrix.transpose_add, add_comm, fCreate_anticomm, Matrix.transpose_zero]

private lemma fLadder_mul_opp_self (j : Fin 5) (u : Bool) :
    fLadder j u * fLadder j (!u) = Matrix.diagonal (fun b : Fock5 => if b j = u then (1 : ℚ) else 0) := by
  ext a b; rw [fLadder_mul_apply, Matrix.diagonal_apply, Bool.not_not]
  by_cases hbj : b j = u <;> by_cases hab : a = b
  · subst hab; simp [hbj, update_update_cancel hbj, jwSign_update_ge le_rfl, jwSign_sq]
  · simp [hbj, update_update_cancel hbj, hab]
  · simp [hbj, hab]
  · simp [hbj, hab]
theorem fCreate_mul_fAnnih_self (j : Fin 5) :
    fCreate j * fAnnih j = Matrix.diagonal (fun b : Fock5 => if b j = true then (1 : ℚ) else 0) :=
  fLadder_mul_opp_self j true
theorem fAnnih_mul_fCreate_self (j : Fin 5) :
    fAnnih j * fCreate j = Matrix.diagonal (fun b : Fock5 => if b j = false then (1 : ℚ) else 0) :=
  fLadder_mul_opp_self j false

/-- **CAR (3/3):** `{c_j†, c_k} = δ_{jk} I` for all `j, k : Fin 5`. -/
theorem fCreate_fAnnih_anticomm (j k : Fin 5) :
    fCreate j * fAnnih k + fAnnih k * fCreate j = if j = k then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk; rw [if_pos rfl, fCreate_mul_fAnnih_self, fAnnih_mul_fCreate_self]
    ext a b; by_cases hab : a = b
    · subst hab; cases h : a j <;> simp [h]
    · simp [hab]
  · rw [if_neg hjk]; ext a b
    simp only [fCreate, fAnnih, Matrix.add_apply, Matrix.zero_apply, fLadder_mul_apply,
      Bool.not_true, Bool.not_false, Function.update_of_ne hjk, Function.update_of_ne (Ne.symm hjk),
      Function.update_comm hjk true false b]
    by_cases hc : b j = false ∧ b k = true ∧
        a = Function.update (Function.update b k false) j true
    · rcases hc with ⟨hbj, hbk, rfl⟩
      rw [if_pos ⟨hbk, hbj, rfl⟩, if_pos ⟨hbj, hbk, rfl⟩]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · rw [jwSign_update_ge (le_of_lt hlt), jwSign_update_true_lt hlt hbj]; ring
      · rw [jwSign_update_false_lt hgt hbk, jwSign_update_ge (le_of_lt hgt)]; ring
    · rw [if_neg (fun ⟨h1, h2, h3⟩ => hc ⟨h2, h1, h3⟩), if_neg hc, add_zero]

/-! ### 2. Explicit `Cl(5, 5)` Gamma Matrices, `so(5, 5)` Spin Generators & Chirality `Γ_*` -/

/-- Positive-signature (`+1`), negative-signature (`-1`), and `Fin 5 ⊕ Fin 5`-indexed `Cl(5, 5)`
gamma matrices with split-signature metric `η_μ ∈ {+1, -1}`. -/
def gammaP (j : Fin 5) : Matrix Fock5 Fock5 ℚ := fCreate j + fAnnih j
def gammaM (j : Fin 5) : Matrix Fock5 Fock5 ℚ := fCreate j - fAnnih j
def gammaMat : Fin 5 ⊕ Fin 5 → Matrix Fock5 Fock5 ℚ
  | Sum.inl j => gammaP j
  | Sum.inr j => gammaM j
def eta55 : Fin 5 ⊕ Fin 5 → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
def eta55Bilin (μ ν : Fin 5 ⊕ Fin 5) : ℚ := if μ = ν then eta55 μ else 0

private lemma pm_anticomm (j k : Fin 5) (s t : ℚ) :
    (fCreate j + s • fAnnih j) * (fCreate k + t • fAnnih k) +
      (fCreate k + t • fAnnih k) * (fCreate j + s • fAnnih j) =
      (if j = k then s + t else 0) • (1 : Matrix Fock5 Fock5 ℚ) := by
  have hexp :
      (fCreate j + s • fAnnih j) * (fCreate k + t • fAnnih k) +
        (fCreate k + t • fAnnih k) * (fCreate j + s • fAnnih j) =
      (fCreate j * fCreate k + fCreate k * fCreate j) +
      (s * t) • (fAnnih j * fAnnih k + fAnnih k * fAnnih j) +
      t • (fCreate j * fAnnih k + fAnnih k * fCreate j) +
      s • (fCreate k * fAnnih j + fAnnih j * fCreate k) := by
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      mul_comm t s]; abel
  rw [hexp, fCreate_anticomm, fAnnih_anticomm, fCreate_fAnnih_anticomm j k,
    fCreate_fAnnih_anticomm k j, smul_zero, zero_add, zero_add]
  by_cases hjk : j = k
  · subst hjk; simp [add_smul, add_comm]
  · simp [hjk, Ne.symm hjk]

/-- **Clifford Algebra `Cl(5, 5)` Relations:** `{Γ_μ, Γ_ν} = (2 η_{μν}) • I_{32}`. -/
theorem clifford_cl55_anticomm (μ ν : Fin 5 ⊕ Fin 5) :
    gammaMat μ * gammaMat ν + gammaMat ν * gammaMat μ =
      (if μ = ν then 2 * eta55 μ else 0) • (1 : Matrix Fock5 Fock5 ℚ) := by
  have hP : ∀ j, gammaP j = fCreate j + (1 : ℚ) • fAnnih j := fun j => by simp [gammaP]
  have hM : ∀ j, gammaM j = fCreate j + (-1 : ℚ) • fAnnih j := fun j => by
    simp [gammaM, sub_eq_add_neg]
  cases μ with
  | inl j => cases ν with
    | inl k => simpa [gammaMat, hP, eta55, show (1 : ℚ) + 1 = 2 * 1 by norm_num] using pm_anticomm j k 1 1
    | inr k => simpa [gammaMat, hP, hM] using pm_anticomm j k 1 (-1)
  | inr j => cases ν with
    | inl k => simpa [gammaMat, hP, hM] using pm_anticomm j k (-1) 1
    | inr k =>
      simpa [gammaMat, hM, eta55, show (-1 : ℚ) + -1 = 2 * (-1) by norm_num]
        using pm_anticomm j k (-1) (-1)

/-- `so(5, 5)` spinor generators `Σ_{μν} = (1/4) [Γ_μ, Γ_ν]`. -/
def spinGen (μ ν : Fin 5 ⊕ Fin 5) : Matrix Fock5 Fock5 ℚ :=
  (1 / 4 : ℚ) • (gammaMat μ * gammaMat ν - gammaMat ν * gammaMat μ)

private lemma gamma_mul_anticomm (μ ν : Fin 5 ⊕ Fin 5) :
    gammaMat μ * gammaMat ν =
      (2 * eta55Bilin μ ν) • (1 : Matrix Fock5 Fock5 ℚ) - gammaMat ν * gammaMat μ := by
  have h := clifford_cl55_anticomm μ ν
  rw [show (if μ = ν then 2 * eta55 μ else 0) = 2 * eta55Bilin μ ν by
    unfold eta55Bilin; split_ifs <;> ring] at h
  exact eq_sub_of_add_eq h
private lemma gamma_prod_comm_gamma (μ ν ρ : Fin 5 ⊕ Fin 5) :
    gammaMat μ * gammaMat ν * gammaMat ρ - gammaMat ρ * (gammaMat μ * gammaMat ν) =
      (2 * eta55Bilin ν ρ) • gammaMat μ - (2 * eta55Bilin μ ρ) • gammaMat ν := by
  have h1 : gammaMat μ * gammaMat ν * gammaMat ρ =
      (2 * eta55Bilin ν ρ) • gammaMat μ - gammaMat μ * gammaMat ρ * gammaMat ν := by
    rw [Matrix.mul_assoc, gamma_mul_anticomm ν ρ, mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
  have h2 : gammaMat μ * gammaMat ρ * gammaMat ν =
      (2 * eta55Bilin μ ρ) • gammaMat ν - gammaMat ρ * (gammaMat μ * gammaMat ν) :=
    eq_sub_of_add_eq <| by
      rw [← Matrix.mul_assoc, ← add_mul, gamma_mul_anticomm μ ρ, sub_add_cancel, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, h2]; abel

/-- Vector action of `Σ_{μν}` on `Γ_ρ`: `[Σ_{μν}, Γ_ρ] = η_{νρ} Γ_μ - η_{μρ} Γ_ν`. -/
theorem spinGen_comm_gammaMat (μ ν ρ : Fin 5 ⊕ Fin 5) :
    spinGen μ ν * gammaMat ρ - gammaMat ρ * spinGen μ ν =
      eta55Bilin ν ρ • gammaMat μ - eta55Bilin μ ρ • gammaMat ν := by
  simp only [spinGen, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, sub_mul, mul_sub]
  rw [show gammaMat μ * gammaMat ν * gammaMat ρ - gammaMat ν * gammaMat μ * gammaMat ρ -
      (gammaMat ρ * (gammaMat μ * gammaMat ν) - gammaMat ρ * (gammaMat ν * gammaMat μ)) =
      (gammaMat μ * gammaMat ν * gammaMat ρ - gammaMat ρ * (gammaMat μ * gammaMat ν)) -
      (gammaMat ν * gammaMat μ * gammaMat ρ - gammaMat ρ * (gammaMat ν * gammaMat μ)) by abel,
    gamma_prod_comm_gamma μ ν ρ, gamma_prod_comm_gamma ν μ ρ]
  rw [show (2 * eta55Bilin ν ρ) • gammaMat μ - (2 * eta55Bilin μ ρ) • gammaMat ν -
      ((2 * eta55Bilin μ ρ) • gammaMat ν - (2 * eta55Bilin ν ρ) • gammaMat μ) =
      ((2 * eta55Bilin ν ρ) + (2 * eta55Bilin ν ρ)) • gammaMat μ -
      ((2 * eta55Bilin μ ρ) + (2 * eta55Bilin μ ρ)) • gammaMat ν by
        simp only [add_smul]; abel, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- **Exact `so(5, 5)` Spinor Lie Algebra Bracket:**
`[Σ_{μν}, Σ_{ρσ}] = η_{νρ} Σ_{μσ} - η_{μρ} Σ_{νσ} - η_{νσ} Σ_{μρ} + η_{μσ} Σ_{νρ}`. -/
theorem so55_spinGen_bracket (μ ν ρ σ : Fin 5 ⊕ Fin 5) :
    spinGen μ ν * spinGen ρ σ - spinGen ρ σ * spinGen μ ν =
      eta55Bilin ν ρ • spinGen μ σ - eta55Bilin μ ρ • spinGen ν σ -
        eta55Bilin ν σ • spinGen μ ρ + eta55Bilin μ σ • spinGen ν ρ := by
  have hprod : ∀ α β : Fin 5 ⊕ Fin 5,
      spinGen μ ν * (gammaMat α * gammaMat β) - gammaMat α * gammaMat β * spinGen μ ν =
        eta55Bilin ν α • (gammaMat μ * gammaMat β) - eta55Bilin μ α • (gammaMat ν * gammaMat β) +
        eta55Bilin ν β • (gammaMat α * gammaMat μ) - eta55Bilin μ β • (gammaMat α * gammaMat ν) := by
    intro α β
    rw [show spinGen μ ν * (gammaMat α * gammaMat β) - gammaMat α * gammaMat β * spinGen μ ν =
        (spinGen μ ν * gammaMat α - gammaMat α * spinGen μ ν) * gammaMat β +
        gammaMat α * (spinGen μ ν * gammaMat β - gammaMat β * spinGen μ ν) by
      simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel,
      spinGen_comm_gammaMat μ ν α, spinGen_comm_gammaMat μ ν β]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]; abel
  have hdef : spinGen ρ σ = (1 / 4 : ℚ) • (gammaMat ρ * gammaMat σ - gammaMat σ * gammaMat ρ) := rfl
  conv_lhs => rw [hdef]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    show spinGen μ ν * (gammaMat ρ * gammaMat σ - gammaMat σ * gammaMat ρ) -
        (gammaMat ρ * gammaMat σ - gammaMat σ * gammaMat ρ) * spinGen μ ν =
      (spinGen μ ν * (gammaMat ρ * gammaMat σ) - gammaMat ρ * gammaMat σ * spinGen μ ν) -
      (spinGen μ ν * (gammaMat σ * gammaMat ρ) - gammaMat σ * gammaMat ρ * spinGen μ ν) by
      simp only [mul_sub, sub_mul]; abel, hprod ρ σ, hprod σ ρ]
  simp only [spinGen, smul_sub, smul_add, smul_smul, mul_comm (1 / 4 : ℚ)]; abel

/-- Chirality eigenvalue `(-1)^{hammingWeight b} ∈ {±1}` and diagonal chirality operator `Γ_*`. -/
def chiralitySign (b : Fock5) : ℚ := (-1 : ℚ) ^ (hammingWeight b)
def chiralityOp : Matrix Fock5 Fock5 ℚ := Matrix.diagonal chiralitySign

theorem chiralityOp_sq : chiralityOp * chiralityOp = 1 := by
  ext a b; rw [chiralityOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, chiralitySign, ← mul_pow]; norm_num
  · simp [hab]

private lemma chiralityOp_anticomm_fCreate (j : Fin 5) :
    chiralityOp * fCreate j + fCreate j * chiralityOp = 0 := by
  ext a b; simp only [Matrix.add_apply, Matrix.zero_apply, chiralityOp, Matrix.diagonal_mul,
    Matrix.mul_diagonal, fCreate, fLadder, Bool.not_true, Matrix.of_apply]
  by_cases h : b j = false ∧ a = Function.update b j true
  · rcases h with ⟨hbj, rfl⟩; rw [if_pos ⟨hbj, rfl⟩]
    unfold chiralitySign; rw [hammingWeight_update_true hbj, pow_succ]; ring
  · rw [if_neg h]; ring

/-- `Γ_*` anticommutes with every `Cl(5, 5)` gamma matrix: `{Γ_*, Γ_μ} = 0`. -/
theorem chiralityOp_anticomm_gamma (μ : Fin 5 ⊕ Fin 5) :
    chiralityOp * gammaMat μ + gammaMat μ * chiralityOp = 0 := by
  have hA : ∀ j, chiralityOp * fAnnih j + fAnnih j * chiralityOp = 0 := fun j => by
    have h := congrArg Matrix.transpose (chiralityOp_anticomm_fCreate j)
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero, chiralityOp,
      Matrix.diagonal_transpose] at h
    rw [← fAnnih_eq_transpose, add_comm] at h; exact h
  have hlin : ∀ (j : Fin 5) (s : ℚ),
      chiralityOp * (fCreate j + s • fAnnih j) + (fCreate j + s • fAnnih j) * chiralityOp = 0 := by
    intro j s
    calc chiralityOp * (fCreate j + s • fAnnih j) + (fCreate j + s • fAnnih j) * chiralityOp
        = (chiralityOp * fCreate j + fCreate j * chiralityOp) +
          s • (chiralityOp * fAnnih j + fAnnih j * chiralityOp) := by
            simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]; abel
      _ = 0 := by rw [chiralityOp_anticomm_fCreate, hA, smul_zero, add_zero]
  cases μ with
  | inl j => simpa [gammaMat, gammaP] using hlin j 1
  | inr j => simpa [gammaMat, gammaM, sub_eq_add_neg] using hlin j (-1)

/-- `Γ_*` commutes with every `so(5, 5)` spin generator `Σ_{μν}`, splitting `32 = 16_+ ⊕ 16_-`. -/
theorem chiralityOp_comm_spinGen (μ ν : Fin 5 ⊕ Fin 5) :
    chiralityOp * spinGen μ ν = spinGen μ ν * chiralityOp := by
  have hprod : ∀ α β, chiralityOp * (gammaMat α * gammaMat β) =
      gammaMat α * gammaMat β * chiralityOp := fun α β => by
    rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma α), neg_mul,
      Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma β), mul_neg,
      neg_neg, Matrix.mul_assoc]
  simp only [spinGen, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hprod]

/-- Positive-chirality (`Even` Hamming weight) 16-dimensional Weyl spinor basis `16_+`,
submatrix restriction, and restricted `16 × 16` spinor generators `Σ_{μν}|_{16_+}`. -/
abbrev PosChiral5 : Type := { b : Fock5 // Even (hammingWeight b) }
def restrictPosChiral (M : Matrix Fock5 Fock5 ℚ) : Matrix PosChiral5 PosChiral5 ℚ :=
  M.submatrix Subtype.val Subtype.val
def spinGenWeyl16 (μ ν : Fin 5 ⊕ Fin 5) : Matrix PosChiral5 PosChiral5 ℚ :=
  restrictPosChiral (spinGen μ ν)

private lemma restrictPosChiral_mul {M N : Matrix Fock5 Fock5 ℚ}
    (hM : chiralityOp * M = M * chiralityOp) :
    restrictPosChiral (M * N) = restrictPosChiral M * restrictPosChiral N := by
  ext a b; simp only [restrictPosChiral, Matrix.submatrix_apply, Matrix.mul_apply]
  change ∑ c : Fock5, M a.val c * N c b.val = ∑ c : PosChiral5, M a.val c.val * N c.val b.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun c : Fock5 => Even (hammingWeight c)))
    (fun c => by simp) (fun c => M a.val c * N c b.val)]
  symm; rw [← Finset.sum_subset
    (Finset.filter_subset (fun c : Fock5 => Even (hammingWeight c)) Finset.univ)]
  intro c _ hc
  have hE := congrFun (congrFun hM a.val) c
  simp only [chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, chiralitySign] at hE
  rw [a.property.neg_one_pow, (Nat.not_even_iff_odd.mp (by simpa using hc)).neg_one_pow] at hE
  rw [show M a.val c = 0 by linarith, zero_mul]

/-- The `16 × 16` chiral Weyl generators `spinGenWeyl16` satisfy the exact `so(5, 5)` bracket. -/
theorem so55_spinGenWeyl16_bracket (μ ν ρ σ : Fin 5 ⊕ Fin 5) :
    spinGenWeyl16 μ ν * spinGenWeyl16 ρ σ - spinGenWeyl16 ρ σ * spinGenWeyl16 μ ν =
      eta55Bilin ν ρ • spinGenWeyl16 μ σ - eta55Bilin μ ρ • spinGenWeyl16 ν σ -
        eta55Bilin ν σ • spinGenWeyl16 μ ρ + eta55Bilin μ σ • spinGenWeyl16 ν ρ := by
  have h := congrArg restrictPosChiral (so55_spinGen_bracket μ ν ρ σ)
  change restrictPosChiral (spinGen μ ν * spinGen ρ σ) -
      restrictPosChiral (spinGen ρ σ * spinGen μ ν) = _ at h
  rw [restrictPosChiral_mul (chiralityOp_comm_spinGen μ ν),
    restrictPosChiral_mul (chiralityOp_comm_spinGen ρ σ)] at h
  exact h

/-! ### 3. Cartan Subalgebra, Exact `16_+ = 1_{-5} ⊕ 10_{-1} ⊕ 5̄_{+3}` Branching & Cubic Anomaly -/

/-- Spinor weight `w_j(b) = ±1/2` and the 5 Cartan generators `H_j = (1/2)(c_j† c_j - c_j c_j†)`. -/
def spinorWeight (b : Fock5) (j : Fin 5) : ℚ := if b j then (1 / 2 : ℚ) else -(1 / 2 : ℚ)
def cartanSpin (j : Fin 5) : Matrix Fock5 Fock5 ℚ :=
  (1 / 2 : ℚ) • (fCreate j * fAnnih j - fAnnih j * fCreate j)

theorem cartanSpin_eq_neg_spinGen (j : Fin 5) :
    cartanSpin j = -spinGen (Sum.inl j) (Sum.inr j) := by
  have hsq : ∀ M : Matrix Fock5 Fock5 ℚ, M * M + M * M = 0 → M * M = 0 := fun M h => by
    ext a b; have := congrFun (congrFun h a) b
    simp only [Matrix.add_apply, Matrix.zero_apply] at this; rw [Matrix.zero_apply]; linarith
  have hanti : gammaMat (Sum.inr j) * gammaMat (Sum.inl j) =
      -(gammaMat (Sum.inl j) * gammaMat (Sum.inr j)) :=
    eq_neg_of_add_eq_zero_right (by simpa using clifford_cl55_anticomm (Sum.inl j) (Sum.inr j))
  have hpm : gammaMat (Sum.inl j) * gammaMat (Sum.inr j) =
      fAnnih j * fCreate j - fCreate j * fAnnih j := by
    simp only [gammaMat, gammaP, gammaM, mul_sub, add_mul, hsq _ (fCreate_anticomm j j),
      hsq _ (fAnnih_anticomm j j)]; abel
  simp only [spinGen, cartanSpin, hanti, hpm, ← smul_neg, neg_sub]
  rw [show fCreate j * fAnnih j - fAnnih j * fCreate j -
      (fAnnih j * fCreate j - fCreate j * fAnnih j) =
      (2 : ℚ) • (fCreate j * fAnnih j - fAnnih j * fCreate j) by rw [two_smul]; abel,
    smul_smul]; norm_num

/-- Every Cartan generator `cartanSpin j` acts diagonally on `Fock5` with eigenvalues `±1/2`. -/
theorem cartanSpin_diagonal (j : Fin 5) :
    cartanSpin j = Matrix.diagonal (fun b : Fock5 => spinorWeight b j) := by
  rw [cartanSpin, fCreate_mul_fAnnih_self, fAnnih_mul_fCreate_self]
  ext a b; by_cases hab : a = b
  · subst hab; cases h : a j <;> simp [spinorWeight, h]
  · simp [hab]

/-- Positive-chirality (`Even` Hamming weight) Fock states `16_F` and exact weight strata. -/
def posChiralityStates : Finset Fock5 := Finset.univ.filter (fun b : Fock5 => Even (hammingWeight b))
def fockStatesOfWeight (w : ℕ) : Finset Fock5 := Finset.univ.filter (fun b : Fock5 => hammingWeight b = w)

theorem fockStatesOfWeight_card (w : ℕ) : (fockStatesOfWeight w).card = Nat.choose 5 w := by
  have hbij : (fockStatesOfWeight w).card = (Finset.powersetCard w (Finset.univ : Finset (Fin 5))).card := by
    refine Finset.card_bij (fun b _ => Finset.univ.filter (fun k : Fin 5 => b k = true))
      (fun b hb => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => funext fun k => by simpa using Finset.ext_iff.mp h k)
      (fun s hs => ⟨fun k => decide (k ∈ s), ?_, by ext k; simp⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [hammingWeight] using (Finset.mem_powersetCard.mp hs).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
private lemma posChiralityStates_eq_union :
    posChiralityStates = fockStatesOfWeight 0 ∪ fockStatesOfWeight 2 ∪ fockStatesOfWeight 4 := by
  ext b; simp only [posChiralityStates, fockStatesOfWeight, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have hle : hammingWeight b ≤ 5 := (Finset.card_filter_le _ _).trans (by simp)
  constructor
  · rintro ⟨m, hm⟩; omega
  · rintro ((h | h) | h) <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩; exact ⟨2, by omega⟩]
/-- Exact dimension `16` of the chiral `SO(10)` Weyl spinor `16_F`. -/
theorem posChiralityStates_card : posChiralityStates.card = 16 := by
  rw [posChiralityStates_eq_union, Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ h02 h4 => by simp [fockStatesOfWeight] at h02 h4; omega),
    Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun _ h0 h2 => by simp [fockStatesOfWeight] at h0 h2; omega),
    fockStatesOfWeight_card 0, fockStatesOfWeight_card 2, fockStatesOfWeight_card 4]; decide
theorem posChiral5_card : Fintype.card PosChiral5 = 16 := by
  rw [Fintype.card_subtype]; exact posChiralityStates_card

/-- `U(1)_X` charge inside `SO(10) ⊃ SU(5) × U(1)_X`: `X(b) = 2 ∑_{j=0}^4 w_j(b)`. -/
def u1XCharge (b : Fock5) : ℚ := 2 * ∑ j : Fin 5, spinorWeight b j
theorem u1XCharge_eq_two_hamming_sub_five (b : Fock5) :
    u1XCharge b = 2 * (hammingWeight b : ℚ) - 5 := by
  unfold u1XCharge hammingWeight
  have hsplit : ∀ j : Fin 5, spinorWeight b j = (if b j = true then (1 : ℚ) else 0) - 1 / 2 := by
    intro j; cases h : b j
    · simp [spinorWeight, h]
    · simp [spinorWeight, h]; norm_num
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Exact `SO(10) → SU(5) × U(1)_X` Branching `16_+ = 1_{-5} ⊕ 10_{-1} ⊕ 5̄_{+3}` from Fock
Hamming Weights:** dimensions `1 + 10 + 5 = 16` with `U(1)_X` charges `-5`, `-1`, `+3`. -/
theorem so10_16_su5_branching_from_fock_hamming :
    posChiralityStates = fockStatesOfWeight 0 ∪ fockStatesOfWeight 2 ∪ fockStatesOfWeight 4 ∧
    (fockStatesOfWeight 0).card = 1 ∧ (fockStatesOfWeight 2).card = 10 ∧
    (fockStatesOfWeight 4).card = 5 ∧ posChiralityStates.card = 16 ∧
    (∀ b ∈ fockStatesOfWeight 0, u1XCharge b = -5) ∧
    (∀ b ∈ fockStatesOfWeight 2, u1XCharge b = -1) ∧
    (∀ b ∈ fockStatesOfWeight 4, u1XCharge b = 3) := by
  refine ⟨posChiralityStates_eq_union, by rw [fockStatesOfWeight_card]; decide,
    by rw [fockStatesOfWeight_card]; decide, by rw [fockStatesOfWeight_card]; decide,
    posChiralityStates_card, ?_, ?_, ?_⟩ <;>
  · intro b hb; simp only [fockStatesOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [u1XCharge_eq_two_hamming_sub_five, hb]; norm_num

/-! #### Double Bit-Flip Weyl Involution & Exact Cubic Anomaly Vanishing of `16_F` -/

private def flipBit (k : Fin 5) (b : Fock5) : Fock5 := Function.update b k (!b k)
private def flipTwo (m p : Fin 5) (b : Fock5) : Fock5 := flipBit p (flipBit m b)
private lemma hammingWeight_flipBit_parity (k : Fin 5) (b : Fock5) :
    Even (hammingWeight (flipBit k b)) ↔ ¬ Even (hammingWeight b) := by
  cases hbk : b k
  · rw [show flipBit k b = Function.update b k true by
      funext i; by_cases h : i = k <;> simp [flipBit, h, hbk, Function.update_of_ne],
      hammingWeight_update_true hbk, Nat.even_add_one]
  · have h := hammingWeight_update_true (b := flipBit k b) (k := k) (by simp [flipBit, hbk])
    rw [show Function.update (flipBit k b) k true = b by
      funext i; by_cases h : i = k <;> simp [flipBit, h, hbk, Function.update_of_ne]] at h
    rw [h, Nat.even_add_one, not_not]
private lemma flipTwo_involutive {m p : Fin 5} (hmp : m ≠ p) (b : Fock5) :
    flipTwo m p (flipTwo m p b) = b := by
  funext i; by_cases him : i = m
  · subst him; simp [flipTwo, flipBit, Function.update_of_ne hmp]
  · by_cases hip : i = p
    · subst hip; simp [flipTwo, flipBit, Function.update_of_ne (Ne.symm hmp)]
    · simp [flipTwo, flipBit, Function.update_of_ne him, Function.update_of_ne hip]
private lemma flipTwo_mem_posChirality {m p : Fin 5} {b : Fock5} (hb : b ∈ posChiralityStates) :
    flipTwo m p b ∈ posChiralityStates := by
  simp only [posChiralityStates, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  rw [flipTwo, hammingWeight_flipBit_parity, hammingWeight_flipBit_parity, not_not]; exact hb
private lemma spinorWeight_flipTwo {m p : Fin 5} (hmp : m ≠ p) (b : Fock5) {r : Fin 5}
    (hrp : r ≠ p) :
    spinorWeight (flipTwo m p b) r = if r = m then -spinorWeight b r else spinorWeight b r := by
  by_cases hrm : r = m
  · subst hrm; simp only [↓reduceIte, flipTwo, flipBit, spinorWeight, Function.update_of_ne hmp,
      Function.update_self]; cases b r <;> simp
  · simp only [hrm, ↓reduceIte, flipTwo, flipBit, spinorWeight, Function.update_of_ne hrp,
      Function.update_of_ne hrm]

private lemma sum_posChirality_triple_weight_eq_zero (i j k : Fin 5) :
    ∑ b ∈ posChiralityStates, spinorWeight b i * spinorWeight b j * spinorWeight b k = 0 := by
  have hlt : ({i, j, k} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    have h1 : ({i, j, k} : Finset (Fin 5)).card ≤ 3 :=
      (Finset.card_insert_le i {j, k}).trans (Nat.succ_le_succ
        ((Finset.card_insert_le j {k}).trans (by simp)))
    have h2 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    omega
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hpi, hpj, hpk⟩ : p ≠ i ∧ p ≠ j ∧ p ≠ k := by simpa using hp
  let m : Fin 5 := if i = j then k else if i = k then j else i
  have hmp : m ≠ p := by dsimp [m]; split_ifs <;> exact Ne.symm ‹_›
  have hneg : ∀ b, spinorWeight (flipTwo m p b) i * spinorWeight (flipTwo m p b) j *
      spinorWeight (flipTwo m p b) k = -(spinorWeight b i * spinorWeight b j * spinorWeight b k) := by
    intro b; rw [spinorWeight_flipTwo hmp b (Ne.symm hpi), spinorWeight_flipTwo hmp b (Ne.symm hpj),
      spinorWeight_flipTwo hmp b (Ne.symm hpk)]; dsimp [m]; split_ifs <;> simp_all
  set S : ℚ := ∑ b ∈ posChiralityStates, spinorWeight b i * spinorWeight b j * spinorWeight b k
  have hS : S = -S :=
    ((Finset.sum_bij (fun b _ => flipTwo m p b) (fun _ hb => flipTwo_mem_posChirality hb)
      (fun _ _ _ _ h => by simpa [flipTwo_involutive hmp] using congrArg (flipTwo m p) h)
      (fun b hb => ⟨flipTwo m p b, flipTwo_mem_posChirality hb, flipTwo_involutive hmp b⟩)
      (fun _ _ => rfl)).symm).trans
      ((Finset.sum_congr rfl fun b _ => hneg b).trans (Finset.sum_neg_distrib _))
  linarith

/-- **`SO(10)` `16_F` Cubic Anomaly Vanishing Derived Directly from `Cl(5, 5)` Spinor Weights:**
For every Cartan vector `h : Fin 5 → ℚ`, `∑_{b ∈ 16_+} (∑_{j=0}^4 w_j(b) h_j)^3 = 0`. -/
theorem so10_16_cubic_anomaly_zero_from_clifford_weights (h : Fin 5 → ℚ) :
    ∑ b ∈ posChiralityStates, (∑ j : Fin 5, spinorWeight b j * h j) ^ 3 = 0 := by
  have hexp : ∀ b : Fock5, (∑ j : Fin 5, spinorWeight b j * h j) ^ 3 =
      ∑ i, ∑ j, ∑ k, (spinorWeight b i * spinorWeight b j * spinorWeight b k) * (h i * h j * h k) := by
    intro b; rw [pow_three, Finset.sum_mul_sum]; simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_mul, sum_posChirality_triple_weight_eq_zero, zero_mul]

/-- Matrix-trace form of `16_+` cubic anomaly vanishing on every Cartan combination `∑ j h_j H_j`. -/
theorem cartanWeyl16_cubic_trace_zero (h : Fin 5 → ℚ) :
    Matrix.trace ((restrictPosChiral (∑ j : Fin 5, h j • cartanSpin j)) ^ 3) = 0 := by
  have hdiag : restrictPosChiral (∑ j : Fin 5, h j • cartanSpin j) =
      Matrix.diagonal (fun b : PosChiral5 => ∑ j : Fin 5, spinorWeight b.val j * h j) := by
    ext a b; simp only [restrictPosChiral, Matrix.submatrix_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, cartanSpin_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · simp [hab, show a.val ≠ b.val from fun h' => hab (Subtype.ext h')]
  rw [hdiag, pow_three, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal]
  simp_rw [← pow_three]
  change ∑ b : PosChiral5, (∑ j : Fin 5, spinorWeight b.val j * h j) ^ 3 = 0
  rw [← Finset.sum_subtype posChiralityStates (fun b => by simp [posChiralityStates])
      (fun b => (∑ j : Fin 5, spinorWeight b j * h j) ^ 3),
    so10_16_cubic_anomaly_zero_from_clifford_weights]

end EverythingIsALie.Lie.Representations