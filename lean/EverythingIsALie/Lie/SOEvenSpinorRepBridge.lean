/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# All-Rank Chiral Spinor Representations of `so(2k)` via `Cl(k, k)` Fermionic Fock Space

Constructs the `2^k`-dimensional fermionic Fock / Clifford module `Cl(k, k)` on
`Fock k := (Fin k → Bool) → ℚ` and the chiral half-spinor representations `HalfSpinPos k` (`S⁺`)
and `HalfSpinNeg k` (`S⁻`) of `so(k, k; ℚ)` (split rational form of `so(2k, ℂ)`) for all `k ≥ 3`:
CAR, split-signature `Cl(k, k)` gammas, `so(k, k)` chiral splitting and dimensions `2^(k - 1)`,
all-rank quadratic Dynkin index ratio, chiral cubic anomaly dichotomy (`k = 3` vs `k ≥ 4`),
odd/even chirality periodicity, and `SU(k) × U(1)` exterior-power branching.
-/
namespace EverythingIsALie.Lie.SOEvenSpinorRepBridge
open scoped Matrix BigOperators

/-! ### 1. All-Rank Fermionic Fock Space, Jordan–Wigner Operators & CAR -/

abbrev FockState (k : ℕ) : Type := Fin k → Bool
abbrev Fock (k : ℕ) : Type := FockState k → ℚ
theorem fockState_card (k : ℕ) : Fintype.card (FockState k) = 2 ^ k := by simp [FockState]
theorem finrank_fock (k : ℕ) : Module.finrank ℚ (Fock k) = 2 ^ k := by rw [Module.finrank_fintype_fun_eq_card, fockState_card]

def hammingWeight {k : ℕ} (s : FockState k) : ℕ := (Finset.univ.filter (fun j : Fin k => s j = true)).card
def jwCount {k : ℕ} (i : Fin k) (s : FockState k) : ℕ := (Finset.univ.filter (fun j : Fin k => j < i ∧ s j = true)).card
def jwSign {k : ℕ} (i : Fin k) (s : FockState k) : ℚ := (-1 : ℚ) ^ (jwCount i s)

private lemma update_update_cancel {k : ℕ} {s : FockState k} {i : Fin k} {u v : Bool} (hs : s i = v) :
    Function.update (Function.update s i u) i v = s := by
  funext j; by_cases h : j = i <;> [(subst h; simp [hs]); simp [Function.update_of_ne h]]
private lemma card_filter_update_true {k : ℕ} (P : Fin k → Prop) [DecidablePred P] {i : Fin k}
    {s : FockState k} (hPi : P i) (hs : s i = false) :
    (Finset.univ.filter (fun j : Fin k => P j ∧ Function.update s i true j = true)).card =
      (Finset.univ.filter (fun j : Fin k => P j ∧ s j = true)).card + 1 := by
  have hset : Finset.univ.filter (fun j : Fin k => P j ∧ Function.update s i true j = true) =
      insert i (Finset.univ.filter (fun j : Fin k => P j ∧ s j = true)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases h : j = i <;> [(subst h; simp [hPi, hs]); simp [h]]
  rw [hset, Finset.card_insert_of_notMem]; simp [hs]
private lemma hammingWeight_update_true {k : ℕ} {i : Fin k} {s : FockState k} (hs : s i = false) :
    hammingWeight (Function.update s i true) = hammingWeight s + 1 := by
  simpa [hammingWeight] using card_filter_update_true (fun _ => True) trivial hs
private lemma jwSign_update_ge {k : ℕ} {i j : Fin k} (hij : i ≤ j) (s : FockState k) (v : Bool) :
    jwSign i (Function.update s j v) = jwSign i s := by
  unfold jwSign jwCount; congr 2; ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hli, hl⟩ <;> exact ⟨hli, by simpa [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hli hij))] using hl⟩
private lemma jwSign_update_true_lt {k : ℕ} {i j : Fin k} (hji : j < i) {s : FockState k} (hs : s j = false) :
    jwSign i (Function.update s j true) = -jwSign i s := by
  unfold jwSign jwCount; rw [card_filter_update_true (fun l => l < i) hji hs, pow_succ]; ring
private lemma jwSign_update_false_lt {k : ℕ} {i j : Fin k} (hji : j < i) {s : FockState k} (hs : s j = true) :
    jwSign i (Function.update s j false) = -jwSign i s := by
  have h := jwSign_update_true_lt hji (s := Function.update s j false) (by simp); rw [update_update_cancel hs] at h; linarith

private def fLadder (k : ℕ) (i : Fin k) (target : Bool) : Matrix (FockState k) (FockState k) ℚ :=
  Matrix.of fun a b => if b i = !target ∧ a = Function.update b i target then jwSign i b else 0
/-- Fermionic creation (`a_i†`) and annihilation (`a_i`) operators on `Fock k`. -/
def fCreate (k : ℕ) (i : Fin k) : Matrix (FockState k) (FockState k) ℚ := fLadder k i true
def fAnnih (k : ℕ) (i : Fin k) : Matrix (FockState k) (FockState k) ℚ := fLadder k i false

theorem fAnnih_eq_transpose (k : ℕ) (i : Fin k) : fAnnih k i = (fCreate k i)ᵀ := by
  ext a b; simp only [fAnnih, fCreate, fLadder, Bool.not_false, Bool.not_true, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h1 : b i = true ∧ a = Function.update b i false
  · rcases h1 with ⟨hbi, rfl⟩; rw [if_pos ⟨hbi, rfl⟩, if_pos ⟨by simp, (update_update_cancel hbi).symm⟩, jwSign_update_ge le_rfl]
  · rw [if_neg h1, if_neg (fun ⟨hai, hb⟩ => h1 ⟨by simp [hb], by rw [hb, update_update_cancel hai]⟩)]
private lemma fLadder_mul_apply (k : ℕ) (i j : Fin k) (u v : Bool) (a b : FockState k) :
    (fLadder k i u * fLadder k j v) a b =
      if b j = !v ∧ Function.update b j v i = !u ∧ a = Function.update (Function.update b j v) i u then
        jwSign i (Function.update b j v) * jwSign j b else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update b j v)]
  · simp only [fLadder, Matrix.of_apply]; split_ifs <;> simp_all
  · intro c _ hne; simp [fLadder, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **CAR (1/3 & 2/3):** `{a_i†, a_j†} = 0` and `{a_i, a_j} = 0` for all `k` and `i, j`. -/
theorem fCreate_anticomm (k : ℕ) (i j : Fin k) : fCreate k i * fCreate k j + fCreate k j * fCreate k i = 0 := by
  ext a b; simp only [fCreate, Matrix.add_apply, Matrix.zero_apply, fLadder_mul_apply, Bool.not_true]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij), Function.update_comm (Ne.symm hij) true true b]
    by_cases hc : b i = false ∧ b j = false ∧ a = Function.update (Function.update b i true) j true
    · rcases hc with ⟨hbi, hbj, rfl⟩; rw [if_pos ⟨hbj, hbi, rfl⟩, if_pos ⟨hbi, hbj, rfl⟩]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [jwSign_update_ge (le_of_lt hlt), jwSign_update_true_lt hlt hbi]; ring
      · rw [jwSign_update_true_lt hgt hbj, jwSign_update_ge (le_of_lt hgt)]; ring
    · rw [if_neg (fun ⟨h1, h2, h3⟩ => hc ⟨h2, h1, h3⟩), if_neg hc, add_zero]
theorem fAnnih_anticomm (k : ℕ) (i j : Fin k) : fAnnih k i * fAnnih k j + fAnnih k j * fAnnih k i = 0 := by
  rw [fAnnih_eq_transpose, fAnnih_eq_transpose, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_add,
    add_comm, fCreate_anticomm, Matrix.transpose_zero]

private lemma fLadder_mul_opp_self (k : ℕ) (i : Fin k) (u : Bool) :
    fLadder k i u * fLadder k i (!u) = Matrix.diagonal (fun s : FockState k => if s i = u then (1 : ℚ) else 0) := by
  ext a b; rw [fLadder_mul_apply, Matrix.diagonal_apply, Bool.not_not]
  have hsq : jwSign i b * jwSign i b = 1 := by unfold jwSign; rw [← mul_pow]; norm_num
  by_cases hbi : b i = u
  · by_cases hab : a = b
    · subst hab; simp [hbi, update_update_cancel hbi, jwSign_update_ge le_rfl, hsq]
    · simp [hbi, update_update_cancel hbi, hab]
  · by_cases hab : a = b <;> simp [hbi, hab]
theorem fCreate_mul_fAnnih_self (k : ℕ) (i : Fin k) : fCreate k i * fAnnih k i = Matrix.diagonal (fun s : FockState k => if s i = true then 1 else 0) := fLadder_mul_opp_self k i true
theorem fAnnih_mul_fCreate_self (k : ℕ) (i : Fin k) : fAnnih k i * fCreate k i = Matrix.diagonal (fun s : FockState k => if s i = false then 1 else 0) := fLadder_mul_opp_self k i false

/-- **CAR (3/3):** `{a_i†, a_j} = δ_{ij} I` and `{a_i, a_j†} = δ_{ij} I` for all `k` and `i, j`. -/
theorem fCreate_fAnnih_anticomm (k : ℕ) (i j : Fin k) :
    fCreate k i * fAnnih k j + fAnnih k j * fCreate k i = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, fCreate_mul_fAnnih_self, fAnnih_mul_fCreate_self]
    ext a b; by_cases hab : a = b
    · subst hab; cases h : a i <;> simp [h]
    · simp [hab]
  · rw [if_neg hij]; ext a b
    simp only [fCreate, fAnnih, Matrix.add_apply, Matrix.zero_apply, fLadder_mul_apply, Bool.not_true,
      Bool.not_false, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij), Function.update_comm hij true false b]
    by_cases hc : b i = false ∧ b j = true ∧ a = Function.update (Function.update b j false) i true
    · rcases hc with ⟨hbi, hbj, rfl⟩; rw [if_pos ⟨hbj, hbi, rfl⟩, if_pos ⟨hbi, hbj, rfl⟩]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [jwSign_update_ge (le_of_lt hlt), jwSign_update_true_lt hlt hbi]; ring
      · rw [jwSign_update_false_lt hgt hbj, jwSign_update_ge (le_of_lt hgt)]; ring
    · rw [if_neg (fun ⟨h1, h2, h3⟩ => hc ⟨h2, h1, h3⟩), if_neg hc, add_zero]
theorem fAnnih_fCreate_anticomm (k : ℕ) (i j : Fin k) :
    fAnnih k i * fCreate k j + fCreate k j * fAnnih k i = if i = j then 1 else 0 := by
  rw [add_comm, fCreate_fAnnih_anticomm]; by_cases h : i = j <;> simp [h, Ne.symm]

/-! ### 2. Split-Signature `Cl(k, k)` Gamma Matrices, `so(k, k)` Generators & Chiral Splitting -/

/-- Split-signature `(k, k)` Clifford generators `γ_i⁺ = a_i + a_i†`, `γ_i⁻ = a_i - a_i†`. -/
def gammaP (k : ℕ) (i : Fin k) : Matrix (FockState k) (FockState k) ℚ := fAnnih k i + fCreate k i
def gammaM (k : ℕ) (i : Fin k) : Matrix (FockState k) (FockState k) ℚ := fAnnih k i - fCreate k i
def gammaMat (k : ℕ) : Fin k ⊕ Fin k → Matrix (FockState k) (FockState k) ℚ | Sum.inl i => gammaP k i | Sum.inr i => gammaM k i
def etaKK (k : ℕ) : Fin k ⊕ Fin k → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
def etaKKBilin (k : ℕ) (a b : Fin k ⊕ Fin k) : ℚ := if a = b then etaKK k a else 0

private lemma pm_anticomm (k : ℕ) (i j : Fin k) (u v : ℚ) :
    (fAnnih k i + u • fCreate k i) * (fAnnih k j + v • fCreate k j) +
      (fAnnih k j + v • fCreate k j) * (fAnnih k i + u • fCreate k i) =
      (if i = j then u + v else 0) • (1 : Matrix (FockState k) (FockState k) ℚ) := by
  have hexp : (fAnnih k i + u • fCreate k i) * (fAnnih k j + v • fCreate k j) + (fAnnih k j + v • fCreate k j) * (fAnnih k i + u • fCreate k i) =
      (fAnnih k i * fAnnih k j + fAnnih k j * fAnnih k i) + (u * v) • (fCreate k i * fCreate k j + fCreate k j * fCreate k i) +
      v • (fAnnih k i * fCreate k j + fCreate k j * fAnnih k i) + u • (fAnnih k j * fCreate k i + fCreate k i * fAnnih k j) := by
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_comm v u]; abel
  rw [hexp, fAnnih_anticomm, fCreate_anticomm, fAnnih_fCreate_anticomm k i j, fAnnih_fCreate_anticomm k j i, smul_zero, zero_add, zero_add]
  by_cases hij : i = j <;> [(subst hij; simp [add_smul, add_comm]); simp [hij, Ne.symm hij]]

/-- **All-Rank `Cl(k, k)` Relations:** `{γ_a, γ_b} = (2 η_{ab}) • I_{2^k}`. -/
theorem clifford_clKK_anticomm (k : ℕ) (a b : Fin k ⊕ Fin k) :
    gammaMat k a * gammaMat k b + gammaMat k b * gammaMat k a = (2 * etaKKBilin k a b) • (1 : Matrix (FockState k) (FockState k) ℚ) := by
  have hP : ∀ i, gammaP k i = fAnnih k i + (1 : ℚ) • fCreate k i := fun i => by simp [gammaP]
  have hM : ∀ i, gammaM k i = fAnnih k i + (-1 : ℚ) • fCreate k i := fun i => by simp [gammaM, sub_eq_add_neg]
  cases a with
  | inl i => cases b with
    | inl j => have h := pm_anticomm k i j 1 1; rw [← hP, ← hP] at h; rw [gammaMat, gammaMat, h]; congr 1; unfold etaKKBilin etaKK; by_cases hij : i = j <;> simp [hij]; norm_num
    | inr j => have h := pm_anticomm k i j 1 (-1); rw [← hP, ← hM] at h; simp [gammaMat, etaKKBilin, h]
  | inr i => cases b with
    | inl j => have h := pm_anticomm k i j (-1) 1; rw [← hM, ← hP] at h; simp [gammaMat, etaKKBilin, h]
    | inr j => have h := pm_anticomm k i j (-1) (-1); rw [← hM, ← hM] at h; rw [gammaMat, gammaMat, h]; congr 1; unfold etaKKBilin etaKK; by_cases hij : i = j <;> simp [hij]; norm_num

/-- `so(k, k)` spinor generators `Σ_{ab} = (1/4) [γ_a, γ_b]` on `Fock k`. -/
def spinGen (k : ℕ) (a b : Fin k ⊕ Fin k) : Matrix (FockState k) (FockState k) ℚ :=
  (1 / 4 : ℚ) • (gammaMat k a * gammaMat k b - gammaMat k b * gammaMat k a)
private lemma gamma_prod_comm_gamma (k : ℕ) (a b c : Fin k ⊕ Fin k) :
    gammaMat k a * gammaMat k b * gammaMat k c - gammaMat k c * (gammaMat k a * gammaMat k b) =
      (2 * etaKKBilin k b c) • gammaMat k a - (2 * etaKKBilin k a c) • gammaMat k b := by
  have hsw : ∀ x y, gammaMat k x * gammaMat k y = (2 * etaKKBilin k x y) • (1 : Matrix (FockState k) (FockState k) ℚ) - gammaMat k y * gammaMat k x :=
    fun x y => eq_sub_of_add_eq (clifford_clKK_anticomm k x y)
  have h1 : gammaMat k a * gammaMat k b * gammaMat k c = (2 * etaKKBilin k b c) • gammaMat k a - gammaMat k a * gammaMat k c * gammaMat k b := by
    rw [Matrix.mul_assoc, hsw b c, mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
  have h2 : gammaMat k a * gammaMat k c * gammaMat k b = (2 * etaKKBilin k a c) • gammaMat k b - gammaMat k c * (gammaMat k a * gammaMat k b) :=
    eq_sub_of_add_eq <| by rw [← Matrix.mul_assoc, ← add_mul, hsw a c, sub_add_cancel, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, h2]; abel

/-- Vector action of `Σ_{ab}` on `γ_c` and the exact `so(k, k)` spinor Lie algebra bracket. -/
theorem spinGen_comm_gammaMat (k : ℕ) (a b c : Fin k ⊕ Fin k) :
    spinGen k a b * gammaMat k c - gammaMat k c * spinGen k a b = etaKKBilin k b c • gammaMat k a - etaKKBilin k a c • gammaMat k b := by
  simp only [spinGen, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, sub_mul, mul_sub]
  rw [show gammaMat k a * gammaMat k b * gammaMat k c - gammaMat k b * gammaMat k a * gammaMat k c - (gammaMat k c * (gammaMat k a * gammaMat k b) - gammaMat k c * (gammaMat k b * gammaMat k a)) =
      (gammaMat k a * gammaMat k b * gammaMat k c - gammaMat k c * (gammaMat k a * gammaMat k b)) - (gammaMat k b * gammaMat k a * gammaMat k c - gammaMat k c * (gammaMat k b * gammaMat k a)) by abel,
    gamma_prod_comm_gamma k a b c, gamma_prod_comm_gamma k b a c,
    show (2 * etaKKBilin k b c) • gammaMat k a - (2 * etaKKBilin k a c) • gammaMat k b - ((2 * etaKKBilin k a c) • gammaMat k b - (2 * etaKKBilin k b c) • gammaMat k a) =
      (2 * etaKKBilin k b c + 2 * etaKKBilin k b c) • gammaMat k a - (2 * etaKKBilin k a c + 2 * etaKKBilin k a c) • gammaMat k b by simp only [add_smul]; abel,
    smul_sub, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
theorem soKK_spinGen_bracket (k : ℕ) (a b c d : Fin k ⊕ Fin k) :
    spinGen k a b * spinGen k c d - spinGen k c d * spinGen k a b =
      etaKKBilin k b c • spinGen k a d - etaKKBilin k a c • spinGen k b d - etaKKBilin k b d • spinGen k a c + etaKKBilin k a d • spinGen k b c := by
  have hprod : ∀ x y, spinGen k a b * (gammaMat k x * gammaMat k y) - gammaMat k x * gammaMat k y * spinGen k a b =
      etaKKBilin k b x • (gammaMat k a * gammaMat k y) - etaKKBilin k a x • (gammaMat k b * gammaMat k y) + etaKKBilin k b y • (gammaMat k x * gammaMat k a) - etaKKBilin k a y • (gammaMat k x * gammaMat k b) := fun x y => by
    rw [show spinGen k a b * (gammaMat k x * gammaMat k y) - gammaMat k x * gammaMat k y * spinGen k a b = (spinGen k a b * gammaMat k x - gammaMat k x * spinGen k a b) * gammaMat k y +
        gammaMat k x * (spinGen k a b * gammaMat k y - gammaMat k y * spinGen k a b) by simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel, spinGen_comm_gammaMat k a b x, spinGen_comm_gammaMat k a b y]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]; abel
  conv_lhs => rw [show spinGen k c d = (1 / 4 : ℚ) • (gammaMat k c * gammaMat k d - gammaMat k d * gammaMat k c) from rfl]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    show spinGen k a b * (gammaMat k c * gammaMat k d - gammaMat k d * gammaMat k c) - (gammaMat k c * gammaMat k d - gammaMat k d * gammaMat k c) * spinGen k a b =
      (spinGen k a b * (gammaMat k c * gammaMat k d) - gammaMat k c * gammaMat k d * spinGen k a b) - (spinGen k a b * (gammaMat k d * gammaMat k c) - gammaMat k d * gammaMat k c * spinGen k a b) by simp only [mul_sub, sub_mul]; abel,
    hprod c d, hprod d c]; simp only [spinGen, smul_sub, smul_add, smul_smul, mul_comm (1 / 4 : ℚ)]; abel
/-- Chirality eigenvalue `(-1)^{hammingWeight s}` and diagonal chirality operator `Γ_*`. -/
def chiralitySign {k : ℕ} (s : FockState k) : ℚ := (-1 : ℚ) ^ (hammingWeight s)
def chiralityOp (k : ℕ) : Matrix (FockState k) (FockState k) ℚ := Matrix.diagonal (chiralitySign (k := k))
theorem chiralityOp_sq (k : ℕ) : chiralityOp k * chiralityOp k = 1 := by
  ext a b; rw [chiralityOp, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b <;> [subst hab; simp [hab]]; simp only [↓reduceIte, chiralitySign, ← mul_pow]; norm_num
theorem chiralityOp_anticomm_gamma (k : ℕ) (a : Fin k ⊕ Fin k) : chiralityOp k * gammaMat k a + gammaMat k a * chiralityOp k = 0 := by
  have hC : ∀ i, chiralityOp k * fCreate k i + fCreate k i * chiralityOp k = 0 := fun i => by
    ext x y; simp only [Matrix.add_apply, Matrix.zero_apply, chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, fCreate, fLadder, Bool.not_true, Matrix.of_apply]
    by_cases h : y i = false ∧ x = Function.update y i true
    · rcases h with ⟨hyi, rfl⟩; rw [if_pos ⟨hyi, rfl⟩]; unfold chiralitySign; rw [hammingWeight_update_true hyi, pow_succ]; ring
    · rw [if_neg h]; ring
  have hA : ∀ i, chiralityOp k * fAnnih k i + fAnnih k i * chiralityOp k = 0 := fun i => by
    have h := congrArg Matrix.transpose (hC i); simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_zero, chiralityOp, Matrix.diagonal_transpose] at h; rw [← fAnnih_eq_transpose, add_comm] at h; exact h
  have hlin : ∀ (i : Fin k) (u : ℚ), chiralityOp k * (fAnnih k i + u • fCreate k i) + (fAnnih k i + u • fCreate k i) * chiralityOp k = 0 := fun i u => by
    calc _ = (chiralityOp k * fAnnih k i + fAnnih k i * chiralityOp k) + u • (chiralityOp k * fCreate k i + fCreate k i * chiralityOp k) := by simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add]; abel
      _ = 0 := by rw [hA, hC, smul_zero, add_zero]
  cases a with | inl i => simpa [gammaMat, gammaP] using hlin i 1 | inr i => simpa [gammaMat, gammaM, sub_eq_add_neg] using hlin i (-1)
theorem chiralityOp_comm_spinGen (k : ℕ) (a b : Fin k ⊕ Fin k) : chiralityOp k * spinGen k a b = spinGen k a b * chiralityOp k := by
  have hprod : ∀ x y, chiralityOp k * (gammaMat k x * gammaMat k y) = gammaMat k x * gammaMat k y * chiralityOp k := fun x y => by
    rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k x), neg_mul, Matrix.mul_assoc, eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k y), mul_neg, neg_neg, Matrix.mul_assoc]
  simp only [spinGen, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, hprod]

/-- Chiral parity spaces `HalfSpinPos k` (`S⁺`), `HalfSpinNeg k` (`S⁻`), and restricted generators. -/
def chiralPred {k : ℕ} (pos : Bool) (s : FockState k) : Prop := if pos then Even (hammingWeight s) else Odd (hammingWeight s)
instance instDecidableChiralPred {k : ℕ} (pos : Bool) : DecidablePred (chiralPred (k := k) pos) := fun s => by cases pos <;> unfold chiralPred <;> infer_instance
abbrev ChiralState (k : ℕ) (pos : Bool) : Type := { s : FockState k // chiralPred pos s }
abbrev PosChiralState (k : ℕ) : Type := ChiralState k true
abbrev NegChiralState (k : ℕ) : Type := ChiralState k false
abbrev HalfSpinPos (k : ℕ) : Type := PosChiralState k → ℚ
abbrev HalfSpinNeg (k : ℕ) : Type := NegChiralState k → ℚ
def chiralStates (k : ℕ) (pos : Bool) : Finset (FockState k) := Finset.univ.filter (chiralPred pos)
abbrev posChiralityStates (k : ℕ) : Finset (FockState k) := chiralStates k true
abbrev negChiralityStates (k : ℕ) : Finset (FockState k) := chiralStates k false
def restrictChiral (k : ℕ) (pos : Bool) (M : Matrix (FockState k) (FockState k) ℚ) : Matrix (ChiralState k pos) (ChiralState k pos) ℚ := M.submatrix Subtype.val Subtype.val
def spinGenPos (k : ℕ) (a b : Fin k ⊕ Fin k) : Matrix (PosChiralState k) (PosChiralState k) ℚ := restrictChiral k true (spinGen k a b)
def spinGenNeg (k : ℕ) (a b : Fin k ⊕ Fin k) : Matrix (NegChiralState k) (NegChiralState k) ℚ := restrictChiral k false (spinGen k a b)

private lemma entry_eq_zero_of_comm_chirality {k : ℕ} {M : Matrix (FockState k) (FockState k) ℚ}
    (hM : chiralityOp k * M = M * chiralityOp k) {pos : Bool} {a c : FockState k} (ha : chiralPred pos a) (hc : ¬ chiralPred pos c) : M a c = 0 := by
  have hE := congrFun (congrFun hM a) c; simp only [chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, chiralitySign] at hE
  cases pos
  · rw [(by simpa [chiralPred] using ha : Odd (hammingWeight a)).neg_one_pow, (Nat.not_odd_iff_even.mp (by simpa [chiralPred] using hc)).neg_one_pow] at hE; linarith
  · rw [(by simpa [chiralPred] using ha : Even (hammingWeight a)).neg_one_pow, (Nat.not_even_iff_odd.mp (by simpa [chiralPred] using hc)).neg_one_pow] at hE; linarith
private lemma restrictChiral_mul {k : ℕ} (pos : Bool) {M N : Matrix (FockState k) (FockState k) ℚ}
    (hM : chiralityOp k * M = M * chiralityOp k) : restrictChiral k pos (M * N) = restrictChiral k pos M * restrictChiral k pos N := by
  ext a b; simp only [restrictChiral, Matrix.submatrix_apply, Matrix.mul_apply]
  change ∑ c : FockState k, M a.val c * N c b.val = ∑ c : ChiralState k pos, M a.val c.val * N c.val b.val
  rw [← Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates]) (fun c => M a.val c * N c b.val)]
  unfold chiralStates; symm; rw [Finset.sum_subset (Finset.filter_subset (chiralPred pos) Finset.univ)]
  intro c _ hc; rw [entry_eq_zero_of_comm_chirality hM a.property (by simpa using hc), zero_mul]
private lemma soKK_spinGenChiral_bracket (k : ℕ) (pos : Bool) (a b c d : Fin k ⊕ Fin k) :
    restrictChiral k pos (spinGen k a b) * restrictChiral k pos (spinGen k c d) - restrictChiral k pos (spinGen k c d) * restrictChiral k pos (spinGen k a b) =
      etaKKBilin k b c • restrictChiral k pos (spinGen k a d) - etaKKBilin k a c • restrictChiral k pos (spinGen k b d) -
      etaKKBilin k b d • restrictChiral k pos (spinGen k a c) + etaKKBilin k a d • restrictChiral k pos (spinGen k b c) := by
  have h := congrArg (restrictChiral k pos) (soKK_spinGen_bracket k a b c d)
  change restrictChiral k pos (spinGen k a b * spinGen k c d) - restrictChiral k pos (spinGen k c d * spinGen k a b) = _ at h
  rw [restrictChiral_mul pos (chiralityOp_comm_spinGen k a b), restrictChiral_mul pos (chiralityOp_comm_spinGen k c d)] at h; exact h
theorem soKK_spinGenPos_bracket (k : ℕ) (a b c d : Fin k ⊕ Fin k) :
    spinGenPos k a b * spinGenPos k c d - spinGenPos k c d * spinGenPos k a b =
      etaKKBilin k b c • spinGenPos k a d - etaKKBilin k a c • spinGenPos k b d - etaKKBilin k b d • spinGenPos k a c + etaKKBilin k a d • spinGenPos k b c := soKK_spinGenChiral_bracket k true a b c d
theorem soKK_spinGenNeg_bracket (k : ℕ) (a b c d : Fin k ⊕ Fin k) :
    spinGenNeg k a b * spinGenNeg k c d - spinGenNeg k c d * spinGenNeg k a b =
      etaKKBilin k b c • spinGenNeg k a d - etaKKBilin k a c • spinGenNeg k b d - etaKKBilin k b d • spinGenNeg k a c + etaKKBilin k a d • spinGenNeg k b c := soKK_spinGenChiral_bracket k false a b c d

/-- Explicit chiral splitting `Fock k ≃ₗ[ℚ] HalfSpinPos k × HalfSpinNeg k` preserved by `so(k, k)`. -/
def fockChiralEquiv (k : ℕ) : Fock k ≃ₗ[ℚ] HalfSpinPos k × HalfSpinNeg k where
  toFun v := (fun s => v s.val, fun s => v s.val)
  invFun p s := if h : Even (hammingWeight s) then p.1 ⟨s, h⟩ else p.2 ⟨s, Nat.not_even_iff_odd.mp h⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv v := by funext s; by_cases h : Even (hammingWeight s) <;> simp [h]
  right_inv p := by ext s <;> [simp [show Even (hammingWeight s.val) from s.property]; simp [Nat.not_even_iff_odd.mpr (show Odd (hammingWeight s.val) from s.property)]]
theorem fockChiralEquiv_spinGen_mulVec (k : ℕ) (a b : Fin k ⊕ Fin k) (v : Fock k) :
    fockChiralEquiv k ((spinGen k a b).mulVec v) =
      ((spinGenPos k a b).mulVec (fockChiralEquiv k v).1, (spinGenNeg k a b).mulVec (fockChiralEquiv k v).2) := by
  have hblock : ∀ (pos : Bool) (s : ChiralState k pos), ((spinGen k a b).mulVec v) s.val = ((restrictChiral k pos (spinGen k a b)).mulVec fun t => v t.val) s := fun pos s => by
    simp only [Matrix.mulVec, dotProduct, restrictChiral, Matrix.submatrix_apply]
    rw [← Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates]) (fun t => spinGen k a b s.val t * v t)]
    unfold chiralStates; symm; rw [Finset.sum_subset (Finset.filter_subset (chiralPred pos) Finset.univ)]
    intro t _ ht; rw [entry_eq_zero_of_comm_chirality (chiralityOp_comm_spinGen k a b) s.property (by simpa using ht), zero_mul]
  exact Prod.ext (funext (hblock true)) (funext (hblock false))

def flipBit {k : ℕ} (i : Fin k) (s : FockState k) : FockState k := Function.update s i (!s i)
def flipTwo {k : ℕ} (i j : Fin k) (s : FockState k) : FockState k := flipBit j (flipBit i s)
private lemma flipBit_involutive {k : ℕ} (i : Fin k) (s : FockState k) : flipBit i (flipBit i s) = s := by funext l; by_cases h : l = i <;> simp [flipBit, h]
private lemma hammingWeight_flipBit_parity {k : ℕ} (i : Fin k) (s : FockState k) : Even (hammingWeight (flipBit i s)) ↔ ¬ Even (hammingWeight s) := by
  cases hsi : s i
  · rw [show flipBit i s = Function.update s i true by funext l; by_cases h : l = i <;> simp [flipBit, h, hsi, Function.update_of_ne], hammingWeight_update_true hsi, Nat.even_add_one]
  · have h := hammingWeight_update_true (s := flipBit i s) (i := i) (by simp [flipBit, hsi])
    rw [show Function.update (flipBit i s) i true = s by funext l; by_cases h : l = i <;> simp [flipBit, h, hsi, Function.update_of_ne]] at h; rw [h, Nat.even_add_one, not_not]
private lemma flipBit_swaps_chiral {k : ℕ} (i : Fin k) (pos : Bool) {s : FockState k} : chiralPred pos (flipBit i s) ↔ chiralPred (!pos) s := by
  cases pos <;> simp only [chiralPred, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, ← Nat.not_even_iff_odd, hammingWeight_flipBit_parity, not_not]
private lemma card_filter_add_not {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter (fun x => ¬ P x)).card = Fintype.card α := by
  simpa [Finset.sum_boole] using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α) P (fun _ => (1 : ℕ))

theorem chiralStates_card {k : ℕ} (hk : 1 ≤ k) (pos : Bool) : (chiralStates k pos).card = 2 ^ (k - 1) := by
  let i0 : Fin k := ⟨0, hk⟩
  have heq : (chiralStates k true).card = (chiralStates k false).card := Finset.card_bij (fun s _ => flipBit i0 s)
    (fun _ hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (flipBit_swaps_chiral i0 false).mpr (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ _ _ h => by simpa [flipBit_involutive] using congrArg (flipBit i0) h)
    (fun s hs => ⟨flipBit i0 s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (flipBit_swaps_chiral i0 true).mpr (Finset.mem_filter.mp hs).2⟩, flipBit_involutive i0 s⟩)
  have hsum : (chiralStates k true).card + (chiralStates k false).card = 2 ^ k := by
    have hcomp : chiralStates k false = Finset.univ.filter (fun s => ¬ Even (hammingWeight s)) := by ext s; simp [chiralStates, chiralPred, Nat.not_even_iff_odd]
    rw [hcomp, show chiralStates k true = Finset.univ.filter (fun s => Even (hammingWeight s)) from rfl, card_filter_add_not, fockState_card]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  cases pos <;> omega
theorem finrank_halfSpinPos {k : ℕ} (hk : 1 ≤ k) : Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]; exact chiralStates_card hk true
theorem finrank_halfSpinNeg {k : ℕ} (hk : 1 ≤ k) : Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]; exact chiralStates_card hk false

/-! ### 3. Cartan Weights, Universal Quadratic Dynkin Index & Cubic Anomaly Dichotomy -/

def spinorWeight (k : ℕ) (s : FockState k) (i : Fin k) : ℚ := if s i then (1 / 2 : ℚ) else -(1 / 2 : ℚ)
def cartanSpin (k : ℕ) (i : Fin k) : Matrix (FockState k) (FockState k) ℚ := fCreate k i * fAnnih k i - (1 / 2 : ℚ) • (1 : Matrix (FockState k) (FockState k) ℚ)
theorem cartanSpin_diagonal (k : ℕ) (i : Fin k) : cartanSpin k i = Matrix.diagonal (fun s : FockState k => spinorWeight k s i) := by
  rw [cartanSpin, fCreate_mul_fAnnih_self]; ext a b; by_cases hab : a = b
  · subst hab; cases h : a i <;> [simp [spinorWeight, h]; (simp [spinorWeight, h]; norm_num)]
  · simp [hab]
theorem cartanSpin_eq_spinGen (k : ℕ) (i : Fin k) : cartanSpin k i = spinGen k (Sum.inl i) (Sum.inr i) := by
  have hsq : ∀ M : Matrix (FockState k) (FockState k) ℚ, M * M + M * M = 0 → M * M = 0 := fun M h => by
    ext a b; have := congrFun (congrFun h a) b; simp only [Matrix.add_apply, Matrix.zero_apply] at this; rw [Matrix.zero_apply]; linarith
  have hanti : gammaMat k (Sum.inr i) * gammaMat k (Sum.inl i) = -(gammaMat k (Sum.inl i) * gammaMat k (Sum.inr i)) :=
    eq_neg_of_add_eq_zero_right (by simpa [etaKKBilin] using (clifford_clKK_anticomm k (Sum.inl i) (Sum.inr i)))
  have hpm : gammaMat k (Sum.inl i) * gammaMat k (Sum.inr i) = fCreate k i * fAnnih k i - fAnnih k i * fCreate k i := by
    simp only [gammaMat, gammaP, gammaM, mul_sub, add_mul, hsq _ (fCreate_anticomm k i i), hsq _ (fAnnih_anticomm k i i)]; abel
  have hcar : fAnnih k i * fCreate k i = 1 - fCreate k i * fAnnih k i := eq_sub_of_add_eq (by simpa using fAnnih_fCreate_anticomm k i i)
  rw [spinGen, hanti, sub_neg_eq_add, ← two_smul ℚ, smul_smul, hpm, hcar]
  ext a b; simp only [cartanSpin, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]; ring

def vecGen (k : ℕ) (a b : Fin k ⊕ Fin k) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ :=
  Matrix.of fun c d => (if c = a then etaKKBilin k b d else 0) - (if c = b then etaKKBilin k a d else 0)
def vecCartan (k : ℕ) (c : Fin k → ℚ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℚ := ∑ i : Fin k, c i • vecGen k (Sum.inl i) (Sum.inr i)
def vecQuadTrace (k : ℕ) (c : Fin k → ℚ) : ℚ := 2 * ∑ i : Fin k, c i ^ 2
theorem trace_vecCartan_sq (k : ℕ) (c : Fin k → ℚ) : Matrix.trace (vecCartan k c * vecCartan k c) = vecQuadTrace k c := by
  have hentry : ∀ x y : Fin k ⊕ Fin k, vecCartan k c x y = match x, y with
      | Sum.inl i, Sum.inr j => if i = j then -c i else 0 | Sum.inr i, Sum.inl j => if i = j then -c i else 0 | _, _ => 0 := fun x y => by
    unfold vecCartan vecGen; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, etaKKBilin, etaKK]; cases x <;> cases y <;> simp; split_ifs <;> simp
  have hsq : ∀ x : Fin k ⊕ Fin k, (vecCartan k c * vecCartan k c) x x = match x with | Sum.inl i => c i ^ 2 | Sum.inr i => c i ^ 2 := fun x => by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]; cases x <;> simp [hentry, sq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, hsq, vecQuadTrace, two_mul]

def spinorQuadTracePos (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s ∈ posChiralityStates k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2
def spinorQuadTraceNeg (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s ∈ negChiralityStates k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2
def spinorCubicTracePos (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s ∈ posChiralityStates k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 3
def spinorCubicTraceNeg (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s ∈ negChiralityStates k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 3
theorem trace_cartanChiral_pow (k : ℕ) (pos : Bool) (c : Fin k → ℚ) (n : ℕ) :
    Matrix.trace ((restrictChiral k pos (∑ i : Fin k, c i • cartanSpin k i)) ^ n) = ∑ s ∈ chiralStates k pos, (∑ i : Fin k, c i * spinorWeight k s i) ^ n := by
  have hdiag : restrictChiral k pos (∑ i : Fin k, c i • cartanSpin k i) =
      Matrix.diagonal (fun s : ChiralState k pos => ∑ i : Fin k, c i * spinorWeight k s.val i) := by
    ext a b; simp only [restrictChiral, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cartanSpin_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show a.val ≠ b.val from fun h => hab (Subtype.ext h)]
  rw [hdiag, Matrix.diagonal_pow, Matrix.trace_diagonal]; simp_rw [Pi.pow_apply]
  exact (Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates]) (fun s => (∑ i : Fin k, c i * spinorWeight k s i) ^ n)).symm

private lemma spinorWeight_flipTwo {k : ℕ} {m p : Fin k} (hmp : m ≠ p) (s : FockState k) {r : Fin k} (hrp : r ≠ p) :
    spinorWeight k (flipTwo m p s) r = if r = m then -spinorWeight k s r else spinorWeight k s r := by
  by_cases hrm : r = m
  · subst hrm; simp only [↓reduceIte, flipTwo, flipBit, spinorWeight, Function.update_of_ne hmp, Function.update_self]; cases s r <;> simp
  · simp only [hrm, ↓reduceIte, flipTwo, flipBit, spinorWeight, Function.update_of_ne hrp, Function.update_of_ne hrm]
private lemma sum_chiralStates_neg_of_flipTwo {k : ℕ} {pos : Bool} {m p : Fin k} (hmp : m ≠ p)
    (f : FockState k → ℚ) (hf : ∀ s, f (flipTwo m p s) = -f s) : ∑ s ∈ chiralStates k pos, f s = 0 := by
  have hinv : ∀ s, flipTwo m p (flipTwo m p s) = s := fun s => by
    funext i; by_cases him : i = m
    · subst him; simp [flipTwo, flipBit, Function.update_of_ne hmp]
    · by_cases hip : i = p <;> [(subst hip; simp [flipTwo, flipBit, Function.update_of_ne (Ne.symm hmp)]); simp [flipTwo, flipBit, Function.update_of_ne him, Function.update_of_ne hip]]
  have hmem : ∀ s, s ∈ chiralStates k pos → flipTwo m p s ∈ chiralStates k pos := fun s hs => by
    simp only [chiralStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; rw [flipTwo, flipBit_swaps_chiral, flipBit_swaps_chiral, Bool.not_not]; exact hs
  set S : ℚ := ∑ s ∈ chiralStates k pos, f s
  have hS : S = -S := ((Finset.sum_bij (fun s _ => flipTwo m p s) (fun s hs => hmem s hs) (fun _ _ _ _ h => by simpa [hinv] using congrArg (flipTwo m p) h)
    (fun s hs => ⟨flipTwo m p s, hmem s hs, hinv s⟩) (fun _ _ => rfl)).symm).trans ((Finset.sum_congr rfl fun s _ => hf s).trans (Finset.sum_neg_distrib _))
  linarith

private lemma sum_chiralStates_pair_weight {k : ℕ} (hk : 3 ≤ k) (pos : Bool) (i j : Fin k) :
    ∑ s ∈ chiralStates k pos, spinorWeight k s i * spinorWeight k s j = if i = j then (2 ^ (k - 3) : ℚ) else 0 := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; have hk1 : 1 ≤ k := by omega
    have hsq : ∀ s : FockState k, spinorWeight k s i * spinorWeight k s i = 1 / 4 := fun s => by cases h : s i <;> simp [spinorWeight, h] <;> norm_num
    simp_rw [hsq, Finset.sum_const, chiralStates_card hk1, nsmul_eq_mul]
    rw [show (2 ^ (k - 1) : ℕ) = 2 ^ (k - 3) * 4 by rw [show k - 1 = (k - 3) + 2 by omega, pow_add]; norm_num]; push_cast; ring
  · rw [if_neg hij]
    have hlt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      have h1 : ({i, j} : Finset (Fin k)).card ≤ 2 := (Finset.card_insert_le i {j}).trans (by simp)
      have h2 : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; obtain ⟨hpi, hpj⟩ : p ≠ i ∧ p ≠ j := by simpa using hp
    exact sum_chiralStates_neg_of_flipTwo (Ne.symm hpi) _ fun s => by
      rw [spinorWeight_flipTwo (Ne.symm hpi) s (Ne.symm hpi), spinorWeight_flipTwo (Ne.symm hpi) s (Ne.symm hpj), if_pos rfl, if_neg (Ne.symm hij)]; ring
private lemma spinorQuadTraceChiral_eq {k : ℕ} (hk : 3 ≤ k) (pos : Bool) (c : Fin k → ℚ) :
    ∑ s ∈ chiralStates k pos, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2 = (2 ^ (k - 3) : ℚ) * ∑ i : Fin k, c i ^ 2 := by
  have hexp : ∀ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2 = ∑ i, ∑ j, (c i * c j) * (spinorWeight k s i * spinorWeight k s j) := fun s => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp]; rw [Finset.sum_comm]; trans ∑ i : Fin k, (2 ^ (k - 3) : ℚ) * c i ^ 2
  · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    trans ∑ j : Fin k, (c i * c j) * if i = j then (2 ^ (k - 3) : ℚ) else 0
    · exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, sum_chiralStates_pair_weight hk pos i j]
    · simp [mul_ite, sq, mul_comm]
  · rw [Finset.mul_sum]

/-- **All-Rank Quadratic Trace & Dynkin Index Ratio (`k ≥ 3`):**
`Tr_{S^±}(H(c)^2) = 2^(k - 3) ∑_i c_i^2 = 2^(k - 4) Tr_{2k}(H(c)^2)`. -/
theorem spinorQuadTracePos_eq {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℚ) : spinorQuadTracePos k c = (2 ^ (k - 3) : ℚ) * ∑ i : Fin k, c i ^ 2 := spinorQuadTraceChiral_eq hk true c
theorem spinorQuadTraceNeg_eq {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℚ) : spinorQuadTraceNeg k c = (2 ^ (k - 3) : ℚ) * ∑ i : Fin k, c i ^ 2 := spinorQuadTraceChiral_eq hk false c
theorem eight_mul_spinorQuadTracePos {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℚ) : 8 * spinorQuadTracePos k c = (2 ^ k : ℚ) * ∑ i : Fin k, c i ^ 2 := by
  rw [spinorQuadTracePos_eq hk, ← mul_assoc]; congr 1; rw [show k = (k - 3) + 3 by omega, pow_add]; norm_num; ring
theorem spinorQuadTracePos_dynkin_ratio {k : ℕ} (hk : 3 ≤ k) (c : Fin k → ℚ) : spinorQuadTracePos k c = (2 : ℚ) ^ ((k : ℤ) - 4) * vecQuadTrace k c := by
  rw [spinorQuadTracePos_eq hk, vecQuadTrace, ← mul_assoc]; congr 1
  have hz : ((k : ℤ) - 4) + 1 = ((k - 3 : ℕ) : ℤ) := by omega
  rw [← zpow_natCast (2 : ℚ) (k - 3), ← hz, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
theorem spinorQuadTracePos_dynkin_ratio_ge4 {k : ℕ} (hk : 4 ≤ k) (c : Fin k → ℚ) : spinorQuadTracePos k c = (2 ^ (k - 4) : ℚ) * vecQuadTrace k c := by
  rw [spinorQuadTracePos_dynkin_ratio (by omega), show (k : ℤ) - 4 = ((k - 4 : ℕ) : ℤ) by omega, zpow_natCast]
theorem spinorQuadTrace_low_rank_ratios :
    (∀ c : Fin 3 → ℚ, spinorQuadTracePos 3 c = (1 / 2 : ℚ) * vecQuadTrace 3 c) ∧ (∀ c : Fin 4 → ℚ, spinorQuadTracePos 4 c = (1 : ℚ) * vecQuadTrace 4 c) ∧
    (∀ c : Fin 5 → ℚ, spinorQuadTracePos 5 c = (2 : ℚ) * vecQuadTrace 5 c) ∧ (∀ c : Fin 6 → ℚ, spinorQuadTracePos 6 c = (4 : ℚ) * vecQuadTrace 6 c) ∧
    (∀ c : Fin 7 → ℚ, spinorQuadTracePos 7 c = (8 : ℚ) * vecQuadTrace 7 c) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> rw [spinorQuadTracePos_dynkin_ratio (by decide)] <;> norm_num
theorem spinorQuadTracePos_two_sharpness : spinorQuadTracePos 2 ![1, 1] = 2 ∧ spinorQuadTracePos 2 ![1, -1] = 0 := by
  have h2 : posChiralityStates 2 = {![false, false], ![true, true]} := by
    ext s; have hs : s = ![s 0, s 1] := by funext i; fin_cases i <;> rfl
    rw [hs]; cases s 0 <;> cases s 1 <;> decide
  exact ⟨by rw [spinorQuadTracePos, h2]; simp [Fin.sum_univ_two, spinorWeight]; norm_num, by rw [spinorQuadTracePos, h2]; simp [Fin.sum_univ_two, spinorWeight]⟩

private lemma spinorCubicTraceChiral_eq_zero {k : ℕ} (hk : 4 ≤ k) (pos : Bool) (c : Fin k → ℚ) :
    ∑ s ∈ chiralStates k pos, (∑ i : Fin k, c i * spinorWeight k s i) ^ 3 = 0 := by
  have htri : ∀ i j l : Fin k, ∑ s ∈ chiralStates k pos, spinorWeight k s i * spinorWeight k s j * spinorWeight k s l = 0 := fun i j l => by
    have hlt : ({i, j, l} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      have h1 : ({i, j, l} : Finset (Fin k)).card ≤ 3 := (Finset.card_insert_le i {j, l}).trans (Nat.succ_le_succ ((Finset.card_insert_le j {l}).trans (by simp)))
      have h2 : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt; obtain ⟨hpi, hpj, hpl⟩ : p ≠ i ∧ p ≠ j ∧ p ≠ l := by simpa using hp
    let m : Fin k := if i = j then l else if i = l then j else i
    have hmp : m ≠ p := by dsimp [m]; split_ifs <;> exact Ne.symm ‹_›
    exact sum_chiralStates_neg_of_flipTwo hmp _ fun s => by
      rw [spinorWeight_flipTwo hmp s (Ne.symm hpi), spinorWeight_flipTwo hmp s (Ne.symm hpj), spinorWeight_flipTwo hmp s (Ne.symm hpl)]; dsimp [m]; split_ifs <;> simp_all
  have hexp : ∀ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 3 = ∑ i, ∑ j, ∑ l, (spinorWeight k s i * spinorWeight k s j * spinorWeight k s l) * (c i * c j * c l) := fun s => by
    rw [pow_three, Finset.sum_mul_sum]; simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ => ?_; rw [← Finset.sum_mul, htri, zero_mul]

/-- **All-Rank Chiral Cubic Anomaly Dichotomy (`k ≥ 3`):** vanishes for all `k ≥ 4`, nonzero at `k = 3`. -/
theorem spinorCubicTracePos_eq_zero {k : ℕ} (hk : 4 ≤ k) (c : Fin k → ℚ) : spinorCubicTracePos k c = 0 := spinorCubicTraceChiral_eq_zero hk true c
theorem spinorCubicTraceNeg_eq_zero {k : ℕ} (hk : 4 ≤ k) (c : Fin k → ℚ) : spinorCubicTraceNeg k c = 0 := spinorCubicTraceChiral_eq_zero hk false c
theorem spinorCubicTracePos_three (c : Fin 3 → ℚ) : spinorCubicTracePos 3 c = -3 * c 0 * c 1 * c 2 := by
  have h3 : posChiralityStates 3 = {![false, false, false], ![true, true, false], ![true, false, true], ![false, true, true]} := by
    ext s; have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
  rw [spinorCubicTracePos, h3]; simp [Fin.sum_univ_three, spinorWeight]; ring
theorem spinorCubicTracePos_three_ne_zero : spinorCubicTracePos 3 (fun _ => 1) = -3 ∧ spinorCubicTracePos 3 (fun _ => 1) ≠ 0 := by
  have h := spinorCubicTracePos_three (fun _ => 1); norm_num at h; exact ⟨h, by rw [h]; norm_num⟩
theorem so_even_cubic_anomaly_dichotomy {k : ℕ} (hk : 3 ≤ k) : (∀ c : Fin k → ℚ, spinorCubicTracePos k c = 0) ↔ 4 ≤ k := by
  constructor
  · intro hall; by_contra hlt; have hk3 : k = 3 := by omega
    subst hk3; exact spinorCubicTracePos_three_ne_zero.2 (hall (fun _ => 1))
  · exact fun hk4 c => spinorCubicTracePos_eq_zero hk4 c

/-! ### 4. Chirality Periodicity & `SU(k) × U(1) ⊂ SO(2k)` Exterior-Power Branching -/

/-- Global bit-flip involution `s ↦ !s` negating every Cartan weight `w(!s) = -w(s)`. -/
def flipAll (k : ℕ) (s : FockState k) : FockState k := fun i => !(s i)
theorem flipAll_involutive (k : ℕ) (s : FockState k) : flipAll k (flipAll k s) = s := by funext i; simp [flipAll]
theorem spinorWeight_flipAll (k : ℕ) (s : FockState k) : spinorWeight k (flipAll k s) = -spinorWeight k s := by funext i; cases h : s i <;> simp [flipAll, spinorWeight, h]
theorem hammingWeight_flipAll (k : ℕ) (s : FockState k) : hammingWeight (flipAll k s) + hammingWeight s = k := by
  unfold hammingWeight flipAll
  have hcompl : Finset.univ.filter (fun i : Fin k => (!s i) = true) = Finset.univ.filter (fun i : Fin k => ¬ (s i = true)) := by ext i; cases s i <;> simp
  rw [hcompl, add_comm, card_filter_add_not, Fintype.card_fin]
theorem spinorWeight_injective (k : ℕ) : Function.Injective (spinorWeight k) := fun s t h => by
  funext i; have hi := congrFun h i; cases hs : s i <;> cases ht : t i <;> simp [spinorWeight, hs, ht] at hi ⊢ <;> norm_num at hi
private lemma flipAll_parity_odd {k : ℕ} (hk : Odd k) (s : FockState k) : Even (hammingWeight (flipAll k s)) ↔ Odd (hammingWeight s) := by
  have hsum := hammingWeight_flipAll k s; rcases hk with ⟨m, rfl⟩; constructor <;> (rintro ⟨a, ha⟩; exact ⟨m - a, by omega⟩)
private lemma flipAll_parity_even {k : ℕ} (hk : Even k) (s : FockState k) : Even (hammingWeight (flipAll k s)) ↔ Even (hammingWeight s) := by
  have hsum := hammingWeight_flipAll k s; rcases hk with ⟨m, rfl⟩; constructor <;> (rintro ⟨a, ha⟩; exact ⟨m - a, by omega⟩)

/-- Odd-`k` conjugate chiral non-self-duality (`S⁺ ↔ -S⁻`) vs even-`k` weight self-conjugacy. -/
theorem weight_negation_odd_rank {k : ℕ} (hk : Odd k) (w : Fin k → ℚ) :
    (∃ s ∈ posChiralityStates k, spinorWeight k s = w) ↔ (∃ s ∈ negChiralityStates k, spinorWeight k s = -w) := by
  constructor
  · rintro ⟨s, hs, rfl⟩; refine ⟨flipAll k s, ?_, spinorWeight_flipAll k s⟩
    simp only [negChiralityStates, chiralStates, chiralPred, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true, ↓reduceIte]
    exact (flipAll_parity_odd hk (flipAll k s)).mp (by rw [flipAll_involutive]; simpa [posChiralityStates, chiralStates, chiralPred] using hs)
  · rintro ⟨s, hs, hw⟩; refine ⟨flipAll k s, ?_, by rw [spinorWeight_flipAll, hw, neg_neg]⟩
    simp only [posChiralityStates, chiralStates, chiralPred, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
    exact (flipAll_parity_odd hk s).mpr (by simpa [negChiralityStates, chiralStates, chiralPred] using hs)
theorem chiral_non_self_dual_odd_rank {k : ℕ} (hk : Odd k) {s : FockState k} (hs : s ∈ posChiralityStates k) :
    ¬ ∃ t ∈ posChiralityStates k, spinorWeight k t = -spinorWeight k s := by
  rintro ⟨t, ht, hwt⟩; rw [spinorWeight_injective k (hwt.trans (spinorWeight_flipAll k s).symm)] at ht
  exact (Nat.not_even_iff_odd.mpr ((flipAll_parity_odd hk s).mp (by simpa [posChiralityStates, chiralStates, chiralPred] using ht))) (by simpa [posChiralityStates, chiralStates, chiralPred] using hs)
theorem spinorCubicTraceNeg_three (c : Fin 3 → ℚ) : spinorCubicTraceNeg 3 c = 3 * c 0 * c 1 * c 2 := by
  have h3 : negChiralityStates 3 = {![true, true, true], ![true, false, false], ![false, true, false], ![false, false, true]} := by
    ext s; have hs : s = ![s 0, s 1, s 2] := by funext i; fin_cases i <;> rfl
    rw [hs]; cases s 0 <;> cases s 1 <;> cases s 2 <;> decide
  rw [spinorCubicTraceNeg, h3]; simp [Fin.sum_univ_three, spinorWeight]; ring
private lemma weight_negation_even_rank {k : ℕ} (hk : Even k) (pos : Bool) (w : Fin k → ℚ) :
    (∃ s ∈ chiralStates k pos, spinorWeight k s = w) ↔ (∃ s ∈ chiralStates k pos, spinorWeight k s = -w) := by
  have hmem : ∀ s, s ∈ chiralStates k pos → flipAll k s ∈ chiralStates k pos := fun s hs => by
    simp only [chiralStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    cases pos <;> [simpa [chiralPred, ← Nat.not_even_iff_odd, flipAll_parity_even hk] using hs; simpa [chiralPred, flipAll_parity_even hk] using hs]
  constructor <;> rintro ⟨s, hs, hw⟩ <;> exact ⟨flipAll k s, hmem s hs, by rw [spinorWeight_flipAll, hw]; try rw [neg_neg]⟩
theorem weight_negation_even_rank_pos {k : ℕ} (hk : Even k) (w : Fin k → ℚ) : (∃ s ∈ posChiralityStates k, spinorWeight k s = w) ↔ (∃ s ∈ posChiralityStates k, spinorWeight k s = -w) := weight_negation_even_rank hk true w
theorem weight_negation_even_rank_neg {k : ℕ} (hk : Even k) (w : Fin k → ℚ) : (∃ s ∈ negChiralityStates k, spinorWeight k s = w) ↔ (∃ s ∈ negChiralityStates k, spinorWeight k s = -w) := weight_negation_even_rank hk false w
/-- `SU(k) × U(1) ⊂ SO(2k)` exterior-power strata `Λ^r(ℚ^k)` and `U(1)` charge `2r - k`. -/
def fockStatesOfWeight (k r : ℕ) : Finset (FockState k) := Finset.univ.filter (fun s => hammingWeight s = r)
abbrev WeightSubspace (k r : ℕ) : Type := { s : FockState k // hammingWeight s = r } → ℚ
def u1Charge (k : ℕ) (s : FockState k) : ℚ := 2 * ∑ i : Fin k, spinorWeight k s i
theorem u1Charge_eq (k : ℕ) (s : FockState k) : u1Charge k s = 2 * (hammingWeight s : ℚ) - (k : ℚ) := by
  unfold u1Charge hammingWeight
  have hsplit : ∀ i : Fin k, spinorWeight k s i = (if s i = true then (1 : ℚ) else 0) - 1 / 2 := fun i => by cases h : s i <;> [simp [spinorWeight, h]; (simp [spinorWeight, h]; norm_num)]
  simp_rw [hsplit]; rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
theorem fockStatesOfWeight_card (k r : ℕ) : (fockStatesOfWeight k r).card = Nat.choose k r := by
  have hbij : (fockStatesOfWeight k r).card = (Finset.powersetCard r (Finset.univ : Finset (Fin k))).card := by
    refine Finset.card_bij (fun s _ => Finset.univ.filter (fun i : Fin k => s i = true)) (fun s hs => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h => funext fun i => by simpa using Finset.ext_iff.mp h i) (fun t ht => ⟨fun i => decide (i ∈ t), ?_, by ext i; simp⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hammingWeight] using (Finset.mem_powersetCard.mp ht).2⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
theorem finrank_weightSubspace (k r : ℕ) : Module.finrank ℚ (WeightSubspace k r) = Nat.choose k r := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]; exact fockStatesOfWeight_card k r
private lemma sum_choose_parity {k : ℕ} (hk : 1 ≤ k) (pos : Bool) :
    ∑ r ∈ (Finset.range (k + 1)).filter (fun r => if pos then Even r else Odd r), Nat.choose k r = 2 ^ (k - 1) := by
  have hbi : chiralStates k pos = ((Finset.range (k + 1)).filter (fun r => if pos then Even r else Odd r)).biUnion (fockStatesOfWeight k) := by
    ext s; have hle : hammingWeight s ≤ k := (Finset.card_filter_le _ _).trans (by simp)
    simp only [chiralStates, chiralPred, fockStatesOfWeight, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun h => ⟨hammingWeight s, ⟨by omega, h⟩, rfl⟩, fun ⟨_, ⟨_, hr⟩, h⟩ => h ▸ hr⟩
  have h := congrArg Finset.card hbi; rw [chiralStates_card hk pos, Finset.card_biUnion] at h
  · simpa [fockStatesOfWeight_card] using h.symm
  · intro r _ q _ hrq; exact Finset.disjoint_left.mpr fun s hr hq => hrq ((Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hq).2)
theorem sum_choose_even {k : ℕ} (hk : 1 ≤ k) : ∑ r ∈ (Finset.range (k + 1)).filter Even, Nat.choose k r = 2 ^ (k - 1) := by simpa using sum_choose_parity hk true
theorem sum_choose_odd {k : ℕ} (hk : 1 ≤ k) : ∑ r ∈ (Finset.range (k + 1)).filter Odd, Nat.choose k r = 2 ^ (k - 1) := by simpa using sum_choose_parity hk false
/-- Explicit `SU(5) × U(1) ⊂ SO(10)` (`16 = 1 + 10 + 5`) and `SU(6) × U(1) ⊂ SO(12)` (`32 = 1 + 15 + 15 + 1`). -/
theorem su5_and_su6_branching_instances :
    (Module.finrank ℚ (HalfSpinPos 5) = 16 ∧ Module.finrank ℚ (WeightSubspace 5 0) = 1 ∧ Module.finrank ℚ (WeightSubspace 5 2) = 10 ∧ Module.finrank ℚ (WeightSubspace 5 4) = 5 ∧
      (∀ s ∈ fockStatesOfWeight 5 0, u1Charge 5 s = -5) ∧ (∀ s ∈ fockStatesOfWeight 5 2, u1Charge 5 s = -1) ∧ (∀ s ∈ fockStatesOfWeight 5 4, u1Charge 5 s = 3)) ∧
    (Module.finrank ℚ (HalfSpinPos 6) = 32 ∧ Module.finrank ℚ (WeightSubspace 6 0) = 1 ∧ Module.finrank ℚ (WeightSubspace 6 2) = 15 ∧ Module.finrank ℚ (WeightSubspace 6 4) = 15 ∧
      Module.finrank ℚ (WeightSubspace 6 6) = 1 ∧ (∀ s ∈ fockStatesOfWeight 6 0, u1Charge 6 s = -6) ∧ (∀ s ∈ fockStatesOfWeight 6 2, u1Charge 6 s = -2) ∧
      (∀ s ∈ fockStatesOfWeight 6 4, u1Charge 6 s = 2) ∧ (∀ s ∈ fockStatesOfWeight 6 6, u1Charge 6 s = 6)) := by
  refine ⟨⟨by rw [finrank_halfSpinPos (by decide)]; norm_num, by rw [finrank_weightSubspace]; decide, by rw [finrank_weightSubspace]; decide, by rw [finrank_weightSubspace]; decide, ?_, ?_, ?_⟩,
    ⟨by rw [finrank_halfSpinPos (by decide)]; norm_num, by rw [finrank_weightSubspace]; decide, by rw [finrank_weightSubspace]; decide, by rw [finrank_weightSubspace]; decide,
    by rw [finrank_weightSubspace]; decide, ?_, ?_, ?_, ?_⟩⟩ <;> · intro s hs; rw [u1Charge_eq, (Finset.mem_filter.mp hs).2]; norm_num
/-! ### 5. Master All-Rank Chiral Spinor Summary Theorem -/
theorem so_even_all_rank_spinor_master {k : ℕ} (hk : 3 ≤ k) :
    Module.finrank ℚ (Fock k) = 2 ^ k ∧ Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧ Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
    (∀ a b : Fin k ⊕ Fin k, gammaMat k a * gammaMat k b + gammaMat k b * gammaMat k a = (2 * etaKKBilin k a b) • (1 : Matrix (FockState k) (FockState k) ℚ)) ∧
    (∀ a b : Fin k ⊕ Fin k, chiralityOp k * spinGen k a b = spinGen k a b * chiralityOp k) ∧
    (∀ c : Fin k → ℚ, spinorQuadTracePos k c = (2 ^ (k - 3) : ℚ) * ∑ i : Fin k, c i ^ 2 ∧ spinorQuadTraceNeg k c = (2 ^ (k - 3) : ℚ) * ∑ i : Fin k, c i ^ 2 ∧
      spinorQuadTracePos k c = (2 : ℚ) ^ ((k : ℤ) - 4) * vecQuadTrace k c) ∧
    ((∀ c : Fin k → ℚ, spinorCubicTracePos k c = 0) ↔ 4 ≤ k) ∧
    (Odd k → ∀ w : Fin k → ℚ, (∃ s ∈ posChiralityStates k, spinorWeight k s = w) ↔ (∃ s ∈ negChiralityStates k, spinorWeight k s = -w)) ∧
    (Even k → ∀ w : Fin k → ℚ, (∃ s ∈ posChiralityStates k, spinorWeight k s = w) ↔ (∃ s ∈ posChiralityStates k, spinorWeight k s = -w)) ∧
    (∑ r ∈ (Finset.range (k + 1)).filter Even, Nat.choose k r = 2 ^ (k - 1) ∧ ∑ r ∈ (Finset.range (k + 1)).filter Odd, Nat.choose k r = 2 ^ (k - 1) ∧
     ∀ r : ℕ, Module.finrank ℚ (WeightSubspace k r) = Nat.choose k r) :=
  ⟨finrank_fock k, finrank_halfSpinPos (by omega), finrank_halfSpinNeg (by omega), clifford_clKK_anticomm k, chiralityOp_comm_spinGen k,
   fun c => ⟨spinorQuadTracePos_eq hk c, spinorQuadTraceNeg_eq hk c, spinorQuadTracePos_dynkin_ratio hk c⟩, so_even_cubic_anomaly_dichotomy hk,
   fun hodd => weight_negation_odd_rank hodd, fun heven => weight_negation_even_rank_pos heven, ⟨sum_choose_even (by omega), sum_choose_odd (by omega), finrank_weightSubspace k⟩⟩
end EverythingIsALie.Lie.SOEvenSpinorRepBridge
