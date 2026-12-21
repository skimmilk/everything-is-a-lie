/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.SOEvenSpinorRepBridge

/-!
# All-Rank Spinor Representations of `so(2k + 1)` and Mod-4 Bott Periodicity

Extends the `2^k`-dimensional fermionic Fock module `Fock k` from `Cl(k, k)` to `Cl(k, k + 1)`
by adjoining the chirality operator `Γ_*` as the `(2k + 1)`-th Clifford generator. Proves for all
ranks `k`:
1. The `Cl(k, k + 1)` anticommutation relations and exact `so(k, k + 1)` Lie bracket closure on
   `Fock k`, together with `so(2k) ⊂ so(2k + 1)` branching into `HalfSpinPos k ⊕ HalfSpinNeg k`
   and explicit chirality mixing by the extra odd generators.
2. The all-rank spinor-to-vector quadratic Dynkin index ratio `T(S_{2^k}) / T(2k + 1) = 2^(k - 3)`
   and the identical vanishing of the cubic (and every odd) Cartan trace for every rank `k`.
3. The orthogonal `so(k, k + 1)`-invariant charge-conjugation bilinear form
   `C_k = ∏_{i : Fin k} γ_i⁻` with exact mod-4 Bott periodicity
   `C_kᵀ = (-1)^(k(k + 1)/2) • C_k` (symmetric / real for `k % 4 ∈ {0, 3}`;
   skew-symmetric / pseudoreal for `k % 4 ∈ {1, 2}`).
-/

namespace EverythingIsALie.Lie.SOOddSpinorRepBridge
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
open scoped Matrix BigOperators

/-! ### 1. All-Rank `Cl(k, k + 1)` Gammas, `so(k, k + 1)` Generators & Chirality Mixing -/

/-- Index type of size `2k + 1` extending `Fin k ⊕ Fin k` by the chirality axis `none`. -/
abbrev OddIdx (k : ℕ) : Type := Option (Fin k ⊕ Fin k)
theorem oddIdx_card (k : ℕ) : Fintype.card (OddIdx k) = 2 * k + 1 := by simp [OddIdx, two_mul]
/-- Split-signature `(k + 1, k)` Clifford generators on `Fock k` and diagonal metric `η`. -/
def gammaOdd (k : ℕ) : OddIdx k → Matrix (FockState k) (FockState k) ℚ | some a => gammaMat k a | none => chiralityOp k
def etaOdd (k : ℕ) : OddIdx k → ℚ | some a => etaKK k a | none => 1
def etaOddBilin (k : ℕ) (a b : OddIdx k) : ℚ := if a = b then etaOdd k a else 0
theorem etaOdd_signature_counts (k : ℕ) :
    (Finset.univ.filter (fun a : OddIdx k => etaOdd k a = 1)).card = k + 1 ∧
    (Finset.univ.filter (fun a : OddIdx k => etaOdd k a = -1)).card = k := by
  have hneg : (-1 : ℚ) ≠ 1 := by norm_num
  have hpos : (1 : ℚ) ≠ -1 := by norm_num
  exact ⟨by rw [Finset.card_filter, Fintype.sum_option, Fintype.sum_sum_type]; simp [etaOdd, etaKK, hneg, add_comm],
         by rw [Finset.card_filter, Fintype.sum_option, Fintype.sum_sum_type]; simp [etaOdd, etaKK, hpos]⟩
/-- **All-Rank `Cl(k, k + 1)` Relations:** `{Γ_a, Γ_b} = (2 η_{ab}) • I_{2^k}`. -/
theorem clifford_clOdd_anticomm (k : ℕ) (a b : OddIdx k) :
    gammaOdd k a * gammaOdd k b + gammaOdd k b * gammaOdd k a =
      (2 * etaOddBilin k a b) • (1 : Matrix (FockState k) (FockState k) ℚ) := by
  cases a with
  | none => cases b with
    | none => simp only [gammaOdd, etaOddBilin, etaOdd, ↓reduceIte, mul_one, chiralityOp_sq]; rw [← two_smul ℚ]
    | some y => simpa [gammaOdd, etaOddBilin] using chiralityOp_anticomm_gamma k y
  | some x => cases b with
    | none => rw [gammaOdd, gammaOdd, add_comm]; simpa [etaOddBilin] using chiralityOp_anticomm_gamma k x
    | some y => simpa [gammaOdd, etaOddBilin, etaOdd, etaKKBilin] using clifford_clKK_anticomm k x y
/-- `so(k, k + 1)` spinor generators `Σ_{ab} = (1/4) [Γ_a, Γ_b]` on `Fock k`. -/
def spinGenOdd (k : ℕ) (a b : OddIdx k) : Matrix (FockState k) (FockState k) ℚ :=
  (1 / 4 : ℚ) • (gammaOdd k a * gammaOdd k b - gammaOdd k b * gammaOdd k a)
theorem spinGenOdd_some_some (k : ℕ) (a b : Fin k ⊕ Fin k) : spinGenOdd k (some a) (some b) = spinGen k a b := rfl
theorem spinGenOdd_some_none (k : ℕ) (a : Fin k ⊕ Fin k) :
    spinGenOdd k (some a) none = (1 / 2 : ℚ) • (gammaMat k a * chiralityOp k) := by
  have hanti : chiralityOp k * gammaMat k a = -(gammaMat k a * chiralityOp k) :=
    eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k a)
  rw [spinGenOdd, gammaOdd, gammaOdd, hanti, sub_neg_eq_add, ← two_smul ℚ, smul_smul]; norm_num
private lemma gammaOdd_prod_comm_gammaOdd (k : ℕ) (a b c : OddIdx k) :
    gammaOdd k a * gammaOdd k b * gammaOdd k c - gammaOdd k c * (gammaOdd k a * gammaOdd k b) =
      (2 * etaOddBilin k b c) • gammaOdd k a - (2 * etaOddBilin k a c) • gammaOdd k b := by
  have hsw : ∀ x y, gammaOdd k x * gammaOdd k y =
      (2 * etaOddBilin k x y) • (1 : Matrix (FockState k) (FockState k) ℚ) - gammaOdd k y * gammaOdd k x :=
    fun x y => eq_sub_of_add_eq (clifford_clOdd_anticomm k x y)
  have h1 : gammaOdd k a * gammaOdd k b * gammaOdd k c = (2 * etaOddBilin k b c) • gammaOdd k a - gammaOdd k a * gammaOdd k c * gammaOdd k b := by
    rw [Matrix.mul_assoc, hsw b c, mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
  have h2 : gammaOdd k a * gammaOdd k c * gammaOdd k b = (2 * etaOddBilin k a c) • gammaOdd k b - gammaOdd k c * (gammaOdd k a * gammaOdd k b) :=
    eq_sub_of_add_eq <| by rw [← Matrix.mul_assoc, ← add_mul, hsw a c, sub_add_cancel, Matrix.smul_mul, Matrix.one_mul]
  rw [h1, h2]; abel
/-- Vector action of `Σ_{ab}` on `Γ_c` and exact `so(k, k + 1)` Lie bracket closure on `Fock k`. -/
theorem spinGenOdd_comm_gammaOdd (k : ℕ) (a b c : OddIdx k) :
    spinGenOdd k a b * gammaOdd k c - gammaOdd k c * spinGenOdd k a b =
      etaOddBilin k b c • gammaOdd k a - etaOddBilin k a c • gammaOdd k b := by
  simp only [spinGenOdd, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, sub_mul, mul_sub]
  rw [show gammaOdd k a * gammaOdd k b * gammaOdd k c - gammaOdd k b * gammaOdd k a * gammaOdd k c -
      (gammaOdd k c * (gammaOdd k a * gammaOdd k b) - gammaOdd k c * (gammaOdd k b * gammaOdd k a)) =
      (gammaOdd k a * gammaOdd k b * gammaOdd k c - gammaOdd k c * (gammaOdd k a * gammaOdd k b)) -
      (gammaOdd k b * gammaOdd k a * gammaOdd k c - gammaOdd k c * (gammaOdd k b * gammaOdd k a)) by abel,
    gammaOdd_prod_comm_gammaOdd k a b c, gammaOdd_prod_comm_gammaOdd k b a c,
    show (2 * etaOddBilin k b c) • gammaOdd k a - (2 * etaOddBilin k a c) • gammaOdd k b -
      ((2 * etaOddBilin k a c) • gammaOdd k b - (2 * etaOddBilin k b c) • gammaOdd k a) =
      (2 * etaOddBilin k b c + 2 * etaOddBilin k b c) • gammaOdd k a - (2 * etaOddBilin k a c + 2 * etaOddBilin k a c) • gammaOdd k b by
        simp only [add_smul]; abel, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

theorem soOdd_spinGen_bracket (k : ℕ) (a b c d : OddIdx k) :
    spinGenOdd k a b * spinGenOdd k c d - spinGenOdd k c d * spinGenOdd k a b =
      etaOddBilin k b c • spinGenOdd k a d - etaOddBilin k a c • spinGenOdd k b d -
      etaOddBilin k b d • spinGenOdd k a c + etaOddBilin k a d • spinGenOdd k b c := by
  have hprod : ∀ x y, spinGenOdd k a b * (gammaOdd k x * gammaOdd k y) -
      gammaOdd k x * gammaOdd k y * spinGenOdd k a b =
      etaOddBilin k b x • (gammaOdd k a * gammaOdd k y) - etaOddBilin k a x • (gammaOdd k b * gammaOdd k y) +
      etaOddBilin k b y • (gammaOdd k x * gammaOdd k a) - etaOddBilin k a y • (gammaOdd k x * gammaOdd k b) := fun x y => by
    rw [show spinGenOdd k a b * (gammaOdd k x * gammaOdd k y) - gammaOdd k x * gammaOdd k y * spinGenOdd k a b =
        (spinGenOdd k a b * gammaOdd k x - gammaOdd k x * spinGenOdd k a b) * gammaOdd k y +
        gammaOdd k x * (spinGenOdd k a b * gammaOdd k y - gammaOdd k y * spinGenOdd k a b) by
          simp only [sub_mul, mul_sub, Matrix.mul_assoc]; abel,
      spinGenOdd_comm_gammaOdd k a b x, spinGenOdd_comm_gammaOdd k a b y]
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul]; abel
  conv_lhs => rw [show spinGenOdd k c d = (1 / 4 : ℚ) • (gammaOdd k c * gammaOdd k d - gammaOdd k d * gammaOdd k c) from rfl]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub,
    show spinGenOdd k a b * (gammaOdd k c * gammaOdd k d - gammaOdd k d * gammaOdd k c) -
      (gammaOdd k c * gammaOdd k d - gammaOdd k d * gammaOdd k c) * spinGenOdd k a b =
      (spinGenOdd k a b * (gammaOdd k c * gammaOdd k d) - gammaOdd k c * gammaOdd k d * spinGenOdd k a b) -
      (spinGenOdd k a b * (gammaOdd k d * gammaOdd k c) - gammaOdd k d * gammaOdd k c * spinGenOdd k a b) by
        simp only [mul_sub, sub_mul]; abel, hprod c d, hprod d c]
  simp only [spinGenOdd, smul_sub, smul_add, smul_smul, mul_comm (1 / 4 : ℚ)]; abel

/-- Branching `so(2k) ⊂ so(2k + 1)`: even subalgebra splits `Fock k ≃ₗ[ℚ] HalfSpinPos k × HalfSpinNeg k`. -/
theorem soOdd_restrict_even_branching {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℚ (Fock k) = 2 ^ k ∧ Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧
    Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
    Module.finrank ℚ (HalfSpinPos k) + Module.finrank ℚ (HalfSpinNeg k) = Module.finrank ℚ (Fock k) ∧
    ∀ (a b : Fin k ⊕ Fin k) (v : Fock k), fockChiralEquiv k ((spinGenOdd k (some a) (some b)).mulVec v) =
      ((spinGenPos k a b).mulVec (fockChiralEquiv k v).1, (spinGenNeg k a b).mulVec (fockChiralEquiv k v).2) := by
  refine ⟨finrank_fock k, finrank_halfSpinPos hk, finrank_halfSpinNeg hk, ?_, fun a b v => fockChiralEquiv_spinGen_mulVec k a b v⟩
  rw [finrank_halfSpinPos hk, finrank_halfSpinNeg hk, finrank_fock k]; conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_two]
/-- The extra odd generators `Σ_{a, none}` anticommute with `Γ_*` and square to `(-η_a / 4) • I`. -/
theorem chiralityOp_anticomm_spinGenOdd_extra (k : ℕ) (a : Fin k ⊕ Fin k) :
    chiralityOp k * spinGenOdd k (some a) none + spinGenOdd k (some a) none * chiralityOp k = 0 := by
  have hanti : chiralityOp k * gammaMat k a = -(gammaMat k a * chiralityOp k) := eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k a)
  rw [spinGenOdd_some_none, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← Matrix.mul_assoc, hanti, neg_mul, Matrix.mul_assoc, neg_add_cancel, smul_zero]
theorem spinGenOdd_extra_sq (k : ℕ) (a : Fin k ⊕ Fin k) :
    spinGenOdd k (some a) none * spinGenOdd k (some a) none = (-(etaKK k a) / 4 : ℚ) • (1 : Matrix (FockState k) (FockState k) ℚ) := by
  have hanti : chiralityOp k * gammaMat k a = -(gammaMat k a * chiralityOp k) := eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k a)
  have hgsq : gammaMat k a * gammaMat k a = etaKK k a • (1 : Matrix (FockState k) (FockState k) ℚ) := by
    have h := clifford_clKK_anticomm k a a; simp only [etaKKBilin, ↓reduceIte] at h
    ext x y; have hxy := congrFun (congrFun h x) y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢; linarith
  calc spinGenOdd k (some a) none * spinGenOdd k (some a) none
      = (1 / 2 * (1 / 2) : ℚ) • ((gammaMat k a * chiralityOp k) * (gammaMat k a * chiralityOp k)) := by
        rw [spinGenOdd_some_none, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (1 / 2 * (1 / 2) : ℚ) • (-(gammaMat k a * gammaMat k a * (chiralityOp k * chiralityOp k))) := by
        congr 1; calc (gammaMat k a * chiralityOp k) * (gammaMat k a * chiralityOp k)
            = gammaMat k a * ((chiralityOp k * gammaMat k a) * chiralityOp k) := by simp only [Matrix.mul_assoc]
          _ = -(gammaMat k a * gammaMat k a * (chiralityOp k * chiralityOp k)) := by rw [hanti, neg_mul, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
    _ = (-(etaKK k a) / 4 : ℚ) • (1 : Matrix (FockState k) (FockState k) ℚ) := by
        rw [hgsq, chiralityOp_sq, Matrix.mul_one, ← neg_smul, smul_smul]; congr 1; ring
/-- Same-chirality diagonal blocks of `Σ_{a, none}` vanish: it purely maps `HalfSpinPos k ↔ HalfSpinNeg k`. -/
theorem restrictChiral_spinGenOdd_extra_eq_zero (k : ℕ) (pos : Bool) (a : Fin k ⊕ Fin k) :
    restrictChiral k pos (spinGenOdd k (some a) none) = 0 := by
  ext s t; have h := congrFun (congrFun (chiralityOp_anticomm_spinGenOdd_extra k a) s.val) t.val
  simp only [Matrix.add_apply, Matrix.zero_apply, chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, chiralitySign] at h
  have hsame : (-1 : ℚ) ^ hammingWeight s.val = (-1 : ℚ) ^ hammingWeight t.val := by
    cases pos
    · rw [(by simpa [chiralPred] using s.property : Odd (hammingWeight s.val)).neg_one_pow, (by simpa [chiralPred] using t.property : Odd (hammingWeight t.val)).neg_one_pow]
    · rw [(by simpa [chiralPred] using s.property : Even (hammingWeight s.val)).neg_one_pow, (by simpa [chiralPred] using t.property : Even (hammingWeight t.val)).neg_one_pow]
  have hnz : (-1 : ℚ) ^ hammingWeight s.val ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [restrictChiral, Matrix.submatrix_apply, Matrix.zero_apply]; rw [← hsame] at h
  exact (mul_eq_zero.mp (show (2 * (-1 : ℚ) ^ hammingWeight s.val) * spinGenOdd k (some a) none s.val t.val = 0 by linarith)).resolve_left (mul_ne_zero (by norm_num) hnz)
/-- Every extra generator `Σ_{a, none}` nontrivially mixes `HalfSpinPos k ↔ HalfSpinNeg k`. -/
theorem spinGenOdd_extra_mixes_chirality (k : ℕ) (a : Fin k ⊕ Fin k) (sPos : PosChiralState k) :
    ∃ sNeg : NegChiralState k, spinGenOdd k (some a) none sNeg.val sPos.val ≠ 0 ∧ spinGenOdd k (some a) none sPos.val sNeg.val ≠ 0 := by
  let M := spinGenOdd k (some a) none
  have hdiag : (M * M) sPos.val sPos.val ≠ 0 := by
    rw [show M * M = (-(etaKK k a) / 4 : ℚ) • 1 from spinGenOdd_extra_sq k a]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; cases a <;> simp [etaKK]
  rw [Matrix.mul_apply] at hdiag; obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdiag
  have hodd : Odd (hammingWeight t) := by
    by_contra hne
    have hz := congrFun (congrFun (restrictChiral_spinGenOdd_extra_eq_zero k true a) sPos) ⟨t, Nat.not_odd_iff_even.mp hne⟩
    simp only [restrictChiral, Matrix.submatrix_apply, Matrix.zero_apply] at hz; exact ht (by simp [M, hz])
  have hmul := mul_ne_zero_iff.mp ht; exact ⟨⟨t, hodd⟩, hmul.2, hmul.1⟩

/-- Nonzero chiral vectors are mapped injectively to the opposite chirality sector by every `Σ_{a, none}`. -/
theorem spinGenOdd_extra_swaps_chiral_vec (k : ℕ) (a : Fin k ⊕ Fin k) (v : Fock k) :
    ((fockChiralEquiv k v).2 = 0 → (fockChiralEquiv k ((spinGenOdd k (some a) none).mulVec v)).1 = 0 ∧
      (v ≠ 0 → (spinGenOdd k (some a) none).mulVec v ≠ 0)) ∧
    ((fockChiralEquiv k v).1 = 0 → (fockChiralEquiv k ((spinGenOdd k (some a) none).mulVec v)).2 = 0 ∧
      (v ≠ 0 → (spinGenOdd k (some a) none).mulVec v ≠ 0)) := by
  have hkill : ∀ (pos : Bool), (∀ t : ChiralState k (!pos), v t.val = 0) →
      ∀ s : ChiralState k pos, ((spinGenOdd k (some a) none).mulVec v) s.val = 0 := fun pos hv s => by
    simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : chiralPred pos t
    · have hz := congrFun (congrFun (restrictChiral_spinGenOdd_extra_eq_zero k pos a) s) ⟨t, ht⟩
      simp only [restrictChiral, Matrix.submatrix_apply, Matrix.zero_apply] at hz; rw [hz, zero_mul]
    · have hnt : chiralPred (!pos) t := by cases pos <;> simp [chiralPred, Nat.not_even_iff_odd, Nat.not_odd_iff_even] at ht ⊢ <;> exact ht
      rw [hv ⟨t, hnt⟩, mul_zero]
  have hinj : v ≠ 0 → (spinGenOdd k (some a) none).mulVec v ≠ 0 := fun hv0 hmv => by
    have h2 : ((spinGenOdd k (some a) none) * (spinGenOdd k (some a) none)).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
    rw [spinGenOdd_extra_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    have hsc : (-(etaKK k a) / 4 : ℚ) ≠ 0 := by cases a <;> simp [etaKK]
    exact hv0 ((smul_eq_zero.mp h2).resolve_left hsc)
  exact ⟨fun h2 => ⟨funext (hkill true fun t => congrFun h2 t), hinj⟩,
         fun h1 => ⟨funext (hkill false fun t => congrFun h1 t), hinj⟩⟩

/-! ### 2. All-Rank Quadratic Dynkin Index Ratio & Zero Cubic Trace (`B_k`) -/

def cartanSpinSum (k : ℕ) (c : Fin k → ℚ) : Matrix (FockState k) (FockState k) ℚ := ∑ i : Fin k, c i • cartanSpin k i
theorem cartanSpin_eq_spinGenOdd (k : ℕ) (i : Fin k) : cartanSpin k i = spinGenOdd k (some (Sum.inl i)) (some (Sum.inr i)) := cartanSpin_eq_spinGen k i
def vecGenOdd (k : ℕ) (a b : OddIdx k) : Matrix (OddIdx k) (OddIdx k) ℚ :=
  Matrix.of fun c d => (if c = a then etaOddBilin k b d else 0) - (if c = b then etaOddBilin k a d else 0)
def vecCartanOdd (k : ℕ) (c : Fin k → ℚ) : Matrix (OddIdx k) (OddIdx k) ℚ :=
  ∑ i : Fin k, c i • vecGenOdd k (some (Sum.inl i)) (some (Sum.inr i))
def vecOddQuadTrace (k : ℕ) (c : Fin k → ℚ) : ℚ := 2 * ∑ i : Fin k, c i ^ 2
theorem trace_vecCartanOdd_sq (k : ℕ) (c : Fin k → ℚ) : Matrix.trace (vecCartanOdd k c * vecCartanOdd k c) = vecOddQuadTrace k c := by
  have hentry : ∀ x y : OddIdx k, vecCartanOdd k c x y = match x, y with
      | some (Sum.inl i), some (Sum.inr j) => if i = j then -c i else 0
      | some (Sum.inr i), some (Sum.inl j) => if i = j then -c i else 0 | _, _ => 0 := fun x y => by
    unfold vecCartanOdd vecGenOdd
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, etaOddBilin, etaOdd, etaKK]
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j) <;> simp; split_ifs <;> simp
  have hsq : ∀ x : OddIdx k, (vecCartanOdd k c * vecCartanOdd k c) x x = match x with
      | some (Sum.inl i) => c i ^ 2 | some (Sum.inr i) => c i ^ 2 | none => 0 := fun x => by
    rw [Matrix.mul_apply, Fintype.sum_option, Fintype.sum_sum_type]; rcases x with _ | (i | i) <;> simp [hentry, sq]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_option, Fintype.sum_sum_type, hsq, vecOddQuadTrace, zero_add, two_mul]
/-- Full spinor Cartan quadratic and cubic traces on `Fock k`. -/
def spinorOddQuadTrace (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2
def spinorOddCubicTrace (k : ℕ) (c : Fin k → ℚ) : ℚ := ∑ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 3
theorem trace_cartanSpinSum_pow (k : ℕ) (c : Fin k → ℚ) (n : ℕ) :
    Matrix.trace ((cartanSpinSum k c) ^ n) = ∑ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ n := by
  have hdiag : cartanSpinSum k c = Matrix.diagonal (fun s : FockState k => ∑ i : Fin k, c i * spinorWeight k s i) := by
    ext a b; simp only [cartanSpinSum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, cartanSpin_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b <;> simp [hab]
  rw [hdiag, Matrix.diagonal_pow, Matrix.trace_diagonal]; simp_rw [Pi.pow_apply]

private lemma sum_fock_pair_weight (k : ℕ) (i j : Fin k) :
    ∑ s : FockState k, spinorWeight k s i * spinorWeight k s j = if i = j then (2 ^ k : ℚ) / 4 else 0 := by
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    have hsq : ∀ s : FockState k, spinorWeight k s i * spinorWeight k s i = 1 / 4 := fun s => by
      cases h : s i <;> simp [spinorWeight, h] <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, fockState_card, nsmul_eq_mul]; push_cast; ring
  · rw [if_neg hij]
    have hinv : ∀ s : FockState k, flipBit i (flipBit i s) = s := fun s => by funext l; by_cases h : l = i <;> simp [flipBit, h]
    have hneg : ∀ s : FockState k, spinorWeight k (flipBit i s) i * spinorWeight k (flipBit i s) j =
        -(spinorWeight k s i * spinorWeight k s j) := fun s => by
      have hi : spinorWeight k (flipBit i s) i = -spinorWeight k s i := by cases h : s i <;> simp [flipBit, spinorWeight, h]
      have hj : spinorWeight k (flipBit i s) j = spinorWeight k s j := by simp [flipBit, spinorWeight, Function.update_of_ne (Ne.symm hij)]
      rw [hi, hj]; ring
    set S : ℚ := ∑ s : FockState k, spinorWeight k s i * spinorWeight k s j
    have hS : S = -S := ((Finset.sum_bij (fun s _ => flipBit i s) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => by simpa [hinv] using congrArg (flipBit i) h)
      (fun s _ => ⟨flipBit i s, Finset.mem_univ _, hinv s⟩) (fun _ _ => rfl)).symm).trans
      ((Finset.sum_congr rfl fun s _ => hneg s).trans (Finset.sum_neg_distrib _))
    linarith

/-- **All-Rank `B_k` Quadratic Trace & Universal Dynkin Ratio (`T(S_{2^k}) / T(2k+1) = 2^(k-3)`):** -/
theorem spinorOddQuadTrace_eq (k : ℕ) (c : Fin k → ℚ) :
    spinorOddQuadTrace k c = (2 ^ k : ℚ) / 4 * ∑ i : Fin k, c i ^ 2 := by
  have hexp : ∀ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ 2 =
      ∑ i, ∑ j, (c i * c j) * (spinorWeight k s i * spinorWeight k s j) := fun s => by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  unfold spinorOddQuadTrace; simp_rw [hexp]; rw [Finset.sum_comm]
  trans ∑ i : Fin k, ((2 ^ k : ℚ) / 4) * c i ^ 2
  · refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]
    trans ∑ j : Fin k, (c i * c j) * if i = j then (2 ^ k : ℚ) / 4 else 0
    · exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, sum_fock_pair_weight]
    · simp [mul_ite, sq, mul_comm]
  · rw [Finset.mul_sum]

theorem spinorOddQuadTrace_dynkin_ratio (k : ℕ) (c : Fin k → ℚ) :
    spinorOddQuadTrace k c = (2 : ℚ) ^ ((k : ℤ) - 3) * vecOddQuadTrace k c := by
  rw [spinorOddQuadTrace_eq, vecOddQuadTrace, ← mul_assoc]; congr 1
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]; norm_num; ring

/-- Concrete low-rank `B_k` spinor-to-vector Dynkin ratios (`SO(3)` through `SO(11)`). -/
theorem spinorOddQuadTrace_low_rank_ratios :
    (∀ c : Fin 1 → ℚ, spinorOddQuadTrace 1 c = (1 / 4 : ℚ) * vecOddQuadTrace 1 c) ∧
    (∀ c : Fin 2 → ℚ, spinorOddQuadTrace 2 c = (1 / 2 : ℚ) * vecOddQuadTrace 2 c) ∧
    (∀ c : Fin 3 → ℚ, spinorOddQuadTrace 3 c = (1 : ℚ) * vecOddQuadTrace 3 c) ∧
    (∀ c : Fin 4 → ℚ, spinorOddQuadTrace 4 c = (2 : ℚ) * vecOddQuadTrace 4 c) ∧
    (∀ c : Fin 5 → ℚ, spinorOddQuadTrace 5 c = (4 : ℚ) * vecOddQuadTrace 5 c) := by
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;>
    rw [spinorOddQuadTrace_dynkin_ratio] <;> norm_num

/-- **All-Rank Vanishing of Odd Cartan Traces (`B_k` has zero cubic anomaly for every `k`):** -/
theorem spinorOdd_oddPow_trace_eq_zero (k m : ℕ) (c : Fin k → ℚ) :
    ∑ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ (2 * m + 1) = 0 := by
  have hneg : ∀ s : FockState k, (∑ i : Fin k, c i * spinorWeight k (flipAll k s) i) ^ (2 * m + 1) =
      -((∑ i : Fin k, c i * spinorWeight k s i) ^ (2 * m + 1)) := fun s => by
    have hsum : ∑ i : Fin k, c i * spinorWeight k (flipAll k s) i = -(∑ i : Fin k, c i * spinorWeight k s i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun (spinorWeight_flipAll k s) i; simp only [Pi.neg_apply] at hi; rw [hi]; ring
    rw [hsum, Odd.neg_pow ⟨m, rfl⟩]
  set S : ℚ := ∑ s : FockState k, (∑ i : Fin k, c i * spinorWeight k s i) ^ (2 * m + 1)
  have hS : S = -S := ((Finset.sum_bij (fun s _ => flipAll k s) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => by simpa [flipAll_involutive] using congrArg (flipAll k) h)
    (fun s _ => ⟨flipAll k s, Finset.mem_univ _, flipAll_involutive k s⟩) (fun _ _ => rfl)).symm).trans
    ((Finset.sum_congr rfl fun s _ => hneg s).trans (Finset.sum_neg_distrib _))
  linarith

theorem spinorOddCubicTrace_eq_zero (k : ℕ) (c : Fin k → ℚ) :
    spinorOddCubicTrace k c = 0 := spinorOdd_oddPow_trace_eq_zero k 1 c

/-! ### 3. All-Rank Mod-4 Bott Periodicity of the `SO(2k + 1)` Spinor Bilinear Form -/

private lemma gammaP_transpose (k : ℕ) (i : Fin k) : (gammaP k i)ᵀ = gammaP k i := by
  rw [gammaP, Matrix.transpose_add, fAnnih_eq_transpose, Matrix.transpose_transpose, add_comm]
private lemma gammaM_transpose (k : ℕ) (i : Fin k) : (gammaM k i)ᵀ = -gammaM k i := by
  rw [gammaM, Matrix.transpose_sub, fAnnih_eq_transpose, Matrix.transpose_transpose, neg_sub]
private lemma gammaM_sq (k : ℕ) (i : Fin k) : gammaM k i * gammaM k i = -(1 : Matrix (FockState k) (FockState k) ℚ) := by
  have h := clifford_clKK_anticomm k (Sum.inr i) (Sum.inr i); simp only [gammaMat, etaKKBilin, etaKK, ↓reduceIte, Sum.elim_inr] at h
  ext a b; have hab := congrFun (congrFun h a) b; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hab ⊢; linarith
private lemma gammaM_transpose_mul_self (k : ℕ) (i : Fin k) : (gammaM k i)ᵀ * gammaM k i = 1 := by rw [gammaM_transpose, neg_mul, gammaM_sq, neg_neg]
private def prodGammaM (k : ℕ) (L : List (Fin k)) : Matrix (FockState k) (FockState k) ℚ := (L.map (gammaM k)).prod
/-- Charge-conjugation / invariant bilinear form matrix `C_k = ∏_{i : Fin k} γ_i⁻` on `Fock k`. -/
def chargeConjOdd (k : ℕ) : Matrix (FockState k) (FockState k) ℚ := prodGammaM k (List.finRange k)

private lemma prodGammaM_transpose_mul_self (k : ℕ) (L : List (Fin k)) : (prodGammaM k L)ᵀ * prodGammaM k L = 1 := by
  induction L with
  | nil => simp [prodGammaM]
  | cons i t ih =>
    simp only [prodGammaM, List.map_cons, List.prod_cons, Matrix.transpose_mul]
    calc (List.map (gammaM k) t).prodᵀ * (gammaM k i)ᵀ * (gammaM k i * (List.map (gammaM k) t).prod)
        = (List.map (gammaM k) t).prodᵀ * ((gammaM k i)ᵀ * gammaM k i) * (List.map (gammaM k) t).prod := by simp only [Matrix.mul_assoc]
      _ = (prodGammaM k t)ᵀ * prodGammaM k t := by rw [gammaM_transpose_mul_self, Matrix.mul_one]; rfl
      _ = 1 := ih
/-- Orthogonality and non-vanishing of `chargeConjOdd k`. -/
theorem chargeConjOdd_transpose_mul_self (k : ℕ) : (chargeConjOdd k)ᵀ * chargeConjOdd k = 1 := prodGammaM_transpose_mul_self k (List.finRange k)
theorem chargeConjOdd_ne_zero (k : ℕ) : chargeConjOdd k ≠ 0 := by
  intro h0; have h1 := chargeConjOdd_transpose_mul_self k; rw [h0, Matrix.mul_zero] at h1
  have h := congrFun (congrFun h1 (fun _ => false)) (fun _ => false); simp at h

private lemma anticomm_prodGammaM (k : ℕ) (X : Matrix (FockState k) (FockState k) ℚ) (L : List (Fin k))
    (hX : ∀ i ∈ L, X * gammaM k i = -(gammaM k i * X)) :
    X * prodGammaM k L = ((-1 : ℚ) ^ L.length) • (prodGammaM k L * X) := by
  induction L with
  | nil => simp [prodGammaM]
  | cons i t ih =>
    have hi : X * gammaM k i = -(gammaM k i * X) := hX i (List.mem_cons_self ..)
    have ht := ih fun j hj => hX j (List.mem_cons_of_mem i hj)
    simp only [prodGammaM, List.map_cons, List.prod_cons, List.length_cons] at ht ⊢
    rw [← Matrix.mul_assoc, hi, neg_mul, Matrix.mul_assoc, ht, Matrix.mul_smul, ← neg_smul, ← Matrix.mul_assoc, pow_succ]; congr 1; ring

private lemma gammaM_mul_prodGammaM_of_mem (k : ℕ) (j : Fin k) (L : List (Fin k)) (hnd : L.Nodup) (hj : j ∈ L) :
    gammaM k j * prodGammaM k L = ((-1 : ℚ) ^ (L.length - 1)) • (prodGammaM k L * gammaM k j) := by
  induction L with
  | nil => cases hj
  | cons i t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
    simp only [prodGammaM, List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel]
    by_cases hji : j = i
    · subst hji
      have hant : ∀ l ∈ t, gammaM k j * gammaM k l = -(gammaM k l * gammaM k j) := fun l hl =>
        eq_neg_of_add_eq_zero_left <| by
          simpa [gammaMat, etaKKBilin, show j ≠ l from fun h => hit (h ▸ hl)] using clifford_clKK_anticomm k (Sum.inr j) (Sum.inr l)
      have hcomm := anticomm_prodGammaM k (gammaM k j) t hant; simp only [prodGammaM] at hcomm
      calc gammaM k j * (gammaM k j * (List.map (gammaM k) t).prod)
          = gammaM k j * (((-1 : ℚ) ^ t.length) • ((List.map (gammaM k) t).prod * gammaM k j)) := by rw [hcomm]
        _ = ((-1 : ℚ) ^ t.length) • (gammaM k j * (List.map (gammaM k) t).prod * gammaM k j) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
    · have hjt : j ∈ t := (List.mem_cons.mp hj).resolve_left hji
      have hpos : 1 ≤ t.length := List.length_pos_of_mem hjt
      have hanti : gammaM k j * gammaM k i = -(gammaM k i * gammaM k j) :=
        eq_neg_of_add_eq_zero_left <| by simpa [gammaMat, etaKKBilin, hji] using clifford_clKK_anticomm k (Sum.inr j) (Sum.inr i)
      have hrec := ih hndt hjt; simp only [prodGammaM] at hrec
      rw [← Matrix.mul_assoc, hanti, neg_mul, Matrix.mul_assoc, hrec, Matrix.mul_smul, ← neg_smul, ← Matrix.mul_assoc]
      congr 1; (conv_rhs => rw [show t.length = (t.length - 1) + 1 by omega, pow_succ]); ring

/-- Uniform transpose intertwining: `(Γ_a)ᵀ * C_k = (-1)^k • (C_k * Γ_a)` for every `a : OddIdx k`. -/
theorem gammaOdd_transpose_mul_chargeConjOdd (k : ℕ) (a : OddIdx k) :
    (gammaOdd k a)ᵀ * chargeConjOdd k = ((-1 : ℚ) ^ k) • (chargeConjOdd k * gammaOdd k a) := by
  unfold chargeConjOdd; rcases a with _ | (j | j)
  · rw [show (gammaOdd k none)ᵀ = chiralityOp k by simp [gammaOdd, chiralityOp], gammaOdd]
    simpa [List.length_finRange] using anticomm_prodGammaM k (chiralityOp k) (List.finRange k) fun i _ =>
      eq_neg_of_add_eq_zero_left (chiralityOp_anticomm_gamma k (Sum.inr i))
  · rw [show (gammaOdd k (some (Sum.inl j)))ᵀ = gammaP k j from gammaP_transpose k j, gammaOdd, gammaMat]
    simpa [List.length_finRange] using anticomm_prodGammaM k (gammaP k j) (List.finRange k) fun i _ =>
      eq_neg_of_add_eq_zero_left <| by simpa [gammaMat, etaKKBilin] using clifford_clKK_anticomm k (Sum.inl j) (Sum.inr i)
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero (Fin.pos j).ne'
    rw [show (gammaOdd k (some (Sum.inr j)))ᵀ = -gammaM k j from gammaM_transpose k j, gammaOdd, gammaMat, neg_mul,
      gammaM_mul_prodGammaM_of_mem k j (List.finRange k) (List.nodup_finRange k) (List.mem_finRange j), List.length_finRange, ← neg_smul]
    congr 1; (conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]); ring

/-- **Exact `so(k, k + 1)` Invariance:** `Σ_{ab}ᵀ * C_k + C_k * Σ_{ab} = 0` for every `a, b`. -/
theorem spinGenOdd_chargeConjOdd_invariant (k : ℕ) (a b : OddIdx k) :
    (spinGenOdd k a b)ᵀ * chargeConjOdd k + chargeConjOdd k * spinGenOdd k a b = 0 := by
  have hstep : ∀ x y : OddIdx k, (gammaOdd k x * gammaOdd k y)ᵀ * chargeConjOdd k = chargeConjOdd k * (gammaOdd k y * gammaOdd k x) := fun x y => by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, gammaOdd_transpose_mul_chargeConjOdd, Matrix.mul_smul, ← Matrix.mul_assoc,
      gammaOdd_transpose_mul_chargeConjOdd, Matrix.smul_mul, smul_smul, ← mul_pow]; norm_num [Matrix.mul_assoc]
  rw [spinGenOdd, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, sub_mul, mul_sub, hstep a b, hstep b a]
  simp only [show chargeConjOdd k * (gammaOdd k b * gammaOdd k a) - chargeConjOdd k * (gammaOdd k a * gammaOdd k b) +
    (chargeConjOdd k * (gammaOdd k a * gammaOdd k b) - chargeConjOdd k * (gammaOdd k b * gammaOdd k a)) = 0 by abel, smul_zero]

private lemma prodGammaM_transpose (k : ℕ) (L : List (Fin k)) (hnd : L.Nodup) :
    (prodGammaM k L)ᵀ = ((-1 : ℚ) ^ (L.length * (L.length + 1) / 2)) • prodGammaM k L := by
  induction L with
  | nil => simp [prodGammaM]
  | cons i t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hit, hndt⟩
    have hant : ∀ l ∈ t, gammaM k i * gammaM k l = -(gammaM k l * gammaM k i) := fun l hl =>
      eq_neg_of_add_eq_zero_left <| by
        simpa [gammaMat, etaKKBilin, show i ≠ l from fun h => hit (h ▸ hl)] using clifford_clKK_anticomm k (Sum.inr i) (Sum.inr l)
    have hrev : prodGammaM k t * gammaM k i = ((-1 : ℚ) ^ t.length) • (gammaM k i * prodGammaM k t) := by
      have h := congrArg (fun M => ((-1 : ℚ) ^ t.length) • M) (anticomm_prodGammaM k (gammaM k i) t hant)
      rw [smul_smul, ← mul_pow] at h; simpa using h.symm
    have htri : t.length * (t.length + 1) / 2 + t.length + 1 = (t.length + 1) * (t.length + 1 + 1) / 2 := by
      have h2 : (t.length + 1) * (t.length + 1 + 1) = t.length * (t.length + 1) + 2 * (t.length + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega
    simp only [prodGammaM, List.map_cons, List.prod_cons, List.length_cons, Matrix.transpose_mul]
    rw [show (List.map (gammaM k) t).prodᵀ = (prodGammaM k t)ᵀ from rfl, ih hndt, gammaM_transpose,
      Matrix.smul_mul, mul_neg, smul_neg, ← neg_smul, hrev, smul_smul]
    congr 1; rw [← htri, pow_succ, pow_add]; ring

/-- **All-Rank Bott Periodicity Sign:** `C_kᵀ = (-1)^(k(k + 1)/2) • C_k`, and `C_k * C_kᵀ = 1`. -/
theorem chargeConjOdd_transpose (k : ℕ) : (chargeConjOdd k)ᵀ = ((-1 : ℚ) ^ (k * (k + 1) / 2)) • chargeConjOdd k := by
  simpa [chargeConjOdd, List.length_finRange] using prodGammaM_transpose k (List.finRange k) (List.nodup_finRange k)
theorem chargeConjOdd_mul_transpose_self (k : ℕ) : chargeConjOdd k * (chargeConjOdd k)ᵀ = 1 := by
  rw [chargeConjOdd_transpose, Matrix.mul_smul, ← Matrix.smul_mul, ← chargeConjOdd_transpose, chargeConjOdd_transpose_mul_self]

private lemma even_tri_iff (k : ℕ) : Even (k * (k + 1) / 2) ↔ k % 4 = 0 ∨ k % 4 = 3 := by
  have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hlt : k % 4 < 4 := Nat.mod_lt k (by decide)
  set q := k / 4; set r := k % 4
  interval_cases r
  · have h : k * (k + 1) / 2 = 2 * (q * (4 * q + 1)) := by
      rw [hdiv, show (4 * q + 0) * (4 * q + 0 + 1) = 2 * (2 * (q * (4 * q + 1))) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨q * (4 * q + 1), by omega⟩⟩
  · have h : k * (k + 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
      rw [hdiv, show (4 * q + 1) * (4 * q + 1 + 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨fun ⟨m, hm⟩ => by omega, fun h => by omega⟩
  · have h : k * (k + 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
      rw [hdiv, show (4 * q + 2) * (4 * q + 2 + 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨fun ⟨m, hm⟩ => by omega, fun h => by omega⟩
  · have h : k * (k + 1) / 2 = 2 * ((4 * q + 3) * (q + 1)) := by
      rw [hdiv, show (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨fun _ => Or.inr rfl, fun _ => ⟨(4 * q + 3) * (q + 1), by omega⟩⟩

theorem chargeConjOdd_symmetric_iff (k : ℕ) : (chargeConjOdd k)ᵀ = chargeConjOdd k ↔ k % 4 = 0 ∨ k % 4 = 3 := by
  rw [chargeConjOdd_transpose, ← even_tri_iff]; constructor
  · intro h; by_contra hne; rw [(Nat.not_even_iff_odd.mp hne).neg_one_pow, neg_one_smul] at h
    exact chargeConjOdd_ne_zero k (by ext a b; have hab := congrFun (congrFun h a) b; simp at hab ⊢; linarith)
  · intro hev; rw [hev.neg_one_pow, one_smul]

theorem chargeConjOdd_skewSymmetric_iff (k : ℕ) : (chargeConjOdd k)ᵀ = -chargeConjOdd k ↔ k % 4 = 1 ∨ k % 4 = 2 := by
  rw [chargeConjOdd_transpose]
  have hodd_iff : Odd (k * (k + 1) / 2) ↔ k % 4 = 1 ∨ k % 4 = 2 := by rw [← Nat.not_even_iff_odd, even_tri_iff]; omega
  rw [← hodd_iff]; constructor
  · intro h; by_contra hno; rw [(Nat.not_odd_iff_even.mp hno).neg_one_pow, one_smul] at h
    exact chargeConjOdd_ne_zero k (by ext a b; have hab := congrFun (congrFun h a) b; simp at hab ⊢; linarith)
  · intro hodd; rw [hodd.neg_one_pow, neg_one_smul]

/-- Concrete mod-4 Bott periodicity instances from `SO(3)` (`k = 1`) through `SO(17)` (`k = 8`). -/
theorem chargeConjOdd_low_rank_bott :
    (chargeConjOdd 1)ᵀ = -chargeConjOdd 1 ∧ (chargeConjOdd 2)ᵀ = -chargeConjOdd 2 ∧
    (chargeConjOdd 3)ᵀ = chargeConjOdd 3 ∧ (chargeConjOdd 4)ᵀ = chargeConjOdd 4 ∧
    (chargeConjOdd 5)ᵀ = -chargeConjOdd 5 ∧ (chargeConjOdd 6)ᵀ = -chargeConjOdd 6 ∧
    (chargeConjOdd 7)ᵀ = chargeConjOdd 7 ∧ (chargeConjOdd 8)ᵀ = chargeConjOdd 8 :=
  ⟨(chargeConjOdd_skewSymmetric_iff 1).mpr (by decide), (chargeConjOdd_skewSymmetric_iff 2).mpr (by decide),
   (chargeConjOdd_symmetric_iff 3).mpr (by decide), (chargeConjOdd_symmetric_iff 4).mpr (by decide),
   (chargeConjOdd_skewSymmetric_iff 5).mpr (by decide), (chargeConjOdd_skewSymmetric_iff 6).mpr (by decide),
   (chargeConjOdd_symmetric_iff 7).mpr (by decide), (chargeConjOdd_symmetric_iff 8).mpr (by decide)⟩

/-- Explicit nondegenerate `so(k, k + 1)`-invariant bilinear pairing `B_k(u, v) = uᵀ C_k v` on `Fock k`. -/
def spinorBilinOdd (k : ℕ) (u v : Fock k) : ℚ := dotProduct u ((chargeConjOdd k).mulVec v)
private lemma dotProduct_mulVec_left {ι : Type} [Fintype ι] (M : Matrix ι ι ℚ) (u w : ι → ℚ) :
    dotProduct (M.mulVec u) w = dotProduct u (Mᵀ.mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem spinorBilinOdd_nondegenerate (k : ℕ) {u : Fock k} (hu : ∀ v : Fock k, spinorBilinOdd k u v = 0) : u = 0 := by
  have hsq : ∑ s : FockState k, u s ^ 2 = 0 := by
    simpa [spinorBilinOdd, Matrix.mulVec_mulVec, chargeConjOdd_mul_transpose_self, dotProduct, sq] using hu ((chargeConjOdd k)ᵀ.mulVec u)
  funext s; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (u t)).mp hsq s (Finset.mem_univ s))
theorem spinorBilinOdd_invariant (k : ℕ) (a b : OddIdx k) (u v : Fock k) :
    spinorBilinOdd k ((spinGenOdd k a b).mulVec u) v + spinorBilinOdd k u ((spinGenOdd k a b).mulVec v) = 0 := by
  unfold spinorBilinOdd; rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
    ← Matrix.add_mulVec, spinGenOdd_chargeConjOdd_invariant, Matrix.zero_mulVec, dotProduct_zero]
theorem spinorBilinOdd_symm (k : ℕ) (u v : Fock k) : spinorBilinOdd k v u = ((-1 : ℚ) ^ (k * (k + 1) / 2)) * spinorBilinOdd k u v := by
  unfold spinorBilinOdd; rw [dotProduct_comm, dotProduct_mulVec_left, chargeConjOdd_transpose, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 4. Master All-Rank `so(2k + 1)` Spinor Representation Summary Theorem -/

/-- Master summary theorem for all-rank `B_k = so(2k + 1)` spinor representations (`k ≥ 1`). -/
theorem so_odd_all_rank_spinor_master {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OddIdx k) = 2 * k + 1 ∧ Module.finrank ℚ (Fock k) = 2 ^ k ∧
    Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧ Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
    (∀ a b : OddIdx k, gammaOdd k a * gammaOdd k b + gammaOdd k b * gammaOdd k a =
      (2 * etaOddBilin k a b) • (1 : Matrix (FockState k) (FockState k) ℚ)) ∧
    (∀ a b c d : OddIdx k, spinGenOdd k a b * spinGenOdd k c d - spinGenOdd k c d * spinGenOdd k a b =
      etaOddBilin k b c • spinGenOdd k a d - etaOddBilin k a c • spinGenOdd k b d -
      etaOddBilin k b d • spinGenOdd k a c + etaOddBilin k a d • spinGenOdd k b c) ∧
    (∀ (a b : Fin k ⊕ Fin k) (v : Fock k), fockChiralEquiv k ((spinGenOdd k (some a) (some b)).mulVec v) =
      ((spinGenPos k a b).mulVec (fockChiralEquiv k v).1, (spinGenNeg k a b).mulVec (fockChiralEquiv k v).2)) ∧
    (∀ (pos : Bool) (a : Fin k ⊕ Fin k), restrictChiral k pos (spinGenOdd k (some a) none) = 0) ∧
    (∀ (a : Fin k ⊕ Fin k) (sPos : PosChiralState k), ∃ sNeg : NegChiralState k,
      spinGenOdd k (some a) none sNeg.val sPos.val ≠ 0 ∧ spinGenOdd k (some a) none sPos.val sNeg.val ≠ 0) ∧
    (∀ c : Fin k → ℚ, spinorOddQuadTrace k c = (2 ^ k : ℚ) / 4 * ∑ i : Fin k, c i ^ 2 ∧
      spinorOddQuadTrace k c = (2 : ℚ) ^ ((k : ℤ) - 3) * vecOddQuadTrace k c ∧ spinorOddCubicTrace k c = 0) ∧
    ((chargeConjOdd k)ᵀ * chargeConjOdd k = 1 ∧
      (∀ a b : OddIdx k, (spinGenOdd k a b)ᵀ * chargeConjOdd k + chargeConjOdd k * spinGenOdd k a b = 0) ∧
      (chargeConjOdd k)ᵀ = ((-1 : ℚ) ^ (k * (k + 1) / 2)) • chargeConjOdd k ∧
      ((chargeConjOdd k)ᵀ = chargeConjOdd k ↔ k % 4 = 0 ∨ k % 4 = 3) ∧
      ((chargeConjOdd k)ᵀ = -chargeConjOdd k ↔ k % 4 = 1 ∨ k % 4 = 2)) :=
  ⟨oddIdx_card k, finrank_fock k, finrank_halfSpinPos hk, finrank_halfSpinNeg hk,
   clifford_clOdd_anticomm k, soOdd_spinGen_bracket k,
   fun a b v => fockChiralEquiv_spinGen_mulVec k a b v,
   restrictChiral_spinGenOdd_extra_eq_zero k, spinGenOdd_extra_mixes_chirality k,
   fun c => ⟨spinorOddQuadTrace_eq k c, spinorOddQuadTrace_dynkin_ratio k c, spinorOddCubicTrace_eq_zero k c⟩,
   ⟨chargeConjOdd_transpose_mul_self k, spinGenOdd_chargeConjOdd_invariant k,
    chargeConjOdd_transpose k, chargeConjOdd_symmetric_iff k, chargeConjOdd_skewSymmetric_iff k⟩⟩

end EverythingIsALie.Lie.SOOddSpinorRepBridge
