/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.SOOddSpinorRepBridge
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-!
# All-Dimension Mod-8 Spinor Bott Periodicity for `SO(n)` (`n ≥ 3`)

Unifies the even-dimensional chiral spinor modules `HalfSpinPos k, HalfSpinNeg k` (`SO(2k)`) and
the odd-dimensional spinor module `Fock k` (`SO(2k + 1)`) to prove the complete 8-fold Bott
periodicity of orthogonal spinor bilinear forms for every dimension `n ≥ 3`:
1. Even-dimension charge conjugation `C_k` and `C'_k = C_k * Γ_*`, chirality commutation
   `Γ_* * C_k = (-1)^k • (C_k * Γ_*)`, self-dual chiral forms `C_k^±` for even `k`
   (`(C_k^±)ᵀ = (-1)^(k/2) • C_k^±`), and chiral duality `S⁻ ≅ (S⁺)*` with vanishing invariant
   self-pairings for odd `k`.
2. Unified mod-8 Bott periodicity (`SpinorRealityType`, `bottSpinorType`, and
   `spinor_bott_periodicity_all_dim`) for every `n ≥ 3`.
3. Landmark physics benchmarks (`SO(3)` through `SO(16)`) and Killing–Cartan bridge to
   `SimpleLieType.hasComplexReps` across `B_k` and `D_k`.
-/

namespace EverythingIsALie.Lie.SpinorBottPeriodicity
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
open EverythingIsALie.Lie.SOOddSpinorRepBridge
open scoped Matrix BigOperators

/-! ### 1. Chirality Commutation & Alternate Even Charge Conjugation -/

/-- Exact chirality commutation law: `Γ_* * C_k = (-1)^k • (C_k * Γ_*)`. -/
theorem chiralityOp_mul_chargeConjOdd (k : ℕ) :
    chiralityOp k * chargeConjOdd k = ((-1 : ℚ) ^ k) • (chargeConjOdd k * chiralityOp k) := by
  simpa [gammaOdd, chiralityOp] using gammaOdd_transpose_mul_chargeConjOdd k none

/-- Second even-dimensional charge-conjugation matrix `C'_k = C_k * Γ_*` on `Fock k`. -/
def chargeConjEvenAlt (k : ℕ) : Matrix (FockState k) (FockState k) ℚ := chargeConjOdd k * chiralityOp k

private lemma chiralityOp_transpose (k : ℕ) : (chiralityOp k)ᵀ = chiralityOp k := by simp [chiralityOp]
theorem chargeConjEvenAlt_transpose_mul_self (k : ℕ) : (chargeConjEvenAlt k)ᵀ * chargeConjEvenAlt k = 1 := by
  rw [chargeConjEvenAlt, Matrix.transpose_mul, chiralityOp_transpose]
  calc chiralityOp k * (chargeConjOdd k)ᵀ * (chargeConjOdd k * chiralityOp k)
      = chiralityOp k * ((chargeConjOdd k)ᵀ * chargeConjOdd k) * chiralityOp k := by simp only [Matrix.mul_assoc]
    _ = chiralityOp k * chiralityOp k := by rw [chargeConjOdd_transpose_mul_self, Matrix.mul_one]
    _ = 1 := chiralityOp_sq k
theorem chargeConjEvenAlt_transpose (k : ℕ) :
    (chargeConjEvenAlt k)ᵀ = ((-1 : ℚ) ^ (k * (k + 1) / 2 + k)) • chargeConjEvenAlt k := by
  rw [chargeConjEvenAlt, Matrix.transpose_mul, chiralityOp_transpose, chargeConjOdd_transpose,
    Matrix.mul_smul, chiralityOp_mul_chargeConjOdd, smul_smul, pow_add]
theorem chargeConjEvenAlt_mul_transpose_self (k : ℕ) : chargeConjEvenAlt k * (chargeConjEvenAlt k)ᵀ = 1 := by
  rw [chargeConjEvenAlt_transpose, Matrix.mul_smul, ← Matrix.smul_mul,
    ← chargeConjEvenAlt_transpose, chargeConjEvenAlt_transpose_mul_self]

/-- Exact `so(k, k)` invariance of `chargeConjOdd k` and `chargeConjEvenAlt k`. -/
theorem spinGen_chargeConjOdd_invariant (k : ℕ) (a b : Fin k ⊕ Fin k) :
    (spinGen k a b)ᵀ * chargeConjOdd k + chargeConjOdd k * spinGen k a b = 0 :=
  spinGenOdd_chargeConjOdd_invariant k (some a) (some b)
theorem spinGen_chargeConjEvenAlt_invariant (k : ℕ) (a b : Fin k ⊕ Fin k) :
    (spinGen k a b)ᵀ * chargeConjEvenAlt k + chargeConjEvenAlt k * spinGen k a b = 0 := by
  unfold chargeConjEvenAlt
  calc (spinGen k a b)ᵀ * (chargeConjOdd k * chiralityOp k) + chargeConjOdd k * chiralityOp k * spinGen k a b
      = ((spinGen k a b)ᵀ * chargeConjOdd k + chargeConjOdd k * spinGen k a b) * chiralityOp k := by
        rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, chiralityOp_comm_spinGen]
    _ = 0 := by rw [spinGen_chargeConjOdd_invariant, Matrix.zero_mul]

/-- Gamma-matrix transpose intertwining for `C'_k`: `(γ_a)ᵀ * C'_k = (-1)^(k + 1) • (C'_k * γ_a)`. -/
theorem gammaMat_transpose_mul_chargeConjEvenAlt (k : ℕ) (a : Fin k ⊕ Fin k) :
    (gammaMat k a)ᵀ * chargeConjEvenAlt k = ((-1 : ℚ) ^ (k + 1)) • (chargeConjEvenAlt k * gammaMat k a) := by
  have hgam : (gammaMat k a)ᵀ * chargeConjOdd k = ((-1 : ℚ) ^ k) • (chargeConjOdd k * gammaMat k a) :=
    gammaOdd_transpose_mul_chargeConjOdd k (some a)
  have hanti : gammaMat k a * chiralityOp k = -(chiralityOp k * gammaMat k a) :=
    eq_neg_of_add_eq_zero_right (chiralityOp_anticomm_gamma k a)
  unfold chargeConjEvenAlt
  rw [← Matrix.mul_assoc, hgam, Matrix.smul_mul, Matrix.mul_assoc, hanti, Matrix.mul_neg,
    smul_neg, ← neg_smul, ← Matrix.mul_assoc, pow_succ]
  congr 1; ring

/-! ### 2. Block-Diagonal & Off-Diagonal Restriction Helpers -/

private lemma chiralitySign_eq_of_chiralPred {k : ℕ} {pos : Bool} {s : FockState k}
    (hs : chiralPred pos s) : chiralitySign s = if pos then 1 else -1 := by
  cases pos
  · exact (by simpa [chiralPred] using hs : Odd (hammingWeight s)).neg_one_pow
  · exact (by simpa [chiralPred] using hs : Even (hammingWeight s)).neg_one_pow
private lemma chiralPred_not_iff {k : ℕ} {pos : Bool} {s : FockState k} :
    ¬ chiralPred pos s ↔ chiralPred (!pos) s := by
  cases pos <;> simp [chiralPred, Nat.not_even_iff_odd, Nat.not_odd_iff_even]
private lemma entry_eq_zero_of_comm {k : ℕ} {M : Matrix (FockState k) (FockState k) ℚ}
    (hM : chiralityOp k * M = M * chiralityOp k) {pos : Bool} {a c : FockState k}
    (ha : chiralPred pos a) (hc : ¬ chiralPred pos c) : M a c = 0 := by
  have hE := congrFun (congrFun hM a) c; simp only [chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal] at hE
  rw [chiralitySign_eq_of_chiralPred ha, chiralitySign_eq_of_chiralPred (chiralPred_not_iff.mp hc)] at hE
  cases pos <;> simp at hE <;> linarith
private lemma entry_eq_zero_of_anticomm {k : ℕ} {M : Matrix (FockState k) (FockState k) ℚ}
    (hM : chiralityOp k * M = -(M * chiralityOp k)) {pos : Bool} {a c : FockState k}
    (ha : chiralPred pos a) (hc : chiralPred pos c) : M a c = 0 := by
  have hE := congrFun (congrFun hM a) c
  simp only [chiralityOp, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at hE
  rw [chiralitySign_eq_of_chiralPred ha, chiralitySign_eq_of_chiralPred hc] at hE
  cases pos <;> simp at hE <;> linarith
private lemma sum_chiral_eq_sum_fock {k : ℕ} (pos : Bool) (f : FockState k → ℚ)
    (hf : ∀ c : FockState k, ¬ chiralPred pos c → f c = 0) :
    ∑ c : ChiralState k pos, f c.val = ∑ c : FockState k, f c := by
  rw [← Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates]) f]
  unfold chiralStates; rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ)]
  intro c _ hc; exact hf c (by simpa using hc)
private lemma restrictChiral_one (k : ℕ) (pos : Bool) :
    restrictChiral k pos (1 : Matrix (FockState k) (FockState k) ℚ) = 1 := by
  ext a b; by_cases h : a = b
  · subst h; simp [restrictChiral]
  · simp [restrictChiral, h, show a.val ≠ b.val from fun hv => h (Subtype.ext hv)]
private lemma restrictChiral_mul_of_comm {k : ℕ} (pos : Bool)
    {M N : Matrix (FockState k) (FockState k) ℚ} (hM : chiralityOp k * M = M * chiralityOp k) :
    restrictChiral k pos (M * N) = restrictChiral k pos M * restrictChiral k pos N := by
  ext a b; simp only [restrictChiral, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (sum_chiral_eq_sum_fock pos (fun c => M a.val c * N c b.val) fun c hc => by
    rw [entry_eq_zero_of_comm hM a.property hc, zero_mul]).symm
private lemma restrictChiral_mul_of_anticomm {k : ℕ} (pos : Bool)
    {M N : Matrix (FockState k) (FockState k) ℚ} (hM : chiralityOp k * M = -(M * chiralityOp k)) :
    restrictChiral k pos (M * N) =
      (M.submatrix (Subtype.val : ChiralState k pos → FockState k)
        (Subtype.val : ChiralState k (!pos) → FockState k)) *
      (N.submatrix (Subtype.val : ChiralState k (!pos) → FockState k)
        (Subtype.val : ChiralState k pos → FockState k)) := by
  ext a b; simp only [restrictChiral, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (sum_chiral_eq_sum_fock (!pos) (fun c => M a.val c * N c b.val) fun c hc => by
    rw [entry_eq_zero_of_anticomm hM a.property (by simpa [Bool.not_not] using chiralPred_not_iff.mp hc),
      zero_mul]).symm
private lemma dotProduct_mulVec_left {ι : Type} [Fintype ι] {κ : Type} [Fintype κ]
    (M : Matrix ι κ ℚ) (u : κ → ℚ) (w : ι → ℚ) :
    dotProduct (M.mulVec u) w = dotProduct u (Mᵀ.mulVec w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
private lemma eq_zero_of_mul_transpose_eq_one {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {M : Matrix ι κ ℚ} (hM : M * Mᵀ = 1) {u : ι → ℚ}
    (hu : ∀ v : κ → ℚ, dotProduct u (M.mulVec v) = 0) : u = 0 := by
  have hsq : ∑ s : ι, u s ^ 2 = 0 := by
    simpa [Matrix.mulVec_mulVec, hM, Matrix.one_mulVec, dotProduct, sq] using hu (Mᵀ.mulVec u)
  funext s; exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (u t)).mp hsq s (Finset.mem_univ s))

/-! ### 3. Even-Rank `SO(2k)` (`k` Even): Self-Dual Forms on `S⁺` and `S⁻` -/

/-- Restriction of `chargeConjOdd k` to the chiral half-spinor space `ChiralState k pos`. -/
def chargeConjHalf (k : ℕ) (pos : Bool) : Matrix (ChiralState k pos) (ChiralState k pos) ℚ :=
  restrictChiral k pos (chargeConjOdd k)
abbrev chargeConjHalfPos (k : ℕ) : Matrix (PosChiralState k) (PosChiralState k) ℚ := chargeConjHalf k true
abbrev chargeConjHalfNeg (k : ℕ) : Matrix (NegChiralState k) (NegChiralState k) ℚ := chargeConjHalf k false

/-- Chiral bilinear form `B_k^±(u, v) = uᵀ C_k^± v` on `HalfSpinPos k` and `HalfSpinNeg k`. -/
def spinorBilinHalf (k : ℕ) (pos : Bool) (u v : ChiralState k pos → ℚ) : ℚ :=
  dotProduct u ((chargeConjHalf k pos).mulVec v)
abbrev spinorBilinHalfPos (k : ℕ) (u v : HalfSpinPos k) : ℚ := spinorBilinHalf k true u v
abbrev spinorBilinHalfNeg (k : ℕ) (u v : HalfSpinNeg k) : ℚ := spinorBilinHalf k false u v

private lemma chargeConjOdd_comm_chirality_even {k : ℕ} (hk : Even k) :
    chiralityOp k * chargeConjOdd k = chargeConjOdd k * chiralityOp k := by
  rw [chiralityOp_mul_chargeConjOdd, hk.neg_one_pow, one_smul]
private lemma neg_one_pow_tri_even {k : ℕ} (hk : Even k) :
    ((-1 : ℚ) ^ (k * (k + 1) / 2)) = (-1 : ℚ) ^ (k / 2) := by
  rcases hk with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  have htri : (m + m) * (m + m + 1) / 2 = 2 * (m * m) + m := by
    rw [show (m + m) * (m + m + 1) = 2 * (2 * (m * m) + m) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv, htri, pow_add, pow_mul]; norm_num

/-- Exact transpose symmetry of `C_k^±` for even `k`: `(C_k^±)ᵀ = (-1)^(k/2) • C_k^±`. -/
theorem chargeConjHalf_transpose {k : ℕ} (hk : Even k) (pos : Bool) :
    (chargeConjHalf k pos)ᵀ = ((-1 : ℚ) ^ (k / 2)) • chargeConjHalf k pos := by
  ext a b; have h := congrFun (congrFun (chargeConjOdd_transpose k) a.val) b.val
  simp only [chargeConjHalf, restrictChiral, Matrix.transpose_apply, Matrix.submatrix_apply,
    Matrix.smul_apply, smul_eq_mul] at h ⊢
  rw [h, neg_one_pow_tri_even hk]
theorem chargeConjHalfPos_transpose {k : ℕ} (hk : Even k) :
    (chargeConjHalfPos k)ᵀ = ((-1 : ℚ) ^ (k / 2)) • chargeConjHalfPos k := chargeConjHalf_transpose hk true
theorem chargeConjHalfNeg_transpose {k : ℕ} (hk : Even k) :
    (chargeConjHalfNeg k)ᵀ = ((-1 : ℚ) ^ (k / 2)) • chargeConjHalfNeg k := chargeConjHalf_transpose hk false

theorem chargeConjHalf_transpose_mul_self {k : ℕ} (hk : Even k) (pos : Bool) :
    (chargeConjHalf k pos)ᵀ * chargeConjHalf k pos = 1 := by
  have hcommT : chiralityOp k * (chargeConjOdd k)ᵀ = (chargeConjOdd k)ᵀ * chiralityOp k := by
    simpa [Matrix.transpose_mul, chiralityOp_transpose] using
      (congrArg Matrix.transpose (chargeConjOdd_comm_chirality_even hk)).symm
  change restrictChiral k pos (chargeConjOdd k)ᵀ * restrictChiral k pos (chargeConjOdd k) = 1
  rw [← restrictChiral_mul_of_comm pos hcommT, chargeConjOdd_transpose_mul_self, restrictChiral_one]
theorem chargeConjHalf_mul_transpose_self {k : ℕ} (hk : Even k) (pos : Bool) :
    chargeConjHalf k pos * (chargeConjHalf k pos)ᵀ = 1 := by
  change restrictChiral k pos (chargeConjOdd k) * restrictChiral k pos (chargeConjOdd k)ᵀ = 1
  rw [← restrictChiral_mul_of_comm pos (chargeConjOdd_comm_chirality_even hk),
    chargeConjOdd_mul_transpose_self, restrictChiral_one]

theorem spinGenChiral_chargeConjHalf_invariant {k : ℕ} (hk : Even k) (pos : Bool) (a b : Fin k ⊕ Fin k) :
    (restrictChiral k pos (spinGen k a b))ᵀ * chargeConjHalf k pos +
      chargeConjHalf k pos * restrictChiral k pos (spinGen k a b) = 0 := by
  have hcommT : chiralityOp k * (spinGen k a b)ᵀ = (spinGen k a b)ᵀ * chiralityOp k := by
    simpa [Matrix.transpose_mul, chiralityOp_transpose] using
      (congrArg Matrix.transpose (chiralityOp_comm_spinGen k a b)).symm
  change restrictChiral k pos (spinGen k a b)ᵀ * restrictChiral k pos (chargeConjOdd k) +
      restrictChiral k pos (chargeConjOdd k) * restrictChiral k pos (spinGen k a b) = 0
  rw [← restrictChiral_mul_of_comm pos hcommT,
    ← restrictChiral_mul_of_comm pos (chargeConjOdd_comm_chirality_even hk)]
  ext s t; simpa [restrictChiral] using congrFun (congrFun (spinGen_chargeConjOdd_invariant k a b) s.val) t.val

theorem spinorBilinHalf_nondegenerate {k : ℕ} (hk : Even k) (pos : Bool)
    {u : ChiralState k pos → ℚ} (hu : ∀ v, spinorBilinHalf k pos u v = 0) : u = 0 :=
  eq_zero_of_mul_transpose_eq_one (chargeConjHalf_mul_transpose_self hk pos) hu
theorem spinorBilinHalf_invariant {k : ℕ} (hk : Even k) (pos : Bool) (a b : Fin k ⊕ Fin k)
    (u v : ChiralState k pos → ℚ) :
    spinorBilinHalf k pos ((restrictChiral k pos (spinGen k a b)).mulVec u) v +
      spinorBilinHalf k pos u ((restrictChiral k pos (spinGen k a b)).mulVec v) = 0 := by
  unfold spinorBilinHalf
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
    ← Matrix.add_mulVec, spinGenChiral_chargeConjHalf_invariant hk pos a b, Matrix.zero_mulVec, dotProduct_zero]
theorem spinorBilinHalf_symm {k : ℕ} (hk : Even k) (pos : Bool) (u v : ChiralState k pos → ℚ) :
    spinorBilinHalf k pos v u = ((-1 : ℚ) ^ (k / 2)) * spinorBilinHalf k pos u v := by
  unfold spinorBilinHalf
  rw [dotProduct_comm, dotProduct_mulVec_left, chargeConjHalf_transpose hk pos,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 4. Odd-Rank `SO(2k)` (`k` Odd): Chiral Duality `S⁻ ≅ (S⁺)*` & No Self-Pairing -/

/-- Off-diagonal chiral duality matrix `C_k^{+-} : S⁻ → S⁺` and cross-chiral pairing `S⁺ × S⁻ → ℚ`. -/
def chargeConjPosNeg (k : ℕ) : Matrix (PosChiralState k) (NegChiralState k) ℚ :=
  (chargeConjOdd k).submatrix Subtype.val Subtype.val
def spinorChiralDualPairing (k : ℕ) (u : HalfSpinPos k) (v : HalfSpinNeg k) : ℚ :=
  dotProduct u ((chargeConjPosNeg k).mulVec v)

private lemma chargeConjOdd_anticomm_chirality_odd {k : ℕ} (hk : Odd k) :
    chiralityOp k * chargeConjOdd k = -(chargeConjOdd k * chiralityOp k) := by
  rw [chiralityOp_mul_chargeConjOdd, hk.neg_one_pow, neg_one_smul]

theorem chargeConjHalf_eq_zero_of_odd {k : ℕ} (hk : Odd k) (pos : Bool) : chargeConjHalf k pos = 0 := by
  ext s t; exact entry_eq_zero_of_anticomm (chargeConjOdd_anticomm_chirality_odd hk) s.property t.property

theorem chargeConjPosNeg_mul_transpose_self {k : ℕ} (hk : Odd k) :
    chargeConjPosNeg k * (chargeConjPosNeg k)ᵀ = 1 := by
  have h := restrictChiral_mul_of_anticomm true (chargeConjOdd_anticomm_chirality_odd hk) (N := (chargeConjOdd k)ᵀ)
  rw [chargeConjOdd_mul_transpose_self, restrictChiral_one] at h; exact h.symm
theorem chargeConjPosNeg_transpose_mul_self {k : ℕ} (hk : Odd k) :
    (chargeConjPosNeg k)ᵀ * chargeConjPosNeg k = 1 := by
  have hantiT : chiralityOp k * (chargeConjOdd k)ᵀ = -((chargeConjOdd k)ᵀ * chiralityOp k) := by
    simpa [Matrix.transpose_mul, chiralityOp_transpose] using
      (congrArg (fun M => -Mᵀ) (chargeConjOdd_anticomm_chirality_odd hk)).symm
  have h := restrictChiral_mul_of_anticomm false hantiT (N := chargeConjOdd k)
  rw [chargeConjOdd_transpose_mul_self, restrictChiral_one] at h; exact h.symm

/-- Exact matrix-level `so(2k)` duality intertwining: `(Σ_{ab}⁺)ᵀ * C_k^{+-} + C_k^{+-} * Σ_{ab}⁻ = 0`. -/
theorem spinGen_chargeConjPosNeg_duality (k : ℕ) (a b : Fin k ⊕ Fin k) :
    (spinGenPos k a b)ᵀ * chargeConjPosNeg k + chargeConjPosNeg k * spinGenNeg k a b = 0 := by
  have hcomm := chiralityOp_comm_spinGen k a b
  have hcommT : chiralityOp k * (spinGen k a b)ᵀ = (spinGen k a b)ᵀ * chiralityOp k := by
    simpa [Matrix.transpose_mul, chiralityOp_transpose] using (congrArg Matrix.transpose hcomm).symm
  ext s t
  have hL : ((spinGenPos k a b)ᵀ * chargeConjPosNeg k) s t = ((spinGen k a b)ᵀ * chargeConjOdd k) s.val t.val := by
    simp only [spinGenPos, chargeConjPosNeg, restrictChiral, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact sum_chiral_eq_sum_fock true (fun c => (spinGen k a b)ᵀ s.val c * chargeConjOdd k c t.val)
      fun c hc => by rw [entry_eq_zero_of_comm hcommT s.property hc, zero_mul]
  have hR : (chargeConjPosNeg k * spinGenNeg k a b) s t = (chargeConjOdd k * spinGen k a b) s.val t.val := by
    simp only [spinGenNeg, chargeConjPosNeg, restrictChiral, Matrix.mul_apply, Matrix.submatrix_apply]
    exact sum_chiral_eq_sum_fock false (fun c => chargeConjOdd k s.val c * spinGen k a b c t.val) fun c hc => by
      have hcPos : chiralPred true c := by simpa using chiralPred_not_iff.mp hc
      rw [entry_eq_zero_of_comm hcomm hcPos ((chiralPred_not_iff (pos := true)).mpr t.property), mul_zero]
  simp only [Matrix.add_apply, Matrix.zero_apply, hL, hR]
  simpa using congrFun (congrFun (spinGen_chargeConjOdd_invariant k a b) s.val) t.val

/-- Explicit representation isomorphism `S⁻ ≅ (S⁺)*`: `C_k^{+-} * Σ_{ab}⁻ * (C_k^{+-})ᵀ = -(Σ_{ab}⁺)ᵀ`. -/
theorem spinGenNeg_eq_neg_transpose_spinGenPos {k : ℕ} (hk : Odd k) (a b : Fin k ⊕ Fin k) :
    chargeConjPosNeg k * spinGenNeg k a b * (chargeConjPosNeg k)ᵀ = -(spinGenPos k a b)ᵀ := by
  have h := eq_neg_of_add_eq_zero_right (spinGen_chargeConjPosNeg_duality k a b)
  calc chargeConjPosNeg k * spinGenNeg k a b * (chargeConjPosNeg k)ᵀ
      = -((spinGenPos k a b)ᵀ * chargeConjPosNeg k) * (chargeConjPosNeg k)ᵀ := by rw [h]
    _ = -((spinGenPos k a b)ᵀ * (chargeConjPosNeg k * (chargeConjPosNeg k)ᵀ)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(spinGenPos k a b)ᵀ := by rw [chargeConjPosNeg_mul_transpose_self hk, Matrix.mul_one]

theorem spinorChiralDualPairing_nondegenerate_left {k : ℕ} (hk : Odd k) {u : HalfSpinPos k}
    (hu : ∀ v : HalfSpinNeg k, spinorChiralDualPairing k u v = 0) : u = 0 :=
  eq_zero_of_mul_transpose_eq_one (chargeConjPosNeg_mul_transpose_self hk) hu
theorem spinorChiralDualPairing_nondegenerate_right {k : ℕ} (hk : Odd k) {v : HalfSpinNeg k}
    (hv : ∀ u : HalfSpinPos k, spinorChiralDualPairing k u v = 0) : v = 0 :=
  eq_zero_of_mul_transpose_eq_one (M := (chargeConjPosNeg k)ᵀ)
    (by rw [Matrix.transpose_transpose]; exact chargeConjPosNeg_transpose_mul_self hk) fun u => by
    rw [dotProduct_comm, dotProduct_mulVec_left, Matrix.transpose_transpose]; exact hv u
theorem spinorChiralDualPairing_invariant (k : ℕ) (a b : Fin k ⊕ Fin k) (u : HalfSpinPos k) (v : HalfSpinNeg k) :
    spinorChiralDualPairing k ((spinGenPos k a b).mulVec u) v +
      spinorChiralDualPairing k u ((spinGenNeg k a b).mulVec v) = 0 := by
  unfold spinorChiralDualPairing
  rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← dotProduct_add,
    ← Matrix.add_mulVec, spinGen_chargeConjPosNeg_duality k a b, Matrix.zero_mulVec, dotProduct_zero]

/-- **Obstruction to Self-Pairing for Odd `k`:**
Every `so(2k)`-invariant bilinear form on `S⁺` or `S⁻` vanishes identically when `k` is odd. -/
theorem no_invariant_self_pairing_odd_rank {k : ℕ} (hk : Odd k) (pos : Bool)
    (B : Matrix (ChiralState k pos) (ChiralState k pos) ℚ)
    (hinv : ∀ a b : Fin k ⊕ Fin k,
      (restrictChiral k pos (spinGen k a b))ᵀ * B + B * restrictChiral k pos (spinGen k a b) = 0) : B = 0 := by
  ext s t; simp only [Matrix.zero_apply]; by_contra hne
  have hwt : spinorWeight k t.val = -spinorWeight k s.val := by
    funext i; have hi := congrFun (congrFun (hinv (Sum.inl i) (Sum.inr i)) s) t
    have hdiag : restrictChiral k pos (spinGen k (Sum.inl i) (Sum.inr i)) =
        Matrix.diagonal (fun x : ChiralState k pos => spinorWeight k x.val i) := by
      ext x y; rw [← cartanSpin_eq_spinGen, restrictChiral, Matrix.submatrix_apply, cartanSpin_diagonal,
        Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, show x.val ≠ y.val from fun hv => hxy (Subtype.ext hv)]
    rw [hdiag, Matrix.diagonal_transpose, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.zero_apply] at hi
    have h0 := (mul_eq_zero.mp (show (spinorWeight k s.val i + spinorWeight k t.val i) * B s t = 0
      by linarith)).resolve_right hne
    simp only [Pi.neg_apply]; linarith
  cases pos
  · have htEq : t.val = flipAll k s.val := spinorWeight_injective k (hwt.trans (spinorWeight_flipAll k s.val).symm)
    have hsum : hammingWeight t.val + hammingWeight s.val = k := by rw [htEq]; exact hammingWeight_flipAll k s.val
    rcases (by simpa [chiralPred] using s.property : Odd (hammingWeight s.val)) with ⟨a, ha⟩
    rcases (by simpa [chiralPred] using t.property : Odd (hammingWeight t.val)) with ⟨b, hb⟩
    rcases hk with ⟨m, hm⟩; omega
  · exact chiral_non_self_dual_odd_rank hk (by simpa [posChiralityStates, chiralStates] using s.property)
      ⟨t.val, by simpa [posChiralityStates, chiralStates] using t.property, hwt⟩

/-! ### 5. Unified Mod-8 Bott Periodicity Theorem for All `n ≥ 3` -/

/-- Reality type and mod-8 Bott periodicity classification of `SO(n)` spinors. -/
inductive SpinorRealityType where | real | pseudoreal | complexChiralPair deriving DecidableEq, Repr
def bottSpinorType (n : ℕ) : SpinorRealityType :=
  match n % 8 with
  | 0 | 1 | 7 => .real | 3 | 4 | 5 => .pseudoreal | _ => .complexChiralPair
theorem bottSpinorType_period_eight (n : ℕ) : bottSpinorType (n + 8) = bottSpinorType n := by simp [bottSpinorType]
theorem bottSpinorType_real_iff (n : ℕ) : bottSpinorType n = .real ↔ n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 7 := by
  unfold bottSpinorType; have h : n % 8 < 8 := Nat.mod_lt n (by decide); set r := n % 8; interval_cases r <;> decide
theorem bottSpinorType_pseudoreal_iff (n : ℕ) : bottSpinorType n = .pseudoreal ↔ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 := by
  unfold bottSpinorType; have h : n % 8 < 8 := Nat.mod_lt n (by decide); set r := n % 8; interval_cases r <;> decide
theorem bottSpinorType_complex_iff (n : ℕ) : bottSpinorType n = .complexChiralPair ↔ n % 8 = 2 ∨ n % 8 = 6 := by
  unfold bottSpinorType; have h : n % 8 < 8 := Nat.mod_lt n (by decide); set r := n % 8; interval_cases r <;> decide

/-- Orthogonal `so(2k)`-invariant bilinear form of symmetry sign `ε ∈ {+1, -1}` on a half-spinor. -/
def IsChiralInvariantForm (k : ℕ) (pos : Bool) (B : Matrix (ChiralState k pos) (ChiralState k pos) ℚ) (ε : ℚ) : Prop :=
  Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧ Bᵀ = ε • B ∧
    ∀ a b : Fin k ⊕ Fin k, (restrictChiral k pos (spinGen k a b))ᵀ * B + B * restrictChiral k pos (spinGen k a b) = 0
/-- Orthogonal `so(2k)`-invariant chiral duality `S⁻ ≅ (S⁺)*` with no invariant self-pairing. -/
def HasChiralDualityNoSelfPairing (k : ℕ) : Prop :=
  (chargeConjPosNeg k)ᵀ * chargeConjPosNeg k = 1 ∧ chargeConjPosNeg k * (chargeConjPosNeg k)ᵀ = 1 ∧
  (∀ a b : Fin k ⊕ Fin k, (spinGenPos k a b)ᵀ * chargeConjPosNeg k + chargeConjPosNeg k * spinGenNeg k a b = 0) ∧
  (∀ (pos : Bool) (B : Matrix (ChiralState k pos) (ChiralState k pos) ℚ),
    (∀ a b : Fin k ⊕ Fin k,
      (restrictChiral k pos (spinGen k a b))ᵀ * B + B * restrictChiral k pos (spinGen k a b) = 0) → B = 0)
/-- Orthogonal `so(2k + 1)`-invariant bilinear form of symmetry sign `ε ∈ {+1, -1}` on `Fock k`. -/
def IsOddSpinorInvariantForm (k : ℕ) (B : Matrix (FockState k) (FockState k) ℚ) (ε : ℚ) : Prop :=
  Bᵀ * B = 1 ∧ B * Bᵀ = 1 ∧ Bᵀ = ε • B ∧ ∀ a b : OddIdx k, (spinGenOdd k a b)ᵀ * B + B * spinGenOdd k a b = 0

private lemma isChiralInvariantForm_of_mod4 {k : ℕ} (hk : Even k) (pos : Bool) (ε : ℚ)
    (hε : (-1 : ℚ) ^ (k / 2) = ε) : IsChiralInvariantForm k pos (chargeConjHalf k pos) ε :=
  ⟨chargeConjHalf_transpose_mul_self hk pos, chargeConjHalf_mul_transpose_self hk pos,
    by rw [chargeConjHalf_transpose hk pos, hε], spinGenChiral_chargeConjHalf_invariant hk pos⟩

/-- **Unified All-Dimension Mod-8 Spinor Bott Periodicity Theorem (`n ≥ 3`):**
Classifies every `SO(n)` (`n ≥ 3`) with explicit nondegenerate orthogonal `so(n)`-invariant
bilinear forms on `HalfSpinPos (n/2), HalfSpinNeg (n/2)` (even `n`) or `Fock (n/2)` (odd `n`). -/
theorem spinor_bott_periodicity_all_dim {n : ℕ} (hn : 3 ≤ n) :
    let k := n / 2
    (n % 8 = 0 → n = 2 * k ∧ 4 ∣ k ∧ bottSpinorType n = .real ∧
      Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧ Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
      IsChiralInvariantForm k true (chargeConjHalfPos k) 1 ∧ IsChiralInvariantForm k false (chargeConjHalfNeg k) 1 ∧
      (∀ u : HalfSpinPos k, (∀ v, spinorBilinHalfPos k u v = 0) → u = 0) ∧
      (∀ u : HalfSpinNeg k, (∀ v, spinorBilinHalfNeg k u v = 0) → u = 0)) ∧
    (n % 8 = 4 → n = 2 * k ∧ k % 4 = 2 ∧ bottSpinorType n = .pseudoreal ∧
      Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧ Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
      IsChiralInvariantForm k true (chargeConjHalfPos k) (-1) ∧ IsChiralInvariantForm k false (chargeConjHalfNeg k) (-1) ∧
      (∀ u : HalfSpinPos k, (∀ v, spinorBilinHalfPos k u v = 0) → u = 0) ∧
      (∀ u : HalfSpinNeg k, (∀ v, spinorBilinHalfNeg k u v = 0) → u = 0)) ∧
    ((n % 8 = 2 ∨ n % 8 = 6) → n = 2 * k ∧ Odd k ∧ bottSpinorType n = .complexChiralPair ∧
      Module.finrank ℚ (HalfSpinPos k) = 2 ^ (k - 1) ∧ Module.finrank ℚ (HalfSpinNeg k) = 2 ^ (k - 1) ∧
      HasChiralDualityNoSelfPairing k ∧
      (∀ u : HalfSpinPos k, (∀ v, spinorChiralDualPairing k u v = 0) → u = 0) ∧
      (∀ v : HalfSpinNeg k, (∀ u, spinorChiralDualPairing k u v = 0) → v = 0)) ∧
    ((n % 8 = 1 ∨ n % 8 = 7) → n = 2 * k + 1 ∧ bottSpinorType n = .real ∧ Module.finrank ℚ (Fock k) = 2 ^ k ∧
      IsOddSpinorInvariantForm k (chargeConjOdd k) 1 ∧ (∀ u : Fock k, (∀ v, spinorBilinOdd k u v = 0) → u = 0)) ∧
    ((n % 8 = 3 ∨ n % 8 = 5) → n = 2 * k + 1 ∧ bottSpinorType n = .pseudoreal ∧ Module.finrank ℚ (Fock k) = 2 ^ k ∧
      IsOddSpinorInvariantForm k (chargeConjOdd k) (-1) ∧ (∀ u : Fock k, (∀ v, spinorBilinOdd k u v = 0) → u = 0)) := by
  intro k; have hk1 : 1 ≤ k := by omega
  refine ⟨fun h0 => ?_, fun h4 => ?_, fun h26 => ?_, fun h17 => ?_, fun h35 => ?_⟩
  · have hkEv : Even k := ⟨k / 2, by omega⟩; have hhalfEv : Even (k / 2) := ⟨k / 4, by omega⟩
    exact ⟨by omega, ⟨k / 4, by omega⟩, (bottSpinorType_real_iff n).mpr (Or.inl h0),
      finrank_halfSpinPos hk1, finrank_halfSpinNeg hk1,
      isChiralInvariantForm_of_mod4 hkEv true 1 hhalfEv.neg_one_pow,
      isChiralInvariantForm_of_mod4 hkEv false 1 hhalfEv.neg_one_pow,
      fun _ hu => spinorBilinHalf_nondegenerate hkEv true hu, fun _ hu => spinorBilinHalf_nondegenerate hkEv false hu⟩
  · have hkEv : Even k := ⟨k / 2, by omega⟩; have hhalfOdd : Odd (k / 2) := ⟨k / 4, by omega⟩
    exact ⟨by omega, by omega, (bottSpinorType_pseudoreal_iff n).mpr (Or.inr (Or.inl h4)),
      finrank_halfSpinPos hk1, finrank_halfSpinNeg hk1,
      isChiralInvariantForm_of_mod4 hkEv true (-1) hhalfOdd.neg_one_pow,
      isChiralInvariantForm_of_mod4 hkEv false (-1) hhalfOdd.neg_one_pow,
      fun _ hu => spinorBilinHalf_nondegenerate hkEv true hu, fun _ hu => spinorBilinHalf_nondegenerate hkEv false hu⟩
  · have hkOdd : Odd k := ⟨k / 2, by omega⟩
    exact ⟨by omega, hkOdd, (bottSpinorType_complex_iff n).mpr h26,
      finrank_halfSpinPos hk1, finrank_halfSpinNeg hk1,
      ⟨chargeConjPosNeg_transpose_mul_self hkOdd, chargeConjPosNeg_mul_transpose_self hkOdd,
        spinGen_chargeConjPosNeg_duality k, no_invariant_self_pairing_odd_rank hkOdd⟩,
      fun _ hu => spinorChiralDualPairing_nondegenerate_left hkOdd hu,
      fun _ hv => spinorChiralDualPairing_nondegenerate_right hkOdd hv⟩
  · have hsym : (chargeConjOdd k)ᵀ = (1 : ℚ) • chargeConjOdd k := by
      rw [one_smul]; exact (chargeConjOdd_symmetric_iff k).mpr (by omega)
    exact ⟨by omega, (bottSpinorType_real_iff n).mpr (Or.inr h17), finrank_fock k,
      ⟨chargeConjOdd_transpose_mul_self k, chargeConjOdd_mul_transpose_self k, hsym,
        spinGenOdd_chargeConjOdd_invariant k⟩, fun _ hu => spinorBilinOdd_nondegenerate k hu⟩
  · have hskew : (chargeConjOdd k)ᵀ = (-1 : ℚ) • chargeConjOdd k := by
      rw [neg_one_smul]; exact (chargeConjOdd_skewSymmetric_iff k).mpr (by omega)
    exact ⟨by omega, (bottSpinorType_pseudoreal_iff n).mpr (by omega), finrank_fock k,
      ⟨chargeConjOdd_transpose_mul_self k, chargeConjOdd_mul_transpose_self k, hskew,
        spinGenOdd_chargeConjOdd_invariant k⟩, fun _ hu => spinorBilinOdd_nondegenerate k hu⟩

/-! ### 6. Physics Benchmarks & Killing–Cartan `SimpleLieData` Bridge -/

/-- Exact bridge between mod-8 spinor Bott periodicity and `SimpleLieType.hasComplexReps`
across the orthogonal Killing–Cartan families `B_k` (`k ≥ 2`) and `D_k` (`k ≥ 4`). -/
theorem bottSpinorType_bridge_simpleLieData :
    (∀ (k : ℕ) (hk : 2 ≤ k),
      bottSpinorType (2 * k + 1) ≠ .complexChiralPair ∧ (SimpleLieType.B k hk).hasComplexReps = false) ∧
    (∀ (k : ℕ) (hk : 4 ≤ k),
      (bottSpinorType (2 * k) = .complexChiralPair ↔ (SimpleLieType.D k hk).hasComplexReps = true) ∧
      (decide (bottSpinorType (2 * k) = .complexChiralPair) = (SimpleLieType.D k hk).hasComplexReps)) ∧
    (bottSpinorType 3 = .pseudoreal ∧ SimpleLieType.su2.hasComplexReps = false) ∧
    (bottSpinorType 6 = .complexChiralPair ∧ SimpleLieType.su4.hasComplexReps = true) ∧
    (bottSpinorType 10 = .complexChiralPair ∧ SimpleLieType.so10.hasComplexReps = true ∧
      SimpleLieType.so10.hasCubicAnomaly = false ∧ SimpleLieType.so10.hasWittenPi4Z2 = false) := by
  refine ⟨fun k hk => ⟨fun h => by rw [bottSpinorType_complex_iff] at h; omega, rfl⟩,
    fun k hk => ?_, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide, by decide, by decide⟩⟩
  have hiff : bottSpinorType (2 * k) = .complexChiralPair ↔ (SimpleLieType.D k hk).hasComplexReps = true := by
    rw [bottSpinorType_complex_iff, SimpleLieType.hasComplexReps, decide_eq_true_eq]; omega
  exact ⟨hiff, Bool.eq_iff_iff.mpr (by simpa using hiff)⟩

/-- Landmark physics dimensions `SO(3)` through `SO(16)` certified from the unified theorem. -/
theorem physics_spinor_bott_benchmarks :
    (bottSpinorType 3 = .pseudoreal ∧ Module.finrank ℚ (Fock 1) = 2 ∧
      IsOddSpinorInvariantForm 1 (chargeConjOdd 1) (-1)) ∧
    (bottSpinorType 4 = .pseudoreal ∧ Module.finrank ℚ (HalfSpinPos 2) = 2 ∧ Module.finrank ℚ (HalfSpinNeg 2) = 2 ∧
      IsChiralInvariantForm 2 true (chargeConjHalfPos 2) (-1) ∧ IsChiralInvariantForm 2 false (chargeConjHalfNeg 2) (-1)) ∧
    (bottSpinorType 5 = .pseudoreal ∧ Module.finrank ℚ (Fock 2) = 4 ∧
      IsOddSpinorInvariantForm 2 (chargeConjOdd 2) (-1)) ∧
    (bottSpinorType 6 = .complexChiralPair ∧ Module.finrank ℚ (HalfSpinPos 3) = 4 ∧
      Module.finrank ℚ (HalfSpinNeg 3) = 4 ∧ HasChiralDualityNoSelfPairing 3) ∧
    (bottSpinorType 7 = .real ∧ Module.finrank ℚ (Fock 3) = 8 ∧
      IsOddSpinorInvariantForm 3 (chargeConjOdd 3) 1) ∧
    (bottSpinorType 8 = .real ∧ Module.finrank ℚ (HalfSpinPos 4) = 8 ∧ Module.finrank ℚ (HalfSpinNeg 4) = 8 ∧
      IsChiralInvariantForm 4 true (chargeConjHalfPos 4) 1 ∧ IsChiralInvariantForm 4 false (chargeConjHalfNeg 4) 1) ∧
    (bottSpinorType 9 = .real ∧ Module.finrank ℚ (Fock 4) = 16 ∧
      IsOddSpinorInvariantForm 4 (chargeConjOdd 4) 1) ∧
    (bottSpinorType 10 = .complexChiralPair ∧ Module.finrank ℚ (HalfSpinPos 5) = 16 ∧
      Module.finrank ℚ (HalfSpinNeg 5) = 16 ∧ HasChiralDualityNoSelfPairing 5) ∧
    (bottSpinorType 12 = .pseudoreal ∧ Module.finrank ℚ (HalfSpinPos 6) = 32 ∧ Module.finrank ℚ (HalfSpinNeg 6) = 32 ∧
      IsChiralInvariantForm 6 true (chargeConjHalfPos 6) (-1) ∧ IsChiralInvariantForm 6 false (chargeConjHalfNeg 6) (-1)) ∧
    (bottSpinorType 16 = .real ∧ Module.finrank ℚ (HalfSpinPos 8) = 128 ∧ Module.finrank ℚ (HalfSpinNeg 8) = 128 ∧
      IsChiralInvariantForm 8 true (chargeConjHalfPos 8) 1 ∧ IsChiralInvariantForm 8 false (chargeConjHalfNeg 8) 1) := by
  have h3 := (spinor_bott_periodicity_all_dim (n := 3) (by decide)).2.2.2.2 (by decide)
  have h4 := (spinor_bott_periodicity_all_dim (n := 4) (by decide)).2.1 (by decide)
  have h5 := (spinor_bott_periodicity_all_dim (n := 5) (by decide)).2.2.2.2 (by decide)
  have h6 := (spinor_bott_periodicity_all_dim (n := 6) (by decide)).2.2.1 (by decide)
  have h7 := (spinor_bott_periodicity_all_dim (n := 7) (by decide)).2.2.2.1 (by decide)
  have h8 := (spinor_bott_periodicity_all_dim (n := 8) (by decide)).1 (by decide)
  have h9 := (spinor_bott_periodicity_all_dim (n := 9) (by decide)).2.2.2.1 (by decide)
  have h10 := (spinor_bott_periodicity_all_dim (n := 10) (by decide)).2.2.1 (by decide)
  have h12 := (spinor_bott_periodicity_all_dim (n := 12) (by decide)).2.1 (by decide)
  have h16 := (spinor_bott_periodicity_all_dim (n := 16) (by decide)).1 (by decide)
  exact ⟨⟨h3.2.1, h3.2.2.1, h3.2.2.2.1⟩, ⟨h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1⟩,
    ⟨h5.2.1, h5.2.2.1, h5.2.2.2.1⟩, ⟨h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2.1⟩,
    ⟨h7.2.1, h7.2.2.1, h7.2.2.2.1⟩, ⟨h8.2.2.1, h8.2.2.2.1, h8.2.2.2.2.1, h8.2.2.2.2.2.1, h8.2.2.2.2.2.2.1⟩,
    ⟨h9.2.1, h9.2.2.1, h9.2.2.2.1⟩, ⟨h10.2.2.1, h10.2.2.2.1, h10.2.2.2.2.1, h10.2.2.2.2.2.1⟩,
    ⟨h12.2.2.1, h12.2.2.2.1, h12.2.2.2.2.1, h12.2.2.2.2.2.1, h12.2.2.2.2.2.2.1⟩,
    ⟨h16.2.2.1, h16.2.2.2.1, h16.2.2.2.2.1, h16.2.2.2.2.2.1, h16.2.2.2.2.2.2.1⟩⟩

end EverythingIsALie.Lie.SpinorBottPeriodicity
