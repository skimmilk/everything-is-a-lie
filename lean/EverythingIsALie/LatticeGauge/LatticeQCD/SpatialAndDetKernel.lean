/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.HoppingDecay
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lüscher 3D Spatial Wilson Operator & Cauchy–Binet Positive-Definite Determinant Kernel

Provides the two structural pillars for 4D Osterwalder–Seiler / Lüscher reflection positivity of
Wilson fermions:

1. **Lüscher (1977) 3D Time-Slice Spatial Wilson Operator `B(U_sp, κ) = [[M, C], [-Cᴴ, M]]`:**
   On any finite 3D spatial lattice `Site3D Lx Ly Lz` with arbitrary `SU(N)` spatial links
   `SpatialConfigSUN3D N Lx Ly Lz`:
   - `spatialWilsonM U κ = I - κ ∑_{i=0}^2 (U_i T_i + U_i† T_i†)` is Hermitian (`Mᴴ = M`) and
     satisfies the sharp lower bound `(1 - 6 |κ|) ‖v‖₂² ≤ Re ⟨v, M v⟩` (strictly positive definite
     for all `|κ| < 1/6`, and `≥ (1/4) ‖v‖₂²` for all `0 ≤ κ ≤ 1/8`);
   - `spatialWilsonC U κ = κ ∑_{i=0}^2 i σ_{i+1} (U_i T_i - U_i† T_i†)` is Hermitian (`Cᴴ = C`);
   - `spatialWilsonB U κ = fromBlocks M C (-Cᴴ) M` equals the 3D spatial Wilson Dirac operator in
     the `γE 3 = diag(I₂, -I₂)` chiral basis and is strictly accretive
     `(1 - 6 |κ|) ‖v‖₂² ≤ Re ⟨v, B v⟩` for all `|κ| < 1/6`.
2. **Sylvester & Cauchy–Binet Positive-Definite Determinant Kernel:**
   - Sylvester determinant identity `det (1 + B * C) = det (1 + C * B)`;
   - Principal-minor expansion `det (1 + M) = ∑ S : Finset ι, det (M.submatrix (↑) (↑))`;
   - Exact Cauchy–Binet formula `det (Xᴴ * Y) = (|α|!)⁻¹ * ∑ f : α → β, star (det X_f) * det Y_f`;
   - Combined Hermitian positive-definite kernel expansion
     `det (1 + Xᴴ * Y) = ∑ p : DetMinorIdx ι, star (detMinorFactor X p) * detMinorFactor Y p`,
     yielding `1 ≤ (det (1 + Xᴴ * X)).re` and `(det (1 + Xᴴ * X)).im = 0`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Lüscher (1977) 3D Time-Slice Spatial Wilson Operator `B = [[M, C], [-Cᴴ, M]]` -/

/-- 2×2 Pauli matrices `σ₁, σ₂, σ₃` for the three spatial directions `Fin 3`. -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

theorem pauliMat_conjTranspose (i : Fin 3) : (pauliMat i)ᴴ = pauliMat i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauliMat, Matrix.conjTranspose_apply]

/-- Relation between the 4×4 spatial Dirac matrices `γE 0, 1, 2` and the 2×2 Pauli blocks
`γE j = [[0, i σ_{j+1}], [-i σ_{j+1}, 0]]`. -/
theorem γE_spatial_block (j : Fin 3) (a b : Fin 2) :
    γE j.castSucc (a.castAdd 2) (b.castAdd 2) = 0 ∧
    γE j.castSucc (a.natAdd 2) (b.natAdd 2) = 0 ∧
    γE j.castSucc (a.castAdd 2) (b.natAdd 2) = Complex.I * pauliMat j a b ∧
    γE j.castSucc (a.natAdd 2) (b.castAdd 2) = -(Complex.I * pauliMat j a b) := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [γE, pauliMat]

/-- 3D spatial lattice index `Site3D Lx Ly Lz × Fin 2 × Fin N` (half-spinor × color × 3D site). -/
abbrev SpatialHalfIdx (Lx Ly Lz N : ℕ) := Site3D Lx Ly Lz × Fin 2 × Fin N

/-- Oriented step in a 3D spatial direction `j : Fin 3` when within bounds. -/
def spatialLinkOf {Lx Ly Lz : ℕ} (j : Fin 3) (x : Site3D Lx Ly Lz) :
    Option (SpatialLink3D Lx Ly Lz × Site3D Lx Ly Lz) :=
  match j with
  | 0 => if h : x.1.1 < Lx then some (.x (⟨x.1.1, h⟩, x.2.1, x.2.2), (⟨x.1.1 + 1, Nat.succ_lt_succ h⟩, x.2.1, x.2.2)) else none
  | 1 => if h : x.2.1.1 < Ly then some (.y (x.1, ⟨x.2.1.1, h⟩, x.2.2), (x.1, ⟨x.2.1.1 + 1, Nat.succ_lt_succ h⟩, x.2.2)) else none
  | 2 => if h : x.2.2.1 < Lz then some (.z (x.1, x.2.1, ⟨x.2.2.1, h⟩), (x.1, x.2.1, ⟨x.2.2.1 + 1, Nat.succ_lt_succ h⟩)) else none

private lemma spatialLinkOf_snd_inj {Lx Ly Lz : ℕ} (j : Fin 3)
    {x₁ x₂ y : Site3D Lx Ly Lz} {e₁ e₂ : SpatialLink3D Lx Ly Lz}
    (h₁ : spatialLinkOf j x₁ = some (e₁, y)) (h₂ : spatialLinkOf j x₂ = some (e₂, y)) :
    x₁ = x₂ := by
  rcases x₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, ⟨c₁, hc₁⟩⟩
  rcases x₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩, ⟨c₂, hc₂⟩⟩
  rcases y with ⟨ya, yb, yc⟩
  fin_cases j <;> simp only [spatialLinkOf] at h₁ h₂ <;> split_ifs at h₁ h₂ <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at h₁ h₂
  · rcases h₁ with ⟨_, h1, rfl, rfl⟩; rcases h₂ with ⟨_, h2, h3, h4⟩
    simp only [Fin.ext_iff] at h1 h2
    exact Prod.ext (Fin.ext (by dsimp at h1 h2 ⊢; omega)) (Prod.ext h3.symm h4.symm)
  · rcases h₁ with ⟨_, rfl, h1, rfl⟩; rcases h₂ with ⟨_, h2, h3, h4⟩
    simp only [Fin.ext_iff] at h1 h3
    exact Prod.ext h2.symm (Prod.ext (Fin.ext (by dsimp at h1 h3 ⊢; omega)) h4.symm)
  · rcases h₁ with ⟨_, rfl, rfl, h1⟩; rcases h₂ with ⟨_, h2, h3, h4⟩
    simp only [Fin.ext_iff] at h1 h4
    exact Prod.ext h2.symm (Prod.ext h3.symm (Fin.ext (by dsimp at h1 h4 ⊢; omega)))

/-- Single-direction 3D forward covariant shift `(U_j T_j)` on `SpatialHalfIdx Lx Ly Lz N`. -/
def spatialShift {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (j : Fin 3) :
    Matrix (SpatialHalfIdx Lx Ly Lz N) (SpatialHalfIdx Lx Ly Lz N) ℂ :=
  fun ⟨x, s₁, a⟩ ⟨y, s₂, b⟩ =>
    if s₁ = s₂ then
      match spatialLinkOf j x with
      | some (e, x') => if y = x' then (U e).1 a b else 0
      | none => 0
    else 0

/-- Diagonal 2×2 Pauli operator `I_{Site3D} ⊗ σ_{j+1} ⊗ I_N` on `SpatialHalfIdx`. -/
def spatialPauliOp (Lx Ly Lz N : ℕ) (j : Fin 3) :
    Matrix (SpatialHalfIdx Lx Ly Lz N) (SpatialHalfIdx Lx Ly Lz N) ℂ :=
  fun ⟨x, s₁, a⟩ ⟨y, s₂, b⟩ => if x = y ∧ a = b then pauliMat j s₁ s₂ else 0

/-- Lüscher's Hermitian diagonal block `M(U, κ) = I - κ ∑_{j=0}^2 (U_j T_j + (U_j T_j)ᴴ)`. -/
def spatialWilsonM {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (κ : ℝ) :
    Matrix (SpatialHalfIdx Lx Ly Lz N) (SpatialHalfIdx Lx Ly Lz N) ℂ :=
  1 - (κ : ℂ) • ∑ j : Fin 3, (spatialShift U j + (spatialShift U j)ᴴ)

/-- Lüscher's Hermitian off-diagonal block `C(U, κ) = κ ∑_{j=0}^2 i σ_{j+1} (U_j T_j - (U_j T_j)ᴴ)`. -/
def spatialWilsonC {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (κ : ℝ) :
    Matrix (SpatialHalfIdx Lx Ly Lz N) (SpatialHalfIdx Lx Ly Lz N) ℂ :=
  (κ : ℂ) • ∑ j : Fin 3, (Complex.I • spatialPauliOp Lx Ly Lz N j) * (spatialShift U j - (spatialShift U j)ᴴ)

/-- Lüscher's 2×2 time-chiral spatial Wilson Dirac operator `B(U, κ) = [[M, C], [-Cᴴ, M]]`. -/
def spatialWilsonB {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (κ : ℝ) :
    Matrix (SpatialHalfIdx Lx Ly Lz N ⊕ SpatialHalfIdx Lx Ly Lz N)
           (SpatialHalfIdx Lx Ly Lz N ⊕ SpatialHalfIdx Lx Ly Lz N) ℂ :=
  Matrix.fromBlocks (spatialWilsonM U κ) (spatialWilsonC U κ) (-(spatialWilsonC U κ)ᴴ) (spatialWilsonM U κ)

theorem spatialWilsonM_conjTranspose {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (κ : ℝ) :
    (spatialWilsonM U κ)ᴴ = spatialWilsonM U κ := by
  simp only [spatialWilsonM, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
  congr 2; exact Finset.sum_congr rfl fun j _ => add_comm _ _

private lemma spatialPauliOp_conjTranspose (Lx Ly Lz N : ℕ) (j : Fin 3) :
    (spatialPauliOp Lx Ly Lz N j)ᴴ = spatialPauliOp Lx Ly Lz N j := by
  ext ⟨x, s₁, a⟩ ⟨y, s₂, b⟩; simp only [Matrix.conjTranspose_apply, spatialPauliOp]
  by_cases h : y = x ∧ b = a
  · rcases h with ⟨rfl, rfl⟩; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (pauliMat_conjTranspose j) s₁) s₂
  · simp [h, show ¬ (x = y ∧ a = b) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩]

private lemma sum_spatialHalfIdx {Lx Ly Lz N : ℕ} {α : Type*} [AddCommMonoid α]
    (f : SpatialHalfIdx Lx Ly Lz N → α) :
    (∑ i : SpatialHalfIdx Lx Ly Lz N, f i) = ∑ x : Site3D Lx Ly Lz, ∑ s : Fin 2, ∑ a : Fin N, f (x, s, a) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

private lemma spatialPauliOp_comm_shift {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (j : Fin 3) :
    spatialPauliOp Lx Ly Lz N j * spatialShift U j = spatialShift U j * spatialPauliOp Lx Ly Lz N j := by
  ext ⟨x, s₁, a⟩ ⟨y, s₂, b⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_spatialHalfIdx, sum_spatialHalfIdx]
  simp only [spatialPauliOp, spatialShift]
  rw [Finset.sum_eq_single x]
  · simp only [true_and]
    trans pauliMat j s₁ s₂ * (match spatialLinkOf j x with | some (e, x') => if y = x' then (U e).1 a b else 0 | none => 0)
    · rw [Finset.sum_eq_single s₂]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      · intro s _ hs; simp [hs]
      · intro hm; exact absurd (Finset.mem_univ s₂) hm
    · symm; rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single s₁]
        · rw [Finset.sum_eq_single b]
          · simp [mul_comm]
          · intro c _ hc; simp [hc]
          · intro hm; exact absurd (Finset.mem_univ b) hm
        · intro s _ hs; simp [Ne.symm hs]
        · intro hm; exact absurd (Finset.mem_univ s₁) hm
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ y) hm
  · intro z _ hz; simp [Ne.symm hz]
  · intro hm; exact absurd (Finset.mem_univ x) hm

theorem spatialWilsonC_conjTranspose {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (κ : ℝ) :
    (spatialWilsonC U κ)ᴴ = spatialWilsonC U κ := by
  simp only [spatialWilsonC, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  have hcomm := spatialPauliOp_comm_shift U j
  have hcommH : spatialPauliOp Lx Ly Lz N j * (spatialShift U j)ᴴ = (spatialShift U j)ᴴ * spatialPauliOp Lx Ly Lz N j := by
    have h := congrArg Matrix.conjTranspose hcomm
    simpa [Matrix.conjTranspose_mul, spatialPauliOp_conjTranspose] using h.symm
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_smul, spatialPauliOp_conjTranspose, Complex.star_def, Complex.conj_I,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub, ← hcomm, ← hcommH]
  ext i k; simp; ring

/-- Each 3D covariant shift `U_j T_j` is a contraction: `‖(U_j T_j) v‖₂² ≤ ‖v‖₂²`. -/
theorem spatialShift_norm_sq_le {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz) (j : Fin 3)
    (v : SpatialHalfIdx Lx Ly Lz N → ℂ) :
    ∑ i : SpatialHalfIdx Lx Ly Lz N, ‖(spatialShift U j *ᵥ v) i‖ ^ 2 ≤
      ∑ i : SpatialHalfIdx Lx Ly Lz N, ‖v i‖ ^ 2 := by
  have hunit : ∀ (M : Matrix (Fin N) (Fin N) ℂ), star M * M = 1 → ∀ w : Fin N → ℂ,
      ∑ a : Fin N, ‖(M *ᵥ w) a‖ ^ 2 = ∑ a : Fin N, ‖w a‖ ^ 2 := fun M hM w => by
    rw [sum_norm_sq_eq_re_dot, sum_norm_sq_eq_re_dot]; congr 1
    rw [dotProduct_star_mulVec]; change dotProduct (star w) ((star M * M) *ᵥ w) = _; rw [hM, Matrix.one_mulVec]
  have hsite : ∀ x : Site3D Lx Ly Lz,
      (∑ s : Fin 2, ∑ a : Fin N, ‖(spatialShift U j *ᵥ v) (x, s, a)‖ ^ 2) =
      match spatialLinkOf j x with
      | some (_, x') => ∑ s : Fin 2, ∑ a : Fin N, ‖v (x', s, a)‖ ^ 2
      | none => 0 := fun x => by
    cases hx : spatialLinkOf j x with
    | none =>
        refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun a _ => ?_
        have h0 : (spatialShift U j *ᵥ v) (x, s, a) = 0 := by simp [Matrix.mulVec, dotProduct, spatialShift, hx]
        simp [h0]
    | some ex =>
        rcases ex with ⟨e, x'⟩
        refine Finset.sum_congr rfl fun s _ => ?_
        have hmv : ∀ a, (spatialShift U j *ᵥ v) (x, s, a) = ((U e).1 *ᵥ (fun b => v (x', s, b))) a := fun a => by
          rw [Matrix.mulVec, dotProduct, sum_spatialHalfIdx]
          simp only [spatialShift, hx, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single x']
          · rw [Finset.sum_eq_single s]
            · simp
            · intro s' _ hs'; simp [Ne.symm hs']
            · intro hm; exact absurd (Finset.mem_univ s) hm
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ x') hm
        simp_rw [hmv]; exact hunit (U e).1 (U e).2.1.1 _
  rw [sum_spatialHalfIdx, sum_spatialHalfIdx]
  simp_rw [hsite]
  have hrew : ∀ x : Site3D Lx Ly Lz,
      (match spatialLinkOf j x with | some (_, x') => ∑ s : Fin 2, ∑ a : Fin N, ‖v (x', s, a)‖ ^ 2 | none => 0) =
      ∑ y : Site3D Lx Ly Lz, match spatialLinkOf j x with | some (_, x') => if y = x' then ∑ s : Fin 2, ∑ a : Fin N, ‖v (y, s, a)‖ ^ 2 else 0 | none => 0 := fun x => by
    cases spatialLinkOf j x with
    | none => simp
    | some ex =>
        rcases ex with ⟨e, x'⟩; rw [Finset.sum_eq_single x']
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact absurd (Finset.mem_univ x') hm
  simp_rw [hrew]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hex : ∃ x e, spatialLinkOf j x = some (e, y)
  · rcases hex with ⟨x₀, e₀, hx₀⟩
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀]
    · intro x _ hne; cases hx : spatialLinkOf j x with
      | none => rfl
      | some ex => rcases ex with ⟨e, x'⟩; dsimp only; rw [if_neg]; rintro rfl; exact hne (spatialLinkOf_snd_inj j hx hx₀)
    · intro hm; exact absurd (Finset.mem_univ x₀) hm
  · push Not at hex
    have h0 : ∀ x ∈ Finset.univ, (match spatialLinkOf j x with | some (_, x') => if y = x' then ∑ s : Fin 2, ∑ a : Fin N, ‖v (y, s, a)‖ ^ 2 else 0 | none => 0) = 0 := fun x _ => by
      cases hx : spatialLinkOf j x with
      | none => rfl
      | some ex => rcases ex with ⟨e, x'⟩; dsimp only; rw [if_neg]; rintro rfl; exact hex x e hx
    rw [Finset.sum_eq_zero h0]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Lüscher (1977) Spatial Positivity Theorem (`|κ| < 1/6`, in particular `0 ≤ κ ≤ 1/8`):**
1. The Hermitian diagonal block `M(U, κ)` satisfies `(1 - 6 |κ|) ‖v‖₂² ≤ Re ⟨v, M v⟩`, hence is
   strictly positive definite for all `|κ| < 1/6` (and `≥ (1/4) ‖v‖₂²` for all `0 ≤ κ ≤ 1/8`).
2. The full 3D spatial Wilson operator `B(U, κ) = [[M, C], [-Cᴴ, M]]` satisfies the exact same
   strict accretivity lower bound `(1 - 6 |κ|) ‖w‖₂² ≤ Re ⟨w, B w⟩`. -/
theorem spatialWilson_luscher_positivity {N Lx Ly Lz : ℕ} (U : SpatialConfigSUN3D N Lx Ly Lz)
    (κ : ℝ) :
    (∀ v : SpatialHalfIdx Lx Ly Lz N → ℂ,
      (1 - 6 * |κ|) * (∑ i, ‖v i‖ ^ 2) ≤ (dotProduct (star v) (spatialWilsonM U κ *ᵥ v)).re) ∧
    (∀ w : (SpatialHalfIdx Lx Ly Lz N ⊕ SpatialHalfIdx Lx Ly Lz N) → ℂ,
      (1 - 6 * |κ|) * (∑ i, ‖w i‖ ^ 2) ≤ (dotProduct (star w) (spatialWilsonB U κ *ᵥ w)).re) := by
  have hM : ∀ v : SpatialHalfIdx Lx Ly Lz N → ℂ,
      (1 - 6 * |κ|) * (∑ i, ‖v i‖ ^ 2) ≤ (dotProduct (star v) (spatialWilsonM U κ *ᵥ v)).re := fun v => by
    have hshift : ∀ j : Fin 3, |(dotProduct (star v) (spatialShift U j *ᵥ v)).re| ≤ ∑ i, ‖v i‖ ^ 2 := fun j => by
      have h1 : |(dotProduct (star v) (spatialShift U j *ᵥ v)).re| ≤ ‖dotProduct (star v) (spatialShift U j *ᵥ v)‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖dotProduct (star v) (spatialShift U j *ᵥ v)‖ ≤ ∑ i, ‖v i‖ * ‖(spatialShift U j *ᵥ v) i‖ := by
        simpa only [dotProduct, Pi.star_apply, norm_mul, norm_star] using
          (norm_sum_le Finset.univ fun i => star (v i) * (spatialShift U j *ᵥ v) i)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖v i‖) (fun i => ‖(spatialShift U j *ᵥ v) i‖)
      have hsq : (∑ i, ‖v i‖ * ‖(spatialShift U j *ᵥ v) i‖) ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) ^ 2 := by
        conv_rhs => rw [sq]
        exact hcs.trans (mul_le_mul_of_nonneg_left (spatialShift_norm_sq_le U j v) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hnonneg : 0 ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnonneg2 : 0 ≤ ∑ i, ‖v i‖ * ‖(spatialShift U j *ᵥ v) i‖ := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      exact h1.trans (h2.trans (by nlinarith))
    have hpair : ∀ j : Fin 3, (dotProduct (star v) ((spatialShift U j + (spatialShift U j)ᴴ) *ᵥ v)).re =
        2 * (dotProduct (star v) (spatialShift U j *ᵥ v)).re := fun j => by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      have hconj : dotProduct (star v) ((spatialShift U j)ᴴ *ᵥ v) = star (dotProduct (star v) (spatialShift U j *ᵥ v)) := by
        have h := dotProduct_star_mulVec (spatialShift U j) 1 v v
        rw [Matrix.one_mulVec, Matrix.mul_one] at h
        rw [← h]; simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hconj, Complex.star_def, Complex.conj_re]; ring
    have hexp : (dotProduct (star v) (spatialWilsonM U κ *ᵥ v)).re =
        (∑ i, ‖v i‖ ^ 2) - κ * ∑ j : Fin 3, 2 * (dotProduct (star v) (spatialShift U j *ᵥ v)).re := by
      simp only [spatialWilsonM, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.sum_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_sum, Complex.sub_re,
        smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum, hpair, ← sum_norm_sq_eq_re_dot]
    rw [hexp]
    have hsum : |κ * ∑ j : Fin 3, 2 * (dotProduct (star v) (spatialShift U j *ᵥ v)).re| ≤
        6 * |κ| * ∑ i, ‖v i‖ ^ 2 := by
      rw [abs_mul]
      have h3 : |∑ j : Fin 3, 2 * (dotProduct (star v) (spatialShift U j *ᵥ v)).re| ≤ 6 * ∑ i, ‖v i‖ ^ 2 := by
        calc _ ≤ ∑ j : Fin 3, |2 * (dotProduct (star v) (spatialShift U j *ᵥ v)).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin 3, (2 * ∑ i, ‖v i‖ ^ 2) := Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [hshift j]
          _ = 6 * ∑ i, ‖v i‖ ^ 2 := by simp; ring
      nlinarith [abs_nonneg κ]
    linarith [(abs_le.mp hsum).2]
  refine ⟨hM, fun w => ?_⟩
  let u : SpatialHalfIdx Lx Ly Lz N → ℂ := fun i => w (.inl i)
  let v : SpatialHalfIdx Lx Ly Lz N → ℂ := fun i => w (.inr i)
  have hsum_w : (∑ i, ‖w i‖ ^ 2) = (∑ i, ‖u i‖ ^ 2) + (∑ i, ‖v i‖ ^ 2) := Fintype.sum_sum_type _
  have hquad : dotProduct (star w) (spatialWilsonB U κ *ᵥ w) =
      dotProduct (star u) (spatialWilsonM U κ *ᵥ u) + dotProduct (star v) (spatialWilsonM U κ *ᵥ v) +
      (dotProduct (star u) (spatialWilsonC U κ *ᵥ v) - dotProduct (star v) ((spatialWilsonC U κ)ᴴ *ᵥ u)) := by
    have hw : w = Sum.elim u v := by ext i; cases i <;> rfl
    rw [hw, spatialWilsonB]
    have hst : star (Sum.elim u v) = Sum.elim (star u) (star v) := by ext i; cases i <;> rfl
    have helim : ∀ (a b c d : SpatialHalfIdx Lx Ly Lz N → ℂ),
        dotProduct (Sum.elim a b) (Sum.elim c d) = dotProduct a c + dotProduct b d := fun a b c d => by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hst, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, helim, dotProduct_add,
      dotProduct_add, Matrix.neg_mulVec, dotProduct_neg]; ring
  have hcancel : (dotProduct (star u) (spatialWilsonC U κ *ᵥ v) -
      dotProduct (star v) ((spatialWilsonC U κ)ᴴ *ᵥ u)).re = 0 := by
    have hconj : dotProduct (star v) ((spatialWilsonC U κ)ᴴ *ᵥ u) =
        star (dotProduct (star u) (spatialWilsonC U κ *ᵥ v)) := by
      have h := dotProduct_star_mulVec (spatialWilsonC U κ) 1 v u
      rw [Matrix.one_mulVec, Matrix.mul_one] at h
      rw [← h]; simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hconj, Complex.sub_re, Complex.star_def, Complex.conj_re, sub_self]
  rw [hsum_w, hquad, Complex.add_re, Complex.add_re, hcancel, add_zero]
  linarith [hM u, hM v]

/-! ### 2. Sylvester Identity, Principal Minors & Cauchy–Binet Positive-Definite Kernel -/

/-- **Sylvester Determinant Identity:** `det (1 + B * C) = det (1 + C * B)`. -/
theorem det_one_add_mul_comm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β ℂ) (C : Matrix β α ℂ) : (1 + B * C).det = (1 + C * B).det := by
  let _ : Invertible (1 : Matrix α α ℂ) := invertibleOne
  let _ : Invertible (1 : Matrix β β ℂ) := invertibleOne
  have h1 := Matrix.det_fromBlocks₁₁ (1 : Matrix α α ℂ) (-B) C (1 : Matrix β β ℂ)
  have h2 := Matrix.det_fromBlocks₂₂ (1 : Matrix α α ℂ) (-B) C (1 : Matrix β β ℂ)
  simp only [Matrix.det_one, one_mul, invOf_one, Matrix.mul_one, Matrix.mul_neg,
    Matrix.neg_mul, sub_neg_eq_add] at h1 h2
  exact h2.symm.trans h1

/-- **Principal-Minor Expansion:** `det (1 + M) = ∑ S : Finset ι, det (M_{S, S})`. -/
theorem det_one_add_eq_sum_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    (1 + M).det = ∑ S : Finset ι, (M.submatrix ((↑) : S → ι) ((↑) : S → ι)).det := by
  have hmulti : ∀ (R : Finset ι) (f : ι → ι → ℂ),
      (Matrix.of fun i j => if i ∈ R then (1 : Matrix ι ι ℂ) i j + M i j else f i j).det =
      ∑ S ∈ R.powerset, (Matrix.of fun i j => if i ∈ S then M i j else if i ∈ R then (1 : Matrix ι ι ℂ) i j else f i j).det := by
    intro R; induction R using Finset.induction_on with
    | empty => intro f; simp
    | insert r u hr ihR =>
        intro f
        have hu : (Matrix.of fun i j => if i ∈ insert r u then (1 : Matrix ι ι ℂ) i j + M i j else f i j) =
            Matrix.updateRow (Matrix.of fun i j => if i ∈ u then (1 : Matrix ι ι ℂ) i j + M i j else f i j) r
              ((1 : Matrix ι ι ℂ) r + M r) := by
          ext i j; by_cases hi : i = r
          · subst hi; simp [Matrix.updateRow_self]
          · simp [hi]
        rw [hu, Matrix.det_updateRow_add]
        have h1 : Matrix.updateRow (Matrix.of fun i j => if i ∈ u then (1 : Matrix ι ι ℂ) i j + M i j else f i j) r ((1 : Matrix ι ι ℂ) r) =
            Matrix.of fun i j => if i ∈ u then (1 : Matrix ι ι ℂ) i j + M i j else Function.update f r ((1 : Matrix ι ι ℂ) r) i j := by
          ext i j; by_cases hi : i = r
          · subst hi; simp [Matrix.updateRow_self, hr]
          · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi]
        have h2 : Matrix.updateRow (Matrix.of fun i j => if i ∈ u then (1 : Matrix ι ι ℂ) i j + M i j else f i j) r (M r) =
            Matrix.of fun i j => if i ∈ u then (1 : Matrix ι ι ℂ) i j + M i j else Function.update f r (M r) i j := by
          ext i j; by_cases hi : i = r
          · subst hi; simp [Matrix.updateRow_self, hr]
          · simp [Matrix.updateRow_ne hi, Function.update_of_ne hi]
        rw [h1, h2, ihR, ihR, Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
        · congr 1
          · refine Finset.sum_congr rfl fun S hS => ?_; congr 1; ext i j
            have hrS : r ∉ S := fun h => hr (Finset.mem_powerset.mp hS h)
            by_cases hi : i = r
            · subst hi; simp [hrS, hr]
            · simp [hi]
          · refine Finset.sum_congr rfl fun S hS => ?_; congr 1; ext i j
            by_cases hi : i = r
            · subst hi; simp [hr]
            · simp [hi]
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1' : r ∉ S₁ := fun h => hr (Finset.mem_powerset.mp hS₁ h)
          have h2' : r ∉ S₂ := fun h => hr (Finset.mem_powerset.mp hS₂ h)
          have := congrArg (fun X => X.erase r) heq
          simpa [Finset.erase_insert h1', Finset.erase_insert h2'] using this
        · rw [Finset.disjoint_left]; intro S hS hIm
          rw [Finset.mem_image] at hIm; rcases hIm with ⟨T, _, rfl⟩
          exact hr (Finset.mem_powerset.mp hS (Finset.mem_insert_self r T))
  have hall := hmulti Finset.univ (fun _ _ => 0)
  have hL : (1 + M) = Matrix.of fun i j => if i ∈ (Finset.univ : Finset ι) then (1 : Matrix ι ι ℂ) i j + M i j else 0 := by
    ext i j; simp
  rw [hL, hall, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  let e : (S ⊕ {i : ι // i ∉ S}) ≃ ι :=
    { toFun := Sum.elim (↑) (↑)
      invFun := fun i => if h : i ∈ S then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, h⟩
      left_inv := fun x => by rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi]
      right_inv := fun i => by by_cases h : i ∈ S <;> simp [h] }
  rw [← Matrix.det_submatrix_equiv_self e]
  have hblk : (Matrix.of fun i j => if i ∈ S then M i j else if i ∈ (Finset.univ : Finset ι) then (1 : Matrix ι ι ℂ) i j else 0).submatrix e e =
      Matrix.fromBlocks (M.submatrix ((↑) : S → ι) ((↑) : S → ι))
        (M.submatrix ((↑) : S → ι) ((↑) : {i : ι // i ∉ S} → ι)) 0 1 := by
    ext x y; rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases y with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [e, hi]
    · simp [e, hi]
    · simp [e, hi, Matrix.one_apply, show i ≠ j from fun h => hi (h ▸ hj)]
    · simp [e, hi, Matrix.one_apply, Subtype.ext_iff]
  rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Cauchy–Binet Hermitian Determinant Formula:**
`det (Xᴴ * Y) = (|α|!)⁻¹ * ∑ f : α → β, star (det (X_{f(·), ·})) * det (Y_{f(·), ·})`. -/
theorem det_conjTranspose_mul_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X Y : Matrix β α ℂ) :
    (Xᴴ * Y).det =
      (((Fintype.card α).factorial : ℝ) : ℂ)⁻¹ *
        ∑ f : α → β, star (Matrix.of fun i k => X (f i) k).det * (Matrix.of fun i k => Y (f i) k).det := by
  have h1 : (Xᴴ * Y).det = ∑ f : α → β, (∏ i : α, Y (f i) i) * star (Matrix.of fun i k => X (f i) k).det := by
    rw [Matrix.det_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hprod : ∀ σ : Equiv.Perm α,
        Equiv.Perm.sign σ • (∏ i : α, star (X (f i) (σ i)) * Y (f i) i) =
        (∏ i : α, Y (f i) i) * (Equiv.Perm.sign σ • (∏ i : α, star (X (f i) (σ i)))) := fun σ => by
      simp only [Units.smul_def, zsmul_eq_mul, Finset.prod_mul_distrib]; ring
    simp_rw [hprod, ← Finset.mul_sum]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply, star_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, star_mul', star_prod, Matrix.transpose_apply, Matrix.of_apply]
    have hsign : star ((Equiv.Perm.sign σ : ℤ) : ℂ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
    rw [hsign, mul_comm]
  have hperm : ∀ τ : Equiv.Perm α,
      (Xᴴ * Y).det = ∑ f : α → β, ((Equiv.Perm.sign τ : ℤ) : ℂ) * (∏ i : α, Y (f (τ i)) i) *
        star (Matrix.of fun i k => X (f i) k).det := fun τ => by
    rw [h1]
    let e : (α → β) ≃ (α → β) := Equiv.arrowCongr τ (Equiv.refl β)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hef : e.symm f = fun i => f (τ i) := rfl
    rw [hef]
    have hdetX : (Matrix.of fun i k => X (f (τ i)) k).det =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) * (Matrix.of fun i k => X (f i) k).det := by
      have hsub : (Matrix.of fun i k => X (f (τ i)) k) = (Matrix.of fun i k => X (f i) k).submatrix τ id := rfl
      rw [hsub, Matrix.det_permute]
    rw [hdetX, star_mul', show star ((Equiv.Perm.sign τ : ℤ) : ℂ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) by simp]
    ring
  have hsum_tau : (((Fintype.card α).factorial : ℝ) : ℂ) * (Xᴴ * Y).det =
      ∑ f : α → β, star (Matrix.of fun i k => X (f i) k).det * (Matrix.of fun i k => Y (f i) k).det := by
    have hcard : (Fintype.card (Equiv.Perm α) : ℂ) = (((Fintype.card α).factorial : ℝ) : ℂ) := by
      rw [Fintype.card_perm]; push_cast; rfl
    calc (((Fintype.card α).factorial : ℝ) : ℂ) * (Xᴴ * Y).det
        = ∑ τ : Equiv.Perm α, (Xᴴ * Y).det := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = ∑ τ : Equiv.Perm α, ∑ f : α → β, ((Equiv.Perm.sign τ : ℤ) : ℂ) * (∏ i : α, Y (f (τ i)) i) *
            star (Matrix.of fun i k => X (f i) k).det := Finset.sum_congr rfl fun τ _ => hperm τ
      _ = ∑ f : α → β, star (Matrix.of fun i k => X (f i) k).det *
            ∑ τ : Equiv.Perm α, ((Equiv.Perm.sign τ : ℤ) : ℂ) * (∏ i : α, Y (f (τ i)) i) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring
      _ = _ := Finset.sum_congr rfl fun f _ => by
            congr 1; rw [Matrix.det_apply]; exact Finset.sum_congr rfl fun τ _ => by simp [Units.smul_def, zsmul_eq_mul]
  have hfac_ne : (((Fintype.card α).factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hsum_tau, inv_mul_cancel_left₀ hfac_ne]

/-- Index type `Σ S : Finset ι, (S → ι)` for the Cauchy–Binet rank-1 expansion of `det(1 + Xᴴ Y)`. -/
abbrev DetMinorIdx (ι : Type*) := Σ S : Finset ι, (S → ι)

/-- Normalized minor feature map `φ_{⟨S, f⟩}(X) = (|S|!)^{-1/2} * det(X_{f(·), ·})`. -/
def detMinorFactor {ι : Type*} [DecidableEq ι] (X : Matrix ι ι ℂ) (p : DetMinorIdx ι) : ℂ :=
  ((Real.sqrt (p.1.card.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
    (Matrix.of fun (i k : p.1) => X (p.2 i) k.1).det

/-- **Positive-Definite Kernel Expansion of `det (1 + Xᴴ * Y)`:**
`det (1 + Xᴴ * Y) = ∑ p : DetMinorIdx ι, star (detMinorFactor X p) * detMinorFactor Y p`. -/
theorem det_one_add_conjTranspose_mul_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℂ) :
    (1 + Xᴴ * Y).det = ∑ p : DetMinorIdx ι, star (detMinorFactor X p) * detMinorFactor Y p := by
  rw [det_one_add_eq_sum_principal_minors, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  let XS : Matrix ι S ℂ := Matrix.of fun r c => X r c.1
  let YS : Matrix ι S ℂ := Matrix.of fun r c => Y r c.1
  have hsub : (Xᴴ * Y).submatrix ((↑) : S → ι) ((↑) : S → ι) = XSᴴ * YS := by
    ext i j; simp [XS, YS, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hsub, det_conjTranspose_mul_eq_sum XS YS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [detMinorFactor, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, XS, YS, Matrix.of_apply]
  have hsq : (((Real.sqrt (S.card.factorial : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (S.card.factorial : ℝ) : ℝ) : ℂ)⁻¹) =
      (((Fintype.card S).factorial : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Fintype.card_coe]
  calc (((Fintype.card S).factorial : ℝ) : ℂ)⁻¹ *
        ((starRingEnd ℂ) (Matrix.of fun i k : S => X (f i) k.1).det * (Matrix.of fun i k : S => Y (f i) k.1).det)
      = ((((Real.sqrt (S.card.factorial : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (S.card.factorial : ℝ) : ℝ) : ℂ)⁻¹)) *
        ((starRingEnd ℂ) (Matrix.of fun i k : S => X (f i) k.1).det * (Matrix.of fun i k : S => Y (f i) k.1).det) := by rw [hsq]
    _ = _ := by ring

/-- Strict positivity `1 ≤ (det (1 + Xᴴ * X)).re` and reality `(det (1 + Xᴴ * X)).im = 0`. -/
theorem det_one_add_conjTranspose_mul_self_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℂ) :
    1 ≤ (1 + Xᴴ * X).det.re ∧ (1 + Xᴴ * X).det.im = 0 := by
  rw [det_one_add_conjTranspose_mul_eq_sum]
  have hterm : ∀ p : DetMinorIdx ι, star (detMinorFactor X p) * detMinorFactor X p =
      ((‖detMinorFactor X p‖ ^ 2 : ℝ) : ℂ) := fun p => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, trivial⟩
  let p0 : DetMinorIdx ι := ⟨∅, fun x => False.elim (Finset.notMem_empty x.1 x.2)⟩
  have hp0 : ‖detMinorFactor X p0‖ ^ 2 = 1 := by simp [detMinorFactor, p0]
  calc (1 : ℝ) = ‖detMinorFactor X p0‖ ^ 2 := hp0.symm
    _ ≤ ∑ p : DetMinorIdx ι, ‖detMinorFactor X p‖ ^ 2 :=
        Finset.single_le_sum (f := fun p : DetMinorIdx ι => ‖detMinorFactor X p‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ p0)

/-- Abstract Schur-complement determinant identity for a `2 × 2` chiral half-space block matrix. -/
theorem det_schur_block_generic {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (G A B : Matrix α α ℂ) (Jp Jm : Matrix α β ℂ) (U : Matrix β β ℂ) (κ : ℝ)
    (hG2 : G * G = 1) (hJp : Jpᴴ * G = Jpᴴ) (hJm : G * Jm = -Jm)
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hU : Uᴴ * U = 1) :
    (Matrix.fromBlocks A ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ))
      ((-(2 * κ : ℂ)) • (Jm * U * Jmᴴ)) (G * Bᴴ * G)).det =
      A.det * star B.det *
        (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • (Uᴴ * (Jmᴴ * B⁻¹ * Jp)ᴴ * U * (Jmᴴ * A⁻¹ * Jp))).det := by
  let _ : Invertible A := Matrix.invertibleOfIsUnitDet A hA
  have hinvA : ⅟A = A⁻¹ := Matrix.invOf_eq_nonsing_inv A
  let J : Matrix (α ⊕ α) (α ⊕ α) ℂ := Matrix.fromBlocks 1 0 0 G
  have hJ2 : J * J = 1 := by
    simp only [J, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, hG2, Matrix.fromBlocks_one]
  have hdetJ : J.det * J.det = 1 := by rw [← Matrix.det_mul, hJ2, Matrix.det_one]
  have hconj : J * Matrix.fromBlocks A ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ))
      ((-(2 * κ : ℂ)) • (Jm * U * Jmᴴ)) (G * Bᴴ * G) * J =
      Matrix.fromBlocks A ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ))
        ((2 * κ : ℂ) • (Jm * U * Jmᴴ)) Bᴴ := by
    simp only [J, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, smul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.fromBlocks_inj]; refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, hJp, ← Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJm, Matrix.neg_mul, Matrix.neg_mul, smul_neg, neg_smul, neg_neg]
    · calc G * (G * Bᴴ * G) * G = (G * G) * Bᴴ * (G * G) := by simp [Matrix.mul_assoc]
        _ = Bᴴ := by rw [hG2, Matrix.one_mul, Matrix.mul_one]
  have hdet_eq : (Matrix.fromBlocks A ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ))
      ((-(2 * κ : ℂ)) • (Jm * U * Jmᴴ)) (G * Bᴴ * G)).det =
      (Matrix.fromBlocks A ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ))
        ((2 * κ : ℂ) • (Jm * U * Jmᴴ)) Bᴴ).det := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul]
    calc _ = (J.det * J.det) * _ := by rw [hdetJ, one_mul]
      _ = _ := by ring
  rw [hdet_eq, Matrix.det_fromBlocks₁₁, hinvA]
  have hBH : Bᴴ * (B⁻¹)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul B hB, Matrix.conjTranspose_one]
  have hschur : Bᴴ - ((2 * κ : ℂ) • (Jm * U * Jmᴴ)) * A⁻¹ * ((-(2 * κ : ℂ)) • (Jp * Uᴴ * Jpᴴ)) =
      Bᴴ * (1 + ((B⁻¹)ᴴ * ((2 * κ : ℂ) • (Jm * U * (Jmᴴ * A⁻¹ * Jp) * Uᴴ))) * ((2 * κ : ℂ) • Jpᴴ)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBH, Matrix.one_mul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_neg, neg_smul, sub_neg_eq_add]
  rw [hschur, Matrix.det_mul, Matrix.det_conjTranspose, ← mul_assoc, det_one_add_mul_comm]
  congr 1
  have hUdet : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hconjU : ∀ M : Matrix β β ℂ, M.det = (Uᴴ * M * U).det := fun M => by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc M.det = (Uᴴ.det * U.det) * M.det := by rw [hUdet, one_mul]
      _ = _ := by ring
  rw [hconjU]; congr 1
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU]; congr 1
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hU, Matrix.mul_one]; congr 1; push_cast; ring

/-- Abstract temporal gauge-shift cancellation inside the Schur-complement determinant. -/
theorem det_schur_gauge_shift_generic {β : Type*} [Fintype β] [DecidableEq β]
    (G H WM WP : Matrix β β ℂ) (κ : ℝ)
    (hG : G * Gᴴ = 1) (hH1 : H * Hᴴ = 1) (hH2 : Hᴴ * H = 1) :
    (1 + ((4 * κ ^ 2 : ℝ) : ℂ) • ((Gᴴ * H)ᴴ * (Gᴴ * WM * G)ᴴ * (Gᴴ * H) * (Hᴴ * WP * H))).det =
      (1 + ((2 * κ : ℂ) • WM)ᴴ * ((2 * κ : ℂ) • WP)).det := by
  have h2k : star (2 * (κ : ℂ)) = 2 * (κ : ℂ) := by
    rw [show (2 * (κ : ℂ)) = ((2 * κ : ℝ) : ℂ) by push_cast; rfl, Complex.star_def, Complex.conj_ofReal]
  have hM : (Gᴴ * H)ᴴ * (Gᴴ * WM * G)ᴴ * (Gᴴ * H) * (Hᴴ * WP * H) = Hᴴ * (WMᴴ * WP) * H := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc _ = Hᴴ * ((G * Gᴴ) * WMᴴ * (G * Gᴴ) * (H * Hᴴ) * WP) * H := by simp [Matrix.mul_assoc]
      _ = Hᴴ * (WMᴴ * WP) * H := by rw [hG, hH1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
  have hmat : 1 + ((4 * κ ^ 2 : ℝ) : ℂ) • (Hᴴ * (WMᴴ * WP) * H) =
      Hᴴ * (1 + ((2 * κ : ℂ) • WM)ᴴ * ((2 * κ : ℂ) • WP)) * H := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hH2]
    congr 1; simp only [Matrix.conjTranspose_smul, h2k, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    congr 1; push_cast; ring
  have hHdet : Hᴴ.det * H.det = 1 := by rw [← Matrix.det_mul, hH2, Matrix.det_one]
  rw [hM, hmat, Matrix.det_mul, Matrix.det_mul]
  calc Hᴴ.det * (1 + ((2 * κ : ℂ) • WM)ᴴ * ((2 * κ : ℂ) • WP)).det * H.det
      = (Hᴴ.det * H.det) * (1 + ((2 * κ : ℂ) • WM)ᴴ * ((2 * κ : ℂ) • WP)).det := by ring
    _ = _ := by rw [hHdet, one_mul]

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
