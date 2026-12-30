/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.THooftTorusBundle4D

/-!
# Real Antisymmetric `𝔰𝔬(M)` Block-Rotation Cartan Calculus

This module develops the real skew-symmetric Cartan calculus for `𝔰𝔬(M)` (`2m ≤ M`, covering both
even `M = 2m` and odd `M = 2m + 1`):

1. **Planar Generator `J` & `SO(2)` Rotations:** `so2Gen = !![0, -1; 1, 0]` (`so2Gen² = -I₂`,
   `Tr(so2Gen²) = -2`) and `so2Rot θ = !![cos θ, -sin θ; sin θ, cos θ] ∈ SO(2)` with
   `exp(θ • so2Gen) = so2Rot θ`.
2. **Block-Diagonal Cartan Generators `soBlockGen` & `soBlockRot`:** Rank-`m` orthogonal Cartan
   generators `soBlockGen hM a ∈ 𝔰𝔬(M)` (acting as `so2Gen` on `(2a, 2a + 1)` and `0` elsewhere,
   leaving the last coordinate fixed when `M = 2m + 1`), pairwise orthogonality, commutativity,
   exact quadratic trace `Tr(X(α) X(β)) = -2 ∑ α_a β_a`, exact matrix exponential
   `exp(∑ θ_a soBlockGen hM a) = soBlockRot hM θ`, and `SO(M)` membership (`Aᵀ A = 1`, `det A = 1`).
3. **Center Evaluations:** `soBlockRot hM (2π k) = I_M` and, for even `M = 2m` with uniform parity
   `k_a ≡ p [ZMOD 2]`, `soBlockRot (le_refl (2 * m)) (π k) = (-1)^p • I_{2m} ∈ Z(SO(2m))`.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton

open Matrix Real
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. Generic `2 × 2` Block-Diagonal Matrix Algebra -/

/-- Block-diagonal `M × M` matrix (`2m ≤ M`) placing the `2 × 2` block `B a` on indices
`(2a, 2a + 1)` for each `a : Fin m`, and scalar `c` on the diagonal for indices `i ≥ 2m`. -/
def mkBlockDiag {m M : ℕ} (_hM : 2 * m ≤ M) {R : Type*} [Zero R]
    (c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) R) : Matrix (Fin M) (Fin M) R :=
  fun i j =>
    if h : i.1 / 2 < m then
      if j.1 / 2 = i.1 / 2 then
        B ⟨i.1 / 2, h⟩ ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
      else 0
    else if i = j then c else 0

lemma mkBlockDiag_mul {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [Semiring R]
    (c₁ c₂ : R) (B₁ B₂ : Fin m → Matrix (Fin 2) (Fin 2) R) :
    mkBlockDiag hM c₁ B₁ * mkBlockDiag hM c₂ B₂ =
      mkBlockDiag hM (c₁ * c₂) (fun a => B₁ a * B₂ a) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.1 / 2 < m
  · let a : Fin m := ⟨i.1 / 2, hi⟩
    let e0 : Fin M := ⟨2 * a.1, by omega⟩
    let e1 : Fin M := ⟨2 * a.1 + 1, by omega⟩
    have hne : e1 ≠ e0 := fun h => by have := congrArg Fin.val h; dsimp [e0, e1] at this; omega
    have hsum : (∑ k : Fin M, mkBlockDiag hM c₁ B₁ i k * mkBlockDiag hM c₂ B₂ k j) =
        mkBlockDiag hM c₁ B₁ i e0 * mkBlockDiag hM c₂ B₂ e0 j +
        mkBlockDiag hM c₁ B₁ i e1 * mkBlockDiag hM c₂ B₂ e1 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e1⟩)]
      have hrest : ∑ k ∈ (Finset.univ.erase e0).erase e1,
          mkBlockDiag hM c₁ B₁ i k * mkBlockDiag hM c₂ B₂ k j = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≠ e1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ e0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hdiv : k.1 / 2 ≠ i.1 / 2 := by
          intro heq
          have hk0' : k.1 ≠ 2 * a.1 := fun h => hk0 (Fin.ext h)
          have hk1' : k.1 ≠ 2 * a.1 + 1 := fun h => hk1 (Fin.ext h)
          dsimp [a] at hk0' hk1'; omega
        have hz : mkBlockDiag hM c₁ B₁ i k = 0 := by
          unfold mkBlockDiag; rw [dif_pos hi, if_neg hdiv]
        rw [hz, zero_mul]
      rw [hrest, add_zero]
    rw [hsum]
    have he0_div : e0.1 / 2 = i.1 / 2 := by dsimp [e0, a]; omega
    have he1_div : e1.1 / 2 = i.1 / 2 := by dsimp [e1, a]; omega
    have he0_lt : e0.1 / 2 < m := by rw [he0_div]; exact hi
    have he1_lt : e1.1 / 2 < m := by rw [he1_div]; exact hi
    have he0_mod : (⟨e0.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext (by dsimp [e0]; omega)
    have he1_mod : (⟨e1.1 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext (by dsimp [e1]; omega)
    have ha0 : (⟨e0.1 / 2, he0_lt⟩ : Fin m) = a := Fin.ext he0_div
    have ha1 : (⟨e1.1 / 2, he1_lt⟩ : Fin m) = a := Fin.ext he1_div
    have hL0 : mkBlockDiag hM c₁ B₁ i e0 = B₁ a ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ 0 := by
      unfold mkBlockDiag; rw [dif_pos hi, if_pos he0_div, he0_mod]
    have hL1 : mkBlockDiag hM c₁ B₁ i e1 = B₁ a ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ 1 := by
      unfold mkBlockDiag; rw [dif_pos hi, if_pos he1_div, he1_mod]
    rw [hL0, hL1]
    by_cases hij : j.1 / 2 = i.1 / 2
    · have hR0 : mkBlockDiag hM c₂ B₂ e0 j = B₂ a 0 ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
        unfold mkBlockDiag; rw [dif_pos he0_lt, if_pos (hij.trans he0_div.symm), ha0, he0_mod]
      have hR1 : mkBlockDiag hM c₂ B₂ e1 j = B₂ a 1 ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
        unfold mkBlockDiag; rw [dif_pos he1_lt, if_pos (hij.trans he1_div.symm), ha1, he1_mod]
      have hRHS : mkBlockDiag hM (c₁ * c₂) (fun b => B₁ b * B₂ b) i j =
          (B₁ a * B₂ a) ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩ := by
        unfold mkBlockDiag; rw [dif_pos hi, if_pos hij]
      rw [hR0, hR1, hRHS, Matrix.mul_apply, Fin.sum_univ_two]
    · have hR0 : mkBlockDiag hM c₂ B₂ e0 j = 0 := by
        unfold mkBlockDiag; rw [dif_pos he0_lt, if_neg (by rwa [he0_div])]
      have hR1 : mkBlockDiag hM c₂ B₂ e1 j = 0 := by
        unfold mkBlockDiag; rw [dif_pos he1_lt, if_neg (by rwa [he1_div])]
      have hRHS : mkBlockDiag hM (c₁ * c₂) (fun b => B₁ b * B₂ b) i j = 0 := by
        unfold mkBlockDiag; rw [dif_pos hi, if_neg hij]
      rw [hR0, hR1, hRHS, mul_zero, mul_zero, add_zero]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mkBlockDiag, hi]
      · simp [mkBlockDiag, hi, hij]
    · intro k _ hk
      have hz : mkBlockDiag hM c₁ B₁ i k = 0 := by
        unfold mkBlockDiag; rw [dif_neg hi, if_neg (Ne.symm hk)]
      rw [hz, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma mkBlockDiag_transpose {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [Zero R]
    (c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (mkBlockDiag hM c B)ᵀ = mkBlockDiag hM c (fun a => (B a)ᵀ) := by
  ext i j
  simp only [Matrix.transpose_apply, mkBlockDiag]
  by_cases hi : i.1 / 2 < m <;> by_cases hj : j.1 / 2 < m
  · rw [dif_pos hj, dif_pos hi]
    by_cases hdiv : i.1 / 2 = j.1 / 2
    · rw [if_pos hdiv, if_pos hdiv.symm]
      have ha : (⟨j.1 / 2, hj⟩ : Fin m) = ⟨i.1 / 2, hi⟩ := Fin.ext hdiv.symm
      rw [ha]
    · rw [if_neg hdiv, if_neg (Ne.symm hdiv)]
  · have hne : j.1 / 2 ≠ i.1 / 2 := fun h => hj (h ▸ hi)
    have hne' : j ≠ i := fun h => hj (h ▸ hi)
    rw [dif_neg hj, dif_pos hi, if_neg hne', if_neg hne]
  · have hne : i.1 / 2 ≠ j.1 / 2 := fun h => hi (h ▸ hj)
    have hne' : i ≠ j := fun h => hi (h ▸ hj)
    rw [dif_pos hj, dif_neg hi, if_neg hne, if_neg hne']
  · rw [dif_neg hj, dif_neg hi]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma mkBlockDiag_neg {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [AddGroup R]
    (c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    -mkBlockDiag hM c B = mkBlockDiag hM (-c) (fun a => -B a) := by
  ext i j; simp only [Matrix.neg_apply, mkBlockDiag]; split_ifs <;> simp

lemma mkBlockDiag_smul {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [Ring R]
    (r c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    r • mkBlockDiag hM c B = mkBlockDiag hM (r * c) (fun a => r • B a) := by
  ext i j; simp only [Matrix.smul_apply, smul_eq_mul, mkBlockDiag]; split_ifs <;> simp

lemma mkBlockDiag_one {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [Zero R] [One R] :
    mkBlockDiag hM (1 : R) (fun _ => (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  ext i j; unfold mkBlockDiag; rw [Matrix.one_apply]
  by_cases hi : i.1 / 2 < m
  · rw [dif_pos hi]
    by_cases hdiv : j.1 / 2 = i.1 / 2
    · rw [if_pos hdiv]
      change (1 : Matrix (Fin 2) (Fin 2) R) ⟨i.1 % 2, _⟩ ⟨j.1 % 2, _⟩ = _
      rw [Matrix.one_apply]
      by_cases hmod : i.1 % 2 = j.1 % 2
      · rw [if_pos (Fin.ext hmod), if_pos (Fin.ext (by omega))]
      · rw [if_neg (fun h => hmod (congrArg Fin.val h)), if_neg (fun h => hmod (by rw [h]))]
    · rw [if_neg hdiv, if_neg (fun h => hdiv (by rw [h]))]
  · rw [dif_neg hi]

lemma mkBlockDiag_zero {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [Zero R] :
    mkBlockDiag hM (0 : R) (fun _ => (0 : Matrix (Fin 2) (Fin 2) R)) = 0 := by
  ext i j; unfold mkBlockDiag; split_ifs <;> rfl

lemma mkBlockDiag_map {m M : ℕ} (hM : 2 * m ≤ M) {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (c : R) (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    (mkBlockDiag hM c B).map f = mkBlockDiag hM (f c) (fun a => (B a).map f) := by
  ext i j; simp only [Matrix.map_apply, mkBlockDiag]; split_ifs <;> simp

lemma mkBlockDiag_trace_zero {m M : ℕ} (hM : 2 * m ≤ M) {R : Type*} [CommRing R]
    (B : Fin m → Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (mkBlockDiag hM (0 : R) B) = ∑ a : Fin m, Matrix.trace (B a) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  let e : Fin m × Fin 2 → Fin M := fun p => ⟨2 * p.1.1 + p.2.1, by omega⟩
  have hinj : Function.Injective e := fun p q hp => by
    have hv := congrArg Fin.val hp; dsimp [e] at hv
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hrest : ∀ i : Fin M, i ∉ Finset.image e Finset.univ → mkBlockDiag hM (0 : R) B i i = 0 := by
    intro i hi
    by_cases hlt : i.1 / 2 < m
    · exfalso; apply hi; rw [Finset.mem_image]
      exact ⟨(⟨i.1 / 2, hlt⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _,
        Fin.ext (by dsimp [e]; omega)⟩
    · unfold mkBlockDiag; rw [dif_neg hlt, if_pos rfl]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e Finset.univ)) (fun i _ hi => hrest i hi),
    Finset.sum_image (fun p _ q _ h => hinj h), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have h0_lt : (2 * a.1) / 2 < m := by omega
  have h1_lt : (2 * a.1 + 1) / 2 < m := by omega
  have ha0 : (⟨(2 * a.1) / 2, h0_lt⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
  have ha1 : (⟨(2 * a.1 + 1) / 2, h1_lt⟩ : Fin m) = a := Fin.ext (by dsimp; omega)
  have hm0 : (⟨(2 * a.1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
  have hm1 : (⟨(2 * a.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
  dsimp [e]; unfold mkBlockDiag
  simp only [dif_pos h0_lt, dif_pos h1_lt, ↓reduceIte, ha0, ha1, hm0, hm1]

/-! ### 2. Planar `𝔰𝔬(2)` Generator `J`, `soBlockGen`, and `soBlockRot` -/

/-- Canonical `2 × 2` real skew-symmetric rotation generator `J = !![0, -1; 1, 0] ∈ 𝔰𝔬(2)`. -/
def so2Gen : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Canonical `2 × 2` planar rotation matrix `R(θ) = !![cos θ, -sin θ; sin θ, cos θ] ∈ SO(2)`. -/
def so2Rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem so2Gen_transpose : so2Genᵀ = -so2Gen := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Gen]

theorem so2Gen_sq : so2Gen * so2Gen = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Gen, Matrix.mul_apply, Fin.sum_univ_two]

theorem so2Gen_trace_sq : Matrix.trace (so2Gen * so2Gen) = -2 := by
  rw [so2Gen_sq, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]; norm_num

lemma so2Rot_zero : so2Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot]

lemma so2Rot_add (θ φ : ℝ) : so2Rot (θ + φ) = so2Rot θ * so2Rot φ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so2Rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

lemma so2Rot_transpose (θ : ℝ) : (so2Rot θ)ᵀ = so2Rot (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot]

lemma so2Rot_commute_so2Gen (θ : ℝ) : so2Rot θ * so2Gen = so2Gen * so2Rot θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot, so2Gen, Matrix.mul_apply, Fin.sum_univ_two]

/-- Block-diagonal `𝔰𝔬(M)` Cartan generator `J_a` (`2m ≤ M`, `a : Fin m`) acting as `so2Gen` on
coordinates `(2a, 2a + 1)` and `0` on all remaining coordinates (including the last coordinate when
`M = 2m + 1`). -/
def soBlockGen {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) : Matrix (Fin M) (Fin M) ℝ :=
  mkBlockDiag hM 0 (fun b => if b = a then so2Gen else 0)

/-- Linear combination `∑_a α_a J_a ∈ 𝔰𝔬(M)` of the rank-`m` block-diagonal Cartan generators. -/
def soCartanElem {m M : ℕ} (hM : 2 * m ≤ M) (α : Fin m → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  ∑ a : Fin m, α a • soBlockGen hM a

/-- Explicit block-diagonal orthogonal rotation matrix `soBlockRot hM θ ∈ SO(M)` rotating each
`(2a, 2a + 1)` plane by angle `θ a` and acting as the identity on coordinates `i ≥ 2m`. -/
def soBlockRot {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  mkBlockDiag hM 1 (fun a => so2Rot (θ a))

lemma soCartanElem_eq_mkBlockDiag {m M : ℕ} (hM : 2 * m ≤ M) (α : Fin m → ℝ) :
    soCartanElem hM α = mkBlockDiag hM 0 (fun a => α a • so2Gen) := by
  ext i j
  unfold soCartanElem
  rw [Matrix.sum_apply]
  by_cases hi : i.1 / 2 < m
  · let a0 : Fin m := ⟨i.1 / 2, hi⟩
    by_cases hdiv : j.1 / 2 = i.1 / 2
    · rw [Finset.sum_eq_single a0]
      · simp [soBlockGen, mkBlockDiag, a0, hi, hdiv]
      · intro b _ hb
        have hne : a0 ≠ b := Ne.symm hb
        simp [soBlockGen, mkBlockDiag, a0, hi, hdiv, hne]
      · intro h; exact absurd (Finset.mem_univ a0) h
    · rw [Finset.sum_eq_zero]
      · simp [mkBlockDiag, hi, hdiv]
      · intro b _; simp [soBlockGen, mkBlockDiag, hi, hdiv]
  · rw [Finset.sum_eq_zero]
    · simp [mkBlockDiag, hi]
    · intro b _; simp [soBlockGen, mkBlockDiag, hi]

theorem soBlockGen_transpose {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) :
    (soBlockGen hM a)ᵀ = -soBlockGen hM a := by
  unfold soBlockGen; rw [mkBlockDiag_transpose, mkBlockDiag_neg, neg_zero]
  congr 1; funext b; by_cases hba : b = a
  · subst hba; simp [so2Gen_transpose]
  · simp [hba]

theorem soCartanElem_transpose {m M : ℕ} (hM : 2 * m ≤ M) (α : Fin m → ℝ) :
    (soCartanElem hM α)ᵀ = -soCartanElem hM α := by
  rw [soCartanElem_eq_mkBlockDiag, mkBlockDiag_transpose, mkBlockDiag_neg, neg_zero]
  congr 1; funext a; rw [Matrix.transpose_smul, so2Gen_transpose, smul_neg]

theorem soBlockGen_mul_ne {m M : ℕ} (hM : 2 * m ≤ M) {a b : Fin m} (hab : a ≠ b) :
    soBlockGen hM a * soBlockGen hM b = 0 := by
  unfold soBlockGen; rw [mkBlockDiag_mul, mul_zero]
  have hfn : (fun c : Fin m => (if c = a then so2Gen else 0) * (if c = b then so2Gen else 0)) =
      fun _ => (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    funext c; by_cases hca : c = a <;> simp [hca, hab]
  rw [hfn, mkBlockDiag_zero]

theorem soBlockGen_mul_self {m M : ℕ} (hM : 2 * m ≤ M) (a : Fin m) :
    soBlockGen hM a * soBlockGen hM a =
      mkBlockDiag hM 0 (fun b => if b = a then -(1 : Matrix (Fin 2) (Fin 2) ℝ) else 0) := by
  unfold soBlockGen; rw [mkBlockDiag_mul, mul_zero]
  congr 1; funext b; by_cases hba : b = a <;> simp [hba, so2Gen_sq]

theorem soBlockGen_commute {m M : ℕ} (hM : 2 * m ≤ M) (a b : Fin m) :
    soBlockGen hM a * soBlockGen hM b = soBlockGen hM b * soBlockGen hM a := by
  by_cases hab : a = b
  · subst hab; rfl
  · rw [soBlockGen_mul_ne hM hab, soBlockGen_mul_ne hM (Ne.symm hab)]

theorem soCartanElem_commute {m M : ℕ} (hM : 2 * m ≤ M) (α β : Fin m → ℝ) :
    soCartanElem hM α * soCartanElem hM β = soCartanElem hM β * soCartanElem hM α := by
  rw [soCartanElem_eq_mkBlockDiag, soCartanElem_eq_mkBlockDiag, mkBlockDiag_mul, mkBlockDiag_mul]
  congr 1; funext a
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm]

theorem soBlockGen_trace_mul {m M : ℕ} (hM : 2 * m ≤ M) (a b : Fin m) :
    Matrix.trace (soBlockGen hM a * soBlockGen hM b) = if a = b then -2 else 0 := by
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, soBlockGen_mul_self, mkBlockDiag_trace_zero, Finset.sum_eq_single a]
    · simp [Matrix.trace_one, Fintype.card_fin]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [if_neg hab, soBlockGen_mul_ne hM hab, Matrix.trace_zero]

/-- Exact quadratic trace of orthogonal Cartan elements in the vector representation:
`Tr((∑ α_a J_a) (∑ β_b J_b)) = -2 ∑ α_a β_a`. -/
theorem soCartanElem_trace_mul {m M : ℕ} (hM : 2 * m ≤ M) (α β : Fin m → ℝ) :
    Matrix.trace (soCartanElem hM α * soCartanElem hM β) = -2 * ∑ a : Fin m, α a * β a := by
  rw [soCartanElem_eq_mkBlockDiag, soCartanElem_eq_mkBlockDiag, mkBlockDiag_mul, mul_zero,
    mkBlockDiag_trace_zero]
  have hterm : ∀ a : Fin m,
      Matrix.trace ((α a • so2Gen) * (β a • so2Gen)) = -2 * (α a * β a) := fun a => by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, so2Gen_trace_sq]
    simp only [smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]

/-! ### 3. Group Law, Exact Exponential `exp (∑ θ_a J_a) = soBlockRot hM θ`, and `SO(M)` -/

theorem soBlockRot_zero {m M : ℕ} (hM : 2 * m ≤ M) :
    soBlockRot hM 0 = (1 : Matrix (Fin M) (Fin M) ℝ) := by
  unfold soBlockRot; simp_rw [Pi.zero_apply, so2Rot_zero]; exact mkBlockDiag_one hM

theorem soBlockRot_add {m M : ℕ} (hM : 2 * m ≤ M) (θ φ : Fin m → ℝ) :
    soBlockRot hM (θ + φ) = soBlockRot hM θ * soBlockRot hM φ := by
  unfold soBlockRot; rw [mkBlockDiag_mul, one_mul]
  congr 1; funext a; exact so2Rot_add (θ a) (φ a)

theorem soBlockRot_transpose {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    (soBlockRot hM θ)ᵀ = soBlockRot hM (-θ) := by
  unfold soBlockRot; rw [mkBlockDiag_transpose]
  congr 1; funext a; exact so2Rot_transpose (θ a)

theorem soBlockRot_orth {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    (soBlockRot hM θ)ᵀ * soBlockRot hM θ = (1 : Matrix (Fin M) (Fin M) ℝ) := by
  rw [soBlockRot_transpose, ← soBlockRot_add, neg_add_cancel, soBlockRot_zero]

theorem soBlockRot_mul_neg {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    soBlockRot hM θ * soBlockRot hM (-θ) = (1 : Matrix (Fin M) (Fin M) ℝ) := by
  rw [← soBlockRot_add, add_neg_cancel, soBlockRot_zero]

theorem soBlockRot_commute_soCartanElem {m M : ℕ} (hM : 2 * m ≤ M) (θ α : Fin m → ℝ) :
    soBlockRot hM θ * soCartanElem hM α = soCartanElem hM α * soBlockRot hM θ := by
  unfold soBlockRot
  rw [soCartanElem_eq_mkBlockDiag, mkBlockDiag_mul, mkBlockDiag_mul, one_mul, mul_one]
  congr 1; funext a; rw [Matrix.mul_smul, Matrix.smul_mul, so2Rot_commute_so2Gen]

private lemma continuous_so2Rot_entry (c : ℝ) (p q : Fin 2) :
    Continuous (fun t : ℝ => so2Rot (t * c) p q) := by
  fin_cases p <;> fin_cases q <;> simp only [so2Rot, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one] <;> fun_prop

theorem soBlockRot_det {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    (soBlockRot hM θ).det = 1 := by
  let f : ℝ → ℝ := fun t => (soBlockRot hM (t • θ)).det
  have hsq : ∀ t : ℝ, f t * f t = 1 := fun t => by
    dsimp [f]
    calc (soBlockRot hM (t • θ)).det * (soBlockRot hM (t • θ)).det
        = (soBlockRot hM (t • θ))ᵀ.det * (soBlockRot hM (t • θ)).det := by rw [Matrix.det_transpose]
      _ = ((soBlockRot hM (t • θ))ᵀ * soBlockRot hM (t • θ)).det := (Matrix.det_mul _ _).symm
      _ = (1 : Matrix (Fin M) (Fin M) ℝ).det := by rw [soBlockRot_orth]
      _ = 1 := Matrix.det_one
  have hf0 : f 0 = 1 := by dsimp [f]; rw [zero_smul, soBlockRot_zero, Matrix.det_one]
  have hentry : ∀ i j : Fin M, Continuous (fun t : ℝ => soBlockRot hM (t • θ) i j) := fun i j => by
    unfold soBlockRot mkBlockDiag
    by_cases hi : i.1 / 2 < m
    · simp only [dif_pos hi]
      by_cases hdiv : j.1 / 2 = i.1 / 2
      · simp only [if_pos hdiv, Pi.smul_apply, smul_eq_mul]
        exact continuous_so2Rot_entry (θ ⟨i.1 / 2, hi⟩) _ _
      · simp only [if_neg hdiv]; exact continuous_const
    · simp only [dif_neg hi]; exact continuous_const
  have hcont : Continuous f := by
    have hfn : f = fun t => ∑ σ : Equiv.Perm (Fin M),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin M, soBlockRot hM (t • θ) (σ i) i := by
      funext t; dsimp [f]; rw [Matrix.det_apply']
    rw [hfn]
    exact continuous_finsetSum _ fun σ _ =>
      continuous_const.mul (continuous_finsetProd _ fun i _ => hentry (σ i) i)
  have hf1 : f 1 = 1 := by
    by_contra hne
    have hneg : f 1 = -1 := (sq_eq_one_iff.mp (by rw [sq]; exact hsq 1)).resolve_left hne
    have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := by rw [hneg, hf0]; norm_num
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
      hcont.continuousOn hmem
    have h0 := hsq c; rw [hc] at h0; norm_num at h0
  simpa [f] using hf1

private def u2Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; -Complex.I, Complex.I]
private def u2MatInv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), Complex.I / 2; (1 / 2 : ℂ), -Complex.I / 2]

private lemma u2Mat_mul_inv : u2Mat * u2MatInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [u2Mat, u2MatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · norm_num
  · ring
  · have hI2 := Complex.I_mul_I; linear_combination -hI2

private lemma u2Mat_inv_mul : u2MatInv * u2Mat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [u2Mat, u2MatInv, Matrix.mul_apply, Fin.sum_univ_two]
  · have hI2 := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * hI2
  · have hI2 := Complex.I_mul_I; linear_combination (1 / 2 : ℂ) * hI2
  · have hI2 := Complex.I_mul_I; linear_combination (1 / 2 : ℂ) * hI2
  · have hI2 := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * hI2

private lemma u2Mat_conj_diag (d0 d1 : ℂ) :
    u2Mat * Matrix.diagonal ![d0, d1] * u2MatInv =
      !![(d0 + d1) / 2, Complex.I * (d0 - d1) / 2;
         -Complex.I * (d0 - d1) / 2, (d0 + d1) / 2] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [u2Mat, u2MatInv]
  · ring
  · ring
  · ring
  · have hI2 := Complex.I_mul_I; linear_combination -(d0 + d1) / 2 * hI2

private lemma u2Mat_conj_so2Gen (θ : ℝ) :
    u2Mat * Matrix.diagonal ![Complex.I * (θ : ℂ), -(Complex.I * (θ : ℂ))] * u2MatInv =
      (θ • so2Gen).map (algebraMap ℝ ℂ) := by
  rw [u2Mat_conj_diag]
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Gen]
  · have hI2 := Complex.I_mul_I; linear_combination (θ : ℂ) * hI2
  · have hI2 := Complex.I_mul_I; linear_combination -(θ : ℂ) * hI2

private lemma u2Mat_conj_exp_so2Rot (θ : ℝ) :
    u2Mat * Matrix.diagonal ![Complex.exp (Complex.I * (θ : ℂ)),
        Complex.exp (-(Complex.I * (θ : ℂ)))] * u2MatInv =
      (so2Rot θ).map (algebraMap ℝ ℂ) := by
  rw [u2Mat_conj_diag]
  have hcos : (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 =
      Complex.cos (θ : ℂ) := by
    rw [Complex.cos]; congr 1; congr 1 <;> congr 1 <;> ring
  have hsin : Complex.I * (Complex.exp (Complex.I * (θ : ℂ)) -
      Complex.exp (-(Complex.I * (θ : ℂ)))) / 2 = -Complex.sin (θ : ℂ) := by
    rw [Complex.sin]
    have e0 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
    have e1 : -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I := by ring
    rw [e1, e0]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot]
  · exact hcos
  · exact hsin
  · linear_combination -hsin
  · exact hcos

private lemma exp_map_ofReal {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    (NormedSpace.exp A).map (algebraMap ℝ ℂ) = NormedSpace.exp (A.map (algebraMap ℝ ℂ)) := by
  open scoped Matrix.Norms.Operator in
  let fC : Matrix (Fin M) (Fin M) ℝ →+* Matrix (Fin M) (Fin M) ℂ :=
    RingHom.mapMatrix (algebraMap ℝ ℂ)
  let fL : Matrix (Fin M) (Fin M) ℝ →ₗ[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    { toFun := fC, map_add' := fC.map_add, map_smul' := fun r B => by ext i j; simp [fC] }
  exact NormedSpace.map_exp fC fL.continuous_of_finiteDimensional A

/-- Exact closed-form matrix exponential of any orthogonal Cartan element `∑ θ_a J_a ∈ 𝔰𝔬(M)`:
`exp(∑_a θ_a soBlockGen hM a) = soBlockRot hM θ`. -/
theorem exp_soCartanElem {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    NormedSpace.exp (soCartanElem hM θ) = soBlockRot hM θ := by
  let U := mkBlockDiag hM (1 : ℂ) (fun _ => u2Mat)
  let Uinv := mkBlockDiag hM (1 : ℂ) (fun _ => u2MatInv)
  have hUU : U * Uinv = 1 := by
    dsimp [U, Uinv]; rw [mkBlockDiag_mul, one_mul]; simp_rw [u2Mat_mul_inv]; exact mkBlockDiag_one hM
  have hUinvU : Uinv * U = 1 := by
    dsimp [U, Uinv]; rw [mkBlockDiag_mul, one_mul]; simp_rw [u2Mat_inv_mul]; exact mkBlockDiag_one hM
  have hU_unit : IsUnit U := by rw [isUnit_iff_exists]; exact ⟨Uinv, hUU, hUinvU⟩
  have hU_inv : U⁻¹ = Uinv := Matrix.inv_eq_right_inv hUU
  let eig : Fin M → ℂ := fun i =>
    if h : i.1 / 2 < m then
      if i.1 % 2 = 0 then Complex.I * (θ ⟨i.1 / 2, h⟩ : ℂ) else -(Complex.I * (θ ⟨i.1 / 2, h⟩ : ℂ))
    else 0
  have hdiag_mk : ∀ (f : ℂ → ℂ),
      Matrix.diagonal (fun i => f (eig i)) =
        mkBlockDiag hM (f 0) (fun a => Matrix.diagonal
          ![f (Complex.I * (θ a : ℂ)), f (-(Complex.I * (θ a : ℂ)))]) := fun f => by
    ext i j
    rw [Matrix.diagonal_apply]
    by_cases hi : i.1 / 2 < m
    · have hRHS : mkBlockDiag hM (f 0) (fun a => Matrix.diagonal
          ![f (Complex.I * (θ a : ℂ)), f (-(Complex.I * (θ a : ℂ)))]) i j =
          if j.1 / 2 = i.1 / 2 then
            Matrix.diagonal ![f (Complex.I * (θ ⟨i.1 / 2, hi⟩ : ℂ)),
              f (-(Complex.I * (θ ⟨i.1 / 2, hi⟩ : ℂ)))]
              ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
          else 0 := by unfold mkBlockDiag; rw [dif_pos hi]
      rw [hRHS]
      by_cases hdiv : j.1 / 2 = i.1 / 2
      · rw [if_pos hdiv, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; rw [if_pos rfl, if_pos rfl]; dsimp [eig]; rw [dif_pos hi]
          rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm <;> simp [hm]
        · have hmod : i.1 % 2 ≠ j.1 % 2 := fun h => hij (Fin.ext (by omega))
          rw [if_neg hij, if_neg (fun h => hmod (congrArg Fin.val h))]
      · rw [if_neg (fun h => hdiv (by rw [h])), if_neg hdiv]
    · have hRHS : mkBlockDiag hM (f 0) (fun a => Matrix.diagonal
          ![f (Complex.I * (θ a : ℂ)), f (-(Complex.I * (θ a : ℂ)))]) i j =
          if i = j then f 0 else 0 := by unfold mkBlockDiag; rw [dif_neg hi]
      rw [hRHS]; dsimp [eig]; rw [dif_neg hi]
  have hconj_arg : (soCartanElem hM θ).map (algebraMap ℝ ℂ) = U * Matrix.diagonal eig * U⁻¹ := by
    rw [soCartanElem_eq_mkBlockDiag, mkBlockDiag_map, hU_inv,
      show Matrix.diagonal eig = Matrix.diagonal (fun i => id (eig i)) from rfl, hdiag_mk id, map_zero]
    dsimp [U, Uinv]; rw [mkBlockDiag_mul, mkBlockDiag_mul, one_mul, zero_mul]
    congr 1; funext a; exact (u2Mat_conj_so2Gen (θ a)).symm
  have hC : (NormedSpace.exp (soCartanElem hM θ)).map (algebraMap ℝ ℂ) =
      (soBlockRot hM θ).map (algebraMap ℝ ℂ) := by
    rw [exp_map_ofReal, hconj_arg, Matrix.exp_conj U _ hU_unit, hU_inv, exp_diagonal_complex,
      hdiag_mk Complex.exp, Complex.exp_zero]
    unfold soBlockRot; rw [mkBlockDiag_map, map_one]
    dsimp [U, Uinv]; rw [mkBlockDiag_mul, mkBlockDiag_mul, one_mul, one_mul]
    congr 1; funext a; exact u2Mat_conj_exp_so2Rot (θ a)
  ext i j; exact Complex.ofReal_injective (congrFun (congrFun hC i) j)

/-- Every exponential of an orthogonal Cartan element lies in `SO(M)` (`Aᵀ A = 1` and `det A = 1`). -/
theorem exp_soCartanElem_mem_SO {m M : ℕ} (hM : 2 * m ≤ M) (θ : Fin m → ℝ) :
    (NormedSpace.exp (soCartanElem hM θ))ᵀ * NormedSpace.exp (soCartanElem hM θ) = 1 ∧
    (NormedSpace.exp (soCartanElem hM θ)).det = 1 := by
  rw [exp_soCartanElem]; exact ⟨soBlockRot_orth hM θ, soBlockRot_det hM θ⟩

/-- Exact planar exponential `exp(θ • so2Gen) = so2Rot θ ∈ SO(2)`. -/
theorem exp_so2Gen (θ : ℝ) : NormedSpace.exp (θ • so2Gen) = so2Rot θ := by
  have h1 : θ • so2Gen = soCartanElem (m := 1) (M := 2) (le_refl 2) (fun _ => θ) := by
    rw [soCartanElem_eq_mkBlockDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [so2Gen, mkBlockDiag]
  have h2 : soBlockRot (m := 1) (M := 2) (le_refl 2) (fun _ => θ) = so2Rot θ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot, soBlockRot, mkBlockDiag]
  rw [h1, exp_soCartanElem, h2]

theorem so2Rot_mem_SO2 (θ : ℝ) : (so2Rot θ)ᵀ * so2Rot θ = 1 ∧ (so2Rot θ).det = 1 := by
  rw [← exp_so2Gen]
  have h1 : θ • so2Gen = soCartanElem (m := 1) (M := 2) (le_refl 2) (fun _ => θ) := by
    rw [soCartanElem_eq_mkBlockDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp [so2Gen, mkBlockDiag]
  rw [h1]; exact exp_soCartanElem_mem_SO (le_refl 2) (fun _ => θ)

/-! ### 4. Center Evaluations of `soBlockRot` (`I_M` and `(-1)^p • I_{2m}`) -/

theorem soBlockRot_two_pi_int {m M : ℕ} (hM : 2 * m ≤ M) (k : Fin m → ℤ) :
    soBlockRot hM (fun a => 2 * π * (k a : ℝ)) = (1 : Matrix (Fin M) (Fin M) ℝ) := by
  unfold soBlockRot
  have hblock : ∀ a : Fin m, so2Rot (2 * π * (k a : ℝ)) = 1 := fun a => by
    have harg : 2 * π * (k a : ℝ) = ((2 * k a : ℤ) : ℝ) * π := by push_cast; ring
    have hc : Real.cos (2 * π * (k a : ℝ)) = 1 := by
      rw [harg, Real.cos_int_mul_pi, _root_.zpow_mul]; norm_num
    have hs : Real.sin (2 * π * (k a : ℝ)) = 0 := by rw [harg, Real.sin_int_mul_pi]
    ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot, hc, hs]
  simp_rw [hblock]; exact mkBlockDiag_one hM

/-- When `M = 2m` is even and every block angle is `π * k_a` with all `k_a` sharing the same
parity `k_a ≡ p [ZMOD 2]`, the block rotation equals the central matrix `(-1)^p • I_{2m} ∈ Z(SO(2m))`. -/
theorem soBlockRot_pi_same_parity {m : ℕ} (k : Fin m → ℤ) (p : ℤ)
    (hpar : ∀ a : Fin m, k a ≡ p [ZMOD 2]) :
    soBlockRot (le_refl (2 * m)) (fun a => π * (k a : ℝ)) =
      ((-1 : ℝ) ^ p) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
  have hblock : ∀ a : Fin m,
      so2Rot (π * (k a : ℝ)) = ((-1 : ℝ) ^ p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun a => by
    have hc : Real.cos (π * (k a : ℝ)) = (-1 : ℝ) ^ p := by
      rw [mul_comm, Real.cos_int_mul_pi]
      obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hpar a).symm
      have hk : k a = p + 2 * q := by linarith
      rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
    have hs : Real.sin (π * (k a : ℝ)) = 0 := by rw [mul_comm, Real.sin_int_mul_pi]
    ext i j; fin_cases i <;> fin_cases j <;> simp [so2Rot, hc, hs]
  unfold soBlockRot; simp_rw [hblock]
  have hsmul : mkBlockDiag (le_refl (2 * m)) ((-1 : ℝ) ^ p * 1)
      (fun _ => ((-1 : ℝ) ^ p) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      ((-1 : ℝ) ^ p) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
    rw [← mkBlockDiag_smul, mkBlockDiag_one]
  rw [← hsmul]
  ext i j; have hi : i.1 / 2 < m := by omega
  unfold mkBlockDiag; rw [dif_pos hi, dif_pos hi]

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
