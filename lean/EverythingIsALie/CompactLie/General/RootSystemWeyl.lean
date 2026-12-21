/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.General.TorusWeylBase
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Concrete Compact `F₄` and `G₂` Instantiations of the All-Rank Torus Orthogonality Engine

Instantiates the unified `CompactWeylData` engine from `CompactTorusWeylBase` on:
1. Concrete rank-4 exceptional `F₄` (`F4Weyl := Aut(P(F₄), f4Gram)` of order `1152`, trivial
   center, chamber disjointness, characters `1, 26, 52`, `26 ⊗ 26 = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`,
   and 4D torus character orthonormality with Weyl density `|Δ_{F₄}|² / 1152`).
2. Cross-family rank-2 exceptional `G₂` (`|W(G₂)| = 12`) with `ρ_{G₂} = (3, 2)`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

private lemma strictMono_perm_eq_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : StrictMono π) : π = 1 := by
  have hge (e : Equiv.Perm (Fin n)) (he : StrictMono e) : ∀ (m : ℕ) (hm : m < n), m ≤ (e ⟨m, hm⟩).1 := fun m => by
    induction m with | zero => intro _; exact Nat.zero_le _ | succ k ih =>
      intro hk; have := ih (by omega); have : (e ⟨k, by omega⟩).1 < (e ⟨k + 1, hk⟩).1 := he (show (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k); omega
  have hsym : StrictMono π.symm := fun _ _ hab => by by_contra h; exact not_lt.mpr (hπ.monotone (not_lt.mp h)) (by simpa using hab)
  exact Equiv.ext fun i => Fin.ext (Nat.le_antisymm (by simpa using hge π.symm hsym (π i).1 (π i).2) (hge π hπ i.1 i.2))

/-! ### 2. Concrete Rank-4 Torus Orthogonality for `F₄` (`|W(F₄)| = 1152`, `T⁴ = [0, 2π]⁴`) -/

/-- Hurwitz lattice `P(F₄) ≅ ℤ⁴`, embedding `f4ToU : ℤ⁴ ≃ 2 P(F₄)`, Gram matrix `f4Gram`, and unimodular simple coroots (`det = -1`). -/
def f4ToU (c : Fin 4 → ℤ) : Fin 4 → ℤ := ![c 0, c 0 + 2 * c 1, c 0 + 2 * c 2, c 0 + 2 * c 3]
def f4ToC (u : Fin 4 → ℤ) : Fin 4 → ℤ := ![u 0, (u 1 - u 0) / 2, (u 2 - u 0) / 2, (u 3 - u 0) / 2]
def f4Gram : Matrix (Fin 4) (Fin 4) ℤ := ![![4, 2, 2, 2], ![2, 4, 0, 0], ![2, 0, 4, 0], ![2, 0, 0, 4]]
def f4SimpleCoroots : Fin 4 → (Fin 4 → ℤ) := ![![0, 1, -1, 0], ![0, 0, 1, -1], ![1, 0, 0, 2], ![-1, -1, -1, -1]]
theorem f4_coroots_unimodular : (Matrix.of f4SimpleCoroots).det = -1 := by decide
lemma f4ToC_f4ToU (c : Fin 4 → ℤ) : f4ToC (f4ToU c) = c := by ext i; fin_cases i <;> simp [f4ToC, f4ToU]
lemma f4ToU_injective : Function.Injective f4ToU := Function.LeftInverse.injective f4ToC_f4ToU
private lemma f4ToU_dot (x y : Fin 4 → ℤ) : f4ToU x ⬝ᵥ f4ToU y = x ⬝ᵥ (f4Gram *ᵥ y) := by simp [f4ToU, f4Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
private lemma f4_strictDom_iff_u (c : Fin 4 → ℤ) : (∀ i : Fin 4, 0 < f4SimpleCoroots i ⬝ᵥ c) ↔
    f4ToU c 1 > f4ToU c 2 ∧ f4ToU c 2 > f4ToU c 3 ∧ f4ToU c 3 > 0 ∧ f4ToU c 0 > f4ToU c 1 + f4ToU c 2 + f4ToU c 3 :=
  ⟨fun h => by
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [f4SimpleCoroots, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega,
   fun ⟨h0, h1, h2, h3⟩ i => by
    simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    fin_cases i <;> simp [f4SimpleCoroots, dotProduct, Fin.sum_univ_four] <;> omega⟩

/-- **Concrete Rank-4 Weyl Group `W(F₄) = Aut(P(F₄), f4Gram) ⊂ GL₄(ℤ)`** (24-cell symmetry group, order `1152`). -/
@[ext] structure F4Weyl where
  val : Matrix (Fin 4) (Fin 4) ℤ
  orth : valᵀ * f4Gram * val = f4Gram
instance : DecidableEq F4Weyl := fun a b => decidable_of_iff (a.val = b.val) ⟨F4Weyl.ext, congrArg F4Weyl.val⟩
private lemma f4Weyl_det_pm1 (M : F4Weyl) : M.val.det = 1 ∨ M.val.det = -1 := by
  have hd : M.val.det * f4Gram.det * M.val.det = f4Gram.det := by simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det M.orth
  rw [show f4Gram.det = 64 by decide] at hd; exact Int.eq_one_or_neg_one_of_mul_eq_one (by linarith)
private lemma f4Weyl_det_sq (M : F4Weyl) : M.val.det * M.val.det = 1 := by rcases f4Weyl_det_pm1 M with h | h <;> simp [h]
instance : Group F4Weyl where
  one := ⟨1, by decide⟩
  mul A B := ⟨A.val * B.val, by
    have h := congrArg (fun X => B.valᵀ * X * B.val) A.orth; simpa [Matrix.transpose_mul, Matrix.mul_assoc, B.orth] using h⟩
  inv A := ⟨A.val.det • A.val.adjugate, by
    have hR : A.val * (A.val.det • A.val.adjugate) = 1 := by rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, f4Weyl_det_sq A, one_smul]
    have h := congrArg (fun X => (A.val.det • A.val.adjugate)ᵀ * X * (A.val.det • A.val.adjugate)) A.orth
    have hL : (A.val.det • A.val.adjugate)ᵀ * (A.valᵀ * f4Gram * A.val) * (A.val.det • A.val.adjugate) = f4Gram := by
      calc _ = (A.val * (A.val.det • A.val.adjugate))ᵀ * f4Gram * (A.val * (A.val.det • A.val.adjugate)) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = f4Gram := by rw [hR, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact h.symm.trans hL⟩
  mul_assoc A B C := F4Weyl.ext (Matrix.mul_assoc A.val B.val C.val); one_mul A := F4Weyl.ext (Matrix.one_mul A.val); mul_one A := F4Weyl.ext (Matrix.mul_one A.val)
  inv_mul_cancel A := F4Weyl.ext <| by change (A.val.det • A.val.adjugate) * A.val = 1; rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, f4Weyl_det_sq A, one_smul]
def f4WeylSign : F4Weyl →* ℤˣ where
  toFun M := if M.val.det = 1 then 1 else -1
  map_one' := by change (if (1 : Matrix (Fin 4) (Fin 4) ℤ).det = 1 then (1 : ℤˣ) else -1) = 1; simp
  map_mul' A B := by
    change (if (A.val * B.val).det = 1 then (1 : ℤˣ) else -1) = (if A.val.det = 1 then (1 : ℤˣ) else -1) * (if B.val.det = 1 then (1 : ℤˣ) else -1)
    rw [Matrix.det_mul]; rcases f4Weyl_det_pm1 A with hA | hA <;> rcases f4Weyl_det_pm1 B with hB | hB <;> simp [hA, hB]
instance f4MulAction : MulAction F4Weyl (Fin 4 → ℤ) where
  smul M c := M.val *ᵥ c; one_smul c := Matrix.one_mulVec c; mul_smul A B c := (Matrix.mulVec_mulVec c A.val B.val).symm
lemma f4ToU_smul_dot (M : F4Weyl) (x y : Fin 4 → ℤ) : f4ToU (M • x) ⬝ᵥ f4ToU (M • y) = f4ToU x ⬝ᵥ f4ToU y := by
  change f4ToU (M.val *ᵥ x) ⬝ᵥ f4ToU (M.val *ᵥ y) = _; rw [f4ToU_dot, f4ToU_dot, Matrix.dotProduct_mulVec,
    show (M.val *ᵥ x) ᵥ* f4Gram = (x ᵥ* M.valᵀ) ᵥ* f4Gram by rw [Matrix.vecMul_transpose], Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, M.orth, ← Matrix.dotProduct_mulVec]

/-- The `24` short roots and `24` long roots of `F₄` in `P(F₄) ≅ ℤ⁴`. -/
private def f4ShortList : List (Fin 4 → ℤ) :=
  ([![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2],
    ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
    ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1], ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]] : List (Fin 4 → ℤ)).map f4ToC
private def f4LongList : List (Fin 4 → ℤ) :=
  ([![2, 2, 0, 0], ![2, -2, 0, 0], ![-2, 2, 0, 0], ![-2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![-2, 0, 2, 0], ![-2, 0, -2, 0],
    ![2, 0, 0, 2], ![2, 0, 0, -2], ![-2, 0, 0, 2], ![-2, 0, 0, -2], ![0, 2, 2, 0], ![0, 2, -2, 0], ![0, -2, 2, 0], ![0, -2, -2, 0],
    ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, -2, 0, 2], ![0, -2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2], ![0, 0, -2, 2], ![0, 0, -2, -2]] : List (Fin 4 → ℤ)).map f4ToC
def f4ShortRoots : Finset (Fin 4 → ℤ) := f4ShortList.toFinset
def f4LongRoots : Finset (Fin 4 → ℤ) := f4LongList.toFinset
lemma card_f4ShortRoots : f4ShortRoots.card = 24 := by decide
lemma card_f4LongRoots : f4LongRoots.card = 24 := by decide
/-- The four standard basis vectors of `P(F₄) = ℤ⁴` lie in `f4ShortRoots`, so the root lattice
equals the full weight lattice `Q(F₄) = P(F₄)` (trivial center `P(F₄) / Q(F₄) = 0`). -/
theorem f4_rootLattice_eq_weightLattice : AddSubgroup.closure (f4ShortRoots : Set (Fin 4 → ℤ)) = ⊤ := by
  have hbasis : ∀ i : Fin 4, (Pi.single i (1 : ℤ) : Fin 4 → ℤ) ∈ f4ShortRoots := fun i => by fin_cases i <;> decide
  rw [eq_top_iff]; intro c _
  have hdecomp : c = ∑ i : Fin 4, c i • (Pi.single i (1 : ℤ) : Fin 4 → ℤ) := by ext j; fin_cases j <;> simp [Fin.sum_univ_four]
  rw [hdecomp]; exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (hbasis i)) (c i)
private lemma f4Norm_le_8_box {c : Fin 4 → ℤ} (h : f4ToU c ⬝ᵥ f4ToU c ≤ 8) :
    ∃ g : Fin 4 → Fin 5, c = ![(g 0 : ℤ) - 2, (g 1 : ℤ) - 2, (g 2 : ℤ) - 2, (g 3 : ℤ) - 2] := by
  have hsq : f4ToU c 0 * f4ToU c 0 + f4ToU c 1 * f4ToU c 1 + f4ToU c 2 * f4ToU c 2 + f4ToU c 3 * f4ToU c 3 ≤ 8 := by simpa [dotProduct, Fin.sum_univ_four] using h
  have hbnd (k : Fin 4) : -2 ≤ f4ToU c k ∧ f4ToU c k ≤ 2 := by
    have hk : f4ToU c k * f4ToU c k ≤ 8 := by fin_cases k <;> dsimp <;> nlinarith [mul_self_nonneg (f4ToU c 0), mul_self_nonneg (f4ToU c 1), mul_self_nonneg (f4ToU c 2), mul_self_nonneg (f4ToU c 3)]
    exact ⟨by by_contra; nlinarith, by by_contra; nlinarith⟩
  have h0 := hbnd 0; have h1 := hbnd 1; have h2 := hbnd 2; have h3 := hbnd 3
  simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  refine ⟨fun k => ⟨(c k + 2).toNat, by fin_cases k <;> dsimp <;> omega⟩, funext fun k => by fin_cases k <;> simp <;> omega⟩
private lemma mem_f4ShortRoots_iff (c : Fin 4 → ℤ) : c ∈ f4ShortRoots ↔ f4ToU c ⬝ᵥ f4ToU c = 4 := by
  refine ⟨fun hc => (show ∀ v ∈ f4ShortRoots, f4ToU v ⬝ᵥ f4ToU v = 4 by decide) c hc, fun hn => ?_⟩
  obtain ⟨g, hceq⟩ := f4Norm_le_8_box (c := c) (by omega)
  rw [hceq]; exact (show ∀ a0 a1 a2 a3 : Fin 5, let v : Fin 4 → ℤ := ![(a0 : ℤ) - 2, (a1 : ℤ) - 2, (a2 : ℤ) - 2, (a3 : ℤ) - 2]
    f4ToU v ⬝ᵥ f4ToU v = 4 → v ∈ f4ShortRoots by decide) (g 0) (g 1) (g 2) (g 3) (hceq ▸ hn)
private lemma mem_f4LongRoots_iff (c : Fin 4 → ℤ) : c ∈ f4LongRoots ↔ f4ToU c ⬝ᵥ f4ToU c = 8 := by
  refine ⟨fun hc => (show ∀ v ∈ f4LongRoots, f4ToU v ⬝ᵥ f4ToU v = 8 by decide) c hc, fun hn => ?_⟩
  obtain ⟨g, hceq⟩ := f4Norm_le_8_box (c := c) (by omega)
  rw [hceq]; exact (show ∀ a0 a1 a2 a3 : Fin 5, let v : Fin 4 → ℤ := ![(a0 : ℤ) - 2, (a1 : ℤ) - 2, (a2 : ℤ) - 2, (a3 : ℤ) - 2]
    f4ToU v ⬝ᵥ f4ToU v = 8 → v ∈ f4LongRoots by decide) (g 0) (g 1) (g 2) (g 3) (hceq ▸ hn)

/-! #### Orbit–Stabilizer Bijection `Fin 24 × ((Fin 3 → ℤˣ) × Equiv.Perm (Fin 3)) ≃ F4Weyl` (`|W(F₄)| = 1152`) -/

private def f4E0 : Fin 4 → ℤ := ![2, -1, -1, -1]
private def f4Neg : F4Weyl := ⟨-1, by decide⟩
private def f4H : F4Weyl := ⟨![![2, 1, 1, 1], ![-1, 0, -1, -1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], by decide⟩
private def f4F0 : F4Weyl := ⟨![![-1, 0, 0, 0], ![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]], by decide⟩
private def f4F1 : F4Weyl := ⟨![![1, 0, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], by decide⟩
private def f4F2 : F4Weyl := ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, 0, -1, 0], ![0, 0, 0, 1]], by decide⟩
private def f4F3 : F4Weyl := ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, -1]], by decide⟩
private def f4Sw01 : F4Weyl := ⟨![![1, 2, 0, 0], ![0, -1, 0, 0], ![0, -1, 1, 0], ![0, -1, 0, 1]], by decide⟩
private def f4Sw02 : F4Weyl := ⟨![![1, 0, 2, 0], ![0, 1, -1, 0], ![0, 0, -1, 0], ![0, 0, -1, 1]], by decide⟩
private def f4Sw03 : F4Weyl := ⟨![![1, 0, 0, 2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, -1]], by decide⟩
private def f4Refl0 : F4Weyl := ⟨![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]], by decide⟩
private def f4Refl1 : F4Weyl := ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], by decide⟩
private def f4Coset : Fin 24 → F4Weyl :=
  ![1, f4Neg, f4Sw01, f4Neg * f4Sw01, f4Sw02, f4Neg * f4Sw02, f4Sw03, f4Neg * f4Sw03,
    f4H, f4F3 * f4H, f4F2 * f4H, f4F2 * f4F3 * f4H, f4F1 * f4H, f4F1 * f4F3 * f4H, f4F1 * f4F2 * f4H, f4F1 * f4F2 * f4F3 * f4H,
    f4F0 * f4H, f4F0 * f4F3 * f4H, f4F0 * f4F2 * f4H, f4F0 * f4F2 * f4F3 * f4H, f4F0 * f4F1 * f4H, f4F0 * f4F1 * f4F3 * f4H, f4F0 * f4F1 * f4F2 * f4H, f4Neg * f4H]
private def f4StabMat (s : Fin 3 → ℤˣ) (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of fun i j => Fin.cases (if j = 0 then 1 else 0) (fun k => Fin.cases (if s k = 1 then 0 else -1) (fun l => if σ l = k then (s k : ℤ) else 0) j) i
private lemma f4ToU_stab (s : Fin 3 → ℤˣ) (σ : Equiv.Perm (Fin 3)) (c : Fin 4 → ℤ) :
    f4ToU (f4StabMat s σ *ᵥ c) 0 = f4ToU c 0 ∧ ∀ k : Fin 3, f4ToU (f4StabMat s σ *ᵥ c) k.succ = (s k : ℤ) * f4ToU c (σ.symm k).succ := by
  refine ⟨by simp [f4ToU, f4StabMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four], fun k => ?_⟩
  have hrow : (f4StabMat s σ *ᵥ c) k.succ = (if s k = 1 then 0 else -1) * c 0 + (s k : ℤ) * c (σ.symm k).succ := by
    change ∑ j : Fin 4, f4StabMat s σ k.succ j * c j = _; rw [Fin.sum_univ_succ]; simp only [f4StabMat, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]; congr 1
    rw [Finset.sum_eq_single (σ.symm k) (fun l _ hl => by simp [show σ l ≠ k from fun h => hl (by rw [← h, Equiv.symm_apply_apply])]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
  have h0 : (f4StabMat s σ *ᵥ c) 0 = c 0 := by simp [f4StabMat, Matrix.mulVec, dotProduct]
  have hu (v : Fin 4 → ℤ) (j : Fin 3) : f4ToU v j.succ = v 0 + 2 * v j.succ := by fin_cases j <;> rfl
  rw [hu, hu, h0, hrow]; rcases Int.units_eq_one_or (s k) with h | h <;> (simp [h]; try ring)
private def f4Stab (s : Fin 3 → ℤˣ) (σ : Equiv.Perm (Fin 3)) : F4Weyl :=
  ⟨f4StabMat s σ, by
    ext i j
    have hdot (x y : Fin 4 → ℤ) : x ⬝ᵥ (((f4StabMat s σ)ᵀ * f4Gram * f4StabMat s σ) *ᵥ y) = x ⬝ᵥ (f4Gram *ᵥ y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← f4ToU_dot, ← f4ToU_dot]
      change ∑ r : Fin 4, f4ToU (f4StabMat s σ *ᵥ x) r * f4ToU (f4StabMat s σ *ᵥ y) r = ∑ r : Fin 4, f4ToU x r * f4ToU y r
      conv_lhs => rw [Fin.sum_univ_succ]
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [(f4ToU_stab s σ x).1, (f4ToU_stab s σ y).1]; congr 1
      simp_rw [(f4ToU_stab s σ x).2, (f4ToU_stab s σ y).2]; rw [← Equiv.sum_comp σ.symm (fun k : Fin 3 => f4ToU x k.succ * f4ToU y k.succ)]
      exact Finset.sum_congr rfl fun k _ => by rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
    simpa [Matrix.mulVec_single, dotProduct_single] using hdot (Pi.single i 1) (Pi.single j 1)⟩
private lemma f4Stab_fix_e0 (s : Fin 3 → ℤˣ) (σ : Equiv.Perm (Fin 3)) : (f4Stab s σ) • f4E0 = f4E0 :=
  f4ToU_injective <| funext fun i => Fin.cases (f4ToU_stab s σ f4E0).1 (fun k => by
    change f4ToU (f4StabMat s σ *ᵥ f4E0) k.succ = f4ToU f4E0 k.succ; rw [(f4ToU_stab s σ f4E0).2]
    have hz (j : Fin 3) : f4ToU f4E0 j.succ = 0 := by fin_cases j <;> decide
    rw [hz, mul_zero, hz]) i
private lemma f4Weyl_eq_stab_of_fix_e0 {N : F4Weyl} (hN : N • f4E0 = f4E0) : ∃ s σ, N = f4Stab s σ := by
  let ej (j : Fin 3) : Fin 4 → ℤ := Pi.single j.succ 1
  have he (j : Fin 3) : ∃ (p : Fin 3) (ε : ℤˣ), f4ToU (N • ej j) = Pi.single p.succ (2 * (ε : ℤ)) := by
    have hnorm : f4ToU (N • ej j) ⬝ᵥ f4ToU (N • ej j) = 4 := by rw [f4ToU_smul_dot]; fin_cases j <;> decide
    have horth : f4ToU (N • ej j) 0 = 0 := by
      have h0 : f4ToU (N • ej j) ⬝ᵥ f4ToU (N • f4E0) = 0 := by rw [f4ToU_smul_dot]; fin_cases j <;> decide
      rw [hN] at h0; simp [f4ToU, f4E0, dotProduct, Fin.sum_univ_four] at h0; change (N • ej j) 0 = 0; omega
    exact (show ∀ c ∈ f4ShortRoots, f4ToU c 0 = 0 → ∃ (p : Fin 3) (ε : ℤˣ), f4ToU c = Pi.single p.succ (2 * (ε : ℤ)) by decide) _ ((mem_f4ShortRoots_iff _).mpr hnorm) horth
  choose p ε hp using he
  have hpinj : Function.Injective p := fun j₁ j₂ h => by
    by_contra hne
    have h0 : f4ToU (N • ej j₁) ⬝ᵥ f4ToU (N • ej j₂) = 0 := by rw [f4ToU_smul_dot]; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
    rw [hp j₁, hp j₂, h, dotProduct_single, Pi.single_eq_same] at h0
    rcases Int.units_eq_one_or (ε j₁) with h1 | h1 <;> rcases Int.units_eq_one_or (ε j₂) with h2 | h2 <;> simp [h1, h2] at h0
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj); let s : Fin 3 → ℤˣ := fun k => ε (σ.symm k)
  refine ⟨s, σ, F4Weyl.ext ?_⟩
  have hcol (j : Fin 3) : N.val *ᵥ ej j = (f4Stab s σ).val *ᵥ ej j := f4ToU_injective <| funext fun i => Fin.cases
    (by change f4ToU (N • ej j) 0 = f4ToU (f4StabMat s σ *ᵥ ej j) 0; rw [hp j, (f4ToU_stab s σ _).1, Pi.single_eq_of_ne (Fin.succ_ne_zero _).symm]
        exact (show ∀ a : Fin 3, f4ToU (ej a) 0 = 0 by decide) j |>.symm)
    (fun k => by
      change f4ToU (N • ej j) k.succ = f4ToU (f4StabMat s σ *ᵥ ej j) k.succ; rw [hp j, (f4ToU_stab s σ _).2]
      have hu : ∀ a b : Fin 3, f4ToU (ej a) b.succ = if b = a then 2 else 0 := by decide
      rw [hu j (σ.symm k), Pi.single_apply]; by_cases hk : k = p j
      · subst hk; simp [s, show σ.symm (p j) = j from σ.symm_apply_apply j, mul_comm]
      · simp [show k.succ ≠ (p j).succ from fun h => hk (Fin.succ_injective _ h), show σ.symm k ≠ j from fun h => hk (by simpa [σ] using congrArg σ h)]) i
  have hcol0 : N.val *ᵥ Pi.single 0 (1 : ℤ) = (f4Stab s σ).val *ᵥ Pi.single 0 (1 : ℤ) := by
    have hsum : (2 : ℤ) • Pi.single 0 (1 : ℤ) = f4E0 + ej 0 + ej 1 + ej 2 := by decide
    have h2 : (2 : ℤ) • (N.val *ᵥ Pi.single 0 (1 : ℤ)) = (2 : ℤ) • ((f4Stab s σ).val *ᵥ Pi.single 0 (1 : ℤ)) := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hsum, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
        show N.val *ᵥ f4E0 = (f4Stab s σ).val *ᵥ f4E0 from hN.trans (f4Stab_fix_e0 s σ).symm, hcol 0, hcol 1, hcol 2]
    ext i; have := congrFun h2 i; simp only [Pi.smul_apply, smul_eq_mul] at this; omega
  ext i j; refine Fin.cases (by simpa [Matrix.mulVec_single] using congrFun hcol0 i) (fun k => by simpa [ej, Matrix.mulVec_single] using congrFun (hcol k) i) j

/-- **Orbit–Stabilizer Bijection `Fin 24 × ((Fin 3 → ℤˣ) × Equiv.Perm (Fin 3)) ≃ F4Weyl`** and **`|W(F₄)| = 1152`**. -/
def f4WeylEquiv : Fin 24 × (Fin 3 → ℤˣ) × Equiv.Perm (Fin 3) ≃ F4Weyl :=
  Equiv.ofBijective (fun p => f4Coset p.1 * f4Stab p.2.1 p.2.2) ⟨by
    rintro ⟨k₁, s₁, σ₁⟩ ⟨k₂, s₂, σ₂⟩ h
    have hk : k₁ = k₂ := (show ∀ a b : Fin 24, (f4Coset a) • f4E0 = (f4Coset b) • f4E0 → a = b by decide) k₁ k₂ <| by simpa [mul_smul, f4Stab_fix_e0] using congrArg (· • f4E0) h
    subst hk; have hval := congrArg F4Weyl.val (mul_left_cancel h)
    have hσ : σ₁ = σ₂ := Equiv.ext fun l => by
      have h' := congrFun (congrFun hval (σ₁ l).succ) l.succ; simp only [f4Stab, f4StabMat, Matrix.of_apply, Fin.cases_succ, ↓reduceIte] at h'
      by_contra hne; simp only [Ne.symm hne, ↓reduceIte] at h'; rcases Int.units_eq_one_or (s₁ (σ₁ l)) with h1 | h1 <;> simp [h1] at h'
    subst hσ; have hs : s₁ = s₂ := funext fun k => Units.ext (by
      have h' := congrFun (congrFun hval k.succ) (σ₁.symm k).succ; simpa only [f4Stab, f4StabMat, Matrix.of_apply, Fin.cases_succ, Equiv.apply_symm_apply, ↓reduceIte] using h')
    subst hs; rfl,
    fun M => by
      obtain ⟨k, hk⟩ := (show ∀ c ∈ f4ShortRoots, ∃ k : Fin 24, (f4Coset k) • f4E0 = c by decide) (M • f4E0) ((mem_f4ShortRoots_iff _).mpr (by rw [f4ToU_smul_dot]; decide))
      obtain ⟨s, σ, hN⟩ := f4Weyl_eq_stab_of_fix_e0 (N := (f4Coset k)⁻¹ * M) (by rw [mul_smul, ← hk, inv_smul_smul])
      exact ⟨(k, s, σ), by dsimp only; rw [← hN, mul_inv_cancel_left]⟩⟩
instance : Fintype F4Weyl := Fintype.ofEquiv _ f4WeylEquiv
theorem card_f4Weyl : Fintype.card F4Weyl = 1152 := by
  rw [Fintype.card_congr f4WeylEquiv.symm]; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_perm, show Fintype.card ℤˣ = 2 by decide]; norm_num

/-- **Chamber Disjointness for `W(F₄)` (`|W(F₄)| = 1152`)** via the positive-cone short-root inequality `u₂ 0 ≤ u₁ 0 ≤ u₂ 0`. -/
theorem f4_chamber_disjoint (c₁ c₂ : Fin 4 → ℤ)
    (hc₁ : ∀ i : Fin 4, 0 < f4SimpleCoroots i ⬝ᵥ c₁) (hc₂ : ∀ i : Fin 4, 0 < f4SimpleCoroots i ⬝ᵥ c₂) (M : F4Weyl) (hM : M.val *ᵥ c₁ = c₂) : c₁ = c₂ ∧ M = 1 := by
  have hu₁ := (f4_strictDom_iff_u c₁).mp hc₁; have hu₂ := (f4_strictDom_iff_u c₂).mp hc₂
  have hle (x y : Fin 4 → ℤ) (N : F4Weyl) (hx : f4ToU x 1 > f4ToU x 2 ∧ f4ToU x 2 > f4ToU x 3 ∧ f4ToU x 3 > 0 ∧ f4ToU x 0 > f4ToU x 1 + f4ToU x 2 + f4ToU x 3)
      (hN : N • x = y) : f4ToU y 0 ≤ f4ToU x 0 ∧ (f4ToU y 0 = f4ToU x 0 → N⁻¹ • f4E0 = f4E0) := by
    have hdot : 2 * f4ToU y 0 = f4ToU x ⬝ᵥ f4ToU (N⁻¹ • f4E0) := by
      have h1 : f4ToU y ⬝ᵥ f4ToU f4E0 = f4ToU x ⬝ᵥ f4ToU (N⁻¹ • f4E0) := by rw [← hN, ← smul_inv_smul N f4E0, f4ToU_smul_dot]; rw [smul_inv_smul]
      have h2 : f4ToU y ⬝ᵥ f4ToU f4E0 = 2 * f4ToU y 0 := by simp [f4ToU, f4E0, dotProduct, Fin.sum_univ_four]; ring
      exact h2.symm.trans h1
    have hmem : N⁻¹ • f4E0 ∈ f4ShortRoots := (mem_f4ShortRoots_iff _).mpr (by rw [f4ToU_smul_dot]; decide)
    have hpos : ∀ r ∈ f4ShortRoots, r = f4E0 ∨ (2 - f4ToU r 0 ≥ 1 ∧ 2 - f4ToU r 0 - f4ToU r 1 ≥ 0 ∧
        4 - 2 * f4ToU r 0 - f4ToU r 1 - f4ToU r 2 ≥ 0 ∧ 6 - 3 * f4ToU r 0 - f4ToU r 1 - f4ToU r 2 - f4ToU r 3 ≥ 0) := by decide
    rcases hpos _ hmem with heq | ⟨ca, cb, cc, cd⟩
    · rw [heq] at hdot; have h2 : f4ToU x ⬝ᵥ f4ToU f4E0 = 2 * f4ToU x 0 := by simp [f4ToU, f4E0, dotProduct, Fin.sum_univ_four]; ring
      rw [h2] at hdot; exact ⟨by omega, fun _ => heq⟩
    · set a := f4ToU x 0 - f4ToU x 1 - f4ToU x 2 - f4ToU x 3; set b := f4ToU x 1 - f4ToU x 2; set c := f4ToU x 2 - f4ToU x 3; set d := f4ToU x 3; set v := f4ToU (N⁻¹ • f4E0)
      have hid : 2 * f4ToU x 0 - f4ToU x ⬝ᵥ v = (2 - v 0) * a + (2 - v 0 - v 1) * b + (4 - 2 * v 0 - v 1 - v 2) * c + (6 - 3 * v 0 - v 1 - v 2 - v 3) * d := by simp only [dotProduct, Fin.sum_univ_four, a, b, c, d]; ring
      have hgt : 0 < 2 * f4ToU x 0 - f4ToU x ⬝ᵥ v := by rw [hid]; nlinarith
      exact ⟨by omega, fun he => absurd he (by omega)⟩
  have h12 := hle c₁ c₂ M hu₁ hM; have h21 := hle c₂ c₁ M⁻¹ hu₂ (by rw [← hM]; exact inv_smul_smul M c₁)
  have hfix : M • f4E0 = f4E0 := by simpa [smul_inv_smul] using (congrArg (M • ·) (h12.2 (le_antisymm h12.1 h21.1))).symm
  obtain ⟨s, σ, rfl⟩ := f4Weyl_eq_stab_of_fix_e0 hfix
  have hrel (k : Fin 3) : (s k : ℤ) * f4ToU c₁ (σ.symm k).succ = f4ToU c₂ k.succ := by rw [← (f4ToU_stab s σ c₁).2 k]; exact congrFun (congrArg f4ToU hM) k.succ
  have hs1 (k : Fin 3) : s k = 1 := by
    have h := hrel k; have hp1 : 0 < f4ToU c₁ (σ.symm k).succ := by generalize hm : σ.symm k = m; fin_cases m <;> dsimp <;> omega
    have hp2 : 0 < f4ToU c₂ k.succ := by fin_cases k <;> dsimp <;> omega
    rcases Int.units_eq_one_or (s k) with hs | hs; · exact hs
    · simp [hs] at h; omega
  have ha1 : StrictAnti (fun k : Fin 3 => f4ToU c₁ k.succ) := fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp; omega)
  have ha2 : StrictAnti (fun k : Fin 3 => f4ToU c₂ k.succ) := fun a b hab => by fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp; omega)
  have hσ1 : σ = 1 := Equiv.symm_bijective.injective <| strictMono_perm_eq_one fun a b hab =>
    ha1.lt_iff_gt.mp (by have hA := hrel a; have hB := hrel b; simp [hs1] at hA hB; rw [hA, hB]; exact ha2 hab)
  have hM1 : f4Stab s σ = 1 := by have hs_eq : s = fun _ => 1 := funext hs1; subst hs_eq hσ1; decide
  rw [hM1] at hM; exact ⟨by simpa [show (1 : F4Weyl).val = 1 from rfl] using hM, hM1⟩

/-- **Concrete Rank-4 Exceptional Compact `F₄` Weyl Data (`|W(F₄)| = 1152`).** -/
def f4CompactWeylData : CompactWeylData 4 where
  W := F4Weyl; action := f4MulAction; smul_add := fun M a b => Matrix.mulVec_add M.val a b
  sign := f4WeylSign; simpleCoroots := f4SimpleCoroots; chamber_disjoint := f4_chamber_disjoint

/-! #### Explicit `F₄` Characters (`1`, `26`, `52`), Weyl Alternator Identities, `26 ⊗ 26`, & 4D Orthonormality -/

def f4Rho : Fin 4 → ℤ := f4ToC ![11, 5, 3, 1]
def f4Shift26 : Fin 4 → ℤ := f4ToC ![13, 5, 3, 1]
def f4Shift52 : Fin 4 → ℤ := f4ToC ![13, 7, 3, 1]
def f4Shift273 : Fin 4 → ℤ := f4ToC ![14, 6, 4, 2]
def f4Shift324 : Fin 4 → ℤ := f4ToC ![15, 5, 3, 1]
def f4WeylDenom (θ : Fin 4 → ℝ) : ℂ := weylAlt f4CompactWeylData f4Rho θ
def f4CharTriv (_ : Fin 4 → ℝ) : ℂ := 1
def f4Char26 (θ : Fin 4 → ℝ) : ℂ := 2 + ∑ c ∈ f4ShortRoots, torusChar 4 c θ
def f4Char52 (θ : Fin 4 → ℝ) : ℂ := 4 + (∑ c ∈ f4ShortRoots, torusChar 4 c θ) + ∑ c ∈ f4LongRoots, torusChar 4 c θ
theorem f4Char_dims : f4CharTriv 0 = 1 ∧ f4Char26 0 = 26 ∧ f4Char52 0 = 52 := by
  have hs : ∑ c ∈ f4ShortRoots, torusChar 4 c 0 = 24 := by simp [torusChar_zero_angle, card_f4ShortRoots]
  have hl : ∑ c ∈ f4LongRoots, torusChar 4 c 0 = 24 := by simp [torusChar_zero_angle, card_f4LongRoots]
  exact ⟨rfl, by simp [f4Char26, hs]; norm_num, by simp [f4Char52, hs, hl]; norm_num⟩

private lemma f4Refl_signs : f4WeylSign f4Refl0 = -1 ∧ f4WeylSign f4Refl1 = -1 ∧ f4WeylSign f4F3 = -1 ∧ f4WeylSign f4H = -1 :=
  ⟨by simp [f4WeylSign, show f4Refl0.val.det = -1 by decide], by simp [f4WeylSign, show f4Refl1.val.det = -1 by decide],
   by simp [f4WeylSign, show f4F3.val.det = -1 by decide], by simp [f4WeylSign, show f4H.val.det = -1 by decide]⟩
private def f4OnWall (c : Fin 4 → ℤ) : Bool := decide (f4Refl0.val *ᵥ c = c ∨ f4Refl1.val *ᵥ c = c ∨ f4F3.val *ᵥ c = c ∨ f4H.val *ᵥ c = c)
private lemma f4Alt_neg_of_refl {r : F4Weyl} (hr : f4WeylSign r = -1) {c d : Fin 4 → ℤ} (h : r.val *ᵥ c = d) (θ : Fin 4 → ℝ) :
    weylAlt f4CompactWeylData d θ = -weylAlt f4CompactWeylData c θ := by
  have hs := weylAlt_smul f4CompactWeylData r c θ
  change weylAlt f4CompactWeylData (r.val *ᵥ c) θ = ((f4WeylSign r : ℤ) : ℂ) * weylAlt f4CompactWeylData c θ at hs
  rw [h, hr] at hs; simpa using hs
private lemma f4Alt_zero_of_wall (c : Fin 4 → ℤ) (h : f4OnWall c = true) (θ : Fin 4 → ℝ) : weylAlt f4CompactWeylData c θ = 0 := by
  rcases of_decide_eq_true h with h | h | h | h
  exacts [weylAlt_eq_zero_of_odd_fix f4CompactWeylData (w := f4Refl0) h f4Refl_signs.1 θ,
    weylAlt_eq_zero_of_odd_fix f4CompactWeylData (w := f4Refl1) h f4Refl_signs.2.1 θ,
    weylAlt_eq_zero_of_odd_fix f4CompactWeylData (w := f4F3) h f4Refl_signs.2.2.1 θ,
    weylAlt_eq_zero_of_odd_fix f4CompactWeylData (w := f4H) h f4Refl_signs.2.2.2 θ]
private lemma f4Alt_zero_of_refl_wall {r : F4Weyl} (hr : f4WeylSign r = -1) (c d : Fin 4 → ℤ) (h : r.val *ᵥ d = c)
    (hw : f4OnWall d = true) (θ : Fin 4 → ℝ) : weylAlt f4CompactWeylData c θ = 0 := by rw [f4Alt_neg_of_refl hr h θ, f4Alt_zero_of_wall d hw θ, neg_zero]
private lemma f4_list_sum_filter (L : List (Fin 4 → ℤ)) (s : Fin 4 → ℤ) (θ : Fin 4 → ℝ) :
    (L.map (fun c => weylAlt f4CompactWeylData (s + c) θ)).sum = ((L.filter (fun c => !f4OnWall (s + c))).map (fun c => weylAlt f4CompactWeylData (s + c) θ)).sum := by
  induction L with | nil => rfl | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]; cases hw : f4OnWall (s + a); · simp
    · simp [f4Alt_zero_of_wall (s + a) hw θ]

/-- **Exact `F₄` Weyl Alternator Identities (`1`, `26`, `52`, and `26 ⊗ 26 = 1 ⊕ 26 ⊕ 52 ⊕ 273 ⊕ 324`).** -/
theorem f4_weylAlt_identities (θ : Fin 4 → ℝ) :
    f4WeylDenom θ * f4CharTriv θ = weylAlt f4CompactWeylData f4Rho θ ∧ f4WeylDenom θ * f4Char26 θ = weylAlt f4CompactWeylData f4Shift26 θ ∧
    f4WeylDenom θ * f4Char52 θ = weylAlt f4CompactWeylData f4Shift52 θ ∧
    f4WeylDenom θ * (f4Char26 θ * f4Char26 θ) = weylAlt f4CompactWeylData f4Rho θ + weylAlt f4CompactWeylData f4Shift26 θ +
      weylAlt f4CompactWeylData f4Shift52 θ + weylAlt f4CompactWeylData f4Shift273 θ + weylAlt f4CompactWeylData f4Shift324 θ := by
  have hmul (L : List (Fin 4 → ℤ)) (hnd : L.Nodup) (hinv : ∀ w : F4Weyl, ∀ μ ∈ L.toFinset, w • μ ∈ L.toFinset) (s : Fin 4 → ℤ) :
      weylAlt f4CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 4 c θ) =
        ((L.filter (fun c => !f4OnWall (s + c))).map (fun c => weylAlt f4CompactWeylData (s + c) θ)).sum := by
    rw [show weylAlt f4CompactWeylData s θ * (∑ c ∈ L.toFinset, torusChar 4 c θ) = ∑ c ∈ L.toFinset, weylAlt f4CompactWeylData (s + c) θ by
      simpa using weylAlt_mul_invariant_char f4CompactWeylData s L.toFinset (fun _ => 1) hinv (fun _ _ _ => rfl) θ,
      List.sum_toFinset _ hnd, f4_list_sum_filter]
  have hmulS (s : Fin 4 → ℤ) := hmul f4ShortList (by decide) (fun w μ hμ => (mem_f4ShortRoots_iff _).mpr ((f4ToU_smul_dot w μ μ).trans ((mem_f4ShortRoots_iff μ).mp hμ))) s
  have hmulL (s : Fin 4 → ℤ) := hmul f4LongList (by decide) (fun w μ hμ => (mem_f4LongRoots_iff _).mpr ((f4ToU_smul_dot w μ μ).trans ((mem_f4LongRoots_iff μ).mp hμ))) s
  have h26 : f4WeylDenom θ * f4Char26 θ = weylAlt f4CompactWeylData f4Shift26 θ := by
    rw [f4Char26, mul_add, f4WeylDenom, f4ShortRoots, hmulS, show f4ShortList.filter (fun c => !f4OnWall (f4Rho + c)) = [f4ToC ![2, 0, 0, 0], f4ToC ![0, 0, 0, -2], f4ToC ![-1, 1, 1, 1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show f4Rho + f4ToC ![2, 0, 0, 0] = f4Shift26 by decide, f4Alt_neg_of_refl f4Refl_signs.2.2.1 (c := f4Rho) (d := f4Rho + f4ToC ![0, 0, 0, -2]) (by decide) θ,
      f4Alt_neg_of_refl f4Refl_signs.2.2.2 (c := f4Rho) (d := f4Rho + f4ToC ![-1, 1, 1, 1]) (by decide) θ]; ring
  have h52 : f4WeylDenom θ * f4Char52 θ = weylAlt f4CompactWeylData f4Shift52 θ := by
    rw [show f4Char52 θ = f4Char26 θ + 2 + ∑ c ∈ f4LongRoots, torusChar 4 c θ by simp only [f4Char52, f4Char26]; ring, mul_add, mul_add, h26, f4WeylDenom, f4LongRoots, hmulL,
      show f4LongList.filter (fun c => !f4OnWall (f4Rho + c)) = [f4ToC ![2, 2, 0, 0], f4ToC ![-2, 2, 0, 0], f4ToC ![2, 0, 0, -2], f4ToC ![-2, 0, 0, -2],
        f4ToC ![0, 2, 2, 0], f4ToC ![0, -2, 2, 0], f4ToC ![0, 2, 0, -2], f4ToC ![0, 0, -2, 2], f4ToC ![0, 0, -2, -2]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show f4Rho + f4ToC ![2, 2, 0, 0] = f4Shift52 by decide, f4Alt_neg_of_refl f4Refl_signs.2.2.1 (c := f4Shift26) (d := f4Rho + f4ToC ![2, 0, 0, -2]) (by decide) θ,
      f4Alt_neg_of_refl f4Refl_signs.1 (c := f4Rho) (d := f4Rho + f4ToC ![0, -2, 2, 0]) (by decide) θ, f4Alt_neg_of_refl f4Refl_signs.2.1 (c := f4Rho) (d := f4Rho + f4ToC ![0, 0, -2, 2]) (by decide) θ,
      f4Alt_zero_of_refl_wall f4Refl_signs.2.2.2 (f4Rho + f4ToC ![-2, 2, 0, 0]) (f4ToC ![10, 6, 2, 0]) (by decide) (by decide) θ,
      f4Alt_zero_of_refl_wall f4Refl_signs.2.2.1 (f4Rho + f4ToC ![-2, 0, 0, -2]) (f4ToC ![9, 5, 3, 1]) (by decide) (by decide) θ,
      f4Alt_zero_of_refl_wall f4Refl_signs.2.2.2 (f4Rho + f4ToC ![0, 2, 2, 0]) (f4ToC ![12, 6, 4, 0]) (by decide) (by decide) θ,
      f4Alt_zero_of_refl_wall f4Refl_signs.2.2.1 (f4Rho + f4ToC ![0, 2, 0, -2]) (f4ToC ![11, 7, 3, 1]) (by decide) (by decide) θ,
      f4Alt_zero_of_refl_wall f4Refl_signs.2.2.1 (f4Rho + f4ToC ![0, 0, -2, -2]) (f4ToC ![11, 5, 1, 1]) (by decide) (by decide) θ]; ring
  have h26sq : f4WeylDenom θ * (f4Char26 θ * f4Char26 θ) = weylAlt f4CompactWeylData f4Rho θ + weylAlt f4CompactWeylData f4Shift26 θ +
      weylAlt f4CompactWeylData f4Shift52 θ + weylAlt f4CompactWeylData f4Shift273 θ + weylAlt f4CompactWeylData f4Shift324 θ := by
    rw [← mul_assoc, h26, f4Char26, mul_add, f4ShortRoots, hmulS, show f4ShortList.filter (fun c => !f4OnWall (f4Shift26 + c)) = [f4ToC ![2, 0, 0, 0], f4ToC ![-2, 0, 0, 0], f4ToC ![0, 2, 0, 0], f4ToC ![0, 0, 0, -2], f4ToC ![1, 1, 1, 1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show f4Shift26 + f4ToC ![2, 0, 0, 0] = f4Shift324 by decide, show f4Shift26 + f4ToC ![-2, 0, 0, 0] = f4Rho by decide, show f4Shift26 + f4ToC ![0, 2, 0, 0] = f4Shift52 by decide,
      show f4Shift26 + f4ToC ![1, 1, 1, 1] = f4Shift273 by decide, f4Alt_neg_of_refl f4Refl_signs.2.2.1 (c := f4Shift26) (d := f4Shift26 + f4ToC ![0, 0, 0, -2]) (by decide) θ]; ring
  exact ⟨by simp [f4CharTriv, f4WeylDenom], h26, h52, h26sq⟩

/-- **4D `F₄` Torus Character Orthonormality with Weyl Density `|Δ_{F₄}|² / 1152` & `26 ⊗ 26` Multiplicities.** -/
theorem f4_weylInner_orthonormal :
    let D := f4CompactWeylData; let Δ := f4WeylDenom
    weylInner D Δ f4CharTriv f4CharTriv = 1 ∧ weylInner D Δ f4Char26 f4Char26 = 1 ∧ weylInner D Δ f4Char52 f4Char52 = 1 ∧
    weylInner D Δ f4CharTriv f4Char26 = 0 ∧ weylInner D Δ f4CharTriv f4Char52 = 0 ∧ weylInner D Δ f4Char26 f4Char52 = 0 ∧
    weylInner D Δ (fun θ => f4Char26 θ * f4Char26 θ) f4CharTriv = 1 ∧ weylInner D Δ (fun θ => f4Char26 θ * f4Char26 θ) f4Char26 = 1 ∧
    weylInner D Δ (fun θ => f4Char26 θ * f4Char26 θ) f4Char52 = 1 ∧ weylInner D Δ (fun θ => f4Char26 θ * f4Char26 θ) (fun θ => f4Char26 θ * f4Char26 θ) = 5 := by
  let s5 : Fin 5 → (Fin 4 → ℤ) := ![f4Rho, f4Shift26, f4Shift52, f4Shift273, f4Shift324]
  have hs5_dom : ∀ k ∈ (Finset.univ : Finset (Fin 5)), f4CompactWeylData.IsStrictDom (s5 k) := fun k _ i => by fin_cases k <;> fin_cases i <;> decide
  have hs5_inj : ∀ k₁ ∈ (Finset.univ : Finset (Fin 5)), ∀ k₂ ∈ (Finset.univ : Finset (Fin 5)), s5 k₁ = s5 k₂ → k₁ = k₂ := fun k₁ _ k₂ _ h => by fin_cases k₁ <;> fin_cases k₂ <;> first | rfl | exact absurd h (by decide)
  have hR : f4CompactWeylData.IsStrictDom f4Rho := hs5_dom 0 (Finset.mem_univ _); have h26 : f4CompactWeylData.IsStrictDom f4Shift26 := hs5_dom 1 (Finset.mem_univ _); have h52 : f4CompactWeylData.IsStrictDom f4Shift52 := hs5_dom 2 (Finset.mem_univ _)
  have hdec (θ : Fin 4 → ℝ) : f4WeylDenom θ * (f4Char26 θ * f4Char26 θ) = ∑ k ∈ (Finset.univ : Finset (Fin 5)), (1 : ℂ) * weylAlt f4CompactWeylData (s5 k) θ := by rw [(f4_weylAlt_identities θ).2.2.2]; simp [Fin.sum_univ_five, s5]
  have hmult (t : Fin 4 → ℤ) (g : (Fin 4 → ℝ) → ℂ) (ht : f4CompactWeylData.IsStrictDom t) (hg : ∀ θ, f4WeylDenom θ * g θ = weylAlt f4CompactWeylData t θ) (hsum : ∑ k : Fin 5, (if s5 k = t then (1 : ℂ) else 0) = 1) :
      weylInner f4CompactWeylData f4WeylDenom (fun θ => f4Char26 θ * f4Char26 θ) g = 1 := by rw [compact_weylInner_decomp_multiplicity f4CompactWeylData Finset.univ (fun _ => 1) s5 hs5_dom ht hdec hg]; simpa only [one_mul] using hsum
  refine ⟨by simpa using compact_weylInner_orthogonality f4CompactWeylData hR hR (fun θ => (f4_weylAlt_identities θ).1) (fun θ => (f4_weylAlt_identities θ).1),
    by simpa using compact_weylInner_orthogonality f4CompactWeylData h26 h26 (fun θ => (f4_weylAlt_identities θ).2.1) (fun θ => (f4_weylAlt_identities θ).2.1),
    by simpa using compact_weylInner_orthogonality f4CompactWeylData h52 h52 (fun θ => (f4_weylAlt_identities θ).2.2.1) (fun θ => (f4_weylAlt_identities θ).2.2.1),
    by simpa [show f4Rho ≠ f4Shift26 by decide] using compact_weylInner_orthogonality f4CompactWeylData hR h26 (fun θ => (f4_weylAlt_identities θ).1) (fun θ => (f4_weylAlt_identities θ).2.1),
    by simpa [show f4Rho ≠ f4Shift52 by decide] using compact_weylInner_orthogonality f4CompactWeylData hR h52 (fun θ => (f4_weylAlt_identities θ).1) (fun θ => (f4_weylAlt_identities θ).2.2.1),
    by simpa [show f4Shift26 ≠ f4Shift52 by decide] using compact_weylInner_orthogonality f4CompactWeylData h26 h52 (fun θ => (f4_weylAlt_identities θ).2.1) (fun θ => (f4_weylAlt_identities θ).2.2.1),
    hmult f4Rho f4CharTriv hR (fun θ => (f4_weylAlt_identities θ).1) (by rw [Fin.sum_univ_five]; simp only [s5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, show f4Shift26 ≠ f4Rho by decide, show f4Shift52 ≠ f4Rho by decide, show f4Shift273 ≠ f4Rho by decide, show f4Shift324 ≠ f4Rho by decide]; norm_num),
    hmult f4Shift26 f4Char26 h26 (fun θ => (f4_weylAlt_identities θ).2.1) (by rw [Fin.sum_univ_five]; simp only [s5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, show f4Rho ≠ f4Shift26 by decide, show f4Shift52 ≠ f4Shift26 by decide, show f4Shift273 ≠ f4Shift26 by decide, show f4Shift324 ≠ f4Shift26 by decide]; norm_num),
    hmult f4Shift52 f4Char52 h52 (fun θ => (f4_weylAlt_identities θ).2.2.1) (by rw [Fin.sum_univ_five]; simp only [s5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, show f4Rho ≠ f4Shift52 by decide, show f4Shift26 ≠ f4Shift52 by decide, show f4Shift273 ≠ f4Shift52 by decide, show f4Shift324 ≠ f4Shift52 by decide]; norm_num),
    by rw [compact_weylInner_decomp_norm_sq f4CompactWeylData Finset.univ (fun _ => 1) s5 hs5_dom hs5_inj hdec]; norm_num⟩

/-! ### 3. Cross-Family Instantiation: Rank-2 Exceptional `G₂` (`|W(G₂)| = 12`) -/

private def g2Ext (x : Fin 2 → ℤ) : Fin 3 → ℤ := ![x 0, x 1, 0]
private def g2Act (w : Equiv.Perm (Fin 3) × ℤˣ) (x : Fin 2 → ℤ) : Fin 2 → ℤ := fun j => (w.2 : ℤ) * (g2Ext x (w.1.symm j.castSucc) - g2Ext x (w.1.symm 2))
private instance g2MulAction : MulAction (Equiv.Perm (Fin 3) × ℤˣ) (Fin 2 → ℤ) where
  smul := g2Act
  one_smul x := funext fun j => by change g2Act 1 x j = x j; fin_cases j <;> simp [g2Act, g2Ext, Equiv.Perm.one_def]
  mul_smul w₁ w₂ x := funext fun j => by
    change g2Act (w₁ * w₂) x j = g2Act w₁ (g2Act w₂ x) j
    have hs (k : Fin 3) : g2Ext (g2Act w₂ x) k = (w₂.2 : ℤ) * (g2Ext x (w₂.1.symm k) - g2Ext x (w₂.1.symm 2)) := by fin_cases k <;> simp [g2Ext, g2Act]
    simp only [g2Act, Prod.snd_mul, Prod.fst_mul, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Units.val_mul, hs]; ring

/-- **Concrete Rank-2 Exceptional `G₂` Weyl Data (`|W(G₂)| = 12`).** -/
def g2CompactWeylData : CompactWeylData 2 where
  W := Equiv.Perm (Fin 3) × ℤˣ; action := g2MulAction; sign := Equiv.Perm.sign.comp (MonoidHom.fst _ _); simpleCoroots := ![![1, -1], ![-1, 2]]
  smul_add w x y := funext fun j => by
    change g2Act w (x + y) j = g2Act w x j + g2Act w y j
    have he (k : Fin 3) : g2Ext (x + y) k = g2Ext x k + g2Ext y k := by fin_cases k <;> simp [g2Ext]
    simp only [g2Act, he]; ring
  chamber_disjoint s₁ s₂ hs₁ hs₂ w hw := by
    have h10 := hs₁ 0; have h11 := hs₁ 1; have h20 := hs₂ 0; have h21 := hs₂ 1
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h10 h11 h20 h21
    rcases w with ⟨σ, ε⟩; change g2Act (σ, ε) s₁ = s₂ at hw
    have hw0 := congrFun hw 0; have hw1 := congrFun hw 1; simp only [g2Act, g2Ext, Fin.castSucc_zero, Fin.castSucc_one] at hw0 hw1
    generalize ha : σ.symm 0 = a at hw0 hw1; generalize hb : σ.symm 1 = b at hw0 hw1; generalize hc : σ.symm 2 = c at hw0 hw1
    have hab : a ≠ b := fun h => absurd (σ.symm.injective (ha.trans (h.trans hb.symm))) (by decide)
    have hac : a ≠ c := fun h => absurd (σ.symm.injective (ha.trans (h.trans hc.symm))) (by decide)
    have hbc : b ≠ c := fun h => absurd (σ.symm.injective (hb.trans (h.trans hc.symm))) (by decide)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | (simp at hw0 hw1; try omega)
      refine ⟨funext fun i => by fin_cases i <;> dsimp <;> omega, Prod.ext (Equiv.symm_bijective.injective <| Equiv.ext fun i => by fin_cases i <;> assumption) rfl⟩
    · exfalso; fin_cases a <;> fin_cases b <;> fin_cases c <;> first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc | (simp at hw0 hw1; omega)
theorem card_g2CompactWeylData : Fintype.card g2CompactWeylData.W = 12 := by decide
theorem g2CompactWeylData_smul (σ : Equiv.Perm (Fin 3)) (ε : ℤˣ) (x : Fin 2 → ℤ) (j : Fin 2) :
    (((σ, ε) : g2CompactWeylData.W) • x) j = (ε : ℤ) * (![x 0, x 1, 0] (σ.symm j.castSucc) - ![x 0, x 1, 0] (σ.symm 2)) := rfl
theorem g2_rho_weylAlt_norm_one :
    ((1 : ℂ) / ((Fintype.card g2CompactWeylData.W : ℂ) * (2 * Real.pi : ℂ) ^ 2)) *
      torusIntegral 2 (fun θ => weylAlt g2CompactWeylData ![3, 2] θ * star (weylAlt g2CompactWeylData ![3, 2] θ)) = 1 := by
  simpa using compact_weylAlt_orthogonality g2CompactWeylData (s₁ := ![3, 2]) (s₂ := ![3, 2]) (fun i => by fin_cases i <;> decide) (fun i => by fin_cases i <;> decide)

/-! ### 4. Master Summary Theorem -/

/-- Master summary: all-rank maximal-torus character orthogonality with Weyl density `|Δ|² / |W|`,
concrete rank-4 `F₄` (`|W(F₄)| = 1152`, trivial center, `1, 26, 52`, `26 ⊗ 26`, 4D orthonormality),
and cross-family rank-2 `G₂` (`|W(G₂)| = 12`). -/
theorem compact_root_system_weyl_master :
    (∀ {r : ℕ} (D : CompactWeylData r) {s₁ s₂ : Fin r → ℤ}, D.IsStrictDom s₁ → D.IsStrictDom s₂ →
      ((1 : ℂ) / ((Fintype.card D.W : ℂ) * (2 * Real.pi : ℂ) ^ r)) *
        torusIntegral r (fun θ => weylAlt D s₁ θ * star (weylAlt D s₂ θ)) = if s₁ = s₂ then 1 else 0) ∧
    (Fintype.card f4CompactWeylData.W = 1152 ∧ (Matrix.of f4SimpleCoroots).det = -1 ∧ AddSubgroup.closure (f4ShortRoots : Set (Fin 4 → ℤ)) = ⊤) ∧ (f4CharTriv 0 = 1 ∧ f4Char26 0 = 26 ∧ f4Char52 0 = 52) ∧
    (weylInner f4CompactWeylData f4WeylDenom f4CharTriv f4CharTriv = 1 ∧ weylInner f4CompactWeylData f4WeylDenom f4Char26 f4Char26 = 1 ∧
      weylInner f4CompactWeylData f4WeylDenom f4Char52 f4Char52 = 1 ∧ weylInner f4CompactWeylData f4WeylDenom (fun θ => f4Char26 θ * f4Char26 θ) (fun θ => f4Char26 θ * f4Char26 θ) = 5) ∧
    (Fintype.card g2CompactWeylData.W = 12 ∧ ((1 : ℂ) / ((Fintype.card g2CompactWeylData.W : ℂ) * (2 * Real.pi : ℂ) ^ 2)) *
        torusIntegral 2 (fun θ => weylAlt g2CompactWeylData ![3, 2] θ * star (weylAlt g2CompactWeylData ![3, 2] θ)) = 1) :=
  ⟨fun D _ _ hs₁ hs₂ => compact_weylAlt_orthogonality D hs₁ hs₂, ⟨card_f4Weyl, f4_coroots_unimodular, f4_rootLattice_eq_weightLattice⟩, f4Char_dims,
   ⟨f4_weylInner_orthonormal.1, f4_weylInner_orthonormal.2.1, f4_weylInner_orthonormal.2.2.1, f4_weylInner_orthonormal.2.2.2.2.2.2.2.2.2⟩,
   ⟨card_g2CompactWeylData, g2_rho_weylAlt_norm_one⟩⟩
end
end EverythingIsALie.CompactLie