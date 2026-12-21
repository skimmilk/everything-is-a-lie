/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.SU3Characters

/-!
# `SU(3) → S(U(2) × U(1))` Quadratic Casimir and Harmonic Branching on `SL3Harmonic p q`

Provides the `s(u(2) ⊕ u(1))` isotropy generators and coset root vectors with their full
commutator table (`sl3_brackets`), proves the exact `SU(3)` quadratic Casimir theorem
`sl3CasimirOp_eq` (`C₂ = 2/3 · (p² + pq + q² + 3p + 3q) · id`) on `SL3Harmonic p q`, and proves
exact `U(2)`-singlet (`cp2SingletSpace p q y ≃ₗ[ℂ] ℂ` iff `y = 2(q - p)`, else `0`) and
`U(2)`-doublet highest-weight branching rules (`cp2Doublet_Y_cases`).
-/

namespace EverythingIsALie.Topology.HomogeneousDiracIndex
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.SL3AllIrredsBridge

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

private abbrev vX (v : Var6) : Poly6 := MvPolynomial.X v
private abbrev pD (v : Var6) : Derivation ℂ Poly6 Poly6 := MvPolynomial.pderiv v
private abbrev pMon (m : Var6 →₀ ℕ) : Poly6 := MvPolynomial.monomial m (1 : ℂ)

/-! ### 1. `sl₃(ℂ)` Generators and Commutator Table -/

private def sl3DiagMat (d : Fin 3 → ℂ) (hd : d 0 + d 1 + d 2 = 0) : SL3 :=
  ⟨Matrix.diagonal d, by change Matrix.trace (Matrix.diagonal d) = 0; simp [Matrix.trace_diagonal, Fin.sum_univ_three, hd]⟩
private def sl3Root (i j : Fin 3) (hij : i ≠ j) : SL3 :=
  ⟨Matrix.single i j 1, by change Matrix.trace (Matrix.single i j (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single, hij.symm]⟩

/-- Isotropy generators `H₀₁, Y, E₀₁, E₁₀` and coset root vectors `E₀₂, E₁₂, E₂₀, E₂₁` in `sl₃(ℂ)`. -/
def sl3H01 : SL3 := sl3DiagMat ![1, -1, 0] (by simp)
def sl3Y : SL3 := sl3DiagMat ![1, 1, -2] (by simp; norm_num)
def sl3E01 : SL3 := sl3Root 0 1 (by decide)
def sl3E10 : SL3 := sl3Root 1 0 (by decide)
def sl3E02 : SL3 := sl3Root 0 2 (by decide)
def sl3E12 : SL3 := sl3Root 1 2 (by decide)
def sl3E20 : SL3 := sl3Root 2 0 (by decide)
def sl3E21 : SL3 := sl3Root 2 1 (by decide)

theorem sl3_brackets :
    ⁅sl3H01, sl3E02⁆ = sl3E02 ∧ ⁅sl3H01, sl3E12⁆ = -sl3E12 ∧ ⁅sl3H01, sl3E20⁆ = -sl3E20 ∧
    ⁅sl3H01, sl3E21⁆ = sl3E21 ∧ ⁅sl3H01, sl3E10⁆ = (-2 : ℂ) • sl3E10 ∧
    ⁅sl3Y, sl3E02⁆ = (3 : ℂ) • sl3E02 ∧ ⁅sl3Y, sl3E12⁆ = (3 : ℂ) • sl3E12 ∧
    ⁅sl3Y, sl3E20⁆ = (-3 : ℂ) • sl3E20 ∧ ⁅sl3Y, sl3E21⁆ = (-3 : ℂ) • sl3E21 ∧ ⁅sl3Y, sl3E10⁆ = 0 ∧
    ⁅sl3E01, sl3E10⁆ = sl3H01 ∧ ⁅sl3E01, sl3E02⁆ = 0 ∧ ⁅sl3E01, sl3E12⁆ = sl3E02 ∧
    ⁅sl3E01, sl3E20⁆ = -sl3E21 ∧ ⁅sl3E01, sl3E21⁆ = 0 ∧ ⁅sl3E10, sl3E02⁆ = sl3E12 ∧
    ⁅sl3E10, sl3E12⁆ = 0 ∧ ⁅sl3E10, sl3E20⁆ = 0 ∧ ⁅sl3E10, sl3E21⁆ = -sl3E20 ∧
    ⁅sl3E02, sl3E12⁆ = 0 ∧ ⁅sl3E20, sl3E21⁆ = 0 ∧ ⁅sl3E02, sl3E21⁆ = sl3E01 ∧
    ⁅sl3E02, sl3E20⁆ = (1 / 2 : ℂ) • (sl3H01 + sl3Y) ∧ ⁅sl3E12, sl3E21⁆ = (1 / 2 : ℂ) • (-sl3H01 + sl3Y) := by
  have hmk : ∀ (A B C : SL3), A.val * B.val - B.val * A.val = C.val → ⁅A, B⁆ = C := fun _ _ _ h => Subtype.ext (by rw [SpecialLinear.sl_bracket]; exact h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply hmk; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3H01, sl3Y, sl3E01, sl3E10, sl3E02, sl3E12, sl3E20, sl3E21, sl3DiagMat, sl3Root, Matrix.mul_apply, Matrix.single] <;> norm_num)

/-! ### 2. `gl3Deriv` Monomial Coefficient Formulas and Exact `SU(3)` Casimir -/

private lemma mon_eq_smul_pMon (m : Var6 →₀ ℕ) (c : ℂ) : MvPolynomial.monomial m c = c • pMon m := by rw [pMon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma finsupp_sub_add_same (m : Var6 →₀ ℕ) {v : Var6} (hv : m v ≠ 0) : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
  ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; split_ifs with h <;> [subst h; skip] <;> omega
private lemma finsupp_step_inv (m : Var6 →₀ ℕ) {u v : Var6} (huv : u ≠ v) (hu : m u ≠ 0) :
    m - Finsupp.single u 1 + Finsupp.single v 1 - Finsupp.single v 1 + Finsupp.single u 1 = m := by
  ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hwu : u = w <;> by_cases hwv : v = w <;> (simp_all; try omega)
private lemma finsupp_add_sub_back (m : Var6 →₀ ℕ) {u v : Var6} (huv : u ≠ v) (hv : m v ≠ 0) :
    m + Finsupp.single u 1 - Finsupp.single v 1 - Finsupp.single u 1 + Finsupp.single v 1 = m := by
  ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hwu : u = w <;> by_cases hwv : v = w <;> (simp_all; try omega)
private lemma gl3Deriv_apply_eq (X : Mat3) (P : Poly6) :
    gl3Deriv X P = ∑ i : Fin 3, ∑ j : Fin 3, X i j • (vX (Sum.inl i) * pD (Sum.inl j) P - vX (Sum.inr j) * pD (Sum.inr i) P) := by
  have hsum : ∀ (s : Finset (Fin 3)) (f : Fin 3 → Derivation ℂ Poly6 Poly6) (Q : Poly6), (∑ k ∈ s, f k) Q = ∑ k ∈ s, f k Q :=
    fun s f Q => by induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  unfold gl3Deriv; simp_rw [hsum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring
private lemma gl3Deriv_single (i j : Fin 3) (P : Poly6) :
    gl3Deriv (Matrix.single i j (1 : ℂ)) P = vX (Sum.inl i) * pD (Sum.inl j) P - vX (Sum.inr j) * pD (Sum.inr i) P := by
  rw [gl3Deriv_apply_eq, Finset.sum_eq_single i (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [Matrix.single, h.symm]) (by simp),
    Finset.sum_eq_single j (fun _ _ h => by simp [Matrix.single, h.symm]) (by simp)]; simp [Matrix.single]
private lemma gl3Deriv_diag (d : Fin 3 → ℂ) (P : Poly6) :
    gl3Deriv (Matrix.diagonal d) P = ∑ i : Fin 3, d i • (vX (Sum.inl i) * pD (Sum.inl i) P - vX (Sum.inr i) * pD (Sum.inr i) P) := by
  rw [gl3Deriv_apply_eq]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun _ _ h => by simp [Matrix.diagonal, h.symm]) (by simp)]; simp [Matrix.diagonal]
private lemma X_mul_pderiv_mon (u v : Var6) (m : Var6 →₀ ℕ) :
    vX u * pD v (pMon m) = (m v : ℂ) • pMon (m - Finsupp.single v 1 + Finsupp.single u 1) := by
  rw [pD, pMon, MvPolynomial.pderiv_monomial, one_mul, vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm (Finsupp.single u 1), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma pderiv_comm_var6 (u v : Var6) (P : Poly6) : pD u (pD v P) = pD v (pD u P) := by
  apply MvPolynomial.ext; intro m; simp only [pD, MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, add_right_comm m]
  by_cases huv : u = v; · subst huv; rfl
  · simp [huv, Ne.symm huv]; ring

private lemma coeff_X_mul_pderiv_same (v : Var6) (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (vX v * pD v P) = (m v : ℂ) * MvPolynomial.coeff m P := by
  conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (d : Var6 →₀ ℕ) :
      MvPolynomial.coeff m (vX v * pD v (MvPolynomial.monomial d (MvPolynomial.coeff d P))) =
        if d = m then (m v : ℂ) * MvPolynomial.coeff m P else 0 := by
    rw [mon_eq_smul_pMon, Derivation.map_smul, mul_smul_comm, X_mul_pderiv_mon, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]
    by_cases hv : d v = 0
    · by_cases hdm : d = m; · subst hdm; simp [hv]
      · simp [hv, hdm]
    · rw [finsupp_sub_add_same d hv, pMon, MvPolynomial.coeff_monomial]
      by_cases hdm : d = m; · subst hdm; simp [mul_comm]
      · simp [hdm]
  simp_rw [hterm]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun _ _ h => if_neg h) (fun h => absurd hm h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun d hd => if_neg (fun (h : d = m) => hm (h ▸ hd)), MvPolynomial.notMem_support_iff.mp hm, mul_zero]

private lemma coeff_X_mul_pderiv_ne {u v : Var6} (huv : u ≠ v) (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (vX u * pD v P) =
      if m u = 0 then 0 else ((m v + 1 : ℕ) : ℂ) * MvPolynomial.coeff (m - Finsupp.single u 1 + Finsupp.single v 1) P := by
  let d₀ : Var6 →₀ ℕ := m - Finsupp.single u 1 + Finsupp.single v 1
  conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (d : Var6 →₀ ℕ) :
      MvPolynomial.coeff m (vX u * pD v (MvPolynomial.monomial d (MvPolynomial.coeff d P))) =
        MvPolynomial.coeff d P * ((d v : ℂ) * if d - Finsupp.single v 1 + Finsupp.single u 1 = m then 1 else 0) := by
    rw [mon_eq_smul_pMon, Derivation.map_smul, mul_smul_comm, X_mul_pderiv_mon,
      MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, pMon, MvPolynomial.coeff_monomial, smul_eq_mul, smul_eq_mul]
  simp_rw [hterm]
  by_cases hmu : m u = 0
  · rw [if_pos hmu]; refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg (fun h => by have := congrArg (fun f : Var6 →₀ ℕ => f u) h; simp [hmu] at this), mul_zero, mul_zero]
  · rw [if_neg hmu]
    have hd0_eq : ∀ d : Var6 →₀ ℕ, d v ≠ 0 → (d - Finsupp.single v 1 + Finsupp.single u 1 = m ↔ d = d₀) := fun d hdv =>
      ⟨fun h => by dsimp only [d₀]; rw [← h, finsupp_step_inv d huv.symm hdv], fun h => h ▸ finsupp_step_inv m huv hmu⟩
    have hzero (d : Var6 →₀ ℕ) (hne : d ≠ d₀) :
        MvPolynomial.coeff d P * ((d v : ℂ) * if d - Finsupp.single v 1 + Finsupp.single u 1 = m then 1 else 0) = 0 := by
      by_cases hdv : d v = 0; · simp [hdv]
      · rw [if_neg ((hd0_eq d hdv).not.mpr hne), mul_zero, mul_zero]
    by_cases hd0mem : d₀ ∈ P.support
    · rw [Finset.sum_eq_single d₀ (fun d _ hne => hzero d hne) (fun h => absurd hd0mem h),
        if_pos ((hd0_eq d₀ (by simp [d₀, huv])).mpr rfl), mul_one, show d₀ v = m v + 1 by simp [d₀, huv], mul_comm]
    · rw [MvPolynomial.notMem_support_iff.mp hd0mem, mul_zero]
      exact Finset.sum_eq_zero fun d hd => hzero d (fun h => hd0mem (h ▸ hd))

private lemma sl3Harmonic_mem_biPolySub {p q : ℕ} (P : SL3Harmonic p q) : P.1 ∈ BiPolySub p q := by
  cases p with | zero => exact P.2 | succ _ => cases q with | zero => exact P.2 | succ _ => exact P.2.1

private lemma sl3Harmonic_laplacian_eq_zero {p q : ℕ} (P : SL3Harmonic p q) : laplacianOp P.1 = 0 := by
  have hvan (h : ∀ m ∈ P.1.support, ∀ i : Fin 3, m (Sum.inl i) = 0 ∨ m (Sum.inr i) = 0) : laplacianOp P.1 = 0 := by
    rw [P.1.as_sum, map_sum]; refine Finset.sum_eq_zero fun m hm => ?_
    rw [mon_eq_smul_pMon, map_smul, show laplacianOp (pMon m) = 0 from by
      simp only [laplacianOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
      refine Finset.sum_eq_zero fun i _ => ?_
      rcases h m hm i with hl | hr
      · rw [pMon, MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.pderiv_monomial]; simp [hl]
      · rw [pMon, MvPolynomial.pderiv_monomial]; simp [hr], smul_zero]
  cases p with
  | zero => exact hvan fun m hm i => Or.inl (by have := (P.2 m hm).1; fin_cases i <;> (dsimp; omega))
  | succ _ => cases q with
    | zero => exact hvan fun m hm i => Or.inr (by have := (P.2 m hm).2; fin_cases i <;> (dsimp; omega))
    | succ _ => exact P.2.2

/-- Exact `SU(3)` quadratic Casimir operator `C₂` on `SL3Harmonic p q`. -/
def sl3CasimirOp (p q : ℕ) : Module.End ℂ (SL3Harmonic p q) :=
  let ρ := sl3HarmonicRep p q
  (1 / 2 : ℂ) • (ρ sl3H01 * ρ sl3H01) + (1 / 6 : ℂ) • (ρ sl3Y * ρ sl3Y) +
    (ρ sl3E01 * ρ sl3E10 + ρ sl3E10 * ρ sl3E01) + (ρ sl3E02 * ρ sl3E20 + ρ sl3E20 * ρ sl3E02) +
    (ρ sl3E12 * ρ sl3E21 + ρ sl3E21 * ρ sl3E12)

/-- **Exact `SU(3)` Quadratic Casimir Eigenvalue on `SL3Harmonic p q`:**
`C₂ = 2/3 · (p² + pq + q² + 3p + 3q) · id` for every `(p, q) ∈ ℕ²`. -/
theorem sl3CasimirOp_eq (p q : ℕ) :
    sl3CasimirOp p q =
      ((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ))) • LinearMap.id := by
  let B (f : Fin 3 → Var6) (i j : Fin 3) : Poly6 →ₗ[ℂ] Poly6 := (LinearMap.mulLeft ℂ (vX (f i))).comp (pD (f j)).toLinearMap
  let L := B Sum.inl; let R := B Sum.inr
  let E (i j : Fin 3) : Poly6 →ₗ[ℂ] Poly6 := (gl3Deriv (Matrix.single i j (1 : ℂ))).toLinearMap
  let D (X : SL3) : Poly6 →ₗ[ℂ] Poly6 := (gl3Deriv X.val).toLinearMap
  let CPoly : Poly6 →ₗ[ℂ] Poly6 := (1 / 2 : ℂ) • (D sl3H01 ∘ₗ D sl3H01) + (1 / 6 : ℂ) • (D sl3Y ∘ₗ D sl3Y) +
    (E 0 1 ∘ₗ E 1 0 + E 1 0 ∘ₗ E 0 1) + (E 0 2 ∘ₗ E 2 0 + E 2 0 ∘ₗ E 0 2) + (E 1 2 ∘ₗ E 2 1 + E 2 1 ∘ₗ E 1 2)
  have hBsq (f : Fin 3 → Var6) (hf : Function.Injective f) (m : Var6 →₀ ℕ) :
      ∑ i : Fin 3, ∑ j : Fin 3, B f i j (B f j i (pMon m)) =
        (((m (f 0) + m (f 1) + m (f 2) : ℕ) : ℂ) * (((m (f 0) + m (f 1) + m (f 2) : ℕ) : ℂ) + 2)) • pMon m := by
    have hij (i j : Fin 3) : B f i j (B f j i (pMon m)) = ((m (f i) : ℂ) * ((m (f j) : ℂ) + if i = j then 0 else 1)) • pMon m := by
      simp only [B, LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, X_mul_pderiv_mon, map_smul, smul_smul]
      by_cases hi : m (f i) = 0; · simp [hi]
      · by_cases hEq : i = j
        · subst hEq; rw [finsupp_sub_add_same m hi, finsupp_sub_add_same m hi]; simp
        · have hne : f i ≠ f j := fun h => hEq (hf h)
          rw [show (m - Finsupp.single (f i) 1 + Finsupp.single (f j) 1 : Var6 →₀ ℕ) (f j) = m (f j) + 1 by simp [hne],
            finsupp_step_inv m hne hi, if_neg hEq]; push_cast; rfl
    simp_rw [hij, ← Finset.sum_smul]; congr 1; simp [Fin.sum_univ_three]; ring
  have hLR (m : Var6 →₀ ℕ) : ∑ i : Fin 3, ∑ j : Fin 3, L i j (R i j (pMon m)) = rSqPoly * laplacianOp (pMon m) := by
    have hij (i j : Fin 3) : L i j (R i j (pMon m)) = (vX (Sum.inl i) * vX (Sum.inr i)) * pD (Sum.inl j) (pD (Sum.inr j) (pMon m)) := by
      simp [L, R, B, Derivation.leibniz, pD, MvPolynomial.pderiv_X, mul_assoc]
    simp_rw [hij, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hRL (m : Var6 →₀ ℕ) : ∑ i : Fin 3, ∑ j : Fin 3, R j i (L j i (pMon m)) = rSqPoly * laplacianOp (pMon m) := by
    rw [Finset.sum_comm]
    have hij (j i : Fin 3) : R j i (L j i (pMon m)) = (vX (Sum.inl j) * vX (Sum.inr j)) * pD (Sum.inl i) (pD (Sum.inr i) (pMon m)) := by
      simp only [L, R, B, LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz, pD, MvPolynomial.pderiv_X, smul_eq_mul]
      rw [show MvPolynomial.pderiv (Sum.inr i) (MvPolynomial.pderiv (Sum.inl i) (pMon m)) =
        MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr i) (pMon m)) from pderiv_comm_var6 _ _ _]
      simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, mul_zero, add_zero]; ring
    simp_rw [hij, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
  have hmon (m : Var6 →₀ ℕ) (hm : m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2) = p ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = q) :
      CPoly (pMon m) = ((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ))) • pMon m -
        (2 : ℂ) • (rSqPoly * laplacianOp (pMon m)) := by
    have hH01 (P : Poly6) : D sl3H01 P = E 0 0 P - E 1 1 P := by
      change gl3Deriv (Matrix.diagonal ![1, -1, 0]) P = _; rw [gl3Deriv_diag, Fin.sum_univ_three]; simp [E, gl3Deriv_single]; ring
    have hY (P : Poly6) : D sl3Y P = E 0 0 P + E 1 1 P - (2 : ℂ) • E 2 2 P := by
      change gl3Deriv (Matrix.diagonal ![1, 1, -2]) P = _; rw [gl3Deriv_diag, Fin.sum_univ_three]; simp [E, gl3Deriv_single]; ring
    have hdiag (i : Fin 3) : E i i (pMon m) = ((m (Sum.inl i) : ℂ) - (m (Sum.inr i) : ℂ)) • pMon m := by
      change gl3Deriv (Matrix.single i i 1) (pMon m) = _; rw [gl3Deriv_single, X_mul_pderiv_mon, X_mul_pderiv_mon]
      have hs (v : Var6) : (m v : ℂ) • pMon (m - Finsupp.single v 1 + Finsupp.single v 1) = (m v : ℂ) • pMon m := by
        by_cases hv : m v = 0 <;> [simp [hv]; rw [finsupp_sub_add_same m hv]]
      rw [hs, hs, sub_smul]
    have hEsum : ∑ i : Fin 3, ∑ j : Fin 3, E i j (E j i (pMon m)) =
        (((p : ℂ) * ((p : ℂ) + 2) + (q : ℂ) * ((q : ℂ) + 2)) • pMon m) - (2 : ℂ) • (rSqPoly * laplacianOp (pMon m)) := by
      have hexp (i j : Fin 3) : E i j (E j i (pMon m)) =
          L i j (L j i (pMon m)) + R j i (R i j (pMon m)) - L i j (R i j (pMon m)) - R j i (L j i (pMon m)) := by
        have hE (a b : Fin 3) (Q : Poly6) : E a b Q = L a b Q - R b a Q := gl3Deriv_single a b Q
        simp only [hE, map_sub]; abel
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hBsq Sum.inl Sum.inl_injective m, Finset.sum_comm (f := fun i j => R j i (R i j (pMon m))),
        hBsq Sum.inr Sum.inr_injective m, hLR, hRL, hm.1, hm.2, add_smul, two_smul]; abel
    have hcart : (1 / 2 : ℂ) • D sl3H01 (D sl3H01 (pMon m)) + (1 / 6 : ℂ) • D sl3Y (D sl3Y (pMon m)) =
        (E 0 0 (E 0 0 (pMon m)) + E 1 1 (E 1 1 (pMon m)) + E 2 2 (E 2 2 (pMon m))) - ((1 / 3 : ℂ) * ((p : ℂ) - (q : ℂ)) ^ 2) • pMon m := by
      simp only [hH01, hY, map_smul, hdiag, smul_smul, ← sub_smul, ← add_smul]; congr 1
      have hp : ((m (Sum.inl 0) : ℂ) + (m (Sum.inl 1) : ℂ) + (m (Sum.inl 2) : ℂ)) = (p : ℂ) := by exact_mod_cast hm.1
      have hq : ((m (Sum.inr 0) : ℂ) + (m (Sum.inr 1) : ℂ) + (m (Sum.inr 2) : ℂ)) = (q : ℂ) := by exact_mod_cast hm.2
      rw [← hp, ← hq]; ring
    have hEq : CPoly (pMon m) = (∑ i : Fin 3, ∑ j : Fin 3, E i j (E j i (pMon m))) - ((1 / 3 : ℂ) * ((p : ℂ) - (q : ℂ)) ^ 2) • pMon m := by
      simp only [CPoly, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, Fin.sum_univ_three, hcart]; abel
    rw [hEq, hEsum, show (2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) =
      ((p : ℂ) * ((p : ℂ) + 2) + (q : ℂ) * ((q : ℂ) + 2)) - (1 / 3 : ℂ) * ((p : ℂ) - (q : ℂ)) ^ 2 by ring, sub_smul]; abel
  apply LinearMap.ext; intro P; apply Subtype.ext
  change CPoly P.1 = ((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ))) • P.1
  have hfull : CPoly P.1 = ((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ))) • P.1 -
      (2 : ℂ) • (rSqPoly * laplacianOp P.1) := by
    conv_lhs => rw [P.1.as_sum, map_sum]
    conv_rhs => rw [P.1.as_sum]
    simp only [map_sum, Finset.smul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [mon_eq_smul_pMon, map_smul, map_smul, hmon m (sl3Harmonic_mem_biPolySub P m hm), smul_sub,
      mul_smul_comm, smul_comm (MvPolynomial.coeff m P.1), smul_comm (MvPolynomial.coeff m P.1)]
  rw [hfull, sl3Harmonic_laplacian_eq_zero P, mul_zero, smul_zero, sub_zero]

/-! ### 3. `U(2)`-Singlet and Doublet Branching Spaces in `SL3Harmonic p q` -/

/-- The `U(2)`-singlet subspace `1_y` inside `SL3Harmonic p q`. -/
def cp2SingletSpace (p q : ℕ) (y : ℤ) : Submodule ℂ (SL3Harmonic p q) where
  carrier := {P | sl3HarmonicRep p q sl3H01 P = 0 ∧ sl3HarmonicRep p q sl3E01 P = 0 ∧
    sl3HarmonicRep p q sl3E10 P = 0 ∧ sl3HarmonicRep p q sl3Y P = (y : ℂ) • P}
  add_mem' h1 h2 := ⟨by rw [map_add, h1.1, h2.1, add_zero], by rw [map_add, h1.2.1, h2.2.1, add_zero],
    by rw [map_add, h1.2.2.1, h2.2.2.1, add_zero], by rw [map_add, h1.2.2.2, h2.2.2.2, smul_add]⟩
  zero_mem' := ⟨map_zero _, map_zero _, map_zero _, by rw [map_zero, smul_zero]⟩
  smul_mem' _ _ h := ⟨by rw [map_smul, h.1, smul_zero], by rw [map_smul, h.2.1, smul_zero],
    by rw [map_smul, h.2.2.1, smul_zero], by rw [map_smul, h.2.2.2, smul_comm]⟩

/-- The `U(2)`-doublet highest-weight subspace `Hom_{U(2)}(2_y, V(p, q))` inside `SL3Harmonic p q`. -/
def cp2DoubletHWSpace (p q : ℕ) (y : ℤ) : Submodule ℂ (SL3Harmonic p q) where
  carrier := {v | sl3HarmonicRep p q sl3H01 v = v ∧ sl3HarmonicRep p q sl3E01 v = 0 ∧
    sl3HarmonicRep p q sl3E10 (sl3HarmonicRep p q sl3E10 v) = 0 ∧ sl3HarmonicRep p q sl3Y v = (y : ℂ) • v}
  add_mem' h1 h2 := ⟨by rw [map_add, h1.1, h2.1], by rw [map_add, h1.2.1, h2.2.1, add_zero],
    by rw [map_add, map_add, h1.2.2.1, h2.2.2.1, add_zero], by rw [map_add, h1.2.2.2, h2.2.2.2, smul_add]⟩
  zero_mem' := ⟨map_zero _, map_zero _, by rw [map_zero, map_zero], by rw [map_zero, smul_zero]⟩
  smul_mem' _ _ h := ⟨by rw [map_smul, h.1], by rw [map_smul, h.2.1, smul_zero],
    by rw [map_smul, map_smul, h.2.2.1, smul_zero], by rw [map_smul, h.2.2.2, smul_comm]⟩

private lemma coeff_gl3Deriv_H01 (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (gl3Deriv sl3H01.val P) =
      (((m (Sum.inl 0) : ℤ) - (m (Sum.inl 1) : ℤ) - ((m (Sum.inr 0) : ℤ) - (m (Sum.inr 1) : ℤ)) : ℤ) : ℂ) * MvPolynomial.coeff m P := by
  change MvPolynomial.coeff m (gl3Deriv (Matrix.diagonal ![1, -1, 0]) P) = _; rw [gl3Deriv_diag, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul, zero_smul, add_zero, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, coeff_X_mul_pderiv_same]; push_cast; ring
private lemma coeff_gl3Deriv_Y (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (gl3Deriv sl3Y.val P) =
      (((m (Sum.inl 0) : ℤ) + (m (Sum.inl 1) : ℤ) - 2 * (m (Sum.inl 2) : ℤ) - ((m (Sum.inr 0) : ℤ) + (m (Sum.inr 1) : ℤ) - 2 * (m (Sum.inr 2) : ℤ)) : ℤ) : ℂ) * MvPolynomial.coeff m P := by
  change MvPolynomial.coeff m (gl3Deriv (Matrix.diagonal ![1, 1, -2]) P) = _; rw [gl3Deriv_diag, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_neg, MvPolynomial.coeff_smul, smul_eq_mul, coeff_X_mul_pderiv_same]; push_cast; ring
private lemma coeff_gl3Deriv_E01 (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (gl3Deriv sl3E01.val P) =
      (if m (Sum.inl 0) = 0 then 0 else ((m (Sum.inl 1) + 1 : ℕ) : ℂ) * MvPolynomial.coeff (m - Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1) P) -
      (if m (Sum.inr 1) = 0 then 0 else ((m (Sum.inr 0) + 1 : ℕ) : ℂ) * MvPolynomial.coeff (m - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1) P) := by
  change MvPolynomial.coeff m (gl3Deriv (Matrix.single 0 1 (1 : ℂ)) P) = _; rw [gl3Deriv_single, MvPolynomial.coeff_sub, coeff_X_mul_pderiv_ne (by decide), coeff_X_mul_pderiv_ne (by decide)]
private lemma coeff_gl3Deriv_E10 (P : Poly6) (m : Var6 →₀ ℕ) :
    MvPolynomial.coeff m (gl3Deriv sl3E10.val P) =
      (if m (Sum.inl 1) = 0 then 0 else ((m (Sum.inl 0) + 1 : ℕ) : ℂ) * MvPolynomial.coeff (m - Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inl 0) 1) P) -
      (if m (Sum.inr 0) = 0 then 0 else ((m (Sum.inr 1) + 1 : ℕ) : ℂ) * MvPolynomial.coeff (m - Finsupp.single (Sum.inr 0) 1 + Finsupp.single (Sum.inr 1) 1) P) := by
  change MvPolynomial.coeff m (gl3Deriv (Matrix.single 1 0 (1 : ℂ)) P) = _; rw [gl3Deriv_single, MvPolynomial.coeff_sub, coeff_X_mul_pderiv_ne (by decide), coeff_X_mul_pderiv_ne (by decide)]
private lemma coeff_H01_eigen {P : Poly6} {h : ℤ} (hH : gl3Deriv sl3H01.val P = (h : ℂ) • P) {d : Var6 →₀ ℕ} (hd : d ∈ P.support) :
    (d (Sum.inl 0) : ℤ) - (d (Sum.inl 1) : ℤ) - ((d (Sum.inr 0) : ℤ) - (d (Sum.inr 1) : ℤ)) = h := by
  have h0 := congrArg (MvPolynomial.coeff d) hH; rw [coeff_gl3Deriv_H01, MvPolynomial.coeff_smul, smul_eq_mul] at h0; exact_mod_cast mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hd) h0
private lemma coeff_Y_eigen {P : Poly6} {y : ℤ} (hY : gl3Deriv sl3Y.val P = (y : ℂ) • P) {d : Var6 →₀ ℕ} (hd : d ∈ P.support) :
    (d (Sum.inl 0) : ℤ) + (d (Sum.inl 1) : ℤ) - 2 * (d (Sum.inl 2) : ℤ) - ((d (Sum.inr 0) : ℤ) + (d (Sum.inr 1) : ℤ) - 2 * (d (Sum.inr 2) : ℤ)) = y := by
  have h0 := congrArg (MvPolynomial.coeff d) hY; rw [coeff_gl3Deriv_Y, MvPolynomial.coeff_smul, smul_eq_mul] at h0; exact_mod_cast mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hd) h0

private lemma exists_max_inl0_in_slice {P : Poly6} (hE01 : gl3Deriv sl3E01.val P = 0) {m₀ : Var6 →₀ ℕ} (hm₀ : m₀ ∈ P.support) :
    ∃ d ∈ P.support, d (Sum.inl 2) = m₀ (Sum.inl 2) ∧ d (Sum.inr 2) = m₀ (Sum.inr 2) ∧ d (Sum.inl 1) = 0 := by
  let S := P.support.filter fun d => d (Sum.inl 2) = m₀ (Sum.inl 2) ∧ d (Sum.inr 2) = m₀ (Sum.inr 2)
  obtain ⟨d, hdS, hdmax⟩ := Finset.exists_max_image S (fun x => x (Sum.inl 0)) ⟨m₀, Finset.mem_filter.mpr ⟨hm₀, rfl, rfl⟩⟩
  obtain ⟨hdsup, hd2l, hd2r⟩ := Finset.mem_filter.mp hdS
  refine ⟨d, hdsup, hd2l, hd2r, ?_⟩
  by_contra h1
  let d' : Var6 →₀ ℕ := d + Finsupp.single (Sum.inl 0) 1 - Finsupp.single (Sum.inl 1) 1
  have h0 : MvPolynomial.coeff d' (gl3Deriv sl3E01.val P) = 0 := by rw [hE01, MvPolynomial.coeff_zero]
  rw [coeff_gl3Deriv_E01, if_neg (by simp [d']), finsupp_add_sub_back d (by decide) h1] at h0
  have hterm2 : (if d' (Sum.inr 1) = 0 then (0 : ℂ) else ((d' (Sum.inr 0) + 1 : ℕ) : ℂ) *
      MvPolynomial.coeff (d' - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1) P) = 0 := by
    split_ifs with hr; · rfl
    · have hnot : d' - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1 ∉ P.support := fun hmem => by
        have hle := hdmax _ (Finset.mem_filter.mpr ⟨hmem, by simp [d', hd2l], by simp [d', hd2r]⟩)
        have hgt : (d' - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1 : Var6 →₀ ℕ) (Sum.inl 0) = d (Sum.inl 0) + 1 := by simp [d']
        omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
  rw [hterm2, sub_zero] at h0
  exact absurd (mul_eq_zero.mp h0) (not_or.mpr ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _), MvPolynomial.mem_support_iff.mp hdsup⟩)

private lemma e10_vanish_inr1 {P : Poly6} (hE10 : gl3Deriv sl3E10.val P = 0)
    {d : Var6 →₀ ℕ} (hd : d ∈ P.support) (hdl1 : d (Sum.inl 1) = 0) : d (Sum.inr 1) = 0 := by
  by_contra hr1
  let d' : Var6 →₀ ℕ := d + Finsupp.single (Sum.inr 0) 1 - Finsupp.single (Sum.inr 1) 1
  have h0 : MvPolynomial.coeff d' (gl3Deriv sl3E10.val P) = 0 := by rw [hE10, MvPolynomial.coeff_zero]
  rw [coeff_gl3Deriv_E10, if_pos (by simp [d', hdl1]), if_neg (by simp [d']),
    finsupp_add_sub_back d (by decide) hr1, zero_sub, neg_eq_zero] at h0
  exact absurd (mul_eq_zero.mp h0) (not_or.mpr ⟨Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _), MvPolynomial.mem_support_iff.mp hd⟩)

/-- Every nonzero `U(2)`-singlet in `SL3Harmonic p q` has `Y`-charge `2(q - p)`. -/
theorem cp2Singlet_Y_eq {p q : ℕ} {y : ℤ} {P : SL3Harmonic p q}
    (hP : P ∈ cp2SingletSpace p q y) (hne : P ≠ 0) : y = 2 * ((q : ℤ) - (p : ℤ)) := by
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr fun h => hne (Subtype.ext (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨d, hd, _, _, hdl1⟩ := exists_max_inl0_in_slice (congrArg Subtype.val hP.2.1) hm₀
  have hdr1 := e10_vanish_inr1 (congrArg Subtype.val hP.2.2.1) hd hdl1
  have hH := coeff_H01_eigen (h := 0) (by rw [Int.cast_zero, zero_smul]; exact congrArg Subtype.val hP.1) hd
  have hY := coeff_Y_eigen (congrArg Subtype.val hP.2.2.2) hd
  obtain ⟨hdeg1, hdeg2⟩ := sl3Harmonic_mem_biPolySub P d hd; omega

/-- Every nonzero `U(2)`-doublet highest-weight vector in `SL3Harmonic p q` lies on either
Branch 1 (`y = 2(q - p) + 3, p ≥ 1`) or Branch 2 (`y = 2(q - p) - 3, q ≥ 1`). -/
theorem cp2Doublet_Y_cases {p q : ℕ} {y : ℤ} {v : SL3Harmonic p q}
    (hv : v ∈ cp2DoubletHWSpace p q y) (hne : v ≠ 0) :
    (y = 2 * ((q : ℤ) - (p : ℤ)) + 3 ∧ 1 ≤ p) ∨ (y = 2 * ((q : ℤ) - (p : ℤ)) - 3 ∧ 1 ≤ q) := by
  obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr fun h => hne (Subtype.ext (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨d, hd, _, _, hdl1⟩ := exists_max_inl0_in_slice (congrArg Subtype.val hv.2.1) hm₀
  have hdr1 : d (Sum.inr 1) ≤ 1 := by
    by_contra hgt; push Not at hgt
    let m1 : Var6 →₀ ℕ := d + Finsupp.single (Sum.inr 0) 1 - Finsupp.single (Sum.inr 1) 1
    let m2 : Var6 →₀ ℕ := m1 + Finsupp.single (Sum.inr 0) 1 - Finsupp.single (Sum.inr 1) 1
    have h0 : MvPolynomial.coeff m2 (gl3Deriv sl3E10.val (gl3Deriv sl3E10.val v.1)) = 0 := by
      rw [show gl3Deriv sl3E10.val (gl3Deriv sl3E10.val v.1) = 0 from congrArg Subtype.val hv.2.2.1, MvPolynomial.coeff_zero]
    rw [coeff_gl3Deriv_E10, if_pos (by simp [m2, m1, hdl1]), if_neg (by simp [m2]),
      finsupp_add_sub_back m1 (by decide) (by simp [m1]; omega), zero_sub, neg_eq_zero,
      coeff_gl3Deriv_E10, if_pos (by simp [m1, hdl1]), if_neg (by simp [m1]),
      finsupp_add_sub_back d (by decide) (by omega), zero_sub, mul_neg, neg_eq_zero] at h0
    exact MvPolynomial.mem_support_iff.mp hd
      ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have hH := coeff_H01_eigen (h := 1) (by rw [Int.cast_one, one_smul]; exact congrArg Subtype.val hv.1) hd
  have hY := coeff_Y_eigen (congrArg Subtype.val hv.2.2.2) hd
  obtain ⟨hdeg1, hdeg2⟩ := sl3Harmonic_mem_biPolySub v d hd
  interval_cases h : d (Sum.inr 1)
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

/-! ### 4. Explicit 1D Generator and `cp2SingletSpaceEquiv` -/

private def uPoly : Poly6 := vX (Sum.inl 0) * vX (Sum.inr 0) + vX (Sum.inl 1) * vX (Sum.inr 1)
private def invCoeff (p q : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => -(((p - k : ℕ) : ℂ) * ((q - k : ℕ) : ℂ) / (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ))) * invCoeff p q k
private def cp2InvGenPoly (p q : ℕ) : Poly6 :=
  ∑ k ∈ Finset.range (min p q + 1), invCoeff p q k • (uPoly ^ k * (vX (Sum.inl 2) ^ (p - k) * vX (Sum.inr 2) ^ (q - k)))
private def z2w2Exp (p q : ℕ) : Var6 →₀ ℕ := Finsupp.single (Sum.inl 2) p + Finsupp.single (Sum.inr 2) q

private lemma uPoly_pow_support (k : ℕ) {m : Var6 →₀ ℕ} (hm : m ∈ (uPoly ^ k).support) :
    m (Sum.inl 0) + m (Sum.inl 1) = k ∧ m (Sum.inr 0) + m (Sum.inr 1) = k ∧ m (Sum.inl 2) = 0 ∧ m (Sum.inr 2) = 0 := by
  induction k generalizing m with
  | zero => rw [pow_zero, show (1 : Poly6) = pMon 0 from rfl, pMon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; simp
  | succ k ih =>
    have hc := MvPolynomial.mem_support_iff.mp hm; rw [pow_succ, MvPolynomial.coeff_mul] at hc
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have ha := ih (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)); dsimp only at ha
    have hb : b (Sum.inl 0) + b (Sum.inl 1) = 1 ∧ b (Sum.inr 0) + b (Sum.inr 1) = 1 ∧ b (Sum.inl 2) = 0 ∧ b (Sum.inr 2) = 0 := by
      have hbu := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne); dsimp only at hbu
      rcases Finset.mem_union.mp (MvPolynomial.support_add hbu) with h | h <;>
        (change b ∈ (MvPolynomial.X _ * MvPolynomial.X _ : Poly6).support at h;
         rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at h;
         subst h; simp)
    have hadd : a + b = m := Finset.mem_antidiagonal.mp hab
    rw [← hadd]; simp only [Finsupp.add_apply]; omega

private lemma cp2InvGenPoly_support {p q : ℕ} {m : Var6 →₀ ℕ} (hm : m ∈ (cp2InvGenPoly p q).support) :
    (m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2) = p ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = q) ∧
    m (Sum.inl 0) + m (Sum.inl 1) = m (Sum.inr 0) + m (Sum.inr 1) := by
  have hc := MvPolynomial.mem_support_iff.mp hm; rw [cp2InvGenPoly, MvPolynomial.coeff_sum] at hc
  obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hk' : k ≤ min p q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hkne
  have hmul := right_ne_zero_of_mul hkne; rw [MvPolynomial.coeff_mul] at hmul
  obtain ⟨⟨m₁, m₂⟩, hmem, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmul
  have h1 := uPoly_pow_support k (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmne)); dsimp only at h1
  have hm2 : m₂ = z2w2Exp (p - k) (q - k) := by
    have hsup := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmne); dsimp only at hsup
    change m₂ ∈ (MvPolynomial.X (Sum.inl 2) ^ (p - k) * MvPolynomial.X (Sum.inr 2) ^ (q - k) : Poly6).support at hsup
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul,
      one_mul, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hsup; exact hsup
  have hadd : m₁ + m₂ = m := Finset.mem_antidiagonal.mp hmem
  rw [← hadd, hm2]; simp only [z2w2Exp, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero, zero_add]
  have h01 : (Sum.inl 2 : Var6) ≠ Sum.inl 0 ∧ (Sum.inl 2 : Var6) ≠ Sum.inl 1 ∧ (Sum.inr 2 : Var6) ≠ Sum.inr 0 ∧ (Sum.inr 2 : Var6) ≠ Sum.inr 1 := by decide
  simp only [h01.1, h01.2.1, h01.2.2.1, h01.2.2.2, ↓reduceIte, add_zero]; exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma gl3Deriv_su2_inv (X : SL3) (hX : X = sl3H01 ∨ X = sl3E01 ∨ X = sl3E10) (p q : ℕ) :
    gl3Deriv X.val (cp2InvGenPoly p q) = 0 := by
  have hbase : gl3Deriv X.val uPoly = 0 ∧ gl3Deriv X.val (vX (Sum.inl 2)) = 0 ∧ gl3Deriv X.val (vX (Sum.inr 2)) = 0 := by
    rcases hX with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_⟩ <;> (change gl3Deriv (Matrix.diagonal ![1, -1, 0]) _ = 0; rw [gl3Deriv_diag, Fin.sum_univ_three]; simp [uPoly, pD, MvPolynomial.pderiv_X]; try ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (change gl3Deriv (Matrix.single 0 1 1) _ = 0; rw [gl3Deriv_single]; simp [uPoly, pD, MvPolynomial.pderiv_X]; try ring)
    · refine ⟨?_, ?_, ?_⟩ <;> (change gl3Deriv (Matrix.single 1 0 1) _ = 0; rw [gl3Deriv_single]; simp [uPoly, pD, MvPolynomial.pderiv_X]; try ring)
  rw [cp2InvGenPoly, map_sum]; refine Finset.sum_eq_zero fun k _ => ?_
  rw [Derivation.map_smul, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
    Derivation.leibniz_pow, Derivation.leibniz_pow, hbase.1, hbase.2.1, hbase.2.2]; simp

private lemma laplacianOp_cp2InvGenPoly (p q : ℕ) : laplacianOp (cp2InvGenPoly p q) = 0 := by
  let Z (a b : ℕ) : Poly6 := vX (Sum.inl 2) ^ a * vX (Sum.inr 2) ^ b
  have hD01_u (k : ℕ) :
      pD (Sum.inl 0) (pD (Sum.inr 0) (uPoly ^ (k + 1))) + pD (Sum.inl 1) (pD (Sum.inr 1) (uPoly ^ (k + 1))) =
        (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ)) • uPoly ^ k := by
    have hstep (i : Fin 2) : pD (Sum.inl i.castSucc) (pD (Sum.inr i.castSucc) (uPoly ^ (k + 1))) =
        ((k + 1 : ℕ) : ℂ) • uPoly ^ k + (((k + 1 : ℕ) : ℂ) * (k : ℂ)) • ((vX (Sum.inl i.castSucc) * vX (Sum.inr i.castSucc)) * uPoly ^ (k - 1)) := by
      have h1 : pD (Sum.inr i.castSucc) uPoly = vX (Sum.inl i.castSucc) := by fin_cases i <;> simp [uPoly, pD, MvPolynomial.pderiv_X]
      have h2 : pD (Sum.inl i.castSucc) uPoly = vX (Sum.inr i.castSucc) := by fin_cases i <;> simp [uPoly, pD, MvPolynomial.pderiv_X]
      rw [Derivation.leibniz_pow, h1, smul_eq_mul, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ,
        Derivation.map_smul, Derivation.leibniz, pD, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      cases k with
      | zero => simp
      | succ k' => rw [Derivation.leibniz_pow, h2, Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ]; simp only [smul_eq_mul, smul_add, smul_smul, mul_smul_comm]; push_cast; congr 2; ring
    have h0 := hstep 0; have h1 := hstep 1; simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1; rw [h0, h1]
    cases k with
    | zero => simp [two_smul]
    | succ k' =>
      rw [Nat.add_sub_cancel]
      have hpair : vX (Sum.inl 0) * vX (Sum.inr 0) * uPoly ^ k' + vX (Sum.inl 1) * vX (Sum.inr 1) * uPoly ^ k' = uPoly ^ (k' + 1) := by rw [← add_mul, pow_succ']; rfl
      calc _ = (((k' + 2 : ℕ) : ℂ) + ((k' + 2 : ℕ) : ℂ)) • uPoly ^ (k' + 1) +
            (((k' + 2 : ℕ) : ℂ) * ((k' + 1 : ℕ) : ℂ)) • (vX (Sum.inl 0) * vX (Sum.inr 0) * uPoly ^ k' + vX (Sum.inl 1) * vX (Sum.inr 1) * uPoly ^ k') := by rw [add_smul, smul_add]; abel
        _ = _ := by rw [hpair, ← add_smul]; congr 1; push_cast; ring
  have hdu2 (v : Var6) (hv : v = Sum.inl 2 ∨ v = Sum.inr 2) (n : ℕ) : pD v (uPoly ^ n) = 0 := by
    rw [Derivation.leibniz_pow, show pD v uPoly = 0 by rcases hv with rfl | rfl <;> simp [uPoly, pD, MvPolynomial.pderiv_X], smul_zero, smul_zero]
  have hdzw (v : Var6) (hv : v ≠ Sum.inl 2 ∧ v ≠ Sum.inr 2) (a b : ℕ) : pD v (Z a b) = 0 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
      show pD v (vX (Sum.inl 2)) = 0 by simp [pD, vX, MvPolynomial.pderiv_X, hv.1],
      show pD v (vX (Sum.inr 2)) = 0 by simp [pD, vX, MvPolynomial.pderiv_X, hv.2]]; simp
  have hterm (k : ℕ) : laplacianOp (uPoly ^ k * Z (p - k) (q - k)) =
      (if 0 < k then ((k : ℂ) * ((k + 1 : ℕ) : ℂ)) • (uPoly ^ (k - 1) * Z (p - k) (q - k)) else 0) +
      (((p - k : ℕ) : ℂ) * ((q - k : ℕ) : ℂ)) • (uPoly ^ k * Z (p - k - 1) (q - k - 1)) := by
    rw [show laplacianOp (uPoly ^ k * Z (p - k) (q - k)) = pD (Sum.inl 0) (pD (Sum.inr 0) (uPoly ^ k * Z (p - k) (q - k))) +
      pD (Sum.inl 1) (pD (Sum.inr 1) (uPoly ^ k * Z (p - k) (q - k))) + pD (Sum.inl 2) (pD (Sum.inr 2) (uPoly ^ k * Z (p - k) (q - k))) by simp [laplacianOp, Fin.sum_univ_three, pD]]
    congr 1
    · have hf (i : Fin 2) : pD (Sum.inl i.castSucc) (pD (Sum.inr i.castSucc) (uPoly ^ k * Z (p - k) (q - k))) =
          pD (Sum.inl i.castSucc) (pD (Sum.inr i.castSucc) (uPoly ^ k)) * Z (p - k) (q - k) := by
        rw [Derivation.leibniz, hdzw _ (by fin_cases i <;> decide), smul_zero, zero_add, smul_eq_mul, mul_comm,
          Derivation.leibniz, hdzw _ (by fin_cases i <;> decide), smul_zero, zero_add, smul_eq_mul, mul_comm]
      have hf0 := hf 0; have hf1 := hf 1; simp only [Fin.castSucc_zero, Fin.castSucc_one] at hf0 hf1; rw [hf0, hf1, ← add_mul]
      cases k with
      | zero => simp [pD]
      | succ k' => rw [hD01_u k', if_pos (Nat.succ_pos k'), Nat.add_sub_cancel, smul_mul_assoc]
    · rw [Derivation.leibniz, hdu2 _ (Or.inr rfl), smul_zero, add_zero, smul_eq_mul,
        Derivation.leibniz, hdu2 _ (Or.inl rfl), smul_zero, add_zero, smul_eq_mul,
        Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
        show pD (Sum.inr 2) (vX (Sum.inl 2)) = 0 by simp [pD, vX, MvPolynomial.pderiv_X], MvPolynomial.pderiv_X_self,
        smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℂ,
        mul_smul_comm, Derivation.map_smul, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
        show pD (Sum.inl 2) (vX (Sum.inr 2)) = 0 by simp [pD, vX, MvPolynomial.pderiv_X], MvPolynomial.pderiv_X_self,
        smul_zero, smul_zero, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one,
        ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm, mul_smul_comm, mul_smul_comm, smul_smul]; congr 1 <;> ring
  rw [cp2InvGenPoly, map_sum]
  change ∑ k ∈ Finset.range (min p q + 1), laplacianOp (invCoeff p q k • (uPoly ^ k * Z (p - k) (q - k))) = 0
  simp_rw [map_smul, hterm, smul_add]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' _ (min p q), Finset.sum_range_succ _ (min p q)]
  have hlast : (((p - min p q : ℕ) : ℂ) * ((q - min p q : ℕ) : ℂ)) = 0 := by rcases (by omega : p - min p q = 0 ∨ q - min p q = 0) with h | h <;> simp [h]
  simp only [lt_self_iff_false, ↓reduceIte, smul_zero, add_zero, Nat.succ_pos, Nat.add_sub_cancel]
  rw [hlast, zero_smul, smul_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [smul_smul, smul_smul, Nat.sub_add_eq, Nat.sub_add_eq, ← add_smul]
  have hnz : (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ)) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [show invCoeff p q (k + 1) * (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ)) + invCoeff p q k * (((p - k : ℕ) : ℂ) * ((q - k : ℕ) : ℂ)) = 0 by
    simp only [invCoeff]; rw [neg_mul, neg_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hnz]; ring, zero_smul]

private lemma coeff_z2w2_cp2InvGenPoly (p q : ℕ) : MvPolynomial.coeff (z2w2Exp p q) (cp2InvGenPoly p q) = 1 := by
  rw [cp2InvGenPoly, MvPolynomial.coeff_sum, Finset.sum_eq_single 0]
  · simp [invCoeff, z2w2Exp, vX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
  · intro k _ hk0; rw [MvPolynomial.coeff_smul, smul_eq_mul]
    have hzero : MvPolynomial.coeff (z2w2Exp p q) (uPoly ^ k * (vX (Sum.inl 2) ^ (p - k) * vX (Sum.inr 2) ^ (q - k))) = 0 := by
      by_contra hc; rw [MvPolynomial.coeff_mul] at hc
      obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have h1 := uPoly_pow_support k (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)); dsimp only at h1
      have hsum : m₁ + m₂ = z2w2Exp p q := Finset.mem_antidiagonal.mp hmem
      have hz0 := congrArg (fun f : Var6 →₀ ℕ => f (Sum.inl 0)) hsum; have hz1 := congrArg (fun f : Var6 →₀ ℕ => f (Sum.inl 1)) hsum
      simp [z2w2Exp] at hz0 hz1; omega
    rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- Explicit harmonic `U(2)`-singlet generator `cp2InvGen p q ∈ cp2SingletSpace p q (2(q - p))`. -/
def cp2InvGen (p q : ℕ) : SL3Harmonic p q :=
  ⟨cp2InvGenPoly p q, by
    cases p with
    | zero => exact fun m hm => (cp2InvGenPoly_support hm).1
    | succ p' => cases q with
      | zero => exact fun m hm => (cp2InvGenPoly_support hm).1
      | succ q' => exact ⟨fun m hm => (cp2InvGenPoly_support hm).1, laplacianOp_cp2InvGenPoly (p' + 1) (q' + 1)⟩⟩

private lemma cp2InvGen_mem_singlet (p q : ℕ) : cp2InvGen p q ∈ cp2SingletSpace p q (2 * ((q : ℤ) - (p : ℤ))) := by
  refine ⟨Subtype.ext (gl3Deriv_su2_inv _ (Or.inl rfl) p q), Subtype.ext (gl3Deriv_su2_inv _ (Or.inr (Or.inl rfl)) p q),
    Subtype.ext (gl3Deriv_su2_inv _ (Or.inr (Or.inr rfl)) p q), Subtype.ext <| MvPolynomial.ext _ _ fun m => ?_⟩
  change MvPolynomial.coeff m (gl3Deriv sl3Y.val (cp2InvGenPoly p q)) = MvPolynomial.coeff m (((2 * ((q : ℤ) - (p : ℤ)) : ℤ) : ℂ) • cp2InvGenPoly p q)
  rw [coeff_gl3Deriv_Y, MvPolynomial.coeff_smul, smul_eq_mul]
  by_cases hm : m ∈ (cp2InvGenPoly p q).support
  · obtain ⟨⟨hdeg1, hdeg2⟩, hrs⟩ := cp2InvGenPoly_support hm
    congr 1; exact_mod_cast (by omega : (m (Sum.inl 0) : ℤ) + (m (Sum.inl 1) : ℤ) - 2 * (m (Sum.inl 2) : ℤ) -
      ((m (Sum.inr 0) : ℤ) + (m (Sum.inr 1) : ℤ) - 2 * (m (Sum.inr 2) : ℤ)) = 2 * ((q : ℤ) - (p : ℤ)))
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, mul_zero]

private lemma cp2Singlet_eq_zero_of_coeff_z2w2 {p q : ℕ} {R : SL3Harmonic p q}
    (hH : sl3HarmonicRep p q sl3H01 R = 0) (hE01 : sl3HarmonicRep p q sl3E01 R = 0)
    (hE10 : sl3HarmonicRep p q sl3E10 R = 0) (hc0 : MvPolynomial.coeff (z2w2Exp p q) R.1 = 0) : R = 0 := by
  have hbi := sl3Harmonic_mem_biPolySub R; have hlap := sl3Harmonic_laplacian_eq_zero R
  have hE01' : gl3Deriv sl3E01.val R.1 = 0 := congrArg Subtype.val hE01
  have hE10' : gl3Deriv sl3E10.val R.1 = 0 := congrArg Subtype.val hE10
  have hH' : gl3Deriv sl3H01.val R.1 = ((0 : ℤ) : ℂ) • R.1 := by rw [Int.cast_zero, zero_smul]; exact congrArg Subtype.val hH
  let mExp (k j : ℕ) : Var6 →₀ ℕ := Finsupp.single (Sum.inl 0) j + Finsupp.single (Sum.inl 1) (k - j) + Finsupp.single (Sum.inl 2) (p - k) +
    Finsupp.single (Sum.inr 0) j + Finsupp.single (Sum.inr 1) (k - j) + Finsupp.single (Sum.inr 2) (q - k)
  have hstep_j (k j : ℕ) (hj : j < k) : ((k - j : ℕ) : ℂ) * MvPolynomial.coeff (mExp k j) R.1 = ((j + 1 : ℕ) : ℂ) * MvPolynomial.coeff (mExp k (j + 1)) R.1 := by
    let t : Var6 →₀ ℕ := Finsupp.single (Sum.inl 0) (j + 1) + Finsupp.single (Sum.inl 1) (k - j - 1) + Finsupp.single (Sum.inl 2) (p - k) +
      Finsupp.single (Sum.inr 0) j + Finsupp.single (Sum.inr 1) (k - j) + Finsupp.single (Sum.inr 2) (q - k)
    have h0 : MvPolynomial.coeff t (gl3Deriv sl3E01.val R.1) = 0 := by rw [hE01', MvPolynomial.coeff_zero]
    rw [coeff_gl3Deriv_E01, if_neg (by simp [t]), if_neg (by simp [t]; omega),
      show t - Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1 = mExp k j by ext v; simp only [t, mExp, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> (simp; try omega),
      show t - Finsupp.single (Sum.inr 1) 1 + Finsupp.single (Sum.inr 0) 1 = mExp k (j + 1) by ext v; simp only [t, mExp, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> (simp; try omega),
      show t (Sum.inl 1) + 1 = k - j by simp [t]; omega, show t (Sum.inr 0) + 1 = j + 1 by simp [t], sub_eq_zero] at h0; exact h0
  have hvan_k0 : ∀ k ≤ min p q, MvPolynomial.coeff (mExp k 0) R.1 = 0 := by
    intro k hk; induction k with
    | zero => rw [show mExp 0 0 = z2w2Exp p q by ext v; simp only [mExp, z2w2Exp, Finsupp.add_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> simp]; exact hc0
    | succ k ih =>
      have hk0 : MvPolynomial.coeff (mExp k 0) R.1 = 0 := ih (by omega)
      have h1 : MvPolynomial.coeff (mExp (k + 1) 1) R.1 = ((k + 1 : ℕ) : ℂ) * MvPolynomial.coeff (mExp (k + 1) 0) R.1 := by simpa using (hstep_j (k + 1) 0 (Nat.succ_pos k)).symm
      let t : Var6 →₀ ℕ := Finsupp.single (Sum.inl 1) k + Finsupp.single (Sum.inl 2) (p - k - 1) + Finsupp.single (Sum.inr 1) k + Finsupp.single (Sum.inr 2) (q - k - 1)
      have hlap_t : ∑ i : Fin 3, (((t (Sum.inl i) + 1 : ℕ) : ℂ) * ((t (Sum.inr i) + 1 : ℕ) : ℂ)) * MvPolynomial.coeff (t + Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) R.1 = 0 := by
        rw [← show MvPolynomial.coeff t (laplacianOp R.1) = 0 by rw [hlap, MvPolynomial.coeff_zero]]
        simp only [laplacianOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = MvPolynomial.coeff t (MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr i) R.1))
        rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, show (t + Finsupp.single (Sum.inl i) 1 : Var6 →₀ ℕ) (Sum.inr i) = t (Sum.inr i) by simp]; push_cast; ring
      rw [Fin.sum_univ_three,
        show t + Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1 = mExp (k + 1) 1 by ext v; simp only [t, mExp, Finsupp.add_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> simp <;> omega,
        show t + Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inr 1) 1 = mExp (k + 1) 0 by ext v; simp only [t, mExp, Finsupp.add_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> simp <;> omega,
        show t + Finsupp.single (Sum.inl 2) 1 + Finsupp.single (Sum.inr 2) 1 = mExp k 0 by ext v; simp only [t, mExp, Finsupp.add_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> simp <;> omega,
        h1, hk0, mul_zero, add_zero] at hlap_t
      have hfact : (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ)) * MvPolynomial.coeff (mExp (k + 1) 0) R.1 = 0 := by
        have hvals : t (Sum.inl 0) = 0 ∧ t (Sum.inr 0) = 0 ∧ t (Sum.inl 1) = k ∧ t (Sum.inr 1) = k := by simp [t]
        rw [hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2] at hlap_t; push_cast at hlap_t ⊢; linear_combination hlap_t
      exact (mul_eq_zero.mp hfact).resolve_left (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)))
  have hvan_kj : ∀ k ≤ min p q, ∀ j ≤ k, MvPolynomial.coeff (mExp k j) R.1 = 0 := fun k hk j hj => by
    induction j with
    | zero => exact hvan_k0 k hk
    | succ j ih => have hs := hstep_j k j (by omega); rw [ih (by omega), mul_zero] at hs; exact (mul_eq_zero.mp hs.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
  apply Subtype.ext; apply MvPolynomial.ext; intro m; change MvPolynomial.coeff m R.1 = MvPolynomial.coeff m 0; rw [MvPolynomial.coeff_zero]
  by_cases hsup : m ∈ R.1.support
  · obtain ⟨hdeg1, hdeg2⟩ := hbi m hsup; obtain ⟨d, hd, hd2l, hd2r, hdl1⟩ := exists_max_inl0_in_slice hE01' hsup
    have hdr1 := e10_vanish_inr1 hE10' hd hdl1; have hHd := coeff_H01_eigen hH' hd; have hHm := coeff_H01_eigen hH' hsup; obtain ⟨hd1, hd2⟩ := hbi d hd
    have hm_eq : m = mExp (m (Sum.inl 0) + m (Sum.inl 1)) (m (Sum.inl 0)) := by
      ext v; simp only [mExp, Finsupp.add_apply, Finsupp.single_apply]; rcases v with i | i <;> fin_cases i <;> (simp; try omega)
    rw [hm_eq]; exact hvan_kj _ (by omega) _ (by omega)
  · exact MvPolynomial.notMem_support_iff.mp hsup

/-- Explicit 1D linear equivalence `cp2SingletSpace p q (2(q - p)) ≃ₗ[ℂ] ℂ` for every `(p, q) ∈ ℕ²`. -/
def cp2SingletSpaceEquiv (p q : ℕ) : cp2SingletSpace p q (2 * ((q : ℤ) - (p : ℤ))) ≃ₗ[ℂ] ℂ where
  toFun P := MvPolynomial.coeff (z2w2Exp p q) P.1.1
  invFun c := c • ⟨cp2InvGen p q, cp2InvGen_mem_singlet p q⟩
  map_add' _ _ := MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := by simp [MvPolynomial.coeff_smul]
  left_inv P := Subtype.ext <| (sub_eq_zero.mp <| cp2Singlet_eq_zero_of_coeff_z2w2
    (R := P.1 - MvPolynomial.coeff (z2w2Exp p q) P.1.1 • cp2InvGen p q)
    (by rw [map_sub, map_smul, P.2.1, (cp2InvGen_mem_singlet p q).1, smul_zero, sub_zero])
    (by rw [map_sub, map_smul, P.2.2.1, (cp2InvGen_mem_singlet p q).2.1, smul_zero, sub_zero])
    (by rw [map_sub, map_smul, P.2.2.2.1, (cp2InvGen_mem_singlet p q).2.2.1, smul_zero, sub_zero])
    (by change MvPolynomial.coeff (z2w2Exp p q) (P.1.1 - MvPolynomial.coeff (z2w2Exp p q) P.1.1 • cp2InvGenPoly p q) = 0
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, coeff_z2w2_cp2InvGenPoly, smul_eq_mul, mul_one, sub_self])).symm
  right_inv c := by change MvPolynomial.coeff (z2w2Exp p q) (c • cp2InvGenPoly p q) = c; rw [MvPolynomial.coeff_smul, coeff_z2w2_cp2InvGenPoly, smul_eq_mul, mul_one]

/-- Exact `U(2)`-singlet branching multiplicity in `SL3Harmonic p q`: `1` iff `y = 2(q - p)`, else `0`. -/
theorem finrank_cp2SingletSpace (p q : ℕ) (y : ℤ) :
    Module.finrank ℂ (cp2SingletSpace p q y) = if y = 2 * ((q : ℤ) - (p : ℤ)) then 1 else 0 := by
  by_cases hy : y = 2 * ((q : ℤ) - (p : ℤ))
  · subst hy; rw [if_pos rfl, (cp2SingletSpaceEquiv p q).finrank_eq, Module.finrank_self]
  · rw [if_neg hy]
    have : Subsingleton (cp2SingletSpace p q y) := ⟨fun a b => Subtype.ext <| by
      have ha : a.1 = 0 := by by_contra h; exact hy (cp2Singlet_Y_eq a.2 h)
      have hb : b.1 = 0 := by by_contra h; exact hy (cp2Singlet_Y_eq b.2 h)
      rw [ha, hb]⟩
    exact Module.finrank_zero_of_subsingleton

end

end EverythingIsALie.Topology.HomogeneousDiracIndex
