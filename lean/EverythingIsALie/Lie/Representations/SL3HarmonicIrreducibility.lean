/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.SL3AllIrredsBridge

/-!
# Irreducibility and Unique Highest Weight of `SL3Harmonic p q`

Equips every harmonic bihomogeneous space `SL3Harmonic p q` (`p, q : ℕ`) with its canonical
`LieModule ℂ SL3 (SL3Harmonic p q)` structure via `sl3HarmonicRep p q` and proves:
1. The monomial `hwVec p q = z₀^p w₂^q` is a nonzero highest-weight vector of dominant weight
   `(p, q)` (Cartan weight `∑ i, sl3Weight p q i * H_{ii}`), annihilated by `E₀₁`, `E₁₂`, `E₀₂`.
2. The positive-definite Hermitian Fischer inner product on `Poly6` satisfies `∂_v† = X_v`,
   `Δ† = r²`, and `gl3Deriv X† = gl3Deriv Xᴴ`, so every `SL3`-submodule has an `SL3`-invariant
   Fischer-orthogonal complement.
3. Every vector in `SL3Harmonic p q` annihilated by `E₀₁` and `E₁₂` is a scalar multiple of
   `hwVec p q`, via the polynomial substitution `w₀ ↦ -(z₁ w₁ + z₂ w₂)`, `w₁ ↦ z₀ w₁`, `w₂ ↦ z₀ w₂`
   and divisibility by `r² = z₀ w₀ + z₁ w₁ + z₂ w₂`.
4. Every `SL3Harmonic p q` is an irreducible `LieModule ℂ SL3 (SL3Harmonic p q)`.
-/

namespace EverythingIsALie.Lie.SL3HarmonicIrreducibility
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie.SL3AllIrredsBridge

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

private abbrev vX (v : Var6) : Poly6 := MvPolynomial.X v
private abbrev pD (v : Var6) : Derivation ℂ Poly6 Poly6 := MvPolynomial.pderiv v
private abbrev pMon (m : Var6 →₀ ℕ) : Poly6 := MvPolynomial.monomial m 1

/-! ### 1. `LieModule` Instance, Root Generators, and Highest-Weight Vector -/

/-- Canonical `LieRingModule` and `LieModule` on `SL3Harmonic p q` via `sl3HarmonicRep p q`. -/
instance sl3HarmonicLieRingModule (p q : ℕ) : LieRingModule SL3 (SL3Harmonic p q) where
  bracket X P := sl3HarmonicRep p q X P
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie X Y P := by
    have h := congrArg (fun f : Module.End ℂ (SL3Harmonic p q) => f P) ((sl3HarmonicRep p q).map_lie' (x := X) (y := Y))
    change sl3HarmonicRep p q ⁅X, Y⁆ P = sl3HarmonicRep p q X (sl3HarmonicRep p q Y P) - sl3HarmonicRep p q Y (sl3HarmonicRep p q X P) at h
    rw [h]; abel

instance sl3HarmonicLieModule (p q : ℕ) : LieModule ℂ SL3 (SL3Harmonic p q) where
  smul_lie c X P := by change sl3HarmonicRep p q (c • X) P = c • sl3HarmonicRep p q X P; simp
  lie_smul c X P := by change sl3HarmonicRep p q X (c • P) = c • sl3HarmonicRep p q X P; simp

private lemma sl3_lie_smul {p q : ℕ} (c : ℂ) (X : SL3) (P : SL3Harmonic p q) : ⁅X, c • P⁆ = c • ⁅X, P⁆ :=
  (sl3HarmonicLieModule p q).lie_smul c X P

/-- Root matrices `E_{ij} ∈ sl₃(ℂ)`, regular Cartan element `H_ρ = diag(1, 0, -1)`, and `Xᴴ`. -/
def sl3RootE (i j : Fin 3) (hij : i ≠ j) : SL3 :=
  ⟨Matrix.single i j 1, by change Matrix.trace (Matrix.single i j (1 : ℂ)) = 0; simp [Matrix.trace, Matrix.single, hij.symm]⟩
def sl3E01 : SL3 := sl3RootE 0 1 (by decide)
def sl3E12 : SL3 := sl3RootE 1 2 (by decide)
def sl3E02 : SL3 := sl3RootE 0 2 (by decide)
def sl3Hrho : SL3 :=
  ⟨Matrix.diagonal ![1, 0, -1], by change Matrix.trace (Matrix.diagonal ![(1 : ℂ), 0, -1]) = 0; simp [Matrix.trace_diagonal, Fin.sum_univ_three]⟩
def conjTransposeSL3 (X : SL3) : SL3 :=
  ⟨X.valᴴ, by
    change Matrix.trace X.valᴴ = 0; have htr : Matrix.trace X.val = 0 := LinearMap.mem_ker.mp X.2
    calc Matrix.trace X.valᴴ = ∑ i : Fin 3, star (X.val i i) := rfl
      _ = star (Matrix.trace X.val) := by simp [Matrix.trace]
      _ = 0 := by rw [htr, star_zero]⟩

private lemma mon_eq_smul (m : Var6 →₀ ℕ) (c : ℂ) : MvPolynomial.monomial m c = c • pMon m := by
  rw [pMon, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma finsupp_sub_add (m : Var6 →₀ ℕ) (v : Var6) (h : m v ≠ 0) : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
  ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]; by_cases hw : v = w <;> (simp_all; try omega)
private lemma mem_biPolySub_iff {p q : ℕ} {P : Poly6} :
    P ∈ BiPolySub p q ↔ ∀ m ∈ P.support,
      m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2) = p ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = q := Iff.rfl
private lemma deriv_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation ℂ Poly6 Poly6) (P : Poly6) : (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by
  classical induction s using Finset.induction with | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
private lemma gl3Deriv_apply (X : Mat3) (P : Poly6) :
    gl3Deriv X P = ∑ i : Fin 3, ∑ j : Fin 3, X i j • (vX (Sum.inl i) * pD (Sum.inl j) P - vX (Sum.inr j) * pD (Sum.inr i) P) := by
  unfold gl3Deriv; simp_rw [deriv_sum_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]; ring
private lemma gl3Deriv_rootE (i j : Fin 3) (hij : i ≠ j) (P : Poly6) :
    gl3Deriv (sl3RootE i j hij).val P = vX (Sum.inl i) * pD (Sum.inl j) P - vX (Sum.inr j) * pD (Sum.inr i) P := by
  rw [gl3Deriv_apply, Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [sl3RootE, Matrix.single, hai.symm]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single j (fun b _ hbj => by simp [sl3RootE, Matrix.single, hbj.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [sl3RootE, Matrix.single]
private lemma sl3_bracket_E01_E12 : ⁅sl3E01, sl3E12⁆ = sl3E02 := Subtype.ext <| by
  rw [SpecialLinear.sl_bracket]; ext a b; fin_cases a <;> fin_cases b <;> simp [sl3E01, sl3E12, sl3E02, sl3RootE, Matrix.mul_apply, Matrix.single]
private lemma sl3_bracket_Hrho_E01 : ⁅sl3Hrho, sl3E01⁆ = sl3E01 := Subtype.ext <| by
  rw [SpecialLinear.sl_bracket]; ext a b; fin_cases a <;> fin_cases b <;> simp [sl3Hrho, sl3E01, sl3RootE, Matrix.mul_apply, Matrix.single, Matrix.diagonal]
private lemma sl3_bracket_Hrho_E12 : ⁅sl3Hrho, sl3E12⁆ = sl3E12 := Subtype.ext <| by
  rw [SpecialLinear.sl_bracket]; ext a b; fin_cases a <;> fin_cases b <;> simp [sl3Hrho, sl3E12, sl3RootE, Matrix.mul_apply, Matrix.single, Matrix.diagonal]
private lemma X_mul_pderiv_monomial (u v : Var6) (m : Var6 →₀ ℕ) :
    vX u * pD v (pMon m) = (m v : ℂ) • pMon (m - Finsupp.single v 1 + Finsupp.single u 1) := by
  rw [MvPolynomial.pderiv_monomial, one_mul, vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm (Finsupp.single u 1), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
private lemma X_mul_pderiv_self_monomial (v : Var6) (m : Var6 →₀ ℕ) : vX v * pD v (pMon m) = (m v : ℂ) • pMon m := by
  rw [X_mul_pderiv_monomial]; by_cases h0 : m v = 0; · simp [h0]
  · rw [finsupp_sub_add m v h0]
private lemma coeff_X_mul_pderiv_self (v : Var6) (P : Poly6) (m : Var6 →₀ ℕ) : MvPolynomial.coeff m (vX v * pD v P) = (m v : ℂ) * MvPolynomial.coeff m P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]; conv_rhs => rw [P.as_sum, MvPolynomial.coeff_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by
    rw [mon_eq_smul, Derivation.map_smul, mul_smul_comm, X_mul_pderiv_self_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    by_cases hnm : n = m; · subst hnm; simp [smul_eq_mul, mul_comm]
    · simp [hnm]
private lemma laplacianOp_monomial (m : Var6 →₀ ℕ) :
    laplacianOp (pMon m) = ∑ i : Fin 3, ((m (Sum.inl i) : ℂ) * (m (Sum.inr i) : ℂ)) • pMon (m - Finsupp.single (Sum.inr i) 1 - Finsupp.single (Sum.inl i) 1) := by
  simp only [laplacianOp, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  exact Finset.sum_congr rfl fun i _ => by
    rw [MvPolynomial.pderiv_monomial, one_mul, MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
      show (m - Finsupp.single (Sum.inr i) 1 : Var6 →₀ ℕ) (Sum.inl i) = m (Sum.inl i) by simp, mul_comm]
private lemma harmonic_mem_biPolySub {p q : ℕ} {P : Poly6} (hP : P ∈ SL3Harmonic p q) : P ∈ BiPolySub p q := by
  cases p with | zero => exact hP | succ p' => cases q with | zero => exact hP | succ q' => exact hP.1
private lemma harmonic_laplacian_eq_zero {p q : ℕ} {P : Poly6} (hP : P ∈ SL3Harmonic p q) : laplacianOp P = 0 := by
  have hzero (h : ∀ m ∈ P.support, ∀ i : Fin 3, m (Sum.inl i) = 0 ∨ m (Sum.inr i) = 0) : laplacianOp P = 0 := by
    rw [P.as_sum, map_sum]; refine Finset.sum_eq_zero fun m hm => ?_
    rw [mon_eq_smul, map_smul, laplacianOp_monomial, Finset.sum_eq_zero fun i _ => by rcases h m hm i with hi | hi <;> simp [hi], smul_zero]
  cases p with
  | zero => exact hzero fun m hm i => Or.inl (by have := (mem_biPolySub_iff.mp hP m hm).1; fin_cases i <;> dsimp <;> omega)
  | succ p' => cases q with
    | zero => exact hzero fun m hm i => Or.inr (by have := (mem_biPolySub_iff.mp hP m hm).2; fin_cases i <;> dsimp <;> omega)
    | succ q' => exact LinearMap.mem_ker.mp hP.2

/-- Exponent vector, monomial `z₀^p w₂^q`, and canonical highest-weight vector `hwVec p q`. -/
def hwExp (p q : ℕ) : Var6 →₀ ℕ := Finsupp.single (Sum.inl 0) p + Finsupp.single (Sum.inr 2) q
def hwPoly (p q : ℕ) : Poly6 := pMon (hwExp p q)
lemma hwPoly_eq_X_pow (p q : ℕ) : hwPoly p q = vX (Sum.inl 0) ^ p * vX (Sum.inr 2) ^ q := by
  rw [hwPoly, pMon, hwExp, vX, vX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
theorem hwVec_mem_harmonic (p q : ℕ) : hwPoly p q ∈ SL3Harmonic p q := by
  have hbi : hwPoly p q ∈ BiPolySub p q := mem_biPolySub_iff.mpr fun m hm => by
    rw [hwPoly, pMon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; simp [hwExp]
  have hlap : laplacianOp (hwPoly p q) = 0 := by rw [hwPoly, laplacianOp_monomial, Fin.sum_univ_three]; simp [hwExp]
  cases p with | zero => exact hbi | succ p' => cases q with | zero => exact hbi | succ q' => exact ⟨hbi, LinearMap.mem_ker.mpr hlap⟩
def hwVec (p q : ℕ) : SL3Harmonic p q := ⟨hwPoly p q, hwVec_mem_harmonic p q⟩
theorem hwVec_ne_zero (p q : ℕ) : hwVec p q ≠ 0 := fun h => by
  have hc := congrArg (fun P : SL3Harmonic p q => MvPolynomial.coeff (hwExp p q) P.1) h
  simp [hwVec, hwPoly, pMon, MvPolynomial.coeff_monomial] at hc
instance sl3Harmonic_nontrivial (p q : ℕ) : Nontrivial (SL3Harmonic p q) := ⟨⟨hwVec p q, 0, hwVec_ne_zero p q⟩⟩

/-- Cartan weight of `hwVec p q`: `(p h₀ - q h₂) = (p + q) h₀ + q h₁ = ∑ i, sl3Weight p q i * hᵢ`. -/
theorem hwVec_cartan_weight (p q : ℕ) {H : SL3} (hH : H ∈ sl3CartanSub) :
    ⁅H, hwVec p q⁆ = ((p : ℂ) * H.val 0 0 - (q : ℂ) * H.val 2 2) • hwVec p q ∧
    ⁅H, hwVec p q⁆ = ((((p + q : ℕ) : ℂ) * H.val 0 0 + (q : ℂ) * H.val 1 1)) • hwVec p q ∧
    ⁅H, hwVec p q⁆ = (∑ i : Fin 3, (sl3Weight p q i : ℂ) * H.val i i) • hwVec p q := by
  have h1 : ⁅H, hwVec p q⁆ = ((p : ℂ) * H.val 0 0 - (q : ℂ) * H.val 2 2) • hwVec p q := Subtype.ext <| by
    change gl3Deriv H.val (pMon (hwExp p q)) = _; rw [gl3Deriv_apply]
    have hdiag (i : Fin 3) : ∑ j : Fin 3, H.val i j • (vX (Sum.inl i) * pD (Sum.inl j) (pMon (hwExp p q)) -
        vX (Sum.inr j) * pD (Sum.inr i) (pMon (hwExp p q))) = (H.val i i * ((hwExp p q (Sum.inl i) : ℂ) - (hwExp p q (Sum.inr i) : ℂ))) • pMon (hwExp p q) := by
      rw [Finset.sum_eq_single i (fun j _ hji => by rw [hH i j hji.symm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h),
        X_mul_pderiv_self_monomial, X_mul_pderiv_self_monomial, ← sub_smul, smul_smul]
    simp_rw [hdiag, ← Finset.sum_smul, Fin.sum_univ_three]
    have he : hwExp p q (Sum.inl 0) = p ∧ hwExp p q (Sum.inl 1) = 0 ∧ hwExp p q (Sum.inl 2) = 0 ∧
        hwExp p q (Sum.inr 0) = 0 ∧ hwExp p q (Sum.inr 1) = 0 ∧ hwExp p q (Sum.inr 2) = q := by simp [hwExp]
    rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2.1, he.2.2.2.2.2]; congr 1; simp; ring
  have htr : H.val 0 0 + H.val 1 1 + H.val 2 2 = 0 := by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp H.2
  have hcoef : (p : ℂ) * H.val 0 0 - (q : ℂ) * H.val 2 2 = ((p + q : ℕ) : ℂ) * H.val 0 0 + (q : ℂ) * H.val 1 1 := by push_cast; linear_combination -(q : ℂ) * htr
  have hsum : ∑ i : Fin 3, (sl3Weight p q i : ℂ) * H.val i i = ((p + q : ℕ) : ℂ) * H.val 0 0 + (q : ℂ) * H.val 1 1 := by simp [Fin.sum_univ_three, sl3Weight]
  exact ⟨h1, by rw [h1, hcoef], by rw [h1, hcoef, hsum]⟩

/-- All three positive root generators `E₀₁`, `E₁₂`, `E₀₂` annihilate `hwVec p q`. -/
theorem hwVec_annihilated_by_posRoots (p q : ℕ) :
    ⁅sl3E01, hwVec p q⁆ = 0 ∧ ⁅sl3E12, hwVec p q⁆ = 0 ∧ ⁅sl3E02, hwVec p q⁆ = 0 := by
  have hkill (i j : Fin 3) (hij : i ≠ j) (h1 : hwExp p q (Sum.inl j) = 0) (h2 : hwExp p q (Sum.inr i) = 0) : ⁅sl3RootE i j hij, hwVec p q⁆ = 0 :=
    Subtype.ext <| by change gl3Deriv (sl3RootE i j hij).val (pMon (hwExp p q)) = 0; rw [gl3Deriv_rootE, X_mul_pderiv_monomial, X_mul_pderiv_monomial, h1, h2]; simp
  exact ⟨hkill 0 1 (by decide) (by simp [hwExp]) (by simp [hwExp]), hkill 1 2 (by decide) (by simp [hwExp]) (by simp [hwExp]), hkill 0 2 (by decide) (by simp [hwExp]) (by simp [hwExp])⟩

/-! ### 2. Fischer Inner Product, `su(3)`-Adjointness, and Orthogonal Complements -/

private def factExp (m : Var6 →₀ ℕ) : ℕ := ∏ v : Var6, (m v).factorial
private lemma factExp_add_single (m : Var6 →₀ ℕ) (v : Var6) : factExp (m + Finsupp.single v 1) = (m v + 1) * factExp m := by
  unfold factExp; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have hr : ∏ w ∈ Finset.univ.erase v, (((m + Finsupp.single v 1 : Var6 →₀ ℕ) w)).factorial = ∏ w ∈ Finset.univ.erase v, (m w).factorial :=
    Finset.prod_congr rfl fun w hw => by simp [(Finset.mem_erase.mp hw).1.symm]
  rw [hr, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]; ring

/-- Positive-definite Hermitian Fischer inner product on `Poly6`. -/
def fischerInner (P Q : Poly6) : ℂ := ∑ m ∈ P.support, star (MvPolynomial.coeff m P) * MvPolynomial.coeff m Q * (factExp m : ℂ)

private lemma fischerInner_eq_sum_of_subset {P Q : Poly6} {s : Finset (Var6 →₀ ℕ)} (hs : P.support ⊆ s) :
    fischerInner P Q = ∑ m ∈ s, star (MvPolynomial.coeff m P) * MvPolynomial.coeff m Q * (factExp m : ℂ) :=
  Finset.sum_subset hs fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm]; simp
private lemma fischerInner_conj_symm (P Q : Poly6) : star (fischerInner P Q) = fischerInner Q P := by
  rw [fischerInner_eq_sum_of_subset (s := P.support ∪ Q.support) Finset.subset_union_left,
    fischerInner_eq_sum_of_subset (s := P.support ∪ Q.support) Finset.subset_union_right, star_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [star_mul', star_star, star_natCast]; ring
private lemma fischerInner_add_right (P Q₁ Q₂ : Poly6) : fischerInner P (Q₁ + Q₂) = fischerInner P Q₁ + fischerInner P Q₂ := by
  simp only [fischerInner, MvPolynomial.coeff_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma fischerInner_smul_right (c : ℂ) (P Q : Poly6) : fischerInner P (c • Q) = c * fischerInner P Q := by
  simp only [fischerInner, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma fischerInner_add_left (P₁ P₂ Q : Poly6) : fischerInner (P₁ + P₂) Q = fischerInner P₁ Q + fischerInner P₂ Q :=
  star_injective <| by rw [fischerInner_conj_symm, star_add, fischerInner_conj_symm, fischerInner_conj_symm, fischerInner_add_right]
private lemma fischerInner_smul_left (c : ℂ) (P Q : Poly6) : fischerInner (c • P) Q = star c * fischerInner P Q :=
  star_injective <| by rw [fischerInner_conj_symm, star_mul', star_star, fischerInner_conj_symm, fischerInner_smul_right, mul_comm]
private lemma fischerInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → Poly6) (Q : Poly6) : fischerInner (∑ i ∈ s, f i) Q = ∑ i ∈ s, fischerInner (f i) Q := by
  classical induction s using Finset.induction with | empty => simp [fischerInner] | insert a s ha ih => rw [Finset.sum_insert ha, fischerInner_add_left, ih, Finset.sum_insert ha]
private lemma fischerInner_sum_right {ι : Type*} (s : Finset ι) (P : Poly6) (f : ι → Poly6) : fischerInner P (∑ i ∈ s, f i) = ∑ i ∈ s, fischerInner P (f i) := by
  classical induction s using Finset.induction with | empty => simp [fischerInner] | insert a s ha ih => rw [Finset.sum_insert ha, fischerInner_add_right, ih, Finset.sum_insert ha]
private lemma fischerInner_sub_left (P₁ P₂ Q : Poly6) : fischerInner (P₁ - P₂) Q = fischerInner P₁ Q - fischerInner P₂ Q := by
  rw [sub_eq_add_neg, fischerInner_add_left, ← neg_one_smul ℂ P₂, fischerInner_smul_left]; simp [sub_eq_add_neg]
private lemma fischerInner_sub_right (P Q₁ Q₂ : Poly6) : fischerInner P (Q₁ - Q₂) = fischerInner P Q₁ - fischerInner P Q₂ := by
  rw [sub_eq_add_neg, fischerInner_add_right, ← neg_one_smul ℂ Q₂, fischerInner_smul_right]; simp [sub_eq_add_neg]

/-- Positive-definiteness of `fischerInner` and fundamental adjointness `⟨∂_v P, Q⟩ = ⟨P, X_v Q⟩`. -/
theorem fischerInner_self_eq_zero (P : Poly6) : fischerInner P P = 0 ↔ P = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [fischerInner]⟩
  have hre : ∑ m ∈ P.support, ‖MvPolynomial.coeff m P‖ ^ 2 * (factExp m : ℝ) = 0 := by
    have h0 : (fischerInner P P).re = 0 := by rw [h]; rfl
    rw [fischerInner, Complex.re_sum] at h0
    exact (Finset.sum_congr rfl fun m _ => by
      rw [show star (MvPolynomial.coeff m P) * MvPolynomial.coeff m P = ((‖MvPolynomial.coeff m P‖ ^ 2 : ℝ) : ℂ) by rw [Complex.star_def, Complex.conj_mul']; norm_cast]; norm_cast).trans h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)).mp hre
  ext m; rw [MvPolynomial.coeff_zero]; by_cases hm : m ∈ P.support
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall m hm)).resolve_right (Nat.cast_ne_zero.mpr (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne')))
  · exact MvPolynomial.notMem_support_iff.mp hm

theorem fischerInner_pderiv_eq_X_mul (v : Var6) (P Q : Poly6) : fischerInner (pD v P) Q = fischerInner P (vX v * Q) := by
  have hmon (m : Var6 →₀ ℕ) (R : Poly6) : fischerInner (pMon m) R = MvPolynomial.coeff m R * (factExp m : ℂ) := by
    rw [fischerInner, pMon, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton]; simp [MvPolynomial.coeff_monomial]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, fischerInner_sum_left, fischerInner_sum_left]; refine Finset.sum_congr rfl fun m _ => ?_
  rw [mon_eq_smul, Derivation.map_smul, fischerInner_smul_left, fischerInner_smul_left]; congr 1
  rw [pMon, MvPolynomial.pderiv_monomial, one_mul, mon_eq_smul, fischerInner_smul_left, hmon, hmon, star_natCast, vX, MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
  by_cases h0 : m v = 0; · simp [Finsupp.single_le_iff, h0]
  have h1 : 1 ≤ m v := Nat.pos_of_ne_zero h0
  have hfw : factExp m = m v * factExp (m - Finsupp.single v 1) := by
    conv_lhs => rw [← finsupp_sub_add m v h0, factExp_add_single]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_add_cancel h1]
  simp only [Finsupp.single_le_iff, h1, ↓reduceIte, one_mul, hfw]; push_cast; ring

private lemma fischerInner_X_mul_eq_pderiv (v : Var6) (P Q : Poly6) : fischerInner (vX v * P) Q = fischerInner P (pD v Q) :=
  star_injective <| by rw [fischerInner_conj_symm, fischerInner_conj_symm, fischerInner_pderiv_eq_X_mul]

/-- Contraction Laplacian adjointness `⟨Δ P, Q⟩ = ⟨P, r² Q⟩` and `gl₃(ℂ)` / `sl₃(ℂ)` adjointness. -/
theorem fischerInner_laplacian_eq_rSq_mul (P Q : Poly6) : fischerInner (laplacianOp P) Q = fischerInner P (rSqPoly * Q) := by
  simp only [laplacianOp, rSqPoly, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe, Finset.sum_mul, fischerInner_sum_left, fischerInner_sum_right]
  exact Finset.sum_congr rfl fun i _ => by rw [fischerInner_pderiv_eq_X_mul, fischerInner_pderiv_eq_X_mul, ← mul_assoc, mul_comm (vX (Sum.inr i))]

theorem fischerInner_gl3Deriv (X : Mat3) (P Q : Poly6) : fischerInner (gl3Deriv X P) Q = fischerInner P (gl3Deriv Xᴴ Q) := by
  rw [gl3Deriv_apply, gl3Deriv_apply, Finset.sum_comm (f := fun i j => Xᴴ i j • _)]
  simp only [fischerInner_sum_left, fischerInner_sum_right, fischerInner_smul_left, fischerInner_smul_right, fischerInner_sub_left, fischerInner_sub_right, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [fischerInner_X_mul_eq_pderiv, fischerInner_pderiv_eq_X_mul, fischerInner_X_mul_eq_pderiv, fischerInner_pderiv_eq_X_mul]

theorem fischerInner_sl3_adjoint {p q : ℕ} (X : SL3) (P Q : SL3Harmonic p q) : fischerInner ⁅X, P⁆.1 Q.1 = fischerInner P.1 ⁅conjTransposeSL3 X, Q⁆.1 :=
  fischerInner_gl3Deriv X.val P.1 Q.1

/-- Fischer-orthogonal complement of a `LieSubmodule` of `SL3Harmonic p q`, invariant under `sl₃(ℂ)`. -/
def fischerOrth {p q : ℕ} (N : LieSubmodule ℂ SL3 (SL3Harmonic p q)) : LieSubmodule ℂ SL3 (SL3Harmonic p q) where
  carrier := {Q | ∀ P ∈ N, fischerInner P.1 Q.1 = 0}
  add_mem' hQ₁ hQ₂ P hP := by change fischerInner P.1 (_ + _) = 0; rw [fischerInner_add_right, hQ₁ P hP, hQ₂ P hP, add_zero]
  zero_mem' P _ := by simp [fischerInner]
  smul_mem' c _ hQ P hP := by change fischerInner P.1 (c • _) = 0; rw [fischerInner_smul_right, hQ P hP, mul_zero]
  lie_mem {X Q} hQ P hP := by
    have h1 := fischerInner_sl3_adjoint (conjTransposeSL3 X) P Q
    rw [show conjTransposeSL3 (conjTransposeSL3 X) = X from Subtype.ext (Matrix.conjTranspose_conjTranspose X.val)] at h1
    rw [← h1]; exact hQ ⁅conjTransposeSL3 X, P⁆ (N.lie_mem hP)

/-- Every proper `LieSubmodule` of `SL3Harmonic p q` has a nonzero Fischer-orthogonal complement. -/
theorem fischerOrth_ne_bot_of_ne_top {p q : ℕ} (N : LieSubmodule ℂ SL3 (SL3Harmonic p q)) (hN : N ≠ ⊤) : fischerOrth N ≠ ⊥ := by
  have : Module.Free ℂ N.toSubmodule := Module.Free.of_divisionRing ℂ N.toSubmodule
  let b := Module.finBasis ℂ N.toSubmodule
  let φ : SL3Harmonic p q →ₗ[ℂ] (Fin (Module.finrank ℂ N.toSubmodule) → ℂ) :=
    { toFun := fun Q i => fischerInner (b i).1.1 Q.1, map_add' := fun Q₁ Q₂ => funext fun i => fischerInner_add_right _ Q₁.1 Q₂.1,
      map_smul' := fun c Q => funext fun i => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; exact fischerInner_smul_right c _ Q.1 }
  have hlt : Module.finrank ℂ N.toSubmodule < Module.finrank ℂ (SL3Harmonic p q) := Submodule.finrank_lt (fun htop => hN (LieSubmodule.toSubmodule_injective htop))
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrng : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ N.toSubmodule := (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨Q, hQker, hQne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  intro hbot
  have hQorth : Q ∈ fischerOrth N := fun P hP => by
    have hval : P.1 = ∑ i, b.repr ⟨P, hP⟩ i • (b i).1.1 := by simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg (fun x : N.toSubmodule => x.1.1) (b.sum_repr ⟨P, hP⟩).symm
    rw [hval, fischerInner_sum_left]; exact Finset.sum_eq_zero fun i _ => by rw [fischerInner_smul_left, show fischerInner (b i).1.1 Q.1 = 0 from congrFun (LinearMap.mem_ker.mp hQker) i, mul_zero]
  rw [hbot, LieSubmodule.mem_bot] at hQorth; exact hQne hQorth

/-! ### 3. Uniqueness of Highest-Weight Vectors in `SL3Harmonic p q` -/

private def elimW0Map : Var6 → Poly6
  | Sum.inl 0 => vX (Sum.inl 0) | Sum.inl 1 => vX (Sum.inl 1) | Sum.inl 2 => vX (Sum.inl 2)
  | Sum.inr 0 => -(vX (Sum.inl 1) * vX (Sum.inr 1) + vX (Sum.inl 2) * vX (Sum.inr 2))
  | Sum.inr 1 => vX (Sum.inl 0) * vX (Sum.inr 1) | Sum.inr 2 => vX (Sum.inl 0) * vX (Sum.inr 2)
private def elimW0 : Poly6 →ₐ[ℂ] Poly6 := MvPolynomial.aeval elimW0Map

private lemma pderiv_aeval (g : Var6 → Poly6) (v : Var6) (P : Poly6) :
    pD v (MvPolynomial.aeval g P) = ∑ u : Var6, MvPolynomial.aeval g (pD u P) * pD v (g u) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q ihP ihQ => rw [map_add, map_add, ihP, ihQ, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun u _ => by rw [map_add, map_add, add_mul]
  | mul_X P w ihP =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, ihP, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hstep (u : Var6) : MvPolynomial.aeval g (pD u (P * vX w)) * pD v (g u) =
        MvPolynomial.aeval g P * (MvPolynomial.aeval g (pD u (vX w)) * pD v (g u)) + g w * (MvPolynomial.aeval g (pD u P) * pD v (g u)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_eq_single w (fun u _ huw => by simp [MvPolynomial.pderiv_X, huw]) (fun h => absurd (Finset.mem_univ _) h)]; simp [MvPolynomial.pderiv_X]

private lemma elimW0_pderiv_z1 (Q : Poly6) : vX (Sum.inl 0) * pD (Sum.inl 1) (elimW0 Q) = elimW0 (gl3Deriv sl3E01.val Q) := by
  unfold elimW0 sl3E01; rw [pderiv_aeval, gl3Deriv_rootE, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, elimW0Map, map_neg, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul]; ring
private lemma elimW0_pderiv_z2 (Q : Poly6) : vX (Sum.inl 0) * pD (Sum.inl 2) (elimW0 Q) = elimW0 (gl3Deriv sl3E02.val Q) := by
  unfold elimW0 sl3E02; rw [pderiv_aeval, gl3Deriv_rootE, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, elimW0Map, map_neg, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul]; ring
private lemma elimW0_pderiv_w1 (Q : Poly6) : vX (Sum.inl 1) * pD (Sum.inl 2) (elimW0 Q) - vX (Sum.inr 2) * pD (Sum.inr 1) (elimW0 Q) = elimW0 (gl3Deriv sl3E12.val Q) := by
  unfold elimW0 sl3E12; rw [pderiv_aeval, pderiv_aeval, gl3Deriv_rootE, map_sub, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, elimW0Map, map_neg, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, ↓reduceIte, smul_eq_mul]; ring
private lemma elimW0_pderiv_w0 (Q : Poly6) : pD (Sum.inr 0) (elimW0 Q) = 0 := by
  unfold elimW0; rw [pderiv_aeval]; simp [Fintype.sum_sum_type, Fin.sum_univ_three, elimW0Map, Derivation.leibniz, MvPolynomial.pderiv_X]

private lemma exp_eq_zero_of_pderiv_eq_zero {S : Poly6} {v : Var6} (h : pD v S = 0) {m : Var6 →₀ ℕ} (hm : m ∈ S.support) : m v = 0 := by
  by_contra hne; have hc := congrArg (MvPolynomial.coeff (m - Finsupp.single v 1)) h
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv, finsupp_sub_add m v hne, Finsupp.tsub_apply, Finsupp.single_eq_same,
    show ((m v - 1 : ℕ) : ℂ) + 1 = (m v : ℂ) by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr hne) hc

private lemma monomial_eq_prod (m : Var6 →₀ ℕ) :
    pMon m = vX (Sum.inl 0) ^ m (Sum.inl 0) * vX (Sum.inl 1) ^ m (Sum.inl 1) * vX (Sum.inl 2) ^ m (Sum.inl 2) *
      (vX (Sum.inr 0) ^ m (Sum.inr 0) * vX (Sum.inr 1) ^ m (Sum.inr 1) * vX (Sum.inr 2) ^ m (Sum.inr 2)) := by
  simp only [pMon, vX, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  exact congrArg (fun e => MvPolynomial.monomial e (1 : ℂ)) (Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> simp)

private lemma mul_mem_biPolySub {p₁ q₁ p₂ q₂ : ℕ} {A B : Poly6} (hA : A ∈ BiPolySub p₁ q₁) (hB : B ∈ BiPolySub p₂ q₂) :
    A * B ∈ BiPolySub (p₁ + p₂) (q₁ + q₂) := mem_biPolySub_iff.mpr fun m hm => by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have ha := mem_biPolySub_iff.mp hA a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hb := mem_biPolySub_iff.mp hB b (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne))
  have hsum : a + b = m := Finset.mem_antidiagonal.mp hab; subst hsum
  exact ⟨by simp only [Finsupp.add_apply]; omega, by simp only [Finsupp.add_apply]; omega⟩

private lemma pow_mem_biPolySub {p q : ℕ} {A : Poly6} (hA : A ∈ BiPolySub p q) (k : ℕ) : A ^ k ∈ BiPolySub (k * p) (k * q) := by
  induction k with
  | zero => simp only [pow_zero, zero_mul]; exact mem_biPolySub_iff.mpr fun m hm => by rw [show (1 : Poly6) = pMon 0 by simp [pMon], MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; simp
  | succ k ih => rw [pow_succ, Nat.succ_mul, Nat.succ_mul]; exact mul_mem_biPolySub ih hA

private lemma elimW0_mem_biPolySub {p q : ℕ} {Q : Poly6} (hQ : Q ∈ BiPolySub p q) : elimW0 Q ∈ BiPolySub (p + q) q := by
  have hX (i : Fin 3) : vX (Sum.inl i) ∈ BiPolySub 1 0 := mem_biPolySub_iff.mpr fun m hm => by rw [vX, MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; fin_cases i <;> simp
  have hW (i : Fin 3) : vX (Sum.inr i) ∈ BiPolySub 0 1 := mem_biPolySub_iff.mpr fun m hm => by rw [vX, MvPolynomial.X, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm; subst hm; fin_cases i <;> simp
  have hg0 : elimW0Map (Sum.inr 0) ∈ BiPolySub 1 1 := Submodule.neg_mem _ (Submodule.add_mem _ (mul_mem_biPolySub (hX 1) (hW 1)) (mul_mem_biPolySub (hX 2) (hW 2)))
  rw [Q.as_sum, map_sum]; refine Submodule.sum_mem _ fun m hm => ?_
  have hdeg := mem_biPolySub_iff.mp hQ m hm; rw [mon_eq_smul, map_smul]; refine Submodule.smul_mem _ _ ?_
  rw [monomial_eq_prod]; simp only [elimW0, map_mul, map_pow, MvPolynomial.aeval_X]
  have hL := mul_mem_biPolySub (mul_mem_biPolySub (pow_mem_biPolySub (hX 0) (m (Sum.inl 0))) (pow_mem_biPolySub (hX 1) (m (Sum.inl 1)))) (pow_mem_biPolySub (hX 2) (m (Sum.inl 2)))
  have hR := mul_mem_biPolySub (mul_mem_biPolySub (pow_mem_biPolySub hg0 (m (Sum.inr 0))) (pow_mem_biPolySub (mul_mem_biPolySub (hX 0) (hW 1)) (m (Sum.inr 1)))) (pow_mem_biPolySub (mul_mem_biPolySub (hX 0) (hW 2)) (m (Sum.inr 2)))
  simpa only [elimW0Map, mul_one, mul_zero, add_zero, zero_add, hdeg.1, hdeg.2] using mul_mem_biPolySub hL hR

private lemma rSqPoly_dvd_z0_pow_sub_elimW0 {p q : ℕ} {Q : Poly6} (hQ : Q ∈ BiPolySub p q) : rSqPoly ∣ vX (Sum.inl 0) ^ q * Q - elimW0 Q := by
  have hdiff : vX (Sum.inl 0) * vX (Sum.inr 0) - elimW0Map (Sum.inr 0) = rSqPoly := by simp [rSqPoly, elimW0Map, Fin.sum_univ_three]; ring
  rw [Q.as_sum, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]; refine Finset.dvd_sum fun m hm => ?_
  have hdeg := mem_biPolySub_iff.mp hQ m hm
  rw [mon_eq_smul, mul_smul_comm, map_smul, ← smul_sub, MvPolynomial.smul_eq_C_mul]; refine dvd_mul_of_dvd_right ?_ _
  have hfac : vX (Sum.inl 0) ^ q * pMon m - elimW0 (pMon m) =
      (vX (Sum.inl 0) ^ m (Sum.inl 0) * vX (Sum.inl 1) ^ m (Sum.inl 1) * vX (Sum.inl 2) ^ m (Sum.inl 2) *
        (vX (Sum.inl 0) * vX (Sum.inr 1)) ^ m (Sum.inr 1) * (vX (Sum.inl 0) * vX (Sum.inr 2)) ^ m (Sum.inr 2)) *
      ((vX (Sum.inl 0) * vX (Sum.inr 0)) ^ m (Sum.inr 0) - elimW0Map (Sum.inr 0) ^ m (Sum.inr 0)) := by
    rw [monomial_eq_prod]; simp only [elimW0, map_mul, map_pow, MvPolynomial.aeval_X, elimW0Map, mul_pow]; rw [← hdeg.2, pow_add, pow_add]; ring
  rw [hfac, ← hdiff]; exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _

private lemma rSqPoly_dvd_of_z0_mul {F : Poly6} (h : rSqPoly ∣ vX (Sum.inl 0) * F) : rSqPoly ∣ F := by
  obtain ⟨G, hG⟩ := h
  let ev0 : Poly6 →ₐ[ℂ] Poly6 := MvPolynomial.aeval fun v => if v = Sum.inl 0 then 0 else vX v
  have hev0_rSq_ne : ev0 rSqPoly ≠ 0 := fun hz => by
    have hc := congrArg (MvPolynomial.coeff (Finsupp.single (Sum.inl 1) 1 + Finsupp.single (Sum.inr 1) 1)) hz
    rw [show ev0 rSqPoly = vX (Sum.inl 1) * vX (Sum.inr 1) + vX (Sum.inl 2) * vX (Sum.inr 2) by simp [ev0, rSqPoly, Fin.sum_univ_three]] at hc
    simp only [vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero, ↓reduceIte] at hc
    rw [if_neg (fun e => by have := congrArg (fun f : Var6 →₀ ℕ => f (Sum.inl 1)) e; simp at this), add_zero] at hc; exact one_ne_zero hc
  have hev0G : ev0 G = 0 := by have h0 := congrArg ev0 hG; simp only [map_mul, ev0, MvPolynomial.aeval_X, ↓reduceIte, zero_mul] at h0; exact (mul_eq_zero.mp h0.symm).resolve_left hev0_rSq_ne
  have hz0G : vX (Sum.inl 0) ∣ G := by
    have hev0_mon (m : Var6 →₀ ℕ) : ev0 (pMon m) = if m (Sum.inl 0) = 0 then pMon m else 0 := by
      rw [monomial_eq_prod]; simp only [ev0, map_mul, map_pow, MvPolynomial.aeval_X, Sum.inl.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      by_cases h0 : m (Sum.inl 0) = 0; · rw [if_pos h0, h0, pow_zero, pow_zero]
      · rw [if_neg h0, zero_pow h0, zero_mul, zero_mul, zero_mul]
    rw [G.as_sum]; refine Finset.dvd_sum fun m hm => ?_
    have hne0 : m (Sum.inl 0) ≠ 0 := fun h0 => by
      have hc := congrArg (MvPolynomial.coeff m) hev0G; rw [G.as_sum, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hc
      have hterm (n : Var6 →₀ ℕ) : MvPolynomial.coeff m (ev0 (MvPolynomial.monomial n (MvPolynomial.coeff n G))) = if n = m then MvPolynomial.coeff m G else 0 := by
        rw [mon_eq_smul, map_smul, hev0_mon]; by_cases hn0 : n (Sum.inl 0) = 0
        · rw [if_pos hn0, MvPolynomial.coeff_smul, pMon, MvPolynomial.coeff_monomial, smul_eq_mul]; by_cases hnm : n = m <;> simp [hnm]
        · rw [if_neg hn0, smul_zero, MvPolynomial.coeff_zero, if_neg (fun (e : n = m) => hn0 (e ▸ h0))]
      simp_rw [hterm, Finset.sum_ite_eq', if_pos hm] at hc; exact MvPolynomial.mem_support_iff.mp hm hc
    exact ⟨MvPolynomial.monomial (m - Finsupp.single (Sum.inl 0) 1) (MvPolynomial.coeff m G), by rw [vX, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, add_comm, finsupp_sub_add m (Sum.inl 0) hne0]⟩
  obtain ⟨G', rfl⟩ := hz0G; exact ⟨G', mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inl 0)) (by linear_combination hG)⟩

private lemma rSqPoly_dvd_of_z0_pow_mul {q : ℕ} {Q : Poly6} (h : rSqPoly ∣ vX (Sum.inl 0) ^ q * Q) : rSqPoly ∣ Q := by
  induction q with | zero => simpa using h | succ q ih => rw [pow_succ', mul_assoc] at h; exact ih (rSqPoly_dvd_of_z0_mul h)

/-- **Uniqueness of Highest-Weight Vectors:** every `P ∈ SL3Harmonic p q` annihilated by `E₀₁`
and `E₁₂` is a scalar multiple of `hwVec p q = z₀^p w₂^q`. -/
theorem harmonic_hwVec_unique (p q : ℕ) (P : SL3Harmonic p q) (h01 : ⁅sl3E01, P⁆ = 0) (h12 : ⁅sl3E12, P⁆ = 0) :
    ∃ c : ℂ, P = c • hwVec p q := by
  let c : ℂ := MvPolynomial.coeff (hwExp p q) P.1; refine ⟨c, ?_⟩
  let Q : SL3Harmonic p q := P - c • hwVec p q; suffices hQ0 : Q = 0 from sub_eq_zero.mp hQ0
  have hQ01 : ⁅sl3E01, Q⁆ = 0 := by rw [lie_sub, sl3_lie_smul, h01, (hwVec_annihilated_by_posRoots p q).1, smul_zero, sub_zero]
  have hQ12 : ⁅sl3E12, Q⁆ = 0 := by rw [lie_sub, sl3_lie_smul, h12, (hwVec_annihilated_by_posRoots p q).2.1, smul_zero, sub_zero]
  have hQ02 : ⁅sl3E02, Q⁆ = 0 := by rw [← sl3_bracket_E01_E12, lie_lie, hQ01, hQ12, lie_zero, lie_zero, sub_zero]
  have hQz1 : pD (Sum.inl 1) (elimW0 Q.1) = 0 := mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inl 0)) <| by rw [mul_zero, elimW0_pderiv_z1, show gl3Deriv sl3E01.val Q.1 = 0 from congrArg Subtype.val hQ01, map_zero]
  have hQz2 : pD (Sum.inl 2) (elimW0 Q.1) = 0 := mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inl 0)) <| by rw [mul_zero, elimW0_pderiv_z2, show gl3Deriv sl3E02.val Q.1 = 0 from congrArg Subtype.val hQ02, map_zero]
  have hQw1 : pD (Sum.inr 1) (elimW0 Q.1) = 0 := mul_left_cancel₀ (MvPolynomial.X_ne_zero (Sum.inr 2)) <| by
    have h12' := elimW0_pderiv_w1 Q.1; rw [hQz2, mul_zero, zero_sub, show gl3Deriv sl3E12.val Q.1 = 0 from congrArg Subtype.val hQ12, map_zero, neg_eq_zero] at h12'; rw [h12', mul_zero]
  have hQw0 : pD (Sum.inr 0) (elimW0 Q.1) = 0 := elimW0_pderiv_w0 Q.1
  have hQbi : Q.1 ∈ BiPolySub p q := harmonic_mem_biPolySub Q.2
  have hSbi : elimW0 Q.1 ∈ BiPolySub (p + q) q := elimW0_mem_biPolySub hQbi
  let ev : Poly6 →ₐ[ℂ] ℂ := MvPolynomial.aeval fun v => if v = Sum.inl 0 ∨ v = Sum.inr 2 then 1 else 0
  have hev_comp : ev.comp elimW0 = ev := MvPolynomial.algHom_ext fun v => by rcases v with i | i <;> fin_cases i <;> simp [ev, elimW0, elimW0Map]
  have hev_mon (m : Var6 →₀ ℕ) (a b : ℕ) (hm : m (Sum.inl 0) + m (Sum.inl 1) + m (Sum.inl 2) = a ∧ m (Sum.inr 0) + m (Sum.inr 1) + m (Sum.inr 2) = b) : ev (pMon m) = if m = hwExp a b then 1 else 0 := by
    rw [monomial_eq_prod]; simp only [ev, map_mul, map_pow, MvPolynomial.aeval_X, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.isValue, Fin.reduceEq, or_false, false_or, ↓reduceIte, one_pow, one_mul, mul_one]
    by_cases h0 : m (Sum.inl 1) = 0 ∧ m (Sum.inl 2) = 0 ∧ m (Sum.inr 0) = 0 ∧ m (Sum.inr 1) = 0
    · obtain ⟨h1, h2, h3, h4⟩ := h0; rw [if_pos (by ext v; rcases v with i | i <;> fin_cases i <;> simp [hwExp, h1, h2, h3, h4] <;> omega), h1, h2, h3, h4]; simp
    · rw [if_neg (fun e => h0 (by subst e; simp [hwExp]))]
      by_cases h1 : m (Sum.inl 1) ≠ 0; · rw [zero_pow h1]; ring
      by_cases h2 : m (Sum.inl 2) ≠ 0; · rw [zero_pow h2]; ring
      by_cases h3 : m (Sum.inr 0) ≠ 0; · rw [zero_pow h3]; ring
      by_cases h4 : m (Sum.inr 1) ≠ 0; · rw [zero_pow h4]; ring
      push Not at h1 h2 h3 h4; exact absurd ⟨h1, h2, h3, h4⟩ h0
  have hev_bi (a b : ℕ) (F : Poly6) (hF : F ∈ BiPolySub a b) : ev F = MvPolynomial.coeff (hwExp a b) F := by
    rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun m hm => by rw [mon_eq_smul, map_smul, hev_mon m a b (mem_biPolySub_iff.mp hF m hm), MvPolynomial.coeff_smul, pMon, MvPolynomial.coeff_monomial, smul_eq_mul]
  have hScoef : MvPolynomial.coeff (hwExp (p + q) q) (elimW0 Q.1) = 0 := by
    rw [← hev_bi (p + q) q (elimW0 Q.1) hSbi, show ev (elimW0 Q.1) = (ev.comp elimW0) Q.1 from rfl, hev_comp, hev_bi p q Q.1 hQbi]; simp [Q, c, hwVec, hwPoly, pMon, MvPolynomial.coeff_monomial]
  have hS0 : elimW0 Q.1 = 0 := by
    ext m; rw [MvPolynomial.coeff_zero]; by_contra hne
    have hm : m ∈ (elimW0 Q.1).support := MvPolynomial.mem_support_iff.mpr hne; have hdeg := mem_biPolySub_iff.mp hSbi m hm
    have h1 := exp_eq_zero_of_pderiv_eq_zero hQz1 hm; have h2 := exp_eq_zero_of_pderiv_eq_zero hQz2 hm
    have h3 := exp_eq_zero_of_pderiv_eq_zero hQw0 hm; have h4 := exp_eq_zero_of_pderiv_eq_zero hQw1 hm
    exact hne ((show m = hwExp (p + q) q by ext v; rcases v with i | i <;> fin_cases i <;> simp [hwExp, h1, h2, h3, h4] <;> omega) ▸ hScoef)
  obtain ⟨R, hR⟩ := rSqPoly_dvd_of_z0_pow_mul (by have hd := rSqPoly_dvd_z0_pow_sub_elimW0 hQbi; rwa [hS0, sub_zero] at hd)
  exact Subtype.ext <| (fischerInner_self_eq_zero Q.1).mp <| by
    conv_lhs => rhs; rw [hR]
    rw [← fischerInner_laplacian_eq_rSq_mul, harmonic_laplacian_eq_zero Q.2]; simp [fischerInner]

/-! ### 4. Irreducibility of `SL3Harmonic p q` for All `(p, q) ∈ ℕ²` -/

private def monHeight (m : Var6 →₀ ℕ) : ℤ := (m (Sum.inl 0) : ℤ) - (m (Sum.inr 0) : ℤ) - (m (Sum.inl 2) : ℤ) + (m (Sum.inr 2) : ℤ)

private lemma coeff_Hrho (P : Poly6) (m : Var6 →₀ ℕ) : MvPolynomial.coeff m (gl3Deriv sl3Hrho.val P) = (monHeight m : ℂ) * MvPolynomial.coeff m P := by
  have hH : gl3Deriv sl3Hrho.val P = (vX (Sum.inl 0) * pD (Sum.inl 0) P - vX (Sum.inr 0) * pD (Sum.inr 0) P) - (vX (Sum.inl 2) * pD (Sum.inl 2) P - vX (Sum.inr 2) * pD (Sum.inr 2) P) := by
    rw [gl3Deriv_apply]; simp only [sl3Hrho, Fin.sum_univ_three, Matrix.diagonal, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Fin.isValue, Fin.reduceEq, zero_smul, one_smul, neg_smul, add_zero, zero_add]; ring
  rw [hH, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X_mul_pderiv_self, coeff_X_mul_pderiv_self, coeff_X_mul_pderiv_self, coeff_X_mul_pderiv_self]
  simp only [monHeight]; push_cast; ring

private lemma height_le_of_eigenvector {p q : ℕ} {v : SL3Harmonic p q} {k : ℤ} (hv : v ≠ 0) (heig : ⁅sl3Hrho, v⁆ = (k : ℂ) • v) : k ≤ (p + q : ℤ) := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (fun h => hv (Subtype.ext h))
  have hc := congrArg (fun P : SL3Harmonic p q => MvPolynomial.coeff m P.1) heig
  change MvPolynomial.coeff m (gl3Deriv sl3Hrho.val v.1) = (k : ℂ) * MvPolynomial.coeff m v.1 at hc; rw [coeff_Hrho] at hc
  have hki : monHeight m = k := Int.cast_injective (mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hm) hc)
  have hdeg := mem_biPolySub_iff.mp (harmonic_mem_biPolySub v.2) m hm; rw [← hki, monHeight]; omega

private lemma exists_Hrho_eigenvector {p q : ℕ} (N : LieSubmodule ℂ SL3 (SL3Harmonic p q)) (hN : N ≠ ⊥) :
    ∃ v ∈ N, v ≠ 0 ∧ ∃ k : ℤ, ⁅sl3Hrho, v⁆ = (k : ℂ) • v := by
  obtain ⟨v₀, hv₀N, hv₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show N.toSubmodule ≠ ⊥ from fun h => hN (LieSubmodule.toSubmodule_injective h))
  suffices h : ∀ n : ℕ, ∀ v ∈ N, v ≠ 0 → (v.1.support.image monHeight).card ≤ n → ∃ w ∈ N, w ≠ 0 ∧ ∃ k : ℤ, ⁅sl3Hrho, w⁆ = (k : ℂ) • w from h _ v₀ hv₀N hv₀ne le_rfl
  intro n; induction n with
  | zero =>
    intro v _ hvne hcard
    exact absurd (Nat.le_zero.mp hcard) (Finset.card_ne_zero.mpr ((MvPolynomial.support_nonempty.mpr (fun h => hvne (Subtype.ext h))).image monHeight))
  | succ n ih =>
    intro v hvN hvne hcard
    obtain ⟨m₁, hm₁⟩ := MvPolynomial.support_nonempty.mpr (fun h => hvne (Subtype.ext h)); let k₁ : ℤ := monHeight m₁
    by_cases hall : ∀ m ∈ v.1.support, monHeight m = k₁
    · refine ⟨v, hvN, hvne, k₁, Subtype.ext <| MvPolynomial.ext _ _ fun m => ?_⟩
      change MvPolynomial.coeff m (gl3Deriv sl3Hrho.val v.1) = (k₁ : ℂ) * MvPolynomial.coeff m v.1
      rw [coeff_Hrho]; by_cases hm : m ∈ v.1.support; · rw [hall m hm]
      · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero, mul_zero]
    · push Not at hall; obtain ⟨m₂, hm₂, hk₂⟩ := hall
      let w : SL3Harmonic p q := ⁅sl3Hrho, v⁆ - (k₁ : ℂ) • v
      have hwcoeff (m : Var6 →₀ ℕ) : MvPolynomial.coeff m w.1 = ((monHeight m : ℂ) - (k₁ : ℂ)) * MvPolynomial.coeff m v.1 := by
        change MvPolynomial.coeff m (gl3Deriv sl3Hrho.val v.1 - (k₁ : ℂ) • v.1) = _; rw [MvPolynomial.coeff_sub, coeff_Hrho, MvPolynomial.coeff_smul, smul_eq_mul]; ring
      have hwne : w ≠ 0 := fun hw0 => by
        have hc := congrArg (fun P : SL3Harmonic p q => MvPolynomial.coeff m₂ P.1) hw0; rw [hwcoeff, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at hc
        exact MvPolynomial.mem_support_iff.mp hm₂ ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (Int.cast_injective.ne hk₂)))
      have hsub : w.1.support.image monHeight ⊆ (v.1.support.image monHeight).erase k₁ := fun k hk => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk; have hcm : MvPolynomial.coeff m w.1 ≠ 0 := MvPolynomial.mem_support_iff.mp hm; rw [hwcoeff] at hcm
        exact Finset.mem_erase.mpr ⟨fun heq => left_ne_zero_of_mul hcm (by rw [heq, sub_self]), Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hcm), rfl⟩⟩
      exact ih w (N.sub_mem (N.lie_mem hvN) (N.smul_mem _ hvN)) hwne (Nat.le_of_lt_succ ((Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem (Finset.mem_image.mpr ⟨m₁, hm₁, rfl⟩)).trans_le hcard)))

private lemma hwVec_mem_of_ne_bot {p q : ℕ} (N : LieSubmodule ℂ SL3 (SL3Harmonic p q)) (hN : N ≠ ⊥) : hwVec p q ∈ N := by
  obtain ⟨v₀, hv₀N, hv₀ne, k₀, hk₀⟩ := exists_Hrho_eigenvector N hN
  have hstepEig (E : SL3) (hHE : ⁅sl3Hrho, E⁆ = E) (v : SL3Harmonic p q) (k : ℤ) (heig : ⁅sl3Hrho, v⁆ = (k : ℂ) • v) : ⁅sl3Hrho, ⁅E, v⁆⁆ = ((k + 1 : ℤ) : ℂ) • ⁅E, v⁆ := by
    rw [leibniz_lie, hHE, heig, sl3_lie_smul]; push_cast; rw [add_smul, one_smul, add_comm]
  have hclimb : ∀ d : ℕ, ∀ v ∈ N, v ≠ 0 → ∀ k : ℤ, ⁅sl3Hrho, v⁆ = (k : ℂ) • v → ((p + q : ℤ) - k).toNat ≤ d → ∃ w ∈ N, w ≠ 0 ∧ ⁅sl3E01, w⁆ = 0 ∧ ⁅sl3E12, w⁆ = 0 := by
    intro d; induction d with
    | zero =>
      intro v hvN hvne k heig hd; have hkle := height_le_of_eigenvector hvne heig
      have hkill (E : SL3) (hHE : ⁅sl3Hrho, E⁆ = E) : ⁅E, v⁆ = 0 := by by_contra hne; have := height_le_of_eigenvector hne (hstepEig E hHE v k heig); omega
      exact ⟨v, hvN, hvne, hkill sl3E01 sl3_bracket_Hrho_E01, hkill sl3E12 sl3_bracket_Hrho_E12⟩
    | succ d ih =>
      intro v hvN hvne k heig hd; have hkle := height_le_of_eigenvector hvne heig
      by_cases h01 : ⁅sl3E01, v⁆ = 0
      · by_cases h12 : ⁅sl3E12, v⁆ = 0; · exact ⟨v, hvN, hvne, h01, h12⟩
        have heig' := hstepEig sl3E12 sl3_bracket_Hrho_E12 v k heig; have := height_le_of_eigenvector h12 heig'; exact ih ⁅sl3E12, v⁆ (N.lie_mem hvN) h12 (k + 1) heig' (by omega)
      · have heig' := hstepEig sl3E01 sl3_bracket_Hrho_E01 v k heig; have := height_le_of_eigenvector h01 heig'; exact ih ⁅sl3E01, v⁆ (N.lie_mem hvN) h01 (k + 1) heig' (by omega)
  obtain ⟨w, hwN, hwne, h01, h12⟩ := hclimb ((p + q : ℤ) - k₀).toNat v₀ hv₀N hv₀ne k₀ hk₀ le_rfl
  obtain ⟨c, rfl⟩ := harmonic_hwVec_unique p q w h01 h12
  have hc : c ≠ 0 := fun h0 => hwne (by simp [h0])
  have hmem := N.smul_mem c⁻¹ hwN; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

/-- **Irreducibility of `SL3Harmonic p q` for ALL `(p, q) ∈ ℕ²`.** -/
instance sl3Harmonic_isIrreducible (p q : ℕ) : LieModule.IsIrreducible ℂ SL3 (SL3Harmonic p q) :=
  LieModule.IsIrreducible.mk fun N hNbot => by
    by_contra hNtop
    have hhwN : hwVec p q ∈ N := hwVec_mem_of_ne_bot N hNbot
    have hhwOrth : hwVec p q ∈ fischerOrth N := hwVec_mem_of_ne_bot (fischerOrth N) (fischerOrth_ne_bot_of_ne_top N hNtop)
    exact hwVec_ne_zero p q (Subtype.ext <| (fischerInner_self_eq_zero (hwVec p q).1).mp (hhwOrth (hwVec p q) hhwN))

/-- **Master Theorem — Complete Irreducible Highest-Weight Realization of `SL(3, ℂ)`:**
every `SL3Harmonic p q` (`p, q : ℕ`) is an irreducible `sl₃(ℂ)`-module of Weyl dimension
`(p + 1)(q + 1)(p + q + 2) / 2` with unique (up to scalar) highest-weight vector `z₀^p w₂^q`
of dominant weight `sl3Weight p q = ![p + q, q, 0]`. -/
theorem sl3Harmonic_irreducible_highest_weight_master (p q : ℕ) :
    LieModule.IsIrreducible ℂ SL3 (SL3Harmonic p q) ∧ hwVec p q ≠ 0 ∧
    (∀ H ∈ sl3CartanSub, ⁅H, hwVec p q⁆ = (∑ i : Fin 3, (sl3Weight p q i : ℂ) * H.val i i) • hwVec p q) ∧
    (⁅sl3E01, hwVec p q⁆ = 0 ∧ ⁅sl3E12, hwVec p q⁆ = 0 ∧ ⁅sl3E02, hwVec p q⁆ = 0) ∧
    (∀ P : SL3Harmonic p q, ⁅sl3E01, P⁆ = 0 → ⁅sl3E12, P⁆ = 0 → ∃ c : ℂ, P = c • hwVec p q) ∧
    Module.finrank ℂ (SL3Harmonic p q) = (p + 1) * (q + 1) * (p + q + 2) / 2 :=
  ⟨sl3Harmonic_isIrreducible p q, hwVec_ne_zero p q, fun _ hH => (hwVec_cartan_weight p q hH).2.2,
    hwVec_annihilated_by_posRoots p q, harmonic_hwVec_unique p q, (sl3Harmonic_weyl_dimension p q).1⟩

/-! ### 5. Sanity Checks (`(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`) -/
example : LieModule.IsIrreducible ℂ SL3 (SL3Harmonic 0 0) ∧ Module.finrank ℂ (SL3Harmonic 0 0) = 1 := ⟨sl3Harmonic_isIrreducible 0 0, (sl3Harmonic_weyl_dimension 0 0).1⟩
example : LieModule.IsIrreducible ℂ SL3 (SL3Harmonic 1 0) ∧ Module.finrank ℂ (SL3Harmonic 1 0) = 3 := ⟨sl3Harmonic_isIrreducible 1 0, (sl3Harmonic_weyl_dimension 1 0).1⟩
example : LieModule.IsIrreducible ℂ SL3 (SL3Harmonic 0 1) ∧ Module.finrank ℂ (SL3Harmonic 0 1) = 3 := ⟨sl3Harmonic_isIrreducible 0 1, (sl3Harmonic_weyl_dimension 0 1).1⟩
example : LieModule.IsIrreducible ℂ SL3 (SL3Harmonic 1 1) ∧ Module.finrank ℂ (SL3Harmonic 1 1) = 8 := ⟨sl3Harmonic_isIrreducible 1 1, (sl3Harmonic_weyl_dimension 1 1).1⟩

end
end EverythingIsALie.Lie.SL3HarmonicIrreducibility
