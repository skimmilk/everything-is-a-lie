/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Lie.Representations.SU2SpinRepBridge
import EverythingIsALie.Spacetime.Symmetries.LorentzSL2CSpinorBridge
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Tactic

/-!
# 4D Poincaré Lie Algebra `iso(1, 3)` and Pauli–Lubanski Casimir Invariants

1. **Poincaré Lie algebra of 4D spacetime `PoincareAlg = so(1, 3) ⋉ ℝ^{1,3}` (10 generators):** Faithful `5 × 5` affine matrix
   embedding (`finrank = 10`), commutation relations, 4D abelian ideal, non-semisimplicity, quotient
   isomorphism onto 6D non-abelian `so(1, 3)`, and `so(3)` / `iso(2)` little-group subalgebras.
2. **Pauli–Lubanski pseudovector `W_μ = (1/2) ε_{μνρσ} M^{νρ} P^σ`:** Transversality `P · W = 0`,
   `[P_α, W_μ] = 0`, Lorentz covariance `[M_{αβ}, W_μ]`, commutator `[W_μ, W_ν]`, Casimir centrality.
3. **Massive rest-frame Casimir `W² = -m² s(s + 1)`:** Bridge to `WignerRepresentations` and
   `SU2SpinRepBridge` (`s = n / 2`), plus explicit checks for spins `0, 1/2, 1`.
4. **Massless helicity & chiral Weyl spinors:** Lightlike `p = (E, 0, 0, E)` reduction to `iso(2)`,
   collinearity `W^μ = h P^μ`, `W² = 0`, and bridge to `LorentzSL2CSpinorBridge`.
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Spacetime.Wigner
open Complex Matrix EverythingIsALie.Lie.SU2SpinRepBridge
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.HighestWeightAnomaly
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### Section 1: Poincaré Lie Algebra of 4D Spacetime `iso(1, 3) = so(1, 3) ⋉ ℝ^{1,3}` (10 Generators) -/

def etaSign (μ : Fin 4) : ℤ := ![1, -1, -1, -1] μ
def etaInt (μ ν : Fin 4) : ℤ := if μ = ν then etaSign μ else 0
lemma etaSign_sq (μ : Fin 4) : etaSign μ * etaSign μ = 1 := by fin_cases μ <;> rfl
lemma etaInt_symm (μ ν : Fin 4) : etaInt ν μ = etaInt μ ν := by fin_cases μ <;> fin_cases ν <;> rfl
lemma etaInt_cast_real (μ ν : Fin 4) : (etaInt μ ν : ℝ) = eta μ ν := by fin_cases μ <;> fin_cases ν <;> simp [etaInt, etaSign, eta, etaDiag]
private lemma etaSign_vals : etaSign 0 = 1 ∧ etaSign 1 = -1 ∧ etaSign 2 = -1 ∧ etaSign 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
private lemma masslessRep_vals : masslessRep 0 = 1 ∧ masslessRep 1 = 0 ∧ masslessRep 2 = 0 ∧ masslessRep 3 = 1 := ⟨rfl, rfl, rfl, rfl⟩
private lemma lorentz_comm_skew {X Y : Matrix (Fin 4) (Fin 4) ℝ} (hX : Xᵀ * eta + eta * X = 0) (hY : Yᵀ * eta + eta * Y = 0) :
    (X * Y - Y * X)ᵀ * eta + eta * (X * Y - Y * X) = 0 := by
  have hX' := eq_neg_of_add_eq_zero_left hX; have hY' := eq_neg_of_add_eq_zero_left hY
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc, hX', hY', Matrix.mul_neg]
  rw [← Matrix.mul_assoc Yᵀ eta X, hY', Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ eta Y, hX', Matrix.neg_mul, Matrix.mul_assoc]; abel

/-- The 6-dimensional real Lorentz Lie algebra `so(1, 3) = {X ∈ M₄(ℝ) | Xᵀ η + η X = 0}`. -/
def LorentzAlg : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := { X | Xᵀ * eta + eta * X = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by change (X + Y)ᵀ * eta + eta * (X + Y) = 0; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, show (Xᵀ * eta + Yᵀ * eta) + (eta * X + eta * Y) = (Xᵀ * eta + eta * X) + (Yᵀ * eta + eta * Y) by abel, hX, hY, add_zero]
  smul_mem' c {X} hX := by change (c • X)ᵀ * eta + eta * (c • X) = 0; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  lie_mem' hX hY := lorentz_comm_skew hX hY
private def mkLorentzMat (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, v 0, v 1, v 2; v 0, 0, v 3, v 4; v 1, -v 3, 0, v 5; v 2, -v 4, -v 5, 0]

/-- Explicit `ℝ`-linear equivalence `so(1, 3) ≃ₗ[ℝ] ℝ⁶`. -/
def lorentzEquivFin6 : LorentzAlg ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun X := ![X.1 0 1, X.1 0 2, X.1 0 3, X.1 1 2, X.1 1 3, X.1 2 3]
  invFun v := ⟨mkLorentzMat v, by ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMat, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]⟩
  map_add' _ _ := by ext k; fin_cases k <;> rfl
  map_smul' _ _ := by ext k; fin_cases k <;> rfl
  left_inv X := Subtype.ext (by
    have hE (i j : Fin 4) : X.1 j i * etaDiag j + etaDiag i * X.1 i j = 0 := by
      have hij := congr_fun (congr_fun X.2 i) j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, eta, Matrix.diagonal_apply, Fin.sum_univ_four] at hij
      fin_cases i <;> fin_cases j <;> simpa [etaDiag] using hij
    have h00 := hE 0 0; have h11 := hE 1 1; have h22 := hE 2 2; have h33 := hE 3 3; have h01 := hE 0 1
    have h02 := hE 0 2; have h03 := hE 0 3; have h12 := hE 1 2; have h13 := hE 1 3; have h23 := hE 2 3
    simp only [etaDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h00 h11 h22 h33 h01 h02 h03 h12 h13 h23
    ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMat] <;> linarith)
  right_inv _ := by ext k; fin_cases k <;> rfl
theorem finrank_lorentzAlg : Module.finrank ℝ LorentzAlg = 6 := by rw [lorentzEquivFin6.finrank_eq, Module.finrank_fin_fun]

def block4Of5 (M : Matrix (Fin 5) (Fin 5) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => M i.castSucc j.castSucc
def transOf5 (M : Matrix (Fin 5) (Fin 5) ℝ) : Fin 4 → ℝ := fun i => M i.castSucc 4
def mkAffine5 (L : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => if hi : i.1 < 4 then if hj : j.1 < 4 then L ⟨i.1, hi⟩ ⟨j.1, hj⟩ else a ⟨i.1, hi⟩ else 0
private lemma block4Of5_mul {M N : Matrix (Fin 5) (Fin 5) ℝ} (hN : ∀ j, N 4 j = 0) : block4Of5 (M * N) = block4Of5 M * block4Of5 N := by
  ext i j; simp [block4Of5, Matrix.mul_apply, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, hN]
private lemma transOf5_mul {M N : Matrix (Fin 5) (Fin 5) ℝ} (hN : ∀ j, N 4 j = 0) : transOf5 (M * N) = block4Of5 M *ᵥ transOf5 N := by
  ext i; simp [transOf5, block4Of5, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, hN]
/-- The 10-dimensional real Poincaré Lie algebra `iso(1, 3) = so(1, 3) ⋉ ℝ^{1,3}` as `5 × 5` affine matrices `[[Λ, a], [0, 0]]`. -/
def PoincareAlg : LieSubalgebra ℝ (Matrix (Fin 5) (Fin 5) ℝ) where
  carrier := { M | (block4Of5 M)ᵀ * eta + eta * block4Of5 M = 0 ∧ ∀ j : Fin 5, M 4 j = 0 }
  zero_mem' := ⟨by change (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * eta + eta * 0 = 0; simp, fun _ => rfl⟩
  add_mem' {M N} hM hN := ⟨LorentzAlg.add_mem hM.1 hN.1, fun j => by change M 4 j + N 4 j = 0; rw [hM.2 j, hN.2 j, add_zero]⟩
  smul_mem' c {M} hM := ⟨LorentzAlg.smul_mem c hM.1, fun j => by change c * M 4 j = 0; rw [hM.2 j, mul_zero]⟩
  lie_mem' {M N} hM hN := ⟨by
    change (block4Of5 (M * N - N * M))ᵀ * eta + eta * block4Of5 (M * N - N * M) = 0
    rw [show block4Of5 (M * N - N * M) = block4Of5 M * block4Of5 N - block4Of5 N * block4Of5 M by change block4Of5 (M * N) - block4Of5 (N * M) = _; rw [block4Of5_mul hN.2, block4Of5_mul hM.2]]
    exact lorentz_comm_skew hM.1 hN.1, fun j => by change (M * N - N * M) 4 j = 0; simp [Matrix.mul_apply, hM.2, hN.2]⟩
def poincareToMat5 : PoincareAlg →ₗ⁅ℝ⁆ Matrix (Fin 5) (Fin 5) ℝ := PoincareAlg.incl
theorem poincareToMat5_injective : Function.Injective poincareToMat5 := Subtype.val_injective
def poincareEquivProd : PoincareAlg ≃ₗ[ℝ] LorentzAlg × (Fin 4 → ℝ) where
  toFun X := (⟨block4Of5 X.1, X.2.1⟩, transOf5 X.1)
  invFun p := ⟨mkAffine5 p.1.1 p.2, by rw [show block4Of5 (mkAffine5 p.1.1 p.2) = p.1.1 by ext i j; simp [block4Of5, mkAffine5, i.2, j.2]]; exact p.1.2, fun j => by simp [mkAffine5]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv X := Subtype.ext (by ext i j; refine Fin.lastCases (by change mkAffine5 (block4Of5 X.1) (transOf5 X.1) 4 j = X.1 4 j; simp [mkAffine5, X.2.2 j]) (fun i' => Fin.lastCases (by simp [mkAffine5, transOf5, i'.2]) (fun j' => by simp [mkAffine5, block4Of5, i'.2, j'.2]) j) i)
  right_inv p := Prod.ext (Subtype.ext (by ext i j; simp [block4Of5, mkAffine5, i.2, j.2])) (by ext i; simp [transOf5, mkAffine5, i.2])
/-- Exact dimension `dim_ℝ iso(1, 3) = 10` (6 Lorentz + 4 translations). -/
theorem finrank_poincareAlg : Module.finrank ℝ PoincareAlg = 10 := by
  have : FiniteDimensional ℝ LorentzAlg := lorentzEquivFin6.symm.finiteDimensional
  rw [poincareEquivProd.finrank_eq, Module.finrank_prod, finrank_lorentzAlg, Module.finrank_fin_fun]

/-- Standard `so(1, 3)` basis matrices `(L_{μν})^α_ρ = δ^α_μ η_{νρ} - δ^α_ν η_{μρ}`. -/
def lorentzGenMat (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := fun α ρ => (if α = μ then eta ν ρ else 0) - (if α = ν then eta μ ρ else 0)
lemma lorentzGenMat_skew (μ ν : Fin 4) : (lorentzGenMat μ ν)ᵀ * eta + eta * lorentzGenMat μ ν = 0 := by
  ext α β
  have h1 : ((lorentzGenMat μ ν)ᵀ * eta) α β = eta α ν * eta μ β - eta α μ * eta ν β := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzGenMat, eta, Matrix.diagonal_apply]; fin_cases α <;> fin_cases β <;> fin_cases μ <;> fin_cases ν <;> simp [etaDiag]
  have h2 : (eta * lorentzGenMat μ ν) α β = eta α μ * eta ν β - eta α ν * eta μ β := by
    simp only [Matrix.mul_apply, lorentzGenMat, eta, Matrix.diagonal_apply]; fin_cases α <;> fin_cases β <;> fin_cases μ <;> fin_cases ν <;> simp [etaDiag]
  simp only [Matrix.add_apply, Matrix.zero_apply, h1, h2]; ring
lemma lorentzGenMat_antisymm (μ ν : Fin 4) : lorentzGenMat ν μ = -lorentzGenMat μ ν := by ext α ρ; simp [lorentzGenMat]
lemma lorentzGenMat_mulVec_single (μ ν ρ : Fin 4) : lorentzGenMat μ ν *ᵥ Pi.single ρ (1 : ℝ) = eta ν ρ • Pi.single μ 1 - eta μ ρ • Pi.single ν 1 := by
  ext α; simp [lorentzGenMat, Matrix.mulVec_single, Pi.single_apply]
lemma lorentzGenMat_comm (μ ν ρ σ : Fin 4) :
    lorentzGenMat μ ν * lorentzGenMat ρ σ - lorentzGenMat ρ σ * lorentzGenMat μ ν =
      eta ν ρ • lorentzGenMat μ σ - eta μ ρ • lorentzGenMat ν σ - eta ν σ • lorentzGenMat μ ρ + eta μ σ • lorentzGenMat ν ρ := by
  ext α τ
  have hL (a b c d : Fin 4) : (lorentzGenMat a b * lorentzGenMat c d) α τ =
      (if α = a then eta b c * eta d τ - eta b d * eta c τ else 0) - (if α = b then eta a c * eta d τ - eta a d * eta c τ else 0) := by
    change ∑ k : Fin 4, ((if α = a then eta b k else 0) - (if α = b then eta a k else 0)) * ((if k = c then eta d τ else 0) - (if k = d then eta c τ else 0)) = _
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
  have heta (x y : Fin 4) : eta x y = eta y x := by rw [← etaInt_cast_real, ← etaInt_cast_real, etaInt_symm]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hL, lorentzGenMat, heta ρ ν, heta ρ μ, heta σ ν, heta σ μ]; split_ifs <;> ring

def lorentzGen (μ ν : Fin 4) : LorentzAlg := ⟨lorentzGenMat μ ν, lorentzGenMat_skew μ ν⟩
def poincareM (μ ν : Fin 4) : PoincareAlg := poincareEquivProd.symm (lorentzGen μ ν, 0)
def poincareP (μ : Fin 4) : PoincareAlg := poincareEquivProd.symm (0, Pi.single μ 1)
private lemma poincare_ext_blocks {X Y : PoincareAlg} (hL : block4Of5 X.1 = block4Of5 Y.1) (hT : transOf5 X.1 = transOf5 Y.1) : X = Y :=
  poincareEquivProd.injective (Prod.ext (Subtype.ext hL) hT)
private lemma block4Of5_bracket (X Y : PoincareAlg) : block4Of5 ⁅X, Y⁆.1 = block4Of5 X.1 * block4Of5 Y.1 - block4Of5 Y.1 * block4Of5 X.1 := by
  change block4Of5 (X.1 * Y.1) - block4Of5 (Y.1 * X.1) = _; rw [block4Of5_mul Y.2.2, block4Of5_mul X.2.2]
private lemma transOf5_bracket (X Y : PoincareAlg) : transOf5 ⁅X, Y⁆.1 = block4Of5 X.1 *ᵥ transOf5 Y.1 - block4Of5 Y.1 *ᵥ transOf5 X.1 := by
  change transOf5 (X.1 * Y.1) - transOf5 (Y.1 * X.1) = _; rw [transOf5_mul Y.2.2, transOf5_mul X.2.2]
private lemma block4Of5_M (μ ν : Fin 4) : block4Of5 (poincareM μ ν).1 = lorentzGenMat μ ν := by ext i j; simp [poincareM, poincareEquivProd, block4Of5, mkAffine5, lorentzGen, i.2, j.2]
private lemma transOf5_M (μ ν : Fin 4) : transOf5 (poincareM μ ν).1 = 0 := by ext i; simp [poincareM, poincareEquivProd, transOf5, mkAffine5, i.2]
private lemma block4Of5_P (μ : Fin 4) : block4Of5 (poincareP μ).1 = 0 := by ext i j; simp [poincareP, poincareEquivProd, block4Of5, mkAffine5, i.2, j.2]
private lemma transOf5_P (μ : Fin 4) : transOf5 (poincareP μ).1 = Pi.single μ 1 := by ext i; simp [poincareP, poincareEquivProd, transOf5, mkAffine5, i.2]
theorem poincareM_antisymm (μ ν : Fin 4) : poincareM ν μ = -poincareM μ ν :=
  poincare_ext_blocks (by change _ = -block4Of5 (poincareM μ ν).1; rw [block4Of5_M, block4Of5_M, lorentzGenMat_antisymm]) (by change _ = -transOf5 (poincareM μ ν).1; rw [transOf5_M, transOf5_M, neg_zero])
theorem poincare_bracket_PP (μ ν : Fin 4) : ⁅poincareP μ, poincareP ν⁆ = 0 :=
  poincare_ext_blocks (by change _ = 0; rw [block4Of5_bracket, block4Of5_P, block4Of5_P]; simp) (by change _ = 0; rw [transOf5_bracket, block4Of5_P, block4Of5_P]; simp)
theorem poincare_bracket_MP (μ ν ρ : Fin 4) : ⁅poincareM μ ν, poincareP ρ⁆ = eta ν ρ • poincareP μ - eta μ ρ • poincareP ν :=
  poincare_ext_blocks (by change _ = eta ν ρ • block4Of5 _ - eta μ ρ • block4Of5 _; rw [block4Of5_bracket, block4Of5_P, block4Of5_P, block4Of5_P]; simp)
    (by change _ = eta ν ρ • transOf5 _ - eta μ ρ • transOf5 _; rw [transOf5_bracket, block4Of5_M, block4Of5_P, transOf5_M, transOf5_P, transOf5_P, transOf5_P, lorentzGenMat_mulVec_single]; simp)
theorem poincare_bracket_MM (μ ν ρ σ : Fin 4) :
    ⁅poincareM μ ν, poincareM ρ σ⁆ = eta ν ρ • poincareM μ σ - eta μ ρ • poincareM ν σ - eta ν σ • poincareM μ ρ + eta μ σ • poincareM ν ρ :=
  poincare_ext_blocks
    (by change _ = eta ν ρ • block4Of5 _ - eta μ ρ • block4Of5 _ - eta ν σ • block4Of5 _ + eta μ σ • block4Of5 _
        rw [block4Of5_bracket, block4Of5_M, block4Of5_M, block4Of5_M, block4Of5_M, block4Of5_M, block4Of5_M]; exact lorentzGenMat_comm μ ν ρ σ)
    (by change _ = eta ν ρ • transOf5 _ - eta μ ρ • transOf5 _ - eta ν σ • transOf5 _ + eta μ σ • transOf5 _
        rw [transOf5_bracket, transOf5_M, transOf5_M, transOf5_M, transOf5_M, transOf5_M, transOf5_M]; simp)

/-- Canonical projection `iso(1, 3) →ₗ⁅ℝ⁆ so(1, 3)`, 4D abelian ideal `translationIdeal`, and quotient isomorphism. -/
def poincareToLorentz : PoincareAlg →ₗ⁅ℝ⁆ LorentzAlg :=
  ⟨⟨⟨fun X => ⟨block4Of5 X.1, X.2.1⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun {X Y} => Subtype.ext (block4Of5_bracket X Y)⟩
def translationIdeal : LieIdeal ℝ PoincareAlg := poincareToLorentz.ker
theorem poincareToLorentz_surjective : Function.Surjective poincareToLorentz := fun L =>
  ⟨poincareEquivProd.symm (L, 0), Subtype.ext (by change block4Of5 (mkAffine5 L.1 0) = L.1; ext i j; simp [block4Of5, mkAffine5, i.2, j.2])⟩
def poincareQuotLorentzEquiv : (PoincareAlg ⧸ translationIdeal) ≃ₗ⁅ℝ⁆ LorentzAlg :=
  (poincareToLorentz.quotKerEquivRange).trans
    ((LieEquiv.ofEq _ _ (by ext L; exact ⟨fun _ => trivial, fun _ => poincareToLorentz_surjective L⟩)).trans LieSubalgebra.topEquiv)
theorem finrank_translationIdeal : Module.finrank ℝ translationIdeal = 4 := by
  let e : translationIdeal ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    ⟨⟨⟨fun X => transOf5 X.1.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
     fun a => ⟨poincareEquivProd.symm (0, a), Subtype.ext (by change block4Of5 (mkAffine5 0 a) = 0; ext i j; simp [block4Of5, mkAffine5, i.2, j.2])⟩,
     fun ⟨X, hX⟩ => Subtype.ext (poincare_ext_blocks
       (by have h0 : block4Of5 X.1 = 0 := congr_arg Subtype.val hX; change block4Of5 (mkAffine5 0 _) = block4Of5 X.1; rw [h0]; ext i j; simp [block4Of5, mkAffine5, i.2, j.2])
       (by change transOf5 (mkAffine5 0 (transOf5 X.1)) = transOf5 X.1; ext i; simp [transOf5, mkAffine5, i.2])),
     fun a => by change transOf5 (mkAffine5 0 a) = a; ext i; simp [transOf5, mkAffine5, i.2]⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]
theorem translationIdeal_abelian (X Y : translationIdeal) : ⁅X, Y⁆ = 0 := by
  have hX : block4Of5 X.1.1 = 0 := congr_arg Subtype.val X.2; have hY : block4Of5 Y.1.1 = 0 := congr_arg Subtype.val Y.2
  exact Subtype.ext (poincare_ext_blocks (by change block4Of5 ⁅X.1, Y.1⁆.1 = 0; rw [block4Of5_bracket, hX, hY]; simp) (by change transOf5 ⁅X.1, Y.1⁆.1 = 0; rw [transOf5_bracket, hX, hY]; simp))
theorem poincareAlg_not_semisimple : ¬ LieAlgebra.IsSemisimple ℝ PoincareAlg := fun h => by
  have : LieAlgebra.IsSemisimple ℝ PoincareAlg := h; have : LieAlgebra.HasTrivialRadical ℝ PoincareAlg := inferInstance
  have hbot := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℝ PoincareAlg).mp inferInstance translationIdeal ⟨translationIdeal_abelian⟩
  have hmem : poincareP 0 ∈ translationIdeal := Subtype.ext (block4Of5_P 0); rw [hbot, LieSubmodule.mem_bot] at hmem
  have h0 := congr_fun (congr_arg (fun X : PoincareAlg => transOf5 X.1) hmem) 0; rw [transOf5_P] at h0; simp [transOf5] at h0
theorem lorentzAlg_nonabelian : ¬ IsLieAbelian LorentzAlg := fun h => by
  have h0 : (⁅lorentzGen 2 3, lorentzGen 3 1⁆ : LorentzAlg).1 = 0 := congr_arg Subtype.val (h.trivial _ _)
  have h1 : (⁅lorentzGen 2 3, lorentzGen 3 1⁆ : LorentzAlg).1 = lorentzGenMat 1 2 := by
    change lorentzGenMat 2 3 * lorentzGenMat 3 1 - lorentzGenMat 3 1 * lorentzGenMat 2 3 = _; rw [lorentzGenMat_comm]; simp [eta, etaDiag, lorentzGenMat_antisymm 1 2]
  have hval := congr_fun (congr_fun (h1.symm.trans h0) 1) 2; simp [lorentzGenMat, eta, etaDiag] at hval

def poincareR1 : PoincareAlg := poincareM 2 3
def poincareR2 : PoincareAlg := poincareM 3 1
def poincareR3 : PoincareAlg := poincareM 1 2
def poincareK1 : PoincareAlg := poincareM 1 0
def poincareK2 : PoincareAlg := poincareM 2 0
def poincareK3 : PoincareAlg := poincareM 3 0
def poincareT1 : PoincareAlg := poincareR1 + poincareK2
def poincareT2 : PoincareAlg := poincareR2 - poincareK1
theorem poincare_so3_and_iso2_brackets :
    (⁅poincareR1, poincareR2⁆ = poincareR3 ∧ ⁅poincareR2, poincareR3⁆ = poincareR1 ∧ ⁅poincareR3, poincareR1⁆ = poincareR2) ∧
    (⁅poincareT1, poincareT2⁆ = 0 ∧ ⁅poincareR3, poincareT1⁆ = poincareT2 ∧ ⁅poincareR3, poincareT2⁆ = -poincareT1) := by
  have h13 := poincareM_antisymm 3 1; have h21 := poincareM_antisymm 1 2; have h32 := poincareM_antisymm 2 3; have h01 := poincareM_antisymm 1 0
  refine ⟨⟨by simp [poincareR1, poincareR2, poincareR3, poincare_bracket_MM, eta, etaDiag, h21],
    by simp [poincareR1, poincareR2, poincareR3, poincare_bracket_MM, eta, etaDiag, h32],
    by simp [poincareR1, poincareR2, poincareR3, poincare_bracket_MM, eta, etaDiag, h13]⟩,
    ⟨by simp only [poincareT1, poincareT2, poincareR1, poincareR2, poincareK1, poincareK2, add_lie, lie_sub, poincare_bracket_MM, eta, etaDiag, Matrix.diagonal_apply]; simp [h21, h01],
     by simp only [poincareT1, poincareT2, poincareR1, poincareR2, poincareR3, poincareK1, poincareK2, lie_add, poincare_bracket_MM, eta, etaDiag, Matrix.diagonal_apply]; simp [h13]; abel,
     by simp only [poincareT1, poincareT2, poincareR1, poincareR2, poincareR3, poincareK1, poincareK2, lie_sub, poincare_bracket_MM, eta, etaDiag, Matrix.diagonal_apply]; simp; abel⟩⟩

/-! ### Section 2: Levi-Civita Symbol & Pauli–Lubanski Operator Algebra -/

def lc4 (a b c d : Fin 4) : ℤ :=
  let s (x y : Fin 4) : ℤ := if x.1 < y.1 then 1 else if y.1 < x.1 then -1 else 0
  s a b * s a c * s a d * s b c * s b d * s c d
lemma lc4_0123 : lc4 0 1 2 3 = 1 := by decide
private lemma lc4_swaps (a b c d : Fin 4) : lc4 a c b d = -lc4 a b c d ∧ lc4 a b d c = -lc4 a b c d ∧ lc4 a d c b = -lc4 a b c d ∧ lc4 d b c a = -lc4 a b c d := by revert a b c d; decide
lemma lc4_schouten (a b μ ν τ σ : Fin 4) :
    etaInt a μ * lc4 b ν τ σ + etaInt a ν * lc4 μ b τ σ + etaInt a τ * lc4 μ ν b σ + etaInt a σ * lc4 μ ν τ b = etaInt a b * lc4 μ ν τ σ := by revert a b μ ν τ σ; decide
/-- Any associative-algebra representation of the 4D Poincaré Lie algebra over a field `K`. -/
structure PoincareRep (K A : Type*) [Field K] [CharZero K] [Ring A] [Algebra K A] where
  M : Fin 4 → Fin 4 → A
  P : Fin 4 → A
  M_antisymm : ∀ μ ν, M ν μ = -M μ ν
  comm_PP : ∀ μ ν, P μ * P ν - P ν * P μ = 0
  comm_MP : ∀ μ ν ρ, M μ ν * P ρ - P ρ * M μ ν = (etaInt ν ρ : K) • P μ - (etaInt μ ρ : K) • P ν
  comm_MM : ∀ μ ν ρ σ, M μ ν * M ρ σ - M ρ σ * M μ ν = (etaInt ν ρ : K) • M μ σ - (etaInt μ ρ : K) • M ν σ - (etaInt ν σ : K) • M μ ρ + (etaInt μ σ : K) • M ν ρ
/-- Non-vacuity witness: the faithful `5 × 5` affine matrix embedding realizes `PoincareRep`. -/
def poincareMat5Rep : PoincareRep ℝ (Matrix (Fin 5) (Fin 5) ℝ) where
  M μ ν := (poincareM μ ν).1
  P μ := (poincareP μ).1
  M_antisymm μ ν := congr_arg Subtype.val (poincareM_antisymm μ ν)
  comm_PP μ ν := congr_arg Subtype.val (poincare_bracket_PP μ ν)
  comm_MP μ ν ρ := by rw [etaInt_cast_real, etaInt_cast_real]; exact congr_arg Subtype.val (poincare_bracket_MP μ ν ρ)
  comm_MM μ ν ρ σ := by rw [etaInt_cast_real, etaInt_cast_real, etaInt_cast_real, etaInt_cast_real]; exact congr_arg Subtype.val (poincare_bracket_MM μ ν ρ σ)

private lemma comm_sum {A ι : Type*} [Ring A] [Fintype ι] (x : A) (f : ι → A) : x * (∑ i : ι, f i) - (∑ i : ι, f i) * x = ∑ i : ι, (x * f i - f i * x) := by rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
private lemma sum_comm_r {A ι : Type*} [Ring A] [Fintype ι] (f : ι → A) (x : A) : (∑ i : ι, f i) * x - x * (∑ i : ι, f i) = ∑ i : ι, (f i * x - x * f i) := by rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
private lemma comm_smul {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (x : A) (c : K) (y : A) : x * (c • y) - (c • y) * x = c • (x * y - y * x) := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
private lemma smul_comm_r {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (c : K) (y x : A) : (c • y) * x - x * (c • y) = c • (y * x - x * y) := by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
private lemma sum_if_pull {A ι : Type*} [AddCommMonoid A] [Fintype ι] (p : Prop) [Decidable p] (f : ι → A) : (∑ i : ι, if p then f i else 0) = if p then ∑ i : ι, f i else 0 := by by_cases hp : p <;> simp [hp]
private lemma sum_antisymm_zero {K A ι : Type*} [Field K] [CharZero K] [AddCommGroup A] [Module K A] [Fintype ι] {c : ι → ι → K} {f : ι → ι → A}
    (hc : ∀ i j, c j i = -c i j) (hf : ∀ i j, f j i = f i j) : ∑ i : ι, ∑ j : ι, c i j • f i j = 0 := by
  have hswap : ∑ i : ι, ∑ j : ι, c i j • f i j = -∑ i : ι, ∑ j : ι, c i j • f i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [← neg_smul, hc i j, neg_neg, hf i j]
  have h2 : (2 : K) • ∑ i : ι, ∑ j : ι, c i j • f i j = 0 := by
    rw [two_smul]; conv_lhs => arg 1; rw [hswap]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
private lemma etaSign_etaInt_mul {K : Type*} [CommRing K] (x y z : Fin 4) : ((etaSign y * etaSign z : ℤ) : K) * (etaInt x y : K) = if x = y then (etaSign z : K) else 0 := by
  by_cases h : x = y
  · subst h; simp only [etaInt, ↓reduceIte]; push_cast; rw [mul_comm (etaSign x : K) (etaSign z : K), mul_assoc, ← Int.cast_mul, etaSign_sq, Int.cast_one, mul_one]
  · simp [etaInt, h]

namespace PoincareRep
variable {K A : Type*} [Field K] [CharZero K] [Ring A] [Algebra K A] (ρ : PoincareRep K A)
def MUp (ν τ : Fin 4) : A := ((etaSign ν * etaSign τ : ℤ) : K) • ρ.M ν τ
def PUp (σ : Fin 4) : A := (etaSign σ : K) • ρ.P σ
def W (μ : Fin 4) : A := (2 : K)⁻¹ • ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.MUp ν τ * ρ.PUp σ)
def WUp (μ : Fin 4) : A := (etaSign μ : K) • ρ.W μ
def P2 : A := ∑ μ : Fin 4, (etaSign μ : K) • (ρ.P μ * ρ.P μ)
def W2 : A := ∑ μ : Fin 4, (etaSign μ : K) • (ρ.W μ * ρ.W μ)
lemma P_comm (μ ν : Fin 4) : ρ.P μ * ρ.P ν = ρ.P ν * ρ.P μ := sub_eq_zero.mp (ρ.comm_PP μ ν)
lemma PUp_comm (μ ν : Fin 4) : ρ.PUp μ * ρ.PUp ν = ρ.PUp ν * ρ.PUp μ := by simp only [PUp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm, ρ.P_comm]
private lemma comm_P_MUp (α ν τ : Fin 4) : ρ.P α * ρ.MUp ν τ - ρ.MUp ν τ * ρ.P α = (if α = ν then ρ.PUp τ else 0) - (if α = τ then ρ.PUp ν else 0) := by
  have h1 : ρ.P α * ρ.M ν τ - ρ.M ν τ * ρ.P α = (etaInt α ν : K) • ρ.P τ - (etaInt α τ : K) • ρ.P ν := by
    have h := congr_arg Neg.neg (ρ.comm_MP ν τ α); simp only [neg_sub, etaInt_symm α ν, etaInt_symm α τ] at h; exact h
  rw [MUp, comm_smul, h1, smul_sub, smul_smul, smul_smul, etaSign_etaInt_mul α ν τ, mul_comm (etaSign ν), etaSign_etaInt_mul α τ ν]; simp [PUp, ite_smul]

/-- **Translation Invariance:** `[P_α, W_μ] = 0`. -/
theorem comm_PW (α μ : Fin 4) : ρ.P α * ρ.W μ - ρ.W μ * ρ.P α = 0 := by
  have hcomm (ν τ σ : Fin 4) : ρ.P α * (ρ.MUp ν τ * ρ.PUp σ) - (ρ.MUp ν τ * ρ.PUp σ) * ρ.P α = (ρ.P α * ρ.MUp ν τ - ρ.MUp ν τ * ρ.P α) * ρ.PUp σ := by
    rw [sub_mul, ← mul_assoc, mul_assoc (ρ.MUp ν τ), show ρ.PUp σ * ρ.P α = ρ.P α * ρ.PUp σ by simp only [PUp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ρ.P_comm], ← mul_assoc]
  rw [W, comm_smul]; simp only [comm_sum, comm_smul, hcomm, comm_P_MUp, sub_mul, ite_mul, zero_mul, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib]
  have hA : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (if α = ν then (lc4 μ ν τ σ : K) • (ρ.PUp τ * ρ.PUp σ) else 0) = 0 := by
    simp only [sum_if_pull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact sum_antisymm_zero (fun τ σ => by rw [(lc4_swaps _ _ _ _).2.1]; simp) (fun τ σ => ρ.PUp_comm σ τ)
  have hB : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (if α = τ then (lc4 μ ν τ σ : K) • (ρ.PUp ν * ρ.PUp σ) else 0) = 0 := by
    rw [Finset.sum_comm]; simp only [sum_if_pull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; exact sum_antisymm_zero (fun ν σ => by rw [(lc4_swaps _ _ _ _).2.2.1]; simp) (fun ν σ => ρ.PUp_comm σ ν)
  rw [hA, hB, sub_self]
lemma W_eq_PUp_MUp (μ : Fin 4) : ρ.W μ = (2 : K)⁻¹ • ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.PUp σ * ρ.MUp ν τ) := by
  have hdiff : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.PUp σ * ρ.MUp ν τ - ρ.MUp ν τ * ρ.PUp σ) = 0 := by
    have hstep (ν τ σ : Fin 4) : ρ.PUp σ * ρ.MUp ν τ - ρ.MUp ν τ * ρ.PUp σ = (etaInt σ ν : K) • ρ.PUp τ - (etaInt σ τ : K) • ρ.PUp ν := by
      rw [PUp, smul_comm_r, comm_P_MUp, smul_sub, smul_ite, smul_ite, smul_zero]; congr 1 <;> (split_ifs with h <;> simp [etaInt, h])
    simp only [hstep, smul_sub, smul_smul, Finset.sum_sub_distrib]
    have h1 : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((lc4 μ ν τ σ : K) * (etaInt σ ν : K)) • ρ.PUp τ = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun _ _ => sum_antisymm_zero (fun ν σ => by rw [(lc4_swaps _ _ _ _).2.2.1, etaInt_symm]; simp) (fun _ _ => rfl)
    have h2 : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((lc4 μ ν τ σ : K) * (etaInt σ τ : K)) • ρ.PUp ν = 0 :=
      Finset.sum_eq_zero fun _ _ => sum_antisymm_zero (fun τ σ => by rw [(lc4_swaps _ _ _ _).2.1, etaInt_symm]; simp) (fun _ _ => rfl)
    rw [h1, h2, sub_self]
  rw [W]; congr 1; simp only [smul_sub, Finset.sum_sub_distrib] at hdiff; exact (sub_eq_zero.mp hdiff).symm
/-- **Exact Transversality:** `P · W = ∑ μ, P^μ W_μ = 0`. -/
theorem transversality : ∑ μ : Fin 4, ρ.PUp μ * ρ.W μ = 0 := by
  simp_rw [ρ.W_eq_PUp_MUp, Algebra.mul_smul_comm, ← Finset.smul_sum, Finset.mul_sum, Algebra.mul_smul_comm, ← mul_assoc]
  rw [show (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.PUp μ * ρ.PUp σ * ρ.MUp ν τ)) =
      ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.PUp μ * ρ.PUp σ * ρ.MUp ν τ) by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  simp [fun ν τ : Fin 4 => show ∑ μ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.PUp μ * ρ.PUp σ * ρ.MUp ν τ) = 0 from sum_antisymm_zero (fun μ σ => by rw [(lc4_swaps _ _ _ _).2.2.2]; simp) (fun μ σ => by rw [ρ.PUp_comm])]
theorem transversality_eta : ∑ μ : Fin 4, (etaSign μ : K) • (ρ.P μ * ρ.W μ) = 0 := by simpa [PUp, Algebra.smul_mul_assoc] using ρ.transversality

private lemma comm_M_PUp (α β σ : Fin 4) :
    ρ.M α β * ρ.PUp σ - ρ.PUp σ * ρ.M α β = ∑ lam : Fin 4, ((if β = σ then (etaInt α lam : K) else 0) - (if α = σ then (etaInt β lam : K) else 0)) • ρ.PUp lam := by
  have hsum (x : Fin 4) : ∑ lam : Fin 4, (etaInt x lam : K) • ρ.PUp lam = ρ.P x := by
    rw [Finset.sum_eq_single x (fun lam _ h => by simp [etaInt, Ne.symm h]) (by simp)]; simp only [etaInt, ↓reduceIte, PUp, smul_smul, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_smul]
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, sum_if_pull, hsum]; rw [PUp, comm_smul, ρ.comm_MP, smul_sub, smul_smul, smul_smul]
  congr 1 <;> (split_ifs with h <;> first | (subst h; simp only [etaInt, ↓reduceIte, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_smul]) | simp [etaInt, h])
private lemma comm_M_MUp (α β ν τ : Fin 4) :
    ρ.M α β * ρ.MUp ν τ - ρ.MUp ν τ * ρ.M α β =
      ∑ lam : Fin 4, (((if β = ν then (etaInt α lam : K) else 0) - (if α = ν then (etaInt β lam : K) else 0)) • ρ.MUp lam τ +
        ((if β = τ then (etaInt α lam : K) else 0) - (if α = τ then (etaInt β lam : K) else 0)) • ρ.MUp ν lam) := by
  have h1 (x y : Fin 4) : ∑ lam : Fin 4, (etaInt x lam : K) • ρ.MUp lam y = (etaSign y : K) • ρ.M x y := by
    rw [Finset.sum_eq_single x (fun lam _ h => by simp [etaInt, Ne.symm h]) (by simp)]; simp only [etaInt, ↓reduceIte, MUp, smul_smul]; congr 1; push_cast; rw [mul_left_comm, ← mul_assoc, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_mul]
  have h2 (x y : Fin 4) : ∑ lam : Fin 4, (etaInt x lam : K) • ρ.MUp y lam = (etaSign y : K) • ρ.M y x := by
    rw [Finset.sum_eq_single x (fun lam _ h => by simp [etaInt, Ne.symm h]) (by simp)]; simp only [etaInt, ↓reduceIte, MUp, smul_smul]; congr 1; push_cast; rw [mul_comm (etaSign y : K), ← mul_assoc, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_mul]
  simp only [Finset.sum_add_distrib, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, sum_if_pull, h1, h2]
  rw [MUp, comm_smul, ρ.comm_MM, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    etaSign_etaInt_mul β ν τ, etaSign_etaInt_mul α ν τ, mul_comm (etaSign ν) (etaSign τ), etaSign_etaInt_mul β τ ν, etaSign_etaInt_mul α τ ν, ρ.M_antisymm ν α, ρ.M_antisymm ν β]
  simp only [ite_smul, zero_smul, smul_neg]; split_ifs <;> abel

/-- **Lorentz Vector Covariance of `W_μ`:** `[M_{αβ}, W_μ] = η_{βμ} W_α - η_{αμ} W_β`. -/
theorem comm_MW (α β μ : Fin 4) : ρ.M α β * ρ.W μ - ρ.W μ * ρ.M α β = (etaInt β μ : K) • ρ.W α - (etaInt α μ : K) • ρ.W β := by
  have hleib (ν τ σ : Fin 4) : ρ.M α β * (ρ.MUp ν τ * ρ.PUp σ) - (ρ.MUp ν τ * ρ.PUp σ) * ρ.M α β =
      (ρ.M α β * ρ.MUp ν τ - ρ.MUp ν τ * ρ.M α β) * ρ.PUp σ + ρ.MUp ν τ * (ρ.M α β * ρ.PUp σ - ρ.PUp σ * ρ.M α β) := by noncomm_ring
  rw [W, comm_smul]; simp only [comm_sum, comm_smul, hleib, comm_M_MUp, comm_M_PUp]; simp only [Finset.sum_mul, Finset.mul_sum, add_mul]
  have hreidx (a b : Fin 4) :
      ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (∑ lam : Fin 4, (((if b = ν then (etaInt a lam : K) else 0) • ρ.MUp lam τ) * ρ.PUp σ + ((if b = τ then (etaInt a lam : K) else 0) • ρ.MUp ν lam) * ρ.PUp σ) +
        ∑ lam : Fin 4, ρ.MUp ν τ * ((if b = σ then (etaInt a lam : K) else 0) • ρ.PUp lam)) =
      ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((etaInt a b : K) * (lc4 μ ν τ σ : K) - (etaInt a μ : K) * (lc4 b ν τ σ : K)) • (ρ.MUp ν τ * ρ.PUp σ) := by
    have hS1 : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • ∑ lam : Fin 4, ((if b = ν then (etaInt a lam : K) else 0) • ρ.MUp lam τ) * ρ.PUp σ =
        ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((etaInt a ν : K) * (lc4 μ b τ σ : K)) • (ρ.MUp ν τ * ρ.PUp σ) := by
      simp only [ite_smul, zero_smul, ite_mul, zero_mul, sum_if_pull, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum, Algebra.smul_mul_assoc, smul_smul]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have hS2 : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • ∑ lam : Fin 4, ((if b = τ then (etaInt a lam : K) else 0) • ρ.MUp ν lam) * ρ.PUp σ =
        ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((etaInt a τ : K) * (lc4 μ ν b σ : K)) • (ρ.MUp ν τ * ρ.PUp σ) := by
      refine Finset.sum_congr rfl fun _ _ => ?_; simp only [ite_smul, zero_smul, ite_mul, zero_mul, sum_if_pull, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum, Algebra.smul_mul_assoc, smul_smul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    have hS3 : ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • ∑ lam : Fin 4, ρ.MUp ν τ * ((if b = σ then (etaInt a lam : K) else 0) • ρ.PUp lam) =
        ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, ((etaInt a σ : K) * (lc4 μ ν τ b : K)) • (ρ.MUp ν τ * ρ.PUp σ) := by
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; simp only [ite_smul, zero_smul, mul_ite, mul_zero, sum_if_pull, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.smul_sum, Algebra.mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    simp only [Finset.sum_add_distrib, smul_add]; rw [hS1, hS2, hS3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_; simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [← add_smul]; refine Finset.sum_congr rfl fun σ _ => ?_; congr 1
    have hsc : ((etaInt a μ * lc4 b ν τ σ + etaInt a ν * lc4 μ b τ σ + etaInt a τ * lc4 μ ν b σ + etaInt a σ * lc4 μ ν τ b : ℤ) : K) = ((etaInt a b * lc4 μ ν τ σ : ℤ) : K) := by rw [lc4_schouten]
    push_cast at hsc; linear_combination hsc
  have hsplit (ν τ σ : Fin 4) :
      (lc4 μ ν τ σ : K) • (∑ lam : Fin 4, ((((if β = ν then (etaInt α lam : K) else 0) - (if α = ν then (etaInt β lam : K) else 0)) • ρ.MUp lam τ) * ρ.PUp σ + (((if β = τ then (etaInt α lam : K) else 0) - (if α = τ then (etaInt β lam : K) else 0)) • ρ.MUp ν lam) * ρ.PUp σ) +
        ∑ lam : Fin 4, ρ.MUp ν τ * (((if β = σ then (etaInt α lam : K) else 0) - (if α = σ then (etaInt β lam : K) else 0)) • ρ.PUp lam)) =
      (lc4 μ ν τ σ : K) • (∑ lam : Fin 4, (((if β = ν then (etaInt α lam : K) else 0) • ρ.MUp lam τ) * ρ.PUp σ + ((if β = τ then (etaInt α lam : K) else 0) • ρ.MUp ν lam) * ρ.PUp σ) + ∑ lam : Fin 4, ρ.MUp ν τ * ((if β = σ then (etaInt α lam : K) else 0) • ρ.PUp lam)) -
      (lc4 μ ν τ σ : K) • (∑ lam : Fin 4, (((if α = ν then (etaInt β lam : K) else 0) • ρ.MUp lam τ) * ρ.PUp σ + ((if α = τ then (etaInt β lam : K) else 0) • ρ.MUp ν lam) * ρ.PUp σ) + ∑ lam : Fin 4, ρ.MUp ν τ * ((if α = σ then (etaInt β lam : K) else 0) • ρ.PUp lam)) := by
    simp only [sub_smul, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add, smul_sub]; abel
  simp_rw [hsplit, Finset.sum_sub_distrib]; rw [hreidx α β, hreidx β α, W, W]
  simp only [sub_smul, Finset.sum_sub_distrib, etaInt_symm β α, ← smul_smul, ← Finset.smul_sum, smul_sub, smul_comm (2 : K)⁻¹]; abel

/-- **Pauli–Lubanski Commutation Relation:** `[W_μ, W_ν] = -∑_{τ,σ} ε_{μντσ} W^τ P^σ`. -/
theorem comm_WW (μ ν : Fin 4) : ρ.W μ * ρ.W ν - ρ.W ν * ρ.W μ = -∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.WUp τ * ρ.PUp σ) := by
  have hPW (σ : Fin 4) : ρ.PUp σ * ρ.W ν = ρ.W ν * ρ.PUp σ := by simp only [PUp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_eq_zero.mp (ρ.comm_PW σ ν)]
  have hcomm (α β σ : Fin 4) : (ρ.MUp α β * ρ.PUp σ) * ρ.W ν - ρ.W ν * (ρ.MUp α β * ρ.PUp σ) = ((if ν = β then ρ.WUp α else 0) - (if ν = α then ρ.WUp β else 0)) * ρ.PUp σ := by
    rw [show (ρ.MUp α β * ρ.PUp σ) * ρ.W ν - ρ.W ν * (ρ.MUp α β * ρ.PUp σ) = (ρ.MUp α β * ρ.W ν - ρ.W ν * ρ.MUp α β) * ρ.PUp σ by rw [sub_mul, mul_assoc (ρ.MUp α β), hPW σ, ← mul_assoc, ← mul_assoc]]
    congr 1; rw [MUp, smul_comm_r, ρ.comm_MW, smul_sub, smul_smul, smul_smul, etaInt_symm ν β, etaInt_symm ν α, mul_comm (etaSign α) (etaSign β), etaSign_etaInt_mul ν β α, mul_comm (etaSign β) (etaSign α), etaSign_etaInt_mul ν α β]; simp [WUp, ite_smul]
  conv_lhs => rw [W]
  rw [smul_comm_r]; simp only [sum_comm_r, smul_comm_r, hcomm, sub_mul, ite_mul, zero_mul, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib]
  have h1 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, (if ν = β then (lc4 μ α β σ : K) • (ρ.WUp α * ρ.PUp σ) else 0) = -∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.WUp τ * ρ.PUp σ) := by
    simp only [sum_if_pull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [(lc4_swaps _ _ _ _).1]; simp
  have h2 : ∑ α : Fin 4, ∑ β : Fin 4, ∑ σ : Fin 4, (if ν = α then (lc4 μ α β σ : K) • (ρ.WUp β * ρ.PUp σ) else 0) = ∑ τ : Fin 4, ∑ σ : Fin 4, (lc4 μ ν τ σ : K) • (ρ.WUp τ * ρ.PUp σ) := by
    simp only [sum_if_pull, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1, h2]; module
private lemma comm_M_sq_of_vec (V : Fin 4 → A) (hV : ∀ α β μ, ρ.M α β * V μ - V μ * ρ.M α β = (etaInt β μ : K) • V α - (etaInt α μ : K) • V β) (α β : Fin 4) :
    ρ.M α β * (∑ μ : Fin 4, (etaSign μ : K) • (V μ * V μ)) - (∑ μ : Fin 4, (etaSign μ : K) • (V μ * V μ)) * ρ.M α β = 0 := by
  have hterm (μ : Fin 4) : ρ.M α β * (V μ * V μ) - (V μ * V μ) * ρ.M α β = (etaInt β μ : K) • (V α * V μ + V μ * V α) - (etaInt α μ : K) • (V β * V μ + V μ * V β) := by
    rw [show ρ.M α β * (V μ * V μ) - (V μ * V μ) * ρ.M α β = (ρ.M α β * V μ - V μ * ρ.M α β) * V μ + V μ * (ρ.M α β * V μ - V μ * ρ.M α β) by noncomm_ring, hV α β μ]; simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add]; abel
  rw [comm_sum]; simp only [comm_smul, hterm, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have hs (x y : Fin 4) : ∑ μ : Fin 4, ((etaSign μ : K) * (etaInt x μ : K)) • (V y * V μ + V μ * V y) = V y * V x + V x * V y := by
    rw [Finset.sum_eq_single x (fun μ _ h => by simp [etaInt, h.symm]) (by simp)]; simp only [etaInt, ↓reduceIte, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_smul]
  rw [hs β α, hs α β, add_comm (V α * V β), sub_self]
/-- **Casimir Centrality:** Both `P²` and `W²` commute with all Poincaré generators `P_α` and `M_{αβ}`. -/
theorem casimir_central (α β : Fin 4) :
    (ρ.P α * ρ.P2 - ρ.P2 * ρ.P α = 0) ∧ (ρ.M α β * ρ.P2 - ρ.P2 * ρ.M α β = 0) ∧
    (ρ.P α * ρ.W2 - ρ.W2 * ρ.P α = 0) ∧ (ρ.M α β * ρ.W2 - ρ.W2 * ρ.M α β = 0) := by
  have hP_sq (V : Fin 4 → A) (hPV : ∀ μ, ρ.P α * V μ = V μ * ρ.P α) : ρ.P α * (∑ μ : Fin 4, (etaSign μ : K) • (V μ * V μ)) - (∑ μ : Fin 4, (etaSign μ : K) • (V μ * V μ)) * ρ.P α = 0 := by
    rw [comm_sum]; exact Finset.sum_eq_zero fun μ _ => by rw [comm_smul, ← mul_assoc, hPV μ, mul_assoc, hPV μ, ← mul_assoc, sub_self, smul_zero]
  exact ⟨hP_sq ρ.P (fun μ => ρ.P_comm α μ), ρ.comm_M_sq_of_vec ρ.P ρ.comm_MP α β, hP_sq ρ.W (fun μ => sub_eq_zero.mp (ρ.comm_PW α μ)), ρ.comm_M_sq_of_vec ρ.W ρ.comm_MW α β⟩
end PoincareRep

/-! ### Section 3: Fixed-Momentum Evaluation & Massive Rest-Frame Casimir `W² = -m² s(s + 1)` -/

def plCovAt {A : Type*} [Ring A] [Algebra ℂ A] (Mphys : Fin 4 → Fin 4 → A) (p : Momentum) (μ : Fin 4) : A :=
  (2 : ℂ)⁻¹ • ∑ ν : Fin 4, ∑ τ : Fin 4, ∑ σ : Fin 4, (((lc4 μ ν τ σ * (etaSign ν * etaSign τ) : ℤ) : ℂ) * (p σ : ℂ)) • Mphys ν τ
def plContraAt {A : Type*} [Ring A] [Algebra ℂ A] (Mphys : Fin 4 → Fin 4 → A) (p : Momentum) (μ : Fin 4) : A := (etaSign μ : ℂ) • plCovAt Mphys p μ
def plSqAt {A : Type*} [Ring A] [Algebra ℂ A] (Mphys : Fin 4 → Fin 4 → A) (p : Momentum) : A := ∑ μ : Fin 4, (etaSign μ : ℂ) • (plCovAt Mphys p μ * plCovAt Mphys p μ)
/-- **Momentum-Eigenstate Reduction:** On `P^σ v = p^σ v`, `i W_μ` and `-W²` reduce to `plCovAt` / `plSqAt`. -/
theorem poincareRep_eigenstate_reduction {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : PoincareRep ℂ (Module.End ℂ V)) (p : Momentum) (v : V) (hv : ∀ σ, ρ.PUp σ v = (p σ : ℂ) • v) :
    (∀ μ, (I • ρ.W μ) v = plCovAt (fun a b => I • ρ.M a b) p μ v) ∧ (-ρ.W2) v = plSqAt (fun a b => I • ρ.M a b) p v := by
  have hW (w : V) (hw : ∀ σ, ρ.PUp σ w = (p σ : ℂ) • w) (μ : Fin 4) : (I • ρ.W μ) w = plCovAt (fun a b => I • ρ.M a b) p μ w := by
    simp only [PoincareRep.W, PoincareRep.MUp, plCovAt, LinearMap.smul_apply, LinearMap.sum_apply, Module.End.mul_apply, hw, map_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; push_cast; ring
  refine ⟨hW v hv, ?_⟩
  have hW_eig (μ σ : Fin 4) : ρ.PUp σ ((I • ρ.W μ) v) = (p σ : ℂ) • ((I • ρ.W μ) v) := by
    have hcomm : ρ.PUp σ * (I • ρ.W μ) = (I • ρ.W μ) * ρ.PUp σ := by simp only [PoincareRep.PUp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sub_eq_zero.mp (ρ.comm_PW σ μ), smul_comm I]
    rw [show ρ.PUp σ ((I • ρ.W μ) v) = (I • ρ.W μ) (ρ.PUp σ v) from congr_arg (fun f : Module.End ℂ V => f v) hcomm, hv σ, map_smul]
  have hsq (μ : Fin 4) : -((ρ.W μ * ρ.W μ) v) = (plCovAt (fun a b => I • ρ.M a b) p μ * plCovAt (fun a b => I • ρ.M a b) p μ) v := by
    rw [← show (I • ρ.W μ) ((I • ρ.W μ) v) = -((ρ.W μ * ρ.W μ) v) by simp only [LinearMap.smul_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul, Module.End.mul_apply], hW _ (hW_eig μ) μ, hW v hv μ]; rfl
  simp only [PoincareRep.W2, plSqAt, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_neg_distrib, ← smul_neg, hsq]
lemma plCovAt_components {A : Type*} [Ring A] [Algebra ℂ A] {Mphys : Fin 4 → Fin 4 → A} (hA : ∀ μ ν, Mphys ν μ = -Mphys μ ν) (p : Momentum) :
    plCovAt Mphys p 0 = (p 1 : ℂ) • Mphys 2 3 + (p 2 : ℂ) • Mphys 3 1 + (p 3 : ℂ) • Mphys 1 2 ∧
    plCovAt Mphys p 1 = -(p 0 : ℂ) • Mphys 2 3 + (p 2 : ℂ) • Mphys 3 0 - (p 3 : ℂ) • Mphys 2 0 ∧
    plCovAt Mphys p 2 = -(p 0 : ℂ) • Mphys 3 1 + (p 3 : ℂ) • Mphys 1 0 - (p 1 : ℂ) • Mphys 3 0 ∧
    plCovAt Mphys p 3 = -(p 0 : ℂ) • Mphys 1 2 + (p 1 : ℂ) • Mphys 2 0 - (p 2 : ℂ) • Mphys 1 0 := by
  have h01 := hA 1 0; have h02 := hA 2 0; have h03 := hA 3 0; have h13 := hA 3 1; have h21 := hA 1 2; have h32 := hA 2 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [plCovAt, Fin.sum_univ_four, lc4, etaSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl, h01, h02, h03, h13, h21, h32]; norm_num; module)
theorem pl_massive_rest_frame {A : Type*} [Ring A] [Algebra ℂ A] {Mphys : Fin 4 → Fin 4 → A} (hA : ∀ μ ν, Mphys ν μ = -Mphys μ ν) (m : ℝ) :
    plContraAt Mphys (massiveRep m) 0 = 0 ∧ plContraAt Mphys (massiveRep m) 1 = (m : ℂ) • Mphys 2 3 ∧
    plContraAt Mphys (massiveRep m) 2 = (m : ℂ) • Mphys 3 1 ∧ plContraAt Mphys (massiveRep m) 3 = (m : ℂ) • Mphys 1 2 ∧
    plSqAt Mphys (massiveRep m) = -((m : ℂ) ^ 2) • (Mphys 2 3 * Mphys 2 3 + Mphys 3 1 * Mphys 3 1 + Mphys 1 2 * Mphys 1 2) := by
  obtain ⟨h0, h1, h2, h3⟩ := plCovAt_components hA (massiveRep m)
  have hm : massiveRep m 0 = m ∧ massiveRep m 1 = 0 ∧ massiveRep m 2 = 0 ∧ massiveRep m 3 = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp only [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, Complex.ofReal_zero, zero_smul, add_zero, sub_zero] at h0 h1 h2 h3
  refine ⟨by simp [plContraAt, etaSign, h0], by simp [plContraAt, etaSign, h1], by simp [plContraAt, etaSign, h2], by simp [plContraAt, etaSign, h3], ?_⟩
  simp only [plSqAt, Fin.sum_univ_four, etaSign_vals, h0, h1, h2, h3, zero_mul, neg_smul, neg_mul, mul_neg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, sq, smul_add, Int.cast_one, Int.cast_neg]; module
def spinLorentzPhys (n : ℕ) : Fin 4 → Fin 4 → Module.End ℂ (SpinRep n)
  | 0, 1 => -(I • spinJ1 n) | 1, 0 => I • spinJ1 n | 0, 2 => -(I • spinJ2 n) | 2, 0 => I • spinJ2 n | 0, 3 => -(I • spinJ3 n) | 3, 0 => I • spinJ3 n
  | 2, 3 => spinJ1 n | 3, 2 => -spinJ1 n | 3, 1 => spinJ2 n | 1, 3 => -spinJ2 n | 1, 2 => spinJ3 n | 2, 1 => -spinJ3 n | _, _ => 0
lemma spinLorentzPhys_antisymm (n : ℕ) (μ ν : Fin 4) : spinLorentzPhys n ν μ = -spinLorentzPhys n μ ν := by fin_cases μ <;> fin_cases ν <;> simp [spinLorentzPhys]
theorem plContraAt_spinLorentzPhys_eq (n : ℕ) (m : ℝ) : plContraAt (spinLorentzPhys n) (massiveRep m) = massivePauliLubanski n m := by
  obtain ⟨h0, h1, h2, h3, _⟩ := pl_massive_rest_frame (spinLorentzPhys_antisymm n) m
  ext μ c k; match μ with | 0 => simp [h0, massivePauliLubanski] | 1 => simp [h1, spinLorentzPhys, massivePauliLubanski] | 2 => simp [h2, spinLorentzPhys, massivePauliLubanski] | 3 => simp [h3, spinLorentzPhys, massivePauliLubanski]
/-- **Massive Rest-Frame Casimir Theorem:** `W² = -m² s(s + 1) · id` (`s = n / 2`). -/
theorem massive_casimir_spinRep (n : ℕ) (m : ℝ) :
    plSqAt (spinLorentzPhys n) (massiveRep m) = -(((m : ℂ) ^ 2) * ((n : ℂ) / 2) * ((n : ℂ) / 2 + 1)) • LinearMap.id ∧
    plSqAt (spinLorentzPhys n) (massiveRep m) = -(((m : ℂ) ^ 2) * (suCasimir 2 (su2Weight n) : ℂ)) • LinearMap.id := by
  have hsq := (pl_massive_rest_frame (spinLorentzPhys_antisymm n) m).2.2.2.2; simp only [spinLorentzPhys] at hsq
  exact ⟨by rw [hsq, spin_casimir, smul_smul]; congr 1; ring, by rw [hsq, (su2_spinRep_casimir_and_witten_bridge n).1, smul_smul]; congr 1; ring⟩
theorem massive_casimir_spin_checks (m : ℝ) :
    plSqAt (spinLorentzPhys 0) (massiveRep m) = 0 ∧ plSqAt (spinLorentzPhys 1) (massiveRep m) = -((3 / 4 : ℂ) * (m : ℂ) ^ 2) • LinearMap.id ∧
    plSqAt (spinLorentzPhys 2) (massiveRep m) = -((2 : ℂ) * (m : ℂ) ^ 2) • LinearMap.id :=
  ⟨by rw [(massive_casimir_spinRep 0 m).1]; simp, by rw [(massive_casimir_spinRep 1 m).1]; congr 1; norm_num; ring, by rw [(massive_casimir_spinRep 2 m).1]; congr 1; norm_num; ring⟩

/-! ### Section 4: Massless Helicity Theorem & Chiral Weyl Spinor Bridge -/

theorem massless_P2_zero (E : ℝ) : minkNormSq (E • masslessRep) = 0 := by simp [minkNormSq_eq, masslessRep]
theorem pl_massless_frame {A : Type*} [Ring A] [Algebra ℂ A] {Mphys : Fin 4 → Fin 4 → A} (hA : ∀ μ ν, Mphys ν μ = -Mphys μ ν) (E : ℝ) :
    plContraAt Mphys (E • masslessRep) 0 = (E : ℂ) • Mphys 1 2 ∧ plContraAt Mphys (E • masslessRep) 1 = (E : ℂ) • (Mphys 2 3 + Mphys 2 0) ∧
    plContraAt Mphys (E • masslessRep) 2 = (E : ℂ) • (Mphys 3 1 - Mphys 1 0) ∧ plContraAt Mphys (E • masslessRep) 3 = (E : ℂ) • Mphys 1 2 := by
  obtain ⟨h0, h1, h2, h3⟩ := plCovAt_components hA (E • masslessRep)
  have hp : (E • masslessRep) 0 = E ∧ (E • masslessRep) 1 = 0 ∧ (E • masslessRep) 2 = 0 ∧ (E • masslessRep) 3 = E := by simp [Pi.smul_apply, masslessRep_vals]
  simp only [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, Complex.ofReal_zero, zero_smul, zero_add, add_zero, sub_zero] at h0 h1 h2 h3
  refine ⟨by simp [plContraAt, etaSign_vals, h0], by simp [plContraAt, etaSign_vals, h1]; module, by simp [plContraAt, etaSign_vals, h2]; module, by simp [plContraAt, etaSign_vals, h3]⟩

/-- **Massless Discrete-Helicity Theorem:** When `T₁ = J₁ + K₂ = 0`, `T₂ = J₂ - K₁ = 0`, `J₃ v = h v`, we get `W^μ v = h p^μ v` and `W² v = 0`. -/
theorem massless_discrete_helicity {V : Type*} [AddCommGroup V] [Module ℂ V] {Mphys : Fin 4 → Fin 4 → Module.End ℂ V}
    (hA : ∀ μ ν, Mphys ν μ = -Mphys μ ν) (E : ℝ) (h : ℂ) (v : V) (hT1 : (Mphys 2 3 + Mphys 2 0) v = 0)
    (hT2 : (Mphys 3 1 - Mphys 1 0) v = 0) (hJ3 : Mphys 1 2 v = h • v) :
    (∀ μ : Fin 4, plContraAt Mphys (E • masslessRep) μ v = (h * ((E • masslessRep) μ : ℂ)) • v) ∧ plSqAt Mphys (E • masslessRep) v = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := pl_massless_frame hA E
  have hcol : ∀ μ : Fin 4, plContraAt Mphys (E • masslessRep) μ v = (h * ((E • masslessRep) μ : ℂ)) • v
    | 0 => by rw [h0, LinearMap.smul_apply, hJ3, smul_smul]; simp [masslessRep_vals, mul_comm]
    | 1 => by rw [h1, LinearMap.smul_apply, hT1]; simp [masslessRep_vals]
    | 2 => by rw [h2, LinearMap.smul_apply, hT2]; simp [masslessRep_vals]
    | 3 => by rw [h3, LinearMap.smul_apply, hJ3, smul_smul]; simp [masslessRep_vals, mul_comm]
  refine ⟨hcol, ?_⟩
  have hcov (μ : Fin 4) : plCovAt Mphys (E • masslessRep) μ v = ((etaSign μ : ℂ) * (h * ((E • masslessRep) μ : ℂ))) • v := by
    rw [show plCovAt Mphys (E • masslessRep) μ = (etaSign μ : ℂ) • plContraAt Mphys (E • masslessRep) μ by simp only [plContraAt, smul_smul, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_smul], LinearMap.smul_apply, hcol μ, smul_smul]
  rw [plSqAt, LinearMap.sum_apply, Fin.sum_univ_four]
  simp only [LinearMap.smul_apply, Module.End.mul_apply, hcov, map_smul, smul_smul, etaSign_vals, Pi.smul_apply, smul_eq_mul, masslessRep_vals, mul_one, mul_zero, Complex.ofReal_zero, Int.cast_one, Int.cast_neg]; module

def diracM (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := (1 / 4 : ℂ) • (diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ)
def diracMPhys (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := I • diracM μ ν
def diracSlashed (p : Momentum) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ : Fin 4, (p μ : ℂ) • diracGamma μ
def weylUpperM (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • (pauliSigma μ * pauliSigmaBar ν - pauliSigma ν * pauliSigmaBar μ)
def weylLowerM (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 4 : ℂ) • (pauliSigmaBar μ * pauliSigma ν - pauliSigmaBar ν * pauliSigma μ)
def weylUpperMPhys (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := I • weylUpperM μ ν
def weylLowerMPhys (μ ν : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := I • weylLowerM μ ν
lemma diracM_antisymm (μ ν : Fin 4) : diracM ν μ = -diracM μ ν := by simp only [diracM, ← smul_neg, neg_sub]
lemma diracMPhys_antisymm (μ ν : Fin 4) : diracMPhys ν μ = -diracMPhys μ ν := by rw [diracMPhys, diracMPhys, diracM_antisymm, smul_neg]
lemma weylUpperMPhys_antisymm (μ ν : Fin 4) : weylUpperMPhys ν μ = -weylUpperMPhys μ ν := by simp only [weylUpperMPhys, weylUpperM, ← smul_neg, neg_sub]
lemma weylLowerMPhys_antisymm (μ ν : Fin 4) : weylLowerMPhys ν μ = -weylLowerMPhys μ ν := by simp only [weylLowerMPhys, weylLowerM, ← smul_neg, neg_sub]
theorem diracM_eq_block4 (μ ν : Fin 4) : diracM μ ν = block4 (weylUpperM μ ν) 0 0 (weylLowerM μ ν) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracM, weylUpperM, weylLowerM, diracGamma, block4, Matrix.mul_apply]
private lemma diracMPhys_eq_block4 (μ ν : Fin 4) : diracMPhys μ ν = block4 (weylUpperMPhys μ ν) 0 0 (weylLowerMPhys μ ν) := by
  rw [diracMPhys, diracM_eq_block4]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4, weylUpperMPhys, weylLowerMPhys]
theorem diracM_comm_gamma5 (μ ν : Fin 4) : diracM μ ν * gamma5 = gamma5 * diracM μ ν := by
  rw [diracM_eq_block4, gamma5_eq_block4]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four]

theorem diracM_comm_gamma (μ ν ρ : Fin 4) :
    diracM μ ν * diracGamma ρ - diracGamma ρ * diracM μ ν = (eta ν ρ : ℂ) • diracGamma μ - (eta μ ρ : ℂ) • diracGamma ν := by
  have hpair (a b : Fin 4) : diracGamma a * diracGamma b * diracGamma ρ - diracGamma ρ * (diracGamma a * diracGamma b) = (2 * eta b ρ : ℂ) • diracGamma a - (2 * eta a ρ : ℂ) • diracGamma b := by
    calc _ = diracGamma a * (diracGamma b * diracGamma ρ) - (diracGamma ρ * diracGamma a) * diracGamma b := by simp [Matrix.mul_assoc]
      _ = diracGamma a * ((2 * eta b ρ : ℂ) • 1 - diracGamma ρ * diracGamma b) - ((2 * eta a ρ : ℂ) • 1 - diracGamma a * diracGamma ρ) * diracGamma b := by rw [eq_sub_of_add_eq (dirac_clifford_relation b ρ), eq_sub_of_add_eq' (dirac_clifford_relation a ρ)]
      _ = _ := by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp only [diracM, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rw [show (diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ) * diracGamma ρ - diracGamma ρ * (diracGamma μ * diracGamma ν - diracGamma ν * diracGamma μ) = (4 * eta ν ρ : ℂ) • diracGamma μ - (4 * eta μ ρ : ℂ) • diracGamma ν by
    calc _ = (diracGamma μ * diracGamma ν * diracGamma ρ - diracGamma ρ * (diracGamma μ * diracGamma ν)) - (diracGamma ν * diracGamma μ * diracGamma ρ - diracGamma ρ * (diracGamma ν * diracGamma μ)) := by noncomm_ring
      _ = _ := by rw [hpair μ ν, hpair ν μ]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring, smul_sub, smul_smul, smul_smul]; congr 2 <;> ring

theorem diracM_comm (μ ν ρ σ : Fin 4) :
    diracM μ ν * diracM ρ σ - diracM ρ σ * diracM μ ν = (eta ν ρ : ℂ) • diracM μ σ - (eta μ ρ : ℂ) • diracM ν σ - (eta ν σ : ℂ) • diracM μ ρ + (eta μ σ : ℂ) • diracM ν ρ := by
  have hleib (a b : Fin 4) : diracM μ ν * (diracGamma a * diracGamma b) - (diracGamma a * diracGamma b) * diracM μ ν =
      (diracM μ ν * diracGamma a - diracGamma a * diracM μ ν) * diracGamma b + diracGamma a * (diracM μ ν * diracGamma b - diracGamma b * diracM μ ν) := by noncomm_ring
  calc diracM μ ν * diracM ρ σ - diracM ρ σ * diracM μ ν
      = (1 / 4 : ℂ) • ((diracM μ ν * (diracGamma ρ * diracGamma σ) - (diracGamma ρ * diracGamma σ) * diracM μ ν) - (diracM μ ν * (diracGamma σ * diracGamma ρ) - (diracGamma σ * diracGamma ρ) * diracM μ ν)) := by simp only [diracM, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]; congr 1; noncomm_ring
    _ = (1 / 4 : ℂ) • ((eta ν ρ : ℂ) • (diracGamma μ * diracGamma σ - diracGamma σ * diracGamma μ) - (eta μ ρ : ℂ) • (diracGamma ν * diracGamma σ - diracGamma σ * diracGamma ν) - (eta ν σ : ℂ) • (diracGamma μ * diracGamma ρ - diracGamma ρ * diracGamma μ) + (eta μ σ : ℂ) • (diracGamma ν * diracGamma ρ - diracGamma ρ * diracGamma ν)) := by
        congr 1; rw [hleib ρ σ, hleib σ ρ, diracM_comm_gamma μ ν ρ, diracM_comm_gamma μ ν σ]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    _ = _ := by rw [smul_add, smul_sub, smul_sub, smul_comm (1 / 4 : ℂ), smul_comm (1 / 4 : ℂ), smul_comm (1 / 4 : ℂ), smul_comm (1 / 4 : ℂ)]; rfl

private lemma weyl_phys_mats :
    (weylUpperMPhys 2 3 = (1 / 2 : ℂ) • pauliSigma 1 ∧ weylUpperMPhys 3 1 = (1 / 2 : ℂ) • pauliSigma 2 ∧ weylUpperMPhys 1 2 = (1 / 2 : ℂ) • pauliSigma 3 ∧
     weylUpperMPhys 2 3 + weylUpperMPhys 2 0 = !![(0 : ℂ), 1; 0, 0] ∧ weylUpperMPhys 3 1 - weylUpperMPhys 1 0 = !![(0 : ℂ), -I; 0, 0]) ∧
    (weylLowerMPhys 2 3 = (1 / 2 : ℂ) • pauliSigma 1 ∧ weylLowerMPhys 3 1 = (1 / 2 : ℂ) • pauliSigma 2 ∧ weylLowerMPhys 1 2 = (1 / 2 : ℂ) • pauliSigma 3 ∧
     weylLowerMPhys 2 3 + weylLowerMPhys 2 0 = !![(0 : ℂ), 0; 1, 0] ∧ weylLowerMPhys 3 1 - weylLowerMPhys 1 0 = !![(0 : ℂ), 0; I, 0]) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> (simp [weylUpperMPhys, weylLowerMPhys, weylUpperM, weylLowerM, pauliSigma, pauliSigmaBar, etaDiag]; try (ring_nf; try simp only [Complex.I_sq]; ring)))
private lemma massless_discrete_helicity_mat {n : ℕ} {M : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ ν, M ν μ = -M μ ν) (E : ℝ) (h : ℂ) (u : Fin n → ℂ)
    (hT1 : (M 2 3 + M 2 0) *ᵥ u = 0) (hT2 : (M 3 1 - M 1 0) *ᵥ u = 0) (hJ3 : M 1 2 *ᵥ u = h • u) :
    (∀ μ : Fin 4, plContraAt M (E • masslessRep) μ *ᵥ u = (h * ((E • masslessRep) μ : ℂ)) • u) ∧ plSqAt M (E • masslessRep) *ᵥ u = 0 := by
  have hcovL (μ : Fin 4) : plCovAt (fun a b => Matrix.toLin' (M a b)) (E • masslessRep) μ = Matrix.toLin' (plCovAt M (E • masslessRep) μ) := by simp [plCovAt, map_sum, map_smul]
  have hres := massless_discrete_helicity (Mphys := fun a b => Matrix.toLin' (M a b)) (fun μ ν => by rw [hA μ ν, map_neg]) E h u (by simpa [LinearMap.add_apply, Matrix.toLin'_apply, Matrix.add_mulVec] using hT1) (by simpa [LinearMap.sub_apply, Matrix.toLin'_apply, Matrix.sub_mulVec] using hT2) (by simpa [Matrix.toLin'_apply] using hJ3)
  exact ⟨fun μ => by simpa [plContraAt, hcovL, Matrix.toLin'_apply, Matrix.smul_mulVec] using hres.1 μ, by simpa [plSqAt, hcovL, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, map_sum, map_smul, Matrix.toLin'_apply, Matrix.sum_mulVec, Matrix.smul_mulVec] using hres.2⟩
/-- **Chiral Weyl Spinor Massless Helicity Theorem:** At `p = (E, 0, 0, E)`, left and right 2-component Weyl spinors satisfy `J₃ = ±1/2`, `T₁ = T₂ = 0`, `W^μ = ±(1/2) p^μ`, `W² = 0`. -/
theorem weyl_massless_helicity (E : ℝ) :
    let uL : Fin 2 → ℂ := ![1, 0]; let uR : Fin 2 → ℂ := ![0, 1]
    (weylUpperMPhys 1 2 *ᵥ uL = (1 / 2 : ℂ) • uL ∧ (weylUpperMPhys 2 3 + weylUpperMPhys 2 0) *ᵥ uL = 0 ∧ (weylUpperMPhys 3 1 - weylUpperMPhys 1 0) *ᵥ uL = 0 ∧
      (∀ μ, plContraAt weylUpperMPhys (E • masslessRep) μ *ᵥ uL = ((1 / 2 : ℂ) * ((E • masslessRep) μ : ℂ)) • uL) ∧ plSqAt weylUpperMPhys (E • masslessRep) *ᵥ uL = 0) ∧
    (weylLowerMPhys 1 2 *ᵥ uR = (-(1 / 2 : ℂ)) • uR ∧ (weylLowerMPhys 2 3 + weylLowerMPhys 2 0) *ᵥ uR = 0 ∧ (weylLowerMPhys 3 1 - weylLowerMPhys 1 0) *ᵥ uR = 0 ∧
      (∀ μ, plContraAt weylLowerMPhys (E • masslessRep) μ *ᵥ uR = ((-(1 / 2 : ℂ)) * ((E • masslessRep) μ : ℂ)) • uR) ∧ plSqAt weylLowerMPhys (E • masslessRep) *ᵥ uR = 0) := by
  intro uL uR; obtain ⟨⟨_, _, hU12, hUT1, hUT2⟩, ⟨_, _, hL12, hLT1, hLT2⟩⟩ := weyl_phys_mats
  have hU : weylUpperMPhys 1 2 *ᵥ uL = (1 / 2 : ℂ) • uL ∧ (weylUpperMPhys 2 3 + weylUpperMPhys 2 0) *ᵥ uL = 0 ∧ (weylUpperMPhys 3 1 - weylUpperMPhys 1 0) *ᵥ uL = 0 := by
    rw [hU12, hUT1, hUT2]; refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [uL, pauliSigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hL : weylLowerMPhys 1 2 *ᵥ uR = (-(1 / 2 : ℂ)) • uR ∧ (weylLowerMPhys 2 3 + weylLowerMPhys 2 0) *ᵥ uR = 0 ∧ (weylLowerMPhys 3 1 - weylLowerMPhys 1 0) *ᵥ uR = 0 := by
    rw [hL12, hLT1, hLT2]; refine ⟨?_, ?_, ?_⟩ <;> (ext i; fin_cases i <;> simp [uR, pauliSigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  obtain ⟨hUc, hUs⟩ := massless_discrete_helicity_mat weylUpperMPhys_antisymm E (1 / 2) uL hU.2.1 hU.2.2 hU.1
  obtain ⟨hLc, hLs⟩ := massless_discrete_helicity_mat weylLowerMPhys_antisymm E (-(1 / 2)) uR hL.2.1 hL.2.2 hL.1
  exact ⟨⟨hU.1, hU.2.1, hU.2.2, hUc, hUs⟩, ⟨hL.1, hL.2.1, hL.2.2, hLc, hLs⟩⟩
/-- **Massless Dirac Bispinor Chirality–Helicity Identity:** Every solution `(p^μ γ^μ) ψ = 0` at `p = (E, 0, 0, E)` (`E ≠ 0`) satisfies `W^μ ψ = -(1/2) p^μ (γ⁵ ψ)` and `W² ψ = 0`. -/
theorem dirac_massless_helicity (E : ℝ) (hE : E ≠ 0) (ψ : Fin 4 → ℂ) (hψ : diracSlashed (E • masslessRep) *ᵥ ψ = 0) :
    (∀ μ : Fin 4, plContraAt diracMPhys (E • masslessRep) μ *ᵥ ψ = (-(1 / 2 : ℂ) * ((E • masslessRep) μ : ℂ)) • (gamma5 *ᵥ ψ)) ∧ plSqAt diracMPhys (E • masslessRep) *ᵥ ψ = 0 := by
  obtain ⟨⟨_, _, hU3, hUT1, hUT2⟩, ⟨_, _, hL3, hLT1, hLT2⟩⟩ := weyl_phys_mats
  have hJ3 : diracMPhys 1 2 = block4 ((1 / 2 : ℂ) • pauliSigma 3) 0 0 ((1 / 2 : ℂ) • pauliSigma 3) := by rw [diracMPhys_eq_block4, hU3, hL3]
  have hT1 : diracMPhys 2 3 + diracMPhys 2 0 = block4 !![(0 : ℂ), 1; 0, 0] 0 0 !![(0 : ℂ), 0; 1, 0] := by rw [diracMPhys_eq_block4, diracMPhys_eq_block4, ← hUT1, ← hLT1]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  have hT2 : diracMPhys 3 1 - diracMPhys 1 0 = block4 !![(0 : ℂ), -I; 0, 0] 0 0 !![(0 : ℂ), 0; I, 0] := by rw [diracMPhys_eq_block4, diracMPhys_eq_block4, ← hUT2, ← hLT2]; ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  have hE' : 2 * (E : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hE)
  have hψ12 : ψ 1 = 0 ∧ ψ 2 = 0 := by
    have h3 := congr_fun hψ 3; have h0 := congr_fun hψ 0
    simp only [diracSlashed, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, masslessRep_vals, mul_one, mul_zero, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, zero_smul, add_zero,
      diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h3 h0
    exact ⟨(mul_eq_zero.mp (show (2 * (E : ℂ)) * ψ 1 = 0 by linear_combination h3)).resolve_left hE', (mul_eq_zero.mp (show (2 * (E : ℂ)) * ψ 2 = 0 by linear_combination h0)).resolve_left hE'⟩
  have hpl := pl_massless_frame diracMPhys_antisymm E
  have hcol : ∀ μ : Fin 4, plContraAt diracMPhys (E • masslessRep) μ *ᵥ ψ = (-(1 / 2 : ℂ) * ((E • masslessRep) μ : ℂ)) • (gamma5 *ᵥ ψ)
    | 0 => by rw [hpl.1, hJ3, gamma5_eq_block4]; ext i; fin_cases i <;> (simp [block4, pauliSigma, masslessRep_vals, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hψ12.1, hψ12.2]; try exact Or.inl (mul_comm _ _))
    | 1 => by rw [hpl.2.1, hT1]; ext i; fin_cases i <;> simp [block4, masslessRep_vals, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hψ12.1, hψ12.2]
    | 2 => by rw [hpl.2.2.1, hT2]; ext i; fin_cases i <;> simp [block4, masslessRep_vals, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hψ12.1, hψ12.2]
    | 3 => by rw [hpl.2.2.2, hJ3, gamma5_eq_block4]; ext i; fin_cases i <;> (simp [block4, pauliSigma, masslessRep_vals, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hψ12.1, hψ12.2]; try exact Or.inl (mul_comm _ _))
  refine ⟨hcol, ?_⟩
  have hcov (μ : Fin 4) : plCovAt diracMPhys (E • masslessRep) μ *ᵥ ψ = ((etaSign μ : ℂ) * (-(1 / 2 : ℂ) * ((E • masslessRep) μ : ℂ))) • (gamma5 *ᵥ ψ) := by
    rw [show plCovAt diracMPhys (E • masslessRep) μ = (etaSign μ : ℂ) • plContraAt diracMPhys (E • masslessRep) μ by simp only [plContraAt, smul_smul, ← Int.cast_mul, etaSign_sq, Int.cast_one, one_smul], Matrix.smul_mulVec, hcol μ, smul_smul]
  have hcov_g5 (μ : Fin 4) : plCovAt diracMPhys (E • masslessRep) μ *ᵥ (gamma5 *ᵥ ψ) = ((etaSign μ : ℂ) * (-(1 / 2 : ℂ) * ((E • masslessRep) μ : ℂ))) • ψ := by
    have hcomm : plCovAt diracMPhys (E • masslessRep) μ * gamma5 = gamma5 * plCovAt diracMPhys (E • masslessRep) μ := by
      simp only [plCovAt, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Matrix.smul_mul, Matrix.mul_smul, diracMPhys, diracM_comm_gamma5]
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hcov μ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, gamma5_sq, Matrix.one_mulVec]
  rw [plSqAt, Matrix.sum_mulVec, Fin.sum_univ_four]
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hcov, Matrix.mulVec_smul, hcov_g5, smul_smul, etaSign_vals, Pi.smul_apply, smul_eq_mul, masslessRep_vals, mul_one, mul_zero, Complex.ofReal_zero, Int.cast_one, Int.cast_neg]; module
/-- **Massive Dirac Bispinor Spin-1/2 Casimir:** At rest `p = (m, 0, 0, 0)`, `W² = -(3/4) m² I₄`. -/
theorem dirac_massive_spin_half (m : ℝ) : plSqAt diracMPhys (massiveRep m) = -((3 / 4 : ℂ) * (m : ℂ) ^ 2) • 1 := by
  obtain ⟨⟨hU1, hU2, hU3, _, _⟩, ⟨hL1, hL2, hL3, _, _⟩⟩ := weyl_phys_mats
  have hbmul (A B : Matrix (Fin 2) (Fin 2) ℂ) : block4 A 0 0 A * block4 B 0 0 B = block4 (A * B) 0 0 (A * B) := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hσ : pauliSigma 1 * pauliSigma 1 = 1 ∧ pauliSigma 2 * pauliSigma 2 = 1 ∧ pauliSigma 3 * pauliSigma 3 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pauliSigma, Matrix.mul_apply, Fin.sum_univ_two])
  have hhalf (s : Matrix (Fin 2) (Fin 2) ℂ) (hs : s * s = 1) : ((1 / 2 : ℂ) • s) * ((1 / 2 : ℂ) • s) = (1 / 4 : ℂ) • 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]; norm_num
  have hbd (c : ℂ) : block4 (c • 1) 0 0 (c • 1) = c • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [block4]
  rw [(pl_massive_rest_frame diracMPhys_antisymm m).2.2.2.2, diracMPhys_eq_block4 2 3, diracMPhys_eq_block4 3 1, diracMPhys_eq_block4 1 2, hU1, hL1, hU2, hL2, hU3, hL3,
    hbmul, hbmul, hbmul, hhalf _ hσ.1, hhalf _ hσ.2.1, hhalf _ hσ.2.2, hbd, ← add_smul, ← add_smul, smul_smul]; congr 1; ring

end
end EverythingIsALie.Spacetime.Symmetries