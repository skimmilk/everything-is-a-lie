/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Parameters.Parameter
import EverythingIsALie.Parameters.ParameterBridge
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Certified Complex Automatic Differentiation (`JetC`) and `13 × 13` Rational Jacobian Rank for `SO(10)`

Provides the certified first-order complex jet (`JetC`) and computable exact rational
Gauss–Jordan right-inversion (`gaussInvQ`) used to prove `params so10Complex10And126Obs13 = 13`
(`predictions = 0`) on the `13` charged-fermion mass and CKM weak-basis invariants (`Obs 13`)
for general complex `10_H + 126̄_H` `SO(10)` without hand-typing any Jacobian entries.
-/

open MeasureTheory Set Matrix
open scoped Matrix
open EverythingIsALie.Parameters

namespace EverythingIsALie.Occam.FlavorGUTAndLEPOccam

/-- Exact `13` polynomial weak-basis invariants of `(M_u, M_d, M_e)` (9 charged-fermion mass
invariants `Tr(H_f^k)` + 3 CKM modulus invariants `Tr(H_u H_d), Tr(H_u² H_d), Tr(H_u H_d²)` +
Jarlskog CP-violation invariant `Im Tr(H_u² H_d² H_u H_d)` where `H_f = M_f† M_f`). -/
def weakBasisObs13OfMatrices (Mu Md Me : Matrix (Fin 3) (Fin 3) ℂ) : Obs 13 :=
  let Hu := Muᴴ * Mu; let Hd := Mdᴴ * Md; let He := Meᴴ * Me
  let Hu2 := Hu * Hu; let Hd2 := Hd * Hd; let He2 := He * He
  ![(Matrix.trace Hu).re, (Matrix.trace Hu2).re, (Matrix.trace (Hu2 * Hu)).re,
    (Matrix.trace Hd).re, (Matrix.trace Hd2).re, (Matrix.trace (Hd2 * Hd)).re,
    (Matrix.trace He).re, (Matrix.trace He2).re, (Matrix.trace (He2 * He)).re,
    (Matrix.trace (Hu * Hd)).re, (Matrix.trace (Hu2 * Hd)).re, (Matrix.trace (Hu * Hd2)).re,
    (Matrix.trace (Hu2 * Hd2 * Hu * Hd)).im]

/-- General complex `10_H + 126̄_H` `SO(10)` forward map (`18` real physical parameters:
diagonal real `H` `[3]`, complex symmetric `F` `[12]`, `r₁ ∈ ℝ` `[1]`, `r₂ ∈ ℂ` `[2]`) to `Obs 13`. -/
def so10Complex10And126Obs13 (x : Fin 18 → ℝ) : Obs 13 :=
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    !![(x 0 : ℂ), 0, 0; 0, (x 1 : ℂ), 0; 0, 0, (x 2 : ℂ)]
  let F : Matrix (Fin 3) (Fin 3) ℂ :=
    !![⟨x 3, x 4⟩, ⟨x 5, x 6⟩, ⟨x 7, x 8⟩;
       ⟨x 5, x 6⟩, ⟨x 9, x 10⟩, ⟨x 11, x 12⟩;
       ⟨x 7, x 8⟩, ⟨x 11, x 12⟩, ⟨x 13, x 14⟩]
  let r1 : ℂ := (x 15 : ℂ)
  let r2 : ℂ := ⟨x 16, x 17⟩
  weakBasisObs13OfMatrices (r1 • H + r2 • F) (H + F) (H - (3 : ℂ) • F)

/-- Computable exact rational Gauss–Jordan inverse for any `n × n` matrix over `ℚ`. -/
def gaussRowElim (n : ℕ) (col : ℕ) (aug : List (List ℚ)) : List (List ℚ) :=
  let pivIdx := (List.range (n - col)).find? fun d =>
    ((aug.getD (col + d) []).getD col 0) != 0
  match pivIdx with
  | none => aug
  | some d =>
      let r := col + d
      let rowC := aug.getD col []
      let rowR := aug.getD r []
      let swapped := (aug.set col rowR).set r rowC
      let pivVal := rowR.getD col 0
      let normRow := rowR.map (· / pivVal)
      (List.range n).map fun i =>
        if i == col then normRow
        else
          let ri := swapped.getD i []
          let factor := ri.getD col 0
          List.zipWith (fun a b => a - factor * b) ri normRow

def gaussInvQ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  let aug0 : List (List ℚ) := (List.finRange n).map fun i =>
    ((List.finRange n).map fun j => A i j) ++
      ((List.finRange n).map fun j => if i == j then (1 : ℚ) else 0)
  let augF := (List.range n).foldl (fun acc c => gaussRowElim n c acc) aug0
  Matrix.of fun i j => (augF.getD i.1 []).getD (n + j.1) 0

/-- Exact rank lower bound from any rational right-inversion `J * R = 1`. -/
theorem rank_ge_of_right_inv_rat {n : ℕ} (J R : Matrix (Fin n) (Fin n) ℚ) (hJR : J * R = 1) :
    n ≤ Matrix.rank (J.map (Rat.cast : ℚ → ℝ)) := by
  have hMulR : J.map (Rat.cast : ℚ → ℝ) * R.map (Rat.cast : ℚ → ℝ) = 1 := by
    have h := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) hJR
    have h1 : (J * R).map (Rat.cast : ℚ → ℝ) = J.map (Rat.cast : ℚ → ℝ) * R.map (Rat.cast : ℚ → ℝ) := by
      ext i j; exact (Rat.castHom ℝ).map_matrix_mul J R i j
    have h2 : (1 : Matrix (Fin n) (Fin n) ℚ).map (Rat.cast : ℚ → ℝ) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, h2] at h; exact h
  calc n = (1 : Matrix (Fin n) (Fin n) ℝ).rank := by rw [Matrix.rank_one]; simp
    _ = (J.map (Rat.cast : ℚ → ℝ) * R.map (Rat.cast : ℚ → ℝ)).rank := by rw [hMulR]
    _ ≤ (J.map (Rat.cast : ℚ → ℝ)).rank := Matrix.rank_mul_le_left _ _

/-! ### Certified First-Order Complex Jets (`JetC`) at Sparse Integer Witness -/

private noncomputable def jetCLM (d : Fin 13 → ℚ × ℚ) : (Fin 13 → ℝ) →L[ℝ] ℂ :=
  ∑ k : Fin 13, ((⟨((d k).1 : ℝ), ((d k).2 : ℝ)⟩ : ℂ) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) k)))

private structure JetC (x₀ : Fin 13 → ℚ) where
  fn : (Fin 13 → ℝ) → ℂ
  v0 : ℚ × ℚ
  d0 : Fin 13 → ℚ × ℚ
  hval : fn (fun k => (x₀ k : ℝ)) = ⟨(v0.1 : ℝ), (v0.2 : ℝ)⟩
  hderiv : HasStrictFDerivAt fn (jetCLM d0) (fun k => (x₀ k : ℝ))

private def qMul (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
private def qAdd (a b : ℚ × ℚ) : ℚ × ℚ := (a.1 + b.1, a.2 + b.2)
private def qConj (a : ℚ × ℚ) : ℚ × ℚ := (a.1, -a.2)

private lemma mkC_qAdd (a b : ℚ × ℚ) :
    (⟨((qAdd a b).1 : ℝ), ((qAdd a b).2 : ℝ)⟩ : ℂ) = ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ + ⟨(b.1 : ℝ), (b.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [qAdd]
private lemma mkC_qMul (a b : ℚ × ℚ) :
    (⟨((qMul a b).1 : ℝ), ((qMul a b).2 : ℝ)⟩ : ℂ) = ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ * ⟨(b.1 : ℝ), (b.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [qMul]
private lemma mkC_qConj (a : ℚ × ℚ) :
    (⟨((qConj a).1 : ℝ), ((qConj a).2 : ℝ)⟩ : ℂ) = starRingEnd ℂ ⟨(a.1 : ℝ), (a.2 : ℝ)⟩ := by
  apply Complex.ext <;> simp [qConj]
private lemma jetCLM_apply (d : Fin 13 → ℚ × ℚ) (v : Fin 13 → ℝ) :
    jetCLM d v = ∑ k : Fin 13, (⟨((d k).1 : ℝ), ((d k).2 : ℝ)⟩ : ℂ) * (v k : ℂ) := by
  simp [jetCLM, smul_eq_mul]

private def JetC.const {x₀ : Fin 13 → ℚ} (r i : ℚ) : JetC x₀ where
  fn := fun _ => ⟨(r : ℝ), (i : ℝ)⟩
  v0 := (r, i); d0 := fun _ => (0, 0); hval := rfl
  hderiv := by
    have hz : jetCLM (fun _ => (0, 0)) = 0 := by
      ext v; rw [jetCLM_apply]; simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl]
    rw [hz]; exact hasStrictFDerivAt_const _ _

private def JetC.varRe {x₀ : Fin 13 → ℚ} (j : Fin 13) : JetC x₀ where
  fn := fun x => (x j : ℂ)
  v0 := (x₀ j, 0); d0 := fun k => if k = j then (1, 0) else (0, 0)
  hval := by apply Complex.ext <;> simp
  hderiv := by
    let pJ : (Fin 13 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 13 => ℝ) j
    have heq : jetCLM (fun k => if k = j then (1, 0) else (0, 0)) = Complex.ofRealCLM.comp pJ := by
      ext v; rw [jetCLM_apply]; rw [Finset.sum_eq_single j]
      · simp [pJ, show (⟨1, 0⟩ : ℂ) = 1 from rfl]
      · intro k _ hkj; simp [hkj, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [heq]; exact (Complex.ofRealCLM.comp pJ).hasStrictFDerivAt

private def JetC.add {x₀ : Fin 13 → ℚ} (a b : JetC x₀) : JetC x₀ where
  fn := fun x => a.fn x + b.fn x
  v0 := qAdd a.v0 b.v0; d0 := fun k => qAdd (a.d0 k) (b.d0 k)
  hval := by rw [a.hval, b.hval, mkC_qAdd]
  hderiv := by
    have heq : jetCLM (fun k => qAdd (a.d0 k) (b.d0 k)) = jetCLM a.d0 + jetCLM b.d0 := by
      ext v; simp [jetCLM_apply, mkC_qAdd, add_mul, Finset.sum_add_distrib]
    rw [heq]; exact a.hderiv.add b.hderiv

private def JetC.mul {x₀ : Fin 13 → ℚ} (a b : JetC x₀) : JetC x₀ where
  fn := fun x => a.fn x * b.fn x
  v0 := qMul a.v0 b.v0; d0 := fun k => qAdd (qMul a.v0 (b.d0 k)) (qMul b.v0 (a.d0 k))
  hval := by rw [a.hval, b.hval, mkC_qMul]
  hderiv := by
    have hmul := a.hderiv.mul b.hderiv
    have heq : jetCLM (fun k => qAdd (qMul a.v0 (b.d0 k)) (qMul b.v0 (a.d0 k))) =
        a.fn (fun k => (x₀ k : ℝ)) • jetCLM b.d0 + b.fn (fun k => (x₀ k : ℝ)) • jetCLM a.d0 := by
      rw [a.hval, b.hval]; ext v
      simp only [jetCLM_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
        mkC_qAdd, mkC_qMul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [heq]; exact hmul

private def JetC.varIm {x₀ : Fin 13 → ℚ} (j : Fin 13) : JetC x₀ :=
  (JetC.const 0 1).mul (JetC.varRe j)

private def JetC.conj {x₀ : Fin 13 → ℚ} (a : JetC x₀) : JetC x₀ where
  fn := fun x => starRingEnd ℂ (a.fn x)
  v0 := qConj a.v0; d0 := fun k => qConj (a.d0 k)
  hval := by rw [a.hval, mkC_qConj]
  hderiv := by
    have heq : jetCLM (fun k => qConj (a.d0 k)) =
        Complex.conjCLE.toContinuousLinearMap.comp (jetCLM a.d0) := by
      ext v
      simp only [jetCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, map_sum, map_mul, Complex.conj_ofReal, mkC_qConj]
    rw [heq]; exact Complex.conjCLE.toContinuousLinearMap.hasStrictFDerivAt.comp _ a.hderiv

private def jMatMul {x₀ : Fin 13 → ℚ} (A B : Matrix (Fin 3) (Fin 3) (JetC x₀)) :
    Matrix (Fin 3) (Fin 3) (JetC x₀) :=
  Matrix.of fun i j => ((A i 0).mul (B 0 j)).add (((A i 1).mul (B 1 j)).add ((A i 2).mul (B 2 j)))
private def jMatDag {x₀ : Fin 13 → ℚ} (A : Matrix (Fin 3) (Fin 3) (JetC x₀)) :
    Matrix (Fin 3) (Fin 3) (JetC x₀) := Matrix.of fun i j => (A j i).conj
private def jMatTrace {x₀ : Fin 13 → ℚ} (A : Matrix (Fin 3) (Fin 3) (JetC x₀)) : JetC x₀ :=
  (A 0 0).add ((A 1 1).add (A 2 2))
private def jMatAdd {x₀ : Fin 13 → ℚ} (A B : Matrix (Fin 3) (Fin 3) (JetC x₀)) :
    Matrix (Fin 3) (Fin 3) (JetC x₀) := Matrix.of fun i j => (A i j).add (B i j)
private def jMatSmul {x₀ : Fin 13 → ℚ} (c : JetC x₀) (A : Matrix (Fin 3) (Fin 3) (JetC x₀)) :
    Matrix (Fin 3) (Fin 3) (JetC x₀) := Matrix.of fun i j => c.mul (A i j)

private def so10Wit13 : Fin 13 → ℚ := ![0, 1, 2, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1]
private def so10Slice13 (p : Fin 13 → ℝ) : Fin 18 → ℝ :=
  ![p 0, p 1, p 2, p 3, p 4, p 5, p 6, 0, p 7, p 8, p 9, p 10, p 11, p 12, 0, 2, 1, 1]

private def so10Hj : Matrix (Fin 3) (Fin 3) (JetC so10Wit13) :=
  let z := JetC.const (x₀ := so10Wit13) 0 0
  !![JetC.varRe 0, z, z; z, JetC.varRe 1, z; z, z, JetC.varRe 2]
private def so10Fj : Matrix (Fin 3) (Fin 3) (JetC so10Wit13) :=
  let mk (a b : Fin 13) := (JetC.varRe (x₀ := so10Wit13) a).add (JetC.varIm b)
  !![mk 3 4, mk 5 6, JetC.varIm 7; mk 5 6, mk 8 9, mk 10 11; JetC.varIm 7, mk 10 11, JetC.varRe 12]
private def so10MdJ := jMatAdd so10Hj so10Fj
private def so10MeJ := jMatAdd so10Hj (jMatSmul (JetC.const (-3) 0) so10Fj)
private def so10MuJ := jMatAdd (jMatSmul (JetC.const 2 0) so10Hj) (jMatSmul (JetC.const 1 1) so10Fj)
private def so10HuJ := jMatMul (jMatDag so10MuJ) so10MuJ
private def so10HdJ := jMatMul (jMatDag so10MdJ) so10MdJ
private def so10HeJ := jMatMul (jMatDag so10MeJ) so10MeJ
private def so10Hu2J := jMatMul so10HuJ so10HuJ
private def so10Hd2J := jMatMul so10HdJ so10HdJ
private def so10He2J := jMatMul so10HeJ so10HeJ

private def so10Jets13 : Fin 13 → JetC so10Wit13 :=
  ![jMatTrace so10HuJ, jMatTrace so10Hu2J, jMatTrace (jMatMul so10Hu2J so10HuJ),
    jMatTrace so10HdJ, jMatTrace so10Hd2J, jMatTrace (jMatMul so10Hd2J so10HdJ),
    jMatTrace so10HeJ, jMatTrace so10He2J, jMatTrace (jMatMul so10He2J so10HeJ),
    jMatTrace (jMatMul so10HuJ so10HdJ), jMatTrace (jMatMul so10Hu2J so10HdJ),
    jMatTrace (jMatMul so10HuJ so10Hd2J),
    jMatTrace (jMatMul (jMatMul (jMatMul so10Hu2J so10Hd2J) so10HuJ) so10HdJ)]

private def so10Jac13Q : Matrix (Fin 13) (Fin 13) ℚ :=
  Matrix.of fun i j => if i.1 < 12 then ((so10Jets13 i).d0 j).1 else ((so10Jets13 i).d0 j).2

private theorem so10Jac13Q_mul_inv : so10Jac13Q * gaussInvQ 13 so10Jac13Q = 1 := by
  decide +kernel

private def evalMat3 (A : Matrix (Fin 3) (Fin 3) (JetC so10Wit13)) (p : Fin 13 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun a b => (A a b).fn p

private lemma jet_obs13_eq (p : Fin 13 → ℝ) :
    so10Complex10And126Obs13 (so10Slice13 p) =
      fun i : Fin 13 => if i.1 < 12 then ((so10Jets13 i).fn p).re else ((so10Jets13 i).fn p).im := by
  have hTr : ∀ A, (jMatTrace A).fn p = Matrix.trace (evalMat3 A p) := fun A => by
    simp [jMatTrace, JetC.add, evalMat3, Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc]
  have hMul : ∀ A B, evalMat3 (jMatMul A B) p = evalMat3 A p * evalMat3 B p := fun A B => by
    ext i j; simp [evalMat3, jMatMul, JetC.add, JetC.mul, Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
  have hDag : ∀ A, evalMat3 (jMatDag A) p = (evalMat3 A p)ᴴ := fun A => by
    ext i j; simp [evalMat3, jMatDag, JetC.conj, Matrix.conjTranspose_apply]
  have hAdd : ∀ A B, evalMat3 (jMatAdd A B) p = evalMat3 A p + evalMat3 B p := fun A B => by
    ext i j; simp [evalMat3, jMatAdd, JetC.add]
  have hSmul : ∀ c A, evalMat3 (jMatSmul c A) p = c.fn p • evalMat3 A p := fun c A => by
    ext i j; simp [evalMat3, jMatSmul, JetC.mul]
  let Hp : Matrix (Fin 3) (Fin 3) ℂ := !![(p 0 : ℂ), 0, 0; 0, (p 1 : ℂ), 0; 0, 0, (p 2 : ℂ)]
  let Fp : Matrix (Fin 3) (Fin 3) ℂ :=
    !![⟨p 3, p 4⟩, ⟨p 5, p 6⟩, ⟨0, p 7⟩; ⟨p 5, p 6⟩, ⟨p 8, p 9⟩, ⟨p 10, p 11⟩; ⟨0, p 7⟩, ⟨p 10, p 11⟩, ⟨p 12, 0⟩]
  have hH : evalMat3 so10Hj p = Hp := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [evalMat3, so10Hj, Hp, JetC.varRe, JetC.const, Complex.ext_iff]
  have hF : evalMat3 so10Fj p = Fp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [evalMat3, so10Fj, Fp, JetC.varRe, JetC.varIm, JetC.const, JetC.add, JetC.mul, Complex.ext_iff]
  have hMd : evalMat3 so10MdJ p = Hp + Fp := by rw [so10MdJ, hAdd, hH, hF]
  have hMe : evalMat3 so10MeJ p = Hp - (3 : ℂ) • Fp := by
    rw [so10MeJ, hAdd, hSmul, hH, hF]
    have hc : (JetC.const (x₀ := so10Wit13) (-3) 0).fn p = (-3 : ℂ) := by apply Complex.ext <;> simp [JetC.const]
    rw [hc]; ext i j; simp [sub_eq_add_neg]
  have hMu : evalMat3 so10MuJ p = (2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp := by
    rw [so10MuJ, hAdd, hSmul, hSmul, hH, hF]
    have hc2 : (JetC.const (x₀ := so10Wit13) 2 0).fn p = (2 : ℂ) := by apply Complex.ext <;> simp [JetC.const]
    have hc11 : (JetC.const (x₀ := so10Wit13) 1 1).fn p = (⟨1, 1⟩ : ℂ) := by apply Complex.ext <;> simp [JetC.const]
    rw [hc2, hc11]
  have hHu : evalMat3 so10HuJ p = ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp) := by
    rw [so10HuJ, hMul, hDag, hMu]
  have hHd : evalMat3 so10HdJ p = (Hp + Fp)ᴴ * (Hp + Fp) := by rw [so10HdJ, hMul, hDag, hMd]
  have hHe : evalMat3 so10HeJ p = (Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp) := by rw [so10HeJ, hMul, hDag, hMe]
  have hHu2 : evalMat3 so10Hu2J p = evalMat3 so10HuJ p * evalMat3 so10HuJ p := hMul _ _
  have hHd2 : evalMat3 so10Hd2J p = evalMat3 so10HdJ p * evalMat3 so10HdJ p := hMul _ _
  have hHe2 : evalMat3 so10He2J p = evalMat3 so10HeJ p * evalMat3 so10HeJ p := hMul _ _
  funext i; fin_cases i
  · change (Matrix.trace (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp))).re =
      ((jMatTrace so10HuJ).fn p).re; rw [hTr, hHu]
  · change (Matrix.trace ((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)))).re =
      ((jMatTrace so10Hu2J).fn p).re; rw [hTr, hHu2, hHu]
  · change (Matrix.trace (((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp))) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)))).re =
      ((jMatTrace (jMatMul so10Hu2J so10HuJ)).fn p).re; rw [hTr, hMul, hHu2, hHu]
  · change (Matrix.trace ((Hp + Fp)ᴴ * (Hp + Fp))).re = ((jMatTrace so10HdJ).fn p).re; rw [hTr, hHd]
  · change (Matrix.trace (((Hp + Fp)ᴴ * (Hp + Fp)) * ((Hp + Fp)ᴴ * (Hp + Fp)))).re =
      ((jMatTrace so10Hd2J).fn p).re; rw [hTr, hHd2, hHd]
  · change (Matrix.trace ((((Hp + Fp)ᴴ * (Hp + Fp)) * ((Hp + Fp)ᴴ * (Hp + Fp))) *
      ((Hp + Fp)ᴴ * (Hp + Fp)))).re = ((jMatTrace (jMatMul so10Hd2J so10HdJ)).fn p).re; rw [hTr, hMul, hHd2, hHd]
  · change (Matrix.trace ((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp))).re = ((jMatTrace so10HeJ).fn p).re
    rw [hTr, hHe]
  · change (Matrix.trace (((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp)) *
      ((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp)))).re = ((jMatTrace so10He2J).fn p).re; rw [hTr, hHe2, hHe]
  · change (Matrix.trace ((((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp)) *
      ((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp))) *
      ((Hp - (3 : ℂ) • Fp)ᴴ * (Hp - (3 : ℂ) • Fp)))).re =
      ((jMatTrace (jMatMul so10He2J so10HeJ)).fn p).re; rw [hTr, hMul, hHe2, hHe]
  · change (Matrix.trace ((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      ((Hp + Fp)ᴴ * (Hp + Fp)))).re = ((jMatTrace (jMatMul so10HuJ so10HdJ)).fn p).re; rw [hTr, hMul, hHu, hHd]
  · change (Matrix.trace (((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp))) *
      ((Hp + Fp)ᴴ * (Hp + Fp)))).re = ((jMatTrace (jMatMul so10Hu2J so10HdJ)).fn p).re
    rw [hTr, hMul, hHu2, hHu, hHd]
  · change (Matrix.trace ((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      (((Hp + Fp)ᴴ * (Hp + Fp)) * ((Hp + Fp)ᴴ * (Hp + Fp))))).re =
      ((jMatTrace (jMatMul so10HuJ so10Hd2J)).fn p).re; rw [hTr, hMul, hHu, hHd2, hHd]
  · change (Matrix.trace ((((((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp))) *
      (((Hp + Fp)ᴴ * (Hp + Fp)) * ((Hp + Fp)ᴴ * (Hp + Fp)))) *
      (((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)ᴴ * ((2 : ℂ) • Hp + (⟨1, 1⟩ : ℂ) • Fp)) *
      ((Hp + Fp)ᴴ * (Hp + Fp)))).im =
      ((jMatTrace (jMatMul (jMatMul (jMatMul so10Hu2J so10Hd2J) so10HuJ) so10HdJ)).fn p).im
    rw [hTr, hMul, hMul, hMul, hHu2, hHd2, hHu, hHd]

/-- **Certified Full-Rank Theorem for General Complex `10_H + 126̄_H` `SO(10)` on `Obs 13`:**
proves `params so10Complex10And126Obs13 = 13` and `predictions so10Complex10And126Obs13 = 0`
from the certified `JetC` Fréchet derivative and kernel-checked `13 × 13` rational right-inverse. -/
theorem so10Complex10And126Obs13_params_eq_13 :
    params so10Complex10And126Obs13 = 13 ∧ predictions so10Complex10And126Obs13 = 0 := by
  have hSliceDeriv : HasStrictFDerivAt (so10Complex10And126Obs13 ∘ so10Slice13)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (so10Jac13Q.map (Rat.cast : ℚ → ℝ))))
      (fun k => (so10Wit13 k : ℝ)) := by
    have hEqFun : (so10Complex10And126Obs13 ∘ so10Slice13) = fun p i =>
        if i.1 < 12 then ((so10Jets13 i).fn p).re else ((so10Jets13 i).fn p).im :=
      funext jet_obs13_eq
    rw [hEqFun]
    let f' : (i : Fin 13) → (Fin 13 → ℝ) →L[ℝ] ℝ := fun i =>
      if i.1 < 12 then Complex.reCLM.comp (jetCLM (so10Jets13 i).d0)
      else Complex.imCLM.comp (jetCLM (so10Jets13 i).d0)
    have hPi : HasStrictFDerivAt
        (fun p (i : Fin 13) => if i.1 < 12 then ((so10Jets13 i).fn p).re else ((so10Jets13 i).fn p).im)
        (ContinuousLinearMap.pi f') (fun k => (so10Wit13 k : ℝ)) := by
      refine hasStrictFDerivAt_pi.mpr fun i => ?_
      by_cases hi : i.1 < 12
      · simp only [f', hi, ↓reduceIte]
        exact Complex.reCLM.hasStrictFDerivAt.comp _ (so10Jets13 i).hderiv
      · simp only [f', hi, ↓reduceIte]
        exact Complex.imCLM.hasStrictFDerivAt.comp _ (so10Jets13 i).hderiv
    have hEqL : ContinuousLinearMap.pi f' =
        LinearMap.toContinuousLinearMap (Matrix.mulVecLin (so10Jac13Q.map (Rat.cast : ℚ → ℝ))) := by
      apply ContinuousLinearMap.ext; intro v; funext i
      by_cases hi : i.1 < 12
      · simp only [f', hi, ↓reduceIte, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, jetCLM_apply,
          Complex.reCLM_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, so10Jac13Q,
          Matrix.of_apply, map_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      · simp only [f', hi, ↓reduceIte, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, jetCLM_apply,
          Complex.imCLM_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, so10Jac13Q,
          Matrix.of_apply, map_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_add]
    rwa [hEqL] at hPi
  have hRk13 : 13 ≤ Matrix.rank (so10Jac13Q.map (Rat.cast : ℚ → ℝ)) :=
    rank_ge_of_right_inv_rat so10Jac13Q (gaussInvQ 13 so10Jac13Q) so10Jac13Q_mul_inv
  have hSlice := matrix_rank_le_paramsOn hSliceDeriv (Filter.univ_mem : (univ : Set (Fin 13 → ℝ)) ∈ nhds _)
  have hSub : (so10Complex10And126Obs13 ∘ so10Slice13) '' univ ⊆ range so10Complex10And126Obs13 := by
    rintro _ ⟨p, _, rfl⟩; exact ⟨so10Slice13 p, rfl⟩
  have hPar13 : params so10Complex10And126Obs13 = 13 :=
    le_antisymm (paramDim_le _) (le_trans (le_trans hRk13 hSlice) (paramDim_mono hSub))
  exact ⟨hPar13, by unfold predictions; rw [hPar13]⟩

end EverythingIsALie.Occam.FlavorGUTAndLEPOccam
