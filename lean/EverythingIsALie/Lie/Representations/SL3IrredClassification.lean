/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.Representations.HighestWeight
import EverythingIsALie.Lie.Representations.SL3HarmonicIrreducibility

/-!
# Cartan–Weyl Classification & Representation-to-Formula Bridge for `sl₃(ℂ)`

Establishes the complete Cartan–Weyl classification of finite-dimensional irreducible
`sl₃(ℂ)`-modules (`SL3 := SpecialLinear.sl (Fin 3) ℂ`) and transports the exact Weyl dimension,
quadratic Dynkin trace, and off-Cartan cubic anomaly trace formulas to arbitrary irreducibles:
1. `LieAlgebra.IsKilling ℂ SL3` via `killingForm ℂ SL3 A B = 6 * Tr(A * B)`, the diagonal
   splitting Cartan subalgebra `sl3CartanLie`, all six roots and coroots, and the explicit
   Mathlib root-system base `sl3PosBase` with simple roots `α₁ = e₀ - e₁`, `α₂ = e₁ - e₂`.
2. Highest-weight bridge `hwVec_isHighestWeightVector` identifying `hwVec p q = z₀^p w₂^q` in
   `SL3Harmonic p q` with the dominant weight `sl3DomWeight p q`.
3. Cartan–Weyl classification `sl3_irred_equiv_harmonic` and uniqueness
   `sl3_irred_equiv_harmonic_unique`: every finite-dimensional irreducible `SL3`-module is
   Lie-module-isomorphic to `SL3Harmonic p q` for a unique pair `(p, q) : ℕ × ℕ`.
4. Exact transport of Weyl dimension (`sl3_irred_weyl_dimension`), quadratic Dynkin trace
   (`sl3_irred_trace_dynkin_eq_formula`), off-Cartan cubic anomaly trace
   (`sl3_irred_trace_cubic_eq_formula`), and the unified `sl3_irred_classification_bridge_master`.
-/

namespace EverythingIsALie.Lie.SL3IrredClassification
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.SL3AllIrredsBridge
open EverythingIsALie.Lie.SL3HarmonicIrreducibility

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Killing Form, Splitting Cartan Subalgebra, Roots, Coroots, and Base `sl3PosBase` -/

private def sl3CoordEquivC : SL3 ≃ₗ[ℂ] (Fin 8 → ℂ) where
  toFun A := ![A.val 0 0, A.val 1 1, A.val 0 1, A.val 0 2, A.val 1 0, A.val 1 2, A.val 2 0, A.val 2 1]
  invFun v := ⟨!![v 0, v 2, v 3; v 4, v 1, v 5; v 6, v 7, -(v 0 + v 1)], by
    change Matrix.trace !![v 0, v 2, v 3; v 4, v 1, v 5; v 6, v 7, -(v 0 + v 1)] = 0
    simp [Matrix.trace, Fin.sum_univ_three]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv A := by
    have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp A.2
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp; linear_combination -htr
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- Exact evaluation of Mathlib's `killingForm` on `sl₃(ℂ)`: `κ(A, B) = 6 Tr(A B)`. -/
theorem sl3_killingForm (A B : SL3) : killingForm ℂ SL3 A B = 6 * Matrix.trace (A.val * B.val) := by
  let b := (Pi.basisFun ℂ (Fin 8)).map sl3CoordEquivC.symm
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have htr (X : SL3) : X.val 2 2 = -(X.val 0 0 + X.val 1 1) := by
    have h : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
    linear_combination h
  have hdiag (k : Fin 8) :
      Matrix.diag (LinearMap.toMatrix b b (LieAlgebra.ad ℂ SL3 A ∘ₗ LieAlgebra.ad ℂ SL3 B)) k =
        sl3CoordEquivC ⁅A, ⁅B, sl3CoordEquivC.symm (Pi.single k 1)⁆⁆ k := by
    simp [b, Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp_rw [hdiag]
  simp [Fin.sum_univ_eight, Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, sl3CoordEquivC, Ring.lie_def, Pi.single_apply, htr A, htr B]; ring

/-- `sl₃(ℂ)` satisfies Mathlib's `LieAlgebra.IsKilling ℂ SL3`. -/
instance sl3_isKilling : LieAlgebra.IsKilling ℂ SL3 := by
  constructor; ext A
  simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have htr0 : Matrix.trace (A.val * A.valᴴ) = 0 := by
    have h0 := hA (conjTransposeSL3 A)
    rw [sl3_killingForm, conjTransposeSL3, Matrix.trace_mul_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hre : ∑ i : Fin 3, ∑ j : Fin 3, ‖A.val i j‖ ^ 2 = 0 := by
    have h0 : (Matrix.trace (A.val * A.valᴴ)).re = 0 := by rw [htr0]; rfl
    rw [Matrix.trace, Complex.re_sum] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply, show A.val i j * star (A.val i j) = ((‖A.val i j‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      exact (Complex.ofReal_re _).symm
  apply Subtype.ext; ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖A.val a b‖).mp hre i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖A.val i b‖).mp hi j (Finset.mem_univ j)))

private lemma sl3CartanSub_bracket_zero {x y : SL3} (hx : x ∈ sl3CartanSub) (hy : y ∈ sl3CartanSub) : ⁅x, y⁆ = 0 := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [hx 0 1 (by decide), hx 0 2 (by decide), hx 1 0 (by decide), hx 1 2 (by decide), hx 2 0 (by decide), hx 2 1 (by decide),
      hy 0 1 (by decide), hy 0 2 (by decide), hy 1 0 (by decide), hy 1 2 (by decide), hy 2 0 (by decide), hy 2 1 (by decide)] <;> ring

/-- The diagonal Cartan Lie subalgebra `𝔥 ⊂ sl₃(ℂ)`. -/
def sl3CartanLie : LieSubalgebra ℂ SL3 where
  toSubmodule := sl3CartanSub
  lie_mem' {x y} hx hy := by rw [sl3CartanSub_bracket_zero hx hy]; exact Submodule.zero_mem _

instance sl3CartanLie_isLieAbelian : IsLieAbelian sl3CartanLie :=
  ⟨fun x y => Subtype.ext (sl3CartanSub_bracket_zero x.2 y.2)⟩

/-- `sl3CartanLie` is a Mathlib `LieSubalgebra.IsCartanSubalgebra` of `sl₃(ℂ)`. -/
instance sl3CartanLie_isCartanSubalgebra : sl3CartanLie.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    have hrho : sl3Hrho ∈ sl3CartanLie := fun i j hij => by simp [sl3Hrho, Matrix.diagonal, hij]
    have hmem : ⁅z, sl3Hrho⁆ ∈ sl3CartanLie := (LieSubalgebra.mem_normalizer_iff _ _).mp hz sl3Hrho hrho
    intro i j hij; have hij0 := hmem i j hij
    change (z.val * sl3Hrho.val - sl3Hrho.val * z.val) i j = 0 at hij0
    simp only [sl3Hrho, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hij0
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij0
    · exact (mul_eq_zero.mp (show (-1 : ℂ) * z.val 0 1 = 0 by linear_combination hij0)).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (show (-2 : ℂ) * z.val 0 2 = 0 by linear_combination hij0)).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (show (1 : ℂ) * z.val 1 0 = 0 by linear_combination hij0)).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (show (-1 : ℂ) * z.val 1 2 = 0 by linear_combination hij0)).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (show (2 : ℂ) * z.val 2 0 = 0 by linear_combination hij0)).resolve_left (by norm_num)
    · exact (mul_eq_zero.mp (show (1 : ℂ) * z.val 2 1 = 0 by linear_combination hij0)).resolve_left (by norm_num)

/-- Diagonal coroot matrices `H_{ij} = E_{ii} - E_{jj}` in `sl3CartanLie`, with `H₁ = H₀₁` and `H₂ = H₁₂`. -/
def sl3HijVal (i j : Fin 3) : SL3 :=
  ⟨Matrix.diagonal (fun k : Fin 3 => (if k = i then (1 : ℂ) else 0) - if k = j then 1 else 0),
    LinearMap.mem_ker.mpr <| by simp [Matrix.traceLinearMap, Matrix.trace_diagonal, Finset.sum_sub_distrib]⟩
def sl3Hij (i j : Fin 3) : sl3CartanLie := ⟨sl3HijVal i j, fun a b hab => by simp [sl3HijVal, Matrix.diagonal, hab]⟩
def sl3H1 : sl3CartanLie := sl3Hij 0 1
def sl3H2 : sl3CartanLie := sl3Hij 1 2

@[simp] lemma sl3H1_val_diag : sl3H1.1.val 0 0 = 1 ∧ sl3H1.1.val 1 1 = -1 ∧ sl3H1.1.val 2 2 = 0 := by simp [sl3H1, sl3Hij, sl3HijVal, Matrix.diagonal]
@[simp] lemma sl3H2_val_diag : sl3H2.1.val 0 0 = 0 ∧ sl3H2.1.val 1 1 = 1 ∧ sl3H2.1.val 2 2 = -1 := by simp [sl3H2, sl3Hij, sl3HijVal, Matrix.diagonal]

lemma sl3Cartan_eq_comb (h : sl3CartanLie) : h = h.1.val 0 0 • sl3H1 + (-h.1.val 2 2) • sl3H2 := by
  have htr : h.1.val 0 0 + h.1.val 1 1 + h.1.val 2 2 = 0 := by
    simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp h.1.2
  apply Subtype.ext; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3H1, sl3H2, sl3Hij, sl3HijVal, Matrix.diagonal, h.2 0 1 (by decide), h.2 0 2 (by decide),
      h.2 1 0 (by decide), h.2 1 2 (by decide), h.2 2 0 (by decide), h.2 2 1 (by decide)]
  linear_combination htr

lemma sl3Dual_eq_comb (μ : Module.Dual ℂ sl3CartanLie) (h : sl3CartanLie) :
    μ h = μ sl3H1 * h.1.val 0 0 - μ sl3H2 * h.1.val 2 2 := by
  conv_lhs => rw [sl3Cartan_eq_comb h]
  simp only [map_add, map_smul, smul_eq_mul]; ring

/-- Root functional `α_{ij}(h) = h_{ii} - h_{jj}` on `sl3CartanLie`. -/
def sl3RootFun (i j : Fin 3) : Module.Dual ℂ sl3CartanLie where
  toFun h := h.1.val i i - h.1.val j j
  map_add' x y := by change (x.1.val i i + y.1.val i i) - (x.1.val j j + y.1.val j j) = (x.1.val i i - x.1.val j j) + (y.1.val i i - y.1.val j j); ring
  map_smul' _ _ := by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private lemma sl3RootE_ne_zero {i j : Fin 3} (hij : i ≠ j) : sl3RootE i j hij ≠ 0 := fun h => by
  have := congrArg (fun X : SL3 => X.val i j) h; simp [sl3RootE, Matrix.single] at this

private lemma sl3RootE_bracket (h : sl3CartanLie) {i j : Fin 3} (hij : i ≠ j) :
    ⁅(h : SL3), sl3RootE i j hij⁆ = sl3RootFun i j h • sl3RootE i j hij := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext a b
  change (h.1.val * Matrix.single i j (1 : ℂ) - Matrix.single i j (1 : ℂ) * h.1.val) a b =
    (h.1.val i i - h.1.val j j) * Matrix.single i j 1 a b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_three]
  have hd := h.2; fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals fin_cases a <;> fin_cases b <;>
    simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 1 0 (by decide), hd 1 2 (by decide), hd 2 0 (by decide), hd 2 1 (by decide)]

private lemma sl3RootE_mem_rootSpace {i j : Fin 3} (hij : i ≠ j) :
    sl3RootE i j hij ∈ LieAlgebra.rootSpace sl3CartanLie (⇑(sl3RootFun i j)) :=
  (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    change ⁅(h : SL3), sl3RootE i j hij⁆ - sl3RootFun i j h • sl3RootE i j hij = 0
    rw [sl3RootE_bracket h hij, sub_self]⟩

private lemma sl3RootFun_ne_zero {i j : Fin 3} (hij : i ≠ j) : (⇑(sl3RootFun i j) : sl3CartanLie → ℂ) ≠ 0 := fun h0 => by
  have h := congrFun h0 (sl3Hij i j); change (sl3HijVal i j).val i i - (sl3HijVal i j).val j j = 0 at h
  simp [sl3HijVal, Matrix.diagonal, hij, hij.symm] at h

/-- Each off-diagonal pair `(i, j)` (`i ≠ j`) defines a root `sl3Root i j hij : sl3CartanLie.root`. -/
def sl3Root (i j : Fin 3) (hij : i ≠ j) : sl3CartanLie.root :=
  ⟨⟨⇑(sl3RootFun i j), fun hbot => by
      have hm := sl3RootE_mem_rootSpace hij; rw [LieAlgebra.rootSpace, hbot] at hm
      exact sl3RootE_ne_zero hij (by simpa using hm)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; exact sl3RootFun_ne_zero hij⟩

def sl3Alpha1 : sl3CartanLie.root := sl3Root 0 1 (by decide)
def sl3Alpha2 : sl3CartanLie.root := sl3Root 1 2 (by decide)
def sl3Alpha12 : sl3CartanLie.root := sl3Root 0 2 (by decide)

private lemma sl3_isSl2Triple {i j : Fin 3} (hij : i ≠ j) :
    IsSl2Triple (sl3HijVal i j) (sl3RootE i j hij) (sl3RootE j i hij.symm) where
  h_ne_zero h := by have := congrArg (fun X : SL3 => X.val i i) h; simp [sl3HijVal, Matrix.diagonal, hij] at this
  lie_e_f := by
    apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext a b
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals fin_cases a <;> fin_cases b <;> simp [sl3HijVal, sl3RootE, Matrix.diagonal, Matrix.single, Matrix.mul_apply]
  lie_h_e_nsmul := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]; change ⁅(sl3Hij i j : SL3), sl3RootE i j hij⁆ = _
    rw [sl3RootE_bracket (sl3Hij i j) hij]; congr 1
    change (sl3HijVal i j).val i i - (sl3HijVal i j).val j j = 2; simp [sl3HijVal, Matrix.diagonal, hij, hij.symm]; ring
  lie_h_f_nsmul := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul]; change ⁅(sl3Hij i j : SL3), sl3RootE j i hij.symm⁆ = _
    rw [sl3RootE_bracket (sl3Hij i j) hij.symm]; congr 1
    change (sl3HijVal i j).val j j - (sl3HijVal i j).val i i = -2; simp [sl3HijVal, Matrix.diagonal, hij, hij.symm]; ring

/-- Coroot evaluation `coroot (sl3Root i j hij) = H_{ij}` for all six roots of `sl₃(ℂ)`. -/
lemma sl3Root_coroot {i j : Fin 3} (hij : i ≠ j) :
    LieAlgebra.IsKilling.coroot (sl3Root i j hij).1 = sl3Hij i j := by
  have hneg : sl3RootE j i hij.symm ∈ LieAlgebra.rootSpace sl3CartanLie (-(sl3Root i j hij).1 : sl3CartanLie → ℂ) := by
    convert sl3RootE_mem_rootSpace hij.symm using 2; funext h
    change -(h.1.val i i - h.1.val j j) = h.1.val j j - h.1.val i i; ring
  exact Subtype.ext ((sl3_isSl2Triple hij).h_eq_coroot (LieSubalgebra.isNonZero_coe_root (sl3Root i j hij))
    (sl3RootE_mem_rootSpace hij) hneg).symm

lemma sl3Alpha1_coroot : LieAlgebra.IsKilling.coroot sl3Alpha1.1 = sl3H1 := sl3Root_coroot (by decide)
lemma sl3Alpha2_coroot : LieAlgebra.IsKilling.coroot sl3Alpha2.1 = sl3H2 := sl3Root_coroot (by decide)
lemma sl3Hij_02 : sl3Hij 0 2 = sl3H1 + sl3H2 := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  fin_cases a <;> fin_cases b <;> simp [sl3H1, sl3H2, sl3Hij, sl3HijVal, Matrix.diagonal]
lemma sl3Hij_swap (i j : Fin 3) : sl3Hij j i = -sl3Hij i j := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  simp only [sl3Hij, sl3HijVal, NegMemClass.coe_neg, Matrix.neg_apply, Matrix.diagonal_apply]; split_ifs <;> ring

private lemma sl3Root_mem_six (α : sl3CartanLie.root) :
    α = sl3Root 0 1 (by decide) ∨ α = sl3Root 1 2 (by decide) ∨ α = sl3Root 0 2 (by decide) ∨
    α = sl3Root 1 0 (by decide) ∨ α = sl3Root 2 1 (by decide) ∨ α = sl3Root 2 0 (by decide) := by
  by_contra hnot; push Not at hnot; obtain ⟨h01, h12, h02, h10, h21, h20⟩ := hnot
  have hne (i j : Fin 3) (hij : i ≠ j) (hne' : α ≠ sl3Root i j hij) :
      (⇑(sl3RootFun i j) : sl3CartanLie → ℂ) ≠ (α.1 : sl3CartanLie → ℂ) :=
    fun heq => hne' (Subtype.ext (by ext h; exact (congrFun heq h).symm))
  have h0ne : (0 : sl3CartanLie → ℂ) ≠ (α.1 : sl3CartanLie → ℂ) :=
    fun heq => LieSubalgebra.isNonZero_coe_root α (by ext h; exact (congrFun heq h).symm)
  set U := ⨆ (χ : sl3CartanLie → ℂ) (_ : χ ≠ (α.1 : sl3CartanLie → ℂ)), LieModule.genWeightSpace SL3 χ
  have htop : U = ⊤ := by
    rw [eq_top_iff]; intro X _
    have htr : X.val 0 0 + X.val 1 1 + X.val 2 2 = 0 := by
      simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_three] using LinearMap.mem_ker.mp X.2
    let D : SL3 := ⟨Matrix.diagonal (fun i : Fin 3 => X.val i i),
      LinearMap.mem_ker.mpr <| by simp [Matrix.traceLinearMap, Matrix.trace_diagonal, Fin.sum_univ_three, htr]⟩
    have hdec : X = D + X.val 0 1 • sl3RootE 0 1 (by decide) + X.val 1 2 • sl3RootE 1 2 (by decide) +
        X.val 0 2 • sl3RootE 0 2 (by decide) + X.val 1 0 • sl3RootE 1 0 (by decide) +
        X.val 2 1 • sl3RootE 2 1 (by decide) + X.val 2 0 • sl3RootE 2 0 (by decide) := by
      apply Subtype.ext; ext a b; fin_cases a <;> fin_cases b <;> simp [D, sl3RootE, Matrix.diagonal, Matrix.single]
    have hD : D ∈ U := LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem h0ne
      ((LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
        rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
        change ⁅(h : SL3), D⁆ - (0 : ℂ) • D = 0
        rw [sl3CartanSub_bracket_zero h.2 (fun a b hab => by simp [D, Matrix.diagonal, hab]), zero_smul, sub_self]⟩))
    have hR (i j : Fin 3) (hij : i ≠ j) (hne' : α ≠ sl3Root i j hij) : X.val i j • sl3RootE i j hij ∈ U :=
      U.smul_mem _ (LieSubmodule.mem_iSup_of_mem _ (LieSubmodule.mem_iSup_of_mem (hne i j hij hne') (sl3RootE_mem_rootSpace hij)))
    rw [hdec]
    exact U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem (U.add_mem hD (hR 0 1 (by decide) h01))
      (hR 1 2 (by decide) h12)) (hR 0 2 (by decide) h02)) (hR 1 0 (by decide) h10))
      (hR 2 1 (by decide) h21)) (hR 2 0 (by decide) h20)
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ sl3CartanLie SL3 (α.1 : sl3CartanLie → ℂ)
  change Disjoint (LieModule.genWeightSpace SL3 (α.1 : sl3CartanLie → ℂ)) U at hdisj
  rw [htop, disjoint_top] at hdisj
  exact α.1.2 hdisj

local instance : DecidableEq sl3CartanLie.root := Classical.decEq _

private lemma sl3Alpha1_ne_sl3Alpha2 : sl3Alpha1 ≠ sl3Alpha2 := fun h => by
  have := congrFun (congrArg (fun r : sl3CartanLie.root => (r.1 : sl3CartanLie → ℂ)) h) sl3H1
  change sl3H1.1.val 0 0 - sl3H1.1.val 1 1 = sl3H1.1.val 1 1 - sl3H1.1.val 2 2 at this; simp at this; norm_num at this

private lemma linearIndepOn_sl3Pair {V : Type*} [AddCommGroup V] [Module ℂ V] (f : sl3CartanLie.root → V)
    (hf : ∀ a b : ℂ, a • f sl3Alpha1 + b • f sl3Alpha2 = 0 → a = 0 ∧ b = 0) :
    LinearIndepOn ℂ f ({sl3Alpha1, sl3Alpha2} : Finset sl3CartanLie.root) := by
  rw [Finset.coe_pair, linearIndepOn_iff]; intro l hl hsum
  have hsupp : l.support ⊆ {sl3Alpha1, sl3Alpha2} := fun x hx => by
    have hx' : x ∈ ({sl3Alpha1, sl3Alpha2} : Set sl3CartanLie.root) := hl (Finset.mem_coe.mpr hx)
    simpa using hx'
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset l hsupp (fun i a => a • f i) (fun _ _ => zero_smul _ _),
    Finset.sum_pair sl3Alpha1_ne_sl3Alpha2] at hsum
  obtain ⟨h1, h2⟩ := hf (l sl3Alpha1) (l sl3Alpha2) hsum
  ext x; by_cases hx : x ∈ l.support
  · rcases Finset.mem_insert.mp (hsupp hx) with rfl | hx2
    · exact h1
    · rw [Finset.mem_singleton.mp hx2]; exact h2
  · exact Finsupp.notMem_support_iff.mp hx

private lemma sl3_coroot_mem_or_neg_mem (α : sl3CartanLie.root) :
    (LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot α ∈
      AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot ''
        (({sl3Alpha1, sl3Alpha2} : Finset sl3CartanLie.root) : Set sl3CartanLie.root)) ∨
    -(LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot α ∈
      AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot ''
        (({sl3Alpha1, sl3Alpha2} : Finset sl3CartanLie.root) : Set sl3CartanLie.root)) := by
  have hm1 : LieAlgebra.IsKilling.coroot sl3Alpha1.1 ∈
      AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot ''
        (({sl3Alpha1, sl3Alpha2} : Finset sl3CartanLie.root) : Set sl3CartanLie.root)) :=
    AddSubmonoid.subset_closure ⟨sl3Alpha1, by simp, rfl⟩
  have hm2 : LieAlgebra.IsKilling.coroot sl3Alpha2.1 ∈
      AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).coroot ''
        (({sl3Alpha1, sl3Alpha2} : Finset sl3CartanLie.root) : Set sl3CartanLie.root)) :=
    AddSubmonoid.subset_closure ⟨sl3Alpha2, by simp, rfl⟩
  rw [sl3Alpha1_coroot] at hm1; rw [sl3Alpha2_coroot] at hm2
  change LieAlgebra.IsKilling.coroot α.1 ∈ _ ∨ -(LieAlgebra.IsKilling.coroot α.1) ∈ _
  rcases sl3Root_mem_six α with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [sl3Root_coroot]; exact hm1)
  · exact Or.inl (by rw [sl3Root_coroot]; exact hm2)
  · exact Or.inl (by rw [sl3Root_coroot, sl3Hij_02]; exact AddSubmonoid.add_mem _ hm1 hm2)
  · exact Or.inr (by rw [sl3Root_coroot, sl3Hij_swap, neg_neg]; exact hm1)
  · exact Or.inr (by rw [sl3Root_coroot, sl3Hij_swap, neg_neg]; exact hm2)
  · exact Or.inr (by rw [sl3Root_coroot, sl3Hij_swap, neg_neg, sl3Hij_02]; exact AddSubmonoid.add_mem _ hm1 hm2)

/-- Explicit base `{α₁, α₂}` of Mathlib's `LieAlgebra.IsKilling.rootSystem sl3CartanLie`. -/
def sl3PosBase : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).Base where
  support := {sl3Alpha1, sl3Alpha2}
  linearIndepOn_root := linearIndepOn_sl3Pair _ fun a b hab => by
    have h1 := LinearMap.congr_fun hab sl3H1; have h2 := LinearMap.congr_fun hab sl3H2
    change a * (sl3H1.1.val 0 0 - sl3H1.1.val 1 1) + b * (sl3H1.1.val 1 1 - sl3H1.1.val 2 2) = 0 at h1
    change a * (sl3H2.1.val 0 0 - sl3H2.1.val 1 1) + b * (sl3H2.1.val 1 1 - sl3H2.1.val 2 2) = 0 at h2
    simp at h1 h2
    exact ⟨(mul_eq_zero.mp (show (3 : ℂ) * a = 0 by linear_combination 2 * h1 + h2)).resolve_left (by norm_num),
      (mul_eq_zero.mp (show (3 : ℂ) * b = 0 by linear_combination h1 + 2 * h2)).resolve_left (by norm_num)⟩
  linearIndepOn_coroot := linearIndepOn_sl3Pair _ fun a b hab => by
    change a • LieAlgebra.IsKilling.coroot sl3Alpha1.1 + b • LieAlgebra.IsKilling.coroot sl3Alpha2.1 = 0 at hab
    rw [sl3Alpha1_coroot, sl3Alpha2_coroot] at hab
    have h0 := congrArg (fun x : sl3CartanLie => x.1.val 0 0) hab
    have h2 := congrArg (fun x : sl3CartanLie => x.1.val 2 2) hab
    simp at h0 h2; exact ⟨h0, h2⟩
  root_mem_or_neg_mem α := by
    have hm1 : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha1 ∈
        AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root '' ({sl3Alpha1, sl3Alpha2} : Finset _)) :=
      AddSubmonoid.subset_closure ⟨sl3Alpha1, by simp, rfl⟩
    have hm2 : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha2 ∈
        AddSubmonoid.closure ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root '' ({sl3Alpha1, sl3Alpha2} : Finset _)) :=
      AddSubmonoid.subset_closure ⟨sl3Alpha2, by simp, rfl⟩
    have hm12 : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha12 =
        (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha1 + (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha2 := by
      ext h; change h.1.val 0 0 - h.1.val 2 2 = (h.1.val 0 0 - h.1.val 1 1) + (h.1.val 1 1 - h.1.val 2 2); ring
    rcases sl3Root_mem_six α with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hm1
    · exact Or.inl hm2
    · exact Or.inl (hm12 ▸ AddSubmonoid.add_mem _ hm1 hm2)
    · refine Or.inr ?_; rw [show -((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root (sl3Root 1 0 (by decide))) =
        (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha1 by
        ext h; change -(h.1.val 1 1 - h.1.val 0 0) = h.1.val 0 0 - h.1.val 1 1; ring]; exact hm1
    · refine Or.inr ?_; rw [show -((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root (sl3Root 2 1 (by decide))) =
        (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha2 by
        ext h; change -(h.1.val 2 2 - h.1.val 1 1) = h.1.val 1 1 - h.1.val 2 2; ring]; exact hm2
    · refine Or.inr ?_; rw [show -((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root (sl3Root 2 0 (by decide))) =
        (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha1 + (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha2 by
        rw [← hm12]; ext h; change -(h.1.val 2 2 - h.1.val 0 0) = h.1.val 0 0 - h.1.val 2 2; ring]
      exact AddSubmonoid.add_mem _ hm1 hm2
  coroot_mem_or_neg_mem := sl3_coroot_mem_or_neg_mem

lemma sl3PosBase_support : sl3PosBase.support = {sl3Alpha1, sl3Alpha2} := rfl
lemma sl3Alpha1_mem_support : sl3Alpha1 ∈ sl3PosBase.support := by rw [sl3PosBase_support]; simp
lemma sl3Alpha2_mem_support : sl3Alpha2 ∈ sl3PosBase.support := by rw [sl3PosBase_support]; simp

/-- Positive roots of `sl3PosBase` are precisely `α₁`, `α₂`, and `α₁ + α₂`. -/
theorem sl3PosBase_isPos_iff (α : sl3CartanLie.root) :
    sl3PosBase.IsPos α ↔ α = sl3Alpha1 ∨ α = sl3Alpha2 ∨ α = sl3Alpha12 := by
  have hp1 : sl3PosBase.IsPos sl3Alpha1 := sl3PosBase.isPos_of_mem_support sl3Alpha1_mem_support
  have hp2 : sl3PosBase.IsPos sl3Alpha2 := sl3PosBase.isPos_of_mem_support sl3Alpha2_mem_support
  have hp12 : sl3PosBase.IsPos sl3Alpha12 := by
    rw [RootPairing.Base.isPos_iff]
    have hadd : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha12 =
        (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha1 + (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root sl3Alpha2 := by
      ext h; change h.1.val 0 0 - h.1.val 2 2 = (h.1.val 0 0 - h.1.val 1 1) + (h.1.val 1 1 - h.1.val 2 2); ring
    rw [sl3PosBase.height_add hadd, sl3PosBase.height_one_of_mem_support sl3Alpha1_mem_support,
      sl3PosBase.height_one_of_mem_support sl3Alpha2_mem_support]; norm_num
  have hneg_not {β γ : sl3CartanLie.root} (hβ : sl3PosBase.IsPos β)
      (hsum : (LieAlgebra.IsKilling.rootSystem sl3CartanLie).root γ = -(LieAlgebra.IsKilling.rootSystem sl3CartanLie).root β) :
      ¬ sl3PosBase.IsPos γ := fun hγ => by
    have h1 := mem_closure_of_isPos sl3PosBase hβ; have h2 := mem_closure_of_isPos sl3PosBase hγ
    have hpo := isPartialOrder_weightLE sl3PosBase
    have hle1 : WeightLE sl3PosBase 0 ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root β) := by simpa [WeightLE] using h1
    have hle2 : WeightLE sl3PosBase ((LieAlgebra.IsKilling.rootSystem sl3CartanLie).root β) 0 := by rw [WeightLE, zero_sub, ← hsum]; exact h2
    exact (LieAlgebra.IsKilling.rootSystem sl3CartanLie).ne_zero β (hpo.antisymm _ _ hle1 hle2).symm
  constructor
  · intro hpos; rcases sl3Root_mem_six α with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (hneg_not hp1 (by ext h; change h.1.val 1 1 - h.1.val 0 0 = -(h.1.val 0 0 - h.1.val 1 1); ring) hpos)
    · exact False.elim (hneg_not hp2 (by ext h; change h.1.val 2 2 - h.1.val 1 1 = -(h.1.val 1 1 - h.1.val 2 2); ring) hpos)
    · exact False.elim (hneg_not hp12 (by ext h; change h.1.val 2 2 - h.1.val 0 0 = -(h.1.val 0 0 - h.1.val 2 2); ring) hpos)
  · rintro (rfl | rfl | rfl) <;> assumption

/-! ### 2. Highest-Weight Bridge on `SL3Harmonic p q` -/

/-- Dominant integral weight `λ_{p,q}(H) = p H₀₀ - q H₂₂` with Dynkin labels `(p, q)`. -/
def sl3DomWeight (p q : ℕ) : Module.Dual ℂ sl3CartanLie where
  toFun h := (p : ℂ) * h.1.val 0 0 - (q : ℂ) * h.1.val 2 2
  map_add' x y := by change (p : ℂ) * (x.1.val 0 0 + y.1.val 0 0) - (q : ℂ) * (x.1.val 2 2 + y.1.val 2 2) = _; ring
  map_smul' _ _ := by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] lemma sl3DomWeight_apply_H1 (p q : ℕ) : sl3DomWeight p q sl3H1 = (p : ℂ) := by simp [sl3DomWeight]
@[simp] lemma sl3DomWeight_apply_H2 (p q : ℕ) : sl3DomWeight p q sl3H2 = (q : ℂ) := by simp [sl3DomWeight]

lemma eq_sl3DomWeight_of_apply {μ : Module.Dual ℂ sl3CartanLie} {p q : ℕ}
    (hp : μ sl3H1 = (p : ℂ)) (hq : μ sl3H2 = (q : ℂ)) : μ = sl3DomWeight p q := by
  ext h; rw [sl3Dual_eq_comb μ h, hp, hq]; rfl

/-- `hwVec p q = z₀^p w₂^q` is a `HighestWeight.IsHighestWeightVector` of weight `sl3DomWeight p q`. -/
theorem hwVec_isHighestWeightVector (p q : ℕ) :
    IsHighestWeightVector sl3PosBase (hwVec p q) (sl3DomWeight p q) := by
  rw [isHighestWeightVector_iff_simple]
  refine ⟨hwVec_ne_zero p q, fun h => (hwVec_cartan_weight p q h.2).1, fun α hα x hx => ?_⟩
  have hkill {β : sl3CartanLie.root} {E : SL3} (hE_mem : E ∈ LieAlgebra.rootSpace sl3CartanLie β.1)
      (hE_ne : E ≠ 0) (hE_kill : ⁅E, hwVec p q⁆ = 0) {y : SL3} (hy : y ∈ LieAlgebra.rootSpace sl3CartanLie β.1) :
      ⁅y, hwVec p q⁆ = 0 := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨E, hE_mem⟩ : LieAlgebra.rootSpace sl3CartanLie β.1)
      (by simpa using hE_ne)).mp (LieAlgebra.IsKilling.finrank_rootSpace_eq_one β.1 (LieSubalgebra.isNonZero_coe_root β)) ⟨y, hy⟩
    have hcy : c • E = y := congrArg Subtype.val hc; rw [← hcy, smul_lie, hE_kill, smul_zero]
  rw [sl3PosBase_support, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl
  · exact hkill (β := sl3Alpha1) (E := sl3E01) (sl3RootE_mem_rootSpace (i := 0) (j := 1) (by decide))
      (sl3RootE_ne_zero (i := 0) (j := 1) (by decide)) (hwVec_annihilated_by_posRoots p q).1 hx
  · exact hkill (β := sl3Alpha2) (E := sl3E12) (sl3RootE_mem_rootSpace (i := 1) (j := 2) (by decide))
      (sl3RootE_ne_zero (i := 1) (j := 2) (by decide)) (hwVec_annihilated_by_posRoots p q).2.1 hx

/-! ### 3. Cartan–Weyl Classification of All Finite-Dimensional Irreducible `sl₃(ℂ)`-Modules -/

private lemma nontrivial_of_isIrreducible {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M] : Nontrivial M := by
  by_contra h; have : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
  exact bot_ne_top (α := LieSubmodule ℂ SL3 M) (le_antisymm bot_le fun x _ => by simp [Subsingleton.elim x 0])

/-- Highest-weight classification: if `v ∈ M` is a highest-weight vector of weight `μ` in an
irreducible finite-dimensional `SL3`-module `M`, then `p = μ(H₁), q = μ(H₂) ∈ ℕ` and
`M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q`. -/
theorem sl3_irred_equiv_harmonic_of_hwv {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M]
    {v : M} {μ : Module.Dual ℂ sl3CartanLie} (hv : IsHighestWeightVector sl3PosBase v μ) :
    ∃ p q : ℕ, μ (LieAlgebra.IsKilling.coroot sl3Alpha1.1) = (p : ℂ) ∧
      μ (LieAlgebra.IsKilling.coroot sl3Alpha2.1) = (q : ℂ) ∧ Nonempty (M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) := by
  obtain ⟨p, hp⟩ := hv.exists_nat_apply_coroot sl3PosBase (sl3PosBase.isPos_of_mem_support sl3Alpha1_mem_support)
  obtain ⟨q, hq⟩ := hv.exists_nat_apply_coroot sl3PosBase (sl3PosBase.isPos_of_mem_support sl3Alpha2_mem_support)
  have hμ : μ = sl3DomWeight p q := eq_sl3DomWeight_of_apply (by rwa [sl3Alpha1_coroot] at hp) (by rwa [sl3Alpha2_coroot] at hq)
  exact ⟨p, q, hp, hq, ⟨equivOfIsHighestWeightVector sl3PosBase (hμ ▸ hv) (hwVec_isHighestWeightVector p q)⟩⟩

/-- **Cartan–Weyl Classification for `sl₃(ℂ)`:** every finite-dimensional irreducible `SL3`-module
is isomorphic to `SL3Harmonic p q` for some `(p, q) : ℕ × ℕ`. -/
theorem sl3_irred_equiv_harmonic {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M] :
    ∃ p q : ℕ, Nonempty (M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) := by
  have : Nontrivial M := nontrivial_of_isIrreducible
  obtain ⟨μ, v, hv⟩ := exists_isHighestWeightVector sl3PosBase (M := M)
  obtain ⟨p, q, _, _, he⟩ := sl3_irred_equiv_harmonic_of_hwv hv
  exact ⟨p, q, he⟩

private lemma isHighestWeightVector_symm_of_equiv {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] {p q : ℕ} (e : M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) :
    IsHighestWeightVector sl3PosBase (e.symm (hwVec p q)) (sl3DomWeight p q) := by
  have hv := hwVec_isHighestWeightVector p q
  have hlie (X : SL3) : e ⁅X, e.symm (hwVec p q)⁆ = ⁅X, hwVec p q⁆ :=
    (e.toLieModuleHom.map_lie X (e.symm (hwVec p q))).trans (by change ⁅X, e (e.symm (hwVec p q))⁆ = _; rw [e.apply_symm_apply])
  refine ⟨fun h => hv.ne_zero (by simpa using congrArg e h), fun h => ?_, fun α hα x hx => ?_⟩
  · apply e.injective; rw [map_smul, e.apply_symm_apply]; exact (hlie h.1).trans (hv.lie_cartan h)
  · apply e.injective; rw [map_zero]; exact (hlie x).trans (hv.lie_pos_root α hα x hx)

/-- Uniqueness of the `(p, q)` Dynkin labels classifying an irreducible `SL3`-module. -/
theorem sl3_irred_equiv_harmonic_unique {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M] :
    ∃! pq : ℕ × ℕ, Nonempty (M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic pq.1 pq.2) := by
  obtain ⟨p, q, he⟩ := sl3_irred_equiv_harmonic (M := M)
  refine ⟨(p, q), he, fun ⟨p', q'⟩ ⟨e'⟩ => ?_⟩; obtain ⟨e⟩ := he
  have hw := (isIrreducible_highestWeight_unique sl3PosBase
    (isHighestWeightVector_symm_of_equiv e') (isHighestWeightVector_symm_of_equiv e)).1
  exact Prod.ext (by simpa using LinearMap.congr_fun hw sl3H1) (by simpa using LinearMap.congr_fun hw sl3H2)

/-! ### 4. Transport of Weyl Dimension, Quadratic Dynkin, and Cubic Anomaly Formulas -/

private lemma conj_toEnd_eq_harmonic {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] {p q : ℕ} (e : M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) (X : SL3) :
    e.toLinearEquiv.conj (LieModule.toEnd ℂ SL3 M X) = sl3HarmonicRep p q X :=
  LinearMap.ext fun P =>
    (e.toLieModuleHom.map_lie X (e.symm P)).trans (by change ⁅X, e (e.symm P)⁆ = _; rw [e.apply_symm_apply]; rfl)

private lemma linearEquiv_conj_mul {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (φ : A ≃ₗ[ℂ] B) (f g : Module.End ℂ A) : φ.conj (f * g) = φ.conj f * φ.conj g :=
  LinearMap.ext fun b => by simp [LinearEquiv.conj_apply]

private lemma sl3_equiv_weyl_dim {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] {p q : ℕ} (e : M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) :
    Module.finrank ℂ M = (p + 1) * (q + 1) * (p + q + 2) / 2 ∧
    (Module.finrank ℂ M : ℚ) = suWeylDim 3 (sl3Weight p q) := by
  rw [e.toLinearEquiv.finrank_eq]; exact ⟨(sl3Harmonic_weyl_dimension p q).1, (sl3Harmonic_weyl_dimension p q).2.1⟩

private lemma sl3_equiv_quad_trace {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] {p q : ℕ} (e : M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) (X Y : SL3) :
    LinearMap.trace ℂ M (LieModule.toEnd ℂ SL3 M X * LieModule.toEnd ℂ SL3 M Y) =
      2 * (suDynkinIndex 3 (sl3Weight p q) : ℂ) * Matrix.trace (X.val * Y.val) := by
  rw [← LinearMap.trace_conj' _ e.toLinearEquiv, linearEquiv_conj_mul,
    conj_toEnd_eq_harmonic e X, conj_toEnd_eq_harmonic e Y]
  exact sl3Harmonic_quadTrace_eq_dynkin p q X Y

private lemma sl3_equiv_cubic_trace {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] {p q : ℕ} (e : M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q) (X Y Z : SL3) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ SL3 M) X Y Z =
      (suCubicAnomaly 3 (sl3Weight p q) : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z := by
  unfold repSymCubicTraceK
  rw [← LinearMap.trace_conj' _ e.toLinearEquiv, map_add, linearEquiv_conj_mul, linearEquiv_conj_mul,
    linearEquiv_conj_mul, linearEquiv_conj_mul, conj_toEnd_eq_harmonic e X, conj_toEnd_eq_harmonic e Y,
    conj_toEnd_eq_harmonic e Z]
  exact sl3Harmonic_cubicTrace_eq_anomaly p q X Y Z

/-- **Weyl Dimension Formula for Every Finite-Dimensional Irreducible `sl₃(ℂ)`-Module `M`.** -/
theorem sl3_irred_weyl_dimension {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M]
    {v : M} {μ : Module.Dual ℂ sl3CartanLie} (hv : IsHighestWeightVector sl3PosBase v μ)
    {p q : ℕ} (hp : μ (LieAlgebra.IsKilling.coroot sl3Alpha1.1) = (p : ℂ))
    (hq : μ (LieAlgebra.IsKilling.coroot sl3Alpha2.1) = (q : ℂ)) :
    Module.finrank ℂ M = (p + 1) * (q + 1) * (p + q + 2) / 2 ∧
    (Module.finrank ℂ M : ℚ) = suWeylDim 3 (sl3Weight p q) := by
  have hμ : μ = sl3DomWeight p q := eq_sl3DomWeight_of_apply (by rwa [sl3Alpha1_coroot] at hp) (by rwa [sl3Alpha2_coroot] at hq)
  exact sl3_equiv_weyl_dim (equivOfIsHighestWeightVector sl3PosBase (hμ ▸ hv) (hwVec_isHighestWeightVector p q))

/-- **Off-Cartan Quadratic Dynkin Trace Bridge for Every Finite-Dimensional Irreducible `sl₃(ℂ)`-Module `M`.** -/
theorem sl3_irred_trace_dynkin_eq_formula {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M]
    {v : M} {μ : Module.Dual ℂ sl3CartanLie} (hv : IsHighestWeightVector sl3PosBase v μ)
    {p q : ℕ} (hp : μ (LieAlgebra.IsKilling.coroot sl3Alpha1.1) = (p : ℂ))
    (hq : μ (LieAlgebra.IsKilling.coroot sl3Alpha2.1) = (q : ℂ)) (X Y : SL3) :
    LinearMap.trace ℂ M (LieModule.toEnd ℂ SL3 M X * LieModule.toEnd ℂ SL3 M Y) =
      2 * (suDynkinIndex 3 (sl3Weight p q) : ℂ) * Matrix.trace (X.val * Y.val) := by
  have hμ : μ = sl3DomWeight p q := eq_sl3DomWeight_of_apply (by rwa [sl3Alpha1_coroot] at hp) (by rwa [sl3Alpha2_coroot] at hq)
  exact sl3_equiv_quad_trace (equivOfIsHighestWeightVector sl3PosBase (hμ ▸ hv) (hwVec_isHighestWeightVector p q)) X Y

/-- **Off-Cartan Cubic Anomaly Trace Bridge for Every Finite-Dimensional Irreducible `sl₃(ℂ)`-Module `M`.** -/
theorem sl3_irred_trace_cubic_eq_formula {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M]
    {v : M} {μ : Module.Dual ℂ sl3CartanLie} (hv : IsHighestWeightVector sl3PosBase v μ)
    {p q : ℕ} (hp : μ (LieAlgebra.IsKilling.coroot sl3Alpha1.1) = (p : ℂ))
    (hq : μ (LieAlgebra.IsKilling.coroot sl3Alpha2.1) = (q : ℂ)) (X Y Z : SL3) :
    repSymCubicTraceK ℂ (LieModule.toEnd ℂ SL3 M) X Y Z =
      (suCubicAnomaly 3 (sl3Weight p q) : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z := by
  have hμ : μ = sl3DomWeight p q := eq_sl3DomWeight_of_apply (by rwa [sl3Alpha1_coroot] at hp) (by rwa [sl3Alpha2_coroot] at hq)
  exact sl3_equiv_cubic_trace (equivOfIsHighestWeightVector sl3PosBase (hμ ▸ hv) (hwVec_isHighestWeightVector p q)) X Y Z

/-- **Master Theorem — Full Cartan–Weyl Classification & Formula Bridge for ALL Finite-Dimensional
Irreducible `sl₃(ℂ)`-Modules:** every finite-dimensional irreducible `SL3`-module `M` has a unique
Dynkin label pair `(p, q) : ℕ × ℕ` such that `M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic p q` and its dimension,
quadratic trace, and symmetric cubic anomaly trace match `suWeylDim`, `suDynkinIndex`, and
`suCubicAnomaly` identically across all `X, Y, Z ∈ sl₃(ℂ)`. -/
theorem sl3_irred_classification_bridge_master
    {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule SL3 M] [LieModule ℂ SL3 M] [LieModule.IsIrreducible ℂ SL3 M] :
    ∃! pq : ℕ × ℕ,
      Nonempty (M ≃ₗ⁅ℂ, SL3⁆ SL3Harmonic pq.1 pq.2) ∧
      (Module.finrank ℂ M = (pq.1 + 1) * (pq.2 + 1) * (pq.1 + pq.2 + 2) / 2 ∧
       (Module.finrank ℂ M : ℚ) = suWeylDim 3 (sl3Weight pq.1 pq.2)) ∧
      (∀ X Y : SL3, LinearMap.trace ℂ M (LieModule.toEnd ℂ SL3 M X * LieModule.toEnd ℂ SL3 M Y) =
        2 * (suDynkinIndex 3 (sl3Weight pq.1 pq.2) : ℂ) * Matrix.trace (X.val * Y.val)) ∧
      (∀ X Y Z : SL3, repSymCubicTraceK ℂ (LieModule.toEnd ℂ SL3 M) X Y Z =
        (suCubicAnomaly 3 (sl3Weight pq.1 pq.2) : ℂ) * repSymCubicTraceK ℂ (slFundRep 3) X Y Z) := by
  obtain ⟨⟨p, q⟩, ⟨e⟩, huniq⟩ := sl3_irred_equiv_harmonic_unique (M := M)
  refine ⟨(p, q), ⟨⟨e⟩, sl3_equiv_weyl_dim e, sl3_equiv_quad_trace e, sl3_equiv_cubic_trace e⟩, ?_⟩
  rintro ⟨p', q'⟩ ⟨he', -, -, -⟩; exact huniq (p', q') he'

/-! ### 5. Sanity Checks (`(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`) -/

example : IsHighestWeightVector sl3PosBase (hwVec 0 0) (sl3DomWeight 0 0) ∧ Module.finrank ℂ (SL3Harmonic 0 0) = 1 :=
  ⟨hwVec_isHighestWeightVector 0 0, (sl3_irred_weyl_dimension (p := 0) (q := 0)
    (hwVec_isHighestWeightVector 0 0) (by simp [sl3Alpha1_coroot]) (by simp [sl3Alpha2_coroot])).1⟩
example : IsHighestWeightVector sl3PosBase (hwVec 1 0) (sl3DomWeight 1 0) ∧ Module.finrank ℂ (SL3Harmonic 1 0) = 3 :=
  ⟨hwVec_isHighestWeightVector 1 0, (sl3_irred_weyl_dimension (p := 1) (q := 0)
    (hwVec_isHighestWeightVector 1 0) (by simp [sl3Alpha1_coroot]) (by simp [sl3Alpha2_coroot])).1⟩
example : IsHighestWeightVector sl3PosBase (hwVec 0 1) (sl3DomWeight 0 1) ∧ Module.finrank ℂ (SL3Harmonic 0 1) = 3 :=
  ⟨hwVec_isHighestWeightVector 0 1, (sl3_irred_weyl_dimension (p := 0) (q := 1)
    (hwVec_isHighestWeightVector 0 1) (by simp [sl3Alpha1_coroot]) (by simp [sl3Alpha2_coroot])).1⟩
example : IsHighestWeightVector sl3PosBase (hwVec 1 1) (sl3DomWeight 1 1) ∧ Module.finrank ℂ (SL3Harmonic 1 1) = 8 :=
  ⟨hwVec_isHighestWeightVector 1 1, (sl3_irred_weyl_dimension (p := 1) (q := 1)
    (hwVec_isHighestWeightVector 1 1) (by simp [sl3Alpha1_coroot]) (by simp [sl3Alpha2_coroot])).1⟩

end
end EverythingIsALie.Lie.SL3IrredClassification
