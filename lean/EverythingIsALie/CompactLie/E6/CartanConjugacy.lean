/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.LieExp
import EverythingIsALie.CompactLie.General.HuntCartanConjugacy

/-!
# Orthonormal `O(78)` Adjoint Action, Hunt Variational Cartan Conjugacy & Chevalley Restriction

Builds on `CompactE6LieExp` and `HuntCartanConjugacy` to establish:
1. Orthonormal `78`-dimensional coordinate equivalence `e6CoordEquiv : E6LieAlg ≃ₗ[ℝ] (Fin 78 → ℝ)`
   with Cartan coordinates in slots `0..5`, continuous compact orthogonal adjoint action
   `e6AdO78 : CompactE6 →* Matrix.orthogonalGroup (Fin 78) ℝ`, and exact exponential bridge
   `e6AdO78_e6Exp_eq_exp_ad`.
2. Explicit diagonalization of `ad (e6OfCartan φ)` across all `78 = 6 + 18 + 54` coordinates,
   explicit dominant regular Weyl vector `e6RhoVec`, and exact centralizer regularity
   `e6_bracket_reg_eq_zero_iff`.
3. Hunt variational Cartan conjugacy (`e6_exists_conj_dominant_cartan`, `e6_exists_conj_cartan`),
   exponential maximal-torus conjugacy (`e6_exp_exists_conj_torus`), and Chevalley restriction
   injectivity (`e6_chevalley_restriction_injective`).
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Orthonormal 78D Coordinates `e6CoordEquiv` & Continuous Orthogonal Action `e6AdO78` -/

private def su3OffDiag (u : Fin 6 → ℝ) : su3Submodule :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  ⟨Matrix.of ![![0, s * ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)), s * ((u 2 : ℂ) + Complex.I * (u 3 : ℂ))],
               ![s * (-(u 0 : ℂ) + Complex.I * (u 1 : ℂ)), 0, s * ((u 4 : ℂ) + Complex.I * (u 5 : ℂ))],
               ![s * (-(u 2 : ℂ) + Complex.I * (u 3 : ℂ)), s * (-(u 4 : ℂ) + Complex.I * (u 5 : ℂ)), 0]],
   ⟨by ext i j; fin_cases i <;> fin_cases j <;> (simp [s, Matrix.conjTranspose_apply, Complex.conj_I]; try ring),
    by simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]⟩⟩

private lemma su3OffDiag_add (u v : Fin 6 → ℝ) : su3OffDiag (u + v) = su3OffDiag u + su3OffDiag v :=
  Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> (simp [su3OffDiag]; try ring)

private lemma su3OffDiag_smul (r : ℝ) (u : Fin 6 → ℝ) : su3OffDiag (r • u) = r • su3OffDiag u :=
  Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> (simp [su3OffDiag, Complex.real_smul]; try ring)

private lemma su3_diag_offDiag_trace (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) (u : Fin 6 → ℝ) :
    ((su3DiagLie a ha).1 * (su3OffDiag u).1).trace = 0 ∧ ((su3OffDiag u).1 * (su3DiagLie a ha).1).trace = 0 := by
  have h : ((su3DiagLie a ha).1 * (su3OffDiag u).1).trace = 0 := by
    simp [su3DiagLie, su3OffDiag, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Fin.sum_univ_three]
  exact ⟨h, by rw [Matrix.trace_mul_comm]; exact h⟩

private lemma su3OffDiag_trace_re (u v : Fin 6 → ℝ) :
    -((su3OffDiag u).1 * (su3OffDiag v).1).trace.re = dotProduct u v := by
  simp only [su3OffDiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im,
    dotProduct, Fin.sum_univ_six]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring

/-- Explicit index packing `(Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ (Fin 3 × Fin 3 × Fin 3 × Fin 2)) ≃ Fin 78`. -/
def e6Idx78 : (Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ (Fin 3 × Fin 3 × Fin 3 × Fin 2)) ≃ Fin 78 :=
  let e54 : (Fin 3 × Fin 3 × Fin 3 × Fin 2) ≃ Fin 54 :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
      ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)
  { toFun := fun
      | Sum.inl k => ⟨k.1, by omega⟩
      | Sum.inr (Sum.inl k) => ⟨6 + k.1, by omega⟩
      | Sum.inr (Sum.inr (Sum.inl k)) => ⟨12 + k.1, by omega⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => ⟨18 + k.1, by omega⟩
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr p))) => ⟨24 + (e54 p).1, by have := (e54 p).2; omega⟩
    invFun := fun i =>
      if h0 : i.1 < 6 then Sum.inl ⟨i.1, h0⟩
      else if h1 : i.1 < 12 then Sum.inr (Sum.inl ⟨i.1 - 6, by omega⟩)
      else if h2 : i.1 < 18 then Sum.inr (Sum.inr (Sum.inl ⟨i.1 - 12, by omega⟩))
      else if h3 : i.1 < 24 then Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i.1 - 18, by omega⟩)))
      else Sum.inr (Sum.inr (Sum.inr (Sum.inr (e54.symm ⟨i.1 - 24, by omega⟩))))
    left_inv := fun x => by
      rcases x with k | k | k | k | p
      · simp [k.2]
      · dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; congr 2; ext; dsimp; omega
      · dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; congr 3; ext; dsimp; omega
      · dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; congr 4; ext; dsimp; omega
      · dsimp only; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        congr 4; exact (congrArg e54.symm (Fin.ext (by dsimp; omega))).trans (e54.symm_apply_apply p)
    right_inv := fun i => by
      dsimp only; split_ifs
      · rfl
      · ext; dsimp; omega
      · ext; dsimp; omega
      · ext; dsimp; omega
      · ext; dsimp only; rw [show (e54 (e54.symm ⟨i.1 - 24, by omega⟩)).1 = i.1 - 24 by simp]; omega }

def e6CoordCartan (x : Fin 78 → ℝ) : Fin 6 → ℝ := fun k => x (e6Idx78 (Sum.inl k))
def e6CoordU1 (x : Fin 78 → ℝ) : Fin 6 → ℝ := fun k => x (e6Idx78 (Sum.inr (Sum.inl k)))
def e6CoordU2 (x : Fin 78 → ℝ) : Fin 6 → ℝ := fun k => x (e6Idx78 (Sum.inr (Sum.inr (Sum.inl k))))
def e6CoordU3 (x : Fin 78 → ℝ) : Fin 6 → ℝ := fun k => x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
private def e6CoordT (x : Fin 78 → ℝ) : TriTensor := fun a b c =>
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 0)))))) : ℂ) +
    Complex.I * (x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1)))))) : ℂ))

private lemma su3DiagLie_congr {a b : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (h : a = b) :
    su3DiagLie a ha = su3DiagLie b hb := by subst h; rfl

private lemma su3DiagLie_add_eq {a b : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (hab : (a + b) 0 + (a + b) 1 + (a + b) 2 = 0) : su3DiagLie (a + b) hab = su3DiagLie a ha + su3DiagLie b hb :=
  Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [su3DiagLie, h]; ring

private lemma su3DiagLie_smul_eq (r : ℝ) {a : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0)
    (hra : (r • a) 0 + (r • a) 1 + (r • a) 2 = 0) : su3DiagLie (r • a) hra = r • su3DiagLie a ha :=
  Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [su3DiagLie, Complex.real_smul, h]; ring

private def e6CoordToParam : (Fin 78 → ℝ) →ₗ[ℝ] ((su3Submodule × su3Submodule × su3Submodule) × TriTensor) where
  toFun x :=
    ((su3DiagLie (e6TriA (e6CartanToV (e6CoordCartan x))) (e6TriA_sum _) + su3OffDiag (e6CoordU1 x),
      su3DiagLie (e6TriB (e6CartanToV (e6CoordCartan x))) (e6TriB_sum _) + su3OffDiag (e6CoordU2 x),
      su3DiagLie (e6TriC (e6CartanToV (e6CoordCartan x))) (e6TriC_sum _) + su3OffDiag (e6CoordU3 x)), e6CoordT x)
  map_add' x y := by
    have hV : e6CartanToV (e6CoordCartan (x + y)) = e6CartanToV (e6CoordCartan x) + e6CartanToV (e6CoordCartan y) :=
      funext fun k => by fin_cases k <;> (simp [e6CartanToV, e6CoordCartan]; try ring)
    have hA : e6TriA (e6CartanToV (e6CoordCartan (x + y))) = e6TriA (e6CartanToV (e6CoordCartan x)) + e6TriA (e6CartanToV (e6CoordCartan y)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriA]; ring)
    have hB : e6TriB (e6CartanToV (e6CoordCartan (x + y))) = e6TriB (e6CartanToV (e6CoordCartan x)) + e6TriB (e6CartanToV (e6CoordCartan y)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)
    have hC : e6TriC (e6CartanToV (e6CoordCartan (x + y))) = e6TriC (e6CartanToV (e6CoordCartan x)) + e6TriC (e6CartanToV (e6CoordCartan y)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun a => funext fun b => funext fun c => by simp [e6CoordT]; ring)
    · change _ = (_ + _) + (_ + _); rw [su3DiagLie_congr _ (hA ▸ e6TriA_sum _) hA, su3DiagLie_add_eq (e6TriA_sum _) (e6TriA_sum _), show e6CoordU1 (x + y) = e6CoordU1 x + e6CoordU1 y from rfl, su3OffDiag_add]; abel_nf
    · change _ = (_ + _) + (_ + _); rw [su3DiagLie_congr _ (hB ▸ e6TriB_sum _) hB, su3DiagLie_add_eq (e6TriB_sum _) (e6TriB_sum _), show e6CoordU2 (x + y) = e6CoordU2 x + e6CoordU2 y from rfl, su3OffDiag_add]; abel_nf
    · change _ = (_ + _) + (_ + _); rw [su3DiagLie_congr _ (hC ▸ e6TriC_sum _) hC, su3DiagLie_add_eq (e6TriC_sum _) (e6TriC_sum _), show e6CoordU3 (x + y) = e6CoordU3 x + e6CoordU3 y from rfl, su3OffDiag_add]; abel_nf
  map_smul' r x := by
    have hV : e6CartanToV (e6CoordCartan (r • x)) = r • e6CartanToV (e6CoordCartan x) :=
      funext fun k => by fin_cases k <;> (simp [e6CartanToV, e6CoordCartan]; try ring)
    have hA : e6TriA (e6CartanToV (e6CoordCartan (r • x))) = r • e6TriA (e6CartanToV (e6CoordCartan x)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriA]; ring)
    have hB : e6TriB (e6CartanToV (e6CoordCartan (r • x))) = r • e6TriB (e6CartanToV (e6CoordCartan x)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriB, e6TriA]; ring)
    have hC : e6TriC (e6CartanToV (e6CoordCartan (r • x))) = r • e6TriC (e6CartanToV (e6CoordCartan x)) := funext fun k => by rw [hV]; fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA]; ring)
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (funext fun a => funext fun b => funext fun c => by simp [e6CoordT, Complex.real_smul]; ring)
    · change _ = r • (_ + _); rw [su3DiagLie_congr _ (hA ▸ e6TriA_sum _) hA, su3DiagLie_smul_eq r (e6TriA_sum _), show e6CoordU1 (r • x) = r • e6CoordU1 x from rfl, su3OffDiag_smul, smul_add]
    · change _ = r • (_ + _); rw [su3DiagLie_congr _ (hB ▸ e6TriB_sum _) hB, su3DiagLie_smul_eq r (e6TriB_sum _), show e6CoordU2 (r • x) = r • e6CoordU2 x from rfl, su3OffDiag_smul, smul_add]
    · change _ = r • (_ + _); rw [su3DiagLie_congr _ (hC ▸ e6TriC_sum _) hC, su3DiagLie_smul_eq r (e6TriC_sum _), show e6CoordU3 (r • x) = r • e6CoordU3 x from rfl, su3OffDiag_smul, smul_add]

/-- Orthonormal embedding `ℝ⁷⁸ →ₗ[ℝ] E6LieAlg` with Cartan coordinates in slots `0..5`. -/
def e6FromCoord : (Fin 78 → ℝ) →ₗ[ℝ] E6LieAlg := e6ParamEquiv.toLinearMap.comp e6CoordToParam

lemma e6Inner_e6FromCoord (x y : Fin 78 → ℝ) :
    e6Inner (e6FromCoord x).1 (e6FromCoord y).1 = dotProduct x y := by
  have hval (z : Fin 78 → ℝ) : (e6FromCoord z).1 = e6ParamMat (e6CoordToParam z).1.1.1 (e6CoordToParam z).1.2.1.1 (e6CoordToParam z).1.2.2.1 (e6CoordToParam z).2 := rfl
  rw [hval x, hval y, e6Inner_e6ParamMat]
  simp only [e6CoordToParam, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, (su3_diag_offDiag_trace _ _ _).1, (su3_diag_offDiag_trace _ _ _).2, add_zero, zero_add]
  have hdiag : -(((su3DiagLie (e6TriA (e6CartanToV (e6CoordCartan x))) (e6TriA_sum _)).1 * (su3DiagLie (e6TriA (e6CartanToV (e6CoordCartan y))) (e6TriA_sum _)).1).trace +
      ((su3DiagLie (e6TriB (e6CartanToV (e6CoordCartan x))) (e6TriB_sum _)).1 * (su3DiagLie (e6TriB (e6CartanToV (e6CoordCartan y))) (e6TriB_sum _)).1).trace +
      ((su3DiagLie (e6TriC (e6CartanToV (e6CoordCartan x))) (e6TriC_sum _)).1 * (su3DiagLie (e6TriC (e6CartanToV (e6CoordCartan y))) (e6TriC_sum _)).1).trace).re = dotProduct (e6CoordCartan x) (e6CoordCartan y) := by
    simpa [e6OfCartan, e6Inner_e6ParamMat] using e6Inner_ofCartan (e6CoordCartan x) (e6CoordCartan y)
  have hT (a b c : Fin 3) : 2 * (star (e6CoordT x a b c) * e6CoordT y a b c).re =
      x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 0)))))) * y (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 0)))))) +
      x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1)))))) * y (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1)))))) := by
    simp only [e6CoordT, Complex.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hdot : dotProduct x y = dotProduct (e6CoordCartan x) (e6CoordCartan y) + dotProduct (e6CoordU1 x) (e6CoordU1 y) +
      dotProduct (e6CoordU2 x) (e6CoordU2 y) + dotProduct (e6CoordU3 x) (e6CoordU3 y) + ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 0)))))) * y (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 0)))))) +
         x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1)))))) * y (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (a, b, c, 1))))))) := by
    unfold dotProduct; rw [← Equiv.sum_comp e6Idx78]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, e6CoordCartan, e6CoordU1, e6CoordU2, e6CoordU3]; ring
  rw [hdot, ← hdiag, ← su3OffDiag_trace_re, ← su3OffDiag_trace_re, ← su3OffDiag_trace_re]; simp_rw [Finset.mul_sum, hT, Complex.add_re]; ring

private lemma e6FromCoord_bijective : Function.Bijective e6FromCoord := by
  have hinj : Function.Injective e6FromCoord := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h0 : dotProduct x x = 0 := by rw [← e6Inner_e6FromCoord, hx]; simp [e6Inner]
    funext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (x k)).mp h0 i (Finset.mem_univ i))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun, finrank_E6LieAlg])).mp hinj⟩

/-- **Orthonormal Coordinate Isomorphism `e6CoordEquiv : E6LieAlg ≃ₗ[ℝ] (Fin 78 → ℝ)`.** -/
def e6CoordEquiv : E6LieAlg ≃ₗ[ℝ] (Fin 78 → ℝ) := (LinearEquiv.ofBijective e6FromCoord e6FromCoord_bijective).symm

lemma e6CoordEquiv_symm_eq (x : Fin 78 → ℝ) : e6CoordEquiv.symm x = e6FromCoord x := rfl

lemma e6Inner_eq_dotProduct_coord (X Y : E6LieAlg) :
    e6Inner X.1 Y.1 = dotProduct (e6CoordEquiv X) (e6CoordEquiv Y) := by
  have h := e6Inner_e6FromCoord (e6CoordEquiv X) (e6CoordEquiv Y)
  rw [← e6CoordEquiv_symm_eq, ← e6CoordEquiv_symm_eq, e6CoordEquiv.symm_apply_apply, e6CoordEquiv.symm_apply_apply] at h; exact h

/-- Embedding of `ℝ⁶` into the first 6 coordinates of `ℝ⁷⁸` matching `e6OfCartan`. -/
def e6CartanEmbed (φ : Fin 6 → ℝ) : Fin 78 → ℝ := fun i =>
  match e6Idx78.symm i with | Sum.inl k => φ k | _ => 0

lemma e6CoordEquiv_ofCartan (φ : Fin 6 → ℝ) : e6CoordEquiv (e6OfCartan φ) = e6CartanEmbed φ := by
  apply e6CoordEquiv.symm.injective; rw [e6CoordEquiv.symm_apply_apply, e6CoordEquiv_symm_eq]
  have h0u : su3OffDiag 0 = 0 := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [su3OffDiag]
  have h0T : e6CoordT (e6CartanEmbed φ) = 0 := funext fun a => funext fun b => funext fun c => by simp [e6CoordT, e6CartanEmbed]
  have hC : e6CoordCartan (e6CartanEmbed φ) = φ := funext fun k => by simp [e6CoordCartan, e6CartanEmbed]
  have hU : e6CoordU1 (e6CartanEmbed φ) = 0 ∧ e6CoordU2 (e6CartanEmbed φ) = 0 ∧ e6CoordU3 (e6CartanEmbed φ) = 0 :=
    ⟨funext fun k => by simp [e6CoordU1, e6CartanEmbed], funext fun k => by simp [e6CoordU2, e6CartanEmbed], funext fun k => by simp [e6CoordU3, e6CartanEmbed]⟩
  refine Subtype.ext ?_
  change e6ParamMat _ _ _ 0 = e6ParamMat (e6CoordToParam _).1.1.1 (e6CoordToParam _).1.2.1.1 (e6CoordToParam _).1.2.2.1 (e6CoordToParam _).2
  simp only [e6CoordToParam, LinearMap.coe_mk, AddHom.coe_mk, hC, hU.1, hU.2.1, hU.2.2, h0T, h0u, add_zero]

/-- Orthogonal `78 × 78` adjoint representation matrix of `g : CompactE6`. -/
def e6AdMat78 (g : CompactE6) : Matrix (Fin 78) (Fin 78) ℝ :=
  Matrix.of fun i j => e6CoordEquiv (e6Ad g (e6CoordEquiv.symm (Pi.single j 1))) i

private def e6AdLin (g : CompactE6) : E6LieAlg →ₗ[ℝ] E6LieAlg where
  toFun A := e6Ad g A
  map_add' A B := Subtype.ext (by simp [e6Ad, Matrix.mul_add, Matrix.add_mul])
  map_smul' r A := Subtype.ext (by simp [e6Ad])

lemma e6AdMat78_mulVec (g : CompactE6) (x : Fin 78 → ℝ) :
    e6AdMat78 g *ᵥ x = e6CoordEquiv (e6Ad g (e6CoordEquiv.symm x)) := by
  let L : (Fin 78 → ℝ) →ₗ[ℝ] (Fin 78 → ℝ) := (e6CoordEquiv.toLinearMap.comp (e6AdLin g)).comp e6CoordEquiv.symm.toLinearMap
  have hx : x = ∑ j : Fin 78, x j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  change e6AdMat78 g *ᵥ x = L x; conv_rhs => rw [hx, map_sum]
  simp_rw [map_smul]; funext i; simp [e6AdMat78, L, e6AdLin, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- **Continuous Orthogonal Adjoint Action `e6AdO78 : CompactE6 →* O(78)`.** -/
def e6AdO78 : CompactE6 →* Matrix.orthogonalGroup (Fin 78) ℝ where
  toFun g := ⟨e6AdMat78 g, by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    have h := e6Inner_conj g (e6CoordEquiv.symm (Pi.single j 1)).1 (e6CoordEquiv.symm (Pi.single i 1)).1
    change e6Inner (e6Ad g _).1 (e6Ad g _).1 = e6Inner _ _ at h
    rw [e6Inner_eq_dotProduct_coord, e6Inner_eq_dotProduct_coord, ← e6AdMat78_mulVec, ← e6AdMat78_mulVec,
      e6CoordEquiv.apply_symm_apply, e6CoordEquiv.apply_symm_apply, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h⟩
  map_one' := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e6AdMat78 1 *ᵥ Pi.single j 1 = (1 : Matrix (Fin 78) (Fin 78) ℝ) *ᵥ Pi.single j 1
    rw [e6AdMat78_mulVec, Matrix.one_mulVec,
      show e6Ad 1 (e6CoordEquiv.symm (Pi.single j 1)) = e6CoordEquiv.symm (Pi.single j 1) from Subtype.ext (by simp [e6Ad]),
      e6CoordEquiv.apply_symm_apply]
  map_mul' g h := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e6AdMat78 (g * h) *ᵥ Pi.single j 1 = (e6AdMat78 g * e6AdMat78 h) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, e6AdMat78_mulVec, e6AdMat78_mulVec, e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply]
    congr 1; exact Subtype.ext (by
      change (g.1.1 * h.1.1) * _ * (g.1.1 * h.1.1)ᴴ = g.1.1 * (h.1.1 * _ * h.1.1ᴴ) * g.1.1ᴴ
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc])

lemma continuous_e6AdO78 : Continuous e6AdO78 := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have hval : (fun g : CompactE6 => e6AdMat78 g i j) = fun g : CompactE6 =>
      e6Inner (e6CoordEquiv.symm (Pi.single i 1)).1 (e6Ad g (e6CoordEquiv.symm (Pi.single j 1))).1 := funext fun g => by
    rw [e6Inner_eq_dotProduct_coord, e6CoordEquiv.apply_symm_apply]; simp [e6AdMat78, dotProduct, Pi.single_apply]
  rw [hval]
  have hcont_mat : Continuous (fun g : CompactE6 => g.1.1) := continuous_subtype_val.comp continuous_subtype_val
  have hcont_ad : Continuous (fun g : CompactE6 => (e6Ad g (e6CoordEquiv.symm (Pi.single j 1))).1) :=
    ((hcont_mat.mul continuous_const).mul (continuous_pi fun a => continuous_pi fun b =>
      Complex.continuous_conj.comp ((continuous_apply a).comp ((continuous_apply b).comp hcont_mat))))
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_finsetSum _ fun k _ =>
    (continuous_apply k).comp ((continuous_apply k).comp (continuous_const.mul hcont_ad))))

lemma isCompact_range_e6AdO78 : IsCompact (e6AdO78.range : Set (Matrix.orthogonalGroup (Fin 78) ℝ)) :=
  isCompact_range continuous_e6AdO78

/-- Transported Lie bracket on `ℝ⁷⁸` via `e6CoordEquiv`. -/
def e6Bracket78 (x y : Fin 78 → ℝ) : Fin 78 → ℝ :=
  e6CoordEquiv (e6Bracket (e6CoordEquiv.symm x) (e6CoordEquiv.symm y))

lemma e6Bracket78_add_right (x y₁ y₂ : Fin 78 → ℝ) : e6Bracket78 x (y₁ + y₂) = e6Bracket78 x y₁ + e6Bracket78 x y₂ := by
  simp only [e6Bracket78, ← map_add]; congr 1
  exact Subtype.ext (by simp [e6Bracket, Matrix.mul_add, Matrix.add_mul]; abel)
lemma e6Bracket78_smul_right (c : ℝ) (x y : Fin 78 → ℝ) : e6Bracket78 x (c • y) = c • e6Bracket78 x y := by
  simp only [e6Bracket78, ← map_smul]; congr 1; exact Subtype.ext (by simp [e6Bracket, smul_sub])
lemma e6Bracket78_skew (x y : Fin 78 → ℝ) : e6Bracket78 x y = -e6Bracket78 y x := by
  simp only [e6Bracket78, ← map_neg]; congr 1; exact Subtype.ext (by simp [e6Bracket])
lemma e6Bracket78_ad_skew (x y z : Fin 78 → ℝ) :
    dotProduct (e6Bracket78 x y) z = -dotProduct y (e6Bracket78 x z) := by
  have h := e6Inner_bracket_skew (e6CoordEquiv.symm x).1 (e6CoordEquiv.symm y).1 (e6CoordEquiv.symm z).1
  change e6Inner (e6Bracket _ _).1 _ = -e6Inner _ (e6Bracket _ _).1 at h
  rw [e6Inner_eq_dotProduct_coord, e6Inner_eq_dotProduct_coord, e6CoordEquiv.apply_symm_apply, e6CoordEquiv.apply_symm_apply] at h; exact h

/-- Exact Hunt exponential bridge: `(e6AdO78 (e6Exp Z t)).1 *ᵥ v = exp(t • ad Z) v`. -/
theorem e6AdO78_e6Exp_eq_exp_ad (Z : E6LieAlg) (t : ℝ) (v : Fin 78 → ℝ) :
    (e6AdO78 (e6Exp Z t)).1 *ᵥ v =
      NormedSpace.exp (t • adCLMOf e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right (e6CoordEquiv Z)) v := by
  let A := adCLMOf e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right (e6CoordEquiv Z)
  set Y : E6LieAlg := e6CoordEquiv.symm v
  have hcur (s : ℝ) : (e6AdO78 (e6Exp Z s)).1 *ᵥ v = e6CoordEquiv (e6Ad (e6Exp Z s) Y) := by
    change e6AdMat78 (e6Exp Z s) *ᵥ v = _; rw [e6AdMat78_mulVec]
  have hA (s : ℝ) : (e6Ad (e6Exp Z s) Y).1 = e6ExpMat Z.1 s * Y.1 * e6ExpMat Z.1 (-s) := by
    have hinv : (e6ExpMat Z.1 s)ᴴ = e6ExpMat Z.1 (-s) := by
      have h1 : (e6Exp Z s)⁻¹ = e6Exp Z (-s) := inv_eq_of_mul_eq_one_right (by rw [← e6Exp_add, add_neg_cancel, e6Exp_zero])
      simpa [e6Exp, unit_inv_val, Matrix.star_eq_conjTranspose] using congrArg (fun g : CompactE6 => g.1.1) h1
    simp [e6Ad, e6Exp, hinv]
  have hderiv_cur (s : ℝ) : HasDerivAt (fun r => (e6AdO78 (e6Exp Z r)).1 *ᵥ v) (A ((e6AdO78 (e6Exp Z s)).1 *ᵥ v)) s := by
    have hmat_deriv (a b : Fin 27) : HasDerivAt (fun r => (e6Ad (e6Exp Z r) Y).1 a b) ((e6Bracket Z (e6Ad (e6Exp Z s) Y)).1 a b) s := by
      have hE (p q : Fin 27) : HasDerivAt (fun r => e6ExpMat Z.1 r p q) ((Z.1 * e6ExpMat Z.1 s) p q) s :=
        (hasDerivAt_pi.mp (hasDerivAt_e6ExpCLM_apply Z.1 (Pi.single q 1) s) p).congr_deriv
          (by rw [← e6ExpMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl)
      have hEn (p q : Fin 27) : HasDerivAt (fun r => e6ExpMat Z.1 (-r) p q) ((-(e6ExpMat Z.1 (-s) * Z.1)) p q) s :=
        (hasDerivAt_pi.mp ((ContinuousLinearMap.apply ℝ Vec27C (Pi.single q 1)).hasFDerivAt.comp_hasDerivAt s
          (hasDerivAt_e6ExpCLM_neg Z.1 s)) p).congr_deriv
          (by change -(e6ExpCLM Z.1 (-s) (Z.1 *ᵥ Pi.single q 1) p) = _
              rw [← e6ExpMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl)
      have hEntry (r : ℝ) : (e6Ad (e6Exp Z r) Y).1 a b = ∑ p : Fin 27, ∑ q : Fin 27, e6ExpMat Z.1 r a p * Y.1 p q * e6ExpMat Z.1 (-r) q b := by
        rw [hA]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [show (fun r => (e6Ad (e6Exp Z r) Y).1 a b) = _ from funext hEntry]
      refine (HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ((hE a p).mul_const (Y.1 p q)).mul (hEn q b)).congr_deriv ?_
      simp only [e6Bracket, hA, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, mul_neg,
        Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
      simp_rw [Finset.sum_add_distrib]; rw [sub_eq_add_neg]; congr 1
      · conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_neg_distrib]; exact congrArg Neg.neg (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring)
    refine hasDerivAt_pi.mpr fun i => ?_
    have hi (r : ℝ) : ((e6AdO78 (e6Exp Z r)).1 *ᵥ v) i = e6Inner (e6CoordEquiv.symm (Pi.single i 1)).1 (e6Ad (e6Exp Z r) Y).1 := by
      rw [hcur, e6Inner_eq_dotProduct_coord, e6CoordEquiv.apply_symm_apply]; simp [dotProduct, Pi.single_apply]
    have hi' : A ((e6AdO78 (e6Exp Z s)).1 *ᵥ v) i = e6Inner (e6CoordEquiv.symm (Pi.single i 1)).1 (e6Bracket Z (e6Ad (e6Exp Z s) Y)).1 := by
      simp only [A, adCLMOf_apply, e6Bracket78, hcur, e6CoordEquiv.symm_apply_apply]
      rw [e6Inner_eq_dotProduct_coord, e6CoordEquiv.apply_symm_apply]; simp [dotProduct, Pi.single_apply]
    rw [show (fun r => ((e6AdO78 (e6Exp Z r)).1 *ᵥ v) i) = _ from funext hi, hi']
    set B : Mat27C := (e6CoordEquiv.symm (Pi.single i 1)).1
    have h1 : HasDerivAt (fun r => ∑ a : Fin 27, ∑ b : Fin 27, B a b * (e6Ad (e6Exp Z r) Y).1 b a)
        (∑ a : Fin 27, ∑ b : Fin 27, B a b * (e6Bracket Z (e6Ad (e6Exp Z s) Y)).1 b a) s :=
      HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (hmat_deriv b a).const_mul (B a b)
    simpa [e6Inner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h1).const_mul (-(1 / 6 : ℝ))
  let G (s : ℝ) : Fin 78 → ℝ := NormedSpace.exp ((-s) • A) ((e6AdO78 (e6Exp Z s)).1 *ᵥ v)
  have hcomm (s : ℝ) : NormedSpace.exp (s • A) * A = A * NormedSpace.exp (s • A) :=
    (Commute.exp_left (show Commute (s • A) A by ext w; simp)).eq
  have hneg (s : ℝ) : HasDerivAt (fun r => NormedSpace.exp ((-r) • A)) (-(NormedSpace.exp ((-s) • A) * A)) s :=
    ((hasDerivAt_exp_smul_const' A (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← hcomm (-s), neg_one_smul])
  have hG (s : ℝ) : HasDerivAt G 0 s := ((hneg s).clm_apply (hderiv_cur s)).congr_deriv (by simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  have h0 : G 0 = v := by
    simp only [G, neg_zero, show (0 : ℝ) • A = 0 by ext w; simp, NormedSpace.exp_zero, one_apply_eq_self, e6Exp_zero, map_one]
    exact Matrix.one_mulVec v
  rw [h0] at hconst
  have hinv_exp : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    let F (u : ℝ) : (Fin 78 → ℝ) →L[ℝ] (Fin 78 → ℝ) := NormedSpace.exp (u • A) * NormedSpace.exp ((-u) • A)
    have hF (u : ℝ) : HasDerivAt F 0 u :=
      (((hasDerivAt_exp_smul_const' A u).congr_deriv (hcomm u).symm).mul (hneg u)).congr_deriv
        (by rw [mul_assoc, ← mul_add, ← hcomm (-u), add_neg_cancel, mul_zero])
    simpa [F, show (0 : ℝ) • A = 0 by ext w; simp, NormedSpace.exp_zero] using
      is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) (fun u => (hF u).deriv) t 0
  have h1 := congrArg (fun u => NormedSpace.exp (t • A) u) hconst
  rw [show NormedSpace.exp (t • A) (G t) = (e6AdO78 (e6Exp Z t)).1 *ᵥ v by
    change (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) _ = _; rw [hinv_exp]; rfl] at h1
  exact h1

/-! ### 2. Explicit Cartan Adjoint Diagonalization, Regular Weyl Vector `e6RhoVec` & Centralizer Regularity -/

/-- Exact `ℝ⁷⁸` action of `ad (e6OfCartan φ)` across the `6` Cartan + `36` root-plane pairs. -/
def e6CartanAdVec (φ : Fin 6 → ℝ) (x : Fin 78 → ℝ) : Fin 78 → ℝ :=
  let v := e6CartanToV φ; let a := e6TriA v; let b := e6TriB v; let c := e6TriC v
  let rot6 (d : Fin 3 → ℝ) (u : Fin 6 → ℝ) : Fin 6 → ℝ :=
    ![-(d 0 - d 1) * u 1, (d 0 - d 1) * u 0, -(d 0 - d 2) * u 3, (d 0 - d 2) * u 2, -(d 1 - d 2) * u 5, (d 1 - d 2) * u 4]
  fun i => match e6Idx78.symm i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl k) => rot6 a (e6CoordU1 x) k
    | Sum.inr (Sum.inr (Sum.inl k)) => rot6 b (e6CoordU2 x) k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => rot6 c (e6CoordU3 x) k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, m)))) =>
      let w := a j + b k + c l
      if m = 0 then -w * x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, 1))))))
      else w * x (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, 0))))))

private lemma tri_diag_comm_blk (a b c : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0)
    (X₁ X₂ M₁ M₂ M₃ : Mat3C) (T₁ T₂ : TriTensor) (r s : Fin 3) :
    let Da : Mat3C := Matrix.diagonal fun k => Complex.I * (a k : ℂ)
    let Db : Mat3C := Matrix.diagonal fun k => Complex.I * (b k : ℂ)
    let Dc : Mat3C := Matrix.diagonal fun k => Complex.I * (c k : ℂ)
    let L (S : TriTensor) (B : Mat3C) : Mat3C := Matrix.of fun i j => ∑ p, ∑ q, ∑ k, triEps j p q * S i p k * B q k
    let H (S : TriTensor) (C : Mat3C) : Mat3C := Matrix.of fun i j => ∑ p, ∑ q, ∑ k, triEps q p i * star (S p j k) * C k q
    (Da * (X₁ * M₁ - M₁ * X₂ + (L T₁ M₂ - H T₂ M₃)) - (X₁ * M₁ - M₁ * X₂ + (L T₁ M₂ - H T₂ M₃)) * Db -
      (X₁ * (Da * M₁ - M₁ * Db) - (Da * M₁ - M₁ * Db) * X₂ + (L T₁ (Db * M₂ - M₂ * Dc) - H T₂ (Dc * M₃ - M₃ * Da)))) r s =
    ((Da * X₁ - X₁ * Da) * M₁ - M₁ * (Db * X₂ - X₂ * Db) +
      (L (fun i p k => Complex.I * ((a i + b p + c k : ℝ) : ℂ) * T₁ i p k) M₂ -
       H (fun p j k => Complex.I * ((a p + b j + c k : ℝ) : ℂ) * T₂ p j k) M₃)) r s := by
  intro Da Db Dc L H
  have heps (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0) (j p q : Fin 3) :
      triEps j p q * ((d p : ℂ) + (d j : ℂ) + (d q : ℂ)) = 0 := by
    have h : (d 0 : ℂ) + (d 1 : ℂ) + (d 2 : ℂ) = 0 := by exact_mod_cast hd
    fin_cases j <;> fin_cases p <;> fin_cases q <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triEps, triEpsZ]; norm_num)
    all_goals first | linear_combination h | linear_combination -h
  have h1 : (Da * (X₁ * M₁ - M₁ * X₂) - (X₁ * M₁ - M₁ * X₂) * Db - (X₁ * (Da * M₁ - M₁ * Db) - (Da * M₁ - M₁ * Db) * X₂)) r s =
      ((Da * X₁ - X₁ * Da) * M₁ - M₁ * (Db * X₂ - X₂ * Db)) r s := by
    have hm : Da * (X₁ * M₁ - M₁ * X₂) - (X₁ * M₁ - M₁ * X₂) * Db - (X₁ * (Da * M₁ - M₁ * Db) - (Da * M₁ - M₁ * Db) * X₂) =
        (Da * X₁ - X₁ * Da) * M₁ - M₁ * (Db * X₂ - X₂ * Db) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hm]
  have h2 : (Da * L T₁ M₂ - L T₁ M₂ * Db - L T₁ (Db * M₂ - M₂ * Dc)) r s =
      L (fun i p k => Complex.I * ((a i + b p + c k : ℝ) : ℂ) * T₁ i p k) M₂ r s := by
    simp only [Da, Db, Dc, L, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
    push_cast; linear_combination -Complex.I * T₁ r p k * M₂ q k * heps b hb s p q
  have h3 : (Da * H T₂ M₃ - H T₂ M₃ * Db - H T₂ (Dc * M₃ - M₃ * Da)) r s =
      H (fun p j k => Complex.I * ((a p + b j + c k : ℝ) : ℂ) * T₂ p j k) M₃ r s := by
    simp only [Da, Db, Dc, H, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
    push_cast; linear_combination Complex.I * (starRingEnd ℂ) (T₂ p s k) * M₃ k q * heps a ha q p r
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply, Matrix.sub_apply] at h1 h2 h3 ⊢
  linear_combination h1 + h2 - h3

theorem e6Bracket78_ofCartan (φ : Fin 6 → ℝ) (x : Fin 78 → ℝ) :
    e6Bracket78 (e6CoordEquiv (e6OfCartan φ)) x = e6CartanAdVec φ x := by
  apply e6CoordEquiv.symm.injective
  rw [e6Bracket78, e6CoordEquiv.symm_apply_apply, e6CoordEquiv.symm_apply_apply, e6CoordEquiv_symm_eq, e6CoordEquiv_symm_eq]
  set v := e6CartanToV φ; set a := e6TriA v; set b := e6TriB v; set c := e6TriC v
  have ha_sum := e6TriA_sum v; have hb_sum := e6TriB_sum v; have hc_sum := e6TriC_sum v
  have htri_comm (X₁ X₂ X₃ : Mat3C) (T : TriTensor) :
      e6ParamMat (su3DiagLie a ha_sum).1 (su3DiagLie b hb_sum).1 (su3DiagLie c hc_sum).1 0 * e6ParamMat X₁ X₂ X₃ T -
      e6ParamMat X₁ X₂ X₃ T * e6ParamMat (su3DiagLie a ha_sum).1 (su3DiagLie b hb_sum).1 (su3DiagLie c hc_sum).1 0 =
      e6ParamMat ((su3DiagLie a ha_sum).1 * X₁ - X₁ * (su3DiagLie a ha_sum).1)
        ((su3DiagLie b hb_sum).1 * X₂ - X₂ * (su3DiagLie b hb_sum).1)
        ((su3DiagLie c hc_sum).1 * X₃ - X₃ * (su3DiagLie c hc_sum).1)
        (fun j k l => Complex.I * ((a j + b k + c l : ℝ) : ℂ) * T j k l) := by
    refine Matrix.ext_of_mulVec_single fun idx => ?_
    have hsub (u w : Vec27C) : albertToTri (u - w) = albertToTri u - albertToTri w := by
      rw [sub_eq_add_neg, albertToTri_add, show albertToTri (-w) = -albertToTri w by simpa using albertToTri_smul (-1) w, ← sub_eq_add_neg]
    have hEq : albertToTri ((e6ParamMat (su3DiagLie a ha_sum).1 (su3DiagLie b hb_sum).1 (su3DiagLie c hc_sum).1 0 * e6ParamMat X₁ X₂ X₃ T -
        e6ParamMat X₁ X₂ X₃ T * e6ParamMat (su3DiagLie a ha_sum).1 (su3DiagLie b hb_sum).1 (su3DiagLie c hc_sum).1 0) *ᵥ Pi.single idx 1) =
        albertToTri (e6ParamMat ((su3DiagLie a ha_sum).1 * X₁ - X₁ * (su3DiagLie a ha_sum).1)
          ((su3DiagLie b hb_sum).1 * X₂ - X₂ * (su3DiagLie b hb_sum).1)
          ((su3DiagLie c hc_sum).1 * X₃ - X₃ * (su3DiagLie c hc_sum).1)
          (fun j k l => Complex.I * ((a j + b k + c l : ℝ) : ℂ) * T j k l) *ᵥ Pi.single idx 1) := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsub]
      simp only [e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _), albertToTri_triToAlbert]
      set M := albertToTri (Pi.single idx 1); have h0m : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := by ext; rfl
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext r s; simpa only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.zero_apply, Pi.zero_apply, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, h0m, sub_zero, add_zero, su3DiagLie] using tri_diag_comm_blk a b c ha_sum hb_sum X₁ X₂ M.1 M.2.1 M.2.2 T T r s
      · ext r s; have h := tri_diag_comm_blk b c a hb_sum hc_sum X₂ X₃ M.2.1 M.2.2 M.1 (fun i p k => T k i p) (fun p j k => T k p j) r s
        simpa only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.zero_apply, Pi.zero_apply, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, h0m, sub_zero, add_zero, su3DiagLie, show ∀ p j k, b j + c k + a p = a p + b j + c k from fun _ _ _ => by ring, show ∀ p j k, b p + c j + a k = a k + b p + c j from fun _ _ _ => by ring] using h
      · ext r s; have h := tri_diag_comm_blk c a b hc_sum ha_sum X₃ X₁ M.2.2 M.1 M.2.1 (fun i p k => T p k i) (fun p j k => T j k p) r s
        simpa only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.zero_apply, Pi.zero_apply, star_zero, mul_zero, zero_mul, Finset.sum_const_zero, h0m, sub_zero, add_zero, su3DiagLie, show ∀ i p k, c i + a p + b k = a p + b k + c i from fun _ _ _ => by ring, show ∀ p j k, c p + a j + b k = a j + b k + c p from fun _ _ _ => by ring] using h
    rw [← triToAlbert_albertToTri (_ *ᵥ _), hEq, triToAlbert_albertToTri]
  refine Subtype.ext ?_
  change e6ParamMat _ _ _ 0 * e6ParamMat (e6CoordToParam x).1.1.1 (e6CoordToParam x).1.2.1.1 (e6CoordToParam x).1.2.2.1 (e6CoordToParam x).2 -
    e6ParamMat (e6CoordToParam x).1.1.1 (e6CoordToParam x).1.2.1.1 (e6CoordToParam x).1.2.2.1 (e6CoordToParam x).2 * e6ParamMat _ _ _ 0 =
    e6ParamMat (e6CoordToParam _).1.1.1 (e6CoordToParam _).1.2.1.1 (e6CoordToParam _).1.2.2.1 (e6CoordToParam _).2
  rw [htri_comm]
  have hsu3_rot (d d' : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0) (hd' : d' 0 + d' 1 + d' 2 = 0) (u : Fin 6 → ℝ) :
      (su3DiagLie d hd).1 * ((su3DiagLie d' hd').1 + (su3OffDiag u).1) - ((su3DiagLie d' hd').1 + (su3OffDiag u).1) * (su3DiagLie d hd).1 =
      (su3OffDiag ![-(d 0 - d 1) * u 1, (d 0 - d 1) * u 0, -(d 0 - d 2) * u 3, (d 0 - d 2) * u 2, -(d 1 - d 2) * u 5, (d 1 - d 2) * u 4]).1 := by
    ext r s; fin_cases r <;> fin_cases s <;> (simp [su3DiagLie, su3OffDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring_nf)
    all_goals (simp only [Complex.I_sq]; ring)
  have h0d : ∀ f : Fin 3 → ℝ, (∀ k, f k = 0) → Matrix.diagonal (fun k => Complex.I * (f k : ℂ)) = 0 := fun f hf => by ext r s; by_cases h : r = s <;> simp [h, hf]
  have hC0 : e6CoordCartan (e6CartanAdVec φ x) = 0 := funext fun k => by simp [e6CoordCartan, e6CartanAdVec]
  have hU1 : e6CoordU1 (e6CartanAdVec φ x) = ![-(a 0 - a 1) * e6CoordU1 x 1, (a 0 - a 1) * e6CoordU1 x 0, -(a 0 - a 2) * e6CoordU1 x 3, (a 0 - a 2) * e6CoordU1 x 2, -(a 1 - a 2) * e6CoordU1 x 5, (a 1 - a 2) * e6CoordU1 x 4] := funext fun k => by fin_cases k <;> simp [e6CoordU1, e6CartanAdVec, a, v]
  have hU2 : e6CoordU2 (e6CartanAdVec φ x) = ![-(b 0 - b 1) * e6CoordU2 x 1, (b 0 - b 1) * e6CoordU2 x 0, -(b 0 - b 2) * e6CoordU2 x 3, (b 0 - b 2) * e6CoordU2 x 2, -(b 1 - b 2) * e6CoordU2 x 5, (b 1 - b 2) * e6CoordU2 x 4] := funext fun k => by fin_cases k <;> simp [e6CoordU2, e6CartanAdVec, b, v]
  have hU3 : e6CoordU3 (e6CartanAdVec φ x) = ![-(c 0 - c 1) * e6CoordU3 x 1, (c 0 - c 1) * e6CoordU3 x 0, -(c 0 - c 2) * e6CoordU3 x 3, (c 0 - c 2) * e6CoordU3 x 2, -(c 1 - c 2) * e6CoordU3 x 5, (c 1 - c 2) * e6CoordU3 x 4] := funext fun k => by fin_cases k <;> simp [e6CoordU3, e6CartanAdVec, c, v]
  have hT : e6CoordT (e6CartanAdVec φ x) = fun j k l => Complex.I * ((a j + b k + c l : ℝ) : ℂ) * e6CoordT x j k l := by
    funext j k l; simp only [e6CoordT, e6CartanAdVec, Equiv.symm_apply_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, a, b, c, v]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  simp only [e6CoordToParam, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, hC0, hU1, hU2, hU3, hT]
  rw [hsu3_rot a _ ha_sum _ _, hsu3_rot b _ hb_sum _ _, hsu3_rot c _ hc_sum _ _,
      show (su3DiagLie (e6TriA (e6CartanToV 0)) (e6TriA_sum _)).1 = 0 from h0d _ fun k => by fin_cases k <;> simp [e6TriA, e6CartanToV],
      show (su3DiagLie (e6TriB (e6CartanToV 0)) (e6TriB_sum _)).1 = 0 from h0d _ fun k => by fin_cases k <;> simp [e6TriB, e6TriA, e6CartanToV],
      show (su3DiagLie (e6TriC (e6CartanToV 0)) (e6TriC_sum _)).1 = 0 from h0d _ fun k => by fin_cases k <;> simp [e6TriC, e6TriB, e6TriA, e6CartanToV], zero_add, zero_add, zero_add]

/-- Real Cartan and Gram matrices, simple-root pairings, closed/open dominant Weyl chamber, and Weyl vector `ρ`. -/
def e6CartanR : Matrix (Fin 6) (Fin 6) ℝ := CompactE6.e6Cartan.map Int.cast
def e6GramR : Matrix (Fin 6) (Fin 6) ℝ := CompactE6.e6Gram.map Int.cast
def e6SimpleRootPair (φ : Fin 6 → ℝ) : Fin 6 → ℝ := e6CartanR *ᵥ e6CartanToAngle φ
def IsDominantE6Cartan (φ : Fin 6 → ℝ) : Prop := ∀ k : Fin 6, 0 ≤ e6SimpleRootPair φ k
def IsStrictDominantE6Cartan (φ : Fin 6 → ℝ) : Prop := ∀ k : Fin 6, 0 < e6SimpleRootPair φ k

/-- Explicit Euclidean Weyl vector `e6RhoVec = ![0, 1, 2, 3, 4, 4 √3]` satisfying `α_k · ρ = 1` for all `k`. -/
def e6RhoVec : Fin 6 → ℝ := e6AngleToCartan ![8, 11, 15, 21, 15, 8]
def e6RegCartan : E6LieAlg := e6OfCartan e6RhoVec

lemma e6RhoVec_dot_simple (k : Fin 6) : e6SimpleRootPair e6RhoVec k = 1 := by
  rw [e6SimpleRootPair, e6RhoVec, e6CartanToAngle_e6AngleToCartan]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, e6CartanR, Matrix.map_apply]
  fin_cases k <;> (simp [CompactE6.e6Cartan]; norm_num)

lemma e6Dot_eq_angle_dot_simple (φ ψ : Fin 6 → ℝ) :
    dotProduct φ ψ = dotProduct (e6CartanToAngle φ) (e6SimpleRootPair ψ) := by
  have h1 : φ = e6AngleToCartan (e6CartanToAngle φ) := (e6AngleToCartan_e6CartanToAngle φ).symm
  have h2 : ψ = e6AngleToCartan (e6CartanToAngle ψ) := (e6AngleToCartan_e6CartanToAngle ψ).symm
  conv_lhs => rw [h1, h2]
  set θ := e6CartanToAngle φ; set η := e6CartanToAngle ψ
  have hS (k : Fin 6) : e6SimpleRootPair ψ k = ∑ j : Fin 6, (CompactE6.e6Cartan k j : ℝ) * η j := by
    simp [e6SimpleRootPair, e6CartanR, Matrix.mulVec, dotProduct, η]
  simp only [e6AngleToCartan, e6VToCartan, e6AngleToV, dotProduct, Fin.sum_univ_six, hS,
    CompactE6.e6Cartan, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

lemma e6Dot_rho_eq_sum_angle (φ : Fin 6 → ℝ) : dotProduct φ e6RhoVec = ∑ k : Fin 6, e6CartanToAngle φ k := by
  rw [e6Dot_eq_angle_dot_simple]; simp [dotProduct, e6RhoVec_dot_simple]

lemma e6Dot_weylRefl_rho (k : Fin 6) (φ : Fin 6 → ℝ) :
    dotProduct (e6WeylCartanAct (e6Refl k) φ) e6RhoVec = dotProduct φ e6RhoVec - e6SimpleRootPair φ k := by
  rw [e6Dot_rho_eq_sum_angle, e6Dot_rho_eq_sum_angle, e6WeylCartanAct, e6CartanToAngle_e6AngleToCartan,
    e6SimpleRootPair, e6WeylAngleAct, e6Refl_inv]
  set θ := e6CartanToAngle φ
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, e6CartanR, Matrix.map_apply]
  fin_cases k <;> (simp [e6Refl, e6ReflMat, CompactE6.e6Cartan]; ring)

/-- **Exact Centralizer Regularity:** `e6Bracket Y e6RegCartan = 0 ↔ Y ∈ range e6OfCartan`. -/
theorem e6_bracket_reg_eq_zero_iff (Y : E6LieAlg) :
    e6Bracket Y e6RegCartan = 0 ↔ ∃ φ : Fin 6 → ℝ, Y = e6OfCartan φ := by
  constructor
  · intro h0
    have h1 : e6Bracket78 (e6CoordEquiv e6RegCartan) (e6CoordEquiv Y) = 0 := by
      have h' : e6Bracket e6RegCartan Y = 0 := Subtype.ext (by
        have hY := congrArg Subtype.val h0; simp only [e6Bracket, Submodule.coe_zero] at hY ⊢
        rw [← neg_eq_zero]; simpa [neg_sub] using hY)
      rw [e6Bracket78, e6CoordEquiv.symm_apply_apply, e6CoordEquiv.symm_apply_apply, h', map_zero]
    rw [e6RegCartan, e6Bracket78_ofCartan] at h1
    have hv : e6CartanToV e6RhoVec = ![0, 1, 2, 3, 4, 4] := funext fun i => by
      fin_cases i <;> (simp [e6RhoVec, e6AngleToCartan, e6CartanToV_e6VToCartan, e6AngleToV]; try norm_num)
    have ha : e6TriA (e6CartanToV e6RhoVec) = ![6, -5, -1] := funext fun i => by rw [hv]; fin_cases i <;> (simp [e6TriA]; norm_num)
    have hb : e6TriB (e6CartanToV e6RhoVec) = ![-2, 3, -1] := funext fun i => by rw [hv]; fin_cases i <;> (simp [e6TriB, e6TriA]; norm_num)
    have hc : e6TriC (e6CartanToV e6RhoVec) = ![1, 0, -1] := funext fun i => by rw [hv]; fin_cases i <;> (simp [e6TriC, e6TriB, e6TriA]; norm_num)
    have hrot0 (d : Fin 3 → ℝ) (h01 : d 0 - d 1 ≠ 0) (h02 : d 0 - d 2 ≠ 0) (h12 : d 1 - d 2 ≠ 0) (u : Fin 6 → ℝ)
        (h : ∀ k : Fin 6, (![-(d 0 - d 1) * u 1, (d 0 - d 1) * u 0, -(d 0 - d 2) * u 3, (d 0 - d 2) * u 2,
          -(d 1 - d 2) * u 5, (d 1 - d 2) * u 4] : Fin 6 → ℝ) k = 0) (k : Fin 6) : u k = 0 := by
      fin_cases k
      · exact (mul_eq_zero.mp (by simpa only [Fin.zero_eta, Matrix.cons_val_one, Matrix.cons_val_zero] using h 1)).resolve_left h01
      · exact (mul_eq_zero.mp (by simpa only [Fin.mk_one, Matrix.cons_val_zero, neg_mul, neg_eq_zero] using h 0)).resolve_left h01
      · exact (mul_eq_zero.mp (by simpa only [Fin.reduceFinMk, Matrix.cons_val] using h 3)).resolve_left h02
      · exact (mul_eq_zero.mp (by simpa only [Fin.reduceFinMk, Matrix.cons_val, neg_mul, neg_eq_zero] using h 2)).resolve_left h02
      · exact (mul_eq_zero.mp (by simpa only [Fin.reduceFinMk, Matrix.cons_val] using h 5)).resolve_left h12
      · exact (mul_eq_zero.mp (by simpa only [Fin.reduceFinMk, Matrix.cons_val, neg_mul, neg_eq_zero] using h 4)).resolve_left h12
    refine ⟨e6CoordCartan (e6CoordEquiv Y), e6CoordEquiv.injective ?_⟩
    rw [e6CoordEquiv_ofCartan]; funext idx
    rcases he : e6Idx78.symm idx with k | k | k | k | ⟨j, k, l, m⟩
    · rw [← e6Idx78.apply_symm_apply idx, he]; simp [e6CartanEmbed, e6CoordCartan]
    · rw [← e6Idx78.apply_symm_apply idx, he]; simp only [e6CartanEmbed, Equiv.symm_apply_apply]
      exact hrot0 (e6TriA (e6CartanToV e6RhoVec)) (by simp [ha]; try norm_num) (by simp [ha]; try norm_num) (by simp [ha]; try norm_num) _ (fun k' => by simpa [e6CartanAdVec] using congrFun h1 (e6Idx78 (Sum.inr (Sum.inl k')))) k
    · rw [← e6Idx78.apply_symm_apply idx, he]; simp only [e6CartanEmbed, Equiv.symm_apply_apply]
      exact hrot0 (e6TriB (e6CartanToV e6RhoVec)) (by simp [hb]; try norm_num) (by simp [hb]; try norm_num) (by simp [hb]; try norm_num) _ (fun k' => by simpa [e6CartanAdVec] using congrFun h1 (e6Idx78 (Sum.inr (Sum.inr (Sum.inl k'))))) k
    · rw [← e6Idx78.apply_symm_apply idx, he]; simp only [e6CartanEmbed, Equiv.symm_apply_apply]
      exact hrot0 (e6TriC (e6CartanToV e6RhoVec)) (by simp [hc]; try norm_num) (by simp [hc]; try norm_num) (by simp [hc]; try norm_num) _ (fun k' => by simpa [e6CartanAdVec] using congrFun h1 (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k')))))) k
    · rw [← e6Idx78.apply_symm_apply idx, he]; simp only [e6CartanEmbed, Equiv.symm_apply_apply]
      have hw : e6TriA (e6CartanToV e6RhoVec) j + e6TriB (e6CartanToV e6RhoVec) k + e6TriC (e6CartanToV e6RhoVec) l ≠ 0 := by
        fin_cases j <;> fin_cases k <;> fin_cases l <;> (simp [ha, hb, hc]; try norm_num)
      fin_cases m
      · exact (mul_eq_zero.mp (by simpa only [Fin.zero_eta, e6CartanAdVec, Equiv.symm_apply_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply] using congrFun h1 (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, 1)))))))).resolve_left hw
      · exact (mul_eq_zero.mp (by simpa only [Fin.mk_one, e6CartanAdVec, Equiv.symm_apply_apply, ↓reduceIte, Pi.zero_apply, neg_mul, neg_eq_zero] using congrFun h1 (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, 0)))))))).resolve_left hw
  · rintro ⟨φ, rfl⟩
    apply e6CoordEquiv.injective; rw [map_zero]
    have h1 : e6Bracket78 (e6CoordEquiv e6RegCartan) (e6CoordEquiv (e6OfCartan φ)) = 0 := by
      rw [e6RegCartan, e6Bracket78_ofCartan, e6CoordEquiv_ofCartan]; funext idx
      rcases he : e6Idx78.symm idx with k | k | k | k | ⟨j, k, l, m⟩ <;>
        (simp [e6CartanAdVec, e6CartanEmbed, e6CoordU1, e6CoordU2, e6CoordU3, he]; try (fin_cases k <;> simp))
    rw [← e6CoordEquiv.symm_apply_apply (e6OfCartan φ), ← e6CoordEquiv.symm_apply_apply e6RegCartan]
    change e6Bracket78 (e6CoordEquiv (e6OfCartan φ)) (e6CoordEquiv e6RegCartan) = 0; rw [e6Bracket78_skew, h1, neg_zero]

/-! ### 3. Hunt Variational Cartan Conjugacy & Chevalley Restriction Injectivity -/

/-- **Hunt Variational Dominant Cartan Conjugacy:** every `X ∈ E6LieAlg` is `CompactE6`-conjugate
to a Cartan vector `e6OfCartan φ` in the closed dominant Weyl chamber (`0 ≤ α_k · φ` for all `k`). -/
theorem e6_exists_conj_dominant_cartan (X : E6LieAlg) :
    ∃ (g : CompactE6) (φ : Fin 6 → ℝ), e6Ad g X = e6OfCartan φ ∧ IsDominantE6Cartan φ := by
  obtain ⟨h, hhK, hmax, hcomm⟩ := hunt_variational_commuting
    e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right e6Bracket78_skew e6Bracket78_ad_skew
    e6AdO78.range isCompact_range_e6AdO78
    (fun z t => ⟨e6AdO78 (e6Exp (e6CoordEquiv.symm z) t), ⟨_, rfl⟩, fun v => by
      simpa [e6CoordEquiv.apply_symm_apply] using e6AdO78_e6Exp_eq_exp_ad (e6CoordEquiv.symm z) t v⟩)
    (e6CoordEquiv X) (e6CoordEquiv e6RegCartan)
  obtain ⟨g, rfl⟩ := hhK
  have hact : (e6AdO78 g).1 *ᵥ e6CoordEquiv X = e6CoordEquiv (e6Ad g X) := by
    change e6AdMat78 g *ᵥ e6CoordEquiv X = _; rw [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply]
  rw [hact] at hcomm
  have hbr : e6Bracket (e6Ad g X) e6RegCartan = 0 := e6CoordEquiv.injective <| by
    rw [map_zero]; simpa [e6Bracket78, e6CoordEquiv.symm_apply_apply] using hcomm
  obtain ⟨φ, hφ⟩ := (e6_bracket_reg_eq_zero_iff (e6Ad g X)).mp hbr
  refine ⟨g, φ, hφ, fun k => ?_⟩
  obtain ⟨r, hr⟩ := compactE6_realizes_all_weyl_cartan (e6Refl k)
  have hle := hmax (e6AdO78 (r * g)) ⟨r * g, rfl⟩
  have hrg : (e6AdO78 (r * g)).1 *ᵥ e6CoordEquiv X = e6CoordEquiv (e6OfCartan (e6WeylCartanAct (e6Refl k) φ)) := by
    change e6AdMat78 (r * g) *ᵥ e6CoordEquiv X = _
    rw [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply, show e6Ad (r * g) X = e6Ad r (e6Ad g X) from Subtype.ext (by
      change (r.1.1 * g.1.1) * X.1 * (r.1.1 * g.1.1)ᴴ = r.1.1 * (g.1.1 * X.1 * g.1.1ᴴ) * r.1.1ᴴ
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]), hφ, hr φ]
  rw [hrg, hact, hφ, ← e6Inner_eq_dotProduct_coord, ← e6Inner_eq_dotProduct_coord, e6RegCartan,
    e6Inner_ofCartan, e6Inner_ofCartan, e6Dot_weylRefl_rho] at hle; linarith

theorem e6_exists_conj_cartan (X : E6LieAlg) :
    ∃ (g : CompactE6) (φ : Fin 6 → ℝ), e6Ad g X = e6OfCartan φ := by
  obtain ⟨g, φ, hφ, _⟩ := e6_exists_conj_dominant_cartan X; exact ⟨g, φ, hφ⟩

theorem e6_exp_exists_conj_torus (X : E6LieAlg) (t : ℝ) :
    ∃ (g : CompactE6) (φ : Fin 6 → ℝ), g * e6Exp X t * g⁻¹ = e6TorusAngle φ := by
  obtain ⟨g, ψ, hψ⟩ := e6_exists_conj_cartan X
  refine ⟨g, e6CartanToAngle (t • ψ), ?_⟩
  rw [e6Exp_conj, hψ, e6Exp_ofCartan_eq_torusV, e6TorusAngle_eq_e6TorusV, e6CartanToAngle, e6AngleToV_e6VToAngle]
  congr 1; funext i; fin_cases i <;> (simp [e6CartanToV]; try ring)

theorem e6_chevalley_restriction_injective {α : Type*} (f₁ f₂ : E6LieAlg → α)
    (h₁ : ∀ g X, f₁ (e6Ad g X) = f₁ X) (h₂ : ∀ g X, f₂ (e6Ad g X) = f₂ X)
    (hres : ∀ φ : Fin 6 → ℝ, f₁ (e6OfCartan φ) = f₂ (e6OfCartan φ)) : f₁ = f₂ :=
  funext fun X => by obtain ⟨g, φ, hφ⟩ := e6_exists_conj_cartan X; rw [← h₁ g X, ← h₂ g X, hφ, hres φ]

theorem e6_exp_classFn_determined_on_torus {α : Type*} (f₁ f₂ : CompactE6 → α)
    (h₁ : ∀ g h, f₁ (g * h * g⁻¹) = f₁ h) (h₂ : ∀ g h, f₂ (g * h * g⁻¹) = f₂ h)
    (htorus : ∀ φ : Fin 6 → ℝ, f₁ (e6TorusAngle φ) = f₂ (e6TorusAngle φ)) (X : E6LieAlg) (t : ℝ) :
    f₁ (e6Exp X t) = f₂ (e6Exp X t) := by
  obtain ⟨g, φ, hφ⟩ := e6_exp_exists_conj_torus X t; rw [← h₁ g, ← h₂ g, hφ, htorus φ]

end
end EverythingIsALie.CompactLie.E6Group
