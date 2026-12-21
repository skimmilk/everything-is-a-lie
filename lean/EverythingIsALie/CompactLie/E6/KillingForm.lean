/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.CartanConjugacy

/-!
# Concrete `E₆` Exact Dual-Coxeter Killing Form (`2 h∨(E₆) = 24`) & Real Weyl-Chamber Uniqueness

Builds directly on `CompactE6CartanConjugacy` to prove:
1. **Exact Dual-Coxeter Killing Form (`2 h∨(E₆) = 24`):**
   for all `X, Y ∈ E6LieAlg`, `Tr₇₈(ad X · ad Y) = -24 · e6Inner X Y = 4 · Re Tr₂₇(X · Y)`
   (matching `h∨(E₆) / I(27) = 12 / 3 = 4`, i.e., `2 h∨(E₆) = 24` vs `2 I(27) = 6`).
2. **Real Strict Chamber Disjointness & Weyl-Orbit Uniqueness (`W(E₆)`):**
   real floor-approximation chamber disjointness `e6_real_chamber_disjoint`, the closed-chamber
   dominance inequality `e6_weyl_dominant_dot_le`, and uniqueness `e6_weyl_dominant_unique`.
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

/-! ### 1. Exact Dual-Coxeter Killing Form (`Tr₇₈(ad X · ad Y) = -24 · ⟨X, Y⟩ = 4 · Re Tr₂₇(X · Y)`) -/

/-- `78 × 78` matrix of `ad X` in the orthonormal `e6CoordEquiv` basis of `E6LieAlg`. -/
def e6AdOpMat (X : E6LieAlg) : Matrix (Fin 78) (Fin 78) ℝ :=
  Matrix.of fun i j => e6Bracket78 (e6CoordEquiv X) (Pi.single j 1) i

lemma e6AdOpMat_mulVec (X : E6LieAlg) (v : Fin 78 → ℝ) :
    e6AdOpMat X *ᵥ v = e6Bracket78 (e6CoordEquiv X) v := by
  let L : (Fin 78 → ℝ) →ₗ[ℝ] (Fin 78 → ℝ) :=
    { toFun := e6Bracket78 (e6CoordEquiv X)
      map_add' := e6Bracket78_add_right _
      map_smul' := fun c y => e6Bracket78_smul_right c _ y }
  have hv : v = ∑ j : Fin 78, v j • Pi.single j (1 : ℝ) :=
    funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  change e6AdOpMat X *ᵥ v = L v; conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]; funext i
  simp [e6AdOpMat, L, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma e6AdOpMat_add (X Y : E6LieAlg) : e6AdOpMat (X + Y) = e6AdOpMat X + e6AdOpMat Y := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [Matrix.add_mulVec, e6AdOpMat_mulVec, e6AdOpMat_mulVec, e6AdOpMat_mulVec,
    map_add, e6Bracket78_skew, e6Bracket78_add_right, neg_add, ← e6Bracket78_skew, ← e6Bracket78_skew]

lemma e6Ad_bracket (g : CompactE6) (X Y : E6LieAlg) :
    e6Ad g (e6Bracket X Y) = e6Bracket (e6Ad g X) (e6Ad g Y) := Subtype.ext <| by
  change g.1.1 * (X.1 * Y.1 - Y.1 * X.1) * g.1.1ᴴ =
    (g.1.1 * X.1 * g.1.1ᴴ) * (g.1.1 * Y.1 * g.1.1ᴴ) - (g.1.1 * Y.1 * g.1.1ᴴ) * (g.1.1 * X.1 * g.1.1ᴴ)
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g.1.1ᴴ g.1.1, ← Matrix.mul_assoc g.1.1ᴴ g.1.1, unit_h_mul g.1, Matrix.one_mul, Matrix.one_mul]

lemma e6Ad_mul (g h : CompactE6) (X : E6LieAlg) : e6Ad (g * h) X = e6Ad g (e6Ad h X) := Subtype.ext <| by
  change (g.1.1 * h.1.1) * X.1 * (g.1.1 * h.1.1)ᴴ = g.1.1 * (h.1.1 * X.1 * h.1.1ᴴ) * g.1.1ᴴ
  rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma e6Ad_inv_self (g : CompactE6) (X : E6LieAlg) : e6Ad g (e6Ad g⁻¹ X) = X := by
  rw [← e6Ad_mul, mul_inv_cancel]; exact Subtype.ext (by simp [e6Ad])

lemma e6AdOpMat_conj (g : CompactE6) (X : E6LieAlg) :
    e6AdOpMat (e6Ad g X) = e6AdMat78 g * e6AdOpMat X * e6AdMat78 g⁻¹ := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [e6AdOpMat_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    e6AdMat78_mulVec, e6AdOpMat_mulVec, e6AdMat78_mulVec]
  simp only [e6Bracket78, e6CoordEquiv.symm_apply_apply]
  rw [e6Ad_bracket, e6Ad_inv_self]

/-- Exact Cartan Killing trace `Tr₇₈((ad (e6OfCartan φ))²) = -24 ‖φ‖²` (`2 h∨(E₆) = 24`). -/
theorem e6_killing_form_ofCartan_self (φ : Fin 6 → ℝ) :
    (e6AdOpMat (e6OfCartan φ) * e6AdOpMat (e6OfCartan φ)).trace = -24 * dotProduct φ φ := by
  set v := e6CartanToV φ; set a := e6TriA v; set b := e6TriB v; set c := e6TriC v
  have ha := e6TriA_sum v; have hb := e6TriB_sum v; have hc := e6TriC_sum v
  have hdiag (i : Fin 78) : (e6AdOpMat (e6OfCartan φ) * e6AdOpMat (e6OfCartan φ)) i i =
      e6CartanAdVec φ (e6CartanAdVec φ (Pi.single i 1)) i := by
    have h1 : (e6AdOpMat (e6OfCartan φ) * e6AdOpMat (e6OfCartan φ)) *ᵥ Pi.single i 1 =
        e6CartanAdVec φ (e6CartanAdVec φ (Pi.single i 1)) := by
      rw [← Matrix.mulVec_mulVec, e6AdOpMat_mulVec, e6AdOpMat_mulVec, e6Bracket78_ofCartan, e6Bracket78_ofCartan]
    simpa [Matrix.mulVec_single] using congrFun h1 i
  have hsum_rot (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0) :
      -(d 0 - d 1) ^ 2 + -(d 0 - d 1) ^ 2 + -(d 0 - d 2) ^ 2 + -(d 0 - d 2) ^ 2 +
        -(d 1 - d 2) ^ 2 + -(d 1 - d 2) ^ 2 = -6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
    linear_combination 2 * (d 0 + d 1 + d 2) * hd
  have htr : (e6AdOpMat (e6OfCartan φ) * e6AdOpMat (e6OfCartan φ)).trace =
      -24 * ((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) := by
    rw [Matrix.trace]; simp_rw [Matrix.diag_apply, hdiag]; rw [← Equiv.sum_comp e6Idx78]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h0 : ∑ k : Fin 6, e6CartanAdVec φ (e6CartanAdVec φ (Pi.single (e6Idx78 (Sum.inl k)) 1))
        (e6Idx78 (Sum.inl k)) = 0 := by simp [e6CartanAdVec]
    have hrot_blk (idx_fn : Fin 6 → Fin 78) (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0)
        (hval : ∀ k : Fin 6, e6CartanAdVec φ (e6CartanAdVec φ (Pi.single (idx_fn k) 1)) (idx_fn k) =
          match k with
          | 0 => -(d 0 - d 1) ^ 2 | 1 => -(d 0 - d 1) ^ 2 | 2 => -(d 0 - d 2) ^ 2
          | 3 => -(d 0 - d 2) ^ 2 | 4 => -(d 1 - d 2) ^ 2 | 5 => -(d 1 - d 2) ^ 2) :
        ∑ k : Fin 6, e6CartanAdVec φ (e6CartanAdVec φ (Pi.single (idx_fn k) 1)) (idx_fn k) =
          -6 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) := by
      simp_rw [hval, Fin.sum_univ_six]; exact hsum_rot d hd
    have h1 := hrot_blk (fun k => e6Idx78 (Sum.inr (Sum.inl k))) a ha fun k => by
      fin_cases k <;> (simp [e6CartanAdVec, e6CoordU1, a, v]; ring)
    have h2 := hrot_blk (fun k => e6Idx78 (Sum.inr (Sum.inr (Sum.inl k)))) b hb fun k => by
      fin_cases k <;> (simp [e6CartanAdVec, e6CoordU2, b, v]; ring)
    have h3 := hrot_blk (fun k => e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) c hc fun k => by
      fin_cases k <;> (simp [e6CartanAdVec, e6CoordU3, c, v]; ring)
    have h4 : ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 2,
        e6CartanAdVec φ (e6CartanAdVec φ (Pi.single (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, m)))))) 1))
          (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, m)))))) =
        -18 * ((a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) := by
      have hm (j k l : Fin 3) (m : Fin 2) :
          e6CartanAdVec φ (e6CartanAdVec φ (Pi.single (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, m)))))) 1))
            (e6Idx78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k, l, m)))))) = -(a j + b k + c l) ^ 2 := by
        fin_cases m <;> (simp [e6CartanAdVec, Pi.single_apply, a, b, c, v]; ring)
      simp_rw [hm, Fin.sum_univ_two, Fin.sum_univ_three]
      linear_combination -12 * (b 0 + b 1 + b 2) * ha - 12 * (c 0 + c 1 + c 2) * ha - 12 * (c 0 + c 1 + c 2) * hb
    rw [h0, h1, h2, h3, h4]; ring
  have hnorm : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) + (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) =
      dotProduct φ φ := by
    have h := e6Inner_ofCartan φ φ
    rw [e6OfCartan, e6Inner_e6ParamMat] at h
    have hre (x : ℝ) : (Complex.I * (x : ℂ) * (Complex.I * (x : ℂ))).re = -(x ^ 2) := by
      rw [show Complex.I * (x : ℂ) * (Complex.I * (x : ℂ)) = -((x ^ 2 : ℝ) : ℂ) by push_cast; linear_combination (x ^ 2 : ℂ) * Complex.I_sq,
        Complex.neg_re, Complex.ofReal_re]
    simp only [su3DiagLie, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three,
      Pi.zero_apply, star_zero, Complex.zero_re, Finset.sum_const_zero, mul_zero, add_zero,
      Complex.add_re, hre, neg_add_rev, neg_neg] at h
    dsimp only [a, b, c, v]; linarith
  rw [htr, hnorm]

/-- **Exact Dual-Coxeter Killing Form (`2 h∨(E₆) = 24`):** `Tr₇₈(ad X · ad Y) = -24 · e6Inner X Y`. -/
theorem e6_killing_form_eq_neg_24_inner (X Y : E6LieAlg) :
    (e6AdOpMat X * e6AdOpMat Y).trace = -24 * e6Inner X.1 Y.1 := by
  have hself (Z : E6LieAlg) : (e6AdOpMat Z * e6AdOpMat Z).trace = -24 * e6Inner Z.1 Z.1 := by
    obtain ⟨g, φ, hφ⟩ := e6_exists_conj_cartan Z
    have hinv : e6AdMat78 g⁻¹ * e6AdMat78 g = 1 := by
      have h := congrArg Subtype.val (e6AdO78.map_mul g⁻¹ g); rw [inv_mul_cancel, map_one] at h; exact h.symm
    have htr : (e6AdOpMat (e6Ad g Z) * e6AdOpMat (e6Ad g Z)).trace = (e6AdOpMat Z * e6AdOpMat Z).trace := by
      rw [e6AdOpMat_conj, show (e6AdMat78 g * e6AdOpMat Z * e6AdMat78 g⁻¹) * (e6AdMat78 g * e6AdOpMat Z * e6AdMat78 g⁻¹) =
          e6AdMat78 g * (e6AdOpMat Z * (e6AdMat78 g⁻¹ * e6AdMat78 g) * e6AdOpMat Z) * e6AdMat78 g⁻¹ by simp only [Matrix.mul_assoc],
        hinv, Matrix.mul_one, Matrix.trace_mul_cycle, hinv, Matrix.one_mul]
    rw [← htr, hφ, e6_killing_form_ofCartan_self, ← e6Inner_ofCartan, ← hφ]; exact congrArg (-24 * ·) (e6Inner_conj g Z.1 Z.1)
  have hpol := hself (X + Y)
  have hL : (e6AdOpMat (X + Y) * e6AdOpMat (X + Y)).trace =
      (e6AdOpMat X * e6AdOpMat X).trace + (e6AdOpMat Y * e6AdOpMat Y).trace + 2 * (e6AdOpMat X * e6AdOpMat Y).trace := by
    rw [e6AdOpMat_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm (e6AdOpMat Y) (e6AdOpMat X)]; ring
  have hR : e6Inner (X + Y).1 (X + Y).1 = e6Inner X.1 X.1 + e6Inner Y.1 Y.1 + 2 * e6Inner X.1 Y.1 := by
    have hcomm := e6Inner_comm X.1 Y.1
    simp only [Submodule.coe_add, e6Inner, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hcomm ⊢
    linarith
  linarith [hself X, hself Y]

/-- **Exact Dual-Coxeter-to-Dynkin Ratio (`h∨(E₆) / I(27) = 12 / 3 = 4`):**
for all `X, Y ∈ E6LieAlg`, `Tr₇₈(ad X · ad Y) = 4 · Re Tr₂₇(X · Y)`. -/
theorem e6_killing_form_eq_four_re_trace27 (X Y : E6LieAlg) :
    (e6AdOpMat X * e6AdOpMat Y).trace = 4 * (X.1 * Y.1).trace.re := by
  rw [e6_killing_form_eq_neg_24_inner, e6Inner]; ring

/-! ### 2. Real Strict Chamber Disjointness & Closed-Chamber Dominance Uniqueness (`W(E₆)`) -/

def weylMatR (w : E6Weyl) : Matrix (Fin 6) (Fin 6) ℝ := w.val.map (Int.cast : ℤ → ℝ)

lemma e6CartanR_mul_e6GramR : e6CartanR * e6GramR = (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j; have h := congrFun (congrFun e6Cartan_mul_e6Gram i) j
  simp only [e6CartanR, e6GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

lemma e6GramR_mul_e6CartanR : e6GramR * e6CartanR = (3 : ℝ) • (1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  ext i j; have h := congrFun (congrFun e6Gram_mul_e6Cartan i) j
  simp only [e6CartanR, e6GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

private lemma e6GramR_symm (i j : Fin 6) : e6GramR i j = e6GramR j i := by
  have h : e6Gram i j = e6Gram j i := by fin_cases i <;> fin_cases j <;> decide
  simp [e6GramR, h]

private lemma weylMatR_orth (w : E6Weyl) : (weylMatR w)ᵀ * e6GramR * weylMatR w = e6GramR := by
  ext i j; have h := congrFun (congrFun w.orth i) j
  simp only [weylMatR, e6GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at h ⊢
  exact_mod_cast h

private lemma weylMatR_mul (w₁ w₂ : E6Weyl) : weylMatR (w₁ * w₂) = weylMatR w₁ * weylMatR w₂ := by
  ext i j; change (((w₁.val * w₂.val) i j : ℤ) : ℝ) = _; simp [weylMatR, Matrix.mul_apply]

private lemma weylMatR_one : weylMatR (1 : E6Weyl) = 1 := by
  ext i j; change (((1 : Matrix (Fin 6) (Fin 6) ℤ) i j : ℤ) : ℝ) = _
  simp only [Matrix.one_apply]; split_ifs <;> simp

private lemma weylMatR_gram_dot (w : E6Weyl) (u v : Fin 6 → ℝ) :
    (weylMatR w *ᵥ u) ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ v)) = u ⬝ᵥ (e6GramR *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose (weylMatR w) u, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, weylMatR_orth, ← Matrix.dotProduct_mulVec]

private lemma e6GramR_mulVec_simpleRoot (k j : Fin 6) :
    (e6GramR *ᵥ fun i => (e6SimpleRoot k i : ℝ)) j = if j = k then 3 else 0 := by
  have hsym : ∀ a b : Fin 6, e6Cartan a b = e6Cartan b a := by intro a b; fin_cases a <;> fin_cases b <;> decide
  have h := congrFun (congrFun e6Gram_mul_e6Cartan j) k
  simp only [e6SimpleRoot, e6GramR, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hsym k] at h ⊢
  split_ifs with hjk <;> simp only [hjk, ↓reduceIte, mul_one, mul_zero] at h ⊢ <;> exact_mod_cast h

private lemma e6Dot_eq_gram_div3 (φ ψ : Fin 6 → ℝ) :
    3 * dotProduct φ ψ = e6SimpleRootPair φ ⬝ᵥ (e6GramR *ᵥ e6SimpleRootPair ψ) := by
  have h3 : e6GramR *ᵥ e6SimpleRootPair ψ = (3 : ℝ) • e6CartanToAngle ψ := by
    rw [e6SimpleRootPair, Matrix.mulVec_mulVec, e6GramR_mul_e6CartanR, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h3, dotProduct_smul, smul_eq_mul, dotProduct_comm (e6SimpleRootPair φ),
    ← e6Dot_eq_angle_dot_simple ψ φ, dotProduct_comm]

lemma e6SimpleRootPair_weylCartanAct (w : E6Weyl) (φ : Fin 6 → ℝ) :
    e6SimpleRootPair (e6WeylCartanAct w φ) = weylMatR w *ᵥ e6SimpleRootPair φ := by
  have htrans : (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * e6GramR = e6GramR * weylMatR w := by
    have hmul : (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * (weylMatR w)ᵀ = 1 := by
      have hz : (w * w⁻¹).val = 1 := congrArg E6Weyl.val (mul_inv_cancel w)
      have ht := congrArg Matrix.transpose hz; rw [Matrix.transpose_one] at ht
      change (w.val * (w⁻¹).val)ᵀ = 1 at ht; rw [Matrix.transpose_mul] at ht
      ext i j; have hij := congrFun (congrFun ht i) j
      simp only [weylMatR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
      exact_mod_cast hij
    calc (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * e6GramR
        = (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * ((weylMatR w)ᵀ * e6GramR * weylMatR w) := by rw [weylMatR_orth]
      _ = ((w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * (weylMatR w)ᵀ) * (e6GramR * weylMatR w) := by simp only [Matrix.mul_assoc]
      _ = e6GramR * weylMatR w := by rw [hmul, Matrix.one_mul]
  have h3 : (3 : ℝ) • e6SimpleRootPair (e6WeylCartanAct w φ) = (3 : ℝ) • (weylMatR w *ᵥ e6SimpleRootPair φ) := by
    have hA : (3 : ℝ) • e6CartanToAngle φ = e6GramR *ᵥ e6SimpleRootPair φ := by
      rw [e6SimpleRootPair, Matrix.mulVec_mulVec, e6GramR_mul_e6CartanR, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [e6SimpleRootPair, e6WeylCartanAct, e6CartanToAngle_e6AngleToCartan, e6WeylAngleAct,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, hA, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, htrans, ← Matrix.mul_assoc, e6CartanR_mul_e6GramR, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mulVec]
  funext i; have hi := congrFun h3 i; simp only [Pi.smul_apply, smul_eq_mul] at hi; linarith

/-- **Real Strict Chamber Disjointness for `W(E₆)`:** deduced from integer `e6_chamber_disjoint`
via explicit floor approximation. -/
theorem e6_real_chamber_disjoint (y z : Fin 6 → ℝ) (hy : ∀ i : Fin 6, 0 < y i) (hz : ∀ i : Fin 6, 0 < z i)
    (w : E6Weyl) (hw : weylMatR w *ᵥ y = z) : y = z ∧ w = 1 := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin 6 => min (y i) (z i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => lt_min (hy i) (hz i)
  have hm_y (i : Fin 6) : m ≤ y i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
  have hm_z (i : Fin 6) : m ≤ z i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  let M : ℝ := 1 + ∑ i : Fin 6, ∑ j : Fin 6, |(w.val i j : ℝ)|
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ ∑ a : Fin 6, ∑ b : Fin 6, |(w.val a b : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let N : ℕ := Nat.ceil (2 * M / m) + 1
  have hNm : 2 * M < (N : ℝ) * m := (div_lt_iff₀ hm_pos).mp <| by
    have hle : 2 * M / m ≤ (Nat.ceil (2 * M / m) : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = (Nat.ceil (2 * M / m) : ℝ) + 1 := by simp [N]
    linarith
  let c₁ : Fin 6 → ℤ := fun i => ⌊(N : ℝ) * y i⌋
  have hc₁_pos (i : Fin 6) : 0 < e6SimpleCoroots i ⬝ᵥ c₁ := by
    simp only [e6SimpleCoroots, single_dotProduct, one_mul]
    have hfl : (N : ℝ) * y i - 1 < (c₁ i : ℝ) := Int.sub_one_lt_floor _
    have hMy : (N : ℝ) * m ≤ (N : ℝ) * y i := mul_le_mul_of_nonneg_left (hm_y i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (c₁ i : ℝ) by linarith)
  have hc₂_pos (i : Fin 6) : 0 < e6SimpleCoroots i ⬝ᵥ (w.val *ᵥ c₁) := by
    simp only [e6SimpleCoroots, single_dotProduct, one_mul]
    have hcast : (((w.val *ᵥ c₁) i : ℤ) : ℝ) =
        (N : ℝ) * z i + ∑ j : Fin 6, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j) := by
      have hzi : z i = ∑ j : Fin 6, (w.val i j : ℝ) * y j := by
        simpa [weylMatR, Matrix.mulVec, dotProduct] using (congrFun hw i).symm
      rw [hzi, Finset.mul_sum]; simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have herr : |∑ j : Fin 6, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| ≤ M := by
      calc _ ≤ ∑ j : Fin 6, |(w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 6, |(w.val i j : ℝ)| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hle1 : |(c₁ j : ℝ) - (N : ℝ) * y j| ≤ 1 := abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * y j)], by linarith [Int.floor_le ((N : ℝ) * y j)]⟩
            calc _ ≤ |(w.val i j : ℝ)| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
              _ = _ := mul_one _
        _ ≤ ∑ a : Fin 6, ∑ j : Fin 6, |(w.val a j : ℝ)| :=
            Finset.single_le_sum (f := fun a => ∑ j : Fin 6, |(w.val a j : ℝ)|)
              (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        _ ≤ M := by linarith
    have hlow := (abs_le.mp herr).1
    have hMz : (N : ℝ) * m ≤ (N : ℝ) * z i := mul_le_mul_of_nonneg_left (hm_z i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (((w.val *ᵥ c₁) i : ℤ) : ℝ) by linarith)
  have hw1 : w = 1 := (e6_chamber_disjoint c₁ (w.val *ᵥ c₁) hc₁_pos hc₂_pos w rfl).2
  subst hw1; rw [weylMatR_one, Matrix.one_mulVec] at hw; exact ⟨hw, rfl⟩

private lemma e6_weyl_dominant_dot_le_strict (x y : Fin 6 → ℝ)
    (hx : ∀ i : Fin 6, 0 < x i) (hy : ∀ i : Fin 6, 0 < y i) (w : E6Weyl) :
    x ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ y)) ≤ x ⬝ᵥ (e6GramR *ᵥ y) := by
  have hfin : (Set.univ : Set E6Weyl).Finite := Set.toFinite _
  obtain ⟨w₀, _, hw₀_max⟩ := hfin.toFinset.exists_max_image
    (fun u : E6Weyl => x ⬝ᵥ (e6GramR *ᵥ (weylMatR u *ᵥ y))) ⟨1, hfin.mem_toFinset.mpr trivial⟩
  let z : Fin 6 → ℝ := weylMatR w₀ *ᵥ y
  have hz_pos (k : Fin 6) : 0 < z k := by
    have hstep : weylMatR (e6Refl k * w₀) *ᵥ y = z - z k • (fun i => (e6SimpleRoot k i : ℝ)) := by
      rw [weylMatR_mul, ← Matrix.mulVec_mulVec]; funext i
      simp only [z, weylMatR, e6Refl, e6ReflMat, e6SimpleRoot, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
        sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsr : x ⬝ᵥ (e6GramR *ᵥ fun i => (e6SimpleRoot k i : ℝ)) = 3 * x k := by
      simp [dotProduct, e6GramR_mulVec_simpleRoot]; ring
    have hle := hw₀_max (e6Refl k * w₀) (hfin.mem_toFinset.mpr trivial)
    rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsr] at hle
    have hnn : 0 ≤ z k := by nlinarith [hx k]
    have hne : z k ≠ 0 := fun h0 => by
      have hsk_mem : e6SimpleRoot k ∈ CompactE6.e6Roots := by
        fin_cases k <;> exact List.mem_toFinset.mpr (by decide)
      let r : Fin 6 → ℤ := w₀⁻¹ • e6SimpleRoot k
      have hr_mem : r ∈ CompactE6.e6Roots := CompactE6.e6Weyl_mem_roots w₀⁻¹ hsk_mem
      have hr_dot : (fun i => (r i : ℝ)) ⬝ᵥ (e6GramR *ᵥ y) = 0 := by
        have hr_eq : (fun i => (r i : ℝ)) = weylMatR w₀⁻¹ *ᵥ fun i => (e6SimpleRoot k i : ℝ) := funext fun i => by
          change (((w₀⁻¹.val *ᵥ e6SimpleRoot k) i : ℤ) : ℝ) = _; simp [weylMatR, Matrix.mulVec, dotProduct]
        have h1 : weylMatR w₀ *ᵥ (weylMatR w₀⁻¹ *ᵥ fun i => (e6SimpleRoot k i : ℝ)) = fun i => (e6SimpleRoot k i : ℝ) := by
          rw [Matrix.mulVec_mulVec, ← weylMatR_mul, mul_inv_cancel, weylMatR_one, Matrix.one_mulVec]
        rw [hr_eq, ← weylMatR_gram_dot w₀, h1]
        have hsym2 : (fun i => (e6SimpleRoot k i : ℝ)) ⬝ᵥ (e6GramR *ᵥ z) =
            z ⬝ᵥ (e6GramR *ᵥ fun i => (e6SimpleRoot k i : ℝ)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e6GramR_symm i j]; ring
        rw [hsym2]; simp [dotProduct, e6GramR_mulVec_simpleRoot, h0]
      have hgram_ne : e6Gram *ᵥ r ≠ 0 := fun hgr0 => by
        have h6 := (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 r hr_mem).1; rw [hgr0, dotProduct_zero] at h6; norm_num at h6
      have hdot_sym : (fun i => (r i : ℝ)) ⬝ᵥ (e6GramR *ᵥ y) = ∑ i : Fin 6, ((e6Gram *ᵥ r) i : ℝ) * y i := by
        simp only [dotProduct, Matrix.mulVec, e6GramR, Matrix.map_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          have hs : e6Gram i j = e6Gram j i := by fin_cases i <;> fin_cases j <;> decide
          rw [hs]; ring
      rw [hdot_sym] at hr_dot
      rw [← e6_root_and_weight_cards.2.2.2.2.1] at hr_mem
      rcases Finset.mem_union.mp hr_mem with hp | hn
      · have hge : ∀ i : Fin 6, 0 ≤ (e6Gram *ᵥ r) i :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
        obtain ⟨j, hj⟩ : ∃ j : Fin 6, 0 < (e6Gram *ᵥ r) j := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hall i) (hge i))
        have hpos : 0 < ∑ i : Fin 6, ((e6Gram *ᵥ r) i : ℝ) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hge i) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (by exact_mod_cast hj) (hy j)⟩
        linarith
      · have hle' : ∀ i : Fin 6, (e6Gram *ᵥ r) i ≤ 0 :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hn)).2
        obtain ⟨j, hj⟩ : ∃ j : Fin 6, (e6Gram *ᵥ r) j < 0 := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hle' i) (hall i))
        have hneg : 0 < ∑ i : Fin 6, (-((e6Gram *ᵥ r) i : ℝ)) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hle' i)) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (neg_pos.mpr (by exact_mod_cast hj)) (hy j)⟩
        have hneg' : ∑ i : Fin 6, (-((e6Gram *ᵥ r) i : ℝ)) * y i = -(∑ i : Fin 6, ((e6Gram *ᵥ r) i : ℝ) * y i) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hw₀_one : w₀ = 1 := (e6_real_chamber_disjoint y z hy hz_pos w₀ rfl).2
  have h1 : weylMatR w₀ *ᵥ y = y := by rw [hw₀_one, weylMatR_one, Matrix.one_mulVec]
  simpa [h1] using hw₀_max w (hfin.mem_toFinset.mpr trivial)

/-- **Closed-Chamber Dominance Inequality (`W(E₆)`):** `⟨w · φ₁, φ₂⟩ ≤ ⟨φ₁, φ₂⟩` for dominant `φ₁, φ₂`. -/
theorem e6_weyl_dominant_dot_le {φ₁ φ₂ : Fin 6 → ℝ}
    (h₁ : IsDominantE6Cartan φ₁) (h₂ : IsDominantE6Cartan φ₂) (w : E6Weyl) :
    dotProduct (e6WeylCartanAct w φ₁) φ₂ ≤ dotProduct φ₁ φ₂ := by
  let x := e6SimpleRootPair φ₂; let y := e6SimpleRootPair φ₁; let u : Fin 6 → ℝ := fun _ => 1
  let A : ℝ := x ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ y)) - x ⬝ᵥ (e6GramR *ᵥ y)
  let B : ℝ := (x ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ u)) + u ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ y))) -
    (x ⬝ᵥ (e6GramR *ᵥ u) + u ⬝ᵥ (e6GramR *ᵥ y))
  let C : ℝ := u ⬝ᵥ (e6GramR *ᵥ (weylMatR w *ᵥ u)) - u ⬝ᵥ (e6GramR *ᵥ u)
  have hABC (ε : ℝ) (hε : 0 < ε) : A + B * ε + C * ε ^ 2 ≤ 0 := by
    have hq := e6_weyl_dominant_dot_le_strict (x + ε • u) (y + ε • u)
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, u, mul_one]; linarith [h₂ i])
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, u, mul_one]; linarith [h₁ i]) w
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hq
    dsimp only [A, B, C]; nlinarith
  have hA : A ≤ 0 := by
    by_contra hgt; push Not at hgt
    let D : ℝ := |B| + |C| + 1; have hD : 0 < D := by positivity
    let ε : ℝ := min 1 (A / (2 * D))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgt (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hεD : D * ε ≤ A / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD)).trans_eq (by field_simp [ne_of_gt hD])
    have hB : -(|B| * ε) ≤ B * ε := by nlinarith [neg_abs_le B]
    have hC : -(|C| * ε) ≤ C * ε ^ 2 := by
      have h1 : ε ^ 2 ≤ ε := by nlinarith
      have h2 : -(|C| * ε ^ 2) ≤ C * ε ^ 2 := by nlinarith [neg_abs_le C]
      have h3 : |C| * ε ^ 2 ≤ |C| * ε := mul_le_mul_of_nonneg_left h1 (abs_nonneg C); linarith
    have := hABC ε hε_pos; dsimp only [D] at hεD; nlinarith
  have h3L := e6Dot_eq_gram_div3 φ₂ (e6WeylCartanAct w φ₁)
  have h3R := e6Dot_eq_gram_div3 φ₂ φ₁
  rw [e6SimpleRootPair_weylCartanAct] at h3L
  rw [dotProduct_comm (e6WeylCartanAct w φ₁) φ₂, dotProduct_comm φ₁ φ₂]
  dsimp only [A, x, y] at hA; linarith

/-- **Weyl-Orbit Uniqueness in the Closed Dominant Chamber (`W(E₆)`):**
two closed dominant Cartan vectors in the same `W(E₆)`-orbit are equal. -/
theorem e6_weyl_dominant_unique {φ₁ φ₂ : Fin 6 → ℝ}
    (h₁ : IsDominantE6Cartan φ₁) (h₂ : IsDominantE6Cartan φ₂)
    {w : E6Weyl} (hw : e6WeylCartanAct w φ₁ = φ₂) : φ₁ = φ₂ := by
  have hle : dotProduct φ₂ φ₂ ≤ dotProduct φ₁ φ₂ := by have h := e6_weyl_dominant_dot_le h₁ h₂ w; rwa [hw] at h
  have hnorm : dotProduct φ₂ φ₂ = dotProduct φ₁ φ₁ := by
    have h1 := e6Dot_eq_gram_div3 φ₂ φ₂; have h2 := e6Dot_eq_gram_div3 φ₁ φ₁
    conv_rhs at h1 => rw [← hw, e6SimpleRootPair_weylCartanAct, weylMatR_gram_dot]
    linarith
  have hdiff : dotProduct (φ₁ - φ₂) (φ₁ - φ₂) ≤ 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm φ₂ φ₁]; linarith
  have h0 : dotProduct (φ₁ - φ₂) (φ₁ - φ₂) = 0 := le_antisymm hdiff (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  funext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i)))

end
end EverythingIsALie.CompactLie.E6Group
