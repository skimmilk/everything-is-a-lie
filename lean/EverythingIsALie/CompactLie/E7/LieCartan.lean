/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.LieExp

/-!
# Rank-7 Cartan Metric, 63-Root Bracket Decomposition, Regularity, and Normalizer

Builds on `CompactE7LieExp` to establish the four algebraic pillars on the rank-7 Cartan subalgebra
`t₇ = range e7OfCartan ⊂ E7LieAlg`:
1. Exact Cartan inner product `e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₂) = ψ₁ ⬝ᵥ (e7CartanR *ᵥ ψ₂)`.
2. Exact `63`-root Cartan bracket identity `e7Bracket (e7OfCartan ψ) (e7ParamMap p) = e7ParamMap (e7CartanBracketParam ψ p)`.
3. Explicit regular Cartan vector `e7RegCartan = e7OfCartan e7RhoAngle` with exact centralizer
   `e7Bracket Y e7RegCartan = 0 ↔ ∃ ψ, Y = e7OfCartan ψ`.
4. Exact normalizer-to-Weyl-group theorem `e7_normalizer_induces_weyl` via the `56` integral weights.
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. Exact Cartan Inner Product and Injectivity of `e7OfCartan` -/

abbrev e7CartanR : Matrix (Fin 7) (Fin 7) ℝ := CompactE7.e7Cartan.map (Int.cast : ℤ → ℝ)
abbrev e7GramR : Matrix (Fin 7) (Fin 7) ℝ := CompactE7.e7Gram.map (Int.cast : ℤ → ℝ)

lemma e7CartanR_mul_e7GramR : e7CartanR * e7GramR = (2 : ℝ) • 1 := by
  ext i j; have h := congrFun (congrFun CompactE7.e7Cartan_mul_e7Gram i) j
  simp only [e7CartanR, e7GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

lemma e7GramR_mul_e7CartanR : e7GramR * e7CartanR = (2 : ℝ) • 1 := by
  ext i j; have h := congrFun (congrFun CompactE7.e7Gram_mul_e7Cartan i) j
  simp only [e7CartanR, e7GramR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h ⊢
  exact_mod_cast h

theorem e7Inner_ofCartan (ψ₁ ψ₂ : Fin 7 → ℝ) :
    e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₂) = ψ₁ ⬝ᵥ (e7CartanR *ᵥ ψ₂) := by
  rw [e7OfCartan, LinearMap.coe_mk, AddHom.coe_mk, e7Inner_param]
  simp only [e7ParamInner, su3DiagAlg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_three, Pi.star_apply, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
    Complex.star_def, Matrix.conjTranspose_zero, Matrix.trace_zero,
    Complex.zero_re, star_zero, Finset.sum_const_zero, mul_zero, add_zero, Complex.add_re]
  simp only [show ∀ (x y : ℝ), (starRingEnd ℂ ((x : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)).re = x * y from fun x y => by simp [Complex.conj_I]]
  simp only [e7CartanR, dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_seven]
  simp only [e7CartanA, e7CartanB, e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1,
    CompactE7.e7Cartan, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_ofNat, Int.cast_zero, Int.cast_neg, Int.cast_one]
  ring

theorem e7OfCartan_injective : Function.Injective e7OfCartan := fun ψ₁ ψ₂ h => by
  funext i
  have h1 := congrArg (fun X => e7Inner X (e7OfCartan (e7GramR *ᵥ Pi.single i 1))) h
  rw [e7Inner_ofCartan, e7Inner_ofCartan, Matrix.mulVec_mulVec, e7CartanR_mul_e7GramR,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_single, mul_one,
    dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, smul_eq_mul] at h1
  linarith

/-! ### 2. Exact 63-Root Cartan Bracket Formula -/

def su3CartanBr (d : Fin 3 → ℝ) (U : SU3Alg) : SU3Alg :=
  ⟨Matrix.of fun i j => ((d i - d j : ℝ) : ℂ) * Complex.I * U.1 i j,
   ⟨by ext i j; have h := congrFun (congrFun U.2.1 i) j
       simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I] at h ⊢
       rw [show (starRingEnd ℂ) (U.1 j i) = -U.1 i j from h]; push_cast; ring,
    by simp [Matrix.trace, Matrix.diag_apply]⟩⟩

/-- Exact parameter-space action of `ad (e7OfCartan ψ)` exposing all `63` root frequencies. -/
def e7CartanBracketParam (ψ : Fin 7 → ℝ) (p : E7ParamR) : E7ParamR :=
  let a := e7CartanA ψ; let b := e7CartanB ψ; let c := e7CartanC ψ; let u := e7AngleToU1 ψ
  ((su3CartanBr a p.1.1, su3CartanBr b p.1.2.1, su3CartanBr c p.1.2.2.1,
    fun i j k => ((a i + b j + c k : ℝ) : ℂ) * Complex.I * p.1.2.2.2 i j k),
   0,
   (Matrix.of fun i j => ((a i - b j - 2 * u : ℝ) : ℂ) * Complex.I * p.2.2.1 i j,
    Matrix.of fun i j => ((b i - c j - 2 * u : ℝ) : ℂ) * Complex.I * p.2.2.2.1 i j,
    Matrix.of fun i j => ((c i - a j - 2 * u : ℝ) : ℂ) * Complex.I * p.2.2.2.2 i j))

private lemma e6_tri_cartan_block (d1 d2 d3 : Fin 3 → ℝ)
    (hd1 : d1 0 + d1 1 + d1 2 = 0) (hd2 : d2 0 + d2 1 + d2 2 = 0)
    (U1 U2 : SU3Alg) (T : TriTensorC) (M1 M2 M3 : Mat3C) (i k : Fin 3) :
    ((d1 i - d2 k : ℝ) : ℂ) * Complex.I *
      ((U1.1 * M1 - M1 * U2.1) i k + ∑ x, ∑ y, ∑ z, eps3 k x z * T i x y * M2 z y -
        ∑ x, ∑ y, ∑ z, eps3 y z i * (starRingEnd ℂ) (T z k x) * M3 x y) -
    (((U1.1 * Matrix.of (fun r s => ((d1 r - d2 s : ℝ) : ℂ) * Complex.I * M1 r s) -
        Matrix.of (fun r s => ((d1 r - d2 s : ℝ) : ℂ) * Complex.I * M1 r s) * U2.1) i k) +
      ∑ x, ∑ y, ∑ z, eps3 k x z * T i x y * (((d2 z - d3 y : ℝ) : ℂ) * Complex.I * M2 z y) -
      ∑ x, ∑ y, ∑ z, eps3 y z i * (starRingEnd ℂ) (T z k x) * (((d3 x - d1 y : ℝ) : ℂ) * Complex.I * M3 x y)) =
    ((su3CartanBr d1 U1).1 * M1 - M1 * (su3CartanBr d2 U2).1) i k +
      ∑ x, ∑ y, ∑ z, eps3 k x z * (((d1 i + d2 x + d3 y : ℝ) : ℂ) * Complex.I * T i x y) * M2 z y -
      ∑ x, ∑ y, ∑ z, eps3 y z i * (starRingEnd ℂ) (((d1 z + d2 k + d3 x : ℝ) : ℂ) * Complex.I * T z k x) * M3 x y := by
  have heps (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0) (x y z : Fin 3) (h0 : eps3 x y z ≠ 0) : d x + d y + d z = 0 := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [eps3] at h0 ⊢ <;> linarith
  simp only [su3CartanBr, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, mul_add, mul_sub,
    Finset.mul_sum, map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hsu : (∑ m, ((d1 i - d2 k : ℝ) : ℂ) * Complex.I * (U1.1 i m * M1 m k) -
        ∑ m, U1.1 i m * (((d1 m - d2 k : ℝ) : ℂ) * Complex.I * M1 m k)) -
      (∑ m, ((d1 i - d2 k : ℝ) : ℂ) * Complex.I * (M1 i m * U2.1 m k) -
        ∑ m, ((d1 i - d2 m : ℝ) : ℂ) * Complex.I * M1 i m * U2.1 m k) =
      (∑ m, ((d1 i - d1 m : ℝ) : ℂ) * Complex.I * U1.1 i m * M1 m k) -
      (∑ m, M1 i m * (((d2 m - d2 k : ℝ) : ℂ) * Complex.I * U2.1 m k)) := by
    congr 1 <;> (rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => ?_; push_cast; ring)
  have h1 : ∑ x, ∑ y, ∑ z, ((d1 i - d2 k : ℝ) : ℂ) * Complex.I * (eps3 k x z * T i x y * M2 z y) -
      ∑ x, ∑ y, ∑ z, eps3 k x z * T i x y * (((d2 z - d3 y : ℝ) : ℂ) * Complex.I * M2 z y) =
      ∑ x, ∑ y, ∑ z, eps3 k x z * (((d1 i + d2 x + d3 y : ℝ) : ℂ) * Complex.I * T i x y) * M2 z y := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : eps3 k x z = 0
    · simp [h0]
    · have hs := heps d2 hd2 k x z h0
      have hc : ((d1 i - d2 k : ℝ) : ℂ) - ((d2 z - d3 y : ℝ) : ℂ) = ((d1 i + d2 x + d3 y : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : d1 i - d2 k - (d2 z - d3 y) = d1 i + d2 x + d3 y)
      linear_combination eps3 k x z * T i x y * M2 z y * Complex.I * hc
  have h2 : ∑ x, ∑ y, ∑ z, ((d1 i - d2 k : ℝ) : ℂ) * Complex.I * (eps3 y z i * (starRingEnd ℂ) (T z k x) * M3 x y) -
      ∑ x, ∑ y, ∑ z, eps3 y z i * (starRingEnd ℂ) (T z k x) * (((d3 x - d1 y : ℝ) : ℂ) * Complex.I * M3 x y) =
      ∑ x, ∑ y, ∑ z, eps3 y z i * (((d1 z + d2 k + d3 x : ℝ) : ℂ) * -Complex.I * (starRingEnd ℂ) (T z k x)) * M3 x y := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h0 : eps3 y z i = 0
    · simp [h0]
    · have hs := heps d1 hd1 y z i h0
      have hc : ((d1 i - d2 k : ℝ) : ℂ) - ((d3 x - d1 y : ℝ) : ℂ) = -((d1 z + d2 k + d3 x : ℝ) : ℂ) := by
        exact_mod_cast (by linarith : d1 i - d2 k - (d3 x - d1 y) = -(d1 z + d2 k + d3 x))
      linear_combination eps3 y z i * (starRingEnd ℂ) (T z k x) * M3 x y * Complex.I * hc
  linear_combination hsu + h1 - h2

/-- **Exact 63-Root Cartan Bracket Identity:** `[e7OfCartan ψ, e7ParamMap p] = e7ParamMap (e7CartanBracketParam ψ p)`. -/
theorem e7Bracket_ofCartan_param (ψ : Fin 7 → ℝ) (p : E7ParamR) :
    e7Bracket (e7OfCartan ψ) (e7ParamMap p) = e7ParamMap (e7CartanBracketParam ψ p) := by
  let a := e7CartanA ψ; let b := e7CartanB ψ; let c := e7CartanC ψ; let u := e7AngleToU1 ψ
  let H6p : E6ParamR := (su3DiagAlg a (e6TriA_sum _), su3DiagAlg b (e6TriB_sum _), su3DiagAlg c (e6TriC_sum _), 0)
  let H6 : E6LieAlg := e6ParamMap H6p
  have hH6_tri (M : TriC) : albertToTri (H6.1 *ᵥ triToAlbert M) =
      (Matrix.of fun i j => ((a i - b j : ℝ) : ℂ) * Complex.I * M.1 i j,
       Matrix.of fun i j => ((b i - c j : ℝ) : ℂ) * Complex.I * M.2.1 i j,
       Matrix.of fun i j => ((c i - a j : ℝ) : ℂ) * Complex.I * M.2.2 i j) := by
    change albertToTri (triEndMat (e6TriOp H6p) *ᵥ triToAlbert M) = _
    rw [triEndMat_mulVec _ (e6TriOp_add H6p) (e6TriOp_smul H6p), albertToTri_triToAlbert, albertToTri_triToAlbert]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [H6p, e6TriOp, e6TriSu3, e6TriD1, e6TriD2, su3DiagAlg, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring)
  have hH_split : e7OfCartan ψ = e6AlgToE7 H6 + u1AlgToE7 u := by
    change e6AlgToE7 H6 + u1AlgToE7 u + e7OffAlg 0 = _; rw [map_zero, add_zero]
  have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
    rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
  have hbr_add_l (X₁ X₂ Y : E7LieAlg) : e7Bracket (X₁ + X₂) Y = e7Bracket X₁ Y + e7Bracket X₂ Y := Subtype.ext <| by
    change (X₁.1 + X₂.1) * Y.1 - Y.1 * (X₁.1 + X₂.1) = (X₁.1 * Y.1 - Y.1 * X₁.1) + (X₂.1 * Y.1 - Y.1 * X₂.1); rw [Matrix.add_mul, Matrix.mul_add]; abel
  have hbr_add_r (X Y₁ Y₂ : E7LieAlg) : e7Bracket X (Y₁ + Y₂) = e7Bracket X Y₁ + e7Bracket X Y₂ := Subtype.ext <| by
    change X.1 * (Y₁.1 + Y₂.1) - (Y₁.1 + Y₂.1) * X.1 = (X.1 * Y₁.1 - Y₁.1 * X.1) + (X.1 * Y₂.1 - Y₂.1 * X.1); rw [Matrix.mul_add, Matrix.add_mul]; abel
  have hbr_u1_e6 (D : E6LieAlg) : e7Bracket (u1AlgToE7 u) (e6AlgToE7 D) = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 ((blockFreud56 _ _ _ _ * blockFreud56 0 D.1 _ 0 - blockFreud56 0 D.1 _ 0 * blockFreud56 _ _ _ _) *ᵥ _) = toFreud56 ((0 : Mat56C) *ᵥ _)
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toFreud56_sub, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec,
      toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, Matrix.zero_mulVec, toFreud56_zero]
    simp [Matrix.smul_mulVec, Matrix.mulVec_smul]
  have hbr_e6 : e7Bracket (e6AlgToE7 H6) (e6AlgToE7 (e6ParamMap p.1)) = e6AlgToE7 (e6ParamMap (e7CartanBracketParam ψ p).1) := by
    have hD6 : H6.1 * (e6ParamMap p.1).1 - (e6ParamMap p.1).1 * H6.1 = (e6ParamMap (e7CartanBracketParam ψ p).1).1 := Matrix.ext_of_mulVec_single fun j => by
      apply hinj; set M := albertToTri (Pi.single j (1 : ℂ))
      have hsub (X Y : Vec27C) : albertToTri (X - Y) = albertToTri X - albertToTri Y := by
        rw [sub_eq_add_neg, albertToTri_add, show albertToTri (-Y) = -albertToTri Y by simpa using albertToTri_smul (-1) Y, ← sub_eq_add_neg]
      have hL : albertToTri ((H6.1 * (e6ParamMap p.1).1 - (e6ParamMap p.1).1 * H6.1) *ᵥ Pi.single j 1) =
          albertToTri (H6.1 *ᵥ triToAlbert (e6TriOp p.1 M)) - e6TriOp p.1 (albertToTri (H6.1 *ᵥ triToAlbert M)) := by
        rw [Matrix.sub_mulVec, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change albertToTri (H6.1 *ᵥ (triEndMat (e6TriOp p.1) *ᵥ Pi.single j 1)) - albertToTri (triEndMat (e6TriOp p.1) *ᵥ (H6.1 *ᵥ Pi.single j 1)) = _
        rw [triEndMat_mulVec _ (e6TriOp_add p.1) (e6TriOp_smul p.1), triEndMat_mulVec _ (e6TriOp_add p.1) (e6TriOp_smul p.1),
          albertToTri_triToAlbert, triToAlbert_albertToTri]
      have hR : albertToTri ((e6ParamMap (e7CartanBracketParam ψ p).1).1 *ᵥ Pi.single j 1) = e6TriOp (e7CartanBracketParam ψ p).1 M := by
        change albertToTri (triEndMat (e6TriOp _) *ᵥ Pi.single j 1) = _; rw [triEndMat_mulVec _ (e6TriOp_add _) (e6TriOp_smul _), albertToTri_triToAlbert]
      rw [hL, hR, hH6_tri, hH6_tri]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext i k; simpa [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, e7CartanBracketParam, sub_eq_add_neg] using
          e6_tri_cartan_block a b c (e6TriA_sum _) (e6TriB_sum _) p.1.1 p.1.2.1 p.1.2.2.2 M.1 M.2.1 M.2.2 i k
      · ext i k
        have h := e6_tri_cartan_block b c a (e6TriB_sum _) (e6TriC_sum _) p.1.2.1 p.1.2.2.1 (fun x y z => p.1.2.2.2 z x y) M.2.1 M.2.2 M.1 i k
        have hadd (r s t : ℝ) : r + s + t = t + r + s := by ring
        simpa [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, e7CartanBracketParam, sub_eq_add_neg, hadd] using h
      · ext i k
        have h := e6_tri_cartan_block c a b (e6TriC_sum _) (e6TriA_sum _) p.1.2.2.1 p.1.1 (fun x y z => p.1.2.2.2 y z x) M.2.2 M.1 M.2.1 i k
        have hadd (r s t : ℝ) : r + s + t = s + t + r := by ring
        simpa [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, e7CartanBracketParam, sub_eq_add_neg, hadd] using h
    refine Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
      have hDc : H6.1.map (starRingEnd ℂ) * (e6ParamMap p.1).1.map (starRingEnd ℂ) -
          (e6ParamMap p.1).1.map (starRingEnd ℂ) * H6.1.map (starRingEnd ℂ) =
          (e6ParamMap (e7CartanBracketParam ψ p).1).1.map (starRingEnd ℂ) := by
        rw [← hD6]; ext i k; simp [Matrix.mul_apply, map_sum, map_mul]
      change toFreud56 ((blockFreud56 0 H6.1 _ 0 * blockFreud56 0 (e6ParamMap p.1).1 _ 0 - blockFreud56 0 (e6ParamMap p.1).1 _ 0 * blockFreud56 0 H6.1 _ 0) *ᵥ _) =
        toFreud56 (blockFreud56 0 _ _ 0 *ᵥ _)
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toFreud56_sub, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec,
        toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
      refine Prod.ext (by simp) (Prod.ext ?_ (Prod.ext ?_ (by simp)))
      · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hD6]
      · dsimp only; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, hDc]
  have hbr_u1 : e7Bracket (e7OfCartan ψ) (u1AlgToE7 p.2.1) = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [hH_split]; change toFreud56 (((blockFreud56 0 H6.1 _ 0 + blockFreud56 _ _ _ _) * blockFreud56 _ _ _ _ - blockFreud56 _ _ _ _ * (blockFreud56 0 H6.1 _ 0 + blockFreud56 _ _ _ _)) *ᵥ _) = toFreud56 ((0 : Mat56C) *ᵥ _)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      toFreud56_sub, toFreud56_add, toFreud56_blockFreud56_mulVec, Matrix.zero_mulVec, toFreud56_zero, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))
  have hbr_off : e7Bracket (e7OfCartan ψ) (e7OffAlg p.2.2) = e7OffAlg (e7CartanBracketParam ψ p).2.2 := by
    let W := triToAlbert p.2.2; let W' := triToAlbert (e7CartanBracketParam ψ p).2.2
    have hW'_eq : W' = H6.1 *ᵥ W - (((2 * u : ℝ) : ℂ) * Complex.I) • W := by
      apply hinj; rw [albertToTri_triToAlbert, show albertToTri (H6.1 *ᵥ W - (((2 * u : ℝ) : ℂ) * Complex.I) • W) =
          albertToTri (H6.1 *ᵥ W) - albertToTri ((((2 * u : ℝ) : ℂ) * Complex.I) • W) by
        rw [sub_eq_add_neg, albertToTri_add, show albertToTri (-((((2 * u : ℝ) : ℂ) * Complex.I) • W)) =
          -albertToTri ((((2 * u : ℝ) : ℂ) * Complex.I) • W) by simpa using albertToTri_smul (-1) _, ← sub_eq_add_neg],
        hH6_tri, albertToTri_smul, albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [e7CartanBracketParam]; ring)
    have hW'c_eq : vecConj W' = H6.1.map (starRingEnd ℂ) *ᵥ vecConj W + (((2 * u : ℝ) : ℂ) * Complex.I) • vecConj W := by
      rw [hW'_eq, vecConj_sub, vecConj_smul, show vecConj (H6.1 *ᵥ W) = H6.1.map (starRingEnd ℂ) *ᵥ vecConj W by
        funext i; simp [vecConj, Matrix.mulVec, dotProduct]]
      funext i; simp [Complex.conj_I]
    have hdot_adj (X Y : Vec27C) : dotProduct (H6.1 *ᵥ X) Y + dotProduct X (H6.1.map (starRingEnd ℂ) *ᵥ Y) = 0 := by
      have hT : H6.1ᵀ = -H6.1.map (starRingEnd ℂ) := by
        ext i j; have h := congrFun (congrFun H6.2.1 i) j; simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.map_apply] using congrArg (starRingEnd ℂ) h
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]; ring
    have hcross_D6 (X Y : Vec27C) : H6.1.map (starRingEnd ℂ) *ᵥ albertCrossC X Y = albertCrossC (H6.1 *ᵥ X) Y + albertCrossC X (H6.1 *ᵥ Y) := by
      have h1 (Z : Vec27C) : albertCrossC Z (H6.1 *ᵥ Z) = H6.1.map (starRingEnd ℂ) *ᵥ albertSharpC Z := by
        have hpol (U : Vec27C) : dotProduct (albertCrossC Z (H6.1 *ᵥ Z)) U = dotProduct (H6.1.map (starRingEnd ℂ) *ᵥ albertSharpC Z) U := by
          have ha := H6.2.2 (Z + U); have hb := H6.2.2 (Z - U); have hc := H6.2.2 Z; have hd := H6.2.2 U
          have hsa (P Q : Vec27C) : albertSharpC (P + Q) = albertSharpC P + albertCrossC P Q + albertSharpC Q := by unfold albertCrossC; abel
          have hsb (P Q : Vec27C) : albertSharpC (P - Q) = albertSharpC P - albertCrossC P Q + albertSharpC Q := by
            rw [sub_eq_add_neg, hsa, albertSharpC_neg, show albertCrossC P (-Q) = -albertCrossC P Q by simpa using albertCrossC_smul_right (-1) P Q]; abel
          rw [hsa, Matrix.mulVec_add, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, hc, hd] at ha
          rw [hsb, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub, hc, hd] at hb
          have hlin : dotProduct (albertSharpC Z) (H6.1 *ᵥ U) + dotProduct (albertCrossC Z U) (H6.1 *ᵥ Z) = 0 := by linear_combination (1 / 2 : ℂ) * (ha - hb)
          have hcr : dotProduct (albertCrossC Z U) (H6.1 *ᵥ Z) = dotProduct (albertCrossC Z (H6.1 *ᵥ Z)) U := by
            rw [dotProduct_albertCrossC_symm, albertCrossC_comm U, ← dotProduct_albertCrossC_symm]
          have hadj := hdot_adj U (albertSharpC Z)
          rw [dotProduct_comm (H6.1 *ᵥ U), dotProduct_comm U] at hadj; rw [hcr] at hlin; linear_combination hlin - hadj
        funext i; simpa [dotProduct_single] using hpol (Pi.single i 1)
      have hp := h1 (X + Y); have hx := h1 X; have hy := h1 Y
      have hsa : albertSharpC (X + Y) = albertSharpC X + albertCrossC X Y + albertSharpC Y := by unfold albertCrossC; abel
      have hca (P Q R : Vec27C) : albertCrossC (P + Q) R = albertCrossC P R + albertCrossC Q R := by
        rw [albertCrossC_comm, albertCrossC_add_right, albertCrossC_comm, albertCrossC_comm R Q]
      rw [hsa, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, hca, albertCrossC_add_right, albertCrossC_add_right, hx, hy, albertCrossC_comm Y (H6.1 *ᵥ X)] at hp
      exact eq_of_sub_eq_zero (by linear_combination -hp)
    have hcross_D6c (X Y : Vec27C) : H6.1 *ᵥ albertCrossC X Y = albertCrossC (H6.1.map (starRingEnd ℂ) *ᵥ X) Y + albertCrossC X (H6.1.map (starRingEnd ℂ) *ᵥ Y) := by
      have h := congrArg vecConj (hcross_D6 (vecConj X) (vecConj Y))
      have hcc (Z : Vec27C) : vecConj (H6.1.map (starRingEnd ℂ) *ᵥ Z) = H6.1 *ᵥ vecConj Z := by funext i; simp [vecConj, Matrix.mulVec, dotProduct]
      have hcc2 (Z : Vec27C) : vecConj (H6.1 *ᵥ Z) = H6.1.map (starRingEnd ℂ) *ᵥ vecConj Z := by funext i; simp [vecConj, Matrix.mulVec, dotProduct]
      have hcr (A B : Vec27C) : vecConj (albertCrossC A B) = albertCrossC (vecConj A) (vecConj B) := by
        unfold albertCrossC; rw [vecConj_sub, vecConj_sub, vecConj_albertSharpC, vecConj_albertSharpC, vecConj_albertSharpC, vecConj_add]
      simpa [hcc, hcc2, hcr, vecConj_add, vecConj_vecConj] using h
    refine Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
      let v : Vec56C := Pi.single j 1; let cu : ℂ := (u : ℂ) * Complex.I
      have hH_mv (x : Vec56C) : toFreud56 ((e7OfCartan ψ).1 *ᵥ x) =
          (-3 * cu * (toFreud56 x).1, H6.1 *ᵥ (toFreud56 x).2.1 + cu • (toFreud56 x).2.1,
           H6.1.map (starRingEnd ℂ) *ᵥ (toFreud56 x).2.2.1 - cu • (toFreud56 x).2.2.1, 3 * cu * (toFreud56 x).2.2.2) := by
        rw [hH_split]; change toFreud56 ((blockFreud56 0 H6.1 _ 0 + blockFreud56 (-3 * cu) (cu • 1) (-cu • 1) (3 * cu)) *ᵥ x) = _
        rw [Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
        simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
      change toFreud56 (((e7OfCartan ψ).1 * e7OffMat W - e7OffMat W * (e7OfCartan ψ).1) *ᵥ v) = toFreud56 (e7OffMat W' *ᵥ v)
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, e7OffMat_mulVec,
        toFreud56_sub, Matrix.mulVec_sub, toFreud56_sub, toFreud56_sub, toFreud56_sub, hH_mv, hH_mv]
      simp only [e7EMinusAct, e7EPlusAct, toFreud56_ofFreud56, hH_mv]
      rw [hW'c_eq, hW'_eq]
      simp only [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, albertCrossC_add_right, albertCrossC_smul_right,
        show ∀ P Q R, albertCrossC (P + Q) R = albertCrossC P R + albertCrossC Q R from fun P Q R => by rw [albertCrossC_comm, albertCrossC_add_right, albertCrossC_comm, albertCrossC_comm R Q],
        show ∀ P Q R, albertCrossC (P - Q) R = albertCrossC P R - albertCrossC Q R from fun P Q R => by rw [sub_eq_add_neg, albertCrossC_comm, albertCrossC_add_right, albertCrossC_comm, albertCrossC_comm R (-Q), show albertCrossC (-Q) R = -albertCrossC Q R by rw [albertCrossC_comm]; simpa [albertCrossC_comm] using albertCrossC_smul_right (-1) R Q, ← sub_eq_add_neg],
        show ∀ P Q R, albertCrossC P (Q - R) = albertCrossC P Q - albertCrossC P R from fun P Q R => by rw [sub_eq_add_neg, albertCrossC_add_right, show albertCrossC P (-R) = -albertCrossC P R by simpa using albertCrossC_smul_right (-1) P R, ← sub_eq_add_neg],
        show ∀ (k : ℂ) P Q, albertCrossC (k • P) Q = k • albertCrossC P Q from fun k P Q => by rw [albertCrossC_comm, albertCrossC_smul_right, albertCrossC_comm],
        hcross_D6, hcross_D6c, cu]
      refine Prod.ext (by push_cast; linear_combination -hdot_adj W (toFreud56 v).2.2.1)
        (Prod.ext (by ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]; push_cast; ring)
          (Prod.ext (by ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]; push_cast; ring)
            (by rw [dotProduct_comm (vecConj W) (H6.1 *ᵥ (toFreud56 v).2.1), dotProduct_comm (Matrix.map H6.1 (starRingEnd ℂ) *ᵥ vecConj W)]; push_cast; linear_combination hdot_adj (toFreud56 v).2.1 (vecConj W))))
  change e7Bracket (e7OfCartan ψ) (e6AlgToE7 (e6ParamMap p.1) + u1AlgToE7 p.2.1 + e7OffAlg p.2.2) =
    e6AlgToE7 (e6ParamMap (e7CartanBracketParam ψ p).1) + u1AlgToE7 0 + e7OffAlg (e7CartanBracketParam ψ p).2.2
  rw [hbr_add_r, hbr_add_r, hbr_u1, add_zero, map_zero, add_zero, hbr_off]
  congr 1; rw [hH_split, hbr_add_l, hbr_e6, hbr_u1_e6, add_zero]

/-! ### 3. Regular Cartan Element `e7RegCartan` and Exact Centralizer -/

/-- Explicit regular Weyl-vector angle `e7RhoAngle = (1/2) * e7GramR * [1,...,1]` (`α_k · ρ = 1`). -/
def e7RhoAngle : Fin 7 → ℝ := ((1 : ℝ) / 2) • (e7GramR *ᵥ fun _ => 1)

/-- Explicit regular Cartan element `e7RegCartan = e7OfCartan e7RhoAngle ∈ E7LieAlg`. -/
def e7RegCartan : E7LieAlg := e7OfCartan e7RhoAngle

lemma e7CartanR_mulVec_rho : e7CartanR *ᵥ e7RhoAngle = fun _ => 1 := by
  rw [e7RhoAngle, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e7CartanR_mul_e7GramR, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]; norm_num

/-- **Exact Regularity of `e7RegCartan`:** `[Y, T₀] = 0 ↔ Y ∈ range e7OfCartan`. -/
theorem e7_bracket_reg_eq_zero_iff (Y : E7LieAlg) :
    e7Bracket Y e7RegCartan = 0 ↔ ∃ ψ : Fin 7 → ℝ, Y = e7OfCartan ψ := by
  constructor
  · intro h0
    obtain ⟨p, rfl⟩ := e7ParamMap_surjective Y
    have h1 : e7Bracket e7RegCartan (e7ParamMap p) = 0 := Subtype.ext <| by
      have h := congrArg Subtype.val h0; change (e7ParamMap p).1 * e7RegCartan.1 - e7RegCartan.1 * (e7ParamMap p).1 = 0 at h
      change e7RegCartan.1 * (e7ParamMap p).1 - (e7ParamMap p).1 * e7RegCartan.1 = 0
      rw [show e7RegCartan.1 * (e7ParamMap p).1 - (e7ParamMap p).1 * e7RegCartan.1 = -((e7ParamMap p).1 * e7RegCartan.1 - e7RegCartan.1 * (e7ParamMap p).1) by abel, h, neg_zero]
    rw [e7RegCartan, e7Bracket_ofCartan_param] at h1
    have hp0 : e7CartanBracketParam e7RhoAngle p = 0 := e7ParamMap_injective (by simpa using h1)
    have hrho : e7RhoAngle = ![17, 49 / 2, 33, 48, 75 / 2, 26, 27 / 2] := by
      ext i; fin_cases i <;>
        (simp only [e7RhoAngle, e7GramR, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_seven, smul_eq_mul];
         simp [CompactE7.e7Gram]; norm_num)
    have ha_val : e7CartanA e7RhoAngle = ![6, -5, -1] := by
      rw [hrho]; ext i; fin_cases i <;> (simp [e7CartanA, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1]; norm_num)
    have hb_val : e7CartanB e7RhoAngle = ![-2, 3, -1] := by
      rw [hrho]; ext i; fin_cases i <;> (simp [e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1]; norm_num)
    have hc_val : e7CartanC e7RhoAngle = ![1, 0, -1] := by
      rw [hrho]; ext i; fin_cases i <;> (simp [e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1]; norm_num)
    have hu_val : e7AngleToU1 e7RhoAngle = -(9 / 2) := by
      rw [hrho]; simp [e7AngleToU1]; norm_num
    have hkill {r : ℝ} {z : ℂ} (hr : r ≠ 0) (hz : (r : ℂ) * Complex.I * z = 0) : z = 0 :=
      (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero)
    have hdiag_su (d : Fin 3 → ℝ) (hd : ∀ i j : Fin 3, i ≠ j → d i - d j ≠ 0) (U : SU3Alg) (hU : su3CartanBr d U = 0) :
        ∀ i j : Fin 3, i ≠ j → U.1 i j = 0 := fun i j hij =>
      hkill (hd i j hij) (by simpa [su3CartanBr] using congrFun (congrFun (congrArg Subtype.val hU) i) j)
    have hU1 := hdiag_su _ (fun i j hij => by rw [ha_val]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num) p.1.1 (congrArg (fun q : E7ParamR => q.1.1) hp0)
    have hU2 := hdiag_su _ (fun i j hij => by rw [hb_val]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num) p.1.2.1 (congrArg (fun q : E7ParamR => q.1.2.1) hp0)
    have hU3 := hdiag_su _ (fun i j hij => by rw [hc_val]; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num) p.1.2.2.1 (congrArg (fun q : E7ParamR => q.1.2.2.1) hp0)
    have hT : p.1.2.2.2 = 0 := funext fun i => funext fun j => funext fun k =>
      hkill (show e7CartanA e7RhoAngle i + e7CartanB e7RhoAngle j + e7CartanC e7RhoAngle k ≠ 0 by rw [ha_val, hb_val, hc_val]; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num)
        (by simpa [e7CartanBracketParam] using congrFun (congrFun (congrFun (congrArg (fun q : E7ParamR => q.1.2.2.2) hp0) i) j) k)
    have hW : p.2.2 = 0 := Prod.ext
      (by ext i j; exact hkill (show e7CartanA e7RhoAngle i - e7CartanB e7RhoAngle j - 2 * e7AngleToU1 e7RhoAngle ≠ 0 by rw [ha_val, hb_val, hu_val]; fin_cases i <;> fin_cases j <;> norm_num)
            (by simpa [e7CartanBracketParam] using congrFun (congrFun (congrArg (fun q : E7ParamR => q.2.2.1) hp0) i) j))
      (Prod.ext
        (by ext i j; exact hkill (show e7CartanB e7RhoAngle i - e7CartanC e7RhoAngle j - 2 * e7AngleToU1 e7RhoAngle ≠ 0 by rw [hb_val, hc_val, hu_val]; fin_cases i <;> fin_cases j <;> norm_num)
              (by simpa [e7CartanBracketParam] using congrFun (congrFun (congrArg (fun q : E7ParamR => q.2.2.2.1) hp0) i) j))
        (by ext i j; exact hkill (show e7CartanC e7RhoAngle i - e7CartanA e7RhoAngle j - 2 * e7AngleToU1 e7RhoAngle ≠ 0 by rw [hc_val, ha_val, hu_val]; fin_cases i <;> fin_cases j <;> norm_num)
              (by simpa [e7CartanBracketParam] using congrFun (congrFun (congrArg (fun q : E7ParamR => q.2.2.2.2) hp0) i) j)))
    let a0 := (p.1.1.1 0 0).im; let a1 := (p.1.1.1 1 1).im
    let b0 := (p.1.2.1.1 0 0).im; let b1 := (p.1.2.1.1 1 1).im
    let c0 := (p.1.2.2.1.1 0 0).im; let c1 := (p.1.2.2.1.1 1 1).im; let r := p.2.1
    let ψ : Fin 7 → ℝ := ![a0 - b0 - 2 * r, a0 - a1 - 3 * r, 2 * a0 + b1 - 4 * r, 2 * a0 - a1 + b1 + c0 - 6 * r,
      a0 - a1 + b1 + c0 + c1 - 5 * r, -a1 + b1 - 4 * r, -3 * r]
    refine ⟨ψ, ?_⟩; change e7ParamMap p = e7ParamMap _; congr 1
    have hsu_eq (U : SU3Alg) (hU : ∀ i j : Fin 3, i ≠ j → U.1 i j = 0) (d : Fin 3 → ℝ) (hd : d 0 + d 1 + d 2 = 0)
        (h0 : d 0 = (U.1 0 0).im) (h1 : d 1 = (U.1 1 1).im) : U = su3DiagAlg d hd := Subtype.ext <| by
      have hre (i : Fin 3) : (U.1 i i).re = 0 := by have h := congrArg Complex.re (congrFun (congrFun U.2.1 i) i); simp [Matrix.conjTranspose_apply] at h; linarith
      have htr : (U.1 0 0).im + (U.1 1 1).im + (U.1 2 2).im = 0 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using congrArg Complex.im U.2.2
      ext i j; by_cases hij : i = j
      · subst hij; apply Complex.ext
        · simp [su3DiagAlg, hre]
        · fin_cases i <;> (simp [su3DiagAlg]; linarith)
      · simp [su3DiagAlg, hij, hU i j hij]
    refine Prod.ext (Prod.ext (hsu_eq p.1.1 hU1 _ (e6TriA_sum _) (by simp [e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring) (by simp [e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring))
      (Prod.ext (hsu_eq p.1.2.1 hU2 _ (e6TriB_sum _) (by simp [e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring) (by simp [e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring))
        (Prod.ext (hsu_eq p.1.2.2.1 hU3 _ (e6TriC_sum _) (by simp [e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring) (by simp [e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, ψ]; ring)) hT)))
      (Prod.ext (by simp [e7AngleToU1, ψ, r]; ring) hW)
  · rintro ⟨ψ, rfl⟩
    have h := e7Bracket_ofCartan_param e7RhoAngle ((su3DiagAlg (e7CartanA ψ) (e6TriA_sum _), su3DiagAlg (e7CartanB ψ) (e6TriB_sum _), su3DiagAlg (e7CartanC ψ) (e6TriC_sum _), 0), e7AngleToU1 ψ, 0)
    have h0 : e7CartanBracketParam e7RhoAngle ((su3DiagAlg (e7CartanA ψ) (e6TriA_sum _), su3DiagAlg (e7CartanB ψ) (e6TriB_sum _), su3DiagAlg (e7CartanC ψ) (e6TriC_sum _), 0), e7AngleToU1 ψ, 0) = 0 :=
      Prod.ext (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
        (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
          (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij]) (by funext i j k; simp [e7CartanBracketParam]))))
        (Prod.ext rfl (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (by ext i j; simp [e7CartanBracketParam]))))
    rw [h0, map_zero] at h
    exact Subtype.ext <| by
      have h' := congrArg Subtype.val h; change e7RegCartan.1 * (e7OfCartan ψ).1 - (e7OfCartan ψ).1 * e7RegCartan.1 = 0 at h'
      change (e7OfCartan ψ).1 * e7RegCartan.1 - e7RegCartan.1 * (e7OfCartan ψ).1 = 0
      rw [show (e7OfCartan ψ).1 * e7RegCartan.1 - e7RegCartan.1 * (e7OfCartan ψ).1 = -(e7RegCartan.1 * (e7OfCartan ψ).1 - (e7OfCartan ψ).1 * e7RegCartan.1) by abel, h', neg_zero]

/-! ### 4. Exact Normalizer-to-Weyl-Group Theorem (`N_{CompactE7}(t₇) → W(E₇)`) -/

private lemma e7_weight_int_aux :
    (∀ i : Fin 3, ∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanA ψ i - e7CartanA ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
    (∀ i : Fin 3, ∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanB ψ i - e7CartanB ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
    (∀ i : Fin 3, ∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanC ψ i - e7CartanC ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
    (∃ c : Fin 7 → ℤ, ∀ ψ, e7AngleToU1 ψ + e7CartanA ψ 0 - e7CartanB ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
    (∃ c : Fin 7 → ℤ, ∀ ψ, e7AngleToU1 ψ + e7CartanB ψ 0 - e7CartanC ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
    (∃ c : Fin 7 → ℤ, ∀ ψ, e7AngleToU1 ψ + e7CartanC ψ 0 - e7CartanA ψ 0 = ∑ k, (c k : ℝ) * ψ k) := by
  have hk : ∀ i : Fin 3,
      (∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanA ψ i - e7CartanA ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
      (∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanB ψ i - e7CartanB ψ 0 = ∑ k, (c k : ℝ) * ψ k) ∧
      (∃ c : Fin 7 → ℤ, ∀ ψ, e7CartanC ψ i - e7CartanC ψ 0 = ∑ k, (c k : ℝ) * ψ k) := fun i => by
    fin_cases i
    · exact ⟨⟨0, fun ψ => by simp⟩, ⟨0, fun ψ => by simp⟩, ⟨0, fun ψ => by simp⟩⟩
    · exact ⟨⟨![0, -1, 0, 0, 0, 0, 1], fun ψ => by simp [e7CartanA, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
        ⟨![1, -1, 0, 0, 0, 1, -1], fun ψ => by simp [e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
        ⟨![0, 1, 1, -2, 1, 0, 0], fun ψ => by simp [e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩⟩
    · exact ⟨⟨![0, 0, -1, 0, 0, 1, 0], fun ψ => by simp [e7CartanA, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
        ⟨![2, 0, -1, 0, 0, 0, 0], fun ψ => by simp [e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
        ⟨![0, 1, 1, -1, -1, 1, 0], fun ψ => by simp [e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩⟩
  refine ⟨fun i => (hk i).1, fun i => (hk i).2.1, fun i => (hk i).2.2,
    ⟨![1, 0, 0, 0, 0, 0, -1], fun ψ => by simp [e7CartanA, e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
    ⟨![-1, 1, 1, -1, 0, 0, 0], fun ψ => by simp [e7CartanB, e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩,
    ⟨![0, -1, -1, 1, 0, 0, 0], fun ψ => by simp [e7CartanC, e7CartanA, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring⟩⟩

private lemma e7OfCartan_eigval_int {v : Vec56C} (hv : v ≠ 0) (lam : (Fin 7 → ℝ) → ℝ)
    (heig : ∀ ψ, (e7OfCartan ψ).1 *ᵥ v = (((lam ψ : ℝ) : ℂ) * Complex.I) • v) :
    ∃ c : Fin 7 → ℤ, ∀ ψ, lam ψ = ∑ k : Fin 7, (c k : ℝ) * ψ k := by
  have heq {a b : ℝ} {z : ℂ} (hz : z ≠ 0) (h : ((a : ℂ) * Complex.I) * z = ((b : ℂ) * Complex.I) * z) : a = b :=
    Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ hz h))
  have hint_comb {f1 f2 f3 : (Fin 7 → ℝ) → ℝ} (h1 : ∃ c : Fin 7 → ℤ, ∀ ψ, f1 ψ = ∑ k, (c k : ℝ) * ψ k)
      (h2 : ∃ c : Fin 7 → ℤ, ∀ ψ, f2 ψ = ∑ k, (c k : ℝ) * ψ k) (h3 : ∃ c : Fin 7 → ℤ, ∀ ψ, f3 ψ = ∑ k, (c k : ℝ) * ψ k) :
      ∃ c : Fin 7 → ℤ, ∀ ψ, f1 ψ + f2 ψ - f3 ψ = ∑ k, (c k : ℝ) * ψ k := by
    rcases h1 with ⟨c1, hc1⟩; rcases h2 with ⟨c2, hc2⟩; rcases h3 with ⟨c3, hc3⟩
    refine ⟨fun k => c1 k + c2 k - c3 k, fun ψ => ?_⟩
    rw [hc1, hc2, hc3]; simp only [Int.cast_sub, Int.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hint_neg {f : (Fin 7 → ℝ) → ℝ} (h : ∃ c : Fin 7 → ℤ, ∀ ψ, f ψ = ∑ k, (c k : ℝ) * ψ k) :
      ∃ c : Fin 7 → ℤ, ∀ ψ, -f ψ = ∑ k, (c k : ℝ) * ψ k := by
    rcases h with ⟨c, hc⟩; refine ⟨fun k => -c k, fun ψ => ?_⟩
    rw [hc]; simp [Finset.sum_neg_distrib]
  have hwt := e7_weight_int_aux
  have h56 (ψ : Fin 7 → ℝ) := congrArg toFreud56 (heig ψ)
  simp only [e7OfCartan_mulVec_toFreud56, toFreud56_smul] at h56
  by_cases h1 : (toFreud56 v).1 ≠ 0
  · refine ⟨![0, 0, 0, 0, 0, 0, 1], fun ψ => ?_⟩
    have h := heq h1 (congrArg Prod.fst (h56 ψ)).symm
    rw [h]; simp [e7AngleToU1, Fin.sum_univ_seven]; ring
  · by_cases h4 : (toFreud56 v).2.2.2 ≠ 0
    · refine ⟨![0, 0, 0, 0, 0, 0, -1], fun ψ => ?_⟩
      have h := heq h4 (congrArg (fun p : Freud56 => p.2.2.2) (h56 ψ)).symm
      rw [h]; simp [e7AngleToU1, Fin.sum_univ_seven]; ring
    · by_cases h2 : albertToTri (toFreud56 v).2.1 ≠ 0
      · have h2t (ψ : Fin 7 → ℝ) := congrArg (fun p : Freud56 => albertToTri p.2.1) (h56 ψ)
        simp only [albertToTri_triToAlbert, albertToTri_smul] at h2t
        by_cases h21 : (albertToTri (toFreud56 v).2.1).1 ≠ 0
        · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.1).1 i j ≠ 0 := by
            by_contra h; push Not at h; exact h21 (Matrix.ext fun i j => h i j)
          obtain ⟨c, hc⟩ := hint_comb hwt.2.2.2.1 (hwt.1 i) (hwt.2.1 j)
          exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg Prod.fst (h2t ψ)) i) j).symm, ← hc ψ]; ring⟩
        · by_cases h22 : (albertToTri (toFreud56 v).2.1).2.1 ≠ 0
          · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.1).2.1 i j ≠ 0 := by
              by_contra h; push Not at h; exact h22 (Matrix.ext fun i j => h i j)
            obtain ⟨c, hc⟩ := hint_comb hwt.2.2.2.2.1 (hwt.2.1 i) (hwt.2.2.1 j)
            exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg (fun t : TriC => t.2.1) (h2t ψ)) i) j).symm, ← hc ψ]; ring⟩
          · have h23 : (albertToTri (toFreud56 v).2.1).2.2 ≠ 0 := fun hz => h2 (Prod.ext (not_not.mp h21) (Prod.ext (not_not.mp h22) hz))
            obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.1).2.2 i j ≠ 0 := by
              by_contra h; push Not at h; exact h23 (Matrix.ext fun i j => h i j)
            obtain ⟨c, hc⟩ := hint_comb hwt.2.2.2.2.2 (hwt.2.2.1 i) (hwt.1 j)
            exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg (fun t : TriC => t.2.2) (h2t ψ)) i) j).symm, ← hc ψ]; ring⟩
      · have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
          rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
        have ha0 : albertToTri 0 = 0 := by simpa using albertToTri_smul 0 0
        have h3 : albertToTri (toFreud56 v).2.2.1 ≠ 0 := fun hz => hv <| freud56_ext <| by
          rw [toFreud56_zero]
          exact Prod.ext (not_not.mp h1) (Prod.ext (hinj _ _ (by rw [not_not.mp h2, ha0]))
            (Prod.ext (hinj _ _ (by rw [hz, ha0])) (not_not.mp h4)))
        have h3t (ψ : Fin 7 → ℝ) := congrArg (fun p : Freud56 => albertToTri p.2.2.1) (h56 ψ)
        simp only [albertToTri_triToAlbert, albertToTri_smul] at h3t
        by_cases h31 : (albertToTri (toFreud56 v).2.2.1).1 ≠ 0
        · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.2.1).1 i j ≠ 0 := by
            by_contra h; push Not at h; exact h31 (Matrix.ext fun i j => h i j)
          obtain ⟨c, hc⟩ := hint_neg (hint_comb hwt.2.2.2.1 (hwt.1 j) (hwt.2.1 i))
          exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg Prod.fst (h3t ψ)) i) j).symm, ← hc ψ]; ring⟩
        · by_cases h32 : (albertToTri (toFreud56 v).2.2.1).2.1 ≠ 0
          · obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.2.1).2.1 i j ≠ 0 := by
              by_contra h; push Not at h; exact h32 (Matrix.ext fun i j => h i j)
            obtain ⟨c, hc⟩ := hint_neg (hint_comb hwt.2.2.2.2.2 (hwt.2.2.1 j) (hwt.1 i))
            exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg (fun t : TriC => t.2.1) (h3t ψ)) i) j).symm, ← hc ψ]; ring⟩
          · have h33 : (albertToTri (toFreud56 v).2.2.1).2.2 ≠ 0 := fun hz => h3 (Prod.ext (not_not.mp h31) (Prod.ext (not_not.mp h32) hz))
            obtain ⟨i, j, hij⟩ : ∃ i j : Fin 3, (albertToTri (toFreud56 v).2.2.1).2.2 i j ≠ 0 := by
              by_contra h; push Not at h; exact h33 (Matrix.ext fun i j => h i j)
            obtain ⟨c, hc⟩ := hint_neg (hint_comb hwt.2.2.2.2.1 (hwt.2.1 j) (hwt.2.2.1 i))
            exact ⟨c, fun ψ => by rw [heq hij (congrFun (congrFun (congrArg (fun t : TriC => t.2.2) (h3t ψ)) i) j).symm, ← hc ψ]; ring⟩

/-- **Exact Normalizer-to-Weyl-Group Theorem:** every `g : CompactE7` normalizing the Cartan
subalgebra `t₇ = range e7OfCartan` acts on `t₇` as an element `w : E7Weyl`. -/
theorem e7_normalizer_induces_weyl (g : CompactE7)
    (hg : ∀ ψ : Fin 7 → ℝ, ∃ ψ' : Fin 7 → ℝ, e7AdAct g (e7OfCartan ψ) = e7OfCartan ψ') :
    ∃ w : E7Weyl, ∀ ψ : Fin 7 → ℝ, e7AdAct g (e7OfCartan ψ) = e7OfCartan (e7WeylAngleAct w ψ) := by
  let L : (Fin 7 → ℝ) → (Fin 7 → ℝ) := fun ψ => Classical.choose (hg ψ)
  have hL (ψ : Fin 7 → ℝ) : e7AdAct g (e7OfCartan ψ) = e7OfCartan (L ψ) := Classical.choose_spec (hg ψ)
  have hL_add (ψ₁ ψ₂ : Fin 7 → ℝ) : L (ψ₁ + ψ₂) = L ψ₁ + L ψ₂ := e7OfCartan_injective <| by
    rw [← hL, map_add, map_add, ← hL, ← hL]; exact Subtype.ext <| by change g.1.1 * ((e7OfCartan ψ₁).1 + (e7OfCartan ψ₂).1) * g.1.1ᴴ = g.1.1 * (e7OfCartan ψ₁).1 * g.1.1ᴴ + g.1.1 * (e7OfCartan ψ₂).1 * g.1.1ᴴ; rw [Matrix.mul_add, Matrix.add_mul]
  have hL_smul (c : ℝ) (ψ : Fin 7 → ℝ) : L (c • ψ) = c • L ψ := e7OfCartan_injective <| by
    rw [← hL, map_smul, map_smul, ← hL]; exact Subtype.ext <| by change g.1.1 * ((c : ℂ) • (e7OfCartan ψ).1) * g.1.1ᴴ = (c : ℂ) • (g.1.1 * (e7OfCartan ψ).1 * g.1.1ᴴ); rw [Matrix.mul_smul, Matrix.smul_mul]
  let Lm : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun i j => L (Pi.single j 1) i
  have hLm (ψ : Fin 7 → ℝ) : L ψ = Lm *ᵥ ψ := by
    have hψ : ψ = ∑ j : Fin 7, ψ j • Pi.single j (1 : ℝ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ (s : Finset (Fin 7)) (f : Fin 7 → Fin 7 → ℝ), L (∑ j ∈ s, f j) = ∑ j ∈ s, L (f j) := fun s f =>
      Finset.induction_on s (by simpa using hL_smul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, hL_add, ih, Finset.sum_insert ha]
    conv_lhs => rw [hψ, hsum]
    simp_rw [hL_smul]; funext i; simp [Lm, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hB_eig (u : Vec56C) (hu : u ≠ 0) (μ : (Fin 7 → ℝ) → ℝ)
      (hμ : ∀ ψ, (e7OfCartan ψ).1 *ᵥ u = (((μ ψ : ℝ) : ℂ) * Complex.I) • u) :
      ∃ c : Fin 7 → ℤ, ∀ ψ, μ (L ψ) = ∑ k : Fin 7, (c k : ℝ) * ψ k := by
    refine e7OfCartan_eigval_int (v := g.1.1ᴴ *ᵥ u) (fun hz => hu <| by rw [← Matrix.one_mulVec u, ← unit56_mul_h g.1, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]) (fun ψ => μ (L ψ)) fun ψ => ?_
    have h1 : (e7OfCartan ψ).1 * g.1.1ᴴ = g.1.1ᴴ * (e7OfCartan (L ψ)).1 := by
      have hc := congrArg Subtype.val (hL ψ); change g.1.1 * (e7OfCartan ψ).1 * g.1.1ᴴ = (e7OfCartan (L ψ)).1 at hc
      rw [← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, unit56_h_mul g.1, Matrix.one_mul]
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hμ (L ψ), Matrix.mulVec_smul]
  let B_int : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, -1], ![0, 1, 0, 0, 0, -1, 0],
      ![-1, 0, 1, 0, 0, 0, -1], ![1, -1, 0, 0, 0, 0, 0], ![-1, 1, 1, -1, 0, 0, 0], ![-1, 0, 0, 1, -1, 0, 0]]
  let B_inv : Matrix (Fin 7) (Fin 7) ℤ :=
    ![![1, 1, 0, 0, 0, 0, 0], ![1, 1, 0, 0, -1, 0, 0], ![2, 1, 0, 1, 0, 0, 0],
      ![2, 1, 0, 1, -1, -1, 0], ![1, 0, 0, 1, -1, -1, -1], ![1, 1, -1, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0]]
  have hBinvB : B_inv * B_int = 1 := by decide
  have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
    rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
  have ha0 : albertToTri 0 = 0 := by simpa using albertToTri_smul 0 0
  have htri0 : triToAlbert (Matrix.of (fun _ _ => 0), Matrix.of (fun _ _ => 0), Matrix.of (fun _ _ => 0)) = 0 := by
    rw [show (Matrix.of (fun _ _ => (0 : ℂ)), Matrix.of (fun _ _ => (0 : ℂ)), Matrix.of (fun _ _ => (0 : ℂ))) = (0 : TriC) from
      Prod.ext (by ext i j; rfl) (Prod.ext (by ext i j; rfl) (by ext i j; rfl))]
    simpa using triToAlbert_smul 0 0
  have hrow_int (r : Fin 7) : ∃ c : Fin 7 → ℤ, ∀ ψ, (∑ j : Fin 7, (B_int r j : ℝ) * L ψ j) = ∑ k : Fin 7, (c k : ℝ) * ψ k := by
    have hX1 (i j : Fin 3) (hμ : ∀ ψ, e7AngleToU1 ψ + e7CartanA ψ i - e7CartanB ψ j = ∑ k, (B_int r k : ℝ) * ψ k) :
        ∃ c : Fin 7 → ℤ, ∀ ψ, (∑ k, (B_int r k : ℝ) * L ψ k) = ∑ k, (c k : ℝ) * ψ k := by
      let u := ofFreud56 (0, triToAlbert (Matrix.single i j 1, 0, 0), 0, 0)
      have hu : u ≠ 0 := fun h0 => by
        have h := congrFun (congrFun (congrArg (fun x => (albertToTri (toFreud56 x).2.1).1) h0) i) j
        simp [u, toFreud56_zero, albertToTri_triToAlbert, ha0, Matrix.single] at h
      refine hB_eig u hu (fun ψ => ∑ k, (B_int r k : ℝ) * ψ k) fun ψ => freud56_ext <| ?_
      rw [e7OfCartan_mulVec_toFreud56, toFreud56_smul]
      simp only [u, toFreud56_ofFreud56, albertToTri_triToAlbert, ha0, Prod.fst_zero, Prod.snd_zero, Matrix.zero_apply, smul_zero, mul_zero]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (by simp [htri0]) rfl))
      apply hinj; rw [albertToTri_triToAlbert, albertToTri_smul, albertToTri_triToAlbert]
      refine Prod.ext ?_ (Prod.ext (by ext a b; simp) (by ext a b; simp))
      ext a b; by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]; exact_mod_cast hμ ψ
      · simp [Matrix.single, h]
    have hX2 (i j : Fin 3) (hμ : ∀ ψ, e7AngleToU1 ψ + e7CartanB ψ i - e7CartanC ψ j = ∑ k, (B_int r k : ℝ) * ψ k) :
        ∃ c : Fin 7 → ℤ, ∀ ψ, (∑ k, (B_int r k : ℝ) * L ψ k) = ∑ k, (c k : ℝ) * ψ k := by
      let u := ofFreud56 (0, triToAlbert (0, Matrix.single i j 1, 0), 0, 0)
      have hu : u ≠ 0 := fun h0 => by
        have h := congrFun (congrFun (congrArg (fun x => (albertToTri (toFreud56 x).2.1).2.1) h0) i) j
        simp [u, toFreud56_zero, albertToTri_triToAlbert, ha0, Matrix.single] at h
      refine hB_eig u hu (fun ψ => ∑ k, (B_int r k : ℝ) * ψ k) fun ψ => freud56_ext <| ?_
      rw [e7OfCartan_mulVec_toFreud56, toFreud56_smul]
      simp only [u, toFreud56_ofFreud56, albertToTri_triToAlbert, ha0, Prod.fst_zero, Prod.snd_zero, Matrix.zero_apply, smul_zero, mul_zero]
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext (by simp [htri0]) rfl))
      apply hinj; rw [albertToTri_triToAlbert, albertToTri_smul, albertToTri_triToAlbert]
      refine Prod.ext (by ext a b; simp) (Prod.ext ?_ (by ext a b; simp))
      ext a b; by_cases h : i = a ∧ j = b
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]; exact_mod_cast hμ ψ
      · simp [Matrix.single, h]
    fin_cases r
    · let u := ofFreud56 (1, 0, 0, 0)
      have hu : u ≠ 0 := fun h0 => by have h := congrArg (fun x => (toFreud56 x).1) h0; simp [u, toFreud56_zero] at h
      refine hB_eig u hu (fun ψ => ∑ k, (B_int 0 k : ℝ) * ψ k) fun ψ => freud56_ext <| ?_
      rw [e7OfCartan_mulVec_toFreud56, toFreud56_smul]
      simp [u, B_int, e7AngleToU1, Fin.sum_univ_seven, ha0, htri0]; ring
    · exact hX1 0 0 fun ψ => by simp [B_int, e7CartanA, e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
    · exact hX1 0 1 fun ψ => by simp [B_int, e7CartanA, e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
    · exact hX1 0 2 fun ψ => by simp [B_int, e7CartanA, e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
    · exact hX1 1 0 fun ψ => by simp [B_int, e7CartanA, e7CartanB, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
    · exact hX2 0 0 fun ψ => by simp [B_int, e7CartanB, e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
    · exact hX2 0 1 fun ψ => by simp [B_int, e7CartanB, e7CartanC, e6TriC, e6TriB, e6TriA, e6AngleToV, e7AngleToE6, e7AngleToU1, Fin.sum_univ_seven]; ring
  let C_int : Matrix (Fin 7) (Fin 7) ℤ := Matrix.of fun r k => Classical.choose (hrow_int r) k
  have hBC : B_int.map (Int.cast : ℤ → ℝ) * Lm = C_int.map (Int.cast : ℤ → ℝ) := by
    ext r k; have h := Classical.choose_spec (hrow_int r) (Pi.single k 1)
    rw [hLm] at h; simpa [C_int, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h
  let M : Matrix (Fin 7) (Fin 7) ℤ := (B_inv * C_int)ᵀ
  have hLm_eq : Lm = Mᵀ.map (Int.cast : ℤ → ℝ) := by
    have h1 := congrArg (fun X => B_inv.map (Int.cast : ℤ → ℝ) * X) hBC
    rw [← Matrix.mul_assoc, show B_inv.map (Int.cast : ℤ → ℝ) * B_int.map (Int.cast : ℤ → ℝ) = 1 by
      ext i j; have h := congrFun (congrFun hBinvB i) j
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h ⊢; exact_mod_cast h, Matrix.one_mul] at h1
    rw [h1]; ext i j; simp [M, Matrix.mul_apply]
  have hC_orth : Lmᵀ * e7CartanR * Lm = e7CartanR := by
    ext i j
    have h := e7Inner_ad_invariant g (e7OfCartan (Pi.single i 1)) (e7OfCartan (Pi.single j 1))
    rw [hL, hL, hLm, hLm, e7Inner_ofCartan, e7Inner_ofCartan, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, single_dotProduct] using h
  have hG_orth : Lm * e7GramR * Lmᵀ = e7GramR := by
    have hLinv : (((1 / 2 : ℝ) • (e7GramR * Lmᵀ * e7CartanR)) * Lm) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Lmᵀ, hC_orth, e7GramR_mul_e7CartanR, smul_smul]; norm_num
    have hRinv : Lm * ((1 / 2 : ℝ) • (e7GramR * Lmᵀ * e7CartanR)) = 1 := mul_eq_one_comm.mp hLinv
    have h2 := congrArg (fun X => X * e7GramR) hRinv
    rw [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      e7CartanR_mul_e7GramR, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, smul_smul] at h2
    simpa [Matrix.mul_assoc] using h2
  have hM_orth : Mᵀ * CompactE7.e7Gram * M = CompactE7.e7Gram := by
    ext i j; have h := congrFun (congrFun hG_orth i) j
    rw [hLm_eq] at h
    have hcast : (((Mᵀ * CompactE7.e7Gram * M) i j : ℤ) : ℝ) = (CompactE7.e7Gram i j : ℝ) := by
      simpa [e7GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using h
    exact Int.cast_injective hcast
  let w : E7Weyl := (⟨M, hM_orth⟩ : E7Weyl)⁻¹
  refine ⟨w, fun ψ => ?_⟩
  rw [hL, hLm, hLm_eq]
  congr 1; simp [e7WeylAngleAct, w]

end
end EverythingIsALie.CompactLie.E7Lie
