/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.LieParam

/-!
# Concrete 133-Dimensional Compact Lie Algebra `E7LieAlg ⊂ usp(56)`

Constructs the explicit `133 = 78 + 1 + 54` (`e₆^{comp} ⊕ u(1) ⊕ ℂ²⁷`) parameterization
`e7ParamMap : E7ParamR →ₗ[ℝ] E7LieAlg`, proves surjectivity and injectivity, builds the linear
isomorphism `e7ParamEquiv : E7ParamR ≃ₗ[ℝ] E7LieAlg`, and proves `Module.finrank ℝ E7LieAlg = 133`.
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6GUT EverythingIsALie.CompactLie.E7Group
noncomputable section

abbrev E7ParamR := E6ParamR × ℝ × TriC

/-! ### 1. Basic Helper Identities and Embedding `e₆^{comp} ⊕ u(1) ⊕ ℂ²⁷ → E7LieAlg` -/

lemma toFreud56_zero : toFreud56 0 = (0, 0, 0, 0) := rfl
lemma toFreud56_sub (a b : Vec56C) :
    toFreud56 (a - b) = ((toFreud56 a).1 - (toFreud56 b).1, (toFreud56 a).2.1 - (toFreud56 b).2.1,
      (toFreud56 a).2.2.1 - (toFreud56 b).2.2.1, (toFreud56 a).2.2.2 - (toFreud56 b).2.2.2) := rfl

lemma vecConj_zero : vecConj 0 = 0 := funext fun _ => by simp [vecConj]
lemma vecConj_add (x y : Vec27C) : vecConj (x + y) = vecConj x + vecConj y := funext fun _ => by simp [vecConj]
lemma vecConj_sub (x y : Vec27C) : vecConj (x - y) = vecConj x - vecConj y := funext fun _ => by simp [vecConj]
lemma vecConj_smul (c : ℂ) (x : Vec27C) : vecConj (c • x) = star c • vecConj x := funext fun _ => by simp [vecConj]
lemma vecConj_vecConj (x : Vec27C) : vecConj (vecConj x) = x := funext fun _ => by simp [vecConj]
lemma vecConj_single_one (i : Fin 27) : vecConj (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  simp only [vecConj, Pi.single_apply]; split_ifs <;> simp

lemma vecConj_albertSharpC (X : Vec27C) : vecConj (albertSharpC X) = albertSharpC (vecConj X) := by
  have hdot (Y : Vec27C) : dotProduct (vecConj (albertSharpC X)) Y = dotProduct (albertSharpC (vecConj X)) Y := by
    rw [dotProduct_albertSharpC_eq_tri, albertToTri_vecConj]
    have h1 := dotProduct_albertSharpC_eq_tri X (vecConj Y); rw [albertToTri_vecConj] at h1
    have h2 : dotProduct (albertSharpC X) (vecConj Y) = star (dotProduct (vecConj (albertSharpC X)) Y) := by
      simp [dotProduct, vecConj, star_sum, star_mul']
    have h3 := congrArg star h1; rw [h2, star_star] at h3
    have htr_star (P Q : Mat3C) : star (P * Q).trace = (Pᴴ * Qᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.trace_mul_comm]
    simp only [star_add, htr_star, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.adjugate_conjTranspose] at h3
    dsimp only at h3 ⊢; linear_combination h3
  funext i; simpa [dotProduct_single] using hdot (Pi.single i 1)

private lemma e6LieAlg_transpose (D : E6LieAlg) : D.1ᵀ = -D.1.map (starRingEnd ℂ) := by
  ext i j
  have h := congrFun (congrFun D.2.1 i) j
  have h' : (starRingEnd ℂ) (D.1 j i) = -D.1 i j := by simpa [Matrix.conjTranspose_apply] using h
  have h2 := congrArg (starRingEnd ℂ) h'
  have h3 : D.1 j i = -(starRingEnd ℂ) (D.1 i j) := by simpa using h2
  simpa [Matrix.transpose_apply, Matrix.map_apply] using h3

private lemma dotProduct_albertCrossC_comm (A B C : Vec27C) :
    dotProduct (albertCrossC A B) C = dotProduct B (albertCrossC A C) := by
  rw [albertCrossC_comm A B, dotProduct_albertCrossC_symm]

private lemma e6LieAlg_cross (D : E6LieAlg) (X : Vec27C) :
    albertCrossC X (D.1 *ᵥ X) = D.1.map (starRingEnd ℂ) *ᵥ albertSharpC X := by
  have hT := e6LieAlg_transpose D
  have hpol (Z : Vec27C) : dotProduct (albertCrossC X (D.1 *ᵥ X)) Z = dotProduct (D.1.map (starRingEnd ℂ) *ᵥ albertSharpC X) Z := by
    have h1 := D.2.2 (X + Z); have h2 := D.2.2 (X - Z); have h3 := D.2.2 X; have h4 := D.2.2 Z
    have hsh_add (A B : Vec27C) : albertSharpC (A + B) = albertSharpC A + albertCrossC A B + albertSharpC B := by unfold albertCrossC; abel
    have hsh_sub (A B : Vec27C) : albertSharpC (A - B) = albertSharpC A - albertCrossC A B + albertSharpC B := by
      rw [sub_eq_add_neg, hsh_add, albertSharpC_neg, show albertCrossC A (-B) = -albertCrossC A B by simpa using albertCrossC_smul_right (-1) A B]; abel
    rw [hsh_add, Matrix.mulVec_add, add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add, h3, h4] at h1
    rw [hsh_sub, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_sub, h3, h4] at h2
    have hlin : dotProduct (albertSharpC X) (D.1 *ᵥ Z) + dotProduct (albertCrossC X Z) (D.1 *ᵥ X) = 0 := by linear_combination (1 / 2 : ℂ) * (h1 - h2)
    have hadj : dotProduct (albertSharpC X) (D.1 *ᵥ Z) = -dotProduct (D.1.map (starRingEnd ℂ) *ᵥ albertSharpC X) Z := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, Matrix.neg_mulVec, neg_dotProduct]
    have hcr : dotProduct (albertCrossC X Z) (D.1 *ᵥ X) = dotProduct (albertCrossC X (D.1 *ᵥ X)) Z := by
      rw [dotProduct_albertCrossC_symm, albertCrossC_comm Z, ← dotProduct_albertCrossC_symm]
    rw [hcr, hadj] at hlin; linear_combination hlin
  funext i; simpa [dotProduct_single] using hpol (Pi.single i 1)

def e6AlgToE7 : E6LieAlg →ₗ[ℝ] E7LieAlg where
  toFun D :=
    let Dc : Mat27C := D.1.map (starRingEnd ℂ)
    have hDc_h : Dcᴴ = -Dc := by
      ext i j; have h := congrFun (congrFun D.2.1 i) j
      simpa [Dc, Matrix.conjTranspose_apply] using congrArg (starRingEnd ℂ) h
    have hDT : D.1ᵀ = -Dc := e6LieAlg_transpose D
    have hdot (X Y : Vec27C) : dotProduct (D.1 *ᵥ X) Y + dotProduct X (Dc *ᵥ Y) = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDT, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]; ring
    have hDc_mem : Dc ∈ E6LieAlg := ⟨hDc_h, fun Y => by
      have h := congrArg star (D.2.2 (vecConj Y))
      have h1 : star (dotProduct (albertSharpC (vecConj Y)) (D.1 *ᵥ vecConj Y)) = dotProduct (albertSharpC Y) (Dc *ᵥ Y) := by
        rw [← vecConj_albertSharpC]; simp [dotProduct, vecConj, Dc, Matrix.mulVec, star_sum, star_mul']
      rwa [h1, star_zero] at h⟩
    ⟨blockFreud56 0 D.1 Dc 0,
     ⟨by rw [blockFreud56_conjTranspose, star_zero, D.2.1, hDc_h]
         exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
           rw [Matrix.neg_mulVec, toFreud56_neg, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
           simp [Matrix.neg_mulVec],
      fun v w => by
        simp only [freudSymp, toFreud56_blockFreud56_mulVec, zero_mul, sub_zero, zero_add]
        have h1 := hdot (toFreud56 v).2.1 (toFreud56 w).2.2.1
        have h2 := hdot (toFreud56 w).2.1 (toFreud56 v).2.2.1
        rw [dotProduct_comm (Dc *ᵥ (toFreud56 v).2.2.1), dotProduct_comm (toFreud56 v).2.2.1]
        linear_combination h1 - h2,
      fun v => by
        simp only [freudQuarticDeriv, toFreud56_blockFreud56_mulVec, zero_mul, mul_zero, add_zero, D.2.2, hDc_mem.2, e6LieAlg_cross D, e6LieAlg_cross ⟨Dc, hDc_mem⟩]
        rw [show Dc.map (starRingEnd ℂ) = D.1 by ext i j; simp [Dc]]
        have hdot' (A B : Vec27C) : dotProduct (Dc *ᵥ A) B + dotProduct A (D.1 *ᵥ B) = 0 := by rw [dotProduct_comm, dotProduct_comm A, add_comm]; exact hdot B A
        linear_combination -2 * ((toFreud56 v).1 * (toFreud56 v).2.2.2 - dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1) *
          hdot (toFreud56 v).2.1 (toFreud56 v).2.2.1 - 4 * hdot' (albertSharpC (toFreud56 v).2.1) (albertSharpC (toFreud56 v).2.2.1)⟩⟩
  map_add' A B := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (blockFreud56 0 (A.1 + B.1) ((A.1 + B.1).map (starRingEnd ℂ)) 0 *ᵥ _) =
      toFreud56 ((blockFreud56 0 A.1 (A.1.map (starRingEnd ℂ)) 0 + blockFreud56 0 B.1 (B.1.map (starRingEnd ℂ)) 0) *ᵥ _)
    have hma : (A.1 + B.1).map (starRingEnd ℂ) = A.1.map (starRingEnd ℂ) + B.1.map (starRingEnd ℂ) := by ext i k; simp
    rw [hma, Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
    simp [Matrix.add_mulVec]
  map_smul' c A := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (blockFreud56 0 ((c : ℂ) • A.1) (((c : ℂ) • A.1).map (starRingEnd ℂ)) 0 *ᵥ _) =
      toFreud56 (((c : ℂ) • blockFreud56 0 A.1 (A.1.map (starRingEnd ℂ)) 0) *ᵥ _)
    have hms : ((c : ℂ) • A.1).map (starRingEnd ℂ) = (c : ℂ) • A.1.map (starRingEnd ℂ) := by
      ext i k; simp [Matrix.map_apply, map_mul, Complex.conj_ofReal]
    rw [hms, Matrix.smul_mulVec, toFreud56_smul, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
    simp [Matrix.smul_mulVec]

def u1AlgToE7 : ℝ →ₗ[ℝ] E7LieAlg where
  toFun r :=
    let c : ℂ := (r : ℂ) * Complex.I
    ⟨blockFreud56 (-3 * c) (c • 1) (-c • 1) (3 * c),
     ⟨by rw [blockFreud56_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
         exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
           rw [Matrix.neg_mulVec, toFreud56_neg, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
           have hsc : star c = -c := by simp [c]
           simp only [star_mul', star_neg, star_ofNat, hsc, Matrix.smul_mulVec, Matrix.one_mulVec]
           exact Prod.ext (by ring) (Prod.ext (by ext i; simp) (Prod.ext (by ext i; simp) (by ring))),
      fun v w => by simp only [freudSymp, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring,
      fun v => by simp only [freudQuarticDeriv, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, dotProduct_smul, albertCrossC_smul_right, albertCrossC_self, dotProduct_albertSharpC_self, smul_eq_mul]; ring⟩⟩
  map_add' a b := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (blockFreud56 _ _ _ _ *ᵥ _) = toFreud56 ((blockFreud56 _ _ _ _ + blockFreud56 _ _ _ _) *ᵥ _)
    rw [Matrix.add_mulVec, toFreud56_add, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Complex.ofReal_add]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))
  map_smul' a b := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (blockFreud56 _ _ _ _ *ᵥ _) = toFreud56 (((a : ℂ) • blockFreud56 _ _ _ _) *ᵥ _)
    rw [Matrix.smul_mulVec, toFreud56_smul, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_eq_mul, Complex.ofReal_mul]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))

def e7EPlusAct (Z : Vec27C) (v : Vec56C) : Vec56C := let p := toFreud56 v; ofFreud56 (0, albertCrossC Z p.2.2.1, p.1 • Z, dotProduct Z p.2.1)
def e7EMinusAct (W : Vec27C) (v : Vec56C) : Vec56C := let p := toFreud56 v; ofFreud56 (dotProduct W p.2.2.1, p.2.2.2 • W, albertCrossC W p.2.1, 0)
def e7OffMat (W : Vec27C) : Mat56C := Matrix.of fun i j => (e7EMinusAct W (Pi.single j 1) - e7EPlusAct (vecConj W) (Pi.single j 1)) i

lemma e7OffMat_mulVec (W : Vec27C) (v : Vec56C) : e7OffMat W *ᵥ v = e7EMinusAct W v - e7EPlusAct (vecConj W) v := by
  have hadd (u₁ u₂ : Vec56C) : (e7EMinusAct W (u₁ + u₂) - e7EPlusAct (vecConj W) (u₁ + u₂)) =
      (e7EMinusAct W u₁ - e7EPlusAct (vecConj W) u₁) + (e7EMinusAct W u₂ - e7EPlusAct (vecConj W) u₂) := freud56_ext <| by
    simp only [e7EMinusAct, e7EPlusAct, toFreud56_add, toFreud56_sub, toFreud56_ofFreud56, dotProduct_add, albertCrossC_add_right, add_smul]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))
  have hsmul (c : ℂ) (u : Vec56C) : (e7EMinusAct W (c • u) - e7EPlusAct (vecConj W) (c • u)) =
      c • (e7EMinusAct W u - e7EPlusAct (vecConj W) u) := freud56_ext <| by
    simp only [e7EMinusAct, e7EPlusAct, toFreud56_smul, toFreud56_sub, toFreud56_ofFreud56, dotProduct_smul, albertCrossC_smul_right, smul_eq_mul]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))
  have hv : v = ∑ j : Fin 56, v j • Pi.single j (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∀ (s : Finset (Fin 56)) (g : Fin 56 → Vec56C), (e7EMinusAct W (∑ j ∈ s, g j) - e7EPlusAct (vecConj W) (∑ j ∈ s, g j)) =
      ∑ j ∈ s, (e7EMinusAct W (g j) - e7EPlusAct (vecConj W) (g j)) := fun s g =>
    Finset.induction_on s (by simpa using hsmul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_rhs => rw [hv, hsum]
  simp_rw [hsmul]; funext i; simp [e7OffMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma albertSharpC_cross_id (Y Z : Vec27C) : albertCrossC (albertSharpC Y) (albertCrossC Y Z) = dotProduct (albertSharpC Y) Z • Y + albertDetC Y • Z := by
  have hl : HasDerivAt (fun t : ℝ => Y + (t : ℂ) • Z) Z 0 := hasDerivAt_pi.mpr fun i => by
    simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Z i)).const_add (Y i)
  have hL : HasDerivAt (fun t : ℝ => albertSharpC (albertSharpC (Y + (t : ℂ) • Z))) (albertCrossC (albertSharpC Y) (albertCrossC Y Z)) 0 := by
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hasDerivAt_albertSharpC (hasDerivAt_albertSharpC hl)
  have hR : HasDerivAt (fun t : ℝ => albertDetC (Y + (t : ℂ) • Z) • (Y + (t : ℂ) • Z)) (dotProduct (albertSharpC Y) Z • Y + albertDetC Y • Z) 0 :=
    hasDerivAt_pi.mpr fun i => by
      have hi := (hasDerivAt_albertDetC hl).fun_mul (hasDerivAt_pi.mp hl i)
      simpa only [Complex.ofReal_zero, zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hi
  have heq : (fun t : ℝ => albertSharpC (albertSharpC (Y + (t : ℂ) • Z))) = fun t : ℝ => albertDetC (Y + (t : ℂ) • Z) • (Y + (t : ℂ) • Z) :=
    funext fun _ => albertSharpC_albertSharpC _
  rw [heq] at hL; exact hL.unique hR

lemma e7OffMat_mem (W : Vec27C) : e7OffMat W ∈ E7LieAlg := by
  have hEp_symp (Z : Vec27C) (v w : Vec56C) : freudSymp (e7EPlusAct Z v) w + freudSymp v (e7EPlusAct Z w) = 0 := by
    simp only [freudSymp, e7EPlusAct, toFreud56_ofFreud56, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_albertCrossC_comm Z (toFreud56 v).2.2.1 (toFreud56 w).2.2.1,
      dotProduct_comm Z (toFreud56 v).2.1, dotProduct_comm Z (toFreud56 w).2.1]; ring
  have hEp_quart (Z : Vec27C) (v : Vec56C) : freudQuarticDeriv v (e7EPlusAct Z v) = 0 := by
    simp only [freudQuarticDeriv, e7EPlusAct, toFreud56_ofFreud56, dotProduct_smul, albertCrossC_smul_right, smul_eq_mul]
    have h1 : dotProduct (albertSharpC (toFreud56 v).2.1) (albertCrossC Z (toFreud56 v).2.2.1) =
        dotProduct (albertCrossC (toFreud56 v).2.2.1 Z) (albertSharpC (toFreud56 v).2.1) := by
      rw [dotProduct_comm, albertCrossC_comm]
    have h1' : dotProduct (albertSharpC (toFreud56 v).2.1) (albertCrossC (toFreud56 v).2.2.1 Z) =
        dotProduct (albertCrossC (toFreud56 v).2.2.1 Z) (albertSharpC (toFreud56 v).2.1) := dotProduct_comm _ _
    have h2 : dotProduct (albertCrossC (toFreud56 v).2.1 (albertCrossC Z (toFreud56 v).2.2.1)) (albertSharpC (toFreud56 v).2.2.1) =
        dotProduct (toFreud56 v).2.1 (dotProduct (albertSharpC (toFreud56 v).2.2.1) Z • (toFreud56 v).2.2.1 + albertDetC (toFreud56 v).2.2.1 • Z) := by
      rw [dotProduct_albertCrossC_symm, albertCrossC_comm (albertCrossC Z (toFreud56 v).2.2.1),
        albertCrossC_comm Z (toFreud56 v).2.2.1, albertSharpC_cross_id]
    have h3 : dotProduct (albertCrossC Z (toFreud56 v).2.2.1) (toFreud56 v).2.2.1 = 2 * dotProduct (albertSharpC (toFreud56 v).2.2.1) Z := by
      rw [dotProduct_albertCrossC_symm, albertCrossC_self, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    rw [h1, h1', h2, h3, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm Z (toFreud56 v).2.1, dotProduct_comm (toFreud56 v).2.1 Z]; ring
  have hEm_eq (v : Vec56C) : e7EMinusAct W v = -(e7FlipJ.1.1ᴴ *ᵥ e7EPlusAct W (e7FlipJ.1.1 *ᵥ v)) := freud56_ext <| by
    have hJh (u : Vec56C) : toFreud56 (e7FlipJ.1.1ᴴ *ᵥ u) = ((toFreud56 u).2.2.2, (toFreud56 u).2.2.1, -(toFreud56 u).2.1, -(toFreud56 u).1) := by
      have hm : e7FlipJ.1.1 * e7FlipJ.1.1 = -(1 : Mat56C) := by simpa [pow_two, e7NegOne] using congrArg (fun f : CompactE7 => f.1.1) e7FlipJ_sq
      have h1 : e7FlipJ.1.1ᴴ *ᵥ u = -(e7FlipJ.1.1 *ᵥ u) := by
        calc e7FlipJ.1.1ᴴ *ᵥ u = e7FlipJ.1.1ᴴ *ᵥ (-(-(1 : Mat56C) *ᵥ u)) := by simp [Matrix.neg_mulVec, Matrix.one_mulVec]
          _ = e7FlipJ.1.1ᴴ *ᵥ (-((e7FlipJ.1.1 * e7FlipJ.1.1) *ᵥ u)) := by rw [hm]
          _ = -(e7FlipJ.1.1 *ᵥ u) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, unit56_h_mul e7FlipJ.1, Matrix.one_mul]
      rw [h1, toFreud56_neg, toFreud56_e7FlipJ_mulVec]; simp
    simp [e7EMinusAct, e7EPlusAct, toFreud56_neg, hJh, toFreud56_e7FlipJ_mulVec, dotProduct_neg]
  refine ⟨?_, fun v w => ?_, fun v => ?_⟩
  · have hcross_conj (A B : Vec27C) : vecConj (albertCrossC A B) = albertCrossC (vecConj A) (vecConj B) := by
      unfold albertCrossC; rw [vecConj_sub, vecConj_sub, vecConj_albertSharpC, vecConj_albertSharpC, vecConj_albertSharpC, vecConj_add]
    have hh (u v : Vec56C) : (∑ i : Fin 56, star ((e7OffMat W *ᵥ u) i) * v i) + (∑ i : Fin 56, star (u i) * (e7OffMat W *ᵥ v) i) = 0 := by
      have hsum56 (x y : Vec56C) : (∑ i : Fin 56, star (x i) * y i) = star (toFreud56 x).1 * (toFreud56 y).1 + dotProduct (vecConj (toFreud56 x).2.1) (toFreud56 y).2.1 +
          dotProduct (vecConj (toFreud56 x).2.2.1) (toFreud56 y).2.2.1 + star (toFreud56 x).2.2.2 * (toFreud56 y).2.2.2 := by
        rw [← Equiv.sum_comp freudEquiv]; simp [Fintype.sum_sum_type, toFreud56, dotProduct, vecConj]; ring
      rw [hsum56, hsum56, e7OffMat_mulVec, e7OffMat_mulVec]
      simp only [toFreud56_sub, e7EMinusAct, e7EPlusAct, toFreud56_ofFreud56, sub_zero, zero_sub, star_neg,
        show ∀ x y : Vec27C, star (dotProduct x y) = dotProduct (vecConj x) (vecConj y) from fun _ _ => by simp [dotProduct, vecConj, star_sum, star_mul'],
        vecConj_sub, vecConj_smul, vecConj_vecConj, hcross_conj, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (vecConj (toFreud56 u).2.1) W, dotProduct_comm (vecConj (toFreud56 u).2.2.1) (vecConj W)]
      rw [dotProduct_albertCrossC_comm (vecConj W) (vecConj (toFreud56 u).2.1) (toFreud56 v).2.2.1,
        dotProduct_albertCrossC_comm W (vecConj (toFreud56 u).2.2.1) (toFreud56 v).2.1]; ring
    ext i j; have h := hh (Pi.single i 1) (Pi.single j 1)
    have h1 : (∑ k : Fin 56, star ((e7OffMat W *ᵥ Pi.single i 1) k) * (Pi.single j (1 : ℂ) : Vec56C) k) = star (e7OffMat W j i) := by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun hn => (hn (Finset.mem_univ j)).elim)]
      simp
    have h2 : (∑ k : Fin 56, star ((Pi.single i (1 : ℂ) : Vec56C) k) * (e7OffMat W *ᵥ Pi.single j 1) k) = e7OffMat W i j := by
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun hn => (hn (Finset.mem_univ i)).elim)]
      simp
    rw [h1, h2] at h; change star (e7OffMat W j i) = -e7OffMat W i j; linear_combination h
  · rw [e7OffMat_mulVec, e7OffMat_mulVec]
    have hsubL (a b u : Vec56C) : freudSymp (a - b) u = freudSymp a u - freudSymp b u := by
      simp only [freudSymp, toFreud56_sub, sub_dotProduct]; ring
    have hsubR (u a b : Vec56C) : freudSymp u (a - b) = freudSymp u a - freudSymp u b := by
      simp only [freudSymp, toFreud56_sub, dotProduct_sub]; ring
    have hEm_symp : freudSymp (e7EMinusAct W v) w + freudSymp v (e7EMinusAct W w) = 0 := by
      rw [hEm_eq v, hEm_eq w]
      have h1 (a b : Vec56C) : freudSymp (-(e7FlipJ.1.1ᴴ *ᵥ a)) b = -freudSymp a (e7FlipJ.1.1 *ᵥ b) := by
        rw [show -(e7FlipJ.1.1ᴴ *ᵥ a) = (-1 : ℂ) • (e7FlipJ.1.1ᴴ *ᵥ a) by simp, freudSymp_smul_left, ← e7FlipJ.2.1 (e7FlipJ.1.1ᴴ *ᵥ a) b, Matrix.mulVec_mulVec, unit56_mul_h e7FlipJ.1, Matrix.one_mulVec]; ring
      have h2 (a b : Vec56C) : freudSymp a (-(e7FlipJ.1.1ᴴ *ᵥ b)) = -freudSymp (e7FlipJ.1.1 *ᵥ a) b := by
        rw [show -(e7FlipJ.1.1ᴴ *ᵥ b) = (-1 : ℂ) • (e7FlipJ.1.1ᴴ *ᵥ b) by simp, freudSymp_smul_right, ← e7FlipJ.2.1 a (e7FlipJ.1.1ᴴ *ᵥ b), Matrix.mulVec_mulVec, unit56_mul_h e7FlipJ.1, Matrix.one_mulVec]; ring
      rw [h1, h2]; linear_combination -hEp_symp W (e7FlipJ.1.1 *ᵥ v) (e7FlipJ.1.1 *ᵥ w)
    rw [hsubL, hsubR]; linear_combination hEm_symp - hEp_symp (vecConj W) v w
  · rw [e7OffMat_mulVec, sub_eq_add_neg, freudQuarticDeriv_add_right, show -e7EPlusAct (vecConj W) v = (-1 : ℂ) • e7EPlusAct (vecConj W) v by simp,
      freudQuarticDeriv_smul_right, hEm_eq v, show -(e7FlipJ.1.1ᴴ *ᵥ e7EPlusAct W (e7FlipJ.1.1 *ᵥ v)) = (-1 : ℂ) • (e7FlipJ.1.1ᴴ *ᵥ e7EPlusAct W (e7FlipJ.1.1 *ᵥ v)) by simp,
      freudQuarticDeriv_smul_right, ← freudQuarticDeriv_compactE7 e7FlipJ, Matrix.mulVec_mulVec, unit56_mul_h e7FlipJ.1, Matrix.one_mulVec, hEp_quart, hEp_quart]; ring

def e7OffAlg : TriC →ₗ[ℝ] E7LieAlg where
  toFun W := ⟨e7OffMat (triToAlbert W), e7OffMat_mem _⟩
  map_add' W₁ W₂ := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (e7OffMat (triToAlbert (W₁ + W₂)) *ᵥ _) = toFreud56 ((e7OffMat (triToAlbert W₁) + e7OffMat (triToAlbert W₂)) *ᵥ _)
    rw [Matrix.add_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, triToAlbert_add, toFreud56_add]
    have hca (A B C : Vec27C) : albertCrossC (A + B) C = albertCrossC A C + albertCrossC B C := by
      rw [albertCrossC_comm, albertCrossC_add_right, albertCrossC_comm, albertCrossC_comm C B]
    simp only [vecConj_add, e7EMinusAct, e7EPlusAct, toFreud56_sub, toFreud56_ofFreud56, add_dotProduct, smul_add, hca]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))
  map_smul' c W := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 (e7OffMat (triToAlbert ((c : ℂ) • W)) *ᵥ _) = toFreud56 (((c : ℂ) • e7OffMat (triToAlbert W)) *ᵥ _)
    rw [Matrix.smul_mulVec, e7OffMat_mulVec, e7OffMat_mulVec, triToAlbert_smul, toFreud56_smul]
    have hcs (A B : Vec27C) : albertCrossC ((c : ℂ) • A) B = (c : ℂ) • albertCrossC A B := by
      rw [albertCrossC_comm, albertCrossC_smul_right, albertCrossC_comm]
    simp only [vecConj_smul, Complex.star_def, Complex.conj_ofReal, e7EMinusAct, e7EPlusAct, toFreud56_sub, toFreud56_ofFreud56,
      smul_dotProduct, smul_eq_mul, smul_smul, hcs]
    exact Prod.ext (by ring) (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ring)))

/-- Unified `133`-dimensional real-linear parameterization `E7ParamR →ₗ[ℝ] E7LieAlg`. -/
def e7ParamMap : E7ParamR →ₗ[ℝ] E7LieAlg where
  toFun p := e6AlgToE7 (e6ParamMap p.1) + u1AlgToE7 p.2.1 + e7OffAlg p.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' c p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-! ### 2. Surjectivity of `e7ParamMap` -/

private lemma e7_skew_sum56 (X : E7LieAlg) (u v : Vec56C) :
    (∑ i : Fin 56, star ((X.1 *ᵥ u) i) * v i) + (∑ i : Fin 56, star (u i) * (X.1 *ᵥ v) i) = 0 := by
  have h1 : (∑ i : Fin 56, star ((X.1 *ᵥ u) i) * v i) = ∑ j : Fin 56, star (u j) * ((X.1ᴴ *ᵥ v) j) := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, X.2.1, Matrix.neg_mulVec]; simp [Finset.sum_neg_distrib]

private lemma sum56_herm_freud (x y : Vec56C) :
    (∑ i : Fin 56, star (x i) * y i) = star (toFreud56 x).1 * (toFreud56 y).1 +
      dotProduct (vecConj (toFreud56 x).2.1) (toFreud56 y).2.1 +
      dotProduct (vecConj (toFreud56 x).2.2.1) (toFreud56 y).2.2.1 +
      star (toFreud56 x).2.2.2 * (toFreud56 y).2.2.2 := by
  rw [← Equiv.sum_comp freudEquiv]; simp [Fintype.sum_sum_type, toFreud56, dotProduct, vecConj]; ring

private lemma e7_zero_of_diag_zero (X₂ : E7LieAlg)
    (hX2_a : (toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.1 = 0)
    (hX2_x : ∀ x : Vec27C, (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0))).1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.2.2 = 0) :
    X₂ = 0 := by
  have hX2_b : (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, 0, 0, 1))).2.1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.1 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, 0, 0, 1))).2.2.2 = 0 := by
    refine ⟨funext fun i => ?_, funext fun i => ?_, ?_⟩
    · have h := e7_skew_sum56 X₂ (ofFreud56 (0, Pi.single i 1, 0, 0)) (ofFreud56 (0, 0, 0, 1)); rw [sum56_herm_freud, sum56_herm_freud] at h
      simpa [(hX2_x _).2.2, vecConj_zero, vecConj_single_one, single_dotProduct] using h
    · have h := X₂.2.2.1 (ofFreud56 (0, 0, 0, 1)) (ofFreud56 (0, Pi.single i 1, 0, 0))
      simpa [freudSymp, (hX2_x _).1, dotProduct_single] using h
    · have h := X₂.2.2.1 (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, 0, 0, 1)); simpa [freudSymp, hX2_a.1] using h
  have hbc : (toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2 = 0 ∧ (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, 0, 0, 1))).1 = 0 := by
    have hq (t : ℂ) (ht : t ≠ 0) : (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, 0, 0, 1))).1 * t ^ 2 + (toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2 = 0 := by
      have h := X₂.2.2.2 (ofFreud56 (1, 0, 0, t))
      have hsp : ofFreud56 (1, 0, 0, t) = ofFreud56 (1, 0, 0, 0) + t • ofFreud56 (0, 0, 0, 1) := freud56_ext (by simp [toFreud56_add, toFreud56_smul])
      rw [hsp, Matrix.mulVec_add, Matrix.mulVec_smul] at h
      simp only [freudQuarticDeriv, ← hsp, toFreud56_ofFreud56, toFreud56_add, toFreud56_smul, hX2_a.1, hX2_b.2.2,
        show albertDetC 0 = 0 by simpa using albertDetC_smul 0 0, albertSharpC_zero, dotProduct_zero, zero_dotProduct, mul_zero, sub_zero, add_zero, zero_add] at h
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ht) (by linear_combination h)
    have h1 := hq 1 one_ne_zero; have hI := hq Complex.I Complex.I_ne_zero; rw [Complex.I_sq] at hI
    exact ⟨by linear_combination (1 / 2 : ℂ) * (h1 + hI), by linear_combination (1 / 2 : ℂ) * (h1 - hI)⟩
  have hM21_zero (x : Vec27C) : (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.2.1 = 0 := by
    have hsym (u w : Vec27C) : dotProduct (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, u, 0, 0))).2.2.1 w = dotProduct u (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, w, 0, 0))).2.2.1 := by
      have h := X₂.2.2.1 (ofFreud56 (0, u, 0, 0)) (ofFreud56 (0, w, 0, 0))
      simp only [freudSymp, toFreud56_ofFreud56, mul_zero, zero_mul, sub_zero, zero_add, dotProduct_zero, zero_dotProduct] at h; linear_combination -h
    have hdiag (u : Vec27C) : dotProduct u (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, u, 0, 0))).2.2.1 = 0 := by
      have h := X₂.2.2.2 (ofFreud56 (1, u, 0, 1))
      have hsp : ofFreud56 (1, u, 0, 1) = ofFreud56 (1, 0, 0, 0) + ofFreud56 (0, u, 0, 0) + ofFreud56 (0, 0, 0, 1) := freud56_ext (by simp [toFreud56_add])
      rw [hsp, Matrix.mulVec_add, Matrix.mulVec_add] at h
      simp only [freudQuarticDeriv, ← hsp, toFreud56_ofFreud56, toFreud56_add, hX2_a.1, hX2_a.2.1, hX2_a.2.2, (hX2_x u).1, (hX2_x u).2.1, (hX2_x u).2.2,
        hX2_b.1, hX2_b.2.1, hX2_b.2.2, hbc.1, hbc.2, show albertDetC 0 = 0 by simpa using albertDetC_smul 0 0, albertSharpC_zero,
        show ∀ w, albertCrossC 0 w = 0 from fun w => by rw [albertCrossC_comm, albertCrossC_zero_right],
        dotProduct_zero, zero_dotProduct, zero_mul, mul_zero, sub_zero, add_zero, zero_add] at h
      linear_combination -(1 / 2 : ℂ) * h
    funext i; have h1 := hdiag (x + Pi.single i 1); have h2 := hdiag x; have h3 := hdiag (Pi.single i 1)
    have hadd : ofFreud56 (0, x + Pi.single i 1, 0, 0) = ofFreud56 (0, x, 0, 0) + ofFreud56 (0, Pi.single i 1, 0, 0) := freud56_ext (by simp [toFreud56_add])
    rw [hadd, Matrix.mulVec_add, toFreud56_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h3, dotProduct_comm (Pi.single i 1), ← hsym x (Pi.single i 1)] at h1
    simpa [dotProduct_single] using (show (2 : ℂ) * dotProduct (toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.2.1 (Pi.single i 1) = 0 by linear_combination h1)
  have hX2_y (y : Vec27C) : X₂.1 *ᵥ ofFreud56 (0, 0, y, 0) = 0 := freud56_ext <| by
    rw [toFreud56_zero]
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
    · have h := e7_skew_sum56 X₂ (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, 0, y, 0)); rw [sum56_herm_freud, sum56_herm_freud] at h
      simpa [hX2_a.2.2, vecConj_zero] using h
    · have h := e7_skew_sum56 X₂ (ofFreud56 (0, Pi.single i 1, 0, 0)) (ofFreud56 (0, 0, y, 0)); rw [sum56_herm_freud, sum56_herm_freud] at h
      simpa [hM21_zero, vecConj_zero, vecConj_single_one, single_dotProduct] using h
    · have h := X₂.2.2.1 (ofFreud56 (0, Pi.single i 1, 0, 0)) (ofFreud56 (0, 0, y, 0))
      simpa [freudSymp, (hX2_x _).2.1, hM21_zero, single_dotProduct] using h
    · have h := e7_skew_sum56 X₂ (ofFreud56 (0, 0, 0, 1)) (ofFreud56 (0, 0, y, 0)); rw [sum56_herm_freud, sum56_herm_freud] at h
      simpa [hX2_b.2.1, vecConj_zero] using h
  refine Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  have hsing (s : Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) : X₂.1 *ᵥ Pi.single (freudEquiv s) 1 = 0 := by
    have hbas : (Pi.single (freudEquiv s) (1 : ℂ) : Vec56C) = match s with
        | Sum.inl () => ofFreud56 (1, 0, 0, 0) | Sum.inr (Sum.inl j) => ofFreud56 (0, Pi.single j 1, 0, 0)
        | Sum.inr (Sum.inr (Sum.inl j)) => ofFreud56 (0, 0, Pi.single j 1, 0) | Sum.inr (Sum.inr (Sum.inr ())) => ofFreud56 (0, 0, 0, 1) := by
      rcases s with ⟨⟩ | j | j | ⟨⟩ <;> exact freud56_ext (by simp only [toFreud56_ofFreud56]; exact Prod.ext (by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toFreud56, Pi.single_apply]) (by simp [toFreud56, Pi.single_apply]))))
    rw [hbas]; rcases s with ⟨⟩ | j | j | ⟨⟩
    · exact freud56_ext (by rw [toFreud56_zero]; exact Prod.ext hX2_a.1 (Prod.ext hX2_a.2.1 (Prod.ext hX2_a.2.2 hbc.1)))
    · exact freud56_ext (by rw [toFreud56_zero]; exact Prod.ext (hX2_x _).1 (Prod.ext (hX2_x _).2.1 (Prod.ext (hM21_zero _) (hX2_x _).2.2)))
    · exact hX2_y _
    · exact freud56_ext (by rw [toFreud56_zero]; exact Prod.ext hbc.2 (Prod.ext hX2_b.1 (Prod.ext hX2_b.2.1 hX2_b.2.2)))
  change X₂.1 *ᵥ Pi.single idx 1 = (0 : Mat56C) *ᵥ Pi.single idx 1; rw [Matrix.zero_mulVec]; simpa using hsing (freudEquiv.symm idx)

/-- **Surjectivity of `e7ParamMap` (`E7LieAlg = e₆^{comp} ⊕ u(1) ⊕ ℂ²⁷`).** -/
theorem e7ParamMap_surjective : Function.Surjective e7ParamMap := fun X => by
  let Z : Vec27C := -(toFreud56 (X.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.1
  let W : TriC := albertToTri (vecConj Z)
  let X₁ : E7LieAlg := X - e7OffAlg W
  have hv2 : (toFreud56 (X₁.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.1 = 0 := by
    change (toFreud56 ((X.1 - e7OffMat (triToAlbert W)) *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.1 = 0
    rw [Matrix.sub_mulVec, e7OffMat_mulVec, toFreud56_sub, toFreud56_sub]
    simp only [e7EMinusAct, e7EPlusAct, toFreud56_ofFreud56, albertCrossC_zero_right, one_smul, W, triToAlbert_albertToTri, vecConj_vecConj, Z]
    ext i; simp
  set a : ℂ := (toFreud56 (X₁.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1
  set v₁ : Vec27C := (toFreud56 (X₁.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.1
  have ha_im : star a = -a := by
    have h := e7_skew_sum56 X₁ (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (1, 0, 0, 0)); rw [sum56_herm_freud, sum56_herm_freud] at h
    simpa [a, vecConj_zero, eq_neg_iff_add_eq_zero] using h
  have hs1 (x : Vec27C) : (toFreud56 (X₁.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.2.2 = 0 := by
    have h := X₁.2.2.1 (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, x, 0, 0)); simpa [freudSymp, hv2] using h
  have hu1 (x : Vec27C) : (toFreud56 (X₁.1 *ᵥ ofFreud56 (0, x, 0, 0))).1 = -dotProduct (vecConj v₁) x := by
    have h := e7_skew_sum56 X₁ (ofFreud56 (1, 0, 0, 0)) (ofFreud56 (0, x, 0, 0)); rw [sum56_herm_freud, sum56_herm_freud] at h
    simp only [toFreud56_ofFreud56, vecConj_zero, zero_dotProduct, star_zero, zero_mul, dotProduct_zero, add_zero, star_one, one_mul] at h
    linear_combination h
  let M₁₁ : Mat27C := Matrix.of fun i j => (toFreud56 (X₁.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 i
  have hM11 (x : Vec27C) : (toFreud56 (X₁.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.1 = M₁₁ *ᵥ x := by
    have hx : x = ∑ j : Fin 27, x j • Pi.single j (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ (s : Finset (Fin 27)) (F : Fin 27 → Vec27C), ofFreud56 (0, ∑ j ∈ s, F j, 0, 0) = ∑ j ∈ s, ofFreud56 (0, F j, 0, 0) := fun s F =>
      Finset.induction_on s (freud56_ext (by rw [Finset.sum_empty, Finset.sum_empty, toFreud56_ofFreud56, toFreud56_zero]))
        fun i r hi ih => freud56_ext (by rw [Finset.sum_insert hi, Finset.sum_insert hi, toFreud56_add, ← ih]; simp)
    have hlin (s : Finset (Fin 27)) (F : Fin 27 → Vec56C) : (toFreud56 (∑ j ∈ s, F j)).2.1 = ∑ j ∈ s, (toFreud56 (F j)).2.1 :=
      Finset.induction_on s rfl fun i r hi ih => by rw [Finset.sum_insert hi, Finset.sum_insert hi, toFreud56_add, ih]
    conv_lhs => rw [hx, hsum, Matrix.mulVec_sum]
    rw [hlin]; funext i; simp only [Finset.sum_apply, M₁₁, Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ofFreud56 (0, x j • Pi.single j (1 : ℂ), 0, 0) = x j • ofFreud56 (0, Pi.single j 1, 0, 0) from freud56_ext (by simp [toFreud56_smul]), Matrix.mulVec_smul, toFreud56_smul]; simp [mul_comm]
  have hq1 (x : Vec27C) : (a - dotProduct (vecConj v₁) x) * albertDetC x + dotProduct (albertSharpC x) (v₁ + M₁₁ *ᵥ x) = 0 := by
    have h := X₁.2.2.2 (ofFreud56 (1, x, 0, 0))
    have hsplit : ofFreud56 (1, x, 0, 0) = ofFreud56 (1, 0, 0, 0) + ofFreud56 (0, x, 0, 0) := freud56_ext (by simp [toFreud56_add])
    rw [hsplit, Matrix.mulVec_add] at h
    simp only [freudQuarticDeriv, ← hsplit, toFreud56_ofFreud56, toFreud56_add, mul_zero, dotProduct_zero, zero_dotProduct, sub_zero, zero_mul, add_zero, zero_add,
      show ∀ w, albertCrossC 0 w = 0 from fun w => by rw [albertCrossC_comm, albertCrossC_zero_right],
      hu1, hM11, show albertDetC 0 = 0 by simpa using albertDetC_smul 0 0, albertSharpC_zero] at h
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by linear_combination h)
  have hv1_eq : v₁ = 0 := by
    have hdeg2 (x : Vec27C) : dotProduct (albertSharpC x) v₁ = 0 := by
      have h1 := hq1 x; have h2 := hq1 (-x); have h3 := hq1 ((2 : ℂ) • x)
      rw [show albertDetC (-x) = -albertDetC x by rw [show -x = (-1 : ℂ) • x by simp, albertDetC_smul]; ring, albertSharpC_neg, dotProduct_neg, Matrix.mulVec_neg] at h2
      rw [albertDetC_smul, albertSharpC_smul, dotProduct_smul, Matrix.mulVec_smul] at h3
      simp only [dotProduct_add, dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h1 h2 h3
      have ha2 : dotProduct (albertSharpC x) v₁ = dotProduct (vecConj v₁) x * albertDetC x := by linear_combination (1 / 2 : ℂ) * (h1 + h2)
      have h1' : a * albertDetC x + dotProduct (albertSharpC x) (M₁₁ *ᵥ x) = 0 := by linear_combination (1 / 2 : ℂ) * (h1 - h2)
      have h3' : 8 * (a * albertDetC x + dotProduct (albertSharpC x) (M₁₁ *ᵥ x)) + 4 * dotProduct (albertSharpC x) v₁ - 16 * (dotProduct (vecConj v₁) x * albertDetC x) = 0 := by linear_combination h3
      rw [h1', mul_zero, zero_add, ha2] at h3'; linear_combination -(1 / 12 : ℂ) * h3' + ha2
    have hsh1 : albertSharpC albertOneC = albertOneC := by
      have h1 := albertToTri_albertSharpC albertOneC
      have ht1 : albertToTri albertOneC = (1, 0, 0) := Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, albertOneC, octP, octQ])
        (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, albertOneC, octU]) (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, albertOneC, octV]))
      have h2 : albertToTri (albertSharpC albertOneC) = albertToTri albertOneC := by rw [h1, ht1]; simp [Matrix.adjugate_one]
      have h3 := congrArg triToAlbert h2; rwa [triToAlbert_albertToTri, triToAlbert_albertToTri] at h3
    have hI : dotProduct albertOneC v₁ = 0 := by simpa [hsh1] using hdeg2 albertOneC
    have hdot0 (z : Vec27C) : dotProduct z v₁ = 0 := by
      have h := hdeg2 (albertOneC + z)
      have hmul1 : albertMulC albertOneC z = z := albertC_ext <| by
        have h0L (u : OctC) : octMulC 0 u = 0 := by simpa using octMulC_smul_left 0 0 u
        have h0R (u : OctC) : octMulC u 0 = 0 := by simpa using octMulC_smul_right 0 u 0
        have hc0 : octConjC 0 = 0 := by simpa using octConjC_smul 0 0
        simp only [albertMulC, albertOneC, toAlbertC_ofAlbertC, h0L, h0R, hc0, smul_zero, add_zero]
        refine Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext i; simp)
      rw [show albertSharpC (albertOneC + z) = albertSharpC albertOneC + albertCrossC albertOneC z + albertSharpC z by unfold albertCrossC; abel,
        add_dotProduct, add_dotProduct, hdeg2 albertOneC, hdeg2 z, zero_add, add_zero, albertCrossC_eq, hmul1,
        show albertTraceC albertOneC = 3 by simp [albertTraceC, albertOneC]; norm_num,
        show dotProduct albertOneC z = albertTraceC z by rw [dotProduct_comm, albertTraceC_eq_dot],
        add_dotProduct, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hI] at h
      linear_combination -h
    funext i; simpa [single_dotProduct] using hdot0 (Pi.single i 1)
  have hM11_eq (x : Vec27C) : a * albertDetC x + dotProduct (albertSharpC x) (M₁₁ *ᵥ x) = 0 := by simpa [hv1_eq, vecConj_zero] using hq1 x
  let r : ℝ := -(a.im / 3)
  have ha_val : a = -3 * ((r : ℂ) * Complex.I) := by
    have hre : a.re = 0 := by have h := congrArg Complex.re ha_im; simp at h; linarith
    apply Complex.ext <;> simp [r, hre]; ring
  let Dmat : Mat27C := M₁₁ - (((r : ℂ) * Complex.I) • (1 : Mat27C))
  have hD_mem : Dmat ∈ E6LieAlg := by
    refine ⟨?_, fun x => ?_⟩
    · have hM11_h : M₁₁ᴴ = -M₁₁ := by
        ext i j; have h := e7_skew_sum56 X₁ (ofFreud56 (0, Pi.single i 1, 0, 0)) (ofFreud56 (0, Pi.single j 1, 0, 0))
        rw [sum56_herm_freud, sum56_herm_freud, hM11, hM11] at h
        simp only [toFreud56_ofFreud56, vecConj_zero, vecConj_single_one, zero_dotProduct, star_zero, zero_mul, dotProduct_zero, add_zero, zero_add,
          Matrix.mulVec_single_one, dotProduct_single, single_dotProduct, Matrix.col_apply, vecConj] at h
        change star (M₁₁ j i) = -M₁₁ i j; linear_combination h
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hM11_h, show star ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) by simp]
      ext i j; simp [Dmat]; ring
    · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_albertSharpC_self]
      linear_combination hM11_eq x - albertDetC x * ha_val
  let X₂ : E7LieAlg := X₁ - e6AlgToE7 ⟨Dmat, hD_mem⟩ - u1AlgToE7 r
  have hX2_zero : X₂ = 0 := e7_zero_of_diag_zero X₂
    (by
      have hact : toFreud56 (X₂.1 *ᵥ ofFreud56 (1, 0, 0, 0)) = (0, 0, 0, (toFreud56 (X₁.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2) := by
        change toFreud56 ((X₁.1 - blockFreud56 0 Dmat (Dmat.map (starRingEnd ℂ)) 0 - blockFreud56 (-3 * ((r : ℂ) * Complex.I)) _ _ _) *ᵥ ofFreud56 (1, 0, 0, 0)) = _
        simp only [Matrix.sub_mulVec, toFreud56_sub, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, Matrix.mulVec_zero, mul_one, mul_zero, sub_zero]
        exact Prod.ext (by change a - -3 * ((r : ℂ) * Complex.I) = 0; rw [ha_val, sub_self]) (Prod.ext hv1_eq (Prod.ext hv2 rfl))
      simp [hact])
    (fun x => by
      have h1 : toFreud56 (X₂.1 *ᵥ ofFreud56 (0, x, 0, 0)) = (0, 0, (toFreud56 (X₁.1 *ᵥ ofFreud56 (0, x, 0, 0))).2.2.1, 0) := by
        change toFreud56 ((X₁.1 - blockFreud56 0 Dmat (Dmat.map (starRingEnd ℂ)) 0 - blockFreud56 (-3 * ((r : ℂ) * Complex.I)) (((r : ℂ) * Complex.I) • 1) (-((r : ℂ) * Complex.I) • 1) (3 * ((r : ℂ) * Complex.I))) *ᵥ ofFreud56 (0, x, 0, 0)) = _
        simp only [Matrix.sub_mulVec, toFreud56_sub, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_zero, Matrix.mulVec_zero, sub_zero, hu1, hv1_eq, vecConj_zero, zero_dotProduct, hM11, hs1]
        exact Prod.ext (by simp) (Prod.ext (by simp [Dmat, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]) (Prod.ext rfl rfl))
      rw [h1]; exact ⟨rfl, rfl, rfl⟩)
  obtain ⟨p6, hp6⟩ := e6ParamMap_surjective ⟨Dmat, hD_mem⟩
  refine ⟨(p6, r, W), ?_⟩
  change e6AlgToE7 (e6ParamMap p6) + u1AlgToE7 r + e7OffAlg W = X
  rw [hp6]; exact (eq_of_sub_eq_zero (by rw [← hX2_zero]; dsimp only [X₂, X₁]; abel)).symm

/-! ### 3. Direct Injectivity, `e7ParamEquiv`, and `Module.finrank ℝ E7LieAlg = 133` -/

lemma e6ParamMap_injective : Function.Injective e6ParamMap :=
  (injective_iff_map_eq_zero e6ParamMap).mpr fun p hp => by
    have hop (M : TriC) : e6TriOp p M = 0 := by
      have h1 := congrArg (fun D : E6LieAlg => albertToTri (D.1 *ᵥ triToAlbert M)) hp
      change albertToTri (triEndMat (e6TriOp p) *ᵥ triToAlbert M) = albertToTri ((0 : Mat27C) *ᵥ triToAlbert M) at h1
      rwa [triEndMat_mulVec _ (e6TriOp_add p) (e6TriOp_smul p), albertToTri_triToAlbert, albertToTri_triToAlbert, Matrix.zero_mulVec,
        show albertToTri 0 = 0 by simpa using albertToTri_smul 0 0] at h1
    have hsu_zero (U V : SU3Alg) (hUV : ∀ M : Mat3C, U.1 * M - M * V.1 = 0) : U = 0 ∧ V = 0 := by
      have h1 : U.1 = V.1 := sub_eq_zero.mp (by simpa using hUV 1)
      have hcomm (M : Mat3C) : U.1 * M = M * U.1 := sub_eq_zero.mp (by have h := hUV M; rwa [← h1] at h)
      have hdiag (i j : Fin 3) (hij : i ≠ j) : U.1 i j = 0 := by
        have h := congrFun (congrFun (hcomm (Matrix.single j j 1)) i) j
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp [Matrix.mul_apply, Matrix.single] at h; exact h)
      have h01 : U.1 0 0 = U.1 1 1 := by
        have h := congrFun (congrFun (hcomm (Matrix.single 0 1 1)) 0) 1
        simpa [Matrix.mul_apply, Matrix.single] using h
      have h02 : U.1 0 0 = U.1 2 2 := by
        have h := congrFun (congrFun (hcomm (Matrix.single 0 2 1)) 0) 2
        simpa [Matrix.mul_apply, Matrix.single] using h
      have htr : U.1 0 0 + U.1 1 1 + U.1 2 2 = 0 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using U.2.2
      have h0 : U.1 0 0 = 0 := by linear_combination (1 / 3 : ℂ) * (htr + h01 + h02)
      have hU0 : U = 0 := Subtype.ext <| by
        ext i j; change U.1 i j = 0
        fin_cases i <;> fin_cases j <;>
          first | exact hdiag _ _ (by decide) | exact h0
                | (change U.1 1 1 = 0; linear_combination h0 - h01)
                | (change U.1 2 2 = 0; linear_combination h0 - h02)
      exact ⟨hU0, Subtype.ext (by rw [← h1]; exact congrArg Subtype.val hU0)⟩
    have h12 := hsu_zero p.1 p.2.1 fun M => by
      ext i j; have h := congrFun (congrFun (congrArg Prod.fst (hop (M, 0, 0))) i) j
      simpa [e6TriOp, e6TriSu3, e6TriD1, e6TriD2] using h
    have h23 := hsu_zero p.2.1 p.2.2.1 fun M => by
      ext i j; have h := congrFun (congrFun (congrArg (fun t : TriC => t.2.1) (hop (0, M, 0))) i) j
      simpa [e6TriOp, e6TriSu3, e6TriD1, e6TriD2] using h
    have hT0 : p.2.2.2 = 0 := by
      funext a b c
      let r : Fin 3 := ⟨(a.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
      let i : Fin 3 := ⟨(a.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
      have h := congrFun (congrFun (congrArg (fun t : TriC => t.2.2) (hop (Matrix.single i b 1, 0, 0))) c) r
      simp only [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, Prod.snd_add, Matrix.add_apply, Matrix.of_apply,
        Matrix.zero_apply, Matrix.zero_mul, sub_zero, mul_zero, Finset.sum_const_zero, neg_zero, add_zero, zero_add] at h
      have hsum : (∑ a' : Fin 3, ∑ b' : Fin 3, ∑ i' : Fin 3, eps3 r a' i' * p.2.2.2 a' b' c * (Matrix.single i b (1 : ℂ)) i' b') = p.2.2.2 a b c := by
        fin_cases a <;> fin_cases b <;> simp [r, i, Fin.sum_univ_three, eps3, Matrix.single]
      rwa [hsum] at h
    exact Prod.ext h12.1 (Prod.ext h12.2 (Prod.ext h23.2 hT0))

theorem e7ParamMap_injective : Function.Injective e7ParamMap :=
  (injective_iff_map_eq_zero e7ParamMap).mpr fun p hp => by
    have hact1 := congrArg (fun X : E7LieAlg => toFreud56 (X.1 *ᵥ ofFreud56 (1, 0, 0, 0))) hp
    change toFreud56 ((blockFreud56 0 (e6ParamMat p.1) ((e6ParamMat p.1).map (starRingEnd ℂ)) 0 +
      blockFreud56 (-3 * ((p.2.1 : ℂ) * Complex.I)) (((p.2.1 : ℂ) * Complex.I) • 1) (-((p.2.1 : ℂ) * Complex.I) • 1) (3 * ((p.2.1 : ℂ) * Complex.I)) +
      e7OffMat (triToAlbert p.2.2)) *ᵥ ofFreud56 (1, 0, 0, 0)) = toFreud56 ((0 : Mat56C) *ᵥ ofFreud56 (1, 0, 0, 0)) at hact1
    rw [Matrix.add_mulVec, Matrix.add_mulVec, e7OffMat_mulVec, Matrix.zero_mulVec, toFreud56_zero,
      toFreud56_add, toFreud56_add, toFreud56_sub, toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec] at hact1
    simp only [e7EMinusAct, e7EPlusAct, toFreud56_ofFreud56, mul_one, mul_zero, Matrix.mulVec_zero,
      dotProduct_zero, albertCrossC_zero_right, one_smul, zero_add, add_zero, sub_zero, zero_sub] at hact1
    have hr : p.2.1 = 0 := by
      have h1 := congrArg (fun t => (t.1).im) hact1; simp at h1; linarith
    have hW : p.2.2 = 0 := by
      have h2 := congrArg (fun t => albertToTri (vecConj (-t.2.2.1))) hact1
      simpa [vecConj_vecConj, albertToTri_triToAlbert, vecConj_zero, show albertToTri 0 = 0 by simpa using albertToTri_smul 0 0] using h2
    have hp6 : p.1 = 0 := by
      apply e6ParamMap_injective; rw [map_zero]; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
      have hx := congrArg (fun X : E7LieAlg => (toFreud56 (X.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hp
      change (toFreud56 ((blockFreud56 0 (e6ParamMat p.1) ((e6ParamMat p.1).map (starRingEnd ℂ)) 0 +
        blockFreud56 (-3 * ((p.2.1 : ℂ) * Complex.I)) (((p.2.1 : ℂ) * Complex.I) • 1) (-((p.2.1 : ℂ) * Complex.I) • 1) (3 * ((p.2.1 : ℂ) * Complex.I)) +
        e7OffMat (triToAlbert p.2.2)) *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 = (toFreud56 ((0 : Mat56C) *ᵥ _)).2.1 at hx
      rw [hr, hW, show triToAlbert 0 = 0 by simpa using triToAlbert_smul 0 0, Matrix.add_mulVec, Matrix.add_mulVec,
        e7OffMat_mulVec, Matrix.zero_mulVec, toFreud56_zero, toFreud56_add, toFreud56_add, toFreud56_sub,
        toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec] at hx
      change e6ParamMat p.1 *ᵥ Pi.single j 1 = (0 : Mat27C) *ᵥ Pi.single j 1
      rw [Matrix.zero_mulVec]
      have hcol0 : Matrix.col (0 : Mat27C) j = 0 := funext fun _ => rfl
      simpa [e7EMinusAct, e7EPlusAct, vecConj_zero, albertCrossC_zero_right, hcol0] using hx
    exact Prod.ext hp6 (Prod.ext hr hW)

/-- Linear isomorphism `E7ParamR ≃ₗ[ℝ] E7LieAlg` (`133 = 8 + 8 + 8 + 54 + 1 + 54`). -/
def e7ParamEquiv : E7ParamR ≃ₗ[ℝ] E7LieAlg :=
  LinearEquiv.ofBijective e7ParamMap ⟨e7ParamMap_injective, e7ParamMap_surjective⟩

/-- Coordinate equivalence `SU3Alg ≃ₗ[ℝ] (Fin 8 → ℝ)` giving `finrank ℝ SU3Alg = 8`. -/
def su3Coord : SU3Alg ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  let toF (X : SU3Alg) : Fin 8 → ℝ := ![
    (X.1 0 0).im, (X.1 1 1).im, (X.1 0 1).re, (X.1 0 1).im, (X.1 0 2).re, (X.1 0 2).im, (X.1 1 2).re, (X.1 1 2).im]
  let invF (v : Fin 8 → ℝ) : Mat3C :=
    !![((v 0 : ℂ) * Complex.I), ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I), ((v 4 : ℂ) + (v 5 : ℂ) * Complex.I);
       ((-(v 2 : ℂ)) + (v 3 : ℂ) * Complex.I), ((v 1 : ℂ) * Complex.I), ((v 6 : ℂ) + (v 7 : ℂ) * Complex.I);
       ((-(v 4 : ℂ)) + (v 5 : ℂ) * Complex.I), ((-(v 6 : ℂ)) + (v 7 : ℂ) * Complex.I), ((-(v 0 + v 1 : ℝ) : ℂ) * Complex.I)]
  have hmem (v : Fin 8 → ℝ) : invF v ∈ SU3Alg :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [invF, Matrix.conjTranspose_apply]),
     by apply Complex.ext <;> simp [invF, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]⟩
  { toFun := toF
    map_add' := fun X Y => by ext k; fin_cases k <;> simp [toF]
    map_smul' := fun c X => by ext k; fin_cases k <;> simp [toF]
    invFun := fun v => ⟨invF v, hmem v⟩
    left_inv := fun X => Subtype.ext <| by
      have hsk (i j : Fin 3) : (X.1 j i).re = -(X.1 i j).re ∧ (X.1 j i).im = (X.1 i j).im := by
        have h := congrFun (congrFun X.2.1 i) j
        exact ⟨by have hr := congrArg Complex.re h; simp [Matrix.conjTranspose_apply] at hr; linarith,
               by have hi := congrArg Complex.im h; simp [Matrix.conjTranspose_apply] at hi; linarith⟩
      have htr : (X.1 0 0).im + (X.1 1 1).im + (X.1 2 2).im = 0 := by
        have h := congrArg Complex.im X.2.2; simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
      ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [invF, toF] <;>
        linarith [(hsk 0 0).1, (hsk 1 1).1, (hsk 2 2).1, (hsk 0 1).1, (hsk 0 1).2, (hsk 0 2).1, (hsk 0 2).2, (hsk 1 2).1, (hsk 1 2).2, htr])
    right_inv := fun v => by ext k; fin_cases k <;> simp [toF, invF] }

lemma su3Alg_finrank : Module.finrank ℝ SU3Alg = 8 := by rw [su3Coord.finrank_eq, Module.finrank_fin_fun]

/-- **Exact Dimension Theorem:** `Module.finrank ℝ E7LieAlg = 133`. -/
theorem e7LieAlg_finrank : Module.finrank ℝ E7LieAlg = 133 := by
  rw [← e7ParamEquiv.finrank_eq]
  have hC : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have h1 : Module.finrank ℝ (Fin 3 → ℂ) = 6 := by rw [Module.finrank_pi_fintype]; simp [hC]
  have hM3 : Module.finrank ℝ Mat3C = 18 := by change Module.finrank ℝ (Fin 3 → Fin 3 → ℂ) = 18; rw [Module.finrank_pi_fintype]; simp [h1]
  have hT : Module.finrank ℝ TriTensorC = 54 := by change Module.finrank ℝ (Fin 3 → Fin 3 → Fin 3 → ℂ) = 54; rw [Module.finrank_pi_fintype]; simp [show Module.finrank ℝ (Fin 3 → Fin 3 → ℂ) = 18 from hM3]
  have hTri : Module.finrank ℝ TriC = 54 := by rw [Module.finrank_prod, Module.finrank_prod, hM3]
  have hE6 : Module.finrank ℝ E6ParamR = 78 := by rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, su3Alg_finrank, hT]
  change Module.finrank ℝ (E6ParamR × ℝ × TriC) = 133
  rw [Module.finrank_prod, hE6, Module.finrank_prod, Module.finrank_self, hTri]

end
end EverythingIsALie.CompactLie.E7Lie
