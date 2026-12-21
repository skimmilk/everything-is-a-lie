/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.LieAlgebra
import EverythingIsALie.CompactLie.F4.WeylAndSpin9
import EverythingIsALie.CompactLie.General.HuntCartanConjugacy
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Concrete `F₄` Lie Exponential, Rank-4 Cartan Subalgebra, and `ℝ⁵²` Adjoint Realization

Builds on `CompactF4LieAlgebra`, `CompactF4WeylAndSpin9`, and `HuntCartanConjugacy` to establish:
1. Full Lie exponential map `f4Exp : F4LieAlg → ℝ → CompactF4` (`t ↦ exp(t • D)`) via
   `NormedSpace.exp`, with `f4Exp_zero`, `f4Exp_add`, `f4Exp_smul_one`, and `f4Exp_conj`.
2. Concrete rank-4 Cartan subalgebra `f4OfCartan : (Fin 4 → ℝ) → F4LieAlg` satisfying
   `f4Exp (f4OfCartan ψ) t = f4TorusSO8 (t • ψ)`, `f4Exp (f4OfCartan ψ) 1 = f4TorusSO8 ψ`,
   and full realization of all `1152` elements of `W(F₄)` on `f4OfCartan`.
3. Orthonormal `ℝ⁵²` coordinate equivalence `f4ToVec52 : F4LieAlg ≃ₗ[ℝ] Vec52R` with
   `⟨f4ToVec52 X, f4ToVec52 Y⟩ = -(1/6) Tr₂₇(X * Y)`, compact orthogonal adjoint group
   `f4AdO52 : CompactF4 →* O(52)` matching `exp(t • ad_z)`, and exact Cartan/triality adjoint
   formulas on `28 ⊕ 8 ⊕ 8 ⊕ 8`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

abbrev Vec52R := Fin 52 → ℝ
abbrev Mat52R := Matrix (Fin 52) (Fin 52) ℝ

/-! ### 1. Lie Exponential Map `f4Exp : F4LieAlg → ℝ → CompactF4` -/

def mat27CLM (M : Mat27R) : Vec27R →L[ℝ] Vec27R := (Matrix.mulVecLin M).toContinuousLinearMap
@[simp] lemma mat27CLM_apply (M : Mat27R) (v : Vec27R) : mat27CLM M v = M *ᵥ v := rfl
def f4ExpCLM (D : F4LieAlg) (t : ℝ) : Vec27R →L[ℝ] Vec27R := NormedSpace.exp (t • mat27CLM D.1)
lemma f4ExpCLM_zero (D : F4LieAlg) : f4ExpCLM D 0 = 1 := by simp [f4ExpCLM]
private lemma f4ExpCLM_comm (D : F4LieAlg) (s : ℝ) : f4ExpCLM D s * mat27CLM D.1 = mat27CLM D.1 * f4ExpCLM D s :=
  (((Commute.refl (mat27CLM D.1)).smul_left s).exp_left).eq
private lemma hasDerivAt_f4ExpCLM (D : F4LieAlg) (s : ℝ) : HasDerivAt (f4ExpCLM D) (mat27CLM D.1 * f4ExpCLM D s) s :=
  hasDerivAt_exp_smul_const' (mat27CLM D.1) s
private lemma hasDerivAt_f4ExpCLM_apply (D : F4LieAlg) (u : Vec27R) (s : ℝ) :
    HasDerivAt (fun t => f4ExpCLM D t u) (D.1 *ᵥ f4ExpCLM D s u) s :=
  (ContinuousLinearMap.apply ℝ Vec27R u).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_f4ExpCLM D s)
private lemma hasDerivAt_f4ExpCLM_neg (D : F4LieAlg) (s : ℝ) :
    HasDerivAt (fun t => f4ExpCLM D (-t)) (-(f4ExpCLM D (-s) * mat27CLM D.1)) s :=
  ((hasDerivAt_f4ExpCLM D (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← f4ExpCLM_comm, neg_one_smul])

private lemma clm_exp_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (s t : ℝ) : NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  let F : ℝ → (E →L[ℝ] E) := fun u => NormedSpace.exp ((s + u) • A) * NormedSpace.exp ((t - u) • A)
  have hcomm (r : ℝ) : NormedSpace.exp (r • A) * A = A * NormedSpace.exp (r • A) := (((Commute.refl A).smul_left r).exp_left).eq
  have h1 (u : ℝ) : HasDerivAt (fun r => NormedSpace.exp ((s + r) • A)) (NormedSpace.exp ((s + u) • A) * A) u :=
    ((hasDerivAt_exp_smul_const' A (s + u)).scomp u ((hasDerivAt_id u).const_add s)).congr_deriv (by rw [one_smul, hcomm])
  have h2 (u : ℝ) : HasDerivAt (fun r => NormedSpace.exp ((t - r) • A)) (-(A * NormedSpace.exp ((t - u) • A))) u :=
    ((hasDerivAt_exp_smul_const' A (t - u)).scomp u ((hasDerivAt_id u).const_sub t)).congr_deriv (by simp)
  have hF (u : ℝ) : HasDerivAt F 0 u := ((h1 u).mul (h2 u)).congr_deriv (by rw [mul_assoc, ← mul_add, add_neg_cancel, mul_zero])
  simpa [F] using is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) (fun u => (hF u).deriv) t 0

lemma f4ExpCLM_add (D : F4LieAlg) (s t : ℝ) : f4ExpCLM D (s + t) = f4ExpCLM D s * f4ExpCLM D t :=
  clm_exp_smul_add (mat27CLM D.1) s t

private lemma ode_f4ExpCLM_eq {D : F4LieAlg} {W : ℝ → Vec27R}
    (hW : ∀ s, HasDerivAt W (D.1 *ᵥ W s) s) (t : ℝ) : W t = f4ExpCLM D t (W 0) := by
  let G : ℝ → Vec27R := fun s => f4ExpCLM D (-s) (W s)
  have hG (s : ℝ) : HasDerivAt G 0 s := ((hasDerivAt_f4ExpCLM_neg D s).clm_apply (hW s)).congr_deriv
    (by change -(f4ExpCLM D (-s) (D.1 *ᵥ W s)) + f4ExpCLM D (-s) (D.1 *ᵥ W s) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  rw [show G 0 = W 0 by simp [G, f4ExpCLM_zero]] at hconst
  have h1 := congrArg (f4ExpCLM D t) hconst
  rw [show f4ExpCLM D t (G t) = W t by change (f4ExpCLM D t * f4ExpCLM D (-t)) (W t) = W t; rw [← f4ExpCLM_add, add_neg_cancel, f4ExpCLM_zero]; rfl] at h1
  exact h1

private lemma f4ExpCLM_dot (D : F4LieAlg) (u v : Vec27R) (t : ℝ) :
    dotProduct (f4ExpCLM D t u) (f4ExpCLM D t v) = dotProduct u v := by
  let f : ℝ → ℝ := fun s => dotProduct (f4ExpCLM D s u) (f4ExpCLM D s v)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hcomp (w : Vec27R) (i : Fin 27) : HasDerivAt (fun r => f4ExpCLM D r w i) ((D.1 *ᵥ f4ExpCLM D s w) i) s :=
      hasDerivAt_pi.mp (hasDerivAt_f4ExpCLM_apply D w s) i
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcomp u i).mul (hcomp v i)).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    change dotProduct (D.1 *ᵥ f4ExpCLM D s u) (f4ExpCLM D s v) + dotProduct (f4ExpCLM D s u) (D.1 *ᵥ f4ExpCLM D s v) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, f4LieAlg_skew D, Matrix.neg_mulVec, neg_dotProduct]; ring
  simpa [f, f4ExpCLM_zero] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

private lemma albertMul_expand (a b : Vec27R) :
    albertMul a b = ∑ i : Fin 27, ∑ j : Fin 27, (a i * b j) • albertMul (Pi.single i 1) (Pi.single j 1) := by
  have hx : a = ∑ i : Fin 27, a i • Pi.single i (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hy : b = ∑ j : Fin 27, b j • Pi.single j (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hsumL : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R) (z : Vec27R), albertMul (∑ i ∈ s, f i) z = ∑ i ∈ s, albertMul (f i) z := fun s f z =>
    Finset.induction_on s (by simpa using albertMul_smul_left 0 0 z) fun c t hc ih => by rw [Finset.sum_insert hc, albertMul_add_left, ih, Finset.sum_insert hc]
  have hsumR : ∀ (s : Finset (Fin 27)) (z : Vec27R) (f : Fin 27 → Vec27R), albertMul z (∑ j ∈ s, f j) = ∑ j ∈ s, albertMul z (f j) := fun s z f =>
    Finset.induction_on s (by simpa using albertMul_smul_right 0 z 0) fun c t hc ih => by rw [Finset.sum_insert hc, albertMul_add_right, ih, Finset.sum_insert hc]
  conv_lhs => rw [hx, hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [albertMul_smul_left]; conv_lhs => rw [hy, hsumR]
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [albertMul_smul_right, smul_smul]

private lemma f4ExpCLM_albertMul (D : F4LieAlg) (u v : Vec27R) (t : ℝ) :
    albertMul (f4ExpCLM D t u) (f4ExpCLM D t v) = f4ExpCLM D t (albertMul u v) := by
  let W : ℝ → Vec27R := fun s => albertMul (f4ExpCLM D s u) (f4ExpCLM D s v)
  have hW (s : ℝ) : HasDerivAt W (D.1 *ᵥ W s) s := by
    have hcomp (w : Vec27R) (i : Fin 27) : HasDerivAt (fun r => f4ExpCLM D r w i) ((D.1 *ᵥ f4ExpCLM D s w) i) s :=
      hasDerivAt_pi.mp (hasDerivAt_f4ExpCLM_apply D w s) i
    refine hasDerivAt_pi.mpr fun k => ?_
    have hWk : (fun r => W r k) = fun r => ∑ i : Fin 27, ∑ j : Fin 27, (f4ExpCLM D r u i * f4ExpCLM D r v j) * albertMul (Pi.single i 1) (Pi.single j 1) k :=
      funext fun r => by change albertMul (f4ExpCLM D r u) (f4ExpCLM D r v) k = _; rw [albertMul_expand]; simp [Finset.sum_apply]
    rw [hWk]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hcomp u i).mul (hcomp v j)).mul_const (albertMul (Pi.single i 1) (Pi.single j 1) k)
    refine hd.congr_deriv ?_
    have hD : D.1 *ᵥ W s = albertMul (D.1 *ᵥ f4ExpCLM D s u) (f4ExpCLM D s v) + albertMul (f4ExpCLM D s u) (D.1 *ᵥ f4ExpCLM D s v) := D.2 _ _
    rw [hD, Pi.add_apply, albertMul_expand (D.1 *ᵥ f4ExpCLM D s u), albertMul_expand (f4ExpCLM D s u)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simpa [W, f4ExpCLM_zero] using ode_f4ExpCLM_eq hW t

def f4ExpMat (D : F4LieAlg) (t : ℝ) : Mat27R := Matrix.of fun i j => f4ExpCLM D t (Pi.single j 1) i
lemma f4ExpMat_mulVec (D : F4LieAlg) (t : ℝ) (v : Vec27R) : f4ExpMat D t *ᵥ v = f4ExpCLM D t v := by
  have hv : v = ∑ j : Fin 27, v j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]; funext i; simp [f4ExpMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma f4ExpMat_mem_orth (D : F4LieAlg) (t : ℝ) : f4ExpMat D t ∈ Matrix.orthogonalGroup (Fin 27) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := f4ExpCLM_dot D (Pi.single j 1) (Pi.single i 1) t
  rw [← f4ExpMat_mulVec, ← f4ExpMat_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

/-- **Concrete Lie Exponential Map `f4Exp : F4LieAlg → ℝ → CompactF4`** (`t ↦ exp(t • D)`). -/
def f4Exp (D : F4LieAlg) (t : ℝ) : CompactF4 :=
  ⟨⟨f4ExpMat D t, f4ExpMat_mem_orth D t⟩, fun u v => by rw [f4ExpMat_mulVec, f4ExpMat_mulVec, f4ExpMat_mulVec]; exact (f4ExpCLM_albertMul D u v t).symm⟩

theorem f4Exp_zero (D : F4LieAlg) : f4Exp D 0 = 1 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
  change f4ExpMat D 0 *ᵥ Pi.single j 1 = (1 : Mat27R) *ᵥ Pi.single j 1; rw [f4ExpMat_mulVec, f4ExpCLM_zero, Matrix.one_mulVec]; rfl

theorem f4Exp_add (D : F4LieAlg) (s t : ℝ) : f4Exp D (s + t) = f4Exp D s * f4Exp D t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change f4ExpMat D (s + t) *ᵥ Pi.single j 1 = (f4ExpMat D s * f4ExpMat D t) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, f4ExpMat_mulVec, f4ExpMat_mulVec, f4ExpMat_mulVec, f4ExpCLM_add]; rfl

theorem f4Exp_smul_one (D : F4LieAlg) (t : ℝ) : f4Exp (t • D) 1 = f4Exp D t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change f4ExpMat (t • D) 1 *ᵥ Pi.single j 1 = f4ExpMat D t *ᵥ Pi.single j 1
    rw [f4ExpMat_mulVec, f4ExpMat_mulVec, f4ExpCLM, f4ExpCLM, one_smul]
    rw [show mat27CLM (t • D).1 = t • mat27CLM D.1 from ContinuousLinearMap.ext fun v => Matrix.smul_mulVec t D.1 v]

theorem f4Exp_conj (g : CompactF4) (D : F4LieAlg) (t : ℝ) : g * f4Exp D t * g⁻¹ = f4Exp (f4AdAct g D) t := by
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  change (g.1.1 * f4ExpMat D t * (g.1⁻¹).1) *ᵥ Pi.single j 1 = f4ExpMat (f4AdAct g D) t *ᵥ Pi.single j 1
  rw [orth_inv_val g.1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f4ExpMat_mulVec, f4ExpMat_mulVec]
  let u : Vec27R := Pi.single j 1
  let W : ℝ → Vec27R := fun s => g.1.1 *ᵥ f4ExpCLM D s (g.1.1ᵀ *ᵥ u)
  have hW (s : ℝ) : HasDerivAt W ((f4AdAct g D).1 *ᵥ W s) s := by
    refine ((mat27CLM g.1.1).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_f4ExpCLM_apply D (g.1.1ᵀ *ᵥ u) s)).congr_deriv ?_
    change g.1.1 *ᵥ (D.1 *ᵥ f4ExpCLM D s (g.1.1ᵀ *ᵥ u)) = (g.1.1 * D.1 * g.1.1ᵀ) *ᵥ (g.1.1 *ᵥ f4ExpCLM D s (g.1.1ᵀ *ᵥ u))
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; rw [orth_t_mul g.1, Matrix.mul_one]
  have h := ode_f4ExpCLM_eq hW t
  simp only [W, f4ExpCLM_zero, one_apply_eq_self, Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec] at h
  exact h

/-! ### 2. Rank-4 Cartan Subalgebra `f4OfCartan`, Torus Match, and All-1152 `W(F₄)` Conjugation -/

/-- Infinitesimal 4-plane `so(8)` rotation generator `jMat8 a` matching `rot8Mat (t • a)`. -/
def jMat8Raw (a : Fin 4 → ℝ) : Mat8R :=
  Matrix.of fun i j => ofC4 (fun k => (a k : ℂ) * Complex.I * toC4 (Pi.single j 1) k) i

lemma toC4_jMat8Raw_mulVec (a : Fin 4 → ℝ) (x : OctR) :
    toC4 (jMat8Raw a *ᵥ x) = fun k => (a k : ℂ) * Complex.I * toC4 x k := by
  funext k; fin_cases k <;> (apply Complex.ext <;> simp [toC4, jMat8Raw, ofC4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ])

def jMat8 (a : Fin 4 → ℝ) : SO8R :=
  ⟨jMat8Raw a, (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mpr <| by ext i j; fin_cases i <;> fin_cases j <;> simp [jMat8Raw, ofC4, toC4]⟩

@[simp] lemma jMat8_val (a : Fin 4 → ℝ) : (jMat8 a).1 = jMat8Raw a := rfl
def f4Ang2SO8 (ψ : Fin 4 → ℝ) : Fin 4 → ℝ := f4Ang2 (f4SO8ToTorus ψ)
def f4Ang3SO8 (ψ : Fin 4 → ℝ) : Fin 4 → ℝ := f4Ang3 (f4SO8ToTorus ψ)

lemma tauLR_jMat8 (ψ : Fin 4 → ℝ) : tauLR (jMat8 ψ) = jMat8 (f4Ang2SO8 ψ) ∧ tauRR (jMat8 ψ) = jMat8 (f4Ang3SO8 ψ) :=
  triality_eq_of_conj_R (jMat8 ψ) (jMat8 (f4Ang2SO8 ψ)) (jMat8 (f4Ang3SO8 ψ)) fun b c => toC4_injective <| by
    have hadd (u v : OctR) : toC4 (u + v) = toC4 u + toC4 v := funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl
    simp only [jMat8_val, hadd, toC4_jMat8Raw_mulVec, toC4_octConjR_mul_eq]
    have hst (r : ℝ) (z : ℂ) : star ((r : ℂ) * Complex.I * z) = -((r : ℂ) * Complex.I * star z) := by simp [Complex.conj_I]
    funext k; fin_cases k <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        f4Ang2SO8, f4Ang3SO8, f4Ang2, f4Ang3, f4SO8ToTorus, hst]; push_cast; ring)

/-- Concrete rank-4 Cartan subalgebra embedding `f4OfCartan : (Fin 4 → ℝ) → F4LieAlg`. -/
def f4OfCartan (ψ : Fin 4 → ℝ) : F4LieAlg := f4D0 (jMat8 ψ)

lemma f4ParamEquiv_apply (p : F4ParamR) : f4ParamEquiv p = f4ParamMap p := rfl
lemma f4ParamMap_d0 (A : SO8R) : f4ParamMap (A, 0, 0, 0) = f4D0 A := by simp [f4ParamMap]
lemma f4ParamMap_d1 (u : OctR) : f4ParamMap (0, u, 0, 0) = f4D1 u := by simp [f4ParamMap]
lemma f4ParamMap_d2 (u : OctR) : f4ParamMap (0, 0, u, 0) = f4D2 u := by simp [f4ParamMap]
lemma f4ParamMap_d3 (u : OctR) : f4ParamMap (0, 0, 0, u) = f4D3 u := by simp [f4ParamMap]

lemma f4OfCartan_val (ψ : Fin 4 → ℝ) :
    (f4OfCartan ψ).1 = blockAlbertMat 0 (jMat8 ψ).1 (jMat8 (f4Ang2SO8 ψ)).1 (jMat8 (f4Ang3SO8 ψ)).1 := by
  change blockAlbertMat 0 (jMat8 ψ).1 (tauLR (jMat8 ψ)).1 (tauRR (jMat8 ψ)).1 = _; rw [(tauLR_jMat8 ψ).1, (tauLR_jMat8 ψ).2]

lemma f4OfCartan_add (ψ₁ ψ₂ : Fin 4 → ℝ) : f4OfCartan (ψ₁ + ψ₂) = f4OfCartan ψ₁ + f4OfCartan ψ₂ := by
  rw [f4OfCartan, f4OfCartan, f4OfCartan, ← map_add]; congr 1
  exact Subtype.ext <| Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
    have hadd (u v : OctR) : toC4 (u + v) = toC4 u + toC4 v := funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl
    change toC4 (jMat8Raw (ψ₁ + ψ₂) *ᵥ Pi.single j 1) = toC4 ((jMat8Raw ψ₁ + jMat8Raw ψ₂) *ᵥ Pi.single j 1)
    rw [Matrix.add_mulVec, hadd, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec]
    funext k; simp only [Pi.add_apply, Complex.ofReal_add]; ring

lemma f4OfCartan_smul (c : ℝ) (ψ : Fin 4 → ℝ) : f4OfCartan (c • ψ) = c • f4OfCartan ψ := by
  rw [f4OfCartan, f4OfCartan, ← map_smul]; congr 1
  exact Subtype.ext <| Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
    have hsm (u : OctR) : toC4 (c • u) = (c : ℂ) • toC4 u := funext fun k => by fin_cases k <;> exact Complex.ext (by simp [toC4]) (by simp [toC4])
    change toC4 (jMat8Raw (c • ψ) *ᵥ Pi.single j 1) = toC4 ((c • jMat8Raw ψ) *ᵥ Pi.single j 1)
    rw [Matrix.smul_mulVec, hsm, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec]
    funext k; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

lemma f4OfCartan_injective : Function.Injective f4OfCartan := fun ψ₁ ψ₂ h => funext fun k => by
  have hm : (jMat8 ψ₁).1 = (jMat8 ψ₂).1 := by
    have h0 := congrArg (fun D : F4LieAlg => (f4ParamEquiv.symm D).1.1) h
    have heq (ψ : Fin 4 → ℝ) : f4ParamEquiv.symm (f4OfCartan ψ) = (jMat8 ψ, 0, 0, 0) := by
      rw [f4OfCartan, ← f4ParamMap_d0, ← f4ParamEquiv_apply, f4ParamEquiv.symm_apply_apply]
    simpa [heq] using h0
  have hv := congrFun (congrArg toC4 (congrArg (fun M : Mat8R => M *ᵥ ofC4 (Pi.single k 1)) hm)) k
  rw [jMat8_val, jMat8_val, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_ofC4] at hv
  dsimp only at hv; rw [Pi.single_eq_same, mul_one, mul_one] at hv
  simpa using congrArg Complex.im hv

private lemma hasDerivAt_rot8Mat_mulVec (a : Fin 4 → ℝ) (x : OctR) (s : ℝ) :
    HasDerivAt (fun t => rot8Mat (t • a) *ᵥ x) ((jMat8 a).1 *ᵥ (rot8Mat (s • a) *ᵥ x)) s := by
  have hC (k : Fin 4) : HasDerivAt (fun t => Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I) * toC4 x k)
      ((a k : ℂ) * Complex.I * (Complex.exp (((s * a k : ℝ) : ℂ) * Complex.I) * toC4 x k)) s :=
    ((Complex.hasDerivAt_exp _).comp s (((by simpa using (hasDerivAt_id s).mul_const (a k) : HasDerivAt (fun t : ℝ => t * a k) (a k) s).ofReal_comp.mul_const Complex.I))).mul_const (toC4 x k) |>.congr_deriv (by ring)
  have hval (t : ℝ) (i : Fin 8) : (rot8Mat (t • a) *ᵥ x) i = ofC4 (fun k => Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I) * toC4 x k) i := by
    rw [← ofC4_toC4 (rot8Mat (t • a) *ᵥ x), toC4_rot8Mat_mulVec]; rfl
  have hdval (i : Fin 8) : ((jMat8 a).1 *ᵥ (rot8Mat (s • a) *ᵥ x)) i = ofC4 (fun k => (a k : ℂ) * Complex.I * (Complex.exp (((s * a k : ℝ) : ℂ) * Complex.I) * toC4 x k)) i := by
    rw [← ofC4_toC4 ((jMat8 a).1 *ᵥ (rot8Mat (s • a) *ᵥ x)), jMat8_val, toC4_jMat8Raw_mulVec, toC4_rot8Mat_mulVec]; rfl
  refine hasDerivAt_pi.mpr fun i => ?_; simp_rw [hval, hdval]
  fin_cases i
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hC 0)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hC 0)
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hC 1)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hC 1)
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hC 2)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hC 2)
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hC 3)
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hC 3)

/-- **Exact Torus Exponential Formula:** `f4Exp (f4OfCartan ψ) t = f4TorusSO8 (t • ψ)`. -/
theorem f4Exp_ofCartan (ψ : Fin 4 → ℝ) (t : ℝ) : f4Exp (f4OfCartan ψ) t = f4TorusSO8 (t • ψ) := by
  have ha1 (r : ℝ) : f4Ang1 (f4SO8ToTorus (r • ψ)) = r • ψ := funext fun i => by fin_cases i <;> (simp [f4Ang1, f4SO8ToTorus]; try ring)
  have ha2 (r : ℝ) : f4Ang2 (f4SO8ToTorus (r • ψ)) = r • f4Ang2SO8 ψ := funext fun i => by fin_cases i <;> (simp [f4Ang2SO8, f4Ang2, f4SO8ToTorus]; ring)
  have ha3 (r : ℝ) : f4Ang3 (f4SO8ToTorus (r • ψ)) = r • f4Ang3SO8 ψ := funext fun i => by fin_cases i <;> (simp [f4Ang3SO8, f4Ang3, f4SO8ToTorus]; ring)
  have hTblk (r : ℝ) : (f4TorusSO8 (r • ψ)).1.1 = blockAlbertMat 1 (rot8Mat (r • ψ)) (rot8Mat (r • f4Ang2SO8 ψ)) (rot8Mat (r • f4Ang3SO8 ψ)) := by
    change blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus (r • ψ)))) (rot8Mat (f4Ang2 (f4SO8ToTorus (r • ψ)))) (rot8Mat (f4Ang3 (f4SO8ToTorus (r • ψ)))) = _; rw [ha1, ha2, ha3]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
  change f4ExpMat (f4OfCartan ψ) t *ᵥ Pi.single j 1 = (f4TorusSO8 (t • ψ)).1.1 *ᵥ Pi.single j 1; rw [f4ExpMat_mulVec]
  let u : Vec27R := Pi.single j 1
  let W : ℝ → Vec27R := fun s => (f4TorusSO8 (s • ψ)).1.1 *ᵥ u
  have hW (s : ℝ) : HasDerivAt W ((f4OfCartan ψ).1 *ᵥ W s) s := by
    refine hasDerivAt_pi.mpr fun idx => ?_
    have hcomp (r : ℝ) : W r idx = match albertEquiv.symm idx with
        | Sum.inl k => (toAlbert u).1 k | Sum.inr (Sum.inl i) => (rot8Mat (r • ψ) *ᵥ (toAlbert u).2.1) i
        | Sum.inr (Sum.inr (Sum.inl i)) => (rot8Mat (r • f4Ang2SO8 ψ) *ᵥ (toAlbert u).2.2.1) i
        | Sum.inr (Sum.inr (Sum.inr i)) => (rot8Mat (r • f4Ang3SO8 ψ) *ᵥ (toAlbert u).2.2.2) i := by
      rw [← congrFun (ofAlbert_toAlbert (W r)) idx]; dsimp only [ofAlbert, W]; rw [hTblk r, toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec]; cases albertEquiv.symm idx <;> rfl
    have hd : ((f4OfCartan ψ).1 *ᵥ W s) idx = match albertEquiv.symm idx with
        | Sum.inl _ => 0 | Sum.inr (Sum.inl i) => ((jMat8 ψ).1 *ᵥ (rot8Mat (s • ψ) *ᵥ (toAlbert u).2.1)) i
        | Sum.inr (Sum.inr (Sum.inl i)) => ((jMat8 (f4Ang2SO8 ψ)).1 *ᵥ (rot8Mat (s • f4Ang2SO8 ψ) *ᵥ (toAlbert u).2.2.1)) i
        | Sum.inr (Sum.inr (Sum.inr i)) => ((jMat8 (f4Ang3SO8 ψ)).1 *ᵥ (rot8Mat (s • f4Ang3SO8 ψ) *ᵥ (toAlbert u).2.2.2)) i := by
      rw [← congrFun (ofAlbert_toAlbert ((f4OfCartan ψ).1 *ᵥ W s)) idx]; dsimp only [ofAlbert, W]; rw [f4OfCartan_val, hTblk s, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, Matrix.zero_mulVec]; cases albertEquiv.symm idx <;> rfl
    simp_rw [hcomp, hd]
    cases albertEquiv.symm idx with
    | inl k => exact hasDerivAt_const s _
    | inr r => cases r with
      | inl i => exact hasDerivAt_pi.mp (hasDerivAt_rot8Mat_mulVec ψ (toAlbert u).2.1 s) i
      | inr r2 => cases r2 with
        | inl i => exact hasDerivAt_pi.mp (hasDerivAt_rot8Mat_mulVec (f4Ang2SO8 ψ) (toAlbert u).2.2.1 s) i
        | inr i => exact hasDerivAt_pi.mp (hasDerivAt_rot8Mat_mulVec (f4Ang3SO8 ψ) (toAlbert u).2.2.2 s) i
  have h := (ode_f4ExpCLM_eq hW t).symm
  simp only [W, zero_smul, f4TorusSO8_zero, OneMemClass.coe_one, Matrix.one_mulVec] at h; exact h

theorem f4Exp_ofCartan_one (ψ : Fin 4 → ℝ) : f4Exp (f4OfCartan ψ) 1 = f4TorusSO8 ψ := by simpa using f4Exp_ofCartan ψ 1

/-- **Full Realization of all `1152` Weyl Elements on the Cartan Subalgebra `f4OfCartan`:** -/
theorem compactF4_realizes_all_weyl_cartan (w : F4Weyl) :
    ∃ n : CompactF4, ∀ ψ : Fin 4 → ℝ, f4AdAct n (f4OfCartan ψ) = f4OfCartan ((f4WeylMat w).1 *ᵥ ψ) := by
  obtain ⟨n, hn⟩ := compactF4_realizes_all_weyl w
  refine ⟨n, fun ψ => Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_⟩
  let u : Vec27R := Pi.single j 1
  have heq : (fun t : ℝ => f4ExpCLM (f4AdAct n (f4OfCartan ψ)) t u) = fun t : ℝ => f4ExpCLM (f4OfCartan ((f4WeylMat w).1 *ᵥ ψ)) t u := funext fun t => by
    have h1 := congrArg (fun g : CompactF4 => g.1.1 *ᵥ u) (by rw [← f4Exp_conj, f4Exp_ofCartan, hn (t • ψ), Matrix.mulVec_smul, ← f4Exp_ofCartan] :
      f4Exp (f4AdAct n (f4OfCartan ψ)) t = f4Exp (f4OfCartan ((f4WeylMat w).1 *ᵥ ψ)) t)
    simpa only [f4Exp, f4ExpMat_mulVec] using h1
  have hd1 := hasDerivAt_f4ExpCLM_apply (f4AdAct n (f4OfCartan ψ)) u 0
  have hd2 := hasDerivAt_f4ExpCLM_apply (f4OfCartan ((f4WeylMat w).1 *ᵥ ψ)) u 0
  rw [heq] at hd1; have hu := hd1.unique hd2; simpa only [f4ExpCLM_zero, one_apply_eq_self] using hu

/-! ### 3. Orthonormal `ℝ⁵²` Identification `f4ToVec52` and `f4AdO52 : CompactF4 →* O(52)` -/

def f4Idx52 : UpperPair8 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)) ≃ Fin 52 :=
  Fintype.equivFinOfCardEq <| by simp only [Fintype.card_sum, card_upperPair8, Fintype.card_fin]

def f4ParamToVec52 : F4ParamR ≃ₗ[ℝ] Vec52R where
  toFun p idx := match f4Idx52.symm idx with
    | Sum.inl q => p.1.1 q.1.1 q.1.2
    | Sum.inr (Sum.inl i) => Real.sqrt 2 * p.2.1 i
    | Sum.inr (Sum.inr (Sum.inl i)) => Real.sqrt 2 * p.2.2.1 i
    | Sum.inr (Sum.inr (Sum.inr i)) => Real.sqrt 2 * p.2.2.2 i
  map_add' p q := funext fun idx => by cases he : f4Idx52.symm idx with | inl _ => simp [he] | inr r => cases r with | inl _ => simp [he, mul_add] | inr r2 => cases r2 <;> simp [he, mul_add]
  map_smul' c p := funext fun idx => by cases he : f4Idx52.symm idx with | inl _ => simp [he] | inr r => cases r with | inl _ => simp [he]; ring | inr r2 => cases r2 <;> (simp [he]; ring)
  invFun v := (so8ToUpper.symm (fun q => v (f4Idx52 (Sum.inl q))),
    fun i => (Real.sqrt 2)⁻¹ * v (f4Idx52 (Sum.inr (Sum.inl i))),
    fun i => (Real.sqrt 2)⁻¹ * v (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))),
    fun i => (Real.sqrt 2)⁻¹ * v (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))))
  left_inv p := by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rcases p with ⟨A, u₁, u₂, u₃⟩; dsimp only
    exact Prod.ext (by simp only [Equiv.symm_apply_apply]; exact so8ToUpper.symm_apply_apply A) (Prod.ext (funext fun i => by simp [h2]) (Prod.ext (funext fun i => by simp [h2]) (funext fun i => by simp [h2])))
  right_inv v := funext fun idx => by
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    have h := congrArg v (f4Idx52.apply_symm_apply idx); dsimp only
    cases he : f4Idx52.symm idx with
    | inl q => rw [he] at h; exact (congrFun (so8ToUpper.apply_symm_apply fun r => v (f4Idx52 (Sum.inl r))) q).trans h
    | inr r => cases r with
      | inl i => rw [he] at h; simp [h2, h]
      | inr r2 => cases r2 with | inl i => rw [he] at h; simp [h2, h] | inr i => rw [he] at h; simp [h2, h]

/-- Orthonormal linear equivalence `f4ToVec52 : F4LieAlg ≃ₗ[ℝ] ℝ⁵²` (`⟨v, w⟩ = -(1/6) Tr₂₇(X * Y)`). -/
def f4ToVec52 : F4LieAlg ≃ₗ[ℝ] Vec52R := f4ParamEquiv.symm.trans f4ParamToVec52

lemma f4ToVec52_param (p : F4ParamR) : f4ToVec52 (f4ParamMap p) = f4ParamToVec52 p := by
  rw [← f4ParamEquiv_apply]; simp [f4ToVec52]

lemma two_mul_sum_upperPair8 {f : Fin 8 → Fin 8 → ℝ} (hsym : ∀ i j, f j i = f i j) :
    2 * ∑ q : UpperPair8, f q.1.1 q.1.2 = (∑ i : Fin 8, ∑ j : Fin 8, f i j) - ∑ i : Fin 8, f i i := by
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hdisj2 : Disjoint ((Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1))
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 = p.2) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 => by simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; rcases hp1 with h | h <;> exact ne_of_lt h (by simp [hp2])
  have hunion : (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) ∪ (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.2 < p.1) ∪
      (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 = p.2) = Finset.univ := by
    ext ⟨i, j⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h; exact Or.inl (Or.inl h); exact Or.inr h; exact Or.inl (Or.inr h)
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 = p.2), f p.1 p.2 = ∑ i : Fin 8, f i i :=
    Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
      (fun i _ => ⟨(i, i), by simp, rfl⟩) (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; rw [hp])
  have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.2 < p.1), f p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2), f p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun a _ b _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩) (fun p _ => (hsym p.1 p.2).symm)
  have hsub : ∑ p ∈ Finset.univ.filter (fun p : Fin 8 × Fin 8 => p.1 < p.2), f p.1 p.2 = ∑ q : UpperPair8, f q.1.1 q.1.2 :=
    (Finset.sum_subtype (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) (p := fun p : Fin 8 × Fin 8 => p.1 < p.2) (fun _ => by simp) (fun p => f p.1 p.2)).symm
  have hall : (∑ i : Fin 8, ∑ j : Fin 8, f i j) = ∑ p : Fin 8 × Fin 8, f p.1 p.2 := (Fintype.sum_prod_type (fun p : Fin 8 × Fin 8 => f p.1 p.2)).symm
  rw [hall]; conv_rhs => rw [← hunion]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj, hdiag, hswap, hsub]; ring

lemma so8_trace_mul_eq_neg_two_sum (A B : SO8R) :
    (A.1 * B.1).trace = -2 * ∑ q : UpperPair8, A.1 q.1.1 q.1.2 * B.1 q.1.1 q.1.2 := by
  have hanti (C : SO8R) (i j : Fin 8) : C.1 j i = -C.1 i j := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun M : Mat8R => M i j) ((LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp C.2)
  have hdiag (C : SO8R) (i : Fin 8) : C.1 i i = 0 := by linarith [hanti C i i]
  have htr : (A.1 * B.1).trace = -∑ i : Fin 8, ∑ j : Fin 8, A.1 i j * B.1 i j := by
    rw [Matrix.trace, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [hanti B i j]; ring
  have h2 := two_mul_sum_upperPair8 (f := fun i j => A.1 i j * B.1 i j) (fun i j => by rw [hanti A i j, hanti B i j]; ring)
  simp only [hdiag A, zero_mul, Finset.sum_const_zero, sub_zero] at h2; linarith

/-- **Exact Euclidean Isometry:** `⟨f4ToVec52 X, f4ToVec52 Y⟩ = -(1 / 6) * Tr₂₇(X * Y)`. -/
theorem dotProduct_f4ToVec52 (X Y : F4LieAlg) :
    dotProduct (f4ToVec52 X) (f4ToVec52 Y) = -(1 / 6 : ℝ) * (X.1 * Y.1).trace := by
  obtain ⟨⟨A, u₁, u₂, u₃⟩, rfl⟩ := f4ParamEquiv.surjective X
  obtain ⟨⟨B, v₁, v₂, v₃⟩, rfl⟩ := f4ParamEquiv.surjective Y
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [f4ParamEquiv_apply, f4ParamEquiv_apply, f4ToVec52_param, f4ToVec52_param, f4LieAlg_trace_mul, so8_trace_mul_eq_neg_two_sum]
  unfold dotProduct; rw [← Equiv.sum_comp f4Idx52]; simp only [Fintype.sum_sum_type, f4ParamToVec52, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  have hs (u v : OctR) : ∑ i : Fin 8, Real.sqrt 2 * u i * (Real.sqrt 2 * v i) = 2 * ∑ i : Fin 8, u i * v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by calc Real.sqrt 2 * u i * (Real.sqrt 2 * v i) = (Real.sqrt 2 * Real.sqrt 2) * (u i * v i) := by ring
      _ = 2 * (u i * v i) := by rw [h2]
  rw [hs u₁ v₁, hs u₂ v₂, hs u₃ v₃]; ring

lemma jMat8_trace_mul (a b : Fin 4 → ℝ) : ((jMat8 a).1 * (jMat8 b).1).trace = -2 * dotProduct a b := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, jMat8, jMat8Raw, ofC4, toC4, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four]; ring

theorem dotProduct_f4ToVec52_cartan (ψ₁ ψ₂ : Fin 4 → ℝ) :
    dotProduct (f4ToVec52 (f4OfCartan ψ₁)) (f4ToVec52 (f4OfCartan ψ₂)) = dotProduct ψ₁ ψ₂ := by
  rw [dotProduct_f4ToVec52, f4OfCartan, f4OfCartan, ← f4ParamMap_d0, ← f4ParamMap_d0, f4LieAlg_trace_mul, jMat8_trace_mul]; simp; ring

/-- Concrete `ℝ⁵²` Lie bracket `f4Bracket52` and `CompactF4 →* O(52)` adjoint representation. -/
def f4Bracket52 (x y : Vec52R) : Vec52R := f4ToVec52 (f4Bracket (f4ToVec52.symm x) (f4ToVec52.symm y))
lemma f4Bracket52_add_right (x y₁ y₂ : Vec52R) : f4Bracket52 x (y₁ + y₂) = f4Bracket52 x y₁ + f4Bracket52 x y₂ := by
  rw [f4Bracket52, f4Bracket52, f4Bracket52, ← map_add (f := f4ToVec52), map_add]; congr 1; apply Subtype.ext
  change _ * (_ + _) - (_ + _) * _ = _ * _ - _ * _ + (_ * _ - _ * _); rw [Matrix.mul_add, Matrix.add_mul]; abel
lemma f4Bracket52_smul_right (c : ℝ) (x y : Vec52R) : f4Bracket52 x (c • y) = c • f4Bracket52 x y := by
  rw [f4Bracket52, f4Bracket52, ← map_smul (f := f4ToVec52), map_smul]; congr 1; apply Subtype.ext
  change _ * (c • _) - (c • _) * _ = c • (_ * _ - _ * _); simp [smul_sub]
lemma f4Bracket52_skew (x y : Vec52R) : f4Bracket52 x y = -f4Bracket52 y x := by
  rw [f4Bracket52, f4Bracket52, ← map_neg (f := f4ToVec52)]; congr 1; apply Subtype.ext; change _ * _ - _ * _ = -(_ * _ - _ * _); abel
lemma f4Bracket52_jacobi (x y z : Vec52R) : f4Bracket52 x (f4Bracket52 y z) + f4Bracket52 y (f4Bracket52 z x) + f4Bracket52 z (f4Bracket52 x y) = 0 := by
  simp only [f4Bracket52, LinearEquiv.symm_apply_apply]; rw [← map_add, ← map_add, show (0 : Vec52R) = f4ToVec52 0 from (map_zero _).symm]; congr 1; apply Subtype.ext
  change _ * (_ * _ - _ * _) - (_ * _ - _ * _) * _ + (_ * (_ * _ - _ * _) - (_ * _ - _ * _) * _) + (_ * (_ * _ - _ * _) - (_ * _ - _ * _) * _) = 0
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
lemma dotProduct_f4Bracket52_skew (x y z : Vec52R) : dotProduct (f4Bracket52 x y) z = -dotProduct y (f4Bracket52 x z) := by
  have hy := f4ToVec52.apply_symm_apply y; have hz := f4ToVec52.apply_symm_apply z
  conv_lhs => rw [← hz]
  conv_rhs => rw [← hy]
  rw [f4Bracket52, f4Bracket52, dotProduct_f4ToVec52, dotProduct_f4ToVec52]
  let A := (f4ToVec52.symm x).1; let B := (f4ToVec52.symm y).1; let C := (f4ToVec52.symm z).1
  change -(1 / 6 : ℝ) * ((A * B - B * A) * C).trace = -(-(1 / 6 : ℝ) * (B * (A * C - C * A)).trace)
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_cycle A B C, Matrix.trace_mul_cycle C A B, Matrix.mul_assoc B A C, Matrix.mul_assoc B C A]; ring

def f4AdO52Mat (g : CompactF4) : Mat52R := Matrix.of fun i j => f4ToVec52 (f4AdAct g (f4ToVec52.symm (Pi.single j 1))) i
lemma f4AdO52Mat_mulVec (g : CompactF4) (v : Vec52R) : f4AdO52Mat g *ᵥ v = f4ToVec52 (f4AdAct g (f4ToVec52.symm v)) := by
  have hv : v = ∑ j : Fin 52, v j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  let L : Vec52R →ₗ[ℝ] Vec52R := ⟨⟨fun w => f4ToVec52 (f4AdAct g (f4ToVec52.symm w)), fun a b => by simp [map_add, f4AdAct_add]⟩, fun c a => by simp [map_smul, f4AdAct_smul]⟩
  change _ = L v; conv_rhs => rw [hv, map_sum]; simp only [map_smul]
  funext i; simp [f4AdO52Mat, L, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

def f4AdO52 : CompactF4 →* Matrix.orthogonalGroup (Fin 52) ℝ where
  toFun g := ⟨f4AdO52Mat g, by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    have hdot (u v : Vec52R) : dotProduct (f4AdO52Mat g *ᵥ u) (f4AdO52Mat g *ᵥ v) = dotProduct u v := by
      rw [f4AdO52Mat_mulVec, f4AdO52Mat_mulVec, dotProduct_f4ToVec52, trace_f4AdAct_mul, ← dotProduct_f4ToVec52, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h := hdot (Pi.single j 1) (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm⟩
  map_one' := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change f4AdO52Mat 1 *ᵥ Pi.single j 1 = (1 : Mat52R) *ᵥ Pi.single j 1; rw [f4AdO52Mat_mulVec, f4AdAct_one, LinearEquiv.apply_symm_apply, Matrix.one_mulVec]
  map_mul' g h := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change f4AdO52Mat (g * h) *ᵥ Pi.single j 1 = (f4AdO52Mat g * f4AdO52Mat h) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, f4AdO52Mat_mulVec, f4AdO52Mat_mulVec, f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply, f4AdAct_mul]

lemma isCompact_f4AdO52_range : IsCompact (f4AdO52.range : Set (Matrix.orthogonalGroup (Fin 52) ℝ)) := by
  have hcont : Continuous f4AdO52 := by
    refine continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_)
    have hlin : Continuous (fun D : Mat27R => -(1 / 6 : ℝ) * (D * (f4ToVec52.symm (Pi.single i 1)).1).trace) := by
      change Continuous fun D : Mat27R => -(1 / 6 : ℝ) * ∑ a : Fin 27, ∑ b : Fin 27, D a b * (f4ToVec52.symm (Pi.single i 1)).1 b a
      exact continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        Continuous.mul (f := fun D : Mat27R => D a b) ((continuous_apply b).comp (continuous_apply a)) continuous_const)
    change Continuous fun g : CompactF4 => f4AdO52Mat g i j
    have heq : (fun g : CompactF4 => f4AdO52Mat g i j) =
        fun g => -(1 / 6 : ℝ) * ((g.1.1 * (f4ToVec52.symm (Pi.single j 1)).1 * g.1.1ᵀ) * (f4ToVec52.symm (Pi.single i 1)).1).trace := funext fun g => by
      have h := dotProduct_f4ToVec52 (f4AdAct g (f4ToVec52.symm (Pi.single j 1))) (f4ToVec52.symm (Pi.single i 1))
      rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h; exact h
    rw [heq]
    have hg : Continuous (fun g : CompactF4 => g.1.1) := (continuous_subtype_val : Continuous fun x : Matrix.orthogonalGroup (Fin 27) ℝ => x.1).comp continuous_subtype_val
    have hgt : Continuous (fun g : CompactF4 => g.1.1ᵀ) := continuous_pi fun a => continuous_pi fun b => (continuous_apply a).comp ((continuous_apply b).comp hg)
    exact hlin.comp ((hg.matrix_mul continuous_const).matrix_mul hgt)
  simpa [MonoidHom.coe_range] using isCompact_range hcont

lemma f4AdO52_f4Exp_eq (z : Vec52R) (t : ℝ) (v : Vec52R) :
    (f4AdO52 (f4Exp (f4ToVec52.symm z) t)).1 *ᵥ v =
      NormedSpace.exp (t • adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right z) v := by
  let Z : F4LieAlg := f4ToVec52.symm z; let V : F4LieAlg := f4ToVec52.symm v
  let adZ : Vec52R →L[ℝ] Vec52R := adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right z
  let W : ℝ → Vec52R := fun s => (f4AdO52 (f4Exp Z s)).1 *ᵥ v
  have hinv (r : ℝ) : (f4ExpMat Z r)ᵀ = f4ExpMat Z (-r) := by
    have h := congrArg (fun g : CompactF4 => g.1.1) (inv_eq_of_mul_eq_one_right (by rw [← f4Exp_add, add_neg_cancel, f4Exp_zero] : f4Exp Z r * f4Exp Z (-r) = 1))
    change ((f4Exp Z r).1⁻¹).1 = f4ExpMat Z (-r) at h; rw [orth_inv_val] at h; exact h
  let M : ℝ → (Vec27R →L[ℝ] Vec27R) := fun r => f4ExpCLM Z r * mat27CLM V.1 * f4ExpCLM Z (-r)
  have hMapply (r : ℝ) (u : Vec27R) : M r u = (f4AdAct (f4Exp Z r) V).1 *ᵥ u := by
    change f4ExpCLM Z r (V.1 *ᵥ f4ExpCLM Z (-r) u) = (f4ExpMat Z r * V.1 * (f4ExpMat Z r)ᵀ) *ᵥ u
    rw [hinv r, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f4ExpMat_mulVec, f4ExpMat_mulVec]
  have hM (s : ℝ) : HasDerivAt M (mat27CLM Z.1 * M s - M s * mat27CLM Z.1) s :=
    (((hasDerivAt_f4ExpCLM Z s).mul_const (mat27CLM V.1)).mul (hasDerivAt_f4ExpCLM_neg Z s)).congr_deriv (by ext u; simp [M, sub_eq_add_neg, map_neg])
  have hW (s : ℝ) : HasDerivAt W (adZ (W s)) s := hasDerivAt_pi.mpr fun i => by
    let E : F4LieAlg := f4ToVec52.symm (Pi.single i 1)
    have hWi : (fun r => W r i) = fun r => -(1 / 6 : ℝ) * ∑ a : Fin 27, (M r (E.1 *ᵥ Pi.single a 1)) a := funext fun r => by
      change (f4AdO52Mat (f4Exp Z r) *ᵥ v) i = _; rw [f4AdO52Mat_mulVec]
      have h := dotProduct_f4ToVec52 (f4AdAct (f4Exp Z r) V) E; rw [LinearEquiv.apply_symm_apply, dotProduct_single, mul_one] at h; rw [h]; congr 1
      change ∑ a : Fin 27, ((f4AdAct (f4Exp Z r) V).1 * E.1) a a = _
      exact Finset.sum_congr rfl fun a _ => by rw [hMapply r, Matrix.mulVec_mulVec]; simp [Matrix.mulVec_single]
    rw [hWi]
    have hterm (a : Fin 27) : HasDerivAt (fun r => (M r (E.1 *ᵥ Pi.single a 1)) a) (((f4Bracket Z (f4AdAct (f4Exp Z s) V)).1 * E.1) a a) s := by
      refine (hasDerivAt_pi.mp ((ContinuousLinearMap.apply ℝ Vec27R (E.1 *ᵥ Pi.single a 1)).hasFDerivAt.comp_hasDerivAt s (hM s)) a).congr_deriv ?_
      change (Z.1 *ᵥ M s (E.1 *ᵥ Pi.single a 1) - M s (Z.1 *ᵥ (E.1 *ᵥ Pi.single a 1))) a = _
      rw [hMapply s, hMapply s, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, ← Matrix.sub_mul]
      change (((f4Bracket Z (f4AdAct (f4Exp Z s) V)).1 * E.1) *ᵥ Pi.single a 1) a = _; simp [Matrix.mulVec_single]
    refine ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hterm a).const_mul (-(1 / 6 : ℝ))).congr_deriv ?_
    change -(1 / 6 : ℝ) * ((f4Bracket Z (f4AdAct (f4Exp Z s) V)).1 * E.1).trace = f4Bracket52 z (W s) i
    rw [← dotProduct_f4ToVec52, show f4ToVec52 E = Pi.single i 1 from f4ToVec52.apply_symm_apply _, dotProduct_single, mul_one]
    have hWs : f4ToVec52.symm (W s) = f4AdAct (f4Exp Z s) V := by
      change f4ToVec52.symm (f4AdO52Mat (f4Exp Z s) *ᵥ v) = _; rw [f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply]
    simp [f4Bracket52, Z, hWs]
  let G : ℝ → Vec52R := fun s => NormedSpace.exp ((-s) • adZ) (W s)
  have hG (s : ℝ) : HasDerivAt G 0 s := by
    have hc : NormedSpace.exp ((-s) • adZ) * adZ = adZ * NormedSpace.exp ((-s) • adZ) := (((Commute.refl adZ).smul_left (-s)).exp_left).eq
    have hneg : HasDerivAt (fun r => NormedSpace.exp ((-r) • adZ)) (-(NormedSpace.exp ((-s) • adZ) * adZ)) s :=
      ((hasDerivAt_exp_smul_const' adZ (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← hc, neg_one_smul])
    exact (hneg.clm_apply (hW s)).congr_deriv (by change -(NormedSpace.exp ((-s) • adZ) (adZ (W s))) + NormedSpace.exp ((-s) • adZ) (adZ (W s)) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  rw [show G 0 = v by simp [G, W, f4Exp_zero, map_one, zero_smul, NormedSpace.exp_zero]] at hconst
  have h1 := congrArg (fun w : Vec52R => (NormedSpace.exp (t • adZ) : Vec52R →L[ℝ] Vec52R) w) hconst
  have hadd : (NormedSpace.exp (t • adZ) : Vec52R →L[ℝ] Vec52R) * NormedSpace.exp ((-t) • adZ) = 1 := by
    rw [← clm_exp_smul_add adZ t (-t), add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [show (NormedSpace.exp (t • adZ) : Vec52R →L[ℝ] Vec52R) (G t) = W t by
    change ((NormedSpace.exp (t • adZ) : Vec52R →L[ℝ] Vec52R) * NormedSpace.exp ((-t) • adZ)) (W t) = W t; rw [hadd]; rfl] at h1
  exact h1

/-! ### 4. Exact `so(8)`-Triality & Cartan Adjoint Action and `52 × 52` Adjoint Matrix -/

lemma f4Bracket_d0_d0 (A B : SO8R) : f4Bracket (f4D0 A) (f4D0 B) = f4D0 ⁅A, B⁆ := by
  have htri : tauLR ⁅A, B⁆ = ⁅tauLR A, tauLR B⁆ ∧ tauRR ⁅A, B⁆ = ⁅tauRR A, tauRR B⁆ :=
    triality_eq_of_conj_R ⁅A, B⁆ ⁅tauLR A, tauLR B⁆ ⁅tauRR A, tauRR B⁆ fun b c => by
      change (A.1 * B.1 - B.1 * A.1) *ᵥ octConjR (octMulR b c) =
        octConjR (octMulR (((tauLR A).1 * (tauLR B).1 - (tauLR B).1 * (tauLR A).1) *ᵥ b) c) +
        octConjR (octMulR b (((tauRR A).1 * (tauRR B).1 - (tauRR B).1 * (tauRR A).1) *ᵥ c))
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      simp only [triality_conj_eq_R, Matrix.mulVec_add, sub_eq_add_neg, octMulR_add_left, octMulR_add_right, octMulR_neg_left, octMulR_neg_right, octConjR_add, octConjR_neg]; abel
  apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j; apply albert_ext
  change toAlbert ((blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1 * blockAlbertMat 0 B.1 (tauLR B).1 (tauRR B).1 -
    blockAlbertMat 0 B.1 (tauLR B).1 (tauRR B).1 * blockAlbertMat 0 A.1 (tauLR A).1 (tauRR A).1) *ᵥ Pi.single j 1) =
    toAlbert (blockAlbertMat 0 ⁅A, B⁆.1 (tauLR ⁅A, B⁆).1 (tauRR ⁅A, B⁆).1 *ᵥ Pi.single j 1)
  rw [blockAlbertMat_mul, blockAlbertMat_mul, Matrix.sub_mulVec, sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, htri.1, htri.2]
  simp only [mul_zero, Matrix.zero_mulVec, neg_zero, add_zero]
  exact Prod.ext rfl (Prod.ext (by change _ + -_ = (A.1 * B.1 - B.1 * A.1) *ᵥ _; rw [Matrix.sub_mulVec, sub_eq_add_neg])
    (Prod.ext (by change _ + -_ = ((tauLR A).1 * (tauLR B).1 - (tauLR B).1 * (tauLR A).1) *ᵥ _; rw [Matrix.sub_mulVec, sub_eq_add_neg])
      (by change _ + -_ = ((tauRR A).1 * (tauRR B).1 - (tauRR B).1 * (tauRR A).1) *ᵥ _; rw [Matrix.sub_mulVec, sub_eq_add_neg])))

lemma f4Bracket_d0_d1 (A : SO8R) (u : OctR) : f4Bracket (f4D0 A) (f4D1 u) = f4D1 (A.1 *ᵥ u) := by
  let Z : F4LieAlg := f4Bracket (f4D0 A) (f4D1 u) - f4D1 (A.1 *ᵥ u)
  obtain ⟨⟨B, w₁, w₂, w₃⟩, hZ⟩ := f4ParamEquiv.surjective Z
  have hEk (k : Fin 3) : Z.1 *ᵥ albertE k = 0 := albert_ext <| by
    change toAlbert (((f4D0 A).1 * (f4D1 u).1 - (f4D1 u).1 * (f4D0 A).1 - (f4D1 (A.1 *ᵥ u)).1) *ᵥ albertE k) = toAlbert 0
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f4D0_val, f4D1_mulVec, f4D1_mulVec, f4D1_mulVec]
    fin_cases k <;> simp [sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_blockAlbertMat_mulVec, f4D1Act, albertE, Matrix.mulVec_neg]
  have hw1 : w₁ = 0 := by have h := congrArg (fun X : F4LieAlg => (toAlbert (X.1 *ᵥ albertE 1)).2.1) hZ; rw [hEk 1] at h; simpa [f4ParamEquiv_apply, f4ParamMap, Matrix.add_mulVec, toAlbert_add, f4D0_val, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE] using h
  have hw2 : w₂ = 0 := by have h := congrArg (fun X : F4LieAlg => (toAlbert (X.1 *ᵥ albertE 2)).2.2.1) hZ; rw [hEk 2] at h; simpa [f4ParamEquiv_apply, f4ParamMap, Matrix.add_mulVec, toAlbert_add, f4D0_val, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE] using h
  have hw3 : w₃ = 0 := by have h := congrArg (fun X : F4LieAlg => (toAlbert (X.1 *ᵥ albertE 0)).2.2.2) hZ; rw [hEk 0] at h; simpa [f4ParamEquiv_apply, f4ParamMap, Matrix.add_mulVec, toAlbert_add, f4D0_val, toAlbert_blockAlbertMat_mulVec, f4D1_mulVec, f4D1Act, f4D2_mulVec, f4D3_mulVec, albertE] using h
  subst hw1 hw2 hw3
  have hB : B = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    have h := congrArg (fun X : F4LieAlg => (toAlbert (X.1 *ᵥ albertOff1 (Pi.single j 1))).2.1) hZ
    have hL : (toAlbert (Z.1 *ᵥ albertOff1 (Pi.single j 1))).2.1 = 0 := by
      change (toAlbert (((f4D0 A).1 * (f4D1 u).1 - (f4D1 u).1 * (f4D0 A).1 - (f4D1 (A.1 *ᵥ u)).1) *ᵥ albertOff1 (Pi.single j 1))).2.1 = 0
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f4D0_val, f4D1_mulVec, f4D1_mulVec, f4D1_mulVec]
      simp [sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_blockAlbertMat_mulVec, f4D1Act, albertOff1]
    rw [hL, f4ParamEquiv_apply, f4ParamMap_d0, f4D0_val, toAlbert_blockAlbertMat_mulVec] at h
    change B.1 *ᵥ Pi.single j 1 = (0 : Mat8R) *ᵥ Pi.single j 1; rw [Matrix.zero_mulVec]
    simpa only [albertOff1, toAlbert_ofAlbert] using h
  subst hB; exact sub_eq_zero.mp (show Z = 0 by rw [← hZ, f4ParamEquiv_apply]; simp [f4ParamMap])

private lemma f4AdAct_s3Rho_d0 (A : SO8R) : f4AdAct s3Rho (f4D0 A) = f4D0 (tauRR A) :=
  Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert ((s3Rho.1.1 * (f4D0 A).1 * s3Rho.1.1ᵀ) *ᵥ Pi.single j 1) = toAlbert ((f4D0 (tauRR A)).1 *ᵥ Pi.single j 1)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, s3Rho_act, f4D0_val, f4D0_val, toAlbert_blockAlbertMat_mulVec, toAlbert_blockAlbertMat_mulVec, s3Rho_t_act, (tauLR_tauRR A).1, (tauLR_tauRR A).2]
    simp [Matrix.zero_mulVec]

lemma f4Bracket_d0_d2 (A : SO8R) (u : OctR) : f4Bracket (f4D0 A) (f4D2 u) = f4D2 ((tauLR A).1 *ᵥ u) := by
  have h := congrArg (f4AdAct s3Rho) (f4Bracket_d0_d1 (tauLR A) u)
  rw [f4AdAct_bracket, f4AdAct_s3Rho_d0, (tauLR_tauLR A).2] at h; exact h

lemma f4Bracket_d0_d3 (A : SO8R) (u : OctR) : f4Bracket (f4D0 A) (f4D3 u) = f4D3 ((tauRR A).1 *ᵥ u) := by
  have h := congrArg (f4AdAct s3Rho) (f4Bracket_d0_d2 (tauLR A) u)
  rw [f4AdAct_bracket, f4AdAct_s3Rho_d0, (tauLR_tauLR A).2, (tauLR_tauLR A).1] at h; exact h

lemma f4Bracket_cartan (ψ : Fin 4 → ℝ) (A : SO8R) (u₁ u₂ u₃ : OctR) :
    f4Bracket (f4OfCartan ψ) (f4ParamMap (A, u₁, u₂, u₃)) =
      f4ParamMap (⁅jMat8 ψ, A⁆, (jMat8 ψ).1 *ᵥ u₁, (jMat8 (f4Ang2SO8 ψ)).1 *ᵥ u₂, (jMat8 (f4Ang3SO8 ψ)).1 *ᵥ u₃) := by
  have hadd (X Y Z : F4LieAlg) : f4Bracket X (Y + Z) = f4Bracket X Y + f4Bracket X Z := Subtype.ext <| by
    change X.1 * (Y.1 + Z.1) - (Y.1 + Z.1) * X.1 = (X.1 * Y.1 - Y.1 * X.1) + (X.1 * Z.1 - Z.1 * X.1); rw [Matrix.mul_add, Matrix.add_mul]; abel
  simp only [f4ParamMap, LinearMap.coe_mk, AddHom.coe_mk, f4OfCartan, hadd, f4Bracket_d0_d0, f4Bracket_d0_d1, f4Bracket_d0_d2, f4Bracket_d0_d3, (tauLR_jMat8 ψ).1, (tauLR_jMat8 ψ).2]

/-- Concrete `52 × 52` adjoint matrix `f4AdMat X` on `Vec52R`. -/
def f4AdMat (X : F4LieAlg) : Mat52R := Matrix.of fun i j => f4Bracket52 (f4ToVec52 X) (Pi.single j 1) i

lemma f4AdMat_mulVec (X : F4LieAlg) (v : Vec52R) : f4AdMat X *ᵥ v = f4Bracket52 (f4ToVec52 X) v := by
  have hv : v = ∑ j : Fin 52, v j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  let L : Vec52R →ₗ[ℝ] Vec52R := ⟨⟨f4Bracket52 (f4ToVec52 X), f4Bracket52_add_right _⟩, fun c a => f4Bracket52_smul_right c _ a⟩
  change _ = L v; conv_rhs => rw [hv, map_sum]; simp only [map_smul]
  funext i; simp [f4AdMat, L, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma f4AdMat_conj (g : CompactF4) (X : F4LieAlg) : f4AdMat (f4AdAct g X) = (f4AdO52 g).1 * f4AdMat X * (f4AdO52 g).1ᵀ :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [f4AdMat_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, f4AdMat_mulVec]
    have hgt (w : Vec52R) : (f4AdO52 g).1ᵀ *ᵥ w = f4ToVec52 (f4AdAct g⁻¹ (f4ToVec52.symm w)) := by
      rw [← (by rw [map_inv, orth_inv_val] : (f4AdO52 g⁻¹).1 = (f4AdO52 g).1ᵀ)]; exact f4AdO52Mat_mulVec g⁻¹ w
    change f4Bracket52 (f4ToVec52 (f4AdAct g X)) (Pi.single j 1) = f4AdO52Mat g *ᵥ f4Bracket52 (f4ToVec52 X) ((f4AdO52 g).1ᵀ *ᵥ Pi.single j 1)
    rw [f4AdO52Mat_mulVec, hgt, f4Bracket52, f4Bracket52, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, f4AdAct_bracket, ← f4AdAct_mul, mul_inv_cancel, f4AdAct_one]

end
end EverythingIsALie.CompactLie.F4Group
