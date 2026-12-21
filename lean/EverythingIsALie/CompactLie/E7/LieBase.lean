/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.FreudenthalTorus
import EverythingIsALie.CompactLie.E6.WeylAndGUT
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Foundational Compact `E₇` Lie Algebra `E7LieAlg ⊂ usp(56)`, `Ad`-Action, Bracket Closure, and `TriC` Identities

Foundational layer for the 133-dimensional compact exceptional Lie algebra `e₇^{comp} ⊂ usp(56)`:
1. Polarized Freudenthal cross product `albertCrossC`, quartic directional derivative
   `freudQuarticDeriv`, and exact chain rule `hasDerivAt_freudQuartic`.
2. `E7LieAlg : Submodule ℝ Mat56C` of skew-Hermitian `56 × 56` matrices preserving infinitesimally
   both `freudSymp` and `freudQuartic`, `CompactE7`-adjoint invariance `e7AdAct`, one-parameter
   exponential membership `e7ExpMat_mem_compactE7`, and Lie bracket closure `e7Bracket`.
3. Exact `TriC = M₃(ℂ)³` formulas for `dotProduct`, `vecConj`, and `albertSharpC`, plus the
   auxiliary Lie subalgebras `SU3Alg` and `E6LieAlg`.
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

/-! ### 1. Freudenthal Cross Product, Quartic Derivative, and Exact Chain Rule -/

/-- Polarized Freudenthal cross product `X × Y = (X + Y)♯ - X♯ - Y♯` on `J₃(𝕆)_ℂ`. -/
def albertCrossC (X Y : Vec27C) : Vec27C :=
  albertSharpC (X + Y) - albertSharpC X - albertSharpC Y

lemma albertCrossC_eq (X Y : Vec27C) :
    albertCrossC X Y = (2 : ℂ) • albertMulC X Y - albertTraceC X • Y - albertTraceC Y • X +
      (albertTraceC X * albertTraceC Y - dotProduct X Y) • albertOneC := by
  unfold albertCrossC albertSharpC
  rw [albertMulC_add_left, albertMulC_add_right, albertMulC_add_right, albertMulC_comm Y X,
    albertTraceC_add, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm Y X]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma albertCrossC_comm (X Y : Vec27C) : albertCrossC X Y = albertCrossC Y X := by
  simp only [albertCrossC, add_comm]; abel

lemma albertCrossC_add_right (X Y Z : Vec27C) :
    albertCrossC X (Y + Z) = albertCrossC X Y + albertCrossC X Z := by
  simp only [albertCrossC_eq, albertMulC_add_right, albertTraceC_add, dotProduct_add]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma albertCrossC_smul_right (c : ℂ) (X Y : Vec27C) :
    albertCrossC X (c • Y) = c • albertCrossC X Y := by
  simp only [albertCrossC_eq, albertMulC_smul_right, albertTraceC_smul, dotProduct_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma albertCrossC_zero_right (X : Vec27C) : albertCrossC X 0 = 0 := by
  simpa using albertCrossC_smul_right 0 X 0

lemma albertCrossC_self (X : Vec27C) : albertCrossC X X = (2 : ℂ) • albertSharpC X := by
  rw [albertCrossC, show X + X = (2 : ℂ) • X by ext i; simp; ring, albertSharpC_smul]
  ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma dotProduct_albertCrossC_symm (X Y Z : Vec27C) :
    dotProduct (albertCrossC X Y) Z = dotProduct X (albertCrossC Y Z) := by
  simp only [albertCrossC_eq, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, albert_traceC_assoc,
    show ∀ A : Vec27C, dotProduct albertOneC A = albertTraceC A from fun A => by rw [dotProduct_comm, albertTraceC_eq_dot],
    show ∀ A : Vec27C, dotProduct A albertOneC = albertTraceC A from fun A => (albertTraceC_eq_dot A).symm,
    dotProduct_comm X Z, dotProduct_comm Y Z, dotProduct_comm X Y]; ring

lemma dotProduct_albertSharpC_self (X : Vec27C) :
    dotProduct (albertSharpC X) X = 3 * albertDetC X := by
  rw [dotProduct_comm, ← albertTraceC_mul_eq_dot, albertMulC_albertSharpC, albertTraceC_smul,
    show albertTraceC albertOneC = 3 by simp [albertTraceC, albertOneC]; norm_num, mul_comm]

/-- Directional derivative `d/dt|_{t=0} freudQuartic (v + t • dv)` of the Freudenthal quartic. -/
def freudQuarticDeriv (v dv : Vec56C) : ℂ :=
  let p := toFreud56 v; let q := toFreud56 dv
  2 * (p.1 * p.2.2.2 - dotProduct p.2.1 p.2.2.1) *
    (q.1 * p.2.2.2 + p.1 * q.2.2.2 - dotProduct q.2.1 p.2.2.1 - dotProduct p.2.1 q.2.2.1) +
  4 * (q.1 * albertDetC p.2.1 + p.1 * dotProduct (albertSharpC p.2.1) q.2.1) +
  4 * (q.2.2.2 * albertDetC p.2.2.1 + p.2.2.2 * dotProduct (albertSharpC p.2.2.1) q.2.2.1) -
  4 * (dotProduct (albertCrossC p.2.1 q.2.1) (albertSharpC p.2.2.1) +
       dotProduct (albertSharpC p.2.1) (albertCrossC p.2.2.1 q.2.2.1))

lemma freudQuarticDeriv_add_right (v u w : Vec56C) :
    freudQuarticDeriv v (u + w) = freudQuarticDeriv v u + freudQuarticDeriv v w := by
  simp only [freudQuarticDeriv, toFreud56_add, add_dotProduct, dotProduct_add, albertCrossC_add_right]; ring

lemma freudQuarticDeriv_smul_right (v : Vec56C) (c : ℂ) (u : Vec56C) :
    freudQuarticDeriv v (c • u) = c * freudQuarticDeriv v u := by
  simp only [freudQuarticDeriv, toFreud56_smul, smul_dotProduct, dotProduct_smul, albertCrossC_smul_right, smul_eq_mul]; ring

lemma freudQuarticDeriv_zero_right (v : Vec56C) : freudQuarticDeriv v 0 = 0 := by
  simpa using freudQuarticDeriv_smul_right v 0 0

private lemma hasDerivAt_dotC {n : ℕ} {f g : ℝ → (Fin n → ℂ)} {df dg : Fin n → ℂ} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => dotProduct (f s) (g s)) (dotProduct df (g t) + dotProduct (f t) dg) t := by
  simpa [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_albertMulC {f g : ℝ → Vec27C} {df dg : Vec27C} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => albertMulC (f s) (g s)) (albertMulC df (g t) + albertMulC (f t) dg) t := by
  have hexp (u v : Vec27C) : albertMulC u v =
      ∑ i : Fin 27, ∑ j : Fin 27, (u i * v j) • albertMulC (Pi.single i 1) (Pi.single j 1) := by
    have hu : u = ∑ i : Fin 27, u i • Pi.single i (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
    have hv : v = ∑ j : Fin 27, v j • Pi.single j (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
    have hL : ∀ (s : Finset (Fin 27)) (a : Fin 27 → Vec27C) (b : Vec27C), albertMulC (∑ i ∈ s, a i) b = ∑ i ∈ s, albertMulC (a i) b := fun s a b =>
      Finset.induction_on s (by simpa using albertMulC_smul_left 0 0 b) fun x r hx ih => by rw [Finset.sum_insert hx, albertMulC_add_left, ih, Finset.sum_insert hx]
    have hR : ∀ (s : Finset (Fin 27)) (a : Vec27C) (b : Fin 27 → Vec27C), albertMulC a (∑ j ∈ s, b j) = ∑ j ∈ s, albertMulC a (b j) := fun s a b =>
      Finset.induction_on s (by simpa using albertMulC_smul_right 0 a 0) fun x r hx ih => by rw [Finset.sum_insert hx, albertMulC_add_right, ih, Finset.sum_insert hx]
    conv_lhs => rw [hu, hL]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [albertMulC_smul_left]; conv_lhs => rw [hv, hR]
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [albertMulC_smul_right, smul_smul]
  refine hasDerivAt_pi.mpr fun k => ?_
  rw [show (fun s => albertMulC (f s) (g s) k) =
      fun s => ∑ i : Fin 27, ∑ j : Fin 27, (f s i * g s j) * albertMulC (Pi.single i 1) (Pi.single j 1) k from
      funext fun s => by rw [hexp]; simp [Finset.sum_apply]]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg j)).mul_const (albertMulC (Pi.single i 1) (Pi.single j 1) k)).congr_deriv ?_
  rw [Pi.add_apply, hexp df (g t), hexp (f t) dg]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma hasDerivAt_albertTraceC {f : ℝ → Vec27C} {df : Vec27C} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => albertTraceC (f s)) (albertTraceC df) t := by
  simpa only [albertTraceC_eq_dot, dotProduct_zero, add_zero] using hasDerivAt_dotC hf (hasDerivAt_const t albertOneC)

lemma hasDerivAt_albertSharpC {f : ℝ → Vec27C} {df : Vec27C} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => albertSharpC (f s)) (albertCrossC (f t) df) t := by
  have h1 := hasDerivAt_albertMulC hf hf
  have h2 := (hasDerivAt_albertTraceC hf).smul hf
  have h3 := ((((hasDerivAt_albertTraceC hf).pow 2).sub (hasDerivAt_dotC hf hf)).const_mul ((1 : ℂ) / 2)).smul (hasDerivAt_const t albertOneC)
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [albertCrossC_eq, albertMulC_comm df (f t), dotProduct_comm df (f t)]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, smul_zero]; ring

lemma hasDerivAt_albertDetC {f : ℝ → Vec27C} {df : Vec27C} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s => albertDetC (f s)) (dotProduct (albertSharpC (f t)) df) t := by
  have htr := hasDerivAt_albertTraceC hf
  have hsq := hasDerivAt_albertTraceC (hasDerivAt_albertMulC hf hf)
  have hcb := hasDerivAt_albertTraceC (hasDerivAt_albertMulC hf (hasDerivAt_albertMulC hf hf))
  refine ((((htr.pow 3).sub ((htr.const_mul 3).mul hsq)).add (hcb.const_mul 2)).const_mul ((1 : ℂ) / 6)).congr_deriv ?_
  have hS (A B C : Vec27C) : albertTraceC (albertMulC A (albertMulC B C)) = dotProduct (albertMulC A B) C := by
    rw [albertTraceC_mul_eq_dot, ← albert_traceC_assoc]
  rw [albertSharpC, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    show dotProduct albertOneC df = albertTraceC df by rw [dotProduct_comm, albertTraceC_eq_dot],
    albertMulC_comm df (f t), albertMulC_add_right, albertTraceC_add, albertTraceC_add, albertTraceC_add,
    albertTraceC_mul_eq_dot (f t) (f t), albertTraceC_mul_eq_dot (f t) df,
    hS (f t) (f t) df, hS df (f t) (f t),
    albert_traceC_assoc df (f t) (f t), dotProduct_comm df (albertMulC (f t) (f t))]
  simp only [Nat.cast_ofNat, Nat.reduceSub]; ring

/-- **Exact Chain Rule for the Freudenthal Quartic `freudQuartic`.** -/
theorem hasDerivAt_freudQuartic {f : ℝ → Vec56C} {dv : Vec56C} {t : ℝ} (hf : HasDerivAt f dv t) :
    HasDerivAt (fun s => freudQuartic (f s)) (freudQuarticDeriv (f t) dv) t := by
  have hα : HasDerivAt (fun s => (toFreud56 (f s)).1) (toFreud56 dv).1 t := hasDerivAt_pi.mp hf _
  have hX : HasDerivAt (fun s => (toFreud56 (f s)).2.1) (toFreud56 dv).2.1 t := hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hf _
  have hY : HasDerivAt (fun s => (toFreud56 (f s)).2.2.1) (toFreud56 dv).2.2.1 t := hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hf _
  have hβ : HasDerivAt (fun s => (toFreud56 (f s)).2.2.2) (toFreud56 dv).2.2.2 t := hasDerivAt_pi.mp hf _
  refine (((((hα.mul hβ).sub (hasDerivAt_dotC hX hY)).pow 2).add ((hα.const_mul 4).mul (hasDerivAt_albertDetC hX))).add
    ((hβ.const_mul 4).mul (hasDerivAt_albertDetC hY))).sub
    ((hasDerivAt_dotC (hasDerivAt_albertSharpC hX) (hasDerivAt_albertSharpC hY)).const_mul 4) |>.congr_deriv ?_
  unfold freudQuarticDeriv; simp only [Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

lemma freudQuarticDeriv_compactE7 (g : CompactE7) (v dv : Vec56C) :
    freudQuarticDeriv (g.1.1 *ᵥ v) (g.1.1 *ᵥ dv) = freudQuarticDeriv v dv := by
  have hlin (u w : Vec56C) : HasDerivAt (fun t : ℝ => u + (t : ℂ) • w) w 0 :=
    hasDerivAt_pi.mpr fun i => by simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (w i)).const_add (u i)
  have h1 := hasDerivAt_freudQuartic (hlin v dv)
  have h2 := hasDerivAt_freudQuartic (hlin (g.1.1 *ᵥ v) (g.1.1 *ᵥ dv))
  rw [show (fun t : ℝ => freudQuartic (g.1.1 *ᵥ v + (t : ℂ) • (g.1.1 *ᵥ dv))) = fun t : ℝ => freudQuartic (v + (t : ℂ) • dv) from
    funext fun t => by rw [← Matrix.mulVec_smul, ← Matrix.mulVec_add, g.2.2]] at h2
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using h2.unique h1

/-! ### 2. `E7LieAlg ⊂ usp(56)`, `e7AdAct`, `e7ExpCLM`, and Bracket Closure `e7Bracket` -/

/-- **Concrete 133-Dimensional Compact Lie Algebra `E7LieAlg ⊂ usp(56)`.** -/
def E7LieAlg : Submodule ℝ Mat56C where
  carrier := { X | Xᴴ = -X ∧ (∀ v w : Vec56C, freudSymp (X *ᵥ v) w + freudSymp v (X *ᵥ w) = 0) ∧
    (∀ v : Vec56C, freudQuarticDeriv v (X *ᵥ v) = 0) }
  zero_mem' := ⟨by simp, fun v w => by simp [freudSymp, toFreud56], fun v => by simp [freudQuarticDeriv_zero_right]⟩
  add_mem' {X Y} hX hY :=
    ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
     fun v w => by
       have hL : freudSymp ((X + Y) *ᵥ v) w = freudSymp (X *ᵥ v) w + freudSymp (Y *ᵥ v) w := by simp only [Matrix.add_mulVec, freudSymp, toFreud56_add, add_dotProduct]; ring
       have hR : freudSymp v ((X + Y) *ᵥ w) = freudSymp v (X *ᵥ w) + freudSymp v (Y *ᵥ w) := by simp only [Matrix.add_mulVec, freudSymp, toFreud56_add, dotProduct_add]; ring
       rw [hL, hR]; linear_combination hX.2.1 v w + hY.2.1 v w,
     fun v => by rw [Matrix.add_mulVec, freudQuarticDeriv_add_right, hX.2.2 v, hY.2.2 v, add_zero]⟩
  smul_mem' c {X} hX :=
    ⟨by change ((c : ℂ) • X)ᴴ = -((c : ℂ) • X); rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.1, smul_neg],
     fun v w => by
       change freudSymp (((c : ℂ) • X) *ᵥ v) w + freudSymp v (((c : ℂ) • X) *ᵥ w) = 0
       rw [Matrix.smul_mulVec, Matrix.smul_mulVec, freudSymp_smul_left, freudSymp_smul_right]; linear_combination (c : ℂ) * hX.2.1 v w,
     fun v => by
       change freudQuarticDeriv v (((c : ℂ) • X) *ᵥ v) = 0
       rw [Matrix.smul_mulVec, freudQuarticDeriv_smul_right, hX.2.2 v, mul_zero]⟩

/-- Adjoint action `Ad g X = g X gᴴ` of `CompactE7` on `E7LieAlg`. -/
def e7AdAct (g : CompactE7) (X : E7LieAlg) : E7LieAlg :=
  ⟨g.1.1 * X.1 * g.1.1ᴴ,
   ⟨by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, X.2.1, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc],
    fun v w => by
      have h1 : freudSymp ((g.1.1 * X.1 * g.1.1ᴴ) *ᵥ v) w = freudSymp (X.1 *ᵥ (g.1.1ᴴ *ᵥ v)) (g.1.1ᴴ *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← g.2.1 (X.1 *ᵥ (g.1.1ᴴ *ᵥ v)) (g.1.1ᴴ *ᵥ w),
          Matrix.mulVec_mulVec w g.1.1 g.1.1ᴴ, unit56_mul_h g.1, Matrix.one_mulVec]
      have h2 : freudSymp v ((g.1.1 * X.1 * g.1.1ᴴ) *ᵥ w) = freudSymp (g.1.1ᴴ *ᵥ v) (X.1 *ᵥ (g.1.1ᴴ *ᵥ w)) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← g.2.1 (g.1.1ᴴ *ᵥ v) (X.1 *ᵥ (g.1.1ᴴ *ᵥ w)),
          Matrix.mulVec_mulVec v g.1.1 g.1.1ᴴ, unit56_mul_h g.1, Matrix.one_mulVec]
      rw [h1, h2, X.2.2.1],
    fun v => by
      have hv : g.1.1 *ᵥ (g.1.1ᴴ *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, unit56_mul_h g.1, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      conv_lhs => arg 1; rw [← hv]
      rw [freudQuarticDeriv_compactE7 g, X.2.2.2]⟩⟩

lemma e7AdAct_one (X : E7LieAlg) : e7AdAct 1 X = X := Subtype.ext <| by change (1 : Mat56C) * X.1 * (1 : Mat56C)ᴴ = X.1; simp
lemma e7AdAct_mul (g h : CompactE7) (X : E7LieAlg) : e7AdAct (g * h) X = e7AdAct g (e7AdAct h X) :=
  Subtype.ext <| by change (g.1.1 * h.1.1) * X.1 * (g.1.1 * h.1.1)ᴴ = g.1.1 * (h.1.1 * X.1 * h.1.1ᴴ) * g.1.1ᴴ; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
lemma e7AdAct_add (g : CompactE7) (X Y : E7LieAlg) : e7AdAct g (X + Y) = e7AdAct g X + e7AdAct g Y :=
  Subtype.ext <| by change g.1.1 * (X.1 + Y.1) * g.1.1ᴴ = g.1.1 * X.1 * g.1.1ᴴ + g.1.1 * Y.1 * g.1.1ᴴ; simp [Matrix.mul_add, Matrix.add_mul]
lemma e7AdAct_smul (g : CompactE7) (c : ℝ) (X : E7LieAlg) : e7AdAct g (c • X) = c • e7AdAct g X :=
  Subtype.ext <| by change g.1.1 * ((c : ℂ) • X.1) * g.1.1ᴴ = (c : ℂ) • (g.1.1 * X.1 * g.1.1ᴴ); simp

/-- Real-linear operator and one-parameter matrix exponential for `E7LieAlg`. -/
def mat56CLM (M : Mat56C) : Vec56C →L[ℝ] Vec56C := ((Matrix.toLin' M).restrictScalars ℝ).toContinuousLinearMap
@[simp] lemma mat56CLM_apply (M : Mat56C) (v : Vec56C) : mat56CLM M v = M *ᵥ v := rfl
lemma mat56CLM_mul (A B : Mat56C) : mat56CLM (A * B) = mat56CLM A * mat56CLM B := ContinuousLinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

def e7ExpCLM (X : E7LieAlg) (t : ℝ) : Vec56C →L[ℝ] Vec56C := NormedSpace.exp (t • mat56CLM X.1)
def e7ExpMat (X : E7LieAlg) (t : ℝ) : Mat56C := Matrix.of fun i j => e7ExpCLM X t (Pi.single j 1) i

lemma e7ExpCLM_zero (X : E7LieAlg) : e7ExpCLM X 0 = 1 := by
  change NormedSpace.exp ((0 : ℝ) • mat56CLM X.1) = 1
  rw [show (0 : ℝ) • mat56CLM X.1 = 0 from ContinuousLinearMap.ext fun v => by simp, NormedSpace.exp_zero]

lemma hasDerivAt_e7ExpCLM (X : E7LieAlg) (s : ℝ) : HasDerivAt (e7ExpCLM X) (mat56CLM X.1 * e7ExpCLM X s) s :=
  hasDerivAt_exp_smul_const' (mat56CLM X.1) s

private lemma e7ExpCLM_comm (X : E7LieAlg) (s : ℝ) : e7ExpCLM X s * mat56CLM X.1 = mat56CLM X.1 * e7ExpCLM X s := by
  have h : Commute (s • mat56CLM X.1) (mat56CLM X.1) := ContinuousLinearMap.ext fun v => by simp
  exact h.exp_left.eq

lemma e7ExpCLM_add (X : E7LieAlg) (s t : ℝ) : e7ExpCLM X (s + t) = e7ExpCLM X s * e7ExpCLM X t := by
  let F : ℝ → (Vec56C →L[ℝ] Vec56C) := fun u => e7ExpCLM X (s + u) * e7ExpCLM X (t - u)
  have h1 (u : ℝ) : HasDerivAt (fun r => e7ExpCLM X (s + r)) (e7ExpCLM X (s + u) * mat56CLM X.1) u :=
    ((hasDerivAt_e7ExpCLM X (s + u)).scomp u ((hasDerivAt_id u).const_add s)).congr_deriv (by rw [one_smul, e7ExpCLM_comm])
  have h2 (u : ℝ) : HasDerivAt (fun r => e7ExpCLM X (t - r)) (-(mat56CLM X.1 * e7ExpCLM X (t - u))) u :=
    ((hasDerivAt_e7ExpCLM X (t - u)).scomp u ((hasDerivAt_id u).const_sub t)).congr_deriv (by simp)
  have hF (u : ℝ) : HasDerivAt F 0 u := ((h1 u).mul (h2 u)).congr_deriv (by rw [mul_assoc, ← mul_add, add_neg_cancel, mul_zero])
  simpa [F, e7ExpCLM_zero] using is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) (fun u => (hF u).deriv) t 0

lemma hasDerivAt_e7ExpCLM_apply (X : E7LieAlg) (v : Vec56C) (s : ℝ) :
    HasDerivAt (fun t => e7ExpCLM X t v) (X.1 *ᵥ e7ExpCLM X s v) s :=
  (ContinuousLinearMap.apply ℝ Vec56C v).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e7ExpCLM X s)

private lemma e7ExpCLM_smul_c (X : E7LieAlg) (t : ℝ) (c : ℂ) (v : Vec56C) :
    e7ExpCLM X t (c • v) = c • e7ExpCLM X t v := by
  let F : ℝ → Vec56C := fun s => e7ExpCLM X (-s) (c • e7ExpCLM X s v)
  have hneg (s : ℝ) : HasDerivAt (fun r => e7ExpCLM X (-r)) (-(e7ExpCLM X (-s) * mat56CLM X.1)) s :=
    ((hasDerivAt_e7ExpCLM X (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← e7ExpCLM_comm, neg_one_smul])
  have hcs (s : ℝ) : HasDerivAt (fun r => c • e7ExpCLM X r v) (c • (X.1 *ᵥ e7ExpCLM X s v)) s :=
    hasDerivAt_pi.mpr fun i => (hasDerivAt_pi.mp (hasDerivAt_e7ExpCLM_apply X v s) i).const_mul c
  have hF (s : ℝ) : HasDerivAt F 0 s := ((hneg s).clm_apply (hcs s)).congr_deriv <| by
    change -(e7ExpCLM X (-s) (X.1 *ᵥ (c • e7ExpCLM X s v))) + e7ExpCLM X (-s) (c • (X.1 *ᵥ e7ExpCLM X s v)) = 0
    rw [Matrix.mulVec_smul, neg_add_cancel]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  rw [show F 0 = c • v by simp [F, e7ExpCLM_zero]] at hconst
  have hmul := congrArg (e7ExpCLM X t) hconst
  rw [show e7ExpCLM X t (F t) = c • e7ExpCLM X t v by
    change (e7ExpCLM X t * e7ExpCLM X (-t)) (c • e7ExpCLM X t v) = _; rw [← e7ExpCLM_add, add_neg_cancel, e7ExpCLM_zero]; rfl] at hmul
  exact hmul.symm

lemma e7ExpMat_mulVec (X : E7LieAlg) (t : ℝ) (v : Vec56C) : e7ExpMat X t *ᵥ v = e7ExpCLM X t v := by
  have hv : v = ∑ j : Fin 56, v j • Pi.single j (1 : ℂ) := funext fun _ => by simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp_rw [e7ExpCLM_smul_c]; funext i; simp [e7ExpMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma e7ExpMat_mem_compactE7 (X : E7LieAlg) (t : ℝ) :
    ∃ h : e7ExpMat X t ∈ Matrix.unitaryGroup (Fin 56) ℂ, (⟨e7ExpMat X t, h⟩ : Matrix.unitaryGroup (Fin 56) ℂ) ∈ CompactE7 := by
  have h0 (v : Vec56C) : e7ExpCLM X 0 v = v := by simp [e7ExpCLM_zero]
  have hherm (u v : Vec56C) : (∑ i : Fin 56, star (e7ExpCLM X t u i) * e7ExpCLM X t v i) = ∑ i : Fin 56, star (u i) * v i := by
    let f : ℝ → ℂ := fun s => ∑ i : Fin 56, star (e7ExpCLM X s u i) * e7ExpCLM X s v i
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mp (hasDerivAt_e7ExpCLM_apply X u s) i)).mul
          (hasDerivAt_pi.mp (hasDerivAt_e7ExpCLM_apply X v s) i)).congr_deriv ?_
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin 56, star ((X.1 *ᵥ e7ExpCLM X s u) i) * e7ExpCLM X s v i) =
          ∑ j : Fin 56, star (e7ExpCLM X s u j) * ((X.1ᴴ *ᵥ e7ExpCLM X s v) j) := by
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      change (∑ i : Fin 56, star ((X.1 *ᵥ e7ExpCLM X s u) i) * e7ExpCLM X s v i) +
        (∑ i : Fin 56, star (e7ExpCLM X s u i) * (X.1 *ᵥ e7ExpCLM X s v) i) = 0
      rw [h1, X.2.1, Matrix.neg_mulVec]; simp [Finset.sum_neg_distrib]
    simpa [f, h0] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hunit : e7ExpMat X t ∈ Matrix.unitaryGroup (Fin 56) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']; ext i j
    have h := hherm (Pi.single i 1) (Pi.single j 1)
    simp only [← e7ExpMat_mulVec, Matrix.mulVec_single_one] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  refine ⟨hunit, fun v w => ?_, fun v => ?_⟩
  · let f : ℝ → ℂ := fun s => freudSymp (e7ExpCLM X s v) (e7ExpCLM X s w)
    have hf (s : ℝ) : HasDerivAt f 0 s := by
      have hv := hasDerivAt_e7ExpCLM_apply X v s; have hw := hasDerivAt_e7ExpCLM_apply X w s
      refine (((((hasDerivAt_pi.mp hv _).mul (hasDerivAt_pi.mp hw _)).sub ((hasDerivAt_pi.mp hv _).mul (hasDerivAt_pi.mp hw _))).add
        (hasDerivAt_dotC (hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hv _) (hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hw _))).sub
        (hasDerivAt_dotC (hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hv _) (hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hw _))).congr_deriv ?_
      have h0s := X.2.2.1 (e7ExpCLM X s v) (e7ExpCLM X s w); simp only [freudSymp, toFreud56] at h0s; linear_combination h0s
    simpa [f, h0, e7ExpMat_mulVec] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  · let f : ℝ → ℂ := fun s => freudQuartic (e7ExpCLM X s v)
    have hf (s : ℝ) : HasDerivAt f 0 s := (hasDerivAt_freudQuartic (hasDerivAt_e7ExpCLM_apply X v s)).congr_deriv (X.2.2.2 _)
    simpa [f, h0, e7ExpMat_mulVec] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

/-- **Lie Bracket Closure on `E7LieAlg`:** `[X, Y] = X * Y - Y * X ∈ E7LieAlg`. -/
def e7Bracket (X Y : E7LieAlg) : E7LieAlg :=
  ⟨X.1 * Y.1 - Y.1 * X.1,
   ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, X.2.1, Y.2.1]; simp [sub_eq_add_neg],
    fun v w => by
      have hsub (a b : Vec56C) : freudSymp (a - b) w = freudSymp a w - freudSymp b w := by
        simp only [freudSymp, show ∀ x y : Vec56C, toFreud56 (x - y) = ((toFreud56 x).1 - (toFreud56 y).1,
          (toFreud56 x).2.1 - (toFreud56 y).2.1, (toFreud56 x).2.2.1 - (toFreud56 y).2.2.1, (toFreud56 x).2.2.2 - (toFreud56 y).2.2.2) from fun _ _ => rfl, sub_dotProduct]; ring
      have hsubR (a b : Vec56C) : freudSymp v (a - b) = freudSymp v a - freudSymp v b := by
        simp only [freudSymp, show ∀ x y : Vec56C, toFreud56 (x - y) = ((toFreud56 x).1 - (toFreud56 y).1,
          (toFreud56 x).2.1 - (toFreud56 y).2.1, (toFreud56 x).2.2.1 - (toFreud56 y).2.2.1, (toFreud56 x).2.2.2 - (toFreud56 y).2.2.2) from fun _ _ => rfl, dotProduct_sub]; ring
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hsub, hsubR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      linear_combination X.2.2.1 (Y.1 *ᵥ v) w - Y.2.2.1 (X.1 *ᵥ v) w + X.2.2.1 v (Y.1 *ᵥ w) - Y.2.2.1 v (X.1 *ᵥ w),
    fun v => by
      let g : ℝ → CompactE7 := fun s => ⟨⟨e7ExpMat X s, (e7ExpMat_mem_compactE7 X s).1⟩, (e7ExpMat_mem_compactE7 X s).2⟩
      have hAd_eq (s : ℝ) : (e7AdAct (g s) Y).1 *ᵥ v = e7ExpCLM X s (Y.1 *ᵥ e7ExpCLM X (-s) v) := by
        have hadd : e7ExpCLM X s * e7ExpCLM X (-s) = 1 := by rw [← e7ExpCLM_add, add_neg_cancel, e7ExpCLM_zero]
        have hmul : (g s).1.1 * e7ExpMat X (-s) = 1 := Matrix.ext_of_mulVec_single fun j => by
          rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]; change e7ExpMat X s *ᵥ (e7ExpMat X (-s) *ᵥ Pi.single j 1) = Pi.single j 1
          rw [e7ExpMat_mulVec, e7ExpMat_mulVec]; exact congrArg (fun f => f (Pi.single j 1)) hadd
        have hinv : (g s).1.1ᴴ = e7ExpMat X (-s) := by
          calc (g s).1.1ᴴ = (g s).1.1ᴴ * ((g s).1.1 * e7ExpMat X (-s)) := by rw [hmul, Matrix.mul_one]
            _ = e7ExpMat X (-s) := by rw [← Matrix.mul_assoc, unit56_h_mul (g s).1, Matrix.one_mul]
        change (e7ExpMat X s * Y.1 * (g s).1.1ᴴ) *ᵥ v = _
        rw [hinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e7ExpMat_mulVec, e7ExpMat_mulVec]
      have hYneg : HasDerivAt (fun s : ℝ => Y.1 *ᵥ e7ExpCLM X (-s) v) (-(Y.1 *ᵥ (X.1 *ᵥ v))) 0 := by
        have hneg : HasDerivAt (fun s : ℝ => e7ExpCLM X (-s) v) (-(X.1 *ᵥ v)) 0 := by
          have h1 := (hasDerivAt_e7ExpCLM_apply X v (-0)).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
          simpa [Function.comp_def, e7ExpCLM_zero] using h1
        have h := (mat56CLM Y.1).hasFDerivAt.comp_hasDerivAt 0 hneg
        simpa [Function.comp_def, mat56CLM_apply, Matrix.mulVec_neg] using h
      have hAd_deriv : HasDerivAt (fun s : ℝ => (e7AdAct (g s) Y).1 *ᵥ v) ((X.1 * Y.1 - Y.1 * X.1) *ᵥ v) 0 := by
        have h := ((hasDerivAt_e7ExpCLM X 0).clm_apply hYneg).congr_of_eventuallyEq (Filter.Eventually.of_forall hAd_eq)
        refine h.congr_deriv ?_
        simp only [e7ExpCLM_zero, mul_one, mat56CLM_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, neg_zero]
        change X.1 *ᵥ (Y.1 *ᵥ v) + -(Y.1 *ᵥ (X.1 *ᵥ v)) = _; abel
      let L : Vec56C →ₗ[ℝ] ℂ := (LinearMap.mk ⟨freudQuarticDeriv v, freudQuarticDeriv_add_right v⟩ (freudQuarticDeriv_smul_right v)).restrictScalars ℝ
      have hd1 := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hAd_deriv
      have hd0 : HasDerivAt (fun s : ℝ => L ((e7AdAct (g s) Y).1 *ᵥ v)) 0 0 := by
        simpa only [show (fun s : ℝ => L ((e7AdAct (g s) Y).1 *ᵥ v)) = fun _ => (0 : ℂ) from funext fun s => (e7AdAct (g s) Y).2.2.2 v] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
      exact hd1.unique hd0⟩⟩

/-! ### 3. Exact `TriC = M₃(ℂ)³` Formulas, `SU3Alg`, and `E6LieAlg` -/

lemma dotProduct_eq_tri (X Y : Vec27C) :
    dotProduct X Y = ((albertToTri X).1 * (albertToTri Y).1).trace +
      ((albertToTri X).2.1 * (albertToTri Y).2.2).trace + ((albertToTri X).2.2 * (albertToTri Y).2.1).trace := by
  rw [dotProduct_eq_albertC, dot_octC_split, dot_octC_split, dot_octC_split]
  simp [albertToTri, Matrix.trace, Matrix.diag_apply, dotProduct, Fin.sum_univ_three]; ring

lemma albertToTri_vecConj (X : Vec27C) :
    albertToTri (vecConj X) = ((albertToTri X).1ᴴ, (albertToTri X).2.2ᴴ, (albertToTri X).2.1ᴴ) := by
  let vc8 (x : OctC) : OctC := fun i => star (x i)
  have hP (x : OctC) : octP (vc8 x) = star (octQ x) := by
    simp only [octP, octQ, vc8, star_sub, star_mul', invSqrt2C_star, Complex.star_def, Complex.conj_I]; ring
  have hQ (x : OctC) : octQ (vc8 x) = star (octP x) := by
    simp only [octP, octQ, vc8, star_add, star_mul', invSqrt2C_star, Complex.star_def, Complex.conj_I]; ring
  have hU (x : OctC) (k : Fin 3) : octU (vc8 x) k = star (octV x k) := by
    fin_cases k <;> (
      dsimp only [octU, octV, vc8, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [star_sub, star_mul', invSqrt2C_star, Complex.star_def, Complex.conj_I]
      ring)
  have hV (x : OctC) (k : Fin 3) : octV (vc8 x) k = star (octU x k) := by
    fin_cases k <;> (
      dsimp only [octU, octV, vc8, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      simp only [star_add, star_mul', invSqrt2C_star, Complex.star_def, Complex.conj_I]
      ring)
  have hto : toAlbertC (vecConj X) = (fun k => star ((toAlbertC X).1 k), vc8 (toAlbertC X).2.1, vc8 (toAlbertC X).2.2.1, vc8 (toAlbertC X).2.2.2) := rfl
  refine Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, hto, hP, hQ])
    (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, hto, hU])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [albertToTri, hto, hV]))

lemma dotProduct_albertSharpC_eq_tri (X Y : Vec27C) :
    dotProduct (albertSharpC X) Y =
      (((albertToTri X).1.adjugate - (albertToTri X).2.1 * (albertToTri X).2.2) * (albertToTri Y).1).trace +
      (((albertToTri X).2.1.adjugate - (albertToTri X).2.2 * (albertToTri X).1) * (albertToTri Y).2.1).trace +
      (((albertToTri X).2.2.adjugate - (albertToTri X).1 * (albertToTri X).2.1) * (albertToTri Y).2.2).trace := by
  have h1 : HasDerivAt (fun t : ℝ => albertDetC (X + (t : ℂ) • Y)) (dotProduct (albertSharpC X) Y) 0 := by
    have hl : HasDerivAt (fun t : ℝ => X + (t : ℂ) • Y) Y 0 := hasDerivAt_pi.mpr fun i => by
      simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Y i)).const_add (X i)
    simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hasDerivAt_albertDetC hl
  have he (M N : Mat3C) (i j : Fin 3) : HasDerivAt (fun t : ℝ => (M + (t : ℂ) • N) i j) (N i j) 0 := by
    simpa [Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (N i j)).const_add (M i j)
  have hdet (M N : Mat3C) : HasDerivAt (fun t : ℝ => (M + (t : ℂ) • N).det) (M.adjugate * N).trace 0 := by
    rw [show (fun t : ℝ => (M + (t : ℂ) • N).det) = fun t : ℝ =>
        (M + (t : ℂ) • N) 0 0 * ((M + (t : ℂ) • N) 1 1 * (M + (t : ℂ) • N) 2 2 - (M + (t : ℂ) • N) 1 2 * (M + (t : ℂ) • N) 2 1) -
        (M + (t : ℂ) • N) 0 1 * ((M + (t : ℂ) • N) 1 0 * (M + (t : ℂ) • N) 2 2 - (M + (t : ℂ) • N) 1 2 * (M + (t : ℂ) • N) 2 0) +
        (M + (t : ℂ) • N) 0 2 * ((M + (t : ℂ) • N) 1 0 * (M + (t : ℂ) • N) 2 1 - (M + (t : ℂ) • N) 1 1 * (M + (t : ℂ) • N) 2 0) from
      funext fun t => by rw [Matrix.det_fin_three]; ring]
    refine (((((he M N 0 0).mul (((he M N 1 1).mul (he M N 2 2)).sub ((he M N 1 2).mul (he M N 2 1)))).sub
      ((he M N 0 1).mul (((he M N 1 0).mul (he M N 2 2)).sub ((he M N 1 2).mul (he M N 2 0))))).add
      ((he M N 0 2).mul (((he M N 1 0).mul (he M N 2 1)).sub ((he M N 1 1).mul (he M N 2 0)))))).congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Pi.sub_apply, Pi.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.adjugate_fin_three, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have htr3 (A B C dA dB dC : Mat3C) : HasDerivAt (fun t : ℝ => ((A + (t : ℂ) • dA) * (B + (t : ℂ) • dB) * (C + (t : ℂ) • dC)).trace)
      ((B * C * dA).trace + (C * A * dB).trace + (A * B * dC).trace) 0 := by
    rw [show (fun t : ℝ => ((A + (t : ℂ) • dA) * (B + (t : ℂ) • dB) * (C + (t : ℂ) • dC)).trace) =
        fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (A + (t : ℂ) • dA) i j * (B + (t : ℂ) • dB) j k * (C + (t : ℂ) • dC) k i from
      funext fun t => by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring]
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((he A dA i j).mul (he B dB j k)).mul (he C dC k i)).congr_deriv ?_
    simp only [Complex.ofReal_zero, zero_smul, add_zero, Pi.mul_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  set M := albertToTri X; set N := albertToTri Y
  have h2 := (((hdet M.1 N.1).add (hdet M.2.1 N.2.1)).add (hdet M.2.2 N.2.2)).sub (htr3 M.1 M.2.1 M.2.2 N.1 N.2.1 N.2.2)
  rw [show (fun t : ℝ => albertDetC (X + (t : ℂ) • Y)) = fun t : ℝ => (M.1 + (t : ℂ) • N.1).det + (M.2.1 + (t : ℂ) • N.2.1).det +
      (M.2.2 + (t : ℂ) • N.2.2).det - ((M.1 + (t : ℂ) • N.1) * (M.2.1 + (t : ℂ) • N.2.1) * (M.2.2 + (t : ℂ) • N.2.2)).trace from
    funext fun t => by have h := albertDetC_eq_triCubic (X + (t : ℂ) • Y); dsimp only at h; rw [albertToTri_add, albertToTri_smul] at h; exact h] at h1
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
  linear_combination h1.unique h2

lemma albertToTri_albertSharpC (X : Vec27C) :
    albertToTri (albertSharpC X) =
      ((albertToTri X).1.adjugate - (albertToTri X).2.1 * (albertToTri X).2.2,
       (albertToTri X).2.2.adjugate - (albertToTri X).1 * (albertToTri X).2.1,
       (albertToTri X).2.1.adjugate - (albertToTri X).2.2 * (albertToTri X).1) := by
  have htr (M N : TriC) (h : ∀ P : TriC, (M.1 * P.1).trace + (M.2.1 * P.2.2).trace + (M.2.2 * P.2.1).trace =
      (N.1 * P.1).trace + (N.2.1 * P.2.2).trace + (N.2.2 * P.2.1).trace) : M = N := by
    let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
    have hE (P : Mat3C) (i j : Fin 3) : (P * E j i).trace = P i j := by
      fin_cases i <;> fin_cases j <;> simp [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    refine Prod.ext (by ext i j; simpa [hE] using h (E j i, 0, 0))
      (Prod.ext (by ext i j; simpa [hE] using h (0, 0, E j i)) (by ext i j; simpa [hE] using h (0, E j i, 0)))
  refine htr _ _ fun P => ?_
  have h1 := dotProduct_eq_tri (albertSharpC X) (triToAlbert P)
  have h2 := dotProduct_albertSharpC_eq_tri X (triToAlbert P)
  rw [albertToTri_triToAlbert] at h1 h2; linear_combination h2 - h1

/-- Compact Lie algebras `su(3)` and `e₆^{comp} ⊂ u(27)`. -/
def SU3Alg : Submodule ℝ Mat3C where
  carrier := { X | Xᴴ = -X ∧ X.trace = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB := ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add], by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' c {A} hA := ⟨by change ((c : ℂ) • A)ᴴ = -((c : ℂ) • A); rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1, smul_neg],
    by change ((c : ℂ) • A).trace = 0; rw [Matrix.trace_smul, hA.2, smul_zero]⟩

def E6LieAlg : Submodule ℝ Mat27C where
  carrier := { D | Dᴴ = -D ∧ ∀ X : Vec27C, dotProduct (albertSharpC X) (D *ᵥ X) = 0 }
  zero_mem' := ⟨by simp, fun _ => by simp⟩
  add_mem' {A B} hA hB := ⟨by rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add], fun X => by rw [Matrix.add_mulVec, dotProduct_add, hA.2 X, hB.2 X, add_zero]⟩
  smul_mem' c {A} hA := ⟨by change ((c : ℂ) • A)ᴴ = -((c : ℂ) • A); rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1, smul_neg],
    fun X => by change dotProduct (albertSharpC X) (((c : ℂ) • A) *ᵥ X) = 0; rw [Matrix.smul_mulVec, dotProduct_smul, hA.2 X, smul_zero]⟩

/-- Totally antisymmetric Levi-Civita symbol on `Fin 3` and `3 × 3` cofactor/single-entry lemmas. -/
def eps3 (i j k : Fin 3) : ℂ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

lemma eps3_star (i j k : Fin 3) : star (eps3 i j k) = eps3 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3]

lemma mat3_adjugate_cofactor (A : Mat3C) (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 3)
    (hr1 : r₁ ≠ r₀) (hr2 : r₂ ≠ r₀) (hr3 : r₂ ≠ r₁) (hc1 : c₁ ≠ c₀) (hc2 : c₂ ≠ c₀) (hc3 : c₂ ≠ c₁) :
    A.adjugate c₀ r₀ = eps3 r₀ r₁ r₂ * eps3 c₀ c₁ c₂ * (A r₁ c₁ * A r₂ c₂ - A r₁ c₂ * A r₂ c₁) := by
  have hsumR (g : Fin 3 → ℂ) : ∑ x : Fin 3, g x = g r₀ + g r₁ + g r₂ := by
    fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂ <;>
      first | exact absurd rfl hr1 | exact absurd rfl hr2 | exact absurd rfl hr3 | (simp [Fin.sum_univ_three]; try ring)
  have hsumC (g : Fin 3 → ℂ) : ∑ x : Fin 3, g x = g c₀ + g c₁ + g c₂ := by
    fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      first | exact absurd rfl hc1 | exact absurd rfl hc2 | exact absurd rfl hc3 | (simp [Fin.sum_univ_three]; try ring)
  have heR : eps3 r₀ r₂ r₁ = -eps3 r₀ r₁ r₂ := by fin_cases r₀ <;> fin_cases r₁ <;> fin_cases r₂ <;> simp [eps3]
  have heC : eps3 c₀ c₂ c₁ = -eps3 c₀ c₁ c₂ := by fin_cases c₀ <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [eps3]
  have h00 (x y : Fin 3) : eps3 x x y = 0 ∧ eps3 x y x = 0 ∧ eps3 x y y = 0 := by fin_cases x <;> fin_cases y <;> simp [eps3]
  have h1 : A.adjugate c₀ r₀ = (1 / 2 : ℂ) * ∑ i₁, ∑ i₂, eps3 r₀ i₁ i₂ * (∑ j₁, ∑ j₂, eps3 c₀ j₁ j₂ * A i₁ j₁ * A i₂ j₂) := by
    fin_cases r₀ <;> fin_cases c₀ <;> (simp [Matrix.adjugate_fin_three, Fin.sum_univ_three, eps3]; ring)
  have hrow (f : Fin 3 → Fin 3 → ℂ) :
      (∑ i₁, ∑ i₂, eps3 r₀ i₁ i₂ * f i₁ i₂) = eps3 r₀ r₁ r₂ * (f r₁ r₂ - f r₂ r₁) := by
    rw [hsumR, hsumR, hsumR, hsumR]; simp only [h00, zero_mul, add_zero, zero_add, heR]; ring
  have hcol (i₁ i₂ : Fin 3) :
      (∑ j₁, ∑ j₂, eps3 c₀ j₁ j₂ * A i₁ j₁ * A i₂ j₂) = eps3 c₀ c₁ c₂ * (A i₁ c₁ * A i₂ c₂ - A i₁ c₂ * A i₂ c₁) := by
    rw [hsumC, hsumC, hsumC, hsumC]; simp only [h00, zero_mul, add_zero, zero_add, heC]; ring
  rw [h1, hrow]; simp only [hcol]; ring

lemma mat3_single_mul (k l m n : Fin 3) :
    Matrix.single k l (1 : ℂ) * Matrix.single m n 1 = if l = m then Matrix.single k n 1 else 0 := by
  ext r t; by_cases hlm : l = m
  · subst hlm; simp only [↓reduceIte, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hkr : k = r <;> by_cases hnt : n = t <;> simp [hkr, hnt]
  · simp only [hlm, ↓reduceIte, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => by split_ifs <;> simp_all

lemma mat3_trace_single_mul (M : Mat3C) (i j k l m n : Fin 3) :
    (Matrix.single i j (1 : ℂ) * M * Matrix.single k l 1 * Matrix.single m n 1).trace =
      if l = m ∧ n = i then M j k else 0 := by
  rw [Matrix.mul_assoc (Matrix.single i j (1 : ℂ) * M), mat3_single_mul]
  by_cases hlm : l = m
  · subst hlm; simp only [↓reduceIte, true_and]
    rw [Matrix.mul_assoc (Matrix.single i j (1 : ℂ)), Matrix.trace_mul_comm (Matrix.single i j (1 : ℂ)), Matrix.mul_assoc M, mat3_single_mul]
    by_cases hni : n = i
    · subst hni; simp only [↓reduceIte]
      fin_cases k <;> fin_cases j <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]
    · simp [hni]
  · simp [hlm]

/-- `su(3)³ ⊕ ℂ²⁷` parameterization types and `TriC` operators for `E6LieAlg`. -/
abbrev TriTensorC := Fin 3 → Fin 3 → Fin 3 → ℂ
abbrev E6ParamR := SU3Alg × SU3Alg × SU3Alg × TriTensorC

def e6TriSu3 (X₁ X₂ X₃ : SU3Alg) (M : TriC) : TriC :=
  (X₁.1 * M.1 - M.1 * X₂.1, X₂.1 * M.2.1 - M.2.1 * X₃.1, X₃.1 * M.2.2 - M.2.2 * X₁.1)

def e6TriD1 (T : TriTensorC) (M : TriC) : TriC :=
  (Matrix.of fun a p => ∑ b, ∑ c, ∑ j, eps3 p b j * T a b c * M.2.1 j c,
   Matrix.of fun b q => ∑ c, ∑ a, ∑ k, eps3 q c k * T a b c * M.2.2 k a,
   Matrix.of fun c r => ∑ a, ∑ b, ∑ i, eps3 r a i * T a b c * M.1 i b)

def e6TriD2 (T : TriTensorC) (M : TriC) : TriC :=
  (Matrix.of fun i b => -∑ c, ∑ r, ∑ a, eps3 r a i * star (T a b c) * M.2.2 c r,
   Matrix.of fun j c => -∑ a, ∑ p, ∑ b, eps3 p b j * star (T a b c) * M.1 a p,
   Matrix.of fun k a => -∑ b, ∑ q, ∑ c, eps3 q c k * star (T a b c) * M.2.1 b q)

def e6TriOp (p : E6ParamR) (M : TriC) : TriC :=
  e6TriSu3 p.1 p.2.1 p.2.2.1 M + e6TriD1 p.2.2.2 M + e6TriD2 p.2.2.2 M

lemma e6TriOp_add (p : E6ParamR) (M N : TriC) : e6TriOp p (M + N) = e6TriOp p M + e6TriOp p N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext i j; simp [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, mul_add, add_mul, Finset.sum_add_distrib]; ring)

lemma e6TriOp_smul (p : E6ParamR) (c : ℂ) (M : TriC) : e6TriOp p (c • M) = c • e6TriOp p M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext i j; simp only [e6TriOp, e6TriSu3, e6TriD1, e6TriD2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_eq_mul]; ring_nf; simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc])

def e6ParamMat (p : E6ParamR) : Mat27C := triEndMat (e6TriOp p)

lemma e6LieAlg_tri_skew (D : E6LieAlg) (M N : TriC) :
    let f : TriC → TriC := fun P => albertToTri (D.1 *ᵥ triToAlbert P)
    ((f M).1ᴴ * N.1 + M.1ᴴ * (f N).1 + (f M).2.1ᴴ * N.2.1 + M.2.1ᴴ * (f N).2.1 +
      (f M).2.2ᴴ * N.2.2 + M.2.2ᴴ * (f N).2.2).trace = 0 := by
  dsimp only
  have hh (X Y : Vec27C) : (∑ i : Fin 27, star (X i) * Y i) =
      ((albertToTri X).1ᴴ * (albertToTri Y).1 + (albertToTri X).2.1ᴴ * (albertToTri Y).2.1 + (albertToTri X).2.2ᴴ * (albertToTri Y).2.2).trace := by
    have h := dotProduct_eq_tri (vecConj X) Y; rw [albertToTri_vecConj] at h
    simp only [dotProduct, vecConj, Matrix.trace_add] at h ⊢; linear_combination h
  have hD (X Y : Vec27C) : (∑ i : Fin 27, star ((D.1 *ᵥ X) i) * Y i) + (∑ i : Fin 27, star (X i) * (D.1 *ᵥ Y) i) = 0 := by
    have h1 : (∑ i : Fin 27, star ((D.1 *ᵥ X) i) * Y i) = ∑ j : Fin 27, star (X j) * ((D.1ᴴ *ᵥ Y) j) := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, D.2.1, Matrix.neg_mulVec]; simp [Finset.sum_neg_distrib]
  have h0 := hD (triToAlbert M) (triToAlbert N); rw [hh, hh] at h0
  simp only [albertToTri_triToAlbert, Matrix.trace_add] at h0 ⊢; linear_combination h0

lemma mat3_adj_two_elem (a p : Fin 3) (s : ℂ) :
    (Matrix.single (a + 1) (p + 1) (1 : ℂ) + s • Matrix.single (a + 2) p 1).adjugate = (-s) • Matrix.single (p + 2) a 1 ∧
    (Matrix.single (a + 1) (p + 1) (1 : ℂ) + s • Matrix.single (a + 2) (p + 2) 1).adjugate = s • Matrix.single p a 1 := by
  constructor <;> (fin_cases a <;> fin_cases p <;> (ext t r; fin_cases t <;> fin_cases r <;> simp [Matrix.adjugate_fin_three, Matrix.single]))

lemma mat3_lin_zero_of_single (L : Mat3C →ₗ[ℂ] Mat3C)
    (hE : ∀ i j : Fin 3, L (Matrix.single i j 1) = 0) (M : Mat3C) : L M = 0 := by
  have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, M i j • Matrix.single i j (1 : ℂ) := by
    ext r t; fin_cases r <;> fin_cases t <;> simp [Matrix.single, Fin.sum_univ_three]
  rw [hM, map_sum]; exact Finset.sum_eq_zero fun i _ => by
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hE, smul_zero]

lemma mat3_trace_single (p q : Fin 3) (M : Mat3C) : (Matrix.single p q (1 : ℂ) * M).trace = M q p := by
  fin_cases p <;> fin_cases q <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Fin.sum_univ_three]

end
end EverythingIsALie.CompactLie.E7Lie
