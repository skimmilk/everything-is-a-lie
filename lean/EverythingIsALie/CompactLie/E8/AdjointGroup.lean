/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.AdjointBase
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Concrete Compact Exceptional Lie Group `E₈ = Aut(e₈^{comp}) ⊂ O(248)`: Exponential Map, Torus, `Spin(16)/ℤ₂` Branching, and Trivial Center

Builds on `CompactE8AdjointBase` to establish:
1. Full Lie exponential map `e8Exp : Vec248R → ℝ → CompactE8` (`t ↦ exp(t • ad x)`) via Mathlib's
   `NormedSpace.exp`, and a direct proof of exact trivial center `Z(CompactE8) = ⊥` by
   differentiating `g * e8Exp x t = e8Exp x t * g` at `t = 0`.
2. Concrete Chevalley involution `e8ChevalleyInv ∈ CompactE8` (`H_i ↦ -H_i`, `U_r ↦ U_r`,
   `V_r ↦ -V_r`) with `e8ChevalleyInv ^ 2 = 1`, `e8ChevalleyInv ≠ 1`, `tr(e8ChevalleyInv) = -8`,
   and conjugation `e8ChevalleyInv * e8Torus θ * e8ChevalleyInv⁻¹ = e8Torus (-θ)` realizing
   `-1 ∈ W(E₈)` concretely inside `CompactE8`.
3. Rank-8 maximal torus `e8TorusRaw` / `e8Torus` / `e8TorusHom`, matching `e8Exp (e8OfCartan φ) 1`,
   exact 248-term trace matching `CompactE8.e8Char248 θ` via an explicit linear isomorphism on `ℝ⁸`,
   concrete `so(16)` / `Spin(16)/ℤ₂` trace branching `248 = 120 ⊕ 128`, non-vacuity checks, and the master theorem
   `compact_e8_adjoint_group_master`.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie
open EverythingIsALie.Lie.E8AdjointRepBridge EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

/-! ### 1. Lie Exponential Map `e8Exp : ℝ²⁴⁸ → ℝ → CompactE8` and Exact Trivial Center `Z(E₈) = ⊥` -/

def adLM (x : Vec248R) : Vec248R →ₗ[ℝ] Vec248R where
  toFun y := e8Bracket x y
  map_add' := e8Bracket_add_right x
  map_smul' c y := e8Bracket_smul_right c x y

def adCLM (x : Vec248R) : Vec248R →L[ℝ] Vec248R := (adLM x).toContinuousLinearMap
@[simp] lemma adCLM_apply (x y : Vec248R) : adCLM x y = e8Bracket x y := rfl

def e8ExpCLM (x : Vec248R) (t : ℝ) : Vec248R →L[ℝ] Vec248R := NormedSpace.exp (t • adCLM x)

lemma e8ExpCLM_zero (x : Vec248R) : e8ExpCLM x 0 = 1 := by simp [e8ExpCLM]

private lemma e8ExpCLM_comm_ad (x : Vec248R) (s : ℝ) : e8ExpCLM x s * adCLM x = adCLM x * e8ExpCLM x s :=
  (((Commute.refl (adCLM x)).smul_left s).exp_left).eq

private lemma hasDerivAt_e8ExpCLM (x : Vec248R) (s : ℝ) : HasDerivAt (e8ExpCLM x) (adCLM x * e8ExpCLM x s) s :=
  hasDerivAt_exp_smul_const' (adCLM x) s

private lemma hasDerivAt_e8ExpCLM_apply (x u : Vec248R) (s : ℝ) :
    HasDerivAt (fun t => e8ExpCLM x t u) (e8Bracket x (e8ExpCLM x s u)) s :=
  (ContinuousLinearMap.apply ℝ Vec248R u).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_e8ExpCLM x s)

private lemma hasDerivAt_e8ExpCLM_neg (x : Vec248R) (s : ℝ) :
    HasDerivAt (fun t => e8ExpCLM x (-t)) (-(e8ExpCLM x (-s) * adCLM x)) s :=
  ((hasDerivAt_e8ExpCLM x (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by rw [← e8ExpCLM_comm_ad, neg_one_smul])

lemma e8ExpCLM_add (x : Vec248R) (s t : ℝ) : e8ExpCLM x (s + t) = e8ExpCLM x s * e8ExpCLM x t := by
  let F : ℝ → (Vec248R →L[ℝ] Vec248R) := fun u => e8ExpCLM x (s + u) * e8ExpCLM x (t - u)
  have h1 (u : ℝ) : HasDerivAt (fun r => e8ExpCLM x (s + r)) (e8ExpCLM x (s + u) * adCLM x) u :=
    ((hasDerivAt_e8ExpCLM x (s + u)).scomp u ((hasDerivAt_id u).const_add s)).congr_deriv (by rw [one_smul, e8ExpCLM_comm_ad])
  have h2 (u : ℝ) : HasDerivAt (fun r => e8ExpCLM x (t - r)) (-(adCLM x * e8ExpCLM x (t - u))) u :=
    ((hasDerivAt_e8ExpCLM x (t - u)).scomp u ((hasDerivAt_id u).const_sub t)).congr_deriv (by simp)
  have hF (u : ℝ) : HasDerivAt F 0 u := ((h1 u).mul (h2 u)).congr_deriv (by rw [mul_assoc, ← mul_add, add_neg_cancel, mul_zero])
  have hconst := is_const_of_deriv_eq_zero (fun u => (hF u).differentiableAt) (fun u => (hF u).deriv) t 0
  simpa [F, e8ExpCLM_zero] using hconst

private lemma e8ExpCLM_dot (x u v : Vec248R) (t : ℝ) :
    dotProduct (e8ExpCLM x t u) (e8ExpCLM x t v) = dotProduct u v := by
  let f : ℝ → ℝ := fun s => dotProduct (e8ExpCLM x s u) (e8ExpCLM x s v)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    have hcomp (w : Vec248R) (i : Fin 248) : HasDerivAt (fun r => e8ExpCLM x r w i) (e8Bracket x (e8ExpCLM x s w) i) s :=
      hasDerivAt_pi.mp (hasDerivAt_e8ExpCLM_apply x w s) i
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hcomp u i).mul (hcomp v i)
    refine hsum.congr_deriv ?_; rw [Finset.sum_add_distrib]
    change dotProduct (e8Bracket x (e8ExpCLM x s u)) (e8ExpCLM x s v) + dotProduct (e8ExpCLM x s u) (e8Bracket x (e8ExpCLM x s v)) = 0
    rw [dotProduct_e8Bracket_skew]; ring
  simpa [f, e8ExpCLM_zero] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0

private lemma e8Bracket_expand (a b : Vec248R) :
    e8Bracket a b = ∑ i : Fin 248, ∑ j : Fin 248, (a i * b j) • e8Bracket (Pi.single i 1) (Pi.single j 1) := by
  have hx : a = ∑ i : Fin 248, a i • Pi.single i (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hy : b = ∑ j : Fin 248, b j • Pi.single j (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hsumL : ∀ (s : Finset (Fin 248)) (f : Fin 248 → Vec248R) (z : Vec248R), e8Bracket (∑ i ∈ s, f i) z = ∑ i ∈ s, e8Bracket (f i) z := fun s f z =>
    Finset.induction_on s (by simp) fun c t hc ih => by rw [Finset.sum_insert hc, e8Bracket_add_left, ih, Finset.sum_insert hc]
  have hsumR : ∀ (s : Finset (Fin 248)) (z : Vec248R) (f : Fin 248 → Vec248R), e8Bracket z (∑ j ∈ s, f j) = ∑ j ∈ s, e8Bracket z (f j) := fun s z f =>
    Finset.induction_on s (by simp) fun c t hc ih => by rw [Finset.sum_insert hc, e8Bracket_add_right, ih, Finset.sum_insert hc]
  conv_lhs => rw [hx, hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [e8Bracket_smul_left]; conv_lhs => rw [hy, hsumR]
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [e8Bracket_smul_right, smul_smul]

private lemma e8ExpCLM_bracket (x u v : Vec248R) (t : ℝ) :
    e8Bracket (e8ExpCLM x t u) (e8ExpCLM x t v) = e8ExpCLM x t (e8Bracket u v) := by
  let W : ℝ → Vec248R := fun s => e8Bracket (e8ExpCLM x s u) (e8ExpCLM x s v)
  have hW (s : ℝ) : HasDerivAt W (e8Bracket x (W s)) s := by
    have hcomp (w : Vec248R) (i : Fin 248) : HasDerivAt (fun r => e8ExpCLM x r w i) (e8Bracket x (e8ExpCLM x s w) i) s :=
      hasDerivAt_pi.mp (hasDerivAt_e8ExpCLM_apply x w s) i
    refine hasDerivAt_pi.mpr fun k => ?_
    have hWk : (fun r => W r k) = fun r => ∑ i : Fin 248, ∑ j : Fin 248, (e8ExpCLM x r u i * e8ExpCLM x r v j) * e8Bracket (Pi.single i 1) (Pi.single j 1) k :=
      funext fun r => by change e8Bracket (e8ExpCLM x r u) (e8ExpCLM x r v) k = _; rw [e8Bracket_expand]; simp [Finset.sum_apply]
    rw [hWk]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hcomp u i).mul (hcomp v j)).mul_const (e8Bracket (Pi.single i 1) (Pi.single j 1) k)
    refine hd.congr_deriv ?_
    have hjac : e8Bracket x (W s) = e8Bracket (e8Bracket x (e8ExpCLM x s u)) (e8ExpCLM x s v) +
        e8Bracket (e8ExpCLM x s u) (e8Bracket x (e8ExpCLM x s v)) := by
      have hj := e8Bracket_jacobi x (e8ExpCLM x s u) (e8ExpCLM x s v)
      have h1 : e8Bracket (e8ExpCLM x s u) (e8Bracket (e8ExpCLM x s v) x) = -e8Bracket (e8ExpCLM x s u) (e8Bracket x (e8ExpCLM x s v)) := by
        rw [e8Bracket_skew (e8ExpCLM x s v) x, show ∀ a b, e8Bracket a (-b) = -e8Bracket a b from fun a b => by simpa using e8Bracket_smul_right (-1) a b]
      have h2 : e8Bracket (e8ExpCLM x s v) (e8Bracket x (e8ExpCLM x s u)) = -e8Bracket (e8Bracket x (e8ExpCLM x s u)) (e8ExpCLM x s v) := e8Bracket_skew _ _
      rw [h1, h2] at hj; exact eq_of_sub_eq_zero (by rw [← hj]; abel)
    rw [hjac, Pi.add_apply, e8Bracket_expand (e8Bracket x (e8ExpCLM x s u)), e8Bracket_expand (e8ExpCLM x s u)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  let G : ℝ → Vec248R := fun s => e8ExpCLM x (-s) (W s)
  have hG (s : ℝ) : HasDerivAt G 0 s := ((hasDerivAt_e8ExpCLM_neg x s).clm_apply (hW s)).congr_deriv
    (by change -(e8ExpCLM x (-s) (e8Bracket x (W s))) + e8ExpCLM x (-s) (e8Bracket x (W s)) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hG s).differentiableAt) (fun s => (hG s).deriv) t 0
  rw [show G 0 = e8Bracket u v by simp [G, W, e8ExpCLM_zero]] at hconst
  have h1 := congrArg (e8ExpCLM x t) hconst
  rw [show e8ExpCLM x t (G t) = W t by change (e8ExpCLM x t * e8ExpCLM x (-t)) (W t) = W t; rw [← e8ExpCLM_add, add_neg_cancel, e8ExpCLM_zero]; rfl] at h1; exact h1

def e8ExpMat (x : Vec248R) (t : ℝ) : Mat248R := Matrix.of fun i j => e8ExpCLM x t (Pi.single j 1) i

lemma e8ExpMat_mulVec (x : Vec248R) (t : ℝ) (v : Vec248R) : e8ExpMat x t *ᵥ v = e8ExpCLM x t v := by
  have hv : v = ∑ j : Fin 248, v j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp_rw [map_smul]; funext i; simp [e8ExpMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma e8ExpMat_mem_orth (x : Vec248R) (t : ℝ) : e8ExpMat x t ∈ Matrix.orthogonalGroup (Fin 248) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := e8ExpCLM_dot x (Pi.single j 1) (Pi.single i 1) t
  rw [← e8ExpMat_mulVec, ← e8ExpMat_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

/-- **Concrete Lie Exponential Map `e8Exp : e₈^{comp} → ℝ → CompactE8`** (`t ↦ exp(t • ad x)`). -/
def e8Exp (x : Vec248R) (t : ℝ) : CompactE8 :=
  ⟨⟨e8ExpMat x t, e8ExpMat_mem_orth x t⟩, fun u v => by rw [e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpMat_mulVec]; exact e8ExpCLM_bracket x u v t⟩

theorem e8Exp_zero (x : Vec248R) : e8Exp x 0 = 1 := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
  change e8ExpMat x 0 *ᵥ Pi.single j 1 = (1 : Mat248R) *ᵥ Pi.single j 1
  rw [e8ExpMat_mulVec, e8ExpCLM_zero, Matrix.one_mulVec]; rfl

theorem e8Exp_add (x : Vec248R) (s t : ℝ) : e8Exp x (s + t) = e8Exp x s * e8Exp x t :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change e8ExpMat x (s + t) *ᵥ Pi.single j 1 = (e8ExpMat x s * e8ExpMat x t) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpMat_mulVec, e8ExpCLM_add]; rfl

/-- **Exact Trivial Center of `CompactE8` (`Z(E₈) = {1}`):** every central element is `1`. -/
theorem compactE8_center_trivial (g : CompactE8) (hg : g ∈ Subgroup.center CompactE8) : g = 1 := by
  have hcomm_ad (x y : Vec248R) : g.1.1 *ᵥ e8Bracket x y = e8Bracket x (g.1.1 *ᵥ y) := funext fun i => by
    have hL : HasDerivAt (fun t => (g.1.1 *ᵥ e8ExpCLM x t y) i) ((g.1.1 *ᵥ e8Bracket x y) i) 0 := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.mp (hasDerivAt_e8ExpCLM_apply x y 0) j).const_mul (g.1.1 i j)
      simpa [Matrix.mulVec, dotProduct, e8ExpCLM_zero] using hs
    have hR : HasDerivAt (fun t => e8ExpCLM x t (g.1.1 *ᵥ y) i) (e8Bracket x (g.1.1 *ᵥ y) i) 0 := by
      simpa [e8ExpCLM_zero] using hasDerivAt_pi.mp (hasDerivAt_e8ExpCLM_apply x (g.1.1 *ᵥ y) 0) i
    have heq : (fun t => (g.1.1 *ᵥ e8ExpCLM x t y) i) = fun t => e8ExpCLM x t (g.1.1 *ᵥ y) i := funext fun t => by
      have hc := congrFun (congrArg (fun f : CompactE8 => f.1.1 *ᵥ y) (Subgroup.mem_center_iff.mp hg (e8Exp x t)).symm) i
      change ((g.1.1 * e8ExpMat x t) *ᵥ y) i = ((e8ExpMat x t * g.1.1) *ᵥ y) i at hc
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e8ExpMat_mulVec, e8ExpMat_mulVec] at hc; exact hc
    rw [heq] at hL; exact hL.unique hR
  have hfix (x : Vec248R) : g.1.1 *ᵥ x = x := sub_eq_zero.mp <| e8Bracket_centerless (g.1.1 *ᵥ x - x) fun u => by
    have h1 := g.2 x (g.1.1ᵀ *ᵥ u); have h2 := hcomm_ad x (g.1.1ᵀ *ᵥ u)
    have hgu : g.1.1 *ᵥ (g.1.1ᵀ *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec]
    rw [hgu] at h1 h2
    rw [sub_eq_add_neg, e8Bracket_add_left, show e8Bracket (-x) u = -e8Bracket x u by simpa using e8Bracket_smul_left (-1) x u,
      h1, h2, add_neg_cancel]
  exact Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change g.1.1 *ᵥ Pi.single j 1 = (1 : Mat248R) *ᵥ Pi.single j 1; rw [hfix, Matrix.one_mulVec]

theorem compactE8_center_eq_bot : Subgroup.center CompactE8 = ⊥ :=
  eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (compactE8_center_trivial g hg)

/-! ### 2. Concrete Chevalley Involution `e8ChevalleyInv ∈ CompactE8` (`tr = -8`) -/

def e8ChevSign (idx : Fin 248) : ℝ :=
  match e8IdxEquiv248.symm idx with | Sum.inl _ => -1 | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => -1
def e8ChevalleyMat : Mat248R := Matrix.diagonal e8ChevSign

private lemma e8ChevalleyMat_mulVec_fromReal (x : Vec248R) :
    e8FromReal (e8ChevalleyMat *ᵥ x) = (fun k => -(e8FromReal x).1 k, fun α => (e8FromReal x).2 (negE8Root α)) := by
  have hc (k : Fin 8) : e8CartanPart (e8ChevalleyMat *ᵥ x) k = -e8CartanPart x k := by simp [e8CartanPart, e8ChevalleyMat, e8ChevSign, Matrix.mulVec_diagonal]
  have hu (r : E8PosRoot) : e8UPart (e8ChevalleyMat *ᵥ x) r = e8UPart x r := by simp [e8UPart, e8ChevalleyMat, e8ChevSign, Matrix.mulVec_diagonal]
  have hv (r : E8PosRoot) : e8VPart (e8ChevalleyMat *ᵥ x) r = -e8VPart x r := by simp [e8VPart, e8ChevalleyMat, e8ChevSign, Matrix.mulVec_diagonal]
  ext i; · simp [e8FromReal, hc]
  · simp only [e8FromReal]; by_cases h : isPosE8Root i
    · rw [dif_pos h, dif_neg (isPosE8Root_not_neg h)]; simp [hu, hv, sub_eq_add_neg]
    · rw [dif_neg h, dif_pos (isPosE8Root_neg_of_not h)]; simp [hu, hv, sub_eq_add_neg]

private lemma e8ChevalleyMat_mem_orth : e8ChevalleyMat ∈ Matrix.orthogonalGroup (Fin 248) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, e8ChevalleyMat, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs
  · simp only [e8ChevSign]; cases e8IdxEquiv248.symm i with | inl _ => norm_num | inr r => cases r <;> norm_num
  · rfl

/-- Concrete Chevalley involution `e8ChevalleyInv ∈ CompactE8` (`H_i ↦ -H_i, U_r ↦ U_r, V_r ↦ -V_r`). -/
def e8ChevalleyInv : CompactE8 :=
  ⟨⟨e8ChevalleyMat, e8ChevalleyMat_mem_orth⟩, fun x y => e8FromReal_injective <| by
    rw [e8FromReal_e8Bracket, e8ChevalleyMat_mulVec_fromReal, e8ChevalleyMat_mulVec_fromReal, e8ChevalleyMat_mulVec_fromReal, e8FromReal_e8Bracket]
    ext i
    · simp only [e8CBracket, neg_neg]; rw [← Equiv.sum_comp negE8RootEquiv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [negE8RootEquiv_apply, negE8Root_negE8Root, show halfVec ℂ (negE8Root α).1 i = -halfVec ℂ α.1 i by simp [halfVec, neg_div]]; ring
    · simp only [e8CBracket]
      have hdot (v : Fin 8 → ℂ) : ∑ k : Fin 8, halfVec ℂ i.1 k * (-v k) = ∑ k : Fin 8, halfVec ℂ (negE8Root i).1 k * v k :=
        Finset.sum_congr rfl fun k _ => by simp [halfVec, neg_div]
      have hrr : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then
            (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (e8FromReal x).2 (negE8Root α) * (e8FromReal y).2 (negE8Root ⟨i.1 - α.1, h, trivial⟩) else 0) =
          ∑ α : E8Root, if h : isE8Vec ((negE8Root i).1 - α.1) then
            (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ ((negE8Root i).1 - α.1)) : ℂ) * (e8FromReal x).2 α * (e8FromReal y).2 ⟨(negE8Root i).1 - α.1, h, trivial⟩ else 0 := by
        symm; rw [← Equiv.sum_comp negE8RootEquiv]; refine Finset.sum_congr rfl fun α _ => ?_
        have hiff : isE8Vec ((negE8Root i).1 - (negE8RootEquiv α).1) ↔ isE8Vec (i.1 - α.1) := by
          change isE8Vec (-i.1 - -α.1) ↔ isE8Vec (i.1 - α.1); rw [show -i.1 - -α.1 = -(i.1 - α.1) by abel]; exact ⟨fun h => by simpa using isE8Vec_neg h, isE8Vec_neg⟩
        split_ifs with h1 h2 h2
        · simp only [negE8RootEquiv_apply]
          rw [show e8EpsZ (e8CoordsZ (negE8Root α).1) (e8CoordsZ ((negE8Root i).1 - (negE8Root α).1)) = e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) by
                rw [negE8Root_val, negE8Root_val, show -i.1 - -α.1 = -(i.1 - α.1) by abel, e8CoordsZ_neg α.2.1, e8CoordsZ_neg h2, e8EpsZ_neg_left, e8EpsZ_neg_right],
            show (⟨(negE8Root i).1 - (negE8Root α).1, h1, trivial⟩ : E8Root) = negE8Root ⟨i.1 - α.1, h2, trivial⟩ from Subtype.ext (by change -i.1 - -α.1 = -(i.1 - α.1); abel)]
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      rw [hdot, hdot, hrr]⟩

theorem e8ChevalleyInv_sq : e8ChevalleyInv ^ 2 = 1 := by
  rw [sq]; apply Subtype.ext; apply Subtype.ext; change e8ChevalleyMat * e8ChevalleyMat = 1
  have hT : e8ChevalleyMatᵀ = e8ChevalleyMat := Matrix.diagonal_transpose e8ChevSign
  conv_lhs => arg 1; rw [← hT]
  exact orth_t_mul e8ChevalleyInv.1

theorem e8ChevalleyInv_trace : e8ChevalleyInv.1.1.trace = -8 := by
  change (Matrix.diagonal e8ChevSign).trace = -8
  rw [Matrix.trace_diagonal, ← Equiv.sum_comp e8IdxEquiv248]; simp [Fintype.sum_sum_type, e8ChevSign, card_e8PosRoot]

theorem e8ChevalleyInv_ne_one : e8ChevalleyInv ≠ 1 := fun h => by
  have ht := congrArg (fun g : CompactE8 => g.1.1.trace) h; rw [e8ChevalleyInv_trace] at ht; simp [Matrix.trace_one] at ht; norm_num at ht

/-! ### 3. Rank-8 Maximal Torus `e8Torus`, `e8Char248` Matching, Weyl Inversion, and `so(16)` / `Spin(16)/ℤ₂` Branching -/

def e8TorusAct (φ : Fin 8 → ℝ) (x : Vec248R) : Vec248R :=
  e8MkVec (e8CartanPart x)
    (fun r => Real.cos (dotProduct (halfVec ℝ r.1.1) φ) * e8UPart x r - Real.sin (dotProduct (halfVec ℝ r.1.1) φ) * e8VPart x r)
    (fun r => Real.sin (dotProduct (halfVec ℝ r.1.1) φ) * e8UPart x r + Real.cos (dotProduct (halfVec ℝ r.1.1) φ) * e8VPart x r)

private lemma e8FromReal_e8TorusAct (φ : Fin 8 → ℝ) (x : Vec248R) :
    e8FromReal (e8TorusAct φ x) =
      ((e8FromReal x).1, fun α => Complex.exp (((dotProduct (halfVec ℝ α.1) φ : ℝ) : ℂ) * Complex.I) * (e8FromReal x).2 α) := by
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
  have hexp (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ext i; · simp [e8FromReal, e8TorusAct]
  · simp only [e8FromReal, e8TorusAct, e8UPart_mk, e8VPart_mk]
    by_cases h : isPosE8Root i
    · rw [dif_pos h, dif_pos h, hexp]; field_simp [hne]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
      linear_combination -(Real.sin (halfVec ℝ i.1 ⬝ᵥ φ) : ℂ) * (e8VPart x ⟨i, h⟩ : ℂ) * Complex.I_sq
    · rw [dif_neg h, dif_neg h]
      have hnd : dotProduct (halfVec ℝ i.1) φ = -dotProduct (halfVec ℝ (negE8Root i).1) φ := by simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]
      rw [hnd, hexp, Real.cos_neg, Real.sin_neg]; field_simp [hne]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      linear_combination -(Real.sin (halfVec ℝ (negE8Root i).1 ⬝ᵥ φ) : ℂ) * (e8VPart x ⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : ℂ) * Complex.I_sq

def e8TorusRawMat (φ : Fin 8 → ℝ) : Mat248R := Matrix.of fun i j => e8TorusAct φ (Pi.single j 1) i

lemma e8TorusRawMat_mulVec (φ : Fin 8 → ℝ) (x : Vec248R) : e8TorusRawMat φ *ᵥ x = e8TorusAct φ x := by
  have hadd (a b : Vec248R) : e8TorusAct φ (a + b) = e8TorusAct φ a + e8TorusAct φ b := e8FromReal_injective <| by
    rw [e8FromReal_e8TorusAct, e8FromReal_add, e8FromReal_add, e8FromReal_e8TorusAct, e8FromReal_e8TorusAct]; ext i; · rfl
    · simp [mul_add]
  have hsmul (c : ℝ) (a : Vec248R) : e8TorusAct φ (c • a) = c • e8TorusAct φ a := e8FromReal_injective <| by
    rw [e8FromReal_e8TorusAct, e8FromReal_smul, e8FromReal_smul, e8FromReal_e8TorusAct]; ext i; · rfl
    · simp; ring
  have hsum : ∀ (s : Finset (Fin 248)) (f : Fin 248 → Vec248R), e8TorusAct φ (∑ j ∈ s, f j) = ∑ j ∈ s, e8TorusAct φ (f j) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; exact e8FromReal_injective (by simp only [Finset.sum_empty, e8FromReal_e8TorusAct, e8FromReal_zero]; ext i <;> simp)
    | insert a t ha ih => intro f; rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  have hx : x = ∑ j : Fin 248, x j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, hsum]
  simp_rw [hsmul]; funext i; simp [e8TorusRawMat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma e8TorusRawMat_zero : e8TorusRawMat 0 = 1 := Matrix.ext_of_mulVec_single fun j => e8FromReal_injective <| by
  rw [e8TorusRawMat_mulVec, Matrix.one_mulVec, e8FromReal_e8TorusAct]; ext i <;> simp

private lemma e8TorusRawMat_add (φ ψ : Fin 8 → ℝ) : e8TorusRawMat (φ + ψ) = e8TorusRawMat φ * e8TorusRawMat ψ :=
  Matrix.ext_of_mulVec_single fun j => e8FromReal_injective <| by
    rw [← Matrix.mulVec_mulVec, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec,
      e8FromReal_e8TorusAct, e8FromReal_e8TorusAct, e8FromReal_e8TorusAct]
    ext i; · rfl
    · simp only [dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]; ring

private lemma e8Torus_exp_cancel (φ : Fin 8 → ℝ) (α : E8Root) (a b : ℂ) :
    (Complex.exp (((dotProduct (halfVec ℝ α.1) φ : ℝ) : ℂ) * Complex.I) * a) *
      (Complex.exp (((dotProduct (halfVec ℝ (negE8Root α).1) φ : ℝ) : ℂ) * Complex.I) * b) = a * b := by
  have hnd : dotProduct (halfVec ℝ (negE8Root α).1) φ = -dotProduct (halfVec ℝ α.1) φ := by simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]
  rw [hnd, Complex.ofReal_neg, neg_mul]
  calc (Complex.exp (↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I) * a) * (Complex.exp (-(↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I)) * b)
      = (Complex.exp (↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I) * Complex.exp (-(↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I))) * (a * b) := by ring
    _ = a * b := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma e8TorusRawMat_mem_orth (φ : Fin 8 → ℝ) : e8TorusRawMat φ ∈ Matrix.orthogonalGroup (Fin 248) ℝ := by
  have hdot (u v : Vec248R) : dotProduct (e8TorusRawMat φ *ᵥ u) (e8TorusRawMat φ *ᵥ v) = dotProduct u v := by
    apply Complex.ofReal_injective; apply neg_injective
    rw [← e8CForm_e8FromReal, ← e8CForm_e8FromReal, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec, e8FromReal_e8TorusAct, e8FromReal_e8TorusAct]
    unfold e8CForm; congr 1; exact Finset.sum_congr rfl fun α _ => e8Torus_exp_cancel φ α _ _
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

/-- Concrete rank-8 maximal torus in Euclidean Cartan coordinates `φ : Fin 8 → ℝ`. -/
def e8TorusRaw (φ : Fin 8 → ℝ) : CompactE8 :=
  ⟨⟨e8TorusRawMat φ, e8TorusRawMat_mem_orth φ⟩, fun x y => e8FromReal_injective <| by
    rw [e8FromReal_e8Bracket, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec, e8TorusRawMat_mulVec,
      e8FromReal_e8TorusAct, e8FromReal_e8TorusAct, e8FromReal_e8TorusAct, e8FromReal_e8Bracket]
    ext i
    · simp only [e8CBracket]; congr 1; exact Finset.sum_congr rfl fun α _ => by rw [e8Torus_exp_cancel φ α]
    · simp only [e8CBracket, mul_add, mul_sub, Finset.mul_sum]
      have hrr : (∑ α : E8Root, if h : isE8Vec (i.1 - α.1) then
            (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) *
              (Complex.exp (↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I) * (e8FromReal x).2 α) *
              (Complex.exp (↑(halfVec ℝ (i.1 - α.1) ⬝ᵥ φ) * Complex.I) * (e8FromReal y).2 ⟨i.1 - α.1, h, trivial⟩) else 0) =
          ∑ α : E8Root, Complex.exp (↑(halfVec ℝ i.1 ⬝ᵥ φ) * Complex.I) *
            if h : isE8Vec (i.1 - α.1) then
              (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (e8FromReal x).2 α * (e8FromReal y).2 ⟨i.1 - α.1, h, trivial⟩ else 0 := by
        refine Finset.sum_congr rfl fun α _ => ?_; split_ifs with h
        · have hadd : dotProduct (halfVec ℝ α.1) φ + dotProduct (halfVec ℝ (i.1 - α.1)) φ = dotProduct (halfVec ℝ i.1) φ := by
            simp only [dotProduct, halfVec, Pi.sub_apply, Int.cast_sub, sub_div, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [show (e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) *
              (Complex.exp (↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I) * (e8FromReal x).2 α) *
              (Complex.exp (↑(halfVec ℝ (i.1 - α.1) ⬝ᵥ φ) * Complex.I) * (e8FromReal y).2 ⟨i.1 - α.1, h, trivial⟩) =
              (Complex.exp (↑(halfVec ℝ α.1 ⬝ᵥ φ) * Complex.I) * Complex.exp (↑(halfVec ℝ (i.1 - α.1) ⬝ᵥ φ) * Complex.I)) *
              ((e8EpsZ (e8CoordsZ α.1) (e8CoordsZ (i.1 - α.1)) : ℂ) * (e8FromReal x).2 α * (e8FromReal y).2 ⟨i.1 - α.1, h, trivial⟩) by ring,
            ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, hadd]
        · simp
      rw [hrr]; ring⟩

/-- Exponential realization of the maximal torus: `e8TorusRaw φ = e8Exp (e8OfCartan φ) 1`. -/
theorem e8TorusRaw_eq_e8Exp (φ : Fin 8 → ℝ) : e8TorusRaw φ = e8Exp (e8OfCartan φ) 1 := by
  apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
  change e8TorusRawMat φ *ᵥ Pi.single j 1 = e8ExpMat (e8OfCartan φ) 1 *ᵥ Pi.single j 1
  rw [e8TorusRawMat_mulVec, e8ExpMat_mulVec]
  let u : Vec248R := Pi.single j 1
  let F : ℝ → Vec248R := fun s => e8ExpCLM (e8OfCartan φ) (-s) (e8TorusAct (s • φ) u)
  have hT (s : ℝ) : HasDerivAt (fun t => e8TorusAct (t • φ) u) (e8Bracket (e8OfCartan φ) (e8TorusAct (s • φ) u)) s := by
    have hbr (y : Vec248R) : e8Bracket (e8OfCartan φ) y =
        e8MkVec 0 (fun r => -(dotProduct (halfVec ℝ r.1.1) φ) * e8VPart y r) (fun r => (dotProduct (halfVec ℝ r.1.1) φ) * e8UPart y r) := by
      apply e8FromReal_injective; rw [e8FromReal_e8Bracket]
      have h0 : (e8FromReal (e8OfCartan φ)).2 = 0 := funext fun α => by simp [e8FromReal, e8OfCartan]
      ext i
      · simp only [e8CBracket, h0]; simp [e8FromReal]
      · simp only [e8CBracket, h0, Pi.zero_apply, mul_zero, zero_mul, sub_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
        have hdot : ∑ k : Fin 8, halfVec ℂ i.1 k * (e8FromReal (e8OfCartan φ)).1 k = ((dotProduct (halfVec ℝ i.1) φ : ℝ) : ℂ) * Complex.I := by
          simp only [e8FromReal, e8OfCartan, e8CartanPart_mk, dotProduct, halfVec, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (Real.sqrt 2 : ℝ) ≠ 0)
        rw [hdot]; simp only [e8FromReal, e8UPart_mk, e8VPart_mk]
        by_cases h : isPosE8Root i
        · rw [dif_pos h, dif_pos h]; field_simp [hne]; push_cast
          linear_combination ((halfVec ℝ i.1 ⬝ᵥ φ : ℝ) : ℂ) * (e8VPart y ⟨i, h⟩ : ℂ) * Complex.I_sq
        · rw [dif_neg h, dif_neg h, show dotProduct (halfVec ℝ i.1) φ = -dotProduct (halfVec ℝ (negE8Root i).1) φ by simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]]
          field_simp [hne]; push_cast
          linear_combination ((halfVec ℝ (negE8Root i).1 ⬝ᵥ φ : ℝ) : ℂ) * (e8VPart y ⟨negE8Root i, isPosE8Root_neg_of_not h⟩ : ℂ) * Complex.I_sq
    refine hasDerivAt_pi.mpr fun idx => ?_
    rw [hbr]; simp only [e8TorusAct, e8MkVec, e8UPart_mk, e8VPart_mk, dotProduct_smul, smul_eq_mul]
    cases e8IdxEquiv248.symm idx with
    | inl k => exact hasDerivAt_const s (e8CartanPart u k)
    | inr p => cases p with
      | inl r =>
        set ω : ℝ := dotProduct (halfVec ℝ r.1.1) φ
        refine ((((Real.hasDerivAt_cos (s * ω)).comp s ((hasDerivAt_id s).mul_const ω)).mul_const (e8UPart u r)).sub
          (((Real.hasDerivAt_sin (s * ω)).comp s ((hasDerivAt_id s).mul_const ω)).mul_const (e8VPart u r))).congr_deriv ?_; simp; ring
      | inr r =>
        set ω : ℝ := dotProduct (halfVec ℝ r.1.1) φ
        refine ((((Real.hasDerivAt_sin (s * ω)).comp s ((hasDerivAt_id s).mul_const ω)).mul_const (e8UPart u r)).add
          (((Real.hasDerivAt_cos (s * ω)).comp s ((hasDerivAt_id s).mul_const ω)).mul_const (e8VPart u r))).congr_deriv ?_; simp; ring
  have hF (s : ℝ) : HasDerivAt F 0 s := ((hasDerivAt_e8ExpCLM_neg (e8OfCartan φ) s).clm_apply (hT s)).congr_deriv
    (by change -(e8ExpCLM (e8OfCartan φ) (-s) (e8Bracket (e8OfCartan φ) (e8TorusAct (s • φ) u))) + e8ExpCLM (e8OfCartan φ) (-s) (e8Bracket (e8OfCartan φ) (e8TorusAct (s • φ) u)) = 0; simp)
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) 1 0
  rw [show F 0 = u by simp only [F, neg_zero, zero_smul, e8ExpCLM_zero]; change e8TorusAct 0 u = u; rw [← e8TorusRawMat_mulVec, e8TorusRawMat_zero, Matrix.one_mulVec]] at hconst
  have h1 := congrArg (e8ExpCLM (e8OfCartan φ) 1) hconst
  rw [show e8ExpCLM (e8OfCartan φ) 1 (F 1) = e8TorusAct φ u by change (e8ExpCLM (e8OfCartan φ) 1 * e8ExpCLM (e8OfCartan φ) (-1)) (e8TorusAct ((1 : ℝ) • φ) u) = _; rw [← e8ExpCLM_add, add_neg_cancel, e8ExpCLM_zero, one_smul]; rfl] at h1; exact h1

/-- Concrete realization of the Weyl element `-1 ∈ W(E₈)` inside `CompactE8`. -/
theorem e8ChevalleyInv_conj_e8TorusRaw (φ : Fin 8 → ℝ) :
    e8ChevalleyInv * e8TorusRaw φ * e8ChevalleyInv⁻¹ = e8TorusRaw (-φ) := by
  have hinv : e8ChevalleyInv⁻¹ = e8ChevalleyInv := inv_eq_of_mul_eq_one_right (by simpa [sq] using e8ChevalleyInv_sq)
  rw [hinv]; apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro j
  apply e8FromReal_injective
  change e8FromReal ((e8ChevalleyMat * e8TorusRawMat φ * e8ChevalleyMat) *ᵥ Pi.single j 1) =
    e8FromReal (e8TorusRawMat (-φ) *ᵥ Pi.single j 1)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e8ChevalleyMat_mulVec_fromReal,
    e8TorusRawMat_mulVec, e8TorusRawMat_mulVec, e8FromReal_e8TorusAct, e8FromReal_e8TorusAct, e8ChevalleyMat_mulVec_fromReal]
  ext i; · simp
  · simp only [negE8Root_negE8Root]
    rw [show dotProduct (halfVec ℝ (negE8Root i).1) φ = dotProduct (halfVec ℝ i.1) (-φ) by simp [dotProduct, halfVec, neg_div]]

theorem e8TorusRaw_trace (φ : Fin 8 → ℝ) :
    (e8TorusRaw φ).1.1.trace = 8 + ∑ r : E8PosRoot, 2 * Real.cos (dotProduct (halfVec ℝ r.1.1) φ) := by
  change ∑ idx : Fin 248, e8TorusAct φ (Pi.single idx 1) idx = _
  rw [← Equiv.sum_comp e8IdxEquiv248]; simp only [Fintype.sum_sum_type]
  have h1 : (∑ k : Fin 8, e8TorusAct φ (Pi.single (e8IdxEquiv248 (Sum.inl k)) 1) (e8IdxEquiv248 (Sum.inl k))) = 8 := by
    simp [show ∀ k : Fin 8, e8TorusAct φ (Pi.single (e8IdxEquiv248 (Sum.inl k)) 1) (e8IdxEquiv248 (Sum.inl k)) = 1 from
      fun k => by change e8CartanPart (e8TorusAct φ _) k = 1; rw [e8TorusAct, e8CartanPart_mk]; simp [e8CartanPart]]
  have h2 : (∑ r : E8PosRoot, e8TorusAct φ (Pi.single (e8IdxEquiv248 (Sum.inr (Sum.inl r))) 1) (e8IdxEquiv248 (Sum.inr (Sum.inl r)))) =
      ∑ r : E8PosRoot, Real.cos (dotProduct (halfVec ℝ r.1.1) φ) := Finset.sum_congr rfl fun r _ => by
    change e8UPart (e8TorusAct φ _) r = _; rw [e8TorusAct, e8UPart_mk]; simp [e8UPart, e8VPart]
  have h3 : (∑ r : E8PosRoot, e8TorusAct φ (Pi.single (e8IdxEquiv248 (Sum.inr (Sum.inr r))) 1) (e8IdxEquiv248 (Sum.inr (Sum.inr r)))) =
      ∑ r : E8PosRoot, Real.cos (dotProduct (halfVec ℝ r.1.1) φ) := Finset.sum_congr rfl fun r _ => by
    change e8VPart (e8TorusAct φ _) r = _; rw [e8TorusAct, e8VPart_mk]; simp [e8UPart, e8VPart]
  rw [h1, h2, h3, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Explicit linear isomorphism `e8AngleFromCartan : ℝ⁸ ≃ₗ[ℝ] ℝ⁸` matching `e8Torus` to `CompactE8.e8Char248`. -/
def e8AngleFromCartan (θ : Fin 8 → ℝ) : Fin 8 → ℝ := fun i => ∑ j : Fin 8, halfVec ℝ (e8SimpleVec j) i * θ j
def e8CartanFromAngle (φ : Fin 8 → ℝ) : Fin 8 → ℝ := fun k => ∑ j : Fin 8, (CompactE8.e8Gram k j : ℝ) * dotProduct (halfVec ℝ (e8SimpleVec j)) φ

lemma e8AngleFromCartan_add (θ₁ θ₂ : Fin 8 → ℝ) : e8AngleFromCartan (θ₁ + θ₂) = e8AngleFromCartan θ₁ + e8AngleFromCartan θ₂ :=
  funext fun i => by simp only [e8AngleFromCartan, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma e8AngleFromCartan_zero : e8AngleFromCartan 0 = 0 := funext fun i => by simp [e8AngleFromCartan]
lemma e8AngleFromCartan_neg (θ : Fin 8 → ℝ) : e8AngleFromCartan (-θ) = -e8AngleFromCartan θ :=
  funext fun i => by simp [e8AngleFromCartan, Finset.sum_neg_distrib]

theorem e8CartanFromAngle_left_inv (θ : Fin 8 → ℝ) : e8CartanFromAngle (e8AngleFromCartan θ) = θ := by
  have hdot (j m : Fin 8) : dotProduct (halfVec ℝ (e8SimpleVec j)) (halfVec ℝ (e8SimpleVec m)) = (CompactE8.e8Cartan j m : ℝ) := by
    have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec j) (e8SimpleVec_isE8Vec m)
    have h4 : dotZ (e8SimpleVec j) (e8SimpleVec m) / 4 = CompactE8.e8Cartan j m := by fin_cases j <;> fin_cases m <;> decide
    simpa [dotProduct, h4] using h
  funext k; simp only [e8CartanFromAngle, e8AngleFromCartan, dotProduct]
  have hd (j : Fin 8) : ∑ i : Fin 8, halfVec ℝ (e8SimpleVec j) i * ∑ m : Fin 8, halfVec ℝ (e8SimpleVec m) i * θ m =
      ∑ m : Fin 8, (CompactE8.e8Cartan j m : ℝ) * θ m := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [← hdot j m, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hd, Finset.mul_sum]; rw [Finset.sum_comm]
  have hgm (m : Fin 8) : ∑ j : Fin 8, (CompactE8.e8Gram k j : ℝ) * (CompactE8.e8Cartan j m : ℝ) = if k = m then 1 else 0 := by
    have h := congrFun (congrFun CompactE8.e8Gram_mul_e8Cartan k) m; simp only [Matrix.mul_apply, Matrix.one_apply] at h; exact_mod_cast h
  calc ∑ m : Fin 8, ∑ j : Fin 8, (CompactE8.e8Gram k j : ℝ) * ((CompactE8.e8Cartan j m : ℝ) * θ m)
      = ∑ m : Fin 8, (∑ j : Fin 8, (CompactE8.e8Gram k j : ℝ) * (CompactE8.e8Cartan j m : ℝ)) * θ m :=
          Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = θ k := by simp [hgm]

def e8Torus (θ : Fin 8 → ℝ) : CompactE8 := e8TorusRaw (e8AngleFromCartan θ)
theorem e8Torus_zero : e8Torus 0 = 1 := Subtype.ext <| Subtype.ext <| by change e8TorusRawMat (e8AngleFromCartan 0) = 1; rw [e8AngleFromCartan_zero, e8TorusRawMat_zero]
theorem e8Torus_add (θ₁ θ₂ : Fin 8 → ℝ) : e8Torus (θ₁ + θ₂) = e8Torus θ₁ * e8Torus θ₂ := Subtype.ext <| Subtype.ext <| by
  change e8TorusRawMat (e8AngleFromCartan (θ₁ + θ₂)) = e8TorusRawMat _ * e8TorusRawMat _; rw [e8AngleFromCartan_add, e8TorusRawMat_add]
def e8TorusHom : Multiplicative (Fin 8 → ℝ) →* CompactE8 where
  toFun θ := e8Torus (Multiplicative.toAdd θ); map_one' := e8Torus_zero; map_mul' _ _ := e8Torus_add _ _
theorem e8ChevalleyInv_conj_e8Torus (θ : Fin 8 → ℝ) : e8ChevalleyInv * e8Torus θ * e8ChevalleyInv⁻¹ = e8Torus (-θ) := by
  simp only [e8Torus, e8AngleFromCartan_neg]; exact e8ChevalleyInv_conj_e8TorusRaw _

private def e8RootToWeight (α : E8Root) : Fin 8 → ℤ := CompactE8.e8Cartan *ᵥ e8CoordsZ α.1
private lemma e8RootToWeight_mem (α : E8Root) : e8RootToWeight α ∈ CompactE8.e8Roots := by
  rw [← CompactE8.e8_mem_roots_of_norm2, e8RootToWeight, Matrix.mulVec_mulVec, CompactE8.e8Gram_mul_e8Cartan, Matrix.one_mulVec,
    dotProduct_comm, e8CoordsZ_cartan_dot, rootDot_self]
private lemma e8RootToWeight_inj : Function.Injective e8RootToWeight := fun α β h => Subtype.ext <| by
  have hc : e8CoordsZ α.1 = e8CoordsZ β.1 := by simpa [e8RootToWeight, Matrix.mulVec_mulVec, CompactE8.e8Gram_mul_e8Cartan] using congrArg (CompactE8.e8Gram *ᵥ ·) h
  rw [e8_decomp_Z α.2.1, e8_decomp_Z β.2.1, hc]

private lemma e8RootToWeight_dot (α : E8Root) (θ : Fin 8 → ℝ) :
    dotProduct (halfVec ℝ α.1) (e8AngleFromCartan θ) = ∑ j : Fin 8, (e8RootToWeight α j : ℝ) * θ j := by
  have h1 (j : Fin 8) : (e8RootToWeight α j : ℝ) = dotProduct (halfVec ℝ α.1) (halfVec ℝ (e8SimpleVec j)) := by
    have hdot := dot_halfVec_eq_int ℝ α.2.1 (e8SimpleVec_isE8Vec j)
    have hcart : dotZ α.1 (e8SimpleVec j) / 4 = e8RootToWeight α j := by
      let sj : E8Root := ⟨e8SimpleVec j, e8SimpleVec_isE8Vec j, trivial⟩
      have hsj : e8CoordsZ sj.1 = Pi.single j 1 := e8CoordsZ_unique sj.2.1 (by
        rw [Finset.sum_eq_single j]; · simp [sj]
        · intro m _ hmj; simp [hmj]
        · intro h'; exact (h' (Finset.mem_univ _)).elim)
      have hsym : ∀ a b : Fin 8, CompactE8.e8Cartan a b = CompactE8.e8Cartan b a := by intro a b; fin_cases a <;> fin_cases b <;> decide
      have hcd := e8CoordsZ_cartan_dot α sj; rw [hsj] at hcd
      change rootDot α sj = (CompactE8.e8Cartan *ᵥ e8CoordsZ α.1) j
      rw [← hcd]; simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    simpa [dotProduct, hcart] using hdot.symm
  simp only [e8AngleFromCartan, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_; rw [h1 j, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma two_cos_eq_exp_add (x : ℝ) :
    2 * (Real.cos x : ℂ) = Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring

/-- **Exact `E₈` Adjoint Character Identity:** `Tr_{248}(e8Torus θ) = CompactE8.e8Char248 θ`. -/
theorem e8Torus_trace_eq_e8Char248 (θ : Fin 8 → ℝ) :
    ((e8Torus θ).1.1.trace : ℂ) = CompactE8.e8Char248 θ := by
  rw [e8Torus, e8TorusRaw_trace, CompactE8.e8Char248]
  have hbij : Function.Bijective (fun α : E8Root => (⟨e8RootToWeight α, e8RootToWeight_mem α⟩ : {c // c ∈ CompactE8.e8Roots})) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => e8RootToWeight_inj (congrArg Subtype.val h), by rw [e8Roots_card, Fintype.card_coe, CompactE8.card_e8Roots]⟩
  have hsumR : ∑ c ∈ CompactE8.e8Roots, torusChar 8 c θ = ∑ α : E8Root, Complex.exp (((dotProduct (halfVec ℝ α.1) (e8AngleFromCartan θ) : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_coe_sort, ← Equiv.sum_comp (Equiv.ofBijective _ hbij)]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Equiv.ofBijective_apply, torusChar, e8RootToWeight_dot, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, Finset.sum_mul, Complex.exp_sum]
  rw [hsumR, ← Equiv.sum_comp e8RootEquivBoolPos.symm, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_sum]
  refine congrArg ((8 : ℂ) + ·) (Finset.sum_congr rfl fun r _ => ?_)
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  simp only [e8RootEquivBoolPos, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true]
  rw [show dotProduct (halfVec ℝ (negE8Root r.1).1) (e8AngleFromCartan θ) = -dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ) by
    simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]]
  exact two_cos_eq_exp_add _

private lemma hammingWeight_not {n : ℕ} (f : FockState n) : hammingWeight (fun i => !f i) + hammingWeight f = n := by
  have h1 (g : FockState n) : hammingWeight g = ∑ i : Fin n, if g i = true then 1 else 0 := by simp [hammingWeight, Finset.sum_boole]
  rw [h1, h1, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => by cases f i <;> rfl]; simp

private lemma hammingWeight_snoc_t (t : FockState 7) : hammingWeight (Fin.snoc t true : FockState 8) = hammingWeight t + 1 := by
  have h1 (n : ℕ) (f : FockState n) : hammingWeight f = ∑ i : Fin n, if f i = true then 1 else 0 := by simp [hammingWeight, Finset.sum_boole]
  rw [h1, h1, Fin.sum_univ_castSucc, show (Fin.snoc t true : FockState 8) (Fin.last 7) = true by simp [Fin.snoc]]; simp [Fin.snoc_castSucc]

private def posChiralSplit : Bool × NegChiralState 7 → PosChiralState 8
  | (true, t) => ⟨Fin.snoc t.1 true, by change Even (hammingWeight _); rw [hammingWeight_snoc_t]; obtain ⟨m, hm⟩ := t.2; exact ⟨m + 1, by omega⟩⟩
  | (false, t) =>
      let s : FockState 8 := Fin.snoc t.1 true
      ⟨fun i => !s i, by
        change Even (hammingWeight (fun i => !s i))
        have hc : hammingWeight (fun i => !s i) + hammingWeight s = 8 := hammingWeight_not s
        have hs : hammingWeight s = hammingWeight t.1 + 1 := hammingWeight_snoc_t t.1
        have hle := hammingWeight_not t.1; obtain ⟨m, hm⟩ := t.2; exact ⟨3 - m, by omega⟩⟩

/-- **Concrete `so(16)` / `Spin(16)/ℤ₂` Trace Branching `248 = 120 ⊕ 128` on `e8TorusRaw φ`:**
splits the 248D adjoint trace into the 120D `so(16)` adjoint (`8 + 2·56`) plus the 128D positive-chirality
`Spin(16)/ℤ₂` half-spinor (`2·64`). -/
theorem e8TorusRaw_trace_so16_branching (φ : Fin 8 → ℝ) :
    (e8TorusRaw φ).1.1.trace =
      (8 + ∑ p : D8Pair, (2 * Real.cos (φ p.1.1 + φ p.1.2) + 2 * Real.cos (φ p.1.1 - φ p.1.2))) +
      (∑ s : PosChiralState 8, Real.cos (dotProduct (halfVec ℝ (spinorVec s.1)) φ)) := by
  rw [e8TorusRaw_trace, ← Equiv.sum_comp e8PosSplitEquiv.symm, Fintype.sum_sum_type, ← add_assoc]; congr 1
  · congr 1; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fintype.sum_bool]
    have hdot (b : Bool) : dotProduct (halfVec ℝ (e8PosSplitEquiv.symm (Sum.inl (p, b))).1.1) φ = (if b then φ p.1.1 else -φ p.1.1) + φ p.1.2 := by
      change ∑ i : Fin 8, halfVec ℝ (d8Vec (p, b, true)) i * φ i = _
      rw [Finset.sum_eq_add p.1.1 p.1.2 (ne_of_lt p.2) (fun j _ hj => by simp [halfVec, d8Vec, hj.1, hj.2]) (by simp) (by simp)]
      cases b <;> simp [halfVec, d8Vec, ne_of_lt p.2, ne_of_gt p.2]
    rw [hdot true, hdot false]; simp only [↓reduceIte, Bool.false_eq_true, sub_eq_add_neg]
    rw [show Real.cos (-φ p.1.1 + φ p.1.2) = Real.cos (φ p.1.1 + -φ p.1.2) by rw [← Real.cos_neg (φ p.1.1 + -φ p.1.2)]; congr 1; ring]
  · have hbij : Function.Bijective posChiralSplit := (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h; have h7 := congrFun (congrArg Subtype.val h) 7
      cases b₁ <;> cases b₂
      · exact congrArg (Prod.mk false) (Subtype.ext (funext fun i => by have hi := congrFun (congrArg Subtype.val h) i.castSucc; simp [posChiralSplit, Fin.snoc_castSucc] at hi; exact hi))
      · exfalso; simp [posChiralSplit, Fin.snoc] at h7
      · exfalso; simp [posChiralSplit, Fin.snoc] at h7
      · exact congrArg (Prod.mk true) (Subtype.ext (funext fun i => by have hi := congrFun (congrArg Subtype.val h) i.castSucc; simp [posChiralSplit, Fin.snoc_castSucc] at hi; exact hi)),
      by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, Fintype.card_subtype]
         simpa [chiralStates] using show 2 * (chiralStates 7 false).card = (chiralStates 8 true).card by rw [chiralStates_card (by decide), chiralStates_card (by decide)]; norm_num⟩
    rw [← Equiv.sum_comp (Equiv.ofBijective posChiralSplit hbij), Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hval : (e8PosSplitEquiv.symm (Sum.inr t)).1.1 = spinorVec (Fin.snoc t.1 true) := rfl
    have hneg : spinorVec (fun i : Fin 8 => !(Fin.snoc t.1 true : FockState 8) i) = -spinorVec (Fin.snoc t.1 true) :=
      funext fun i => by simp only [spinorVec, Pi.neg_apply]; by_cases hb : (Fin.snoc t.1 true : FockState 8) i = true <;> simp [hb]
    have hnd : dotProduct (halfVec ℝ (spinorVec (fun i : Fin 8 => !(Fin.snoc t.1 true : FockState 8) i))) φ =
        -dotProduct (halfVec ℝ (spinorVec (Fin.snoc t.1 true))) φ := by rw [hneg]; simp [dotProduct, halfVec, neg_div, Finset.sum_neg_distrib]
    simp only [hval, Equiv.ofBijective_apply, posChiralSplit, hnd, Real.cos_neg]; ring

/-! ### 4. Non-Vacuity Witnesses and Master Summary Theorem -/

theorem e8Torus_nontrivial : e8Torus ![Real.pi, 0, 0, 0, 0, 0, 0, 0] ≠ 1 := fun h => by
  have hc2 : e8CoordsZ (e8SimpleVec 2) = Pi.single 2 1 := e8CoordsZ_unique (e8SimpleVec_isE8Vec 2)
    (by rw [Finset.sum_eq_single 2 (fun _ _ hj => by simp [hj]) (by simp)]; simp)
  let r2 : E8PosRoot := ⟨⟨e8SimpleVec 2, e8SimpleVec_isE8Vec 2, trivial⟩, fun m => by rw [hc2]; simp [Pi.single_apply]; split_ifs <;> omega⟩
  have hr2 := congrArg (fun g : CompactE8 => e8UPart (g.1.1 *ᵥ e8BasisU r2) r2) h
  change e8UPart (e8TorusRawMat (e8AngleFromCartan ![Real.pi, 0, 0, 0, 0, 0, 0, 0]) *ᵥ e8BasisU r2) r2 = e8UPart ((1 : Mat248R) *ᵥ e8BasisU r2) r2 at hr2
  rw [e8TorusRawMat_mulVec, Matrix.one_mulVec] at hr2
  have hdot2 : dotProduct (halfVec ℝ r2.1.1) (e8AngleFromCartan ![Real.pi, 0, 0, 0, 0, 0, 0, 0]) = -Real.pi := by
    rw [e8RootToWeight_dot, Fin.sum_univ_eight]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    rw [show e8RootToWeight r2.1 0 = -1 by change (CompactE8.e8Cartan *ᵥ e8CoordsZ (e8SimpleVec 2)) 0 = -1; rw [hc2]; decide]; simp
  simp only [e8TorusAct, e8BasisU, e8UPart_mk, e8VPart_mk, Pi.single_eq_same, Pi.zero_apply, mul_one, mul_zero, sub_zero, hdot2, Real.cos_neg, Real.cos_pi] at hr2
  norm_num at hr2

/-- **Master Summary Theorem for the Concrete Compact Exceptional Lie Group `E₈ = Aut(e₈^{comp}) ⊂ O(248)`.** -/
theorem compact_e8_adjoint_group_master :
    IsClosed (CompactE8 : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) ∧
    (∀ μ : Measure CompactE8, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = e8HaarMeasure) ∧
    (∀ x y z : Vec248R, e8Bracket x x = 0 ∧ e8Bracket x y = -e8Bracket y x ∧
      e8Bracket x (e8Bracket y z) + e8Bracket y (e8Bracket z x) + e8Bracket z (e8Bracket x y) = 0 ∧
      dotProduct (e8Bracket x y) z = -dotProduct y (e8Bracket x z)) ∧
    (Subgroup.center CompactE8 = ⊥) ∧
    (e8ChevalleyInv ^ 2 = 1 ∧ e8ChevalleyInv ≠ 1 ∧ e8ChevalleyInv.1.1.trace = -8) ∧
    (∀ θ : Fin 8 → ℝ, e8ChevalleyInv * e8Torus θ * e8ChevalleyInv⁻¹ = e8Torus (-θ)) ∧
    (∀ φ : Fin 8 → ℝ, e8TorusRaw φ = e8Exp (e8OfCartan φ) 1) ∧
    (∀ θ : Fin 8 → ℝ, ((e8Torus θ).1.1.trace : ℂ) = CompactE8.e8Char248 θ) ∧
    (∀ φ : Fin 8 → ℝ, (e8TorusRaw φ).1.1.trace =
      (8 + ∑ p : D8Pair, (2 * Real.cos (φ p.1.1 + φ p.1.2) + 2 * Real.cos (φ p.1.1 - φ p.1.2))) +
      (∑ s : PosChiralState 8, Real.cos (dotProduct (halfVec ℝ (spinorVec s.1)) φ))) ∧
    ((e8Torus 0).1.1.trace = 248 ∧ e8Torus ![Real.pi, 0, 0, 0, 0, 0, 0, 0] ≠ 1) :=
  ⟨isClosed_compactE8, fun μ _ _ => e8HaarMeasure_unique μ,
   fun x y z => ⟨e8Bracket_self x, e8Bracket_skew x y, e8Bracket_jacobi x y z, dotProduct_e8Bracket_skew x y z⟩,
   compactE8_center_eq_bot,
   ⟨e8ChevalleyInv_sq, e8ChevalleyInv_ne_one, e8ChevalleyInv_trace⟩,
   e8ChevalleyInv_conj_e8Torus, e8TorusRaw_eq_e8Exp, e8Torus_trace_eq_e8Char248,
   e8TorusRaw_trace_so16_branching,
   ⟨by rw [e8Torus_zero]; simp [Matrix.trace_one], e8Torus_nontrivial⟩⟩

end
end EverythingIsALie.CompactLie.E8Group
