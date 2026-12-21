/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.FreudenthalBase

/-!
# 56D Complex Freudenthal Space, Quartic Invariant `I₄`, Compact `E₇ ⊂ USp(56)`, and Haar Measure

Foundational layer for the compact exceptional Lie group `CompactE7`:
1. Complexified octonion alternativity, composition law, and middle Moufang identity on `OctC`,
   together with the Freudenthal adjoint `albertSharpC` (`X♯`) on `J₃(𝕆)_ℂ`, satisfying
   `X ∘ X♯ = det(X) · I₃`, `(X♯)♯ = det(X) · X`, polarization, and `E₆`-equivariance
   `(U X)♯ = Ū (X♯)`.
2. 56D complex Freudenthal space `ℂ⁵⁶ ≅ ℂ ⊕ J₃(𝕆)_ℂ ⊕ J₃(𝕆)_ℂ ⊕ ℂ`, the nondegenerate
   skew-symmetric symplectic form `freudSymp` (`ω₅₆`), and the degree-4 Freudenthal quartic
   invariant `freudQuartic` (`I₄`).
3. `CompactE7` as the closed subgroup of `Matrix.unitaryGroup (Fin 56) ℂ` preserving both
   `freudSymp` and `freudQuartic`, its compact Hausdorff second-countable topological group
   structure, and its unique canonical bi-invariant Mathlib Haar probability measure
   `e7HaarMeasure`.
-/

namespace EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
noncomputable section

abbrev Vec56C := Fin 56 → ℂ
abbrev Mat56C := Matrix (Fin 56) (Fin 56) ℂ
abbrev Freud56 := ℂ × Vec27C × Vec27C × ℂ

/-! ### 1. Complexified Octonion Identities and Freudenthal Adjoint `albertSharpC` on `J₃(𝕆)_ℂ` -/

lemma octCrossC_left_alt (u v : Vec7C) : octCrossC u (octCrossC u v) = dotProduct u v • u - dotProduct u u • v := by
  have hpol (a b c : Vec7R) : octCross a (octCross b c) + octCross b (octCross a c) =
      dotProduct a c • b + dotProduct b c • a - (2 * dotProduct a b) • c := by
    have h := octCross_left_alt (a + b) c
    rw [octCross_add_left, octCross_add_left, octCross_add_right, octCross_add_right, octCross_left_alt, octCross_left_alt,
      add_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a] at h
    ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linarith
  have hofR (a b : Vec7R) : dotProduct (fun i : Fin 7 => (a i : ℂ)) (fun i => (b i : ℂ)) = ((dotProduct a b : ℝ) : ℂ) := by
    simp [dotProduct]
  let ur : Vec7R := fun i => (u i).re; let ui : Vec7R := fun i => (u i).im
  let vr : Vec7R := fun i => (v i).re; let vi : Vec7R := fun i => (v i).im
  have hu : u = (fun i => (ur i : ℂ)) + Complex.I • (fun i => (ui i : ℂ)) :=
    funext fun i => by simp only [ur, ui, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]; exact (Complex.re_add_im (u i)).symm
  have hv : v = (fun i => (vr i : ℂ)) + Complex.I • (fun i => (vi i : ℂ)) :=
    funext fun i => by simp only [vr, vi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I]; exact (Complex.re_add_im (v i)).symm
  rw [hu, hv]
  simp only [octCrossC_add_left, octCrossC_add_right, octCrossC_smul_left, octCrossC_smul_right, octCrossC_ofReal,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hofR, smul_eq_mul]
  ext k
  have h1 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (octCross_left_alt ur vr) k)
  have h2 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (octCross_left_alt ur vi) k)
  have h3 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (octCross_left_alt ui vr) k)
  have h4 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (octCross_left_alt ui vi) k)
  have h5 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (hpol ur ui vr) k)
  have h6 := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (hpol ur ui vi) k)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, dotProduct_comm ui ur] at h1 h2 h3 h4 h5 h6 ⊢
  linear_combination h1 + Complex.I * h2 - h3 - Complex.I * h4 + Complex.I * h5 - h6 +
    Complex.I_sq * (((octCross ui (octCross ui vr) k : ℂ) + Complex.I * (octCross ui (octCross ui vi) k : ℂ)) +
      (octCross ur (octCross ui vi) k : ℂ) + (octCross ui (octCross ur vi) k : ℂ) -
      Complex.ofReal (dotProduct ui vr) * (ui k : ℂ) + Complex.ofReal (dotProduct ui ui) * (vr k : ℂ) -
      Complex.I * Complex.ofReal (dotProduct ui vi) * (ui k : ℂ) + Complex.I * Complex.ofReal (dotProduct ui ui) * (vi k : ℂ) -
      Complex.ofReal (dotProduct ur vi) * (ui k : ℂ) - Complex.ofReal (dotProduct ui vi) * (ur k : ℂ) +
      2 * Complex.ofReal (dotProduct ur ui) * (vi k : ℂ))

lemma dotProduct_octCrossC_left (u v : Vec7C) : dotProduct (octCrossC u v) u = 0 := by
  have h1 : octPhiC u v u = -octPhiC u v u := by
    calc octPhiC u v u = octPhiC v u u := (octPhiC_cycle u v u).symm
      _ = -octPhiC v u u := octPhiC_swap23 v u u
      _ = -octPhiC u v u := by rw [octPhiC_cycle]
  change octPhiC u v u = 0
  exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * octPhiC u v u = 0)).resolve_left (by norm_num)

lemma octMulC_one_right (x : OctC) : octMulC x octOneC = x := by rw [← octConjC_conj (octMulC x octOneC), octConjC_mul, octConjC_one, octMulC_one_left, octConjC_conj]
lemma dot_octMulC_right (x y z : OctC) : dotProduct (octMulC x y) z = dotProduct x (octMulC z (octConjC y)) := by
  rw [← dot_octConjC, octConjC_mul, dot_octMulC_left, ← dot_octConjC, octConjC_mul, octConjC_conj, octConjC_conj, octConjC_conj, dotProduct_comm]
lemma octMulC_conj_left (x y : OctC) : octMulC (octConjC x) (octMulC x y) = dotProduct x x • y := by
  refine octExtC ?_ ?_
  · simp only [octMulC, octConjC, octReC_mkOctC, octImC_mkOctC, dotProduct_octC, neg_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm (octImC x) (octImC y),
      dotProduct_comm (octImC x) (octCrossC (octImC x) (octImC y)), dotProduct_octCrossC_left]
    simp only [octReC, Pi.smul_apply, smul_eq_mul]; ring
  · have hcr : octCrossC (-octImC x) (octReC x • octImC y + octReC y • octImC x + octCrossC (octImC x) (octImC y)) =
        -(octReC x • octCrossC (octImC x) (octImC y)) - (dotProduct (octImC x) (octImC y) • octImC x - dotProduct (octImC x) (octImC x) • octImC y) := by
      rw [show -octImC x = (-1 : ℂ) • octImC x by simp, octCrossC_smul_left, octCrossC_add_right, octCrossC_add_right,
        octCrossC_smul_right, octCrossC_smul_right, octCrossC_left_alt]
      have hself : octCrossC (octImC x) (octImC x) = 0 := funext fun k => by
        have hk := congrFun (octCrossC_skew (octImC x) (octImC x)) k; simp only [Pi.neg_apply] at hk
        exact (mul_eq_zero.mp (by linear_combination hk : (2 : ℂ) * octCrossC (octImC x) (octImC x) k = 0)).resolve_left (by norm_num)
      rw [hself, smul_zero, add_zero]; ext i; simp; ring
    simp only [octMulC, octConjC, octReC_mkOctC, octImC_mkOctC, dotProduct_octC, hcr]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, octImC]; ring
lemma octMulC_conj_right (x y : OctC) : octMulC (octMulC x y) (octConjC y) = dotProduct y y • x := by
  have h := congrArg octConjC (octMulC_conj_left (octConjC y) (octConjC x))
  rwa [octConjC_mul, octConjC_mul, octConjC_smul, octConjC_conj, octConjC_conj, dot_octConjC] at h
lemma octMulC_norm (x y : OctC) : dotProduct (octMulC x y) (octMulC x y) = dotProduct x x * dotProduct y y := by
  rw [dot_octMulC_left, octMulC_conj_left, dotProduct_smul, smul_eq_mul]
lemma octMulC_conj_self (x : OctC) : octMulC (octConjC x) x = dotProduct x x • octOneC := by simpa [octMulC_one_right] using octMulC_conj_left x octOneC
lemma octMulC_add_conj (x : OctC) : x + octConjC x = (2 * octReC x) • octOneC :=
  octExtC (by simp [octConjC, octOneC, octReC]; ring) (funext fun i => by simp [octConjC, octImC, octOneC])
lemma octMulC_sq_eq (x : OctC) : octMulC x x = (2 * octReC x) • x - dotProduct x x • octOneC := by
  have h : x = (2 * octReC x) • octOneC + (-1 : ℂ) • octConjC x := by
    have := octMulC_add_conj x; ext i; have hi := congrFun this i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
  conv_lhs => arg 1; rw [h]
  rw [octMulC_add_left, octMulC_smul_left, octMulC_smul_left, octMulC_one_left, octMulC_conj_self]; ext i; simp; ring
lemma octMulC_left_alt (x y : OctC) : octMulC x (octMulC x y) = octMulC (octMulC x x) y := by
  have h : x = (2 * octReC x) • octOneC + (-1 : ℂ) • octConjC x := by
    have := octMulC_add_conj x; ext i; have hi := congrFun this i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
  rw [octMulC_sq_eq]; conv_lhs => arg 1; rw [h]
  rw [show (2 * octReC x) • x - dotProduct x x • octOneC = (2 * octReC x) • x + (-dotProduct x x) • octOneC by ext i; simp; ring,
    octMulC_add_left, octMulC_add_left, octMulC_smul_left, octMulC_smul_left, octMulC_smul_left, octMulC_smul_left,
    octMulC_one_left, octMulC_one_left, octMulC_conj_left]; ext i; simp
lemma octMulC_right_alt (x y : OctC) : octMulC (octMulC x y) y = octMulC x (octMulC y y) := by
  have h := congrArg octConjC (octMulC_left_alt (octConjC y) (octConjC x)); simpa only [octConjC_mul, octConjC_conj] using h

private def octAssoc (a b c : OctC) : OctC := octMulC (octMulC a b) c - octMulC a (octMulC b c)
private lemma octAssoc_add_1 (a₁ a₂ b c : OctC) : octAssoc (a₁ + a₂) b c = octAssoc a₁ b c + octAssoc a₂ b c := by simp only [octAssoc, octMulC_add_left]; ext i; simp; ring
private lemma octAssoc_add_2 (a b₁ b₂ c : OctC) : octAssoc a (b₁ + b₂) c = octAssoc a b₁ c + octAssoc a b₂ c := by simp only [octAssoc, octMulC_add_left, octMulC_add_right]; ext i; simp; ring
private lemma octAssoc_add_3 (a b c₁ c₂ : OctC) : octAssoc a b (c₁ + c₂) = octAssoc a b c₁ + octAssoc a b c₂ := by simp only [octAssoc, octMulC_add_right]; ext i; simp; ring
private lemma octAssoc_smul_3 (r : ℂ) (a b c : OctC) : octAssoc a b (r • c) = r • octAssoc a b c := by simp only [octAssoc, octMulC_smul_right]; ext i; simp; ring
private lemma octAssoc_swap12 (a b c : OctC) : octAssoc b a c = -octAssoc a b c := by
  have h0 (u : OctC) : octAssoc u u c = 0 := sub_eq_zero.mpr (octMulC_left_alt u c).symm
  have h := h0 (a + b); rw [octAssoc_add_1, octAssoc_add_2, octAssoc_add_2, h0 a, h0 b, zero_add, add_zero] at h
  ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linear_combination hi
private lemma octAssoc_swap23 (a b c : OctC) : octAssoc a c b = -octAssoc a b c := by
  have h0 (u : OctC) : octAssoc a u u = 0 := sub_eq_zero.mpr (octMulC_right_alt a u)
  have h := h0 (b + c); rw [octAssoc_add_2, octAssoc_add_3, octAssoc_add_3, h0 b, h0 c, zero_add, add_zero] at h
  ext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linear_combination hi
private lemma octAssoc_cyc (a b c : OctC) : octAssoc b c a = octAssoc a b c := by rw [octAssoc_swap23, octAssoc_swap12, neg_neg]

/-- Middle Moufang identity `(x y)(z x) = 2 (x · conj(y z)) x - (x · x) conj(y z)` on `OctC`. -/
theorem octMulC_moufang_mid (x y z : OctC) :
    octMulC (octMulC x y) (octMulC z x) =
      (2 * dotProduct x (octConjC (octMulC y z))) • x - dotProduct x x • octConjC (octMulC y z) := by
  have hre0 : octReC (octAssoc y z x) = 0 := by
    have h1 : octReC (octAssoc y z x) = dotProduct (octAssoc y z x) octOneC := by
      rw [dotProduct_octC, show octImC octOneC = 0 from funext fun i => by simp [octImC, octOneC]]; simp [octOneC, octReC]
    rw [h1, octAssoc, sub_dotProduct, dot_octMulC_left, dot_octMulC_left, octMulC_one_right,
      dot_octMulC_left, octMulC_one_right, ← octConjC_mul, sub_self]
  have hdotx : dotProduct (octAssoc y z x) x = 0 := by
    rw [octAssoc, sub_dotProduct]
    have hL : dotProduct (octMulC (octMulC y z) x) x = dotProduct (octMulC y z) octOneC * dotProduct x x := by
      rw [dot_octMulC_right, show octMulC x (octConjC x) = dotProduct x x • octOneC by
        simpa [octConjC_conj, dot_octConjC] using octMulC_conj_self (octConjC x), dotProduct_smul, smul_eq_mul, mul_comm]
    have hR : dotProduct (octMulC y (octMulC z x)) x = dotProduct (octMulC y z) octOneC * dotProduct x x := by
      rw [dot_octMulC_left, dot_octMulC_right, octMulC_conj_right, dotProduct_smul, smul_eq_mul,
        dot_octMulC_left, octMulC_one_right, mul_comm]
    rw [hL, hR, sub_self]
  have hcomm_conj (u : OctC) (hu0 : octReC u = 0) (hux : dotProduct u x = 0) :
      octMulC u (octConjC x) = octMulC x u := by
    have him : dotProduct (octImC u) (octImC x) = 0 := by rw [dotProduct_octC, hu0, zero_mul, zero_add] at hux; exact hux
    refine octExtC (by simp only [octMulC, octConjC, octReC_mkOctC, octImC_mkOctC, hu0, zero_mul, mul_zero,
      dotProduct_neg, him, dotProduct_comm (octImC x) (octImC u)]; ring) ?_
    simp only [octMulC, octConjC, octReC_mkOctC, octImC_mkOctC, hu0, zero_smul, zero_add, add_zero]
    rw [show octCrossC (octImC u) (-octImC x) = octCrossC (octImC x) (octImC u) by
      rw [show -octImC x = (-1 : ℂ) • octImC x by simp, octCrossC_smul_right, octCrossC_skew]; ext i; simp]
  have hT : -octAssoc y (octMulC z x) x + (2 * octReC x) • octAssoc y z x = octMulC (octAssoc y z x) x := by
    have hteich : octAssoc (octMulC y z) x x - octAssoc y (octMulC z x) x + octAssoc y z (octMulC x x) =
        octMulC y (octAssoc z x x) + octMulC (octAssoc y z x) x := by
      unfold octAssoc
      simp only [show ∀ u v : OctC, u - v = u + (-1 : ℂ) • v from fun _ _ => by ext i; simp; ring,
        octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right]
      ext i; simp; ring
    have hz1 : octAssoc (octMulC y z) x x = 0 := sub_eq_zero.mpr (octMulC_right_alt _ _)
    have hz2 : octAssoc z x x = 0 := sub_eq_zero.mpr (octMulC_right_alt _ _)
    have hz3 : octMulC y (0 : OctC) = 0 := by simpa using octMulC_smul_right 0 y 0
    have ho1 : octAssoc y z octOneC = 0 := by simp [octAssoc, octMulC_one_right]
    rw [hz1, hz2, hz3, zero_sub, zero_add, octMulC_sq_eq,
      show (2 * octReC x) • x - dotProduct x x • octOneC = (2 * octReC x) • x + (-dotProduct x x) • octOneC by ext i; simp; ring,
      octAssoc_add_3, octAssoc_smul_3, octAssoc_smul_3, ho1, smul_zero, add_zero] at hteich
    exact hteich
  have hN : octAssoc y (octMulC z x) x = octMulC (octAssoc y z x) (octConjC x) := by
    have hc : octConjC x = (2 * octReC x) • octOneC + (-1 : ℂ) • x := by
      have := octMulC_add_conj x; ext i; have hi := congrFun this i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
    rw [hc, octMulC_add_right, octMulC_smul_right, octMulC_smul_right, octMulC_one_right]
    ext i; have hi := congrFun hT i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination -hi
  have hmid : octMulC (octMulC x y) (octMulC z x) = octMulC x (octMulC (octMulC y z) x) := by
    have hEq : octAssoc x y (octMulC z x) = octMulC x (octAssoc y z x) := by rw [← octAssoc_cyc, hN, hcomm_conj _ hre0 hdotx]
    unfold octAssoc at hEq
    rw [show octMulC (octMulC y z) x - octMulC y (octMulC z x) = octMulC (octMulC y z) x + (-1 : ℂ) • octMulC y (octMulC z x) by ext i; simp; ring,
      octMulC_add_right, octMulC_smul_right] at hEq
    ext i; have hi := congrFun hEq i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi
  rw [hmid]; set w : OctC := octMulC y z
  have hpol := octMulC_conj_left (octConjC x + w) x
  rw [octConjC_add, octConjC_conj, octMulC_add_left, octMulC_add_left, octMulC_add_right, octMulC_add_right,
    octMulC_conj_self, octMulC_smul_right, octMulC_one_right, octMulC_smul_right, octMulC_one_right, octMulC_conj_left,
    add_dotProduct, dotProduct_add, dotProduct_add, dot_octConjC, dotProduct_comm w (octConjC x),
    show dotProduct (octConjC x) w = dotProduct x (octConjC w) by rw [← dot_octConjC, octConjC_conj]] at hpol
  ext i; have hi := congrFun hpol i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; linear_combination hi

theorem albertTraceC_eq_dot (X : Vec27C) : albertTraceC X = dotProduct X albertOneC := by
  rw [dotProduct_eq_albertC]; simp [albertTraceC, albertOneC, dotProduct, Fin.sum_univ_three]

theorem albert_traceC_assoc (X Y Z : Vec27C) : dotProduct (albertMulC X Y) Z = dotProduct X (albertMulC Y Z) := by
  rw [dotProduct_eq_albertC, dotProduct_eq_albertC]
  simp only [albertMulC, toAlbertC_ofAlbertC, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hd (a b : Fin 3 → ℂ) : dotProduct a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd _ (toAlbertC Z).1, hd (toAlbertC X).1 _]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 (a b c : OctC) : dotProduct (octConjC (octMulC b c)) a = dotProduct c (octConjC (octMulC a b)) := by
    rw [dotProduct_comm, dot_octConjC_mul_cyc, dot_octConjC_mul_cyc]
  have hc2 (a b c : OctC) : dotProduct (octConjC (octMulC a b)) c = dotProduct a (octConjC (octMulC b c)) := by
    rw [dotProduct_comm, dot_octConjC_mul_cyc]
  rw [hc1 _ _ (toAlbertC X).2.2.2, hc2 (toAlbertC X).2.2.1, hc1 _ _ (toAlbertC X).2.1, hc2 (toAlbertC X).2.2.2,
    hc1 _ _ (toAlbertC X).2.2.1, hc2 (toAlbertC X).2.1, dotProduct_comm (toAlbertC Y).2.1, dotProduct_comm (toAlbertC Y).2.2.1,
    dotProduct_comm (toAlbertC Y).2.2.2, dotProduct_comm (toAlbertC X).2.1 (toAlbertC Z).2.1,
    dotProduct_comm (toAlbertC X).2.2.1 (toAlbertC Z).2.2.1, dotProduct_comm (toAlbertC X).2.2.2 (toAlbertC Z).2.2.2]; ring

/-- **Freudenthal Adjoint `X♯`** on the complexified 27D Albert algebra `J₃(𝕆)_ℂ`:
`X♯ = X² - Tr(X) X + (1/2)(Tr(X)² - Tr(X²)) I₃`. -/
def albertSharpC (X : Vec27C) : Vec27C :=
  albertMulC X X - albertTraceC X • X + (((1 : ℂ) / 2) * (albertTraceC X ^ 2 - dotProduct X X)) • albertOneC

theorem albertSharpC_eq_blocks (X : Vec27C) :
    let a := (toAlbertC X).1; let x₁ := (toAlbertC X).2.1
    let x₂ := (toAlbertC X).2.2.1; let x₃ := (toAlbertC X).2.2.2
    albertSharpC X = ofAlbertC
      (![a 1 * a 2 - ((1 : ℂ) / 2) * dotProduct x₁ x₁,
         a 2 * a 0 - ((1 : ℂ) / 2) * dotProduct x₂ x₂,
         a 0 * a 1 - ((1 : ℂ) / 2) * dotProduct x₃ x₃],
       (-a 0) • x₁ + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC x₂ x₃),
       (-a 1) • x₂ + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC x₃ x₁),
       (-a 2) • x₃ + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC x₁ x₂)) := albertC_ext <| by
  unfold albertSharpC
  have hsub (A B : Vec27C) : toAlbertC (A - B) = ((toAlbertC A).1 - (toAlbertC B).1, (toAlbertC A).2.1 - (toAlbertC B).2.1,
      (toAlbertC A).2.2.1 - (toAlbertC B).2.2.1, (toAlbertC A).2.2.2 - (toAlbertC B).2.2.2) := rfl
  rw [dotProduct_eq_albertC, show dotProduct (toAlbertC X).1 (toAlbertC X).1 =
    (toAlbertC X).1 0 * (toAlbertC X).1 0 + (toAlbertC X).1 1 * (toAlbertC X).1 1 + (toAlbertC X).1 2 * (toAlbertC X).1 2 by
      simp [dotProduct, Fin.sum_univ_three]]
  simp only [toAlbertC_add, hsub, toAlbertC_smul, albertMulC, albertTraceC, albertOneC, toAlbertC_ofAlbertC, albertScale]
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; push_cast; ring

theorem albertSharpC_smul (c : ℂ) (X : Vec27C) : albertSharpC (c • X) = c ^ 2 • albertSharpC X := by
  unfold albertSharpC; rw [albertMulC_smul_left, albertMulC_smul_right, albertTraceC_smul, smul_dotProduct, dotProduct_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem albertSharpC_neg (X : Vec27C) : albertSharpC (-X) = albertSharpC X := by rw [show -X = (-1 : ℂ) • X by simp, albertSharpC_smul]; norm_num
theorem albertSharpC_zero : albertSharpC 0 = 0 := by simpa using albertSharpC_smul 0 0

/-- **Cubic Cayley–Hamilton Identity:** `X ∘ X♯ = det(X) · I₃` on `J₃(𝕆)_ℂ`. -/
theorem albertMulC_albertSharpC (X : Vec27C) : albertMulC X (albertSharpC X) = albertDetC X • albertOneC := albertC_ext <| by
  rw [albertSharpC_eq_blocks, albertDetC_eq_blocks, toAlbertC_smul, albertMulC, albertOneC]
  simp only [toAlbertC_ofAlbertC]
  set a := (toAlbertC X).1; set x₁ := (toAlbertC X).2.1; set x₂ := (toAlbertC X).2.2.1; set x₃ := (toAlbertC X).2.2.2
  have hsq2 : ((Real.sqrt 2 : ℂ) / 4) * ((Real.sqrt 2 : ℂ) / 2) = (1 : ℂ) / 4 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination h2 / 8
  have hcyc2 : dotProduct x₂ (octConjC (octMulC x₃ x₁)) = dotProduct x₁ (octConjC (octMulC x₂ x₃)) := (dot_octConjC_mul_cyc _ _ _).symm
  have hcyc3 : dotProduct x₃ (octConjC (octMulC x₁ x₂)) = dotProduct x₁ (octConjC (octMulC x₂ x₃)) := dot_octConjC_mul_cyc _ _ _
  have haltL (u v : OctC) : octConjC (octMulC (octConjC (octMulC v u)) v) = dotProduct v v • u := by rw [octConjC_mul, octConjC_conj, octMulC_conj_left]
  have haltR (u v : OctC) : octConjC (octMulC u (octConjC (octMulC v u))) = dotProduct u u • v := by rw [octConjC_mul, octConjC_conj, octMulC_conj_right]
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hcyc2, hcyc3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply]; ring)
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₁ x₃, haltR x₂ x₁, albertScale, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero]
    push_cast; linear_combination (dotProduct x₂ x₂ * x₁ i + dotProduct x₃ x₃ * x₁ i) * hsq2
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₂ x₁, haltR x₃ x₂, albertScale, Matrix.cons_val_zero, Matrix.cons_val,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero]
    push_cast; linear_combination (dotProduct x₃ x₃ * x₂ i + dotProduct x₁ x₁ * x₂ i) * hsq2
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₃ x₂, haltR x₁ x₃, albertScale, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero]
    push_cast; linear_combination (dotProduct x₁ x₁ * x₃ i + dotProduct x₂ x₂ * x₃ i) * hsq2

/-- **Freudenthal Adjoint Identity:** `(X♯)♯ = det(X) · X` on `J₃(𝕆)_ℂ`. -/
theorem albertSharpC_albertSharpC (X : Vec27C) : albertSharpC (albertSharpC X) = albertDetC X • X := albertC_ext <| by
  rw [albertSharpC_eq_blocks, albertSharpC_eq_blocks, albertDetC_eq_blocks, toAlbertC_smul]
  simp only [toAlbertC_ofAlbertC]
  set a := (toAlbertC X).1; set x₁ := (toAlbertC X).2.1; set x₂ := (toAlbertC X).2.2.1; set x₃ := (toAlbertC X).2.2.2
  have hsq2 : ((Real.sqrt 2 : ℂ) / 2) * ((Real.sqrt 2 : ℂ) / 2) = (1 : ℂ) / 2 := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination h2 / 4
  have hcyc2 : dotProduct x₂ (octConjC (octMulC x₃ x₁)) = dotProduct x₁ (octConjC (octMulC x₂ x₃)) := (dot_octConjC_mul_cyc _ _ _).symm
  have hcyc3 : dotProduct x₃ (octConjC (octMulC x₁ x₂)) = dotProduct x₁ (octConjC (octMulC x₂ x₃)) := dot_octConjC_mul_cyc _ _ _
  have hnorm (u v : OctC) : dotProduct (octConjC (octMulC u v)) (octConjC (octMulC u v)) = dotProduct u u * dotProduct v v := by rw [dot_octConjC, octMulC_norm]
  have haltL (u v : OctC) : octConjC (octMulC (octConjC (octMulC v u)) v) = dotProduct v v • u := by rw [octConjC_mul, octConjC_conj, octMulC_conj_left]
  have haltR (u v : OctC) : octConjC (octMulC u (octConjC (octMulC v u))) = dotProduct u u • v := by rw [octConjC_mul, octConjC_conj, octMulC_conj_right]
  have hmouf (u v w : OctC) : octConjC (octMulC (octConjC (octMulC w u)) (octConjC (octMulC u v))) =
      (2 * dotProduct u (octConjC (octMulC v w))) • u - dotProduct u u • octConjC (octMulC v w) := by
    rw [octConjC_mul, octConjC_conj, octConjC_conj, octMulC_moufang_mid]
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · fin_cases k
    · simp only [Fin.zero_eta, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hnorm,
        dotProduct_comm (octConjC (octMulC x₂ x₃)) x₁, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply]
      linear_combination -((1 : ℂ) / 2) * dotProduct x₂ x₂ * dotProduct x₃ x₃ * hsq2
    · simp only [Fin.mk_one, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hnorm, hcyc2,
        dotProduct_comm (octConjC (octMulC x₃ x₁)) x₂, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply]
      linear_combination -((1 : ℂ) / 2) * dotProduct x₃ x₃ * dotProduct x₁ x₁ * hsq2
    · simp only [Fin.reduceFinMk, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hnorm, hcyc3,
        dotProduct_comm (octConjC (octMulC x₁ x₂)) x₃, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply]
      linear_combination -((1 : ℂ) / 2) * dotProduct x₁ x₁ * dotProduct x₂ x₂ * hsq2
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₁ x₃, haltR x₂ x₁, hmouf x₁ x₂ x₃, Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-a 1 * dotProduct x₂ x₂ * x₁ i - a 2 * dotProduct x₃ x₃ * x₁ i +
      ((Real.sqrt 2 : ℂ) / 2) * (2 * dotProduct x₁ (octConjC (octMulC x₂ x₃)) * x₁ i - dotProduct x₁ x₁ * octConjC (octMulC x₂ x₃) i)) * hsq2
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₂ x₁, haltR x₃ x₂, hmouf x₂ x₃ x₁, hcyc2, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-a 2 * dotProduct x₃ x₃ * x₂ i - a 0 * dotProduct x₁ x₁ * x₂ i +
      ((Real.sqrt 2 : ℂ) / 2) * (2 * dotProduct x₁ (octConjC (octMulC x₂ x₃)) * x₂ i - dotProduct x₂ x₂ * octConjC (octMulC x₃ x₁) i)) * hsq2
  · simp only [octMulC_add_left, octMulC_add_right, octMulC_smul_left, octMulC_smul_right, octConjC_add, octConjC_smul,
      haltL x₃ x₂, haltR x₁ x₃, hmouf x₃ x₁ x₂, hcyc3, Matrix.cons_val, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-a 0 * dotProduct x₁ x₁ * x₃ i - a 1 * dotProduct x₂ x₂ * x₃ i +
      ((Real.sqrt 2 : ℂ) / 2) * (2 * dotProduct x₁ (octConjC (octMulC x₂ x₃)) * x₃ i - dotProduct x₃ x₃ * octConjC (octMulC x₁ x₂) i)) * hsq2

/-- Polarization identity expressing `X♯ · Z` purely in terms of `albertDetC`. -/
theorem dotProduct_albertSharpC_polar (X Z : Vec27C) :
    dotProduct (albertSharpC X) Z =
      ((1 : ℂ) / 2) * (albertDetC ((2 : ℂ) • X + Z) - 2 * albertDetC (X + Z) - 6 * albertDetC X + albertDetC Z) := by
  have hT (A B C : Vec27C) : albertTraceC (albertMulC A (albertMulC B C)) = dotProduct (albertMulC A B) C := by
    rw [albertTraceC_mul_eq_dot, ← albert_traceC_assoc]
  have hS (A B C : Vec27C) : dotProduct (albertMulC A B) C = dotProduct (albertMulC B C) A := by rw [albert_traceC_assoc, dotProduct_comm]
  have hE (A B : Vec27C) : albertTraceC (albertMulC (A + B) (albertMulC (A + B) (A + B))) =
      albertTraceC (albertMulC A (albertMulC A A)) + 3 * dotProduct (albertMulC A A) B +
      3 * dotProduct (albertMulC B B) A + albertTraceC (albertMulC B (albertMulC B B)) := by
    simp only [albertMulC_add_left, albertMulC_add_right, albertTraceC_add]
    rw [hT A A B, hT A B A, hT B A A, hT A B B, hT B A B, hT B B A]
    have h1 : dotProduct (albertMulC A B) A = dotProduct (albertMulC A A) B := by rw [albertMulC_comm A B, hS B A A]
    have h3 : dotProduct (albertMulC A B) B = dotProduct (albertMulC B B) A := by rw [hS]
    rw [show dotProduct (albertMulC B A) A = dotProduct (albertMulC A A) B by rw [albertMulC_comm, h1],
      show dotProduct (albertMulC B A) B = dotProduct (albertMulC B B) A by rw [albertMulC_comm, h3], h1, h3]; ring
  have hSq (A B : Vec27C) : albertTraceC (albertMulC (A + B) (A + B)) = dotProduct A A + 2 * dotProduct A B + dotProduct B B := by
    rw [albertTraceC_mul_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm B A]; ring
  unfold albertDetC albertSharpC
  rw [hE ((2 : ℂ) • X) Z, hE X Z, hSq ((2 : ℂ) • X) Z, hSq X Z, albertTraceC_mul_eq_dot X X, albertTraceC_mul_eq_dot Z Z]
  simp only [albertTraceC_add, albertTraceC_smul, albertMulC_smul_left, albertMulC_smul_right,
    add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    show dotProduct albertOneC Z = albertTraceC Z by rw [dotProduct_comm, albertTraceC_eq_dot]]; ring

/-- Bilinear pairing invariance `(U X) · (Ū Y) = X · Y` for `U ∈ U(27)` and `E₆`-equivariance `(U X)♯ = Ū (X♯)`. -/
lemma dotProduct_unitary_conj (U : Matrix.unitaryGroup (Fin 27) ℂ) (X Y : Vec27C) :
    dotProduct (U.1 *ᵥ X) ((U.1.map (starRingEnd ℂ)) *ᵥ Y) = dotProduct X Y := by
  have hTU : U.1ᵀ * U.1.map (starRingEnd ℂ) = 1 := by
    have h1 : U.1ᵀ * U.1.map (starRingEnd ℂ) = (U.1ᴴ * U.1)ᵀ := by ext i j; simp [Matrix.mul_apply, mul_comm]
    rw [h1, unit_h_mul U, Matrix.transpose_one]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hTU, Matrix.one_mulVec, dotProduct_comm]

theorem compactE6_albertSharpC (g : CompactE6) (X : Vec27C) :
    albertSharpC (g.1.1 *ᵥ X) = (e6ChargeConj g).1.1 *ᵥ albertSharpC X := by
  have hmat : (e6ChargeConj g).1.1 = g.1.1.map (starRingEnd ℂ) := rfl
  have hdot (Z : Vec27C) : dotProduct (albertSharpC (g.1.1 *ᵥ X)) (g.1.1 *ᵥ Z) =
      dotProduct ((e6ChargeConj g).1.1 *ᵥ albertSharpC X) (g.1.1 *ᵥ Z) := by
    rw [dotProduct_albertSharpC_polar, ← Matrix.mulVec_smul, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
      g.2, g.2, g.2, g.2, ← dotProduct_albertSharpC_polar, hmat, dotProduct_comm _ (g.1.1 *ᵥ Z),
      dotProduct_unitary_conj g.1 Z (albertSharpC X), dotProduct_comm]
  funext i; have h1 := hdot (g.1.1ᴴ *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_mulVec, unit_mul_h g.1, Matrix.one_mulVec, dotProduct_single, dotProduct_single] at h1; simpa using h1

/-! ### 2. 56D Complex Freudenthal Space, Symplectic Form `ω₅₆`, and Quartic Invariant `I₄` -/

def freudEquiv : (Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) ≃ Fin 56 where
  toFun
    | Sum.inl () => ⟨0, by omega⟩ | Sum.inr (Sum.inl i) => ⟨1 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)) => ⟨28 + i.1, by omega⟩ | Sum.inr (Sum.inr (Sum.inr ())) => ⟨55, by omega⟩
  invFun idx :=
    if h0 : idx.1 = 0 then Sum.inl ()
    else if h1 : idx.1 < 28 then Sum.inr (Sum.inl ⟨idx.1 - 1, by omega⟩)
    else if h2 : idx.1 < 55 then Sum.inr (Sum.inr (Sum.inl ⟨idx.1 - 28, by omega⟩))
    else Sum.inr (Sum.inr (Sum.inr ()))
  left_inv s := by
    rcases s with ⟨⟩ | i | i | ⟨⟩
    · simp
    · simp [show 1 + i.1 < 28 by omega]
    · simp [show ¬(28 + i.1 < 28) by omega, show 28 + i.1 < 55 by omega]
    · simp
  right_inv idx := by dsimp only; split_ifs <;> (ext; dsimp only; try omega)

def toFreud56 (v : Vec56C) : Freud56 :=
  (v (freudEquiv (Sum.inl ())), fun i => v (freudEquiv (Sum.inr (Sum.inl i))),
   fun i => v (freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))), v (freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))))
def ofFreud56 (p : Freud56) : Vec56C := fun idx =>
  match freudEquiv.symm idx with
  | Sum.inl () => p.1 | Sum.inr (Sum.inl i) => p.2.1 i
  | Sum.inr (Sum.inr (Sum.inl i)) => p.2.2.1 i | Sum.inr (Sum.inr (Sum.inr ())) => p.2.2.2
@[simp] lemma toFreud56_ofFreud56 (p : Freud56) : toFreud56 (ofFreud56 p) = p := by
  rcases p with ⟨α, X, Y, β⟩
  exact Prod.ext (by simp [toFreud56, ofFreud56])
    (Prod.ext (funext fun _ => by simp [toFreud56, ofFreud56]) (Prod.ext (funext fun _ => by simp [toFreud56, ofFreud56]) (by simp [toFreud56, ofFreud56])))
@[simp] lemma ofFreud56_toFreud56 (v : Vec56C) : ofFreud56 (toFreud56 v) = v := by
  funext idx; simp only [ofFreud56, toFreud56]; have e := congrArg v (freudEquiv.apply_symm_apply idx)
  cases h : freudEquiv.symm idx with
  | inl u => cases u; rw [h] at e; exact e
  | inr r => cases r with | inl _ => rw [h] at e; exact e | inr r2 => cases r2 with | inl _ => rw [h] at e; exact e | inr u => cases u; rw [h] at e; exact e
lemma freud56_ext {v w : Vec56C} (h : toFreud56 v = toFreud56 w) : v = w := by rw [← ofFreud56_toFreud56 v, ← ofFreud56_toFreud56 w, h]
lemma toFreud56_add (v w : Vec56C) : toFreud56 (v + w) = ((toFreud56 v).1 + (toFreud56 w).1, (toFreud56 v).2.1 + (toFreud56 w).2.1, (toFreud56 v).2.2.1 + (toFreud56 w).2.2.1, (toFreud56 v).2.2.2 + (toFreud56 w).2.2.2) := rfl
lemma toFreud56_smul (c : ℂ) (v : Vec56C) : toFreud56 (c • v) = (c * (toFreud56 v).1, c • (toFreud56 v).2.1, c • (toFreud56 v).2.2.1, c * (toFreud56 v).2.2.2) := rfl
lemma toFreud56_neg (v : Vec56C) : toFreud56 (-v) = (-(toFreud56 v).1, -(toFreud56 v).2.1, -(toFreud56 v).2.2.1, -(toFreud56 v).2.2.2) := rfl

/-- Block-diagonal `56 × 56` matrix `diag(a, M₁, M₂, b)` in the `ℂ ⊕ J₃(𝕆)_ℂ ⊕ J₃(𝕆)_ℂ ⊕ ℂ` basis. -/
def blockFreud56 (a : ℂ) (M₁ M₂ : Mat27C) (b : ℂ) : Mat56C :=
  Matrix.reindex freudEquiv freudEquiv
    (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 (Matrix.of fun _ _ : Unit => b))))
lemma blockFreud56_one : blockFreud56 1 1 1 1 = 1 := by
  have h1 : (Matrix.of fun _ _ : Unit => (1 : ℂ)) = (1 : Matrix Unit Unit ℂ) := by ext i j; rfl
  simp only [blockFreud56, h1, Matrix.fromBlocks_one, Matrix.reindex_apply]; ext i j; simp [Matrix.one_apply]
lemma blockFreud56_mul (a a' : ℂ) (M₁ M₂ M₁' M₂' : Mat27C) (b b' : ℂ) :
    blockFreud56 a M₁ M₂ b * blockFreud56 a' M₁' M₂' b' = blockFreud56 (a * a') (M₁ * M₁') (M₂ * M₂') (b * b') := by
  simp only [blockFreud56, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ freudEquiv.symm]; congr 1
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  have h1 (x y : ℂ) : (Matrix.of fun _ _ : Unit => x) * (Matrix.of fun _ _ : Unit => y) = Matrix.of fun _ _ : Unit => x * y := by ext i j; simp [Matrix.mul_apply]
  rw [h1, h1]
lemma blockFreud56_conjTranspose (a : ℂ) (M₁ M₂ : Mat27C) (b : ℂ) :
    (blockFreud56 a M₁ M₂ b)ᴴ = blockFreud56 (star a) M₁ᴴ M₂ᴴ (star b) := by
  simp only [blockFreud56, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
  have h1 (x : ℂ) : (Matrix.of fun _ _ : Unit => x)ᴴ = Matrix.of fun _ _ : Unit => star x := by ext i j; simp
  rw [h1, h1]
lemma blockFreud56_trace (a : ℂ) (M₁ M₂ : Mat27C) (b : ℂ) :
    (blockFreud56 a M₁ M₂ b).trace = a + M₁.trace + M₂.trace + b := by
  unfold Matrix.trace Matrix.diag blockFreud56; rw [← Equiv.sum_comp freudEquiv]
  simp only [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Fintype.sum_unique, Matrix.of_apply]; ring
lemma blockFreud56_det (a : ℂ) (M₁ M₂ : Mat27C) (b : ℂ) :
    (blockFreud56 a M₁ M₂ b).det = a * M₁.det * M₂.det * b := by
  have h1 (x : ℂ) : (Matrix.of fun _ _ : Unit => x).det = x := by simp [Matrix.det_unique]
  simp only [blockFreud56, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, h1]; ring

lemma toFreud56_blockFreud56_mulVec (a : ℂ) (M₁ M₂ : Mat27C) (b : ℂ) (v : Vec56C) :
    toFreud56 (blockFreud56 a M₁ M₂ b *ᵥ v) = (a * (toFreud56 v).1, M₁ *ᵥ (toFreud56 v).2.1, M₂ *ᵥ (toFreud56 v).2.2.1, b * (toFreud56 v).2.2.2) := by
  have hmv (s : Unit ⊕ (Fin 27 ⊕ (Fin 27 ⊕ Unit))) : (blockFreud56 a M₁ M₂ b *ᵥ v) (freudEquiv s) =
      ((Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 (Matrix.of fun _ _ : Unit => b)))) *ᵥ (v ∘ freudEquiv)) s := by
    simp only [blockFreud56, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rw [← Equiv.sum_comp freudEquiv]; simp
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
  · change (blockFreud56 a M₁ M₂ b *ᵥ v) (freudEquiv (Sum.inl ())) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp [toFreud56]
  · change (blockFreud56 a M₁ M₂ b *ᵥ v) (freudEquiv (Sum.inr (Sum.inl i))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toFreud56]
  · change (blockFreud56 a M₁ M₂ b *ᵥ v) (freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toFreud56]
  · change (blockFreud56 a M₁ M₂ b *ᵥ v) (freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [toFreud56]

/-- **Freudenthal Symplectic Form `ω₅₆`** and **Quartic Invariant `I₄`** on `ℂ⁵⁶`. -/
def freudSymp (v w : Vec56C) : ℂ :=
  let p := toFreud56 v; let q := toFreud56 w
  p.1 * q.2.2.2 - p.2.2.2 * q.1 + dotProduct p.2.1 q.2.2.1 - dotProduct p.2.2.1 q.2.1
theorem freudSymp_skew (v w : Vec56C) : freudSymp w v = -freudSymp v w := by simp only [freudSymp, dotProduct_comm]; ring
theorem freudSymp_smul_left (c : ℂ) (v w : Vec56C) : freudSymp (c • v) w = c * freudSymp v w := by simp only [freudSymp, toFreud56_smul, smul_dotProduct, smul_eq_mul]; ring
theorem freudSymp_smul_right (c : ℂ) (v w : Vec56C) : freudSymp v (c • w) = c * freudSymp v w := by simp only [freudSymp, toFreud56_smul, dotProduct_smul, smul_eq_mul]; ring
theorem freudSymp_nondeg {v : Vec56C} (hv : ∀ w : Vec56C, freudSymp v w = 0) : v = 0 := freud56_ext <| by
  have ha : (toFreud56 v).1 = 0 := by simpa [freudSymp] using hv (ofFreud56 (0, 0, 0, 1))
  have hb : (toFreud56 v).2.2.2 = 0 := by simpa [freudSymp] using hv (ofFreud56 (1, 0, 0, 0))
  have hX : (toFreud56 v).2.1 = 0 := funext fun i => by simpa [freudSymp, dotProduct_single] using hv (ofFreud56 (0, 0, Pi.single i 1, 0))
  have hY : (toFreud56 v).2.2.1 = 0 := funext fun i => by simpa [freudSymp, dotProduct_single] using hv (ofFreud56 (0, Pi.single i 1, 0, 0))
  exact Prod.ext ha (Prod.ext hX (Prod.ext hY hb))

def freudQuartic (v : Vec56C) : ℂ :=
  let p := toFreud56 v
  (p.1 * p.2.2.2 - dotProduct p.2.1 p.2.2.1) ^ 2 + 4 * p.1 * albertDetC p.2.1 + 4 * p.2.2.2 * albertDetC p.2.2.1 -
    4 * dotProduct (albertSharpC p.2.1) (albertSharpC p.2.2.1)
theorem freudQuartic_smul (c : ℂ) (v : Vec56C) : freudQuartic (c • v) = c ^ 4 * freudQuartic v := by
  simp only [freudQuartic, toFreud56_smul, smul_dotProduct, dotProduct_smul, albertDetC_smul, albertSharpC_smul, smul_eq_mul]; ring
theorem freudQuartic_neg (v : Vec56C) : freudQuartic (-v) = freudQuartic v := by rw [show -v = (-1 : ℂ) • v by simp, freudQuartic_smul]; norm_num
theorem freudQuartic_witnesses :
    freudQuartic (ofFreud56 (1, 0, 0, 1)) = 1 ∧ freudQuartic (ofFreud56 (1, albertOneC, 0, 0)) = 4 ∧ freudQuartic (ofFreud56 (0, 0, albertOneC, 1)) = 4 := by
  have hd0 : albertDetC 0 = 0 := by simpa using albertDetC_smul 0 0
  exact ⟨by simp [freudQuartic, hd0, albertSharpC_zero], by simp [freudQuartic, hd0, albertDetC_one, albertSharpC_zero], by simp [freudQuartic, hd0, albertDetC_one, albertSharpC_zero]⟩

/-! ### 3. Concrete `CompactE7 ⊂ USp(56)`, Topology, and Unique Bi-Invariant Haar Measure -/

lemma unit56_mul_h (U : Matrix.unitaryGroup (Fin 56) ℂ) : U.1 * U.1ᴴ = 1 := by have h := U.2; rwa [Matrix.mem_unitaryGroup_iff] at h
lemma unit56_h_mul (U : Matrix.unitaryGroup (Fin 56) ℂ) : U.1ᴴ * U.1 = 1 := by have h := U.2; rwa [Matrix.mem_unitaryGroup_iff'] at h
lemma unit56_inv_val (U : Matrix.unitaryGroup (Fin 56) ℂ) : (U⁻¹).1 = U.1ᴴ := rfl

/-- The compact exceptional Lie group `CompactE7 ⊂ USp(56) ⊂ U(56)` as the subgroup of `U(56)`
preserving both the Freudenthal symplectic form `freudSymp` and the quartic invariant `freudQuartic`. -/
def CompactE7 : Subgroup (Matrix.unitaryGroup (Fin 56) ℂ) where
  carrier := { U | (∀ v w : Vec56C, freudSymp (U.1 *ᵥ v) (U.1 *ᵥ w) = freudSymp v w) ∧
    (∀ v : Vec56C, freudQuartic (U.1 *ᵥ v) = freudQuartic v) }
  one_mem' := ⟨fun _ _ => by simp, fun _ => by simp⟩
  mul_mem' {U V} hU hV :=
    ⟨fun v w => by change freudSymp ((U.1 * V.1) *ᵥ v) ((U.1 * V.1) *ᵥ w) = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU.1, hV.1],
     fun v => by change freudQuartic ((U.1 * V.1) *ᵥ v) = _; rw [← Matrix.mulVec_mulVec, hU.2, hV.2]⟩
  inv_mem' {U} hU := by
    have hinv (x : Vec56C) : U.1 *ᵥ (U.1ᴴ *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, unit56_mul_h U, Matrix.one_mulVec]
    refine ⟨fun v w => ?_, fun v => ?_⟩
    · rw [unit56_inv_val]; calc freudSymp (U.1ᴴ *ᵥ v) (U.1ᴴ *ᵥ w) = freudSymp (U.1 *ᵥ (U.1ᴴ *ᵥ v)) (U.1 *ᵥ (U.1ᴴ *ᵥ w)) := (hU.1 _ _).symm
        _ = freudSymp v w := by rw [hinv, hinv]
    · rw [unit56_inv_val]; calc freudQuartic (U.1ᴴ *ᵥ v) = freudQuartic (U.1 *ᵥ (U.1ᴴ *ᵥ v)) := (hU.2 _).symm
        _ = freudQuartic v := by rw [hinv]

lemma mem_compactE7_iff (U : Matrix.unitaryGroup (Fin 56) ℂ) :
    U ∈ CompactE7 ↔ (∀ v w : Vec56C, freudSymp (U.1 *ᵥ v) (U.1 *ᵥ w) = freudSymp v w) ∧
      (∀ v : Vec56C, freudQuartic (U.1 *ᵥ v) = freudQuartic v) := Iff.rfl

private lemma continuous_mulVec_unit56 (v : Vec56C) : Continuous (fun U : Matrix.unitaryGroup (Fin 56) ℂ => U.1 *ᵥ v) := by
  refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun U : Matrix.unitaryGroup (Fin 56) ℂ => (U.1 : Mat56C)))) continuous_const

private lemma continuous_freudSymp_and_quartic :
    Continuous (fun p : Vec56C × Vec56C => freudSymp p.1 p.2) ∧ Continuous freudQuartic := by
  have hdot8 : Continuous (fun p : OctC × OctC => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hconj : Continuous octConjC := continuous_pi fun k => Fin.cases (continuous_apply 0) (fun i => (continuous_apply i.succ).neg) k
  have hoct : Continuous (fun p : OctC × OctC => octMulC p.1 p.2) := by
    have hdot7 : Continuous (fun p : Vec7C × Vec7C => dotProduct p.1 p.2) :=
      continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
    have hcr : Continuous (fun p : Vec7C × Vec7C => octCrossC p.1 p.2) := continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
    have him : Continuous octImC := continuous_pi fun i => continuous_apply i.succ
    refine continuous_pi fun k => Fin.cases ?_ (fun i => ?_) k
    · exact (((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)).sub (hdot7.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd)))
    · exact ((((continuous_apply 0).comp continuous_fst).mul ((continuous_apply i.succ).comp continuous_snd)).add
        (((continuous_apply 0).comp continuous_snd).mul ((continuous_apply i.succ).comp continuous_fst))).add
        ((continuous_apply i).comp (hcr.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd))))
  have hd (k : Fin 3) : Continuous (fun X : Vec27C => (toAlbertC X).1 k) := continuous_apply _
  have hu1 : Continuous (fun X : Vec27C => (toAlbertC X).2.1) := continuous_pi fun _ => continuous_apply _
  have hu2 : Continuous (fun X : Vec27C => (toAlbertC X).2.2.1) := continuous_pi fun _ => continuous_apply _
  have hu3 : Continuous (fun X : Vec27C => (toAlbertC X).2.2.2) := continuous_pi fun _ => continuous_apply _
  have hdet : Continuous albertDetC := by
    rw [show albertDetC = fun X => (toAlbertC X).1 0 * (toAlbertC X).1 1 * (toAlbertC X).1 2 -
        ((1 : ℂ) / 2) * ((toAlbertC X).1 0 * dotProduct (toAlbertC X).2.1 (toAlbertC X).2.1 +
          (toAlbertC X).1 1 * dotProduct (toAlbertC X).2.2.1 (toAlbertC X).2.2.1 +
          (toAlbertC X).1 2 * dotProduct (toAlbertC X).2.2.2 (toAlbertC X).2.2.2) +
        ((Real.sqrt 2 : ℂ) / 2) * dotProduct (toAlbertC X).2.1 (octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2)) from funext albertDetC_eq_blocks]
    exact (((((hd 0).mul (hd 1)).mul (hd 2)).sub (continuous_const.mul
      ((((hd 0).mul (hdot8.comp (hu1.prodMk hu1))).add ((hd 1).mul (hdot8.comp (hu2.prodMk hu2)))).add
        ((hd 2).mul (hdot8.comp (hu3.prodMk hu3)))))).add (continuous_const.mul (hdot8.comp (hu1.prodMk (hconj.comp (hoct.comp (hu2.prodMk hu3)))))))
  have hsh : Continuous albertSharpC := by
    rw [show albertSharpC = fun X => ofAlbertC
        (![(toAlbertC X).1 1 * (toAlbertC X).1 2 - ((1 : ℂ) / 2) * dotProduct (toAlbertC X).2.1 (toAlbertC X).2.1,
           (toAlbertC X).1 2 * (toAlbertC X).1 0 - ((1 : ℂ) / 2) * dotProduct (toAlbertC X).2.2.1 (toAlbertC X).2.2.1,
           (toAlbertC X).1 0 * (toAlbertC X).1 1 - ((1 : ℂ) / 2) * dotProduct (toAlbertC X).2.2.2 (toAlbertC X).2.2.2],
         (-(toAlbertC X).1 0) • (toAlbertC X).2.1 + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2),
         (-(toAlbertC X).1 1) • (toAlbertC X).2.2.1 + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC (toAlbertC X).2.2.2 (toAlbertC X).2.1),
         (-(toAlbertC X).1 2) • (toAlbertC X).2.2.2 + ((Real.sqrt 2 : ℂ) / 2) • octConjC (octMulC (toAlbertC X).2.1 (toAlbertC X).2.2.1)) from funext albertSharpC_eq_blocks]
    refine continuous_pi fun idx => ?_; simp only [ofAlbertC]
    rcases albertEquiv.symm idx with k | i | i | i
    · fin_cases k
      · exact ((hd 1).mul (hd 2)).sub (continuous_const.mul (hdot8.comp (hu1.prodMk hu1)))
      · exact ((hd 2).mul (hd 0)).sub (continuous_const.mul (hdot8.comp (hu2.prodMk hu2)))
      · exact ((hd 0).mul (hd 1)).sub (continuous_const.mul (hdot8.comp (hu3.prodMk hu3)))
    · exact (((hd 0).neg).mul ((continuous_apply i).comp hu1)).add (continuous_const.mul ((continuous_apply i).comp (hconj.comp (hoct.comp (hu2.prodMk hu3)))))
    · exact (((hd 1).neg).mul ((continuous_apply i).comp hu2)).add (continuous_const.mul ((continuous_apply i).comp (hconj.comp (hoct.comp (hu3.prodMk hu1)))))
    · exact (((hd 2).neg).mul ((continuous_apply i).comp hu3)).add (continuous_const.mul ((continuous_apply i).comp (hconj.comp (hoct.comp (hu1.prodMk hu2)))))
  have hdot27 : Continuous (fun p : Vec27C × Vec27C => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hα : Continuous (fun v : Vec56C => (toFreud56 v).1) := continuous_apply _
  have hX : Continuous (fun v : Vec56C => (toFreud56 v).2.1) := continuous_pi fun _ => continuous_apply _
  have hY : Continuous (fun v : Vec56C => (toFreud56 v).2.2.1) := continuous_pi fun _ => continuous_apply _
  have hβ : Continuous (fun v : Vec56C => (toFreud56 v).2.2.2) := continuous_apply _
  exact ⟨((((hα.comp continuous_fst).mul (hβ.comp continuous_snd)).sub ((hβ.comp continuous_fst).mul (hα.comp continuous_snd))).add
      (hdot27.comp ((hX.comp continuous_fst).prodMk (hY.comp continuous_snd)))).sub (hdot27.comp ((hY.comp continuous_fst).prodMk (hX.comp continuous_snd))),
    (((((hα.mul hβ).sub (hdot27.comp (hX.prodMk hY))).pow 2).add ((continuous_const.mul hα).mul (hdet.comp hX))).add
      ((continuous_const.mul hβ).mul (hdet.comp hY))).sub (continuous_const.mul (hdot27.comp ((hsh.comp hX).prodMk (hsh.comp hY))))⟩

/-- `CompactE7` is closed in `U(56)`, hence compact Hausdorff second-countable and a topological group. -/
theorem isClosed_compactE7 : IsClosed (CompactE7 : Set (Matrix.unitaryGroup (Fin 56) ℂ)) := by
  have hEq : (CompactE7 : Set (Matrix.unitaryGroup (Fin 56) ℂ)) =
      (⋂ (v : Vec56C), ⋂ (w : Vec56C), { U | freudSymp (U.1 *ᵥ v) (U.1 *ᵥ w) = freudSymp v w }) ∩
      (⋂ (v : Vec56C), { U | freudQuartic (U.1 *ᵥ v) = freudQuartic v }) := by ext U; simp [mem_compactE7_iff]
  rw [hEq]
  exact (isClosed_iInter fun v => isClosed_iInter fun w => isClosed_eq
    (continuous_freudSymp_and_quartic.1.comp ((continuous_mulVec_unit56 v).prodMk (continuous_mulVec_unit56 w))) continuous_const).inter
    (isClosed_iInter fun v => isClosed_eq (continuous_freudSymp_and_quartic.2.comp (continuous_mulVec_unit56 v)) continuous_const)

instance instCompactSpaceCompactE7 : CompactSpace CompactE7 := isCompact_iff_compactSpace.mp isClosed_compactE7.isCompact
instance instT2SpaceCompactE7 : T2Space CompactE7 := inferInstance
instance instSecondCountableCompactE7 : SecondCountableTopology CompactE7 := by
  have : SecondCountableTopology (Matrix (Fin 56) (Fin 56) ℂ) := (inferInstance : SecondCountableTopology (Fin 56 → Fin 56 → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 56) ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instIsTopologicalGroupUnitaryGroup56 : IsTopologicalGroup (Matrix.unitaryGroup (Fin 56) ℂ) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
instance instIsTopologicalGroupCompactE7 : IsTopologicalGroup CompactE7 := inferInstance
instance instMeasurableSpaceCompactE7 : MeasurableSpace CompactE7 := borel CompactE7
instance instBorelSpaceCompactE7 : BorelSpace CompactE7 := ⟨rfl⟩
private def e7UnivPositiveCompact : PositiveCompacts CompactE7 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The unique canonical normalized bi-invariant Haar probability measure on `CompactE7`. -/
def e7HaarMeasure : Measure CompactE7 := Measure.haarMeasure e7UnivPositiveCompact
instance e7HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure e7HaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance e7HaarMeasure_isProbability : IsProbabilityMeasure e7HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem e7HaarMeasure_unique (μ : Measure CompactE7) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = e7HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ e7HaarMeasure
instance e7HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant e7HaarMeasure := by
  refine ⟨fun g => ?_⟩; let μ' : Measure CompactE7 := Measure.map (· * g) e7HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) e7HaarMeasure) = Measure.map (· * g) e7HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x : CompactE7 => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact e7HaarMeasure_unique μ'

end
end EverythingIsALie.CompactLie.E7Group
