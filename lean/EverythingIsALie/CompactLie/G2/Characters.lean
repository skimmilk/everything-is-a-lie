/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.CompactLie.Classical.SU3Characters
import EverythingIsALie.CompactLie.General.RootSystemWeyl

/-!
# Compact `G₂` Characters, Trivial Center, `SU(3) ⊂ G₂` Branching, 2D Weyl Orthogonality, and Clebsch–Gordan

Maximal torus `T² ⊂ SU(3) ⊂ G₂`, dihedral Weyl group `W(G₂) ≅ D₆` of order `12`, exact 6-positive-root
and trigonometric factorizations of `Δ_{G₂}`, all-weight characters `g2Char a b` via exact `G₂ → SU(3)`
branching, Weyl character and dimension formulas, trivial center `Z(G₂) ∩ T² = {1}` (including
non-centrality of `su3CenterOmega`), exact 2D Weyl-measure `intervalIntegral` orthogonality on `T²`
(`1 / (12 (2π)²)`), general all-`(a, b)` `7`-Pieri rule, and exact `7 ⊗ 7 = 27 ⊕ 14 ⊕ 7 ⊕ 1`,
`7 ⊗ 14 = 64 ⊕ 27 ⊕ 7`, and `14 ⊗ 14 = 77' ⊕ 77 ⊕ 27 ⊕ 14 ⊕ 1` with 2D Weyl-integral multiplicities.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open EverythingIsALie.Lie.SL3AllIrredsBridge
noncomputable section

private abbrev S3 := Equiv.Perm (Fin 3)
private abbrev eI (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
private lemma star_eI (k : ℤ) (t : ℝ) : star (eI k t) = eI (-k) t := by unfold eI; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
private lemma eI_mul (a b : ℤ) (t : ℝ) : eI a t * eI b t = eI (a + b) t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_add (k : ℤ) (s t : ℝ) : eI k (s + t) = eI k s * eI k t := by unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_zero (k : ℤ) : eI k 0 = 1 := by simp [eI]
private lemma eI_sub_inv_eq_sin (θ : ℝ) : eI 1 θ - eI (-1) θ = 2 * Complex.I * (Real.sin θ : ℂ) := by rw [Complex.ofReal_sin, Complex.sin]; unfold eI; field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; simp
private lemma eI_add_inv_eq_cos (θ : ℝ) : eI 1 θ + eI (-1) θ = 2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; unfold eI; simp; ring
private lemma eI_half_mul (a b : ℝ) : (eI 1 a * eI 1 b = eI 1 (a + b)) ∧ (eI (-1) a * eI (-1) b = eI (-1) (a + b)) ∧ (eI 1 a * eI (-1) b = eI 1 (a - b)) ∧ (eI (-1) a * eI 1 b = eI (-1) (a - b)) := by
  refine ⟨(eI_add 1 a b).symm, (eI_add (-1) a b).symm, ?_, ?_⟩ <;> (unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring)

/-! ### 1. Weyl Group `W(G₂) ≅ D₆` (`|W(G₂)| = 12`) and Exact 2-Torus Weyl Denominator -/

/-- The dihedral Weyl group `W(G₂) ≅ S₃ × ℤ₂ ≅ D₆` of order `12` (`det(-I₂) = +1` on `ℝ²`). -/
abbrev WeylG2 := S3 × Bool
def weylG2Sign (w : WeylG2) : ℤ := (Equiv.Perm.sign w.1 : ℤ)
private def vec3 (m₁ m₂ : ℤ) : Fin 3 → ℤ := ![m₁, m₂, 0]
def weylG2Act1 (w : WeylG2) (m₁ m₂ : ℤ) : ℤ := (if w.2 then -1 else 1) * (vec3 m₁ m₂ (w.1 0) - vec3 m₁ m₂ (w.1 2))
def weylG2Act2 (w : WeylG2) (m₁ m₂ : ℤ) : ℤ := (if w.2 then -1 else 1) * (vec3 m₁ m₂ (w.1 1) - vec3 m₁ m₂ (w.1 2))
theorem card_weylG2 : Fintype.card WeylG2 = 12 := by decide

/-- Shifted highest weight `λ + ρ = (a + 2b + 3, a + b + 2)`, `W(G₂)` alternating sum `g2WeylAlt`, and Weyl denominator `Δ_{G₂}`. -/
def g2Shifted1 (a b : ℕ) : ℤ := (a : ℤ) + 2 * (b : ℤ) + 3
def g2Shifted2 (a b : ℕ) : ℤ := (a : ℤ) + (b : ℤ) + 2
def g2Freq1 (a b : ℕ) (w : WeylG2) : ℤ := weylG2Act1 w (g2Shifted1 a b) (g2Shifted2 a b)
def g2Freq2 (a b : ℕ) (w : WeylG2) : ℤ := weylG2Act2 w (g2Shifted1 a b) (g2Shifted2 a b)
def g2Alt (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : ℂ := ∑ w : WeylG2, (weylG2Sign w : ℂ) * eI (weylG2Act1 w m₁ m₂) θ₁ * eI (weylG2Act2 w m₁ m₂) θ₂
def g2WeylAlt (a b : ℕ) (θ₁ θ₂ : ℝ) : ℂ := g2Alt (g2Shifted1 a b) (g2Shifted2 a b) θ₁ θ₂
def g2WeylDenom (θ₁ θ₂ : ℝ) : ℂ := g2WeylAlt 0 0 θ₁ θ₂

private def su3Alt (k₀ k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) : ℂ :=
  ∑ σ : S3, ((Equiv.Perm.sign σ : ℤ) : ℂ) * eI (![k₀, k₁, k₂] (σ 0) - ![k₀, k₁, k₂] (σ 2)) θ₁ * eI (![k₀, k₁, k₂] (σ 1) - ![k₀, k₁, k₂] (σ 2)) θ₂
private def su3AltPQ (p q : ℤ) (θ₁ θ₂ : ℝ) : ℂ := su3Alt (p + q + 2) (q + 1) 0 θ₁ θ₂
private lemma su3AltPQ_eq_su3WeylAlt (p q : ℕ) (θ₁ θ₂ : ℝ) : su3AltPQ p q θ₁ θ₂ = su3WeylAlt p q θ₁ θ₂ := by
  unfold su3AltPQ su3Alt su3WeylAlt; refine Finset.sum_congr rfl fun σ _ => ?_; rw [mul_assoc]; congr 1; unfold eI; rw [← Complex.exp_add]; congr 1
  simp only [Fin.sum_univ_three, su3Angle, su3ShiftedWeight]
  have hv (i : Fin 3) : ((![p + q + 2, q + 1, 0] i : ℕ) : ℂ) = ((![(p : ℤ) + (q : ℤ) + 2, (q : ℤ) + 1, 0] i : ℤ) : ℂ) := by fin_cases i <;> simp
  simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
private lemma su3Alt_shift (k₀ k₁ k₂ s : ℤ) (θ₁ θ₂ : ℝ) : su3Alt (k₀ + s) (k₁ + s) (k₂ + s) θ₁ θ₂ = su3Alt k₀ k₁ k₂ θ₁ θ₂ :=
  Finset.sum_congr rfl fun σ _ => by
    have hs (i : Fin 3) : ![k₀ + s, k₁ + s, k₂ + s] i = ![k₀, k₁, k₂] i + s := by fin_cases i <;> rfl
    simp only [hs, add_sub_add_right_eq_sub]
private lemma su3Alt_perm (k₀ k₁ k₂ : ℤ) (τ : S3) (θ₁ θ₂ : ℝ) :
    su3Alt (![k₀, k₁, k₂] (τ 0)) (![k₀, k₁, k₂] (τ 1)) (![k₀, k₁, k₂] (τ 2)) θ₁ θ₂ = ((Equiv.Perm.sign τ : ℤ) : ℂ) * su3Alt k₀ k₁ k₂ θ₁ θ₂ := by
  unfold su3Alt; conv_rhs => rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hv (i : Fin 3) : ![![k₀, k₁, k₂] (τ 0), ![k₀, k₁, k₂] (τ 1), ![k₀, k₁, k₂] (τ 2)] i = ![k₀, k₁, k₂] (τ i) := by fin_cases i <;> rfl
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  simp only [Equiv.coe_mulLeft, Equiv.Perm.coe_mul, Function.comp_apply, hv, map_mul, Units.val_mul, Int.cast_mul]
  linear_combination -(((Equiv.Perm.sign σ : ℤ) : ℂ) * eI (![k₀, k₁, k₂] (τ (σ 0)) - ![k₀, k₁, k₂] (τ (σ 2))) θ₁ * eI (![k₀, k₁, k₂] (τ (σ 1)) - ![k₀, k₁, k₂] (τ (σ 2))) θ₂) * hsq
private lemma su3Alt_swap01 (k₀ k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) : su3Alt k₁ k₀ k₂ θ₁ θ₂ = -su3Alt k₀ k₁ k₂ θ₁ θ₂ := by
  simpa [show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using su3Alt_perm k₀ k₁ k₂ (Equiv.swap 0 1) θ₁ θ₂
private lemma su3Alt_swap12 (k₀ k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) : su3Alt k₀ k₂ k₁ θ₁ θ₂ = -su3Alt k₀ k₁ k₂ θ₁ θ₂ := by
  simpa [show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] using su3Alt_perm k₀ k₁ k₂ (Equiv.swap 1 2) θ₁ θ₂
private lemma su3Alt_swap02 (k₀ k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) : su3Alt k₂ k₁ k₀ θ₁ θ₂ = -su3Alt k₀ k₁ k₂ θ₁ θ₂ := by
  simpa [show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 by decide, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide] using su3Alt_perm k₀ k₁ k₂ (Equiv.swap 0 2) θ₁ θ₂
private lemma su3Alt_eq01 (k k₂ : ℤ) (θ₁ θ₂ : ℝ) : su3Alt k k k₂ θ₁ θ₂ = 0 := by linear_combination (su3Alt_swap01 k k k₂ θ₁ θ₂) / 2
private lemma su3Alt_eq12 (k₀ k : ℤ) (θ₁ θ₂ : ℝ) : su3Alt k₀ k k θ₁ θ₂ = 0 := by linear_combination (su3Alt_swap12 k₀ k k θ₁ θ₂) / 2
private lemma su3AltPQ_neg1 (k : ℤ) (θ₁ θ₂ : ℝ) : su3AltPQ (-1) k θ₁ θ₂ = 0 ∧ su3AltPQ k (-1) θ₁ θ₂ = 0 :=
  ⟨by unfold su3AltPQ; rw [show -1 + k + 2 = k + 1 by ring, su3Alt_eq01], by unfold su3AltPQ; rw [show (-1 : ℤ) + 1 = 0 by ring, su3Alt_eq12]⟩
private lemma g2Alt_eq_su3Alt_sub (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₁ m₂ θ₁ θ₂ = su3Alt m₁ m₂ 0 θ₁ θ₂ - su3Alt m₁ (m₁ - m₂) 0 θ₁ θ₂ := by
  have hneg : ∑ σ : S3, ((Equiv.Perm.sign σ : ℤ) : ℂ) * eI (-(vec3 m₁ m₂ (σ 0) - vec3 m₁ m₂ (σ 2))) θ₁ * eI (-(vec3 m₁ m₂ (σ 1) - vec3 m₁ m₂ (σ 2))) θ₂ = su3Alt (-m₁) (-m₂) 0 θ₁ θ₂ :=
    Finset.sum_congr rfl fun σ _ => by
      have hv (i : Fin 3) : ![-m₁, -m₂, 0] i = -vec3 m₁ m₂ i := by fin_cases i <;> simp [vec3]
      simp only [hv]; rw [show -(vec3 m₁ m₂ (σ 0) - vec3 m₁ m₂ (σ 2)) = -vec3 m₁ m₂ (σ 0) - -vec3 m₁ m₂ (σ 2) by ring, show -(vec3 m₁ m₂ (σ 1) - vec3 m₁ m₂ (σ 2)) = -vec3 m₁ m₂ (σ 1) - -vec3 m₁ m₂ (σ 2) by ring]
  have hflip : su3Alt (-m₁) (-m₂) 0 θ₁ θ₂ = -su3Alt m₁ (m₁ - m₂) 0 θ₁ θ₂ := by rw [← su3Alt_shift (-m₁) (-m₂) 0 m₁, show -m₁ + m₁ = 0 by ring, show -m₂ + m₁ = m₁ - m₂ by ring, zero_add, su3Alt_swap02]
  unfold g2Alt weylG2Sign weylG2Act1 weylG2Act2; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, Finset.sum_add_distrib]; rw [add_comm, hneg, hflip, sub_eq_add_neg]; rfl

/-- Exact decomposition of `g2WeylAlt a b` into `SU(3)` alternating Weyl numerators. -/
theorem g2WeylAlt_eq_su3WeylAlt_sub (a b : ℕ) (θ₁ θ₂ : ℝ) : g2WeylAlt a b θ₁ θ₂ = su3WeylAlt b (a + b + 1) θ₁ θ₂ - su3WeylAlt (a + b + 1) b θ₁ θ₂ := by
  rw [g2WeylAlt, g2Alt_eq_su3Alt_sub, ← su3AltPQ_eq_su3WeylAlt, ← su3AltPQ_eq_su3WeylAlt]; unfold g2Shifted1 g2Shifted2 su3AltPQ; congr 1 <;> (congr 1 <;> push_cast <;> ring)

private def su3DirExp (s : ℤ) (θ₁ θ₂ : ℝ) : ℂ := eI s θ₁ + eI s θ₂ + eI (-s) (θ₁ + θ₂)
private lemma su3Alt_mul_dir (s k₀ k₁ k₂ : ℤ) (θ₁ θ₂ : ℝ) :
    su3Alt k₀ k₁ k₂ θ₁ θ₂ * su3DirExp s θ₁ θ₂ = su3Alt (k₀ + s) k₁ k₂ θ₁ θ₂ + su3Alt k₀ (k₁ + s) k₂ θ₁ θ₂ + su3Alt k₀ k₁ (k₂ + s) θ₁ θ₂ := by
  unfold su3Alt su3DirExp; rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : eI (![k₀, k₁, k₂] (σ 0) - ![k₀, k₁, k₂] (σ 2)) θ₁ * eI s θ₁ = eI (![k₀, k₁, k₂] (σ 0) + s - ![k₀, k₁, k₂] (σ 2)) θ₁ := by rw [eI_mul]; congr 1; ring
  have h2 : eI (![k₀, k₁, k₂] (σ 1) - ![k₀, k₁, k₂] (σ 2)) θ₂ * eI s θ₂ = eI (![k₀, k₁, k₂] (σ 1) + s - ![k₀, k₁, k₂] (σ 2)) θ₂ := by rw [eI_mul]; congr 1; ring
  have h3 : eI (![k₀, k₁, k₂] (σ 0) - ![k₀, k₁, k₂] (σ 2)) θ₁ * eI (![k₀, k₁, k₂] (σ 1) - ![k₀, k₁, k₂] (σ 2)) θ₂ * eI (-s) (θ₁ + θ₂) =
      eI (![k₀, k₁, k₂] (σ 0) - (![k₀, k₁, k₂] (σ 2) + s)) θ₁ * eI (![k₀, k₁, k₂] (σ 1) - (![k₀, k₁, k₂] (σ 2) + s)) θ₂ := by rw [eI_add, show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) by intros; ring, eI_mul, eI_mul]; congr 2 <;> ring
  have hσ : ∀ τ : S3, τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
  generalize ((Equiv.Perm.sign σ : ℤ) : ℂ) = c
  rcases hσ σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Equiv.Perm.coe_one, Equiv.Perm.coe_mul, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2), Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1), id_eq, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 ⊢ <;>
    linear_combination (c * eI _ θ₂) * h1 + (c * eI _ θ₁) * h2 + c * h3

private lemma su3WeylAlt_00_eq_denom (θ₁ θ₂ : ℝ) : su3WeylAlt 0 0 θ₁ θ₂ = su3WeylDenom θ₁ θ₂ := by
  have h00 := su3_compact_weyl_character_formula 0 0 θ₁ θ₂
  have h1 : su3GroupHarmonicRep 0 0 (su3Torus θ₁ θ₂) = LinearMap.id := LinearMap.ext fun P => Subtype.ext <| by
    change su3PolyAut (su3Torus θ₁ θ₂).1 P.1 = P.1; rw [P.1.as_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
    have h1 := (P.2 m hm).1; have h2 := (P.2 m hm).2
    have hm0 : m = 0 := Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> simp <;> omega
    subst hm0; simp [MvPolynomial.monomial_zero']
  have hdim := su3GroupHarmonicRep_char_one 0 0; rw [groupChar_one] at hdim; norm_num at hdim
  have htr : groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂) = 1 := by rw [groupChar, h1, LinearMap.trace_id]; exact_mod_cast hdim
  rw [htr, mul_one] at h00; exact h00.symm

/-- Exact factorizations of `g2WeylDenom` as `su3WeylDenom · (χ_{3̄} - χ₃)`, as a 6-positive-root product, and in real trigonometric form. -/
theorem g2WeylDenom_eq_su3_mul (θ₁ θ₂ : ℝ) : g2WeylDenom θ₁ θ₂ = su3WeylDenom θ₁ θ₂ * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) := by
  rw [g2WeylDenom, g2WeylAlt_eq_su3WeylAlt_sub, ← su3WeylAlt_00_eq_denom, ← su3AltPQ_eq_su3WeylAlt 0 0, ← su3AltPQ_eq_su3WeylAlt 0 1, ← su3AltPQ_eq_su3WeylAlt 1 0]
  unfold su3AltPQ; rw [mul_sub, su3Alt_mul_dir, su3Alt_mul_dir]; norm_num
  rw [su3Alt_eq01 1 0, su3Alt_eq12 2 0, su3Alt_eq01 2 0, ← su3Alt_shift 2 1 (-1) 1, ← su3Alt_shift 2 1 1 (-1)]; norm_num; simp [su3Alt_eq12 1 0]

theorem g2WeylDenom_eq_root_prod (θ₁ θ₂ : ℝ) :
    g2WeylDenom θ₁ θ₂ = (eI 1 (θ₁ / 2) - eI (-1) (θ₁ / 2)) * (eI 1 (θ₂ / 2) - eI (-1) (θ₂ / 2)) * (eI 1 ((θ₁ + θ₂) / 2) - eI (-1) ((θ₁ + θ₂) / 2)) *
      (eI 1 ((θ₁ - θ₂) / 2) - eI (-1) ((θ₁ - θ₂) / 2)) * (eI 1 ((2 * θ₁ + θ₂) / 2) - eI (-1) ((2 * θ₁ + θ₂) / 2)) * (eI 1 ((θ₁ + 2 * θ₂) / 2) - eI (-1) ((θ₁ + 2 * θ₂) / 2)) := by
  have hshort : (eI 1 (θ₁ / 2) - eI (-1) (θ₁ / 2)) * (eI 1 (θ₂ / 2) - eI (-1) (θ₂ / 2)) * (eI 1 ((θ₁ + θ₂) / 2) - eI (-1) ((θ₁ + θ₂) / 2)) = su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂ := by
    have h1 := eI_half_mul (θ₁ / 2) (θ₂ / 2); rw [show θ₁ / 2 + θ₂ / 2 = (θ₁ + θ₂) / 2 by ring, show θ₁ / 2 - θ₂ / 2 = (θ₁ - θ₂) / 2 by ring] at h1
    have h2 : eI 1 ((θ₁ + θ₂) / 2) * eI 1 ((θ₁ + θ₂) / 2) = eI 1 (θ₁ + θ₂) ∧ eI (-1) ((θ₁ + θ₂) / 2) * eI (-1) ((θ₁ + θ₂) / 2) = eI (-1) (θ₁ + θ₂) ∧
        eI 1 ((θ₁ - θ₂) / 2) * eI 1 ((θ₁ + θ₂) / 2) = eI 1 θ₁ ∧ eI (-1) ((θ₁ - θ₂) / 2) * eI (-1) ((θ₁ + θ₂) / 2) = eI (-1) θ₁ ∧
        eI (-1) ((θ₁ - θ₂) / 2) * eI 1 ((θ₁ + θ₂) / 2) = eI 1 θ₂ ∧ eI 1 ((θ₁ - θ₂) / 2) * eI (-1) ((θ₁ + θ₂) / 2) = eI (-1) θ₂ := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold eI; rw [← Complex.exp_add]; congr 1; push_cast; ring)
    simp only [su3DirExp, neg_neg]
    linear_combination (eI 1 ((θ₁ + θ₂) / 2) - eI (-1) ((θ₁ + θ₂) / 2)) * (h1.1 + h1.2.1 - h1.2.2.1 - h1.2.2.2) + h2.1 - h2.2.1 - h2.2.2.1 + h2.2.2.2.1 - h2.2.2.2.2.1 + h2.2.2.2.2.2
  have hlong : (eI 1 ((θ₁ - θ₂) / 2) - eI (-1) ((θ₁ - θ₂) / 2)) * (eI 1 ((2 * θ₁ + θ₂) / 2) - eI (-1) ((2 * θ₁ + θ₂) / 2)) * (eI 1 ((θ₁ + 2 * θ₂) / 2) - eI (-1) ((θ₁ + 2 * θ₂) / 2)) = su3WeylDenom θ₁ θ₂ := by
    have hd : su3TorusDiag θ₁ θ₂ 0 = eI 1 θ₁ ∧ su3TorusDiag θ₁ θ₂ 1 = eI 1 θ₂ ∧ su3TorusDiag θ₁ θ₂ 2 = eI (-1) (θ₁ + θ₂) :=
      ⟨by simp [su3TorusDiag, eI], by simp [su3TorusDiag, eI], by simp only [su3TorusDiag, Matrix.cons_val, eI]; congr 1; push_cast; ring⟩
    rw [su3WeylDenom, hd.1, hd.2.1, hd.2.2]
    have hq1 : eI 1 ((θ₁ + θ₂) / 2) * (eI 1 ((θ₁ - θ₂) / 2) - eI (-1) ((θ₁ - θ₂) / 2)) = eI 1 θ₁ - eI 1 θ₂ := by rw [mul_sub, (eI_half_mul _ _).1, (eI_half_mul _ _).2.2.1]; exact congrArg₂ (· - ·) (by congr 1; ring) (by congr 1; ring)
    have hq2 : eI 1 (-(θ₂ / 2)) * (eI 1 ((2 * θ₁ + θ₂) / 2) - eI (-1) ((2 * θ₁ + θ₂) / 2)) = eI 1 θ₁ - eI (-1) (θ₁ + θ₂) := by rw [mul_sub, (eI_half_mul _ _).1, (eI_half_mul _ _).2.2.1]; exact congrArg₂ (· - ·) (by congr 1; ring) (by unfold eI; congr 1; push_cast; ring)
    have hq3 : eI 1 (-(θ₁ / 2)) * (eI 1 ((θ₁ + 2 * θ₂) / 2) - eI (-1) ((θ₁ + 2 * θ₂) / 2)) = eI 1 θ₂ - eI (-1) (θ₁ + θ₂) := by rw [mul_sub, (eI_half_mul _ _).1, (eI_half_mul _ _).2.2.1]; exact congrArg₂ (· - ·) (by congr 1; ring) (by unfold eI; congr 1; push_cast; ring)
    have hu : eI 1 ((θ₁ + θ₂) / 2) * eI 1 (-(θ₂ / 2)) * eI 1 (-(θ₁ / 2)) = 1 := by rw [← eI_add, ← eI_add, show (θ₁ + θ₂) / 2 + -(θ₂ / 2) + -(θ₁ / 2) = 0 by ring, eI_zero]
    rw [← hq1, ← hq2, ← hq3]; linear_combination -((eI 1 ((θ₁ - θ₂) / 2) - eI (-1) ((θ₁ - θ₂) / 2)) * (eI 1 ((2 * θ₁ + θ₂) / 2) - eI (-1) ((2 * θ₁ + θ₂) / 2)) * (eI 1 ((θ₁ + 2 * θ₂) / 2) - eI (-1) ((θ₁ + 2 * θ₂) / 2))) * hu
  rw [g2WeylDenom_eq_su3_mul, ← hshort, ← hlong]; ring

theorem g2WeylDenom_eq_trig (θ₁ θ₂ : ℝ) :
    g2WeylDenom θ₁ θ₂ = ((-64 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((2 * θ₁ + θ₂) / 2) * Real.sin ((θ₁ + 2 * θ₂) / 2) : ℝ) : ℂ) := by
  rw [g2WeylDenom_eq_root_prod, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin, eI_sub_inv_eq_sin]; simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hI6 : (Complex.I : ℂ) ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num
  linear_combination (64 * (Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ) * (Real.sin ((θ₁ + θ₂) / 2) : ℂ) * (Real.sin ((θ₁ - θ₂) / 2) : ℂ) * (Real.sin ((2 * θ₁ + θ₂) / 2) : ℂ) * (Real.sin ((θ₁ + 2 * θ₂) / 2) : ℂ)) * hI6

/-! ### 2. All-Weight `G₂` Character `g2Char`, Weyl Formulas, `SU(3) ⊂ G₂` Branching, and Trivial Center -/

/-- Exact all-weight compact `G₂` character `χ_{a,b}(θ₁, θ₂)` via its exact `G₂ → SU(3)` branching sum. -/
def g2Char (a b : ℕ) (θ₁ θ₂ : ℝ) : ℂ := ∑ c ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + k - c + 1), groupChar (su3GroupHarmonicRep (c + j) (b + k - j)) (su3Torus θ₁ θ₂)
def g2WeylDim (a b : ℕ) : ℕ := (a + 1) * (b + 1) * (a + b + 2) * (a + 2 * b + 3) * (a + 3 * b + 4) * (2 * a + 3 * b + 5) / 120
theorem g2WeylDim_dvd (a b : ℕ) : 120 ∣ (a + 1) * (b + 1) * (a + b + 2) * (a + 2 * b + 3) * (a + 3 * b + 4) * (2 * a + 3 * b + 5) := by
  have hdvd (m : ℕ) (hm0 : 0 < m) (hm : ∀ x y : Fin m, ((x.1 + 1) * (y.1 + 1) * (x.1 + y.1 + 2) * (x.1 + 2 * y.1 + 3) * (x.1 + 3 * y.1 + 4) * (2 * x.1 + 3 * y.1 + 5)) % m = 0) :
      m ∣ (a + 1) * (b + 1) * (a + b + 2) * (a + 2 * b + 3) * (a + 3 * b + 4) * (2 * a + 3 * b + 5) :=
    Nat.dvd_of_mod_eq_zero <| by simpa only [Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using hm ⟨a % m, Nat.mod_lt a hm0⟩ ⟨b % m, Nat.mod_lt b hm0⟩
  exact (by norm_num : Nat.Coprime 24 5).mul_dvd_of_dvd_of_dvd ((by norm_num : Nat.Coprime 8 3).mul_dvd_of_dvd_of_dvd (hdvd 8 (by norm_num) (by decide)) (hdvd 3 (by norm_num) (by decide))) (hdvd 5 (by norm_num) (by decide))
theorem g2WeylDim_low : g2WeylDim 0 0 = 1 ∧ g2WeylDim 1 0 = 7 ∧ g2WeylDim 0 1 = 14 ∧ g2WeylDim 2 0 = 27 ∧ g2WeylDim 1 1 = 64 ∧ g2WeylDim 3 0 = 77 ∧ g2WeylDim 0 2 = 77 := by decide

private lemma su3AltPQ_mul_shortDiff (p q : ℤ) (θ₁ θ₂ : ℝ) :
    su3AltPQ p q θ₁ θ₂ * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) =
      (su3AltPQ p (q + 1) θ₁ θ₂ - su3AltPQ (p + 1) q θ₁ θ₂) + (su3AltPQ (p + 1) (q - 1) θ₁ θ₂ - su3AltPQ (p - 1) (q + 1) θ₁ θ₂) + (su3AltPQ (p - 1) q θ₁ θ₂ - su3AltPQ p (q - 1) θ₁ θ₂) := by
  unfold su3AltPQ; rw [mul_sub, su3Alt_mul_dir, su3Alt_mul_dir, ← su3Alt_shift _ _ (0 + -1) 1, ← su3Alt_shift _ _ (0 + 1) (-1)]
  rw [show p + q + 2 + -1 = p - 1 + q + 2 by ring, show q + 1 + -1 = q - 1 + 1 by ring, show (0 : ℤ) + -1 + 1 = 0 by ring, show (0 : ℤ) + 1 + -1 = 0 by ring,
    show su3Alt (p + q + 2) (q - 1 + 1) 0 θ₁ θ₂ = su3Alt (p + 1 + (q - 1) + 2) (q - 1 + 1) 0 θ₁ θ₂ by rw [show p + q + 2 = p + 1 + (q - 1) + 2 by ring],
    show su3Alt (p + q + 2 + 1) (q + 1 + 1) 0 θ₁ θ₂ = su3Alt (p + (q + 1) + 2) (q + 1 + 1) 0 θ₁ θ₂ by rw [show p + q + 2 + 1 = p + (q + 1) + 2 by ring],
    show su3Alt (p + q + 2 + 1) (q + 1) 0 θ₁ θ₂ = su3Alt (p + 1 + q + 2) (q + 1) 0 θ₁ θ₂ by rw [show p + q + 2 + 1 = p + 1 + q + 2 by ring],
    show su3Alt (p + q + 2) (q + 1 + 1) 0 θ₁ θ₂ = su3Alt (p - 1 + (q + 1) + 2) (q + 1 + 1) 0 θ₁ θ₂ by rw [show p + q + 2 = p - 1 + (q + 1) + 2 by ring],
    show su3Alt (p - 1 + q + 2) (q - 1 + 1) 0 θ₁ θ₂ = su3Alt (p + (q - 1) + 2) (q - 1 + 1) 0 θ₁ θ₂ by rw [show p - 1 + q + 2 = p + (q - 1) + 2 by ring]]; ring

/-- **Exact Compact `G₂` Weyl Character Formula on `T²`:** `Δ_{G₂}(θ₁, θ₂) · χ_{a,b}(θ₁, θ₂) = A_{a,b}(θ₁, θ₂)`. -/
theorem g2_weyl_character_formula (a b : ℕ) (θ₁ θ₂ : ℝ) : g2WeylDenom θ₁ θ₂ * g2Char a b θ₁ θ₂ = g2WeylAlt a b θ₁ θ₂ := by
  let F (c d : ℤ) : ℂ := su3AltPQ c d θ₁ θ₂ - su3AltPQ d c θ₁ θ₂
  have hlayer (c d : ℕ) (hcd : c ≤ d) : (∑ j ∈ Finset.range (d - c + 1), su3WeylAlt (c + j) (d - j) θ₁ θ₂) * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) =
      (F c ((d : ℤ) + 1) - F c d) - (F ((c : ℤ) - 1) ((d : ℤ) + 1) - F ((c : ℤ) - 1) d) := by
    rw [show ∑ j ∈ Finset.range (d - c + 1), su3WeylAlt (c + j) (d - j) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j) ((d : ℤ) - j) θ₁ θ₂ from
        Finset.sum_congr rfl fun j hj => by rw [← su3AltPQ_eq_su3WeylAlt, Nat.cast_add, Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)], Finset.sum_mul]
    simp_rw [su3AltPQ_mul_shortDiff, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    let g1 (j : ℕ) : ℂ := su3AltPQ ((c : ℤ) + j) ((d : ℤ) + 1 - j) θ₁ θ₂
    let g2 (j : ℕ) : ℂ := su3AltPQ ((c : ℤ) - 1 + j) ((d : ℤ) + 1 - j) θ₁ θ₂
    let g3 (j : ℕ) : ℂ := su3AltPQ ((c : ℤ) - 1 + j) ((d : ℤ) - j) θ₁ θ₂
    have hA : ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j) ((d : ℤ) - j + 1) θ₁ θ₂ - ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j + 1) ((d : ℤ) - j) θ₁ θ₂ = F c ((d : ℤ) + 1) := by
      rw [show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j) ((d : ℤ) - j + 1) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g1 j from Finset.sum_congr rfl fun j _ => by simp only [g1, show (d : ℤ) - j + 1 = (d : ℤ) + 1 - j by ring],
        show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j + 1) ((d : ℤ) - j) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g1 (j + 1) from Finset.sum_congr rfl fun j _ => by simp only [g1, show (c : ℤ) + ((j + 1 : ℕ) : ℤ) = (c : ℤ) + j + 1 by push_cast; ring, show (d : ℤ) + 1 - ((j + 1 : ℕ) : ℤ) = (d : ℤ) - j by push_cast; ring],
        ← Finset.sum_sub_distrib, Finset.sum_range_sub' g1 (d - c + 1)]
      simp only [g1, F, Nat.cast_add, Nat.cast_sub hcd, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero, show (c : ℤ) + ((d : ℤ) - c + 1) = (d : ℤ) + 1 by ring, show (d : ℤ) + 1 - ((d : ℤ) - c + 1) = c by ring]
    have hB : ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j + 1) ((d : ℤ) - j - 1) θ₁ θ₂ - ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j - 1) ((d : ℤ) - j + 1) θ₁ θ₂ =
        (su3AltPQ ((d : ℤ) + 1) ((c : ℤ) - 1) θ₁ θ₂ + su3AltPQ d c θ₁ θ₂) - (su3AltPQ ((c : ℤ) - 1) ((d : ℤ) + 1) θ₁ θ₂ + su3AltPQ c d θ₁ θ₂) := by
      have hs := Finset.sum_range_sub (fun j => g2 (j + 1) + g2 j) (d - c + 1)
      simp only [show ∀ j, (g2 (j + 1 + 1) + g2 (j + 1)) - (g2 (j + 1) + g2 j) = g2 (j + 2) - g2 j by intro; ring] at hs
      rw [show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j + 1) ((d : ℤ) - j - 1) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g2 (j + 2) from Finset.sum_congr rfl fun j _ => by simp only [g2, show (c : ℤ) - 1 + ((j + 2 : ℕ) : ℤ) = (c : ℤ) + j + 1 by push_cast; ring, show (d : ℤ) + 1 - ((j + 2 : ℕ) : ℤ) = (d : ℤ) - j - 1 by push_cast; ring],
        show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j - 1) ((d : ℤ) - j + 1) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g2 j from Finset.sum_congr rfl fun j _ => by simp only [g2, show (c : ℤ) - 1 + j = (c : ℤ) + j - 1 by ring, show (d : ℤ) + 1 - j = (d : ℤ) - j + 1 by ring],
        ← Finset.sum_sub_distrib, hs]
      simp only [g2, Nat.cast_add, Nat.cast_sub hcd, Nat.cast_zero, Nat.cast_one, zero_add, add_zero, sub_zero,
        show (c : ℤ) - 1 + ((d : ℤ) - c + 1 + 1) = (d : ℤ) + 1 by ring, show (d : ℤ) + 1 - ((d : ℤ) - c + 1 + 1) = (c : ℤ) - 1 by ring,
        show (c : ℤ) - 1 + ((d : ℤ) - c + 1) = d by ring, show (d : ℤ) + 1 - ((d : ℤ) - c + 1) = c by ring, show (c : ℤ) - 1 + 1 = c by ring, show (d : ℤ) + 1 - 1 = d by ring]; ring
    have hC : ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j - 1) ((d : ℤ) - j) θ₁ θ₂ - ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j) ((d : ℤ) - j - 1) θ₁ θ₂ = F ((c : ℤ) - 1) d := by
      rw [show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j - 1) ((d : ℤ) - j) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g3 j from Finset.sum_congr rfl fun j _ => by simp only [g3, show (c : ℤ) - 1 + j = (c : ℤ) + j - 1 by ring],
        show ∑ j ∈ Finset.range (d - c + 1), su3AltPQ ((c : ℤ) + j) ((d : ℤ) - j - 1) θ₁ θ₂ = ∑ j ∈ Finset.range (d - c + 1), g3 (j + 1) from Finset.sum_congr rfl fun j _ => by simp only [g3, show (c : ℤ) - 1 + ((j + 1 : ℕ) : ℤ) = (c : ℤ) + j by push_cast; ring, show (d : ℤ) - ((j + 1 : ℕ) : ℤ) = (d : ℤ) - j - 1 by push_cast; ring],
        ← Finset.sum_sub_distrib, Finset.sum_range_sub' g3 (d - c + 1)]
      simp only [g3, F, Nat.cast_add, Nat.cast_sub hcd, Nat.cast_zero, Nat.cast_one, add_zero, sub_zero, show (c : ℤ) - 1 + ((d : ℤ) - c + 1) = d by ring, show (d : ℤ) - ((d : ℤ) - c + 1) = (c : ℤ) - 1 by ring]
    rw [hA, hB, hC]; simp only [F]; ring
  rw [g2WeylDenom_eq_su3_mul, mul_right_comm, g2Char, Finset.mul_sum]
  have hpush : (∑ c ∈ Finset.range (b + 1), su3WeylDenom θ₁ θ₂ * ∑ k ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + k - c + 1), groupChar (su3GroupHarmonicRep (c + j) (b + k - j)) (su3Torus θ₁ θ₂)) * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) =
      ∑ k ∈ Finset.range (a + 1), ∑ c ∈ Finset.range (b + 1), (∑ j ∈ Finset.range (b + k - c + 1), su3WeylAlt (c + j) (b + k - j) θ₁ θ₂) * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) := by
    simp_rw [Finset.mul_sum, su3_compact_weyl_character_formula]; rw [Finset.sum_comm, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _
  have hinner (k : ℕ) : ∑ c ∈ Finset.range (b + 1), (∑ j ∈ Finset.range (b + k - c + 1), su3WeylAlt (c + j) (b + k - j) θ₁ θ₂) * (su3DirExp (-1) θ₁ θ₂ - su3DirExp 1 θ₁ θ₂) = F b (((b + k : ℕ) : ℤ) + 1) - F b (b + k : ℕ) := by
    let G (n : ℕ) : ℂ := F ((n : ℤ) - 1) (((b + k : ℕ) : ℤ) + 1) - F ((n : ℤ) - 1) (b + k : ℕ)
    rw [show _ = ∑ c ∈ Finset.range (b + 1), (G (c + 1) - G c) from Finset.sum_congr rfl fun c hc => by rw [hlayer c (b + k) (by have := Finset.mem_range.mp hc; omega)]; simp only [G, Nat.cast_add, Nat.cast_one, add_sub_cancel_right],
      Finset.sum_range_sub G (b + 1)]; simp only [G, F, Nat.cast_zero, zero_sub, (su3AltPQ_neg1 _ _ _).1, (su3AltPQ_neg1 _ _ _).2, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; ring
  rw [hpush]; simp_rw [hinner]
  rw [show _ = ∑ k ∈ Finset.range (a + 1), (F b ((b : ℤ) + ((k + 1 : ℕ) : ℤ)) - F b ((b : ℤ) + (k : ℤ))) from Finset.sum_congr rfl fun _ _ => by push_cast; rw [add_assoc],
    Finset.sum_range_sub (fun k => F b ((b : ℤ) + (k : ℤ))) (a + 1), g2WeylAlt_eq_su3WeylAlt_sub, ← su3AltPQ_eq_su3WeylAlt, ← su3AltPQ_eq_su3WeylAlt]
  simp only [F, Nat.cast_zero, add_zero, sub_self, sub_zero, Nat.cast_add, Nat.cast_one, show (b : ℤ) + ((a : ℤ) + 1) = (a : ℤ) + (b : ℤ) + 1 by ring]

/-- Exact evaluation at `(0, 0)` equals the Weyl dimension `g2WeylDim a b`. -/
theorem g2Char_zero (a b : ℕ) : g2Char a b 0 0 = (g2WeylDim a b : ℂ) := by
  let Q (x y : ℂ) : ℂ := (y - x + 1) * (x + 1) * (y + 2) * (y + x + 3) * (y + 2 * x + 4) * (2 * y + x + 5)
  have hlin (n : ℕ) (x y : ℂ) : 6 * ∑ j ∈ Finset.range n, (x + (j : ℂ)) * (y - (j : ℂ)) = (n : ℂ) * (6 * x * y + 3 * ((n : ℂ) - 1) * (y - x) - ((n : ℂ) - 1) * (2 * (n : ℂ) - 1)) := by
    induction n with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hD (c d : ℕ) (hcd : c ≤ d) : 120 * ∑ j ∈ Finset.range (d - c + 1), groupChar (su3GroupHarmonicRep (c + j) (d - j)) (su3Torus 0 0) = (Q (c : ℂ) (d : ℂ) - Q (c : ℂ) ((d : ℂ) - 1)) - (Q ((c : ℂ) - 1) (d : ℂ) - Q ((c : ℂ) - 1) ((d : ℂ) - 1)) := by
    let S : ℂ := ∑ j ∈ Finset.range (d - c + 1), (((c : ℂ) + 1) + (j : ℂ)) * (((d : ℂ) + 1) - (j : ℂ))
    have hsum : ∑ j ∈ Finset.range (d - c + 1), groupChar (su3GroupHarmonicRep (c + j) (d - j)) (su3Torus 0 0) = (((c : ℂ) + (d : ℂ) + 2) / 2) * S := by
      simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_; rw [su3Torus_zero, su3GroupHarmonicRep_char_one, Nat.cast_sub (by have := Finset.mem_range.mp hj; omega)]; push_cast; ring
    rw [hsum, show (120 : ℂ) * ((((c : ℂ) + (d : ℂ) + 2) / 2) * S) = 10 * ((c : ℂ) + (d : ℂ) + 2) * (6 * S) by ring, hlin, Nat.cast_add, Nat.cast_sub hcd]; simp only [Q]; push_cast; ring
  have h120 : 120 * g2Char a b 0 0 = Q (b : ℂ) ((b : ℂ) + (a : ℂ)) := by
    unfold g2Char; rw [Finset.sum_comm, Finset.mul_sum]
    have hstep (k : ℕ) : 120 * ∑ c ∈ Finset.range (b + 1), ∑ j ∈ Finset.range (b + k - c + 1), groupChar (su3GroupHarmonicRep (c + j) (b + k - j)) (su3Torus 0 0) = Q (b : ℂ) ((b : ℂ) + (k : ℂ)) - Q (b : ℂ) ((b : ℂ) + (k : ℂ) - 1) := by
      rw [Finset.mul_sum, show _ = ∑ c ∈ Finset.range (b + 1), ((Q (((c + 1 : ℕ) : ℂ) - 1) ((b + k : ℕ) : ℂ) - Q (((c + 1 : ℕ) : ℂ) - 1) (((b + k : ℕ) : ℂ) - 1)) -
            (Q ((c : ℂ) - 1) ((b + k : ℕ) : ℂ) - Q ((c : ℂ) - 1) (((b + k : ℕ) : ℂ) - 1))) from Finset.sum_congr rfl fun c hc => by rw [hD c (b + k) (by have := Finset.mem_range.mp hc; omega)]; push_cast; ring,
        Finset.sum_range_sub (fun c => Q ((c : ℂ) - 1) ((b + k : ℕ) : ℂ) - Q ((c : ℂ) - 1) (((b + k : ℕ) : ℂ) - 1)) (b + 1)]; simp only [Q]; push_cast; ring
    simp_rw [hstep]; rw [show _ = ∑ k ∈ Finset.range (a + 1), (Q (b : ℂ) ((b : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) - Q (b : ℂ) ((b : ℂ) + (k : ℂ) - 1)) from Finset.sum_congr rfl fun _ _ => by push_cast; ring,
      Finset.sum_range_sub (fun k => Q (b : ℂ) ((b : ℂ) + (k : ℂ) - 1)) (a + 1)]; simp only [Q]; push_cast; ring
  have hcast : (120 : ℂ) * (g2WeylDim a b : ℂ) = Q (b : ℂ) ((b : ℂ) + (a : ℂ)) := by
    have hn : (120 : ℂ) * (g2WeylDim a b : ℂ) = ((a : ℂ) + 1) * ((b : ℂ) + 1) * ((a : ℂ) + (b : ℂ) + 2) * ((a : ℂ) + 2 * (b : ℂ) + 3) * ((a : ℂ) + 3 * (b : ℂ) + 4) * (2 * (a : ℂ) + 3 * (b : ℂ) + 5) := by exact_mod_cast Nat.mul_div_cancel' (g2WeylDim_dvd a b)
    rw [hn]; simp only [Q]; ring
  linear_combination (h120 - hcast) / 120

private lemma su3GroupHarmonicRep_char_continuous (p q : ℕ) : Continuous (fun r : ℝ × ℝ => groupChar (su3GroupHarmonicRep p q) (su3Torus r.1 r.2)) := by
  let b := Module.finBasis ℂ (SL3Harmonic p q)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (SL3Harmonic p q).subtype (Submodule.ker_subtype _)
  have hmon (θ₁ θ₂ : ℝ) (m : Var6 →₀ ℕ) : su3PolyAut (su3Torus θ₁ θ₂).1 (MvPolynomial.monomial m (1 : ℂ)) =
      ((su3TorusDiag θ₁ θ₂ 0 ^ m (Sum.inl 0) * su3TorusDiag θ₁ θ₂ 1 ^ m (Sum.inl 1) * su3TorusDiag θ₁ θ₂ 2 ^ m (Sum.inl 2)) *
       (star (su3TorusDiag θ₁ θ₂ 0) ^ m (Sum.inr 0) * star (su3TorusDiag θ₁ θ₂ 1) ^ m (Sum.inr 1) * star (su3TorusDiag θ₁ θ₂ 2) ^ m (Sum.inr 2))) • MvPolynomial.monomial m (1 : ℂ) := by
    have hm : MvPolynomial.monomial m (1 : ℂ) = MvPolynomial.X (Sum.inl 0) ^ m (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) ^ m (Sum.inl 1) * MvPolynomial.X (Sum.inl 2) ^ m (Sum.inl 2) * MvPolynomial.X (Sum.inr 0) ^ m (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) ^ m (Sum.inr 1) * MvPolynomial.X (Sum.inr 2) ^ m (Sum.inr 2) := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]; exact congrArg (fun d => MvPolynomial.monomial d (1 : ℂ)) (Finsupp.ext fun v => by rcases v with i | i <;> fin_cases i <;> simp)
    have hX : (∀ j : Fin 3, su3PolyAut (su3Torus θ₁ θ₂).1 (MvPolynomial.X (Sum.inl j)) = MvPolynomial.C (su3TorusDiag θ₁ θ₂ j) * MvPolynomial.X (Sum.inl j)) ∧ (∀ j : Fin 3, su3PolyAut (su3Torus θ₁ θ₂).1 (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C (star (su3TorusDiag θ₁ θ₂ j)) * MvPolynomial.X (Sum.inr j)) :=
      ⟨fun j => by fin_cases j <;> simp [su3PolyAut, su3Torus, Fin.sum_univ_three], fun j => by fin_cases j <;> simp [su3PolyAut, su3Torus, Fin.sum_univ_three]⟩
    rw [hm]; simp only [map_mul, map_pow, hX.1, hX.2, mul_pow]; simp only [← map_pow, ← MvPolynomial.smul_eq_C_mul, smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
  have htr (θ₁ θ₂ : ℝ) : groupChar (su3GroupHarmonicRep p q) (su3Torus θ₁ θ₂) = ∑ i, ∑ m ∈ (b i).1.support,
      ((su3TorusDiag θ₁ θ₂ 0 ^ m (Sum.inl 0) * su3TorusDiag θ₁ θ₂ 1 ^ m (Sum.inl 1) * su3TorusDiag θ₁ θ₂ 2 ^ m (Sum.inl 2)) * (star (su3TorusDiag θ₁ θ₂ 0) ^ m (Sum.inr 0) * star (su3TorusDiag θ₁ θ₂ 1) ^ m (Sum.inr 1) * star (su3TorusDiag θ₁ θ₂ 2) ^ m (Sum.inr 2))) * (b.repr (π (MvPolynomial.monomial m (MvPolynomial.coeff m (b i).1))) i) := by
    rw [groupChar, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hact : su3GroupHarmonicRep p q (su3Torus θ₁ θ₂) (b i) = π (su3PolyAut (su3Torus θ₁ θ₂).1 (b i).1) := (LinearMap.congr_fun hπ _).symm
    conv_lhs => rw [hact, (b i).1.as_sum, map_sum, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_; rw [show MvPolynomial.monomial m (MvPolynomial.coeff m (b i).1) = MvPolynomial.coeff m (b i).1 • MvPolynomial.monomial m (1 : ℂ) by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, hmon, smul_comm, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hd (j : Fin 3) : Continuous (fun r : ℝ × ℝ => su3TorusDiag r.1 r.2 j) := by fin_cases j <;> (dsimp [su3TorusDiag]; fun_prop)
  simp_rw [htr]; exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (((((hd 0).pow _).mul ((hd 1).pow _)).mul ((hd 2).pow _)).mul ((((continuous_star.comp (hd 0)).pow _).mul ((continuous_star.comp (hd 1)).pow _)).mul ((continuous_star.comp (hd 2)).pow _))).mul continuous_const

theorem g2Char_continuous (a b : ℕ) : Continuous (fun r : ℝ × ℝ => g2Char a b r.1 r.2) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => su3GroupHarmonicRep_char_continuous _ _

private lemma eq_of_g2WeylDenom_mul_eq (f g : ℝ → ℝ → ℂ) (hf : Continuous (fun r : ℝ × ℝ => f r.1 r.2)) (hg : Continuous (fun r : ℝ × ℝ => g r.1 r.2))
    (h : ∀ θ₁ θ₂ : ℝ, g2WeylDenom θ₁ θ₂ * f θ₁ θ₂ = g2WeylDenom θ₁ θ₂ * g θ₁ θ₂) (θ₁ θ₂ : ℝ) : f θ₁ θ₂ = g θ₁ θ₂ := by
  have hpos (a' c' : ℝ) (hc' : 0 < c') : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a' + c' * t) ≠ 0 := by
    let k : ℤ := Int.floor (a' / Real.pi); have hlo : (k : ℝ) * Real.pi ≤ a' := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _); have hhi : a' < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a') / c', div_pos (by linarith) hc', fun t ht0 htd h0 => ?_⟩; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) (le_of_lt Real.pi_pos)
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc').mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) (le_of_lt Real.pi_pos)
    omega
  obtain ⟨δ₁, hδ₁, hs₁⟩ := hpos (θ₁ / 2) (1 / 2) (by norm_num); obtain ⟨δ₂, hδ₂, hs₂⟩ := hpos (θ₂ / 2) 1 (by norm_num); obtain ⟨δ₃, hδ₃, hs₃⟩ := hpos ((θ₁ + θ₂) / 2) (3 / 2) (by norm_num)
  obtain ⟨δ₄, hδ₄, hs₄'⟩ := hpos (-(θ₁ - θ₂) / 2) (1 / 2) (by norm_num); obtain ⟨δ₅, hδ₅, hs₅⟩ := hpos ((2 * θ₁ + θ₂) / 2) 2 (by norm_num); obtain ⟨δ₆, hδ₆, hs₆⟩ := hpos ((θ₁ + 2 * θ₂) / 2) (5 / 2) (by norm_num)
  have hs₄ (t : ℝ) (ht0 : 0 < t) (htd : t < δ₄) : Real.sin ((θ₁ - θ₂) / 2 + (-(1 / 2)) * t) ≠ 0 := fun h0 => hs₄' t ht0 htd (by rw [show -(θ₁ - θ₂) / 2 + 1 / 2 * t = -((θ₁ - θ₂) / 2 + (-(1 / 2)) * t) by ring, Real.sin_neg, h0, neg_zero])
  let δ := min δ₁ (min δ₂ (min δ₃ (min δ₄ (min δ₅ δ₆)))); have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (lt_min hδ₅ hδ₆))))
  let u : ℕ → ℝ × ℝ := fun n => (θ₁ + δ / ((n : ℝ) + 2), θ₂ + 2 * (δ / ((n : ℝ) + 2)))
  have heq (n : ℕ) : f (u n).1 (u n).2 = g (u n).1 (u n).2 := by
    have ht0 : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity); have htd : δ / ((n : ℝ) + 2) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    refine mul_left_cancel₀ ?_ (h (u n).1 (u n).2); rw [g2WeylDenom_eq_trig]; apply Complex.ofReal_ne_zero.mpr
    rw [show (u n).1 / 2 = θ₁ / 2 + (1 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show (u n).2 / 2 = θ₂ / 2 + 1 * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring,
      show ((u n).1 + (u n).2) / 2 = (θ₁ + θ₂) / 2 + (3 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show ((u n).1 - (u n).2) / 2 = (θ₁ - θ₂) / 2 + (-(1 / 2)) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring,
      show (2 * (u n).1 + (u n).2) / 2 = (2 * θ₁ + θ₂) / 2 + 2 * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring, show ((u n).1 + 2 * (u n).2) / 2 = (θ₁ + 2 * θ₂) / 2 + (5 / 2) * (δ / ((n : ℝ) + 2)) by dsimp [u]; ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hs₁ _ ht0 (lt_of_lt_of_le htd (min_le_left _ _)))) (hs₂ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (min_le_left _ _)))))
      (hs₃ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))) (hs₄ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))
      (hs₅ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))))) (hs₆ _ ht0 (lt_of_lt_of_le htd (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds (θ₁, θ₂)) := (by simpa using tendsto_const_nhds.add htend : Filter.Tendsto (fun n => (u n).1) Filter.atTop (nhds θ₁)).prodMk_nhds (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul htend))
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

/-- **Exact `SU(3) ⊂ G₂` Torus Character Branching** for `1`, `7`, `14`, `27`, and `64` via concrete compact `SU(3)` group characters. -/
theorem g2_su3_branching (θ₁ θ₂ : ℝ) :
    (g2Char 0 0 θ₁ θ₂ = groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (g2Char 1 0 θ₁ θ₂ = groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (g2Char 0 1 θ₁ θ₂ = groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂)) ∧
    (g2Char 2 0 θ₁ θ₂ = groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 2 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 2) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 0) (su3Torus θ₁ θ₂)) ∧
    (g2Char 1 1 θ₁ θ₂ = groupChar (su3GroupHarmonicRep 2 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 1 2) (su3Torus θ₁ θ₂) + 2 * groupChar (su3GroupHarmonicRep 1 1) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 2 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 2) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 1 0) (su3Torus θ₁ θ₂) + groupChar (su3GroupHarmonicRep 0 1) (su3Torus θ₁ θ₂)) :=
  ⟨by simp [g2Char], by simp [g2Char, Finset.sum_range_succ]; ring, by simp [g2Char, Finset.sum_range_succ]; ring, by simp [g2Char, Finset.sum_range_succ]; ring, by simp [g2Char, Finset.sum_range_succ]; ring⟩

private def g2ShortSum (θ₁ θ₂ : ℝ) : ℂ := eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂ + eI 1 (θ₁ + θ₂) + eI (-1) (θ₁ + θ₂)
private def g2LongSum (θ₁ θ₂ : ℝ) : ℂ := eI 1 θ₁ * eI (-1) θ₂ + eI (-1) θ₁ * eI 1 θ₂ + eI 2 θ₁ * eI 1 θ₂ + eI (-2) θ₁ * eI (-1) θ₂ + eI 1 θ₁ * eI 2 θ₂ + eI (-1) θ₁ * eI (-2) θ₂
private lemma g2Alt_wall_eq (m : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m m θ₁ θ₂ = 0 ∧ g2Alt (2 * m) m θ₁ θ₂ = 0 ∧ g2Alt m 0 θ₁ θ₂ = 0 :=
  ⟨by rw [g2Alt_eq_su3Alt_sub, sub_self, su3Alt_eq01, su3Alt_eq12, sub_zero], by rw [g2Alt_eq_su3Alt_sub, show 2 * m - m = m by ring, sub_self], by rw [g2Alt_eq_su3Alt_sub, sub_zero, su3Alt_eq12, su3Alt_eq01, sub_zero]⟩
private lemma g2Alt_reflect_alpha1 (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₁ (m₁ - m₂) θ₁ θ₂ = -g2Alt m₁ m₂ θ₁ θ₂ := by rw [g2Alt_eq_su3Alt_sub, g2Alt_eq_su3Alt_sub, show m₁ - (m₁ - m₂) = m₂ by ring]; ring
private lemma g2Alt_reflect_alpha2 (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₂ m₁ θ₁ θ₂ = -g2Alt m₁ m₂ θ₁ θ₂ := by
  rw [g2Alt_eq_su3Alt_sub, g2Alt_eq_su3Alt_sub, su3Alt_swap01 m₁ m₂ 0, show su3Alt m₂ (m₂ - m₁) 0 θ₁ θ₂ = -su3Alt m₁ (m₁ - m₂) 0 θ₁ θ₂ by rw [← su3Alt_shift m₂ (m₂ - m₁) 0 (m₁ - m₂), show m₂ + (m₁ - m₂) = m₁ by ring, show m₂ - m₁ + (m₁ - m₂) = 0 by ring, zero_add, su3Alt_swap12]]; ring
private lemma su3Alt_zero3 (a b s : ℤ) (θ₁ θ₂ : ℝ) : su3Alt a b s θ₁ θ₂ = su3Alt (a - s) (b - s) 0 θ₁ θ₂ := by rw [← su3Alt_shift a b s (-s), show a + -s = a - s by ring, show b + -s = b - s by ring, add_neg_cancel]

private lemma g2Alt_mul_shortSum (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₁ m₂ θ₁ θ₂ * g2ShortSum θ₁ θ₂ = g2Alt (m₁ + 1) (m₂ + 1) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ + 1) m₂ θ₁ θ₂ + g2Alt (m₁ - 1) m₂ θ₁ θ₂ + g2Alt m₁ (m₂ + 1) θ₁ θ₂ + g2Alt m₁ (m₂ - 1) θ₁ θ₂ := by
  rw [show g2ShortSum θ₁ θ₂ = su3DirExp 1 θ₁ θ₂ + su3DirExp (-1) θ₁ θ₂ by simp only [g2ShortSum, su3DirExp, neg_neg]; ring]; simp only [g2Alt_eq_su3Alt_sub, mul_add, sub_mul, su3Alt_mul_dir, zero_add]
  rw [su3Alt_zero3 m₁ m₂ 1, su3Alt_zero3 m₁ m₂ (-1), su3Alt_zero3 m₁ (m₁ - m₂) 1, su3Alt_zero3 m₁ (m₁ - m₂) (-1), show m₁ + -1 = m₁ - 1 by ring, show m₂ + -1 = m₂ - 1 by ring, show m₁ - -1 = m₁ + 1 by ring, show m₂ - -1 = m₂ + 1 by ring,
    show m₁ - m₂ + -1 = m₁ - m₂ - 1 by ring, show m₁ - m₂ - -1 = m₁ - m₂ + 1 by ring, show m₁ + 1 - (m₂ + 1) = m₁ - m₂ by ring, show m₁ - 1 - (m₂ - 1) = m₁ - m₂ by ring, show m₁ + 1 - m₂ = m₁ - m₂ + 1 by ring, show m₁ - 1 - m₂ = m₁ - m₂ - 1 by ring, show m₁ - (m₂ + 1) = m₁ - m₂ - 1 by ring, show m₁ - (m₂ - 1) = m₁ - m₂ + 1 by ring]; ring
private lemma g2Alt_mul_longSum (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) : g2Alt m₁ m₂ θ₁ θ₂ * g2LongSum θ₁ θ₂ = g2Alt (m₁ + 2) (m₂ + 1) θ₁ θ₂ + g2Alt (m₁ - 2) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ + 2) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ - 2) θ₁ θ₂ + g2Alt (m₁ + 1) (m₂ - 1) θ₁ θ₂ + g2Alt (m₁ - 1) (m₂ + 1) θ₁ θ₂ := by
  have hlong : g2LongSum θ₁ θ₂ = su3DirExp 1 θ₁ θ₂ * su3DirExp (-1) θ₁ θ₂ - 3 := by
    simp only [g2LongSum, su3DirExp, neg_neg]
    have h1 : eI 1 θ₁ * eI (-1) θ₁ = 1 ∧ eI 1 θ₂ * eI (-1) θ₂ = 1 ∧ eI (-1) (θ₁ + θ₂) * eI 1 (θ₁ + θ₂) = 1 := ⟨by rw [eI_mul]; simp [eI], by rw [eI_mul]; simp [eI], by rw [eI_mul]; simp [eI]⟩
    have h2 : eI 1 θ₁ * eI 1 (θ₁ + θ₂) = eI 2 θ₁ * eI 1 θ₂ ∧ eI (-1) θ₁ * eI (-1) (θ₁ + θ₂) = eI (-2) θ₁ * eI (-1) θ₂ ∧ eI 1 θ₂ * eI 1 (θ₁ + θ₂) = eI 1 θ₁ * eI 2 θ₂ ∧ eI (-1) θ₂ * eI (-1) (θ₁ + θ₂) = eI (-1) θ₁ * eI (-2) θ₂ := ⟨by rw [eI_add, ← mul_assoc, eI_mul]; rfl, by rw [eI_add, ← mul_assoc, eI_mul]; rfl, by rw [eI_add, mul_left_comm, eI_mul]; rfl, by rw [eI_add, mul_left_comm, eI_mul]; rfl⟩
    linear_combination -(h1.1 + h1.2.1 + h1.2.2 + h2.1 + h2.2.1 + h2.2.2.1 + h2.2.2.2)
  have hsu3 (k₀ k₁ : ℤ) : su3Alt k₀ k₁ 0 θ₁ θ₂ * (su3DirExp 1 θ₁ θ₂ * su3DirExp (-1) θ₁ θ₂ - 3) = su3Alt (k₀ + 1) (k₁ - 1) 0 θ₁ θ₂ + su3Alt (k₀ - 1) (k₁ + 1) 0 θ₁ θ₂ + su3Alt (k₀ + 2) (k₁ + 1) 0 θ₁ θ₂ + su3Alt (k₀ - 2) (k₁ - 1) 0 θ₁ θ₂ + su3Alt (k₀ + 1) (k₁ + 2) 0 θ₁ θ₂ + su3Alt (k₀ - 1) (k₁ - 2) 0 θ₁ θ₂ := by
    rw [mul_sub, ← mul_assoc, su3Alt_mul_dir, add_mul, add_mul, su3Alt_mul_dir, su3Alt_mul_dir, su3Alt_mul_dir]; simp only [zero_add, add_neg_cancel_right]
    rw [su3Alt_zero3 (k₀ + 1) k₁ (-1), su3Alt_zero3 k₀ (k₁ + 1) (-1), su3Alt_zero3 (k₀ + -1) k₁ 1, su3Alt_zero3 k₀ (k₁ + -1) 1, show k₀ + 1 - -1 = k₀ + 2 by ring, show k₁ - -1 = k₁ + 1 by ring, show k₀ - -1 = k₀ + 1 by ring, show k₁ + 1 - -1 = k₁ + 2 by ring, show k₀ + -1 - 1 = k₀ - 2 by ring, show k₁ + -1 - 1 = k₁ - 2 by ring, show k₀ + -1 = k₀ - 1 by ring, show k₁ + -1 = k₁ - 1 by ring, show (1 : ℤ) + -1 = 0 by ring]; ring
  rw [hlong]; simp only [g2Alt_eq_su3Alt_sub, sub_mul, hsu3]; rw [show m₁ + 2 - (m₂ + 1) = m₁ - m₂ + 1 by ring, show m₁ - 2 - (m₂ - 1) = m₁ - m₂ - 1 by ring, show m₁ + 1 - (m₂ + 2) = m₁ - m₂ - 1 by ring, show m₁ - 1 - (m₂ - 2) = m₁ - m₂ + 1 by ring, show m₁ + 1 - (m₂ - 1) = m₁ - m₂ + 2 by ring, show m₁ - 1 - (m₂ + 1) = m₁ - m₂ - 2 by ring]; ring

/-- Explicit torus character formulas for `7` and `14` on `T² ⊂ G₂`. -/
theorem g2Char_10_eq (θ₁ θ₂ : ℝ) : g2Char 1 0 θ₁ θ₂ = 1 + g2ShortSum θ₁ θ₂ ∧ g2Char 1 0 θ₁ θ₂ = ((1 + 2 * Real.cos θ₁ + 2 * Real.cos θ₂ + 2 * Real.cos (θ₁ + θ₂) : ℝ) : ℂ) := by
  have h1 : g2Char 1 0 θ₁ θ₂ = 1 + g2ShortSum θ₁ θ₂ := eq_of_g2WeylDenom_mul_eq (g2Char 1 0) (fun φ₁ φ₂ => 1 + g2ShortSum φ₁ φ₂) (g2Char_continuous 1 0) (by unfold g2ShortSum eI; fun_prop) (fun φ₁ φ₂ => by
    rw [g2_weyl_character_formula, mul_add, mul_one, g2WeylDenom]; conv_rhs => dsimp only [g2WeylAlt]; rw [g2Alt_mul_shortSum]
    unfold g2WeylAlt g2Shifted1 g2Shifted2; norm_num
    have hw1 := (g2Alt_wall_eq 1 φ₁ φ₂).2.1; have hw2 := (g2Alt_wall_eq 2 φ₁ φ₂).2.1; norm_num at hw1 hw2
    rw [hw1, hw2, (g2Alt_wall_eq 2 φ₁ φ₂).1, (g2Alt_wall_eq 3 φ₁ φ₂).1, show (1 : ℤ) = 3 - 2 by rfl, g2Alt_reflect_alpha1 3 2]; ring) θ₁ θ₂
  refine ⟨h1, ?_⟩
  rw [h1, g2ShortSum, show (1 : ℂ) + (eI 1 θ₁ + eI (-1) θ₁ + eI 1 θ₂ + eI (-1) θ₂ + eI 1 (θ₁ + θ₂) + eI (-1) (θ₁ + θ₂)) = 1 + (eI 1 θ₁ + eI (-1) θ₁) + (eI 1 θ₂ + eI (-1) θ₂) + (eI 1 (θ₁ + θ₂) + eI (-1) (θ₁ + θ₂)) by ring, eI_add_inv_eq_cos, eI_add_inv_eq_cos, eI_add_inv_eq_cos]; push_cast; ring

theorem g2Char_01_eq (θ₁ θ₂ : ℝ) : g2Char 0 1 θ₁ θ₂ = g2Char 1 0 θ₁ θ₂ + 1 + g2LongSum θ₁ θ₂ :=
  eq_of_g2WeylDenom_mul_eq (g2Char 0 1) (fun φ₁ φ₂ => g2Char 1 0 φ₁ φ₂ + 1 + g2LongSum φ₁ φ₂) (g2Char_continuous 0 1) (((g2Char_continuous 1 0).add continuous_const).add (by unfold g2LongSum eI; fun_prop)) (fun φ₁ φ₂ => by
    rw [g2_weyl_character_formula, mul_add, mul_add, mul_one, g2_weyl_character_formula, g2WeylDenom]; conv_rhs => dsimp only [g2WeylAlt]; rw [g2Alt_mul_longSum]
    unfold g2WeylAlt g2Shifted1 g2Shifted2; norm_num; rw [(g2Alt_wall_eq 1 φ₁ φ₂).1, (g2Alt_wall_eq 4 φ₁ φ₂).1, (g2Alt_wall_eq 2 φ₁ φ₂).2.2, show (1 : ℤ) = 4 - 3 by rfl, g2Alt_reflect_alpha1 4 3, g2Alt_reflect_alpha2 3 2]; ring) θ₁ θ₂

/-- **Trivial Center of Compact `G₂` (`Z(G₂) ∩ T² = {1}`):** `su3CenterOmega` is non-central in `G₂` (`χ_7(2π/3, 2π/3) = -2 ≠ ±7`), and the only torus element acting as a unit scalar on `7` is `1`. -/
theorem g2_trivial_center :
    (g2Char 1 0 (2 * Real.pi / 3) (2 * Real.pi / 3) = -2 ∧ (-2 : ℂ) ≠ 7 ∧ (-2 : ℂ) ≠ -7) ∧
    (∀ θ₁ θ₂ : ℝ, ∀ c : ℂ, ‖c‖ = 1 → g2Char 1 0 θ₁ θ₂ = 7 * c → c = 1 ∧ su3Torus θ₁ θ₂ = 1) := by
  refine ⟨⟨?_, by norm_num, by norm_num⟩, fun θ₁ θ₂ c hc h7 => ?_⟩
  · rw [(g2Char_10_eq _ _).2, show (2 * Real.pi / 3 + 2 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · rw [(g2Char_10_eq θ₁ θ₂).2] at h7
    have him : c.im = 0 := by have := congrArg Complex.im h7; simp only [Complex.ofReal_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at this; linarith
    have hre_sq : c.re ^ 2 = 1 := by have h := congrArg (fun x : ℝ => x ^ 2) hc; rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at h; linarith
    have hre_eq : 1 + 2 * Real.cos θ₁ + 2 * Real.cos θ₂ + 2 * Real.cos (θ₁ + θ₂) = 7 * c.re := by have := congrArg Complex.re h7; simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at this; exact this
    have hc1 := Real.cos_le_one θ₁; have hc2 := Real.cos_le_one θ₂; have hc3 := Real.cos_le_one (θ₁ + θ₂); have hm1 := Real.neg_one_le_cos θ₁; have hm2 := Real.neg_one_le_cos θ₂; have hm3 := Real.neg_one_le_cos (θ₁ + θ₂)
    have hcre : c.re = 1 := by rcases sq_eq_one_iff.mp hre_sq with h1 | h2; exact h1; linarith
    have hcos : Real.cos θ₁ = 1 ∧ Real.cos θ₂ = 1 := ⟨by linarith, by linarith⟩
    have hsin : Real.sin θ₁ = 0 ∧ Real.sin θ₂ = 0 := ⟨by have := Real.sin_sq_add_cos_sq θ₁; rw [hcos.1] at this; nlinarith, by have := Real.sin_sq_add_cos_sq θ₂; rw [hcos.2] at this; nlinarith⟩
    have he1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = 1 := by rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos.1, hsin.1]; simp
    have he2 : Complex.exp ((θ₂ : ℂ) * Complex.I) = 1 := by rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos.2, hsin.2]; simp
    have he3 : Complex.exp (-(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I)) = 1 := by rw [show -(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I) = -((θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_add, he1, he2, mul_one, inv_one]
    exact ⟨Complex.ext (by simp [hcre]) (by simp [him]), Subtype.ext <| by change Matrix.diagonal (su3TorusDiag θ₁ θ₂) = (1 : Mat3); ext i j; fin_cases i <;> fin_cases j <;> simp [su3TorusDiag, he1, he2, he3]⟩

/-! ### 3. Exact 2D Weyl-Measure `intervalIntegral` Orthogonality on `T² = [0, 2π]²` (`1 / (12 (2π)²)`) -/

private lemma g2Alt_eq_weylAlt (m₁ m₂ : ℤ) (θ₁ θ₂ : ℝ) :
    g2Alt m₁ m₂ θ₁ θ₂ = weylAlt g2CompactWeylData ![m₁, m₂] ![θ₁, θ₂] := by
  let e : WeylG2 ≃ g2CompactWeylData.W :=
    { toFun := fun w => (w.1⁻¹, if w.2 then -1 else 1)
      invFun := fun u => (u.1⁻¹, decide (u.2 = -1))
      left_inv := fun ⟨σ, b⟩ => Prod.ext (inv_inv σ) (by cases b <;> simp)
      right_inv := fun ⟨σ, ε⟩ => Prod.ext (inv_inv σ) (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp) }
  unfold g2Alt weylAlt; refine Fintype.sum_equiv e _ _ fun ⟨σ, b⟩ => ?_
  have hs : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have ha0 : (e (σ, b) • (![m₁, m₂] : Fin 2 → ℤ)) 0 = weylG2Act1 (σ, b) m₁ m₂ := by
    change (((σ⁻¹, if b then -1 else 1) : g2CompactWeylData.W) • ![m₁, m₂]) 0 = _; rw [g2CompactWeylData_smul]; cases b <;> simp [weylG2Act1, vec3, Equiv.Perm.inv_def]
  have ha1 : (e (σ, b) • (![m₁, m₂] : Fin 2 → ℤ)) 1 = weylG2Act2 (σ, b) m₁ m₂ := by
    change (((σ⁻¹, if b then -1 else 1) : g2CompactWeylData.W) • ![m₁, m₂]) 1 = _; rw [g2CompactWeylData_smul]; cases b <;> simp [weylG2Act2, vec3, Equiv.Perm.inv_def]
  change (weylG2Sign (σ, b) : ℂ) * _ * _ = ((Equiv.Perm.sign σ⁻¹ : ℤ) : ℂ) * torusChar 2 (e (σ, b) • ![m₁, m₂]) ![θ₁, θ₂]
  rw [weylG2Sign, hs, torusChar, Fin.prod_univ_two, ha0, ha1, mul_assoc]; rfl
private lemma g2Shift_isStrictDom (a b : ℕ) : g2CompactWeylData.IsStrictDom ![g2Shifted1 a b, g2Shifted2 a b] := fun i => by
  fin_cases i <;> simp [g2CompactWeylData, g2Shifted1, g2Shifted2, dotProduct, Fin.sum_univ_two] <;> omega
private lemma g2Shift_eq_iff {a₁ b₁ a₂ b₂ : ℕ} : (![g2Shifted1 a₁ b₁, g2Shifted2 a₁ b₁] : Fin 2 → ℤ) = ![g2Shifted1 a₂ b₂, g2Shifted2 a₂ b₂] ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h => by have h0 := congrFun h 0; have h1 := congrFun h 1; simp [g2Shifted1, g2Shifted2] at h0 h1; exact ⟨by omega, by omega⟩,
   fun ⟨h1, h2⟩ => by subst h1 h2; rfl⟩

/-- **Exact 2D `G₂` Weyl-Alternating Orthogonality on `[0, 2π]²` for all `(a₁, b₁), (a₂, b₂) ∈ ℕ²`.** -/
theorem g2_weylAlt_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ((1 : ℂ) / (12 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), g2WeylAlt a₁ b₁ θ₁ θ₂ * star (g2WeylAlt a₂ b₂ θ₁ θ₂) = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  have hcard : (Fintype.card g2CompactWeylData.W : ℂ) = 12 := by rw [card_g2CompactWeylData]; norm_num
  simp_rw [g2WeylAlt, g2Alt_eq_weylAlt]
  rw [← torusIntegral_two (fun θ => weylAlt g2CompactWeylData ![g2Shifted1 a₁ b₁, g2Shifted2 a₁ b₁] θ * star (weylAlt g2CompactWeylData ![g2Shifted1 a₂ b₂, g2Shifted2 a₂ b₂] θ)),
    ← hcard, compact_weylAlt_orthogonality g2CompactWeylData (g2Shift_isStrictDom a₁ b₁) (g2Shift_isStrictDom a₂ b₂)]
  simp only [g2Shift_eq_iff]

/-- 2D Weyl-measure multiplicity inner product `⟨f, χ_{a,b}⟩_{G₂}` on `T² = [0, 2π]²` (`1 / (12 (2π)²)`). -/
def g2WeylInner (f : ℝ → ℝ → ℂ) (a b : ℕ) : ℂ := ((1 : ℂ) / (12 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), f θ₁ θ₂ * star (g2Char a b θ₁ θ₂) * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
private lemma g2WeylInner_eq_weylAlt (f : ℝ → ℝ → ℂ) (a b : ℕ) :
    g2WeylInner f a b = ((1 : ℂ) / (12 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), (g2WeylDenom θ₁ θ₂ * f θ₁ θ₂) * star (g2WeylAlt a b θ₁ θ₂) := by
  unfold g2WeylInner; congr 1; apply intervalIntegral.integral_congr; intro θ₁ _; apply intervalIntegral.integral_congr; intro θ₂ _; dsimp only
  rw [show ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = g2WeylDenom θ₁ θ₂ * star (g2WeylDenom θ₁ θ₂) by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow], ← g2_weyl_character_formula a b θ₁ θ₂, star_mul']; ring

/-- **Exact 2D Compact `G₂` Weyl-Measure Character Orthogonality on `T²` for all `(a₁, b₁), (a₂, b₂) ∈ ℕ²`.** -/
theorem g2_weyl_character_orthogonality (a₁ b₁ a₂ b₂ : ℕ) : g2WeylInner (g2Char a₁ b₁) a₂ b₂ = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by rw [g2WeylInner_eq_weylAlt]; simp_rw [g2_weyl_character_formula]; exact g2_weylAlt_orthogonality a₁ b₁ a₂ b₂

/-! ### 4. General All-`(a, b)` `7`-Pieri Rule, `G₂` Tensor Decompositions, and 2D Integral Multiplicities -/

/-- **General All-`(a, b)` `7`-Pieri Rule for `G₂`:** exact multiplication of `g2WeylAlt a b` by `χ_7`. -/
theorem g2_fund_pieri_weylAlt (a b : ℕ) (θ₁ θ₂ : ℝ) :
    g2WeylAlt a b θ₁ θ₂ * g2Char 1 0 θ₁ θ₂ = g2WeylAlt (a + 1) b θ₁ θ₂ + (if a = 0 then 0 else g2WeylAlt a b θ₁ θ₂ + g2WeylAlt (a - 1) b θ₁ θ₂ + g2WeylAlt (a - 1) (b + 1) θ₁ θ₂) +
      (if a < 2 then 0 else g2WeylAlt (a - 2) (b + 1) θ₁ θ₂) + (if b = 0 then 0 else g2WeylAlt (a + 1) (b - 1) θ₁ θ₂ + g2WeylAlt (a + 2) (b - 1) θ₁ θ₂) := by
  rw [(g2Char_10_eq θ₁ θ₂).1, mul_add, mul_one]; conv_lhs => dsimp only [g2WeylAlt]; rw [g2Alt_mul_shortSum]
  have hpp : g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b + 1) θ₁ θ₂ = g2WeylAlt (a + 1) b θ₁ θ₂ := by unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  have hmm : g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b - 1) θ₁ θ₂ = if a = 0 then 0 else g2WeylAlt (a - 1) b θ₁ θ₂ := by
    cases a with | zero => simp only [↓reduceIte, g2Shifted1, g2Shifted2, Nat.cast_zero, zero_add]; rw [show 2 * (b : ℤ) + 3 - 1 = 2 * ((b : ℤ) + 1) by ring, show (b : ℤ) + 2 - 1 = (b : ℤ) + 1 by ring]; exact (g2Alt_wall_eq _ _ _).2.1 | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  have hp0 : g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b) θ₁ θ₂ = if a = 0 then 0 else g2WeylAlt (a - 1) (b + 1) θ₁ θ₂ := by
    cases a with | zero => simp only [↓reduceIte, g2Shifted1, g2Shifted2, Nat.cast_zero, zero_add]; rw [show 2 * (b : ℤ) + 3 + 1 = 2 * ((b : ℤ) + 2) by ring]; exact (g2Alt_wall_eq _ _ _).2.1 | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  have hm0 : g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b) θ₁ θ₂ = if b = 0 then 0 else g2WeylAlt (a + 1) (b - 1) θ₁ θ₂ := by
    cases b with | zero => simp only [↓reduceIte, g2Shifted1, g2Shifted2, Nat.cast_zero, mul_zero, add_zero]; rw [show (a : ℤ) + 3 - 1 = (a : ℤ) + 2 by ring]; exact (g2Alt_wall_eq _ _ _).1 | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  have h0p : g2Alt (g2Shifted1 a b) (g2Shifted2 a b + 1) θ₁ θ₂ = if b = 0 then 0 else g2WeylAlt (a + 2) (b - 1) θ₁ θ₂ := by
    cases b with | zero => simp only [↓reduceIte, g2Shifted1, g2Shifted2, Nat.cast_zero, mul_zero, add_zero]; rw [show (a : ℤ) + 2 + 1 = (a : ℤ) + 3 by ring]; exact (g2Alt_wall_eq _ _ _).1 | succ _ => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]; unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  have h0m : g2Alt (g2Shifted1 a b) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b) (g2Shifted2 a b - 1) θ₁ θ₂ = (if a = 0 then 0 else g2WeylAlt a b θ₁ θ₂) + (if a < 2 then 0 else g2WeylAlt (a - 2) (b + 1) θ₁ θ₂) := by
    rcases a with _ | _ | a'
    · simp only [↓reduceIte, show (0 : ℕ) < 2 by decide, zero_add, g2Shifted1, g2Shifted2, Nat.cast_zero]; rw [show (b : ℤ) + 2 - 1 = (2 * (b : ℤ) + 3) - ((b : ℤ) + 2) by ring, g2Alt_reflect_alpha1]; ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show (1 : ℕ) < 2 by decide, add_zero]
      have hw : g2Alt (g2Shifted1 1 b) (g2Shifted2 1 b - 1) θ₁ θ₂ = 0 := by unfold g2Shifted1 g2Shifted2; simp only [Nat.cast_one]; rw [show (1 : ℤ) + 2 * (b : ℤ) + 3 = 2 * ((b : ℤ) + 2) by ring, show (1 : ℤ) + (b : ℤ) + 2 - 1 = (b : ℤ) + 2 by ring]; exact (g2Alt_wall_eq _ _ _).2.1
      rw [hw, add_zero]; rfl
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show ¬(a' + 2 < 2) by omega]; congr 1; unfold g2WeylAlt g2Shifted1 g2Shifted2; congr 1 <;> (push_cast; ring)
  rw [show g2Alt (g2Shifted1 a b) (g2Shifted2 a b) θ₁ θ₂ + (g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b + 1) θ₁ θ₂ + g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b - 1) θ₁ θ₂ + g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b) (g2Shifted2 a b + 1) θ₁ θ₂ + g2Alt (g2Shifted1 a b) (g2Shifted2 a b - 1) θ₁ θ₂) =
      g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b + 1) θ₁ θ₂ + g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b - 1) θ₁ θ₂ + g2Alt (g2Shifted1 a b + 1) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b - 1) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b) (g2Shifted2 a b + 1) θ₁ θ₂ + (g2Alt (g2Shifted1 a b) (g2Shifted2 a b) θ₁ θ₂ + g2Alt (g2Shifted1 a b) (g2Shifted2 a b - 1) θ₁ θ₂) by ring, hpp, hmm, hp0, hm0, h0p, h0m]; split_ifs <;> ring

/-- **Exact `G₂` Tensor Character Decompositions on `T²`:** `7 ⊗ 7 = 27 ⊕ 14 ⊕ 7 ⊕ 1`, `7 ⊗ 14 = 64 ⊕ 27 ⊕ 7`, and `14 ⊗ 14 = 77' ⊕ 77 ⊕ 27 ⊕ 14 ⊕ 1`. -/
theorem g2_tensor_char_decomps (θ₁ θ₂ : ℝ) :
    (g2Char 1 0 θ₁ θ₂ * g2Char 1 0 θ₁ θ₂ = g2Char 2 0 θ₁ θ₂ + g2Char 0 1 θ₁ θ₂ + g2Char 1 0 θ₁ θ₂ + g2Char 0 0 θ₁ θ₂) ∧
    (g2Char 1 0 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂ = g2Char 1 1 θ₁ θ₂ + g2Char 2 0 θ₁ θ₂ + g2Char 1 0 θ₁ θ₂) ∧
    (g2Char 0 1 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂ = g2Char 0 2 θ₁ θ₂ + g2Char 3 0 θ₁ θ₂ + g2Char 2 0 θ₁ θ₂ + g2Char 0 1 θ₁ θ₂ + g2Char 0 0 θ₁ θ₂) :=
  ⟨eq_of_g2WeylDenom_mul_eq (fun φ₁ φ₂ => g2Char 1 0 φ₁ φ₂ * g2Char 1 0 φ₁ φ₂) (fun φ₁ φ₂ => g2Char 2 0 φ₁ φ₂ + g2Char 0 1 φ₁ φ₂ + g2Char 1 0 φ₁ φ₂ + g2Char 0 0 φ₁ φ₂)
      ((g2Char_continuous 1 0).mul (g2Char_continuous 1 0)) ((((g2Char_continuous 2 0).add (g2Char_continuous 0 1)).add (g2Char_continuous 1 0)).add (g2Char_continuous 0 0))
      (fun φ₁ φ₂ => by rw [← mul_assoc, g2_weyl_character_formula, g2_fund_pieri_weylAlt 1 0, mul_add, mul_add, mul_add, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula]; norm_num; ring) θ₁ θ₂,
   eq_of_g2WeylDenom_mul_eq (fun φ₁ φ₂ => g2Char 1 0 φ₁ φ₂ * g2Char 0 1 φ₁ φ₂) (fun φ₁ φ₂ => g2Char 1 1 φ₁ φ₂ + g2Char 2 0 φ₁ φ₂ + g2Char 1 0 φ₁ φ₂)
      ((g2Char_continuous 1 0).mul (g2Char_continuous 0 1)) (((g2Char_continuous 1 1).add (g2Char_continuous 2 0)).add (g2Char_continuous 1 0))
      (fun φ₁ φ₂ => by rw [mul_comm (g2Char 1 0 φ₁ φ₂), ← mul_assoc, g2_weyl_character_formula, g2_fund_pieri_weylAlt 0 1, mul_add, mul_add, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula]; norm_num; ring) θ₁ θ₂,
   eq_of_g2WeylDenom_mul_eq (fun φ₁ φ₂ => g2Char 0 1 φ₁ φ₂ * g2Char 0 1 φ₁ φ₂) (fun φ₁ φ₂ => g2Char 0 2 φ₁ φ₂ + g2Char 3 0 φ₁ φ₂ + g2Char 2 0 φ₁ φ₂ + g2Char 0 1 φ₁ φ₂ + g2Char 0 0 φ₁ φ₂)
      ((g2Char_continuous 0 1).mul (g2Char_continuous 0 1)) (((((g2Char_continuous 0 2).add (g2Char_continuous 3 0)).add (g2Char_continuous 2 0)).add (g2Char_continuous 0 1)).add (g2Char_continuous 0 0)) (fun φ₁ φ₂ => by
        rw [← mul_assoc, g2_weyl_character_formula]; conv_lhs => rw [g2Char_01_eq]
        rw [mul_add, mul_add, mul_one, g2_fund_pieri_weylAlt 0 1]
        have hL : g2WeylAlt 0 1 φ₁ φ₂ * g2LongSum φ₁ φ₂ = g2WeylAlt 0 2 φ₁ φ₂ + g2WeylAlt 0 0 φ₁ φ₂ + g2WeylAlt 3 0 φ₁ φ₂ - g2WeylAlt 1 0 φ₁ φ₂ - g2WeylAlt 1 1 φ₁ φ₂ := by
          rw [g2WeylAlt, g2Alt_mul_longSum]; unfold g2Shifted1 g2Shifted2; norm_num; rw [(g2Alt_wall_eq 4 φ₁ φ₂).1, show (1 : ℤ) = 4 - 3 by rfl, g2Alt_reflect_alpha1 4 3, show (2 : ℤ) = 6 - 4 by rfl, g2Alt_reflect_alpha1 6 4]; unfold g2WeylAlt g2Shifted1 g2Shifted2; norm_num; ring
        rw [hL, mul_add, mul_add, mul_add, mul_add, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula, g2_weyl_character_formula]; norm_num; ring) θ₁ θ₂⟩

private lemma g2WeylInner_of_list (l : List (ℕ × ℕ)) {f : ℝ → ℝ → ℂ} (hf : ∀ θ₁ θ₂ : ℝ, f θ₁ θ₂ = (l.map fun p => g2Char p.1 p.2 θ₁ θ₂).sum) (a b : ℕ) :
    g2WeylInner f a b = (l.map fun p => if p.1 = a ∧ p.2 = b then (1 : ℂ) else 0).sum := by
  have hmul (m : List (ℕ × ℕ)) (θ₁ θ₂ : ℝ) : g2WeylDenom θ₁ θ₂ * (m.map fun p => g2Char p.1 p.2 θ₁ θ₂).sum =
      ((m.map fun p => ![g2Shifted1 p.1 p.2, g2Shifted2 p.1 p.2]).map fun s => weylAlt g2CompactWeylData s ![θ₁, θ₂]).sum := by
    induction m with | nil => simp | cons p t ih => simp [mul_add, g2_weyl_character_formula, g2WeylAlt, g2Alt_eq_weylAlt, ih]
  have hcard : (Fintype.card g2CompactWeylData.W : ℂ) = 12 := by rw [card_g2CompactWeylData]; norm_num
  rw [g2WeylInner_eq_weylAlt]; simp_rw [hf, hmul, g2WeylAlt, g2Alt_eq_weylAlt]
  rw [← torusIntegral_two (fun θ => ((l.map fun p => ![g2Shifted1 p.1 p.2, g2Shifted2 p.1 p.2]).map fun s => weylAlt g2CompactWeylData s θ).sum * star (weylAlt g2CompactWeylData ![g2Shifted1 a b, g2Shifted2 a b] θ)),
    ← hcard, compact_weylAlt_listSum_orthogonality g2CompactWeylData (l.map fun p => ![g2Shifted1 p.1 p.2, g2Shifted2 p.1 p.2])
    (fun s hs => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hs; exact g2Shift_isStrictDom p.1 p.2) (g2Shift_isStrictDom a b), List.map_map]
  congr 1; exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, g2Shift_eq_iff]

/-- **2D Weyl-Integral Multiplicity Extraction** for `7 ⊗ 7 = 27 ⊕ 14 ⊕ 7 ⊕ 1`, `7 ⊗ 14 = 64 ⊕ 27 ⊕ 7`, and `14 ⊗ 14 = 77' ⊕ 77 ⊕ 27 ⊕ 14 ⊕ 1`. -/
theorem g2_tensor_weyl_multiplicities (a b : ℕ) :
    g2WeylInner (fun θ₁ θ₂ => g2Char 1 0 θ₁ θ₂ * g2Char 1 0 θ₁ θ₂) a b = (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) ∧
    g2WeylInner (fun θ₁ θ₂ => g2Char 1 0 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂) a b = (if 1 = a ∧ 1 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) ∧
    g2WeylInner (fun θ₁ θ₂ => g2Char 0 1 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂) a b = (if 0 = a ∧ 2 = b then 1 else 0) + (if 3 = a ∧ 0 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) :=
  ⟨by simpa [add_assoc] using g2WeylInner_of_list [(2, 0), (0, 1), (1, 0), (0, 0)] (fun θ₁ θ₂ => by simp [(g2_tensor_char_decomps θ₁ θ₂).1, add_assoc]) a b,
   by simpa [add_assoc] using g2WeylInner_of_list [(1, 1), (2, 0), (1, 0)] (fun θ₁ θ₂ => by simp [(g2_tensor_char_decomps θ₁ θ₂).2.1, add_assoc]) a b,
   by simpa [add_assoc] using g2WeylInner_of_list [(0, 2), (3, 0), (2, 0), (0, 1), (0, 0)] (fun θ₁ θ₂ => by simp [(g2_tensor_char_decomps θ₁ θ₂).2.2, add_assoc]) a b⟩

/-! ### 5. Master Summary Theorem -/

/-- Master summary of compact `G₂` characters on `T² ⊂ SU(3) ⊂ G₂`, dihedral Weyl group `W(G₂) ≅ D₆`,
6-positive-root and trigonometric Weyl denominator factorizations, all-weight Weyl character and
dimension formulas, exact `SU(3) ⊂ G₂` branching, trivial center `Z(G₂) ∩ T² = {1}`, 2D Weyl-measure
orthogonality `1 / (12 (2π)²)`, general all-`(a, b)` `7`-Pieri rule, and exact `G₂` tensor
decompositions with 2D Weyl-integral multiplicity extraction. -/
theorem compact_g2_characters_master :
    Fintype.card WeylG2 = 12 ∧
    (∀ θ₁ θ₂ : ℝ, g2WeylDenom θ₁ θ₂ = ((-64 * Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) * Real.sin ((θ₁ + θ₂) / 2) * Real.sin ((θ₁ - θ₂) / 2) * Real.sin ((2 * θ₁ + θ₂) / 2) * Real.sin ((θ₁ + 2 * θ₂) / 2) : ℝ) : ℂ)) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ), g2WeylDenom θ₁ θ₂ * g2Char a b θ₁ θ₂ = g2WeylAlt a b θ₁ θ₂) ∧
    (∀ a b : ℕ, g2Char a b 0 0 = (g2WeylDim a b : ℂ)) ∧
    (g2Char 1 0 (2 * Real.pi / 3) (2 * Real.pi / 3) = -2 ∧ ∀ θ₁ θ₂ : ℝ, ∀ c : ℂ, ‖c‖ = 1 → g2Char 1 0 θ₁ θ₂ = 7 * c → c = 1 ∧ su3Torus θ₁ θ₂ = 1) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ, g2WeylInner (g2Char a₁ b₁) a₂ b₂ = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ), g2WeylAlt a b θ₁ θ₂ * g2Char 1 0 θ₁ θ₂ = g2WeylAlt (a + 1) b θ₁ θ₂ + (if a = 0 then 0 else g2WeylAlt a b θ₁ θ₂ + g2WeylAlt (a - 1) b θ₁ θ₂ + g2WeylAlt (a - 1) (b + 1) θ₁ θ₂) + (if a < 2 then 0 else g2WeylAlt (a - 2) (b + 1) θ₁ θ₂) + (if b = 0 then 0 else g2WeylAlt (a + 1) (b - 1) θ₁ θ₂ + g2WeylAlt (a + 2) (b - 1) θ₁ θ₂)) ∧
    (∀ a b : ℕ,
      g2WeylInner (fun θ₁ θ₂ => g2Char 1 0 θ₁ θ₂ * g2Char 1 0 θ₁ θ₂) a b = (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0) ∧
      g2WeylInner (fun θ₁ θ₂ => g2Char 1 0 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂) a b = (if 1 = a ∧ 1 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 1 = a ∧ 0 = b then 1 else 0) ∧
      g2WeylInner (fun θ₁ θ₂ => g2Char 0 1 θ₁ θ₂ * g2Char 0 1 θ₁ θ₂) a b = (if 0 = a ∧ 2 = b then 1 else 0) + (if 3 = a ∧ 0 = b then 1 else 0) + (if 2 = a ∧ 0 = b then 1 else 0) + (if 0 = a ∧ 1 = b then 1 else 0) + (if 0 = a ∧ 0 = b then 1 else 0)) :=
  ⟨card_weylG2, g2WeylDenom_eq_trig, g2_weyl_character_formula, g2Char_zero, ⟨g2_trivial_center.1.1, g2_trivial_center.2⟩, g2_weyl_character_orthogonality, g2_fund_pieri_weylAlt, g2_tensor_weyl_multiplicities⟩

end
end EverythingIsALie.CompactLie