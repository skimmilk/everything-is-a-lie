/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.CartanConjugacy

/-!
# Exact Dual-Coxeter Killing Form (`2 h∨(E₇) = 36`, `κ = 3 Re Tr₅₆`) and Master Theorem for Compact `E₇`

Builds on `CompactE7CartanConjugacy` to prove:
1. Exact Cartan dual-Coxeter trace `(e7AdMat (e7OfCartan ψ) * e7AdMat (e7OfCartan ψ)).trace = -36 * (ψ ⬝ᵥ (e7CartanR *ᵥ ψ))` (`e7_ad_sq_trace_cartan`).
2. Full Killing form theorem for all `X, Y : E7LieAlg`:
   `(e7AdMat X * e7AdMat Y).trace = 3 * (X.1 * Y.1).trace.re` (`e7_killing_form_eq_three_trace56`),
   matching `h∨(E₇) / I(56) = 18 / 6 = 3` (`2 h∨(E₇) = 36` vs `2 I(56) = 12`).
3. Packaged master theorem `compact_e7_cartan_conjugacy_master` and non-vacuity checks `compact_e7_nonvacuity`.
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. Exact Dual-Coxeter Cartan Killing Trace (`2 h∨(E₇) = 36`) -/

private lemma trace_ad_sq_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ Fin 133) (B : ι → E7ParamR)
    (horth : ∀ k l, e7ParamInner (B k) (B l) = if k = l then 1 else 0) (ψ : Fin 7 → ℝ) :
    (e7AdMat (e7OfCartan ψ) * e7AdMat (e7OfCartan ψ)).trace =
      -∑ k : ι, e7ParamInner (e7CartanBracketParam ψ (B k)) (e7CartanBracketParam ψ (B k)) := by
  let A := e7AdMat (e7OfCartan ψ)
  let U : Matrix (Fin 133) (Fin 133) ℝ := Matrix.of fun i j => e7Coord (e7ParamMap (B (e.symm j))) i
  have hUtU : Uᵀ * U = 1 := by
    ext j₁ j₂
    have hdot : (Uᵀ * U) j₁ j₂ = dotProduct (e7Coord (e7ParamMap (B (e.symm j₁)))) (e7Coord (e7ParamMap (B (e.symm j₂)))) := rfl
    rw [hdot, dotProduct_e7Coord, e7Inner_param, horth]; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have htr : (A * A).trace = (Uᵀ * (A * A) * U).trace := by rw [Matrix.trace_mul_cycle, hUUt, Matrix.one_mul]
  have hskew : Uᵀ * (A * A) * U = -((A * U)ᵀ * (A * U)) := by
    rw [Matrix.transpose_mul, e7AdMat_skew, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    simp only [A, Matrix.mul_assoc]
  rw [htr, hskew, Matrix.trace_neg, ← Equiv.sum_comp e.symm]
  congr 1; unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (fun i => (A * U) i j) = e7Coord (e7ParamMap (e7CartanBracketParam ψ (B (e.symm j)))) := by
    have h1 : (fun i => (A * U) i j) = A *ᵥ e7Coord (e7ParamMap (B (e.symm j))) := funext fun i => rfl
    rw [h1, e7AdMat_mulVec, LinearEquiv.symm_apply_apply, e7Bracket_ofCartan_param]
  change ∑ i : Fin 133, (A * U) i j * (A * U) i j = _
  rw [show (∑ i : Fin 133, (A * U) i j * (A * U) i j) = dotProduct (fun i => (A * U) i j) (fun i => (A * U) i j) from rfl,
    hcol, dotProduct_e7Coord, e7Inner_param]

private def su3OffPair (r c : Fin 3) (hrc : r < c) (isIm : Bool) : SU3Alg :=
  let s : ℝ := 1 / Real.sqrt 2
  ⟨Matrix.of fun i j => if i = r ∧ j = c then (if isIm then (s : ℂ) * Complex.I else (s : ℂ))
     else if i = c ∧ j = r then (if isIm then (s : ℂ) * Complex.I else -(s : ℂ)) else 0,
   ⟨by ext i j; by_cases h1 : i = r ∧ j = c
       · rcases h1 with ⟨rfl, rfl⟩
         cases isIm <;> simp [Matrix.conjTranspose_apply, (ne_of_lt hrc).symm]
       · by_cases h2 : i = c ∧ j = r
         · rcases h2 with ⟨rfl, rfl⟩
           cases isIm <;> simp [Matrix.conjTranspose_apply, ne_of_lt hrc, (ne_of_lt hrc).symm]
         · have h3 : ¬(j = r ∧ i = c) := fun h => h2 ⟨h.2, h.1⟩
           have h4 : ¬(j = c ∧ i = r) := fun h => h1 ⟨h.2, h.1⟩
           simp [Matrix.conjTranspose_apply, h1, h2, h3, h4],
    by have h0 (i : Fin 3) : ¬(i = r ∧ i = c) ∧ ¬(i = c ∧ i = r) := ⟨fun h => ne_of_lt hrc (h.1.symm.trans h.2), fun h => ne_of_lt hrc (h.2.symm.trans h.1)⟩
       simp [Matrix.trace, Matrix.diag_apply, h0]⟩⟩

private def su3ONB : Fin 8 → SU3Alg
  | 0 => su3DiagAlg ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0] (by simp)
  | 1 => su3DiagAlg ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)] (by simp; ring)
  | 2 => su3OffPair 0 1 (by decide) false | 3 => su3OffPair 0 1 (by decide) true
  | 4 => su3OffPair 0 2 (by decide) false | 5 => su3OffPair 0 2 (by decide) true
  | 6 => su3OffPair 1 2 (by decide) false | 7 => su3OffPair 1 2 (by decide) true

private lemma tr_star_mul_re (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    (Aᴴ * B).trace.re = ∑ i : Fin 3, ∑ j : Fin 3, (star (A i j) * B i j).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_comm

private lemma tr_su3Diag (a b : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) :
    ((su3DiagAlg a ha).1ᴴ * (su3DiagAlg b hb).1).trace.re = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [su3DiagAlg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Fin.sum_univ_three, Pi.star_apply, Complex.star_def, Complex.add_re]
  simp only [show ∀ (x y : ℝ), (starRingEnd ℂ ((x : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)).re = x * y from fun x y => by simp [Complex.conj_I]]

private lemma tr_su3Diag_off (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0)
    (r c : Fin 3) (hrc : r < c) (isIm : Bool) :
    ((su3DiagAlg a ha).1ᴴ * (su3OffPair r c hrc isIm).1).trace.re = 0 := by
  rw [tr_star_mul_re]; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have h0 : ¬(i = r ∧ i = c) ∧ ¬(i = c ∧ i = r) := ⟨fun h => ne_of_lt hrc (h.1.symm.trans h.2), fun h => ne_of_lt hrc (h.2.symm.trans h.1)⟩
    simp [su3OffPair, h0]
  · simp [su3DiagAlg, hij]

private lemma tr_su3Off_diag (r c : Fin 3) (hrc : r < c) (isIm : Bool)
    (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) :
    ((su3OffPair r c hrc isIm).1ᴴ * (su3DiagAlg a ha).1).trace.re = 0 := by
  rw [tr_star_mul_re]; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have h0 : ¬(i = r ∧ i = c) ∧ ¬(i = c ∧ i = r) := ⟨fun h => ne_of_lt hrc (h.1.symm.trans h.2), fun h => ne_of_lt hrc (h.2.symm.trans h.1)⟩
    simp [su3OffPair, h0]
  · simp [su3DiagAlg, hij]

private lemma tr_su3Off_off (r₁ c₁ : Fin 3) (h₁ : r₁ < c₁) (b₁ : Bool)
    (r₂ c₂ : Fin 3) (h₂ : r₂ < c₂) (b₂ : Bool) :
    ((su3OffPair r₁ c₁ h₁ b₁).1ᴴ * (su3OffPair r₂ c₂ h₂ b₂).1).trace.re =
      if r₁ = r₂ ∧ c₁ = c₂ ∧ b₁ = b₂ then 1 else 0 := by
  rw [tr_star_mul_re]
  have hsum : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∀ i j, ¬(i = r₁ ∧ j = c₁) → ¬(i = c₁ ∧ j = r₁) → f i j = 0) →
      ∑ i : Fin 3, ∑ j : Fin 3, f i j = f r₁ c₁ + f c₁ r₁ := fun f hf => by
    rw [Finset.sum_eq_add r₁ c₁ (ne_of_lt h₁) (fun i _ hi => Finset.sum_eq_zero fun j _ => hf i j (fun h => hi.1 h.1) (fun h => hi.2 h.1))
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single c₁ (fun j _ hj => hf r₁ j (fun h => hj h.2) (fun h => ne_of_lt h₁ h.1)) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₁ (fun j _ hj => hf c₁ j (fun h => (ne_of_lt h₁).symm h.1) (fun h => hj h.2)) (fun h => absurd (Finset.mem_univ _) h)]
  rw [hsum _ fun i j hA hB => by simp [su3OffPair, hA, hB]]
  have hne1 : ¬(c₁ = r₁ ∧ r₁ = c₁) := fun h => (ne_of_lt h₁).symm h.1
  by_cases hrc : r₁ = r₂ ∧ c₁ = c₂
  · rcases hrc with ⟨rfl, rfl⟩
    cases b₁ <;> cases b₂ <;> (simp [su3OffPair, hne1]; try nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
  · have hnA : ¬(r₁ = r₂ ∧ c₁ = c₂) := hrc
    have hnB : ¬(r₁ = c₂ ∧ c₁ = r₂) := fun h => not_lt.mpr (le_of_lt h₁) (h.1 ▸ h.2 ▸ h₂)
    have hnC : ¬(c₁ = r₂ ∧ r₁ = c₂) := fun h => not_lt.mpr (le_of_lt h₁) (h.1 ▸ h.2 ▸ h₂)
    have hnD : ¬(c₁ = c₂ ∧ r₁ = r₂) := fun h => hrc ⟨h.2, h.1⟩
    simp [su3OffPair, hnA, hnB, hnC, hnD]
    exact fun h1 h2 _ => hrc ⟨h1, h2⟩

private lemma su3ONB_orth (k l : Fin 8) : ((su3ONB k).1ᴴ * (su3ONB l).1).trace.re = if k = l then 1 else 0 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases k <;> fin_cases l <;>
    simp only [su3ONB, tr_su3Diag, tr_su3Diag_off, tr_su3Off_diag, tr_su3Off_off,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    (try simp [div_eq_mul_inv, mul_assoc, mul_left_comm, h2, h6]; try norm_num)

private lemma tr_su3CartanBr_off (d : Fin 3 → ℝ) (r c : Fin 3) (hrc : r < c) (isIm : Bool) :
    ((su3CartanBr d (su3OffPair r c hrc isIm)).1ᴴ *
      (su3CartanBr d (su3OffPair r c hrc isIm)).1).trace.re = (d r - d c) ^ 2 := by
  have h2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [tr_star_mul_re]
  rw [Finset.sum_eq_add r c (ne_of_lt hrc)
    (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [su3CartanBr, su3OffPair, hi.1, hi.2])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single c (fun j _ hj => by simp [su3CartanBr, su3OffPair, hj, ne_of_lt hrc]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single r (fun j _ hj => by simp [su3CartanBr, su3OffPair, hj, (ne_of_lt hrc).symm]) (fun h => absurd (Finset.mem_univ _) h)]
  have hne : ¬(c = r ∧ r = c) := fun h => (ne_of_lt hrc).symm h.1
  cases isIm <;> (simp [su3CartanBr, su3OffPair, hne]; linear_combination (2 * (d r - d c) ^ 2) * h2)

private lemma su3ONB_br_sum (d : Fin 3 → ℝ) :
    ∑ k : Fin 8, ((su3CartanBr d (su3ONB k)).1ᴴ * (su3CartanBr d (su3ONB k)).1).trace.re =
      2 * ((d 0 - d 1) ^ 2 + (d 0 - d 2) ^ 2 + (d 1 - d 2) ^ 2) := by
  have hdiag (a : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) :
      ((su3CartanBr d (su3DiagAlg a ha)).1ᴴ * (su3CartanBr d (su3DiagAlg a ha)).1).trace.re = 0 := by
    rw [tr_star_mul_re]; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j <;> simp [su3CartanBr, su3DiagAlg, hij]
  rw [Fin.sum_univ_eight]
  simp only [su3ONB, hdiag, tr_su3CartanBr_off]
  ring

private def tenONB (idx : (Fin 3 × Fin 3 × Fin 3) × Fin 2) : TriTensorC :=
  fun a b c => if (a, b, c) = idx.1 then (if idx.2 = 0 then (1 / Real.sqrt 2 : ℝ) else ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) else 0

private lemma tenONB_orth (p q : (Fin 3 × Fin 3 × Fin 3) × Fin 2) :
    2 * ∑ a, ∑ b, ∑ c, (star (tenONB p a b c) * tenONB q a b c).re = if p = q then 1 else 0 := by
  have h2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rcases p with ⟨⟨a1, b1, c1⟩, i1⟩; rcases q with ⟨⟨a2, b2, c2⟩, i2⟩
  have hsum : ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, (star (tenONB ((a1, b1, c1), i1) a b c) * tenONB ((a2, b2, c2), i2) a b c).re =
      (star (tenONB ((a1, b1, c1), i1) a1 b1 c1) * tenONB ((a2, b2, c2), i2) a1 b1 c1).re := by
    rw [Finset.sum_eq_single a1, Finset.sum_eq_single b1, Finset.sum_eq_single c1]
    · intro c _ hc; simp [tenONB, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [tenONB, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [tenONB, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum]; by_cases h1 : (a1, b1, c1) = (a2, b2, c2)
  · rcases Prod.mk.inj h1 with ⟨rfl, h1'⟩; rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
    fin_cases i1 <;> fin_cases i2 <;> (simp [tenONB, h2]; try norm_num)
  · simp [tenONB, h1]

private lemma tenONB_weight_sum (ω : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ p : (Fin 3 × Fin 3 × Fin 3) × Fin 2, 2 * ∑ a, ∑ b, ∑ c,
      (star (((ω a b c : ℂ) * Complex.I) * tenONB p a b c) * (((ω a b c : ℂ) * Complex.I) * tenONB p a b c)).re =
    2 * ∑ a, ∑ b, ∑ c, (ω a b c) ^ 2 := by
  have hterm (p : (Fin 3 × Fin 3 × Fin 3) × Fin 2) :
      2 * ∑ a, ∑ b, ∑ c, (star (((ω a b c : ℂ) * Complex.I) * tenONB p a b c) * (((ω a b c : ℂ) * Complex.I) * tenONB p a b c)).re =
        (ω p.1.1 p.1.2.1 p.1.2.2) ^ 2 := by
    have h2 : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rcases p with ⟨⟨a1, b1, c1⟩, i1⟩
    rw [Finset.sum_eq_single a1, Finset.sum_eq_single b1, Finset.sum_eq_single c1]
    · fin_cases i1 <;> (simp [tenONB]; linear_combination (2 * (ω a1 b1 c1) ^ 2) * h2)
    · intro c _ hc; simp [tenONB, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; exact Finset.sum_eq_zero fun c _ => by simp [tenONB, hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [tenONB, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]; simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

abbrev E7I54 := (Fin 3 × Fin 3 × Fin 3) × Fin 2
abbrev E7Idx := Fin 8 ⊕ Fin 8 ⊕ Fin 8 ⊕ E7I54 ⊕ Fin 1 ⊕ E7I54

open Classical in
/-- **Exact Dual-Coxeter Cartan Killing Trace (`2 h∨(E₇) = 36`):**
`Tr₁₃₃((ad (e7OfCartan ψ))²) = -36 · ⟨ψ, C_{E₇} ψ⟩`. -/
theorem e7_ad_sq_trace_cartan (ψ : Fin 7 → ℝ) :
    (e7AdMat (e7OfCartan ψ) * e7AdMat (e7OfCartan ψ)).trace = -36 * (ψ ⬝ᵥ (e7CartanR *ᵥ ψ)) := by
  let e54 : E7I54 ≃ Fin 54 := (((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin 2)) |>.trans finProdFinEquiv
  let e : E7Idx ≃ Fin 133 :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
      (Equiv.sumCongr e54 (Equiv.sumCongr (Equiv.refl _) e54 |>.trans finSumFinEquiv) |>.trans finSumFinEquiv) |>.trans finSumFinEquiv) |>.trans finSumFinEquiv)).trans finSumFinEquiv
  let triONB (p : E7I54) : TriC := (Matrix.of fun i j => tenONB p 0 i j, Matrix.of fun i j => tenONB p 1 i j, Matrix.of fun i j => tenONB p 2 i j)
  let B : E7Idx → E7ParamR
    | Sum.inl k => ((su3ONB k, 0, 0, 0), 0, 0) | Sum.inr (Sum.inl k) => ((0, su3ONB k, 0, 0), 0, 0)
    | Sum.inr (Sum.inr (Sum.inl k)) => ((0, 0, su3ONB k, 0), 0, 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => ((0, 0, 0, tenONB p), 0, 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => ((0, 0, 0, 0), 1 / Real.sqrt 6, 0)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => ((0, 0, 0, 0), 0, triONB p)
  have htri_in (p q : E7I54) : 2 * (((triONB p).1ᴴ * (triONB q).1).trace.re + ((triONB p).2.1ᴴ * (triONB q).2.1).trace.re +
      ((triONB p).2.2ᴴ * (triONB q).2.2).trace.re) = 2 * ∑ a, ∑ b, ∑ c, (star (tenONB p a b c) * tenONB q a b c).re := by
    rw [tr_star_mul_re, tr_star_mul_re, tr_star_mul_re]; conv_rhs => rw [Fin.sum_univ_three]
    rfl
  have horth (k l : E7Idx) : e7ParamInner (B k) (B l) = if k = l then 1 else 0 := by
    have h6 : 6 * (1 / Real.sqrt 6 * (1 / Real.sqrt 6)) = 1 := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rcases k with k | k | k | k | k | k <;> rcases l with l | l | l | l | l | l <;>
      simp only [B, e7ParamInner, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
        Matrix.conjTranspose_zero, Matrix.trace_zero, Complex.zero_re,
        star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        su3ONB_orth, tenONB_orth, htri_in, h6, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, ↓reduceIte]
    rw [if_pos (Subsingleton.elim k l)]
  rw [trace_ad_sq_of_orthonormal e B horth ψ, ← e7Inner_ofCartan]
  simp only [Fintype.sum_sum_type, B, e7CartanBracketParam, e7ParamInner,
    su3CartanBr, ZeroMemClass.coe_zero, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Matrix.zero_apply,
    mul_zero, show (Matrix.of fun _ _ => (0 : ℂ)) = (0 : Matrix (Fin 3) (Fin 3) ℂ) from rfl,
    Matrix.conjTranspose_zero, Matrix.trace_zero, Complex.zero_re,
    star_zero, Finset.sum_const_zero, add_zero, zero_add]
  have h1 := su3ONB_br_sum (e7CartanA ψ); have h2 := su3ONB_br_sum (e7CartanB ψ); have h3 := su3ONB_br_sum (e7CartanC ψ)
  have hT := tenONB_weight_sum (fun i j k => e7CartanA ψ i + e7CartanB ψ j + e7CartanC ψ k)
  let ωW : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j => match k with
    | 0 => e7CartanA ψ i - e7CartanB ψ j - 2 * e7AngleToU1 ψ
    | 1 => e7CartanB ψ i - e7CartanC ψ j - 2 * e7AngleToU1 ψ
    | 2 => e7CartanC ψ i - e7CartanA ψ j - 2 * e7AngleToU1 ψ
  have hW : ∑ p : E7I54, 2 * (((Matrix.of fun i j => ((e7CartanA ψ i - e7CartanB ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).1 i j)ᴴ *
        (Matrix.of fun i j => ((e7CartanA ψ i - e7CartanB ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).1 i j)).trace.re +
      ((Matrix.of fun i j => ((e7CartanB ψ i - e7CartanC ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).2.1 i j)ᴴ *
        (Matrix.of fun i j => ((e7CartanB ψ i - e7CartanC ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).2.1 i j)).trace.re +
      ((Matrix.of fun i j => ((e7CartanC ψ i - e7CartanA ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).2.2 i j)ᴴ *
        (Matrix.of fun i j => ((e7CartanC ψ i - e7CartanA ψ j - 2 * e7AngleToU1 ψ : ℝ) : ℂ) * Complex.I * (triONB p).2.2 i j)).trace.re) =
      2 * ∑ a, ∑ b, ∑ c, (ωW a b c) ^ 2 := by
    rw [← tenONB_weight_sum ωW]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [tr_star_mul_re, tr_star_mul_re, tr_star_mul_re]; conv_rhs => rw [Fin.sum_univ_three]
    rfl
  simp only [su3CartanBr] at h1 h2 h3
  rw [h1, h2, h3, hT, hW]
  have hIn : e7Inner (e7OfCartan ψ) (e7OfCartan ψ) =
      (e7CartanA ψ 0 ^ 2 + e7CartanA ψ 1 ^ 2 + e7CartanA ψ 2 ^ 2) +
      (e7CartanB ψ 0 ^ 2 + e7CartanB ψ 1 ^ 2 + e7CartanB ψ 2 ^ 2) +
      (e7CartanC ψ 0 ^ 2 + e7CartanC ψ 1 ^ 2 + e7CartanC ψ 2 ^ 2) + 6 * e7AngleToU1 ψ ^ 2 := by
    rw [e7OfCartan, LinearMap.coe_mk, AddHom.coe_mk, e7Inner_param]
    simp only [e7ParamInner, su3DiagAlg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, Complex.add_re,
      Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, Matrix.conjTranspose_zero, Matrix.trace_zero,
      Complex.zero_re, star_zero, Finset.sum_const_zero, mul_zero, add_zero,
      show ∀ (x y : ℝ), (starRingEnd ℂ ((x : ℂ) * Complex.I) * ((y : ℂ) * Complex.I)).re = x * y from fun x y => by simp [Complex.conj_I]]
    ring
  rw [hIn]; simp only [Fin.sum_univ_three, ωW]
  have ha0 : e7CartanA ψ 0 + e7CartanA ψ 1 + e7CartanA ψ 2 = 0 := CompactE6GUT.e6TriA_sum _
  have hb0 : e7CartanB ψ 0 + e7CartanB ψ 1 + e7CartanB ψ 2 = 0 := CompactE6GUT.e6TriB_sum _
  have hc0 : e7CartanC ψ 0 + e7CartanC ψ 1 + e7CartanC ψ 2 = 0 := CompactE6GUT.e6TriC_sum _
  let sa := e7CartanA ψ 0 + e7CartanA ψ 1 + e7CartanA ψ 2
  let sb := e7CartanB ψ 0 + e7CartanB ψ 1 + e7CartanB ψ 2
  let sc := e7CartanC ψ 0 + e7CartanC ψ 1 + e7CartanC ψ 2
  linear_combination (2 * sa - 8 * sb - 8 * sc) * ha0 + (2 * sb - 8 * sc) * hb0 + (2 * sc) * hc0

/-! ### 2. Full Killing Form Theorem (`Tr₁₃₃(ad X · ad Y) = 3 Re Tr₅₆(X · Y)`) -/

/-- **Exact Dual-Coxeter Killing Form Theorem (`2 h∨(E₇) = 36`, `2 I(56) = 12`):**
for all `X, Y ∈ E7LieAlg`, `Tr₁₃₃(ad X · ad Y) = 3 · Re Tr₅₆(X · Y)`. -/
theorem e7_killing_form_eq_three_trace56 (X Y : E7LieAlg) :
    (e7AdMat X * e7AdMat Y).trace = 3 * (X.1 * Y.1).trace.re := by
  have hdiag (Z : E7LieAlg) : (e7AdMat Z * e7AdMat Z).trace = 3 * (Z.1 * Z.1).trace.re := by
    obtain ⟨g, ψ, hψ⟩ := e7_exists_conj_cartan Z
    have hconj : e7AdMat (e7AdAct g Z) = (e7AdO133 g).1 * e7AdMat Z * (e7AdO133 g).1ᵀ :=
      Matrix.ext_of_mulVec_single fun j => by
        rw [e7AdMat_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e7AdMat_mulVec]
        have h1 : (e7AdO133 g).1 *ᵥ e7Coord (e7Bracket Z (e7Coord.symm ((e7AdO133 g).1ᵀ *ᵥ Pi.single j 1))) =
            e7CoordBracket ((e7AdO133 g).1 *ᵥ e7Coord Z) ((e7AdO133 g).1 *ᵥ ((e7AdO133 g).1ᵀ *ᵥ Pi.single j 1)) := by
          simpa [e7CoordBracket, LinearEquiv.symm_apply_apply] using e7AdO133_preserves_bracket g (e7Coord Z) ((e7AdO133 g).1ᵀ *ᵥ Pi.single j 1)
        have hgt : (e7AdO133 g).1 * (e7AdO133 g).1ᵀ = 1 := by have h := (e7AdO133 g).2; rwa [Matrix.mem_orthogonalGroup_iff] at h
        rw [h1, Matrix.mulVec_mulVec, hgt, Matrix.one_mulVec, e7AdO133_mulVec]
        simp [e7CoordBracket, LinearEquiv.symm_apply_apply]
    have htr_eq : (e7AdMat (e7AdAct g Z) * e7AdMat (e7AdAct g Z)).trace = (e7AdMat Z * e7AdMat Z).trace := by
      have hgt : (e7AdO133 g).1ᵀ * (e7AdO133 g).1 = 1 := by have h := (e7AdO133 g).2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
      rw [hconj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (e7AdO133 g).1ᵀ (e7AdO133 g).1, hgt, Matrix.one_mul, Matrix.trace_mul_comm (e7AdO133 g).1,
        Matrix.mul_assoc, Matrix.mul_assoc, hgt, Matrix.mul_one]
    have h56_eq : ((e7AdAct g Z).1 * (e7AdAct g Z).1).trace.re = (Z.1 * Z.1).trace.re := by
      have h := e7Inner_ad_invariant g Z Z; unfold e7Inner at h; linarith
    rw [← htr_eq, ← h56_eq, hψ, e7_ad_sq_trace_cartan, ← e7Inner_ofCartan]; unfold e7Inner; ring
  have hadd : e7AdMat (X + Y) = e7AdMat X + e7AdMat Y := Matrix.ext_of_mulVec_single fun j => by
    rw [Matrix.add_mulVec, e7AdMat_mulVec, e7AdMat_mulVec, e7AdMat_mulVec, ← map_add]
    congr 1; apply Subtype.ext
    change (X.1 + Y.1) * _ - _ * (X.1 + Y.1) = (X.1 * _ - _ * X.1) + (Y.1 * _ - _ * Y.1)
    rw [Matrix.add_mul, Matrix.mul_add]; abel
  have h1 := hdiag (X + Y); have h2 := hdiag X; have h3 := hdiag Y
  rw [hadd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm (e7AdMat Y) (e7AdMat X)] at h1
  have h56 : ((X + Y).1 * (X + Y).1).trace.re = (X.1 * X.1).trace.re + 2 * (X.1 * Y.1).trace.re + (Y.1 * Y.1).trace.re := by
    change ((X.1 + Y.1) * (X.1 + Y.1)).trace.re = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm Y.1 X.1, Complex.add_re, Complex.add_re, Complex.add_re]; ring
  rw [h56] at h1; linarith

/-! ### 3. Master Theorem and Non-Vacuity Checks -/

/-- **Master Theorem for Compact `E₇` Lie Algebra, Exponential, Cartan Conjugacy, Unconditional
Closed Dominant Weyl-Chamber Uniqueness (`|W(E₇)| = 2,903,040`), and Exact Killing Form (`2 h∨ = 36`).** -/
theorem compact_e7_cartan_conjugacy_master :
    Module.finrank ℝ E7LieAlg = 133 ∧
    Fintype.card E7Weyl = 2903040 ∧
    (∀ ψ : Fin 7 → ℝ, e7Exp (e7OfCartan ψ) 1 = e7TorusAngle ψ) ∧
    (∀ X : E7LieAlg, ∃ g : CompactE7, ∃ ψ : Fin 7 → ℝ, IsDominantE7Cartan ψ ∧ e7AdAct g X = e7OfCartan ψ) ∧
    (∀ X : E7LieAlg, ∀ t : ℝ, ∃ g : CompactE7, ∃ ψ : Fin 7 → ℝ, g * e7Exp X t * g⁻¹ = e7TorusAngle ψ) ∧
    (∀ ψ₁ ψ₂ : Fin 7 → ℝ, (∃ g : CompactE7, e7AdAct g (e7OfCartan ψ₁) = e7OfCartan ψ₂) ↔ ∃ w : E7Weyl, e7WeylAngleAct w ψ₁ = ψ₂) ∧
    (∀ X : E7LieAlg, ∃! ψ : Fin 7 → ℝ, IsDominantE7Cartan ψ ∧ ∃ g : CompactE7, e7AdAct g X = e7OfCartan ψ) ∧
    (∀ X Y : E7LieAlg, (e7AdMat X * e7AdMat Y).trace = 3 * (X.1 * Y.1).trace.re) :=
  ⟨e7LieAlg_finrank, card_e7Weyl, e7Exp_ofCartan_one, e7_exists_conj_dominant_cartan,
   e7_exp_exists_conj_torus, e7_conj_cartan_iff_weyl, e7_exists_unique_dominant_cartan,
   e7_killing_form_eq_three_trace56⟩

/-- Non-vacuity check: `e7RhoAngle` lies strictly inside the dominant Weyl chamber and has
strictly negative Killing norm `-36 * (e7RhoAngle ⬝ᵥ [1,…,1]) < 0`. -/
theorem compact_e7_nonvacuity :
    IsDominantE7Cartan e7RhoAngle ∧ (e7AdMat e7RegCartan * e7AdMat e7RegCartan).trace < 0 := by
  refine ⟨fun k => by rw [e7SimpleRootPair, e7CartanR_mulVec_rho]; norm_num, ?_⟩
  rw [e7RegCartan, e7_ad_sq_trace_cartan, e7CartanR_mulVec_rho]
  simp only [e7RhoAngle, e7GramR, dotProduct, Pi.smul_apply, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_seven, smul_eq_mul]
  simp [CompactE7.e7Gram]; norm_num

end
end EverythingIsALie.CompactLie.E7Lie
