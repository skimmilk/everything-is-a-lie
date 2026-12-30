/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSWickTube
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanWitnesses
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletU4Lebowitz

/-!
# Exact Free-Field 4-Point Wick Contraction Formula and Non-Radial Strict Positivity

Proves for the free-field (`lam = 0`) Half-Dirichlet continuum theory (`m > 0`):
1. **Euclidean 4-Point Wick Formula (`phi4R2HDSchwinger_free_four_wick`):**
   exact polarized 4-point Wick factorization on all `a, b, c, d : TestFnR2`.
2. **Tube-Level Wick Identity (`uncondTube_free_four_eq_wickTube4`):**
   `uncondTube hm le_rfl 3 ζ = wickTube4 hm le_rfl ζ` identically on `ForwardTube2D 3`.
3. **Minkowski 4-Point Wick Formula (`phi4R2HDWightman_free_four_wick`) & Non-Radial Witness
   (`phi4R2HDWightman_free_four_nonradial_strict_pos`):**
   `phi4R2HDWightman hm le_rfl 4 f = wick4 hm le_rfl f` for EVERY `f : Fin 4 → TestFnR2`, and
   `0 < (phi4R2HDWightman one_pos le_rfl 4 ![g, g, g, g]).re` on an explicit non-radial bump `g`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSFreeWick

variable {m : ℝ} (hm : 0 < m)

/-- Exact 4-point Euclidean Wick formula for the free field (`lam = 0`) on ALL `a, b, c, d : TestFnR2`. -/
theorem phi4R2HDSchwinger_free_four_wick (a b c d : TestFnR2) :
    phi4R2HDSchwinger m hm 0 le_rfl 4 ![a, b, c, d] =
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, b] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![c, d] +
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, c] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![b, d] +
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![a, d] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![b, c] := by
  have hMB := unconditionalDirichletHDMonotoneAndBounded m hm 0 le_rfl
  have hdiag : ∀ g : TestFnR2, phi4R2HDSchwinger m hm 0 le_rfl 4 ![g, g, g, g] =
      3 * (phi4R2HDSchwinger m hm 0 le_rfl 2 ![g, g]) ^ 2 := fun g =>
    sub_eq_zero.mp (dirHDInfSchwinger_free_u4_eq_zero hMB g)
  have hlin4 : ∀ (g : Fin 4 → TestFnR2) (i : Fin 4) (u v : TestFnR2),
      phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i (u + v)) =
        phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i u) +
          phi4R2HDSchwinger m hm 0 le_rfl 4 (Function.update g i v) := fun g i u v => by
    have huv : u + v - v = u := by ext x; simp
    have h1 := phi4R2HDSchwinger_update_sub hm le_rfl g i (u + v) v; rw [huv] at h1; linarith
  have hlin2 : ∀ (g : Fin 2 → TestFnR2) (i : Fin 2) (u v : TestFnR2),
      phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i (u + v)) =
        phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i u) +
          phi4R2HDSchwinger m hm 0 le_rfl 2 (Function.update g i v) := fun g i u v => by
    have huv : u + v - v = u := by ext x; simp
    have h1 := phi4R2HDSchwinger_update_sub hm le_rfl g i (u + v) v; rw [huv] at h1; linarith
  let U : TestFnR2 → TestFnR2 → TestFnR2 → TestFnR2 → ℝ := fun p q r s =>
    phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, q, r, s] -
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![p, q] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![r, s] -
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![p, r] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![q, s] -
      phi4R2HDSchwinger m hm 0 le_rfl 2 ![p, s] * phi4R2HDSchwinger m hm 0 le_rfl 2 ![q, r]
  have hU_diag : ∀ g, U g g g g = 0 := fun g => by dsimp only [U]; rw [hdiag g]; ring
  have hS2_sym : ∀ p q, phi4R2HDSchwinger m hm 0 le_rfl 2 ![p, q] = phi4R2HDSchwinger m hm 0 le_rfl 2 ![q, p] := fun p q => by
    rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (0 : Fin 2) 1) ![p, q]]; congr 1; funext i; fin_cases i <;> rfl
  have hU_sym12 : ∀ p q r s, U p q r s = U q p r s := fun p q r s => by
    dsimp only [U]
    have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, q, r, s] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![q, p, r, s] := by
      rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (0 : Fin 4) 1) ![p, q, r, s]]; congr 1; funext i; fin_cases i <;> rfl
    rw [h4, hS2_sym p q]; ring
  have hU_sym23 : ∀ p q r s, U p q r s = U p r q s := fun p q r s => by
    dsimp only [U]
    have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, q, r, s] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, r, q, s] := by
      rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (1 : Fin 4) 2) ![p, q, r, s]]; congr 1; funext i; fin_cases i <;> rfl
    rw [h4, hS2_sym q r]; ring
  have hU_sym34 : ∀ p q r s, U p q r s = U p q s r := fun p q r s => by
    dsimp only [U]
    have h4 : phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, q, r, s] = phi4R2HDSchwinger m hm 0 le_rfl 4 ![p, q, s, r] := by
      rw [← phi4R2HDSchwinger_perm hm le_rfl (Equiv.swap (2 : Fin 4) 3) ![p, q, r, s]]; congr 1; funext i; fin_cases i <;> rfl
    rw [h4, hS2_sym r s]; ring
  have hU_add1 : ∀ p₁ p₂ q r s, U (p₁ + p₂) q r s = U p₁ q r s + U p₂ q r s := fun p₁ p₂ q r s => by
    dsimp only [U]
    have ha4 := hlin4 ![p₁, q, r, s] 0 p₁ p₂
    have ha2q := hlin2 ![p₁, q] 0 p₁ p₂; have ha2r := hlin2 ![p₁, r] 0 p₁ p₂; have ha2s := hlin2 ![p₁, s] 0 p₁ p₂
    have hu4 : ∀ x, Function.update ![p₁, q, r, s] 0 x = ![x, q, r, s] := fun x => funext fun i => by fin_cases i <;> rfl
    have hu2 : ∀ y x, Function.update ![p₁, y] 0 x = ![x, y] := fun y x => funext fun i => by fin_cases i <;> rfl
    simp only [hu4, hu2] at ha4 ha2q ha2r ha2s; rw [ha4, ha2q, ha2r, ha2s]; ring
  have hU_add2 : ∀ p q₁ q₂ r s, U p (q₁ + q₂) r s = U p q₁ r s + U p q₂ r s := fun p q₁ q₂ r s => by
    rw [hU_sym12 p (q₁ + q₂), hU_add1, hU_sym12 q₁ p, hU_sym12 q₂ p]
  have hU_add3 : ∀ p q r₁ r₂ s, U p q (r₁ + r₂) s = U p q r₁ s + U p q r₂ s := fun p q r₁ r₂ s => by
    rw [hU_sym23 p q (r₁ + r₂), hU_add2, hU_sym23 p r₁ q, hU_sym23 p r₂ q]
  have hU_add4 : ∀ p q r s₁ s₂, U p q r (s₁ + s₂) = U p q r s₁ + U p q r s₂ := fun p q r s₁ s₂ => by
    rw [hU_sym34 p q r (s₁ + s₂), hU_add3, hU_sym34 p q s₁ r, hU_sym34 p q s₂ r]
  have hF1 : ∀ p x, 4 * U p x x x + 6 * U p p x x + 4 * U p p p x = 0 := fun p x => by
    have h := hU_diag (x + p); simp only [hU_add1, hU_add2, hU_add3, hU_add4, hU_diag] at h
    have h1 : U x p x x = U p x x x := hU_sym12 _ _ _ _
    have h2 : U x x p x = U p x x x := by rw [hU_sym23, hU_sym12]
    have h3 : U x x x p = U p x x x := by rw [hU_sym34, hU_sym23, hU_sym12]
    have h4 : U p x p x = U p p x x := by rw [hU_sym23]
    have h5 : U p x x p = U p p x x := by rw [hU_sym34, hU_sym23]
    have h6 : U x p p x = U p p x x := by rw [hU_sym12, hU_sym23]
    have h7 : U x p x p = U p p x x := by rw [hU_sym12, hU_sym34, hU_sym23]
    have h8 : U x x p p = U p p x x := by rw [hU_sym23, hU_sym12, hU_sym34, hU_sym23]
    have h9 : U p p x p = U p p p x := hU_sym34 _ _ _ _
    have h10 : U p x p p = U p p p x := by rw [hU_sym23, hU_sym34]
    have h11 : U x p p p = U p p p x := by rw [hU_sym12, hU_sym23, hU_sym34]
    linarith
  have hF2 : ∀ p q x, 12 * U p q x x + 12 * U p q q x + 12 * U p p q x = 0 := fun p q x => by
    have h := hF1 p (x + q); have hx := hF1 p x; have hq := hF1 p q
    simp only [hU_add2, hU_add3, hU_add4] at h
    have s1 : U p x q x = U p q x x := hU_sym23 _ _ _ _
    have s2 : U p x x q = U p q x x := by rw [hU_sym34, hU_sym23]
    have s3 : U p q x q = U p q q x := hU_sym34 _ _ _ _
    have s4 : U p x q q = U p q q x := by rw [hU_sym23, hU_sym34]
    have s5 : U p p x q = U p p q x := hU_sym34 _ _ _ _
    linarith
  have hF3 : ∀ p q r s, 24 * U p q r s = 0 := fun p q r s => by
    have h := hF2 p q (s + r); have hs := hF2 p q s; have hr := hF2 p q r
    simp only [hU_add3, hU_add4] at h
    have s1 : U p q s r = U p q r s := hU_sym34 _ _ _ _
    linarith
  have hU0 : U a b c d = 0 := by linarith [hF3 a b c d]
  dsimp only [U] at hU0; linarith

/-- Helper: Euclidean smearing of `wickTube4` against any strictly time-ordered 4-tuple `g`
equals the Euclidean Wick sum of 2-point Schwinger products. -/
lemma wickTube4_euclid_smear_eq {lam : ℝ} (hlam : 0 ≤ lam) (g : Fin 4 → TestFnR2)
    (hord : ∀ {i j : Fin 4}, i < j → ∀ {u v : ℝ × ℝ}, u ∈ tsupport (g i).toFun →
      v ∈ tsupport (g j).toFun → u.1 < v.1) :
    (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) *
        wickTube4 hm hlam (euclidDiffC x)) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 1] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 2, g 3] : ℂ) +
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 2] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 3] : ℂ) +
      (phi4R2HDSchwinger m hm lam hlam 2 ![g 0, g 3] : ℂ) *
        (phi4R2HDSchwinger m hm lam hlam 2 ![g 1, g 2] : ℂ) := by
  have hS2_match (i j : Fin 4) (hij : i < j) :
      (∫ u : Fin 2 → ℝ × ℝ, (((g i).toFun (u 0) : ℂ) * ((g j).toFun (u 1) : ℂ)) *
        uncondTube hm hlam 1 ![((((u 1).1 - (u 0).1 : ℝ) : ℂ), (((u 1).2 - (u 0).2 : ℝ) : ℂ))]) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![g i, g j] : ℂ) := by
    have hm2 := uncondTube_euclid_match hm hlam 1 ![g i, g j] fun u hu l => by
      fin_cases l; exact hord hij (hu 0) (hu 1)
    rw [hm2]; refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hpr : (∏ r : Fin 2, ((![g i, g j] r).toFun (u r) : ℂ)) =
        ((g i).toFun (u 0) : ℂ) * ((g j).toFun (u 1) : ℂ) := by rw [Fin.prod_univ_two]; rfl
    have hed : (fun l : Fin 1 => ((((u l.succ).1 - (u l.castSucc).1 : ℝ) : ℂ),
        (((u l.succ).2 - (u l.castSucc).2 : ℝ) : ℂ))) =
        ![((((u 1).1 - (u 0).1 : ℝ) : ℂ), (((u 1).2 - (u 0).2 : ℝ) : ℂ))] := by
      funext l; fin_cases l; rfl
    dsimp only; rw [hpr, hed]
  have hS_prod (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
      (h1 : e (Sum.inl 0) < e (Sum.inl 1)) (h2 : e (Sum.inr 0) < e (Sum.inr 1)) :
      (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![((((x (e (Sum.inl 1))).1 - (x (e (Sum.inl 0))).1 : ℝ) : ℂ),
            (((x (e (Sum.inl 1))).2 - (x (e (Sum.inl 0))).2 : ℝ) : ℂ))] *
         uncondTube hm hlam 1 ![((((x (e (Sum.inr 1))).1 - (x (e (Sum.inr 0))).1 : ℝ) : ℂ),
            (((x (e (Sum.inr 1))).2 - (x (e (Sum.inr 0))).2 : ℝ) : ℂ))])) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![g (e (Sum.inl 0)), g (e (Sum.inl 1))] : ℂ) *
      (phi4R2HDSchwinger m hm lam hlam 2 ![g (e (Sum.inr 0)), g (e (Sum.inr 1))] : ℂ) := by
    rw [← hS2_match _ _ h1, ← hS2_match _ _ h2, ← integral_fin4_pair_factor e]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hprod : (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) =
        ((g (e (Sum.inl 0))).toFun (x (e (Sum.inl 0))) : ℂ) *
        ((g (e (Sum.inl 1))).toFun (x (e (Sum.inl 1))) : ℂ) *
        ((g (e (Sum.inr 0))).toFun (x (e (Sum.inr 0))) : ℂ) *
        ((g (e (Sum.inr 1))).toFun (x (e (Sum.inr 1))) : ℂ) := by
      rw [← Equiv.prod_comp e (fun i => ((g i).toFun (x i) : ℂ)), Fintype.prod_sum_type,
        Fin.prod_univ_two, Fin.prod_univ_two]; ring
    dsimp only; rw [hprod]; ring
  have hint_term (i j : Fin 4) (hij : i < j) (r s : Fin 4) (hrs : r < s) :
      Integrable (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
        (uncondTube hm hlam 1 ![((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
         uncondTube hm hlam 1 ![((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) := by
    let S := Set.univ.pi fun q : Fin 4 => tsupport (g q).toFun
    have hS_comp : IsCompact S := isCompact_univ_pi fun q => (g q).hasCompactSupport
    have hcont_on : ContinuousOn (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
        (uncondTube hm hlam 1 ![((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
         uncondTube hm hlam 1 ![((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) S := by
      refine (continuous_finsetProd _ fun q _ =>
        Complex.continuous_ofReal.comp ((g q).continuous.comp (continuous_apply q))).continuousOn.mul ?_
      have hc1 : ContinuousOn (fun x : Fin 4 → ℝ × ℝ =>
          uncondTube hm hlam 1 ![((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))]) S := by
        have heq : (fun x : Fin 4 → ℝ × ℝ =>
            uncondTube hm hlam 1 ![((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))]) =
            fun x => uncondTube hm hlam 1 (fun _ : Fin 1 => ((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))) :=
          funext fun x => congr_arg _ (funext fun l => by fin_cases l; rfl)
        rw [heq]
        exact (uncondTube_differentiableOn hm hlam 1).continuousOn.comp
          (continuous_pi fun _ => by fun_prop).continuousOn fun x hx _ => by
            change |(((x j).2 - (x i).2 : ℝ) : ℂ).im| < (((x j).1 - (x i).1 : ℝ) : ℂ).re
            simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, sub_pos]
            exact hord hij (hx i (Set.mem_univ _)) (hx j (Set.mem_univ _))
      have hc2 : ContinuousOn (fun x : Fin 4 → ℝ × ℝ =>
          uncondTube hm hlam 1 ![((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))]) S := by
        have heq : (fun x : Fin 4 → ℝ × ℝ =>
            uncondTube hm hlam 1 ![((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))]) =
            fun x => uncondTube hm hlam 1 (fun _ : Fin 1 => ((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))) :=
          funext fun x => congr_arg _ (funext fun l => by fin_cases l; rfl)
        rw [heq]
        exact (uncondTube_differentiableOn hm hlam 1).continuousOn.comp
          (continuous_pi fun _ => by fun_prop).continuousOn fun x hx _ => by
            change |(((x s).2 - (x r).2 : ℝ) : ℂ).im| < (((x s).1 - (x r).1 : ℝ) : ℂ).re
            simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, sub_pos]
            exact hord hrs (hx r (Set.mem_univ _)) (hx s (Set.mem_univ _))
      exact hc1.mul hc2
    have hio : IntegrableOn (fun x : Fin 4 → ℝ × ℝ => (∏ q : Fin 4, ((g q).toFun (x q) : ℂ)) *
        (uncondTube hm hlam 1 ![((((x j).1 - (x i).1 : ℝ) : ℂ), (((x j).2 - (x i).2 : ℝ) : ℂ))] *
         uncondTube hm hlam 1 ![((((x s).1 - (x r).1 : ℝ) : ℂ), (((x s).2 - (x r).2 : ℝ) : ℂ))])) S volume :=
      hcont_on.integrableOn_compact hS_comp
    rw [← integrable_indicator_iff hS_comp.measurableSet] at hio
    refine hio.congr (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      have hnot : ¬ ∀ q : Fin 4, x q ∈ tsupport (g q).toFun := fun h => hx fun q _ => h q
      push Not at hnot; rcases hnot with ⟨q, hq⟩
      have h0 : (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ q) (by rw [image_eq_zero_of_notMem_tsupport hq, Complex.ofReal_zero])
      dsimp only; rw [h0, zero_mul]
  have hP1 := hS_prod pairEquiv12 (by decide) (by decide)
  have hP2 := hS_prod pairEquiv13 (by decide) (by decide)
  have hP3 := hS_prod pairEquiv14 (by decide) (by decide)
  simp only [pairEquiv12, Equiv.coe_fn_mk] at hP1
  simp only [pairEquiv13, Equiv.coe_fn_mk] at hP2
  simp only [pairEquiv14, Equiv.coe_fn_mk] at hP3
  symm; rw [← hP1, ← hP2, ← hP3]
  have h12 := (integral_add (hint_term 0 1 (by decide) 2 3 (by decide)) (hint_term 0 2 (by decide) 1 3 (by decide))).symm
  have h123 := (integral_add ((hint_term 0 1 (by decide) 2 3 (by decide)).add (hint_term 0 2 (by decide) 1 3 (by decide)))
    (hint_term 0 3 (by decide) 1 2 (by decide))).symm
  dsimp only [Pi.add_apply] at h12 h123
  rw [h12, h123]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : euclidDiffC x 0 = ((((x 1).1 - (x 0).1 : ℝ) : ℂ), (((x 1).2 - (x 0).2 : ℝ) : ℂ)) := rfl
  have h2 : euclidDiffC x 1 = ((((x 2).1 - (x 1).1 : ℝ) : ℂ), (((x 2).2 - (x 1).2 : ℝ) : ℂ)) := rfl
  have h3 : euclidDiffC x 2 = ((((x 3).1 - (x 2).1 : ℝ) : ℂ), (((x 3).2 - (x 2).2 : ℝ) : ℂ)) := rfl
  have h01 : euclidDiffC x 0 + euclidDiffC x 1 = ((((x 2).1 - (x 0).1 : ℝ) : ℂ), (((x 2).2 - (x 0).2 : ℝ) : ℂ)) := by
    rw [h1, h2]; ext <;> simp
  have h12' : euclidDiffC x 1 + euclidDiffC x 2 = ((((x 3).1 - (x 1).1 : ℝ) : ℂ), (((x 3).2 - (x 1).2 : ℝ) : ℂ)) := by
    rw [h2, h3]; ext <;> simp
  have h012 : euclidDiffC x 0 + euclidDiffC x 1 + euclidDiffC x 2 =
      ((((x 3).1 - (x 0).1 : ℝ) : ℂ), (((x 3).2 - (x 0).2 : ℝ) : ℂ)) := by
    rw [h01, h3]; ext <;> simp
  dsimp only [wickTube4]; rw [h012, h01, h12', h1, h2, h3]; ring

theorem uncondTube_free_four_eq_wickTube4 :
    ∀ ζ ∈ ForwardTube2D 3, uncondTube hm le_rfl 3 ζ = wickTube4 hm le_rfl ζ := by
  have hRP_conv : Convex ℝ (RightPolytube (LCIdx 3)) := fun a ha b hb c d hc hd hcd ι => by
    change 0 < ((c • a + d • b) ι).re
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le hc with rfl | hc'
    · have hd1 : d = 1 := by linarith
      subst hd1; simpa using hb ι
    · linarith [mul_pos hc' (ha ι), mul_nonneg hd (hb ι).le]
  have hF1 : DifferentiableOn ℂ (fun u => uncondTube hm le_rfl 3 (lcToTube u)) (RightPolytube (LCIdx 3)) :=
    (uncondTube_differentiableOn hm le_rfl 3).comp (differentiable_lcToTube 3).differentiableOn
      fun _ hu => lcToTube_mem_forwardTube hu
  have hF2 : DifferentiableOn ℂ (fun u => wickTube4 hm le_rfl (lcToTube u)) (RightPolytube (LCIdx 3)) :=
    (wickTube4_differentiableOn hm le_rfl).comp (differentiable_lcToTube 3).differentiableOn
      fun _ hu => lcToTube_mem_forwardTube hu
  have hmem0 : tubeToLC (fun _ : Fin 3 => ((2 : ℂ), (0 : ℂ))) ∈ RightPolytube (LCIdx 3) :=
    tubeToLC_mem_rightPolytube fun _ => by change |(0 : ℂ).im| < (2 : ℂ).re; simp
  have hbox : ∀ τ y : Fin 3 → ℝ, (∀ l, |τ l - 2| < 1 ∧ |y l - 0| < 1) →
      uncondTube hm le_rfl 3 (lcToTube (tubeToLC (fun l => ((τ l : ℂ), (y l : ℂ))))) =
      wickTube4 hm le_rfl (lcToTube (tubeToLC (fun l => ((τ l : ℂ), (y l : ℂ))))) := by
    intro τ y hty
    rw [lcToTube_tubeToLC]
    have hτ_pos (l : Fin 3) : 0 < τ l := by linarith [(abs_lt.mp (hty l).1).1]
    have hζ_ft : (fun l : Fin 3 => ((τ l : ℂ), (y l : ℂ))) ∈ ForwardTube2D 3 := fun l => by
      change |((y l : ℝ) : ℂ).im| < ((τ l : ℝ) : ℂ).re; simp [hτ_pos l]
    have hlim1 := tendsto_euclid_bump_integral (isOpen_forwardTube2D 3)
      (uncondTube_differentiableOn hm le_rfl 3).continuousOn τ y hζ_ft
    have hlim2 := tendsto_euclid_bump_integral (isOpen_forwardTube2D 3)
      (wickTube4_differentiableOn hm le_rfl).continuousOn τ y hζ_ft
    have hev : ∀ᶠ n : ℕ in atTop,
        (let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 4 → ℝ × ℝ,
           (∏ i : Fin 4, (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
             uncondTube hm le_rfl 3 (euclidDiffC x)) =
        (let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 4 → ℝ × ℝ,
           (∏ i : Fin 4, (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
             wickTube4 hm le_rfl (euclidDiffC x)) := by
      refine eventually_atTop.mpr ⟨3, fun n hn => ?_⟩
      dsimp only
      let ε : ℝ := 1 / ((n : ℝ) + 1); have hε : 0 < ε := by dsimp only [ε]; positivity
      have hε_lt : 2 * ε < 1 := by
        have h1 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [ε]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
      let g (i : Fin 4) : TestFnR2 := (gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)
      have habs (i : Fin 4) {u : ℝ × ℝ} (hu : u ∈ tsupport (g i).toFun) :
          |u.1 - (cumEuclidPt τ y i).1| ≤ ε / 2 :=
        (closure_minimal (fun v hv => (gevreyScaledBump_abs_le_half hε hv).1)
          (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) hu
      have hord_pair {i j : Fin 4} (hij : i < j) {u v : ℝ × ℝ}
          (hu : u ∈ tsupport (g i).toFun) (hv : v ∈ tsupport (g j).toFun) : u.1 < v.1 := by
        have hs0 : (cumEuclidPt τ y 0).1 + 1 < (cumEuclidPt τ y 1).1 := by
          have hd : (cumEuclidPt τ y 1).1 - (cumEuclidPt τ y 0).1 = τ 0 := (cumEuclidPt_diff τ y 0).1
          linarith [(abs_lt.mp (hty 0).1).1]
        have hs1 : (cumEuclidPt τ y 1).1 + 1 < (cumEuclidPt τ y 2).1 := by
          have hd : (cumEuclidPt τ y 2).1 - (cumEuclidPt τ y 1).1 = τ 1 := (cumEuclidPt_diff τ y 1).1
          linarith [(abs_lt.mp (hty 1).1).1]
        have hs2 : (cumEuclidPt τ y 2).1 + 1 < (cumEuclidPt τ y 3).1 := by
          have hd : (cumEuclidPt τ y 3).1 - (cumEuclidPt τ y 2).1 = τ 2 := (cumEuclidPt_diff τ y 2).1
          linarith [(abs_lt.mp (hty 2).1).1]
        have hcum : (cumEuclidPt τ y i).1 + 1 < (cumEuclidPt τ y j).1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
        linarith [(abs_le.mp (habs i hu)).2, (abs_le.mp (habs j hv)).1]
      have hord4 : ∀ x : Fin 4 → ℝ × ℝ, (∀ i, x i ∈ tsupport (g i).toFun) →
          ∀ l : Fin 3, (x l.castSucc).1 < (x l.succ).1 := fun x hx l =>
        hord_pair (Fin.castSucc_lt_succ (i := l)) (hx l.castSucc) (hx l.succ)
      have hm4 := uncondTube_euclid_match hm le_rfl 3 g hord4
      change (phi4R2HDSchwinger m hm 0 le_rfl 4 g : ℂ) =
        ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * uncondTube hm le_rfl 3 (euclidDiffC x) at hm4
      change (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * uncondTube hm le_rfl 3 (euclidDiffC x)) =
        ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((g i).toFun (x i) : ℂ)) * wickTube4 hm le_rfl (euclidDiffC x)
      rw [← hm4, wickTube4_euclid_smear_eq hm le_rfl g hord_pair]
      have hge : g = ![g 0, g 1, g 2, g 3] := funext fun i => by fin_cases i <;> rfl
      rw [hge, phi4R2HDSchwinger_free_four_wick hm (g 0) (g 1) (g 2) (g 3)]; push_cast; rfl
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  intro ζ hζ
  have hEq := lc_eqOn_of_realBox isOpen_rightPolytube hRP_conv hF1 hF2 zero_lt_one hmem0 hbox
    (tubeToLC_mem_rightPolytube hζ)
  simpa only [lcToTube_tubeToLC] using hEq

/-- **Exact Free-Field 4-Point Minkowski Wightman Wick Formula (`lam = 0`):**
for EVERY `m > 0` and EVERY `f : Fin 4 → TestFnR2`,
`W₄^{free}(f₀, f₁, f₂, f₃) = W₂(f₀, f₁) W₂(f₂, f₃) + W₂(f₀, f₂) W₂(f₁, f₃) + W₂(f₀, f₃) W₂(f₁, f₂)`. -/
theorem phi4R2HDWightman_free_four_wick (f : Fin 4 → TestFnR2) :
    phi4R2HDWightman hm le_rfl 4 f = wick4 hm le_rfl f := by
  let rep₃ := unconditionalDirHDNPointOSLaplaceRep hm le_rfl 3
  let D3 := rep₃.data
  have h1_raw := dirHDTemperedWightman_boundary_value D3 f
  have h1 : Tendsto (fun n : ℕ =>
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        uncondTube hm le_rfl 3 (minkRegDiff (1 / ((n : ℝ) + 1)) x))
      atTop (𝓝 (phi4R2HDWightman hm le_rfl 4 f)) :=
    h1_raw.congr fun n => integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; congr 1
      exact unconditionalDirHDNPointOSLaplaceRep_tube_eq hm le_rfl 3
        (minkRegDiff_mem_forwardTube (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) x))
  have h2 := wickTube4_smear_tendsto_wick4 hm le_rfl f
  have hcongr : ∀ n : ℕ,
      (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        uncondTube hm le_rfl 3 (minkRegDiff (1 / ((n : ℝ) + 1)) x)) =
      (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        wickTube4 hm le_rfl (minkRegDiff (1 / ((n : ℝ) + 1)) x)) := fun n =>
    integral_congr_ae (ae_of_all _ fun x => by
      dsimp only; congr 1
      exact uncondTube_free_four_eq_wickTube4 hm _
        (minkRegDiff_mem_forwardTube (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) x))
  exact tendsto_nhds_unique (h1.congr hcongr) h2

/-- Non-vacuous free-field 4-point non-radial strict positivity witness at `m = 1, lam = 0`. -/
theorem phi4R2HDWightman_free_four_nonradial_strict_pos :
    ∃ g : TestFnR2, (¬ ∀ θ : ℝ, g.rotate θ = g) ∧
      0 < (phi4R2HDWightman one_pos le_rfl 4 ![g, g, g, g]).re := by
  obtain ⟨g, hnr, hpos⟩ := dirHDWightman2_free_field_nonradial_strict_pos
  refine ⟨g, hnr, ?_⟩
  rw [phi4R2HDWightman_free_four_wick one_pos ![g, g, g, g]]
  have h2eq : phi4R2HDWightman one_pos le_rfl 2 ![g, g] = dirHDWightman2 one_pos le_rfl g g :=
    phi4R2HDWightman_two_eq one_pos le_rfl g g
  have him : (dirHDWightman2 one_pos le_rfl g g).im = 0 := (dirHDWightman2_self_nonneg one_pos le_rfl g).1
  have hval : wick4 one_pos le_rfl ![g, g, g, g] = 3 * (dirHDWightman2 one_pos le_rfl g g) ^ 2 := by
    unfold wick4
    have h0 : (![g, g, g, g] : Fin 4 → TestFnR2) 0 = g := rfl
    have h1 : (![g, g, g, g] : Fin 4 → TestFnR2) 1 = g := rfl
    have h2 : (![g, g, g, g] : Fin 4 → TestFnR2) 2 = g := rfl
    have h3 : (![g, g, g, g] : Fin 4 → TestFnR2) 3 = g := rfl
    rw [h0, h1, h2, h3, h2eq]; ring
  rw [hval, sq, Complex.mul_re, Complex.mul_re, him]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, mul_zero]; positivity

end NPointOSFreeWick

end

end SymmetryPhysics.QFT2D.Phi42D
