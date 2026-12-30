/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanLocality

/-!
# Gaussian Wick 4-Point Holomorphic Tube and Minkowski Boundary Value

Constructs the 4-point Wick-contraction holomorphic tube function `wickTube4 hm hlam` from the
unconditional 2-point tube `uncondTube hm hlam 1` (`m > 0, lam ≥ 0`), proves its holomorphy on
`ForwardTube2D 3`, `SO(2)` invariance, BHW extension factorization on `ExtendedTube2D 3`, and
exact Minkowski boundary-value convergence to `wick4 hm hlam`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSWickTube

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Pairings of `Fin 4` and Wick 4-Point Tube / Distribution Definitions -/

/-- Pairing `(0, 1) | (2, 3)` as an equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def pairEquiv12 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun s := match s with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr 0 => 2 | Sum.inr 1 => 3
  invFun i := match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inr 1
  left_inv s := by rcases s with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Pairing `(0, 2) | (1, 3)` as an equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def pairEquiv13 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun s := match s with | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  invFun i := match i with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv s := by rcases s with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Pairing `(0, 3) | (1, 2)` as an equivalence `Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
def pairEquiv14 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun s := match s with | Sum.inl 0 => 0 | Sum.inl 1 => 3 | Sum.inr 0 => 1 | Sum.inr 1 => 2
  invFun i := match i with | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inr 1 | 3 => Sum.inl 1
  left_inv s := by rcases s with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Gaussian Wick-contraction 4-point holomorphic tube function built from `uncondTube hm hlam 1`. -/
def wickTube4 (ζ : Fin 3 → ℂ × ℂ) : ℂ :=
  uncondTube hm hlam 1 ![ζ 0] * uncondTube hm hlam 1 ![ζ 2] +
  uncondTube hm hlam 1 ![ζ 0 + ζ 1] * uncondTube hm hlam 1 ![ζ 1 + ζ 2] +
  uncondTube hm hlam 1 ![ζ 0 + ζ 1 + ζ 2] * uncondTube hm hlam 1 ![ζ 1]

/-- Gaussian Wick-contraction 4-point Wightman functional on arbitrary `f : Fin 4 → TestFnR2`. -/
def wick4 (f : Fin 4 → TestFnR2) : ℂ :=
  phi4R2HDWightman hm hlam 2 ![f 0, f 1] * phi4R2HDWightman hm hlam 2 ![f 2, f 3] +
  phi4R2HDWightman hm hlam 2 ![f 0, f 2] * phi4R2HDWightman hm hlam 2 ![f 1, f 3] +
  phi4R2HDWightman hm hlam 2 ![f 0, f 3] * phi4R2HDWightman hm hlam 2 ![f 1, f 2]

/-- Connected 4-point Minkowski Wightman distribution `W₄^c(f) = W₄(f) - wick4(f)`. -/
def phi4R2HDWightman4Conn (f : Fin 4 → TestFnR2) : ℂ :=
  phi4R2HDWightman hm hlam 4 f - wick4 hm hlam f

/-! ### 2. Holomorphy, `SO(2)` Invariance, and BHW Factorization of `wickTube4` -/

lemma euclidTube2D_add {w₁ w₂ : ℂ × ℂ} (h₁ : w₁ ∈ euclidTube2D) (h₂ : w₂ ∈ euclidTube2D) :
    w₁ + w₂ ∈ euclidTube2D := by
  change |(w₁.2 + w₂.2).im| < (w₁.1 + w₂.1).re
  rw [Complex.add_im, Complex.add_re]
  exact (abs_add_le _ _).trans_lt (add_lt_add h₁ h₂)

lemma wickTube4_differentiableOn :
    DifferentiableOn ℂ (wickTube4 hm hlam) (ForwardTube2D 3) := by
  have hW := uncondTube_differentiableOn hm hlam 1
  have hcomp {g : (Fin 3 → ℂ × ℂ) → ℂ × ℂ} (hg : Differentiable ℂ g)
      (hmem : ∀ ζ ∈ ForwardTube2D 3, g ζ ∈ euclidTube2D) :
      DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![g ζ]) (ForwardTube2D 3) := by
    have heq : (fun ζ => ![g ζ]) = fun ζ (_ : Fin 1) => g ζ :=
      funext fun ζ => funext fun i => by fin_cases i; rfl
    rw [show (fun ζ => uncondTube hm hlam 1 ![g ζ]) = fun ζ => uncondTube hm hlam 1 (fun _ : Fin 1 => g ζ) from
      funext fun ζ => congr_arg _ (congr_fun heq ζ)]
    exact hW.comp (differentiable_pi.mpr fun _ => hg).differentiableOn fun ζ hζ _ => hmem ζ hζ
  have h0 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 0]) (ForwardTube2D 3) :=
    hcomp (differentiable_apply 0) fun ζ hζ => hζ 0
  have h1 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 1]) (ForwardTube2D 3) :=
    hcomp (differentiable_apply 1) fun ζ hζ => hζ 1
  have h2 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 2]) (ForwardTube2D 3) :=
    hcomp (differentiable_apply 2) fun ζ hζ => hζ 2
  have h01 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 0 + ζ 1]) (ForwardTube2D 3) :=
    hcomp ((differentiable_apply 0).add (differentiable_apply 1)) fun ζ hζ =>
      euclidTube2D_add (hζ 0) (hζ 1)
  have h12 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 1 + ζ 2]) (ForwardTube2D 3) :=
    hcomp ((differentiable_apply 1).add (differentiable_apply 2)) fun ζ hζ =>
      euclidTube2D_add (hζ 1) (hζ 2)
  have h012 : DifferentiableOn ℂ (fun ζ => uncondTube hm hlam 1 ![ζ 0 + ζ 1 + ζ 2]) (ForwardTube2D 3) :=
    hcomp (((differentiable_apply 0).add (differentiable_apply 1)).add (differentiable_apply 2)) fun ζ hζ =>
      euclidTube2D_add (euclidTube2D_add (hζ 0) (hζ 1)) (hζ 2)
  exact ((h0.mul h2).add (h01.mul h12)).add (h012.mul h1)

lemma rot2DC_vec_add (α : ℂ) (w₁ w₂ : ℂ × ℂ) : rot2DC α (w₁ + w₂) = rot2DC α w₁ + rot2DC α w₂ := by
  ext <;> simp [rot2DC] <;> ring

lemma wickTube4_so2_invariant (θ : ℝ) (ζ : Fin 3 → ℂ × ℂ)
    (hζ : ζ ∈ ForwardTube2D 3) (hrot : rot2DCVec 3 (θ : ℂ) ζ ∈ ForwardTube2D 3) :
    wickTube4 hm hlam (rot2DCVec 3 (θ : ℂ) ζ) = wickTube4 hm hlam ζ := by
  have hinv {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) (hr : rot2DC (θ : ℂ) w ∈ euclidTube2D) :
      uncondTube hm hlam 1 ![rot2DC (θ : ℂ) w] = uncondTube hm hlam 1 ![w] := by
    have h1 := uncondTube_so2_invariant hm hlam 1 θ ![w]
      (fun i => by fin_cases i; exact hw)
      (fun i => by fin_cases i; simpa [rot2DCVec] using hr)
    have hvec : rot2DCVec 1 (θ : ℂ) ![w] = ![rot2DC (θ : ℂ) w] := funext fun i => by fin_cases i; rfl
    rwa [hvec] at h1
  unfold wickTube4; dsimp only [rot2DCVec]
  rw [← rot2DC_vec_add, ← rot2DC_vec_add, ← rot2DC_vec_add]
  rw [hinv (hζ 0) (hrot 0), hinv (hζ 1) (hrot 1), hinv (hζ 2) (hrot 2),
      hinv (euclidTube2D_add (hζ 0) (hζ 1)) (by rw [rot2DC_vec_add]; exact euclidTube2D_add (hrot 0) (hrot 1)),
      hinv (euclidTube2D_add (hζ 1) (hζ 2)) (by rw [rot2DC_vec_add]; exact euclidTube2D_add (hrot 1) (hrot 2)),
      hinv (euclidTube2D_add (euclidTube2D_add (hζ 0) (hζ 1)) (hζ 2))
        (by rw [rot2DC_vec_add, rot2DC_vec_add]; exact euclidTube2D_add (euclidTube2D_add (hrot 0) (hrot 1)) (hrot 2))]

lemma bhwExtend2D_wickTube4_eq {ζ : Fin 3 → ℂ × ℂ} (hζ : ζ ∈ ExtendedTube2D 3) :
    bhwExtend2D (wickTube4 hm hlam) ζ =
      bhwExtend2D (uncondTube hm hlam 1) ![ζ 0] * bhwExtend2D (uncondTube hm hlam 1) ![ζ 2] +
      bhwExtend2D (uncondTube hm hlam 1) ![ζ 0 + ζ 1] * bhwExtend2D (uncondTube hm hlam 1) ![ζ 1 + ζ 2] +
      bhwExtend2D (uncondTube hm hlam 1) ![ζ 0 + ζ 1 + ζ 2] * bhwExtend2D (uncondTube hm hlam 1) ![ζ 1] := by
  obtain ⟨α, hα⟩ := hζ
  have hW1 := uncondTube_differentiableOn hm hlam 1
  have hS1 := uncondTube_so2_invariant hm hlam 1
  rw [bhwExtend2D_eq_of_mem (wickTube4_differentiableOn hm hlam) (wickTube4_so2_invariant hm hlam) hα]
  have hev {w : ℂ × ℂ} (hw : rot2DC α w ∈ euclidTube2D) :
      bhwExtend2D (uncondTube hm hlam 1) ![w] = uncondTube hm hlam 1 ![rot2DC α w] := by
    have h1 := bhwExtend2D_eq_of_mem hW1 hS1 (z := ![w]) (α := α) fun i => by
      fin_cases i; simpa [rot2DCVec] using hw
    have hvec : rot2DCVec 1 α ![w] = ![rot2DC α w] := funext fun i => by fin_cases i; rfl
    rwa [hvec] at h1
  rw [hev (hα 0), hev (hα 1), hev (hα 2),
      hev (by rw [rot2DC_vec_add]; exact euclidTube2D_add (hα 0) (hα 1)),
      hev (by rw [rot2DC_vec_add]; exact euclidTube2D_add (hα 1) (hα 2)),
      hev (by rw [rot2DC_vec_add, rot2DC_vec_add]; exact euclidTube2D_add (euclidTube2D_add (hα 0) (hα 1)) (hα 2))]
  unfold wickTube4; dsimp only [rot2DCVec]
  rw [rot2DC_vec_add, rot2DC_vec_add, rot2DC_vec_add, rot2DC_vec_add]

/-! ### 3. Pair Factorization and Minkowski Boundary Value of `wickTube4` -/

lemma integral_fin4_pair_factor (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    (F₁ F₂ : (Fin 2 → ℝ × ℝ) → ℂ) :
    (∫ x : Fin 4 → ℝ × ℝ, F₁ (fun a => x (e (Sum.inl a))) * F₂ (fun b => x (e (Sum.inr b)))) =
      (∫ u : Fin 2 → ℝ × ℝ, F₁ u) * (∫ v : Fin 2 → ℝ × ℝ, F₂ v) := by
  let e1 : (Fin 2 ⊕ Fin 2 → ℝ × ℝ) ≃ᵐ (Fin 4 → ℝ × ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => ℝ × ℝ) e
  have hmp1 := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin 4 => (volume : Measure (ℝ × ℝ))) e
  let e2 : (Fin 2 ⊕ Fin 2 → ℝ × ℝ) ≃ᵐ ((Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ)) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => ℝ × ℝ)
  have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi
    (fun _ : Fin 2 ⊕ Fin 2 => (volume : Measure (ℝ × ℝ)))
  rw [show (volume : Measure (Fin 4 → ℝ × ℝ)) = Measure.pi (fun _ => (volume : Measure (ℝ × ℝ))) from rfl,
    ← hmp1.integral_comp' (f := e1)]
  have he1 (y : Fin 2 ⊕ Fin 2 → ℝ × ℝ) (s : Fin 2 ⊕ Fin 2) : e1 y (e s) = y s :=
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ × ℝ) e y s
  have heq : (fun y : Fin 2 ⊕ Fin 2 → ℝ × ℝ =>
      F₁ (fun a => e1 y (e (Sum.inl a))) * F₂ (fun b => e1 y (e (Sum.inr b)))) =
      fun y => (fun p : (Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ) => F₁ p.1 * F₂ p.2) (e2 y) := by
    funext y; simp_rw [he1]; rfl
  rw [heq]
  have hcomp := hmp2.integral_comp' (f := e2) (g := fun p : (Fin 2 → ℝ × ℝ) × (Fin 2 → ℝ × ℝ) => F₁ p.1 * F₂ p.2)
  change (∫ y : Fin 2 ⊕ Fin 2 → ℝ × ℝ, (fun p => F₁ p.1 * F₂ p.2) (e2 y) ∂(Measure.pi fun _ => volume)) = _
  rw [hcomp, integral_prod_mul]; rfl

private lemma pair_smear_tendsto_wightman2 (e : Fin 2 ⊕ Fin 2 ≃ Fin 4)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (f : Fin 4 → TestFnR2) :
    Tendsto (fun n : ℕ =>
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![(((c₁ * δ : ℝ) : ℂ) + I * (((x (e (Sum.inl 1))).1 - (x (e (Sum.inl 0))).1 : ℝ) : ℂ),
            (((x (e (Sum.inl 1))).2 - (x (e (Sum.inl 0))).2 : ℝ) : ℂ))] *
         uncondTube hm hlam 1 ![(((c₂ * δ : ℝ) : ℂ) + I * (((x (e (Sum.inr 1))).1 - (x (e (Sum.inr 0))).1 : ℝ) : ℂ),
            (((x (e (Sum.inr 1))).2 - (x (e (Sum.inr 0))).2 : ℝ) : ℂ))]))
      atTop
      (𝓝 (phi4R2HDWightman hm hlam 2 ![f (e (Sum.inl 0)), f (e (Sum.inl 1))] *
          phi4R2HDWightman hm hlam 2 ![f (e (Sum.inr 0)), f (e (Sum.inr 1))])) := by
  have hsingle (c : ℝ) (hc : 0 < c) (a b : TestFnR2) :
      Tendsto (fun n : ℕ =>
        let δ : ℝ := 1 / ((n : ℝ) + 1)
        ∫ u : Fin 2 → ℝ × ℝ, (((a.toFun (u 0) : ℂ) * (b.toFun (u 1) : ℂ)) *
          uncondTube hm hlam 1 ![(((c * δ : ℝ) : ℂ) + I * (((u 1).1 - (u 0).1 : ℝ) : ℂ),
            (((u 1).2 - (u 0).2 : ℝ) : ℂ))]))
        atTop (𝓝 (phi4R2HDWightman hm hlam 2 ![a, b])) := by
    let rep₁ := unconditionalDirHDNPointOSLaplaceRep hm hlam 1
    let D1 := rep₁.data
    let wSeq (n : ℕ) : Fin 1 → ℂ × ℂ := fun _ => (((c * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ), 0)
    have hw_ft (n : ℕ) : wSeq n ∈ ForwardTube2D 1 := fun _ => by
      change |(0 : ℂ).im| < ((c * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ).re
      simp only [Complex.zero_im, abs_zero, Complex.ofReal_re]; positivity
    have hw_cl (n : ℕ) : wSeq n ∈ ClosedForwardTube2D 1 := fun l => by
      change |(wSeq n l).2.im| ≤ (wSeq n l).1.re; exact le_of_lt (hw_ft n l)
    have hw_zero : Tendsto wSeq atTop (𝓝 (fun _ => (0, 0))) := tendsto_pi_nhds.mpr fun _ =>
      ((Complex.continuous_ofReal.tendsto 0).comp
        (by simpa [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c)).prodMk_nhds
        tendsto_const_nhds
    have hlim := tendsto_reg_wightman_to D1 hw_cl hw_zero ![a, b]
    have hsimp_lim : (∫ p : Fin 1 → ℂ, D1.ρ p * (∏ l : Fin 1, coneExpKernel (0, 0) (p l)) *
        nPointShiftedWeightedMinkFourier D1.derivOrder (fun _ => (0, 0)) ![a, b] p ∂D1.ν) =
        phi4R2HDWightman hm hlam 2 ![a, b] := by
      change _ = dirHDTemperedWightman D1 ![a, b]
      unfold dirHDTemperedWightman nPointWeightedMinkFourier
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      have h1 : (∏ l : Fin 1, coneExpKernel (0, 0) (p l)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [coneExpKernel]
      dsimp only; rw [h1, mul_one]
    rw [hsimp_lim] at hlim
    refine hlim.congr fun n => ?_
    rw [dirHDTemperedWightman_reg_eq_tube D1 (hw_ft n) ![a, b]]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hprod : (∏ i : Fin 2, ((![a, b] i).toFun (u i) : ℂ)) = (a.toFun (u 0) : ℂ) * (b.toFun (u 1) : ℂ) := by
      rw [Fin.prod_univ_two]; rfl
    have harg : (fun l : Fin 1 => wSeq n l + (I * (((u l.succ).1 - (u l.castSucc).1 : ℝ) : ℂ),
        (((u l.succ).2 - (u l.castSucc).2 : ℝ) : ℂ))) =
        ![(((c * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + I * (((u 1).1 - (u 0).1 : ℝ) : ℂ),
          (((u 1).2 - (u 0).2 : ℝ) : ℂ))] := by
      funext l; fin_cases l; ext <;> simp [wSeq]
    have htube : dirHDTemperedTube D1 (fun l : Fin 1 => wSeq n l +
        (I * (((u l.succ).1 - (u l.castSucc).1 : ℝ) : ℂ), (((u l.succ).2 - (u l.castSucc).2 : ℝ) : ℂ))) =
        uncondTube hm hlam 1 ![(((c * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + I * (((u 1).1 - (u 0).1 : ℝ) : ℂ),
          (((u 1).2 - (u 0).2 : ℝ) : ℂ))] := by
      rw [harg, ← unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam 1 (by
        intro l; fin_cases l; change |(((u 1).2 - (u 0).2 : ℝ) : ℂ).im| <
          (((c * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) + I * (((u 1).1 - (u 0).1 : ℝ) : ℂ)).re
        simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]; positivity)]
    dsimp only; rw [hprod, htube]
  have hmul := (hsingle c₁ hc₁ (f (e (Sum.inl 0))) (f (e (Sum.inl 1)))).mul
    (hsingle c₂ hc₂ (f (e (Sum.inr 0))) (f (e (Sum.inr 1))))
  refine hmul.congr fun n => ?_
  dsimp only
  have hprod : ∀ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) =
      ((f (e (Sum.inl 0))).toFun (x (e (Sum.inl 0))) : ℂ) *
      ((f (e (Sum.inl 1))).toFun (x (e (Sum.inl 1))) : ℂ) *
      ((f (e (Sum.inr 0))).toFun (x (e (Sum.inr 0))) : ℂ) *
      ((f (e (Sum.inr 1))).toFun (x (e (Sum.inr 1))) : ℂ) := fun x => by
    rw [← Equiv.prod_comp e (fun i => ((f i).toFun (x i) : ℂ)), Fintype.prod_sum_type,
      Fin.prod_univ_two, Fin.prod_univ_two]; ring
  rw [← integral_fin4_pair_factor e]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [hprod x]; ring

theorem wickTube4_smear_tendsto_wick4 (f : Fin 4 → TestFnR2) :
    Tendsto (fun n : ℕ =>
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        wickTube4 hm hlam (minkRegDiff (1 / ((n : ℝ) + 1)) x))
      atTop (𝓝 (wick4 hm hlam f)) := by
  have ht1 := pair_smear_tendsto_wightman2 hm hlam pairEquiv12 1 1 zero_lt_one zero_lt_one f
  have ht2 := pair_smear_tendsto_wightman2 hm hlam pairEquiv13 2 2 (by norm_num) (by norm_num) f
  have ht3 := pair_smear_tendsto_wightman2 hm hlam pairEquiv14 3 1 (by norm_num) zero_lt_one f
  have hsum := (ht1.add ht2).add ht3
  refine hsum.congr fun n => ?_
  have hint (g : (Fin 4 → ℝ × ℝ) → ℂ) (hg : Continuous g) :
      Integrable (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) * g x) := by
    have hcs : HasCompactSupport (fun x : Fin 4 → ℝ × ℝ => (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) * g x) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => (f i).hasCompactSupport) fun x hx => ?_
      intro i _; by_contra hi
      exact hx (by dsimp only; rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (by rw [image_eq_zero_of_notMem_tsupport hi, Complex.ofReal_zero]), zero_mul])
    exact (Continuous.mul (continuous_finsetProd _ fun i _ =>
      Complex.continuous_ofReal.comp ((f i).continuous.comp (continuous_apply i))) hg).integrable_of_hasCompactSupport hcs
  have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hcont_m := minkRegDiff_continuous (k := 3) (1 / ((n : ℝ) + 1))
  have hW1c := (uncondTube_differentiableOn hm hlam 1).continuousOn
  have hmk_cont (g : (Fin 4 → ℝ × ℝ) → ℂ × ℂ) (hg : Continuous g) (hm' : ∀ x, g x ∈ euclidTube2D) :
      Continuous (fun x => uncondTube hm hlam 1 ![g x]) := by
    have heq : (fun x => uncondTube hm hlam 1 ![g x]) = fun x => uncondTube hm hlam 1 (fun _ : Fin 1 => g x) :=
      funext fun x => congr_arg _ (funext fun i => by fin_cases i; rfl)
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun x =>
      ContinuousAt.comp (g := uncondTube hm hlam 1) (f := fun y (_ : Fin 1) => g y)
        (hW1c.continuousAt ((isOpen_forwardTube2D 1).mem_nhds fun _ => hm' x))
        (continuous_pi fun _ => hg).continuousAt
  have h1c : Continuous (fun x : Fin 4 → ℝ × ℝ =>
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) :=
    (hmk_cont _ ((continuous_apply 0).comp hcont_m) fun x => minkRegDiff_mem_forwardTube hδ x 0).mul
    (hmk_cont _ ((continuous_apply 2).comp hcont_m) fun x => minkRegDiff_mem_forwardTube hδ x 2)
  have h2c : Continuous (fun x : Fin 4 → ℝ × ℝ =>
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) :=
    (hmk_cont _ (((continuous_apply 0).comp hcont_m).add ((continuous_apply 1).comp hcont_m)) fun x =>
      euclidTube2D_add (minkRegDiff_mem_forwardTube hδ x 0) (minkRegDiff_mem_forwardTube hδ x 1)).mul
    (hmk_cont _ (((continuous_apply 1).comp hcont_m).add ((continuous_apply 2).comp hcont_m)) fun x =>
      euclidTube2D_add (minkRegDiff_mem_forwardTube hδ x 1) (minkRegDiff_mem_forwardTube hδ x 2))
  have h3c : Continuous (fun x : Fin 4 → ℝ × ℝ =>
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1 +
        minkRegDiff (1 / ((n : ℝ) + 1)) x 2] *
      uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1]) :=
    (hmk_cont _ ((((continuous_apply 0).comp hcont_m).add ((continuous_apply 1).comp hcont_m)).add
        ((continuous_apply 2).comp hcont_m)) fun x =>
      euclidTube2D_add (euclidTube2D_add (minkRegDiff_mem_forwardTube hδ x 0) (minkRegDiff_mem_forwardTube hδ x 1))
        (minkRegDiff_mem_forwardTube hδ x 2)).mul
    (hmk_cont _ ((continuous_apply 1).comp hcont_m) fun x => minkRegDiff_mem_forwardTube hδ x 1)
  have hI1 : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
      (uncondTube hm hlam 1 ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv12 (Sum.inl 1))).1 - (x (pairEquiv12 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv12 (Sum.inl 1))).2 - (x (pairEquiv12 (Sum.inl 0))).2 : ℝ) : ℂ))] *
       uncondTube hm hlam 1 ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv12 (Sum.inr 1))).1 - (x (pairEquiv12 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv12 (Sum.inr 1))).2 - (x (pairEquiv12 (Sum.inr 0))).2 : ℝ) : ℂ))])) =
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) :=
    integral_congr_ae (ae_of_all _ fun x => by
      have ha : ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv12 (Sum.inl 1))).1 - (x (pairEquiv12 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv12 (Sum.inl 1))).2 - (x (pairEquiv12 (Sum.inl 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] := by
        funext i; fin_cases i; ext <;> simp [minkRegDiff, pairEquiv12]
      have hb : ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv12 (Sum.inr 1))).1 - (x (pairEquiv12 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv12 (Sum.inr 1))).2 - (x (pairEquiv12 (Sum.inr 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2] := by
        funext i; fin_cases i; ext <;> simp [minkRegDiff, pairEquiv12]
      dsimp only; rw [ha, hb])
  have hI2 : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
      (uncondTube hm hlam 1 ![(((2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv13 (Sum.inl 1))).1 - (x (pairEquiv13 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv13 (Sum.inl 1))).2 - (x (pairEquiv13 (Sum.inl 0))).2 : ℝ) : ℂ))] *
       uncondTube hm hlam 1 ![(((2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv13 (Sum.inr 1))).1 - (x (pairEquiv13 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv13 (Sum.inr 1))).2 - (x (pairEquiv13 (Sum.inr 0))).2 : ℝ) : ℂ))])) =
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) :=
    integral_congr_ae (ae_of_all _ fun x => by
      have ha : ![(((2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv13 (Sum.inl 1))).1 - (x (pairEquiv13 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv13 (Sum.inl 1))).2 - (x (pairEquiv13 (Sum.inl 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] := by
        funext i; fin_cases i; ext; (simp [minkRegDiff, pairEquiv13]; ring); (simp [minkRegDiff, pairEquiv13])
      have hb : ![(((2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv13 (Sum.inr 1))).1 - (x (pairEquiv13 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv13 (Sum.inr 1))).2 - (x (pairEquiv13 (Sum.inr 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2] := by
        funext i; fin_cases i; ext; (simp [minkRegDiff, pairEquiv13]; ring); (simp [minkRegDiff, pairEquiv13])
      dsimp only; rw [ha, hb])
  have hI3 : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
      (uncondTube hm hlam 1 ![(((3 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv14 (Sum.inl 1))).1 - (x (pairEquiv14 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv14 (Sum.inl 1))).2 - (x (pairEquiv14 (Sum.inl 0))).2 : ℝ) : ℂ))] *
       uncondTube hm hlam 1 ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv14 (Sum.inr 1))).1 - (x (pairEquiv14 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv14 (Sum.inr 1))).2 - (x (pairEquiv14 (Sum.inr 0))).2 : ℝ) : ℂ))])) =
      ∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1 +
          minkRegDiff (1 / ((n : ℝ) + 1)) x 2] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1]) :=
    integral_congr_ae (ae_of_all _ fun x => by
      have ha : ![(((3 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv14 (Sum.inl 1))).1 - (x (pairEquiv14 (Sum.inl 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv14 (Sum.inl 1))).2 - (x (pairEquiv14 (Sum.inl 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1 +
            minkRegDiff (1 / ((n : ℝ) + 1)) x 2] := by
        funext i; fin_cases i; ext; (simp [minkRegDiff, pairEquiv14]; ring); (simp [minkRegDiff, pairEquiv14])
      have hb : ![(((1 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) +
            I * (((x (pairEquiv14 (Sum.inr 1))).1 - (x (pairEquiv14 (Sum.inr 0))).1 : ℝ) : ℂ),
          (((x (pairEquiv14 (Sum.inr 1))).2 - (x (pairEquiv14 (Sum.inr 0))).2 : ℝ) : ℂ))] =
          ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1] := by
        funext i; fin_cases i; ext <;> simp [minkRegDiff, pairEquiv14]
      dsimp only; rw [ha, hb])
  dsimp only; rw [hI1, hI2, hI3]
  have h12 : (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2])) +
      (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2])) =
      ∫ x : Fin 4 → ℝ × ℝ, ((∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) +
        (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2])) :=
    (integral_add (hint _ h1c) (hint _ h2c)).symm
  have h123 : (∫ x : Fin 4 → ℝ × ℝ, ((∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) +
        (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2]))) +
      (∫ x : Fin 4 → ℝ × ℝ, (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1 +
          minkRegDiff (1 / ((n : ℝ) + 1)) x 2] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1])) =
      ∫ x : Fin 4 → ℝ × ℝ, (((∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 2]) +
        (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1 + minkRegDiff (1 / ((n : ℝ) + 1)) x 2])) +
        (∏ i : Fin 4, ((f i).toFun (x i) : ℂ)) *
        (uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 0 + minkRegDiff (1 / ((n : ℝ) + 1)) x 1 +
          minkRegDiff (1 / ((n : ℝ) + 1)) x 2] *
         uncondTube hm hlam 1 ![minkRegDiff (1 / ((n : ℝ) + 1)) x 1])) :=
    (integral_add ((hint _ h1c).add (hint _ h2c)) (hint _ h3c)).symm
  rw [h12, h123]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only [wickTube4]; ring

end NPointOSWickTube

end

end SymmetryPhysics.QFT2D.Phi42D
