/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.MonopoleLogHessian

/-!
# Complex Kotecký–Preiss Log-Norm Upper Bound for Conjugate-Symmetric Polymer Systems

Extends the abstract Kotecký–Preiss log-Hessian method of `MonopoleLogHessian.lean` to complex
`C²` polymer activity curves `t ↦ z t : P → ℂ` on `[-1, 1]` satisfying conjugate symmetry
`z (-t) γ = star (z t γ)` and `KoteckyPreissCond` at double activity `2 * u`:

1. `polymerSusceptC`: symmetric complex 2-point susceptibility `χ_ℂ(z, Λ, γ₁, γ₂)`.
2. `sum_norm_polymerSusceptC_mul_le`: Cauchy's derivative bound yields
   `∑ γ₂ ∈ Λ, ‖χ_ℂ(z, Λ, γ₁, γ₂)‖ * u γ₂ ≤ Real.exp (a γ₁)`.
3. `even_log_norm_polymerZ_upper_bound`:
   `Real.log ‖polymerZ incompat (z 1) Λ‖ - Real.log ‖polymerZ incompat (z 0) Λ‖ ≤ ∑ γ ∈ Λ, Real.exp (a γ) * v γ`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

section ComplexPolymerHessian

variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

/-- Exact multilinear derivative of `polymerZ incompat (z t) B` along a real parameter `t : ℝ`. -/
lemma hasDerivAt_polymerZ_real
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (B : Finset P) (z z' : ℝ → P → ℂ) (t : ℝ)
    (hz : ∀ γ ∈ B, HasDerivAt (fun s => z s γ) (z' t γ) t) :
    HasDerivAt (fun s => polymerZ incompat (z s) B)
      (∑ γ ∈ B, z' t γ * polymerZ incompat (z t) (B \ closedNbhd incompat B γ)) t := by
  classical
  have hSum : HasDerivAt (fun s => ∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, z s γ)
      (∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∑ γ ∈ Γ, z' t γ * ∏ γ' ∈ Γ.erase γ, z t γ') t := by
    refine HasDerivAt.fun_sum fun Γ hΓ => ?_
    have hSub : Γ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    have hP := HasDerivAt.fun_finsetProd (u := Γ) (f := fun γ s => z s γ) (f' := fun γ => z' t γ)
      fun γ hγ => hz γ (hSub hγ)
    exact hP.congr_deriv (Finset.sum_congr rfl fun γ _ => by rw [smul_eq_mul, mul_comm])
  refine hSum.congr_deriv ?_
  let C := B.powerset.filter (IsCompatible incompat)
  have hSwap : (∑ Γ ∈ C, ∑ γ ∈ Γ, z' t γ * ∏ γ' ∈ Γ.erase γ, z t γ') =
      ∑ γ ∈ B, ∑ Γ ∈ C.filter (fun Γ => γ ∈ Γ), z' t γ * ∏ γ' ∈ Γ.erase γ, z t γ' := by
    have h1 : ∀ Γ ∈ C, (∑ γ ∈ Γ, z' t γ * ∏ γ' ∈ Γ.erase γ, z t γ') =
        ∑ γ ∈ B, if γ ∈ Γ then z' t γ * ∏ γ' ∈ Γ.erase γ, z t γ' else 0 := fun Γ hΓ => by
      have hSub : Γ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finset.sum_filter (fun Γ => γ ∈ Γ) _).symm
  rw [hSwap]; refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [← Finset.mul_sum]; congr 1
  unfold polymerZ
  refine Finset.sum_nbij' (fun Γ => Γ.erase γ) (fun Γ => insert γ Γ) ?_ ?_ ?_ ?_ ?_
  · intro Γ hΓ; simp only [C, Finset.mem_filter, Finset.mem_powerset] at hΓ ⊢
    refine ⟨fun x hx => ?_, isCompatible_subset (Finset.erase_subset _ _) hΓ.1.2⟩
    rw [Finset.mem_erase] at hx; rw [Finset.mem_sdiff, closedNbhd, Finset.mem_filter]
    exact ⟨hΓ.1.1 hx.2, fun hb => hΓ.1.2 γ hΓ.2 x hx.2 hx.1.symm hb.2⟩
  · intro Γ hΓ; simp only [C, Finset.mem_filter, Finset.mem_powerset] at hΓ ⊢
    refine ⟨⟨fun x hx => (Finset.mem_insert.mp hx).elim (fun h => h ▸ hγ)
        (fun h => (Finset.mem_sdiff.mp (hΓ.1 h)).1), fun γ₁ h₁ γ₂ h₂ hne => ?_⟩, Finset.mem_insert_self _ _⟩
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · have hm := Finset.mem_sdiff.mp (hΓ.1 h₂'); exact fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1, h⟩)
    · have hm := Finset.mem_sdiff.mp (hΓ.1 h₁'); exact fun h => hm.2 (Finset.mem_filter.mpr ⟨hm.1, hSymm _ _ h⟩)
    · exact hΓ.2 γ₁ h₁' γ₂ h₂' hne
  · intro Γ hΓ; simp only [C, Finset.mem_filter] at hΓ; exact Finset.insert_erase hΓ.2
  · intro Γ hΓ; simp only [Finset.mem_filter, Finset.mem_powerset] at hΓ
    exact Finset.erase_insert fun hm => (Finset.mem_sdiff.mp (hΓ.1 hm)).2 (mem_closedNbhd_self hRefl hγ)
  · intro _ _; rfl

/-- Complex 2-point susceptibility `χ_ℂ(z, Λ, γ₁, γ₂)`. -/
def polymerSusceptC (incompat : P → P → Prop) [DecidableRel incompat]
    (z : P → ℂ) (Λ : Finset P) (γ₁ γ₂ : P) : ℂ :=
  ((if incompat γ₁ γ₂ then (0 : ℂ) else polymerZ incompat z (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) *
      polymerZ incompat z Λ -
    polymerZ incompat z (Λ \ closedNbhd incompat Λ γ₁) *
      polymerZ incompat z (Λ \ closedNbhd incompat Λ γ₂)) /
    (polymerZ incompat z Λ) ^ 2

lemma polymerSusceptC_symm (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (z : P → ℂ) (Λ : Finset P) (γ₁ γ₂ : P) :
    polymerSusceptC incompat z Λ γ₁ γ₂ = polymerSusceptC incompat z Λ γ₂ γ₁ := by
  unfold polymerSusceptC
  have hIff : incompat γ₁ γ₂ ↔ incompat γ₂ γ₁ := ⟨hSymm _ _, hSymm _ _⟩
  rw [Finset.union_comm]; by_cases h : incompat γ₁ γ₂
  · rw [if_pos h, if_pos (hIff.mp h)]; ring
  · rw [if_neg h, if_neg (fun h2 => h (hIff.mpr h2))]; ring

private lemma sdiff_closedNbhd_sdiff' (Λ : Finset P) (γ₁ γ₂ : P) :
    (Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂ =
      Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, closedNbhd, Finset.mem_filter]; tauto

lemma hasDerivAt_polymerZ_ratio_real
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (Λ : Finset P) (z z' : ℝ → P → ℂ) (t : ℝ) (γ₁ : P)
    (hz : ∀ γ ∈ Λ, HasDerivAt (fun s => z s γ) (z' t γ) t)
    (hZne : polymerZ incompat (z t) Λ ≠ 0) :
    HasDerivAt (fun s => polymerZ incompat (z s) (Λ \ closedNbhd incompat Λ γ₁) / polymerZ incompat (z s) Λ)
      (∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ₁ γ₂ * z' t γ₂) t := by
  have hNum := hasDerivAt_polymerZ_real hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) z z' t
    fun γ hγ => hz γ (Finset.sdiff_subset hγ)
  have hDen := hasDerivAt_polymerZ_real hRefl hSymm Λ z z' t hz
  refine (hNum.div hDen hZne).congr_deriv ?_
  have hNumEq : (∑ γ₂ ∈ Λ \ closedNbhd incompat Λ γ₁, z' t γ₂ *
        polymerZ incompat (z t) ((Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂)) =
      ∑ γ₂ ∈ Λ, (if incompat γ₁ γ₂ then (0 : ℂ) else
        polymerZ incompat (z t) (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) * z' t γ₂ := by
    simp_rw [sdiff_closedNbhd_sdiff']
    rw [show Λ \ closedNbhd incompat Λ γ₁ = Λ.filter (fun γ₂ => ¬ incompat γ₁ γ₂) by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, closedNbhd]; tauto, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ₂ _ => by
      by_cases h : incompat γ₁ γ₂
      · simp [h]
      · simp only [h, not_false_eq_true, ↓reduceIte, mul_comm]
  rw [hNumEq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun γ₂ _ => by unfold polymerSusceptC; ring

/-- **Complex Cauchy-Estimate Susceptibility Sum Bound:**
Under `KoteckyPreissCond` for `2 * u` with weights `a` and `‖z γ‖ ≤ u γ`, for every `γ₁ ∈ Λ`,
`∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat z Λ γ₁ γ₂‖ * u γ₂ ≤ Real.exp (a γ₁)`. -/
theorem sum_norm_polymerSusceptC_mul_le
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {Λ : Finset P} {z : P → ℂ} {u a : P → ℝ}
    (hu : ∀ γ ∈ Λ, 0 ≤ u γ) (hzu : ∀ γ ∈ Λ, ‖z γ‖ ≤ u γ)
    (hKP2 : KoteckyPreissCond incompat (fun γ => ((2 * u γ : ℝ) : ℂ)) a Λ)
    {γ₁ : P} (hγ₁ : γ₁ ∈ Λ) :
    ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat z Λ γ₁ γ₂‖ * u γ₂ ≤ Real.exp (a γ₁) := by
  let ph : P → ℂ := fun γ₂ =>
    if polymerSusceptC incompat z Λ γ₁ γ₂ = 0 then 1
    else star (polymerSusceptC incompat z Λ γ₁ γ₂) / (‖polymerSusceptC incompat z Λ γ₁ γ₂‖ : ℂ)
  have hphNorm : ∀ γ₂, ‖ph γ₂‖ = 1 := fun γ₂ => by
    dsimp only [ph]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hphMul : ∀ γ₂, polymerSusceptC incompat z Λ γ₁ γ₂ * (ph γ₂ * (u γ₂ : ℂ)) =
      ((‖polymerSusceptC incompat z Λ γ₁ γ₂‖ * u γ₂ : ℝ) : ℂ) := fun γ₂ => by
    dsimp only [ph]; split_ifs with h
    · simp [h]
    · have hne : (‖polymerSusceptC incompat z Λ γ₁ γ₂‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      have hSq : polymerSusceptC incompat z Λ γ₁ γ₂ * star (polymerSusceptC incompat z Λ γ₁ γ₂) =
          (‖polymerSusceptC incompat z Λ γ₁ γ₂‖ : ℂ) ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj', sq]
      push_cast; rw [← mul_assoc, mul_div_assoc', hSq, sq, mul_div_cancel_right₀ _ hne]
  let zC : ℂ → P → ℂ := fun ζ γ => z γ + ζ * (ph γ * (u γ : ℂ))
  let f : ℂ → ℂ := fun ζ => polymerZ incompat (zC ζ) (Λ \ closedNbhd incompat Λ γ₁) / polymerZ incompat (zC ζ) Λ
  have hKPζ : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → KoteckyPreissCond incompat (zC ζ) a Λ := fun ζ hζ => by
    refine ⟨hKP2.1, fun γ hγ => (Finset.sum_le_sum fun γ' hγ' => ?_).trans (hKP2.2 γ hγ)⟩
    have hγ'Λ : γ' ∈ Λ := closedNbhd_subset Λ γ hγ'
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hNorm : ‖zC ζ γ'‖ ≤ 2 * u γ' := by
      calc ‖zC ζ γ'‖ ≤ ‖z γ'‖ + ‖ζ * (ph γ' * (u γ' : ℂ))‖ := norm_add_le _ _
        _ = ‖z γ'‖ + ‖ζ‖ * (‖ph γ'‖ * ‖(u γ' : ℂ)‖) := by rw [norm_mul, norm_mul]
        _ ≤ u γ' + 1 * (1 * u γ') := by
            rw [hphNorm γ', Complex.norm_real, Real.norm_of_nonneg (hu γ' hγ'Λ)]
            have := hu γ' hγ'Λ; have := hzu γ' hγ'Λ; nlinarith
        _ = 2 * u γ' := by ring
    rwa [Complex.norm_real, Real.norm_of_nonneg (by have := hu γ' hγ'Λ; linarith)]
  have hDiffOn : DifferentiableOn ℂ f (Metric.closedBall 0 1) := fun ζ hζ => by
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hZne : polymerZ incompat (zC ζ) Λ ≠ 0 :=
      (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ ζ hζ1) Λ Finset.Subset.rfl).1
    have hDz : ∀ γ : P, HasDerivAt (fun s => zC s γ) (ph γ * (u γ : ℂ)) ζ := fun γ => by
      simpa [zC] using (hasDerivAt_const ζ (z γ)).fun_add ((hasDerivAt_id ζ).mul_const (ph γ * (u γ : ℂ)))
    have hD1 := hasDerivAt_polymerZ_complex hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) zC
      (fun _ γ => ph γ * (u γ : ℂ)) ζ fun γ _ => hDz γ
    have hD2 := hasDerivAt_polymerZ_complex hRefl hSymm Λ zC
      (fun _ γ => ph γ * (u γ : ℂ)) ζ fun γ _ => hDz γ
    exact (hD1.div hD2 hZne).differentiableAt.differentiableWithinAt
  have hDiffCont : DiffContOnCl ℂ f (Metric.ball 0 1) :=
    ⟨hDiffOn.mono Metric.ball_subset_closedBall, by rw [closure_ball (0 : ℂ) one_ne_zero]; exact hDiffOn.continuousOn⟩
  have hSphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f ζ‖ ≤ Real.exp (a γ₁) := fun ζ hζ => by
    have hζ1 : ‖ζ‖ ≤ 1 := by simp only [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    exact (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ ζ hζ1) Λ Finset.Subset.rfl).2.2 γ₁ hγ₁
  have hCauchy : ‖deriv f 0‖ ≤ Real.exp (a γ₁) := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hDiffCont hSphere
  have hDeriv0 : HasDerivAt f ((∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat z Λ γ₁ γ₂‖ * u γ₂ : ℝ) : ℂ) 0 := by
    have hZ0ne : polymerZ incompat (zC 0) Λ ≠ 0 :=
      (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ 0 (by simp)) Λ Finset.Subset.rfl).1
    have hDz0 : ∀ γ : P, HasDerivAt (fun s => zC s γ) (ph γ * (u γ : ℂ)) 0 := fun γ => by
      simpa [zC] using (hasDerivAt_const (0 : ℂ) (z γ)).fun_add ((hasDerivAt_id (0 : ℂ)).mul_const (ph γ * (u γ : ℂ)))
    have hD1 := hasDerivAt_polymerZ_complex hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) zC
      (fun _ γ => ph γ * (u γ : ℂ)) 0 fun γ _ => hDz0 γ
    have hD2 := hasDerivAt_polymerZ_complex hRefl hSymm Λ zC
      (fun _ γ => ph γ * (u γ : ℂ)) 0 fun γ _ => hDz0 γ
    refine (hD1.div hD2 hZ0ne).congr_deriv ?_
    have hz0 : zC 0 = z := funext fun γ => by simp [zC]
    simp_rw [hz0]
    have hNumEq : (∑ γ₂ ∈ Λ \ closedNbhd incompat Λ γ₁, (ph γ₂ * (u γ₂ : ℂ)) *
          polymerZ incompat z ((Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂)) =
        ∑ γ₂ ∈ Λ, (if incompat γ₁ γ₂ then (0 : ℂ) else
          polymerZ incompat z (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) * (ph γ₂ * (u γ₂ : ℂ)) := by
      simp_rw [sdiff_closedNbhd_sdiff']
      rw [show Λ \ closedNbhd incompat Λ γ₁ = Λ.filter (fun γ₂ => ¬ incompat γ₁ γ₂) by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, closedNbhd]; tauto, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ₂ _ => by
        by_cases h : incompat γ₁ γ₂
        · simp [h]
        · simp only [h, not_false_eq_true, ↓reduceIte, mul_comm]
    rw [hNumEq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    rw [← hphMul γ₂]; unfold polymerSusceptC; ring
  rw [hDeriv0.deriv, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun γ₂ hγ₂ => mul_nonneg (norm_nonneg _) (hu γ₂ hγ₂))] at hCauchy
  exact hCauchy

private lemma hasDerivAt_log_norm_complex {Z : ℝ → ℂ} {Z' : ℂ} {t : ℝ}
    (hD : HasDerivAt Z Z' t) (hNe : Z t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖Z s‖) (Z' / Z t).re t := by
  have hRe : HasDerivAt (fun s => (Z s).re) Z'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hD
  have hIm : HasDerivAt (fun s => (Z s).im) Z'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hD
  have hSq : HasDerivAt (fun s => Complex.normSq (Z s)) (2 * ((Z t).re * Z'.re + (Z t).im * Z'.im)) t := by
    have hEq : (fun s => Complex.normSq (Z s)) = fun s => (Z s).re ^ 2 + (Z s).im ^ 2 :=
      funext fun s => by rw [Complex.normSq_apply]; ring
    rw [hEq]
    exact ((hRe.pow 2).add (hIm.pow 2)).congr_deriv (by ring)
  have hNSqPos : 0 < Complex.normSq (Z t) := Complex.normSq_pos.mpr hNe
  have hLogSq : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (Complex.normSq (Z s)))
      (((Z t).re * Z'.re + (Z t).im * Z'.im) / Complex.normSq (Z t)) t := by
    exact ((hSq.log hNSqPos.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hEqLog : (fun s => Real.log ‖Z s‖) =ᶠ[nhds t] fun s => (1 / 2 : ℝ) * Real.log (Complex.normSq (Z s)) := by
    filter_upwards with s
    rw [Complex.norm_def, Real.log_sqrt (Complex.normSq_nonneg _)]; ring
  refine (hLogSq.congr_of_eventuallyEq hEqLog).congr_deriv ?_
  rw [Complex.div_re, Complex.normSq_apply]
  have h1 : (Z t).re * (Z t).re + (Z t).im * (Z t).im = Complex.normSq (Z t) := (Complex.normSq_apply _).symm
  rw [h1]; ring

/-- **Abstract Complex Even Log-Norm Upper Bound:**
For any `C²` complex activity family `z : ℝ → P → ℂ` on `[-1, 1]` satisfying conjugate symmetry
`z (-t) γ = star (z t γ)`, bounds `‖z t γ‖ ≤ u γ`, `‖z' t γ‖ ≤ √(u γ * v γ)`, `‖z'' t γ‖ ≤ v γ`,
and `KoteckyPreissCond` for `2 * u` with weights `a`:
`Real.log ‖polymerZ incompat (z 1) Λ‖ - Real.log ‖polymerZ incompat (z 0) Λ‖ ≤ ∑ γ ∈ Λ, Real.exp (a γ) * v γ`. -/
theorem even_log_norm_polymerZ_upper_bound
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {Λ : Finset P} {u v a : P → ℝ} {z z' z'' : ℝ → P → ℂ}
    (hu : ∀ γ ∈ Λ, 0 ≤ u γ) (hv : ∀ γ ∈ Λ, 0 ≤ v γ)
    (hKP2 : KoteckyPreissCond incompat (fun γ => ((2 * u γ : ℝ) : ℂ)) a Λ)
    (hConj : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, z (-t) γ = star (z t γ))
    (hz1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, HasDerivAt (fun s => z s γ) (z' t γ) t)
    (hz2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, HasDerivAt (fun s => z' s γ) (z'' t γ) t)
    (hb0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, ‖z t γ‖ ≤ u γ)
    (hb1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, ‖z' t γ‖ ≤ Real.sqrt (u γ * v γ))
    (hb2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, ‖z'' t γ‖ ≤ v γ) :
    Real.log ‖polymerZ incompat (z 1) Λ‖ - Real.log ‖polymerZ incompat (z 0) Λ‖ ≤
      ∑ γ ∈ Λ, Real.exp (a γ) * v γ := by
  let K : ℝ := 2 * ∑ γ ∈ Λ, Real.exp (a γ) * v γ
  let L : ℝ → ℝ := fun t => Real.log ‖polymerZ incompat (z t) Λ‖
  let Q : ℝ → ℂ := fun t => ∑ γ ∈ Λ, z' t γ *
    (polymerZ incompat (z t) (Λ \ closedNbhd incompat Λ γ) / polymerZ incompat (z t) Λ)
  let Q' : ℝ → ℂ := fun t =>
    (∑ γ ∈ Λ, z'' t γ * (polymerZ incompat (z t) (Λ \ closedNbhd incompat Λ γ) / polymerZ incompat (z t) Λ)) +
    (∑ γ₁ ∈ Λ, z' t γ₁ * ∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ₁ γ₂ * z' t γ₂)
  have hKPt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, KoteckyPreissCond incompat (z t) a Λ := fun t ht =>
    ⟨hKP2.1, fun γ hγ => (Finset.sum_le_sum fun γ' hγ' => by
      have hγ'Λ := closedNbhd_subset Λ γ hγ'
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [Complex.norm_real, Real.norm_of_nonneg (by have := hu γ' hγ'Λ; linarith)]
      have := hb0 t ht γ' hγ'Λ; have := hu γ' hγ'Λ; linarith).trans (hKP2.2 γ hγ)⟩
  have hZne : ∀ t ∈ Set.Icc (-1 : ℝ) 1, polymerZ incompat (z t) Λ ≠ 0 := fun t ht =>
    (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPt t ht) Λ Finset.Subset.rfl).1
  have hDL : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt L (Q t).re t := fun t ht => by
    have hZ := hasDerivAt_polymerZ_real hRefl hSymm Λ z z' t (hz1 t ht)
    refine (hasDerivAt_log_norm_complex hZ (hZne t ht)).congr_deriv ?_
    congr 1; dsimp only [Q]; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun γ _ => by ring
  have hDQ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt Q (Q' t) t := fun t ht => by
    have hSum : HasDerivAt Q
        (∑ γ ∈ Λ, (z'' t γ * (polymerZ incompat (z t) (Λ \ closedNbhd incompat Λ γ) / polymerZ incompat (z t) Λ) +
          z' t γ * ∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ γ₂ * z' t γ₂)) t :=
      HasDerivAt.fun_sum fun γ hγ =>
        (hz2 t ht γ hγ).mul (hasDerivAt_polymerZ_ratio_real hRefl hSymm Λ z z' t γ (hz1 t ht) (hZne t ht))
    exact hSum.congr_deriv Finset.sum_add_distrib
  have hDL' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (fun s => (Q s).re) (Q' t).re t := fun t ht =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hDQ t ht)
  have hQ'Le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(Q' t).re| ≤ K := fun t ht => by
    have hReNorm : |(Q' t).re| ≤ ‖Q' t‖ := Complex.abs_re_le_norm _
    have hT1 : ‖∑ γ ∈ Λ, z'' t γ * (polymerZ incompat (z t) (Λ \ closedNbhd incompat Λ γ) / polymerZ incompat (z t) Λ)‖ ≤
        ∑ γ ∈ Λ, Real.exp (a γ) * v γ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
      rw [norm_mul, mul_comm (Real.exp (a γ))]
      have hRat := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPt t ht) Λ Finset.Subset.rfl).2.2 γ hγ
      exact mul_le_mul (hb2 t ht γ hγ) hRat (norm_nonneg _) (hv γ hγ)
    have hT2 : ‖∑ γ₁ ∈ Λ, z' t γ₁ * ∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ₁ γ₂ * z' t γ₂‖ ≤
        ∑ γ ∈ Λ, Real.exp (a γ) * v γ := by
      have hAMGM : ∀ γ₁ ∈ Λ, ∀ γ₂ ∈ Λ,
          ‖z' t γ₁‖ * ‖z' t γ₂‖ ≤ (1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁) := fun γ₁ h₁ γ₂ h₂ => by
        have hp1 : 0 ≤ v γ₁ * u γ₂ := mul_nonneg (hv γ₁ h₁) (hu γ₂ h₂)
        have hp2 : 0 ≤ v γ₂ * u γ₁ := mul_nonneg (hv γ₂ h₂) (hu γ₁ h₁)
        have hProd : Real.sqrt (u γ₁ * v γ₁) * Real.sqrt (u γ₂ * v γ₂) =
            Real.sqrt (v γ₁ * u γ₂) * Real.sqrt (v γ₂ * u γ₁) := by
          rw [← Real.sqrt_mul (mul_nonneg (hu γ₁ h₁) (hv γ₁ h₁)), ← Real.sqrt_mul hp1]; congr 1; ring
        have hMul := mul_le_mul (hb1 t ht γ₁ h₁) (hb1 t ht γ₂ h₂) (norm_nonneg _) (Real.sqrt_nonneg _)
        rw [hProd] at hMul
        nlinarith [sq_nonneg (Real.sqrt (v γ₁ * u γ₂) - Real.sqrt (v γ₂ * u γ₁)), Real.sq_sqrt hp1, Real.sq_sqrt hp2]
      calc ‖∑ γ₁ ∈ Λ, z' t γ₁ * ∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ₁ γ₂ * z' t γ₂‖
          = ‖∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, polymerSusceptC incompat (z t) Λ γ₁ γ₂ * (z' t γ₁ * z' t γ₂)‖ := by
              congr 1; refine Finset.sum_congr rfl fun γ₁ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₂ _ => by ring
        _ ≤ ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * (‖z' t γ₁‖ * ‖z' t γ₂‖) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₁ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ₂ _ => by rw [norm_mul, norm_mul]))
        _ ≤ ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * ((1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁)) :=
              Finset.sum_le_sum fun γ₁ h₁ => Finset.sum_le_sum fun γ₂ h₂ =>
                mul_le_mul_of_nonneg_left (hAMGM γ₁ h₁ γ₂ h₂) (norm_nonneg _)
        _ = ∑ γ₁ ∈ Λ, v γ₁ * ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * u γ₂ := by
              have hS1 : (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ *
                    ((1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁))) =
                  (1 / 2 : ℝ) * (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * (v γ₁ * u γ₂)) +
                  (1 / 2 : ℝ) * (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * (v γ₂ * u γ₁)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun γ₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun γ₂ _ => by ring
              have hSwap2 : (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * (v γ₂ * u γ₁)) =
                  ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, ‖polymerSusceptC incompat (z t) Λ γ₁ γ₂‖ * (v γ₁ * u γ₂) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => by
                  rw [polymerSusceptC_symm hSymm]
              rw [hS1, hSwap2, ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul]
              refine Finset.sum_congr rfl fun γ₁ _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₂ _ => by ring
        _ ≤ ∑ γ₁ ∈ Λ, v γ₁ * Real.exp (a γ₁) :=
              Finset.sum_le_sum fun γ₁ h₁ => mul_le_mul_of_nonneg_left
                (sum_norm_polymerSusceptC_mul_le hRefl hSymm hu (hb0 t ht) hKP2 h₁) (hv γ₁ h₁)
        _ = ∑ γ₁ ∈ Λ, Real.exp (a γ₁) * v γ₁ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    exact hReNorm.trans ((norm_add_le _ _).trans (by dsimp only [K]; linarith))
  -- Conjugate symmetry gives `L(-t) = L(t)` on `[-1, 1]`.
  have hEvenL : ∀ t ∈ Set.Icc (-1 : ℝ) 1, L (-t) = L t := fun t ht => by
    have hZConj : polymerZ incompat (z (-t)) Λ = star (polymerZ incompat (z t) Λ) := by
      unfold polymerZ; rw [star_sum]; refine Finset.sum_congr rfl fun Γ hΓ => ?_
      rw [star_prod]; refine Finset.prod_congr rfl fun γ hγ =>
        hConj t ht γ (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)
    dsimp only [L]; rw [hZConj, norm_star]
  -- Apply `monotoneOn_of_deriv_nonneg` twice to `h(t) = (K / 2) t² - (½ (L t + L (-t)) - L 0)` on `[0, 1]`.
  let h : ℝ → ℝ := fun t => (K / 2) * t ^ 2 - ((1 / 2 : ℝ) * (L t + L (-t)) - L 0)
  let h' : ℝ → ℝ := fun t => K * t - (1 / 2 : ℝ) * ((Q t).re - (Q (-t)).re)
  let h'' : ℝ → ℝ := fun t => K - (1 / 2 : ℝ) * ((Q' t).re + (Q' (-t)).re)
  have hDh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht => by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hNeg : HasDerivAt (fun s => L (-s)) (-(Q (-t)).re) t := by
      simpa [Function.comp_def] using (hDL (-t) ht2).comp t (hasDerivAt_neg t)
    have hPow : HasDerivAt (fun s => (K / 2) * s ^ 2) (K * t) t := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (K / 2)).congr_deriv (by ring)
    exact (hPow.fun_sub ((((hDL t ht1).fun_add hNeg).const_mul (1 / 2 : ℝ)).sub_const (L 0))).congr_deriv
      (by dsimp only [h']; ring)
  have hDh' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht => by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hNeg : HasDerivAt (fun s => (Q (-s)).re) (-(Q' (-t)).re) t := by
      simpa [Function.comp_def] using (hDL' (-t) ht2).comp t (hasDerivAt_neg t)
    have hLin : HasDerivAt (fun s => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
    exact (hLin.fun_sub (((hDL' t ht1).fun_sub hNeg).const_mul (1 / 2 : ℝ))).congr_deriv
      (by dsimp only [h'']; ring)
  have hh'_mono : MonotoneOn h' (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hDh' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDh' t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hDh' t ht0).deriv]; dsimp only [h'']
    have hb1' := (abs_le.mp (hQ'Le t ⟨by linarith [ht0.1], ht0.2⟩)).2
    have hb2' := (abs_le.mp (hQ'Le (-t) ⟨by linarith [ht0.2], by linarith [ht0.1]⟩)).2
    linarith
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hDh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDh t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hDh t ht0).deriv]
    have h0 : h' 0 = 0 := by simp [h']
    exact h0 ▸ hh'_mono ⟨le_rfl, zero_le_one⟩ ht0 ht0.1
  have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h, neg_zero, zero_pow two_ne_zero, mul_zero, zero_sub, one_pow, mul_one] at h01
  have hL1 := hEvenL 1 ⟨by norm_num, le_rfl⟩
  rw [hL1] at h01
  dsimp only [K, L] at h01; linarith

end ComplexPolymerHessian

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
