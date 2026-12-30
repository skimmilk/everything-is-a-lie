/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerLogTelescoping
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Abstract Kotecký–Preiss Log-Hessian Bound via Cauchy's Derivative Estimate

Establishes a general, Ursell-free second-derivative lower bound for the even-symmetrized log
partition function of any finite polymer system `(P, incompat, Λ)` under the Kotecký–Preiss
convergence criterion (`KoteckyPreissCond`) at double activity `2 * u`:

1. `hasDerivAt_polymerZ_curve` & `hasDerivAt_polymerZR_curve`: exact multilinear differentiation
   of `polymerZ` / `polymerZR` along any differentiable activity curve `t ↦ z t`.
2. `polymerSuscept`: explicit symmetric 2-point susceptibility `χ(w, Λ, γ₁, γ₂) = χ(w, Λ, γ₂, γ₁)`.
3. `sum_abs_polymerSuscept_mul_le`: Cauchy's derivative bound (`Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`)
   on the holomorphic perturbation `ζ ↦ w γ + ζ s(γ) u γ` (`|ζ| ≤ 1`) yields
   `∑ γ₂ ∈ Λ, |χ(w, Λ, γ₁, γ₂)| * u γ₂ ≤ Real.exp (a γ₁)`.
4. `even_log_polymerZR_lower_bound`: for any `C²` real activity family `t ↦ w t` on `[-1, 1]` with
   `|w t γ| ≤ u γ`, `|w' t γ| ≤ √(u γ * v γ)`, and `|w'' t γ| ≤ v γ`,
   `-(∑ γ ∈ Λ, Real.exp (a γ) * v γ) ≤ (1 / 2) * (log Z(w 1) + log Z(w (-1))) - log Z(w 0)`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

section PolymerDerivatives

variable {P : Type*} [DecidableEq P] {incompat : P → P → Prop} [DecidableRel incompat]

/-- Exact multilinear derivative of `polymerZ incompat (z t) B` over any normed field `𝕜`
specialized here to `ℂ` (`z : ℂ → P → ℂ`). -/
lemma hasDerivAt_polymerZ_complex
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (B : Finset P) (z z' : ℂ → P → ℂ) (ζ : ℂ)
    (hz : ∀ γ ∈ B, HasDerivAt (fun s => z s γ) (z' ζ γ) ζ) :
    HasDerivAt (fun s => polymerZ incompat (z s) B)
      (∑ γ ∈ B, z' ζ γ * polymerZ incompat (z ζ) (B \ closedNbhd incompat B γ)) ζ := by
  classical
  have hSum : HasDerivAt (fun s => ∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, z s γ)
      (∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∑ γ ∈ Γ, z' ζ γ * ∏ γ' ∈ Γ.erase γ, z ζ γ') ζ := by
    refine HasDerivAt.fun_sum fun Γ hΓ => ?_
    have hSub : Γ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    have hP := HasDerivAt.fun_finsetProd (u := Γ) (f := fun γ s => z s γ) (f' := fun γ => z' ζ γ)
      fun γ hγ => hz γ (hSub hγ)
    refine hP.congr_deriv ?_
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [smul_eq_mul, mul_comm]
  refine hSum.congr_deriv ?_
  let C := B.powerset.filter (IsCompatible incompat)
  have hSwap : (∑ Γ ∈ C, ∑ γ ∈ Γ, z' ζ γ * ∏ γ' ∈ Γ.erase γ, z ζ γ') =
      ∑ γ ∈ B, ∑ Γ ∈ C.filter (fun Γ => γ ∈ Γ), z' ζ γ * ∏ γ' ∈ Γ.erase γ, z ζ γ' := by
    have h1 : ∀ Γ ∈ C, (∑ γ ∈ Γ, z' ζ γ * ∏ γ' ∈ Γ.erase γ, z ζ γ') =
        ∑ γ ∈ B, if γ ∈ Γ then z' ζ γ * ∏ γ' ∈ Γ.erase γ, z ζ γ' else 0 := fun Γ hΓ => by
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

/-- Exact multilinear derivative of the real polymer partition function `polymerZR incompat (w t) B`. -/
lemma hasDerivAt_polymerZR_real
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (B : Finset P) (w w' : ℝ → P → ℝ) (t : ℝ)
    (hw : ∀ γ ∈ B, HasDerivAt (fun s => w s γ) (w' t γ) t) :
    HasDerivAt (fun s => polymerZR incompat (w s) B)
      (∑ γ ∈ B, w' t γ * polymerZR incompat (w t) (B \ closedNbhd incompat B γ)) t := by
  classical
  have hSum : HasDerivAt (fun s => ∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∏ γ ∈ Γ, w s γ)
      (∑ Γ ∈ B.powerset.filter (IsCompatible incompat), ∑ γ ∈ Γ, w' t γ * ∏ γ' ∈ Γ.erase γ, w t γ') t := by
    refine HasDerivAt.fun_sum fun Γ hΓ => ?_
    have hSub : Γ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    have hP := HasDerivAt.fun_finsetProd (u := Γ) (f := fun γ s => w s γ) (f' := fun γ => w' t γ)
      fun γ hγ => hw γ (hSub hγ)
    refine hP.congr_deriv ?_
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [smul_eq_mul, mul_comm]
  refine hSum.congr_deriv ?_
  let C := B.powerset.filter (IsCompatible incompat)
  have hSwap : (∑ Γ ∈ C, ∑ γ ∈ Γ, w' t γ * ∏ γ' ∈ Γ.erase γ, w t γ') =
      ∑ γ ∈ B, ∑ Γ ∈ C.filter (fun Γ => γ ∈ Γ), w' t γ * ∏ γ' ∈ Γ.erase γ, w t γ' := by
    have h1 : ∀ Γ ∈ C, (∑ γ ∈ Γ, w' t γ * ∏ γ' ∈ Γ.erase γ, w t γ') =
        ∑ γ ∈ B, if γ ∈ Γ then w' t γ * ∏ γ' ∈ Γ.erase γ, w t γ' else 0 := fun Γ hΓ => by
      have hSub : Γ ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSub]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => (Finset.sum_filter (fun Γ => γ ∈ Γ) _).symm
  rw [hSwap]; refine Finset.sum_congr rfl fun γ hγ => ?_
  rw [← Finset.mul_sum]; congr 1
  unfold polymerZR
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

/-- Symmetric 2-point susceptibility `χ(w, Λ, γ₁, γ₂) = ∂(Z(Λ \ N(γ₁)) / Z(Λ)) / ∂w(γ₂)`. -/
def polymerSuscept (incompat : P → P → Prop) [DecidableRel incompat]
    (w : P → ℝ) (Λ : Finset P) (γ₁ γ₂ : P) : ℝ :=
  ((if incompat γ₁ γ₂ then 0 else polymerZR incompat w (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) *
      polymerZR incompat w Λ -
    polymerZR incompat w (Λ \ closedNbhd incompat Λ γ₁) *
      polymerZR incompat w (Λ \ closedNbhd incompat Λ γ₂)) /
    (polymerZR incompat w Λ) ^ 2

lemma polymerSuscept_symm (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (w : P → ℝ) (Λ : Finset P) (γ₁ γ₂ : P) :
    polymerSuscept incompat w Λ γ₁ γ₂ = polymerSuscept incompat w Λ γ₂ γ₁ := by
  unfold polymerSuscept
  have hIff : incompat γ₁ γ₂ ↔ incompat γ₂ γ₁ := ⟨hSymm γ₁ γ₂, hSymm γ₂ γ₁⟩
  simp only [hIff, Finset.union_comm (closedNbhd incompat Λ γ₁) (closedNbhd incompat Λ γ₂)]
  ring

private lemma sdiff_closedNbhd_sdiff (Λ : Finset P) (γ₁ γ₂ : P) :
    (Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂ =
      Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union, closedNbhd, Finset.mem_filter]; tauto

lemma hasDerivAt_polymerZR_ratio
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    (Λ : Finset P) (w w' : ℝ → P → ℝ) (t : ℝ) (γ₁ : P)
    (hw : ∀ γ ∈ Λ, HasDerivAt (fun s => w s γ) (w' t γ) t)
    (hZne : polymerZR incompat (w t) Λ ≠ 0) :
    HasDerivAt (fun s => polymerZR incompat (w s) (Λ \ closedNbhd incompat Λ γ₁) / polymerZR incompat (w s) Λ)
      (∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * w' t γ₂) t := by
  have hNum := hasDerivAt_polymerZR_real hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) w w' t
    fun γ hγ => hw γ (Finset.sdiff_subset hγ)
  have hDen := hasDerivAt_polymerZR_real hRefl hSymm Λ w w' t hw
  refine (hNum.div hDen hZne).congr_deriv ?_
  have hNumEq : (∑ γ₂ ∈ Λ \ closedNbhd incompat Λ γ₁, w' t γ₂ *
        polymerZR incompat (w t) ((Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂)) =
      ∑ γ₂ ∈ Λ, (if incompat γ₁ γ₂ then 0 else polymerZR incompat (w t) (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) *
        w' t γ₂ := by
    simp_rw [sdiff_closedNbhd_sdiff]
    rw [show Λ \ closedNbhd incompat Λ γ₁ = Λ.filter (fun γ₂ => ¬ incompat γ₁ γ₂) by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, closedNbhd]; tauto, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    by_cases h : incompat γ₁ γ₂
    · simp [h]
    · simp only [h, not_false_eq_true, ↓reduceIte, mul_comm]
  rw [hNumEq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun γ₂ _ => ?_
  unfold polymerSuscept; ring

/-- **Cauchy-Estimate Susceptibility Sum Bound:**
Under `KoteckyPreissCond` for `2 * u` with weights `a` and `|w γ| ≤ u γ`, for every `γ₁ ∈ Λ`,
`∑ γ₂ ∈ Λ, |polymerSuscept incompat w Λ γ₁ γ₂| * u γ₂ ≤ Real.exp (a γ₁)`. -/
theorem sum_abs_polymerSuscept_mul_le
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {Λ : Finset P} {w u a : P → ℝ}
    (hu : ∀ γ ∈ Λ, 0 ≤ u γ) (hwu : ∀ γ ∈ Λ, |w γ| ≤ u γ)
    (hKP2 : KoteckyPreissCond incompat (fun γ => ((2 * u γ : ℝ) : ℂ)) a Λ)
    {γ₁ : P} (hγ₁ : γ₁ ∈ Λ) :
    ∑ γ₂ ∈ Λ, |polymerSuscept incompat w Λ γ₁ γ₂| * u γ₂ ≤ Real.exp (a γ₁) := by
  let sgn : P → ℝ := fun γ₂ => if 0 ≤ polymerSuscept incompat w Λ γ₁ γ₂ then 1 else -1
  have hsgnAbs : ∀ γ₂, |sgn γ₂| = 1 := fun γ₂ => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgnMul : ∀ γ₂, polymerSuscept incompat w Λ γ₁ γ₂ * (sgn γ₂ * u γ₂) =
      |polymerSuscept incompat w Λ γ₁ γ₂| * u γ₂ := fun γ₂ => by
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let zC : ℂ → P → ℂ := fun ζ γ => (w γ : ℂ) + ζ * ((sgn γ * u γ : ℝ) : ℂ)
  let f : ℂ → ℂ := fun ζ => polymerZ incompat (zC ζ) (Λ \ closedNbhd incompat Λ γ₁) / polymerZ incompat (zC ζ) Λ
  have hKPζ : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → KoteckyPreissCond incompat (zC ζ) a Λ := fun ζ hζ => by
    refine ⟨hKP2.1, fun γ hγ => (Finset.sum_le_sum fun γ' hγ' => ?_).trans (hKP2.2 γ hγ)⟩
    have hγ'Λ : γ' ∈ Λ := closedNbhd_subset Λ γ hγ'
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hNorm : ‖zC ζ γ'‖ ≤ 2 * u γ' := by
      calc ‖zC ζ γ'‖ ≤ ‖(w γ' : ℂ)‖ + ‖ζ * ((sgn γ' * u γ' : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |w γ'| + ‖ζ‖ * (|sgn γ'| * |u γ'|) := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        _ ≤ u γ' + 1 * (1 * u γ') := by
            rw [hsgnAbs γ', abs_of_nonneg (hu γ' hγ'Λ)]
            have := hu γ' hγ'Λ; have := hwu γ' hγ'Λ; nlinarith
        _ = 2 * u γ' := by ring
    rwa [Complex.norm_real, Real.norm_of_nonneg (by have := hu γ' hγ'Λ; linarith)]
  have hDiffOn : DifferentiableOn ℂ f (Metric.closedBall 0 1) := fun ζ hζ => by
    have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hZne : polymerZ incompat (zC ζ) Λ ≠ 0 :=
      (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ ζ hζ1) Λ Finset.Subset.rfl).1
    have hDz : ∀ γ : P, HasDerivAt (fun s => zC s γ) ((sgn γ * u γ : ℝ) : ℂ) ζ := fun γ => by
      simpa [zC] using (hasDerivAt_const ζ (w γ : ℂ)).fun_add ((hasDerivAt_id ζ).mul_const ((sgn γ * u γ : ℝ) : ℂ))
    have hD1 := hasDerivAt_polymerZ_complex hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) zC
      (fun _ γ => ((sgn γ * u γ : ℝ) : ℂ)) ζ fun γ _ => hDz γ
    have hD2 := hasDerivAt_polymerZ_complex hRefl hSymm Λ zC
      (fun _ γ => ((sgn γ * u γ : ℝ) : ℂ)) ζ fun γ _ => hDz γ
    exact (hD1.div hD2 hZne).differentiableAt.differentiableWithinAt
  have hDiffCont : DiffContOnCl ℂ f (Metric.ball 0 1) := by
    refine ⟨hDiffOn.mono Metric.ball_subset_closedBall, ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]; exact hDiffOn.continuousOn
  have hSphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, ‖f ζ‖ ≤ Real.exp (a γ₁) := fun ζ hζ => by
    have hζ1 : ‖ζ‖ ≤ 1 := by simp only [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    exact (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ ζ hζ1) Λ Finset.Subset.rfl).2.2 γ₁ hγ₁
  have hCauchy : ‖deriv f 0‖ ≤ Real.exp (a γ₁) := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hDiffCont hSphere
  -- Compute `deriv f 0 = ((∑ γ₂ ∈ Λ, |χ(w, Λ, γ₁, γ₂)| * u γ₂ : ℝ) : ℂ)`.
  have hDeriv0 : HasDerivAt f ((∑ γ₂ ∈ Λ, |polymerSuscept incompat w Λ γ₁ γ₂| * u γ₂ : ℝ) : ℂ) 0 := by
    have hZ0ne : polymerZ incompat (zC 0) Λ ≠ 0 :=
      (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPζ 0 (by simp)) Λ Finset.Subset.rfl).1
    have hDz0 : ∀ γ : P, HasDerivAt (fun s => zC s γ) ((sgn γ * u γ : ℝ) : ℂ) 0 := fun γ => by
      simpa [zC] using (hasDerivAt_const (0 : ℂ) (w γ : ℂ)).fun_add ((hasDerivAt_id (0 : ℂ)).mul_const ((sgn γ * u γ : ℝ) : ℂ))
    have hD1 := hasDerivAt_polymerZ_complex hRefl hSymm (Λ \ closedNbhd incompat Λ γ₁) zC
      (fun _ γ => ((sgn γ * u γ : ℝ) : ℂ)) 0 fun γ _ => hDz0 γ
    have hD2 := hasDerivAt_polymerZ_complex hRefl hSymm Λ zC
      (fun _ γ => ((sgn γ * u γ : ℝ) : ℂ)) 0 fun γ _ => hDz0 γ
    refine (hD1.div hD2 hZ0ne).congr_deriv ?_
    have hz0 : zC 0 = fun γ => (w γ : ℂ) := funext fun γ => by simp [zC]
    simp_rw [hz0, ← polymerZR_ofReal]
    have hNumEq : (∑ γ₂ ∈ Λ \ closedNbhd incompat Λ γ₁, ((sgn γ₂ * u γ₂ : ℝ) : ℂ) *
          (polymerZR incompat w ((Λ \ closedNbhd incompat Λ γ₁) \ closedNbhd incompat (Λ \ closedNbhd incompat Λ γ₁) γ₂) : ℂ)) =
        ∑ γ₂ ∈ Λ, ((if incompat γ₁ γ₂ then 0 else polymerZR incompat w (Λ \ (closedNbhd incompat Λ γ₁ ∪ closedNbhd incompat Λ γ₂))) : ℂ) *
          ((sgn γ₂ * u γ₂ : ℝ) : ℂ) := by
      simp_rw [sdiff_closedNbhd_sdiff]
      rw [show Λ \ closedNbhd incompat Λ γ₁ = Λ.filter (fun γ₂ => ¬ incompat γ₁ γ₂) by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_filter, closedNbhd]; tauto, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ₂ _ => ?_
      by_cases h : incompat γ₁ γ₂; (simp [h])
      simp only [h, not_false_eq_true, ↓reduceIte, mul_comm]
    rw [hNumEq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun γ₂ _ => ?_
    rw [← hsgnMul γ₂]; unfold polymerSuscept; by_cases h : incompat γ₁ γ₂
    · simp only [h, ↓reduceIte]; push_cast; ring
    · simp only [h, ↓reduceIte]; push_cast; ring
  rw [hDeriv0.deriv, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun γ₂ hγ₂ => mul_nonneg (abs_nonneg _) (hu γ₂ hγ₂))] at hCauchy
  exact hCauchy

/-- **Abstract Even Log-Partition-Function Lower Bound:**
For any `C²` real activity family `w : ℝ → P → ℝ` on `[-1, 1]` satisfying
`|w t γ| ≤ u γ`, `|w' t γ| ≤ √(u γ * v γ)`, `|w'' t γ| ≤ v γ`, and `KoteckyPreissCond` for `2 * u`
with weights `a`:
`-(∑ γ ∈ Λ, Real.exp (a γ) * v γ) ≤ (1 / 2) * (log Z(w 1) + log Z(w (-1))) - log Z(w 0)`. -/
theorem even_log_polymerZR_lower_bound
    (hRefl : ∀ γ, incompat γ γ) (hSymm : ∀ γ₁ γ₂, incompat γ₁ γ₂ → incompat γ₂ γ₁)
    {Λ : Finset P} {u v a : P → ℝ} {w w' w'' : ℝ → P → ℝ}
    (hu : ∀ γ ∈ Λ, 0 ≤ u γ) (hv : ∀ γ ∈ Λ, 0 ≤ v γ)
    (hKP2 : KoteckyPreissCond incompat (fun γ => ((2 * u γ : ℝ) : ℂ)) a Λ)
    (hw1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, HasDerivAt (fun s => w s γ) (w' t γ) t)
    (hw2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, HasDerivAt (fun s => w' s γ) (w'' t γ) t)
    (hb0 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, |w t γ| ≤ u γ)
    (hb1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, |w' t γ| ≤ Real.sqrt (u γ * v γ))
    (hb2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ γ ∈ Λ, |w'' t γ| ≤ v γ) :
    -(∑ γ ∈ Λ, Real.exp (a γ) * v γ) ≤
      (1 / 2 : ℝ) * (Real.log (polymerZR incompat (w 1) Λ) + Real.log (polymerZR incompat (w (-1)) Λ)) -
        Real.log (polymerZR incompat (w 0) Λ) := by
  let K : ℝ := 2 * ∑ γ ∈ Λ, Real.exp (a γ) * v γ
  let L : ℝ → ℝ := fun t => Real.log (polymerZR incompat (w t) Λ)
  let L' : ℝ → ℝ := fun t => ∑ γ ∈ Λ, w' t γ *
    (polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ)
  let L'' : ℝ → ℝ := fun t =>
    (∑ γ ∈ Λ, w'' t γ * (polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ)) +
    (∑ γ₁ ∈ Λ, w' t γ₁ * ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * w' t γ₂)
  have hKPt : ∀ t ∈ Set.Icc (-1 : ℝ) 1, KoteckyPreissCond incompat (fun γ => (w t γ : ℂ)) a Λ := fun t ht =>
    ⟨hKP2.1, fun γ hγ => (Finset.sum_le_sum fun γ' hγ' => by
      have hγ'Λ := closedNbhd_subset Λ γ hγ'
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by have := hu γ' hγ'Λ; linarith)]
      have := hb0 t ht γ' hγ'Λ; have := hu γ' hγ'Λ; linarith).trans (hKP2.2 γ hγ)⟩
  have hZpos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < polymerZR incompat (w t) Λ := fun t ht =>
    (polymerZR_pos_and_erase_bounds hRefl hSymm (hKPt t ht) Λ Finset.Subset.rfl).1
  have hDL : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt L (L' t) t := fun t ht => by
    have hZ := hasDerivAt_polymerZR_real hRefl hSymm Λ w w' t (hw1 t ht)
    refine (hZ.log (hZpos t ht).ne').congr_deriv ?_
    dsimp only [L']; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun γ _ => by ring
  have hDL' : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt L' (L'' t) t := fun t ht => by
    have hSum : HasDerivAt L'
        (∑ γ ∈ Λ, (w'' t γ * (polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ) +
          w' t γ * ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ γ₂ * w' t γ₂)) t :=
      HasDerivAt.fun_sum fun γ _ => (hw2 t ht γ ‹_›).mul (hasDerivAt_polymerZR_ratio hRefl hSymm Λ w w' t γ (hw1 t ht) (hZpos t ht).ne')
    exact hSum.congr_deriv (Finset.sum_add_distrib)
  have hL''Le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |L'' t| ≤ K := fun t ht => by
    have hTerm1 : |∑ γ ∈ Λ, w'' t γ * (polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ)| ≤
        ∑ γ ∈ Λ, Real.exp (a γ) * v γ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
      rw [abs_mul, mul_comm (Real.exp (a γ))]
      have hRat : |polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ| ≤ Real.exp (a γ) := by
        have hC := (polymerZ_ne_zero_and_ratio_bound hRefl hSymm (hKPt t ht) Λ Finset.Subset.rfl).2.2 γ hγ
        rwa [← polymerZR_ofReal, ← polymerZR_ofReal, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] at hC
      exact mul_le_mul (hb2 t ht γ hγ) hRat (abs_nonneg _) (hv γ hγ)
    have hTerm2 : |∑ γ₁ ∈ Λ, w' t γ₁ * ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * w' t γ₂| ≤
        ∑ γ ∈ Λ, Real.exp (a γ) * v γ := by
      have hAMGM : ∀ γ₁ ∈ Λ, ∀ γ₂ ∈ Λ,
          |w' t γ₁| * |w' t γ₂| ≤ (1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁) := fun γ₁ h₁ γ₂ h₂ => by
        have h1 := hb1 t ht γ₁ h₁; have h2 := hb1 t ht γ₂ h₂
        have hp1 : 0 ≤ v γ₁ * u γ₂ := mul_nonneg (hv γ₁ h₁) (hu γ₂ h₂)
        have hp2 : 0 ≤ v γ₂ * u γ₁ := mul_nonneg (hv γ₂ h₂) (hu γ₁ h₁)
        have hSq : 0 ≤ (Real.sqrt (v γ₁ * u γ₂) - Real.sqrt (v γ₂ * u γ₁)) ^ 2 := sq_nonneg _
        have hProd : Real.sqrt (u γ₁ * v γ₁) * Real.sqrt (u γ₂ * v γ₂) =
            Real.sqrt (v γ₁ * u γ₂) * Real.sqrt (v γ₂ * u γ₁) := by
          rw [← Real.sqrt_mul (mul_nonneg (hu γ₁ h₁) (hv γ₁ h₁)), ← Real.sqrt_mul hp1]; congr 1; ring
        have hMul := mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        rw [hProd] at hMul; nlinarith [Real.sq_sqrt hp1, Real.sq_sqrt hp2]
      calc |∑ γ₁ ∈ Λ, w' t γ₁ * ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * w' t γ₂|
          = |∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * (w' t γ₁ * w' t γ₂)| := by
              congr 1; refine Finset.sum_congr rfl fun γ₁ _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₂ _ => by ring
        _ ≤ ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * (|w' t γ₁| * |w' t γ₂|) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ₁ _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ₂ _ => by rw [abs_mul, abs_mul]))
        _ ≤ ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * ((1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁)) :=
              Finset.sum_le_sum fun γ₁ h₁ => Finset.sum_le_sum fun γ₂ h₂ =>
                mul_le_mul_of_nonneg_left (hAMGM γ₁ h₁ γ₂ h₂) (abs_nonneg _)
        _ = ∑ γ₁ ∈ Λ, v γ₁ * ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * u γ₂ := by
              have hS1 : (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * ((1 / 2 : ℝ) * (v γ₁ * u γ₂ + v γ₂ * u γ₁))) =
                  (1 / 2 : ℝ) * (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * (v γ₁ * u γ₂)) +
                  (1 / 2 : ℝ) * (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * (v γ₂ * u γ₁)) := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun γ₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun γ₂ _ => by ring
              have hSwap2 : (∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * (v γ₂ * u γ₁)) =
                  ∑ γ₁ ∈ Λ, ∑ γ₂ ∈ Λ, |polymerSuscept incompat (w t) Λ γ₁ γ₂| * (v γ₁ * u γ₂) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun γ₁ _ => Finset.sum_congr rfl fun γ₂ _ => by
                  rw [polymerSuscept_symm hSymm]
              rw [hS1, hSwap2, ← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul]
              refine Finset.sum_congr rfl fun γ₁ _ => ?_; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ₂ _ => by ring
        _ ≤ ∑ γ₁ ∈ Λ, v γ₁ * Real.exp (a γ₁) :=
              Finset.sum_le_sum fun γ₁ h₁ => mul_le_mul_of_nonneg_left
                (sum_abs_polymerSuscept_mul_le hRefl hSymm hu (hb0 t ht) hKP2 h₁) (hv γ₁ h₁)
        _ = ∑ γ₁ ∈ Λ, Real.exp (a γ₁) * v γ₁ := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    dsimp only [L'', K]; linarith [abs_add_le (∑ γ ∈ Λ, w'' t γ * (polymerZR incompat (w t) (Λ \ closedNbhd incompat Λ γ) / polymerZR incompat (w t) Λ))
      (∑ γ₁ ∈ Λ, w' t γ₁ * ∑ γ₂ ∈ Λ, polymerSuscept incompat (w t) Λ γ₁ γ₂ * w' t γ₂)]
  -- Apply `monotoneOn_of_deriv_nonneg` twice to `h(t) = ½ (L(t) + L(-t)) - L(0) + (K / 2) t²` on `[0, 1]`.
  let h : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (L t + L (-t)) - L 0 + (K / 2) * t ^ 2
  let h' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (L' t - L' (-t)) + K * t
  let h'' : ℝ → ℝ := fun t => (1 / 2 : ℝ) * (L'' t + L'' (-t)) + K
  have hDh : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht => by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hNeg : HasDerivAt (fun s => L (-s)) (-L' (-t)) t := by
      have h1 : HasDerivAt (L ∘ fun s : ℝ => -s) (L' (-t) * (-1)) t := (hDL (-t) ht2).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h1
    have hPow : HasDerivAt (fun s : ℝ => (K / 2) * s ^ 2) (K * t) t := by
      simpa [mul_assoc] using ((hasDerivAt_pow 2 t).const_mul (K / 2)).congr_deriv (by ring)
    exact ((((hDL t ht1).fun_add hNeg).const_mul (1 / 2 : ℝ)).sub_const (L 0)).fun_add hPow |>.congr_deriv (by dsimp only [h']; ring)
  have hDh' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht => by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have ht2 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hNeg : HasDerivAt (fun s => L' (-s)) (-L'' (-t)) t := by
      have h1 : HasDerivAt (L' ∘ fun s : ℝ => -s) (L'' (-t) * (-1)) t := (hDL' (-t) ht2).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h1
    have hLin : HasDerivAt (fun s : ℝ => K * s) K t := by simpa using (hasDerivAt_id t).const_mul K
    exact (((hDL' t ht1).fun_sub hNeg).const_mul (1 / 2 : ℝ)).fun_add hLin |>.congr_deriv (by dsimp only [h'']; ring)
  have hh'_mono : MonotoneOn h' (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hDh' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDh' t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hDh' t ht0).deriv]; dsimp only [h'']
    have h1 := neg_abs_le (L'' t); have h2 := neg_abs_le (L'' (-t))
    have hb1' := hL''Le t ⟨by linarith [ht0.1], ht0.2⟩
    have hb2' := hL''Le (-t) ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
    linarith
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun t ht => (hDh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hDh t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht => ?_
    have ht0 : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hDh t ht0).deriv]
    have h0 : h' 0 = 0 := by simp [h']
    exact h0 ▸ hh'_mono ⟨le_rfl, zero_le_one⟩ ht0 ht0.1
  have h01 := hh_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [h, neg_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_pow, mul_one] at h01
  dsimp only [K, L] at h01; linarith

end PolymerDerivatives

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
