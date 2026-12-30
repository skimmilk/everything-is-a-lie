/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.OneLoopEWTranslator.ModelClassParamsBridge
import EverythingIsALie.Occam.Runs.Unified360Occam.U1XFullMatrixOblique

/-!
# Joint `Obs 9` Lifting Primitives, Extended SM, and Full-Matrix `U(1)_X` `paramsOn`

Builds the joint 9-observable space
`Obs 9` (`![α₁(M_Z), α₂(M_Z), α₃(M_Z), ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ]`) and proves:

1. **Product-Lifting & Smooth Inversion Primitives:**
   - `paramsOn_liftToObs9_eq`: lifting any `Obs 6` forward map `f : Θ → Obs 6` with
     `paramsOn f D ≤ r` and a smooth coordinate projection onto an open neighborhood in `Obs r`
     by independent positive gauge couplings `(α₁, α₂, α₃) ∈ (0, ∞)³` yields exact
     `paramsOn = 3 + r` and `predictionsOn = 6 - r`.
   - `inv3_mem_nhds`: smooth coordinatewise inversion `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ (α₁, α₂, α₃)` on
     `(0, ∞)³` preserves neighborhoods.
   - `deltaTFullMatrix_surj_Ioo_eps`: intermediate-value surjectivity of
     `ε ↦ deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps` onto `(0, deltaTFullMatrix ... 0)`
     for `2 mZ0Sq < mPhiSq` and `0 < delta < sW`.
2. **Exact `Obs 9` `paramsOn` for `SM_3`, All 14 `OneLoopModelClass`es (`42` Scored SM Models),
   and All `8` Broken `U(1)_X` Models:**
   - `smObs9Map_paramsOn`: `paramsOn smObs9Map posCube3 = 3`, `predictionsOn = 6`, `volume = 0`.
   - `oneLoopModelClass_obs9_paramsOn`: `paramsOn = 3 + cls.exactParamsOn` across all 14 classes.
   - `u1XBrokenObs9Map_paramsOn`: `paramsOn = 6`, `predictionsOn = 3` for every `q_H : ℝ`.
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Joint `Obs 9` Coordinates, Product Lifting, and Smooth Inversion -/

/-- Open positive octant `(0, ∞)³` for gauge couplings `(α₁, α₂, α₃)` or inverse couplings. -/
def posCube3 : Set (Obs 3) := {a | ∀ i : Fin 3, 0 < a i}

lemma isOpen_posCube3 : IsOpen posCube3 := by
  have h : posCube3 = ({a : Obs 3 | 0 < a 0} ∩ ({a : Obs 3 | 0 < a 1} ∩ {a : Obs 3 | 0 < a 2})) := by
    ext a; simp only [posCube3, mem_ofPred_eq, mem_inter_iff]
    exact ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  rw [h]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 2)))

lemma posCube3_mem_nhds {a : Obs 3} (ha : a ∈ posCube3) : posCube3 ∈ 𝓝 a :=
  isOpen_posCube3.mem_nhds ha

/-- Concatenate `(α₁, α₂, α₃) : Obs 3` and `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ) : Obs 6` into `Obs 9`. -/
def joinObs36 (a : Obs 3) (y : Obs 6) : Obs 9 :=
  ![a 0, a 1, a 2, y 0, y 1, y 2, y 3, y 4, y 5]

/-- Product lift of an `Obs 6` electroweak/Higgs forward map onto `Obs 9` with independent
positive gauge couplings `(α₁, α₂, α₃)`. -/
def liftToObs9 {α : Type*} (f : α → Obs 6) (p : Obs 3 × α) : Obs 9 :=
  joinObs36 p.1 (f p.2)

/-- Split `Obs (3 + r)` into `Obs 3 × Obs r`. -/
def splitObs3r (r : ℕ) (z : Obs (3 + r)) : Obs 3 × Obs r :=
  (fun i : Fin 3 => z (Fin.castAdd r i), fun j : Fin r => z (Fin.natAdd 3 j))

/-- Join `Obs 3 × Obs r` into `Obs (3 + r)`. -/
def joinObs3r (r : ℕ) (a : Obs 3) (b : Obs r) : Obs (3 + r) :=
  fun k : Fin (3 + r) => if h : k.1 < 3 then a ⟨k.1, h⟩ else b ⟨k.1 - 3, by omega⟩

lemma continuous_splitObs3r (r : ℕ) : Continuous (splitObs3r r) :=
  (continuous_pi fun i => continuous_apply (Fin.castAdd r i)).prodMk
    (continuous_pi fun j => continuous_apply (Fin.natAdd 3 j))

lemma splitObs3r_joinObs3r (r : ℕ) (a : Obs 3) (b : Obs r) :
    splitObs3r r (joinObs3r r a b) = (a, b) := by
  ext i
  · simp [splitObs3r, joinObs3r]
  · simp [splitObs3r, joinObs3r]

/-- Product of neighborhoods in `Obs 3` and `Obs r` gives a neighborhood in `Obs (3 + r)`. -/
theorem prod_nhds_obs3r {r : ℕ} {S₁ : Set (Obs 3)} {S₂ : Set (Obs r)} {a₀ : Obs 3} {b₀ : Obs r}
    (h₁ : S₁ ∈ 𝓝 a₀) (h₂ : S₂ ∈ 𝓝 b₀) :
    {z : Obs (3 + r) | splitObs3r r z ∈ S₁ ×ˢ S₂} ∈ 𝓝 (joinObs3r r a₀ b₀) := by
  have hprod : S₁ ×ˢ S₂ ∈ 𝓝 (a₀, b₀) := by rw [nhds_prod_eq]; exact Filter.prod_mem_prod h₁ h₂
  have hpre := (continuous_splitObs3r r).continuousAt.preimage_mem_nhds
    (by rwa [splitObs3r_joinObs3r] : S₁ ×ˢ S₂ ∈ 𝓝 (splitObs3r r (joinObs3r r a₀ b₀)))
  exact hpre

/-- General product-lifting theorem onto `Obs 9`: if `f : Θ → Obs 6` has `paramsOn f D ≤ r` and
a differentiable projection `π : Obs 6 → Obs r` covers a neighborhood of `w`, then
`liftToObs9 f` on `posCube3 ×ˢ D` has exact `paramsOn = 3 + r` and `predictionsOn = 6 - r`. -/
theorem paramsOn_liftToObs9_eq {α : Type*} {r : ℕ} {f : α → Obs 6} {D : Set α}
    (hup6 : paramsOn f D ≤ r)
    {π : Obs 6 → Obs r} (hπ : Differentiable ℝ π)
    {w : Obs r} (hnhds : π '' (f '' D) ∈ 𝓝 w) :
    paramsOn (liftToObs9 f) (posCube3 ×ˢ D) = 3 + r ∧
    predictionsOn (liftToObs9 f) (posCube3 ×ˢ D) = 6 - r := by
  have hup9 : paramsOn (liftToObs9 f) (posCube3 ×ˢ D) ≤ 3 + r := by
    have hprod := paramDim_prod_le (posCube3 : Set (Obs 3)) (f '' D)
    have hsub : liftToObs9 f '' (posCube3 ×ˢ D) ⊆
        {y : Obs (3 + 6) |
          (fun i : Fin 3 => y (Fin.castAdd 6 i), fun j : Fin 6 => y (Fin.natAdd 3 j)) ∈
            posCube3 ×ˢ (f '' D)} := by
      rintro _ ⟨⟨a, θ⟩, ⟨ha, hθ⟩, rfl⟩
      refine ⟨?_, ⟨θ, hθ, ?_⟩⟩
      · convert ha using 1; funext i; fin_cases i <;> rfl
      · funext j; fin_cases j <;> rfl
    have hdim3 : paramDim (posCube3 : Set (Obs 3)) ≤ 3 := paramDim_le _
    exact (paramDim_mono hsub).trans (hprod.trans (Nat.add_le_add hdim3 hup6))
  let proj9 : Obs 9 → Obs (3 + r) := fun y =>
    joinObs3r r ![y 0, y 1, y 2] (π ![y 3, y 4, y 5, y 6, y 7, y 8])
  have hproj9 : Differentiable ℝ proj9 := by
    have h6 : Differentiable ℝ (fun y : Obs 9 => (![y 3, y 4, y 5, y 6, y 7, y 8] : Obs 6)) := by
      rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
    rw [differentiable_pi]; intro k
    unfold proj9 joinObs3r
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte]
      have hk3 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
      rcases hk3 with h | h | h
      · rw [show (⟨k.1, hk⟩ : Fin 3) = 0 from Fin.ext h]; exact differentiable_apply 0
      · rw [show (⟨k.1, hk⟩ : Fin 3) = 1 from Fin.ext h]; exact differentiable_apply 1
      · rw [show (⟨k.1, hk⟩ : Fin 3) = 2 from Fin.ext h]; exact differentiable_apply 2
    · simp only [hk, ↓reduceDIte]
      exact (differentiable_apply _).comp (hπ.comp h6)
  have hpos1 : (![1, 1, 1] : Obs 3) ∈ posCube3 := fun i => by fin_cases i <;> norm_num
  have hW : {z : Obs (3 + r) | splitObs3r r z ∈ posCube3 ×ˢ (π '' (f '' D))} ∈
      𝓝 (joinObs3r r ![1, 1, 1] w) :=
    prod_nhds_obs3r (posCube3_mem_nhds hpos1) hnhds
  have hsubW : {z : Obs (3 + r) | splitObs3r r z ∈ posCube3 ×ˢ (π '' (f '' D))} ⊆
      proj9 '' (liftToObs9 f '' (posCube3 ×ˢ D)) := by
    intro z ⟨hz1, _, ⟨θ, hθ, rfl⟩, hz2⟩
    refine ⟨liftToObs9 f ((splitObs3r r z).1, θ), ⟨((splitObs3r r z).1, θ), ⟨hz1, hθ⟩, rfl⟩, ?_⟩
    funext k
    unfold proj9 joinObs3r liftToObs9 joinObs36
    by_cases hk : k.1 < 3
    · simp only [hk, ↓reduceDIte]
      have hk3 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 := by omega
      rcases hk3 with h | h | h
      · have hk' : k = Fin.castAdd r 0 := Fin.ext h; simp [splitObs3r, hk']
      · have hk' : k = Fin.castAdd r 1 := Fin.ext h; simp [splitObs3r, hk']
      · have hk' : k = Fin.castAdd r 2 := Fin.ext h; simp [splitObs3r, hk']
    · simp only [hk, ↓reduceDIte]
      have hf6 : (![joinObs36 (splitObs3r r z).1 (f θ) 3, joinObs36 (splitObs3r r z).1 (f θ) 4,
          joinObs36 (splitObs3r r z).1 (f θ) 5, joinObs36 (splitObs3r r z).1 (f θ) 6,
          joinObs36 (splitObs3r r z).1 (f θ) 7, joinObs36 (splitObs3r r z).1 (f θ) 8] : Obs 6) = f θ := by
        funext j; fin_cases j <;> rfl
      change π (![joinObs36 (splitObs3r r z).1 (f θ) 3, joinObs36 (splitObs3r r z).1 (f θ) 4,
          joinObs36 (splitObs3r r z).1 (f θ) 5, joinObs36 (splitObs3r r z).1 (f θ) 6,
          joinObs36 (splitObs3r r z).1 (f θ) 7, joinObs36 (splitObs3r r z).1 (f θ) 8]) ⟨k.1 - 3, _⟩ = z k
      rw [hf6, hz2]
      change z (Fin.natAdd 3 ⟨k.1 - 3, _⟩) = z k
      congr 1; exact Fin.ext (by dsimp; omega)
  have hlow9 : 3 + r ≤ paramsOn (liftToObs9 f) (posCube3 ×ˢ D) :=
    (paramDim_eq_of_mem_nhds (Filter.mem_of_superset hW hsubW)).symm.trans_le
      (paramDim_image_le _ hproj9)
  have hp : paramsOn (liftToObs9 f) (posCube3 ×ˢ D) = 3 + r := le_antisymm hup9 hlow9
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- Smooth coordinatewise inversion on `posCube3` preserves neighborhoods. -/
theorem inv3_mem_nhds {S : Set (Obs 3)} {a₀ : Obs 3}
    (ha₀ : a₀ ∈ posCube3) (hS : S ∈ 𝓝 a₀) :
    (fun a : Obs 3 => fun i : Fin 3 => (a i)⁻¹) '' (S ∩ posCube3) ∈
      𝓝 (fun i : Fin 3 => (a₀ i)⁻¹) := by
  have hcont : ContinuousAt (fun b : Obs 3 => fun i : Fin 3 => (b i)⁻¹) (fun i => (a₀ i)⁻¹) :=
    continuousAt_pi.mpr fun i =>
      (continuousAt_apply i _).inv₀ (inv_ne_zero (ha₀ i).ne')
  have hinv_inv : (fun i : Fin 3 => ((a₀ i)⁻¹)⁻¹) = a₀ := funext fun i => inv_inv (a₀ i)
  have hmem : S ∩ posCube3 ∈ 𝓝 (fun i : Fin 3 => ((a₀ i)⁻¹)⁻¹) := by
    rw [hinv_inv]; exact Filter.inter_mem hS (posCube3_mem_nhds ha₀)
  refine Filter.mem_of_superset (hcont.preimage_mem_nhds hmem) fun b hb => ?_
  exact ⟨fun i => (b i)⁻¹, hb, funext fun i => inv_inv (b i)⟩

/-! ## 2. Intermediate-Value Surjectivity of `deltaTFullMatrix` in Kinetic Mixing `ε` -/

/-- For `2 mZ0Sq < mPhiSq` and `0 < delta < sW`, the exact `Z`-pole oblique shift
`ε ↦ deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps` is strictly positive at `ε = 0`,
vanishes at `ε = delta / sW`, and by IVT covers `(0, deltaTFullMatrix ... 0)` as `|ε| < 1`,
with an explicit rational-friendly lower bound on `deltaTFullMatrix ... 0`. -/
theorem deltaTFullMatrix_surj_Ioo_eps {alphaInv sW mZ0Sq mPhiSq delta : ℝ}
    (ha : 0 < alphaInv) (hsW : 0 < sW) (hm0 : 0 < mZ0Sq) (h2m0 : 2 * mZ0Sq < mPhiSq)
    (hd0 : 0 < delta) (hds : delta < sW) :
    let t0 := deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0
    alphaInv * (delta ^ 2 * mZ0Sq * (mPhiSq - 2 * mZ0Sq) /
      ((mPhiSq + (1 + delta ^ 2) * mZ0Sq) ^ 2)) ≤ t0 ∧
    0 < t0 ∧
    Set.Ioo 0 t0 ⊆
      (fun eps : ℝ => deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps) '' Set.Icc 0 (delta / sW) := by
  have hheavy : mZ0Sq < mPhiSq := by linarith
  have hcf0 := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := 1) (delta := delta)
    (sW := sW) hm0 hheavy (by norm_num : (0 : ℝ) ^ 2 < 1)
  have ho0 := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy (by norm_num : (0 : ℝ) ^ 2 < 1)
  set mZ0 := mZSqFull mZ0Sq mPhiSq delta sW 0
  set mZP0 := mZPrimeSqFull mZ0Sq mPhiSq delta sW 0
  have hs0 : kinMixScale 0 ^ 2 = 1 := by simp [kinMixScale]
  have hd0_eq : deltaEffOf delta sW 0 = delta := by simp [deltaEffOf]
  have hk0 : sW * kinMixEta 0 * deltaEffOf delta sW 0 * mZ0Sq / (mZP0 - mZ0Sq) = 0 := by
    simp [kinMixEta]
  have hmZ_pos : 0 < mZ0 := ho0.1
  have hmZ_le : mZ0 ≤ mZ0Sq := ho0.2.1
  have hmZP_ge : mPhiSq ≤ mZP0 := by simpa [hs0] using ho0.2.2.2.1
  have hgap : 0 < mZP0 - mZ0 := sub_pos.mpr ho0.2.2.2.2.2.1
  have hden0 : 0 < mZP0 - mZ0Sq := sub_pos.mpr ho0.2.2.2.2.1
  have hprod0 : (mZ0Sq - mZ0) * (mZP0 - mZ0Sq) = delta ^ 2 * mZ0Sq ^ 2 := by
    simpa [hd0_eq] using ho0.2.2.2.2.2.2.2.2
  have hsum0 : mZ0 + mZP0 = (1 + delta ^ 2) * mZ0Sq + mPhiSq := by
    simpa [hs0, hd0_eq] using ho0.2.2.2.2.2.2.1
  have ht0_eq : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0 =
      alphaInv * ((mZ0Sq - mZ0) * (mZP0 - mZ0Sq - mZ0) / (mZ0 * (mZP0 - mZ0))) := by
    rw [hcf0.2.2.2.2.2, hk0]; simp only [add_zero, one_pow, mul_one]
    congr 1; field_simp [hmZ_pos.ne', hgap.ne']; ring
  have h2m_pos : 0 < mPhiSq - 2 * mZ0Sq := sub_pos.mpr h2m0
  have hlow_rho : delta ^ 2 * mZ0Sq * (mPhiSq - 2 * mZ0Sq) /
      ((mPhiSq + (1 + delta ^ 2) * mZ0Sq) ^ 2) ≤
      (mZ0Sq - mZ0) * (mZP0 - mZ0Sq - mZ0) / (mZ0 * (mZP0 - mZ0)) := by
    have hnum_ge : delta ^ 2 * mZ0Sq ^ 2 / (mZP0 - mZ0Sq) = mZ0Sq - mZ0 := by
      field_simp [hden0.ne']; linarith
    have hfac1 : mPhiSq - 2 * mZ0Sq ≤ mZP0 - mZ0Sq - mZ0 := by linarith
    have hden_le1 : mZP0 - mZ0Sq ≤ mPhiSq + (1 + delta ^ 2) * mZ0Sq := by linarith
    have hden_le2 : mZP0 - mZ0 ≤ mPhiSq + (1 + delta ^ 2) * mZ0Sq := by linarith
    have hD_pos : 0 < mPhiSq + (1 + delta ^ 2) * mZ0Sq := by linarith [sq_nonneg delta]
    rw [← hnum_ge, show delta ^ 2 * mZ0Sq ^ 2 / (mZP0 - mZ0Sq) * (mZP0 - mZ0Sq - mZ0) /
      (mZ0 * (mZP0 - mZ0)) =
      delta ^ 2 * mZ0Sq * (mZ0Sq / mZ0) * (mZP0 - mZ0Sq - mZ0) / ((mZP0 - mZ0Sq) * (mZP0 - mZ0)) by
        field_simp [hden0.ne', hmZ_pos.ne', hgap.ne']]
    have hrat1 : 1 ≤ mZ0Sq / mZ0 := (one_le_div hmZ_pos).mpr hmZ_le
    have hnum_ineq : delta ^ 2 * mZ0Sq * (mPhiSq - 2 * mZ0Sq) ≤
        delta ^ 2 * mZ0Sq * (mZ0Sq / mZ0) * (mZP0 - mZ0Sq - mZ0) := by
      have h1 : delta ^ 2 * mZ0Sq ≤ delta ^ 2 * mZ0Sq * (mZ0Sq / mZ0) :=
        le_mul_of_one_le_right (by positivity) hrat1
      exact mul_le_mul h1 hfac1 h2m_pos.le (by positivity)
    have hden_ineq : (mZP0 - mZ0Sq) * (mZP0 - mZ0) ≤ (mPhiSq + (1 + delta ^ 2) * mZ0Sq) ^ 2 := by
      rw [sq]; exact mul_le_mul hden_le1 hden_le2 hgap.le hD_pos.le
    exact div_le_div₀ (mul_nonneg (by positivity) (by linarith)) hnum_ineq (mul_pos hden0 hgap) hden_ineq
  have ht0_ge : alphaInv * (delta ^ 2 * mZ0Sq * (mPhiSq - 2 * mZ0Sq) /
      ((mPhiSq + (1 + delta ^ 2) * mZ0Sq) ^ 2)) ≤
      deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0 := by
    rw [ht0_eq]; exact mul_le_mul_of_nonneg_left hlow_rho ha.le
  have ht0_pos : 0 < deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta 0 := by
    have hD_pos : 0 < mPhiSq + (1 + delta ^ 2) * mZ0Sq := by linarith [sq_nonneg delta]
    have hnum_pos : 0 < delta ^ 2 * mZ0Sq * (mPhiSq - 2 * mZ0Sq) :=
      mul_pos (mul_pos (sq_pos_of_pos hd0) hm0) h2m_pos
    exact lt_of_lt_of_le (mul_pos ha (div_pos hnum_pos (sq_pos_of_pos hD_pos))) ht0_ge
  have heps1_pos : 0 < delta / sW := div_pos hd0 hsW
  have heps1_lt1 : delta / sW < 1 := (div_lt_one hsW).mpr hds
  have ht_end : deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta (delta / sW) = 0 := by
    have he1 : (delta / sW) ^ 2 < 1 := by nlinarith
    have hcf1 := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := 1) (delta := delta)
      (sW := sW) hm0 hheavy he1
    have hd_zero : deltaEffOf delta sW (delta / sW) = 0 := by
      unfold deltaEffOf; rw [mul_div_cancel₀ _ hsW.ne', sub_self, zero_div]
    have hs1_ge : 1 ≤ kinMixScale (delta / sW) ^ 2 := kinMixScale_sq_ge_one he1
    have hm0_le : mZ0Sq ≤ kinMixScale (delta / sW) ^ 2 * mPhiSq := by nlinarith
    have h0 := mZSqEig_zero_eq hm0_le
    rw [hcf1.2.2.2.2.2]
    unfold mZSqFull mZPrimeSqFull
    rw [hd_zero, h0.1, h0.2]
    have hne : kinMixScale (delta / sW) ^ 2 * mPhiSq - mZ0Sq ≠ 0 := by nlinarith
    field_simp [hm0.ne', hne]; ring
  have hcont : ContinuousOn (fun eps : ℝ => deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps)
      (Set.Icc 0 (delta / sW)) := by
    intro eps heps
    have heps2 : eps ^ 2 < 1 := by nlinarith [heps.1, heps.2]
    have h1m : 0 < 1 - eps ^ 2 := sub_pos.mpr heps2
    have ho := mZFull_ordering (delta := delta) (sW := sW) hm0 hheavy heps2
    have hrt : ContinuousAt (fun x : ℝ => Real.sqrt (1 - x ^ 2)) eps :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (continuousAt_id.pow 2))
    have hrt_ne : Real.sqrt (1 - eps ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1m).ne'
    have hsc : ContinuousAt kinMixScale eps := continuousAt_const.div hrt hrt_ne
    have heta : ContinuousAt kinMixEta eps := continuousAt_id.div hrt hrt_ne
    have hde : ContinuousAt (deltaEffOf delta sW) eps :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div hrt hrt_ne
    have hdisc : ContinuousAt (fun x => zxDisc mZ0Sq (kinMixScale x ^ 2 * mPhiSq) (deltaEffOf delta sW x)) eps := by
      unfold zxDisc
      exact ((((hsc.pow 2).mul continuousAt_const).add
        (((hde.pow 2).sub continuousAt_const).mul continuousAt_const)).pow 2).add
        ((continuousAt_const.mul (hde.pow 2)).mul continuousAt_const)
    have hmZ_c : ContinuousAt (fun x => mZSqFull mZ0Sq mPhiSq delta sW x) eps := by
      unfold mZSqFull mZSqEig
      exact (((((continuousAt_const.add (hde.pow 2)).mul continuousAt_const).add
        ((hsc.pow 2).mul continuousAt_const)).sub (Real.continuous_sqrt.continuousAt.comp hdisc)).div_const 2)
    have hmZP_c : ContinuousAt (fun x => mZPrimeSqFull mZ0Sq mPhiSq delta sW x) eps := by
      unfold mZPrimeSqFull mZPrimeSqEig
      exact (((((continuousAt_const.add (hde.pow 2)).mul continuousAt_const).add
        ((hsc.pow 2).mul continuousAt_const)).add (Real.continuous_sqrt.continuousAt.comp hdisc)).div_const 2)
    have hxi_c : ContinuousAt (fun x => xiExact mZ0Sq mPhiSq delta sW x) eps :=
      Real.continuous_arctan.continuousAt.comp
        ((hde.mul continuousAt_const).div (hmZP_c.sub continuousAt_const) (sub_pos.mpr ho.2.2.2.2.1).ne')
    have hk_c : ContinuousAt (fun x => kappaZPole mZ0Sq mPhiSq delta sW x) eps := by
      have htan : ContinuousAt (fun x => Real.tan (xiExact mZ0Sq mPhiSq delta sW x)) eps := by
        have hEq : (fun x => Real.tan (xiExact mZ0Sq mPhiSq delta sW x)) =
            fun x => deltaEffOf delta sW x * mZ0Sq / (mZPrimeSqFull mZ0Sq mPhiSq delta sW x - mZ0Sq) :=
          funext fun x => Real.tan_arctan _
        rw [hEq]
        exact (hde.mul continuousAt_const).div (hmZP_c.sub continuousAt_const) (sub_pos.mpr ho.2.2.2.2.1).ne'
      exact (continuousAt_const.mul heta).mul htan
    have hrho_c : ContinuousAt (fun x => rhoZFull mZ0Sq mPhiSq delta sW x) eps :=
      ((continuousAt_const.div hmZ_c ho.1.ne').mul ((Real.continuous_cos.continuousAt.comp hxi_c).pow 2)).mul
        ((continuousAt_const.add hk_c).pow 2)
    exact (continuousAt_const.mul (hrho_c.sub continuousAt_const)).continuousWithinAt
  refine ⟨ht0_ge, ht0_pos, fun t ht => ?_⟩
  have hmem := intermediate_value_Icc' heps1_pos.le hcont
  rw [ht_end] at hmem
  obtain ⟨eps, heps, hteq⟩ := hmem ⟨ht.1.le, ht.2.le⟩
  exact ⟨eps, heps, hteq⟩

/-! ## 3. Exact `Obs 9` `paramsOn` for `SM_3`, All 14 `OneLoopModelClass`es, & Broken `U(1)_X` -/

/-- `SM_3` joint `Obs 9` forward map: `(α₁, α₂, α₃) ↦ (α₁, α₂, α₃, 0, 0, 1, 1, 1, 1)`. -/
def smObs9Map (a : Obs 3) : Obs 9 := joinObs36 a smPoint6

/-- **`SM_3` Joint `Obs 9` Parameter Count:** `paramsOn = 3`, `predictionsOn = 6`, `volume = 0`. -/
theorem smObs9Map_paramsOn :
    paramsOn smObs9Map posCube3 = 3 ∧
    predictionsOn smObs9Map posCube3 = 6 ∧
    volume (smObs9Map '' posCube3) = 0 := by
  have hfac : smObs9Map '' posCube3 = liftToObs9 smForwardMap6 '' (posCube3 ×ˢ Set.univ) := by
    ext y; simp [smObs9Map, liftToObs9, smForwardMap6]
  have h0 : paramsOn smForwardMap6 Set.univ ≤ 0 := smForwardMap6_paramsOn.1.le
  let π0 : Obs 6 → Obs 0 := fun _ => Fin.elim0
  have hπ0 : Differentiable ℝ π0 := by rw [differentiable_pi]; intro i; exact i.elim0
  have hnhds0 : π0 '' (smForwardMap6 '' Set.univ) ∈ 𝓝 (Fin.elim0 : Obs 0) := by
    have heq : π0 '' (smForwardMap6 '' Set.univ) = Set.univ := by
      ext z; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨smPoint6, ⟨(), rfl⟩, funext fun i => i.elim0⟩
    rw [heq]; exact Filter.univ_mem
  have h := paramsOn_liftToObs9_eq h0 hπ0 hnhds0
  have hp : paramsOn smObs9Map posCube3 = 3 := by unfold paramsOn; rw [hfac]; exact h.1
  exact ⟨hp, by unfold predictionsOn; omega, volume_eq_zero_of_paramDim_lt (by unfold paramsOn at hp; omega)⟩

/-- Lift any `OneLoopModelClass` (covering all `42` scored extended-SM models) to `Obs 9`. -/
noncomputable def oneLoopClassObs9ParamsOn : OneLoopModelClass → ℕ
  | .smOnly           => paramsOn (liftToObs9 smForwardMap6) (posCube3 ×ˢ Set.univ)
  | .twoHDM           => paramsOn (liftToObs9 twoHDMTypeIIMap6) (posCube3 ×ˢ twoHDMDomain)
  | .tripletY0        => paramsOn (liftToObs9 tripletY0Map6) (posCube3 ×ˢ tripletDomain)
  | .tripletY1        => paramsOn (liftToObs9 tripletY1Map6) (posCube3 ×ˢ tripletDomain)
  | .zeeBabu          => paramsOn (liftToObs9 zeeBabuMap6) (posCube3 ×ˢ twoScalarDomain)
  | .leptoquarkS1     => paramsOn (liftToObs9 (scalarPortalMap6 3 (1 / 2) (1 / 9))) (posCube3 ×ˢ scalarPortalDomain)
  | .diquarkS6        => paramsOn (liftToObs9 (scalarPortalMap6 6 (5 / 2) (4 / 9))) (posCube3 ×ˢ scalarPortalDomain)
  | .vlOnly c         => paramsOn (liftToObs9 (vlDoubletMap6 c.nc)) (posCube3 ×ˢ vlPosDomain)
  | .vlTwoHDM c       => paramsOn (liftToObs9 (vlPlus2HDMMap6 c.nc)) (posCube3 ×ˢ vlPlus2HDMDomain)
  | .vlTripletY0 c    => paramsOn (liftToObs9 (vlPlusTripletY0Map6 c.nc)) (posCube3 ×ˢ vlPlusTripletDomain)
  | .vlTripletY1 c    => paramsOn (liftToObs9 (vlPlusTripletY1Map6 c.nc)) (posCube3 ×ˢ vlPlusTripletDomain)
  | .vlZeeBabu c      => paramsOn (liftToObs9 (vlPlusZeeBabuMap6 c.nc)) (posCube3 ×ˢ vlPlusTwoScalarDomain)
  | .vlLeptoquarkS1 c => paramsOn (liftToObs9 (vlPlusScalarPortalMap6 c.nc 3 (1 / 2) (1 / 9))) (posCube3 ×ˢ vlPlusScalarDomain)
  | .vlDiquarkS6 c    => paramsOn (liftToObs9 (vlPlusScalarPortalMap6 c.nc 6 (5 / 2) (4 / 9))) (posCube3 ×ˢ vlPlusScalarDomain)

private lemma effLoop500_ne : loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)) ≠ 0 := by
  have hτ0 : 0 < tauOfMass 500 := by unfold tauOfMass mhGeVPDG; positivity
  have hA0 : 0 < loopA0_re (tauOfMass 500) := by linarith [(loopA0_re_bounds hτ0 (by unfold tauOfMass mhGeVPDG; norm_num)).1]
  have hv : 0 < (ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2) := by unfold ewVevGeV; positivity
  exact (mul_pos hA0 hv).ne'

private lemma smGluon_ne : smGluonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.1]
private lemma smPhoton_ne : smPhotonAmp ≠ 0 := by linarith [smLoopAmps_certified_bounds.2.2]
private lemma mh2_le_500 : (mhGeVPDG : ℝ) / 2 ≤ 500 := by unfold mhGeVPDG; norm_num

private lemma scalarPortal_proj_nhds {d3 t3 q2 : ℝ} (ht : t3 ≠ 0) :
    (fun y : Obs 6 => ![y 4]) '' (scalarPortalMap6 d3 t3 q2 '' scalarPortalDomain) ∈ 𝓝 (![1] : Obs 1) := by
  have hsurj : (fun y : Obs 6 => ![y 4]) '' (scalarPortalMap6 d3 t3 q2 '' scalarPortalDomain) = univ := by
    refine eq_univ_of_forall fun z => ?_
    set a : ℝ := (t3 / smGluonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero ht smGluon_ne) effLoop500_ne
    refine ⟨scalarPortalMap6 d3 t3 q2 ![500, (z 0 - 1) / a], ⟨![500, (z 0 - 1) / a], mh2_le_500, rfl⟩, ?_⟩
    funext j; fin_cases j
    change 1 + deltaKappaG_scalarLoop t3 500 ((z 0 - 1) / a) = z 0
    have h1 : deltaKappaG_scalarLoop t3 500 ((z 0 - 1) / a) = a * ((z 0 - 1) / a) := by
      unfold deltaKappaG_scalarLoop effPortalDial; simp only [a]; ring
    rw [h1, mul_div_cancel₀ _ ha]; ring
  rw [hsurj]; exact Filter.univ_mem

private lemma zeeBabu_proj_nhds :
    (fun y : Obs 6 => ![y 5]) '' (zeeBabuMap6 '' twoScalarDomain) ∈ 𝓝 (![1] : Obs 1) := by
  have hsurj : (fun y : Obs 6 => ![y 5]) '' (zeeBabuMap6 '' twoScalarDomain) = univ := by
    refine eq_univ_of_forall fun z => ?_
    set a : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhoton_ne) effLoop500_ne
    refine ⟨zeeBabuMap6 ![500, (z 0 - 1) / a, 500, 0], ⟨![500, (z 0 - 1) / a, 500, 0], ⟨mh2_le_500, mh2_le_500⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 0 - 1) / a) + deltaKappaGamma_scalarLoop 1 4 500 0 = z 0
    have h0 : deltaKappaGamma_scalarLoop 1 4 500 0 = 0 := by simp [deltaKappaGamma_scalarLoop, effPortalDial]
    have h1 : deltaKappaGamma_scalarLoop 1 1 500 ((z 0 - 1) / a) = a * ((z 0 - 1) / a) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [a]; ring
    rw [h0, h1, mul_div_cancel₀ _ ha]; ring
  rw [hsurj]; exact Filter.univ_mem

private lemma tripletY0_proj_nhds :
    (fun y : Obs 6 => ![y 1, y 5]) '' (tripletY0Map6 '' tripletDomain) ∈ 𝓝 (![1, 1] : Obs 2) := by
  have hO : IsOpen ({z : Obs 2 | 0 < z 0}) := isOpen_lt continuous_const (continuous_apply 0)
  refine Filter.mem_of_superset (hO.mem_nhds (by simp)) fun z hz => ?_
  have hal : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
  have hew : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
  set K : ℝ := (4 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
  set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
  have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhoton_ne) effLoop500_ne
  refine ⟨tripletY0Map6 ![Real.sqrt (z 0 / K), 500, (z 1 - 1) / b], ⟨_, mh2_le_500, rfl⟩, ?_⟩
  funext j; fin_cases j
  · change deltaT_realTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (Real.sqrt (z 0 / K)) = z 0
    unfold deltaT_realTriplet; rw [Real.sq_sqrt (div_nonneg (le_of_lt hz) (by positivity))]; simp only [K]; field_simp [hew.ne', hal.ne']
  · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 1 - 1) / b) = z 1
    have h1 : deltaKappaGamma_scalarLoop 1 1 500 ((z 1 - 1) / b) = b * ((z 1 - 1) / b) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
    rw [h1, mul_div_cancel₀ _ hb]; ring

private lemma tripletY1_proj_nhds :
    (fun y : Obs 6 => ![y 1, y 5]) '' (tripletY1Map6 '' tripletDomain) ∈ 𝓝 (![-1, 1] : Obs 2) := by
  have hO : IsOpen ({z : Obs 2 | z 0 < 0}) := isOpen_lt (continuous_apply 0) continuous_const
  refine Filter.mem_of_superset (hO.mem_nhds (by simp)) fun z hz => ?_
  have hal : (0 : ℝ) < (alphaMZInvPDG : ℝ) := by unfold alphaMZInvPDG; norm_num
  have hew : (0 : ℝ) < (ewVevGeV : ℝ) := by unfold ewVevGeV; norm_num
  set K : ℝ := (2 * (alphaMZInvPDG : ℝ)) / (ewVevGeV : ℝ) ^ 2
  set b : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
  have hb : b ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smPhoton_ne) effLoop500_ne
  refine ⟨tripletY1Map6 ![Real.sqrt (-z 0 / K), 500, (z 1 - 1) / b], ⟨_, mh2_le_500, rfl⟩, ?_⟩
  funext j; fin_cases j
  · change deltaT_complexTriplet (alphaMZInvPDG : ℝ) (ewVevGeV : ℝ) (Real.sqrt (-z 0 / K)) = z 0
    unfold deltaT_complexTriplet; rw [Real.sq_sqrt (div_nonneg (by linarith [show z 0 < 0 from hz]) (by positivity))]
    simp only [K]; field_simp [hew.ne', hal.ne']
  · change 1 + deltaKappaGamma_scalarLoop 1 5 500 ((z 1 - 1) / b) = z 1
    have h1 : deltaKappaGamma_scalarLoop 1 5 500 ((z 1 - 1) / b) = b * ((z 1 - 1) / b) := by
      unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
    rw [h1, mul_div_cancel₀ _ hb]; ring

/-- **All 14 `OneLoopModelClass`es (`42` Scored SM Models) on `Obs 9`:**
for every `cls : OneLoopModelClass`, lifting to `Obs 9` adds exactly `+3` gauge-coupling
parameters (`oneLoopClassObs9ParamsOn cls = 3 + cls.exactParamsOn`). -/
theorem oneLoopModelClass_obs9_paramsOn (cls : OneLoopModelClass) :
    oneLoopClassObs9ParamsOn cls = 3 + cls.exactParamsOn := by
  have hπ1 : ∀ k : Fin 6, Differentiable ℝ (fun y : Obs 6 => (![y k] : Obs 1)) := fun k => by
    rw [differentiable_pi]; intro i; fin_cases i; exact differentiable_apply k
  have hπ2 : ∀ k1 k2 : Fin 6, Differentiable ℝ (fun y : Obs 6 => (![y k1, y k2] : Obs 2)) := fun k1 k2 => by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hπ3 : ∀ k1 k2 k3 : Fin 6, Differentiable ℝ (fun y : Obs 6 => (![y k1, y k2, y k3] : Obs 3)) := fun k1 k2 k3 => by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hπ4 : Differentiable ℝ (fun y : Obs 6 => (![y 0, y 1, y 2, y 3] : Obs 4)) := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hOpenST2 : IsOpen ({z : Obs 2 | 0 < z 0 ∧ 0 < z 1}) :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const (continuous_apply 1))
  have hOpenST3 : IsOpen ({z : Obs 3 | 0 < z 0 ∧ 0 < z 1}) :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (isOpen_lt continuous_const (continuous_apply 1))
  cases cls with
  | smOnly =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, smForwardMap6_paramsOn.1]
    have hfac : liftToObs9 smForwardMap6 '' (posCube3 ×ˢ Set.univ) = smObs9Map '' posCube3 := by
      ext y; simp [smObs9Map, liftToObs9, smForwardMap6]
    unfold paramsOn; rw [hfac]; exact smObs9Map_paramsOn.1
  | twoHDM =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, twoHDMTypeIIMap6_paramsOn.1]
    refine (paramsOn_liftToObs9_eq (w := ![Real.sin (Real.pi / 4), 0]) twoHDMTypeIIMap6_paramsOn.1.le (hπ2 2 3) ?_).1
    have himg : (fun y : Obs 6 => ![y 2, y 3]) '' (twoHDMTypeIIMap6 '' twoHDMDomain) =
        (fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain := by
      ext z; constructor
      · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; exact ⟨θ, hθ, by funext i; fin_cases i <;> rfl⟩
      · rintro ⟨θ, hθ, rfl⟩; exact ⟨twoHDMTypeIIMap6 θ, ⟨θ, hθ, rfl⟩, by funext i; fin_cases i <;> rfl⟩
    rw [himg]; exact twoHDM_vf_image_mem_nhds
  | tripletY0 =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, tripletY0Map6_paramsOn.1]
    exact (paramsOn_liftToObs9_eq tripletY0Map6_paramsOn.1.le (hπ2 1 5) tripletY0_proj_nhds).1
  | tripletY1 =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, tripletY1Map6_paramsOn.1]
    exact (paramsOn_liftToObs9_eq tripletY1Map6_paramsOn.1.le (hπ2 1 5) tripletY1_proj_nhds).1
  | zeeBabu =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, zeeBabuMap6_paramsOn.1]
    exact (paramsOn_liftToObs9_eq zeeBabuMap6_paramsOn.1.le (hπ1 5) zeeBabu_proj_nhds).1
  | leptoquarkS1 =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, s1_s6_hPlus_paramsOn_eq_one.1]
    exact (paramsOn_liftToObs9_eq s1_s6_hPlus_paramsOn_eq_one.1.le (hπ1 4) (scalarPortal_proj_nhds (by norm_num))).1
  | diquarkS6 =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, s1_s6_hPlus_paramsOn_eq_one.2.1]
    exact (paramsOn_liftToObs9_eq s1_s6_hPlus_paramsOn_eq_one.2.1.le (hπ1 4) (scalarPortal_proj_nhds (by norm_num))).1
  | vlOnly c =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, (vlDoubletMap6_paramsOn c.nc_pos).1]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1]) (vlDoubletMap6_paramsOn c.nc_pos).1.le (hπ2 0 1)
      (Filter.mem_of_superset (hOpenST2.mem_nhds (by simp)) fun z hz => ?_)).1
    obtain ⟨θ, hθ, h1⟩ := vlDoublet_st_surj_pos c.nc_pos hz
    exact ⟨vlDoubletMap6 c.nc θ, ⟨θ, hθ, rfl⟩, by funext i; fin_cases i <;> [exact congrFun h1 0; exact congrFun h1 1]⟩
  | vlTwoHDM c =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, (vlPlus2HDMMap6_paramsOn c.nc_pos).1]
    let q1 : Obs 4 → Obs 2 := fun w => ![w 0, w 1]
    let q2 : Obs 4 → Obs 2 := fun w => ![w 2, w 3]
    have hq1 : Continuous q1 := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
    have hq2 : Continuous q2 := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
    let w0 : Obs 4 := ![1, 1, Real.sin (Real.pi / 4), 0]
    have hW : q1 ⁻¹' {z : Obs 2 | 0 < z 0 ∧ 0 < z 1} ∩
        q2 ⁻¹' ((fun θ : Fin 2 → ℝ => ![thdmKappaW (θ 0) (θ 1), thdmTypeIIKappaD (θ 0) (θ 1)]) '' twoHDMDomain) ∈ 𝓝 w0 :=
      Filter.inter_mem (hq1.continuousAt.preimage_mem_nhds (hOpenST2.mem_nhds (by simp [q1, w0])))
        (hq2.continuousAt.preimage_mem_nhds (by
          have : q2 w0 = ![Real.sin (Real.pi / 4), 0] := by funext i; fin_cases i <;> rfl
          rw [this]; exact twoHDM_vf_image_mem_nhds))
    refine (paramsOn_liftToObs9_eq (vlPlus2HDMMap6_paramsOn c.nc_pos).1.le hπ4
      (Filter.mem_of_superset hW fun w ⟨hw1, θ2, hθ2, h2⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos hw1
    refine ⟨vlPlus2HDMMap6 c.nc ![θ1 0, θ1 1, θ2 0, θ2 1],
      ⟨![θ1 0, θ1 1, θ2 0, θ2 1], ⟨hθ1.1, hθ1.2, hθ2.1, hθ2.2.1, hθ2.2.2.1, hθ2.2.2.2⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · exact congrFun h1 1
    · exact congrFun h2 0
    · exact congrFun h2 1
  | vlTripletY0 c =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, (vlPlusTripletY0Map6_paramsOn c.nc_pos).1]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1, 1]) (vlPlusTripletY0Map6_paramsOn c.nc_pos).1.le (hπ3 0 1 5)
      (Filter.mem_of_superset (hOpenST3.mem_nhds (by simp)) fun z ⟨hz0, hz1⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhoton_ne) effLoop500_ne
    refine ⟨vlPlusTripletY0Map6 c.nc ![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b], ⟨_, ⟨hθ1.1, hθ1.2, mh2_le_500⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · change deltaT_vlDoublet c.nc (θ1 0) (θ1 1) + deltaT_realTriplet _ _ 0 = z 1
      simp [deltaT_realTriplet]; exact congrFun h1 1
    · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = z 2
      have hrew : deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
      rw [hrew, mul_div_cancel₀ _ hb]; ring
  | vlTripletY1 c =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, (vlPlusTripletY1Map6_paramsOn c.nc_pos).1]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1, 1]) (vlPlusTripletY1Map6_paramsOn c.nc_pos).1.le (hπ3 0 1 5)
      (Filter.mem_of_superset (hOpenST3.mem_nhds (by simp)) fun z ⟨hz0, hz1⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set b : ℝ := (5 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have hb : b ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smPhoton_ne) effLoop500_ne
    refine ⟨vlPlusTripletY1Map6 c.nc ![θ1 0, θ1 1, 0, 500, (z 2 - 1) / b], ⟨_, ⟨hθ1.1, hθ1.2, mh2_le_500⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · change deltaT_vlDoublet c.nc (θ1 0) (θ1 1) + deltaT_complexTriplet _ _ 0 = z 1
      simp [deltaT_complexTriplet]; exact congrFun h1 1
    · change 1 + deltaKappaGamma_scalarLoop 1 5 500 ((z 2 - 1) / b) = z 2
      have hrew : deltaKappaGamma_scalarLoop 1 5 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
      rw [hrew, mul_div_cancel₀ _ hb]; ring
  | vlZeeBabu c =>
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, (vlPlusZeeBabuMap6_paramsOn c.nc_pos).1]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1, 1]) (vlPlusZeeBabuMap6_paramsOn c.nc_pos).1.le (hπ3 0 1 5)
      (Filter.mem_of_superset (hOpenST3.mem_nhds (by simp)) fun z ⟨hz0, hz1⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set b : ℝ := (1 / smPhotonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have hb : b ≠ 0 := mul_ne_zero (div_ne_zero one_ne_zero smPhoton_ne) effLoop500_ne
    refine ⟨vlPlusZeeBabuMap6 c.nc ![θ1 0, θ1 1, 500, (z 2 - 1) / b, 500, 0],
      ⟨_, ⟨hθ1.1, hθ1.2, mh2_le_500, mh2_le_500⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · exact congrFun h1 1
    · change 1 + deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) + deltaKappaGamma_scalarLoop 1 4 500 0 = z 2
      have h0 : deltaKappaGamma_scalarLoop 1 4 500 0 = 0 := by simp [deltaKappaGamma_scalarLoop, effPortalDial]
      have hrew : deltaKappaGamma_scalarLoop 1 1 500 ((z 2 - 1) / b) = b * ((z 2 - 1) / b) := by
        unfold deltaKappaGamma_scalarLoop effPortalDial; simp only [b]; ring
      rw [h0, hrew, mul_div_cancel₀ _ hb]; ring
  | vlLeptoquarkS1 c =>
    have hsp := (vlPlusScalarPortalMap6_paramsOn (dimSU3 := 3) (effDynkin3 := 1 / 2) (effSumQ2 := 1 / 9)
      c.nc_pos (by norm_num)).1
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, hsp]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1, 1]) hsp.le (hπ3 0 1 4)
      (Filter.mem_of_superset (hOpenST3.mem_nhds (by simp)) fun z ⟨hz0, hz1⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set a : ℝ := ((1 / 2 : ℝ) / smGluonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smGluon_ne) effLoop500_ne
    refine ⟨vlPlusScalarPortalMap6 c.nc 3 (1 / 2) (1 / 9) ![θ1 0, θ1 1, 500, (z 2 - 1) / a],
      ⟨_, ⟨hθ1.1, hθ1.2, mh2_le_500⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · exact congrFun h1 1
    · change 1 + deltaKappaG_scalarLoop (1 / 2) 500 ((z 2 - 1) / a) = z 2
      have hrew : deltaKappaG_scalarLoop (1 / 2) 500 ((z 2 - 1) / a) = a * ((z 2 - 1) / a) := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [a]; ring
      rw [hrew, mul_div_cancel₀ _ ha]; ring
  | vlDiquarkS6 c =>
    have hsp := (vlPlusScalarPortalMap6_paramsOn (dimSU3 := 6) (effDynkin3 := 5 / 2) (effSumQ2 := 4 / 9)
      c.nc_pos (by norm_num)).1
    simp only [oneLoopClassObs9ParamsOn, OneLoopModelClass.exactParamsOn, hsp]
    refine (paramsOn_liftToObs9_eq (w := ![1, 1, 1]) hsp.le (hπ3 0 1 4)
      (Filter.mem_of_superset (hOpenST3.mem_nhds (by simp)) fun z ⟨hz0, hz1⟩ => ?_)).1
    obtain ⟨θ1, hθ1, h1⟩ := vlDoublet_st_surj_pos c.nc_pos (a := ![z 0, z 1]) ⟨hz0, hz1⟩
    set a : ℝ := ((5 / 2 : ℝ) / smGluonAmp) * (loopA0_re (tauOfMass 500) * ((ewVevGeV : ℝ) ^ 2 / (2 * 500 ^ 2)))
    have ha : a ≠ 0 := mul_ne_zero (div_ne_zero (by norm_num) smGluon_ne) effLoop500_ne
    refine ⟨vlPlusScalarPortalMap6 c.nc 6 (5 / 2) (4 / 9) ![θ1 0, θ1 1, 500, (z 2 - 1) / a],
      ⟨_, ⟨hθ1.1, hθ1.2, mh2_le_500⟩, rfl⟩, ?_⟩
    funext i; fin_cases i
    · exact congrFun h1 0
    · exact congrFun h1 1
    · change 1 + deltaKappaG_scalarLoop (5 / 2) 500 ((z 2 - 1) / a) = z 2
      have hrew : deltaKappaG_scalarLoop (5 / 2) 500 ((z 2 - 1) / a) = a * ((z 2 - 1) / a) := by
        unfold deltaKappaG_scalarLoop effPortalDial; simp only [a]; ring
      rw [hrew, mul_div_cancel₀ _ ha]; ring

end EverythingIsALie.Occam.Unified360V2
