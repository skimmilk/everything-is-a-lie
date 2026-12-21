/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.DiscreteLorentzAndDiracCPT
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# 4D Forward Light Cone `V₊`, Closed Causal Cone `V̄₊`, Dual-Cone Self-Duality, and `SU(2)` Spatial Alignment

1. **Open & Closed Forward Light Cones (`ForwardCone`, `ClosedForwardCone`):** Reverse
   Cauchy–Schwarz on `V₊` and `V̄₊`, positive-cone closure, convexity, openness of `V₊`,
   closedness of `V̄₊`, and `SO⁺(1, 3)` / `SL(2, ℂ)` invariance.
2. **Interior & Self-Duality:** Exact topological interior `interior ClosedForwardCone = ForwardCone`
   and self-duality `p ∈ ClosedForwardCone ↔ ∀ y ∈ ForwardCone, 0 ≤ minkowskiBilin p y`.
3. **Constructive `SU(2)` Spatial Alignment:** Explicit unitary `U ∈ SU(2) ⊂ SL(2, ℂ)` rotating
   any 4-vector `v` to `(v₀, 0, 0, -‖v⃗‖)` while preserving `v₀` and `massiveRep m`.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Matrix
open _root_.Complex hiding eta
open scoped Matrix
noncomputable section

/-- Real 4D Minkowski bilinear form `x · y = x₀ y₀ - x₁ y₁ - x₂ y₂ - x₃ y₃`. -/
abbrev minkowskiBilin : (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ := minkDot

/-- Open forward light cone `V₊ = { y ∈ ℝ⁴ | y₀ > 0 ∧ y² > 0 }`. -/
def ForwardCone : Set (Fin 4 → ℝ) := { y | 0 < y 0 ∧ 0 < minkowskiQuad y }

/-- Closed forward light cone `V̄₊ = { p ∈ ℝ⁴ | p₀ ≥ 0 ∧ p² ≥ 0 }`. -/
def ClosedForwardCone : Set (Fin 4 → ℝ) := { p | 0 ≤ p 0 ∧ 0 ≤ minkowskiQuad p }

lemma cs_three (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    (a₁ * b₁ + a₂ * b₂ + a₃ * b₃) ^ 2 ≤
      (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
             sq_nonneg (a₂ * b₃ - a₃ * b₂)]

lemma minkowskiQuad_add (x y : Fin 4 → ℝ) :
    minkowskiQuad (x + y) = minkowskiQuad x + 2 * minkowskiBilin x y + minkowskiQuad y := by
  simp [minkowskiQuad, minkowskiBilin, minkDot]; ring

lemma minkowskiQuad_smul (t : ℝ) (x : Fin 4 → ℝ) :
    minkowskiQuad (t • x) = t ^ 2 * minkowskiQuad x := by
  simp [minkowskiQuad]; ring

lemma minkowskiBilin_symm (x y : Fin 4 → ℝ) : minkowskiBilin x y = minkowskiBilin y x := by
  simp [minkowskiBilin, minkDot]; ring

lemma minkowskiBilin_sl2Act (A : SL2C) (x y : Fin 4 → ℝ) :
    minkowskiBilin (sl2Act A x) (sl2Act A y) = minkowskiBilin x y := by
  have h1 := sl2Act_preserves_minkNormSq A (x + y)
  have h2 := sl2Act_preserves_minkNormSq A x
  have h3 := sl2Act_preserves_minkNormSq A y
  have hadd : sl2Act A (x + y) = sl2Act A x + sl2Act A y := by
    rw [← lorentzMat_mulVec_eq_sl2Act, ← lorentzMat_mulVec_eq_sl2Act,
      ← lorentzMat_mulVec_eq_sl2Act, Matrix.mulVec_add]
  rw [hadd] at h1
  simp only [minkNormSq_eq, ← show ∀ v, minkowskiQuad v = v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 from
    fun _ => rfl, minkowskiQuad_add] at h1 h2 h3
  linarith

/-- Reverse Cauchy–Schwarz on `V₊`: any two future timelike vectors have strictly positive inner product. -/
theorem minkowskiBilin_pos_of_mem_forwardCone {y w : Fin 4 → ℝ}
    (hy : y ∈ ForwardCone) (hw : w ∈ ForwardCone) : 0 < minkowskiBilin y w := by
  rcases hy with ⟨hy0, hyq⟩; rcases hw with ⟨hw0, hwq⟩
  simp only [minkowskiQuad] at hyq hwq
  set s := y 1 * w 1 + y 2 * w 2 + y 3 * w 3
  have hcs := cs_three (y 1) (y 2) (y 3) (w 1) (w 2) (w 3)
  have hy_s : 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by positivity
  have hw_s : 0 ≤ w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 := by positivity
  have hlt : s ^ 2 < (y 0 * w 0) ^ 2 := by nlinarith
  have hpos : 0 < y 0 * w 0 := mul_pos hy0 hw0
  simp only [minkowskiBilin, minkDot]
  nlinarith [sq_nonneg (y 0 * w 0 - s)]

/-- Reverse Cauchy–Schwarz on `V̄₊`: any two closed future causal vectors have nonnegative inner product. -/
theorem minkowskiBilin_nonneg_of_mem_closedForwardCone {p q : Fin 4 → ℝ}
    (hp : p ∈ ClosedForwardCone) (hq : q ∈ ClosedForwardCone) : 0 ≤ minkowskiBilin p q := by
  rcases hp with ⟨hp0, hpq⟩; rcases hq with ⟨hq0, hqq⟩
  simp only [minkowskiQuad] at hpq hqq
  set s := p 1 * q 1 + p 2 * q 2 + p 3 * q 3
  have hcs := cs_three (p 1) (p 2) (p 3) (q 1) (q 2) (q 3)
  have hp_s : 0 ≤ p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by positivity
  have hq_s : 0 ≤ q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by positivity
  have hle : s ^ 2 ≤ (p 0 * q 0) ^ 2 := by nlinarith
  have hnn : 0 ≤ p 0 * q 0 := mul_nonneg hp0 hq0
  simp only [minkowskiBilin, minkDot]
  nlinarith [sq_nonneg (p 0 * q 0 - s)]

theorem forwardCone_smul {t : ℝ} (ht : 0 < t) {y : Fin 4 → ℝ} (hy : y ∈ ForwardCone) :
    t • y ∈ ForwardCone :=
  ⟨by simpa using mul_pos ht hy.1, by rw [minkowskiQuad_smul]; exact mul_pos (sq_pos_of_pos ht) hy.2⟩

theorem forwardCone_add {y w : Fin 4 → ℝ} (hy : y ∈ ForwardCone) (hw : w ∈ ForwardCone) :
    y + w ∈ ForwardCone :=
  ⟨add_pos hy.1 hw.1, by
    rw [minkowskiQuad_add]; linarith [hy.2, hw.2, minkowskiBilin_pos_of_mem_forwardCone hy hw]⟩

theorem convex_forwardCone : Convex ℝ ForwardCone := by
  intro y hy w hw a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; rw [zero_smul, zero_add, hab, one_smul]; exact hw
  · rcases hb.eq_or_lt with rfl | hb'
    · rw [add_zero] at hab; rw [zero_smul, add_zero, hab, one_smul]; exact hy
    · exact forwardCone_add (forwardCone_smul ha' hy) (forwardCone_smul hb' hw)

private lemma continuous_minkowskiQuad : Continuous minkowskiQuad := by
  unfold minkowskiQuad; fun_prop

theorem isOpen_forwardCone : IsOpen ForwardCone :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const continuous_minkowskiQuad)

theorem nonempty_forwardCone : ForwardCone.Nonempty :=
  ⟨![1, 0, 0, 0], by simp [ForwardCone, minkowskiQuad]⟩

/-- `SO⁺(1, 3)`-invariance of the open forward light cone `V₊`. -/
theorem forwardCone_restrictedLorentz_invariant (Λ : RestrictedLorentzGroup) {y : Fin 4 → ℝ}
    (hy : y ∈ ForwardCone) : Λ.val *ᵥ y ∈ ForwardCone := by
  have hq : minkowskiQuad (Λ.val *ᵥ y) = minkowskiQuad y := by
    rw [← dotProduct_eta_mulVec, ← dotProduct_eta_mulVec]
    calc dotProduct (Λ.val *ᵥ y) (eta *ᵥ (Λ.val *ᵥ y))
        = dotProduct (eta *ᵥ (Λ.val *ᵥ y)) (Λ.val *ᵥ y) := dotProduct_comm _ _
      _ = dotProduct ((eta *ᵥ (Λ.val *ᵥ y)) ᵥ* Λ.val) y := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct y (Λ.valᵀ *ᵥ (eta *ᵥ (Λ.val *ᵥ y))) := by
            rw [dotProduct_comm, Matrix.mulVec_transpose]
      _ = dotProduct y ((Λ.valᵀ * eta * Λ.val) *ᵥ y) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct y (eta *ᵥ y) := by rw [Λ.lorentz]
  have hrow := congr_fun (congr_fun (fullLorentz_row_lorentz (restrictedToFull Λ)) 0) 0
  simp [restrictedToFull, eta, etaDiag, Matrix.mul_apply, Fin.sum_univ_four] at hrow
  let r : Fin 4 → ℝ := ![Λ.val 0 0, -Λ.val 0 1, -Λ.val 0 2, -Λ.val 0 3]
  have hr : r ∈ ForwardCone := ⟨Λ.orthochronous, by simp [r, minkowskiQuad]; linarith⟩
  have h0 : (Λ.val *ᵥ y) 0 = minkowskiBilin r y := by
    simp [r, minkowskiBilin, minkDot, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  exact ⟨h0 ▸ minkowskiBilin_pos_of_mem_forwardCone hr hy, hq ▸ hy.2⟩

theorem forwardCone_sl2Act_invariant (A : SL2C) {y : Fin 4 → ℝ} (hy : y ∈ ForwardCone) :
    sl2Act A y ∈ ForwardCone := by
  rw [← lorentzMat_mulVec_eq_sl2Act]
  exact forwardCone_restrictedLorentz_invariant (sl2cToLorentz A) hy

theorem forwardCone_subset_closedForwardCone : ForwardCone ⊆ ClosedForwardCone :=
  fun _ h => ⟨h.1.le, h.2.le⟩

theorem isClosed_closedForwardCone : IsClosed ClosedForwardCone :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const continuous_minkowskiQuad)

theorem convex_closedForwardCone : Convex ℝ ClosedForwardCone := by
  intro p hp q hq a b ha hb _
  refine ⟨add_nonneg (mul_nonneg ha hp.1) (mul_nonneg hb hq.1), ?_⟩
  rw [minkowskiQuad_add, minkowskiQuad_smul, minkowskiQuad_smul]
  have hbil : minkowskiBilin (a • p) (b • q) = a * b * minkowskiBilin p q := by
    simp [minkowskiBilin, minkDot]; ring
  rw [hbil]
  nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg ha hb, hp.2, hq.2,
    minkowskiBilin_nonneg_of_mem_closedForwardCone hp hq]

/-- `V₊` is the exact topological interior of the closed forward light cone `V̄₊`. -/
theorem interior_closedForwardCone : interior ClosedForwardCone = ForwardCone := by
  apply Set.Subset.antisymm
  · intro p hp
    have hnhds : ClosedForwardCone ∈ nhds p := mem_interior_iff_mem_nhds.mp hp
    have hcont : Continuous (fun t : ℝ => p - t • (![1, 0, 0, 0] : Fin 4 → ℝ)) := by fun_prop
    have hev : ∀ᶠ t in nhds (0 : ℝ), p - t • (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ ClosedForwardCone :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hnhds)
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    set ε : ℝ := δ / 2
    have hε : 0 < ε := half_pos hδ
    have hq : p - ε • (![1, 0, 0, 0] : Fin 4 → ℝ) ∈ ClosedForwardCone :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε]; exact half_lt_self hδ)
    rcases hq with ⟨hq0, hqq⟩
    simp [minkowskiQuad] at hq0 hqq
    refine ⟨by linarith, ?_⟩
    simp only [minkowskiQuad]; nlinarith [sq_nonneg ε]
  · exact isOpen_forwardCone.subset_interior_iff.mpr forwardCone_subset_closedForwardCone

/-- Self-duality of the closed forward light cone: `p ∈ V̄₊ ↔ ∀ y ∈ V₊, 0 ≤ p · y`. -/
theorem mem_closedForwardCone_iff_forall_minkDot_nonneg (p : Fin 4 → ℝ) :
    p ∈ ClosedForwardCone ↔ ∀ y ∈ ForwardCone, 0 ≤ minkowskiBilin p y := by
  refine ⟨fun hp y hy => minkowskiBilin_nonneg_of_mem_closedForwardCone hp
      (forwardCone_subset_closedForwardCone hy), fun h => ?_⟩
  have hp0 : 0 ≤ p 0 := by
    have := h ![1, 0, 0, 0] ⟨by simp, by simp [minkowskiQuad]⟩
    simpa [minkowskiBilin, minkDot] using this
  refine ⟨hp0, ?_⟩
  set s2 : ℝ := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2
  have hs2_nn : 0 ≤ s2 := by positivity
  set r : ℝ := Real.sqrt s2
  have hr_sq : r ^ 2 = s2 := Real.sq_sqrt hs2_nn
  have hle : r ≤ p 0 := by
    by_contra hlt; push Not at hlt
    have hr_pos : 0 < r := lt_of_le_of_lt hp0 hlt
    set ε : ℝ := r * (r - p 0) / (2 * (p 0 + 1))
    have hε : 0 < ε := div_pos (mul_pos hr_pos (sub_pos.mpr hlt)) (by linarith)
    let y : Fin 4 → ℝ := ![r + ε, p 1, p 2, p 3]
    have hy : y ∈ ForwardCone := ⟨by simp [y]; linarith, by
      simp [y, minkowskiQuad]
      have : (r + ε) ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = 2 * r * ε + ε ^ 2 := by
        linear_combination hr_sq
      nlinarith⟩
    have hpy := h y hy
    simp [y, minkowskiBilin, minkDot] at hpy
    have hpy' : 0 ≤ p 0 * r + p 0 * ε - r ^ 2 := by linear_combination hpy + hr_sq
    have hmul : (p 0 + 1) * ε = r * (r - p 0) / 2 := by
      simp only [ε]; field_simp [show p 0 + 1 ≠ 0 by linarith]
    nlinarith
  simp only [minkowskiQuad]; nlinarith [Real.sqrt_nonneg s2, hr_sq]

/-! ### Section 2: Constructive `SU(2)` Spatial Alignment to the Negative `3`-Axis -/

private lemma su2_rotate_xy_to_x (v : Fin 4 → ℝ) :
    ∃ U : SL2C, U.1 * U.1ᴴ = 1 ∧
      sl2Act U v = ![v 0, Real.sqrt (v 1 ^ 2 + v 2 ^ 2), 0, v 3] := by
  by_cases h12 : v 1 = 0 ∧ v 2 = 0
  · exact ⟨1, by simp, by ext i; fin_cases i <;> simp [sl2Act_one, h12.1, h12.2]⟩
  · set w : ℂ := (v 1 : ℂ) + (v 2 : ℂ) * I
    set r : ℝ := Real.sqrt (v 1 ^ 2 + v 2 ^ 2)
    have hpos : 0 < v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle; push Not at hle
      exact h12 ⟨by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)],
                 by nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]⟩
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hnorm : ‖w‖ = r := by rw [Complex.norm_def, Complex.normSq_apply]; simp [w, r, sq]
    set θ : ℝ := Complex.arg w / 2
    set z : ℂ := Complex.exp ((θ : ℂ) * I)
    have hstar : (starRingEnd ℂ) z = Complex.exp (-((θ : ℂ) * I)) := by
      rw [← Complex.exp_conj]; simp
    have hz_unit : z * (starRingEnd ℂ) z = 1 := by rw [hstar, ← Complex.exp_add]; simp
    have hz_sq : z * z = w / (r : ℂ) := by
      have harg := Complex.norm_mul_exp_arg_mul_I w; rw [hnorm] at harg
      have h2 : z * z = Complex.exp ((Complex.arg w : ℂ) * I) := by
        simp only [z, θ, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [h2, eq_div_iff (Complex.ofReal_ne_zero.mpr hr_pos.ne'), mul_comm, harg]
    let U : SL2C := ⟨!![z, 0; 0, (starRingEnd ℂ) z], by rw [Matrix.det_fin_two]; simp [hz_unit]⟩
    refine ⟨U, ?_, pauliMat_injective ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, hz_unit, mul_comm]
    · rw [pauliMat_sl2Act]
      have hwr : w * ((v 1 : ℂ) - (v 2 : ℂ) * I) = (r : ℂ) ^ 2 := by
        have hr2 : (r : ℂ) ^ 2 = ((v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ) := by
          exact_mod_cast Real.sq_sqrt hpos.le
        rw [hr2]; push_cast; simp only [w]; linear_combination -(v 2 : ℂ) ^ 2 * Complex.I_sq
      have hstar_sq : (starRingEnd ℂ) z * (starRingEnd ℂ) z = ((v 1 : ℂ) - (v 2 : ℂ) * I) / (r : ℂ) := by
        have := congr_arg (starRingEnd ℂ) hz_sq
        simp [w, sub_eq_add_neg] at this ⊢; exact this
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · linear_combination ((v 0 : ℂ) + (v 3 : ℂ)) * hz_unit
      · calc z * ((v 1 : ℂ) - (v 2 : ℂ) * I) * z = (z * z) * ((v 1 : ℂ) - (v 2 : ℂ) * I) := by ring
          _ = (w * ((v 1 : ℂ) - (v 2 : ℂ) * I)) / (r : ℂ) := by rw [hz_sq, div_mul_eq_mul_div]
          _ = (r : ℂ) := by rw [hwr, sq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      · calc (starRingEnd ℂ) z * ((v 1 : ℂ) + (v 2 : ℂ) * I) * (starRingEnd ℂ) z
            = ((starRingEnd ℂ) z * (starRingEnd ℂ) z) * w := by ring
          _ = (w * ((v 1 : ℂ) - (v 2 : ℂ) * I)) / (r : ℂ) := by rw [hstar_sq, div_mul_eq_mul_div, mul_comm]
          _ = (r : ℂ) := by rw [hwr, sq, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
      · linear_combination ((v 0 : ℂ) - (v 3 : ℂ)) * hz_unit

private lemma su2_rotate_xz_to_neg_z (w₀ r w₃ : ℝ) (hr : 0 ≤ r) :
    ∃ U : SL2C, U.1 * U.1ᴴ = 1 ∧
      sl2Act U ![w₀, r, 0, w₃] = ![w₀, 0, 0, -Real.sqrt (r ^ 2 + w₃ ^ 2)] := by
  set p : ℝ := Real.sqrt (r ^ 2 + w₃ ^ 2)
  by_cases hp0 : p = 0
  · have hsum0 : r ^ 2 + w₃ ^ 2 = 0 := by
      have := congr_arg (· ^ 2) hp0; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg w₃]
    have hw3 : w₃ = 0 := by nlinarith [sq_nonneg r, sq_nonneg w₃]
    exact ⟨1, by simp, by rw [sl2Act_one, hp0, hr0, hw3]; simp⟩
  · have hp_pos : 0 < p := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hp0)
    have hp_sq : p ^ 2 = r ^ 2 + w₃ ^ 2 := Real.sq_sqrt (by positivity)
    have hpm : 0 ≤ p - w₃ := by nlinarith [sq_nonneg r]
    have hpp : 0 ≤ p + w₃ := by nlinarith [sq_nonneg r]
    set c : ℝ := Real.sqrt ((p - w₃) / (2 * p))
    set s : ℝ := Real.sqrt ((p + w₃) / (2 * p))
    have hc2 : c ^ 2 = (p - w₃) / (2 * p) := Real.sq_sqrt (div_nonneg hpm (by linarith))
    have hs2 : s ^ 2 = (p + w₃) / (2 * p) := Real.sq_sqrt (div_nonneg hpp (by linarith))
    have hcs_add : c ^ 2 + s ^ 2 = 1 := by rw [hc2, hs2]; field_simp [hp_pos.ne']; ring
    have hcs_sub : c ^ 2 - s ^ 2 = -w₃ / p := by rw [hc2, hs2]; field_simp [hp_pos.ne']; ring
    have h2cs : 2 * c * s = r / p := by
      have hprod : (2 * c * s) ^ 2 = (r / p) ^ 2 := by
        calc (2 * c * s) ^ 2 = 4 * c ^ 2 * s ^ 2 := by ring
          _ = 4 * ((p - w₃) / (2 * p)) * ((p + w₃) / (2 * p)) := by rw [hc2, hs2]
          _ = (p ^ 2 - w₃ ^ 2) / p ^ 2 := by field_simp [hp_pos.ne']; ring
          _ = r ^ 2 / p ^ 2 := by rw [hp_sq]; ring
          _ = (r / p) ^ 2 := by ring
      have hlhs : 0 ≤ 2 * c * s := by positivity
      have hrhs : 0 ≤ r / p := div_nonneg hr hp_pos.le
      nlinarith [sq_nonneg (2 * c * s - r / p)]
    have hcs_mul : c * c + s * s = 1 := by nlinarith [hcs_add]
    let U : SL2C := ⟨!![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)], by
      rw [Matrix.det_fin_two]; simp; exact_mod_cast hcs_mul⟩
    refine ⟨U, ?_, pauliMat_injective ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · exact_mod_cast hcs_mul
      · ring
      · ring
      · exact_mod_cast (by linarith [hcs_mul] : s * s + c * c = 1)
    · rw [pauliMat_sl2Act]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, pauliMat, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
      · exact_mod_cast (by
          have h1 : (w₀ + w₃) * c ^ 2 - 2 * c * s * r + (w₀ - w₃) * s ^ 2 = w₀ - p := by
            rw [show (w₀ + w₃) * c ^ 2 - 2 * c * s * r + (w₀ - w₃) * s ^ 2 =
              w₀ * (c ^ 2 + s ^ 2) + w₃ * (c ^ 2 - s ^ 2) - (2 * c * s) * r by ring,
              hcs_add, hcs_sub, h2cs]; field_simp [hp_pos.ne']; nlinarith [hp_sq]
          linarith : (c * (w₀ + w₃) - s * r) * c - (c * r - s * (w₀ - w₃)) * s = w₀ + -p)
      · exact_mod_cast (by
          have h2 : (2 * c * s) * w₃ + r * (c ^ 2 - s ^ 2) = 0 := by
            rw [h2cs, hcs_sub]; field_simp [hp_pos.ne']; ring
          linarith : (c * (w₀ + w₃) - s * r) * s + (c * r - s * (w₀ - w₃)) * c = 0)
      · exact_mod_cast (by
          have h2 : (2 * c * s) * w₃ + r * (c ^ 2 - s ^ 2) = 0 := by
            rw [h2cs, hcs_sub]; field_simp [hp_pos.ne']; ring
          linarith : (s * (w₀ + w₃) + c * r) * c - (s * r + c * (w₀ - w₃)) * s = 0)
      · exact_mod_cast (by
          have h3 : (w₀ + w₃) * s ^ 2 + 2 * c * s * r + (w₀ - w₃) * c ^ 2 = w₀ + p := by
            rw [show (w₀ + w₃) * s ^ 2 + 2 * c * s * r + (w₀ - w₃) * c ^ 2 =
              w₀ * (c ^ 2 + s ^ 2) - w₃ * (c ^ 2 - s ^ 2) + (2 * c * s) * r by ring,
              hcs_add, hcs_sub, h2cs]; field_simp [hp_pos.ne']; nlinarith [hp_sq]
          linarith : (s * (w₀ + w₃) + c * r) * s + (s * r + c * (w₀ - w₃)) * c = w₀ + p)

/-- Constructive `SU(2)` spatial rotation aligning any 4-vector `v` to `(v₀, 0, 0, -‖v⃗‖)`. -/
theorem su2_align_neg_z (v : Fin 4 → ℝ) :
    ∃ U : SL2C, U.1 * U.1ᴴ = 1 ∧
      sl2Act U v = ![v 0, 0, 0, -Real.sqrt (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)] := by
  obtain ⟨U₁, hU₁, hv₁⟩ := su2_rotate_xy_to_x v
  obtain ⟨U₂, hU₂, hv₂⟩ := su2_rotate_xz_to_neg_z (v 0) (Real.sqrt (v 1 ^ 2 + v 2 ^ 2)) (v 3)
    (Real.sqrt_nonneg _)
  refine ⟨U₂ * U₁, ?_, ?_⟩
  · calc (U₂ * U₁).1 * (U₂ * U₁).1ᴴ = U₂.1 * (U₁.1 * U₁.1ᴴ) * U₂.1ᴴ := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hU₁, Matrix.mul_one, hU₂]
  · rw [sl2Act_mul, hv₁, hv₂, Real.sq_sqrt (by positivity)]

end
end EverythingIsALie.Spacetime.WightmanTube