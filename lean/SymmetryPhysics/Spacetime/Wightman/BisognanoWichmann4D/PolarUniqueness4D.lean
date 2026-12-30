/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Uniqueness of Unbounded Antilinear Polar Decomposition via Resolvent Balakrishnan Formula

Proves a general Hilbert-space uniqueness theorem for antilinear polar decompositions
`J' ∘ B = J ∘ A` where `J, J'` are antiunitary equivalences and `A, B` are positive self-adjoint
operators on a common domain `D₀` with `A` strictly positive and equipped with the resolvent
family `R_s = (A² + s²)⁻¹` satisfying the Balakrishnan integral identity
`(2 / π) ∫₀^∞ ⟪w, R_s (A² u)⟫ ds = ⟪w, A u⟫`.

Also records the elementary 1D calculus identity `∫_{s > 0} w² / (w² + s²) ds = (π / 2) * w`
for every `w > 0`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

noncomputable section

private lemma antiunitary_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h1 : ‖J x + J y‖ = ‖y + x‖ := by rw [← map_add, J.norm_map, add_comm]
  have h2 : ‖J x - J y‖ = ‖y - x‖ := by rw [← map_sub, J.norm_map, norm_sub_rev]
  have h3 : ‖J x - Complex.I • J y‖ = ‖y - Complex.I • x‖ := by
    have hsm : Complex.I • J y = J ((-Complex.I) • y) := by rw [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg]
    rw [hsm, ← map_sub, J.norm_map]
    have heq : x - (-Complex.I) • y = Complex.I • (y - Complex.I • x) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I]; module
    rw [heq, norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖J x + Complex.I • J y‖ = ‖y + Complex.I • x‖ := by
    have hsm : Complex.I • J y = J ((-Complex.I) • y) := by rw [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg]
    rw [hsm, ← map_add, J.norm_map]
    have heq : x + (-Complex.I) • y = (-Complex.I) • (y + Complex.I • x) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I]; module
    rw [heq, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (J x) (J y),
      inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) y x]
  simp only [RCLike.I_to_complex, h1, h2, h3, h4]

private lemma hasDerivAt_arctan_div {w : ℝ} (hw : 0 < w) (s : ℝ) :
    HasDerivAt (fun t : ℝ => w * Real.arctan (t / w)) (w ^ 2 / (w ^ 2 + s ^ 2)) s := by
  have h1 : HasDerivAt (fun t : ℝ => t / w) (1 / w) s := (hasDerivAt_id s).div_const w
  have h2 := ((Real.hasDerivAt_arctan (s / w)).comp s h1).const_mul w
  have heq : w * (1 / (1 + (s / w) ^ 2) * (1 / w)) = w ^ 2 / (w ^ 2 + s ^ 2) := by
    have hpos : w ^ 2 + s ^ 2 ≠ 0 := by positivity
    rw [div_pow]; field_simp [hw.ne', hpos]
  exact heq ▸ h2

/-- Elementary Balakrishnan integral `∫_{s > 0} w² / (w² + s²) ds = (π / 2) * w` for `w > 0`. -/
lemma integral_Ioi_sq_div_sq_add_sq {w : ℝ} (hw : 0 < w) :
    ∫ s : ℝ in Set.Ioi 0, w ^ 2 / (w ^ 2 + s ^ 2) = Real.pi / 2 * w := by
  have hlim : Tendsto (fun t : ℝ => w * Real.arctan (t / w)) atTop (𝓝 (w * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hw)).const_mul w
  simpa [mul_comm, Real.arctan_zero] using
    integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun s _ => hasDerivAt_arctan_div hw s) (fun s _ => by positivity) hlim

lemma integrableOn_Ioi_sq_div_sq_add_sq {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun s : ℝ => w ^ 2 / (w ^ 2 + s ^ 2)) (Set.Ioi 0) volume := by
  have hlim : Tendsto (fun t : ℝ => w * Real.arctan (t / w)) atTop (𝓝 (w * (Real.pi / 2))) :=
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hw)).const_mul w
  exact integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hasDerivAt_arctan_div hw s) (fun s _ => by positivity) hlim

/-- Abstract antilinear polar-decomposition uniqueness for a positive self-adjoint operator `A`
admitting the resolvent family `R_s = (A² + s²)⁻¹` and Balakrishnan integral formula. -/
theorem antilinear_polar_decomposition_unique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D₀ : Submodule ℂ H} (A B : D₀ →ₗ[ℂ] H)
    (J J' : H ≃ₗᵢ⋆[ℂ] H)
    (hA_symm : ∀ u v : D₀, ⟪A u, v.1⟫_ℂ = ⟪u.1, A v⟫_ℂ)
    (hA_pos : ∀ u : D₀, 0 ≤ (⟪u.1, A u⟫_ℂ).re ∧ (⟪u.1, A u⟫_ℂ).im = 0)
    (hA_strict : ∀ u : D₀, (⟪u.1, A u⟫_ℂ).re = 0 → u.1 = 0)
    (hA_core : ∀ {χ η : H},
      (∀ u : D₀, A u ∈ D₀ → ⟪A u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) → ∃ hχ : χ ∈ D₀, A ⟨χ, hχ⟩ = η)
    (hB_symm : ∀ u v : D₀, ⟪B u, v.1⟫_ℂ = ⟪u.1, B v⟫_ℂ)
    (hB_pos : ∀ u : D₀, 0 ≤ (⟪u.1, B u⟫_ℂ).re ∧ (⟪u.1, B u⟫_ℂ).im = 0)
    (hB_sa : ∀ {χ η : H},
      (∀ u : D₀, ⟪B u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) → ∃ hχ : χ ∈ D₀, B ⟨χ, hχ⟩ = η)
    (hpol : ∀ u : D₀, J' (B u) = J (A u))
    (R : ∀ s : ℝ, 0 < s → H → H)
    (hR_symm : ∀ s (hs : 0 < s) (φ ψ : H), ⟪R s hs φ, ψ⟫_ℂ = ⟪φ, R s hs ψ⟫_ℂ)
    (hR_inv : ∀ s (hs : 0 < s) (φ : H),
      ∃ h1 : R s hs φ ∈ D₀, ∃ h2 : A ⟨R s hs φ, h1⟩ ∈ D₀,
        A ⟨A ⟨R s hs φ, h1⟩, h2⟩ + ((s ^ 2 : ℝ) : ℂ) • R s hs φ = φ)
    (hR_comm_Asq : ∀ s (hs : 0 < s) (u : D₀) (hu2 : A u ∈ D₀)
      (h1 : R s hs u.1 ∈ D₀) (h2 : A ⟨R s hs u.1, h1⟩ ∈ D₀),
      A ⟨A ⟨R s hs u.1, h1⟩, h2⟩ = R s hs (A ⟨A u, hu2⟩))
    (hBal : ∀ (u : D₀) (hu2 : A u ∈ D₀) (w : H),
      ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
        (if hs : 0 < s then ⟪w, R s hs (A ⟨A u, hu2⟩)⟫_ℂ else 0) = ⟪w, A u⟫_ℂ)
    (hdom2_dense : ∀ v : H, (∀ u : D₀, A u ∈ D₀ → ⟪u.1, v⟫_ℂ = 0) → v = 0)
    (hran_dense : ∀ v : H, (∀ u : D₀, ⟪A u, v⟫_ℂ = 0) → v = 0) :
    (∀ u : D₀, B u = A u) ∧ (∀ φ : H, J' φ = J φ) := by
  have hBB (u v : D₀) : ⟪B u, B v⟫_ℂ = ⟪A u, A v⟫_ℂ := by
    calc ⟪B u, B v⟫_ℂ = ⟪J' (B v), J' (B u)⟫_ℂ := (antiunitary_inner_eq J' _ _).symm
      _ = ⟪J (A v), J (A u)⟫_ℂ := by rw [hpol v, hpol u]
      _ = ⟪A u, A v⟫_ℂ := antiunitary_inner_eq J _ _
  have hBsq : ∀ {u : D₀} (hu2 : A u ∈ D₀),
      ∃ hBu : B u ∈ D₀, B ⟨B u, hBu⟩ = A ⟨A u, hu2⟩ := fun {u} hu2 =>
    hB_sa fun φ => by rw [hBB φ u, hA_symm φ ⟨A u, hu2⟩]
  have hR_comm_B (s : ℝ) (hs : 0 < s) (u : D₀) :
      B ⟨R s hs u.1, (hR_inv s hs u.1).1⟩ = R s hs (B u) := by
    obtain ⟨hv1, hv2, hveq⟩ := hR_inv s hs u.1
    obtain ⟨hvB, hvB2⟩ := hBsq hv2
    refine sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp ?_)
    suffices h0 : ∀ η : H, ⟪η, B ⟨R s hs u.1, hv1⟩ - R s hs (B u)⟫_ℂ = 0 from h0 _
    intro η
    obtain ⟨hξ1, hξ2, hξeq⟩ := hR_inv s hs η
    obtain ⟨hξB, hξB2⟩ := hBsq hξ2
    rw [inner_sub_right, sub_eq_zero]
    have hL : ⟪η, B ⟨R s hs u.1, hv1⟩⟫_ℂ = ⟪R s hs η, B u⟫_ℂ := by
      conv_lhs => rw [← hξeq]
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, ← hξB2,
        hB_symm ⟨B ⟨R s hs η, hξ1⟩, hξB⟩ ⟨B ⟨R s hs u.1, hv1⟩, hvB⟩,
        ← hB_symm ⟨R s hs η, hξ1⟩ ⟨R s hs u.1, hv1⟩]
      calc ⟪B ⟨R s hs η, hξ1⟩, B ⟨B ⟨R s hs u.1, hv1⟩, hvB⟩⟫_ℂ +
            ((s ^ 2 : ℝ) : ℂ) * ⟪B ⟨R s hs η, hξ1⟩, R s hs u.1⟫_ℂ
          = ⟪B ⟨R s hs η, hξ1⟩, A ⟨A ⟨R s hs u.1, hv1⟩, hv2⟩ + ((s ^ 2 : ℝ) : ℂ) • R s hs u.1⟫_ℂ := by
            rw [hvB2, inner_add_right, inner_smul_right]
        _ = ⟪B ⟨R s hs η, hξ1⟩, u.1⟫_ℂ := by rw [hveq]
        _ = ⟪R s hs η, B u⟫_ℂ := hB_symm ⟨R s hs η, hξ1⟩ u
    exact hL.trans (hR_symm s hs η (B u))
  have hAB_comm_inner (u v : D₀) (hu2 : A u ∈ D₀) (hv2 : A v ∈ D₀) :
      ⟪A u, B v⟫_ℂ = ⟪B u, A v⟫_ℂ := by
    have h1 := (hBal u hu2 (B v)).symm
    have h2 := (hBal v hv2 (B u)).symm
    rw [← inner_conj_symm (A u) (B v), h1, h2, map_mul, Complex.conj_ofReal, ← integral_conj]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    simp only [dif_pos hs']
    obtain ⟨h1v, h2v, _⟩ := hR_inv s hs' v.1
    obtain ⟨huB, huB2⟩ := hBsq hu2
    obtain ⟨hvB, hvB2⟩ := hBsq h2v
    calc (starRingEnd ℂ) ⟪B v, R s hs' (A ⟨A u, hu2⟩)⟫_ℂ
        = ⟪R s hs' (A ⟨A u, hu2⟩), B v⟫_ℂ := inner_conj_symm _ _
      _ = ⟪A ⟨A u, hu2⟩, R s hs' (B v)⟫_ℂ := hR_symm s hs' _ _
      _ = ⟪B ⟨B u, huB⟩, B ⟨R s hs' v.1, h1v⟩⟫_ℂ := by rw [huB2, ← hR_comm_B s hs' v]
      _ = ⟪B u, B ⟨B ⟨R s hs' v.1, h1v⟩, hvB⟩⟫_ℂ := hB_symm ⟨B u, huB⟩ ⟨B ⟨R s hs' v.1, h1v⟩, hvB⟩
      _ = ⟪B u, A ⟨A ⟨R s hs' v.1, h1v⟩, h2v⟩⟫_ℂ := by rw [hvB2]
      _ = ⟪B u, R s hs' (A ⟨A v, hv2⟩)⟫_ℂ := by rw [hR_comm_Asq s hs' v hv2 h1v h2v]
  have hBeq_dom2 (v : D₀) (hv2 : A v ∈ D₀) : B v = A v := by
    obtain ⟨hBv_dom, hABv⟩ := hA_core fun u hu2 => by rw [hAB_comm_inner u v hu2 hv2, hB_symm u ⟨A v, hv2⟩]
    obtain ⟨hBv_B, hBBv⟩ := hBsq hv2
    set w : D₀ := ⟨B v - A v, D₀.sub_mem hBv_dom hv2⟩
    have hsum0 : ⟪w.1, B w⟫_ℂ + ⟪w.1, A w⟫_ℂ = 0 := by
      have hB_w : B w = A ⟨A v, hv2⟩ - B ⟨A v, hv2⟩ := by
        change B (⟨B v, hBv_B⟩ - ⟨A v, hv2⟩) = _; rw [map_sub, hBBv]
      have hA_w : A w = B ⟨A v, hv2⟩ - A ⟨A v, hv2⟩ := by
        change A (⟨B v, hBv_dom⟩ - ⟨A v, hv2⟩) = _; rw [map_sub, hABv]
      rw [← inner_add_right, hB_w, hA_w, sub_add_sub_cancel', sub_self, inner_zero_right]
    have hre0 : (⟪w.1, B w⟫_ℂ).re + (⟪w.1, A w⟫_ℂ).re = 0 := by
      simpa [Complex.add_re] using congr_arg Complex.re hsum0
    exact sub_eq_zero.mp (hA_strict w (by linarith [(hB_pos w).1, (hA_pos w).1]))
  have hBeq (u : D₀) : B u = A u := by
    refine sub_eq_zero.mp (hdom2_dense (B u - A u) fun v hv2 => ?_)
    rw [inner_sub_right, ← hB_symm v u, hBeq_dom2 v hv2, hA_symm v u, sub_self]
  refine ⟨hBeq, fun φ => ?_⟩
  have hdiff : φ - J'.symm (J φ) = 0 := hran_dense (φ - J'.symm (J φ)) fun u => by
    rw [inner_sub_right, sub_eq_zero]
    calc ⟪A u, φ⟫_ℂ = ⟪J φ, J (A u)⟫_ℂ := (antiunitary_inner_eq J φ (A u)).symm
      _ = ⟪J φ, J' (A u)⟫_ℂ := by rw [← hpol u, hBeq u]
      _ = ⟪J' (J'.symm (J φ)), J' (A u)⟫_ℂ := by rw [J'.apply_symm_apply]
      _ = ⟪A u, J'.symm (J φ)⟫_ℂ := antiunitary_inner_eq J' _ _
  have hsymm : J'.symm (J φ) = φ := (sub_eq_zero.mp hdiff).symm
  simpa using congr_arg J' hsymm.symm

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
