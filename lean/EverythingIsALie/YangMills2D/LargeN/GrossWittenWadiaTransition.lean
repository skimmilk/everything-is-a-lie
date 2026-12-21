/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.YangMills2D.Continuum.SUNAreaLaw
import EverythingIsALie.YangMills2D.LargeN.UNStrongBound
import EverythingIsALie.YangMills2D.LargeN.GrossWittenWadiaSaddle
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Gross–Witten–Wadia Third-Order Phase Transition and 2D Yang–Mills Master Theorem

This module derives the exact Gross–Witten–Wadia (1980) third-order phase
transition at `'t Hooft` coupling `λ_c = 2` directly from the variational
maximization theorems of `GrossWittenWadiaStrongSaddle` and `GrossWittenWadiaSaddle`,
connects it to the finite-`N` `U(N)` Heine–Szegő determinant and strong-coupling
upper bound, and packages the complete 2D non-Abelian lattice gauge theory landmark
in `yang_mills_2d_sun_and_gww_master`.

## Main results

- `gww_variational_free_energy_eq`: for every `λ > 0`, `gwwFreeEnergy λ` is the
  unique (a.e.) variational maximum of `gwwEnergy λ` over admissible circle densities,
  with saddle average plaquette `gwwPlaquette λ`.
- `gww_third_order_phase_transition`:
  - `gwwFreeEnergy` is globally `C^2` on `(0, ∞)` (`F(2) = 1/4`, `F'(2) = -1/4`, `F''(2) = 3/8`)
    with exact 3rd-derivative jump `F_strong'''(2) - F_weak'''(2) = -3/4 - (-5/8) = -1/8 ≠ 0`,
    proving `¬ DifferentiableAt ℝ (deriv (deriv gwwFreeEnergy)) 2`.
  - Exact thermodynamic identity `deriv gwwFreeEnergy λ = -(2 / λ^2) * gwwPlaquette λ`.
  - `gwwPlaquette` is `C^1` on `(0, ∞)` (`W(2) = 1/2`, `W'(2) = -1/4`) with exact
    2nd-derivative jump `1/4 - 0 = 1/4 ≠ 0`.
  - `gwwStringTension = -log (gwwPlaquette λ) > 0` is `C^1` on `(0, ∞)` (`σ(2) = log 2`,
    `σ'(2) = 1/2`) with exact 2nd-derivative jump `-1/4 - 1/4 = -1/2 ≠ 0`.
- `uN_strong_coupling_comparison` & `gww_concrete_benchmarks`: exact finite-`N`
  `U(N)` strong-coupling free-energy comparison (`N = 1, 2` explicit Bessel bounds) and
  benchmarks at `λ = 1, 2, 4`.
- `yang_mills_2d_sun_and_gww_master`: unified flagship theorem combining all-`N`
  2D `SU(N)` area law, all-`N` `U(N)` Heine–Szegő Toeplitz Bessel determinant,
  finite-`N` strong-coupling upper bound, variational GWW saddle, and 3rd-order transition.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia

open MeasureTheory Set Filter Topology Real
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open scoped Real BigOperators

/-! ### Section 1: Gross–Witten–Wadia Free Energy, Plaquette, and String Tension -/

/-- Weak-coupling branch of the Gross–Witten–Wadia free energy (`0 < λ ≤ 2`). -/
noncomputable def gwwFreeEnergyWeak (lam : ℝ) : ℝ :=
  2 / lam - 3 / 4 - (1 / 2 : ℝ) * Real.log (2 / lam)

/-- Strong-coupling branch of the Gross–Witten–Wadia free energy (`λ ≥ 2`). -/
noncomputable def gwwFreeEnergyStrong (lam : ℝ) : ℝ :=
  1 / lam ^ 2

/-- Exact Gross–Witten–Wadia large-`N` single-plaquette free energy on `(0, ∞)`. -/
noncomputable def gwwFreeEnergy (lam : ℝ) : ℝ :=
  if lam ≤ 2 then gwwFreeEnergyWeak lam else gwwFreeEnergyStrong lam

/-- Weak-coupling branch of the Gross–Witten–Wadia average plaquette (`0 < λ ≤ 2`). -/
noncomputable def gwwPlaquetteWeak (lam : ℝ) : ℝ :=
  1 - lam / 4

/-- Strong-coupling branch of the Gross–Witten–Wadia average plaquette (`λ ≥ 2`). -/
noncomputable def gwwPlaquetteStrong (lam : ℝ) : ℝ :=
  1 / lam

/-- Exact Gross–Witten–Wadia large-`N` average plaquette on `(0, ∞)`. -/
noncomputable def gwwPlaquette (lam : ℝ) : ℝ :=
  if lam ≤ 2 then gwwPlaquetteWeak lam else gwwPlaquetteStrong lam

/-- Exact Gross–Witten–Wadia large-`N` string tension `σ(λ) = -log W(λ)`. -/
noncomputable def gwwStringTension (lam : ℝ) : ℝ :=
  -Real.log (gwwPlaquette lam)

/-- Variational characterization: for every `λ > 0`, `gwwFreeEnergy λ` is the exact
    maximum of `gwwEnergy λ` over admissible densities, attained a.e.-uniquely by the
    saddle density whose average plaquette equals `gwwPlaquette λ`. -/
theorem gww_variational_free_energy_eq {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ₀ : ℝ → ℝ,
      GWWAdmissibleDensity ρ₀ ∧
      gwwEnergy lam ρ₀ = gwwFreeEnergy lam ∧
      fourierCosMode ρ₀ 1 = gwwPlaquette lam ∧
      ∀ ρ : ℝ → ℝ, GWWAdmissibleDensity ρ →
        gwwEnergy lam ρ ≤ gwwFreeEnergy lam ∧
        (gwwEnergy lam ρ = gwwFreeEnergy lam ↔
          ∀ᵐ θ ∂(volume.restrict (Ioc (-Real.pi) Real.pi)), ρ θ = ρ₀ θ) := by
  by_cases hle : lam ≤ 2
  · refine ⟨gwwWeakDensity lam, gwwWeakDensity_admissible hlam hle, ?_, ?_, fun ρ hρ => ?_⟩
    · rw [gwwFreeEnergy, if_pos hle, gwwFreeEnergyWeak, gwwEnergy_weakDensity hlam hle]
    · rw [gwwPlaquette, if_pos hle, gwwPlaquetteWeak, gwwWeakDensity_plaquette hlam hle]
    · rw [gwwFreeEnergy, if_pos hle, gwwFreeEnergyWeak]
      exact gww_weak_coupling_maximizer hlam hle hρ
  · have hge : 2 ≤ lam := le_of_not_ge hle
    refine ⟨gwwStrongDensity lam, gwwStrongDensity_admissible hge, ?_, ?_, fun ρ hρ => ?_⟩
    · rw [gwwFreeEnergy, if_neg hle, gwwFreeEnergyStrong, gwwEnergy_strongDensity lam]
    · rw [gwwPlaquette, if_neg hle, gwwPlaquetteStrong, (gwwStrongDensity_fourierModes lam).1]
    · rw [gwwFreeEnergy, if_neg hle, gwwFreeEnergyStrong]
      exact gww_strong_coupling_maximizer hge hρ

/-! ### Section 2: Piecewise Differentiability and Jump Helpers -/

private lemma hasDerivAt_piecewise_le_of_eq {f g : ℝ → ℝ} {c d : ℝ}
    (heq : f c = g c) (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) :
    HasDerivAt (fun x => if x ≤ c then f x else g x) d c := by
  have hleft : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun x hx => by simp [Set.mem_Iic.mp hx]) (by simp)
  have hright : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) d (Ici c) c :=
    hg.hasDerivWithinAt.congr (fun x hx => by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · simp [heq]
      · simp [not_le.mpr hlt]) (by simp [heq])
  rw [hasDerivAt_iff_tendsto_slope]
  rw [hasDerivWithinAt_iff_tendsto_slope] at hleft hright
  have hunion : (Iic c \ {c}) ∪ (Ici c \ {c}) = {c}ᶜ := by
    ext x; simp only [mem_union, Set.mem_sdiff, mem_Iic, mem_Ici, mem_singleton_iff, mem_compl_iff]
    constructor
    · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
    · intro hne; rcases le_total x c with h | h
      · exact Or.inl ⟨h, hne⟩
      · exact Or.inr ⟨h, hne⟩
  rw [← hunion, nhdsWithin_union]
  exact hleft.sup hright

private lemma hasDerivAt_piecewise_le_pos {f g f' g' : ℝ → ℝ} {c : ℝ}
    (heq : f c = g c) (heq' : f' c = g' c)
    (hf : ∀ x > 0, HasDerivAt f (f' x) x) (hg : ∀ x > 0, HasDerivAt g (g' x) x)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => if t ≤ c then f t else g t) (if x ≤ c then f' x else g' x) x := by
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · rw [if_pos hlt.le]
    refine (hf x hx).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    simp [le_of_lt (mem_Iio.mp ht)]
  · rw [if_pos le_rfl]
    exact hasDerivAt_piecewise_le_of_eq heq (hf x hx) (heq' ▸ hg x hx)
  · rw [if_neg (not_le.mpr hgt)]
    refine (hg x hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t ht
    simp [not_le.mpr (mem_Ioi.mp ht)]

private lemma not_differentiableAt_piecewise_le {f g : ℝ → ℝ} {c df dg : ℝ}
    (heq : f c = g c) (hf : HasDerivAt f df c) (hg : HasDerivAt g dg c) (hne : df ≠ dg) :
    ¬ DifferentiableAt ℝ (fun x => if x ≤ c then f x else g x) c := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) df (Iic c) c :=
    hf.hasDerivWithinAt.congr (fun x hx => by simp [Set.mem_Iic.mp hx]) (by simp)
  have hright : HasDerivWithinAt (fun x => if x ≤ c then f x else g x) dg (Ici c) c :=
    hg.hasDerivWithinAt.congr (fun x hx => by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hlt
      · simp [heq]
      · simp [not_le.mpr hlt]) (by simp [heq])
  have h1 : deriv (fun x => if x ≤ c then f x else g x) c = df :=
    (uniqueDiffWithinAt_Iic c).eq_deriv _ hd.hasDerivWithinAt hleft
  have h2 : deriv (fun x => if x ≤ c then f x else g x) c = dg :=
    (uniqueDiffWithinAt_Ici c).eq_deriv _ hd.hasDerivWithinAt hright
  exact hne (h1.symm.trans h2)

private lemma continuousOn_piecewise_le_Ioi_split {f g : ℝ → ℝ} {c : ℝ}
    (heq : f c = g c) (hf : ContinuousOn f (Iic c ∩ Ioi 0)) (hg : ContinuousOn g (Ici c ∩ Ioi 0)) :
    ContinuousOn (fun x => if x ≤ c then f x else g x) (Ioi 0) := by
  intro x hx
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · have hmem : Iic c ∩ Ioi 0 ∈ 𝓝 x :=
      inter_mem (Iic_mem_nhds hlt) (Ioi_mem_nhds (mem_Ioi.mp hx))
    have hca : ContinuousAt f x := (hf x ⟨hlt.le, hx⟩).continuousAt hmem
    refine hca.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
    simp [le_of_lt (mem_Iio.mp ht)]
  · have hcl : ContinuousWithinAt (fun t => if t ≤ x then f t else g t) (Iic x ∩ Ioi 0) x :=
      (hf x ⟨self_mem_Iic, hx⟩).congr (fun t ht => by simp [mem_Iic.mp ht.1]) (by simp)
    have hcr : ContinuousWithinAt (fun t => if t ≤ x then f t else g t) (Ici x ∩ Ioi 0) x :=
      (hg x ⟨self_mem_Ici, hx⟩).congr (fun t ht => by
        rcases eq_or_lt_of_le (mem_Ici.mp ht.1) with rfl | hlt
        · simp [heq]
        · simp [not_le.mpr hlt]) (by simp [heq])
    have hunion : (Iic x ∩ Ioi 0) ∪ (Ici x ∩ Ioi 0) = Ioi 0 := by
      ext t; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici, mem_Ioi]
      exact ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h,
        fun h => by rcases le_total t x with hle | hge; exact Or.inl ⟨hle, h⟩; exact Or.inr ⟨hge, h⟩⟩
    rw [ContinuousWithinAt, ← hunion, nhdsWithin_union]
    exact Tendsto.sup hcl hcr
  · have hmem : Ici c ∩ Ioi 0 ∈ 𝓝 x :=
      inter_mem (Ici_mem_nhds hgt) (Ioi_mem_nhds (mem_Ioi.mp hx))
    have hca : ContinuousAt g x := (hg x ⟨hgt.le, hx⟩).continuousAt hmem
    refine hca.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [not_le.mpr hgt])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht
    simp [not_le.mpr (mem_Ioi.mp ht)]

private lemma continuousOn_piecewise_le_Ioi {f g : ℝ → ℝ} {c : ℝ}
    (heq : f c = g c) (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (fun x => if x ≤ c then f x else g x) (Ioi 0) :=
  continuousOn_piecewise_le_Ioi_split heq (hf.mono inter_subset_right) (hg.mono inter_subset_right)

/-! ### Section 3: Exact Derivatives of `gwwFreeEnergy`, `gwwPlaquette`, and `gwwStringTension` -/

private lemma hasDerivAt_inv_pow {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => (1 : ℝ) / t ^ k) (-(k : ℝ) / x ^ (k + 1)) x := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
  have h1 := (hasDerivAt_const x (1 : ℝ)).div hpow (pow_ne_zero k hx)
  refine h1.congr_deriv ?_
  cases k with
  | zero => simp
  | succ m =>
    have hpow_ne : x ^ (m + 1) ≠ 0 := pow_ne_zero _ hx
    have hpow_ne2 : x ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hx
    simp only [Nat.add_sub_cancel]
    field_simp [hx, hpow_ne, hpow_ne2]
    ring

private lemma hasDerivAt_const_div_pow {c : ℝ} {k : ℕ} {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => c / t ^ k) (-c * (k : ℝ) / x ^ (k + 1)) x := by
  have h := (hasDerivAt_inv_pow (k := k) hx).const_mul c
  have hfn : (fun t : ℝ => c * (1 / t ^ k)) = fun t => c / t ^ k := funext fun t => by ring
  rw [hfn] at h
  exact h.congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyWeak {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt gwwFreeEnergyWeak (-2 / lam ^ 2 + 1 / (2 * lam)) lam := by
  unfold gwwFreeEnergyWeak
  have h1 : HasDerivAt (fun t : ℝ => 2 / t) (-2 / lam ^ 2) lam := by
    have h := hasDerivAt_const_div_pow (c := 2) (k := 1) hlam.ne'
    have hfn : (fun t : ℝ => (2 : ℝ) / t ^ 1) = fun t => 2 / t := funext fun t => by ring
    rw [hfn] at h; exact h.congr_deriv (by ring)
  have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (2 / t)) (-1 / (2 * lam)) lam :=
    ((h1.log (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hlam.ne'])
  exact ((h1.sub_const (3 / 4 : ℝ)).sub h2).congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyWeak' {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => -2 / t ^ 2 + 1 / (2 * t)) (4 / lam ^ 3 - 1 / (2 * lam ^ 2)) lam := by
  have h1 := hasDerivAt_const_div_pow (c := -2) (k := 2) hlam.ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 / (2 * t)) (-1 / (2 * lam ^ 2)) lam := by
    have h := hasDerivAt_const_div_pow (c := (1 / 2 : ℝ)) (k := 1) hlam.ne'
    have hfn : (fun t : ℝ => (1 / 2 : ℝ) / t ^ 1) = fun t => 1 / (2 * t) := funext fun t => by ring
    rw [hfn] at h; exact h.congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyWeak'' {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => 4 / t ^ 3 - 1 / (2 * t ^ 2)) (-12 / lam ^ 4 + 1 / lam ^ 3) lam := by
  have h1 := hasDerivAt_const_div_pow (c := 4) (k := 3) hlam.ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 / (2 * t ^ 2)) (-1 / lam ^ 3) lam := by
    have h := hasDerivAt_const_div_pow (c := (1 / 2 : ℝ)) (k := 2) hlam.ne'
    have hfn : (fun t : ℝ => (1 / 2 : ℝ) / t ^ 2) = fun t => 1 / (2 * t ^ 2) := funext fun t => by ring
    rw [hfn] at h; exact h.congr_deriv (by ring)
  exact (h1.sub h2).congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyStrong {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt gwwFreeEnergyStrong (-2 / lam ^ 3) lam :=
  (hasDerivAt_inv_pow (k := 2) hlam.ne').congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyStrong' {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => -2 / t ^ 3) (6 / lam ^ 4) lam :=
  (hasDerivAt_const_div_pow (c := -2) (k := 3) hlam.ne').congr_deriv (by ring)

private lemma hasDerivAt_gwwFreeEnergyStrong'' {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t : ℝ => 6 / t ^ 4) (-24 / lam ^ 5) lam :=
  (hasDerivAt_const_div_pow (c := 6) (k := 4) hlam.ne').congr_deriv (by ring)

lemma gwwPlaquette_bounds {lam : ℝ} (hlam : 0 < lam) :
    0 < gwwPlaquette lam ∧ gwwPlaquette lam < 1 := by
  unfold gwwPlaquette gwwPlaquetteWeak gwwPlaquetteStrong
  split_ifs with hle
  · exact ⟨by linarith, by linarith⟩
  · have hgt : 2 < lam := lt_of_not_ge hle
    exact ⟨by positivity, (div_lt_one hlam).mpr (by linarith)⟩

lemma gwwStringTension_pos {lam : ℝ} (hlam : 0 < lam) : 0 < gwwStringTension lam := by
  have ⟨h0, h1⟩ := gwwPlaquette_bounds hlam
  unfold gwwStringTension
  linarith [Real.log_neg h0 h1]

/-- Exact Gross–Witten–Wadia third-order phase transition theorem at `λ_c = 2`. -/
theorem gww_third_order_phase_transition :
    ContDiffOn ℝ 2 gwwFreeEnergy (Ioi 0) ∧
    gwwFreeEnergy 2 = 1 / 4 ∧
    deriv gwwFreeEnergy 2 = -(1 / 4) ∧
    deriv (deriv gwwFreeEnergy) 2 = 3 / 8 ∧
    deriv^[3] gwwFreeEnergyWeak 2 = -(5 / 8) ∧
    deriv^[3] gwwFreeEnergyStrong 2 = -(3 / 4) ∧
    ¬ DifferentiableAt ℝ (deriv (deriv gwwFreeEnergy)) 2 ∧
    (∀ lam : ℝ, 0 < lam → deriv gwwFreeEnergy lam = -(2 / lam ^ 2) * gwwPlaquette lam) ∧
    ContDiffOn ℝ 1 gwwPlaquette (Ioi 0) ∧
    gwwPlaquette 2 = 1 / 2 ∧
    deriv gwwPlaquette 2 = -(1 / 4) ∧
    deriv^[2] gwwPlaquetteWeak 2 = 0 ∧
    deriv^[2] gwwPlaquetteStrong 2 = 1 / 4 ∧
    ¬ DifferentiableAt ℝ (deriv gwwPlaquette) 2 ∧
    (∀ lam : ℝ, 0 < lam → 0 < gwwStringTension lam) ∧
    ContDiffOn ℝ 1 gwwStringTension (Ioi 0) ∧
    gwwStringTension 2 = Real.log 2 ∧
    deriv gwwStringTension 2 = 1 / 2 ∧
    deriv (deriv (fun lam => -Real.log (gwwPlaquetteWeak lam))) 2 = 1 / 4 ∧
    deriv (deriv (fun lam => -Real.log (gwwPlaquetteStrong lam))) 2 = -(1 / 4) ∧
    ¬ DifferentiableAt ℝ (deriv gwwStringTension) 2 := by
  -- 1. First and second derivatives of `gwwFreeEnergy` on `Ioi 0`
  let F1 : ℝ → ℝ := fun lam => if lam ≤ 2 then -2 / lam ^ 2 + 1 / (2 * lam) else -2 / lam ^ 3
  let F2 : ℝ → ℝ := fun lam => if lam ≤ 2 then 4 / lam ^ 3 - 1 / (2 * lam ^ 2) else 6 / lam ^ 4
  have hF_d1 : ∀ lam > 0, HasDerivAt gwwFreeEnergy (F1 lam) lam := fun lam hlam =>
    hasDerivAt_piecewise_le_pos (by simp [gwwFreeEnergyWeak, gwwFreeEnergyStrong]; norm_num)
      (by norm_num) (fun _ h => hasDerivAt_gwwFreeEnergyWeak h)
      (fun _ h => hasDerivAt_gwwFreeEnergyStrong h) hlam
  have hF_d2 : ∀ lam > 0, HasDerivAt F1 (F2 lam) lam := fun lam hlam =>
    hasDerivAt_piecewise_le_pos (by norm_num) (by norm_num)
      (fun _ h => hasDerivAt_gwwFreeEnergyWeak' h)
      (fun _ h => hasDerivAt_gwwFreeEnergyStrong' h) hlam
  have hF_deriv_eq : ∀ lam > 0, deriv gwwFreeEnergy lam = F1 lam :=
    fun lam hlam => (hF_d1 lam hlam).deriv
  have hF_deriv2_eq : ∀ lam > 0, deriv (deriv gwwFreeEnergy) lam = F2 lam := fun lam hlam => by
    have hcongr : deriv gwwFreeEnergy =ᶠ[𝓝 lam] F1 := by
      filter_upwards [Ioi_mem_nhds hlam] with t ht; exact hF_deriv_eq t ht
    rw [hcongr.deriv_eq, (hF_d2 lam hlam).deriv]
  have hF2_cont : ContinuousOn F2 (Ioi 0) :=
    continuousOn_piecewise_le_Ioi (by norm_num)
      (ContinuousOn.sub (continuousOn_const.div (continuousOn_pow 3) fun x hx => pow_ne_zero 3 (ne_of_gt hx))
        (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2))
          fun x hx => mul_ne_zero two_ne_zero (pow_ne_zero 2 (ne_of_gt hx))))
      (continuousOn_const.div (continuousOn_pow 4) fun x hx => pow_ne_zero 4 (ne_of_gt hx))
  have hF_c2 : ContDiffOn ℝ 2 gwwFreeEnergy (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hF_d1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hcd1 : ContDiffOn ℝ 1 F1 (Ioi 0) := by
      rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (hF_d2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hF2_cont.congr fun x hx => (hF_d2 x hx).deriv
    exact hcd1.congr fun x hx => hF_deriv_eq x hx
  have hF_not_d3 : ¬ DifferentiableAt ℝ (deriv (deriv gwwFreeEnergy)) 2 := by
    have hcongr : deriv (deriv gwwFreeEnergy) =ᶠ[𝓝 (2 : ℝ)] F2 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht; exact hF_deriv2_eq t ht
    rw [hcongr.differentiableAt_iff]
    exact not_differentiableAt_piecewise_le (df := -(5 / 8 : ℝ)) (dg := -(3 / 4 : ℝ)) (by norm_num)
      ((hasDerivAt_gwwFreeEnergyWeak'' (by norm_num : (0 : ℝ) < 2)).congr_deriv (by norm_num))
      ((hasDerivAt_gwwFreeEnergyStrong'' (by norm_num : (0 : ℝ) < 2)).congr_deriv (by norm_num))
      (by norm_num)
  -- 2. Branch 3rd derivatives at `λ_c = 2`
  have hFw3 : deriv^[3] gwwFreeEnergyWeak 2 = -(5 / 8) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h1 : deriv gwwFreeEnergyWeak =ᶠ[𝓝 (2 : ℝ)] fun t => -2 / t ^ 2 + 1 / (2 * t) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht
      exact (hasDerivAt_gwwFreeEnergyWeak ht).deriv
    have h2 : deriv (deriv gwwFreeEnergyWeak) =ᶠ[𝓝 (2 : ℝ)] fun t => 4 / t ^ 3 - 1 / (2 * t ^ 2) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht
      have hloc : deriv gwwFreeEnergyWeak =ᶠ[𝓝 t] fun s => -2 / s ^ 2 + 1 / (2 * s) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hasDerivAt_gwwFreeEnergyWeak hs).deriv
      rw [hloc.deriv_eq, (hasDerivAt_gwwFreeEnergyWeak' ht).deriv]
    rw [h2.deriv_eq, (hasDerivAt_gwwFreeEnergyWeak'' (by norm_num : (0 : ℝ) < 2)).deriv]; norm_num
  have hFs3 : deriv^[3] gwwFreeEnergyStrong 2 = -(3 / 4) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h2 : deriv (deriv gwwFreeEnergyStrong) =ᶠ[𝓝 (2 : ℝ)] fun t => 6 / t ^ 4 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht
      have hloc : deriv gwwFreeEnergyStrong =ᶠ[𝓝 t] fun s => -2 / s ^ 3 := by
        filter_upwards [Ioi_mem_nhds ht] with s hs; exact (hasDerivAt_gwwFreeEnergyStrong hs).deriv
      rw [hloc.deriv_eq, (hasDerivAt_gwwFreeEnergyStrong' ht).deriv]
    rw [h2.deriv_eq, (hasDerivAt_gwwFreeEnergyStrong'' (by norm_num : (0 : ℝ) < 2)).deriv]; norm_num
  -- 3. Thermodynamic identity `F'(λ) = -(2 / λ^2) W(λ)`
  have hthermo : ∀ lam > 0, deriv gwwFreeEnergy lam = -(2 / lam ^ 2) * gwwPlaquette lam := by
    intro lam hlam
    rw [hF_deriv_eq lam hlam]; dsimp only [F1]; unfold gwwPlaquette gwwPlaquetteWeak gwwPlaquetteStrong
    split_ifs
    · field_simp [hlam.ne']; ring
    · field_simp [hlam.ne']
  -- 4. Plaquette `C^1` and 2nd-derivative kink at `λ_c = 2`
  let W1 : ℝ → ℝ := fun lam => if lam ≤ 2 then -(1 / 4 : ℝ) else -1 / lam ^ 2
  have hWw_d1 : ∀ lam : ℝ, HasDerivAt gwwPlaquetteWeak (-(1 / 4)) lam := fun lam => by
    unfold gwwPlaquetteWeak
    exact ((hasDerivAt_const lam (1 : ℝ)).sub ((hasDerivAt_id lam).div_const 4)).congr_deriv (by ring)
  have hWs_d1 : ∀ lam > 0, HasDerivAt gwwPlaquetteStrong (-1 / lam ^ 2) lam := fun lam hlam => by
    unfold gwwPlaquetteStrong
    have h := hasDerivAt_inv_pow (k := 1) hlam.ne'
    have hfn : (fun t : ℝ => (1 : ℝ) / t ^ 1) = fun t => 1 / t := funext fun t => by ring
    rw [hfn] at h
    exact h.congr_deriv (by ring)
  have hW_d1 : ∀ lam > 0, HasDerivAt gwwPlaquette (W1 lam) lam := fun lam hlam =>
    hasDerivAt_piecewise_le_pos (by norm_num [gwwPlaquetteWeak, gwwPlaquetteStrong]) (by norm_num)
      (fun t _ => hWw_d1 t) hWs_d1 hlam
  have hW_deriv_eq : ∀ lam > 0, deriv gwwPlaquette lam = W1 lam :=
    fun lam hlam => (hW_d1 lam hlam).deriv
  have hW1_cont : ContinuousOn W1 (Ioi 0) :=
    continuousOn_piecewise_le_Ioi (by norm_num) continuousOn_const
      (continuousOn_const.div (continuousOn_pow 2) fun x hx => pow_ne_zero 2 (ne_of_gt hx))
  have hW_c1 : ContDiffOn ℝ 1 gwwPlaquette (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hW_d1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]; exact hW1_cont.congr fun x hx => hW_deriv_eq x hx
  have hWs_d2 : ∀ lam > 0, HasDerivAt (fun t : ℝ => -1 / t ^ 2) (2 / lam ^ 3) lam := fun lam hlam => by
    have h := (hasDerivAt_inv_pow (k := 2) hlam.ne').const_mul (-1)
    have hfn : (fun t : ℝ => -1 * (1 / t ^ 2)) = fun t => -1 / t ^ 2 := funext fun t => by ring
    rw [hfn] at h; exact h.congr_deriv (by ring)
  have hW_not_d2 : ¬ DifferentiableAt ℝ (deriv gwwPlaquette) 2 := by
    have hcongr : deriv gwwPlaquette =ᶠ[𝓝 (2 : ℝ)] W1 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht; exact hW_deriv_eq t ht
    rw [hcongr.differentiableAt_iff]
    exact not_differentiableAt_piecewise_le (df := (0 : ℝ)) (dg := (1 / 4 : ℝ)) (by norm_num)
      (hasDerivAt_const (2 : ℝ) (-(1 / 4 : ℝ)))
      ((hWs_d2 2 (by norm_num)).congr_deriv (by norm_num)) (by norm_num)
  have hWw2 : deriv^[2] gwwPlaquetteWeak 2 = 0 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h1 : deriv gwwPlaquetteWeak = fun _ => -(1 / 4 : ℝ) := funext fun t => (hWw_d1 t).deriv
    rw [h1, deriv_const]
  have hWs2 : deriv^[2] gwwPlaquetteStrong 2 = 1 / 4 := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    have h1 : deriv gwwPlaquetteStrong =ᶠ[𝓝 (2 : ℝ)] fun t => -1 / t ^ 2 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht; exact (hWs_d1 t ht).deriv
    rw [h1.deriv_eq, (hWs_d2 2 (by norm_num)).deriv]; norm_num
  -- 5. String tension `C^1` and 2nd-derivative kink at `λ_c = 2`
  let S1 : ℝ → ℝ := fun lam => if lam ≤ 2 then 1 / (4 - lam) else 1 / lam
  have hSw_d1 : ∀ lam < 4, HasDerivAt (fun t => -Real.log (gwwPlaquetteWeak t)) (1 / (4 - lam)) lam := by
    intro lam hlam4
    have hpos : 0 < gwwPlaquetteWeak lam := by unfold gwwPlaquetteWeak; linarith
    refine ((hWw_d1 lam).log hpos.ne').neg.congr_deriv ?_
    unfold gwwPlaquetteWeak; field_simp [show (4 - lam : ℝ) ≠ 0 by linarith]
  have hSs_d1 : ∀ lam > 0, HasDerivAt (fun t => -Real.log (gwwPlaquetteStrong t)) (1 / lam) lam := by
    intro lam hlam
    have hpos : 0 < gwwPlaquetteStrong lam := by unfold gwwPlaquetteStrong; positivity
    refine ((hWs_d1 lam hlam).log hpos.ne').neg.congr_deriv ?_
    unfold gwwPlaquetteStrong; field_simp [hlam.ne']
  have hS_d1 : ∀ lam > 0, HasDerivAt gwwStringTension (S1 lam) lam := by
    intro lam hlam
    have hpos : 0 < gwwPlaquette lam := (gwwPlaquette_bounds hlam).1
    refine ((hW_d1 lam hlam).log hpos.ne').neg.congr_deriv ?_
    dsimp only [W1, S1]; unfold gwwPlaquette gwwPlaquetteWeak gwwPlaquetteStrong
    split_ifs with hle
    · field_simp [show (4 - lam : ℝ) ≠ 0 by linarith]
    · field_simp [hlam.ne']
  have hS_deriv_eq : ∀ lam > 0, deriv gwwStringTension lam = S1 lam :=
    fun lam hlam => (hS_d1 lam hlam).deriv
  have hS_c1 : ContDiffOn ℝ 1 gwwStringTension (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hS_d1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    have hS1_cont : ContinuousOn S1 (Ioi 0) :=
      continuousOn_piecewise_le_Ioi_split (by norm_num)
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun x hx => by linarith [mem_Iic.mp hx.1])
        (continuousOn_const.div continuousOn_id fun x hx => ne_of_gt (mem_Ioi.mp hx.2))
    exact hS1_cont.congr fun x hx => hS_deriv_eq x hx
  have hSw_d2 : HasDerivAt (fun t : ℝ => 1 / (4 - t)) (1 / 4) 2 := by
    have h := (hasDerivAt_const (2 : ℝ) (1 : ℝ)).div ((hasDerivAt_const (2 : ℝ) (4 : ℝ)).sub (hasDerivAt_id 2))
      (by norm_num)
    exact h.congr_deriv (by norm_num)
  have hSs_d2 : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / 4)) 2 := by
    have h := hasDerivAt_inv_pow (k := 1) (by norm_num : (2 : ℝ) ≠ 0)
    have hfn : (fun t : ℝ => (1 : ℝ) / t ^ 1) = fun t => 1 / t := funext fun t => by ring
    rw [hfn] at h; exact h.congr_deriv (by norm_num)
  have hS_not_d2 : ¬ DifferentiableAt ℝ (deriv gwwStringTension) 2 := by
    have hcongr : deriv gwwStringTension =ᶠ[𝓝 (2 : ℝ)] S1 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht; exact hS_deriv_eq t ht
    rw [hcongr.differentiableAt_iff]
    exact not_differentiableAt_piecewise_le (by norm_num) hSw_d2 hSs_d2 (by norm_num)
  have hSw2_val : deriv (deriv (fun lam => -Real.log (gwwPlaquetteWeak lam))) 2 = 1 / 4 := by
    have h1 : deriv (fun lam => -Real.log (gwwPlaquetteWeak lam)) =ᶠ[𝓝 (2 : ℝ)] fun t => 1 / (4 - t) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (2 : ℝ) < 4)] with t ht; exact (hSw_d1 t ht).deriv
    rw [h1.deriv_eq, hSw_d2.deriv]
  have hSs2_val : deriv (deriv (fun lam => -Real.log (gwwPlaquetteStrong lam))) 2 = -(1 / 4) := by
    have h1 : deriv (fun lam => -Real.log (gwwPlaquetteStrong lam)) =ᶠ[𝓝 (2 : ℝ)] fun t => 1 / t := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 2)] with t ht; exact (hSs_d1 t ht).deriv
    rw [h1.deriv_eq, hSs_d2.deriv]
  refine ⟨hF_c2, ?_, ?_, ?_, hFw3, hFs3, hF_not_d3, hthermo, hW_c1, ?_, ?_, hWw2, hWs2,
    hW_not_d2, fun lam hlam => gwwStringTension_pos hlam, hS_c1, ?_, ?_, hSw2_val, hSs2_val, hS_not_d2⟩
  · simp [gwwFreeEnergy, gwwFreeEnergyWeak]; norm_num
  · rw [hF_deriv_eq 2 (by norm_num)]; simp [F1]; norm_num
  · rw [hF_deriv2_eq 2 (by norm_num)]; simp [F2]; norm_num
  · simp [gwwPlaquette, gwwPlaquetteWeak]; norm_num
  · rw [hW_deriv_eq 2 (by norm_num)]; simp [W1]
  · simp only [gwwStringTension, gwwPlaquette, gwwPlaquetteWeak, le_refl, ↓reduceIte]
    rw [show (1 : ℝ) - 2 / 4 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  · rw [hS_deriv_eq 2 (by norm_num)]; simp [S1]; norm_num

/-! ### Section 4: Finite-N Strong-Coupling Comparison, Benchmarks, and Master Theorem -/

/-- Finite-`N` `U(N)` strong-coupling comparison with the large-`N` Gross–Witten–Wadia
    free energy, including explicit `N = 1` and `N = 2` Bessel benchmarks. -/
theorem uN_strong_coupling_comparison {lam : ℝ} (hlam : 2 ≤ lam) :
    (∀ N : ℕ, 1 ≤ N →
      (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < gwwFreeEnergy lam) ∧
    besselI 0 (2 / lam) < Real.exp (1 / lam ^ 2) ∧
    besselI 0 (4 / lam) ^ 2 - besselI 1 (4 / lam) ^ 2 < Real.exp (4 / lam ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  have hF_strong : gwwFreeEnergy lam = 1 / lam ^ 2 := by
    rcases eq_or_lt_of_le hlam with rfl | hgt
    · simp [gwwFreeEnergy, gwwFreeEnergyWeak]; norm_num
    · simp [gwwFreeEnergy, gwwFreeEnergyStrong, not_le.mpr hgt]
  refine ⟨fun N hN => by rw [hF_strong]; exact uNPlaqPartition_strong_free_energy_lt hN hlam0, ?_, ?_⟩
  · have h1 := uNPlaqPartition_lt_exp_sq_div_four (le_refl 1) (by positivity : (2 / lam : ℝ) ≠ 0)
    rw [(uNPlaqPartition_benchmarks (2 / lam)).1] at h1
    have halg : (2 / lam) ^ 2 / 4 = 1 / lam ^ 2 := by ring
    rwa [halg] at h1
  · have h2 := uNPlaqPartition_lt_exp_sq_div_four (by omega : 1 ≤ 2) (by positivity : (4 / lam : ℝ) ≠ 0)
    rw [(uNPlaqPartition_benchmarks (4 / lam)).2.1] at h2
    have halg : (4 / lam) ^ 2 / 4 = 4 / lam ^ 2 := by ring
    rwa [halg] at h2

/-- Concrete numerical benchmarks at `λ = 1` (weak), `λ = 2` (critical), and `λ = 4` (strong). -/
theorem gww_concrete_benchmarks :
    (gwwFreeEnergy 1 = 5 / 4 - (1 / 2 : ℝ) * Real.log 2 ∧
      gwwPlaquette 1 = 3 / 4 ∧ gwwStringTension 1 = Real.log (4 / 3)) ∧
    (gwwFreeEnergy 2 = 1 / 4 ∧
      gwwPlaquette 2 = 1 / 2 ∧ gwwStringTension 2 = Real.log 2) ∧
    (gwwFreeEnergy 4 = 1 / 16 ∧
      gwwPlaquette 4 = 1 / 4 ∧ gwwStringTension 4 = Real.log 4) := by
  have h4 : ¬ ((4 : ℝ) ≤ 2) := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [gwwFreeEnergy, gwwFreeEnergyWeak]; norm_num
  · simp [gwwPlaquette, gwwPlaquetteWeak]; norm_num
  · simp only [gwwStringTension, gwwPlaquette, gwwPlaquetteWeak, show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 4 = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  · simp [gwwFreeEnergy, gwwFreeEnergyWeak]; norm_num
  · simp [gwwPlaquette, gwwPlaquetteWeak]; norm_num
  · simp only [gwwStringTension, gwwPlaquette, gwwPlaquetteWeak, le_refl, ↓reduceIte]
    rw [show (1 : ℝ) - 2 / 4 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  · simp [gwwFreeEnergy, gwwFreeEnergyStrong, h4]; norm_num
  · simp [gwwPlaquette, gwwPlaquetteStrong, h4]
  · simp only [gwwStringTension, gwwPlaquette, gwwPlaquetteStrong, h4, ↓reduceIte]
    rw [one_div, Real.log_inv, neg_neg]

/-- Master theorem for 2D non-Abelian Lattice Gauge Theory:
    unifies the all-`N` (`N ≥ 2`) 2D `SU(N)` exact axial-gauge Wilson-loop area law,
    the all-`N` (`N ≥ 1`) `U(N)` Heine–Szegő Toeplitz Bessel determinant identity
    with `N = 1, 2, 3` benchmarks and all-`N` strong-coupling upper bound,
    the first-principles variational derivation of the Gross–Witten–Wadia large-`N`
    saddle point, and the exact third-order phase transition at `λ_c = 2`. -/
theorem yang_mills_2d_sun_and_gww_master :
    -- (1) Exact all-N (N ≥ 2) 2D SU(N) Wilson-loop area law with strictly positive string tension
    (∀ {N Lx Ly x₀ y₀ R T : ℕ}, 2 ≤ N →
      ∀ (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) {β : ℝ}, 0 < β →
        rectWilsonLoopExpectation N Lx Ly x₀ y₀ R T hx hy β =
          ((Real.exp (-(suNStringTension N β) * ((R * T : ℕ) : ℝ)) : ℝ) : ℂ) ∧
        0 < suNStringTension N β) ∧
    -- (2) Exact all-N (N ≥ 1) U(N) Heine–Szegő Toeplitz Bessel determinant + N = 1, 2, 3 benchmarks
    (∀ (N : ℕ), 1 ≤ N → ∀ (β : ℝ),
      uNPlaqPartition N β = (besselToeplitzMatrix N β).det) ∧
    (∀ β : ℝ,
      uNPlaqPartition 1 β = besselI 0 β ∧
      uNPlaqPartition 2 β = besselI 0 β ^ 2 - besselI 1 β ^ 2 ∧
      uNPlaqPartition 3 β =
        besselI 0 β ^ 3 - 2 * besselI 0 β * besselI 1 β ^ 2 -
        besselI 0 β * besselI 2 β ^ 2 + 2 * besselI 1 β ^ 2 * besselI 2 β) ∧
    -- (3) Exact all-N (N ≥ 1) finite-N strong-coupling free-energy upper bound
    (∀ (N : ℕ), 1 ≤ N → ∀ {lam : ℝ}, 2 ≤ lam →
      (1 / (N : ℝ) ^ 2) * Real.log (uNPlaqPartition N (2 * (N : ℝ) / lam)) < gwwFreeEnergy lam) ∧
    -- (4) First-principles variational derivation of the GWW large-N saddle point
    (∀ {lam : ℝ}, 0 < lam →
      ∃ ρ₀ : ℝ → ℝ, GWWAdmissibleDensity ρ₀ ∧
        gwwEnergy lam ρ₀ = gwwFreeEnergy lam ∧
        fourierCosMode ρ₀ 1 = gwwPlaquette lam ∧
        ∀ ρ : ℝ → ℝ, GWWAdmissibleDensity ρ → gwwEnergy lam ρ ≤ gwwFreeEnergy lam) ∧
    -- (5) Exact Gross–Witten–Wadia 3rd-order phase transition at λ_c = 2
    (ContDiffOn ℝ 2 gwwFreeEnergy (Ioi 0) ∧
      deriv^[3] gwwFreeEnergyWeak 2 = -(5 / 8) ∧
      deriv^[3] gwwFreeEnergyStrong 2 = -(3 / 4) ∧
      ¬ DifferentiableAt ℝ (deriv (deriv gwwFreeEnergy)) 2 ∧
      ContDiffOn ℝ 1 gwwPlaquette (Ioi 0) ∧
      ¬ DifferentiableAt ℝ (deriv gwwPlaquette) 2 ∧
      ContDiffOn ℝ 1 gwwStringTension (Ioi 0) ∧
      ¬ DifferentiableAt ℝ (deriv gwwStringTension) 2) := by
  have htr := gww_third_order_phase_transition
  refine ⟨fun {_ _ _ _ _ _ _} hN hx hy {_} hβ => ?_,
    fun N hN β => uNPlaqPartition_eq_det_besselIZ hN β,
    uNPlaqPartition_benchmarks,
    fun N hN lam hlam => (uN_strong_coupling_comparison hlam).1 N hN,
    fun hlam => ?_,
    ⟨htr.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1, htr.2.2.2.2.2.2.1,
      htr.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  · have harea := yangMills2D_suN_area_law hN hx hy hβ
    refine ⟨?_, harea.2.2.1⟩
    rw [harea.1, ← Complex.ofReal_pow, harea.2.1]
  · obtain ⟨ρ₀, hadm, hE, hP, hmax⟩ := gww_variational_free_energy_eq hlam
    exact ⟨ρ₀, hadm, hE, hP, fun ρ hρ => (hmax ρ hρ).1⟩

end EverythingIsALie.YangMills2D.GrossWittenWadia
