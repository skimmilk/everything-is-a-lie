/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleDeriv4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 4D Haag–Ruelle Strong `L²` Convergence, Fock Isometry & Asymptotic `in`/`out` States

Proves the main **4D Haag–Ruelle Asymptotic Scattering State Theorem (`m > 0`)** via Cook's method
from `hasDerivAt_haagRuelleApproxState` and `haagRuelleApproxState_deriv_bound` (`HaagRuelleDeriv4D`):

1. **Strong `L²` Limits (`haagRuelleOut`, `haagRuelleIn`, `tendsto_haagRuelleOut`,
   `tendsto_haagRuelleIn`):**
   Cook's integral estimate gives explicit `O((1 + |t|)^{-1/2})` Cauchy tail bounds and strong
   convergence in `H` as `t → +∞` (`haagRuelleOut`) and `t → -∞` (`haagRuelleIn`).
2. **Bosonic Fock Inner Product, Orthogonality, Symmetry & Uniqueness (`haagRuelleOut_inner_eq_fock`,
   `haagRuelleIn_inner_eq_fock`, `haagRuelle_inner_ne_zero`, `haagRuelle_eq_of_oneParticle_eq`,
   `haagRuelle_filter_window_indep`, `haagRuelle_perm`):**
   The asymptotic inner products match the exact bosonic Fock permanent, distinct particle numbers
   are orthogonal, asymptotic states are symmetric under permutations of the `n` profiles, and
   depend only on the 1-particle states `haagRuelleOneParticle` (hence are independent of the smooth
   energy-momentum filter `h` and normalized time window `χ`).
3. **Scattering Matrix Elements (`haagRuelleSMatrixElem`):**
   Defines `haagRuelleSMatrixElem := ⟪haagRuelleOut ..., haagRuelleIn ...⟫_ℂ`.

## Domain of the `S`-Matrix Without Asymptotic Completeness
The `out` and `in` scattering states span dense subspaces of the ranges of the Møller wave
isometries `Ω_+ , Ω_- : ℱ → H`. Without the separate assumption of **asymptotic completeness**
(`ran Ω_+ = ran Ω_- = H`), the scattering operator `S` is defined only between these two ranges
(equivalently as `Ω_+^* Ω_- : ℱ → ℱ` via `haagRuelleSMatrixElem`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Cook's Integral Tail Bounds & Strong Convergence (`t → ±∞`) -/

private lemma cook_tail_bound_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Φ Φ' : ℝ → H} (hderiv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t) (hcont : Continuous Φ')
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t : ℝ, ‖Φ' t‖ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖Φ b - Φ a‖ ≤ 2 * C * (1 + a) ^ (-(1 : ℝ) / 2) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Φ) (f' := Φ') (a := a) (b := b)
    (fun t _ => hderiv t) (hcont.intervalIntegrable a b)
  rw [← hint]
  have h1 : ‖∫ t in a..b, Φ' t‖ ≤ ∫ t in a..b, ‖Φ' t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hF_deriv (t : ℝ) (ht : t ∈ Set.uIcc a b) :
      HasDerivAt (fun s : ℝ => -2 * C * (1 + s) ^ (-(1 : ℝ) / 2)) (C * (1 + t) ^ (-(3 : ℝ) / 2)) t := by
    have ht_nn : 0 ≤ t := by
      rw [Set.uIcc_of_le hab] at ht; exact ha.trans ht.1
    have hpos : (1 + t : ℝ) ≠ 0 := by linarith
    have hinner : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hrpow := hinner.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hpos)
    have hmul := hrpow.const_mul (-2 * C)
    have heq : -2 * C * (1 * (-(1 : ℝ) / 2) * (1 + t) ^ (-(1 : ℝ) / 2 - 1)) =
        C * (1 + t) ^ (-(3 : ℝ) / 2) := by
      rw [show (-(1 : ℝ) / 2) - 1 = -(3 : ℝ) / 2 by norm_num]; ring
    rwa [heq] at hmul
  have hrhs_cont : ContinuousOn (fun t : ℝ => C * (1 + t) ^ (-(3 : ℝ) / 2)) (Set.uIcc a b) :=
    continuousOn_const.mul ((continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
      Or.inl (by change 1 + t ≠ 0; rw [Set.uIcc_of_le hab] at ht; linarith [ha.trans ht.1]))
  have h2 : ∫ t in a..b, ‖Φ' t‖ ≤ ∫ t in a..b, C * (1 + t) ^ (-(3 : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on hab (hcont.norm.intervalIntegrable a b)
      hrhs_cont.intervalIntegrable fun t ht => ?_
    have hpos_t : 0 ≤ t := ha.trans ht.1
    simpa [abs_of_nonneg hpos_t] using hbd t
  have h3 : ∫ t in a..b, C * (1 + t) ^ (-(3 : ℝ) / 2) =
      (-2 * C * (1 + b) ^ (-(1 : ℝ) / 2)) - (-2 * C * (1 + a) ^ (-(1 : ℝ) / 2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hrhs_cont.intervalIntegrable
  have hpos_b : 0 ≤ 2 * C * (1 + b) ^ (-(1 : ℝ) / 2) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
  linarith [h1, h2, h3]

private lemma cook_tail_bound_nonpos {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Φ Φ' : ℝ → H} (hderiv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t) (hcont : Continuous Φ')
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ t : ℝ, ‖Φ' t‖ ≤ C * (1 + |t|) ^ (-(3 : ℝ) / 2))
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    ‖Φ b - Φ a‖ ≤ 2 * C * (1 - b) ^ (-(1 : ℝ) / 2) := by
  let Ψ : ℝ → H := fun s => Φ (-s)
  let Ψ' : ℝ → H := fun s => -Φ' (-s)
  have hΨ_deriv (s : ℝ) : HasDerivAt Ψ (Ψ' s) s := by
    have h1 := (hderiv (-s)).scomp s (hasDerivAt_neg s)
    simpa [Ψ, Ψ', Function.comp_def] using h1
  have hΨ'_cont : Continuous Ψ' := (hcont.comp continuous_neg).neg
  have hΨ'_bd (s : ℝ) : ‖Ψ' s‖ ≤ C * (1 + |s|) ^ (-(3 : ℝ) / 2) := by
    simpa [Ψ', norm_neg, abs_neg] using hbd (-s)
  have hres := cook_tail_bound_nonneg hΨ_deriv hΨ'_cont hC hΨ'_bd (a := -b) (b := -a) (by linarith) (by linarith)
  simp only [Ψ, neg_neg] at hres
  rw [norm_sub_rev, ← sub_eq_add_neg] at hres
  exact hres

/-- Strong `out` (`t → +∞`) asymptotic Haag–Ruelle scattering state in `H`. -/
def haagRuelleOut {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) : H :=
  limUnder atTop (haagRuelleApproxState F hm b α h χ g)

/-- Strong `in` (`t → -∞`) asymptotic Haag–Ruelle scattering state in `H`. -/
def haagRuelleIn {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) : H :=
  limUnder atBot (haagRuelleApproxState F hm b α h χ g)

/-- **4D Haag–Ruelle Strong Convergence (`t → +∞`):**
`haagRuelleApproxState F hm b α h χ g t → haagRuelleOut F hm b α h χ g` strongly in `H`. -/
theorem tendsto_haagRuelleOut {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) :
    Tendsto (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g) atTop
      (𝓝 (haagRuelleOut F.toPureWightmanField4D hm b α h χ g)) := by
  let Φ := haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g
  let Φ' := fun t : ℝ => ∑ i : Fin n, haagRuelleApproxState F.toPureWightmanField4D hm b α h
    (Function.update χ i (χ i).negDeriv) g t
  have hderiv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t :=
    fun t => hasDerivAt_haagRuelleApproxState F hm b α h χ g t
  have hcont : Continuous Φ' := continuous_finsetSum Finset.univ fun i _ =>
    continuous_iff_continuousAt.mpr fun t =>
      tendsto_evalPureStarWord F b α fun j =>
        (continuous_haagRuelleOpFn hm (h j) (Function.update χ i (χ i).negDeriv j) (g j)).continuousAt.tendsto
  obtain ⟨C, hC_nn, hbd⟩ := haagRuelleApproxState_deriv_bound F hcomm hm hmM hiso hvac b α h hh χ g
  have hcauchy : Cauchy (Filter.map Φ atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map atTop_neBot Φ, fun ε hε => ?_⟩
    let T : ℝ := (2 * C / (ε / 2)) ^ 2 + 1
    refine ⟨Φ '' Set.Ici T, Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨T, fun t ht => ⟨t, ht, rfl⟩⟩), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hT_nn : 0 ≤ T := by positivity
    have hbound (u v : ℝ) (hu : T ≤ u) (huv : u ≤ v) : ‖Φ v - Φ u‖ < ε := by
      have h1 := cook_tail_bound_nonneg hderiv hcont hC_nn hbd (hT_nn.trans hu) huv
      have hsq_pos : 0 < 1 + u := by linarith
      have hpow : (1 + u) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + u))⁻¹ := by
        rw [neg_div, Real.rpow_neg hsq_pos.le, Real.sqrt_eq_rpow]
      have hrt : 2 * C / (ε / 2) < Real.sqrt (1 + u) := by
        have hlt : (2 * C / (ε / 2)) ^ 2 < 1 + u := by dsimp only [T] at hu; linarith
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
        rwa [Real.sqrt_sq (by positivity)] at this
      calc ‖Φ v - Φ u‖ ≤ 2 * C * (Real.sqrt (1 + u))⁻¹ := by rwa [← hpow]
        _ ≤ 2 * C * (Real.sqrt (1 + u))⁻¹ := le_rfl
        _ < ε := by
          rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
          · simpa using hε
          · rw [← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr hsq_pos)]
            have h2 := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hrt
            nlinarith
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]; exact hbound s t hs hst
    · exact hbound t s ht hts
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- **4D Haag–Ruelle Strong Convergence (`t → -∞`):**
`haagRuelleApproxState F hm b α h χ g t → haagRuelleIn F hm b α h χ g` strongly in `H`. -/
theorem tendsto_haagRuelleIn {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
    (hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) :
    Tendsto (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g) atBot
      (𝓝 (haagRuelleIn F.toPureWightmanField4D hm b α h χ g)) := by
  let Φ := haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g
  let Φ' := fun t : ℝ => ∑ i : Fin n, haagRuelleApproxState F.toPureWightmanField4D hm b α h
    (Function.update χ i (χ i).negDeriv) g t
  have hderiv : ∀ t : ℝ, HasDerivAt Φ (Φ' t) t :=
    fun t => hasDerivAt_haagRuelleApproxState F hm b α h χ g t
  have hcont : Continuous Φ' := continuous_finsetSum Finset.univ fun i _ =>
    continuous_iff_continuousAt.mpr fun t =>
      tendsto_evalPureStarWord F b α fun j =>
        (continuous_haagRuelleOpFn hm (h j) (Function.update χ i (χ i).negDeriv j) (g j)).continuousAt.tendsto
  obtain ⟨C, hC_nn, hbd⟩ := haagRuelleApproxState_deriv_bound F hcomm hm hmM hiso hvac b α h hh χ g
  have hcauchy : Cauchy (Filter.map Φ atBot) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map atBot_neBot Φ, fun ε hε => ?_⟩
    let T : ℝ := (2 * C / (ε / 2)) ^ 2 + 1
    refine ⟨Φ '' Set.Iic (-T), Filter.mem_map.mpr (Filter.mem_atBot_sets.mpr ⟨-T, fun t ht => ⟨t, ht, rfl⟩⟩), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hT_nn : 0 ≤ T := by positivity
    have hbound (u v : ℝ) (huv : u ≤ v) (hv : v ≤ -T) : ‖Φ v - Φ u‖ < ε := by
      have h1 := cook_tail_bound_nonpos hderiv hcont hC_nn hbd huv (by linarith)
      have hsq_pos : 0 < 1 - v := by linarith
      have hpow : (1 - v) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 - v))⁻¹ := by
        rw [neg_div, Real.rpow_neg hsq_pos.le, Real.sqrt_eq_rpow]
      have hrt : 2 * C / (ε / 2) < Real.sqrt (1 - v) := by
        have hlt : (2 * C / (ε / 2)) ^ 2 < 1 - v := by dsimp only [T] at hv; linarith
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
        rwa [Real.sqrt_sq (by positivity)] at this
      calc ‖Φ v - Φ u‖ ≤ 2 * C * (Real.sqrt (1 - v))⁻¹ := by rwa [← hpow]
        _ < ε := by
          rcases eq_or_lt_of_le hC_nn with rfl | hC_pos
          · simpa using hε
          · rw [← div_eq_mul_inv, div_lt_iff₀ (Real.sqrt_pos.mpr hsq_pos)]
            have h2 := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp hrt
            nlinarith
    rw [dist_eq_norm]
    rcases le_total s t with hst | hts
    · rw [norm_sub_rev]; exact hbound s t hst ht
    · exact hbound t s hts hs
  obtain ⟨L, hL⟩ := CompleteSpace.complete hcauchy
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-! ### Section 3: Bosonic Fock Inner Product, Orthogonality, Uniqueness & `S`-Matrix Elements -/

private lemma tendsto_one_add_abs_rpow_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => (1 + |t|) ^ (-r)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => (1 + |t|) ^ (-r)) atBot (𝓝 0) := by
  have htop : Tendsto (fun t : ℝ => (1 + |t|) ^ (-r)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + |t|) atTop atTop :=
      Filter.tendsto_atTop_mono (fun t : ℝ => show t ≤ 1 + |t| by linarith [le_abs_self t]) tendsto_id
    exact (tendsto_rpow_neg_atTop hr).comp h1
  have hbot : Tendsto (fun t : ℝ => (1 + |t|) ^ (-r)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => 1 + |t|) atBot atTop :=
      Filter.tendsto_atTop_mono (fun t : ℝ => show -t ≤ 1 + |t| by linarith [neg_le_abs t]) tendsto_neg_atBot_atTop
    exact (tendsto_rpow_neg_atTop hr).comp h1
  exact ⟨htop, hbot⟩

/-- **Bosonic Fock Inner Product (`out` states):**
The inner product of two `n`-particle `out` states equals the exact bosonic Fock permanent. -/
theorem haagRuelleOut_inner_eq_fock {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
    (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D) :
    ⟪haagRuelleOut F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
      haagRuelleOut F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
      ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
       haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ := by
  have hL1 := (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁).inner (𝕜 := ℂ)
    (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂)
  obtain ⟨C, hC_nn, hbd⟩ := haagRuelleApproxState_inner_bound_eq F hcomm hm hmM hiso hvac
    b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂
  have hL2 : Tendsto (fun t : ℝ =>
      ⟪haagRuelleApproxState F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ t,
        haagRuelleApproxState F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ) atTop
      (𝓝 (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa using ((tendsto_one_add_abs_rpow_neg (r := 3) (by norm_num)).1).const_mul C
  exact tendsto_nhds_unique hL1 hL2

/-- **Bosonic Fock Inner Product (`in` states):**
The inner product of two `n`-particle `in` states equals the exact bosonic Fock permanent. -/
theorem haagRuelleIn_inner_eq_fock {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
    (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D) :
    ⟪haagRuelleIn F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
      haagRuelleIn F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ =
    ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
      ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
       haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ := by
  have hL1 := (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁).inner (𝕜 := ℂ)
    (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂)
  obtain ⟨C, hC_nn, hbd⟩ := haagRuelleApproxState_inner_bound_eq F hcomm hm hmM hiso hvac
    b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂
  have hL2 : Tendsto (fun t : ℝ =>
      ⟪haagRuelleApproxState F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ t,
        haagRuelleApproxState F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ) atBot
      (𝓝 (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    simpa using ((tendsto_one_add_abs_rpow_neg (r := 3) (by norm_num)).2).const_mul C
  exact tendsto_nhds_unique hL1 hL2

/-- **Particle-Number Sector Orthogonality (`out` and `in` states):**
Asymptotic states of distinct particle numbers `n₁ ≠ n₂` are orthogonal in `H`. -/
theorem haagRuelle_inner_ne_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d) (h₁ : Fin n₁ → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d) (h₂ : Fin n₂ → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D) :
    ⟪haagRuelleOut F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
      haagRuelleOut F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ = 0 ∧
    ⟪haagRuelleIn F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
      haagRuelleIn F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ = 0 := by
  obtain ⟨C, _, hbd⟩ := haagRuelleApproxState_inner_bound_ne F hcomm hm hmM hiso hvac hne
    b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂
  have hdec := tendsto_one_add_abs_rpow_neg (r := 3 / 2) (by norm_num)
  have hbd' (t : ℝ) : ‖⟪haagRuelleApproxState F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ t,
      haagRuelleApproxState F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ t⟫_ℂ - 0‖ ≤
      C * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    simpa [neg_div] using hbd t
  constructor
  · exact tendsto_nhds_unique
      ((tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁).inner (𝕜 := ℂ)
       (tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbd'
        (by simpa using hdec.1.const_mul C)))
  · exact tendsto_nhds_unique
      ((tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁).inner (𝕜 := ℂ)
       (tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂))
      (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbd'
        (by simpa using hdec.2.const_mul C)))

private lemma eq_of_inner_four_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u v : H} {L : ℂ} (h1 : ⟪u, u⟫_ℂ = L) (h2 : ⟪u, v⟫_ℂ = L) (h3 : ⟪v, u⟫_ℂ = L) (h4 : ⟪v, v⟫_ℂ = L) :
    u = v := by
  have hsq : ⟪u - v, u - v⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]; ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hsq)

/-- **1-Particle Uniqueness of Asymptotic States (`haagRuelle_eq_of_oneParticle_eq`):**
Whenever two `n`-tuple choices `(b₁, α₁, h₁, χ₁, g₁)` and `(b₂, α₂, h₂, χ₂, g₂)` produce the
same 1-particle states `haagRuelleOneParticle` slot-by-slot, their `out` states are identical AND
their `in` states are identical! -/
theorem haagRuelle_eq_of_oneParticle_eq {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
    (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
    (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D)
    (h1p : ∀ i : Fin n,
      haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i) =
      haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ i) (α₂ i) (h₂ i) (χ₂ i) (g₂ i)) :
    haagRuelleOut F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ =
      haagRuelleOut F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ ∧
    haagRuelleIn F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁ =
      haagRuelleIn F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂ := by
  let L : ℂ := ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
    ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
     haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ (σ i)) (α₁ (σ i)) (h₁ (σ i)) (χ₁ (σ i)) (g₁ (σ i))⟫_ℂ
  constructor
  · refine eq_of_inner_four_eq (L := L)
      (haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₁ α₁ h₁ hh₁ χ₁ g₁)
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂).trans
        (by simp_rw [← h1p]; rfl))
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂ b₁ α₁ h₁ hh₁ χ₁ g₁).trans
        (by simp_rw [← h1p]; rfl))
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂ b₂ α₂ h₂ hh₂ χ₂ g₂).trans
        (by simp_rw [← h1p]; rfl))
  · refine eq_of_inner_four_eq (L := L)
      (haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₁ α₁ h₁ hh₁ χ₁ g₁)
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂).trans
        (by simp_rw [← h1p]; rfl))
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂ b₁ α₁ h₁ hh₁ χ₁ g₁).trans
        (by simp_rw [← h1p]; rfl))
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b₂ α₂ h₂ hh₂ χ₂ g₂ b₂ α₂ h₂ hh₂ χ₂ g₂).trans
        (by simp_rw [← h1p]; rfl))

/-- **Filter & Time-Window Independence (`haagRuelle_filter_window_indep`):**
If two mass-shell filters `h₁, h₂` agree on the upper mass hyperboloid `H_m⁺` and two smooth time
windows `χ₁, χ₂` have equal total integral `∫ χ₁ = ∫ χ₂`, then their `out` and `in` scattering
states coincide identically. -/
theorem haagRuelle_filter_window_indep {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (h₁ h₂ : Fin n → TestFn4D) (hh₁ : ∀ i, IsMassShellFilter m M (h₁ i))
    (hh₂ : ∀ i, IsMassShellFilter m M (h₂ i))
    (h_onShell : ∀ i (q : Fin 3 → ℝ),
      minkFourierPos (h₁ i) (onShellFourMom hm q) = minkFourierPos (h₂ i) (onShellFourMom hm q))
    (χ₁ χ₂ : Fin n → TimeWindow1D)
    (hχ_int : ∀ i, (∫ s : ℝ, (χ₁ i).fn s) = ∫ s : ℝ, (χ₂ i).fn s)
    (g : Fin n → MomProfile3D) :
    haagRuelleOut F.toPureWightmanField4D hm b α h₁ χ₁ g =
      haagRuelleOut F.toPureWightmanField4D hm b α h₂ χ₂ g ∧
    haagRuelleIn F.toPureWightmanField4D hm b α h₁ χ₁ g =
      haagRuelleIn F.toPureWightmanField4D hm b α h₂ χ₂ g := by
  refine haagRuelle_eq_of_oneParticle_eq F hcomm hm hmM hiso hvac b α h₁ hh₁ χ₁ g b α h₂ hh₂ χ₂ g fun i => ?_
  dsimp only [haagRuelleOneParticle, haagRuelleOpFn]
  have hS : MeasurableSet ({0} ∪ MassHyperboloid m ∪ UpperMassCone M) :=
    ((measurableSet_singleton 0).union (measurableSet_massHyperboloid m)).union (measurableSet_upperMassCone M)
  have hsub0 : (pureFieldOrAdj F.toPureWightmanField4D (b i) (α i)
      (schwartzConv4D (h₁ i) (covTimeSmearedPacket hm (χ₁ i) 0 (g i)) -
       schwartzConv4D (h₂ i) (covTimeSmearedPacket hm (χ₂ i) 0 (g i))) ⟨F.Ω, F.Ω_mem_domain⟩ : H) = 0 := by
    refine pureFieldOrAdj_vac_eq_zero_of_fourier_vanish F hS hiso (b i) (α i) ?_
    intro p hp
    have hlin : minkFourierPos (schwartzConv4D (h₁ i) (covTimeSmearedPacket hm (χ₁ i) 0 (g i)) -
        schwartzConv4D (h₂ i) (covTimeSmearedPacket hm (χ₂ i) 0 (g i))) p =
        minkFourierPos (schwartzConv4D (h₁ i) (covTimeSmearedPacket hm (χ₁ i) 0 (g i))) p -
        minkFourierPos (schwartzConv4D (h₂ i) (covTimeSmearedPacket hm (χ₂ i) 0 (g i))) p := by
      rw [← minkFourierPosCLE_apply, ← minkFourierPosCLE_apply, ← minkFourierPosCLE_apply, map_sub]; rfl
    rw [hlin, minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D]
    rcases hp with (rfl | hp_shell) | hp_hi
    · rw [(hh₁ i).1, (hh₂ i).1, mul_zero, mul_zero, sub_self]
    · have hpeq : p = onShellFourMom hm (spatialVec p) := by
        ext μ; fin_cases μ
        · change p 0 = onShellFourMom hm (spatialVec p) 0
          rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy spatialVec
          have hnorm : minkNormSq p = p 0 ^ 2 - (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by
            unfold minkNormSq minkDot; ring
          have hsq : p 0 ^ 2 = (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) + m ^ 2 := by linarith [hp_shell.2]
          rw [show m ^ 2 + ∑ j : Fin 3, (p j.succ) ^ 2 = p 0 ^ 2 by simp [Fin.sum_univ_three]; linarith,
            Real.sqrt_sq hp_shell.1.le]
        · simp [onShellFourMom_one, spatialVec]
        · simp [onShellFourMom_two, spatialVec]
        · simp [onShellFourMom_three, spatialVec]
      rw [hpeq, minkFourierPos_covTimeSmearedPacket_onShell, minkFourierPos_covTimeSmearedPacket_onShell,
        h_onShell i, hχ_int i, sub_self]
    · rw [(hh₁ i).2.1 p hp_hi, (hh₂ i).2.1 p hp_hi, mul_zero, mul_zero, sub_self]
  exact sub_eq_zero.mp (by
    cases hb : b i <;> simp only [pureFieldOrAdj, hb, Bool.false_eq_true, ↓reduceIte, map_sub] at hsub0 ⊢ <;> exact hsub0)

/-- **Bosonic Symmetry of Asymptotic States (`haagRuelle_perm`):**
Permuting the `n` particle labels leaves both `haagRuelleOut` and `haagRuelleIn` invariant. -/
theorem haagRuelle_perm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F)
    {n : ℕ} (τ : Equiv.Perm (Fin n)) (b : Fin n → Bool) (α : Fin n → Fin d)
    (h : Fin n → TestFn4D) (hh : ∀ i, IsMassShellFilter m M (h i))
    (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D) :
    haagRuelleOut F.toPureWightmanField4D hm (b ∘ τ) (α ∘ τ) (h ∘ τ) (χ ∘ τ) (g ∘ τ) =
      haagRuelleOut F.toPureWightmanField4D hm b α h χ g ∧
    haagRuelleIn F.toPureWightmanField4D hm (b ∘ τ) (α ∘ τ) (h ∘ τ) (χ ∘ τ) (g ∘ τ) =
      haagRuelleIn F.toPureWightmanField4D hm b α h χ g := by
  let Φ₁ (i : Fin n) : H := haagRuelleOneParticle F.toPureWightmanField4D hm (b i) (α i) (h i) (χ i) (g i)
  let L : ℂ := ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ⟪Φ₁ i, Φ₁ (σ i)⟫_ℂ
  have hperm_eq (π₁ π₂ : Equiv.Perm (Fin n)) :
      (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ⟪Φ₁ (π₁ i), Φ₁ (π₂ (σ i))⟫_ℂ) = L := by
    refine (Equiv.sum_comp (Equiv.mulLeft π₂⁻¹ |>.trans (Equiv.mulRight π₁)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (Equiv.prod_comp π₁⁻¹ fun i => ⟪Φ₁ (π₁ i), Φ₁ (π₂ ((π₂⁻¹ * σ * π₁) i))⟫_ℂ).symm.trans ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Equiv.Perm.mul_apply]
  have hhτ : ∀ i, IsMassShellFilter m M ((h ∘ τ) i) := fun i => hh (τ i)
  constructor
  · refine eq_of_inner_four_eq (L := L)
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac _ _ _ hhτ _ _ _ _ _ hhτ _ _).trans (hperm_eq τ τ))
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac _ _ _ hhτ _ _ b α h hh χ g).trans (hperm_eq τ 1))
      ((haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b α h hh χ g _ _ _ hhτ _ _).trans (hperm_eq 1 τ))
      (haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b α h hh χ g b α h hh χ g)
  · refine eq_of_inner_four_eq (L := L)
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac _ _ _ hhτ _ _ _ _ _ hhτ _ _).trans (hperm_eq τ τ))
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac _ _ _ hhτ _ _ b α h hh χ g).trans (hperm_eq τ 1))
      ((haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b α h hh χ g _ _ _ hhτ _ _).trans (hperm_eq 1 τ))
      (haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b α h hh χ g b α h hh χ g)

/-- **Scattering (`S`-Matrix) Element Between `in` and `out` Asymptotic States:**
Defined between the ranges of the Møller wave isometries `ran Ω_-` (`haagRuelleIn`) and `ran Ω_+`
(`haagRuelleOut`), i.e., matrix elements of `Ω_+^* Ω_- : ℱ → ℱ`. Without the separate assumption
of asymptotic completeness (`ran Ω_+ = ran Ω_- = H`), the `S`-matrix is defined only between these
two asymptotic subspaces and is not asserted to be unitary on all of `H`. -/
def haagRuelleSMatrixElem {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {m : ℝ} (hm : 0 < m)
    {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → Bool) (α₁ : Fin n₁ → Fin d) (h₁ : Fin n₁ → TestFn4D)
    (χ₁ : Fin n₁ → TimeWindow1D) (g₁ : Fin n₁ → MomProfile3D)
    (b₂ : Fin n₂ → Bool) (α₂ : Fin n₂ → Fin d) (h₂ : Fin n₂ → TestFn4D)
    (χ₂ : Fin n₂ → TimeWindow1D) (g₂ : Fin n₂ → MomProfile3D) : ℂ :=
  ⟪haagRuelleOut F hm b₁ α₁ h₁ χ₁ g₁, haagRuelleIn F hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
