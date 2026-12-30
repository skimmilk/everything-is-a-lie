/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNPeierls

/-!
# Uniform Periodic Long-Range Order and Sector-Conditioned Polyakov Alignment at Large `β_t`

Deduces from the 3D Peierls bounds (`LargeBetaSUNPeierls.lean`) that for all `N ≥ 2`, `N_τ ≥ 1`,
`M ≥ 2 * N + 2`, `β_s ≥ 0`, and `β_t ≥ sunBetaDeconf Nτ N βs` (anisotropic high-temperature regime
with all spatial plaquettes retained):
1. `sunPerExpect_polyakovTwoPt_re_ge_half`: uniform periodic long-range order
   `1 / 2 ≤ Re ⟨P(x) P(y)†⟩_{per, 2M}` for all `x, y ∈ (ZMod (2 * M))³`.
2. `sunPer_sectorEvent_prob_ge`: every center sector ball `sectorEvent k z` has probability
   `≥ 15 / (16 * N)` (in particular `> 0`), equal for all `k : ZMod N` by exact `ℤ_N` symmetry.
3. `sunPer_sectorCond_re_ge_half`: conditioning on `W_z ∈ B_k(ε₂)` aligns `P(x)` with `ω^k`
   uniformly in `M, x, z`: `(1 / 2) * ℙ(W_z ∈ B_k(ε₂)) ≤ Re(ω^{-k} 𝔼[P(x) · 1_{W_z ∈ B_k(ε₂)}])`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-- Event that the Polyakov holonomy at site `z` lies in `sectorBall N (sectorRadius2 N) k`. -/
def sectorEvent (Nτ M N : ℕ) [NeZero N] (k : ZMod N) (z : TorusSite (2 * M)) :
    Set (SUNTorusConfig Nτ (2 * M) N) :=
  { U | sunTorusPolyakovHol U z ∈ sectorBall N (sectorRadius2 N) k }

lemma measurableSet_sectorEvent (Nτ M N : ℕ) [NeZero Nτ] [NeZero M] [NeZero N]
    (k : ZMod N) (z : TorusSite (2 * M)) :
    MeasurableSet (sectorEvent Nτ M N k z) :=
  (isOpen_sectorBall N (sectorRadius2 N) k).measurableSet.preimage
    (continuous_sunTorusPolyakovHol z).measurable

lemma sunPerExpect_re_eq {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    (F : SUNTorusConfig Nτ L N → ℂ) (hF : Integrable (fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U) (μSUNTorus Nτ L N)) :
    (sunPerExpect Nτ L N βt βs F).re =
      sunPerExpectR Nτ L N βt βs (fun U => (F U).re) := by
  unfold sunPerExpect sunPerExpectR
  rw [Complex.div_ofReal_re]
  congr 1
  have hRe := Complex.reCLM.integral_comp_comm hF
  simpa [Complex.reCLM_apply] using hRe.symm

lemma sunPerExpectR_integrable_of_bounded {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    {f : SUNTorusConfig Nτ L N → ℝ} (hfm : AEStronglyMeasurable f (μSUNTorus Nτ L N))
    (hfb : ∃ C : ℝ, ∀ U, |f U| ≤ C) :
    Integrable (fun U => sunTorusAnisoWeight N βt βs U * f U) (μSUNTorus Nτ L N) := by
  obtain ⟨Cw, hCw⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).continuousOn
  obtain ⟨Cf, hCf⟩ := hfb
  refine Integrable.mono' (integrable_const (max Cw 0 * max Cf 0))
    ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).aestronglyMeasurable.mul hfm)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, Real.norm_eq_abs (f U)]
  exact mul_le_mul ((hCw U (Set.mem_univ _)).trans (le_max_left _ _))
    ((hCf U).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)

lemma sunPerExpectR_mono {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    {f g : SUNTorusConfig Nτ L N → ℝ}
    (hf : Integrable (fun U => sunTorusAnisoWeight N βt βs U * f U) (μSUNTorus Nτ L N))
    (hg : Integrable (fun U => sunTorusAnisoWeight N βt βs U * g U) (μSUNTorus Nτ L N))
    (hle : ∀ U, f U ≤ g U) :
    sunPerExpectR Nτ L N βt βs f ≤ sunPerExpectR Nτ L N βt βs g :=
  div_le_div_of_nonneg_right
    (integral_mono hf hg fun U => mul_le_mul_of_nonneg_left (hle U) (sunTorusAnisoWeight_pos N βt βs U).le)
    (sunPerZ_pos Nτ L N βt βs).le

lemma sunPerExpectR_const {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs c : ℝ) :
    sunPerExpectR Nτ L N βt βs (fun _ => c) = c := by
  unfold sunPerExpectR
  rw [integral_mul_const, show (∫ U, sunTorusAnisoWeight N βt βs U ∂(μSUNTorus Nτ L N)) =
    sunPerZ Nτ L N βt βs from rfl, mul_div_cancel_left₀ _ (sunPerZ_pos Nτ L N βt βs).ne']

lemma sunPerExpectR_add {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    {f g : SUNTorusConfig Nτ L N → ℝ}
    (hf : Integrable (fun U => sunTorusAnisoWeight N βt βs U * f U) (μSUNTorus Nτ L N))
    (hg : Integrable (fun U => sunTorusAnisoWeight N βt βs U * g U) (μSUNTorus Nτ L N)) :
    sunPerExpectR Nτ L N βt βs (fun U => f U + g U) =
      sunPerExpectR Nτ L N βt βs f + sunPerExpectR Nτ L N βt βs g := by
  unfold sunPerExpectR
  simp_rw [mul_add]; rw [integral_add hf hg, add_div]

lemma sunPerExpectR_sub {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    {f g : SUNTorusConfig Nτ L N → ℝ}
    (hf : Integrable (fun U => sunTorusAnisoWeight N βt βs U * f U) (μSUNTorus Nτ L N))
    (hg : Integrable (fun U => sunTorusAnisoWeight N βt βs U * g U) (μSUNTorus Nτ L N)) :
    sunPerExpectR Nτ L N βt βs (fun U => f U - g U) =
      sunPerExpectR Nτ L N βt βs f - sunPerExpectR Nτ L N βt βs g := by
  unfold sunPerExpectR
  simp_rw [mul_sub]; rw [integral_sub hf hg, sub_div]

lemma sunPerExpectR_const_mul {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs c : ℝ)
    (f : SUNTorusConfig Nτ L N → ℝ) :
    sunPerExpectR Nτ L N βt βs (fun U => c * f U) = c * sunPerExpectR Nτ L N βt βs f := by
  unfold sunPerExpectR
  have hEq : (fun U => sunTorusAnisoWeight N βt βs U * (c * f U)) =
      fun U => c * (sunTorusAnisoWeight N βt βs U * f U) := funext fun U => by ring
  rw [hEq, integral_const_mul, mul_div_assoc]

/-- Exact `ℤ_N` center-symmetry invariance of `sunPerExpectR` on `S¹_{N_τ} × (ZMod L)³`. -/
lemma sunPerExpectR_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (k : ZMod N) (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℝ) :
    sunPerExpectR Nτ L N βt βs (fun U => F (sunTorusCenterShiftME k U)) =
      sunPerExpectR Nτ L N βt βs F := by
  unfold sunPerExpectR; congr 1
  rw [← (mp_sunTorusCenterShiftME (Nτ := Nτ) (L := L) k).integral_comp'
    (g := fun U => sunTorusAnisoWeight N βt βs U * F U)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    dsimp only; rw [sunTorusAnisoWeight_centerShift])

/-- Every center sector `sectorEvent k z` has the exact same probability as `sectorEvent 0 z`. -/
lemma sunPer_sectorEvent_prob_eq {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (k : ZMod N) (z : TorusSite (2 * M)) :
    sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) =
      sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N 0 z).indicator 1) := by
  rw [← sunPerExpectR_centerShift k βt βs]
  refine congrArg (sunPerExpectR Nτ (2 * M) N βt βs) (funext fun U => ?_)
  have hIff : sunTorusCenterShiftME k U ∈ sectorEvent Nτ M N k z ↔ U ∈ sectorEvent Nτ M N 0 z := by
    simp only [sectorEvent, Set.mem_ofPred_eq, sunTorusPolyakovHol_centerShift]
    have h := sectorBall_center_mul N (sectorRadius2 N) k 0 (sunTorusPolyakovHol U z)
    simpa [add_zero] using h
  by_cases hU : U ∈ sectorEvent Nτ M N 0 z
  · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hIff.mpr hU)]; rfl
  · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU (hIff.mp h))]

/-- Uniform lower bound `15 / (16 * N) ≤ ℙ(W_z ∈ B_k(ε₂))` for all `k : ZMod N` and `z`. -/
theorem sunPer_sectorEvent_prob_ge {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (k : ZMod N) (z : TorusSite (2 * M)) :
    15 / (16 * (N : ℝ)) ≤
      sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let E_bad : Set (SUNTorusConfig Nτ (2 * M) N) :=
    { U | sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }
  have hMeasBad : MeasurableSet E_bad :=
    (isClosed_badRegion N (sectorRadius2 N)).measurableSet.preimage (continuous_sunTorusPolyakovHol z).measurable
  have hPart : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      (∑ j : ZMod N, (sectorEvent Nτ M N j z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U) +
        E_bad.indicator 1 U = 1 := fun U => by
    by_cases hBad : U ∈ E_bad
    · rw [Set.indicator_of_mem hBad, Pi.one_apply]
      have h0 : ∑ j : ZMod N, (sectorEvent Nτ M N j z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hjNot : U ∉ sectorEvent Nτ M N j z := fun hj => (not_lt.mpr (hBad j)) hj
          exact Set.indicator_of_notMem hjNot _
      linarith
    · rw [Set.indicator_of_notMem hBad, add_zero]
      simp only [E_bad, badRegion, Set.mem_ofPred_eq, not_forall, not_le] at hBad
      rcases hBad with ⟨j₀, hj₀⟩
      have hj0Mem : U ∈ sectorEvent Nτ M N j₀ z := hj₀
      rw [Finset.sum_eq_single j₀]
      · rw [Set.indicator_of_mem hj0Mem, Pi.one_apply]
      · intro j _ hne
        have hDisj := sectorBall_disjoint (ε := sectorRadius2 N) hN
          (by unfold sectorRadius2; linarith [centerDist_pos hN]) hne
        have hjNot : U ∉ sectorEvent Nτ M N j z := fun hj => Set.disjoint_left.mp hDisj hj hj₀
        exact Set.indicator_of_notMem hjNot _
      · intro hAbs; exact (hAbs (Finset.mem_univ _)).elim
  have hIntInd : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), MeasurableSet E →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ (2 * M) N) := fun E hEm =>
    sunPerExpectR_integrable_of_bounded βt βs (aestronglyMeasurable_const.indicator hEm)
      ⟨1, fun U => by by_cases h : U ∈ E <;> simp [h]⟩
  have hSumExp : (∑ j : ZMod N, sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N j z).indicator 1)) +
      sunPerExpectR Nτ (2 * M) N βt βs (E_bad.indicator 1) = 1 := by
    have h1 := sunPerExpectR_const (Nτ := Nτ) (L := 2 * M) (N := N) βt βs 1
    rw [← h1]
    have hFunEq : (fun _ : SUNTorusConfig Nτ (2 * M) N => (1 : ℝ)) =
        fun U => (∑ j : ZMod N, (sectorEvent Nτ M N j z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U) +
          E_bad.indicator 1 U :=
      funext fun U => (hPart U).symm
    rw [hFunEq, sunPerExpectR_add βt βs
      (by simp_rw [Finset.mul_sum]; exact integrable_finsetSum _ fun j _ => hIntInd _ (measurableSet_sectorEvent _ _ _ j z))
      (hIntInd _ hMeasBad)]
    congr 1; unfold sunPerExpectR
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => hIntInd _ (measurableSet_sectorEvent _ _ _ j z), Finset.sum_div]
  have hSymSum : (∑ j : ZMod N, sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N j z).indicator 1)) =
      (N : ℝ) * sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) := by
    have hEq : ∀ j : ZMod N, sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N j z).indicator 1) =
        sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) := fun j =>
      (sunPer_sectorEvent_prob_eq βt βs j z).trans (sunPer_sectorEvent_prob_eq βt βs k z).symm
    simp_rw [hEq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hBadLe := sunPer_badSite_prob_le hN hM hβs hβt z
  have hBadLe16 : sunPerExpectR Nτ (2 * M) N βt βs (E_bad.indicator 1) ≤ 1 / 16 := by
    refine hBadLe.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rw [hSymSum] at hSumExp
  have hGe : 15 / 16 ≤ (N : ℝ) * sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) := by
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Uniform Periodic Long-Range Order at Large `β_t` (Anisotropic High-Temperature Regime):**
for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 2 * N + 2`, `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs` (retaining
all spatial plaquettes), and all sites `x, y ∈ (ZMod (2 * M))³`,
`1 / 2 ≤ Re ⟨P(x) P(y)†⟩_{per, 2M}`. -/
theorem sunPerExpect_polyakovTwoPt_re_ge_half {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (x y : TorusSite (2 * M)) :
    (1 / 2 : ℝ) ≤ (sunPerExpect Nτ (2 * M) N βt βs (fun U =>
      sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))).re := by
  let F : SUNTorusConfig Nτ (2 * M) N → ℂ := fun U =>
    sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y)
  have hFcont : Continuous F :=
    (continuous_sunTorusPolyakovLoop N x).mul (Complex.continuous_conj.comp (continuous_sunTorusPolyakovLoop N y))
  have hFint : Integrable (fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U) (μSUNTorus Nτ (2 * M) N) :=
    ((Complex.continuous_ofReal.comp (continuous_sunTorusAnisoWeight N βt βs)).mul hFcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [sunPerExpect_re_eq βt βs F hFint]
  let Ex : Set (SUNTorusConfig Nτ (2 * M) N) := { U | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }
  let Ey : Set (SUNTorusConfig Nτ (2 * M) N) := { U | sunTorusPolyakovHol U y ∈ badRegion N (sectorRadius2 N) }
  let Ed : Set (SUNTorusConfig Nτ (2 * M) N) := diffSectorEvent x y
  have hPt : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      (3 / 4 : ℝ) - (7 / 4 : ℝ) * (Ex.indicator 1 U + Ey.indicator 1 U + Ed.indicator 1 U) ≤ (F U).re := fun U => by
    have hNorm : ‖F U‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_sunTorusPolyakovLoop_le_one (by omega) U x) (norm_nonneg _)
        (norm_sunTorusPolyakovLoop_le_one (by omega) U y)
    have hReGeNeg1 : -1 ≤ (F U).re := (abs_le.mp ((Complex.abs_re_le_norm (F U)).trans hNorm)).1
    have hNN : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), 0 ≤ E.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := fun E =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) U
    by_cases hx : U ∈ Ex
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; linarith [hNN Ey, hNN Ed]
    · by_cases hy : U ∈ Ey
      · rw [Set.indicator_of_mem hy, Pi.one_apply]; linarith [hNN Ex, hNN Ed]
      · by_cases hd : U ∈ Ed
        · rw [Set.indicator_of_mem hd, Pi.one_apply]; linarith [hNN Ex, hNN Ey]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, Set.indicator_of_notMem hd]
          simp only [Ex, Ey, badRegion, Set.mem_ofPred_eq, not_forall, not_le] at hx hy
          rcases hx with ⟨jx, hjx⟩; rcases hy with ⟨jy, hjy⟩
          have hEq : jx = jy := by by_contra hne; exact hd ⟨jx, jy, hne, hjx, hjy⟩
          subst hEq
          have hRad : sectorRadius2 N ≤ sectorRadius1 N := by
            unfold sectorRadius1 sectorRadius2; linarith [centerDist_pos hN]
          have hjx1 : sunTorusPolyakovHol U x ∈ sectorBall N (sectorRadius1 N) jx := lt_of_lt_of_le hjx hRad
          have hjy1 : sunTorusPolyakovHol U y ∈ sectorBall N (sectorRadius1 N) jx := lt_of_lt_of_le hjy hRad
          have h34 := re_normTrace_mul_conj_ge_on_sectorBall1 hN jx hjx1 hjy1
          dsimp only [F]; unfold sunTorusPolyakovLoop; linarith
  have hMeasBad : ∀ z : TorusSite (2 * M),
      MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) } := fun z =>
    (isClosed_badRegion N (sectorRadius2 N)).measurableSet.preimage (continuous_sunTorusPolyakovHol z).measurable
  have hIntInd : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), MeasurableSet E →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ (2 * M) N) := fun E hEm =>
    sunPerExpectR_integrable_of_bounded βt βs (aestronglyMeasurable_const.indicator hEm)
      ⟨1, fun U => by by_cases h : U ∈ E <;> simp [h]⟩
  have hIntFRe : Integrable (fun U => sunTorusAnisoWeight N βt βs U * (F U).re) (μSUNTorus Nτ (2 * M) N) :=
    ((continuous_sunTorusAnisoWeight N βt βs).mul (Complex.continuous_re.comp hFcont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntSum : Integrable (fun U => sunTorusAnisoWeight N βt βs U *
      (Ex.indicator 1 U + Ey.indicator 1 U + Ed.indicator 1 U)) (μSUNTorus Nτ (2 * M) N) := by
    simp_rw [mul_add]
    exact ((hIntInd Ex (hMeasBad x)).add (hIntInd Ey (hMeasBad y))).add (hIntInd Ed (measurableSet_diffSectorEvent x y))
  have hIntLHS : Integrable (fun U => sunTorusAnisoWeight N βt βs U *
      ((3 / 4 : ℝ) - (7 / 4 : ℝ) * (Ex.indicator 1 U + Ey.indicator 1 U + Ed.indicator 1 U))) (μSUNTorus Nτ (2 * M) N) := by
    simp_rw [mul_sub]
    refine ((continuous_sunTorusAnisoWeight N βt βs).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) |>.sub ?_
    simpa [mul_left_comm] using hIntSum.const_mul (7 / 4 : ℝ)
  have hMono := sunPerExpectR_mono βt βs hIntLHS hIntFRe hPt
  rw [sunPerExpectR_sub βt βs
      (((continuous_sunTorusAnisoWeight N βt βs).mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (by simpa [mul_left_comm] using hIntSum.const_mul (7 / 4 : ℝ)),
    sunPerExpectR_const, sunPerExpectR_const_mul,
    sunPerExpectR_add βt βs
      (by simp_rw [mul_add]; exact (hIntInd Ex (hMeasBad x)).add (hIntInd Ey (hMeasBad y)))
      (hIntInd Ed (measurableSet_diffSectorEvent x y)),
    sunPerExpectR_add βt βs (hIntInd Ex (hMeasBad x)) (hIntInd Ey (hMeasBad y))] at hMono
  have hxLe := sunPer_badSite_prob_le hN hM hβs hβt x
  have hyLe := sunPer_badSite_prob_le hN hM hβs hβt y
  have hdLe := sunPer_diffSector_prob_le hN hM hβs hβt x y
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h16N : 1 / (16 * (N : ℝ)) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- **Uniform Sector-Conditioned Polyakov Alignment:**
conditioning on `W_z ∈ B_k(ε₂)` aligns `P(x)` with `ω^k` uniformly in `M ≥ 2 * N + 2`, `x`, `z`,
and `k : ZMod N`:
`(1 / 2) * ℙ(W_z ∈ B_k(ε₂)) ≤ Re(conj(ω^k) * 𝔼[P(x) · 1_{W_z ∈ B_k(ε₂)}])`. -/
theorem sunPer_sectorCond_re_ge_half {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (k : ZMod N) (x z : TorusSite (2 * M)) :
    (1 / 2 : ℝ) * sunPerExpectR Nτ (2 * M) N βt βs ((sectorEvent Nτ M N k z).indicator 1) ≤
      (starRingEnd ℂ (znChar N k) * sunPerExpect Nτ (2 * M) N βt βs (fun U =>
        sunTorusPolyakovLoop N U x *
          (((sectorEvent Nτ M N k z).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ))).re := by
  let Ek := sectorEvent Nτ M N k z
  let F : SUNTorusConfig Nτ (2 * M) N → ℂ := fun U =>
    starRingEnd ℂ (znChar N k) * sunTorusPolyakovLoop N U x *
      ((Ek.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)
  have hFmul : starRingEnd ℂ (znChar N k) * sunPerExpect Nτ (2 * M) N βt βs (fun U =>
      sunTorusPolyakovLoop N U x *
        ((Ek.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U : ℝ) : ℂ)) =
      sunPerExpect Nτ (2 * M) N βt βs F := by
    unfold sunPerExpect
    rw [← mul_div_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [F]; ring
  rw [hFmul]
  have hFint : Integrable (fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U) (μSUNTorus Nτ (2 * M) N) := by
    obtain ⟨Cw, hCw⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).continuousOn
    refine Integrable.mono' (integrable_const (max Cw 0)) ?_ (Filter.Eventually.of_forall fun U => ?_)
    · exact ((Complex.continuous_ofReal.comp
        (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs)).aestronglyMeasurable).mul
        (((continuous_const.mul (continuous_sunTorusPolyakovLoop N x)).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.indicator (measurableSet_sectorEvent Nτ M N k z))))
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sunTorusAnisoWeight_pos N βt βs U)]
      have hFn : ‖F U‖ ≤ 1 := by
        dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_conj, norm_znChar, one_mul, Complex.norm_real]
        have hI : ‖Ek.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U‖ ≤ 1 := by
          by_cases h : U ∈ Ek <;> simp [h]
        exact mul_le_one₀ (norm_sunTorusPolyakovLoop_le_one (by omega) U x) (norm_nonneg _) hI
      exact (mul_le_of_le_one_right (sunTorusAnisoWeight_pos N βt βs U).le hFn).trans
        ((le_abs_self _).trans ((hCw U (Set.mem_univ _)).trans (le_max_left _ _)))
  rw [sunPerExpect_re_eq βt βs F hFint]
  let Ex : Set (SUNTorusConfig Nτ (2 * M) N) := { U | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }
  let Ed : Set (SUNTorusConfig Nτ (2 * M) N) := diffSectorEvent x z
  have hPt : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      (7 / 8 : ℝ) * Ek.indicator 1 U - (15 / 8 : ℝ) * (Ex.indicator 1 U + Ed.indicator 1 U) ≤ (F U).re := fun U => by
    have hNN : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), 0 ≤ E.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := fun E =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) U
    by_cases hU : U ∈ Ek
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      have hFVal : (F U).re = (starRingEnd ℂ (znChar N k) * sunTorusPolyakovLoop N U x).re := by
        dsimp only [F]; rw [Set.indicator_of_mem hU, Pi.one_apply, Complex.ofReal_one, mul_one]
      rw [hFVal]
      have hNorm : ‖starRingEnd ℂ (znChar N k) * sunTorusPolyakovLoop N U x‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj, norm_znChar, one_mul]
        exact norm_sunTorusPolyakovLoop_le_one (by omega) U x
      have hReGeNeg1 : -1 ≤ (starRingEnd ℂ (znChar N k) * sunTorusPolyakovLoop N U x).re :=
        (abs_le.mp ((Complex.abs_re_le_norm _).trans hNorm)).1
      by_cases hx : U ∈ Ex
      · rw [Set.indicator_of_mem hx, Pi.one_apply]; linarith [hNN Ed]
      · by_cases hd : U ∈ Ed
        · rw [Set.indicator_of_mem hd, Pi.one_apply]; linarith [hNN Ex]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hd]
          simp only [Ex, badRegion, Set.mem_ofPred_eq, not_forall, not_le] at hx
          rcases hx with ⟨jx, hjx⟩
          have hEq : jx = k := by by_contra hne; exact hd ⟨jx, k, hne, hjx, hU⟩
          subst hEq
          have hRad : sectorRadius2 N ≤ sectorRadius1 N := by
            unfold sectorRadius1 sectorRadius2; linarith [centerDist_pos hN]
          have h78 := re_center_conj_normTrace_ge_on_sectorBall1 hN jx (lt_of_lt_of_le hjx hRad)
          unfold sunTorusPolyakovLoop; linarith
    · rw [Set.indicator_of_notMem hU]
      have hF0 : (F U).re = 0 := by dsimp only [F]; rw [Set.indicator_of_notMem hU, Complex.ofReal_zero, mul_zero, Complex.zero_re]
      rw [hF0]; linarith [hNN Ex, hNN Ed]
  have hMeasBad : MeasurableSet Ex :=
    (isClosed_badRegion N (sectorRadius2 N)).measurableSet.preimage (continuous_sunTorusPolyakovHol x).measurable
  have hIntInd : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), MeasurableSet E →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ (2 * M) N) := fun E hEm =>
    sunPerExpectR_integrable_of_bounded βt βs (aestronglyMeasurable_const.indicator hEm)
      ⟨1, fun U => by by_cases h : U ∈ E <;> simp [h]⟩
  have hIntFRe : Integrable (fun U => sunTorusAnisoWeight N βt βs U * (F U).re) (μSUNTorus Nτ (2 * M) N) := by
    have h1 := Complex.reCLM.integrable_comp hFint
    simpa [Complex.reCLM_apply] using h1
  have hIntEk : Integrable (fun U => sunTorusAnisoWeight N βt βs U * ((7 / 8 : ℝ) * Ek.indicator 1 U))
      (μSUNTorus Nτ (2 * M) N) := by
    simpa [mul_left_comm] using (hIntInd Ek (measurableSet_sectorEvent Nτ M N k z)).const_mul (7 / 8 : ℝ)
  have hIntBad : Integrable (fun U => sunTorusAnisoWeight N βt βs U *
      ((15 / 8 : ℝ) * (Ex.indicator 1 U + Ed.indicator 1 U))) (μSUNTorus Nτ (2 * M) N) := by
    have hS : Integrable (fun U => sunTorusAnisoWeight N βt βs U * (Ex.indicator 1 U + Ed.indicator 1 U))
        (μSUNTorus Nτ (2 * M) N) := by
      simp_rw [mul_add]; exact (hIntInd Ex hMeasBad).add (hIntInd Ed (measurableSet_diffSectorEvent x z))
    simpa [mul_left_comm] using hS.const_mul (15 / 8 : ℝ)
  have hMono := sunPerExpectR_mono βt βs (by simp_rw [mul_sub]; exact hIntEk.sub hIntBad) hIntFRe hPt
  rw [sunPerExpectR_sub βt βs hIntEk hIntBad, sunPerExpectR_const_mul, sunPerExpectR_const_mul,
    sunPerExpectR_add βt βs (hIntInd Ex hMeasBad) (hIntInd Ed (measurableSet_diffSectorEvent x z))] at hMono
  have hxLe := sunPer_badSite_prob_le hN hM hβs hβt x
  have hdLe := sunPer_diffSector_prob_le hN hM hβs hβt x z
  have hProbGe := sunPer_sectorEvent_prob_ge hN hM hβs hβt k z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hErr : (15 / 8 : ℝ) * (1 / (16 * (N : ℝ)) + 1 / (16 * (N : ℝ))) =
      (1 / 4 : ℝ) * (15 / (16 * (N : ℝ))) := by field_simp [hNpos.ne']; ring
  have hP0 : (0 : ℝ) ≤ 15 / (16 * (N : ℝ)) := by positivity
  dsimp only [Ek, Ex, Ed] at hMono
  linarith

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
