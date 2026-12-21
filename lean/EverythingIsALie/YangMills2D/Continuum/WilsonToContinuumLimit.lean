/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.BesselContinuumAsymptotics
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten
import EverythingIsALie.YangMills2D.Continuum.U1ThetaVacuum

/-!
# Rigorous Lattice-to-Continuum Limit of 2D `U(1)` and `SU(2)` Yang–Mills Theory

Proves the exact continuum limit (`P → ∞` at fixed continuum area `A = P a²`, equivalently lattice
spacing `a → 0⁺`) from discrete Wilson lattice gauge theory to exact 2D continuum heat-kernel
Yang–Mills theory for both Abelian `U(1)` and non-Abelian `SU(2)`:

1. **2D `U(1)` Wilson-to-Continuum Limit:**
   - Partition function on every closed orientable surface `Σ_g`:
     `Z_{U(1)}(P, P / A) / I_0(P / A)^P → Z_{θ=0}(A)` (`tendsto_u1_wilsonPartition_continuum`).
   - Infinite-plane Wilson loops on `ℝ²`: `W_q(P; P / A₁) → exp(-A₁ q² / 2)`
     (`tendsto_u1_wilsonLoopPlane_continuum`).
   - Finite-area `S²` Wilson loops: `W_q^{S²}(k m, k n; k / a₀) → W_q^{cont}(m a₀, n a₀)`
     (`tendsto_u1_wilsonLoopS2_continuum`).
   - Continuum string tension: `σ_q(1 / a²) / a² → q² / 2` as `a → 0⁺`
     (`tendsto_u1_stringTension_continuum`).
2. **2D `SU(2)` Wilson-to-Continuum Limit:**
   - Uniform-in-`U ∈ SU(2)` convergence of normalized `P`-fold plaquette convolutions to the
     continuum heat kernel `K_A(U)` (`tendstoUniformly_su2_wilsonConvPow_continuum`,
     `tendsto_su2_wilsonConvPow_continuum`).
   - Partition function on every genus-`g` surface `Σ_g`:
     `Z_wilson(g, P, 2P / A) / c_0(2P / A)^P → Z_HK(g, A)`
     (`tendsto_su2_wilsonPartition_continuum`).
   - Infinite-plane spin-`j/2` Wilson loops on `ℝ²`:
     `W_j^{ℝ²}(P; 2P / A₁) → (j + 1) exp(-A₁ C₂(j/2))` (`tendsto_su2_wilsonLoopPlane_continuum`).
   - Finite-area `S²` spin-`j/2` Wilson loops:
     `W_j^{S²}(k m, k n; 2k / a₀) → W_j^{cont, S²}(m a₀, n a₀)`
     (`tendsto_su2_wilsonLoopS2_continuum`).
   - Continuum string tension and exact Casimir scaling:
     `σ_j(2 / a²) / a² → C₂(j/2) = j(j + 2) / 4` as `a → 0⁺`
     (`tendsto_su2_stringTension_continuum`).
-/

namespace EverythingIsALie.YangMills2D.WilsonToContinuumLimit
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Real BigOperators
open MeasureTheory Filter _root_.Topology
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
  EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
  EverythingIsALie.YangMills2D.U1Wilson
  EverythingIsALie.YangMills2D.U1ThetaVacuum
  EverythingIsALie.YangMills2D.SU2
  EverythingIsALie.YangMills2D.BesselContinuumAsymptotics

noncomputable section

/-! ### Shared Analytic Helpers -/

private lemma tendsto_neg_log_div_sq_of_asymp {g : ℝ → ℝ} {c M : ℝ}
    (hasymp : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), |g a - (1 - c * a ^ 2)| ≤ M * a ^ 4) :
    Tendsto (fun a : ℝ => -Real.log (g a) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
  have ha2_lim : Tendsto (fun a : ℝ => a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 : Tendsto (fun a : ℝ => a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := continuousWithinAt_id
    simpa using h0.pow 2
  have hsub_lim : Tendsto (fun a : ℝ => (g a - 1) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-c)) := by
    have herr : Tendsto (fun a : ℝ => (g a - 1) / a ^ 2 - (-c)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa [mul_zero] using ha2_lim.const_mul M)
      filter_upwards [hasymp, self_mem_nhdsWithin] with a ha hpos
      have ha0 : a ≠ 0 := (Set.mem_Ioi.mp hpos).ne'
      have ha2 : (0 : ℝ) < a ^ 2 := sq_pos_of_pos hpos
      rw [Real.norm_eq_abs, show (g a - 1) / a ^ 2 - (-c) = (g a - (1 - c * a ^ 2)) / a ^ 2 by
        field_simp [ha0]; ring, abs_div, abs_of_pos ha2]
      exact (div_le_div_of_nonneg_right ha ha2.le).trans_eq (by field_simp [ha0])
    simpa using herr.add_const (-c)
  have hg_lim : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    refine (by simpa using (ha2_lim.mul hsub_lim).const_add 1 :
      Tendsto (fun a : ℝ => 1 + a ^ 2 * ((g a - 1) / a ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a hpos
    have ha0 : a ≠ 0 := (Set.mem_Ioi.mp hpos).ne'
    field_simp [ha0]; ring
  have hg_pos : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < g a := hg_lim.eventually (Ioi_mem_nhds one_pos)
  have hlow : Tendsto (fun a : ℝ => -((g a - 1) / a ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    simpa using hsub_lim.neg
  have hhi : Tendsto (fun a : ℝ => -((g a - 1) / a ^ 2) / g a) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have h := hlow.div hg_lim one_ne_zero; rw [div_one] at h; exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
  · filter_upwards [hg_pos, self_mem_nhdsWithin] with a hga hpos
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_sub_one_of_pos hga)) (sq_pos_of_pos hpos).le
  · filter_upwards [hg_pos, self_mem_nhdsWithin] with a hga hpos
    have ha0 : a ≠ 0 := (Set.mem_Ioi.mp hpos).ne'
    have hinv := Real.one_sub_inv_le_log_of_pos hga
    have hneg : -Real.log (g a) ≤ -(g a - 1) / g a := by
      have heq : -(1 - (g a)⁻¹) = -(g a - 1) / g a := by field_simp [hga.ne']
      linarith
    exact (div_le_div_of_nonneg_right hneg (sq_pos_of_pos hpos).le).trans_eq (by field_simp [hga.ne', ha0])

private lemma u1_ratio_le_one (n : ℤ) {β : ℝ} (hβ : 0 < β) : besselIZ n β / besselI 0 β ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [besselIZ, div_self (besselI_pos 0 hβ).ne']
  · exact (div_le_one (besselI_pos 0 hβ)).mpr (by simpa [besselIZ] using (besselIZ_lt_zero hn β).le)

private lemma u1_ratio_pos (n : ℤ) {β : ℝ} (hβ : 0 < β) : 0 < besselIZ n β / besselI 0 β :=
  div_pos (besselIZ_pos n hβ) (besselI_pos 0 hβ)

private lemma tendsto_u1_wilson_ratio_mul_continuum (n : ℤ) (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun k : ℕ => (besselIZ n ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * m))
      atTop (nhds (Real.exp (-((m : ℝ) * a₀) * (n : ℝ) ^ 2 / 2))) := by
  have h := (tendsto_u1_wilson_ratio_continuum n ha₀).pow m
  rw [← Real.exp_nat_mul, show (m : ℝ) * (-a₀ * (n : ℝ) ^ 2 / 2) = -((m : ℝ) * a₀) * (n : ℝ) ^ 2 / 2 by ring] at h
  exact h.congr fun k => (pow_mul _ k m).symm

private lemma tendsto_su2_wilson_ratio_mul_continuum (n m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun k : ℕ => (charRatio n (2 * (k : ℝ) / a₀)) ^ (k * m))
      atTop (nhds (Real.exp (-((m : ℝ) * a₀) * su2Casimir n))) := by
  have h := (tendsto_su2_wilson_ratio_continuum n ha₀).pow m
  rw [← Real.exp_nat_mul, show (m : ℝ) * (-a₀ * ((n : ℝ) * ((n : ℝ) + 2) / 4)) =
      -((m : ℝ) * a₀) * su2Casimir n by unfold su2Casimir; ring] at h
  exact h.congr fun k => (pow_mul _ k m).symm

/-! ### 1. Exact Continuum Limit of 2D `U(1)` Wilson Lattice Gauge Theory -/

/-- **Exact Continuum Limit of the 2D `U(1)` Wilson Partition Function:**
for every continuum area `A > 0`,
`Z_{U(1)}(P, P / A) / I_0(P / A)^P → Z_{θ=0}(A) = ∑_{n : ℤ} exp(-A n² / 2)` as `P → ∞`. -/
theorem tendsto_u1_wilsonPartition_continuum {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => u1PartitionFn P ((P : ℝ) / A) / (besselI 0 ((P : ℝ) / A)) ^ P)
      atTop (nhds (u1ThetaZ A 0)) := by
  have hsum_lim : Tendsto (fun P : ℕ => ∑' n : ℤ, (besselIZ n ((P : ℝ) / A) / besselI 0 ((P : ℝ) / A)) ^ P)
      atTop (nhds (u1ThetaZ A 0)) := by
    rw [show u1ThetaZ A 0 = ∑' n : ℤ, Real.exp (-A * (n : ℝ) ^ 2 / 2) from
      tsum_congr fun n => by congr 1; ring]
    refine tendsto_tsum_of_dominated_convergence (summable_u1_wilson_dom_unweighted hA)
      (fun n => tendsto_u1_wilson_ratio_continuum n hA) ?_
    filter_upwards [eventually_ge_atTop 1] with P hP n
    have hβ : 0 < (P : ℝ) / A := div_pos (by exact_mod_cast (by omega : 0 < P)) hA
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (u1_ratio_pos n hβ).le P)]
    exact u1_wilson_ratio_pow_le_factorial n hP hA
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P _
  rw [u1PartitionFn, ← tsum_div_const]
  exact tsum_congr fun n => div_pow _ _ P

/-- **Exact Continuum Limit on Every Closed Orientable Surface `Σ_g` (`U(1)`):**
for every genus `g : ℕ`, holonomies `a, b : Fin g → ℝ`, and continuum area `A > 0`, the normalized
`P`-plaquette surface amplitude on `Σ_g` converges to `Z_{θ=0}(A)`. -/
theorem tendsto_u1_wilsonPartition_genus_continuum (g : ℕ) (a b : Fin g → ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ =>
        u1PlaqConv P ((P : ℝ) / A) (∑ i : Fin g, (a i + b i - a i - b i)) / ((besselI 0 ((P : ℝ) / A) : ℂ) ^ P))
      atTop (nhds ((u1ThetaZ A 0 : ℝ) : ℂ)) := by
  refine ((Complex.continuous_ofReal.tendsto _).comp (tendsto_u1_wilsonPartition_continuum hA)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  dsimp only [Function.comp_apply]
  rw [u1PartitionFn_genus_independent hP ((P : ℝ) / A) g a b, Complex.ofReal_div, Complex.ofReal_pow]

/-- **Exact Continuum Limit of 2D `U(1)` Wilson Loops on the Infinite Plane `ℝ²`:**
for every integer charge `q : ℤ` and continuum area `A₁ > 0`, `W_q(P; P / A₁) → exp(-A₁ q² / 2)`. -/
theorem tendsto_u1_wilsonLoopPlane_continuum (q : ℤ) {A₁ : ℝ} (hA₁ : 0 < A₁) :
    Tendsto (fun P : ℕ => u1WilsonLoopPlane q P ((P : ℝ) / A₁))
      atTop (nhds (Real.exp (-A₁ * (q : ℝ) ^ 2 / 2))) :=
  tendsto_u1_wilson_ratio_continuum q hA₁

/-- Explicit `θ = 0` form of the continuum 2D `U(1)` heat-kernel Wilson loop expectation on `S²`. -/
theorem u1ThetaWilsonLoop_zero_eq (q : ℤ) (A₁ A₂ : ℝ) :
    u1ThetaWilsonLoop q A₁ A₂ 0 =
      (∑' r : ℤ, Real.exp (-A₁ * ((r + q : ℤ) : ℝ) ^ 2 / 2 - A₂ * (r : ℝ) ^ 2 / 2)) / u1ThetaZ (A₁ + A₂) 0 := by
  unfold u1ThetaWilsonLoop; congr 1
  exact tsum_congr fun r => by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Exact Continuum Limit of 2D `U(1)` Wilson Loops on Finite-Area `S²`:**
for every charge `q : ℤ`, plaquette ratios `m, n ≥ 1`, and unit area `a₀ > 0` (`A₁ = m a₀`,
`A₂ = n a₀`), the discrete `S²` Wilson loop converges to `u1ThetaWilsonLoop q (m a₀) (n a₀) 0`. -/
theorem tendsto_u1_wilsonLoopS2_continuum (q : ℤ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun k : ℕ => u1WilsonLoopS2 q (k * m) (k * n) ((k : ℝ) / a₀))
      atTop (nhds ((u1ThetaWilsonLoop q ((m : ℝ) * a₀) ((n : ℝ) * a₀) 0 : ℝ) : ℂ)) := by
  have hA1 : 0 < (m : ℝ) * a₀ := mul_pos (by exact_mod_cast (by omega : 0 < m)) ha₀
  have hA2 : 0 < (n : ℝ) * a₀ := mul_pos (by exact_mod_cast (by omega : 0 < n)) ha₀
  have hnum_lim : Tendsto
      (fun k : ℕ => ∑' r : ℤ,
        (besselIZ (r + q) ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * m) *
          (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * n))
      atTop (nhds (∑' r : ℤ, Real.exp (-((m : ℝ) * a₀) * ((r + q : ℤ) : ℝ) ^ 2 / 2 - ((n : ℝ) * a₀) * (r : ℝ) ^ 2 / 2))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_u1_wilson_dom_unweighted ha₀) (fun r => ?_) ?_
    · have hmul := (tendsto_u1_wilson_ratio_mul_continuum (r + q) m ha₀).mul
        (tendsto_u1_wilson_ratio_mul_continuum r n ha₀)
      rwa [← Real.exp_add, show -((m : ℝ) * a₀) * ((r + q : ℤ) : ℝ) ^ 2 / 2 + -((n : ℝ) * a₀) * (r : ℝ) ^ 2 / 2 =
        -((m : ℝ) * a₀) * ((r + q : ℤ) : ℝ) ^ 2 / 2 - ((n : ℝ) * a₀) * (r : ℝ) ^ 2 / 2 by ring] at hmul
    · filter_upwards [eventually_ge_atTop 1] with k hk r
      have hβ : 0 < (k : ℝ) / a₀ := div_pos (by exact_mod_cast (by omega : 0 < k)) ha₀
      have hp1 := u1_ratio_pos (r + q) hβ; have hp2 := u1_ratio_pos r hβ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hp1.le _) (pow_nonneg hp2.le _))]
      have hb1 : (besselIZ (r + q) ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * m) ≤ 1 :=
        pow_le_one₀ hp1.le (u1_ratio_le_one (r + q) hβ)
      have hb2 : (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * n) ≤
          (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ k :=
        pow_le_pow_of_le_one hp2.le (u1_ratio_le_one r hβ) (Nat.le_mul_of_pos_right k (by omega))
      exact (mul_le_of_le_one_left (pow_nonneg hp2.le _) hb1).trans (hb2.trans (u1_wilson_ratio_pow_le_factorial r hk ha₀))
  have hden_lim : Tendsto
      (fun k : ℕ => ∑' r : ℤ, (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * (m + n)))
      atTop (nhds (u1ThetaZ ((m : ℝ) * a₀ + (n : ℝ) * a₀) 0)) := by
    rw [show u1ThetaZ ((m : ℝ) * a₀ + (n : ℝ) * a₀) 0 =
        ∑' r : ℤ, Real.exp (-(((m + n : ℕ) : ℝ) * a₀) * (r : ℝ) ^ 2 / 2) from
      tsum_congr fun r => by congr 1; push_cast; ring]
    refine tendsto_tsum_of_dominated_convergence (summable_u1_wilson_dom_unweighted ha₀)
      (fun r => tendsto_u1_wilson_ratio_mul_continuum r (m + n) ha₀) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk r
    have hβ : 0 < (k : ℝ) / a₀ := div_pos (by exact_mod_cast (by omega : 0 < k)) ha₀
    have hp := u1_ratio_pos r hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.le _)]
    exact (pow_le_pow_of_le_one hp.le (u1_ratio_le_one r hβ) (Nat.le_mul_of_pos_right k (by omega))).trans
      (u1_wilson_ratio_pow_le_factorial r hk ha₀)
  have hquot := hnum_lim.div hden_lim (u1ThetaZ_pos (add_pos hA1 hA2) 0).ne'
  rw [← u1ThetaWilsonLoop_zero_eq] at hquot
  refine ((Complex.continuous_ofReal.tendsto _).comp hquot).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Function.comp_apply, Pi.div_apply]
  have hβ : 0 < (k : ℝ) / a₀ := div_pos (by exact_mod_cast (by omega : 0 < k)) ha₀
  have hI0 : (besselI 0 ((k : ℝ) / a₀)) ^ (k * (m + n)) ≠ 0 := (pow_pos (besselI_pos 0 hβ) _).ne'
  rw [u1WilsonLoopS2_eq_tsum q (Nat.mul_le_mul hk hm) (Nat.mul_le_mul hk hn) ((k : ℝ) / a₀), ← Complex.ofReal_div]
  refine congrArg Complex.ofReal ?_
  have hnum_eq :
      (∑' r : ℤ, (besselIZ (r + q) ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * m) *
          (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * n)) =
      (∑' r : ℤ, besselIZ (r + q) ((k : ℝ) / a₀) ^ (k * m) * besselIZ r ((k : ℝ) / a₀) ^ (k * n)) /
        (besselI 0 ((k : ℝ) / a₀)) ^ (k * (m + n)) := by
    rw [← tsum_div_const]; exact tsum_congr fun r => by rw [div_pow, div_pow, mul_add, pow_add]; ring
  have hden_eq : (∑' r : ℤ, (besselIZ r ((k : ℝ) / a₀) / besselI 0 ((k : ℝ) / a₀)) ^ (k * (m + n))) =
      u1PartitionFn (k * m + k * n) ((k : ℝ) / a₀) / (besselI 0 ((k : ℝ) / a₀)) ^ (k * (m + n)) := by
    rw [u1PartitionFn, ← tsum_div_const, ← mul_add]; exact tsum_congr fun r => div_pow _ _ _
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hI0]

/-- **Exact Continuum Limit of 2D `U(1)` String Tension:**
for every integer charge `q : ℤ`, `σ_q(1 / a²) / a² → q² / 2` as `a → 0⁺`. -/
theorem tendsto_u1_stringTension_continuum (q : ℤ) :
    Tendsto (fun a : ℝ => u1StringTension q (1 / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((q : ℝ) ^ 2 / 2)) := by
  obtain ⟨C, _, hC⟩ := besselI_ratio_asymp q.natAbs
  have hcast : ((q.natAbs : ℝ) ^ 2) = (q : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  refine tendsto_neg_log_div_sq_of_asymp (g := fun a => besselIZ q (1 / a ^ 2) / besselIZ 0 (1 / a ^ 2))
    (c := (q : ℝ) ^ 2 / 2) (M := C) ?_
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))] with a ha
  have h0 : 0 < a := ha.1; have h1 : a < 1 := ha.2
  have ha0 : a ≠ 0 := h0.ne'
  have hβ1 : 1 ≤ 1 / a ^ 2 := (one_le_div (sq_pos_of_pos h0)).mpr (by nlinarith)
  have hb := hC hβ1
  rw [hcast] at hb; simp only [besselIZ, Int.natAbs_zero]
  rwa [show (q : ℝ) ^ 2 / (2 * (1 / a ^ 2)) = (q : ℝ) ^ 2 / 2 * a ^ 2 by field_simp [ha0],
    show C / (1 / a ^ 2) ^ 2 = C * a ^ 4 by field_simp [ha0]] at hb

/-! ### 2. Exact Continuum Limit of 2D `SU(2)` Wilson Lattice Gauge Theory -/

/-- Strict positivity `0 < Z_HK(g, A)` of the 2D `SU(2)` heat-kernel partition function. -/
theorem heatKernelPartition_pos (g : ℕ) {A : ℝ} (hA : 0 < A) : 0 < heatKernelPartition g A := by
  have hsum := hasSum_heatKernelPartition g hA; rw [← hsum.tsum_eq]
  have h0 : (0 : ℝ) < ((0 : ℕ) + 1 : ℝ) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir 0) := by simp [su2Casimir]
  exact lt_of_lt_of_le h0 <| hsum.summable.le_tsum 0 fun _ _ => mul_nonneg (zpow_nonneg (by positivity) _) (Real.exp_pos _).le

private lemma exp_neg_su2Casimir_le_factorial (n : ℕ) {A : ℝ} (hA : 0 < A) :
    Real.exp (-A * su2Casimir n) ≤ (2 / A) ^ n / (n.factorial : ℝ) :=
  le_of_tendsto (by simpa [su2Casimir] using tendsto_su2_wilson_ratio_continuum n hA) <|
    (eventually_ge_atTop 1).mono fun _ hP => su2_charRatio_pow_le_factorial n hP hA

/-- **Uniform-in-`U ∈ SU(2)` Continuum Limit of Normalized Wilson Plaquette Convolutions:**
for every `A > 0`, `(w_{2P/A}^{*P})(U) / c_0(2P/A)^P → heatKernel A U` uniformly on `CompactSU 2`. -/
theorem tendstoUniformly_su2_wilsonConvPow_continuum {A : ℝ} (hA : 0 < A) :
    TendstoUniformly
      (fun P : ℕ => fun U : CompactSU 2 =>
        su2ConvPow (linkWeight (2 * (P : ℝ) / A)) P U / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
      (heatKernel A) atTop := by
  have herr_le : ∀ {P : ℕ}, 1 ≤ P → ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 * |(charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)| ≤
        2 * (((n : ℝ) + 1) ^ 2 * ((2 / A) ^ n / (n.factorial : ℝ))) := fun {P} hP n => by
    have hβ : 0 < 2 * (P : ℝ) / A := by
      have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      positivity
    have htri := abs_sub ((charRatio n (2 * (P : ℝ) / A)) ^ P) (Real.exp (-A * su2Casimir n))
    rw [abs_of_nonneg (pow_nonneg (charRatio_pos n hβ).le P), abs_of_pos (Real.exp_pos _)] at htri
    have habs : |(charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)| ≤
        2 * ((2 / A) ^ n / (n.factorial : ℝ)) := by
      linarith [su2_charRatio_pow_le_factorial n hP hA, exp_neg_su2Casimir_le_factorial n hA]
    exact (mul_le_mul_of_nonneg_left habs (sq_nonneg _)).trans_eq (by ring)
  have herr_lim : Tendsto (fun P : ℕ => ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 *
        |(charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)|) atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑' _n : ℕ, (0 : ℝ) by simp]
    refine tendsto_tsum_of_dominated_convergence ((summable_su2_wilson_dom hA).mul_left 2) (fun n => ?_) ?_
    · have hsub : Tendsto (fun P : ℕ => (charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n))
          atTop (nhds 0) := by
        simpa [sub_self, su2Casimir] using
          (tendsto_su2_wilson_ratio_continuum n hA).sub_const (Real.exp (-A * su2Casimir n))
      simpa [abs_zero, mul_zero] using (continuous_abs.tendsto 0 |>.comp hsub).const_mul (((n : ℝ) + 1) ^ 2)
    · filter_upwards [eventually_ge_atTop 1] with P hP n
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
      exact herr_le hP n
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  filter_upwards [eventually_ge_atTop 1, herr_lim.eventually (Iio_mem_nhds hε)] with P hP herr U
  have hconvP : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (charRatio n (2 * (P : ℝ) / A)) ^ P * su2CharOnGroup n U)
      (su2ConvPow (linkWeight (2 * (P : ℝ) / A)) P U / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P) :=
    (((su2ConvPow_hasSum_char (continuous_linkWeight _) (summable_sq_weight_abs_wilsonCoeff _)
      (hasSum_linkWeight_wilsonCoeff _) hP).2 U).div_const _).congr_fun fun n => by
        rw [← wilsonCoeff_div_zero n (2 * (P : ℝ) / A), div_pow]; ring
  have hdiff : HasSum
      (fun n : ℕ => ((n : ℝ) + 1) * ((charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)) *
        su2CharOnGroup n U)
      (su2ConvPow (linkWeight (2 * (P : ℝ) / A)) P U / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P - heatKernel A U) :=
    (hconvP.sub (hasSum_heatKernel hA U)).congr_fun fun n => by ring
  have hsum_err : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 *
      |(charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)|) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)) (herr_le hP)
      ((summable_su2_wilson_dom hA).mul_left 2)
  have hbound : ∀ n : ℕ, ‖((n : ℝ) + 1) * ((charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)) *
      su2CharOnGroup n U‖ ≤
      ((n : ℝ) + 1) ^ 2 * |(charRatio n (2 * (P : ℝ) / A)) ^ P - Real.exp (-A * su2Casimir n)| := fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n U) (by positivity)).trans_eq (by ring)
  rw [dist_comm, Real.dist_eq, ← hdiff.tsum_eq]
  exact ((norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_err)).trans
    ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum_err).tsum_le_tsum hbound hsum_err)).trans_lt herr

/-- **Pointwise Continuum Limit of Normalized 2D `SU(2)` Wilson Plaquette Convolutions:**
for every `A > 0` and `U ∈ CompactSU 2`, `(w_{2P/A}^{*P})(U) / c_0(2P/A)^P → heatKernel A U`. -/
theorem tendsto_su2_wilsonConvPow_continuum {A : ℝ} (hA : 0 < A) (U : CompactSU 2) :
    Tendsto (fun P : ℕ =>
        su2ConvPow (linkWeight (2 * (P : ℝ) / A)) P U / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
      atTop (nhds (heatKernel A U)) :=
  (tendstoUniformly_su2_wilsonConvPow_continuum hA).tendsto_at U

/-- **Exact Continuum Limit of the 2D `SU(2)` Wilson Partition Function on Every Genus-`g` Surface `Σ_g`:**
for every `g : ℕ` and `A > 0`, `Z_wilson(g, P, 2P / A) / c_0(2P / A)^P → Z_HK(g, A)`. -/
theorem tendsto_su2_wilsonPartition_continuum (g : ℕ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => wilsonPartition g P (2 * (P : ℝ) / A) / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
      atTop (nhds (heatKernelPartition g A)) := by
  have hsum_lim : Tendsto
      (fun P : ℕ => ∑' n : ℕ, ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * (charRatio n (2 * (P : ℝ) / A)) ^ P)
      atTop (nhds (heatKernelPartition g A)) := by
    rw [← (hasSum_heatKernelPartition g hA).tsum_eq]
    refine tendsto_tsum_of_dominated_convergence (summable_su2_wilson_dom hA)
      (fun n => by simpa [su2Casimir] using
        (tendsto_su2_wilson_ratio_continuum n hA).const_mul (((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)))) ?_
    filter_upwards [eventually_ge_atTop 1] with P hP n
    have hβ : 0 < 2 * (P : ℝ) / A := by
      have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (zpow_nonneg (by positivity) _) (pow_nonneg (charRatio_pos n hβ).le P))]
    have hzpow_le : ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) ≤ ((n : ℝ) + 1) ^ 2 := by
      simpa using zpow_le_zpow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1)
        (by omega : 2 - 2 * (g : ℤ) ≤ (2 : ℤ))
    exact mul_le_mul hzpow_le (su2_charRatio_pow_le_factorial n hP hA) (pow_nonneg (charRatio_pos n hβ).le P) (sq_nonneg _)
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  exact (((hasSum_wilsonPartition g hP (2 * (P : ℝ) / A)).div_const ((wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)).congr_fun
    fun n => by rw [← wilsonCoeff_div_zero n (2 * (P : ℝ) / A), div_pow]; ring).tsum_eq

/-- **Exact Continuum Limit of 2D `SU(2)` Wilson Loops on the Infinite Plane `ℝ²`:**
for every spin `j : ℕ` and continuum area `A₁ > 0`, `W_j^{ℝ²}(P; 2P / A₁) → (j + 1) exp(-A₁ C₂(j/2))`. -/
theorem tendsto_su2_wilsonLoopPlane_continuum (j : ℕ) {A₁ : ℝ} (hA₁ : 0 < A₁) :
    Tendsto (fun P : ℕ => wilsonLoopPlane j P (2 * (P : ℝ) / A₁))
      atTop (nhds (((j : ℝ) + 1) * Real.exp (-A₁ * su2Casimir j))) := by
  simpa [wilsonLoopPlane, su2Casimir] using (tendsto_su2_wilson_ratio_continuum j hA₁).const_mul ((j : ℝ) + 1)

/-- Exact continuum 2D `SU(2)` heat-kernel spin-`j/2` Wilson loop expectation on `S²`
with interior area `A₁` and exterior area `A₂`. -/
def su2ContWilsonLoopS2 (j : ℕ) (A₁ A₂ : ℝ) : ℝ :=
  (∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-A₂ * su2Casimir n) *
      ∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) *
        Real.exp (-A₁ * su2Casimir (j + n - 2 * k))) /
    heatKernelPartition 0 (A₁ + A₂)

/-- Normalization sanity check: the trivial spin-0 continuum `S²` Wilson loop equals `1`. -/
theorem su2ContWilsonLoopS2_zero {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    su2ContWilsonLoopS2 0 A₁ A₂ = 1 := by
  unfold su2ContWilsonLoopS2
  have hnum : (∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-A₂ * su2Casimir n) *
      ∑ k ∈ Finset.range (min 0 n + 1), (((0 + n - 2 * k : ℕ) : ℝ) + 1) *
        Real.exp (-A₁ * su2Casimir (0 + n - 2 * k))) = heatKernelPartition 0 (A₁ + A₂) := by
    rw [← (hasSum_heatKernelPartition 0 (add_pos hA₁ hA₂)).tsum_eq]
    refine tsum_congr fun n => ?_
    simp only [Nat.zero_min, Nat.zero_add, Finset.sum_range_one, mul_zero, Nat.sub_zero,
      Nat.cast_zero, sub_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    rw [show ((n : ℝ) + 1) * Real.exp (-A₂ * su2Casimir n) * (((n : ℝ) + 1) * Real.exp (-A₁ * su2Casimir n)) =
        ((n : ℝ) + 1) ^ 2 * (Real.exp (-A₂ * su2Casimir n) * Real.exp (-A₁ * su2Casimir n)) by ring,
      ← Real.exp_add]
    congr 2; ring
  rw [hnum, div_self (heatKernelPartition_pos 0 (add_pos hA₁ hA₂)).ne']

private lemma hasSum_cgMult_left (j n : ℕ) (f : ℕ → ℝ) :
    HasSum (fun m : ℕ => cgMult j m n * f m) (∑ k ∈ Finset.range (min j n + 1), f (j + n - 2 * k)) := by
  let S : Finset ℕ := (Finset.range (min j n + 1)).image (fun k => j + n - 2 * k)
  have hsupp : ∀ m : ℕ, m ∉ S → cgMult j m n * f m = 0 := fun m hm => by
    have hnot : ¬ su2ClebschGordanAllowed j m n := by
      intro ⟨hlo, hhi, ⟨r, hr⟩⟩; apply hm; rw [Finset.mem_image]
      exact ⟨(j + n - m) / 2, Finset.mem_range.mpr (by omega), by omega⟩
    simp [cgMult, hnot]
  have hfin : ∑ m ∈ S, cgMult j m n * f m = ∑ k ∈ Finset.range (min j n + 1), f (j + n - 2 * k) := by
    rw [Finset.sum_image (fun k₁ hk₁ k₂ hk₂ heq => by rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; omega)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hall : su2ClebschGordanAllowed j (j + n - 2 * k) n := ⟨by omega, by omega, ⟨j + n - k, by omega⟩⟩
    simp [cgMult, hall]
  rw [← hfin]; exact hasSum_sum_of_ne_finset_zero hsupp

private lemma hasSum_wilsonLoopS2Num_charRatio (j : ℕ) {A₁ A₂ : ℕ} (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (β : ℝ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (charRatio n β) ^ A₂ *
        ∑ k ∈ Finset.range (min j n + 1), (((j + n - 2 * k : ℕ) : ℝ) + 1) * (charRatio (j + n - 2 * k) β) ^ A₁)
      (wilsonLoopS2Num j A₁ A₂ β / (wilsonCoeff 0 β) ^ (A₁ + A₂)) := by
  have hprod : HasSum
      (fun x : Σ _ : ℕ, ℕ => cgMult j x.2 x.1 * ((x.2 : ℝ) + 1) * ((x.1 : ℝ) + 1) *
        (charRatio x.2 β) ^ A₁ * (charRatio x.1 β) ^ A₂)
      (wilsonLoopS2Num j A₁ A₂ β / (wilsonCoeff 0 β) ^ (A₁ + A₂)) := by
    have h1 := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr
      ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr (hasSum_wilsonLoopS2Num j hA₁ hA₂ β))).div_const
        ((wilsonCoeff 0 β) ^ (A₁ + A₂))
    refine h1.congr_fun fun ⟨n, m⟩ => ?_
    change _ = (cgMult j m n * ((m : ℝ) + 1) * ((n : ℝ) + 1) * (wilsonCoeff m β) ^ A₁ *
      (wilsonCoeff n β) ^ A₂) / (wilsonCoeff 0 β) ^ (A₁ + A₂)
    rw [← wilsonCoeff_div_zero m β, ← wilsonCoeff_div_zero n β, div_pow, div_pow, pow_add]; ring
  refine hprod.sigma fun n => ?_
  exact ((hasSum_cgMult_left j n fun m => ((m : ℝ) + 1) * (charRatio m β) ^ A₁).mul_left
    (((n : ℝ) + 1) * (charRatio n β) ^ A₂)).congr_fun fun m => by ring

/-- **Exact Continuum Limit of 2D `SU(2)` Wilson Loops on Finite-Area `S²`:**
for every spin `j : ℕ`, plaquette ratios `m, n ≥ 1`, and unit area `a₀ > 0` (`A₁ = m a₀`,
`A₂ = n a₀`), the discrete `S²` Wilson loop converges to `su2ContWilsonLoopS2 j (m a₀) (n a₀)`. -/
theorem tendsto_su2_wilsonLoopS2_continuum (j : ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun k : ℕ => wilsonLoopS2 j (k * m) (k * n) (2 * (k : ℝ) / a₀))
      atTop (nhds (su2ContWilsonLoopS2 j ((m : ℝ) * a₀) ((n : ℝ) * a₀))) := by
  have hA1 : 0 < (m : ℝ) * a₀ := mul_pos (by exact_mod_cast (by omega : 0 < m)) ha₀
  have hA2 : 0 < (n : ℝ) * a₀ := mul_pos (by exact_mod_cast (by omega : 0 < n)) ha₀
  have hnum_lim : Tendsto
      (fun k : ℕ => ∑' r : ℕ, ((r : ℝ) + 1) * (charRatio r (2 * (k : ℝ) / a₀)) ^ (k * n) *
        ∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
          (charRatio (j + r - 2 * i) (2 * (k : ℝ) / a₀)) ^ (k * m))
      atTop (nhds (∑' r : ℕ, ((r : ℝ) + 1) * Real.exp (-((n : ℝ) * a₀) * su2Casimir r) *
        ∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
          Real.exp (-((m : ℝ) * a₀) * su2Casimir (j + r - 2 * i)))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_su2_wilson_dom ha₀).mul_left (((j : ℝ) + 1) ^ 2)) (fun r => ?_) ?_
    · exact ((tendsto_su2_wilson_ratio_mul_continuum r n ha₀).const_mul ((r : ℝ) + 1)).mul <|
        tendsto_finsetSum (Finset.range (min j r + 1)) fun i _ =>
          (tendsto_su2_wilson_ratio_mul_continuum (j + r - 2 * i) m ha₀).const_mul
            ((((j + r - 2 * i : ℕ) : ℝ) + 1))
    · filter_upwards [eventually_ge_atTop 1] with k hk r
      have hβ : 0 < 2 * (k : ℝ) / a₀ := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        positivity
      have hr_pos := charRatio_pos r hβ
      have hfin_nn : 0 ≤ ∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
          (charRatio (j + r - 2 * i) (2 * (k : ℝ) / a₀)) ^ (k * m) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (pow_nonneg (charRatio_pos _ hβ).le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_pos.le _)) hfin_nn)]
      have hfin_le : (∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
            (charRatio (j + r - 2 * i) (2 * (k : ℝ) / a₀)) ^ (k * m)) ≤
          ((j : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) := by
        have hcard : ((Finset.range (min j r + 1)).card : ℝ) ≤ (j : ℝ) + 1 := by
          rw [Finset.card_range]; exact_mod_cast Nat.succ_le_succ (Nat.min_le_left j r)
        calc ∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
              (charRatio (j + r - 2 * i) (2 * (k : ℝ) / a₀)) ^ (k * m)
            ≤ ∑ _i ∈ Finset.range (min j r + 1), (((j : ℝ) + 1) * ((r : ℝ) + 1)) :=
              Finset.sum_le_sum fun i _ => by
                have hleN : ((j + r - 2 * i : ℕ) : ℝ) ≤ (j : ℝ) + (r : ℝ) := by exact_mod_cast Nat.sub_le (j + r) (2 * i)
                exact (mul_le_of_le_one_right (by positivity)
                  (pow_le_one₀ (charRatio_pos _ hβ).le (charRatio_le_one _ hβ))).trans
                  (by nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) r])
          _ = ((Finset.range (min j r + 1)).card : ℝ) * (((j : ℝ) + 1) * ((r : ℝ) + 1)) := by simp
          _ ≤ ((j : ℝ) + 1) * (((j : ℝ) + 1) * ((r : ℝ) + 1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((j : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) := by ring
      have hpow_le : (charRatio r (2 * (k : ℝ) / a₀)) ^ (k * n) ≤ (2 / a₀) ^ r / (r.factorial : ℝ) :=
        (pow_le_pow_of_le_one hr_pos.le (charRatio_le_one r hβ) (Nat.le_mul_of_pos_right k (by omega))).trans
          (su2_charRatio_pow_le_factorial r hk ha₀)
      calc ((r : ℝ) + 1) * (charRatio r (2 * (k : ℝ) / a₀)) ^ (k * n) *
            ∑ i ∈ Finset.range (min j r + 1), (((j + r - 2 * i : ℕ) : ℝ) + 1) *
              (charRatio (j + r - 2 * i) (2 * (k : ℝ) / a₀)) ^ (k * m)
          ≤ ((r : ℝ) + 1) * ((2 / a₀) ^ r / (r.factorial : ℝ)) * (((j : ℝ) + 1) ^ 2 * ((r : ℝ) + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hfin_le hfin_nn (by positivity)
        _ = ((j : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) ^ 2 * ((2 / a₀) ^ r / (r.factorial : ℝ))) := by ring
  have hden_lim : Tendsto
      (fun k : ℕ => ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * (charRatio r (2 * (k : ℝ) / a₀)) ^ (k * (m + n)))
      atTop (nhds (heatKernelPartition 0 ((m : ℝ) * a₀ + (n : ℝ) * a₀))) := by
    rw [← (hasSum_heatKernelPartition 0 (add_pos hA1 hA2)).tsum_eq,
      show (∑' r : ℕ, ((r : ℝ) + 1) ^ (2 - 2 * ((0 : ℕ) : ℤ)) * Real.exp (-((m : ℝ) * a₀ + (n : ℝ) * a₀) * su2Casimir r)) =
        ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * Real.exp (-(((m + n : ℕ) : ℝ) * a₀) * su2Casimir r) from
        tsum_congr fun r => by
          rw [show 2 - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]; congr 2; push_cast; ring]
    refine tendsto_tsum_of_dominated_convergence (summable_su2_wilson_dom ha₀)
      (fun r => (tendsto_su2_wilson_ratio_mul_continuum r (m + n) ha₀).const_mul (((r : ℝ) + 1) ^ 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk r
    have hβ : 0 < 2 * (k : ℝ) / a₀ := by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      positivity
    have hr_pos := charRatio_pos r hβ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hr_pos.le _))]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_of_le_one hr_pos.le (charRatio_le_one r hβ) (Nat.le_mul_of_pos_right k (by omega))).trans
        (su2_charRatio_pow_le_factorial r hk ha₀)) (sq_nonneg _)
  refine (hnum_lim.div hden_lim (heatKernelPartition_pos 0 (add_pos hA1 hA2)).ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [Pi.div_apply, wilsonLoopS2]
  have hkm : 1 ≤ k * m := Nat.mul_le_mul hk hm; have hkn : 1 ≤ k * n := Nat.mul_le_mul hk hn
  have hβ : 0 < 2 * (k : ℝ) / a₀ := by
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hc0 : (wilsonCoeff 0 (2 * (k : ℝ) / a₀)) ^ (k * m + k * n) ≠ 0 := (pow_pos (wilsonCoeff_pos 0 hβ) _).ne'
  have hnum_eq := (hasSum_wilsonLoopS2Num_charRatio j hkm hkn (2 * (k : ℝ) / a₀)).tsum_eq
  have hden_eq : (∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * (charRatio r (2 * (k : ℝ) / a₀)) ^ (k * (m + n))) =
      wilsonPartition 0 (k * m + k * n) (2 * (k : ℝ) / a₀) / (wilsonCoeff 0 (2 * (k : ℝ) / a₀)) ^ (k * m + k * n) :=
    (((hasSum_wilsonPartition 0 (by omega : 1 ≤ k * m + k * n) (2 * (k : ℝ) / a₀)).div_const
      ((wilsonCoeff 0 (2 * (k : ℝ) / a₀)) ^ (k * m + k * n))).congr_fun fun r => by
        rw [show 2 - 2 * ((0 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast,
          ← wilsonCoeff_div_zero r (2 * (k : ℝ) / a₀), div_pow, mul_add]; ring).tsum_eq
  rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hc0]

/-- **Exact Continuum Limit of 2D `SU(2)` String Tension (Exact Casimir Scaling):**
for every spin `j : ℕ`, `σ_j(2 / a²) / a² → C₂(j/2) = j(j + 2) / 4` as `a → 0⁺`. -/
theorem tendsto_su2_stringTension_continuum (j : ℕ) :
    Tendsto (fun a : ℝ => su2StringTension j (2 / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (su2Casimir j)) := by
  obtain ⟨C, _, hC⟩ := charRatio_asymp j
  refine tendsto_neg_log_div_sq_of_asymp (g := fun a => charRatio j (2 / a ^ 2))
    (c := su2Casimir j) (M := C / 4) ?_
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))] with a ha
  have h0 : 0 < a := ha.1; have h1 : a < 1 := ha.2
  have ha0 : a ≠ 0 := h0.ne'
  have hβ1 : 1 ≤ 2 / a ^ 2 := (one_le_div (sq_pos_of_pos h0)).mpr (by nlinarith)
  have hb := hC hβ1
  rwa [show (j : ℝ) * ((j : ℝ) + 2) / (2 * (2 / a ^ 2)) = su2Casimir j * a ^ 2 by
      unfold su2Casimir; field_simp [ha0]; ring,
    show C / (2 / a ^ 2) ^ 2 = C / 4 * a ^ 4 by field_simp [ha0]; ring] at hb

/-! ### 3. Master Theorem and Concrete Sanity Benchmarks -/

/-- **Master Lattice-to-Continuum Limit Theorem of 2D Yang–Mills Theory (`U(1)` and `SU(2)`):**
packages exact convergence of partition functions on every closed surface `Σ_g`, uniform
heat-kernel convergence on `CompactSU 2`, infinite-plane (`ℝ²`) and finite-area (`S²`) Wilson
loops, and continuum string tensions (including exact `SU(2)` Casimir scaling). -/
theorem yang_mills_2d_wilson_to_continuum_master :
    (∀ A : ℝ, 0 < A →
      Tendsto (fun P : ℕ => u1PartitionFn P ((P : ℝ) / A) / (besselI 0 ((P : ℝ) / A)) ^ P)
        atTop (nhds (u1ThetaZ A 0))) ∧
    (∀ (q : ℤ) (A₁ : ℝ), 0 < A₁ →
      Tendsto (fun P : ℕ => u1WilsonLoopPlane q P ((P : ℝ) / A₁))
        atTop (nhds (Real.exp (-A₁ * (q : ℝ) ^ 2 / 2)))) ∧
    (∀ (q : ℤ) (m n : ℕ) (a₀ : ℝ), 1 ≤ m → 1 ≤ n → 0 < a₀ →
      Tendsto (fun k : ℕ => u1WilsonLoopS2 q (k * m) (k * n) ((k : ℝ) / a₀))
        atTop (nhds ((u1ThetaWilsonLoop q ((m : ℝ) * a₀) ((n : ℝ) * a₀) 0 : ℝ) : ℂ))) ∧
    (∀ q : ℤ,
      Tendsto (fun a : ℝ => u1StringTension q (1 / a ^ 2) / a ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((q : ℝ) ^ 2 / 2))) ∧
    (∀ A : ℝ, 0 < A →
      TendstoUniformly
        (fun P : ℕ => fun U : CompactSU 2 =>
          su2ConvPow (linkWeight (2 * (P : ℝ) / A)) P U / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
        (heatKernel A) atTop) ∧
    (∀ (g : ℕ) (A : ℝ), 0 < A →
      Tendsto (fun P : ℕ => wilsonPartition g P (2 * (P : ℝ) / A) / (wilsonCoeff 0 (2 * (P : ℝ) / A)) ^ P)
        atTop (nhds (heatKernelPartition g A))) ∧
    (∀ (j : ℕ) (A₁ : ℝ), 0 < A₁ →
      Tendsto (fun P : ℕ => wilsonLoopPlane j P (2 * (P : ℝ) / A₁))
        atTop (nhds (((j : ℝ) + 1) * Real.exp (-A₁ * su2Casimir j)))) ∧
    (∀ (j m n : ℕ) (a₀ : ℝ), 1 ≤ m → 1 ≤ n → 0 < a₀ →
      Tendsto (fun k : ℕ => wilsonLoopS2 j (k * m) (k * n) (2 * (k : ℝ) / a₀))
        atTop (nhds (su2ContWilsonLoopS2 j ((m : ℝ) * a₀) ((n : ℝ) * a₀)))) ∧
    (∀ j : ℕ,
      Tendsto (fun a : ℝ => su2StringTension j (2 / a ^ 2) / a ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (su2Casimir j))) :=
  ⟨fun _ hA => tendsto_u1_wilsonPartition_continuum hA,
    fun q _ hA₁ => tendsto_u1_wilsonLoopPlane_continuum q hA₁,
    fun q _ _ _ hm hn ha₀ => tendsto_u1_wilsonLoopS2_continuum q hm hn ha₀,
    tendsto_u1_stringTension_continuum,
    fun _ hA => tendstoUniformly_su2_wilsonConvPow_continuum hA,
    fun g _ hA => tendsto_su2_wilsonPartition_continuum g hA,
    fun j _ hA₁ => tendsto_su2_wilsonLoopPlane_continuum j hA₁,
    fun j _ _ _ hm hn ha₀ => tendsto_su2_wilsonLoopS2_continuum j hm hn ha₀,
    tendsto_su2_stringTension_continuum⟩

/-- Concrete normalization and Casimir-scaling sanity benchmarks for 2D `U(1)` and `SU(2)`. -/
theorem wilson_to_continuum_sanity_benchmarks {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    u1ThetaWilsonLoop 0 A₁ A₂ 0 = 1 ∧
    su2ContWilsonLoopS2 0 A₁ A₂ = 1 ∧
    Tendsto (fun a : ℝ => u1StringTension 1 (1 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2 : ℝ)) ∧
    Tendsto (fun a : ℝ => su2StringTension 1 (2 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 / 4 : ℝ)) ∧
    Tendsto (fun a : ℝ => su2StringTension 2 (2 / a ^ 2) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)) := by
  refine ⟨?_, su2ContWilsonLoopS2_zero hA₁ hA₂, by simpa using tendsto_u1_stringTension_continuum 1, ?_, ?_⟩
  · rw [u1ThetaWilsonLoop_zero_eq,
      show (∑' r : ℤ, Real.exp (-A₁ * ((r + (0 : ℤ) : ℤ) : ℝ) ^ 2 / 2 - A₂ * (r : ℝ) ^ 2 / 2)) =
        u1ThetaZ (A₁ + A₂) 0 from tsum_congr fun r => by congr 1; simp; ring,
      div_self (u1ThetaZ_pos (add_pos hA₁ hA₂) 0).ne']
  · have h := tendsto_su2_stringTension_continuum 1; norm_num [su2Casimir] at h; exact h
  · have h := tendsto_su2_stringTension_continuum 2; norm_num [su2Casimir] at h; exact h

end

end EverythingIsALie.YangMills2D.WilsonToContinuumLimit
