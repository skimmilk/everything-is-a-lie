/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.HigherForm.PSUNFractionalInstantons4D
import EverythingIsALie.GeneralizedSymmetries.HigherForm.HigherFormOneFormSymmetries
import EverythingIsALie.GeneralizedSymmetries.HigherForm.WittenEffectSL2Z

/-!
# Gaiotto–Kapustin–Komargodski–Seiberg (2017) Mixed `(ℤ_N^{(1)}, CP)` Anomaly at `θ = π`

This module formalizes the 4D mixed `(ℤ_N^{(1)}, CP)` 't Hooft anomaly, universal global
inconsistency theorem, 5D SPT anomaly inflow, and oblique-confinement dyon-lattice duality of
pure 4D `SU(N)` Yang–Mills theory at `θ = π` (Gaiotto–Kapustin–Komargodski–Seiberg, JHEP 05
(2017) 091):

1. **Sharp Even-`N` vs. Odd-`N` `θ = π` Anomaly Dichotomy (`gkks_theta_pi_even_odd_dichotomy`):**
   A local 4D counterterm `p ∈ ℤ` cancelling `gkksAnomalyPhase N p Q B` on all Spin 4-manifolds
   exists iff `N` is odd (`p = (N - 1) / 2`). For every even `N ≥ 2`, every `p ∈ ℤ` leaves a
   nontrivial anomaly on `S² × S²`, `T⁴`, and `K3`; for `SU(2)`, the phase equals `-1` identically.
2. **Universal Global Inconsistency for All `N ≥ 2` (`gkks_global_inconsistency_all_N`):**
   No single counterterm `p ∈ ℤ` preserves CP at both `θ = 0` (`N ∣ 2p`) and `θ = π`
   (`N ∣ (2p - (N - 1))`) since subtracting forces `N ∣ (N - 1)`. Shifting `θ → θ + 2π` jumps the
   SPT level by `p ↦ p + 1 (mod N)`.
3. **5D SPT Anomaly Inflow & IR Vacuum-Matching No-Go (`ir_vacuum_matching_no_go`):**
   Constructs the twisted `ℤ₂^{CP}` 1-cocycle `inflow5DPhase` on `(M₄ × S¹)_ε` matching
   `gkksAnomalyPhase`, ruling out a 1D invertible gapped CP- and `ℤ_N^{(1)}`-preserving phase at
   `θ = π` (even `N`) and any smooth gapped interpolation from `θ = 0` to `θ = π` (all `N ≥ 2`).
4. **Oblique Confinement & Witten-Effect Dyon Lattice at `θ = π` (`oblique_confinement_theta_pi`):**
   `C_π = C ∘ S_θ : (e, m) ↦ (-e - m, m)` negates `wittenElectricCharge π`, fixes no confining
   maximal mutually-local lattice (`pureElectricSubgroup = ⊥`) for even `N`, exchanges the monopole
   condensate `⟨(0, 1)⟩` with the oblique dyon condensate `⟨(-1, 1)⟩` for all `N ≥ 2`, and admits
   no confining lattice invariant at both `θ = 0` and `θ = π`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D

open Matrix Complex Real EverythingIsALie.Topology.VanDerBlij EverythingIsALie.Gauge
open EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. GKKS Mixed `(ℤ_N^{(1)}, CP)` Anomaly Phases at `θ = 0` and `θ = π` -/

/-- CP anomaly phase of the 4D `ℤ_N^{(1)}`-SPT counterterm `p ∈ ℤ` at `θ = 0`:
`exp (2πi (2p / (2N)) 𝒫(B)) = spt(p) / spt(-p)`. -/
def gkksAnomalyPhase0 (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) : ℂ :=
  phaseU1 (((2 * (p : ℚ)) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ))

/-- Gaiotto–Kapustin–Komargodski–Seiberg (2017) mixed `(ℤ_N^{(1)}, CP)` anomaly phase at `θ = π`
for local 4D counterterm `p ∈ ℤ`:
`exp (2πi ((2p - (N - 1)) / (2N)) 𝒫(B)) = spt(p) / (spt(-p) · thetaShiftPhase)`. -/
def gkksAnomalyPhase (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) : ℂ :=
  phaseU1 (((((2 * p - ((N : ℤ) - 1) : ℤ) : ℚ)) / (2 * (N : ℚ))) *
    (pontryaginSquareLift Q B : ℚ))

lemma gkksAnomalyPhase0_eq_ratio (N : ℕ) (p : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    gkksAnomalyPhase0 N p Q B = sptCountertermPhase N p Q B * (sptCountertermPhase N (-p) Q B)⁻¹ := by
  unfold gkksAnomalyPhase0 sptCountertermPhase; rw [← phaseU1_sub]; congr 1; push_cast; ring

lemma gkksAnomalyPhase_eq_ratio (N : ℕ) (p : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    gkksAnomalyPhase N p Q B =
      sptCountertermPhase N p Q B * (sptCountertermPhase N (-p) Q B * thetaShiftPhase N Q B)⁻¹ := by
  unfold gkksAnomalyPhase sptCountertermPhase thetaShiftPhase
  rw [← phaseU1_add, ← phaseU1_sub]; congr 1; push_cast; ring

lemma gkksAnomalyPhase_well_defined_Spin {N r : ℕ} (hN : 1 ≤ N) (p : ℤ)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B c : Fin r → ℤ) :
    gkksAnomalyPhase N p Q (B + (N : ℤ) • c) = gkksAnomalyPhase N p Q B := by
  rw [gkksAnomalyPhase_eq_ratio, gkksAnomalyPhase_eq_ratio,
    sptCountertermPhase_well_defined_Spin hN p hSymm hEven B c,
    sptCountertermPhase_well_defined_Spin hN (-p) hSymm hEven B c,
    thetaShiftPhase_well_defined hN hSymm B c]

lemma gkksAnomalyPhase_shift_N {N r : ℕ} (hN : 1 ≤ N) (p : ℤ)
    {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B : Fin r → ℤ) :
    gkksAnomalyPhase N (p + (N : ℤ)) Q B = gkksAnomalyPhase N p Q B := by
  rw [gkksAnomalyPhase_eq_ratio, gkksAnomalyPhase_eq_ratio,
    sptCountertermPhase_shift_N hN p hSymm hEven B]
  have h2 := sptCountertermPhase_shift_N hN (-(p + (N : ℤ))) hSymm hEven B
  rw [show -(p + (N : ℤ)) + (N : ℤ) = -p by ring] at h2; rw [← h2]

private lemma gkks_spin_unit_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (a : ℤ) {r : ℕ}
    (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) (hP : pontryaginSquareLift Q B = 2) :
    phaseU1 (((a : ℚ) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ)) = 1 ↔ (N : ℤ) ∣ a := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hP, phaseU1_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩; push_cast at hm
    have hmul : (a : ℚ) = (N : ℚ) * (m : ℚ) := by
      have := congrArg (fun x : ℚ => x * (N : ℚ)) hm; field_simp [hN0] at this; linarith
    exact ⟨m, by exact_mod_cast hmul⟩
  · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
    have hq : (a : ℚ) = (N : ℚ) * (m : ℚ) := by exact_mod_cast hm
    rw [hq]; push_cast; field_simp [hN0]

theorem gkksAnomalyPhase0_s2xs2_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (p : ℤ) :
    gkksAnomalyPhase0 N p s2xs2Form s2xs2UnitFlux = 1 ↔ (N : ℤ) ∣ (2 * p) := by
  simpa [gkksAnomalyPhase0] using
    gkks_spin_unit_eq_one_iff hN (2 * p) s2xs2Form s2xs2UnitFlux s2xs2_pontryagin_unit

theorem gkksAnomalyPhase_s2xs2_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (p : ℤ) :
    gkksAnomalyPhase N p s2xs2Form s2xs2UnitFlux = 1 ↔ (N : ℤ) ∣ (2 * p - ((N : ℤ) - 1)) :=
  gkks_spin_unit_eq_one_iff hN (2 * p - ((N : ℤ) - 1)) s2xs2Form s2xs2UnitFlux s2xs2_pontryagin_unit

theorem gkksAnomalyPhase_t4_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (p : ℤ) :
    gkksAnomalyPhase N p t4Form t4UnitFlux = 1 ↔ (N : ℤ) ∣ (2 * p - ((N : ℤ) - 1)) :=
  gkks_spin_unit_eq_one_iff hN (2 * p - ((N : ℤ) - 1)) t4Form t4UnitFlux t4_pontryagin_unit

theorem gkksAnomalyPhase_k3_eq_one_iff {N : ℕ} (hN : 1 ≤ N) (p : ℤ) :
    gkksAnomalyPhase N p k3Form k3UnitFlux = 1 ↔ (N : ℤ) ∣ (2 * p - ((N : ℤ) - 1)) :=
  gkks_spin_unit_eq_one_iff hN (2 * p - ((N : ℤ) - 1)) k3Form k3UnitFlux k3_pontryagin_unit

private lemma phaseU1_spin_eq_one_of_dvd {N : ℕ} (hN : 1 ≤ N) {a : ℤ} (hdvd : (N : ℤ) ∣ a)
    {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q)
    (B : Fin r → ℤ) :
    phaseU1 (((a : ℚ) / (2 * (N : ℚ))) * (pontryaginSquareLift Q B : ℚ)) = 1 := by
  obtain ⟨q, hq⟩ := hdvd; obtain ⟨m, hm⟩ := (isEvenIntersectionForm_iff_quad_even hSymm).mp hEven B
  rw [phaseU1_eq_one_iff]; refine ⟨q * m, ?_⟩
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_rat : (a : ℚ) = (N : ℚ) * (q : ℚ) := by exact_mod_cast hq
  rw [hq_rat, hm]; push_cast; field_simp [hN0]

lemma gkksAnomalyPhase_eq_one_all_Spin_of_dvd {N : ℕ} (hN : 1 ≤ N) {p : ℤ}
    (hdvd : (N : ℤ) ∣ (2 * p - ((N : ℤ) - 1))) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q) (B : Fin r → ℤ) :
    gkksAnomalyPhase N p Q B = 1 := phaseU1_spin_eq_one_of_dvd hN hdvd Q hSymm hEven B

lemma gkksAnomalyPhase0_eq_one_all_Spin_of_dvd {N : ℕ} (hN : 1 ≤ N) {p : ℤ}
    (hdvd : (N : ℤ) ∣ (2 * p)) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q) (B : Fin r → ℤ) :
    gkksAnomalyPhase0 N p Q B = 1 := by
  simpa [gkksAnomalyPhase0] using phaseU1_spin_eq_one_of_dvd hN hdvd Q hSymm hEven B

/-! ### 2. Theorem 1 — Sharp Even-`N` vs. Odd-`N` `θ = π` Anomaly Dichotomy -/

/-- For every even `N ≥ 2` and every local 4D counterterm `p ∈ ℤ`, the `θ = π` mixed anomaly is
nontrivial on `S² × S²`, `T⁴`, and `K3`. -/
theorem gkks_even_N_anomaly_nontrivial {N : ℕ} (hN : 2 ≤ N) (hEvenN : Even N) (p : ℤ) :
    gkksAnomalyPhase N p s2xs2Form s2xs2UnitFlux ≠ 1 ∧
    gkksAnomalyPhase N p t4Form t4UnitFlux ≠ 1 ∧
    gkksAnomalyPhase N p k3Form k3UnitFlux ≠ 1 := by
  have hndvd : ¬ ((N : ℤ) ∣ (2 * p - ((N : ℤ) - 1))) := by
    intro hdvd
    obtain ⟨k, hk⟩ := hEvenN
    have h2N : (2 : ℤ) ∣ (N : ℤ) := ⟨k, by omega⟩
    obtain ⟨t, ht⟩ := dvd_trans h2N hdvd
    omega
  exact ⟨(gkksAnomalyPhase_s2xs2_eq_one_iff (by omega) p).not.mpr hndvd,
    (gkksAnomalyPhase_t4_eq_one_iff (by omega) p).not.mpr hndvd,
    (gkksAnomalyPhase_k3_eq_one_iff (by omega) p).not.mpr hndvd⟩

/-- Exact `SU(2)` (`N = 2`) anomaly sign: `gkksAnomalyPhase 2 p = -1` identically for ALL `p : ℤ`
on `S² × S²`, `T⁴`, and `K3`. -/
theorem gkks_su2_theta_pi_minus_one (p : ℤ) :
    gkksAnomalyPhase 2 p s2xs2Form s2xs2UnitFlux = -1 ∧
    gkksAnomalyPhase 2 p t4Form t4UnitFlux = -1 ∧
    gkksAnomalyPhase 2 p k3Form k3UnitFlux = -1 := by
  have hval : ∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ),
      pontryaginSquareLift Q B = 2 → gkksAnomalyPhase 2 p Q B = -1 := by
    intro r Q B hP
    unfold gkksAnomalyPhase
    rw [hP]
    have hsplit : (((2 * p - ((2 : ℕ) - 1 : ℤ) : ℤ) : ℚ) / (2 * ((2 : ℕ) : ℚ))) * ((2 : ℤ) : ℚ) =
        (p : ℚ) + (-(1 / 2)) := by push_cast; ring
    rw [hsplit, phaseU1_add, phaseU1_int, one_mul, phaseU1_neg_half]
  exact ⟨hval _ _ s2xs2_pontryagin_unit, hval _ _ t4_pontryagin_unit, hval _ _ k3_pontryagin_unit⟩

/-- For every odd `N ≥ 1`, choosing `p = (N - 1) / 2` cancels the `θ = π` anomaly identically on
every Spin 4-manifold `(Q, B)`. -/
theorem gkks_odd_N_anomaly_vanishes {N : ℕ} (hN : 1 ≤ N) (hOddN : Odd N) :
    ∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ B : Fin r → ℤ, gkksAnomalyPhase N (((N : ℤ) - 1) / 2) Q B = 1 := by
  obtain ⟨k, hk⟩ := hOddN
  have hp : ((N : ℤ) - 1) / 2 = (k : ℤ) := by omega
  have hdvd : (N : ℤ) ∣ (2 * (((N : ℤ) - 1) / 2) - ((N : ℤ) - 1)) := by
    rw [hp]; exact ⟨0, by omega⟩
  exact fun {_} Q hSymm hEven B => gkksAnomalyPhase_eq_one_all_Spin_of_dvd hN hdvd Q hSymm hEven B

/-- **Theorem 1 — Sharp Even-`N` vs. Odd-`N` `θ = π` Anomaly Dichotomy:**
For every `N ≥ 2`, there exists a local 4D counterterm `p ∈ ℤ` cancelling the `θ = π` mixed
`(ℤ_N^{(1)}, CP)` anomaly on all Spin 4-manifolds if and only if `N` is odd. -/
theorem gkks_theta_pi_even_odd_dichotomy {N : ℕ} (hN : 2 ≤ N) :
    (∃ p : ℤ, ∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ B : Fin r → ℤ, gkksAnomalyPhase N p Q B = 1) ↔ Odd N := by
  constructor
  · rintro ⟨p, hp⟩
    rcases Nat.even_or_odd N with hEven | hOdd
    · exact absurd (hp s2xs2Form s2xs2Form_isSymm s2xs2Form_isEven s2xs2UnitFlux)
        (gkks_even_N_anomaly_nontrivial hN hEven p).1
    · exact hOdd
  · intro hOdd
    exact ⟨((N : ℤ) - 1) / 2, gkks_odd_N_anomaly_vanishes (by omega) hOdd⟩

/-! ### 3. Theorem 2 — Universal Global Inconsistency for All `N ≥ 2` -/

/-- **Theorem 2 — Universal Global Inconsistency for ALL `N ≥ 2` (GKKS 2017):**
For every `N ≥ 2` (both even AND odd, including `SU(3)`), no single local 4D counterterm `p ∈ ℤ`
can simultaneously preserve CP at `θ = 0` and at `θ = π` (subtracting `N ∣ 2p` and
`N ∣ (2p - (N - 1))` forces `N ∣ (N - 1)`, impossible for `N ≥ 2`). -/
theorem gkks_global_inconsistency_all_N {N : ℕ} (hN : 2 ≤ N) (p : ℤ) :
    ¬ (gkksAnomalyPhase0 N p s2xs2Form s2xs2UnitFlux = 1 ∧
        gkksAnomalyPhase N p s2xs2Form s2xs2UnitFlux = 1) := by
  rintro ⟨h0, hpi⟩
  have hd0 : (N : ℤ) ∣ (2 * p) := (gkksAnomalyPhase0_s2xs2_eq_one_iff (by omega) p).mp h0
  have hdpi : (N : ℤ) ∣ (2 * p - ((N : ℤ) - 1)) :=
    (gkksAnomalyPhase_s2xs2_eq_one_iff (by omega) p).mp hpi
  have hsub : (N : ℤ) ∣ ((N : ℤ) - 1) := by simpa [sub_sub_cancel] using dvd_sub hd0 hdpi
  have hd1 : (N : ℤ) ∣ 1 := by simpa using dvd_sub (dvd_refl (N : ℤ)) hsub
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hd1
  omega

/-- **Universal `θ → θ + 2π` SPT Phase Jump:** For every `N ≥ 2` and every `p ∈ ℤ`, shifting
`θ → θ + 2π` advances the SPT level by `p ↦ p + 1` on every Spin 4-manifold, producing a strictly
nontrivial phase jump on `S² × S²`. -/
theorem theta_two_pi_spt_jump_all_N {N : ℕ} (hN : 2 ≤ N) (p : ℤ) :
    (∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ B : Fin r → ℤ,
        sptCountertermPhase N p Q B * (thetaShiftPhase N Q B)⁻¹ =
          sptCountertermPhase N (p + 1) Q B) ∧
    sptCountertermPhase N (p + 1) s2xs2Form s2xs2UnitFlux ≠
      sptCountertermPhase N p s2xs2Form s2xs2UnitFlux := by
  refine ⟨fun Q hSymm hEven B => by
      rw [thetaShiftPhase_inv_eq_spt_one (by omega) hSymm hEven B, sptCountertermPhase_add_level],
    fun heq => ?_⟩
  have hmul : sptCountertermPhase N 1 s2xs2Form s2xs2UnitFlux = 1 := by
    rw [sptCountertermPhase_add_level] at heq
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (heq.trans (mul_one _).symm)
  rw [← thetaShiftPhase_inv_eq_spt_one (by omega) s2xs2Form_isSymm s2xs2Form_isEven] at hmul
  exact thetaShiftPhase_s2xs2_ne_one hN (inv_eq_one.mp hmul)

/-- Explicit `SU(3)` (`N = 3`) global-inconsistency benchmark: `p = 0` is CP-invariant at `θ = 0`
but has cube-root-of-unity anomaly `phaseU1 (-2/3) ≠ 1` at `θ = π`, while `p = 1` is CP-invariant
at `θ = π` on all Spin 4-manifolds but is anomalous at `θ = 0`. -/
theorem gkks_su3_global_inconsistency_benchmark :
    (∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ B : Fin r → ℤ, gkksAnomalyPhase0 3 0 Q B = 1) ∧
    gkksAnomalyPhase 3 0 s2xs2Form s2xs2UnitFlux = phaseU1 (-(2 / 3)) ∧
    gkksAnomalyPhase 3 0 s2xs2Form s2xs2UnitFlux ≠ 1 ∧
    (∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ B : Fin r → ℤ, gkksAnomalyPhase 3 1 Q B = 1) ∧
    gkksAnomalyPhase0 3 1 s2xs2Form s2xs2UnitFlux ≠ 1 :=
  ⟨fun Q hS hE B => gkksAnomalyPhase0_eq_one_all_Spin_of_dvd (by omega) ⟨0, by norm_num⟩ Q hS hE B,
   by unfold gkksAnomalyPhase; rw [s2xs2_pontryagin_unit]; congr 1; norm_num,
   (gkksAnomalyPhase_s2xs2_eq_one_iff (by omega) 0).not.mpr (by norm_num),
   fun Q hS hE B => gkksAnomalyPhase_eq_one_all_Spin_of_dvd (by omega) ⟨0, by norm_num⟩ Q hS hE B,
   (gkksAnomalyPhase0_s2xs2_eq_one_iff (by omega) 1).not.mpr (by norm_num)⟩

/-- Explicit `SU(4)` (`N = 4`) even-`N` benchmark: anomalous for every `p ∈ ℤ`, with exact
fourth-root-of-unity phases `phaseU1 (-3/4)` at `p = 0` and `phaseU1 (-1/4)` at `p = 1`. -/
theorem gkks_su4_theta_pi_benchmark :
    (∀ p : ℤ, gkksAnomalyPhase 4 p s2xs2Form s2xs2UnitFlux ≠ 1) ∧
    gkksAnomalyPhase 4 0 s2xs2Form s2xs2UnitFlux = phaseU1 (-(3 / 4)) ∧
    gkksAnomalyPhase 4 1 s2xs2Form s2xs2UnitFlux = phaseU1 (-(1 / 4)) :=
  ⟨fun p => (gkks_even_N_anomaly_nontrivial (by omega) ⟨2, rfl⟩ p).1,
   by unfold gkksAnomalyPhase; rw [s2xs2_pontryagin_unit]; congr 1; norm_num,
   by unfold gkksAnomalyPhase; rw [s2xs2_pontryagin_unit]; congr 1; norm_num⟩

/-! ### 4. Theorem 3 — 5D SPT Anomaly Inflow & IR Vacuum-Matching Obstruction -/

/-- Orientation-reversing `ℤ₂^{CP}` action on `U(1)` phases: trivial at `ε = 0`, complex
conjugation (`star`) at `ε = 1`. -/
def cpPhaseAct (ε : ZMod 2) (z : ℂ) : ℂ :=
  if ε = 0 then z else star z

/-- Discrete 5D SPT anomaly inflow functional evaluated on a CP-twisted mapping torus
`(M₄ × S¹)_ε` (`ε : ZMod 2`) with intersection form `Q` and background 2-form flux `B`. -/
def inflow5DPhase (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ)
    (ε : ZMod 2) : ℂ :=
  if ε = 0 then 1 else (thetaShiftPhase N Q B)⁻¹

/-- Twisted `ℤ₂^{CP}` 1-coboundary of a local 4D SPT counterterm `p ∈ ℤ`. -/
def boundaryCoboundary4D (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) (ε : ZMod 2) : ℂ :=
  sptCountertermPhase N p Q B * (cpPhaseAct ε (sptCountertermPhase N p Q B))⁻¹

/-- Combined 5D SPT bulk inflow plus 4D local boundary counterterm variation. -/
def combinedInflowPhase (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) (ε : ZMod 2) : ℂ :=
  boundaryCoboundary4D N p Q B ε * inflow5DPhase N Q B ε

/-- `inflow5DPhase` satisfies the exact twisted `ℤ₂^{CP}` 1-cocycle identity
`ω(ε₁ + ε₂) = ω(ε₁) · (ε₁ · ω(ε₂))` in `Z¹_{CP}(ℤ₂, U(1))`. -/
theorem inflow5DPhase_twisted_cocycle (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) (ε₁ ε₂ : ZMod 2) :
    inflow5DPhase N Q B (ε₁ + ε₂) =
      inflow5DPhase N Q B ε₁ * cpPhaseAct ε₁ (inflow5DPhase N Q B ε₂) := by
  by_cases h1 : ε₁ = 0 <;> by_cases h2 : ε₂ = 0
  · subst h1; subst h2; simp [inflow5DPhase, cpPhaseAct]
  · subst h1; simp [inflow5DPhase, cpPhaseAct, h2]
  · subst h2; simp [inflow5DPhase, cpPhaseAct, h1]
  · have hε1 : ε₁ = 1 := by revert ε₁ h1; decide
    have hε2 : ε₂ = 1 := by revert ε₂ h2; decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h1ne : (1 : ZMod 2) ≠ 0 := by decide
    subst hε1; subst hε2
    simp only [inflow5DPhase, cpPhaseAct, h11, h1ne, ↓reduceIte]
    have hstar : star (thetaShiftPhase N Q B)⁻¹ = thetaShiftPhase N Q B := by
      unfold thetaShiftPhase; rw [← phaseU1_neg, star_phaseU1, neg_neg]
    rw [hstar]; exact (inv_mul_cancel₀ (Complex.exp_ne_zero _)).symm

/-- Exact 5D-4D anomaly inflow identity: at `ε = 1`, the combined bulk inflow plus 4D boundary
counterterm variation equals `gkksAnomalyPhase N p Q B` (and equals `1` at `ε = 0`). -/
theorem combinedInflowPhase_eq_gkks (N : ℕ) (p : ℤ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B : Fin r → ℤ) :
    combinedInflowPhase N p Q B 0 = 1 ∧
    combinedInflowPhase N p Q B 1 = gkksAnomalyPhase N p Q B := by
  have h1ne : (1 : ZMod 2) ≠ 0 := by decide
  constructor
  · simp only [combinedInflowPhase, boundaryCoboundary4D, inflow5DPhase, cpPhaseAct, ↓reduceIte,
      mul_one]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  · simp only [combinedInflowPhase, boundaryCoboundary4D, inflow5DPhase, cpPhaseAct,
      h1ne, ↓reduceIte, star_sptCountertermPhase]
    rw [gkksAnomalyPhase_eq_ratio, _root_.mul_inv_rev, mul_assoc]
    congr 1; ring

/-- A 1-dimensional invertible gapped 4D `ℤ_N^{(1)}`-SPT IR phase, classified on Spin 4-manifolds
by its integer counterterm level `level : ℤ` (modulo `N`). -/
structure InvertibleGappedPhase4D (N : ℕ) where
  level : ℤ

/-- **Theorem 3 — IR Vacuum-Matching No-Go Theorem:**
1. For every even `N ≥ 2`, no invertible gapped CP- and `ℤ_N^{(1)}`-preserving 4D phase can match
   the 5D SPT anomaly inflow at `θ = π`.
2. For every `N ≥ 2` (even or odd), no single invertible gapped 4D phase can simultaneously be
   CP-invariant at `θ = 0` and cancel the 5D SPT anomaly inflow at `θ = π`. -/
theorem ir_vacuum_matching_no_go {N : ℕ} (hN : 2 ≤ N) :
    (Even N → ∀ phase : InvertibleGappedPhase4D N,
      combinedInflowPhase N phase.level s2xs2Form s2xs2UnitFlux 1 ≠ 1) ∧
    (∀ phase : InvertibleGappedPhase4D N,
      ¬ (boundaryCoboundary4D N phase.level s2xs2Form s2xs2UnitFlux 1 = 1 ∧
          combinedInflowPhase N phase.level s2xs2Form s2xs2UnitFlux 1 = 1)) := by
  have h1ne : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨fun hEven phase => ?_, fun phase ⟨h0, hpi⟩ => ?_⟩
  · rw [(combinedInflowPhase_eq_gkks N phase.level s2xs2Form s2xs2UnitFlux).2]
    exact (gkks_even_N_anomaly_nontrivial hN hEven phase.level).1
  · have h0' : gkksAnomalyPhase0 N phase.level s2xs2Form s2xs2UnitFlux = 1 := by
      rw [gkksAnomalyPhase0_eq_ratio]
      simpa [boundaryCoboundary4D, cpPhaseAct, h1ne, star_sptCountertermPhase] using h0
    have hpi' : gkksAnomalyPhase N phase.level s2xs2Form s2xs2UnitFlux = 1 := by
      rwa [(combinedInflowPhase_eq_gkks N phase.level s2xs2Form s2xs2UnitFlux).2] at hpi
    exact gkks_global_inconsistency_all_N hN phase.level ⟨h0', hpi'⟩

/-! ### 5. Theorem 4 — Oblique Confinement & Witten-Effect Dyon Lattice at `θ = π` -/

/-- CP action `(e, m) ↦ (-e, m)` on the integer dyon lattice `ℤ × ℤ`. -/
def cpDyonInt (q : ℤ × ℤ) : ℤ × ℤ := (-q.1, q.2)

/-- Combined `θ = π` CP transformation `C_π = C ∘ S_θ : (e, m) ↦ (-e - m, m)` on `ℤ × ℤ`. -/
def cpThetaPiDyonInt (q : ℤ × ℤ) : ℤ × ℤ := (-q.1 - q.2, q.2)

/-- Exact factorization `C_π = C ∘ T⁻¹`, involutivity, negation of the Witten-effect physical
electric charge at `θ = π`, and exchange of monopole `(0, 1)` with oblique dyon `(-1, 1)`. -/
theorem cpThetaPiDyonInt_witten_effect (q : ℤ × ℤ) :
    cpThetaPiDyonInt q = cpDyonInt (dyonAct sl2T⁻¹ q) ∧
    cpThetaPiDyonInt (cpThetaPiDyonInt q) = q ∧
    wittenElectricCharge π (cpThetaPiDyonInt q).1 (cpThetaPiDyonInt q).2 =
      -wittenElectricCharge π q.1 q.2 ∧
    cpThetaPiDyonInt (0, 1) = (-1, 1) ∧
    cpThetaPiDyonInt (-1, 1) = (0, 1) := by
  rcases q with ⟨e, m⟩
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · rw [dyonAct_T_inv]; ext <;> simp [cpThetaPiDyonInt, cpDyonInt]; ring
  · ext <;> simp [cpThetaPiDyonInt]
  · unfold cpThetaPiDyonInt wittenElectricCharge
    have hpi : (π : ℝ) ≠ 0 := pi_ne_zero
    push_cast; field_simp [hpi]; ring

/-- Witten-effect `T`-shift `S_θ`, CP `C`, and `θ = π` CP `C_π = C ∘ S_θ` on `LineCharge N`. -/
def wittenShiftLine (N : ℕ) (x : LineCharge N) : LineCharge N := (x.1 + x.2, x.2)
def cpLine (N : ℕ) (x : LineCharge N) : LineCharge N := (-x.1, x.2)
def cpThetaPiLine (N : ℕ) (x : LineCharge N) : LineCharge N := (-x.1 - x.2, x.2)

/-- Additive involution `C_π : LineCharge N ≃+ LineCharge N`. -/
def cpThetaPiAddEquiv (N : ℕ) : LineCharge N ≃+ LineCharge N where
  toFun := cpThetaPiLine N
  invFun := cpThetaPiLine N
  left_inv x := Prod.ext (by simp [cpThetaPiLine]) rfl
  right_inv x := Prod.ext (by simp [cpThetaPiLine]) rfl
  map_add' x y := Prod.ext (by simp [cpThetaPiLine]; ring) rfl

lemma cpThetaPiLine_eq_comp (N : ℕ) (x : LineCharge N) :
    cpThetaPiLine N x = cpLine N (wittenShiftLine N x) := by
  ext <;> simp [cpThetaPiLine, cpLine, wittenShiftLine]; ring
lemma cpThetaPiLine_involutive (N : ℕ) (x : LineCharge N) :
    cpThetaPiLine N (cpThetaPiLine N x) = x := (cpThetaPiAddEquiv N).left_inv x
lemma dszSymp_cpThetaPiLine (N : ℕ) (x y : LineCharge N) :
    dszSymp N (cpThetaPiLine N x) (cpThetaPiLine N y) = -dszSymp N x y := by
  unfold dszSymp cpThetaPiLine; ring

/-- A maximal mutually-local lattice `L ≤ ℤ_N × ℤ_N` is **confining** (`pureElectricSubgroup N L = ⊥`)
iff `L = astLattice N N k` for some `k : Fin N`. -/
theorem confining_maximal_lattice_iff {N : ℕ} (hN : 1 ≤ N)
    {L : AddSubgroup (LineCharge N)} (hL : IsMaximalLocalLattice N L) :
    pureElectricSubgroup N L = ⊥ ↔ ∃ k : Fin N, L = astLattice N N k := by
  constructor
  · intro hbot
    rcases exists_unique_astLattice hN hL with ⟨⟨⟨d, hd⟩, k⟩, rfl, _⟩
    have hcard := pureElectricSubgroup_astLattice_card hN hd k
    rw [hbot, Nat.card_unique] at hcard
    have hd_eq : d = N := by
      have hmul := Nat.mul_div_cancel' hd; rw [← hcard, mul_one] at hmul; exact hmul
    subst hd_eq; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    have hcard := pureElectricSubgroup_astLattice_card hN (dvd_refl N) k
    rw [Nat.div_self (by omega)] at hcard
    have : Subsingleton (pureElectricSubgroup N (astLattice N N k)) :=
      (Nat.card_eq_one_iff_unique.mp hcard).1
    ext e; simp only [AddSubgroup.mem_bot]
    exact ⟨fun he => congrArg Subtype.val (Subsingleton.elim (⟨e, he⟩ : pureElectricSubgroup N _) 0),
      by rintro rfl; exact (pureElectricSubgroup N _).zero_mem⟩

private lemma astGenM_confining {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    astGenM N N k = ((k : ZMod N), 1) := by
  unfold astGenM; rw [Nat.div_self (by omega)]; simp

private lemma addMap_preserves_confining_iff {N : ℕ} (hN : 1 ≤ N) (k : Fin N)
    (f : LineCharge N →+ LineCharge N) (hf0 : f (astGenE N N) = 0) :
    (∀ x ∈ astLattice N N k, f x ∈ astLattice N N k) ↔
      dszSymp N (f (astGenM N N k.1)) (astGenM N N k.1) = 0 := by
  constructor
  · intro hpres
    exact ((mem_astLattice_iff hN (dvd_refl N) k _).mp
      (hpres _ (AddSubgroup.subset_closure (by simp)))).2
  · intro hsymp x hx
    have hfE : f (astGenE N N) ∈ astLattice N N k := by rw [hf0]; exact (astLattice N N k).zero_mem
    have hfM : f (astGenM N N k.1) ∈ astLattice N N k := by
      rw [mem_astLattice_iff hN (dvd_refl N) k]
      exact ⟨by unfold dszSymp astGenE; simp, hsymp⟩
    exact AddSubgroup.closure_induction (p := fun z _ => f z ∈ astLattice N N k)
      (by rintro z (rfl | rfl); exact hfE; exact hfM)
      (by rw [map_zero]; exact (astLattice N N k).zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact (astLattice N N k).add_mem ha hb)
      (fun _ _ ha => by rw [map_neg]; exact (astLattice N N k).neg_mem ha) hx

/-- Exact `C_π`-invariance criterion for a confining dyon condensate `astLattice N N k`:
preserved by `C_π` iff `N ∣ (2k + 1)`. -/
theorem cpThetaPi_preserves_confining_iff {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    (∀ x ∈ astLattice N N k, cpThetaPiLine N x ∈ astLattice N N k) ↔ N ∣ (2 * k.1 + 1) := by
  have : NeZero N := ⟨by omega⟩
  change (∀ x ∈ astLattice N N k, (cpThetaPiAddEquiv N).toAddMonoidHom x ∈ astLattice N N k) ↔ _
  rw [addMap_preserves_confining_iff hN k (cpThetaPiAddEquiv N).toAddMonoidHom
      (by change cpThetaPiLine N (astGenE N N) = 0; unfold cpThetaPiLine astGenE; simp),
    ← ZMod.natCast_eq_zero_iff]
  change dszSymp N (cpThetaPiLine N (astGenM N N k.1)) (astGenM N N k.1) = 0 ↔ _
  rw [astGenM_confining hN]
  unfold dszSymp cpThetaPiLine; simp only [mul_one, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  constructor <;> intro h <;> linear_combination -h

/-- Exact `C_0`-invariance criterion for a confining dyon condensate `astLattice N N k`:
preserved by `C : (e, m) ↦ (-e, m)` iff `N ∣ 2k`. -/
theorem cp_preserves_confining_iff {N : ℕ} (hN : 1 ≤ N) (k : Fin N) :
    (∀ x ∈ astLattice N N k, cpLine N x ∈ astLattice N N k) ↔ N ∣ (2 * k.1) := by
  have : NeZero N := ⟨by omega⟩
  let cpHom : LineCharge N →+ LineCharge N :=
    { toFun := cpLine N, map_zero' := Prod.ext neg_zero rfl
      map_add' := fun _ _ => Prod.ext (by simp [cpLine]; ring) rfl }
  change (∀ x ∈ astLattice N N k, cpHom x ∈ astLattice N N k) ↔ _
  rw [addMap_preserves_confining_iff hN k cpHom
      (by change cpLine N (astGenE N N) = 0; unfold cpLine astGenE; simp),
    ← ZMod.natCast_eq_zero_iff]
  change dszSymp N (cpLine N (astGenM N N k.1)) (astGenM N N k.1) = 0 ↔ _
  rw [astGenM_confining hN]
  unfold dszSymp cpLine; simp only [mul_one, one_mul, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> intro h <;> linear_combination -h

/-- **Theorem 4 — Oblique Confinement & Spontaneous CP Breaking on the Dyon Lattice at `θ = π`:**
1. For every even `N ≥ 2`, `C_π` fixes NO confining maximal mutually-local lattice.
2. For every `N ≥ 2`, `C_π` exchanges the pure monopole condensate `astLattice N N 0 = ⟨(0, 1)⟩`
   with the distinct oblique dyon condensate `astLattice N N (N - 1) = ⟨(-1, 1)⟩`.
3. For every `N ≥ 2`, no confining maximal mutually-local lattice is simultaneously invariant
   under `C` (at `θ = 0`) and `C_π` (at `θ = π`). -/
theorem oblique_confinement_theta_pi {N : ℕ} (hN : 2 ≤ N) :
    (Even N → ∀ L : AddSubgroup (LineCharge N),
      IsMaximalLocalLattice N L → pureElectricSubgroup N L = ⊥ →
      ∃ x ∈ L, cpThetaPiLine N x ∉ L) ∧
    (AddSubgroup.map (cpThetaPiAddEquiv N).toAddMonoidHom (astLattice N N ⟨0, by omega⟩) =
        astLattice N N ⟨N - 1, by omega⟩ ∧
      AddSubgroup.map (cpThetaPiAddEquiv N).toAddMonoidHom (astLattice N N ⟨N - 1, by omega⟩) =
        astLattice N N ⟨0, by omega⟩ ∧
      astLattice N N ⟨0, by omega⟩ ≠ astLattice N N ⟨N - 1, by omega⟩) ∧
    (∀ L : AddSubgroup (LineCharge N),
      IsMaximalLocalLattice N L → pureElectricSubgroup N L = ⊥ →
      ¬ ((∀ x ∈ L, cpLine N x ∈ L) ∧ (∀ x ∈ L, cpThetaPiLine N x ∈ L))) := by
  have : NeZero N := ⟨by omega⟩
  have hcast_pred : (((N - 1 : ℕ) : ZMod N)) = -1 := by
    have h1 : ((N - 1 + 1 : ℕ) : ZMod N) = 0 := by rw [Nat.sub_add_cancel (by omega)]; simp
    push_cast at h1; linear_combination h1
  have hgenM_img : (cpThetaPiAddEquiv N).toAddMonoidHom (astGenM N N 0) = astGenM N N (N - 1) := by
    change cpThetaPiLine N (astGenM N N 0) = astGenM N N (N - 1)
    rw [astGenM_confining (by omega), astGenM_confining (by omega), hcast_pred]
    ext <;> simp [cpThetaPiLine]
  have hgenE_img : (cpThetaPiAddEquiv N).toAddMonoidHom (astGenE N N) = astGenE N N := by
    change cpThetaPiLine N (astGenE N N) = astGenE N N; unfold cpThetaPiLine astGenE; simp
  have hmap_0 : AddSubgroup.map (cpThetaPiAddEquiv N).toAddMonoidHom
      (astLattice N N ⟨0, by omega⟩) = astLattice N N ⟨N - 1, by omega⟩ := by
    unfold astLattice; rw [AddMonoidHom.map_closure]
    apply le_antisymm <;> rw [AddSubgroup.closure_le]
    · rintro _ ⟨z, rfl | rfl, rfl⟩
      · rw [hgenE_img]; exact AddSubgroup.subset_closure (by simp)
      · rw [hgenM_img]; exact AddSubgroup.subset_closure (by simp)
    · rintro z (rfl | rfl)
      · exact AddSubgroup.subset_closure ⟨astGenE N N, Or.inl rfl, hgenE_img⟩
      · exact AddSubgroup.subset_closure ⟨astGenM N N 0, Or.inr rfl, hgenM_img⟩
  have hmap_1 : AddSubgroup.map (cpThetaPiAddEquiv N).toAddMonoidHom
      (astLattice N N ⟨N - 1, by omega⟩) = astLattice N N ⟨0, by omega⟩ := by
    rw [← hmap_0, AddSubgroup.map_map]; ext x
    simp only [AddSubgroup.mem_map, AddMonoidHom.coe_comp, Function.comp_apply]
    exact ⟨fun ⟨y, hy, hxy⟩ => hxy ▸ by simpa [cpThetaPiAddEquiv, cpThetaPiLine_involutive] using hy,
      fun hx => ⟨x, hx, by simpa [cpThetaPiAddEquiv] using cpThetaPiLine_involutive N x⟩⟩
  have hne : astLattice N N ⟨0, by omega⟩ ≠ astLattice N N ⟨N - 1, by omega⟩ := by
    intro heq
    have hinj := astLattice_injective (by omega) (dvd_refl N) (dvd_refl N)
      ⟨0, by omega⟩ ⟨N - 1, by omega⟩ heq
    have hfin : (⟨0, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
      eq_of_heq (Sigma.ext_iff.mp hinj).2
    have hval := congrArg Fin.val hfin; dsimp at hval; omega
  refine ⟨?_, ⟨hmap_0, hmap_1, hne⟩, ?_⟩
  · intro hEven L hL hbot
    rcases (confining_maximal_lattice_iff (by omega) hL).mp hbot with ⟨k, rfl⟩
    by_contra hall; push Not at hall
    obtain ⟨m, hm⟩ := hEven
    have h2dvd : 2 ∣ (2 * k.1 + 1) :=
      dvd_trans ⟨m, by omega⟩ ((cpThetaPi_preserves_confining_iff (by omega) k).mp hall)
    obtain ⟨t, ht⟩ := h2dvd; omega
  · intro L hL hbot ⟨h0, hpi⟩
    rcases (confining_maximal_lattice_iff (by omega) hL).mp hbot with ⟨k, rfl⟩
    have hd1 : N ∣ 1 := (Nat.dvd_add_right ((cp_preserves_confining_iff (by omega) k).mp h0)).mp
      ((cpThetaPi_preserves_confining_iff (by omega) k).mp hpi)
    have hle : N ≤ 1 := Nat.le_of_dvd (by norm_num) hd1; omega

/-! ### 6. Master Summary Theorem -/

/-- **Master Summary Theorem for the 4D Gaiotto–Kapustin–Komargodski–Seiberg (2017) Mixed
`(ℤ_N^{(1)}, CP)` Anomaly at `θ = π`:** Packages the even/odd `θ = π` dichotomy, universal
global inconsistency for all `N ≥ 2`, 5D SPT anomaly inflow & IR vacuum-matching no-go, oblique
confinement on the dyon lattice, and explicit `SU(2)`, `SU(3)`, `SU(4)` benchmarks. -/
theorem gkks_4d_mixed_anomaly_master :
    (∀ {N : ℕ}, 2 ≤ N →
      ((∃ p : ℤ, ∀ {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ), Q.IsSymm →
        IsEvenIntersectionForm Q → ∀ B : Fin r → ℤ, gkksAnomalyPhase N p Q B = 1) ↔ Odd N)) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ p : ℤ,
      ¬ (gkksAnomalyPhase0 N p s2xs2Form s2xs2UnitFlux = 1 ∧
          gkksAnomalyPhase N p s2xs2Form s2xs2UnitFlux = 1)) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      (Even N → ∀ phase : InvertibleGappedPhase4D N,
        combinedInflowPhase N phase.level s2xs2Form s2xs2UnitFlux 1 ≠ 1) ∧
      (∀ phase : InvertibleGappedPhase4D N,
        ¬ (boundaryCoboundary4D N phase.level s2xs2Form s2xs2UnitFlux 1 = 1 ∧
            combinedInflowPhase N phase.level s2xs2Form s2xs2UnitFlux 1 = 1))) ∧
    (∀ {N : ℕ} (hN : 2 ≤ N),
      (Even N → ∀ L : AddSubgroup (LineCharge N),
        IsMaximalLocalLattice N L → pureElectricSubgroup N L = ⊥ →
        ∃ x ∈ L, cpThetaPiLine N x ∉ L) ∧
      astLattice N N ⟨0, by omega⟩ ≠ astLattice N N ⟨N - 1, by omega⟩) ∧
    ((∀ p : ℤ, gkksAnomalyPhase 2 p s2xs2Form s2xs2UnitFlux = -1) ∧
      (gkksAnomalyPhase 3 0 s2xs2Form s2xs2UnitFlux ≠ 1 ∧
        gkksAnomalyPhase0 3 1 s2xs2Form s2xs2UnitFlux ≠ 1) ∧
      (∀ p : ℤ, gkksAnomalyPhase 4 p s2xs2Form s2xs2UnitFlux ≠ 1)) :=
  ⟨fun hN => gkks_theta_pi_even_odd_dichotomy hN,
   fun hN p => gkks_global_inconsistency_all_N hN p,
   fun hN => ir_vacuum_matching_no_go hN,
   fun hN => ⟨(oblique_confinement_theta_pi hN).1, (oblique_confinement_theta_pi hN).2.1.2.2⟩,
   ⟨fun p => (gkks_su2_theta_pi_minus_one p).1,
    ⟨gkks_su3_global_inconsistency_benchmark.2.2.1, gkks_su3_global_inconsistency_benchmark.2.2.2.2⟩,
    gkks_su4_theta_pi_benchmark.1⟩⟩

end

end EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D
