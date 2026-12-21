/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.HirzebruchMultiplicativeSequences
import EverythingIsALie.Gauge.StandardModel.OrbifoldAnd6DAnomalies
import EverythingIsALie.Gauge.StandardModel.HigherDimAndGreenSchwarz
import EverythingIsALie.Topology.DiracEta.VanDerBlijSpinCIndex

/-!
# Alvarez-Gaumé–Witten 6D (`273`) & 10D (`496`) Anomalies and Geometric Index Benchmarks

First-principles derivation of gravitational anomaly polynomials and manifold index invariants
directly from the Hirzebruch multiplicative sequences (`Q_L`, `Q_Ahat`, `Q_Td`) proved in
`HirzebruchMultiplicativeSequences.lean`:

1. **Atiyah–Singer Chiral Gravitational Anomaly Generating Series:**
   - Spin-`1/2` Weyl fermion `I_{1/2} = Â(R)`, spin-`3/2` Rarita–Schwinger gravitino
     `I_{3/2} = Â(R) * (ch(T_ℂ) - 1)`, and self-dual antisymmetric tensor `I_A = -(1/8) L(R)`.
2. **6D `𝒩 = (1, 0)` Gravitational Anomaly Cancellation (`n_H - n_V + 29 n_T = 273`):**
   - Exact derivation from `I_{3/2}`, `I_A`, `I_{1/2}` on `6D` Pontryagin roots (`length = 3`).
   - Exact cancellation equivalence `sixDGravAnomaly nH nV nT = 0`, residual `((9 - nT)/128) (tr R²)²`,
     vanishing at `nT = 9`, and exact bridge to `Gauge.StandardModel.sixDTwoFactorI8` at `nT = 1`.
3. **10D `𝒩 = 1` Gravitational Anomaly Cancellation (`dim(G) = 496`):**
   - Exact derivation from `I_{3/2} - I_{1/2} + ch_adj(F) Â(R)` on `10D` Pontryagin roots
     (`length = 5`).
   - Exact irreducible `tr R⁶` cancellation equivalence `dimG = 496` and exact bridge
     `48 * tenDFullI12 = Gauge.StandardModel.tenDI12`.
4. **Concrete Geometric & Rokhlin Benchmarks:**
   - `ℂℙ^n` signatures (`L₁(ℂℙ²) = L₂(ℂℙ⁴) = L₃(ℂℙ⁶) = 1`) and Todd genera
     (`Td₁(ℂℙ¹) = Td₂(ℂℙ²) = Td₃(ℂℙ³) = Td₄(ℂℙ⁴) = 1`).
   - Smooth degree-`d` hypersurfaces `X_d ⊂ ℂℙ³` via adjunction `(1 + h)⁴ / (1 + d h)`:
     exact `σ(X_d)`, `Â(X_d)`, `Td(X_d)`, universal Rokhlin divisibility `16 ∣ σ(X_d)` and
     `2 ∣ Â(X_d)` for all Spin (`Even d`) hypersurfaces, and exact `K3` (`d = 4`) / `ℂℙ²`
     agreement with `VanDerBlij.k3Form` and `VanDerBlij.cp2Form`.
-/

namespace EverythingIsALie.Topology.Hirzebruch
open EverythingIsALie.Gauge.StandardModel
open EverythingIsALie.Gauge.RG

open PowerSeries EverythingIsALie.Gauge EverythingIsALie.Topology.VanDerBlij
open scoped BigOperators

noncomputable section

/-! ### 1. Atiyah–Singer Chiral Gravitational Anomaly Generating Series -/

/-- Complexified tangent-bundle Chern character `ch(T_ℂ) = ∑_j (exp(x_j T) + exp(-x_j T))`
for Pontryagin roots `xs : List ℚ`. -/
def tangentChernChar (xs : List ℚ) : PowerSeries ℚ :=
  (xs.map fun x => scaleSeries (expSeries 1) x + scaleSeries (expSeries (-1)) x).sum

/-- Spin-`1/2` Weyl fermion gravitational anomaly series `I_{1/2}(R) = Â(R)`. -/
def weylFermionSeries (xs : List ℚ) : PowerSeries ℚ :=
  mulSeq Q_Ahat xs

/-- Spin-`3/2` Rarita–Schwinger gravitino gravitational anomaly series
`I_{3/2}(R) = Â(R) * (ch(T_ℂ) - 1)` (with ghost subtraction `-1`). -/
def gravitinoSeries (xs : List ℚ) : PowerSeries ℚ :=
  mulSeq Q_Ahat xs * (tangentChernChar xs - 1)

/-- Self-dual antisymmetric tensor gravitational anomaly series `I_A(R) = -(1/8) L(R)`. -/
def selfDualTensorSeries (xs : List ℚ) : PowerSeries ℚ :=
  PowerSeries.C (-1 / 8 : ℚ) * mulSeq Q_L xs

/-- Formal gauge Chern character `ch(F) = dim - (1/2) f₂ T² + (1/24) f₄ T⁴ - (1/720) f₆ T⁶`
for an anti-Hermitian curvature 2-form `F` with trace invariants `(f₂, f₄, f₆)`. -/
def gaugeChernChar (dim f2 f4 f6 : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    match n with
    | 0 => dim
    | 2 => -(1 / 2) * f2
    | 4 => (1 / 24) * f4
    | 6 => -(1 / 720) * f6
    | _ => 0

/-- Exact coefficients of `ch(T_ℂ)` through degree `6` in terms of skew curvature traces. -/
theorem tangentChernChar_coeffs (xs : List ℚ) :
    coeff 0 (tangentChernChar xs) = 2 * (xs.length : ℚ) ∧
    coeff 1 (tangentChernChar xs) = 0 ∧
    coeff 2 (tangentChernChar xs) = -(1 / 2) * curvTrace 1 xs ∧
    coeff 3 (tangentChernChar xs) = 0 ∧
    coeff 4 (tangentChernChar xs) = (1 / 24) * curvTrace 2 xs ∧
    coeff 5 (tangentChernChar xs) = 0 ∧
    coeff 6 (tangentChernChar xs) = -(1 / 720) * curvTrace 3 xs := by
  induction xs with
  | nil => simp [tangentChernChar, curvTrace]
  | cons a tl ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hcons : tangentChernChar (a :: tl) =
        (scaleSeries (expSeries 1) a + scaleSeries (expSeries (-1)) a) + tangentChernChar tl := by
      simp [tangentChernChar]
    have ht1 : curvTrace 1 (a :: tl) = -2 * a ^ 2 + curvTrace 1 tl := by simp [curvTrace]; ring
    have ht2 : curvTrace 2 (a :: tl) = 2 * a ^ 4 + curvTrace 2 tl := by simp [curvTrace]; ring
    have ht3 : curvTrace 3 (a :: tl) = -2 * a ^ 6 + curvTrace 3 tl := by simp [curvTrace]; ring
    simp only [hcons, map_add, coeff_scaleSeries, coeff_expSeries, smul_eq_mul,
      h0, h1, h2, h3, h4, h5, h6, ht1, ht2, ht3, List.length_cons, Nat.cast_add, Nat.cast_one,
      Nat.factorial]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Exact degree-4, degree-8, and degree-12 Weyl fermion (`Â`) anomaly polynomials in curvature traces. -/
theorem weyl_anomaly_curvTrace (xs : List ℚ) :
    coeff 2 (weylFermionSeries xs) = (1 / 48) * curvTrace 1 xs ∧
    coeff 4 (weylFermionSeries xs) =
      (1 / 5760) * curvTrace 2 xs + (5 / 23040) * (curvTrace 1 xs) ^ 2 ∧
    coeff 6 (weylFermionSeries xs) =
      (64 * curvTrace 3 xs + 84 * curvTrace 1 xs * curvTrace 2 xs +
        35 * (curvTrace 1 xs) ^ 3) / 23224320 := by
  have hA := mulSeq_Q_Ahat_coeffs xs
  have hp := pontryaginClass_eq_curvTrace xs
  simp only [weylFermionSeries, hA.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.2,
    AHatPoly1, AHatPoly2, AHatPoly3, hp.1, hp.2.1, hp.2.2, smul_eq_mul]
  exact ⟨by ring, by ring, by ring⟩

/-- Exact degree-8 self-dual antisymmetric tensor anomaly polynomial `I_A^{(8)} = -(1/8) L₂`. -/
theorem selfDualTensor_I8_curvTrace (xs : List ℚ) :
    coeff 4 (selfDualTensorSeries xs) =
      (7 / 1440) * curvTrace 2 xs - (1 / 576) * (curvTrace 1 xs) ^ 2 := by
  have hL := mulSeq_Q_L_coeffs xs
  have hp := pontryaginClass_eq_curvTrace xs
  rw [selfDualTensorSeries, PowerSeries.coeff_C_mul, hL.2.2.2.2.1]
  simp only [LPoly2, hp.1, hp.2.1, smul_eq_mul]
  ring

/-- Exact 6D (`d = 6`, `length = 3`) spin-`3/2` gravitino degree-8 anomaly polynomial `I_{3/2}^{(8)}`. -/
theorem gravitino_6d_I8_curvTrace (xs : List ℚ) (hlen : xs.length = 3) :
    coeff 4 (gravitinoSeries xs) =
      (49 / 1152) * curvTrace 2 xs - (43 / 4608) * (curvTrace 1 xs) ^ 2 := by
  have hm := (coeff_mul_le6 (mulSeq Q_Ahat xs) (tangentChernChar xs - 1)).2.2.2.2.1
  have hA := mulSeq_Q_Ahat_coeffs xs
  have hW := weyl_anomaly_curvTrace xs
  have hT := tangentChernChar_coeffs xs
  rw [gravitinoSeries, hm]
  simp only [map_sub, coeff_one, hA.1, hA.2.1, hA.2.2.2.1, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
    hT.2.2.2.2.1, hlen]
  have hW2 : coeff 2 (mulSeq Q_Ahat xs) = (1 / 48) * curvTrace 1 xs := hW.1
  have hW4 : coeff 4 (mulSeq Q_Ahat xs) =
      (1 / 5760) * curvTrace 2 xs + (5 / 23040) * (curvTrace 1 xs) ^ 2 := hW.2.1
  rw [hW2, hW4]
  norm_num; ring

/-- Exact 10D (`d = 10`, `length = 5`) spin-`3/2` gravitino degree-12 anomaly polynomial `I_{3/2}^{(12)}`. -/
theorem gravitino_10d_I12_curvTrace (xs : List ℚ) (hlen : xs.length = 5) :
    coeff 6 (gravitinoSeries xs) =
      (-31680 * curvTrace 3 xs + 18900 * curvTrace 1 xs * curvTrace 2 xs -
        2205 * (curvTrace 1 xs) ^ 3) / 23224320 := by
  have hm := (coeff_mul_le6 (mulSeq Q_Ahat xs) (tangentChernChar xs - 1)).2.2.2.2.2.2
  have hA := mulSeq_Q_Ahat_coeffs xs
  have hW := weyl_anomaly_curvTrace xs
  have hT := tangentChernChar_coeffs xs
  rw [gravitinoSeries, hm]
  simp only [map_sub, coeff_one, hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2.2.1, hT.1, hT.2.1, hT.2.2.1,
    hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2, hlen]
  have hW2 : coeff 2 (mulSeq Q_Ahat xs) = (1 / 48) * curvTrace 1 xs := hW.1
  have hW4 : coeff 4 (mulSeq Q_Ahat xs) =
      (1 / 5760) * curvTrace 2 xs + (5 / 23040) * (curvTrace 1 xs) ^ 2 := hW.2.1
  have hW6 : coeff 6 (mulSeq Q_Ahat xs) =
      (64 * curvTrace 3 xs + 84 * curvTrace 1 xs * curvTrace 2 xs +
        35 * (curvTrace 1 xs) ^ 3) / 23224320 := hW.2.2
  rw [hW2, hW4, hW6]
  norm_num; ring

/-! ### 2. First-Principles 6D (`273`) Gravitational Anomaly Derivation -/

/-- Pure gravitational 6D `𝒩 = (1, 0)` 8-form anomaly polynomial assembled from the chiral
gravity multiplet (`-I_{3/2} - I_A`), `nT` tensor multiplets (`+nT (I_A + I_{1/2})`),
`nH` hypermultiplets (`+nH I_{1/2}`), and `nV` vector multiplets (`-nV I_{1/2}`). -/
def sixDPureGravI8 (xs : List ℚ) (nH nV nT : ℕ) : ℚ :=
  -(coeff 4 (gravitinoSeries xs)) - coeff 4 (selfDualTensorSeries xs) +
    (nT : ℚ) * (coeff 4 (selfDualTensorSeries xs) + coeff 4 (weylFermionSeries xs)) +
    ((nH : ℚ) - (nV : ℚ)) * coeff 4 (weylFermionSeries xs)

/-- Full 6D `𝒩 = (1, 0)` 8-form anomaly polynomial including two-factor gauge Chern characters. -/
def sixDFullTwoFactorI8 (xs : List ℚ) (nH nV nT : ℕ)
    (trAdj1F2 trAdj1F4 trMat1F2 trMat1F4 trAdj2F2 trAdj2F4 trMat2F2 trMat2F4 : ℚ) : ℚ :=
  -(coeff 4 (gravitinoSeries xs)) - coeff 4 (selfDualTensorSeries xs) +
    (nT : ℚ) * (coeff 4 (selfDualTensorSeries xs) + coeff 4 (weylFermionSeries xs)) +
    coeff 4 (mulSeq Q_Ahat xs *
      gaugeChernChar ((nH : ℚ) - (nV : ℚ))
        ((trMat1F2 - trAdj1F2) + (trMat2F2 - trAdj2F2))
        ((trMat1F4 - trAdj1F4) + (trMat2F4 - trAdj2F4)) 0)

/-- **First-Principles 6D Gravitational Anomaly Theorem (`n_H - n_V + 29 n_T = 273`):**
1. Exact 8-form expansion from `Q_Ahat`, `Q_L`, and `ch(T_ℂ) - 1` on any 6D curvature roots.
2. The irreducible `tr R⁴` anomaly cancels (so `I₈` is proportional to `(tr R²)²`) **if and only if**
   `sixDGravAnomaly nH nV nT = 0` (`nH - nV + 29 nT = 273`).
3. On the cancellation slice, `sixDPureGravI8 xs nH nV nT = ((9 - nT) / 128) * (tr R²)²`,
   vanishing identically at `nT = 9`.
4. At `nT = 1` and `nH - nV = 244`, the full gauge + gravitational Atiyah–Singer 8-form equals
   `Gauge.StandardModel.sixDTwoFactorI8 ((1 / 2) * tr R²) ...` identically. -/
theorem sixD_gravitational_anomaly_273_from_index :
    (∀ (xs : List ℚ) (nH nV nT : ℕ), xs.length = 3 →
      sixDPureGravI8 xs nH nV nT =
        ((sixDGravAnomaly nH nV nT : ℚ) / 5760) * curvTrace 2 xs +
          ((5 * (nH : ℚ) - 5 * (nV : ℚ) - 35 * (nT : ℚ) + 255) / 23040) *
            (curvTrace 1 xs) ^ 2) ∧
    (∀ nH nV nT : ℕ,
      (∃ c : ℚ, ∀ xs : List ℚ, xs.length = 3 →
        sixDPureGravI8 xs nH nV nT = c * (curvTrace 1 xs) ^ 2) ↔
      sixDGravAnomaly nH nV nT = 0) ∧
    (∀ (xs : List ℚ) (nH nV nT : ℕ), xs.length = 3 → sixDGravAnomaly nH nV nT = 0 →
      sixDPureGravI8 xs nH nV nT = ((9 - (nT : ℚ)) / 128) * (curvTrace 1 xs) ^ 2) ∧
    (∀ (xs : List ℚ) (nH nV : ℕ)
      (a12 a14 m12 m14 a22 a24 m22 m24 : ℚ),
      xs.length = 3 → sixDGravAnomaly nH nV 1 = 0 →
      sixDFullTwoFactorI8 xs nH nV 1 a12 a14 m12 m14 a22 a24 m22 m24 =
        sixDTwoFactorI8 ((1 / 2) * curvTrace 1 xs) a12 a14 m12 m14 a22 a24 m22 m24) := by
  have hexpand : ∀ (xs : List ℚ) (nH nV nT : ℕ), xs.length = 3 →
      sixDPureGravI8 xs nH nV nT =
        ((sixDGravAnomaly nH nV nT : ℚ) / 5760) * curvTrace 2 xs +
          ((5 * (nH : ℚ) - 5 * (nV : ℚ) - 35 * (nT : ℚ) + 255) / 23040) *
            (curvTrace 1 xs) ^ 2 := by
    intro xs nH nV nT hlen
    rw [sixDPureGravI8, gravitino_6d_I8_curvTrace xs hlen, selfDualTensor_I8_curvTrace xs,
      (weyl_anomaly_curvTrace xs).2.1]
    simp only [sixDGravAnomaly, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat]
    ring
  have hslice : ∀ (xs : List ℚ) (nH nV nT : ℕ), xs.length = 3 → sixDGravAnomaly nH nV nT = 0 →
      sixDPureGravI8 xs nH nV nT = ((9 - (nT : ℚ)) / 128) * (curvTrace 1 xs) ^ 2 := by
    intro xs nH nV nT hlen h0
    rw [hexpand xs nH nV nT hlen, h0]
    have hq : (nH : ℚ) - (nV : ℚ) + 29 * (nT : ℚ) - 273 = 0 := by
      have : ((sixDGravAnomaly nH nV nT : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      simpa [sixDGravAnomaly] using this
    have hdiff : (nH : ℚ) - (nV : ℚ) = 273 - 29 * (nT : ℚ) := by linarith
    calc ((0 : ℤ) : ℚ) / 5760 * curvTrace 2 xs +
          (5 * (nH : ℚ) - 5 * (nV : ℚ) - 35 * (nT : ℚ) + 255) / 23040 * (curvTrace 1 xs) ^ 2
        = (5 * ((nH : ℚ) - (nV : ℚ)) - 35 * (nT : ℚ) + 255) / 23040 * (curvTrace 1 xs) ^ 2 := by
            ring
      _ = (5 * (273 - 29 * (nT : ℚ)) - 35 * (nT : ℚ) + 255) / 23040 * (curvTrace 1 xs) ^ 2 := by
            rw [hdiff]
      _ = ((9 - (nT : ℚ)) / 128) * (curvTrace 1 xs) ^ 2 := by ring
  refine ⟨hexpand, ?_, hslice, ?_⟩
  · intro nH nV nT
    constructor
    · rintro ⟨c, hc⟩
      have h1 := hc [1, 0, 0] rfl
      have h2 := hc [1, 1, 0] rfl
      rw [hexpand [1, 0, 0] nH nV nT rfl] at h1
      rw [hexpand [1, 1, 0] nH nV nT rfl] at h2
      have ht1a : curvTrace 1 ([1, 0, 0] : List ℚ) = -2 := by simp [curvTrace, evenPowerSum]
      have ht2a : curvTrace 2 ([1, 0, 0] : List ℚ) = 2 := by simp [curvTrace, evenPowerSum]
      have ht1b : curvTrace 1 ([1, 1, 0] : List ℚ) = -4 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have ht2b : curvTrace 2 ([1, 1, 0] : List ℚ) = 4 := by
        simp [curvTrace, evenPowerSum]; norm_num
      rw [ht1a, ht2a] at h1; rw [ht1b, ht2b] at h2
      have hzero : (sixDGravAnomaly nH nV nT : ℚ) = 0 := by linarith
      exact_mod_cast hzero
    · intro h0
      exact ⟨(9 - (nT : ℚ)) / 128, fun xs hlen => hslice xs nH nV nT hlen h0⟩
  · intro xs nH nV a12 a14 m12 m14 a22 a24 m22 m24 hlen h0
    have hq : (nH : ℚ) - (nV : ℚ) = 244 := by
      have : ((sixDGravAnomaly nH nV 1 : ℤ) : ℚ) = 0 := by exact_mod_cast h0
      simp only [sixDGravAnomaly, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_ofNat] at this
      norm_num at this
      linarith
    have hm := (coeff_mul_le6 (mulSeq Q_Ahat xs)
      (gaugeChernChar ((nH : ℚ) - (nV : ℚ))
        ((m12 - a12) + (m22 - a22)) ((m14 - a14) + (m24 - a24)) 0)).2.2.2.2.1
    have hA := mulSeq_Q_Ahat_coeffs xs
    have hW := weyl_anomaly_curvTrace xs
    rw [sixDFullTwoFactorI8, gravitino_6d_I8_curvTrace xs hlen, selfDualTensor_I8_curvTrace xs,
      hW.2.1, hm, hA.1, hA.2.1, hA.2.2.2.1]
    have hW2 : coeff 2 (mulSeq Q_Ahat xs) = (1 / 48) * curvTrace 1 xs := hW.1
    have hW4 : coeff 4 (mulSeq Q_Ahat xs) =
        (1 / 5760) * curvTrace 2 xs + (5 / 23040) * (curvTrace 1 xs) ^ 2 := hW.2.1
    rw [hW2, hW4]
    simp only [gaugeChernChar, coeff_mk, sixDTwoFactorI8, Nat.cast_one, hq]
    ring

/-! ### 3. First-Principles 10D (`496`) Gravitational Anomaly Derivation -/

/-- Pure gravitational 10D `𝒩 = 1` 12-form anomaly polynomial from 1 gravitino, 1 opposite-chirality
dilatino, and `dimG` gauginos (`I_{3/2}^{(12)} - I_{1/2}^{(12)} + dimG * I_{1/2}^{(12)}`). -/
def tenDPureGravI12 (xs : List ℚ) (dimG : ℕ) : ℚ :=
  coeff 6 (gravitinoSeries xs) - coeff 6 (weylFermionSeries xs) +
    (dimG : ℚ) * coeff 6 (weylFermionSeries xs)

/-- Full 10D `𝒩 = 1` supergravity + Yang–Mills 12-form anomaly polynomial
`[I_{3/2} - I_{1/2} + ch_adj(F) * Â(R)]₁₂`. -/
def tenDFullI12 (xs : List ℚ) (dimG : ℕ) (f2 f4 f6 : ℚ) : ℚ :=
  coeff 6 (gravitinoSeries xs) - coeff 6 (weylFermionSeries xs) +
    coeff 6 (mulSeq Q_Ahat xs * gaugeChernChar (dimG : ℚ) f2 f4 f6)

/-- **First-Principles 10D Gravitational Anomaly Theorem (`dim(G) = 496`):**
1. Exact 12-form expansion from `Q_Ahat` and `ch(T_ℂ) - 1` on any 10D curvature roots (`length = 5`).
2. The irreducible `tr R⁶` anomaly cancels (so `I₁₂` factors through `tr R²`) **if and only if**
   `dimG = 496` (equivalently `Gauge.StandardModel.tenDGravAnomaly dimG = 0`).
3. At `dimG = 496`, the pure gravitational 12-form factors identically as
   `(1/48) * tr R² * ((1/8) tr R⁴ + (1/32) (tr R²)²)`.
4. Including the adjoint gaugino Chern character `ch_adj(F)`, `48 * tenDFullI12 xs 496 f2 f4 f6`
   equals `Gauge.StandardModel.tenDI12 (tr R²) (tr R⁴) f2 f4 f6` identically. -/
theorem tenD_gravitational_anomaly_496_from_index :
    (∀ (xs : List ℚ) (dimG : ℕ), xs.length = 5 →
      tenDPureGravI12 xs dimG =
        (-(tenDGravAnomaly dimG : ℚ) / 362880) * curvTrace 3 xs +
          ((84 * (dimG : ℚ) + 18816) / 23224320) * (curvTrace 1 xs * curvTrace 2 xs) +
          ((35 * (dimG : ℚ) - 2240) / 23224320) * (curvTrace 1 xs) ^ 3) ∧
    (∀ dimG : ℕ,
      (∃ a b : ℚ, ∀ xs : List ℚ, xs.length = 5 →
        tenDPureGravI12 xs dimG =
          curvTrace 1 xs * (a * curvTrace 2 xs + b * (curvTrace 1 xs) ^ 2)) ↔
      dimG = 496) ∧
    (∀ xs : List ℚ, xs.length = 5 →
      tenDPureGravI12 xs 496 =
        (1 / 48) * (curvTrace 1 xs *
          ((1 / 8) * curvTrace 2 xs + (1 / 32) * (curvTrace 1 xs) ^ 2))) ∧
    (∀ (xs : List ℚ) (f2 f4 f6 : ℚ), xs.length = 5 →
      48 * tenDFullI12 xs 496 f2 f4 f6 =
        tenDI12 (curvTrace 1 xs) (curvTrace 2 xs) f2 f4 f6) := by
  have hexpand : ∀ (xs : List ℚ) (dimG : ℕ), xs.length = 5 →
      tenDPureGravI12 xs dimG =
        (-(tenDGravAnomaly dimG : ℚ) / 362880) * curvTrace 3 xs +
          ((84 * (dimG : ℚ) + 18816) / 23224320) * (curvTrace 1 xs * curvTrace 2 xs) +
          ((35 * (dimG : ℚ) - 2240) / 23224320) * (curvTrace 1 xs) ^ 3 := by
    intro xs dimG hlen
    rw [tenDPureGravI12, gravitino_10d_I12_curvTrace xs hlen, (weyl_anomaly_curvTrace xs).2.2]
    simp only [tenDGravAnomaly, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    ring
  have h496 : ∀ xs : List ℚ, xs.length = 5 →
      tenDPureGravI12 xs 496 =
        (1 / 48) * (curvTrace 1 xs *
          ((1 / 8) * curvTrace 2 xs + (1 / 32) * (curvTrace 1 xs) ^ 2)) := by
    intro xs hlen
    rw [hexpand xs 496 hlen]
    norm_num [tenDGravAnomaly]; ring
  refine ⟨hexpand, ?_, h496, ?_⟩
  · intro dimG
    constructor
    · rintro ⟨a, b, hab⟩
      have h1 := hab [1, 0, 0, 0, 0] rfl
      have h2 := hab [1, 1, 0, 0, 0] rfl
      have h3 := hab [1, 1, 1, 0, 0] rfl
      rw [hexpand [1, 0, 0, 0, 0] dimG rfl] at h1
      rw [hexpand [1, 1, 0, 0, 0] dimG rfl] at h2
      rw [hexpand [1, 1, 1, 0, 0] dimG rfl] at h3
      have c1a : curvTrace 1 ([1, 0, 0, 0, 0] : List ℚ) = -2 := by simp [curvTrace, evenPowerSum]
      have c2a : curvTrace 2 ([1, 0, 0, 0, 0] : List ℚ) = 2 := by simp [curvTrace, evenPowerSum]
      have c3a : curvTrace 3 ([1, 0, 0, 0, 0] : List ℚ) = -2 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c1b : curvTrace 1 ([1, 1, 0, 0, 0] : List ℚ) = -4 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c2b : curvTrace 2 ([1, 1, 0, 0, 0] : List ℚ) = 4 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c3b : curvTrace 3 ([1, 1, 0, 0, 0] : List ℚ) = -4 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c1c : curvTrace 1 ([1, 1, 1, 0, 0] : List ℚ) = -6 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c2c : curvTrace 2 ([1, 1, 1, 0, 0] : List ℚ) = 6 := by
        simp [curvTrace, evenPowerSum]; norm_num
      have c3c : curvTrace 3 ([1, 1, 1, 0, 0] : List ℚ) = -6 := by
        simp [curvTrace, evenPowerSum]; norm_num
      rw [c1a, c2a, c3a] at h1; rw [c1b, c2b, c3b] at h2; rw [c1c, c2c, c3c] at h3
      simp only [tenDGravAnomaly, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] at h1 h2 h3
      have hdim : (dimG : ℚ) = 496 := by linarith
      exact_mod_cast hdim
    · rintro rfl
      exact ⟨1 / 384, 1 / 1536, fun xs hlen => by rw [h496 xs hlen]; ring⟩
  · intro xs f2 f4 f6 hlen
    have hm := (coeff_mul_le6 (mulSeq Q_Ahat xs)
      (gaugeChernChar ((496 : ℕ) : ℚ) f2 f4 f6)).2.2.2.2.2.2
    have hA := mulSeq_Q_Ahat_coeffs xs
    have hW := weyl_anomaly_curvTrace xs
    rw [tenDFullI12, gravitino_10d_I12_curvTrace xs hlen, hW.2.2, hm,
      hA.1, hA.2.1, hA.2.2.2.1, hA.2.2.2.2.2.1]
    have hW2 : coeff 2 (mulSeq Q_Ahat xs) = (1 / 48) * curvTrace 1 xs := hW.1
    have hW4 : coeff 4 (mulSeq Q_Ahat xs) =
        (1 / 5760) * curvTrace 2 xs + (5 / 23040) * (curvTrace 1 xs) ^ 2 := hW.2.1
    have hW6 : coeff 6 (mulSeq Q_Ahat xs) =
        (64 * curvTrace 3 xs + 84 * curvTrace 1 xs * curvTrace 2 xs +
          35 * (curvTrace 1 xs) ^ 3) / 23224320 := hW.2.2
    rw [hW2, hW4, hW6]
    simp only [gaugeChernChar, coeff_mk, tenDI12, Nat.cast_ofNat]
    ring

/-! ### 4. Concrete Geometric & Rokhlin Benchmarks (`ℂℙ^n`, Hypersurfaces `X_d ⊂ ℂℙ³`, `K3`) -/

/-- Euler-sequence Chern/Pontryagin root list `(1, ..., 1)` (`n + 1` copies) for `Tℂℙ^n`,
corresponding to total Chern class `(1 + h)^{n + 1}` and total Pontryagin class `(1 + h²)^{n + 1}`. -/
def cpnRoots (n : ℕ) : List ℚ := List.replicate (n + 1) (1 : ℚ)

/-- **Complex Projective Space `L`- and `Td`-Genus Benchmarks:**
Derived directly from `mulSeq Q_L (cpnRoots n)` and `mulSeq Q_Td (cpnRoots n)`, with exact
agreement against `VanDerBlij.cp2Form` on `ℂℙ²`. -/
theorem cpn_hirzebruch_benchmarks :
    coeff 2 (mulSeq Q_L (cpnRoots 2)) = 1 ∧
    coeff 4 (mulSeq Q_L (cpnRoots 4)) = 1 ∧
    coeff 6 (mulSeq Q_L (cpnRoots 6)) = 1 ∧
    coeff 1 (mulSeq Q_Td (cpnRoots 1)) = 1 ∧
    coeff 2 (mulSeq Q_Td (cpnRoots 2)) = 1 ∧
    coeff 3 (mulSeq Q_Td (cpnRoots 3)) = 1 ∧
    coeff 4 (mulSeq Q_Td (cpnRoots 4)) = 1 ∧
    coeff 2 (mulSeq Q_L (cpnRoots 2)) = (latticeSignature cp2Form : ℚ) ∧
    coeff 2 (spinCSeries (1 : ℚ) (cpnRoots 2)) = (spinCIndex cp2Form ![1] : ℚ) := by
  have hc : ∀ (k : ℕ) (a : ℚ) (tl : List ℚ),
      chernClass (k + 1) (a :: tl) = a * chernClass k tl + chernClass (k + 1) tl :=
    chernClass_cons_succ
  have hp : ∀ (k : ℕ) (a : ℚ) (tl : List ℚ),
      pontryaginClass (k + 1) (a :: tl) = a ^ 2 * pontryaginClass k tl + pontryaginClass (k + 1) tl :=
    pontryaginClass_cons_succ
  have hc0 : ∀ k, chernClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [chernClass, totalChern, coeff_one]
  have hp0 : ∀ k, pontryaginClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [pontryaginClass, totalPontryagin, totalChern, coeff_one]
  have hL2 : coeff 2 (mulSeq Q_L (cpnRoots 2)) = 1 := by
    rw [(mulSeq_Q_L_coeffs _).2.2.1]; simp [cpnRoots, LPoly1, hp, hp0]; norm_num
  have hL4 : coeff 4 (mulSeq Q_L (cpnRoots 4)) = 1 := by
    rw [(mulSeq_Q_L_coeffs _).2.2.2.2.1]; simp [cpnRoots, LPoly2, hp, hp0]; norm_num
  have hL6 : coeff 6 (mulSeq Q_L (cpnRoots 6)) = 1 := by
    rw [(mulSeq_Q_L_coeffs _).2.2.2.2.2.2]; simp [cpnRoots, LPoly3, hp, hp0]; norm_num
  have hT1 : coeff 1 (mulSeq Q_Td (cpnRoots 1)) = 1 := by
    rw [(mulSeq_Q_Td_coeffs _).2.1]; simp [cpnRoots, TdPoly1, hc, hc0]; norm_num
  have hT2 : coeff 2 (mulSeq Q_Td (cpnRoots 2)) = 1 := by
    rw [(mulSeq_Q_Td_coeffs _).2.2.1]; simp [cpnRoots, TdPoly2, hc, hc0]; norm_num
  have hT3 : coeff 3 (mulSeq Q_Td (cpnRoots 3)) = 1 := by
    rw [(mulSeq_Q_Td_coeffs _).2.2.2.1]; simp [cpnRoots, TdPoly3, hc, hc0]; norm_num
  have hT4 : coeff 4 (mulSeq Q_Td (cpnRoots 4)) = 1 := by
    rw [(mulSeq_Q_Td_coeffs _).2.2.2.2]; simp [cpnRoots, TdPoly4, hc, hc0]; norm_num
  have hSpinC : coeff 2 (spinCSeries (1 : ℚ) (cpnRoots 2)) = 0 := by
    rw [(spinC_index_poly_4d (1 : ℚ) (cpnRoots 2)).1]
    simp [cpnRoots, hp, hp0]; norm_num
  refine ⟨hL2, hL4, hL6, hT1, hT2, hT3, hT4, ?_, ?_⟩
  · rw [hL2, cp2Form_signature]; norm_num
  · rw [hSpinC, cp2Form_spinCIndex]; norm_num

/-- Adjunction total Chern series `c(TX_d) = (1 + h)⁴ / (1 + d h)` in `PowerSeries ℚ`
for a smooth degree-`d` hypersurface `X_d ⊂ ℂℙ³`. -/
def hypersurfaceChernSeries (d : ℚ) : PowerSeries ℚ :=
  totalChern (cpnRoots 3) * (scaleSeries linearFactor d)⁻¹

/-- Exact adjunction Chern and Pontryagin classes of a smooth degree-`d` surface `X_d ⊂ ℂℙ³`:
`c₁(X_d) = 4 - d`, `c₂(X_d) = 6 - 4 d + d²`, and `p₁(X_d) = c₁² - 2 c₂ = 4 - d²`. -/
theorem hypersurface_adjunction_classes (d : ℚ) :
    coeff 0 (hypersurfaceChernSeries d) = 1 ∧
    coeff 1 (hypersurfaceChernSeries d) = 4 - d ∧
    coeff 2 (hypersurfaceChernSeries d) = 6 - 4 * d + d ^ 2 ∧
    (coeff 1 (hypersurfaceChernSeries d)) ^ 2 - 2 * coeff 2 (hypersurfaceChernSeries d) =
      4 - d ^ 2 := by
  have hinv : hypersurfaceChernSeries d * scaleSeries linearFactor d = totalChern (cpnRoots 3) := by
    unfold hypersurfaceChernSeries
    have hconst : constantCoeff (scaleSeries linearFactor d) ≠ 0 := by
      rw [← coeff_zero_eq_constantCoeff, coeff_scaleSeries]
      simp [linearFactor]
    rw [mul_assoc, PowerSeries.inv_mul_cancel (scaleSeries linearFactor d) hconst, mul_one]
  have hm := coeff_mul_le6 (hypersurfaceChernSeries d) (scaleSeries linearFactor d)
  have e0 := hm.1.symm.trans (congrArg (coeff 0) hinv)
  have e1 := hm.2.1.symm.trans (congrArg (coeff 1) hinv)
  have e2 := hm.2.2.1.symm.trans (congrArg (coeff 2) hinv)
  have hcnil : ∀ k, chernClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [chernClass, totalChern, coeff_one]
  have hc0 : coeff 0 (totalChern (cpnRoots 3)) = 1 := chernClass_zero (cpnRoots 3)
  have hc1 : coeff 1 (totalChern (cpnRoots 3)) = 4 := by
    change chernClass 1 (cpnRoots 3) = 4
    simp [cpnRoots, chernClass_cons_succ, hcnil]; norm_num
  have hc2 : coeff 2 (totalChern (cpnRoots 3)) = 6 := by
    change chernClass 2 (cpnRoots 3) = 6
    simp [cpnRoots, chernClass_cons_succ, hcnil]; norm_num
  have hl0 : coeff 0 (scaleSeries linearFactor d) = 1 := by simp [linearFactor]
  have hl1 : coeff 1 (scaleSeries linearFactor d) = d := by simp [linearFactor]
  have hl2 : coeff 2 (scaleSeries linearFactor d) = 0 := by simp [linearFactor, PowerSeries.coeff_X]
  rw [hc0, hl0] at e0; rw [hc1, hl0, hl1] at e1; rw [hc2, hl0, hl1, hl2] at e2
  have f0 : coeff 0 (hypersurfaceChernSeries d) = 1 := by linarith
  rw [f0] at e1 e2
  have f1 : coeff 1 (hypersurfaceChernSeries d) = 4 - d := by linarith
  rw [f1] at e2
  have f2 : coeff 2 (hypersurfaceChernSeries d) = 6 - 4 * d + d ^ 2 := by linarith
  exact ⟨f0, f1, f2, by rw [f1, f2]; ring⟩

/-- Hirzebruch signature `σ(X_d) = ∫_{X_d} L₁(TX_d)` for a smooth degree-`d` surface `X_d ⊂ ℂℙ³`. -/
def hypersurfaceSignature (d : ℚ) : ℚ :=
  d * LPoly1 (4 - d ^ 2)

/-- `Â`-genus `Â(X_d) = ∫_{X_d} Â₁(TX_d)` for a smooth degree-`d` surface `X_d ⊂ ℂℙ³`. -/
def hypersurfaceAHat (d : ℚ) : ℚ :=
  d * AHatPoly1 (4 - d ^ 2)

/-- Todd genus `Td(X_d) = ∫_{X_d} Td₂(TX_d)` for a smooth degree-`d` surface `X_d ⊂ ℂℙ³`. -/
def hypersurfaceTd (d : ℚ) : ℚ :=
  d * TdPoly2 (4 - d) (6 - 4 * d + d ^ 2)

/-- **Hypersurface Index Formulas & Universal Rokhlin Divisibility on All Spin Hypersurfaces:**
1. Exact closed forms `σ(X_d) = d (4 - d²) / 3`, `Â(X_d) = d (d² - 4) / 24`, and
   `Td(X_d) = (d³ - 6 d² + 11 d) / 6`.
2. Concrete surface benchmarks at `d = 1` (`ℂℙ²`), `d = 2` (`S² × S²`), `d = 3` (cubic surface),
   and `d = 4` (`K3`: `σ = -16`, `Â = 2`, `Td = 2`).
3. **Rokhlin Divisibility (`Even d ↔ Even (4 - d)`):** For every Spin hypersurface `X_d`
   (`Even d`), `σ(X_d)` is an integer divisible by `16` and `Â(X_d)` is an even integer (`2 ∣ Â`),
   matching `VanDerBlij.k3Form` at `d = 4`. -/
theorem hypersurface_rokhlin_benchmarks :
    (∀ d : ℚ,
      hypersurfaceSignature d = d * (4 - d ^ 2) / 3 ∧
      hypersurfaceAHat d = d * (d ^ 2 - 4) / 24 ∧
      hypersurfaceTd d = (d ^ 3 - 6 * d ^ 2 + 11 * d) / 6) ∧
    (hypersurfaceSignature 1 = 1 ∧ hypersurfaceTd 1 = 1 ∧
      hypersurfaceSignature 2 = 0 ∧ hypersurfaceAHat 2 = 0 ∧ hypersurfaceTd 2 = 1 ∧
      hypersurfaceSignature 3 = -5 ∧ hypersurfaceTd 3 = 1 ∧
      hypersurfaceSignature 4 = -16 ∧ hypersurfaceAHat 4 = 2 ∧ hypersurfaceTd 4 = 2) ∧
    (∀ d : ℤ, Even (4 - d) ↔ Even d) ∧
    (∀ d : ℤ, Even d →
      ∃ m : ℤ,
        hypersurfaceSignature (d : ℚ) = ((16 * m : ℤ) : ℚ) ∧
        hypersurfaceAHat (d : ℚ) = ((-2 * m : ℤ) : ℚ)) ∧
    (hypersurfaceSignature 4 = (latticeSignature k3Form : ℚ) ∧
      hypersurfaceAHat 4 = (spinCIndex k3Form 0 : ℚ)) := by
  have hclosed : ∀ d : ℚ,
      hypersurfaceSignature d = d * (4 - d ^ 2) / 3 ∧
      hypersurfaceAHat d = d * (d ^ 2 - 4) / 24 ∧
      hypersurfaceTd d = (d ^ 3 - 6 * d ^ 2 + 11 * d) / 6 := fun d => by
    simp only [hypersurfaceSignature, hypersurfaceAHat, hypersurfaceTd,
      LPoly1, AHatPoly1, TdPoly2, smul_eq_mul]
    exact ⟨by ring, by ring, by ring⟩
  have hvals : hypersurfaceSignature 1 = 1 ∧ hypersurfaceTd 1 = 1 ∧
      hypersurfaceSignature 2 = 0 ∧ hypersurfaceAHat 2 = 0 ∧ hypersurfaceTd 2 = 1 ∧
      hypersurfaceSignature 3 = -5 ∧ hypersurfaceTd 3 = 1 ∧
      hypersurfaceSignature 4 = -16 ∧ hypersurfaceAHat 4 = 2 ∧ hypersurfaceTd 4 = 2 := by
    simp only [hypersurfaceSignature, hypersurfaceAHat, hypersurfaceTd,
      LPoly1, AHatPoly1, TdPoly2, smul_eq_mul]
    norm_num
  have hrokhlin : ∀ d : ℤ, Even d →
      ∃ m : ℤ,
        hypersurfaceSignature (d : ℚ) = ((16 * m : ℤ) : ℚ) ∧
        hypersurfaceAHat (d : ℚ) = ((-2 * m : ℤ) : ℚ) := by
    rintro d ⟨k, rfl⟩
    have h6 : (6 : ℤ) ∣ (k * (1 - k ^ 2)) := by
      have hmod : (k * (1 - k ^ 2)) % 6 = 0 := by
        have hk : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by
          omega
        rcases hk with h | h | h | h | h | h <;>
          simp [Int.mul_emod, Int.sub_emod, pow_two, h]
      exact Int.dvd_of_emod_eq_zero hmod
    rcases h6 with ⟨m, hm⟩
    refine ⟨m, ?_, ?_⟩
    · rw [(hclosed ((k + k : ℤ) : ℚ)).1]
      have hmq : (k : ℚ) * (1 - (k : ℚ) ^ 2) = 6 * (m : ℚ) := by exact_mod_cast hm
      push_cast
      have hnum : ((k : ℚ) + k) * (4 - ((k : ℚ) + k) ^ 2) = 8 * ((k : ℚ) * (1 - (k : ℚ) ^ 2)) := by
        ring
      rw [hnum, hmq]; ring
    · rw [(hclosed ((k + k : ℤ) : ℚ)).2.1]
      have hmq : (k : ℚ) * (1 - (k : ℚ) ^ 2) = 6 * (m : ℚ) := by exact_mod_cast hm
      push_cast
      have hnum : ((k : ℚ) + k) * (((k : ℚ) + k) ^ 2 - 4) = -8 * ((k : ℚ) * (1 - (k : ℚ) ^ 2)) := by
        ring
      rw [hnum, hmq]; ring
  refine ⟨hclosed, hvals, ?_, hrokhlin, ?_⟩
  · intro d; constructor <;> rintro ⟨k, hk⟩
    · exact ⟨2 - k, by omega⟩
    · exact ⟨2 - k, by omega⟩
  · rw [hvals.2.2.2.2.2.2.2.1, hvals.2.2.2.2.2.2.2.2.1, k3Form_signature, k3Form_aHat.2]
    norm_num

/-! ### 5. Master Summary Theorem -/

/-- **Master Theorem (`hirzebruch_atiyah_singer_anomaly_master`):**
Packages the complete first-principles formal-power-series derivation of Hirzebruch's `L`, `Â`,
and `Td` multiplicative sequences, the exact `Spinᶜ` identity `Q_Td = exp(x/2) * Q_Ahat`,
the 6D (`n_H - n_V + 29 n_T = 273`) and 10D (`dim(G) = 496`) Alvarez-Gaumé–Witten gravitational
anomaly cancellation theorems with exact bridges to `Gauge.StandardModel.sixDTwoFactorI8` and `Gauge.StandardModel.tenDI12`,
and the `ℂℙ^n` / degree-`d` hypersurface / Rokhlin `K3` geometric benchmarks. -/
theorem hirzebruch_atiyah_singer_anomaly_master :
    (Q_L * sinhcSeries 1 = coshSeries 1 ∧
      Q_Ahat * sinhcSeries (1 / 2) = 1 ∧
      Q_Td * tdDenomSeries = 1 ∧
      Q_Td = expSeries (1 / 2) * Q_Ahat) ∧
    (∀ nH nV nT : ℕ,
      (∃ c : ℚ, ∀ xs : List ℚ, xs.length = 3 →
        sixDPureGravI8 xs nH nV nT = c * (curvTrace 1 xs) ^ 2) ↔
      sixDGravAnomaly nH nV nT = 0) ∧
    (∀ dimG : ℕ,
      (∃ a b : ℚ, ∀ xs : List ℚ, xs.length = 5 →
        tenDPureGravI12 xs dimG =
          curvTrace 1 xs * (a * curvTrace 2 xs + b * (curvTrace 1 xs) ^ 2)) ↔
      dimG = 496) ∧
    (∀ (xs : List ℚ) (f2 f4 f6 : ℚ), xs.length = 5 →
      48 * tenDFullI12 xs 496 f2 f4 f6 =
        tenDI12 (curvTrace 1 xs) (curvTrace 2 xs) f2 f4 f6) ∧
    (coeff 2 (mulSeq Q_L (cpnRoots 2)) = 1 ∧
      coeff 4 (mulSeq Q_L (cpnRoots 4)) = 1 ∧
      coeff 6 (mulSeq Q_L (cpnRoots 6)) = 1 ∧
      coeff 4 (mulSeq Q_Td (cpnRoots 4)) = 1) ∧
    (∀ d : ℤ, Even d →
      ∃ m : ℤ,
        hypersurfaceSignature (d : ℚ) = ((16 * m : ℤ) : ℚ) ∧
        hypersurfaceAHat (d : ℚ) = ((-2 * m : ℤ) : ℚ)) ∧
    (hypersurfaceSignature 4 = (latticeSignature k3Form : ℚ) ∧
      hypersurfaceAHat 4 = (spinCIndex k3Form 0 : ℚ)) :=
  ⟨⟨Q_L_mul_sinhc, Q_Ahat_mul_sinhcHalf, Q_Td_mul_tdDenom, Q_Td_eq_expHalf_mul_Q_Ahat⟩,
   sixD_gravitational_anomaly_273_from_index.2.1,
   tenD_gravitational_anomaly_496_from_index.2.1,
   tenD_gravitational_anomaly_496_from_index.2.2.2,
   ⟨cpn_hirzebruch_benchmarks.1, cpn_hirzebruch_benchmarks.2.1,
    cpn_hirzebruch_benchmarks.2.2.1, cpn_hirzebruch_benchmarks.2.2.2.2.2.2.1⟩,
   hypersurface_rokhlin_benchmarks.2.2.2.1,
   hypersurface_rokhlin_benchmarks.2.2.2.2⟩

end

end EverythingIsALie.Topology.Hirzebruch
