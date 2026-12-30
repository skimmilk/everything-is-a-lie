/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.OSFieldStates

/-!
# Absence of Mass Gap in the 4D Compact `U(1)` Villain OS Hilbert Space (`β ≥ 170`)

Bridges the infinite-volume non-summability of gauge-invariant field-strength correlations
(`u1BulkFieldCorr_not_summable`), exact `S₄` hypercubic axis-permutation invariance
(`u1BulkFieldCorr_permuteAxes_sameDir`), and positive-time field-strength OS states
(`OSFieldStates.lean`) to prove the **absence of a mass gap** in `U1BulkOSHilbert β hβ` for every
`β ≥ 170`:

1. **Spectral Gap + `S₄` Hypercubic Symmetry ⇒ 4D Exponential Decay
   (`transfer_gap_implies_4d_exp_decay`):**
   Any uniform spectral gap `‖T_1|_{Ω^⊥}‖ ≤ e^{-m}` (`m > 0`) implies uniform-in-spatial-shift
   decay `|G_β(z)| ≤ e^m G_β(0) e^{-m |z_μ|}` along EVERY coordinate axis `μ ∈ Fin 4` (combining
   Cauchy–Schwarz on spatial shifts with `S₄` axis permutations exchanging Euclidean time and
   space), hence 4D exponential decay `|G_β(z)| ≤ e^m G_β(0) exp(-(m / 4) ‖z‖₁)`.
2. **Absence of Transfer-Operator & Hamiltonian Mass Gap (`u1_d4_villain_no_transfer_gap`,
   `u1_d4_villain_no_hamiltonian_gap`):**
   For every `β ≥ 170`, there is NO uniform spectral gap `m > 0` for `u1BulkOSTransfer β hβ 1` on
   `Ω_β^⊥`, and for every `ε > 0` there exists a nonzero state `v ⊥ Ω_β` in `osHamiltonianDomain`
   with `0 ≤ osStepEnergy v < ε` (`inf spec(H|_{Ω^⊥}) = 0`).
   Note: constructing a mass-zero one-particle photon state in the spectrum is strictly stronger
   and remains open.
-/

open scoped Real BigOperators Topology InnerProductSpace
open Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

section NoMassGap

/-- **Uniform Spatial-Shift Decay + `S₄` Hypercubic Symmetry ⇒ 4D Exponential Decay (`∀ β > 0`):**
If `T_1 = u1BulkOSTransfer β hβ 1` had a uniform spectral gap `‖T_1 v‖ ≤ exp(-m) ‖v‖` (`m > 0`)
on `Ω_β^⊥`, then `|G_β((01, 0), (01, z))| ≤ exp(m) * G_β(0) * exp(-(m / 4) * ∑ μ, |z μ|)`. -/
theorem transfer_gap_implies_4d_exp_decay {β : ℝ} (hβ : 0 < β) {m : ℝ} (hm : 0 < m)
    (hGap : ∀ v : U1BulkOSHilbert β hβ, ⟪u1BulkOSVacuum β hβ, v⟫_ℂ = 0 →
      ‖u1BulkOSTransfer β hβ 1 v‖ ≤ Real.exp (-m) * ‖v‖) :
    ∀ z : SiteZ4,
      |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤
        Real.exp m * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) *
          Real.exp (-(m / 4) * ∑ μ : Fin 4, |(z μ : ℝ)|) := by
  let G0 := u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0)
  have hG0 : 0 ≤ G0 := by
    have := u1BulkFieldQuad_nonneg hβ (Finsupp.single (dirPair01, 0) 1)
    rwa [u1BulkFieldQuad_single, one_pow, one_mul] at this
  have hGapT : ∀ (t : ℕ) (v : U1BulkOSHilbert β hβ), ⟪u1BulkOSVacuum β hβ, v⟫_ℂ = 0 →
      ‖u1BulkOSTransfer β hβ t v‖ ≤ Real.exp (-m * (t : ℝ)) * ‖v‖ := fun t => by
    induction t with
    | zero => intro v _; rw [u1BulkOSTransfer_zero, one_apply_eq_self]; simp
    | succ t ih =>
      intro v hv
      have hOrth1 : ⟪u1BulkOSVacuum β hβ, u1BulkOSTransfer β hβ t v⟫_ℂ = 0 := by
        rw [← u1BulkOSTransfer_adjoint hβ t, ContinuousLinearMap.adjoint_inner_right,
          u1BulkOSTransfer_vacuum hβ t, hv]
      have hT1 : u1BulkOSTransfer β hβ (t + 1) =
          (u1BulkOSTransfer β hβ 1).comp (u1BulkOSTransfer β hβ t) := by
        rw [add_comm, u1BulkOSTransfer_add]
      rw [hT1, ContinuousLinearMap.comp_apply]
      calc ‖u1BulkOSTransfer β hβ 1 (u1BulkOSTransfer β hβ t v)‖
          ≤ Real.exp (-m) * ‖u1BulkOSTransfer β hβ t v‖ := hGap _ hOrth1
        _ ≤ Real.exp (-m) * (Real.exp (-m * (t : ℝ)) * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ih v hv) (Real.exp_pos _).le
        _ = Real.exp (-m * ((t + 1 : ℕ) : ℝ)) * ‖v‖ := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have hSymmZ : ∀ (d : DirPair4) (z : SiteZ4),
      u1BulkFieldCorr β (d, 0) (d, -z) = u1BulkFieldCorr β (d, 0) (d, z) := fun d z => by
    have hT := u1BulkFieldCorr_translate hβ z (d, 0) (d, -z)
    have h1 : transSiteZ4 z 0 = z := funext fun ρ => by simp [transSiteZ4]
    have h2 : transSiteZ4 z (-z) = 0 := funext fun ρ => by simp [transSiteZ4]
    rw [h1, h2] at hT; rw [← hT, u1BulkFieldCorr_symm hβ]
  have hDecay01_t : ∀ z : SiteZ4, |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤
      Real.exp m * G0 * Real.exp (-m * |(z 3 : ℝ)|) := fun z => by
    have hPosT : ∀ w : SiteZ4, 0 ≤ w 3 →
        |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, w)| ≤ G0 * Real.exp (-m * (w 3 : ℝ)) := fun w hw => by
      let t : ℕ := (w 3).toNat
      have ht : (t : ℤ) = w 3 := Int.toNat_of_nonneg hw
      let y : SiteZ4 := Function.update w 3 0
      have hy : y 3 = 0 := Function.update_self 3 0 w
      have hwEq : w = transSiteZ4 (timeShiftVecZ4 (t : ℤ)) y := funext fun ρ => by
        by_cases hρ : ρ = 3
        · subst hρ; simp [transSiteZ4, timeShiftVecZ4, y, ht]
        · simp [transSiteZ4, timeShiftVecZ4, y, hρ]
      nth_rw 1 [hwEq]
      rw [← u1BulkOSFieldVec_plaq01_inner_transfer hβ y hy t]
      have hCS : |(⟪u1BulkOSFieldVec β hβ (dirPair01, 0) (le_refl 0),
          u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair01, y) hy.ge)⟫_ℂ).re| ≤
          ‖u1BulkOSFieldVec β hβ (dirPair01, 0) (le_refl 0)‖ *
            ‖u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair01, y) hy.ge)‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have hG := hGapT t _ (u1BulkOSFieldVec_orth_vacuum hβ (dirPair01, y) hy.ge)
      have hN0 : ‖u1BulkOSFieldVec β hβ (dirPair01, 0) (le_refl 0)‖ ≤ Real.sqrt G0 :=
        Real.le_sqrt_of_sq_le (u1BulkOSFieldVec_norm_sq_le_diag hβ dirPair01 (Or.inl rfl) 0 rfl)
      have hNy : ‖u1BulkOSFieldVec β hβ (dirPair01, y) hy.ge‖ ≤ Real.sqrt G0 :=
        Real.le_sqrt_of_sq_le (u1BulkOSFieldVec_norm_sq_le_diag hβ dirPair01 (Or.inl rfl) y hy)
      calc |(⟪_, _⟫_ℂ).re|
          ≤ ‖u1BulkOSFieldVec β hβ (dirPair01, 0) (le_refl 0)‖ *
              (Real.exp (-m * (t : ℝ)) * ‖u1BulkOSFieldVec β hβ (dirPair01, y) hy.ge‖) :=
            hCS.trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
        _ ≤ Real.sqrt G0 * (Real.exp (-m * (t : ℝ)) * Real.sqrt G0) :=
            mul_le_mul hN0 (mul_le_mul_of_nonneg_left hNy (Real.exp_pos _).le) (by positivity) (Real.sqrt_nonneg _)
        _ = G0 * Real.exp (-m * (w 3 : ℝ)) := by
            have htw : (t : ℝ) = (w 3 : ℝ) := by exact_mod_cast ht
            rw [htw]
            calc Real.sqrt G0 * (Real.exp (-m * (w 3 : ℝ)) * Real.sqrt G0)
                = (Real.sqrt G0 * Real.sqrt G0) * Real.exp (-m * (w 3 : ℝ)) := by ring
              _ = G0 * Real.exp (-m * (w 3 : ℝ)) := by rw [Real.mul_self_sqrt hG0]
    have hE1 : (1 : ℝ) ≤ Real.exp m := Real.one_le_exp hm.le
    by_cases hz : 0 ≤ z 3
    · have hAbs : |(z 3 : ℝ)| = (z 3 : ℝ) := abs_of_nonneg (by exact_mod_cast hz)
      rw [hAbs]
      calc |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)|
          ≤ 1 * G0 * Real.exp (-m * (z 3 : ℝ)) := by simpa using hPosT z hz
        _ ≤ Real.exp m * G0 * Real.exp (-m * (z 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE1 hG0) (Real.exp_pos _).le
    · rw [← hSymmZ dirPair01 z]
      have hNeg : 0 ≤ (-z) 3 := by simp; omega
      have hAbs : |((z 3 : ℤ) : ℝ)| = (((-z) 3 : ℤ) : ℝ) := by
        simp only [Pi.neg_apply, Int.cast_neg]; rw [abs_of_neg (by exact_mod_cast (not_le.mp hz))]
      rw [hAbs]
      calc |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, -z)|
          ≤ 1 * G0 * Real.exp (-m * (((-z) 3 : ℤ) : ℝ)) := by simpa using hPosT (-z) hNeg
        _ ≤ Real.exp m * G0 * Real.exp (-m * (((-z) 3 : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE1 hG0) (Real.exp_pos _).le
  have hDecay13_t : ∀ z : SiteZ4, |u1BulkFieldCorr β (dirPair13, 0) (dirPair13, z)| ≤
      Real.exp m * G0 * Real.exp (-m * |(z 3 : ℝ)|) := fun z => by
    have hPosT : ∀ w : SiteZ4, 0 ≤ w 3 →
        |u1BulkFieldCorr β (dirPair13, 0) (dirPair13, w)| ≤
          Real.exp m * G0 * Real.exp (-m * (w 3 : ℝ)) := fun w hw => by
      by_cases hw0 : w 3 = 0
      · rw [hw0, Int.cast_zero, mul_zero, Real.exp_zero, mul_one]
        have hCS := abs_u1BulkFieldCorr_le_sqrt_mul hβ (dirPair13, 0) (dirPair13, w)
        rw [u1BulkFieldCorr_diag_eq hβ (dirPair13, 0) (dirPair01, 0),
          u1BulkFieldCorr_diag_eq hβ (dirPair13, w) (dirPair01, 0), Real.sqrt_mul_self hG0] at hCS
        exact hCS.trans (by nlinarith [Real.one_le_exp hm.le])
      · let t : ℕ := (w 3 - 1).toNat
        have ht : ((t + 1 : ℕ) : ℤ) = w 3 := by omega
        let y : SiteZ4 := Function.update w 3 0
        have hy : y 3 = 0 := Function.update_self 3 0 w
        have hwEq : w = transSiteZ4 (timeShiftVecZ4 ((t + 1 : ℕ) : ℤ)) y := funext fun ρ => by
          by_cases hρ : ρ = 3
          · subst hρ; simp [transSiteZ4, timeShiftVecZ4, y, ht]
          · simp [transSiteZ4, timeShiftVecZ4, y, hρ]
        nth_rw 1 [hwEq]
        rw [← abs_neg, ← u1BulkOSFieldVec_plaq13_inner_transfer hβ y hy t]
        have hCS : |(⟪u1BulkOSFieldVec β hβ (dirPair13, 0) (le_refl 0),
            u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair13, y) hy.ge)⟫_ℂ).re| ≤
            ‖u1BulkOSFieldVec β hβ (dirPair13, 0) (le_refl 0)‖ *
              ‖u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair13, y) hy.ge)‖ :=
          (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
        have hG := hGapT t _ (u1BulkOSFieldVec_orth_vacuum hβ (dirPair13, y) hy.ge)
        have hN0 : ‖u1BulkOSFieldVec β hβ (dirPair13, 0) (le_refl 0)‖ ≤ Real.sqrt G0 :=
          Real.le_sqrt_of_sq_le (u1BulkOSFieldVec_norm_sq_le_diag hβ dirPair13 (Or.inr rfl) 0 rfl)
        have hNy : ‖u1BulkOSFieldVec β hβ (dirPair13, y) hy.ge‖ ≤ Real.sqrt G0 :=
          Real.le_sqrt_of_sq_le (u1BulkOSFieldVec_norm_sq_le_diag hβ dirPair13 (Or.inr rfl) y hy)
        calc |(⟪_, _⟫_ℂ).re|
            ≤ ‖u1BulkOSFieldVec β hβ (dirPair13, 0) (le_refl 0)‖ *
                (Real.exp (-m * (t : ℝ)) * ‖u1BulkOSFieldVec β hβ (dirPair13, y) hy.ge‖) :=
              hCS.trans (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
          _ ≤ Real.sqrt G0 * (Real.exp (-m * (t : ℝ)) * Real.sqrt G0) :=
              mul_le_mul hN0 (mul_le_mul_of_nonneg_left hNy (Real.exp_pos _).le) (by positivity) (Real.sqrt_nonneg _)
          _ = Real.exp m * G0 * Real.exp (-m * (w 3 : ℝ)) := by
              have htw : (w 3 : ℝ) = (t : ℝ) + 1 := by
                have h1 : (w 3 : ℝ) = ((t + 1 : ℕ) : ℝ) := by exact_mod_cast ht.symm
                push_cast at h1; exact h1
              rw [htw, show -m * ((t : ℝ) + 1) = -m + -m * (t : ℝ) by ring, Real.exp_add]
              have hCancel : Real.exp m * Real.exp (-m) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              have hSq : Real.sqrt G0 * Real.sqrt G0 = G0 := Real.mul_self_sqrt hG0
              calc Real.sqrt G0 * (Real.exp (-m * (t : ℝ)) * Real.sqrt G0)
                  = (Real.exp m * Real.exp (-m)) * (Real.sqrt G0 * Real.sqrt G0) * Real.exp (-m * (t : ℝ)) := by rw [hCancel]; ring
                _ = Real.exp m * G0 * (Real.exp (-m) * Real.exp (-m * (t : ℝ))) := by rw [hSq]; ring
    by_cases hz : 0 ≤ z 3
    · have hAbs : |(z 3 : ℝ)| = (z 3 : ℝ) := abs_of_nonneg (by exact_mod_cast hz)
      rw [hAbs]; exact hPosT z hz
    · rw [← hSymmZ dirPair13 z]
      have hNeg : 0 ≤ (-z) 3 := by simp; omega
      have hAbs : |((z 3 : ℤ) : ℝ)| = (((-z) 3 : ℤ) : ℝ) := by
        simp only [Pi.neg_apply, Int.cast_neg]; rw [abs_of_neg (by exact_mod_cast (not_le.mp hz))]
      rw [hAbs]; exact hPosT (-z) hNeg
  intro z
  have hAxis : ∀ μ : Fin 4, |u1BulkFieldCorr β (dirPair01, 0) (dirPair01, z)| ≤
      Real.exp m * G0 * Real.exp (-m * |(z μ : ℝ)|) := fun μ => by
    have hμCases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    rcases hμCases with rfl | rfl | rfl | rfl
    · have hP := u1BulkFieldCorr_permuteAxes_sameDir hβ (Equiv.swap 0 3) dirPair01 0 z
      have hD : permuteDirPair4 (Equiv.swap 0 3) dirPair01 = dirPair13 := by
        apply Subtype.ext; unfold permuteDirPair4 dirPair01 dirPair13; simp [Equiv.swap_apply_def]
      have h0 : permuteSiteZ4 (Equiv.swap 0 3) 0 = 0 := rfl
      have hCoord : permuteSiteZ4 (Equiv.swap 0 3) z 3 = z 0 := by simp [permuteSiteZ4]
      rw [← hP]; unfold permutePlaqZ4; dsimp only; rw [hD, h0, ← hCoord]; exact hDecay13_t _
    · let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 0 1
      have hP := u1BulkFieldCorr_permuteAxes_sameDir hβ σ dirPair01 0 z
      have hD : permuteDirPair4 σ dirPair01 = dirPair13 := by
        apply Subtype.ext; unfold permuteDirPair4 dirPair01 dirPair13; simp [σ, Equiv.swap_apply_def]
      have h0 : permuteSiteZ4 σ 0 = 0 := rfl
      have hCoord : permuteSiteZ4 σ z 3 = z 1 :=
        congrArg z (by rw [Equiv.symm_apply_eq]; simp [σ, Equiv.Perm.mul_apply])
      rw [← hP]; unfold permutePlaqZ4; dsimp only; rw [hD, h0, ← hCoord]; exact hDecay13_t _
    · have hP := u1BulkFieldCorr_permuteAxes_sameDir hβ (Equiv.swap 2 3) dirPair01 0 z
      have hD : permuteDirPair4 (Equiv.swap 2 3) dirPair01 = dirPair01 := by
        apply Subtype.ext; unfold permuteDirPair4 dirPair01; simp [Equiv.swap_apply_def]
      have h0 : permuteSiteZ4 (Equiv.swap 2 3) 0 = 0 := rfl
      have hCoord : permuteSiteZ4 (Equiv.swap 2 3) z 3 = z 2 := by simp [permuteSiteZ4]
      rw [← hP]; unfold permutePlaqZ4; dsimp only; rw [hD, h0, ← hCoord]; exact hDecay01_t _
    · exact hDecay01_t z
  obtain ⟨μ₀, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (fun μ => |(z μ : ℝ)|) Finset.univ_nonempty
  have hSumLe : ∑ μ : Fin 4, |(z μ : ℝ)| ≤ 4 * |(z μ₀ : ℝ)| := by
    calc ∑ μ : Fin 4, |(z μ : ℝ)| ≤ ∑ _μ : Fin 4, |(z μ₀ : ℝ)| :=
          Finset.sum_le_sum fun μ _ => hMax μ (Finset.mem_univ μ)
      _ = 4 * |(z μ₀ : ℝ)| := by rw [Finset.sum_const, Finset.card_fin]; norm_num
  have hExpLe : Real.exp (-m * |(z μ₀ : ℝ)|) ≤ Real.exp (-(m / 4) * ∑ μ : Fin 4, |(z μ : ℝ)|) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact (hAxis μ₀).trans (mul_le_mul_of_nonneg_left hExpLe (by positivity))

/-- **Absence of Transfer-Operator Mass Gap (`∀ β ≥ 170`):**
For EVERY `β ≥ 170`, `u1BulkOSTransfer β hβ 1` on `U1BulkOSHilbert β hβ` has NO uniform spectral
gap `m > 0` on `Ω_β^⊥`. -/
theorem u1_d4_villain_no_transfer_gap {β : ℝ} (hβ : 170 ≤ β) :
    let hβPos : 0 < β := by linarith
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ v : U1BulkOSHilbert β hβPos,
      ⟪u1BulkOSVacuum β hβPos, v⟫_ℂ = 0 →
        ‖u1BulkOSTransfer β hβPos 1 v‖ ≤ Real.exp (-m) * ‖v‖ := by
  intro hβPos
  rintro ⟨m, hm, hGap⟩
  exact u1BulkFieldCorr_no_exponential_decay hβ
    ⟨Real.exp m * u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0), m / 4, by linarith,
      transfer_gap_implies_4d_exp_decay hβPos hm hGap⟩

/-- **Absence of Hamiltonian Mass Gap (`inf spec(H|_{Ω^⊥}) = 0`, `∀ β ≥ 170`):**
For EVERY `β ≥ 170` and EVERY `ε > 0`, there exists a nonzero state `v ⊥ Ω_β` in
`osHamiltonianDomain` (`T_1 v ≠ 0`) with `0 ≤ osStepEnergy v < ε`.
Note: constructing a mass-zero one-particle photon state in the spectrum remains open. -/
theorem u1_d4_villain_no_hamiltonian_gap {β : ℝ} (hβ : 170 ≤ β) :
    let hβPos : 0 < β := by linarith
    ∀ ε : ℝ, 0 < ε → ∃ v : U1BulkOSHilbert β hβPos,
      v ≠ 0 ∧ ⟪u1BulkOSVacuum β hβPos, v⟫_ℂ = 0 ∧
      v ∈ osHamiltonianDomain (D₀ := u1OSKernelData β hβPos) ∧
      0 ≤ osStepEnergy (D₀ := u1OSKernelData β hβPos) v ∧
      osStepEnergy (D₀ := u1OSKernelData β hβPos) v < ε := by
  intro hβPos ε hε
  have hNoGap := u1_d4_villain_no_transfer_gap hβ
  have hEx : ∃ v : U1BulkOSHilbert β hβPos,
      ⟪u1BulkOSVacuum β hβPos, v⟫_ℂ = 0 ∧
      Real.exp (-(ε / 2)) * ‖v‖ < ‖u1BulkOSTransfer β hβPos 1 v‖ := by
    by_contra hAll; push Not at hAll
    exact hNoGap ⟨ε / 2, half_pos hε, hAll⟩
  obtain ⟨v, hvOrth, hvGt⟩ := hEx
  have hT1Pos : 0 < ‖u1BulkOSTransfer β hβPos 1 v‖ := lt_of_le_of_lt (by positivity) hvGt
  have hT1Ne : u1BulkOSTransfer β hβPos 1 v ≠ 0 := norm_pos_iff.mp hT1Pos
  have hvNe : v ≠ 0 := fun h0 => hT1Ne (by simp [h0])
  have hvDom : v ∈ osHamiltonianDomain (D₀ := u1OSKernelData β hβPos) := hT1Ne
  have hProp := osStepEnergy_properties (u1LinkMidBridge β hβPos) hvDom
  have hNormSqLe : ‖u1BulkOSTransfer β hβPos 1 v‖ ^ 2 ≤ (⟪v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ).re := by
    let ι := u1LinkMidContraction β hβPos
    have h1 : ‖u1BulkOSTransfer β hβPos 1 v‖ ^ 2 = (⟪ι v, ι (u1BulkOSTransfer β hβPos 1 v)⟫_ℂ).re := by
      have hSelf : ⟪u1BulkOSTransfer β hβPos 1 v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ =
          ⟪v, osTransferOp (u1OSKernelData β hβPos) 1 (u1BulkOSTransfer β hβPos 1 v)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, u1BulkOSTransfer_adjoint hβPos 1]
        rfl
      rw [← osLinkMidContraction_inner (u1LinkMidBridge β hβPos)] at hSelf
      have hRe := congrArg Complex.re hSelf
      rw [inner_self_eq_norm_sq_to_K] at hRe
      simpa [sq, ι, u1LinkMidContraction] using hRe
    have h2 : ‖u1BulkOSTransfer β hβPos 1 v‖ ^ 2 ≤ ‖ι v‖ * ‖u1BulkOSTransfer β hβPos 1 v‖ := by
      rw [h1]
      calc (⟪ι v, ι (u1BulkOSTransfer β hβPos 1 v)⟫_ℂ).re
          ≤ ‖⟪ι v, ι (u1BulkOSTransfer β hβPos 1 v)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ι v‖ * ‖ι (u1BulkOSTransfer β hβPos 1 v)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ι v‖ * ‖u1BulkOSTransfer β hβPos 1 v‖ :=
            mul_le_mul_of_nonneg_left (osLinkMidContraction_norm_apply_le (u1LinkMidBridge β hβPos) _) (norm_nonneg _)
    have hLe : ‖u1BulkOSTransfer β hβPos 1 v‖ ≤ ‖ι v‖ := by nlinarith
    calc ‖u1BulkOSTransfer β hβPos 1 v‖ ^ 2 ≤ ‖ι v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLe 2
      _ = (⟪v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ).re := u1LinkMidContraction_norm_sq hβPos v
  have hExpLt : Real.exp (-ε) * ‖v‖ ^ 2 < (⟪v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ).re := by
    have hSqLt : (Real.exp (-(ε / 2)) * ‖v‖) ^ 2 < ‖u1BulkOSTransfer β hβPos 1 v‖ ^ 2 :=
      pow_lt_pow_left₀ hvGt (by positivity) (by decide : 2 ≠ 0)
    have hE2 : (Real.exp (-(ε / 2)) * ‖v‖) ^ 2 = Real.exp (-ε) * ‖v‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    linarith
  have hRatLt : Real.exp (-ε) < (⟪v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ).re / ‖v‖ ^ 2 :=
    (lt_div_iff₀ (pow_pos (norm_pos_iff.mpr hvNe) 2)).mpr hExpLt
  have hELt : osStepEnergy (D₀ := u1OSKernelData β hβPos) v < ε := by
    change -Real.log ((⟪v, u1BulkOSTransfer β hβPos 1 v⟫_ℂ).re / ‖v‖ ^ 2) < ε
    have hLog := Real.log_lt_log (Real.exp_pos (-ε)) hRatLt
    rw [Real.log_exp] at hLog; linarith
  exact ⟨v, hvNe, hvOrth, hvDom, hProp.2.2.1, hELt⟩

end NoMassGap

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
