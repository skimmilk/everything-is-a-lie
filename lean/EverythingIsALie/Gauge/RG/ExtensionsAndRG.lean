/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gauge Extensions, 1-Loop `B`-Ratio Unification, Pati–Salam Selection & Discrete Anomalies

Clean, theory-independent theorems governing gauge extensions `G' ⊃ G_SM`:

1. **Exact 1-loop `B`-ratio algebra:** `B_SM = 218/115`, exact invariance under
   complete `SU(5)` multiplets (`5, 10, 15, 24`), universal linear threshold criterion
   `121 δ₂ - 71 δ₃ - 50 δ₁ > 547/6` for `B < 1.42`, pure-doublet floor `n_D ≥ 7`,
   and MSSM exact decomposition (`B_MSSM = 7/5`).
2. **`SU(4)_PS` `ℤ₂`-center top-partner selection rule:** `3(B - L) ≡ ν₄ (mod 4)`
   for every tensor-product state in `4_PS^{⊗p} ⊗ 4̄_PS^{⊗q}`, forbidding linear
   mixing of `P_LR`-protected `SU(2)_R`-singlet top partners (`X = 2/3`) with `4_PS`.
3. **Universal Abelian & Non-Abelian Discrete Gauge Anomaly Obstructions (Ibáñez–Ross):**
   Proves `single_higgs_instanton_det_one` and `su3_self_conj_dynkin_integer`, establishing
   that arbitrary non-Abelian `GL(n, ℂ)` flavor symmetry has zero SM quark instanton phase
   and forces `χ_Φ(g)^{n_Q} = 1`.
-/

namespace EverythingIsALie.Gauge.RG
/-! ### 1. Exact 1-Loop `B`-Ratio Algebra & Complete-GUT-Multiplet Invariance -/

/-- Scale-independent 1-loop canonical GUT unification `B`-ratio
`B(b₃, b₂, b₁) = (b₁ - b₂) / (b₂ - b₃)` (using `dα_a⁻¹/d ln μ = -b_a/(2π)` where
`b₃ = -7`, `b₂ = -19/6`, `b₁^{GUT} = +41/10`). -/
def bRatio (b3 b2 b1GUT : ℚ) : ℚ := (b1GUT - b2) / (b2 - b3)

/-- 1-loop SM beta coefficients (`3` generations, `1` Higgs doublet). -/
def smB3 : ℚ := -7
def smB2 : ℚ := -19 / 6
def smB1GUT : ℚ := 41 / 10

/-- Exact 1-loop Standard Model `B`-ratio: `B_SM = 218 / 115 ≈ 1.8957`. -/
theorem sm_b_ratio_exact : bRatio smB3 smB2 smB1GUT = 218 / 115 := by
  unfold bRatio smB3 smB2 smB1GUT
  norm_num

/-- **Complete GUT-Multiplet `B`-Ratio Invariance:**
Adding any complete `SU(5)` (or `SO(10)` / `E₆`) multiplet shifts `(b₃, b₂, b₁^{GUT})`
by an equal constant `Δ`, leaving the `B`-ratio strictly unchanged. -/
theorem complete_gut_multiplet_b_ratio_invariant (b3 b2 b1GUT Δ : ℚ) :
    bRatio (b3 + Δ) (b2 + Δ) (b1GUT + Δ) = bRatio b3 b2 b1GUT := by
  unfold bRatio
  ring

/-- 1-loop beta-shift vector `(δ₃, δ₂, δ₁^{GUT})` added to `(smB3, smB2, smB1GUT)`. -/
structure BetaShift where
  d3 : ℚ
  d2 : ℚ
  d1GUT : ℚ
  deriving DecidableEq, Repr

namespace BetaShift

/-- Complete `SU(5)` complex scalar representations (`5, 10, 15`) and real adjoint `24`:
each contributes an equal Dynkin shift `Δ` to all three SM gauge beta functions. -/
def su5Scalar5 : BetaShift := ⟨1 / 6, 1 / 6, 1 / 6⟩
def su5Scalar10 : BetaShift := ⟨1 / 2, 1 / 2, 1 / 2⟩
def su5Scalar15 : BetaShift := ⟨7 / 6, 7 / 6, 7 / 6⟩
def su5RealAdj24 : BetaShift := ⟨5 / 6, 5 / 6, 5 / 6⟩

/-- Adding any complete `SU(5)` multiplet (`5, 10, 15, 24`) to the SM leaves `B = 218/115`
strictly invariant—proving that canonical GUT unification **forces split thresholds**
(`p_thresh ≥ 1`). -/
theorem su5_complete_multiplets_preserve_b_ratio :
    bRatio (smB3 + su5Scalar5.d3) (smB2 + su5Scalar5.d2) (smB1GUT + su5Scalar5.d1GUT) = 218 / 115 ∧
    bRatio (smB3 + su5Scalar10.d3) (smB2 + su5Scalar10.d2) (smB1GUT + su5Scalar10.d1GUT) = 218 / 115 ∧
    bRatio (smB3 + su5Scalar15.d3) (smB2 + su5Scalar15.d2) (smB1GUT + su5Scalar15.d1GUT) = 218 / 115 ∧
    bRatio (smB3 + su5RealAdj24.d3) (smB2 + su5RealAdj24.d2) (smB1GUT + su5RealAdj24.d1GUT) = 218 / 115 := by
  unfold bRatio smB3 smB2 smB1GUT su5Scalar5 su5Scalar10 su5Scalar15 su5RealAdj24
  norm_num

/-- Universal linear unification functional `L(δ) = 121 δ₂ - 71 δ₃ - 50 δ₁`. -/
def unificationLinear (δ : BetaShift) : ℚ :=
  121 * δ.d2 - 71 * δ.d3 - 50 * δ.d1GUT

/-- **Universal 1-Loop Threshold Unification Criterion (`B < 71/50 = 1.42`):**
Provided the denominator `(smB2 + δ₂) - (smB3 + δ₃) > 0` remains positive, a BSM
threshold shift `δ` brings `B` below the experimental ceiling `71/50 = 1.42` if and only if
`121 δ₂ - 71 δ₃ - 50 δ₁ > 547 / 6`. -/
theorem universal_b_ratio_threshold_criterion (δ : BetaShift)
    (hden : 0 < (smB2 + δ.d2) - (smB3 + δ.d3)) :
    bRatio (smB3 + δ.d3) (smB2 + δ.d2) (smB1GUT + δ.d1GUT) < 71 / 50 ↔
      547 / 6 < δ.unificationLinear := by
  unfold smB2 smB3 at hden
  unfold bRatio unificationLinear smB3 smB2 smB1GUT
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Adding `n` pure complex scalar `SU(2)_L` doublets with `Y = 1/2` gives
`(δ₃, δ₂, δ₁^{GUT}) = (0, n/6, n/10)`, yielding `L = (91/6) n`. Reaching `B < 1.42`
strictly requires `n ≥ 7` extra Higgs doublets! -/
theorem pure_scalar_doublets_need_at_least_seven (n : ℕ)
    (h : 547 / 6 < (BetaShift.mk 0 ((n : ℚ) / 6) ((n : ℚ) / 10)).unificationLinear) :
    7 ≤ n := by
  unfold unificationLinear at h
  have hn : (547 : ℚ) / 91 < (n : ℚ) := by linarith
  have h6 : (6 : ℚ) < (n : ℚ) := by linarith
  exact_mod_cast (show (6 : ℕ) < n by exact_mod_cast h6)

/-- Exact MSSM beta shift (`b₃ = -3, b₂ = +1, b₁^{GUT} = 33/5`) satisfies
`B_MSSM = 7/5 = 1.40 < 71/50` with `L = 571/6`. -/
def mssmShift : BetaShift := ⟨4, 25 / 6, 5 / 2⟩

theorem mssm_b_ratio_exact :
    bRatio (smB3 + mssmShift.d3) (smB2 + mssmShift.d2) (smB1GUT + mssmShift.d1GUT) = 7 / 5 ∧
    mssmShift.unificationLinear = 571 / 6 ∧
    (547 / 6 : ℚ) < mssmShift.unificationLinear := by
  unfold bRatio unificationLinear smB3 smB2 smB1GUT mssmShift
  norm_num

end BetaShift

/-! ### 2. Pati–Salam `SU(4)_PS` `ℤ₂`-Center Top-Partner Selection Rule -/

/-- **Exact `SU(4)_PS` Quadrality vs. `B - L` Congruency:**
In any tensor-product state of `4_PS^{⊗p} ⊗ 4̄_PS^{⊗q}` containing `b` color-triplet
quarks (from `4_PS`, `3(B-L) = +1`), `b̄` antiquarks (from `4̄_PS`, `3(B-L) = -1`),
`ℓ` leptons (from `4_PS`, `3(B-L) = -3`), and `ℓ̄` antileptons (from `4̄_PS`, `3(B-L) = +3`),
with `p = b + ℓ` and `q = b̄ + ℓ̄`, the total `3(B - L)` charge and quadrality `ν₄ = p - q`
satisfy the exact algebraic identity `3(B - L) - ν₄ = -4(ℓ - ℓ̄)`. -/
theorem su4_ps_b_minus_l_quadrality_identity (b bbar l lbar : ℤ) :
    let threeBL := (b - bbar) - 3 * (l - lbar)
    let nu4 := (b + l) - (bbar + lbar)
    threeBL - nu4 = -4 * (l - lbar) := by
  dsimp only
  ring

/-- **Pati–Salam `ℤ₂`-Center Top-Partner No-Go:**
Any `SU(2)_R^{PS}`-singlet carrying the `P_LR`-protected hypercharge `X = (B - L)/2 = 2/3`
has `3(B - L) = 4`, which forces even quadrality `ν₄ ≡ 0 (mod 4)`—forbidding linear
mixing with `q_L, t_R ∈ 4_PS` (`ν₄ = 1`, odd) to all orders in `P₄`-even condensates. -/
theorem su4_ps_plr_singlet_has_even_quadrality (b bbar l lbar : ℤ)
    (hX : (b - bbar) - 3 * (l - lbar) = 4) :
    Even ((b + l) - (bbar + lbar)) := by
  have h := su4_ps_b_minus_l_quadrality_identity b bbar l lbar
  dsimp only at h
  rw [hX] at h
  refine ⟨2 + 2 * (l - lbar), ?_⟩
  linarith

/-! ### 3. Universal Non-Abelian & Abelian Discrete Gauge Anomaly Obstructions -/

/-- Universal single-Higgs instanton-determinant identity for arbitrary (Abelian or
non-Abelian) symmetry groups `G` and any number of fermion generations `n`:
if `L, R_u, R_d ∈ GL(n, ℂ)` represent `g ∈ G` on `(Q_L, u_R, d_R)`, `Y_u, Y_d ∈ GL(n, ℂ)`
are invertible Yukawa matrices, and a single Higgs transforms by `h ≠ 0` such that
`L * Y_u = (h • Y_u) * R_u` and `L * Y_d = (h⁻¹ • Y_d) * R_d`,
then the chiral instanton determinant `L.det² * R_u.det⁻¹ * R_d.det⁻¹` equals `1`. -/
theorem single_higgs_instanton_det_one {n : ℕ}
    (L R_u R_d Y_u Y_d : Matrix (Fin n) (Fin n) ℂ) (h : ℂ)
    (hh : h ≠ 0) (hYu : Y_u.det ≠ 0) (hYd : Y_d.det ≠ 0)
    (hRu : R_u.det ≠ 0) (hRd : R_d.det ≠ 0)
    (hinv_u : L * Y_u = (h • Y_u) * R_u)
    (hinv_d : L * Y_d = (h⁻¹ • Y_d) * R_d) :
    L.det ^ 2 * R_u.det⁻¹ * R_d.det⁻¹ = 1 := by
  have hdu : L.det * Y_u.det = h ^ n * (Y_u.det * R_u.det) := by
    have := congrArg Matrix.det hinv_u
    simpa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] using this
  have hdd : L.det * Y_d.det = (h⁻¹) ^ n * (Y_d.det * R_d.det) := by
    have := congrArg Matrix.det hinv_d
    simpa [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] using this
  have hu : L.det = h ^ n * R_u.det := by
    have hmul : (L.det - h ^ n * R_u.det) * Y_u.det = 0 := by linear_combination hdu
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hYu)
  have hd : L.det = (h⁻¹) ^ n * R_d.det := by
    have hmul : (L.det - (h⁻¹) ^ n * R_d.det) * Y_d.det = 0 := by linear_combination hdd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hYd)
  have h1 : L.det * R_u.det⁻¹ = h ^ n := by
    rw [hu, mul_assoc, mul_inv_cancel₀ hRu, mul_one]
  have h2 : L.det * R_d.det⁻¹ = (h⁻¹) ^ n := by
    rw [hd, mul_assoc, mul_inv_cancel₀ hRd, mul_one]
  have hhn : h ^ n * (h⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hh, one_pow]
  calc
    L.det ^ 2 * R_u.det⁻¹ * R_d.det⁻¹
        = (L.det * R_u.det⁻¹) * (L.det * R_d.det⁻¹) := by ring
    _ = h ^ n * (h⁻¹) ^ n := by rw [h1, h2]
    _ = 1 := hhn

/-- **Non-Abelian Ibáñez–Ross KSVZ Discrete-Gauge Character Lock:**
For any non-Abelian discrete gauge group `G` acting on 3 SM quark generations via
invertible `3×3` flavor matrices `(L, R_u, R_d)` preserving invertible Yukawas
`Y_u, Y_d` under a single Higgs character `h ≠ 0`, the SM quark QCD instanton
determinant is identically `1` (`single_higgs_instanton_det_one`).
Consequently, adding `n_Q` KSVZ vectorlike color triplets coupled to a scalar `Φ`
with character `χ_Φ` forces `χ_Φ^{n_Q} = 1` in any non-Green–Schwarz discrete anomaly
cancellation—and `n_Q = 1` forces `χ_Φ = 1` (trivial protection)! -/
theorem nonabelian_ibanez_ross_ksvz_lock
    {n : ℕ} (L R_u R_d Y_u Y_d : Matrix (Fin n) (Fin n) ℂ) (h χ_Φ : ℂ) (n_Q : ℕ)
    (hh : h ≠ 0) (hYu : Y_u.det ≠ 0) (hYd : Y_d.det ≠ 0)
    (hRu : R_u.det ≠ 0) (hRd : R_d.det ≠ 0)
    (hinv_u : L * Y_u = (h • Y_u) * R_u)
    (hinv_d : L * Y_d = (h⁻¹ • Y_d) * R_d)
    (hAnomalyFree : (L.det ^ 2 * R_u.det⁻¹ * R_d.det⁻¹) * χ_Φ ^ n_Q = 1) :
    χ_Φ ^ n_Q = 1 := by
  have hSM := single_higgs_instanton_det_one
    L R_u R_d Y_u Y_d h hh hYu hYd hRu hRd hinv_u hinv_d
  rw [hSM, one_mul] at hAnomalyFree
  exact hAnomalyFree

/-- Single KSVZ triplet (`n_Q = 1`) under non-GS non-Abelian discrete gauge symmetry
forces `χ_Φ = 1` (zero PQ protection). -/
theorem nonabelian_ibanez_ross_single_triplet_trivial
    {n : ℕ} (L R_u R_d Y_u Y_d : Matrix (Fin n) (Fin n) ℂ) (h χ_Φ : ℂ)
    (hh : h ≠ 0) (hYu : Y_u.det ≠ 0) (hYd : Y_d.det ≠ 0)
    (hRu : R_u.det ≠ 0) (hRd : R_d.det ≠ 0)
    (hinv_u : L * Y_u = (h • Y_u) * R_u)
    (hinv_d : L * Y_d = (h⁻¹ • Y_d) * R_d)
    (hAnomalyFree : (L.det ^ 2 * R_u.det⁻¹ * R_d.det⁻¹) * χ_Φ ^ 1 = 1) :
    χ_Φ = 1 := by
  have h1 := nonabelian_ibanez_ross_ksvz_lock
    L R_u R_d Y_u Y_d h χ_Φ 1 hh hYu hYd hRu hRd hinv_u hinv_d hAnomalyFree
  simpa using h1

/-- Divisibility theorem for self-conjugate `SU(3)` irreps `(p, p)`:
`8 ∣ p(p+2)(p+1)³` for all `p : ℕ`, proving that `T(p, p) = p(p+2)(p+1)³/8` is always an integer. -/
theorem su3_self_conj_dynkin_integer (p : ℕ) : 8 ∣ p * (p + 2) * (p + 1) ^ 3 := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (2 * m + 1) * (4 * m + 1) ^ 3, ?_⟩
      ring
    · refine ⟨(2 * m + 1) * (m + 1) * (4 * m + 3) ^ 3, ?_⟩
      ring
  · refine ⟨(2 * k + 1) * (2 * k + 3) * (k + 1) ^ 3, ?_⟩
    ring

end EverythingIsALie.Gauge.RG