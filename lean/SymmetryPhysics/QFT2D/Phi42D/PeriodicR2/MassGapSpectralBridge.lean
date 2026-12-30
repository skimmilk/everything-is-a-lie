/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSHilbert
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HeatKernelBounds
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Osterwalder–Schrader Mass-Gap Spectral Bridge and 2D Yukawa Exponential Decay

1. **Abstract Symmetric Semigroup Doubling (`semigroup_norm_pow_two_pow_le`,
   `semigroup_norm_le_of_inner_exp_decay`):** iterated Cauchy–Schwarz eliminates arbitrary
   vector-dependent prefactors `C_u ≥ 0` from `|⟪u, T_t u⟫| ≤ C_u e^{-μ t}`, yielding
   `‖T_t u‖ ≤ e^{-μ t} ‖u‖`.
2. **Prefactor-Free `φ⁴₂` OS Mass-Gap Criterion & Unique Vacuum
   (`phi4R2TransferCLM_gap_of_exp_decay`, `phi4R2TransferCLM_gap_of_connected_decay`,
   `phi4R2TransferCLM_fixed_iff_vacuum_of_gap`):** lifts exponential decay on centered positive-time
   polynomials `P - ⟨P⟩ · 1` to `‖T_t u‖ ≤ e^{-μ t} ‖u‖` for every `u ∈ (ℝ ∙ Ω)ᗮ` and `t ≥ 0`,
   and proves uniqueness of the `φ⁴₂` vacuum (`T_t u = u ↔ u ∈ ℝ ∙ Ω` for `t > 0`).
3. **2D Massive Free Covariance Exponential Decay (`green2DRadial`, `green2D`,
   `green2D_exp_decay`, `green2D_off_diag_exp_decay`, `green2D_unit_square_exp_decay`):**
   integrability, strict positivity, and sharp off-diagonal exponential decay
   `|C_m(x, y)| ≤ C(m, r₀) e^{-α m ‖x - y‖}` for `‖x - y‖ ≥ r₀ > 0` and `α ≤ 1`.
4. **Sanity Checks:** explicit 2-level contraction semigroup verifying prefactor elimination and
   tightness, plus concrete bounds for `green2DRadial 1 2` and `green2D 1 (0, 0) (2, 0)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory Filter Topology

noncomputable section

/-! ### 1. Abstract Symmetric Semigroup Iterated Cauchy–Schwarz & Prefactor Elimination -/

section AbstractSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic doubling identity `‖T_s u‖² = ⟪u, T_{2s} u⟫` for a symmetric semigroup `T_t`. -/
theorem semigroup_norm_sq_eq_inner_double
    (T : ∀ t : ℝ, 0 ≤ t → (H →L[ℝ] H))
    (h_symm : ∀ (t : ℝ) (ht : 0 ≤ t) (u v : H), ⟪T t ht u, v⟫_ℝ = ⟪u, T t ht v⟫_ℝ)
    (h_add : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      T (s + t) (add_nonneg hs ht) = (T s hs).comp (T t ht))
    {s : ℝ} (hs : 0 ≤ s) (u : H) :
    ‖T s hs u‖ ^ 2 = ⟪u, T (2 * s) (by positivity) u⟫_ℝ := by
  have h2 : T (2 * s) (by positivity) = (T s hs).comp (T s hs) := by
    simpa only [two_mul] using h_add s s hs hs
  rw [← real_inner_self_eq_norm_sq, h_symm s hs u (T s hs u), ← ContinuousLinearMap.comp_apply, ← h2]

/-- **Iterated Cauchy–Schwarz Bound:** `‖T_t u‖^{2^k} ≤ ‖u‖^{2^k - 1} · ‖T_{2^k t} u‖`. -/
theorem semigroup_norm_pow_two_pow_le
    (T : ∀ t : ℝ, 0 ≤ t → (H →L[ℝ] H))
    (h_symm : ∀ (t : ℝ) (ht : 0 ≤ t) (u v : H), ⟪T t ht u, v⟫_ℝ = ⟪u, T t ht v⟫_ℝ)
    (h_add : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      T (s + t) (add_nonneg hs ht) = (T s hs).comp (T t ht))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) (u : H) :
    ‖T t ht u‖ ^ (2 ^ k) ≤ ‖u‖ ^ (2 ^ k - 1) * ‖T ((2 ^ k : ℝ) * t) (by positivity) u‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    have hExp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by omega
    have hSq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep : ‖T ((2 ^ k : ℝ) * t) (by positivity) u‖ ^ 2 ≤
        ‖u‖ * ‖T ((2 ^ (k + 1) : ℝ) * t) (by positivity) u‖ := by
      have h2eq : T (2 * ((2 ^ k : ℝ) * t)) (by positivity) =
          T ((2 ^ (k + 1) : ℝ) * t) (by positivity) := by congr 1; ring
      rw [semigroup_norm_sq_eq_inner_double T h_symm h_add (by positivity) u, h2eq]
      exact real_inner_le_norm u _
    calc ‖T t ht u‖ ^ (2 ^ (k + 1))
        = (‖T t ht u‖ ^ (2 ^ k)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖u‖ ^ (2 ^ k - 1) * ‖T ((2 ^ k : ℝ) * t) (by positivity) u‖) ^ 2 := hSq
      _ = ‖u‖ ^ (2 * (2 ^ k - 1)) * ‖T ((2 ^ k : ℝ) * t) (by positivity) u‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ k - 1) 2]
      _ ≤ ‖u‖ ^ (2 * (2 ^ k - 1)) * (‖u‖ * ‖T ((2 ^ (k + 1) : ℝ) * t) (by positivity) u‖) :=
          mul_le_mul_of_nonneg_left hStep (pow_nonneg (norm_nonneg _) _)
      _ = ‖u‖ ^ (2 ^ (k + 1) - 1) * ‖T ((2 ^ (k + 1) : ℝ) * t) (by positivity) u‖ := by
          rw [← mul_assoc, ← pow_succ, hExp]

/-- **Prefactor-Free Exponential Decay from Matrix-Element Decay:**
`|⟪u, T_s u⟫| ≤ C e^{-μ s}` for all `s ≥ 0` (any `C ≥ 0`) implies `‖T_t u‖ ≤ e^{-μ t} ‖u‖`. -/
theorem semigroup_norm_le_of_inner_exp_decay
    (T : ∀ t : ℝ, 0 ≤ t → (H →L[ℝ] H))
    (h_symm : ∀ (t : ℝ) (ht : 0 ≤ t) (u v : H), ⟪T t ht u, v⟫_ℝ = ⟪u, T t ht v⟫_ℝ)
    (h_add : ∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
      T (s + t) (add_nonneg hs ht) = (T s hs).comp (T t ht))
    {u : H} {C μ : ℝ} (hC : 0 ≤ C)
    (hdecay : ∀ (s : ℝ) (hs : 0 ≤ s), |⟪u, T s hs u⟫_ℝ| ≤ C * Real.exp (-μ * s))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖T t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖ := by
  set a₀ := ‖u‖; set aₜ := ‖T t ht u‖
  have ha₀ : 0 ≤ a₀ := norm_nonneg _
  by_cases h0 : a₀ = 0
  · simp [aₜ, a₀, norm_eq_zero.mp h0]
  have ha₀Pos : 0 < a₀ := lt_of_le_of_ne ha₀ (Ne.symm h0)
  by_contra hlt; push Not at hlt
  have haₜPos : 0 < aₜ := lt_trans (mul_pos (Real.exp_pos _) ha₀Pos) hlt
  let K : ℝ := Real.sqrt C + 1
  have hKPos : 0 < K := by positivity
  have hNormBound : ∀ (s : ℝ) (hs : 0 ≤ s), ‖T s hs u‖ ≤ K * Real.exp (-μ * s) := fun s hs => by
    have hsq : ‖T s hs u‖ ^ 2 ≤ (Real.sqrt C * Real.exp (-μ * s)) ^ 2 := by
      rw [semigroup_norm_sq_eq_inner_double T h_symm h_add hs u, mul_pow, Real.sq_sqrt hC,
        ← Real.exp_nat_mul]
      refine (le_abs_self _).trans ((hdecay (2 * s) (by positivity)).trans_eq ?_); congr 2; ring
    have hle : ‖T s hs u‖ ≤ Real.sqrt C * Real.exp (-μ * s) := by
      nlinarith [norm_nonneg (T s hs u), mul_nonneg (Real.sqrt_nonneg C) (Real.exp_pos (-μ * s)).le]
    exact hle.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Real.exp_pos _).le)
  have hLogLt : Real.log a₀ - μ * t < Real.log aₜ := by
    have h1 := Real.log_lt_log (mul_pos (Real.exp_pos _) ha₀Pos) hlt
    rw [Real.log_mul (Real.exp_pos _).ne' ha₀Pos.ne', Real.log_exp] at h1; linarith
  set ε : ℝ := Real.log aₜ - (Real.log a₀ - μ * t)
  have hεPos : 0 < ε := sub_pos.mpr hLogLt
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.log K - Real.log a₀) / ε)
  have hIter := (semigroup_norm_pow_two_pow_le T h_symm h_add ht k u).trans
    (mul_le_mul_of_nonneg_left (hNormBound ((2 ^ k : ℝ) * t) (by positivity)) (pow_nonneg ha₀ _))
  have hLogIter := Real.log_le_log (pow_pos haₜPos _) hIter
  rw [Real.log_pow, Real.log_mul (pow_pos ha₀Pos _).ne' (mul_pos hKPos (Real.exp_pos _)).ne',
    Real.log_pow, Real.log_mul hKPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLogIter
  have hCastSub : ((2 ^ k - 1 : ℕ) : ℝ) = (2 : ℝ) ^ k - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num))]; norm_num
  have hPow2Cast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by norm_cast
  rw [hPow2Cast, hCastSub] at hLogIter
  have hBound : (2 : ℝ) ^ k * ε ≤ Real.log K - Real.log a₀ := by dsimp [ε]; linarith
  have hKlt : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h1 := (div_lt_iff₀ hεPos).mp (hk.trans hKlt)
  linarith

end AbstractSemigroup

/-! ### 2. Infinite-Volume `ℝ²` `φ⁴₂` OS Transfer-Semigroup Mass-Gap Criterion & Unique Vacuum -/

/-- Vacuum expectation `⟨P⟩ = ⟪Ω, [P]⟫ = B(1, P)` of a positive-time polynomial `P : PosPolyR2`. -/
def phi4R2VacuumExp (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) : ℝ :=
  phi4R2OSBilinFun m hm lam hlam posPolyOne P

/-- Centered positive-time polynomial `P - ⟨P⟩ · 1`, whose OS image lies in `(ℝ ∙ Ω)ᗮ`. -/
def posPolyCenter (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) : PosPolyR2 :=
  P - phi4R2VacuumExp m hm lam hlam P • posPolyOne

theorem phi4R2VacuumExp_eq_inner (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    phi4R2VacuumExp m hm lam hlam P = ⟪phi4R2OSVacuum m hm lam hlam, phi4R2OSMk m hm lam hlam P⟫_ℝ := by
  rw [phi4R2OSVacuum, phi4R2OSMk_inner]; rfl

theorem phi4R2VacuumExp_eq_sum (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    phi4R2VacuumExp m hm lam hlam P =
      P.sum fun l c => c * phi4R2ListSchwinger m hm lam hlam (l.map PosTestFnR2.fn) := by
  simp [phi4R2VacuumExp, phi4R2OSBilinFun, posPolyOne]

theorem phi4R2OSMk_center (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P) =
      phi4R2OSMk m hm lam hlam P -
        ⟪phi4R2OSVacuum m hm lam hlam, phi4R2OSMk m hm lam hlam P⟫_ℝ • phi4R2OSVacuum m hm lam hlam := by
  rw [posPolyCenter, map_sub, map_smul, phi4R2VacuumExp_eq_inner, phi4R2OSVacuum]

theorem mem_vacuum_orthogonal_iff (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (u : Phi4R2OSHilbert m hm lam hlam) :
    u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ ↔ ⟪phi4R2OSVacuum m hm lam hlam, u⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

theorem phi4R2OSMk_center_mem_orthogonal (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P : PosPolyR2) :
    phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P) ∈
      (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ := by
  rw [mem_vacuum_orthogonal_iff, phi4R2OSMk_center, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, phi4R2OSVacuum_norm]; ring

/-- Positive semidefiniteness of `T_t` (`t ≥ 0`): `0 ≤ ⟪u, T_t u⟫`. -/
theorem phi4R2TransferCLM_nonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam) :
    0 ≤ ⟪u, phi4R2TransferCLM m hm lam hlam t ht u⟫_ℝ := by
  have heq := semigroup_norm_sq_eq_inner_double (phi4R2TransferCLM m hm lam hlam)
    (fun _ hs => phi4R2TransferCLM_symm m hm lam hlam hs)
    (fun _ _ hs₁ hs₂ => phi4R2TransferCLM_add m hm lam hlam hs₁ hs₂) (s := t / 2) (by linarith) u
  have hT : phi4R2TransferCLM m hm lam hlam (2 * (t / 2)) (by positivity) =
      phi4R2TransferCLM m hm lam hlam t ht := by congr 1; ring
  rw [hT] at heq; rw [← heq]; exact sq_nonneg _

/-- `T_t` preserves the vacuum orthogonal complement `(ℝ ∙ Ω)ᗮ`. -/
theorem phi4R2TransferCLM_mapsTo_vacuum_orthogonal (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) {u : Phi4R2OSHilbert m hm lam hlam}
    (hu : u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ) :
    phi4R2TransferCLM m hm lam hlam t ht u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ := by
  rw [mem_vacuum_orthogonal_iff] at hu ⊢
  rw [← phi4R2TransferCLM_symm m hm lam hlam ht, phi4R2TransferCLM_vacuum m hm lam hlam ht, hu]

/-- Matrix element of `T_t` on a centered polynomial equals the connected correlation `B(P, τ_t P) - ⟨P⟩²`. -/
theorem phi4R2TransferCLM_inner_center (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    ⟪phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P),
      phi4R2TransferCLM m hm lam hlam t ht
        (phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P))⟫_ℝ =
      phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (phi4R2VacuumExp m hm lam hlam P) ^ 2 := by
  set Ω := phi4R2OSVacuum m hm lam hlam
  set v := phi4R2OSMk m hm lam hlam P
  set T := phi4R2TransferCLM m hm lam hlam t ht
  have hΩnorm : ⟪Ω, Ω⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, phi4R2OSVacuum_norm]; norm_num
  have hTΩ : T Ω = Ω := phi4R2TransferCLM_vacuum m hm lam hlam ht
  have hΩTv : ⟪Ω, T v⟫_ℝ = ⟪Ω, v⟫_ℝ := by rw [← phi4R2TransferCLM_symm m hm lam hlam ht, hTΩ]
  have hvΩ : ⟪v, Ω⟫_ℝ = ⟪Ω, v⟫_ℝ := real_inner_comm _ _
  have hB : ⟪v, T v⟫_ℝ = phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) := by
    dsimp only [v, T]; rw [phi4R2TransferCLM_mk, phi4R2OSMk_inner]
  rw [phi4R2OSMk_center, map_sub, map_smul, hTΩ, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hΩnorm, hΩTv, hvΩ, hB, phi4R2VacuumExp_eq_inner]
  ring

/-- **Prefactor-Free OS Transfer-Semigroup Mass-Gap Criterion:**
if centered positive-time polynomials `u = [P - ⟨P⟩ · 1] ⊥ Ω` obey `|⟪u, T_t u⟫| ≤ C_P e^{-μ t}`
for all `t ≥ 0` (with arbitrary `P`-dependent `C_P ≥ 0` and uniform `μ > 0`), then EVERY
`u ∈ (ℝ ∙ Ω)ᗮ` in `Phi4R2OSHilbert m hm lam hlam` satisfies `‖T_t u‖ ≤ e^{-μ t} ‖u‖` for `t ≥ 0`. -/
theorem phi4R2TransferCLM_gap_of_exp_decay
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ} (_hμ : 0 < μ)
    (hdecay : ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      let u := phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P)
      |⟪u, phi4R2TransferCLM m hm lam hlam t ht u⟫_ℝ| ≤ C * Real.exp (-μ * t)) :
    ∀ (t : ℝ) (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam),
      u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ →
      ‖phi4R2TransferCLM m hm lam hlam t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖ := by
  intro t ht u hu
  let Ω := phi4R2OSVacuum m hm lam hlam
  let projPerp : Phi4R2OSHilbert m hm lam hlam → Phi4R2OSHilbert m hm lam hlam :=
    fun w => w - ⟪Ω, w⟫_ℝ • Ω
  have hproj_cont : Continuous projPerp := by
    have hinner : Continuous (fun w : Phi4R2OSHilbert m hm lam hlam => ⟪Ω, w⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact continuous_id.sub (hinner.smul continuous_const)
  have hclosed : IsClosed {w : Phi4R2OSHilbert m hm lam hlam |
      ‖phi4R2TransferCLM m hm lam hlam t ht (projPerp w)‖ ≤
        Real.exp (-μ * t) * ‖projPerp w‖} :=
    isClosed_le ((phi4R2TransferCLM m hm lam hlam t ht).continuous.comp hproj_cont).norm
      (continuous_const.mul hproj_cont.norm)
  have hdense : ∀ w : Phi4R2OSHilbert m hm lam hlam,
      ‖phi4R2TransferCLM m hm lam hlam t ht (projPerp w)‖ ≤
        Real.exp (-μ * t) * ‖projPerp w‖ := fun w => by
    refine (phi4R2OSMk_denseRange m hm lam hlam).induction_on w hclosed fun P => ?_
    rw [show projPerp (phi4R2OSMk m hm lam hlam P) =
      phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P) from
      (phi4R2OSMk_center m hm lam hlam P).symm]
    obtain ⟨C, hC, hdecP⟩ := hdecay P
    exact semigroup_norm_le_of_inner_exp_decay (phi4R2TransferCLM m hm lam hlam)
      (fun _ hs => phi4R2TransferCLM_symm m hm lam hlam hs)
      (fun _ _ hs₁ hs₂ => phi4R2TransferCLM_add m hm lam hlam hs₁ hs₂) hC hdecP ht
  have h0 : ⟪Ω, u⟫_ℝ = 0 := (mem_vacuum_orthogonal_iff m hm lam hlam u).mp hu
  have hproju : projPerp u = u := by simp [projPerp, h0]
  simpa [hproju] using hdense u

/-- Equivalent Schwinger-function form: exponential decay of connected correlations
`|B(P, τ_t P) - ⟨P⟩²| ≤ C_P e^{-μ t}` yields the prefactor-free spectral gap on `(ℝ ∙ Ω)ᗮ`. -/
theorem phi4R2TransferCLM_gap_of_connected_decay
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ} (hμ : 0 < μ)
    (hdecay : ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
        (phi4R2VacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t)) :
    ∀ (t : ℝ) (ht : 0 ≤ t) (u : Phi4R2OSHilbert m hm lam hlam),
      u ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ →
      ‖phi4R2TransferCLM m hm lam hlam t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖ :=
  phi4R2TransferCLM_gap_of_exp_decay m hm lam hlam hμ fun P => by
    obtain ⟨C, hC, hP⟩ := hdecay P
    exact ⟨C, hC, fun t ht => by
      simpa only [phi4R2TransferCLM_inner_center m hm lam hlam ht P] using hP t ht⟩

/-- Eigenvalue bounds `0 ≤ r ≤ e^{-μ t}` on `(ℝ ∙ Ω)ᗮ` under a spectral mass gap `μ`. -/
theorem phi4R2TransferCLM_eigenvalue_bounds_of_gap
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ}
    (hgap : ∀ (t : ℝ) (ht : 0 ≤ t) (v : Phi4R2OSHilbert m hm lam hlam),
      v ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ →
      ‖phi4R2TransferCLM m hm lam hlam t ht v‖ ≤ Real.exp (-μ * t) * ‖v‖)
    {t : ℝ} (ht : 0 ≤ t) {v : Phi4R2OSHilbert m hm lam hlam} (hv0 : v ≠ 0)
    (hv_perp : v ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ)
    {r : ℝ} (heig : phi4R2TransferCLM m hm lam hlam t ht v = r • v) :
    0 ≤ r ∧ r ≤ Real.exp (-μ * t) := by
  have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hnonneg : 0 ≤ r := by
    have h0 := phi4R2TransferCLM_nonneg m hm lam hlam ht v
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq] at h0
    exact nonneg_of_mul_nonneg_left h0 (sq_pos_of_pos hvPos)
  have h1 := hgap t ht v hv_perp
  rw [heig, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg] at h1
  exact ⟨hnonneg, le_of_mul_le_mul_right h1 hvPos⟩

/-- **Unique Vacuum Corollary (`phi4R2TransferCLM_fixed_iff_vacuum_of_gap`):**
under a mass gap `μ > 0` on `(ℝ ∙ Ω)ᗮ`, `T_t u = u` (for any `t > 0`) iff `u ∈ ℝ ∙ Ω`. -/
theorem phi4R2TransferCLM_fixed_iff_vacuum_of_gap
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ} (hμ : 0 < μ)
    (hgap : ∀ (t : ℝ) (ht : 0 ≤ t) (v : Phi4R2OSHilbert m hm lam hlam),
      v ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ →
      ‖phi4R2TransferCLM m hm lam hlam t ht v‖ ≤ Real.exp (-μ * t) * ‖v‖)
    {t : ℝ} (ht : 0 < t) (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2TransferCLM m hm lam hlam t ht.le u = u ↔ u ∈ ℝ ∙ phi4R2OSVacuum m hm lam hlam := by
  constructor
  · intro hfix
    let c : ℝ := ⟪phi4R2OSVacuum m hm lam hlam, u⟫_ℝ
    let v : Phi4R2OSHilbert m hm lam hlam := u - c • phi4R2OSVacuum m hm lam hlam
    have hv_perp : v ∈ (ℝ ∙ phi4R2OSVacuum m hm lam hlam)ᗮ := by
      rw [mem_vacuum_orthogonal_iff]; dsimp only [v, c]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, phi4R2OSVacuum_norm]; ring
    have hv_fix : phi4R2TransferCLM m hm lam hlam t ht.le v = v := by
      dsimp only [v]; rw [map_sub, map_smul, hfix, phi4R2TransferCLM_vacuum m hm lam hlam ht.le]
    have hbd : ‖v‖ ≤ Real.exp (-μ * t) * ‖v‖ := by simpa [hv_fix] using hgap t ht.le v hv_perp
    have hexp_lt : Real.exp (-μ * t) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hu_eq : u = c • phi4R2OSVacuum m hm lam hlam :=
      sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg v]))
    rw [hu_eq]; exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
  · intro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
    rw [map_smul, phi4R2TransferCLM_vacuum m hm lam hlam ht.le]

/-- Direct unique-vacuum corollary from connected exponential decay on centered polynomials. -/
theorem phi4R2TransferCLM_fixed_iff_vacuum_of_exp_decay
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {μ : ℝ} (hμ : 0 < μ)
    (hdecay : ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      let u := phi4R2OSMk m hm lam hlam (posPolyCenter m hm lam hlam P)
      |⟪u, phi4R2TransferCLM m hm lam hlam t ht u⟫_ℝ| ≤ C * Real.exp (-μ * t))
    {t : ℝ} (ht : 0 < t) (u : Phi4R2OSHilbert m hm lam hlam) :
    phi4R2TransferCLM m hm lam hlam t ht.le u = u ↔ u ∈ ℝ ∙ phi4R2OSVacuum m hm lam hlam :=
  phi4R2TransferCLM_fixed_iff_vacuum_of_gap m hm lam hlam hμ
    (phi4R2TransferCLM_gap_of_exp_decay m hm lam hlam hμ hdecay) ht u

/-! ### 3. 2D Massive Free Covariance Exponential Decay (`green2D_exp_decay`) -/

/-- Euclidean distance `‖x - y‖₂` on `ℝ²`. -/
def r2Dist (x y : ℝ × ℝ) : ℝ := Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)

theorem r2Dist_nonneg (x y : ℝ × ℝ) : 0 ≤ r2Dist x y := Real.sqrt_nonneg _
theorem r2Dist_sq (x y : ℝ × ℝ) : (r2Dist x y) ^ 2 = (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 :=
  Real.sq_sqrt (by positivity)
theorem r2Dist_symm (x y : ℝ × ℝ) : r2Dist x y = r2Dist y x := by unfold r2Dist; congr 1; ring

/-- Radial 2D massive free Green's function (Yukawa kernel `(-Δ + m²)⁻¹` on `ℝ²`):
`G_m(r) = ∫_{s > 0} (4π s)⁻¹ exp(-m² s - r² / (4 s)) ds`. -/
def green2DRadial (m r : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s))

/-- 2D massive free covariance `C_m(x, y) = (-Δ + m²)⁻¹(x, y)` on `ℝ²`. -/
def green2D (m : ℝ) (x y : ℝ × ℝ) : ℝ := green2DRadial m (r2Dist x y)

/-- Explicit off-diagonal exponential-decay prefactor `C(m, r₀) = 2 / (π m r₀) + 3 / (4 π)`. -/
def green2DExpConst (m r₀ : ℝ) : ℝ := 2 / (Real.pi * m * r₀) + 3 / (4 * Real.pi)

theorem green2DExpConst_pos {m r₀ : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) : 0 < green2DExpConst m r₀ := by
  unfold green2DExpConst; positivity
theorem green2DRadial_nonneg (m r : ℝ) : 0 ≤ green2DRadial m r :=
  setIntegral_nonneg measurableSet_Ioi fun s hs =>
    have hs0 : 0 < s := hs; mul_nonneg (by positivity) (Real.exp_pos _).le
theorem green2D_nonneg (m : ℝ) (x y : ℝ × ℝ) : 0 ≤ green2D m x y := green2DRadial_nonneg m _
theorem green2D_symm (m : ℝ) (x y : ℝ × ℝ) : green2D m x y = green2D m y x := by unfold green2D; rw [r2Dist_symm]

private lemma green2DRadial_piecewise_dom {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    let a := r / (4 * m); let b := r / m
    let g : ℝ → ℝ := fun s =>
      if s ≤ a then 4 / (Real.pi * r ^ 2) else if s ≤ b then m / (Real.pi * r)
      else (m / (4 * Real.pi * r)) * Real.exp (-(m ^ 2 / 4) * s)
    IntegrableOn g (Set.Ioi 0) volume ∧
      (∀ s ∈ Set.Ioi (0 : ℝ), (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)) ≤ Real.exp (-m * r) * g s) ∧
      ∫ s in Set.Ioi (0 : ℝ), g s ≤ 2 / (Real.pi * m * r) + 3 / (4 * Real.pi) := by
  set a : ℝ := r / (4 * m); set b : ℝ := r / m
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; rw [div_le_div_iff₀ (by positivity) hm]; nlinarith
  let g : ℝ → ℝ := fun s =>
    if s ≤ a then 4 / (Real.pi * r ^ 2) else if s ≤ b then m / (Real.pi * r)
    else (m / (4 * Real.pi * r)) * Real.exp (-(m ^ 2 / 4) * s)
  have hg1 : IntegrableOn g (Set.Ioc 0 a) volume :=
    (integrableOn_const (C := 4 / (Real.pi * r ^ 2)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun s hs => by simp [g, hs.2]) measurableSet_Ioc
  have hg2 : IntegrableOn g (Set.Ioc a b) volume :=
    (integrableOn_const (C := m / (Real.pi * r)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun s hs => by simp [g, not_le.mpr hs.1, hs.2]) measurableSet_Ioc
  have hg3 : IntegrableOn g (Set.Ioi b) volume := by
    have h1 : IntegrableOn (fun s => (m / (4 * Real.pi * r)) * Real.exp (-(m ^ 2 / 4) * s)) (Set.Ioi b) volume :=
      (integrableOn_exp_mul_Ioi (show -(m ^ 2 / 4) < 0 by nlinarith [sq_pos_of_pos hm]) b).const_mul _
    exact h1.congr_fun (fun s hs => by
      have hsb : b < s := hs; have hsa : a < s := lt_of_le_of_lt hab hsb; simp [g, not_le.mpr hsa, not_le.mpr hsb])
      measurableSet_Ioi
  have hu12 : Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b = Set.Ioc 0 b := Set.Ioc_union_Ioc_eq_Ioc ha.le hab
  have hu123 : Set.Ioc (0 : ℝ) b ∪ Set.Ioi b = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi (ha.le.trans hab)
  have hg12 : IntegrableOn g (Set.Ioc 0 b) volume := by rw [← hu12]; exact hg1.union hg2
  have hg_int : IntegrableOn g (Set.Ioi 0) volume := by rw [← hu123]; exact hg12.union hg3
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)) ≤ Real.exp (-m * r) * g s := fun s hs => by
    have hs0 : 0 < s := hs
    have hsq_id : -(m ^ 2) * s - r ^ 2 / (4 * s) = -m * r - (m * s - r / 2) ^ 2 / s := by
      refine mul_right_cancel₀ (show (4 * s) ≠ 0 by positivity) ?_
      have h4s : (m * s - r / 2) ^ 2 / s * (4 * s) = 4 * (m * s - r / 2) ^ 2 := by
        rw [mul_comm 4 s, ← mul_assoc, div_mul_cancel₀ _ hs0.ne', mul_comm]
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ (by positivity), h4s]; ring
    rw [hsq_id, sub_eq_add_neg, Real.exp_add,
      show (4 * Real.pi * s)⁻¹ * (Real.exp (-m * r) * Real.exp (-((m * s - r / 2) ^ 2 / s))) =
        Real.exp (-m * r) * ((4 * Real.pi * s)⁻¹ * Real.exp (-((m * s - r / 2) ^ 2 / s))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    dsimp only [g]; split_ifs with hsa hsb
    · have hms : m * s ≤ r / 4 := by have := (le_div_iff₀ (show (0 : ℝ) < 4 * m by positivity)).mp hsa; linarith
      have hsq : r ^ 2 / 16 ≤ (m * s - r / 2) ^ 2 := by nlinarith
      have hexp1 : Real.exp (-((m * s - r / 2) ^ 2 / s)) ≤ Real.exp (-(r ^ 2 / (16 * s))) :=
        Real.exp_le_exp.mpr (by
          rw [neg_le_neg_iff, show r ^ 2 / (16 * s) = (r ^ 2 / 16) / s by ring]
          exact div_le_div_of_nonneg_right hsq hs0.le)
      have hexp2 : Real.exp (-(r ^ 2 / (16 * s))) ≤ 16 * s / r ^ 2 := by
        have hlin : r ^ 2 / (16 * s) ≤ Real.exp (r ^ 2 / (16 * s)) := by linarith [Real.add_one_le_exp (r ^ 2 / (16 * s))]
        rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) hlin).trans_eq (inv_div (r ^ 2) (16 * s))
      calc (4 * Real.pi * s)⁻¹ * Real.exp (-((m * s - r / 2) ^ 2 / s))
          ≤ (4 * Real.pi * s)⁻¹ * (16 * s / r ^ 2) := mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by positivity)
        _ = 4 / (Real.pi * r ^ 2) := by
            rw [inv_mul_eq_div, div_div, show 16 * s = 4 * (4 * s) by ring,
              show r ^ 2 * (4 * Real.pi * s) = (Real.pi * r ^ 2) * (4 * s) by ring,
              mul_div_mul_right _ _ (by positivity)]
    · have hsa' : r / (4 * m) < s := lt_of_not_ge hsa
      have he1 : Real.exp (-((m * s - r / 2) ^ 2 / s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) hs0.le))
      have hinv : (4 * Real.pi * s)⁻¹ ≤ m / (Real.pi * r) := by
        have h4s : Real.pi * r / m ≤ 4 * Real.pi * s := by
          have h2 : r < s * (4 * m) := (div_lt_iff₀ (show (0 : ℝ) < 4 * m by positivity)).mp hsa'
          rw [div_le_iff₀ hm]; nlinarith [Real.pi_pos]
        exact (inv_anti₀ (by positivity) h4s).trans_eq (inv_div (Real.pi * r) m)
      exact (mul_le_of_le_one_right (by positivity) he1).trans hinv
    · have hms : r < s * m := (div_lt_iff₀ hm).mp (lt_of_not_ge hsb)
      have hsq : m ^ 2 * s ^ 2 / 4 ≤ (m * s - r / 2) ^ 2 := by nlinarith
      have hexp : Real.exp (-((m * s - r / 2) ^ 2 / s)) ≤ Real.exp (-(m ^ 2 / 4) * s) :=
        Real.exp_le_exp.mpr (by
          rw [show -(m ^ 2 / 4) * s = -((m ^ 2 * s ^ 2 / 4) / s) by
            rw [div_right_comm, mul_div_assoc, sq s, mul_div_cancel_right₀ _ hs0.ne']; ring, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right hsq hs0.le)
      have hinv : (4 * Real.pi * s)⁻¹ ≤ m / (4 * Real.pi * r) := by
        have h4s : 4 * Real.pi * r / m ≤ 4 * Real.pi * s := by rw [div_le_iff₀ hm]; nlinarith [Real.pi_pos]
        exact (inv_anti₀ (by positivity) h4s).trans_eq (inv_div (4 * Real.pi * r) m)
      exact mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
  have hint_le : ∫ s in Set.Ioi (0 : ℝ), g s ≤ 2 / (Real.pi * m * r) + 3 / (4 * Real.pi) := by
    rw [← hu123, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg12 hg3,
      ← hu12, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hg1 hg2]
    have hi1 : ∫ s in Set.Ioc (0 : ℝ) a, g s = 1 / (Real.pi * m * r) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 4 / (Real.pi * r ^ 2)) fun s hs => by simp [g, hs.2],
        setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
      dsimp only [a]; field_simp [Real.pi_ne_zero, hm.ne', hr.ne']
    have hi2 : ∫ s in Set.Ioc a b, g s = 3 / (4 * Real.pi) := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => m / (Real.pi * r)) fun s hs => by simp [g, not_le.mpr hs.1, hs.2],
        setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]
      dsimp only [a, b]
      rw [show r / m - r / (4 * m) = 3 * r / (4 * m) by ring]
      field_simp [Real.pi_ne_zero, hm.ne', hr.ne']
    have hi3 : ∫ s in Set.Ioi b, g s ≤ 1 / (Real.pi * m * r) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun s => (m / (4 * Real.pi * r)) * Real.exp (-(m ^ 2 / 4) * s))
            fun s hs => by have hsb : b < s := hs; have hsa : a < s := lt_of_le_of_lt hab hsb; simp [g, not_le.mpr hsa, not_le.mpr hsb],
        integral_const_mul, integral_Ioi_exp_neg_mul (show 0 < m ^ 2 / 4 by positivity) b]
      have he1 : Real.exp (-(m ^ 2 / 4) * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg m, show 0 ≤ b by positivity])
      calc (m / (4 * Real.pi * r)) * (Real.exp (-(m ^ 2 / 4) * b) * (m ^ 2 / 4)⁻¹)
          ≤ (m / (4 * Real.pi * r)) * (1 * (m ^ 2 / 4)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he1 (by positivity)) (by positivity)
        _ = 1 / (Real.pi * m * r) := by field_simp [Real.pi_ne_zero, hm.ne', hr.ne']
    have hsum : 1 / (Real.pi * m * r) + 3 / (4 * Real.pi) + 1 / (Real.pi * m * r) = 2 / (Real.pi * m * r) + 3 / (4 * Real.pi) := by ring
    linarith
  exact ⟨hg_int, hpt, hint_le⟩

theorem integrableOn_green2DRadial_integrand {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)))
      (Set.Ioi 0) volume := by
  obtain ⟨hg_int, hpt, _⟩ := green2DRadial_piecewise_dom hm hr
  have hmeas : Measurable (fun s : ℝ => (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s))) :=
    ((measurable_const.mul measurable_id).inv).mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul measurable_id).sub (measurable_const.div (measurable_const.mul measurable_id))))
  refine (hg_int.const_mul (Real.exp (-m * r))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  exact hpt s hs

/-- Strict positivity of the 2D Yukawa Green's function for all `m > 0` and `r > 0`. -/
theorem green2DRadial_pos {m r : ℝ} (hm : 0 < m) (hr : 0 < r) : 0 < green2DRadial m r := by
  have hint := integrableOn_green2DRadial_integrand hm hr
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun s hs => lt_trans zero_lt_one hs.1
  let c : ℝ := (8 * Real.pi)⁻¹ * Real.exp (-2 * m ^ 2 - r ^ 2 / 4)
  have hc : 0 < c := by positivity
  have hmono_set : ∫ s in Set.Ioc (1 : ℝ) 2,
      (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)) ≤ green2DRadial m r :=
    setIntegral_mono_set hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          have hs0 : 0 < s := hs; exact mul_nonneg (by positivity) (Real.exp_pos _).le)
      (Eventually.of_forall hsub)
  have hmono_pt : ∫ _s in Set.Ioc (1 : ℝ) 2, c ≤
      ∫ s in Set.Ioc (1 : ℝ) 2, (4 * Real.pi * s)⁻¹ * Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)) :=
    setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (hint.mono_set hsub) measurableSet_Ioc fun s hs => by
        have hs0 : 0 < s := lt_trans zero_lt_one hs.1
        have hinv : (8 * Real.pi)⁻¹ ≤ (4 * Real.pi * s)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos, hs.2])
        have hexp : Real.exp (-2 * m ^ 2 - r ^ 2 / 4) ≤ Real.exp (-(m ^ 2) * s - r ^ 2 / (4 * s)) :=
          Real.exp_le_exp.mpr (by
            have hdiv : r ^ 2 / (4 * s) ≤ r ^ 2 / 4 :=
              div_le_div_of_nonneg_left (sq_nonneg r) (by norm_num) (by linarith [hs.1])
            nlinarith [sq_nonneg m, hs.2])
        exact mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
  have hval : ∫ _s in Set.Ioc (1 : ℝ) 2, c = c := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc]; norm_num
  linarith

/-- Sharp off-diagonal exponential decay: `G_m(r) ≤ (2 / (π m r) + 3 / (4 π)) e^{-m r}`. -/
theorem green2DRadial_le_exp_sharp {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    green2DRadial m r ≤ (2 / (Real.pi * m * r) + 3 / (4 * Real.pi)) * Real.exp (-m * r) := by
  obtain ⟨hg_int, hpt, hint_le⟩ := green2DRadial_piecewise_dom hm hr
  have hmono := setIntegral_mono_on (integrableOn_green2DRadial_integrand hm hr)
    (hg_int.const_mul (Real.exp (-m * r))) measurableSet_Ioi hpt
  rw [integral_const_mul] at hmono
  calc green2DRadial m r
      ≤ Real.exp (-m * r) * ∫ s in Set.Ioi (0 : ℝ), _ := hmono
    _ ≤ Real.exp (-m * r) * (2 / (Real.pi * m * r) + 3 / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
    _ = (2 / (Real.pi * m * r) + 3 / (4 * Real.pi)) * Real.exp (-m * r) := mul_comm _ _

/-- **2D Yukawa / Free Covariance Exponential Decay (`green2D_exp_decay`):**
for `m > 0`, `r ≥ r₀ > 0`, and `α ≤ 1`, `G_m(r) ≤ green2DExpConst m r₀ * exp(-α * m * r)`. -/
theorem green2D_exp_decay {m r₀ r α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hα : α ≤ 1) :
    green2DRadial m r ≤ green2DExpConst m r₀ * Real.exp (-α * m * r) := by
  have hrPos : 0 < r := lt_of_lt_of_le hr₀ hr
  have hconst : 2 / (Real.pi * m * r) + 3 / (4 * Real.pi) ≤ green2DExpConst m r₀ := by
    unfold green2DExpConst
    have hdiv : 2 / (Real.pi * m * r) ≤ 2 / (Real.pi * m * r₀) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hr (by positivity))
    linarith
  exact (green2DRadial_le_exp_sharp hm hrPos).trans
    (mul_le_mul hconst (Real.exp_le_exp.mpr (by nlinarith [mul_pos hm hrPos]))
      (Real.exp_pos _).le (green2DExpConst_pos hm hr₀).le)

/-- Coordinate form of `green2D_exp_decay` on `ℝ²` for `r2Dist x y ≥ r₀ > 0`. -/
theorem green2D_off_diag_exp_decay {m r₀ α : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hα : α ≤ 1)
    {x y : ℝ × ℝ} (hxy : r₀ ≤ r2Dist x y) :
    |green2D m x y| ≤ green2DExpConst m r₀ * Real.exp (-α * m * r2Dist x y) := by
  rw [abs_of_nonneg (green2D_nonneg m x y)]; exact green2D_exp_decay hm hr₀ hxy hα

/-- **Unit-Square Decoupled-Dirichlet Base Estimate (`‖x - y‖₂ ≥ 1`):**
`|C_m(x, y)| ≤ C(m, 1) e^{-m ‖x - y‖₂}` for all `x, y ∈ ℝ²` with `1 ≤ r2Dist x y`. -/
theorem green2D_unit_square_exp_decay {m : ℝ} (hm : 0 < m) {x y : ℝ × ℝ}
    (hxy : 1 ≤ r2Dist x y) :
    |green2D m x y| ≤ green2DExpConst m 1 * Real.exp (-m * r2Dist x y) := by
  simpa using green2D_off_diag_exp_decay (r₀ := 1) (α := 1) hm zero_lt_one le_rfl hxy

/-! ### 4. Concrete Non-Vacuous Sanity Checks -/

/-- Explicit 2-level contraction semigroup `T_t (v₀, v₁) = (v₀, e^{-μ t} v₁)` on `ℝ²`. -/
def twoLevelTransfer (μ t : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, Real.exp (-μ * t) * v 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- **Sanity Check 1 (2-Level Semigroup):** `semigroup_norm_le_of_inner_exp_decay` eliminates an
inflated prefactor `C = 1000` on `e₁ ⊥ e₀` and recovers the sharp bound `‖T_t e₁‖ ≤ e^{-μ t} ‖e₁‖`. -/
theorem twoLevelTransfer_gap_sanity {μ : ℝ} (_hμ : 0 < μ) (t : ℝ) (ht : 0 ≤ t) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    ‖twoLevelTransfer μ t e₁‖ ≤ Real.exp (-μ * t) * ‖e₁‖ ∧
      ‖twoLevelTransfer μ t e₁‖ = Real.exp (-μ * t) := by
  intro e₁
  have he1_eig : ∀ s : ℝ, twoLevelTransfer μ s e₁ = Real.exp (-μ * s) • e₁ := fun s => by
    ext i; fin_cases i <;> simp [twoLevelTransfer, e₁]
  have he1_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hsymm : ∀ (s : ℝ) (_hs : 0 ≤ s) (u v : EuclideanSpace ℝ (Fin 2)),
      ⟪twoLevelTransfer μ s u, v⟫_ℝ = ⟪u, twoLevelTransfer μ s v⟫_ℝ := fun s _ u v => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      twoLevelTransfer, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hadd : ∀ (s₁ s₂ : ℝ) (_hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂),
      twoLevelTransfer μ (s₁ + s₂) = (twoLevelTransfer μ s₁).comp (twoLevelTransfer μ s₂) := by
    intro s₁ s₂ _ _; ext v i; fin_cases i <;> simp [twoLevelTransfer, mul_add, Real.exp_add, mul_assoc]
  have hdecay : ∀ (s : ℝ) (_hs : 0 ≤ s),
      |⟪e₁, twoLevelTransfer μ s e₁⟫_ℝ| ≤ 1000 * Real.exp (-μ * s) := fun s _ => by
    rw [he1_eig s, inner_smul_right, real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one,
      abs_of_pos (Real.exp_pos _)]
    linarith [Real.exp_pos (-μ * s)]
  refine ⟨semigroup_norm_le_of_inner_exp_decay (fun s _ => twoLevelTransfer μ s)
      hsymm hadd (C := 1000) (by norm_num) hdecay ht, ?_⟩
  rw [he1_eig t, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), he1_norm, mul_one]

/-- **Sanity Check 2 (`green2D_exp_decay` at `m = 1, r = 2`):**
`G_1(2)` and `C_1((0,0), (2,0))` are strictly positive and bounded by `green2DExpConst 1 1 * e^{-2}`. -/
theorem green2D_exp_decay_sanity_m1_r2 :
    (0 < green2DRadial 1 2 ∧ green2DRadial 1 2 ≤ green2DExpConst 1 1 * Real.exp (-2)) ∧
    (0 < green2D 1 (0, 0) (2, 0) ∧
      |green2D 1 (0, 0) (2, 0)| ≤ green2DExpConst 1 1 * Real.exp (-2)) := by
  have hr : r2Dist (0, 0) (2, 0) = 2 := by
    unfold r2Dist
    rw [show ((0 : ℝ) - 2) ^ 2 + ((0 : ℝ) - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 0 < green2DRadial 1 2 := green2DRadial_pos zero_lt_one (by norm_num)
  have h2 : green2DRadial 1 2 ≤ green2DExpConst 1 1 * Real.exp (-2) := by
    simpa using green2D_exp_decay (m := 1) (r₀ := 1) (r := 2) (α := 1)
      zero_lt_one zero_lt_one (by norm_num) le_rfl
  refine ⟨⟨h1, h2⟩, ?_, ?_⟩
  · simpa [green2D, hr] using h1
  · simpa [hr] using green2D_unit_square_exp_decay (m := 1) zero_lt_one
      (x := (0, 0)) (y := (2, 0)) (by rw [hr]; norm_num)

end

end SymmetryPhysics.QFT2D.Phi42D
