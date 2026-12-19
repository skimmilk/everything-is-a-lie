/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DSU2MigdalWitten
import EverythingIsALie.Bridge.YangMills2DCompactGroupHeatKernel
import EverythingIsALie.Bridge.YangMills2DSUNContinuumMigdalWitten

/-!
# Witten's Volume Formula, `SO(3)` Untwisted/Twisted Zero-Area Limits, `SU(3)` Witten Zeta Convergence, and Punctured-Surface `Σ_{g, n}` Amplitudes

Establishes four exact continuum theorems in 2D Yang–Mills theory:

1. **All-genus `SU(2)` Witten volume formula and Bernoulli rationality (`g ≥ 2`):**
   exact closed form of `wittenModuliVolume g = ζ(2g - 2)` in terms of `bernoulli (2g - 2)`,
   exact cancellation of all powers of `π` in Witten's normalized volume formula
   `wittenSymplecticVolume g = (2 / (2π²)^{g - 1}) ζ(2g - 2)`, proving strict positivity and
   exact rationality for every `g ≥ 2`, with benchmark evaluations at `g = 2, 3, 4`
   (`1/6`, `1/180`, `1/3780`).
   (The geometric `ℂℙ³` Fubini–Study identification `Vol(ℂℙ³) = 1/6 = wittenSymplecticVolume 2`,
   the Atiyah–Bott / Goldman symplectic form, and Witten non-Abelian localization are proved in
   `YangMills2DAtiyahBottSymplectic` and `YangMills2DWittenLocalization`.)
2. **Exact `SO(3) = SU(2)/ℤ₂` untwisted (`w₂ = 0`) and twisted nonsingular (`w₂ = 1`) zero-area
   volume formulas (`g ≥ 2`):**
   exact odd-zeta and Dirichlet-eta identities, zero-area limits of the `SO(3)` untwisted (`θ = 0`)
   and twisted (`w₂ = 1`) partition functions as `A → 0⁺`, and exact positive rational ratio
   `(1 - 2^{3 - 2g}) * wittenSymplecticVolume g` for `ℳ_g^{odd}` with explicit `g = 2, 3` checks.
3. **Exact `SU(3)` zero-area Witten zeta convergence (`g ≥ 2`):**
   unconditional summability and strict positivity of `wittenZetaSU3 g = ∑' lam, d_lam^{-(2g - 2)}`
   and dominated convergence of `suNMigdalWittenZ 3 g A → wittenZetaSU3 g` as `A → 0⁺`.
4. **General compact-group punctured-surface `Σ_{g, n}` amplitudes and separating-neck gluing:**
   absolute summability of `puncturedSurfaceAmp S g A U` for all `g, n : ℕ`, `A > 0`, exact
   reduction to `migdalWittenZ`, `diskAmp`, `cylAmp`, and `pantsAmp`, and exact Haar gluing of
   `Σ_{g₁, 1}` and `Σ_{g₂, 1}` into `Σ_{g₁ + g₂}`.
-/

namespace EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.Bridge.YangMills2DSU2
open EverythingIsALie.Bridge.YangMills2DCompactGroup EverythingIsALie.Bridge.YangMills2DSUN

noncomputable section

/-! ### 1. Exact All-Genus Witten Symplectic Volume & Bernoulli Rationality -/

private lemma summable_one_div_succ_pow_even {g : ℕ} (hg : 2 ≤ g) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * g - 2)) :=
  ((Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * g - 2)).comp_injective
    Nat.succ_injective).congr fun n => by simp [Nat.cast_add, Nat.cast_one]

private lemma tsum_one_div_succ_pow_eq_tsum_nat {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k) = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k := by
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ k = 0 := by rw [Nat.cast_zero, zero_pow (by omega), div_zero]
  by_cases hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k)
  · have hshift := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simp only [Finset.sum_range_one, h0, sub_zero, Nat.cast_add, Nat.cast_one] at hshift
    exact hshift.tsum_eq.trans hs.hasSum.tsum_eq.symm
  · have hs' : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ k) := fun h =>
      hs ((summable_nat_add_iff 1).mp (h.congr fun n => by simp [Nat.cast_add, Nat.cast_one]))
    rw [tsum_eq_zero_of_not_summable hs', tsum_eq_zero_of_not_summable hs]

/-- Exact all-genus Bernoulli closed form for `wittenModuliVolume g = ζ(2g - 2)` (`g ≥ 2`). -/
theorem wittenModuliVolume_eq_bernoulli {g : ℕ} (hg : 2 ≤ g) :
    wittenModuliVolume g =
      (-1 : ℝ) ^ g * (2 : ℝ) ^ (2 * g - 3) * Real.pi ^ (2 * g - 2) *
        (bernoulli (2 * g - 2) : ℝ) / ((2 * g - 2).factorial : ℝ) := by
  have hzeta := (hasSum_zeta_nat (by omega : g - 1 ≠ 0)).tsum_eq
  rw [show 2 * (g - 1) - 1 = 2 * g - 3 by omega, show 2 * (g - 1) = 2 * g - 2 by omega,
    show g - 1 + 1 = g by omega] at hzeta
  rw [wittenModuliVolume, tsum_one_div_succ_pow_eq_tsum_nat (by omega : 1 ≤ 2 * g - 2)]
  exact hzeta

/-- Strict positivity `0 < wittenModuliVolume g` (in fact `1 ≤ wittenModuliVolume g`) for `g ≥ 2`. -/
theorem wittenModuliVolume_pos {g : ℕ} (hg : 2 ≤ g) : 0 < wittenModuliVolume g := by
  have hle : (1 : ℝ) ≤ wittenModuliVolume g := by
    rw [show (1 : ℝ) = 1 / (((0 : ℕ) : ℝ) + 1) ^ (2 * g - 2) by simp]
    exact (summable_one_div_succ_pow_even hg).le_tsum 0 fun _ _ => by positivity
  linarith

/-- Witten's canonically normalized symplectic volume of `ℳ_g(SU(2))`:
`Vol(ℳ_g(SU(2))) = (2 / (2π²)^{g - 1}) * ζ(2g - 2)`. -/
def wittenSymplecticVolume (g : ℕ) : ℝ :=
  (2 / (2 * Real.pi ^ 2) ^ (g - 1)) * wittenModuliVolume g

/-- Exact rational expression `(-1)^g * 2^{g - 1} * B_{2g - 2} / (2g - 2)!` for
`wittenSymplecticVolume g`. -/
def wittenSymplecticVolumeRat (g : ℕ) : ℚ :=
  (-1 : ℚ) ^ g * (2 : ℚ) ^ (g - 1) * bernoulli (2 * g - 2) / ((2 * g - 2).factorial : ℚ)

/-- **Exact All-Genus Rationality of Witten's Symplectic Volume:**
for every `g ≥ 2`, all factors of `π` cancel identically and
`wittenSymplecticVolume g = (wittenSymplecticVolumeRat g : ℝ)`. -/
theorem wittenSymplecticVolume_eq_rat {g : ℕ} (hg : 2 ≤ g) :
    wittenSymplecticVolume g = (wittenSymplecticVolumeRat g : ℝ) := by
  rw [wittenSymplecticVolume, wittenModuliVolume_eq_bernoulli hg]
  have hpi_pow : (2 * Real.pi ^ 2) ^ (g - 1) = (2 : ℝ) ^ (g - 1) * Real.pi ^ (2 * g - 2) := by
    rw [mul_pow, ← pow_mul, show 2 * (g - 1) = 2 * g - 2 by omega]
  have htwo_pow : (2 : ℝ) * (2 : ℝ) ^ (2 * g - 3) = (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (g - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hpi_ne : Real.pi ^ (2 * g - 2) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have htwo_ne : (2 : ℝ) ^ (g - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac_ne : ((2 * g - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpi_pow, wittenSymplecticVolumeRat]; push_cast
  field_simp [hpi_ne, htwo_ne, hfac_ne]
  rw [htwo_pow]; ring

/-- Strict positivity `0 < wittenSymplecticVolume g` for every `g ≥ 2`. -/
theorem wittenSymplecticVolume_pos {g : ℕ} (hg : 2 ≤ g) : 0 < wittenSymplecticVolume g :=
  mul_pos (div_pos two_pos (pow_pos (by positivity) _)) (wittenModuliVolume_pos hg)

/-- **All-Genus Witten Symplectic Volume & Bernoulli Rationality Theorem (`g ≥ 2`):**
`wittenSymplecticVolume g` equals the exact positive rational `wittenSymplecticVolumeRat g`. -/
theorem witten_symplectic_volume_bernoulli {g : ℕ} (hg : 2 ≤ g) :
    wittenSymplecticVolume g = (wittenSymplecticVolumeRat g : ℝ) ∧ 0 < wittenSymplecticVolume g :=
  ⟨wittenSymplecticVolume_eq_rat hg, wittenSymplecticVolume_pos hg⟩

theorem wittenSymplecticVolumeRat_pos {g : ℕ} (hg : 2 ≤ g) : 0 < wittenSymplecticVolumeRat g := by
  exact_mod_cast (wittenSymplecticVolume_eq_rat hg ▸ wittenSymplecticVolume_pos hg)

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by omega)
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  have hc5 : Nat.choose 6 5 = 6 := by decide
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h5, hc2, hc3, hc4, hc5]

/-- Exact genus-4 Witten moduli-space zeta value: `ζ(6) = π⁶ / 945`. -/
theorem wittenModuliVolume_four : wittenModuliVolume 4 = Real.pi ^ 6 / 945 := by
  rw [wittenModuliVolume_eq_bernoulli (by omega : 2 ≤ 4)]
  norm_num [bernoulli_six, Nat.factorial]; ring

/-- Concrete benchmark evaluation at genus `g = 2`: `Vol(ℳ₂(SU(2))) = 1 / 6`. -/
theorem wittenSymplecticVolume_two : wittenSymplecticVolume 2 = 1 / 6 := by
  rw [wittenSymplecticVolume, wittenModuliVolume_two]; field_simp [pow_ne_zero 2 Real.pi_ne_zero]; ring

/-- Concrete benchmark evaluation at genus `g = 3`: `Vol(ℳ₃(SU(2))) = 1 / 180`. -/
theorem wittenSymplecticVolume_three : wittenSymplecticVolume 3 = 1 / 180 := by
  rw [wittenSymplecticVolume, wittenModuliVolume_three]; field_simp [pow_ne_zero 4 Real.pi_ne_zero]; ring

/-- Concrete benchmark evaluation at genus `g = 4`: `Vol(ℳ₄(SU(2))) = 1 / 3780`. -/
theorem wittenSymplecticVolume_four : wittenSymplecticVolume 4 = 1 / 3780 := by
  rw [wittenSymplecticVolume, wittenModuliVolume_four]; field_simp [pow_ne_zero 6 Real.pi_ne_zero]; ring

/-! ### 2. Exact `SO(3) = SU(2)/ℤ₂` Untwisted (`w₂ = 0`) and Twisted (`w₂ = 1`) Moduli-Space Volumes -/

private lemma hasSum_even_odd_split {f : ℕ → ℝ} (hf : Summable f) :
    (∑' k : ℕ, f (2 * k)) + (∑' k : ℕ, f (2 * k + 1)) = ∑' n : ℕ, f n :=
  tsum_even_add_odd (hf.comp_injective fun _ _ h => by omega)
    (hf.comp_injective fun _ _ h => by omega)

/-- Untwisted `SO(3)` (`w₂ = 0`, odd dimensions `2k + 1`) zero-area zeta sum. -/
def wittenSO3UntwistedModuliZeta (g : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / (2 * (k : ℝ) + 1) ^ (2 * g - 2)

/-- Twisted `SO(3)` (`w₂ = 1`, Witten's nonsingular moduli space `ℳ_g^{odd}`) zero-area
Dirichlet-eta sum `η(2g - 2) = ∑_{n=0}^∞ (-1)^n / (n + 1)^{2g - 2}`. -/
def wittenSO3TwistedModuliZeta (g : ℕ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (2 * g - 2)

private lemma tsum_even_denom_eq (g : ℕ) :
    (∑' k : ℕ, 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ (2 * g - 2)) =
      (1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g := by
  rw [wittenModuliVolume, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) by push_cast; ring, mul_pow,
    one_div_mul_one_div]

/-- Exact odd-zeta identity for untwisted `SO(3)` (`w₂ = 0`) at every genus `g ≥ 2`:
`∑_{k=0}^∞ 1 / (2k + 1)^{2g - 2} = (1 - 2^{-(2g - 2)}) ζ(2g - 2)`. -/
theorem wittenSO3UntwistedModuliZeta_eq {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3UntwistedModuliZeta g = (1 - 1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g := by
  have hsplit := hasSum_even_odd_split (summable_one_div_succ_pow_even hg)
  have heven : (∑' k : ℕ, 1 / (((2 * k : ℕ) : ℝ) + 1) ^ (2 * g - 2)) =
      wittenSO3UntwistedModuliZeta g := tsum_congr fun k => by push_cast; rfl
  rw [heven, tsum_even_denom_eq g] at hsplit
  change wittenSO3UntwistedModuliZeta g + (1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g =
    wittenModuliVolume g at hsplit
  linarith

/-- Exact Dirichlet-eta identity for twisted `SO(3)` (`w₂ = 1`, `ℳ_g^{odd}`) at every `g ≥ 2`:
`∑_{n=0}^∞ (-1)^n / (n + 1)^{2g - 2} = (1 - 2^{-(2g - 3)}) ζ(2g - 2)`. -/
theorem wittenSO3TwistedModuliZeta_eq {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3TwistedModuliZeta g = (1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenModuliVolume g := by
  have habs : Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (2 * g - 2)) :=
    Summable.of_norm_bounded (summable_one_div_succ_pow_even hg) fun n => by
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ (2 * g - 2))]
  have hsplit := hasSum_even_odd_split habs
  have heven : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ (2 * g - 2)) =
      wittenSO3UntwistedModuliZeta g := tsum_congr fun k => by
    rw [pow_mul, neg_one_sq, one_pow]; push_cast; rfl
  have hodd : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ (2 * g - 2)) =
      -((1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g) := by
    rw [← tsum_even_denom_eq g, ← tsum_neg]
    exact tsum_congr fun k => by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, neg_div]
  rw [heven, hodd, wittenSO3UntwistedModuliZeta_eq hg] at hsplit
  have h2pow : (2 : ℝ) ^ (2 * g - 2) = 2 * (2 : ℝ) ^ (2 * g - 3) := by
    rw [← pow_succ']; congr 1; omega
  have h2ne : (2 : ℝ) ^ (2 * g - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  change (1 - 1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g +
      -((1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g) = wittenSO3TwistedModuliZeta g at hsplit
  rw [← hsplit, h2pow]; field_simp [h2ne]; ring

/-- **Zero-Area Limit of Untwisted `SO(3)` (`θ = 0`) Partition Function (`g ≥ 2`):**
as `A → 0⁺`, `(psuNThetaPartitionZ 2 g A 0).re → (1 - 2^{-(2g - 2)}) * wittenModuliVolume g`. -/
theorem tendsto_so3_untwisted_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Filter.Tendsto (fun A : ℝ => (psuNThetaPartitionZ 2 g A 0).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - 1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g)) := by
  have hbound : Summable (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ (2 * g - 2)) :=
    ((summable_one_div_succ_pow_even hg).comp_injective
      (fun _ _ h => by dsimp only at h; omega : Function.Injective (fun k : ℕ => 2 * k))).congr fun k => by
        dsimp only [Function.comp_apply]; push_cast; rfl
  have hzpow : ∀ k : ℕ, (2 * (k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) =
      1 / (2 * (k : ℝ) + 1) ^ (2 * g - 2) := fun k => by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  let f : ℝ → ℕ → ℝ := fun A k =>
    (2 * (k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir (2 * k))
  have hlim : Filter.Tendsto (fun A : ℝ => ∑' k : ℕ, f A k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3UntwistedModuliZeta g)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k => ?_) ?_
    · have hcont : Continuous (fun A : ℝ => f A k) := by simp only [f]; fun_prop
      rw [← show f 0 k = 1 / (2 * (k : ℝ) + 1) ^ (2 * g - 2) by simp [f, hzpow k]]
      exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with A hA k
      simp only [f, hzpow k, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (k : ℝ) + 1) ^ (2 * g - 2)),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < A from hA, su2Casimir_nonneg (2 * k)]))
  rw [← wittenSO3UntwistedModuliZeta_eq hg]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  have htheta : psuNThetaPartitionZ 2 g A 0 =
      (1 / (2 : ℂ)) * ∑ w₂ : ZMod 2, psuNMigdalWittenZ 2 g A w₂ := by simp [psuNThetaPartitionZ]
  rw [htheta, psuN_two_untwisted_eq_integer_spins g hA, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact tsum_congr fun k => by simp only [f]; push_cast; rfl

/-- **Zero-Area Limit of Twisted `SO(3)` (`w₂ = 1`, `ℳ_g^{odd}`) Partition Function (`g ≥ 2`):**
as `A → 0⁺`, `(psuNMigdalWittenZ 2 g A 1).re → (1 - 2^{-(2g - 3)}) * wittenModuliVolume g`. -/
theorem tendsto_so3_twisted_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Filter.Tendsto (fun A : ℝ => (psuNMigdalWittenZ 2 g A 1).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenModuliVolume g)) := by
  have hzpow : ∀ n : ℕ, ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) =
      1 / ((n : ℝ) + 1) ^ (2 * g - 2) := fun n => by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  let f : ℝ → ℕ → ℝ := fun A n =>
    (-1 : ℝ) ^ n * (((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n))
  have hlim : Filter.Tendsto (fun A : ℝ => ∑' n : ℕ, f A n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenSO3TwistedModuliZeta g)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_one_div_succ_pow_even hg) (fun n => ?_) ?_
    · have hcont : Continuous (fun A : ℝ => f A n) := by simp only [f]; fun_prop
      rw [← show f 0 n = (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (2 * g - 2) by
        simp [f, hzpow n, div_eq_mul_inv]]
      exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with A hA n
      simp only [f, hzpow n, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ (2 * g - 2)),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < A from hA, su2Casimir_nonneg n]))
  rw [← wittenSO3TwistedModuliZeta_eq hg]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with A _
  rw [psuNMigdalWittenZ_two_one g A]
  have hcast :
      (∑' n : ℕ, (-1 : ℂ) ^ n *
        ((((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * su2Casimir n) : ℝ) : ℂ)) =
      ((∑' n : ℕ, f A n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun n => by simp only [f]; push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Witten's canonically normalized symplectic volume of the nonsingular twisted `SO(3)` moduli
space `ℳ_g^{odd}` (`w₂ = 1`): `(2 / (2π²)^{g - 1}) * η(2g - 2)`. -/
def wittenSO3TwistedSymplecticVolume (g : ℕ) : ℝ :=
  (2 / (2 * Real.pi ^ 2) ^ (g - 1)) * wittenSO3TwistedModuliZeta g

/-- Exact rational expression `(1 - 2^{-(2g - 3)}) * wittenSymplecticVolumeRat g` for
`Vol(ℳ_g^{odd})`. -/
def wittenSO3TwistedSymplecticVolumeRat (g : ℕ) : ℚ :=
  (1 - 1 / (2 : ℚ) ^ (2 * g - 3)) * wittenSymplecticVolumeRat g

/-- **Exact Witten `SO(3)` Twisted Moduli-Space Volume Ratio (`ℳ_g^{odd}`, `w₂ = 1`, `g ≥ 2`):**
`Vol(ℳ_g^{odd}) = (1 - 2^{-(2g - 3)}) * Vol(ℳ_g(SU(2)))`, strictly positive and explicitly
rational for every genus `g ≥ 2`. -/
theorem witten_so3_twisted_volume_ratio {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3TwistedSymplecticVolume g =
        (1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenSymplecticVolume g ∧
      wittenSO3TwistedSymplecticVolume g = (wittenSO3TwistedSymplecticVolumeRat g : ℝ) ∧
      0 < wittenSO3TwistedSymplecticVolume g := by
  have hratio : wittenSO3TwistedSymplecticVolume g =
      (1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenSymplecticVolume g := by
    unfold wittenSO3TwistedSymplecticVolume wittenSymplecticVolume
    rw [wittenSO3TwistedModuliZeta_eq hg]; ring
  have hrat : wittenSO3TwistedSymplecticVolume g = (wittenSO3TwistedSymplecticVolumeRat g : ℝ) := by
    rw [hratio, wittenSymplecticVolume_eq_rat hg, wittenSO3TwistedSymplecticVolumeRat]; push_cast; rfl
  have hfac_pos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ (2 * g - 3) := by
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * g - 3) :=
      (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow]
  exact ⟨hratio, hrat, hratio ▸ mul_pos hfac_pos (wittenSymplecticVolume_pos hg)⟩

/-- Explicit genus-2 twisted `SO(3)` zeta evaluation: `η(2) = π² / 12`. -/
theorem wittenSO3TwistedModuliZeta_two : wittenSO3TwistedModuliZeta 2 = Real.pi ^ 2 / 12 := by
  rw [wittenSO3TwistedModuliZeta_eq (le_refl 2), wittenModuliVolume_two]; norm_num; ring

/-- Explicit genus-3 twisted `SO(3)` zeta evaluation: `η(4) = 7 π⁴ / 720`. -/
theorem wittenSO3TwistedModuliZeta_three : wittenSO3TwistedModuliZeta 3 = 7 * Real.pi ^ 4 / 720 := by
  rw [wittenSO3TwistedModuliZeta_eq (by omega), wittenModuliVolume_three]; norm_num; ring

/-- Explicit genus-2 twisted `SO(3)` symplectic volume: `Vol(ℳ₂^{odd}) = 1 / 12`. -/
theorem wittenSO3TwistedSymplecticVolume_two : wittenSO3TwistedSymplecticVolume 2 = 1 / 12 := by
  rw [(witten_so3_twisted_volume_ratio (le_refl 2)).1, wittenSymplecticVolume_two]; norm_num

/-- Explicit genus-3 twisted `SO(3)` symplectic volume: `Vol(ℳ₃^{odd}) = 7 / 1440`. -/
theorem wittenSO3TwistedSymplecticVolume_three : wittenSO3TwistedSymplecticVolume 3 = 7 / 1440 := by
  rw [(witten_so3_twisted_volume_ratio (by omega : 2 ≤ 3)).1, wittenSymplecticVolume_three]; norm_num

/-! ### 3. Exact `SU(3)` Zero-Area Witten Zeta Convergence (`g ≥ 2`) -/

/-- Explicit bijection `ℕ × ℕ ≃ SUNDomPart 3` sending Dynkin labels `(p, q) ↦ ![p + q, q, 0]`. -/
def su3DomPartEquiv : ℕ × ℕ ≃ SUNDomPart 3 where
  toFun pq :=
    { val := ![pq.1 + pq.2, pq.2, 0]
      antitone a b hab := by fin_cases a <;> fin_cases b <;> simp_all
      last_zero _ := rfl }
  invFun lam := (lam.val 0 - lam.val 1, lam.val 1)
  left_inv pq := Prod.ext (by dsimp; omega) rfl
  right_inv lam := by
    have h01 : lam.val 1 ≤ lam.val 0 := lam.antitone (by decide : (0 : Fin 3) ≤ 1)
    ext i; fin_cases i
    · dsimp; omega
    · rfl
    · exact (lam.last_zero (by omega)).symm

@[simp] lemma su3DomPartEquiv_val (p q : ℕ) : (su3DomPartEquiv (p, q)).val = ![p + q, q, 0] := rfl

/-- Zero-area `SU(3)` Witten zeta function `ζ_{SU(3)}(2g - 2) = ∑' lam, d_lam^{-(2g - 2)}`. -/
def wittenZetaSU3 (g : ℕ) : ℝ :=
  ∑' lam : SUNDomPart 3, 1 / (suNWeylDimReal 3 lam.val) ^ (2 * g - 2)

/-- **Unconditional `SU(3)` Witten Zeta Summability (`g ≥ 2`):**
using `d_{(p, q)} = (p + 1)(q + 1)(p + q + 2) / 2 ≥ (p + 1)(q + 1)`, the series
`∑' lam, d_lam^{-(2g - 2)}` converges for every genus `g ≥ 2`. -/
theorem summable_wittenZetaSU3 {g : ℕ} (hg : 2 ≤ g) :
    Summable (fun lam : SUNDomPart 3 => 1 / (suNWeylDimReal 3 lam.val) ^ (2 * g - 2)) := by
  rw [← su3DomPartEquiv.summable_iff]
  have hs1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun n => by simp [Nat.cast_add, Nat.cast_one]
  have hdom : Summable (fun pq : ℕ × ℕ =>
      (1 / ((pq.1 : ℝ) + 1) ^ 2) * (1 / ((pq.2 : ℝ) + 1) ^ 2)) :=
    hs1.mul_of_nonneg hs1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le
    (fun pq => one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos (su3DomPartEquiv pq).antitone).le _))
    (fun ⟨p, q⟩ => ?_) hdom
  change 1 / (suNWeylDimReal 3 ![p + q, q, 0]) ^ (2 * g - 2) ≤
    (1 / ((p : ℝ) + 1) ^ 2) * (1 / ((q : ℝ) + 1) ^ 2)
  rw [suNWeylDimReal_three p q, show (1 / ((p : ℝ) + 1) ^ 2) * (1 / ((q : ℝ) + 1) ^ 2) =
    1 / (((p : ℝ) + 1) * ((q : ℝ) + 1)) ^ 2 by rw [mul_pow, one_div_mul_one_div]]
  have hbase : ((p : ℝ) + 1) * ((q : ℝ) + 1) ≤
      ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + (q : ℝ) + 2) / 2 := by
    have hmul := mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ ((p : ℝ) + (q : ℝ) + 2) / 2 by
        linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q])
      (by positivity : (0 : ℝ) ≤ ((p : ℝ) + 1) * ((q : ℝ) + 1))
    linarith [show ((p : ℝ) + 1) * ((q : ℝ) + 1) * (((p : ℝ) + (q : ℝ) + 2) / 2) =
      ((p : ℝ) + 1) * ((q : ℝ) + 1) * ((p : ℝ) + (q : ℝ) + 2) / 2 by ring]
  have hge1 : (1 : ℝ) ≤ ((p : ℝ) + 1) * ((q : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q]
  exact one_div_le_one_div_of_le (by positivity) <|
    le_trans (pow_le_pow_right₀ hge1 (by omega : 2 ≤ 2 * g - 2))
      (pow_le_pow_left₀ (by positivity) hbase (2 * g - 2))

/-- Strict positivity `0 < wittenZetaSU3 g` (in fact `1 ≤ wittenZetaSU3 g`) for every `g ≥ 2`. -/
theorem wittenZetaSU3_pos {g : ℕ} (hg : 2 ≤ g) : 0 < wittenZetaSU3 g := by
  have hle : (1 : ℝ) ≤ wittenZetaSU3 g := by
    rw [show (1 : ℝ) = 1 / (suNWeylDimReal 3 (0 : SUNDomPart 3).val) ^ (2 * g - 2) by
      simp [suNWeylDimReal_zero]]
    exact (summable_wittenZetaSU3 hg).le_tsum 0 fun lam _ =>
      one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos lam.antitone).le _)
  linarith

/-- **Exact `SU(3)` Zero-Area Migdal–Witten Limit (`g ≥ 2`):**
for every genus `g ≥ 2`, `suNMigdalWittenZ 3 g A → wittenZetaSU3 g` as `A → 0⁺`. -/
theorem tendsto_su3_migdalWittenZ_zero_area {g : ℕ} (hg : 2 ≤ g) :
    Filter.Tendsto (fun A : ℝ => suNMigdalWittenZ 3 g A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaSU3 g)) := by
  have hzpow : ∀ lam : SUNDomPart 3,
      (suNWeylDimReal 3 lam.val) ^ (2 - 2 * (g : ℤ)) =
        1 / (suNWeylDimReal 3 lam.val) ^ (2 * g - 2) := fun lam => by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  unfold suNMigdalWittenZ wittenZetaSU3
  refine tendsto_tsum_of_dominated_convergence (summable_wittenZetaSU3 hg) (fun lam => ?_) ?_
  · have hcont : Continuous (fun A : ℝ => suNMigdalWittenTerm 3 g A lam.val) := by
      unfold suNMigdalWittenTerm; fun_prop
    rw [← show suNMigdalWittenTerm 3 g 0 lam.val = 1 / (suNWeylDimReal 3 lam.val) ^ (2 * g - 2) by
      simp [suNMigdalWittenTerm, hzpow lam]]
    exact hcont.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with A hA lam
    have hd_pos : 0 < suNWeylDimReal 3 lam.val := suNWeylDimReal_pos lam.antitone
    have hc_nn : 0 ≤ suNCasimir 3 lam.val := suNCasimir_nonneg (by omega : 2 ≤ 3) lam
    simp only [suNMigdalWittenTerm, hzpow lam, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr (pow_pos hd_pos _)), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) < A from hA]))

/-! ### 4. General-`G` Punctured-Surface `Σ_{g, n}` Continuum Amplitude & Gluing -/

section PuncturedSurface

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

/-- Single-representation summand of the general-`G` continuum 2D Yang–Mills amplitude on a
punctured surface `Σ_{g, n}` of genus `g`, area `A`, and `n` boundary holonomies `U : Fin n → G`. -/
def puncturedSurfaceTerm (S : CompactYM2DSystem G Λ) (g : ℕ) (A : ℝ) {n : ℕ}
    (U : Fin n → G) (lam : Λ) : ℂ :=
  (S.dim lam : ℂ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * (Real.exp (-A * S.casimir lam) : ℂ) *
    ∏ i : Fin n, S.char lam (U i)

/-- General-`G` continuum 2D Yang–Mills amplitude on a punctured surface `Σ_{g, n}` of genus `g`,
area `A`, and `n` boundary holonomies `U : Fin n → G`. -/
def puncturedSurfaceAmp (S : CompactYM2DSystem G Λ) (g : ℕ) (A : ℝ) {n : ℕ}
    (U : Fin n → G) : ℂ :=
  ∑' lam : Λ, puncturedSurfaceTerm S g A U lam

/-- **Absolute summability of `puncturedSurfaceAmp`** for all `g, n : ℕ`, `A > 0`, and `U`. -/
theorem summable_norm_puncturedSurfaceTerm (S : CompactYM2DSystem G Λ)
    (g : ℕ) {A : ℝ} (hA : 0 < A) {n : ℕ} (U : Fin n → G) :
    Summable (fun lam : Λ => ‖puncturedSurfaceTerm S g A U lam‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun lam => ?_) (S.heat_summable A hA)
  have hd_pos : (0 : ℝ) < (S.dim lam : ℝ) := Nat.cast_pos.mpr (S.dim_pos lam)
  have hd_ge : (1 : ℝ) ≤ (S.dim lam : ℝ) := Nat.one_le_cast.mpr (S.dim_pos lam)
  have hprod : ‖∏ i : Fin n, S.char lam (U i)‖ ≤ (S.dim lam : ℝ) ^ n := by
    rw [norm_prod]
    exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
      S.char_norm_le lam (U i)).trans_eq (by simp)
  have hzpow_mul : (S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * (S.dim lam : ℝ) ^ n ≤
      (S.dim lam : ℝ) ^ 2 := by
    rw [← zpow_natCast (S.dim lam : ℝ) n, ← zpow_add₀ hd_pos.ne',
      show 2 - 2 * (g : ℤ) - (n : ℤ) + (n : ℤ) = 2 - 2 * (g : ℤ) by ring]
    simpa using zpow_le_zpow_right₀ hd_ge (show (2 - 2 * (g : ℤ)) ≤ (2 : ℤ) by omega)
  simp only [puncturedSurfaceTerm, norm_mul, norm_zpow, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc (S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * Real.exp (-A * S.casimir lam) *
        ‖∏ i : Fin n, S.char lam (U i)‖
      ≤ ((S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - (n : ℤ)) * (S.dim lam : ℝ) ^ n) *
        Real.exp (-A * S.casimir lam) :=
        (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
    _ ≤ (S.dim lam : ℝ) ^ 2 * Real.exp (-A * S.casimir lam) :=
        mul_le_mul_of_nonneg_right hzpow_mul (Real.exp_pos _).le

theorem hasSum_puncturedSurfaceAmp (S : CompactYM2DSystem G Λ)
    (g : ℕ) {A : ℝ} (hA : 0 < A) {n : ℕ} (U : Fin n → G) :
    HasSum (puncturedSurfaceTerm S g A U) (puncturedSurfaceAmp S g A U) :=
  (summable_norm_puncturedSurfaceTerm S g hA U).of_norm.hasSum

/-- Specialization check (`n = 0`): `Σ_{g, 0}` recovers `migdalWittenZ S g A`. -/
theorem puncturedSurfaceAmp_zero_punctures (S : CompactYM2DSystem G Λ)
    (g : ℕ) {A : ℝ} (hA : 0 < A) (U : Fin 0 → G) :
    puncturedSurfaceAmp S g A U = migdalWittenZ S g A :=
  (hasSum_puncturedSurfaceAmp S g hA U).unique
    ((hasSum_migdalWittenZ S g hA).congr_fun fun _ => by simp [puncturedSurfaceTerm])

/-- Specialization check (`g = 0, n = 1`): `Σ_{0, 1}` recovers `diskAmp S A (U 0)`. -/
theorem puncturedSurfaceAmp_disk (S : CompactYM2DSystem G Λ) (A : ℝ) (U : Fin 1 → G) :
    puncturedSurfaceAmp S 0 A U = diskAmp S A (U 0) :=
  tsum_congr fun _ => by simp [puncturedSurfaceTerm]

/-- Specialization check (`g = 0, n = 2`): `Σ_{0, 2}` recovers `cylAmp S A (U 0) (U 1)⁻¹`. -/
theorem puncturedSurfaceAmp_cyl (S : CompactYM2DSystem G Λ) (A : ℝ) (U : Fin 2 → G) :
    puncturedSurfaceAmp S 0 A U = cylAmp S A (U 0) (U 1)⁻¹ :=
  tsum_congr fun lam => by
    rw [puncturedSurfaceTerm, S.char_inv lam (U 1), star_star]
    simp [Fin.prod_univ_two, mul_assoc]

/-- Specialization check (`g = 0, n = 3`): `Σ_{0, 3}` recovers `pantsAmp S A (U 0) (U 1) (U 2)`. -/
theorem puncturedSurfaceAmp_pants (S : CompactYM2DSystem G Λ) (A : ℝ) (U : Fin 3 → G) :
    puncturedSurfaceAmp S 0 A U = pantsAmp S A (U 0) (U 1) (U 2) :=
  tsum_congr fun lam => by
    rw [puncturedSurfaceTerm, show (2 - 2 * ((0 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) = -1 by norm_num,
      zpow_neg_one, Fin.prod_univ_three]
    ring

private lemma summable_one_puncture_coeff_mul_dim (S : CompactYM2DSystem G Λ)
    (g : ℕ) {A : ℝ} (hA : 0 < A) :
    Summable fun lam : Λ =>
      ‖(S.dim lam : ℂ) ^ (2 - 2 * (g : ℤ) - 1) * (Real.exp (-A * S.casimir lam) : ℂ)‖ *
        (S.dim lam : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun lam => ?_) (S.heat_summable A hA)
  have hd_pos : (0 : ℝ) < (S.dim lam : ℝ) := Nat.cast_pos.mpr (S.dim_pos lam)
  have hd_ge : (1 : ℝ) ≤ (S.dim lam : ℝ) := Nat.one_le_cast.mpr (S.dim_pos lam)
  rw [norm_mul, norm_zpow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdim : (S.dim lam : ℝ) ^ (2 - 2 * (g : ℤ) - 1) * (S.dim lam : ℝ) ≤ (S.dim lam : ℝ) ^ 2 := by
    rw [← zpow_add_one₀ hd_pos.ne', show 2 - 2 * (g : ℤ) - 1 + 1 = 2 - 2 * (g : ℤ) by ring]
    simpa using zpow_le_zpow_right₀ hd_ge (show (2 - 2 * (g : ℤ)) ≤ (2 : ℤ) by omega)
  exact (mul_le_mul_of_nonneg_right hdim (Real.exp_pos _).le).trans_eq' (by ring)

/-- **Exact Separating-Neck Gluing Law (`Σ_{g₁, 1} ∪_{S¹} Σ_{g₂, 1} = Σ_{g₁ + g₂}`):**
Haar-integrating two 1-punctured surface amplitudes along opposing boundary holonomies `W` and
`W⁻¹` yields the closed genus-`(g₁ + g₂)` partition function of total area `A₁ + A₂`. -/
theorem puncturedSurfaceAmp_glue_one (S : CompactYM2DSystem G Λ)
    (g₁ g₂ : ℕ) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    ∫ W : G, puncturedSurfaceAmp S g₁ A₁ ![W] * puncturedSurfaceAmp S g₂ A₂ ![W⁻¹] ∂S.μ =
      migdalWittenZ S (g₁ + g₂) (A₁ + A₂) := by
  have hglue := hasSum_integral_char_star_glue S
    (summable_one_puncture_coeff_mul_dim S g₁ hA₁)
    (summable_one_puncture_coeff_mul_dim S g₂ hA₂)
    (fun W => (hasSum_puncturedSurfaceAmp S g₁ hA₁ ![W]).congr_fun fun _ => by
      simp [puncturedSurfaceTerm])
    (fun W => (hasSum_puncturedSurfaceAmp S g₂ hA₂ ![W⁻¹]).congr_fun fun _ => by
      simp [puncturedSurfaceTerm, S.char_inv])
  refine (hglue.congr_fun fun lam => ?_).unique (hasSum_migdalWittenZ S (g₁ + g₂) (add_pos hA₁ hA₂))
  have hexp : (Real.exp (-A₁ * S.casimir lam) : ℂ) * (Real.exp (-A₂ * S.casimir lam) : ℂ) =
      (Real.exp (-(A₁ + A₂) * S.casimir lam) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [show (S.dim lam : ℂ) ^ (2 - 2 * ((g₁ + g₂ : ℕ) : ℤ)) =
      (S.dim lam : ℂ) ^ (2 - 2 * (g₁ : ℤ) - 1) * (S.dim lam : ℂ) ^ (2 - 2 * (g₂ : ℤ) - 1) by
    rw [← zpow_add₀ (S.dim_ne_zero lam)]; congr 1; push_cast; ring, ← hexp]
  ring

end PuncturedSurface

/-! ### 5. Master Summary Theorem -/

/-- Master summary of Witten's all-genus symplectic volume formula and Bernoulli rationality,
`SO(3)` untwisted (`w₂ = 0`) and twisted nonsingular (`w₂ = 1`) moduli-space volumes, `SU(3)`
zero-area Witten zeta convergence, and general-`G` punctured-surface `Σ_{g, n}` amplitudes and
separating-neck gluing. -/
theorem yang_mills_2d_witten_symplectic_volume_master :
    (∀ g : ℕ, 2 ≤ g →
      wittenSymplecticVolume g = (wittenSymplecticVolumeRat g : ℝ) ∧
        0 < wittenSymplecticVolume g) ∧
    (wittenSymplecticVolume 2 = 1 / 6 ∧
      wittenSymplecticVolume 3 = 1 / 180 ∧
      wittenModuliVolume 4 = Real.pi ^ 6 / 945 ∧
      wittenSymplecticVolume 4 = 1 / 3780) ∧
    (∀ g : ℕ, 2 ≤ g →
      Filter.Tendsto (fun A : ℝ => (psuNThetaPartitionZ 2 g A 0).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 - 1 / (2 : ℝ) ^ (2 * g - 2)) * wittenModuliVolume g)) ∧
      Filter.Tendsto (fun A : ℝ => (psuNMigdalWittenZ 2 g A 1).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenModuliVolume g)) ∧
      wittenSO3TwistedSymplecticVolume g =
        (1 - 1 / (2 : ℝ) ^ (2 * g - 3)) * wittenSymplecticVolume g ∧
      wittenSO3TwistedSymplecticVolume g = (wittenSO3TwistedSymplecticVolumeRat g : ℝ) ∧
      0 < wittenSO3TwistedSymplecticVolume g) ∧
    (wittenSO3TwistedModuliZeta 2 = Real.pi ^ 2 / 12 ∧
      wittenSO3TwistedSymplecticVolume 2 = 1 / 12 ∧
      wittenSO3TwistedModuliZeta 3 = 7 * Real.pi ^ 4 / 720 ∧
      wittenSO3TwistedSymplecticVolume 3 = 7 / 1440) ∧
    (∀ g : ℕ, 2 ≤ g →
      Summable (fun lam : SUNDomPart 3 => 1 / (suNWeylDimReal 3 lam.val) ^ (2 * g - 2)) ∧
      Filter.Tendsto (fun A : ℝ => suNMigdalWittenZ 3 g A)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaSU3 g)) ∧
      0 < wittenZetaSU3 g) ∧
    (∀ (g₁ g₂ : ℕ) (A₁ A₂ : ℝ), 0 < A₁ → 0 < A₂ →
      ∫ W : EverythingIsALie.Lie.CompactSU 2,
        puncturedSurfaceAmp su2YM2DSystem g₁ A₁ ![W] *
          puncturedSurfaceAmp su2YM2DSystem g₂ A₂ ![W⁻¹] ∂su2YM2DSystem.μ =
        migdalWittenZ su2YM2DSystem (g₁ + g₂) (A₁ + A₂)) :=
  ⟨fun _ hg => witten_symplectic_volume_bernoulli hg,
   ⟨wittenSymplecticVolume_two, wittenSymplecticVolume_three,
    wittenModuliVolume_four, wittenSymplecticVolume_four⟩,
   fun _ hg =>
     let ⟨h1, h2, h3⟩ := witten_so3_twisted_volume_ratio hg
     ⟨tendsto_so3_untwisted_zero_area hg, tendsto_so3_twisted_zero_area hg, h1, h2, h3⟩,
   ⟨wittenSO3TwistedModuliZeta_two, wittenSO3TwistedSymplecticVolume_two,
    wittenSO3TwistedModuliZeta_three, wittenSO3TwistedSymplecticVolume_three⟩,
   fun _ hg => ⟨summable_wittenZetaSU3 hg, tendsto_su3_migdalWittenZ_zero_area hg,
     wittenZetaSU3_pos hg⟩,
   fun g₁ g₂ _ _ hA₁ hA₂ => puncturedSurfaceAmp_glue_one su2YM2DSystem g₁ g₂ hA₁ hA₂⟩

end
end EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume
