/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Geometry.WittenLocalization
import SymmetryPhysics.YangMills2D.Continuum.SUNGenusContinuumLimit

/-!
# General-Genus `ℳ_g^{odd}` Zagier–Witten Bernoulli Volumes, Thaddeus–Witten Intersection Pairings, and All-`N` Twisted `PSU(N)` Zero-Area Limits

Extends `WittenSymplecticVolume`, `WittenLocalization`, and `SUNGenusContinuumLimit` to general-genus
`ℳ_g^{odd}` (`g ≥ 2`) symplectic volumes, Thaddeus–Witten cohomology intersection pairings, and
all-`N` (`N ≥ 2`) twisted `PSU(N)` zero-area limits:

1. **Exact All-Genus Zagier–Witten Bernoulli Closed-Form Formula for `ℳ_g^{odd}` (`g ≥ 2`):**
   proves that `Vol(ℳ_g^{odd}) = (-1)^g (2^{2g - 3} - 1) B_{2g - 2} / (2^{g - 2} (2g - 2)!)`
   `= (2^{2g - 3} - 1) |B_{2g - 2}| / (2^{g - 2} (2g - 2)!)`, and in the integral-cohomology
   `α = 2ω` normalization `2^{3g - 3} Vol(ℳ_g^{odd}) = 2^{2g - 1} (2^{2g - 3} - 1) |B_{2g - 2}| / (2g - 2)!`,
   with exact rational evaluations at `g = 2, 3, 4, 5` (`1/12`, `7/1440`, `31/120960`, `127/9676800`).
2. **All-Genus Thaddeus–Witten Intersection Numbers & Generating-Function Identity (`g ≥ 2`):**
   defines `thaddeusIntersection g n : ℚ` for `⟨α^{3g - 3 - 2n} β^n⟩_{ℳ_g^{odd}}`, proves Newstead
   vanishing for `n ≥ g`, strict positivity for `n < g`, the exact Thaddeus Bernoulli closed form,
   and the exact generating-function identity matching `wittenLocalizationPoly g (2π² ε)` (and
   hence the all-order zero-area asymptotic expansion of `e^{-π² ε / 2} Z_g^{odd}(2π² ε)`).
   **Scope note:** The general-genus (`g ≥ 2`) Thaddeus–Witten intersection numbers are defined and
   proved here via the exact Zagier–Witten / `wittenLocalizationPoly` generating-function evaluation
   rather than by constructing `ℳ_g^{odd}` as a smooth manifold for general `g ≥ 3`, while matching
   the explicit geometric `ℳ₂^{odd} = Q₁ ∩ Q₂ ⊂ ℂℙ⁵` degree-4 complete-intersection check and exact
   integer tables at `g = 2, 3, 4`.
3. **All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`) Twisted `PSU(N)` Zero-Area Moduli-Space Zeta Limits:**
   defines `wittenZetaPSUN N g w₂` and `wittenZetaPSUNTheta N g θ`, proves unconditional absolute
   summability via `summable_wittenZetaSUN`, proves dominated-convergence zero-area limits
   `psuNMigdalWittenZ N g A w₂ → wittenZetaPSUN N g w₂` and
   `psuNThetaPartitionZ N g A θ → wittenZetaPSUNTheta N g θ` as `A → 0⁺`, proves the exact
   `N`-ality projection at `A = 0`, and recovers `wittenSO3TwistedModuliZeta g` at `N = 2, w₂ = 1`.
-/

namespace SymmetryPhysics.YangMills2D.ModuliOddVolumes

open scoped Matrix Real ENNReal BigOperators
open Filter _root_.Topology MeasureTheory
open SymmetryPhysics.YangMills2D.SU2
open SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.WittenSymplecticVolume
open SymmetryPhysics.YangMills2D.WittenLocalization

noncomputable section

/-! ### 1. Exact Zagier–Witten Bernoulli Closed-Form Formula for `ℳ_g^{odd}` (`g ≥ 2`) -/

/-- Exact sign-positivity of even Bernoulli numbers for `g ≥ 2`:
`0 < (-1)^g * bernoulli (2g - 2)`, hence `|bernoulli (2g - 2)| = (-1)^g * bernoulli (2g - 2)`. -/
theorem bernoulli_even_sign_pos {g : ℕ} (hg : 2 ≤ g) :
    0 < (-1 : ℚ) ^ g * bernoulli (2 * g - 2) := by
  have hpos : 0 < wittenSymplecticVolumeRat g := wittenSymplecticVolumeRat_pos hg
  unfold wittenSymplecticVolumeRat at hpos
  have hden : (0 : ℚ) < ((2 * g - 2).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : (0 : ℚ) < (2 : ℚ) ^ (g - 1) := by positivity
  have hnum : 0 < (-1 : ℚ) ^ g * (2 : ℚ) ^ (g - 1) * bernoulli (2 * g - 2) :=
    (div_pos_iff_of_pos_right hden).mp hpos
  have hrew : (-1 : ℚ) ^ g * (2 : ℚ) ^ (g - 1) * bernoulli (2 * g - 2) =
      (2 : ℚ) ^ (g - 1) * ((-1 : ℚ) ^ g * bernoulli (2 * g - 2)) := by ring
  rw [hrew] at hnum
  exact (mul_pos_iff_of_pos_left h2).mp hnum

theorem abs_bernoulli_even_eq {g : ℕ} (hg : 2 ≤ g) :
    |bernoulli (2 * g - 2)| = (-1 : ℚ) ^ g * bernoulli (2 * g - 2) := by
  have hpos := bernoulli_even_sign_pos hg
  have habs : |(-1 : ℚ) ^ g * bernoulli (2 * g - 2)| = |bernoulli (2 * g - 2)| := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [← habs, abs_of_pos hpos]

/-- **Zagier–Witten Bernoulli Closed Form for `Vol(ℳ_g^{odd})` in `ℚ` (`g ≥ 2`):**
`wittenSO3TwistedSymplecticVolumeRat g = (-1)^g (2^{2g - 3} - 1) B_{2g - 2} / (2^{g - 2} (2g - 2)!)`
`= (2^{2g - 3} - 1) |B_{2g - 2}| / (2^{g - 2} (2g - 2)!)`. -/
theorem wittenSO3TwistedSymplecticVolumeRat_eq_bernoulli {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3TwistedSymplecticVolumeRat g =
      (-1 : ℚ) ^ g * ((2 : ℚ) ^ (2 * g - 3) - 1) * bernoulli (2 * g - 2) /
        ((2 : ℚ) ^ (g - 2) * ((2 * g - 2).factorial : ℚ)) := by
  unfold wittenSO3TwistedSymplecticVolumeRat wittenSymplecticVolumeRat
  have h2a : (2 : ℚ) ^ (2 * g - 3) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2b : (2 : ℚ) ^ (g - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : ((2 * g - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : (2 : ℚ) ^ (2 * g - 3) = (2 : ℚ) ^ (g - 1) * (2 : ℚ) ^ (g - 2) := by
    rw [← pow_add]; congr 1; omega
  field_simp [h2a, h2b, hfac]
  rw [hpow]; ring

theorem wittenSO3TwistedSymplecticVolumeRat_eq_abs_bernoulli {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3TwistedSymplecticVolumeRat g =
      ((2 : ℚ) ^ (2 * g - 3) - 1) * |bernoulli (2 * g - 2)| /
        ((2 : ℚ) ^ (g - 2) * ((2 * g - 2).factorial : ℚ)) := by
  rw [wittenSO3TwistedSymplecticVolumeRat_eq_bernoulli hg, abs_bernoulli_even_eq hg]; ring

theorem wittenSO3TwistedSymplecticVolumeRat_pos {g : ℕ} (hg : 2 ≤ g) :
    0 < wittenSO3TwistedSymplecticVolumeRat g := by
  have ⟨_, hrat, hpos⟩ := witten_so3_twisted_volume_ratio hg
  rw [hrat] at hpos; exact_mod_cast hpos

/-- **Zagier–Witten Real Symplectic Volume Formula for `ℳ_g^{odd}` (`g ≥ 2`):**
`Vol(ℳ_g^{odd}) = (2^{2g - 3} - 1) |B_{2g - 2}| / (2^{g - 2} (2g - 2)!)`, and in the integral
cohomology `α = 2ω` normalization,
`2^{3g - 3} Vol(ℳ_g^{odd}) = 2^{2g - 1} (2^{2g - 3} - 1) |B_{2g - 2}| / (2g - 2)!`. -/
theorem wittenSO3TwistedSymplecticVolume_eq_abs_bernoulli {g : ℕ} (hg : 2 ≤ g) :
    wittenSO3TwistedSymplecticVolume g =
      ((2 : ℝ) ^ (2 * g - 3) - 1) * |(bernoulli (2 * g - 2) : ℝ)| /
        ((2 : ℝ) ^ (g - 2) * ((2 * g - 2).factorial : ℝ)) := by
  rw [(witten_so3_twisted_volume_ratio hg).2.1,
    wittenSO3TwistedSymplecticVolumeRat_eq_abs_bernoulli hg]
  push_cast; rfl

theorem wittenSO3TwistedSymplecticVolume_alphaNorm {g : ℕ} (hg : 2 ≤ g) :
    (2 : ℝ) ^ (3 * g - 3) * wittenSO3TwistedSymplecticVolume g =
      (2 : ℝ) ^ (2 * g - 1) * ((2 : ℝ) ^ (2 * g - 3) - 1) * |(bernoulli (2 * g - 2) : ℝ)| /
        ((2 * g - 2).factorial : ℝ) := by
  rw [wittenSO3TwistedSymplecticVolume_eq_abs_bernoulli hg]
  have hpow : (2 : ℝ) ^ (3 * g - 3) = (2 : ℝ) ^ (2 * g - 1) * (2 : ℝ) ^ (g - 2) := by
    rw [← pow_add]; congr 1; omega
  have h2b : (2 : ℝ) ^ (g - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : ((2 * g - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpow]; field_simp [h2b, hfac]

/-! #### Exact Bernoulli Evaluations at `g = 2, 3, 4, 5` -/

private lemma bernoulli_eight_val : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 8 ≠ 1), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by omega)
  have h6 : bernoulli' 6 = 1 / 42 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1)]; exact WittenSymplecticVolume.bernoulli_six
  have h7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by omega)
  have hc2 : Nat.choose 8 2 = 28 := by decide
  have hc3 : Nat.choose 8 3 = 56 := by decide
  have hc4 : Nat.choose 8 4 = 70 := by decide
  have hc5 : Nat.choose 8 5 = 56 := by decide
  have hc6 : Nat.choose 8 6 = 28 := by decide
  have hc7 : Nat.choose 8 7 = 8 := by decide
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h5, h6, h7, hc2, hc3, hc4, hc5, hc6, hc7]

theorem wittenSO3TwistedSymplecticVolumeRat_two :
    wittenSO3TwistedSymplecticVolumeRat 2 = 1 / 12 := by
  have h := (witten_so3_twisted_volume_ratio (le_refl 2)).2.1
  rw [wittenSO3TwistedSymplecticVolume_two] at h
  exact_mod_cast (show (wittenSO3TwistedSymplecticVolumeRat 2 : ℝ) = ((1 / 12 : ℚ) : ℝ) by
    push_cast; exact h.symm)

theorem wittenSO3TwistedSymplecticVolumeRat_three :
    wittenSO3TwistedSymplecticVolumeRat 3 = 7 / 1440 := by
  have h := (witten_so3_twisted_volume_ratio (by omega : 2 ≤ 3)).2.1
  rw [wittenSO3TwistedSymplecticVolume_three] at h
  exact_mod_cast (show (wittenSO3TwistedSymplecticVolumeRat 3 : ℝ) = ((7 / 1440 : ℚ) : ℝ) by
    push_cast; exact h.symm)

/-- Exact genus-4 twisted symplectic volume: `Vol(ℳ₄^{odd}) = 31 / 120960`. -/
theorem wittenSO3TwistedSymplecticVolumeRat_four :
    wittenSO3TwistedSymplecticVolumeRat 4 = 31 / 120960 := by
  rw [wittenSO3TwistedSymplecticVolumeRat_eq_bernoulli (by omega : 2 ≤ 4)]
  norm_num [WittenSymplecticVolume.bernoulli_six, Nat.factorial]

theorem wittenSO3TwistedSymplecticVolume_four :
    wittenSO3TwistedSymplecticVolume 4 = 31 / 120960 := by
  rw [(witten_so3_twisted_volume_ratio (by omega : 2 ≤ 4)).2.1,
    wittenSO3TwistedSymplecticVolumeRat_four]; norm_num

/-- Exact genus-5 twisted symplectic volume: `Vol(ℳ₅^{odd}) = 127 / 9676800`. -/
theorem wittenSO3TwistedSymplecticVolumeRat_five :
    wittenSO3TwistedSymplecticVolumeRat 5 = 127 / 9676800 := by
  rw [wittenSO3TwistedSymplecticVolumeRat_eq_bernoulli (by omega : 2 ≤ 5)]
  norm_num [bernoulli_eight_val, Nat.factorial]

theorem wittenSO3TwistedSymplecticVolume_five :
    wittenSO3TwistedSymplecticVolume 5 = 127 / 9676800 := by
  rw [(witten_so3_twisted_volume_ratio (by omega : 2 ≤ 5)).2.1,
    wittenSO3TwistedSymplecticVolumeRat_five]; norm_num

/-! ### 2. All-Genus Thaddeus–Witten Intersection Numbers & Generating-Function Identity -/

/-- Exact Thaddeus–Witten cohomology intersection number `⟨α^{3g - 3 - 2n} β^n⟩_{ℳ_g^{odd}}`
(`g ≥ 2`, `n : ℕ`) in the standard convention `p₁(ℳ_g^{odd}) = 2(g - 1) β` (where on
`ℳ₂^{odd} = Q₁ ∩ Q₂ ⊂ ℂℙ⁵`, `p₁ = -2 h²`, so `β = -h²` and `⟨α β⟩ = -4`), defined via the
Zagier–Witten / `wittenLocalizationPoly` generating function:
- `0` for `n ≥ g` (Newstead vanishing),
- `(-1)^n * (g - 1)! * 4^{g - 1}` for `n = g - 1`,
- `(-1)^n * (3g - 3 - 2n)! * 2^{3g - 3 - n} * Vol(ℳ_{g - n}^{odd})` for `n ≤ g - 2`. -/
def thaddeusIntersection (g n : ℕ) : ℚ :=
  if g ≤ n then 0
  else if n = g - 1 then (-1 : ℚ) ^ n * ((g - 1).factorial : ℚ) * (4 : ℚ) ^ (g - 1)
  else (-1 : ℚ) ^ n * ((3 * g - 3 - 2 * n).factorial : ℚ) * (2 : ℚ) ^ (3 * g - 3 - n) *
    wittenSO3TwistedSymplecticVolumeRat (g - n)

/-- **Newstead Vanishing:** `⟨α^{3g - 3 - 2n} β^n⟩_{ℳ_g^{odd}} = 0` for all `n ≥ g`. -/
theorem thaddeusIntersection_eq_zero_of_ge {g n : ℕ} (h : g ≤ n) :
    thaddeusIntersection g n = 0 := if_pos h

/-- Exact top-`β` boundary pairing `⟨α^{g - 1} β^{g - 1}⟩_{ℳ_g^{odd}} = (-1)^{g - 1} (g - 1)! * 4^{g - 1}`. -/
theorem thaddeusIntersection_top_beta {g : ℕ} (hg : 2 ≤ g) :
    thaddeusIntersection g (g - 1) = (-1 : ℚ) ^ (g - 1) * ((g - 1).factorial : ℚ) * (4 : ℚ) ^ (g - 1) := by
  unfold thaddeusIntersection
  rw [if_neg (by omega), if_pos rfl]

/-- **Thaddeus–Witten Exact Bernoulli Closed Form (`g ≥ 2`, `n ≤ g - 2`):**
`⟨α^{3g - 3 - 2n} β^n⟩ = (-1)^n (3g - 3 - 2n)! * 2^{2g - 1} * (2^{2g - 2n - 3} - 1) * |B_{2g - 2n - 2}| / (2g - 2n - 2)!`. -/
theorem thaddeusIntersection_eq_bernoulli {g n : ℕ} (hgn : n + 2 ≤ g) :
    thaddeusIntersection g n =
      (-1 : ℚ) ^ n * ((3 * g - 3 - 2 * n).factorial : ℚ) * (2 : ℚ) ^ (2 * g - 1) *
        ((2 : ℚ) ^ (2 * (g - n) - 3) - 1) * |bernoulli (2 * (g - n) - 2)| /
        ((2 * (g - n) - 2).factorial : ℚ) := by
  unfold thaddeusIntersection
  rw [if_neg (by omega), if_neg (by omega),
    wittenSO3TwistedSymplecticVolumeRat_eq_abs_bernoulli (by omega : 2 ≤ g - n)]
  have hpow : (2 : ℚ) ^ (3 * g - 3 - n) = (2 : ℚ) ^ (2 * g - 1) * (2 : ℚ) ^ (g - n - 2) := by
    rw [← pow_add]; congr 1; omega
  have h2ne : (2 : ℚ) ^ (g - n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfac : ((2 * (g - n) - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpow]; field_simp [h2ne, hfac]

/-- Exact alternating sign `(-1)^n ⟨α^{3g - 3 - 2n} β^n⟩ > 0` for every non-vanishing
Thaddeus–Witten pairing (`0 ≤ n < g`) in the standard `p₁ = 2(g - 1) β` convention. -/
theorem thaddeusIntersection_sign {g n : ℕ} (hg : 2 ≤ g) (hn : n < g) :
    0 < (-1 : ℚ) ^ n * thaddeusIntersection g n := by
  unfold thaddeusIntersection
  rw [if_neg (by omega)]
  have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by rw [← mul_pow]; norm_num
  split_ifs with htop
  · have hfac : (0 : ℚ) < ((g - 1).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [← mul_assoc, ← mul_assoc, hsq, one_mul]; positivity
  · have hfac : (0 : ℚ) < ((3 * g - 3 - 2 * n).factorial : ℚ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hvol := wittenSO3TwistedSymplecticVolumeRat_pos (by omega : 2 ≤ g - n)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hsq, one_mul]; positivity

/-- **Exact Witten Localization Generating-Function Identity (`g ≥ 2`, all `ε ∈ ℝ`):**
evaluating Witten's localization polynomial at `A = 2π² ε` reproduces the exact exponential
intersection-number generating polynomial `∫_{ℳ_g^{odd}} exp(α / 2 + ε β / 8)`:
`(2 / (2π²)^{g - 1}) P_g(2π² ε) = ∑_{n=0}^{g-1} ⟨α^{3g-3-2n} β^n⟩ / ((3g-3-2n)! 2^{3g-3-2n}) * (ε/8)^n / n!`. -/
theorem wittenLocalizationPoly_eq_thaddeus_generating {g : ℕ} (hg : 2 ≤ g) (ε : ℝ) :
    (2 / (2 * Real.pi ^ 2) ^ (g - 1)) * wittenLocalizationPoly g (2 * Real.pi ^ 2 * ε) =
      ∑ n ∈ Finset.range g,
        (thaddeusIntersection g n : ℝ) *
          (1 / (((3 * g - 3 - 2 * n).factorial : ℝ) * (2 : ℝ) ^ (3 * g - 3 - 2 * n))) *
          ((ε / 8) ^ n / (n.factorial : ℝ)) := by
  have hpi2 : (2 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have hrange : Finset.range g = Finset.range ((g - 1) + 1) := by congr 1; omega
  rw [hrange, Finset.sum_range_succ]
  unfold wittenLocalizationPoly
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt : n < g - 1 := Finset.mem_range.mp hn
    have hgn : 2 ≤ g - n := by omega
    have hpow_pi : (2 * Real.pi ^ 2) ^ (g - 1) =
        (2 * Real.pi ^ 2) ^ n * (2 * Real.pi ^ 2) ^ (g - n - 1) := by
      rw [← pow_add]; congr 1; omega
    have hlhs : (2 / (2 * Real.pi ^ 2) ^ (g - 1)) *
        (((-(2 * Real.pi ^ 2 * ε) / 4) ^ n / (n.factorial : ℝ)) *
          wittenSO3TwistedModuliZeta (g - n)) =
        ((-ε / 4) ^ n / (n.factorial : ℝ)) * wittenSO3TwistedSymplecticVolume (g - n) := by
      unfold wittenSO3TwistedSymplecticVolume
      have harg : (-(2 * Real.pi ^ 2 * ε) / 4) ^ n = (2 * Real.pi ^ 2) ^ n * (-ε / 4) ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [harg, hpow_pi]
      have hpin : (2 * Real.pi ^ 2) ^ n ≠ 0 := pow_ne_zero n hpi2
      have hpig : (2 * Real.pi ^ 2) ^ (g - n - 1) ≠ 0 := pow_ne_zero _ hpi2
      have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hpin, hpig, hfacn]
    rw [hlhs, (witten_so3_twisted_volume_ratio hgn).2.1]
    unfold thaddeusIntersection
    rw [if_neg (by omega), if_neg (by omega)]
    push_cast
    have hfacm : ((3 * g - 3 - 2 * n).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2m : (2 : ℝ) ^ (3 * g - 3 - 2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfacn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow2 : (2 : ℝ) ^ (3 * g - 3 - n) = (2 : ℝ) ^ (3 * g - 3 - 2 * n) * (2 : ℝ) ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [hpow2]
    field_simp [hfacm, h2m, hfacn]
    have hsign : (-1 : ℝ) ^ n * (2 : ℝ) ^ n * (ε / 8) ^ n = (-ε / 4) ^ n := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    linear_combination (wittenSO3TwistedSymplecticVolumeRat (g - n) : ℝ) * hsign.symm
  · have hlhs : (2 / (2 * Real.pi ^ 2) ^ (g - 1)) *
        (((-(2 * Real.pi ^ 2 * ε) / 4) ^ (g - 1) / ((g - 1).factorial : ℝ)) * (1 / 2 : ℝ)) =
        (-ε / 4) ^ (g - 1) / ((g - 1).factorial : ℝ) := by
      have harg : (-(2 * Real.pi ^ 2 * ε) / 4) ^ (g - 1) =
          (2 * Real.pi ^ 2) ^ (g - 1) * (-ε / 4) ^ (g - 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [harg]
      have hpin : (2 * Real.pi ^ 2) ^ (g - 1) ≠ 0 := pow_ne_zero _ hpi2
      have hfac : ((g - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hpin, hfac]
    rw [hlhs, thaddeusIntersection_top_beta hg]
    push_cast
    have hsub : 3 * g - 3 - 2 * (g - 1) = g - 1 := by omega
    rw [hsub]
    have hfac : ((g - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 : ℝ) ^ (g - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4eq : (4 : ℝ) ^ (g - 1) = (2 : ℝ) ^ (g - 1) * (2 : ℝ) ^ (g - 1) := by
      rw [← mul_pow]; norm_num
    rw [h4eq]
    field_simp [hfac, h2]
    rw [← mul_pow, ← mul_pow]; congr 1; ring

/-- **All-Order Zero-Area Asymptotic Match with the Thaddeus–Witten Generating Polynomial:**
for every `g ≥ 2` and every `M : ℕ`, as `ε → 0⁺`,
`((2 / (2π²)^{g - 1}) e^{-π² ε / 2} Z_g^{odd}(2π² ε) - ∑_{n < g} ...) / ε^M → 0`. -/
theorem tendsto_so3_twisted_thaddeus_asymptotic {g : ℕ} (hg : 2 ≤ g) (M : ℕ) :
    Tendsto (fun ε : ℝ =>
        ((2 / (2 * Real.pi ^ 2) ^ (g - 1)) *
            (Real.exp (-(2 * Real.pi ^ 2 * ε) / 4) * so3TwistedZ g (2 * Real.pi ^ 2 * ε)) -
          ∑ n ∈ Finset.range g,
            (thaddeusIntersection g n : ℝ) *
              (1 / (((3 * g - 3 - 2 * n).factorial : ℝ) * (2 : ℝ) ^ (3 * g - 3 - 2 * n))) *
              ((ε / 8) ^ n / (n.factorial : ℝ))) / ε ^ M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hpi2_pos : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  have hcont_lin : Continuous fun ε : ℝ => 2 * Real.pi ^ 2 * ε := by fun_prop
  have hmap : Tendsto (fun ε : ℝ => 2 * Real.pi ^ 2 * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (hcont_lin.tendsto 0).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => mul_pos hpi2_pos hε)
  have hbase := ((witten_localization_so3_twisted_asymptotic hg M).comp hmap).const_mul
    ((2 / (2 * Real.pi ^ 2) ^ (g - 1)) * (2 * Real.pi ^ 2) ^ M)
  rw [mul_zero] at hbase
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [Function.comp_apply]
  rw [← wittenLocalizationPoly_eq_thaddeus_generating hg ε]
  have hpi2M : (2 * Real.pi ^ 2) ^ M ≠ 0 := pow_ne_zero M hpi2_pos.ne'
  have hεM : ε ^ M ≠ 0 := pow_ne_zero M hε.ne'
  have hmulM : (2 * Real.pi ^ 2 * ε) ^ M = (2 * Real.pi ^ 2) ^ M * ε ^ M := mul_pow _ _ M
  rw [hmulM]
  field_simp [hpi2M, hεM]

/-! #### Exact Integer Intersection Tables at `g = 2, 3, 4` and Geometric `ℳ₂^{odd}` Degree-4 Match -/

/-- Exact genus-2 intersection table on `ℳ₂^{odd}` (`⟨α³⟩ = 4`, `⟨αβ⟩ = -4`, `⟨β²⟩ = 0`),
matching the Narasimhan–Ramanan geometric model `ℳ₂^{odd} = Q₁ ∩ Q₂ ⊂ ℂℙ⁵` of degree `2 * 2 = 4`
(`p₁ = -2 h²`, `β = -h²`) and Fubini–Study volume `4 / 3! = 2 / 3 = 2³ * Vol(ℳ₂^{odd})`. -/
theorem thaddeusIntersection_genus_two :
    thaddeusIntersection 2 0 = 4 ∧
      thaddeusIntersection 2 1 = -4 ∧
      thaddeusIntersection 2 2 = 0 ∧
      (thaddeusIntersection 2 0 : ℝ) / ((3 : ℕ).factorial : ℝ) =
        (2 : ℝ) ^ 3 * wittenSO3TwistedSymplecticVolume 2 := by
  refine ⟨?_, ?_, thaddeusIntersection_eq_zero_of_ge le_rfl, ?_⟩
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_two, Nat.factorial]
  · rw [thaddeusIntersection_top_beta (le_refl 2)]; norm_num [Nat.factorial]
  · have h0 : thaddeusIntersection 2 0 = 4 := by
      unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_two, Nat.factorial]
    rw [h0, wittenSO3TwistedSymplecticVolume_two]; norm_num [Nat.factorial]

/-- Exact genus-3 intersection table on `ℳ₃^{odd}`:
`⟨α⁶⟩ = 224`, `⟨α⁴β⟩ = -64`, `⟨α²β²⟩ = 32`, `⟨β³⟩ = 0`. -/
theorem thaddeusIntersection_genus_three :
    thaddeusIntersection 3 0 = 224 ∧
      thaddeusIntersection 3 1 = -64 ∧
      thaddeusIntersection 3 2 = 32 ∧
      thaddeusIntersection 3 3 = 0 := by
  refine ⟨?_, ?_, ?_, thaddeusIntersection_eq_zero_of_ge le_rfl⟩
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_three, Nat.factorial]
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_two, Nat.factorial]
  · rw [thaddeusIntersection_top_beta (by omega : 2 ≤ 3)]; norm_num [Nat.factorial]

/-- Exact genus-4 intersection table on `ℳ₄^{odd}`:
`⟨α⁹⟩ = 47616`, `⟨α⁷β⟩ = -6272`, `⟨α⁵β²⟩ = 1280`, `⟨α³β³⟩ = -384`, `⟨αβ⁴⟩ = 0`. -/
theorem thaddeusIntersection_genus_four :
    thaddeusIntersection 4 0 = 47616 ∧
      thaddeusIntersection 4 1 = -6272 ∧
      thaddeusIntersection 4 2 = 1280 ∧
      thaddeusIntersection 4 3 = -384 ∧
      thaddeusIntersection 4 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, thaddeusIntersection_eq_zero_of_ge le_rfl⟩
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_four, Nat.factorial]
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_three, Nat.factorial]
  · unfold thaddeusIntersection; norm_num [wittenSO3TwistedSymplecticVolumeRat_two, Nat.factorial]
  · rw [thaddeusIntersection_top_beta (by omega : 2 ≤ 4)]; norm_num [Nat.factorial]

/-! ### 3. All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`) Twisted `PSU(N)` Zero-Area Moduli-Space Zeta Limits -/

/-- Twisted `PSU(N) = SU(N)/ℤ_N` zero-area Witten zeta function in Stiefel–Whitney sector
`w₂ ∈ ZMod N`: `ζ_{PSU(N)}(2g - 2; w₂) = ∑' lam, exp(2πi w₂ |lam| / N) / d_lam^{2g - 2}`. -/
def wittenZetaPSUN (N g : ℕ) (w₂ : ZMod N) : ℂ :=
  ∑' lam : SUNDomPart N,
    psuNTwistPhase N w₂ lam.val * ((1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) : ℝ) : ℂ)

/-- Discrete `θ`-angle `PSU(N)` zero-area Witten zeta function (`θ ∈ ZMod N`):
`ζ_{PSU(N), θ}(2g - 2) = (1 / N) ∑_{w₂ ∈ ZMod N} exp(-2πi w₂ θ / N) ζ_{PSU(N)}(2g - 2; w₂)`. -/
def wittenZetaPSUNTheta (N g : ℕ) [NeZero N] (θ : ZMod N) : ℂ :=
  (1 / (N : ℂ)) * ∑ w₂ : ZMod N,
    Complex.exp (-2 * Real.pi * Complex.I * ((w₂.val * θ.val : ℕ) : ℂ) / (N : ℂ)) *
      wittenZetaPSUN N g w₂

private lemma norm_psuNTwistPhase (N : ℕ) (w₂ : ZMod N) (lam : Fin N → ℕ) :
    ‖psuNTwistPhase N w₂ lam‖ = 1 := by
  unfold psuNTwistPhase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((w₂.val * (nAlity N lam).val : ℕ) : ℂ) / (N : ℂ) =
      (((2 * Real.pi * ((w₂.val * (nAlity N lam).val : ℕ) : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Unconditional absolute summability of the twisted `PSU(N)` zero-area Witten zeta series
for every `N ≥ 2`, `g ≥ 2`, and `w₂ ∈ ZMod N`. -/
theorem summable_wittenZetaPSUN {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) (w₂ : ZMod N) :
    Summable (fun lam : SUNDomPart N =>
      psuNTwistPhase N w₂ lam.val * ((1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) : ℝ) : ℂ)) :=
  Summable.of_norm_bounded (summable_wittenZetaSUN hN hg) fun lam => by
    rw [norm_mul, norm_psuNTwistPhase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos lam.antitone).le _))]

/-- **All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`), All-`w₂` Twisted `PSU(N)` Zero-Area Limit:**
`psuNMigdalWittenZ N g A w₂ → wittenZetaPSUN N g w₂` as `A → 0⁺`. -/
theorem tendsto_psuNMigdalWittenZ_zero_area {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) (w₂ : ZMod N) :
    Tendsto (fun A : ℝ => psuNMigdalWittenZ N g A w₂)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaPSUN N g w₂)) := by
  have hzpow (lam : SUNDomPart N) :
      (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) =
        1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) := by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  refine tendsto_tsum_of_dominated_convergence (summable_wittenZetaSUN hN hg) (fun lam => ?_) ?_
  · have hcont : Continuous (fun A : ℝ =>
        psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g A lam.val : ℂ)) := by
      unfold suNMigdalWittenTerm; fun_prop
    rw [← show psuNTwistPhase N w₂ lam.val * (suNMigdalWittenTerm N g 0 lam.val : ℂ) =
        psuNTwistPhase N w₂ lam.val * ((1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) : ℝ) : ℂ) by
      simp [suNMigdalWittenTerm, hzpow lam]]
    exact hcont.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A) lam
    rw [norm_mul, norm_psuNTwistPhase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (suNMigdalWittenTerm_nonneg g A lam.antitone)]
    unfold suNMigdalWittenTerm
    rw [hzpow lam]
    exact mul_le_of_le_one_right
      (one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos lam.antitone).le _))
      (Real.exp_le_one_iff.mpr (by nlinarith [suNCasimir_nonneg hN lam]))

/-- **All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`), All-`θ` Discrete-`θ` `PSU(N)` Zero-Area Limit:**
`psuNThetaPartitionZ N g A θ → wittenZetaPSUNTheta N g θ` as `A → 0⁺`. -/
theorem tendsto_psuNThetaPartitionZ_zero_area {N g : ℕ} [NeZero N] (hN : 2 ≤ N) (hg : 2 ≤ g)
    (θ : ZMod N) :
    Tendsto (fun A : ℝ => psuNThetaPartitionZ N g A θ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaPSUNTheta N g θ)) := by
  unfold psuNThetaPartitionZ wittenZetaPSUNTheta
  exact (tendsto_finsetSum Finset.univ fun w₂ _ =>
    (tendsto_psuNMigdalWittenZ_zero_area hN hg w₂).const_mul _).const_mul _

/-- Exact `N = 2, w₂ = 1` specialization: `wittenZetaPSUN 2 g 1 = wittenSO3TwistedModuliZeta g`. -/
theorem wittenZetaPSUN_two_one {g : ℕ} (hg : 2 ≤ g) :
    wittenZetaPSUN 2 g 1 = (wittenSO3TwistedModuliZeta g : ℂ) := by
  have h1 := (Complex.continuous_re.tendsto (wittenZetaPSUN 2 g 1)).comp
    (tendsto_psuNMigdalWittenZ_zero_area (le_refl 2) hg 1)
  have h2 := tendsto_so3_twisted_zero_area hg
  rw [← wittenSO3TwistedModuliZeta_eq hg] at h2
  have hre : (wittenZetaPSUN 2 g 1).re = wittenSO3TwistedModuliZeta g :=
    tendsto_nhds_unique h1 h2
  have him : (wittenZetaPSUN 2 g 1).im = 0 := by
    have heq : wittenZetaPSUN 2 g 1 =
        (((∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ (2 * g - 2)) : ℝ) : ℂ) := by
      unfold wittenZetaPSUN
      rw [← su2DomPartEquiv.tsum_eq, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      have hphase : psuNTwistPhase 2 1 (su2DomPartEquiv n).val = (-1 : ℂ) ^ n := by
        unfold psuNTwistPhase nAlity
        have hsum : (∑ i : Fin 2, (su2DomPartEquiv n).val i) = n := by simp [Fin.sum_univ_two]
        rw [hsum, ZMod.val_one, one_mul, ZMod.val_natCast]
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hmod : (k + k) % 2 = 0 := by omega
          rw [hmod]; simp [show (-1 : ℂ) ^ (k + k) = 1 by rw [← two_mul, pow_mul]; norm_num]
        · have hmod : (2 * k + 1) % 2 = 1 := by omega
          rw [hmod, Nat.cast_one, mul_one, Nat.cast_ofNat,
            show 2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
            Complex.exp_pi_mul_I]
          simp [pow_add, pow_mul]
      rw [hphase, show (su2DomPartEquiv n).val = ![n, 0] from rfl, suNWeylDimReal_two]; push_cast; ring
    rw [heq, Complex.ofReal_im]
  exact Complex.ext hre (by simpa using him)

/-- Exact zero-area `N = 2, w₂ = 0` specialization: `wittenZetaPSUN 2 g 0 = wittenModuliVolume g`. -/
theorem wittenZetaPSUN_two_zero (g : ℕ) :
    wittenZetaPSUN 2 g 0 = (wittenModuliVolume g : ℂ) := by
  unfold wittenZetaPSUN psuNTwistPhase
  simp only [ZMod.val_zero, zero_mul, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
  rw [← Complex.ofReal_tsum]
  exact congrArg ((↑) : ℝ → ℂ) (wittenZetaSUN_two_eq g)

/-! ### 4. Master Summary Theorem -/

/-- Master summary theorem for general-genus `ℳ_g^{odd}` Zagier–Witten Bernoulli volumes,
Thaddeus–Witten intersection numbers and generating-function identity, and all-`N` twisted
`PSU(N)` zero-area limits. -/
theorem yang_mills_2d_moduli_odd_volumes_master :
    (∀ g : ℕ, 2 ≤ g →
      wittenSO3TwistedSymplecticVolume g =
        ((2 : ℝ) ^ (2 * g - 3) - 1) * |(bernoulli (2 * g - 2) : ℝ)| /
          ((2 : ℝ) ^ (g - 2) * ((2 * g - 2).factorial : ℝ))) ∧
    (wittenSO3TwistedSymplecticVolume 2 = 1 / 12 ∧
      wittenSO3TwistedSymplecticVolume 3 = 7 / 1440 ∧
      wittenSO3TwistedSymplecticVolume 4 = 31 / 120960 ∧
      wittenSO3TwistedSymplecticVolume 5 = 127 / 9676800) ∧
    (∀ (g : ℕ) (ε : ℝ), 2 ≤ g →
      (2 / (2 * Real.pi ^ 2) ^ (g - 1)) * wittenLocalizationPoly g (2 * Real.pi ^ 2 * ε) =
        ∑ n ∈ Finset.range g,
          (thaddeusIntersection g n : ℝ) *
            (1 / (((3 * g - 3 - 2 * n).factorial : ℝ) * (2 : ℝ) ^ (3 * g - 3 - 2 * n))) *
            ((ε / 8) ^ n / (n.factorial : ℝ))) ∧
    (thaddeusIntersection 2 0 = 4 ∧ thaddeusIntersection 2 1 = -4 ∧
      thaddeusIntersection 3 0 = 224 ∧ thaddeusIntersection 3 1 = -64 ∧ thaddeusIntersection 3 2 = 32 ∧
      thaddeusIntersection 4 0 = 47616 ∧ thaddeusIntersection 4 1 = -6272 ∧
      thaddeusIntersection 4 2 = 1280 ∧ thaddeusIntersection 4 3 = -384) ∧
    (∀ (N g : ℕ) [NeZero N], 2 ≤ N → 2 ≤ g → ∀ w₂ θ : ZMod N,
      Tendsto (fun A : ℝ => psuNMigdalWittenZ N g A w₂)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaPSUN N g w₂)) ∧
      Tendsto (fun A : ℝ => psuNThetaPartitionZ N g A θ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaPSUNTheta N g θ))) :=
  ⟨fun _ hg => wittenSO3TwistedSymplecticVolume_eq_abs_bernoulli hg,
   ⟨wittenSO3TwistedSymplecticVolume_two, wittenSO3TwistedSymplecticVolume_three,
    wittenSO3TwistedSymplecticVolume_four, wittenSO3TwistedSymplecticVolume_five⟩,
   fun _ ε hg => wittenLocalizationPoly_eq_thaddeus_generating hg ε,
   ⟨thaddeusIntersection_genus_two.1, thaddeusIntersection_genus_two.2.1,
    thaddeusIntersection_genus_three.1, thaddeusIntersection_genus_three.2.1,
    thaddeusIntersection_genus_three.2.2.1,
    thaddeusIntersection_genus_four.1, thaddeusIntersection_genus_four.2.1,
    thaddeusIntersection_genus_four.2.2.1, thaddeusIntersection_genus_four.2.2.2.1⟩,
   fun _ _ _ hN hg w₂ θ =>
     ⟨tendsto_psuNMigdalWittenZ_zero_area hN hg w₂,
      tendsto_psuNThetaPartitionZ_zero_area hN hg θ⟩⟩

end
end SymmetryPhysics.YangMills2D.ModuliOddVolumes
