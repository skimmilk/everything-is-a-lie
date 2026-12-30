/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSWeakNonGaussBase
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.UniformMoments
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.UnconditionalWeakCouplingNonGaussian

/-!
# Interacting 2-Point Strip Bound for Connected 4-Point Non-Gaussianity

Provides the volume-uniform interacting 2-point estimates needed to lift Euclidean connected
4-point negativity (`u₄^{HD, ∞}(h, h, h, h) < 0`) to Minkowski connected 4-point non-Gaussianity
(`W₄^c ≠ 0`):

1. `testFnSum`: finite sums of `TestFnR2` elements with `rfl` pointwise evaluation.
2. **Tiny-Cube 2-Point Bound (`phi4R2HDSchwinger2_tinyCubeBump_le`):**
   using `torus_moment_phi_cube_le` and `dirHDSchwinger_le_torusSchwinger`, establishes
   `S₂(b_ε, b_ε) ≤ momentConst1 m lam * ε^(23/6)` for the height-`O(1)` bump `b_ε` of side `ε`.
3. **Thin-Strip 2-Point Bound (`phi4R2HDSchwinger2_strip_le`):**
   covering a strip of time-width `2 δ` and spatial length `2 R` by `O(R / δ)` translates of `b_ε`
   yields `S₂(f, f) ≤ C_strip * δ^(11/6)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSNonGaussBridge

variable {m : ℝ} (hm : 0 < m)

/-! ### 1. Finite Sums in `TestFnR2` and Basic `phi4R2HDSchwinger` Bilinearity Helpers -/

/-- Pointwise finite sum of compactly supported smooth test functions on `ℝ²`. -/
def testFnSum {ι : Type*} (s : Finset ι) (f : ι → TestFnR2) : TestFnR2 where
  toFun x := ∑ i ∈ s, (f i).toFun x
  contDiff := ContDiff.sum fun i _ => (f i).contDiff
  hasCompactSupport := by
    have h : HasCompactSupport (∑ i ∈ s, fun x => (f i).toFun x) :=
      HasCompactSupport.finset_sum fun i _ => (f i).hasCompactSupport
    convert h using 1; ext x; simp

lemma testFnSum_toFun {ι : Type*} (s : Finset ι) (f : ι → TestFnR2) (x : ℝ × ℝ) :
    (testFnSum s f).toFun x = ∑ i ∈ s, (f i).toFun x := rfl

lemma testFnSum_empty {ι : Type*} (f : ι → TestFnR2) : testFnSum ∅ f = 0 := by
  ext x; simp [testFnSum_toFun]

lemma testFnSum_insert {ι : Type*} {a : ι} {s : Finset ι} (ha : a ∉ s) (f : ι → TestFnR2) :
    testFnSum (insert a s) f = f a + testFnSum s f := by
  ext x; simp [testFnSum_toFun, Finset.sum_insert ha]

private lemma phi4R2HDSchwinger_mono_test {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (f₁ f₂ : Fin n → TestFnR2) (h1_nn : ∀ j x, 0 ≤ (f₁ j).toFun x)
    (hle : ∀ j x, (f₁ j).toFun x ≤ (f₂ j).toFun x) :
    phi4R2HDSchwinger m hm lam hlam.le n f₁ ≤ phi4R2HDSchwinger m hm lam hlam.le n f₂ := by
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
    ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof := isCofinal_dirSquare_seq 0 (0, 0)
  refine le_of_tendsto_of_tendsto (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof n f₁)
    (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof n f₂) (Eventually.of_forall fun j => ?_)
  have hL : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  dsimp only
  rw [dirHDSchwingerSet_dirSquare m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL,
      dirHDSchwingerSet_dirSquare m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL]
  exact dirHDSchwinger_mono_test hm hlam hL f₁ f₂ h1_nn hle

lemma phi4R2HDSchwinger2_self_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (f : TestFnR2) :
    0 ≤ phi4R2HDSchwinger m hm lam hlam 2 ![f, f] := by
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
    ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof := isCofinal_dirSquare_seq 0 (0, 0)
  refine ge_of_tendsto (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq hcof 2 ![f, f])
    (Eventually.of_forall fun j => ?_)
  have hL : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) hL]
  unfold dirHDSchwinger
  refine integral_nonneg fun ω => ?_
  rw [Fin.prod_univ_two]; exact mul_self_nonneg _

lemma phi4R2HDSchwinger2_symm {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f, g] = phi4R2HDSchwinger m hm lam hlam 2 ![g, f] := by
  rw [← phi4R2HDSchwinger_perm hm hlam (Equiv.swap (0 : Fin 2) 1) ![f, g]]
  congr 1; funext i; fin_cases i <;> rfl

lemma phi4R2HDSchwinger2_add_left {lam : ℝ} (hlam : 0 ≤ lam) (f₁ f₂ g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f₁ + f₂, g] =
      phi4R2HDSchwinger m hm lam hlam 2 ![f₁, g] + phi4R2HDSchwinger m hm lam hlam 2 ![f₂, g] := by
  have hsub := phi4R2HDSchwinger_update_sub hm hlam ![f₁, g] 0 (f₁ + f₂) f₂
  have huv : f₁ + f₂ - f₂ = f₁ := by ext x; simp
  have hu : ∀ x : TestFnR2, Function.update ![f₁, g] 0 x = ![x, g] := fun x =>
    funext fun i => by fin_cases i <;> rfl
  rw [huv, hu, hu, hu] at hsub; linarith

lemma phi4R2HDSchwinger2_add_right {lam : ℝ} (hlam : 0 ≤ lam) (f g₁ g₂ : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f, g₁ + g₂] =
      phi4R2HDSchwinger m hm lam hlam 2 ![f, g₁] + phi4R2HDSchwinger m hm lam hlam 2 ![f, g₂] := by
  rw [phi4R2HDSchwinger2_symm hm hlam, phi4R2HDSchwinger2_add_left hm hlam,
      phi4R2HDSchwinger2_symm hm hlam g₁ f, phi4R2HDSchwinger2_symm hm hlam g₂ f]

lemma phi4R2HDSchwinger2_smul_left {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) (f g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![c • f, g] =
      c * phi4R2HDSchwinger m hm lam hlam 2 ![f, g] := by
  have h := phi4R2HDSchwinger_update_smul hm hlam ![f, g] 0 c f
  have hu : ∀ x : TestFnR2, Function.update ![f, g] 0 x = ![x, g] := fun x =>
    funext fun i => by fin_cases i <;> rfl
  rwa [hu, hu] at h

lemma phi4R2HDSchwinger2_smul_right {lam : ℝ} (hlam : 0 ≤ lam) (c : ℝ) (f g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f, c • g] =
      c * phi4R2HDSchwinger m hm lam hlam 2 ![f, g] := by
  rw [phi4R2HDSchwinger2_symm hm hlam, phi4R2HDSchwinger2_smul_left hm hlam, phi4R2HDSchwinger2_symm hm hlam]

lemma phi4R2HDSchwinger2_sum_left {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type*} (s : Finset ι)
    (f : ι → TestFnR2) (g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![testFnSum s f, g] =
      ∑ i ∈ s, phi4R2HDSchwinger m hm lam hlam 2 ![f i, g] := by
  induction s using Finset.induction_on with
  | empty =>
    rw [testFnSum_empty, Finset.sum_empty]
    have h0 := phi4R2HDSchwinger2_smul_left hm hlam 0 g g
    have hz : (0 : ℝ) • g = 0 := by ext x; change 0 * g.toFun x = 0; ring
    rw [hz, zero_mul] at h0; exact h0
  | @insert a s ha ih =>
    rw [testFnSum_insert ha, Finset.sum_insert ha, phi4R2HDSchwinger2_add_left hm hlam, ih]

lemma phi4R2HDSchwinger2_sum_right {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type*} (s : Finset ι)
    (f : TestFnR2) (g : ι → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f, testFnSum s g] =
      ∑ i ∈ s, phi4R2HDSchwinger m hm lam hlam 2 ![f, g i] := by
  rw [phi4R2HDSchwinger2_symm hm hlam, phi4R2HDSchwinger2_sum_left hm hlam]
  exact Finset.sum_congr rfl fun i _ => phi4R2HDSchwinger2_symm hm hlam _ _

lemma phi4R2HDSchwinger2_le_avg {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 2 ![f, g] ≤
      (phi4R2HDSchwinger m hm lam hlam 2 ![f, f] + phi4R2HDSchwinger m hm lam hlam 2 ![g, g]) / 2 := by
  have hnn := phi4R2HDSchwinger2_self_nonneg hm hlam (f + (-1 : ℝ) • g)
  rw [phi4R2HDSchwinger2_add_left hm hlam, phi4R2HDSchwinger2_add_right hm hlam,
      phi4R2HDSchwinger2_add_right hm hlam, phi4R2HDSchwinger2_smul_left hm hlam,
      phi4R2HDSchwinger2_smul_right hm hlam, phi4R2HDSchwinger2_smul_left hm hlam,
      phi4R2HDSchwinger2_smul_right hm hlam, phi4R2HDSchwinger2_symm hm hlam g f] at hnn
  linarith

lemma phi4R2HDSchwinger2_sq_le_mul {lam : ℝ} (hlam : 0 ≤ lam) (f g : TestFnR2) :
    (phi4R2HDSchwinger m hm lam hlam 2 ![f, g]) ^ 2 ≤
      phi4R2HDSchwinger m hm lam hlam 2 ![f, f] * phi4R2HDSchwinger m hm lam hlam 2 ![g, g] := by
  let a := phi4R2HDSchwinger m hm lam hlam 2 ![f, f]
  let b := phi4R2HDSchwinger m hm lam hlam 2 ![f, g]
  let c := phi4R2HDSchwinger m hm lam hlam 2 ![g, g]
  change b ^ 2 ≤ a * c
  have hquad (t : ℝ) : 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    have hnn := phi4R2HDSchwinger2_self_nonneg hm hlam (t • f + g)
    rw [phi4R2HDSchwinger2_add_left hm hlam, phi4R2HDSchwinger2_add_right hm hlam,
        phi4R2HDSchwinger2_add_right hm hlam, phi4R2HDSchwinger2_smul_left hm hlam,
        phi4R2HDSchwinger2_smul_right hm hlam, phi4R2HDSchwinger2_smul_left hm hlam,
        phi4R2HDSchwinger2_smul_right hm hlam, phi4R2HDSchwinger2_symm hm hlam g f] at hnn
    dsimp only [a, b, c]; linarith
  have ha : 0 ≤ a := phi4R2HDSchwinger2_self_nonneg hm hlam f
  rcases eq_or_lt_of_le ha with ha0 | ha_pos
  · by_contra hlt; push Not at hlt
    rw [← ha0, zero_mul] at hlt
    have hb0 : b ≠ 0 := fun hb => by rw [hb] at hlt; norm_num at hlt
    have hq := hquad (-(c + 1) / (2 * b))
    rw [← ha0, zero_mul, zero_add, show 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) by field_simp [hb0]] at hq
    linarith
  · have hq := hquad (-b / a)
    have hmul := mul_nonneg hq ha
    have hid : (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c) * a = a * c - b ^ 2 := by
      field_simp [ha_pos.ne']; ring
    rw [hid] at hmul; linarith

/-! ### 2. Tiny-Cube and Thin-Strip 2-Point Bounds -/

/-- Height-`O(1)` smooth nonnegative bump `(ε^6) • (scaledBumpR2 ε)^3` centered at `(1/2, 1/2)`. -/
def tinyCubeBump (ε : ℝ) (hε : 0 < ε) : TestFnR2 :=
  (ε ^ 6) • (scaledBumpR2 ε hε * scaledBumpR2 ε hε * scaledBumpR2 ε hε)

lemma tinyCubeBump_toFun {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) :
    (tinyCubeBump ε hε).toFun x = (unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε)) ^ 3 := by
  change ε ^ 6 * (((ε ^ 2)⁻¹ * unitBumpR2.toFun _) * ((ε ^ 2)⁻¹ * unitBumpR2.toFun _) *
    ((ε ^ 2)⁻¹ * unitBumpR2.toFun _)) = _
  field_simp [hε.ne']

lemma tinyCubeBump_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ) : 0 ≤ (tinyCubeBump ε hε).toFun x := by
  rw [tinyCubeBump_toFun]; exact pow_nonneg (unitBumpR2_nonneg _) 3

lemma tinyCubeBump_supportedIn {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (tinyCubeBump ε hε).SupportedIn 2 := fun x hx => by
  have hout : x ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Icc (1 / 4 : ℝ) (3 / 4) := fun hm => by
    simp only [Set.mem_prod, Set.mem_Icc] at hm
    simp only [Nat.cast_ofNat] at hx
    rcases hx with h | h | h | h <;> linarith [hm.1.1, hm.1.2, hm.2.1, hm.2.2]
  change ε ^ 6 * (((scaledBumpR2 ε hε).toFun x * (scaledBumpR2 ε hε).toFun x) * (scaledBumpR2 ε hε).toFun x) = 0
  rw [scaledBumpR2_eq_zero_outside hε hε1 hout]; ring

lemma tinyCubeBump_lower_on_box :
    ∃ r₀ c₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < c₀ ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (x : ℝ × ℝ), |x.1 - 1 / 2| ≤ r₀ * ε → |x.2 - 1 / 2| ≤ r₀ * ε →
        c₀ ≤ (tinyCubeBump ε hε).toFun x := by
  have hpos := unitBumpR2_zero_pos
  obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp unitBumpR2.continuous.continuousAt
    (unitBumpR2.toFun (0, 0) / 2) (half_pos hpos)
  let r₀ : ℝ := min (r / 2) (1 / 4)
  have hr₀ : 0 < r₀ := lt_min (half_pos hr) (by norm_num)
  refine ⟨r₀, (unitBumpR2.toFun (0, 0) / 2) ^ 3, hr₀, min_le_right _ _, pow_pos (half_pos hpos) 3, ?_⟩
  intro ε hε x hx1 hx2
  rw [tinyCubeBump_toFun]
  have hdist : dist (((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) : ℝ × ℝ) (0, 0) < r := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε, div_lt_iff₀ hε]
      exact hx1.trans_lt (mul_lt_mul_of_pos_right ((min_le_left _ _).trans_lt (half_lt_self hr)) hε)
    · rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hε, div_lt_iff₀ hε]
      exact hx2.trans_lt (mul_lt_mul_of_pos_right ((min_le_left _ _).trans_lt (half_lt_self hr)) hε)
  have hnear := hball hdist
  rw [Real.dist_eq] at hnear
  have hge : unitBumpR2.toFun (0, 0) / 2 ≤ unitBumpR2.toFun ((x.1 - 1 / 2) / ε, (x.2 - 1 / 2) / ε) := by
    linarith [(abs_lt.mp hnear).1]
  exact pow_le_pow_left₀ (half_pos hpos).le hge 3

/-- Volume-uniform interacting 2-point bound `S₂(b_ε, b_ε) ≤ momentConst1 m lam * ε^(23/6)` for all
`m > 0`, `lam > 0`, and `ε ∈ (0, 1]`. -/
theorem phi4R2HDSchwinger2_tinyCubeBump_le {lam : ℝ} (hlam : 0 < lam) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] ≤
      momentConst1 m lam * ε ^ ((23 : ℝ) / 6) := by
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j =>
    ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof := isCofinal_dirSquare_seq 0 (0, 0)
  have hlim := phi4R2HDSchwinger_tendsto_of_cofinal hm hlam.le hsq hcof 2
    ![tinyCubeBump ε hε, tinyCubeBump ε hε]
  refine le_of_tendsto hlim (Eventually.of_forall fun j => ?_)
  have hL : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [dirHDSchwingerSet_dirSquare m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL]
  let k : ℕ := max 3 (max 10 (2 * (j + 2)))
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk1 : 4 * 2 + 2 ≤ 2 ^ k := (le_trans (le_max_left 10 _) (le_max_right 3 _)).trans Nat.lt_two_pow_self.le
  have hLk : (j : ℝ) + 1 < ((2 ^ k : ℕ) : ℝ) / 2 := by
    have h2j : 2 * (j + 2) ≤ 2 ^ k := (le_trans (le_max_right 10 _) (le_max_right 3 _)).trans Nat.lt_two_pow_self.le
    have h2jr : (2 * (j + 2) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2j
    linarith
  have hle_t := dirHDSchwinger_le_torusSchwinger hm hlam hL hk1 hLk
    ![tinyCubeBump ε hε, tinyCubeBump ε hε]
    (fun i x => by fin_cases i <;> exact tinyCubeBump_nonneg hε x)
    (fun i => by fin_cases i <;> exact tinyCubeBump_supportedIn hε hε1)
  let g := scaledBumpR2 ε hε
  have hae : phiTorusFn k hm (tinyCubeBump ε hε) =ᵐ[torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le]
      fun ω => ε ^ 6 * phiTorusFn k hm (g * g * g) ω :=
    ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le (phiTorusFn_smul_ae k hm (ε ^ 6) (g * g * g))
  have htor_eq : torusSchwinger k hm hlam 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] =
      ε ^ 12 * ∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le := by
    unfold torusSchwinger
    rw [← integral_const_mul]
    refine integral_congr_ae (hae.mono fun ω hω => ?_)
    dsimp only
    rw [Fin.prod_univ_two]
    change phiTorusFn k hm (tinyCubeBump ε hε) ω * phiTorusFn k hm (tinyCubeBump ε hε) ω = _
    rw [hω]; ring
  have hmom := torus_moment_phi_cube_le hk3 hm hlam hε hε1
  calc dirHDSchwinger m hm lam hlam.le 0 (0, 0) ((j : ℝ) + 1) hL 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε]
      ≤ torusSchwinger k hm hlam 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := hle_t
    _ = ε ^ 12 * ∫ ω, (phiTorusFn k hm (g * g * g) ω) ^ 2 ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le := htor_eq
    _ ≤ ε ^ 12 * (momentConst1 m lam * ε ^ (-(8 : ℝ) - 1 / 6)) :=
        mul_le_mul_of_nonneg_left hmom (pow_nonneg hε.le 12)
    _ = momentConst1 m lam * ε ^ ((23 : ℝ) / 6) := by
        rw [show ε ^ 12 * (momentConst1 m lam * ε ^ (-(8 : ℝ) - 1 / 6)) =
          momentConst1 m lam * (ε ^ ((12 : ℕ) : ℝ) * ε ^ (-(8 : ℝ) - 1 / 6)) by rw [Real.rpow_natCast]; ring,
          ← Real.rpow_add hε]
        norm_num

/-- Thin-strip interacting 2-point bound: for any `m > 0, lam > 0, R ≥ 1`, any nonnegative `f ≤ 1`
supported in `[t₀ - δ, t₀ + δ] × [-R, R]` (`0 < δ ≤ δ₀`) satisfies `S₂(f, f) ≤ C_strip * δ^(11/6)`. -/
theorem phi4R2HDSchwinger2_strip_le {lam : ℝ} (hlam : 0 < lam) {rad : ℕ} (hrad : 1 ≤ rad) :
    ∃ C_strip δ₀ : ℝ, 0 < C_strip ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ (t₀ : ℝ) (f : TestFnR2),
        (∀ x, 0 ≤ f.toFun x) → (∀ x, f.toFun x ≤ 1) →
        (∀ x, (δ ≤ |x.1 - t₀| ∨ (rad : ℝ) ≤ |x.2|) → f.toFun x = 0) →
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f, f] ≤ C_strip * δ ^ ((11 : ℝ) / 6) := by
  obtain ⟨r₀, c₀, hr₀, hr₀_le, hc₀, hbox⟩ := tinyCubeBump_lower_on_box
  let C_strip : ℝ := max 1 (c₀⁻¹ ^ 2 * (4 * (rad : ℝ)) ^ 2 * (momentConst1 m lam * (r₀⁻¹) ^ ((23 : ℝ) / 6)))
  refine ⟨C_strip, r₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hr₀, hr₀_le.trans (by norm_num), ?_⟩
  intro δ hδ hδ_le t₀ f hf_nn hf_le hf_supp
  let ε : ℝ := δ / r₀
  have hε : 0 < ε := div_pos hδ hr₀
  have hε1 : ε ≤ 1 := (div_le_one hr₀).mpr hδ_le
  let K : ℕ := Nat.ceil (2 * (rad : ℝ) / δ) + 1
  have hK_le : (K : ℝ) ≤ 4 * (rad : ℝ) / δ := by
    have hrad1 : (1 : ℝ) ≤ (rad : ℝ) := by exact_mod_cast hrad
    have h1 : (Nat.ceil (2 * (rad : ℝ) / δ) : ℝ) < 2 * (rad : ℝ) / δ + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : (2 : ℝ) ≤ 2 * (rad : ℝ) / δ := by
      rw [le_div_iff₀ hδ]; linarith [hδ_le.trans hr₀_le]
    have h4 : 4 * (rad : ℝ) / δ = 2 * (rad : ℝ) / δ + 2 * (rad : ℝ) / δ := by ring
    dsimp only [K]; push_cast; linarith
  let b (j : Fin K) : TestFnR2 :=
    (tinyCubeBump ε hε).translate (t₀ - 1 / 2, -(rad : ℝ) + (j : ℝ) * δ - 1 / 2)
  let B : TestFnR2 := c₀⁻¹ • testFnSum Finset.univ b
  have hf_le_B (x : ℝ × ℝ) : f.toFun x ≤ B.toFun x := by
    by_cases hx : |x.1 - t₀| < δ ∧ |x.2| < (rad : ℝ)
    · let idx : ℕ := Nat.floor ((x.2 + (rad : ℝ)) / δ)
      have hnonneg : 0 ≤ (x.2 + (rad : ℝ)) / δ := div_nonneg (by linarith [(abs_lt.mp hx.2).1]) hδ.le
      have hlt_K : idx < K := by
        have hfl : (idx : ℝ) ≤ (x.2 + (rad : ℝ)) / δ := Nat.floor_le hnonneg
        have hlt2 : (x.2 + (rad : ℝ)) / δ < 2 * (rad : ℝ) / δ :=
          div_lt_div_of_pos_right (by linarith [(abs_lt.mp hx.2).2]) hδ
        have hceil : 2 * (rad : ℝ) / δ ≤ (Nat.ceil (2 * (rad : ℝ) / δ) : ℝ) := Nat.le_ceil _
        have hnat : (idx : ℝ) < (K : ℝ) := by dsimp only [K]; push_cast; linarith
        exact_mod_cast hnat
      let j₀ : Fin K := ⟨idx, hlt_K⟩
      have hge_j₀ : c₀ ≤ (b j₀).toFun x := by
        dsimp only [b]; rw [TestFnR2.translate_toFun]
        refine hbox hε _ ?_ ?_
        · rw [show x.1 - (t₀ - 1 / 2) - 1 / 2 = x.1 - t₀ by ring, show r₀ * ε = δ by dsimp only [ε]; field_simp [hr₀.ne']]
          exact hx.1.le
        · rw [show x.2 - (-(rad : ℝ) + (j₀ : ℝ) * δ - 1 / 2) - 1 / 2 = x.2 + (rad : ℝ) - (idx : ℝ) * δ by
                dsimp only [j₀]; ring,
              show r₀ * ε = δ by dsimp only [ε]; field_simp [hr₀.ne']]
          have hlo : (idx : ℝ) * δ ≤ x.2 + (rad : ℝ) := (le_div_iff₀ hδ).mp (Nat.floor_le hnonneg)
          have hhi : x.2 + (rad : ℝ) < ((idx : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum_ge : c₀ ≤ (testFnSum Finset.univ b).toFun x := by
        rw [testFnSum_toFun]
        exact hge_j₀.trans (Finset.single_le_sum (f := fun j => (b j).toFun x) (fun j _ => by
          dsimp only [b]; rw [TestFnR2.translate_toFun]; exact tinyCubeBump_nonneg hε _) (Finset.mem_univ j₀))
      calc f.toFun x ≤ 1 := hf_le x
        _ = c₀⁻¹ * c₀ := (inv_mul_cancel₀ hc₀.ne').symm
        _ ≤ c₀⁻¹ * (testFnSum Finset.univ b).toFun x := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hc₀.le)
        _ = B.toFun x := rfl
    · have h0 : f.toFun x = 0 := hf_supp x (by
        by_contra hnot; push Not at hnot; exact hx hnot)
      rw [h0]
      have hsum_nn : 0 ≤ (testFnSum Finset.univ b).toFun x := by
        rw [testFnSum_toFun]
        exact Finset.sum_nonneg fun j _ => by
          dsimp only [b]; rw [TestFnR2.translate_toFun]; exact tinyCubeBump_nonneg hε _
      exact mul_nonneg (inv_nonneg.mpr hc₀.le) hsum_nn
  have hmono : phi4R2HDSchwinger m hm lam hlam.le 2 ![f, f] ≤
      phi4R2HDSchwinger m hm lam hlam.le 2 ![B, B] :=
    phi4R2HDSchwinger_mono_test hm hlam ![f, f] ![B, B] (fun i x => by fin_cases i <;> exact hf_nn x)
      (fun i x => by fin_cases i <;> exact hf_le_B x)
  have hS_b (j : Fin K) : phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, b j] =
      phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := by
    have heq : ![b j, b j] = fun i : Fin 2 =>
        (![tinyCubeBump ε hε, tinyCubeBump ε hε] i).translate (t₀ - 1 / 2, -(rad : ℝ) + (j : ℝ) * δ - 1 / 2) := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact phi4R2HDSchwinger_translate hm hlam.le _ 2 _
  have hB_le : phi4R2HDSchwinger m hm lam hlam.le 2 ![B, B] ≤
      c₀⁻¹ ^ 2 * (K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := by
    dsimp only [B]
    rw [phi4R2HDSchwinger2_smul_left hm hlam.le, phi4R2HDSchwinger2_smul_right hm hlam.le,
        phi4R2HDSchwinger2_sum_left hm hlam.le]
    have hsum_le : (∑ j : Fin K, phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, testFnSum Finset.univ b]) ≤
        (K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := by
      calc (∑ j : Fin K, phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, testFnSum Finset.univ b])
          = ∑ j : Fin K, ∑ l : Fin K, phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, b l] :=
            Finset.sum_congr rfl fun j _ => phi4R2HDSchwinger2_sum_right hm hlam.le _ _ _
        _ ≤ ∑ j : Fin K, ∑ l : Fin K,
            phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => by
              have havg := phi4R2HDSchwinger2_le_avg hm hlam.le (b j) (b l)
              rw [hS_b j, hS_b l] at havg; linarith
        _ = (K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    calc c₀⁻¹ * (c₀⁻¹ * ∑ j : Fin K, phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, testFnSum Finset.univ b])
        = c₀⁻¹ ^ 2 * ∑ j : Fin K, phi4R2HDSchwinger m hm lam hlam.le 2 ![b j, testFnSum Finset.univ b] := by ring
      _ ≤ c₀⁻¹ ^ 2 * ((K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε]) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = c₀⁻¹ ^ 2 * (K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := by ring
  have htiny := phi4R2HDSchwinger2_tinyCubeBump_le hm hlam hε hε1
  have hK2 : (K : ℝ) ^ 2 ≤ (4 * (rad : ℝ)) ^ 2 * δ ^ (-(2 : ℝ)) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg K) hK_le 2
    rw [div_pow, div_eq_mul_inv, show (δ ^ 2)⁻¹ = δ ^ (-(2 : ℝ)) by
      rw [Real.rpow_neg hδ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at h1
    exact h1
  have hε_rpow : ε ^ ((23 : ℝ) / 6) = (r₀⁻¹) ^ ((23 : ℝ) / 6) * δ ^ ((23 : ℝ) / 6) := by
    dsimp only [ε]; rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hr₀.le) hδ.le]
  have hmom_nn : 0 ≤ momentConst1 m lam := momentConst1_nonneg hm lam
  calc phi4R2HDSchwinger m hm lam hlam.le 2 ![f, f]
      ≤ phi4R2HDSchwinger m hm lam hlam.le 2 ![B, B] := hmono
    _ ≤ c₀⁻¹ ^ 2 * (K : ℝ) ^ 2 * phi4R2HDSchwinger m hm lam hlam.le 2 ![tinyCubeBump ε hε, tinyCubeBump ε hε] := hB_le
    _ ≤ c₀⁻¹ ^ 2 * ((4 * (rad : ℝ)) ^ 2 * δ ^ (-(2 : ℝ))) * (momentConst1 m lam * ε ^ ((23 : ℝ) / 6)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)) htiny
          (phi4R2HDSchwinger2_self_nonneg hm hlam.le _) (by positivity)
    _ = (c₀⁻¹ ^ 2 * (4 * (rad : ℝ)) ^ 2 * (momentConst1 m lam * (r₀⁻¹) ^ ((23 : ℝ) / 6))) *
          (δ ^ (-(2 : ℝ)) * δ ^ ((23 : ℝ) / 6)) := by rw [hε_rpow]; ring
    _ = (c₀⁻¹ ^ 2 * (4 * (rad : ℝ)) ^ 2 * (momentConst1 m lam * (r₀⁻¹) ^ ((23 : ℝ) / 6))) * δ ^ ((11 : ℝ) / 6) := by
        rw [← Real.rpow_add hδ]; norm_num
    _ ≤ C_strip * δ ^ ((11 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)

end NPointOSNonGaussBridge

end

end SymmetryPhysics.QFT2D.Phi42D
