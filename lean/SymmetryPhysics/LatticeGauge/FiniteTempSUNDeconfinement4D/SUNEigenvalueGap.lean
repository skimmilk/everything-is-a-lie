/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Real.Pi.Bounds
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNHaarPacking

/-!
# Eigenvalue-Gap Bipartition for Non-Central Elements of `CompactSU N`

Proves `exists_eigenvalue_gap_partition`: every non-central holonomy
`W ∈ badRegion N (sectorRadius2 N)` (`N ≥ 2`) is conjugate to a diagonal matrix `suNTorus N θ`
whose eigenvalues admit a nonempty bipartition `(S₁, S₁ᶜ)` separated by at least
`commGap N = sectorRadius2 N / (4 N²)`, together with an explicit set `P ⊆ S₁ × S₁ᶜ` of
`N - 1` off-diagonal root pairs.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open scoped BigOperators Matrix Real

noncomputable section

/-- Uniform eigenvalue-gap scale `δ(N) = ε₂(N) / (4 N²)` for `W ∈ badRegion N (sectorRadius2 N)`. -/
def commGap (N : ℕ) : ℝ := sectorRadius2 N / (4 * (N : ℝ) ^ 2)

lemma commGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < commGap N :=
  div_pos (sectorRadius2_pos hN) (by positivity)

lemma commGap_le_one {N : ℕ} (hN : 2 ≤ N) : commGap N ≤ 1 := by
  have hsq : (centerDist N) ^ 2 ≤ 4 * (N : ℝ) := centerDist_sq_le hN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcd : centerDist N ≤ 2 * (N : ℝ) := by nlinarith [centerDist_pos hN]
  have hr2 : sectorRadius2 N ≤ (N : ℝ) / 16 := by unfold sectorRadius2; linarith
  unfold commGap; rw [div_le_one (by positivity)]; nlinarith

private lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : u a * ∏ i ∈ t, u i - v a * ∏ i ∈ t, v i =
        (u a - v a) * ∏ i ∈ t, u i + v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i) := by ring
    rw [hsplit]
    have hprod_u : ‖∏ i ∈ t, u i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
        (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    have hva : ‖v a‖ ≤ 1 := hv a (Finset.mem_insert_self a t)
    have h1 : ‖(u a - v a) * ∏ i ∈ t, u i‖ ≤ ‖u a - v a‖ := by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hprod_u
    have h2 : ‖v a * (∏ i ∈ t, u i - ∏ i ∈ t, v i)‖ ≤ ∑ i ∈ t, ‖u i - v i‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hva).trans
        (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
            (fun i hi => hv i (Finset.mem_insert_of_mem hi)))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_exp_I_sub_one_eq_two_abs_sin (α : ℝ) :
    ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (α / 2)| := by
  have hfac : Complex.exp ((α : ℂ) * Complex.I) - 1 =
      Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · rw [show ((α / 2 : ℝ) : ℂ) * Complex.I + ((-(α / 2) : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsin : Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(α / 2) : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * (Real.sin (α / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
  rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_I_sub_one_ge (α : ℝ) (hα : |α| ≤ Real.pi) :
    |α| / 2 ≤ ‖Complex.exp ((α : ℂ) * Complex.I) - 1‖ := by
  rw [norm_exp_I_sub_one_eq_two_abs_sin]
  have hhalf_nn : 0 ≤ |α / 2| := abs_nonneg _
  have hhalf_le : |α / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hsin_abs : |Real.sin (α / 2)| = Real.sin |α / 2| := by
    rcases le_total 0 (α / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h, Real.pi_pos]))]
    · have hnn : 0 ≤ -(α / 2) := neg_nonneg.mpr h
      have hle : -(α / 2) ≤ Real.pi := by linarith [abs_of_nonpos h, Real.pi_pos]
      have hs0 : Real.sin (α / 2) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi hnn hle
        rw [Real.sin_neg] at this; linarith
      rw [abs_of_nonpos hs0, abs_of_nonpos h, Real.sin_neg]
  rw [hsin_abs]
  have hsin_ge := Real.mul_le_sin hhalf_nn hhalf_le
  have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
  have habs : |α / 2| = |α| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs] at hsin_ge ⊢
  have hmul : (1 / 2 : ℝ) * (|α| / 2) ≤ (2 / Real.pi) * (|α| / 2) :=
    mul_le_mul_of_nonneg_right h2pi (by positivity)
  linarith

private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_exp_I_sub_one_eq_two_abs_sin]
  have hle := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
  linarith

private lemma znChar_intCast {N : ℕ} [NeZero N] (m : ℤ) :
    znChar N (m : ZMod N) = Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdvd : (N : ℤ) ∣ (((m : ZMod N).val : ℤ) - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
  rcases hdvd with ⟨q, hq⟩
  have hqR : (((m : ZMod N).val : ℝ) - (m : ℝ)) = (N : ℝ) * (q : ℝ) := by exact_mod_cast hq
  unfold znChar znAngle
  rw [show 2 * Real.pi * ((m : ZMod N).val : ℝ) / (N : ℝ) =
      2 * Real.pi * (m : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) by
        field_simp [hN0]; linarith]
  have h2pi : Complex.exp ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I q
  rw [show Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) + (q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
      ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I +
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, h2pi, mul_one]

/-- Every non-central `W ∈ badRegion N (sectorRadius2 N)` (`N ≥ 2`) is conjugate to a diagonal
`suNTorus N θ` whose eigenvalues admit a nonempty bipartition `(S₁, S₁ᶜ)` with gap `commGap N`,
and an explicit set `P` of `N - 1` off-diagonal pairs `(i, j) ∈ S₁ × S₁ᶜ`. -/
theorem exists_eigenvalue_gap_partition {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {W : CompactSU N} (hW : W ∈ badRegion N (sectorRadius2 N)) :
    ∃ (V : CompactSU N) (θ : Fin (N - 1) → ℝ) (S₁ : Finset (Fin N)) (P : Finset (Fin N × Fin N)),
      V * W * V⁻¹ = suNTorus N θ ∧
      P.card = N - 1 ∧
      (∀ p ∈ P, p.1 ∈ S₁ ∧ p.2 ∉ S₁) ∧
      (∀ i ∈ S₁, ∀ j ∉ S₁, commGap N ≤ ‖suNTorusDiag N θ i - suNTorusDiag N θ j‖) := by
  classical
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN W
  let D : CompactSU N := suNTorus N θ
  let lam : Fin N → ℂ := suNTorusDiag N θ
  have hD : D ∈ badRegion N (sectorRadius2 N) := by
    change suNTorus N θ ∈ badRegion N (sectorRadius2 N)
    rw [← hV]; exact (badRegion_conj_invariant N (sectorRadius2 N) V W).mpr hW
  have hlamNorm : ∀ i : Fin N, ‖lam i‖ = 1 := fun i => by
    change ‖suNTorusDiag N θ i‖ = 1; rw [suNTorusDiag_eq]; exact Complex.norm_exp_ofReal_mul_I _
  let δ₀ : ℝ := sectorRadius2 N / (4 * (N : ℝ))
  have hδ₀_pos : 0 < δ₀ := div_pos (sectorRadius2_pos hN) (by positivity)
  have hPair : ∃ i₀ j₀ : Fin N, δ₀ ≤ ‖lam i₀ - lam j₀‖ := by
    by_contra hAll; push Not at hAll
    let z : ℂ := lam ⟨0, by omega⟩
    have hz1 : ‖z‖ = 1 := hlamNorm ⟨0, by omega⟩
    have hzN : ‖z ^ N - 1‖ < sectorRadius2 N / 4 := by
      have h1 : z ^ N = ∏ _i : Fin N, z := by simp
      have h2 : (1 : ℂ) = ∏ i : Fin N, lam i := (suNTorusDiag_prod N θ).symm
      rw [h1, h2]
      have hle := norm_prod_sub_prod_le Finset.univ (fun _ => z) lam
        (fun _ _ => hz1.le) (fun i _ => (hlamNorm i).le)
      have hlt : ∑ i : Fin N, ‖z - lam i‖ < ∑ _i : Fin N, δ₀ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hAll ⟨0, by omega⟩ i
      have hsum : ∑ _i : Fin N, δ₀ = sectorRadius2 N / 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ₀]
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp [hN0]
      linarith
    let φ : ℝ := z.arg
    have hz_exp : z = Complex.exp ((φ : ℂ) * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I z; rw [hz1, Complex.ofReal_one, one_mul] at this; exact this.symm
    let m : ℤ := ⌊(N : ℝ) * φ / (2 * Real.pi) + 1 / 2⌋
    let α : ℝ := (N : ℝ) * φ - 2 * Real.pi * (m : ℝ)
    have hα_le : |α| ≤ Real.pi := by
      have hfl1 : (m : ℝ) ≤ (N : ℝ) * φ / (2 * Real.pi) + 1 / 2 := Int.floor_le _
      have hfl2 : (N : ℝ) * φ / (2 * Real.pi) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : 2 * Real.pi * (m : ℝ) ≤ (N : ℝ) * φ + Real.pi := by
        have := mul_le_mul_of_nonneg_left hfl1 h2pi.le; field_simp [h2pi.ne'] at this; linarith
      have h2 : (N : ℝ) * φ + Real.pi < 2 * Real.pi * ((m : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hfl2 h2pi; field_simp [h2pi.ne'] at this; linarith
      rw [abs_le]; constructor <;> linarith
    have hexpα : Complex.exp ((α : ℂ) * Complex.I) = z ^ N := by
      rw [hz_exp, ← Complex.exp_nat_mul]
      have h2pi : Complex.exp (-(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 := by
        rw [show -(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = ((-m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [show ((α : ℂ) * Complex.I) = (N : ℂ) * ((φ : ℂ) * Complex.I) + (-(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) by
        dsimp only [α]; push_cast; ring, Complex.exp_add, h2pi, mul_one]
    have hα_lt : |α| < sectorRadius2 N / 2 := by
      have := norm_exp_I_sub_one_ge α hα_le; rw [hexpα] at this; linarith
    let k : ZMod N := (m : ZMod N)
    have hzk : ‖z - znChar N k‖ < sectorRadius2 N / (2 * (N : ℝ)) := by
      rw [hz_exp, znChar_intCast m]
      have hle := norm_exp_I_sub_exp_I_le φ (2 * Real.pi * (m : ℝ) / (N : ℝ))
      have hdiff : φ - 2 * Real.pi * (m : ℝ) / (N : ℝ) = α / (N : ℝ) := by
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        dsimp only [α]; field_simp [hN0]
      rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ))] at hle
      have hdiv : |α| / (N : ℝ) < (sectorRadius2 N / 2) / (N : ℝ) :=
        div_lt_div_of_pos_right hα_lt (by positivity)
      linarith [show (sectorRadius2 N / 2) / (N : ℝ) = sectorRadius2 N / (2 * (N : ℝ)) by ring]
    have hlamk : ∀ i : Fin N, ‖lam i - znChar N k‖ < 3 * sectorRadius2 N / (4 * (N : ℝ)) := fun i => by
      have h1 := norm_sub_le_norm_sub_add_norm_sub (lam i) z (znChar N k)
      have h2 : ‖lam i - z‖ < δ₀ := by rw [norm_sub_rev]; exact hAll ⟨0, by omega⟩ i
      dsimp only [δ₀] at h2
      linarith [show sectorRadius2 N / (4 * (N : ℝ)) + sectorRadius2 N / (2 * (N : ℝ)) =
        3 * sectorRadius2 N / (4 * (N : ℝ)) by ring]
    have hDistSq : hsDistSq N D (suNCenterElem N k) < (sectorRadius2 N) ^ 2 := by
      have hDiag : hsDistSq N D (suNCenterElem N k) = ∑ i : Fin N, ‖lam i - znChar N k‖ ^ 2 := by
        unfold hsDistSq
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i
          (fun j _ hji => by simp [D, suNTorus, suNCenterElem_val, Ne.symm hji])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [D, suNTorus, suNCenterElem_val, lam]
      rw [hDiag]
      have hlt : ∑ i : Fin N, ‖lam i - znChar N k‖ ^ 2 <
          ∑ _i : Fin N, (3 * sectorRadius2 N / (4 * (N : ℝ))) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
          pow_lt_pow_left₀ (hlamk i) (norm_nonneg _) (by norm_num)
      have hsum : ∑ _i : Fin N, (3 * sectorRadius2 N / (4 * (N : ℝ))) ^ 2 ≤ (sectorRadius2 N) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hEq : (N : ℝ) * (3 * sectorRadius2 N / (4 * (N : ℝ))) ^ 2 =
            (9 / (16 * (N : ℝ))) * (sectorRadius2 N) ^ 2 := by field_simp [hN0]; ring
        rw [hEq]
        have h9 : 9 / (16 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith [sq_nonneg (sectorRadius2 N)]
      linarith
    have hGe : (sectorRadius2 N) ^ 2 ≤ hsDistSq N D (suNCenterElem N k) := by
      have := hD k; rw [← hsDist_sq N D (suNCenterElem N k)]
      exact pow_le_pow_left₀ (sectorRadius2_pos hN).le this 2
    linarith
  obtain ⟨i₀, j₀, hij₀⟩ := hPair
  have hij_ne : i₀ ≠ j₀ := fun h => by subst h; simp at hij₀; linarith
  have hstep_eq : δ₀ / (N : ℝ) = commGap N := by dsimp only [δ₀]; unfold commGap; ring
  let shell : ℕ → Finset (Fin N) := fun m =>
    Finset.univ.filter fun i =>
      (m : ℝ) * commGap N ≤ ‖lam i - lam i₀‖ ∧ ‖lam i - lam i₀‖ < ((m + 1 : ℕ) : ℝ) * commGap N
  have hEmptyShell : ∃ m ∈ Finset.Ico 1 N, shell m = ∅ := by
    by_contra hAll; push Not at hAll
    have hDisj : Set.PairwiseDisjoint (Finset.Ico 1 N : Set ℕ) shell := fun m₁ _ m₂ _ hne =>
      Finset.disjoint_left.mpr fun i h1 h2 => by
        have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
          nlinarith [commGap_pos hN]
        · have : ((m₂ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hgt
          nlinarith [commGap_pos hN]
    have hSub : (Finset.Ico 1 N).biUnion shell ⊆ (Finset.univ.erase i₀).erase j₀ := fun i hi => by
      rcases Finset.mem_biUnion.mp hi with ⟨m, hm, him⟩
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmN : m < N := (Finset.mem_Ico.mp hm).2
      have hbd := (Finset.mem_filter.mp him).2
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩⟩
      · have hNδ : (N : ℝ) * commGap N = δ₀ := by
          rw [← hstep_eq]; field_simp [show (N : ℝ) ≠ 0 by positivity]
        have hle : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
        have h1 : δ₀ ≤ ‖lam i - lam i₀‖ := by rw [h, norm_sub_rev]; exact hij₀
        nlinarith [commGap_pos hN]
      · rw [h, sub_self, norm_zero] at hbd
        have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [commGap_pos hN]
    have hCardGe : N - 1 ≤ ((Finset.Ico 1 N).biUnion shell).card := by
      rw [Finset.card_biUnion hDisj]
      calc N - 1 = ∑ _m ∈ Finset.Ico 1 N, 1 := by simp [Nat.card_Ico]
        _ ≤ ∑ m ∈ Finset.Ico 1 N, (shell m).card :=
          Finset.sum_le_sum fun m hm => Finset.card_pos.mpr (hAll m hm)
    have hCardLe : ((Finset.univ.erase i₀).erase j₀).card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have := (Finset.card_le_card hSub).trans_eq hCardLe; omega
  obtain ⟨m, hm, hShellEmpty⟩ := hEmptyShell
  have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
  have hmN : m < N := (Finset.mem_Ico.mp hm).2
  let S₁ : Finset (Fin N) := Finset.univ.filter fun i => ‖lam i - lam i₀‖ < (m : ℝ) * commGap N
  have hi₀S₁ : i₀ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp only [sub_self, norm_zero]
    exact mul_pos (by exact_mod_cast (by omega : 0 < m)) (commGap_pos hN)⟩
  have hj₀S₁ : j₀ ∉ S₁ := fun h => by
    have hlt := (Finset.mem_filter.mp h).2
    have hNδ : (N : ℝ) * commGap N = δ₀ := by
      rw [← hstep_eq]; field_simp [show (N : ℝ) ≠ 0 by positivity]
    have hmR : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN.le
    have h1 : δ₀ ≤ ‖lam j₀ - lam i₀‖ := by rw [norm_sub_rev]; exact hij₀
    nlinarith [commGap_pos hN]
  let P : Finset (Fin N × Fin N) :=
    S₁ᶜ.image (fun j => (i₀, j)) ∪ (S₁.erase i₀).image (fun i => (i, j₀))
  have hPdisj : Disjoint (S₁ᶜ.image (fun j => (i₀, j))) ((S₁.erase i₀).image (fun i => (i, j₀))) :=
    Finset.disjoint_left.mpr fun p h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i, hi, hEq⟩
      exact (Finset.mem_erase.mp hi).1 (Prod.mk.inj hEq).1
  have hPcard : P.card = N - 1 := by
    rw [Finset.card_union_of_disjoint hPdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem hi₀S₁]
    have hle : S₁.card ≤ N := (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin N)
    have hpos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨i₀, hi₀S₁⟩
    omega
  refine ⟨V, θ, S₁, P, hV, hPcard, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, rfl⟩
      exact ⟨hi₀S₁, Finset.mem_compl.mp hj⟩
    · rcases Finset.mem_image.mp h2 with ⟨i, hi, rfl⟩
      exact ⟨(Finset.mem_erase.mp hi).2, hj₀S₁⟩
  · intro i hi j hj
    have hi_lt : ‖lam i - lam i₀‖ < (m : ℝ) * commGap N := (Finset.mem_filter.mp hi).2
    have hj_ge1 : (m : ℝ) * commGap N ≤ ‖lam j - lam i₀‖ := by
      by_contra hlt; push Not at hlt
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hj_ge2 : ((m + 1 : ℕ) : ℝ) * commGap N ≤ ‖lam j - lam i₀‖ := by
      by_contra hlt; push Not at hlt
      have hmem : j ∈ shell m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ge1, hlt⟩
      rw [hShellEmpty] at hmem; exact Finset.notMem_empty j hmem
    have htri := norm_sub_le_norm_sub_add_norm_sub (lam j) (lam i) (lam i₀)
    rw [norm_sub_rev (lam j) (lam i)] at htri
    push_cast at hj_ge2; linarith

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
