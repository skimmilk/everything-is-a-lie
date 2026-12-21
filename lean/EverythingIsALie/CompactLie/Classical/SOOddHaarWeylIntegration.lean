/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SOOddHaarSchur

/-!
# All-Rank Haar-Measure Weyl Integration and Schur Character Orthogonality for `CompactSO (2 * k + 1)`

Combines all-rank maximal-torus conjugacy, Stone–Weierstrass uniform character density, and
Haar-measure Schur vanishing on `CompactSO (2 * k + 1)` (`B_k`, `k ≥ 1`):
1. Exact global character identification `soOddClassChar_eq_groupIrrep_trace`.
2. All-rank complex and real Weyl torus integrals `soOddWeylHaar` / `soOddWeylHaarReal`.
3. All-rank Mathlib Haar-measure Weyl integration (`compact_soOdd_haar_weyl_integration` and `_real`).
4. All-rank Haar-measure Schur character orthogonality (`compact_soOdd_haar_schur_orthogonality`
   and `compact_soOdd_haar_irrep_char_orthogonality`).
5. All-rank vector/adjoint bridges, `SO(3)/SO(5)/SO(7)` sanity checks, and master theorem.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators Topology
open MeasureTheory
noncomputable section

/-! ### 1. Regular-Locus Extension, Global Character Identification, and Haar Character Average -/

private lemma geom_sum_lt_pow {B : ℕ} (hB : 2 ≤ B) : ∀ n : ℕ, (B - 1) * ∑ m ∈ Finset.range n, B ^ m < B ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := geom_sum_lt_pow hB n; rw [Finset.sum_range_succ, mul_add, pow_succ]
      have h1 : (B - 1) * B ^ n + B ^ n = B ^ n * B := by
        calc (B - 1) * B ^ n + B ^ n = ((B - 1) + 1) * B ^ n := by ring
          _ = B * B ^ n := by rw [Nat.sub_add_cancel (by omega)]
          _ = B ^ n * B := mul_comm _ _
      omega

private lemma eq_zero_of_soOddWeylDenom_mul_eq_zero' (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, soOddWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
  let u : Fin k → ℤ := fun i => 2 * (soOddRhoWeight k i : ℤ) + 1
  let B : ℕ := 4 * k + 2; let vN : Fin k → ℕ := fun i => B ^ (k - 1 - i.1); let vR : Fin k → ℝ := fun i => 2 * (vN i : ℝ)
  let c : SignedPerm k → ℂ := fun w => (signedPermSign w : ℂ) * ∏ i : Fin k, eSO (signedFreq k w u i) (θ i / 2)
  let d : SignedPerm k → ℤ := fun w => ∑ i : Fin k, signedFreq k w u i * (vN i : ℤ)
  let M : ℕ := ∑ i : Fin k, 2 * k * vN i; let w₀ : SignedPerm k := (1, fun _ => false)
  have hM_le (w : SignedPerm k) : 0 ≤ d w + (M : ℤ) := by
    rw [show d w + (M : ℤ) = ∑ i : Fin k, (signedFreq k w u i + (2 * k : ℤ)) * (vN i : ℤ) by
      dsimp only [d, M]; push_cast; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold signedFreq u soOddRhoWeight; have := (w.1 i).isLt; cases w.2 i <;> simp <;> omega
  have hd_lt : ∀ w : SignedPerm k, w ≠ w₀ → d w < d w₀ := fun w hw => by
    have hne_set : (Finset.univ.filter fun i : Fin k => w.1 i ≠ i ∨ w.2 i = true).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hw
      refine Prod.ext (Equiv.Perm.ext fun i => by_contra fun h1 => (Finset.eq_empty_iff_forall_notMem.mp hempty i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩)) (funext fun i => by
        cases hb : w.2 i; · rfl
        · exact ((Finset.eq_empty_iff_forall_notMem.mp hempty i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hb⟩)).elim)
    let i₀ : Fin k := (Finset.univ.filter fun i : Fin k => w.1 i ≠ i ∨ w.2 i = true).min' hne_set
    have hi₀_mem : w.1 i₀ ≠ i₀ ∨ w.2 i₀ = true := (Finset.mem_filter.mp (Finset.min'_mem _ hne_set)).2
    have hlt_fix (i : Fin k) (hi : i < i₀) : w.1 i = i ∧ w.2 i = false := by
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k => w.1 j ≠ j ∨ w.2 j = true) := fun hm => not_le.mpr hi (Finset.min'_le _ i hm)
      simpa [not_or, Bool.not_eq_true] using hnot
    have hi₀_le : i₀ ≤ w.1 i₀ := by by_contra hlt; exact (ne_of_lt (not_le.mp hlt)) (w.1.injective (hlt_fix (w.1 i₀) (not_le.mp hlt)).1)
    have hi₀_gap : 1 ≤ signedFreq k w₀ u i₀ - signedFreq k w u i₀ := by
      change 1 ≤ u i₀ - signedFreq k w u i₀; unfold signedFreq u soOddRhoWeight
      cases hb : w.2 i₀
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hgt : i₀.1 < (w.1 i₀).1 := lt_of_le_of_ne hi₀_le fun h => (hi₀_mem.resolve_right (by simp [hb])) (Fin.ext h.symm)
        have := (w.1 i₀).isLt; omega
      · simp only [↓reduceIte]; have := (w.1 i₀).isLt; have := i₀.isLt; omega
    have hdiff_split : d w₀ - d w = (signedFreq k w₀ u i₀ - signedFreq k w u i₀) * (vN i₀ : ℤ) +
        ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (signedFreq k w₀ u i - signedFreq k w u i) * (vN i : ℤ) := by
      rw [show d w₀ - d w = ∑ i : Fin k, (signedFreq k w₀ u i - signedFreq k w u i) * (vN i : ℤ) by
        dsimp only [d]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]; congr 1
      refine (Finset.sum_subset (fun j hj => Finset.mem_erase.mpr ⟨(ne_of_lt (Finset.mem_filter.mp hj).2).symm, Finset.mem_univ j⟩)
        fun j hj hnot => ?_).symm
      obtain ⟨h1, h2⟩ := hlt_fix j (lt_of_le_of_ne (not_lt.mp fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)) (Finset.mem_erase.mp hj).1)
      rw [show signedFreq k w u j = signedFreq k w₀ u j by simp [signedFreq, w₀, h1, h2], sub_self, zero_mul]
    have htail : ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (signedFreq k w u i - signedFreq k w₀ u i) * (vN i : ℤ) < (vN i₀ : ℤ) := by
      have hle1 : ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (signedFreq k w u i - signedFreq k w₀ u i) * (vN i : ℤ) ≤
          ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), ((B - 1 : ℕ) : ℤ) * (vN i : ℤ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (by
          unfold signedFreq u soOddRhoWeight w₀ B; have := i.isLt; have := (w.1 i).isLt; cases w.2 i <;> simp <;> omega) (Nat.cast_nonneg _)
      have hle2 : ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (B - 1) * vN i ≤ (B - 1) * ∑ m ∈ Finset.range (k - 1 - i₀.1), B ^ m := by
        rw [← Finset.mul_sum]; refine Nat.mul_le_mul_left _ ?_
        have himg : (Finset.univ.filter (fun j : Fin k => i₀ < j)).image (fun j : Fin k => k - 1 - j.1) ⊆ Finset.range (k - 1 - i₀.1) := by
          intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm; have : i₀.1 < j.1 := (Finset.mem_filter.mp hj).2; rw [Finset.mem_range]; omega
        have hinj : Set.InjOn (fun j : Fin k => k - 1 - j.1) (Finset.univ.filter fun j : Fin k => i₀ < j) := fun a _ b _ h => by
          dsimp only at h; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
        exact (Finset.sum_image hinj).symm.trans_le (Finset.sum_le_sum_of_subset himg)
      exact lt_of_le_of_lt hle1 (by exact_mod_cast lt_of_le_of_lt hle2 (geom_sum_lt_pow (by omega : 2 ≤ B) (k - 1 - i₀.1)))
    have hneg : -(∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (signedFreq k w u i - signedFreq k w₀ u i) * (vN i : ℤ)) =
        ∑ i ∈ Finset.univ.filter (fun j : Fin k => i₀ < j), (signedFreq k w₀ u i - signedFreq k w u i) * (vN i : ℤ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hlead : (vN i₀ : ℤ) ≤ (signedFreq k w₀ u i₀ - signedFreq k w u i₀) * (vN i₀ : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hi₀_gap
    linarith
  let P : Polynomial ℂ := ∑ w : SignedPerm k, Polynomial.C (c w) * Polynomial.X ^ (d w + (M : ℤ)).toNat
  have hP_ne : P ≠ 0 := fun hP0 => by
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (d w₀ + (M : ℤ)).toNat) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single w₀ (fun w _ hne => if_neg (by have := hd_lt w hne; have := hM_le w; omega))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hcoeff
    exact mul_ne_zero (by simp [w₀, signedPermSign]) (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _) hcoeff
  have hP_eval (t : ℝ) : P.eval (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp (((M : ℤ) : ℂ) * (t : ℂ) * Complex.I) * soOddWeylDenom k (θ + t • vR) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      soOddWeylDenom, soOddWeylAlt, spAlt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Complex.exp_nat_mul, show (((d w + (M : ℤ)).toNat : ℕ) : ℂ) = (d w : ℂ) + ((M : ℤ) : ℂ) by
        have := hM_le w; exact_mod_cast Int.toNat_of_nonneg this,
      show ((d w : ℂ) + ((M : ℤ) : ℂ)) * ((t : ℂ) * Complex.I) =
        ((M : ℤ) : ℂ) * (t : ℂ) * Complex.I + (d w : ℂ) * ((t : ℂ) * Complex.I) by ring, Complex.exp_add]
    have hdexp : Complex.exp ((d w : ℂ) * ((t : ℂ) * Complex.I)) =
        ∏ i : Fin k, Complex.exp ((signedFreq k w u i : ℂ) * ((vN i : ℝ) : ℂ) * (t : ℂ) * Complex.I) := by
      simp only [d, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul, Complex.exp_sum]
      exact Finset.prod_congr rfl fun i _ => congrArg Complex.exp (by push_cast; ring)
    rw [hdexp]; dsimp only [c]; rw [show (signedPermSign w : ℂ) * (∏ i : Fin k, eSO (signedFreq k w u i) (θ i / 2)) *
        (Complex.exp (((M : ℤ) : ℂ) * (t : ℂ) * Complex.I) * ∏ i : Fin k, Complex.exp ((signedFreq k w u i : ℂ) * ((vN i : ℝ) : ℂ) * (t : ℂ) * Complex.I)) =
      Complex.exp (((M : ℤ) : ℂ) * (t : ℂ) * Complex.I) * ((signedPermSign w : ℂ) *
        ∏ i : Fin k, (eSO (signedFreq k w u i) (θ i / 2) * Complex.exp ((signedFreq k w u i : ℂ) * ((vN i : ℝ) : ℂ) * (t : ℂ) * Complex.I))) by
      rw [Finset.prod_mul_distrib]; ring]
    congr 2; refine Finset.prod_congr rfl fun i _ => ?_
    unfold eSO; rw [← Complex.exp_add]; congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vR, u]; push_cast; ring
  by_contra hGne
  have hcont : Continuous (fun t : ℝ => G (θ + t • vR)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) ‖G θ‖ (norm_pos_iff.mpr hGne)
  let δ' : ℝ := min δ (2 * Real.pi)
  have hfin : ({t ∈ Set.Ioo (0 : ℝ) δ' | P.eval (Complex.exp ((t : ℂ) * Complex.I)) = 0}).Finite := by
    refine Set.Finite.of_finite_image ((P.roots.toFinset.finite_toSet).subset fun z hz => by
      obtain ⟨t, ⟨_, ht0⟩, rfl⟩ := hz; exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ht0))) ?_
    intro a ha b hb hab; dsimp only at hab
    have h1 : Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((a - b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I - (b : ℂ) * Complex.I by push_cast; ring, Complex.exp_sub, hab, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have hreal : a - b = (m : ℝ) * (2 * Real.pi) := by
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hm ⊢; linear_combination hm : ((a - b : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
    have hlt : |a - b| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [ha.1.1, hb.1.2, min_le_right δ (2 * Real.pi)], by linarith [ha.1.2, hb.1.1, min_le_right δ (2 * Real.pi)]⟩
    have hm0 : m = 0 := by
      by_contra hmn; have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hmn
      have hge : 2 * Real.pi ≤ |a - b| := by rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    rw [hm0, Int.cast_zero, zero_mul] at hreal; linarith
  obtain ⟨t, ht_Ioo, ht_ne⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) δ', P.eval (Complex.exp ((t : ℂ) * Complex.I)) ≠ 0 := by
    by_contra hall; push Not at hall; exact (Set.Ioo_infinite (lt_min hδ_pos (by positivity))) (hfin.subset fun t ht => ⟨ht, hall t ht⟩)
  have hGt0 : G (θ + t • vR) = 0 := (mul_eq_zero.mp (h0 (θ + t • vR))).resolve_left fun hden0 => ht_ne (by rw [hP_eval t, hden0, mul_zero])
  have hdist := hδ (show dist t 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]; exact lt_of_lt_of_le ht_Ioo.2 (min_le_left _ _))
  rw [zero_smul, add_zero, hGt0, dist_zero_left] at hdist; exact lt_irrefl _ hdist

/-- **Exact Global Character Identification on `CompactSO (2 * k + 1)` (`k ≥ 1`):** for every dominant
weight `lam : Fin k → ℕ` (`Antitone lam`) and every `O : CompactSO (2 * k + 1)`, the Jacobi–Trudi
class character `soOddClassChar k lam O` equals `Tr(soOddGroupIrrep k lam O)`. -/
theorem soOddClassChar_eq_groupIrrep_trace {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam)
    (O : CompactSO (2 * k + 1)) :
    soOddClassChar k lam O = LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam O) := by
  have htorus (θ : Fin k → ℝ) :
      soOddClassChar k lam (soOddTorus k θ) = LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam (soOddTorus k θ)) := by
    have hG : Continuous (fun φ : Fin k → ℝ =>
        soOddClassChar k lam (soOddTorus k φ) - LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam (soOddTorus k φ))) :=
      ((continuous_soOddClassChar k lam).comp (continuous_soOddTorus k)).sub
        ((continuous_soOddGroupIrrep_char k lam).comp (continuous_soOddTorus k))
    refine sub_eq_zero.mp (eq_zero_of_soOddWeylDenom_mul_eq_zero' k hG (fun φ => ?_) θ)
    rw [mul_sub, soOddWeylDenom_mul_soOddClassChar k lam φ, soOddGroupIrrep_torus_weyl_character hk hlam φ, sub_self]
  obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus k O
  change soOddClassChar k lam O = groupChar (soOddGroupIrrep k lam) O
  rw [← soOddClassChar_conj k lam h O, ← groupChar_conj (soOddGroupIrrep k lam) h O, hh]; exact htorus θ

/-- **All-Rank `SO(2k + 1)` Haar Integral of `soOddClassChar`:** for every `k ≥ 1` and dominant
`lam : Fin k → ℕ` (`Antitone lam`),
`∫ O, soOddClassChar k lam O ∂(soOddHaarMeasure k) = if lam = 0 then 1 else 0`. -/
theorem soOdd_haar_integral_classChar {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℕ} (hlam : Antitone lam) :
    ∫ O : CompactSO (2 * k + 1), soOddClassChar k lam O ∂(soOddHaarMeasure k) =
      if lam = 0 then (1 : ℂ) else 0 := by
  simp_rw [soOddClassChar_eq_groupIrrep_trace hk hlam]
  exact soOdd_haar_integral_irrep_char hk hlam (soOddHaarMeasure k)

/-! ### 2. All-Rank `SO(2k + 1)` Weyl Torus Integral Functional (`soOddWeylHaar`, `soOddWeylHaarReal`) -/

/-- Iterated `k`-dimensional real torus `intervalIntegral` over `[0, 2π]^k`. -/
def soOddTorusIntReal : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), soOddTorusIntReal k (fun v => f (Fin.cons t v))

/-- Normalized `k`-dimensional complex Weyl torus integral on `T^k ⊂ CompactSO (2 * k + 1)`:
`(1 / (2^k k! · (2π)^k)) ∫_{[0, 2π]^k} g(θ) |Δ_{B_k}(θ)|² dθ`. -/
def soOddWeylHaar (k : ℕ) (g : (Fin k → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) *
    torusInt k (fun θ => g θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))

/-- Normalized `k`-dimensional real Weyl torus integral on `T^k ⊂ CompactSO (2 * k + 1)`:
`(1 / (2^k k! · (2π)^k)) ∫_{[0, 2π]^k} g(θ) |Δ_{B_k}(θ)|² dθ`. -/
def soOddWeylHaarReal (k : ℕ) (g : (Fin k → ℝ) → ℝ) : ℝ :=
  (1 / ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)) *
    soOddTorusIntReal k (fun θ => g θ * ‖soOddWeylDenom k θ‖ ^ 2)

private lemma continuous_soOddWeylWeightReal (k : ℕ) : Continuous (fun θ : Fin k → ℝ => ‖soOddWeylDenom k θ‖ ^ 2) := by
  have hden : Continuous (soOddWeylDenom k) := by
    rw [show soOddWeylDenom k = fun θ => weylAlt (soOddCompactWeylData k) (fun i => 2 * (soOddRhoWeight k i : ℤ) + 1) (fun i => θ i / 2)
      from funext fun θ => spAlt_eq_weylAlt k _ _]
    exact (continuous_weylAlt (soOddCompactWeylData k) _).comp (continuous_pi fun i => (continuous_apply i).div_const 2)
  exact (continuous_norm.comp hden).pow 2
private lemma continuous_soOddWeylWeightC (k : ℕ) : Continuous (fun θ : Fin k → ℝ => ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_soOddWeylWeightReal k)
private lemma soOdd_shifted_strictAnti {k : ℕ} {lam : Fin k → ℕ} (hlam : Antitone lam) :
    StrictAnti (fun i : Fin k => lam i + soOddRhoWeight k i) := fun i j hij => by
  have hle : lam j ≤ lam i := hlam hij.le; have hlt : i.1 < j.1 := hij; have hj : j.1 < k := j.isLt; dsimp only [soOddRhoWeight]; omega
private lemma soOdd_shifted_eq_iff (k : ℕ) (lam₁ lam₂ : Fin k → ℕ) :
    (fun i : Fin k => lam₁ i + soOddRhoWeight k i) = (fun i : Fin k => lam₂ i + soOddRhoWeight k i) ↔ lam₁ = lam₂ :=
  ⟨fun h => funext fun i => by have hi := congrFun h i; omega, fun h => h ▸ rfl⟩

/-- Exact Weyl torus inner product of dominant `SO(2k + 1)` Jacobi–Trudi class characters. -/
theorem soOddWeylHaar_classChar_mul_star (k : ℕ) {lam₁ lam₂ : Fin k → ℕ} (h₁ : Antitone lam₁) (h₂ : Antitone lam₂) :
    soOddWeylHaar k (fun θ => soOddClassChar k lam₁ (soOddTorus k θ) * star (soOddClassChar k lam₂ (soOddTorus k θ))) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  have hrew (θ : Fin k → ℝ) :
      soOddClassChar k lam₁ (soOddTorus k θ) * star (soOddClassChar k lam₂ (soOddTorus k θ)) * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) =
        soOddWeylAlt k (fun i => lam₁ i + soOddRhoWeight k i) θ * star (soOddWeylAlt k (fun i => lam₂ i + soOddRhoWeight k i) θ) := by
    rw [show ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = soOddWeylDenom k θ * star (soOddWeylDenom k θ) by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← soOddWeylDenom_mul_soOddClassChar k lam₁ θ, ← soOddWeylDenom_mul_soOddClassChar k lam₂ θ, star_mul']; ring
  unfold soOddWeylHaar; simp_rw [hrew]
  rw [soOdd_weylAlt_orthogonality k _ _ (soOdd_shifted_strictAnti h₁) (soOdd_shifted_strictAnti h₂)]; simp [soOdd_shifted_eq_iff]

/-- Exact Weyl torus integral of every dominant `SO(2k + 1)` Jacobi–Trudi class character. -/
theorem soOddWeylHaar_classChar (k : ℕ) {lam : Fin k → ℕ} (hlam : Antitone lam) :
    soOddWeylHaar k (fun θ => soOddClassChar k lam (soOddTorus k θ)) = if lam = 0 then (1 : ℂ) else 0 := by
  have h0 : Antitone (0 : Fin k → ℕ) := fun _ _ _ => le_rfl
  simpa [soOddClassChar_zero] using soOddWeylHaar_classChar_mul_star k hlam h0

/-- Normalization of the `k`-dimensional `SO(2k + 1)` Weyl torus integral: `soOddWeylHaar k 1 = 1`. -/
theorem soOddWeylHaar_one (k : ℕ) : soOddWeylHaar k (fun _ => 1) = 1 := by
  have h0 : Antitone (0 : Fin k → ℕ) := fun _ _ _ => le_rfl
  simpa [soOddClassChar_zero] using soOddWeylHaar_classChar k h0

theorem soOddWeylHaar_const_mul (k : ℕ) (c : ℂ) (g : (Fin k → ℝ) → ℂ) :
    soOddWeylHaar k (fun θ => c * g θ) = c * soOddWeylHaar k g := by unfold soOddWeylHaar; simp_rw [mul_assoc, torusInt_const_mul]; ring
theorem soOddWeylHaar_add (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    soOddWeylHaar k (fun θ => f θ + g θ) = soOddWeylHaar k f + soOddWeylHaar k g := by
  unfold soOddWeylHaar torusInt; simp_rw [add_mul]
  rw [torusIntegral_add k (f := fun θ => f θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => g θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (hf.mul (continuous_soOddWeylWeightC k)) (hg.mul (continuous_soOddWeylWeightC k)), mul_add]
theorem soOddWeylHaar_sub (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    soOddWeylHaar k (fun θ => f θ - g θ) = soOddWeylHaar k f - soOddWeylHaar k g := by
  rw [show (fun θ => f θ - g θ) = fun θ => f θ + (-1 : ℂ) * g θ from funext fun _ => by ring,
    soOddWeylHaar_add k (g := fun θ => (-1 : ℂ) * g θ) hf (continuous_const.mul hg), soOddWeylHaar_const_mul]; ring
theorem soOddWeylHaar_finset_sum (k : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → (Fin k → ℝ) → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    soOddWeylHaar k (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, soOddWeylHaar k (f i) := by
  unfold soOddWeylHaar; simp_rw [Finset.sum_mul]
  rw [torusInt_finsetSum S (fun i θ => f i θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (fun i hi => (hf i hi).mul (continuous_soOddWeylWeightC k)), Finset.mul_sum]

private lemma continuous_finConsSO (k : ℕ) : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
private lemma continuous_soOddTorusIntReal {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) → Continuous (fun x => soOddTorusIntReal k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_soOddTorusIntReal k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finConsSO k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) 0 (2 * Real.pi)
private lemma torusInt_ofReal : ∀ (k : ℕ) (w : (Fin k → ℝ) → ℝ), torusInt k (fun θ => (w θ : ℂ)) = ((soOddTorusIntReal k w : ℝ) : ℂ)
  | 0, _ => rfl
  | k + 1, w => by simp only [torusInt, torusIntegral, soOddTorusIntReal]; simp_rw [torusInt_ofReal k]; exact intervalIntegral.integral_ofReal
private lemma soOddTorusIntReal_const_mul : ∀ (k : ℕ) (c : ℝ) (w : (Fin k → ℝ) → ℝ), soOddTorusIntReal k (fun θ => c * w θ) = c * soOddTorusIntReal k w
  | 0, _, _ => rfl
  | k + 1, c, w => by simp only [soOddTorusIntReal, soOddTorusIntReal_const_mul k c, intervalIntegral.integral_const_mul]
private lemma norm_torusInt_le_real : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {w : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous w → (∀ θ, ‖f θ‖ ≤ w θ) → ‖torusInt k f‖ ≤ soOddTorusIntReal k w
  | 0, _, _, _, _, hle => hle Fin.elim0
  | k + 1, f, w, hf, hw, hle => by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hcf : Continuous (fun t : ℝ => torusInt k (fun v => f (Fin.cons t v))) := continuous_torusIntegral k (hf.comp (continuous_finConsSO k))
      have hcw : Continuous (fun t : ℝ => soOddTorusIntReal k (fun v => w (Fin.cons t v))) := continuous_soOddTorusIntReal k (hw.comp (continuous_finConsSO k))
      calc ‖torusInt (k + 1) f‖
          ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖torusInt k (fun v => f (Fin.cons t v))‖ := intervalIntegral.norm_integral_le_integral_norm h2pi
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), soOddTorusIntReal k (fun v => w (Fin.cons t v)) :=
            intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _) (hcw.intervalIntegrable _ _) fun t _ =>
              norm_torusInt_le_real k (hf.comp ((continuous_finConsSO k).comp (continuous_const.prodMk continuous_id)))
                (hw.comp ((continuous_finConsSO k).comp (continuous_const.prodMk continuous_id))) fun v => hle (Fin.cons t v)
private lemma soOddTorusIntReal_weylWeight (k : ℕ) :
    soOddTorusIntReal k (fun θ => ‖soOddWeylDenom k θ‖ ^ 2) = (2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
  have h1 := soOddWeylHaar_one k; unfold soOddWeylHaar at h1; simp only [one_mul, torusInt_ofReal] at h1
  have hden_ne : ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul, mul_one] at hmul; exact Complex.ofReal_injective (by exact_mod_cast hmul)
/-- Exact sup-norm bound for `soOddWeylHaar k`. -/
theorem norm_soOddWeylHaar_le (k : ℕ) {g : (Fin k → ℝ) → ℂ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ θ, ‖g θ‖ ≤ C) : ‖soOddWeylHaar k g‖ ≤ C := by
  have hden_pos : (0 : ℝ) < (2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
    have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  have hnorm_coeff : ‖(1 : ℂ) / ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)‖ = ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ := by
    rw [show ((2 ^ k * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) = (((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hinner : ‖torusInt k (fun θ => g θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ ≤ C * ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k) :=
    (norm_torusInt_le_real k (f := fun θ => g θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
      (w := fun θ => C * ‖soOddWeylDenom k θ‖ ^ 2) (hg.mul (continuous_soOddWeylWeightC k))
      (continuous_const.mul (continuous_soOddWeylWeightReal k)) fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hbound θ) (sq_nonneg _)).trans_eq
      (by rw [soOddTorusIntReal_const_mul, soOddTorusIntReal_weylWeight])
  calc ‖soOddWeylHaar k g‖ = ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ * ‖torusInt k (fun θ => g θ * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ := by rw [soOddWeylHaar, norm_mul, hnorm_coeff]
    _ ≤ ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ * (C * ((2 ^ k * k.factorial : ℝ) * (2 * Real.pi) ^ k)) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration and Schur Orthogonality -/

/-- **All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSO (2 * k + 1)`:**
for every continuous conjugation-invariant `f : CompactSO (2 * k + 1) → ℂ`,
`∫ O, f O ∂(soOddHaarMeasure k) = soOddWeylHaar k (fun θ => f (soOddTorus k θ))`. -/
theorem compact_soOdd_haar_weyl_integration {k : ℕ} (hk : 1 ≤ k)
    (f : CompactSO (2 * k + 1) → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k) = soOddWeylHaar k (fun θ => f (soOddTorus k θ)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := soOdd_class_function_uniform_approx_by_chars k f hcont hclass (half_pos hε)
  let h : CompactSO (2 * k + 1) → ℂ := fun O => ∑ lam ∈ S, c lam * soOddClassChar k lam.1 O
  have hterm_cont : ∀ lam ∈ S, Continuous (fun O : CompactSO (2 * k + 1) => c lam * soOddClassChar k lam.1 O) :=
    fun lam _ => continuous_const.mul (continuous_soOddClassChar k lam.1)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_tor : Continuous (fun θ : Fin k → ℝ => f (soOddTorus k θ)) := hcont.comp (continuous_soOddTorus k)
  have hh_tor : Continuous (fun θ : Fin k → ℝ => h (soOddTorus k θ)) := hh_cont.comp (continuous_soOddTorus k)
  have h_eq : ∫ O : CompactSO (2 * k + 1), h O ∂(soOddHaarMeasure k) = soOddWeylHaar k (fun θ => h (soOddTorus k θ)) := by
    rw [integral_finsetSum S fun lam hlam => (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      soOddWeylHaar_finset_sum k S (fun lam θ => c lam * soOddClassChar k lam.1 (soOddTorus k θ))
        (fun lam hlam => (hterm_cont lam hlam).comp (continuous_soOddTorus k))]
    exact Finset.sum_congr rfl fun lam _ => by
      rw [integral_const_mul, soOddWeylHaar_const_mul, soOdd_haar_integral_classChar hk lam.2, soOddWeylHaar_classChar k lam.2]
  have hdiff : (∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k)) - soOddWeylHaar k (fun θ => f (soOddTorus k θ)) =
      (∫ O : CompactSO (2 * k + 1), (f O - h O) ∂(soOddHaarMeasure k)) - soOddWeylHaar k (fun θ => f (soOddTorus k θ) - h (soOddTorus k θ)) := by
    rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      soOddWeylHaar_sub k hf_tor hh_tor, h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ O : CompactSO (2 * k + 1), (f O - h O) ∂(soOddHaarMeasure k)‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := soOddHaarMeasure k) (Filter.Eventually.of_forall fun O => (happrox O).le)
  calc ‖(∫ O : CompactSO (2 * k + 1), (f O - h O) ∂(soOddHaarMeasure k)) - soOddWeylHaar k (fun θ => f (soOddTorus k θ) - h (soOddTorus k θ))‖
      ≤ ‖∫ O : CompactSO (2 * k + 1), (f O - h O) ∂(soOddHaarMeasure k)‖ + ‖soOddWeylHaar k (fun θ => f (soOddTorus k θ) - h (soOddTorus k θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le (norm_soOddWeylHaar_le k (hf_tor.sub hh_tor) fun θ => (happrox (soOddTorus k θ)).le)
    _ = ε := add_halves ε

/-- Real-valued all-rank (`k ≥ 1`) Mathlib Haar-measure Weyl integration formula for `CompactSO (2 * k + 1)`. -/
theorem compact_soOdd_haar_weyl_integration_real {k : ℕ} (hk : 1 ≤ k)
    (f : CompactSO (2 * k + 1) → ℝ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k) = soOddWeylHaarReal k (fun θ => f (soOddTorus k θ)) := by
  have hC := compact_soOdd_haar_weyl_integration hk (fun O => (f O : ℂ)) (Complex.continuous_ofReal.comp hcont)
    (fun g h => congrArg Complex.ofReal (hclass g h))
  have hL : ∫ O : CompactSO (2 * k + 1), (f O : ℂ) ∂(soOddHaarMeasure k) = ((∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k) : ℝ) : ℂ) := integral_ofReal
  have hR : soOddWeylHaar k (fun θ => (f (soOddTorus k θ) : ℂ)) = ((soOddWeylHaarReal k (fun θ => f (soOddTorus k θ)) : ℝ) : ℂ) := by
    unfold soOddWeylHaar soOddWeylHaarReal
    rw [show (fun θ : Fin k → ℝ => (f (soOddTorus k θ) : ℂ) * ((‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) =
      fun θ => ((f (soOddTorus k θ) * ‖soOddWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) from funext fun θ => by push_cast; rfl, torusInt_ofReal]; push_cast; rfl
  rw [hL, hR] at hC; exact Complex.ofReal_injective hC

/-- **All-Rank (`k ≥ 1`) Haar-Measure Schur Character Orthogonality on `CompactSO (2 * k + 1)`**
for Jacobi–Trudi class characters `soOddClassChar`. -/
theorem compact_soOdd_haar_schur_orthogonality {k : ℕ} (hk : 1 ≤ k) {lam₁ lam₂ : Fin k → ℕ}
    (h₁ : Antitone lam₁) (h₂ : Antitone lam₂) :
    ∫ O : CompactSO (2 * k + 1), soOddClassChar k lam₁ O * star (soOddClassChar k lam₂ O) ∂(soOddHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [compact_soOdd_haar_weyl_integration hk (fun O => soOddClassChar k lam₁ O * star (soOddClassChar k lam₂ O))
    ((continuous_soOddClassChar k lam₁).mul (continuous_star.comp (continuous_soOddClassChar k lam₂)))
    (fun g h => by rw [soOddClassChar_conj, soOddClassChar_conj])]
  exact soOddWeylHaar_classChar_mul_star k h₁ h₂

/-- **All-Rank (`k ≥ 1`) Haar-Measure Irrep Character Orthogonality on `CompactSO (2 * k + 1)`**
stated directly for `LinearMap.trace ℂ _ (soOddGroupIrrep k lam O)`. -/
theorem compact_soOdd_haar_irrep_char_orthogonality {k : ℕ} (hk : 1 ≤ k) {lam₁ lam₂ : Fin k → ℕ}
    (h₁ : Antitone lam₁) (h₂ : Antitone lam₂) :
    ∫ O : CompactSO (2 * k + 1),
      LinearMap.trace ℂ (soOddGroupIrrepSpace k lam₁) (soOddGroupIrrep k lam₁ O) *
        star (LinearMap.trace ℂ (soOddGroupIrrepSpace k lam₂) (soOddGroupIrrep k lam₂ O)) ∂(soOddHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  simp_rw [← soOddClassChar_eq_groupIrrep_trace hk h₁, ← soOddClassChar_eq_groupIrrep_trace hk h₂]
  exact compact_soOdd_haar_schur_orthogonality hk h₁ h₂

/-! ### 4. All-Rank Vector/Adjoint Corollaries, `k = 1, 2, 3` Sanity Checks, and Master Theorem -/

/-- Dominant highest weight `(1, 0, …, 0)` of the vector representation of `CompactSO (2 * k + 1)`. -/
def soOddVecPart (k : ℕ) : Fin k → ℕ := fun i => if i.1 = 0 then 1 else 0
/-- Dominant highest weight `(1, 1, 0, …, 0)` (or `(1)` for `k = 1`) of the adjoint representation. -/
def soOddAdjPart (k : ℕ) : Fin k → ℕ := fun i => if i.1 < 2 then 1 else 0

private lemma soOddVecPart_antitone (k : ℕ) : Antitone (soOddVecPart k) := fun i j hij => by unfold soOddVecPart; have : i.1 ≤ j.1 := hij; split_ifs <;> omega
private lemma soOddAdjPart_antitone (k : ℕ) : Antitone (soOddAdjPart k) := fun i j hij => by unfold soOddAdjPart; have : i.1 ≤ j.1 := hij; split_ifs <;> omega

/-- All-rank vector character identification: `soOddClassChar k (soOddVecPart k) O = Tr(O)`. -/
theorem soOddClassChar_vec {k : ℕ} (hk : 1 ≤ k) (O : CompactSO (2 * k + 1)) :
    soOddClassChar k (soOddVecPart k) O = (O.1.1.trace : ℂ) := by
  have htr_conj (h g : CompactSO (2 * k + 1)) : ((h * g * h⁻¹).1.1.trace : ℂ) = (g.1.1.trace : ℂ) := by
    change ((h.1.1 * g.1.1 * h.1.1ᵀ).trace : ℂ) = _; rw [Matrix.trace_mul_cycle, orth_T_mul h.1, Matrix.one_mul]
  have htr_cont : Continuous (fun g : CompactSO (2 * k + 1) => (g.1.1.trace : ℂ)) :=
    Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp (continuous_compactSO_val (2 * k + 1)))
  have htorus (θ : Fin k → ℝ) : soOddClassChar k (soOddVecPart k) (soOddTorus k θ) = ((soOddTorus k θ).1.1.trace : ℂ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => soOddClassChar k (soOddVecPart k) (soOddTorus k φ) - ((soOddTorus k φ).1.1.trace : ℂ)) :=
      ((continuous_soOddClassChar k _).comp (continuous_soOddTorus k)).sub (htr_cont.comp (continuous_soOddTorus k))
    refine sub_eq_zero.mp (eq_zero_of_soOddWeylDenom_mul_eq_zero' k hG (fun φ => ?_) θ)
    have hw : (fun i : Fin k => soOddVecPart k i + soOddRhoWeight k i) = soOddVecWeight k := funext fun i => by
      unfold soOddVecPart soOddRhoWeight soOddVecWeight; split_ifs <;> omega
    have hbr := soOdd_vec_weylAlt_bridge k hk φ; rw [char_soVecGroupRep] at hbr
    rw [mul_sub, soOddWeylDenom_mul_soOddClassChar, hw, hbr, sub_self]
  obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus k O
  rw [← soOddClassChar_conj k _ h O, ← htr_conj h O, hh]; exact htorus θ

private lemma two_mul_soFinsetElemSymm_two {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    2 * soFinsetElemSymm S x 2 = (∑ a ∈ S, x a) ^ 2 - ∑ a ∈ S, x a ^ 2 := by
  induction S using Finset.induction with
  | empty => rw [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
      have he1 : soFinsetElemSymm s x 1 = ∑ b ∈ s, x b := by unfold soFinsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]; simp
      rw [soFinsetElemSymm_insert ha x 1, mul_add, ih, he1, Finset.sum_insert ha, Finset.sum_insert ha]; ring

private lemma soBlockAppend_mul' {m n : ℕ} (A₁ A₂ : CompactSO m) (B₁ B₂ : CompactSO n) :
    soBlockAppend A₁ B₁ * soBlockAppend A₂ B₂ = soBlockAppend (A₁ * A₂) (B₁ * B₂) :=
  Subtype.ext <| Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₁.1.1 0 0 B₁.1.1) *
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₂.1.1 0 0 B₂.1.1) = _
    rw [← map_mul, Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl

private lemma soEvenTorus_sq : ∀ (k : ℕ) (θ : Fin k → ℝ), soEvenTorus k θ * soEvenTorus k θ = soEvenTorus k (fun i => 2 * θ i)
  | 0, _ => by simp [soEvenTorus]
  | k + 1, θ => by
      have hrot (t : ℝ) : rot2SO t * rot2SO t = rot2SO (2 * t) := Subtype.ext <| Subtype.ext <| by
        change (rot2SO t).1.1 * (rot2SO t).1.1 = (rot2SO (2 * t)).1.1
        ext i j; fin_cases i <;> fin_cases j <;> simp [rot2SO, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul', Real.sin_two_mul] <;> ring
      rw [soEvenTorus, soEvenTorus, soBlockAppend_mul', soEvenTorus_sq k, hrot]; rfl

private lemma soOddElemSymmNat_two_eq_adj {k : ℕ} (O : CompactSO (2 * k + 1)) :
    soOddElemSymmNat k O 2 = ((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ) := by
  obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus k O
  have hadj_conj : LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) (h * O * h⁻¹)) =
      LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) := by
    rw [(soAdjGroupRep (2 * k + 1)).map_mul, (soAdjGroupRep (2 * k + 1)).map_mul, LinearMap.trace_mul_cycle,
      ← (soAdjGroupRep (2 * k + 1)).map_mul, inv_mul_cancel, (soAdjGroupRep (2 * k + 1)).map_one, one_mul]
  rw [← soOddElemSymmNat_conj k h O 2, ← hadj_conj, hh, char_soAdjGroupRep, soOddElemSymmNat_torus]
  have hsum1 : ∑ a : SOOddEigIdx k, soOddEigVal k θ a = ((soOddTorus k θ).1.1.trace : ℂ) := by
    have ht := soOddTorus_trace k θ; rw [char_soVecGroupRep] at ht; rw [ht]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← Finset.sum_add_distrib]
    simp only [soOddEigVal]; rw [add_comm _ (1 : ℂ)]
  have hsq : (soOddTorus k θ).1.1 * (soOddTorus k θ).1.1 = (soOddTorus k (fun i => 2 * θ i)).1.1 :=
    congrArg (fun g : CompactSO (2 * k + 1) => g.1.1)
      (show soOddTorus k θ * soOddTorus k θ = soOddTorus k (fun i => 2 * θ i) by unfold soOddTorus; rw [soBlockAppend_mul', soEvenTorus_sq, mul_one])
  have hsum2 : ∑ a : SOOddEigIdx k, soOddEigVal k θ a ^ 2 = (((soOddTorus k θ).1.1 * (soOddTorus k θ).1.1).trace : ℂ) := by
    have ht2 := soOddTorus_trace k (fun i => 2 * θ i); rw [char_soVecGroupRep] at ht2; rw [hsq, ht2]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), ← Finset.sum_add_distrib]
    simp only [soOddEigVal, one_pow]; rw [add_comm _ (1 : ℂ)]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, sq, eSO_mul, eSO_mul]; congr 1 <;> (unfold eSO; congr 1; push_cast; ring)
  have h2 := two_mul_soFinsetElemSymm_two (Finset.univ : Finset (SOOddEigIdx k)) (soOddEigVal k θ)
  rw [hsum1, hsum2] at h2; rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]; linear_combination h2 / 2

/-- All-rank adjoint character identification: `soOddClassChar k (soOddAdjPart k) O = Tr(Ad_O)`. -/
theorem soOddClassChar_adj {k : ℕ} (hk : 1 ≤ k) (O : CompactSO (2 * k + 1)) :
    soOddClassChar k (soOddAdjPart k) O = ((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ) := by
  rw [← soOddElemSymmNat_two_eq_adj O]
  by_cases hk1 : k = 1
  · subst hk1
    rw [show soOddAdjPart 1 = soOddVecPart 1 from funext fun i => by fin_cases i; rfl,
      show soOddElemSymmNat 1 O 2 = soOddElemSymmNat 1 O 1 from by simpa using soOddElemSymmNat_palin 1 O 1 (by omega)]
    simp only [soOddClassChar, soOddVecPart, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_zero, sub_zero, add_zero, soOddCompleteHomogInt]
    norm_num; unfold soOddCompleteHomog; rw [Fin.sum_univ_one]; simp [soOddCompleteHomog]
  · have hk2 : 2 ≤ k := by omega
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
      soOddCompleteHomogInt k O ((soOddAdjPart k i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
      soOddCompleteHomogInt k O ((soOddAdjPart k i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)
    let b : Fin k → ℕ := fun i => if i.1 < 2 then 0 else i.1
    have hbt : M.BlockTriangular b := fun i j hij => by
      have hi2 : ¬ i.1 < 2 := by dsimp [b] at hij; split_ifs at hij <;> omega
      have hji : j.1 < i.1 := by dsimp [b] at hij; split_ifs at hij <;> omega
      simp only [M, Matrix.of_apply, soOddAdjPart, hi2, ↓reduceIte, Nat.cast_zero, soOddCompleteHomogInt,
        if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) + (j.1 : ℤ)), if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (j.1 : ℤ) - 2), sub_self]
    change M.det = soOddElemSymmNat k O 2; rw [Matrix.BlockTriangular.det hbt]
    have h0mem : (0 : ℕ) ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [b]⟩
    rw [← Finset.mul_prod_erase _ _ h0mem]
    have hrest : ∏ m ∈ (Finset.univ.image b).erase 0, (M.toSquareBlock b m).det = 1 :=
      Finset.prod_eq_one fun m hm => by
        obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm).2
        have hi₀ : ¬ i₀.1 < 2 := fun h => by have hne := (Finset.mem_erase.mp hm).1; dsimp [b] at hne; rw [if_pos h] at hne; exact hne rfl
        let _ : Unique {i : Fin k // b i = b i₀} :=
          ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by dsimp [b] at hj; split_ifs at hj <;> omega))⟩
        rw [Matrix.det_unique]; change M i₀ i₀ = 1
        simp only [M, Matrix.of_apply, soOddAdjPart, hi₀, ↓reduceIte, Nat.cast_zero, soOddCompleteHomogInt,
          show (0 : ℤ) - (i₀.1 : ℤ) + (i₀.1 : ℤ) = 0 by ring, le_refl, ↓reduceIte, Int.toNat_zero, soOddCompleteHomog,
          if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i₀.1 : ℤ) - (i₀.1 : ℤ) - 2), sub_zero]
    rw [hrest, mul_one]
    let e2 : Fin 2 ≃ {i : Fin k // b i = 0} :=
      { toFun := fun r => ⟨⟨r.1, by omega⟩, by dsimp [b]; rw [if_pos r.isLt]⟩
        invFun := fun i => ⟨i.1.1, by have h := i.2; dsimp [b] at h; split_ifs at h with hlt; exact hlt; omega⟩
        left_inv := fun _ => Fin.ext rfl
        right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
    rw [← Matrix.det_reindex_self e2.symm, show (M.toSquareBlock b 0).reindex e2.symm e2.symm =
      Matrix.of (fun r c : Fin 2 => M ⟨r.1, by omega⟩ ⟨c.1, by omega⟩) from rfl, Matrix.det_fin_two]
    have hh0 : soOddCompleteHomog k O 0 = 1 := by simp [soOddCompleteHomog]
    have hh1 : soOddCompleteHomog k O 1 = soOddElemSymmNat k O 1 := by unfold soOddCompleteHomog; rw [Fin.sum_univ_one]; simp [hh0]
    have hh2 : soOddCompleteHomog k O 2 = soOddElemSymmNat k O 1 ^ 2 - soOddElemSymmNat k O 2 := by
      unfold soOddCompleteHomog; rw [Fin.sum_univ_two]; simp [hh0, hh1]; ring
    simp only [M, Matrix.of_apply, soOddAdjPart, Fin.val_zero, Fin.val_one, show 0 < 2 by decide, show 1 < 2 by decide,
      ↓reduceIte, Nat.cast_one, Nat.cast_zero, soOddCompleteHomogInt]
    norm_num; simp only [show (2 : ℤ).toNat = 2 by decide, hh0, hh1, hh2]; ring

/-- All-rank (`k ≥ 1`) concrete Haar integrals on `CompactSO (2 * k + 1)`:
`∫ 1 = 1`, `∫ Tr(O) = 0`, `∫ (Tr O)^2 = 1`, `∫ χ_adj = 0`, and `∫ |χ_adj|^2 = 1`. -/
theorem compact_soOdd_haar_weyl_sanity {k : ℕ} (hk : 1 ≤ k) :
    (∫ _ : CompactSO (2 * k + 1), (1 : ℂ) ∂(soOddHaarMeasure k) = 1) ∧
    (∫ O : CompactSO (2 * k + 1), (O.1.1.trace : ℂ) ∂(soOddHaarMeasure k) = 0) ∧
    (∫ O : CompactSO (2 * k + 1), (O.1.1.trace : ℂ) ^ 2 ∂(soOddHaarMeasure k) = 1) ∧
    (∫ O : CompactSO (2 * k + 1), ((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ) ∂(soOddHaarMeasure k) = 0) ∧
    (∫ O : CompactSO (2 * k + 1), ((‖((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soOddHaarMeasure k) = 1) := by
  have hvec_ne : soOddVecPart k ≠ 0 := fun h => by have := congrFun h ⟨0, hk⟩; simp [soOddVecPart] at this
  have hadj_ne : soOddAdjPart k ≠ 0 := fun h => by have := congrFun h ⟨0, hk⟩; simp [soOddAdjPart] at this
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by simp_rw [← soOddClassChar_vec hk]; rw [soOdd_haar_integral_classChar hk (soOddVecPart_antitone k), if_neg hvec_ne],
    by have hsq (O : CompactSO (2 * k + 1)) : (O.1.1.trace : ℂ) ^ 2 = soOddClassChar k (soOddVecPart k) O * star (soOddClassChar k (soOddVecPart k) O) := by
         rw [soOddClassChar_vec hk O, Complex.star_def, Complex.conj_ofReal, sq]
       simp_rw [hsq]; rw [compact_soOdd_haar_schur_orthogonality hk (soOddVecPart_antitone k) (soOddVecPart_antitone k), if_pos rfl],
    by simp_rw [← soOddClassChar_adj hk]; rw [soOdd_haar_integral_classChar hk (soOddAdjPart_antitone k), if_neg hadj_ne],
    by have hns (O : CompactSO (2 * k + 1)) :
         ((‖((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
           soOddClassChar k (soOddAdjPart k) O * star (soOddClassChar k (soOddAdjPart k) O) := by
         rw [soOddClassChar_adj hk O, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
       simp_rw [hns]; rw [compact_soOdd_haar_schur_orthogonality hk (soOddAdjPart_antitone k) (soOddAdjPart_antitone k), if_pos rfl]⟩

/-- Concrete `k = 1` (`SO(3)`), `k = 2` (`SO(5)`), and `k = 3` (`SO(7)`) Haar sanity bundle. -/
theorem compact_soOdd_haar_weyl_sanity_1_2_3 :
    ((∫ _ : CompactSO 3, (1 : ℂ) ∂(soOddHaarMeasure 1) = 1) ∧ (∫ O : CompactSO 3, (O.1.1.trace : ℂ) ∂(soOddHaarMeasure 1) = 0) ∧
     (∫ O : CompactSO 3, (O.1.1.trace : ℂ) ^ 2 ∂(soOddHaarMeasure 1) = 1) ∧
     (∫ O : CompactSO 3, ((LinearMap.trace ℝ (soAdjSpace 3) (soAdjGroupRep 3 O) : ℝ) : ℂ) ∂(soOddHaarMeasure 1) = 0) ∧
     (∫ O : CompactSO 3, ((‖((LinearMap.trace ℝ (soAdjSpace 3) (soAdjGroupRep 3 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soOddHaarMeasure 1) = 1)) ∧
    ((∫ _ : CompactSO 5, (1 : ℂ) ∂(soOddHaarMeasure 2) = 1) ∧ (∫ O : CompactSO 5, (O.1.1.trace : ℂ) ∂(soOddHaarMeasure 2) = 0) ∧
     (∫ O : CompactSO 5, (O.1.1.trace : ℂ) ^ 2 ∂(soOddHaarMeasure 2) = 1) ∧
     (∫ O : CompactSO 5, ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 O) : ℝ) : ℂ) ∂(soOddHaarMeasure 2) = 0) ∧
     (∫ O : CompactSO 5, ((‖((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soOddHaarMeasure 2) = 1)) ∧
    ((∫ _ : CompactSO 7, (1 : ℂ) ∂(soOddHaarMeasure 3) = 1) ∧ (∫ O : CompactSO 7, (O.1.1.trace : ℂ) ∂(soOddHaarMeasure 3) = 0) ∧
     (∫ O : CompactSO 7, (O.1.1.trace : ℂ) ^ 2 ∂(soOddHaarMeasure 3) = 1) ∧
     (∫ O : CompactSO 7, ((LinearMap.trace ℝ (soAdjSpace 7) (soAdjGroupRep 7 O) : ℝ) : ℂ) ∂(soOddHaarMeasure 3) = 0) ∧
     (∫ O : CompactSO 7, ((‖((LinearMap.trace ℝ (soAdjSpace 7) (soAdjGroupRep 7 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soOddHaarMeasure 3) = 1)) :=
  ⟨compact_soOdd_haar_weyl_sanity (k := 1) (by omega), compact_soOdd_haar_weyl_sanity (k := 2) (by omega), compact_soOdd_haar_weyl_sanity (k := 3) (by omega)⟩

/-- **Master Theorem for All-Rank (`k ≥ 1`) Compact `SO(2k + 1)` (`B_k`) Mathlib Haar-Measure Weyl
Integration and Schur Character Orthogonality:** bundles Haar uniqueness, global Jacobi–Trudi vs.
irrep character identification, complex and real Haar-measure Weyl integration, Schur character
orthogonality (for both `soOddClassChar` and `soOddGroupIrrep`), and the vector/adjoint checks. -/
theorem compact_soOdd_haar_weyl_integration_master {k : ℕ} (hk : 1 ≤ k) :
    (∀ μ : Measure (CompactSO (2 * k + 1)), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = soOddHaarMeasure k) ∧
    (∀ (lam : Fin k → ℕ), Antitone lam → ∀ O : CompactSO (2 * k + 1),
      soOddClassChar k lam O = LinearMap.trace ℂ (soOddGroupIrrepSpace k lam) (soOddGroupIrrep k lam O)) ∧
    (∀ (f : CompactSO (2 * k + 1) → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k) = soOddWeylHaar k (fun θ => f (soOddTorus k θ))) ∧
    (∀ (f : CompactSO (2 * k + 1) → ℝ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ O : CompactSO (2 * k + 1), f O ∂(soOddHaarMeasure k) = soOddWeylHaarReal k (fun θ => f (soOddTorus k θ))) ∧
    (∀ (lam₁ lam₂ : Fin k → ℕ), Antitone lam₁ → Antitone lam₂ →
      ∫ O : CompactSO (2 * k + 1), soOddClassChar k lam₁ O * star (soOddClassChar k lam₂ O) ∂(soOddHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    (∀ (lam₁ lam₂ : Fin k → ℕ), Antitone lam₁ → Antitone lam₂ →
      ∫ O : CompactSO (2 * k + 1),
        LinearMap.trace ℂ (soOddGroupIrrepSpace k lam₁) (soOddGroupIrrep k lam₁ O) *
          star (LinearMap.trace ℂ (soOddGroupIrrepSpace k lam₂) (soOddGroupIrrep k lam₂ O)) ∂(soOddHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    ((∫ _ : CompactSO (2 * k + 1), (1 : ℂ) ∂(soOddHaarMeasure k) = 1) ∧
     (∫ O : CompactSO (2 * k + 1), (O.1.1.trace : ℂ) ∂(soOddHaarMeasure k) = 0) ∧
     (∫ O : CompactSO (2 * k + 1), (O.1.1.trace : ℂ) ^ 2 ∂(soOddHaarMeasure k) = 1) ∧
     (∫ O : CompactSO (2 * k + 1), ((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ) ∂(soOddHaarMeasure k) = 0) ∧
     (∫ O : CompactSO (2 * k + 1), ((‖((LinearMap.trace ℝ (soAdjSpace (2 * k + 1)) (soAdjGroupRep (2 * k + 1) O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soOddHaarMeasure k) = 1)) :=
  ⟨fun μ _ _ => soOddHaarMeasure_unique k μ, fun _ hlam O => soOddClassChar_eq_groupIrrep_trace hk hlam O,
   compact_soOdd_haar_weyl_integration hk, compact_soOdd_haar_weyl_integration_real hk,
   fun _ _ h₁ h₂ => compact_soOdd_haar_schur_orthogonality hk h₁ h₂,
   fun _ _ h₁ h₂ => compact_soOdd_haar_irrep_char_orthogonality hk h₁ h₂,
   compact_soOdd_haar_weyl_sanity hk⟩

end
end EverythingIsALie.CompactLie