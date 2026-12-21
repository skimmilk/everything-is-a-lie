/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.TemporalTransfer

/-!
# `SU(2)` Plaquette Character Coefficients, Modified Bessel Series, and Strong-Coupling Bounds

Provides real-valued spin-`n/2` characters on `CompactSU 2` with conjugation/inversion invariance
and Haar orthogonality, the modified Bessel power series `besselI` and Jacobi–Anger cosine
expansion `exp(β cos θ) = I_0(β) + ∑_{m ≥ 1} 2 I_m(β) cos(m θ)`, exact Weyl-integral and Bessel
formulas for the single-plaquette character coefficients `c_n(β)` and dimension-normalized ratios
`a_n(β) = c_n(β) / ((n + 1) c_0(β)) = I_{n+1}(β) / I_1(β)`, sharp factorial decay bounds, and
elementary strong-coupling summability bounds vanishing as `β → 0⁺`.
-/

namespace EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal MeasureTheory
noncomputable section

lemma hasSum_real_exp (x : ℝ) : HasSum (fun q : ℕ => x ^ q / (q.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
lemma integral_ofReal_su2 (f : CompactSU 2 → ℝ) :
    ∫ g, (f g : ℂ) ∂su2HaarMeasure = ((∫ g, f g ∂su2HaarMeasure : ℝ) : ℂ) := integral_ofReal

/-! ### 1. Real-Valued `SU(2)` Group Characters and Haar Inversion Invariance -/

/-- Real-valued spin-`n/2` irreducible character `χ_n(U) = Re(Tr ρ_{n/2}(U))` on `CompactSU 2`. -/
def su2CharOnGroup (n : ℕ) (U : CompactSU 2) : ℝ := (su2SpinGroupChar n U).re
lemma su2CharOnGroup_coe (n : ℕ) (U : CompactSU 2) : (su2CharOnGroup n U : ℂ) = su2SpinGroupChar n U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  rw [su2CharOnGroup, ← su2SpinGroupChar_conj n U h, hh, su2SpinGroupChar, ← su2SpinCharReal_coe, Complex.ofReal_re]
lemma continuous_su2CharOnGroup (n : ℕ) : Continuous (su2CharOnGroup n) :=
  Complex.continuous_re.comp (continuous_su2SpinGroupChar n)
lemma su2CharOnGroup_torus (n : ℕ) (θ : ℝ) : su2CharOnGroup n (su2Torus θ) = su2SpinCharReal n θ := rfl
/-- Conjugation invariance `χ_n(V U V⁻¹) = χ_n(U)` of `su2CharOnGroup`. -/
theorem su2CharOnGroup_conj (n : ℕ) (U V : CompactSU 2) :
    su2CharOnGroup n (V * U * V⁻¹) = su2CharOnGroup n U := by
  simp only [su2CharOnGroup, su2SpinGroupChar_conj]
lemma su2CharOnGroup_zero (U : CompactSU 2) : su2CharOnGroup 0 U = 1 := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  rw [← su2CharOnGroup_conj 0 U h, hh, su2CharOnGroup, su2SpinGroupChar, su2SpinGroupRep_char_torus]; simp
lemma su2CharOnGroup_one (U : CompactSU 2) : su2CharOnGroup 1 U = (U.1.trace).re := by
  rw [su2CharOnGroup, ← char_suFundGroupRep_two_eq_spin1, char_suFundGroupRep]
private lemma su2Torus_inv (θ : ℝ) : (su2Torus θ)⁻¹ = su2Torus (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [← su2Torus_add, add_neg_cancel, su2Torus_zero])

private lemma su2SpinCharReal_neg (n : ℕ) (θ : ℝ) : su2SpinCharReal n (-θ) = su2SpinCharReal n θ := by
  apply Complex.ofReal_injective
  rw [su2SpinCharReal_coe, su2SpinCharReal_coe, su2SpinGroupRep_char_torus, su2SpinGroupRep_char_torus]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have hle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hcast : (((Fin.revPerm k : Fin (n + 1)) : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  congr 1; rw [hcast]; push_cast; ring

/-- Inversion invariance `χ_n(U⁻¹) = χ_n(U)` of every spin-`n/2` `SU(2)` character. -/
theorem su2CharOnGroup_inv (n : ℕ) (U : CompactSU 2) : su2CharOnGroup n U⁻¹ = su2CharOnGroup n U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  have hinv : h * U⁻¹ * h⁻¹ = su2Torus (-(Real.arccos (U.1 0 0).re)) := by rw [← su2Torus_inv, ← hh]; group
  rw [← su2CharOnGroup_conj n U⁻¹ h, hinv, ← su2CharOnGroup_conj n U h, hh,
    su2CharOnGroup_torus, su2CharOnGroup_torus, su2SpinCharReal_neg]

/-- Uniform pointwise character bound `|χ_n(U)| ≤ n + 1`. -/
theorem abs_su2CharOnGroup_le (n : ℕ) (U : CompactSU 2) : |su2CharOnGroup n U| ≤ (n : ℝ) + 1 := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  rw [← su2CharOnGroup_conj n U h, hh]
  have hnorm : |su2CharOnGroup n (su2Torus (Real.arccos (U.1 0 0).re))| =
      ‖su2SpinGroupChar n (su2Torus (Real.arccos (U.1 0 0).re))‖ := by
    rw [← su2CharOnGroup_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, su2SpinGroupChar, su2SpinGroupRep_char_torus]
  calc ‖∑ k : Fin (n + 1), Complex.exp (((n : ℤ) - 2 * (k : ℤ)) *
        ((Real.arccos (U.1 0 0).re : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ k : Fin (n + 1), ‖Complex.exp (((n : ℤ) - 2 * (k : ℤ)) *
        ((Real.arccos (U.1 0 0).re : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ _k : Fin (n + 1), (1 : ℝ) := Finset.sum_congr rfl fun k _ => by
        rw [show (((n : ℤ) - 2 * (k : ℤ)) * ((Real.arccos (U.1 0 0).re : ℝ) : ℂ) * Complex.I) =
            ((((n : ℤ) - 2 * (k : ℤ)) * Real.arccos (U.1 0 0).re : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    _ = (n : ℝ) + 1 := by simp

lemma abs_su2SpinCharReal_le (n : ℕ) (θ : ℝ) : |su2SpinCharReal n θ| ≤ (n : ℝ) + 1 :=
  abs_su2CharOnGroup_le n (su2Torus θ)

/-- Telescoping identity `χ_{n+2}(θ) - χ_n(θ) = 2 cos((n + 2) θ)` on the maximal torus. -/
lemma su2SpinCharReal_add_two_sub (n : ℕ) (θ : ℝ) :
    su2SpinCharReal (n + 2) θ - su2SpinCharReal n θ = 2 * Real.cos (((n + 2 : ℕ) : ℝ) * θ) := by
  apply Complex.ofReal_injective; push_cast
  rw [su2SpinCharReal_coe, su2SpinCharReal_coe, su2SpinGroupRep_char_torus,
    su2SpinGroupRep_char_torus, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hmid : (∑ x : Fin (n + 1), Complex.exp ((((n + 2 : ℕ) : ℤ) - 2 * ((x.castSucc.succ : Fin (n + 3)) : ℤ)) *
      (θ : ℂ) * Complex.I)) =
      ∑ k : Fin (n + 1), Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) :=
    Finset.sum_congr rfl fun k _ => by congr 1; simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  have h0 : ((((n + 2 : ℕ) : ℤ) - 2 * ((0 : Fin (n + 3)) : ℤ)) : ℂ) * (θ : ℂ) * Complex.I =
      ((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by simp
  have hlast : ((((n + 2 : ℕ) : ℤ) - 2 * ((((Fin.last (n + 1)).succ : Fin (n + 3)) : ℕ) : ℤ)) : ℂ) *
      (θ : ℂ) * Complex.I = -(((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    simp only [Fin.val_succ, Fin.val_last]; push_cast; ring
  have hcos : 2 * Complex.cos ((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) =
      Complex.exp (((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.cos, neg_mul]; ring
  rw [hmid, h0, hlast, show ((n : ℂ) + 2) * (θ : ℂ) = ((((n + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) by push_cast; ring, hcos]
  ring

private lemma su2HaarMeasure_map_inv :
    Measure.map (Inv.inv : CompactSU 2 → CompactSU 2) su2HaarMeasure = su2HaarMeasure := by
  have : IsProbabilityMeasure (Measure.map (Inv.inv : CompactSU 2 → CompactSU 2) su2HaarMeasure) :=
    Measure.isProbabilityMeasure_map continuous_inv.aemeasurable
  have : Measure.IsMulLeftInvariant (Measure.map (Inv.inv : CompactSU 2 → CompactSU 2) su2HaarMeasure) := ⟨fun g => by
    rw [Measure.map_map (continuous_const_mul g).measurable continuous_inv.measurable,
      show (fun x : CompactSU 2 => g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : CompactSU 2 => x * g⁻¹) from
        funext fun x => by simp [mul_inv_rev],
      ← Measure.map_map continuous_inv.measurable (continuous_mul_const g⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self g⁻¹]⟩
  have : Measure.IsHaarMeasure (Measure.map (Inv.inv : CompactSU 2 → CompactSU 2) su2HaarMeasure) :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
      (by simp [Set.univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])
  exact su2HaarMeasure_unique _

lemma integral_su2_inv (f : CompactSU 2 → ℝ) (hf : Continuous f) :
    ∫ g, f g⁻¹ ∂su2HaarMeasure = ∫ g, f g ∂su2HaarMeasure := by
  conv_rhs => rw [← su2HaarMeasure_map_inv]
  exact (integral_map continuous_inv.aemeasurable hf.aestronglyMeasurable).symm

/-- Exact Haar-measure character orthonormality `∫ χ_m(U) χ_n(U) dμ(U) = δ_{mn}` on `CompactSU 2`. -/
theorem integral_su2CharOnGroup_mul (m n : ℕ) :
    ∫ U, su2CharOnGroup m U * su2CharOnGroup n U ∂su2HaarMeasure = if m = n then 1 else 0 := by
  have hC := su2_haar_schur_character_orthogonality su2HaarMeasure m n
  have hfun : (fun U : CompactSU 2 => su2SpinGroupChar m U * star (su2SpinGroupChar n U)) =
      fun U => ((su2CharOnGroup m U * su2CharOnGroup n U : ℝ) : ℂ) := funext fun U => by
    rw [← su2CharOnGroup_coe, ← su2CharOnGroup_coe, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [hfun, integral_ofReal_su2] at hC
  exact Complex.ofReal_injective (by simpa [apply_ite Complex.ofReal] using hC)

/-! ### 2. Modified Bessel Series, Plaquette Character Coefficients, and Decay Bounds -/

/-- Modified Bessel function of the first kind `I_m(β) = ∑_{q=0}^∞ (β/2)^{2q+m} / (q! (q+m)!)`. -/
def besselI (m : ℕ) (β : ℝ) : ℝ :=
  ∑' q : ℕ, (β / 2) ^ (2 * q + m) / ((q.factorial : ℝ) * ((q + m).factorial : ℝ))

private lemma besselI_term_abs_le (m : ℕ) (β : ℝ) (q : ℕ) :
    |(β / 2) ^ (2 * q + m) / ((q.factorial : ℝ) * ((q + m).factorial : ℝ))| ≤
      (|β| / 2) ^ m / (m.factorial : ℝ) * ((β ^ 2 / 4) ^ q / (q.factorial : ℝ)) := by
  have hfac : (m.factorial : ℝ) ≤ ((q + m).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_add_left m q)
  have hqpos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have hmpos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hqmpos : (0 : ℝ) < ((q + m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (q + m))
  rw [abs_div, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (mul_pos hqpos hqmpos), pow_add, pow_mul,
    show (|β| / 2) ^ 2 = β ^ 2 / 4 by rw [div_pow, sq_abs]; norm_num]
  have hnum := div_le_div_of_nonneg_left (a := (β ^ 2 / 4) ^ q * (|β| / 2) ^ m) (by positivity)
    (mul_pos hqpos hmpos) (mul_le_mul_of_nonneg_left hfac hqpos.le)
  linarith [show (β ^ 2 / 4) ^ q * (|β| / 2) ^ m / ((q.factorial : ℝ) * (m.factorial : ℝ)) =
      (|β| / 2) ^ m / (m.factorial : ℝ) * ((β ^ 2 / 4) ^ q / (q.factorial : ℝ)) by ring]

lemma summable_besselI_term (m : ℕ) (β : ℝ) :
    Summable (fun q : ℕ => (β / 2) ^ (2 * q + m) / ((q.factorial : ℝ) * ((q + m).factorial : ℝ))) :=
  Summable.of_norm_bounded (g := fun q : ℕ => (|β| / 2) ^ m / (m.factorial : ℝ) * ((β ^ 2 / 4) ^ q / (q.factorial : ℝ)))
    ((hasSum_real_exp (β ^ 2 / 4)).summable.mul_left _)
    fun q => by rw [Real.norm_eq_abs]; exact besselI_term_abs_le m β q

/-- Sharp factorial upper bound `|I_m(β)| ≤ (|β|/2)^m / m! · exp(β²/4)` for all `m : ℕ`, `β : ℝ`. -/
theorem abs_besselI_le (m : ℕ) (β : ℝ) :
    |besselI m β| ≤ (|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4) := by
  have hsum := (hasSum_real_exp (β ^ 2 / 4)).mul_left ((|β| / 2) ^ m / (m.factorial : ℝ))
  calc |besselI m β|
      = ‖∑' q : ℕ, (β / 2) ^ (2 * q + m) / ((q.factorial : ℝ) * ((q + m).factorial : ℝ))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' q : ℕ, ‖(β / 2) ^ (2 * q + m) / ((q.factorial : ℝ) * ((q + m).factorial : ℝ))‖ :=
        norm_tsum_le_tsum_norm (summable_besselI_term m β).norm
    _ ≤ ∑' q : ℕ, (|β| / 2) ^ m / (m.factorial : ℝ) * ((β ^ 2 / 4) ^ q / (q.factorial : ℝ)) :=
        (summable_besselI_term m β).norm.tsum_le_tsum (fun q => by rw [Real.norm_eq_abs]; exact besselI_term_abs_le m β q) hsum.summable
    _ = (|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4) := hsum.tsum_eq

lemma besselI_ge_leading (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) : (β / 2) ^ m / (m.factorial : ℝ) ≤ besselI m β := by
  simpa [besselI] using (summable_besselI_term m β).le_tsum 0 (fun q _ => by positivity)

lemma besselI_pos (m : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < besselI m β :=
  lt_of_lt_of_le (by positivity) (besselI_ge_leading m hβ.le)

lemma besselI_neg (m : ℕ) (β : ℝ) : besselI m (-β) = (-1 : ℝ) ^ m * besselI m β := by
  unfold besselI; rw [← tsum_mul_left]; congr 1; funext q
  rw [neg_div, neg_pow, pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]; ring

private def intNatEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun
    | (Int.ofNat m, q) => (q + m, q)
    | (Int.negSucc m, q) => (q, q + m + 1)
  invFun pq := ((pq.1 : ℤ) - (pq.2 : ℤ), min pq.1 pq.2)
  left_inv := by
    rintro ⟨k, q⟩; cases k with
    | ofNat m =>
      ext <;> dsimp
      · omega
      · exact Nat.min_eq_right (Nat.le_add_right q m)
    | negSucc m =>
      ext <;> dsimp
      · change (q : ℤ) - ((q + m + 1 : ℕ) : ℤ) = Int.negSucc m; omega
      · exact Nat.min_eq_left (by omega)
  right_inv := by
    rintro ⟨p, q⟩; by_cases h : q ≤ p
    · have hk : (p : ℤ) - (q : ℤ) = Int.ofNat (p - q) := by rw [← Nat.cast_sub h]; rfl
      dsimp only; rw [hk, Nat.min_eq_right h]; change (q + (p - q), q) = (p, q); exact Prod.ext (by omega) rfl
    · have hk : (p : ℤ) - (q : ℤ) = Int.negSucc (q - p - 1) := by rw [Int.negSucc_eq]; omega
      dsimp only; rw [hk, Nat.min_eq_left (le_of_not_ge h)]; change (p, p + (q - p - 1) + 1) = (p, q); exact Prod.ext rfl (by omega)

private lemma intNatEquiv_ofNat (m q : ℕ) : intNatEquiv ((m : ℤ), q) = (q + m, q) := rfl
private lemma intNatEquiv_negSucc (m q : ℕ) : intNatEquiv (Int.negSucc m, q) = (q, q + m + 1) := rfl

private lemma hasSum_int_pair {F : ℤ → ℂ} {s : ℂ} (hF : HasSum F s)
    (hsumN : Summable (fun m : ℕ => if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ)))) :
    HasSum (fun m : ℕ => if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ))) s := by
  have hI : Filter.Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t; refine ⟨t.sup Int.natAbs, fun N hN x hx => Finset.mem_Icc.mpr ?_⟩
    have hle : x.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hx).trans hN
    have h1 : (x.natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast hle
    exact ⟨by linarith [neg_abs_le x, Int.natCast_natAbs x], by linarith [le_abs_self x, Int.natCast_natAbs x]⟩
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), F k =
      ∑ m ∈ Finset.range (N + 1), (if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ))) := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih,
        Finset.sum_range_succ (n := N + 1), if_neg (Nat.succ_ne_zero N)]; ring
  have ht : Filter.Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1),
      (if m = 0 then F 0 else F (m : ℤ) + F (-(m : ℤ)))) Filter.atTop (nhds s) := by
    simp_rw [← hpart]; exact hF.comp hI
  exact hsumN.hasSum_iff_tendsto_nat.mpr ((Filter.tendsto_add_atTop_iff_nat 1).mp ht)

/-- Exact Jacobi–Anger cosine expansion `exp(β cos θ) = I_0(β) + ∑_{m ≥ 1} 2 I_m(β) cos(m θ)`. -/
theorem hasSum_exp_cos_bessel (β θ : ℝ) :
    HasSum (fun m : ℕ => if m = 0 then besselI 0 β else 2 * besselI m β * Real.cos ((m : ℝ) * θ))
      (Real.exp (β * Real.cos θ)) := by
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
  have hw : ‖w‖ = 1 := by
    rw [show w = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp [w, neg_mul], Complex.norm_exp_ofReal_mul_I]
  have hf : HasSum (fun p : ℕ => (((β / 2 : ℝ) : ℂ) * z) ^ p / (p.factorial : ℂ)) (Complex.exp (((β / 2 : ℝ) : ℂ) * z)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) _
  have hg : HasSum (fun q : ℕ => (((β / 2 : ℝ) : ℂ) * w) ^ q / (q.factorial : ℂ)) (Complex.exp (((β / 2 : ℝ) : ℂ) * w)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) _
  have hfn : Summable (fun p : ℕ => ‖(((β / 2 : ℝ) : ℂ) * z) ^ p / (p.factorial : ℂ)‖) :=
    (hasSum_real_exp (|β| / 2)).summable.congr fun p => by
      simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        z, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hgn : Summable (fun q : ℕ => ‖(((β / 2 : ℝ) : ℂ) * w) ^ q / (q.factorial : ℂ)‖) :=
    (hasSum_real_exp (|β| / 2)).summable.congr fun q => by
      simp only [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        hw, mul_one, Complex.norm_natCast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_pq : Summable (fun pq : ℕ × ℕ =>
      ((((β / 2 : ℝ) : ℂ) * z) ^ pq.1 / (pq.1.factorial : ℂ)) *
      ((((β / 2 : ℝ) : ℂ) * w) ^ pq.2 / (pq.2.factorial : ℂ))) :=
    ((hfn.mul_of_nonneg hgn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun pq => (norm_mul _ _).symm).of_norm
  have hexp : Complex.exp (((β / 2 : ℝ) : ℂ) * z) * Complex.exp (((β / 2 : ℝ) : ℂ) * w) =
      ((Real.exp (β * Real.cos θ) : ℝ) : ℂ) := by
    rw [← Complex.exp_add, Complex.ofReal_exp]; congr 1
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, show (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I from rfl]
    simp only [z, w, neg_mul]; push_cast; ring
  have hZ := intNatEquiv.hasSum_iff.mpr (hexp ▸ hf.mul hg hsum_pq)
  have hfiber : ∀ k : ℤ, HasSum (fun q : ℕ =>
        ((((β / 2 : ℝ) : ℂ) * z) ^ (intNatEquiv (k, q)).1 / ((intNatEquiv (k, q)).1.factorial : ℂ)) *
        ((((β / 2 : ℝ) : ℂ) * w) ^ (intNatEquiv (k, q)).2 / ((intNatEquiv (k, q)).2.factorial : ℂ)))
      ((besselI k.natAbs β : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) := fun k => by
    have hbC := Complex.ofRealCLM.hasSum (summable_besselI_term k.natAbs β).hasSum
    refine (hbC.mul_right (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I))).congr_fun fun q => ?_
    cases k with
    | ofNat m =>
      simp only [Int.ofNat_eq_natCast, intNatEquiv_ofNat, Int.natAbs_natCast, Int.cast_natCast,
        Complex.ofRealCLM_apply, z, w, mul_pow, ← Complex.exp_nat_mul]
      rw [show ((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
          ((q + m : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) + (q : ℂ) * -((θ : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add]; push_cast
      rw [show 2 * q + m = (q + m) + q by omega, pow_add]; ring
    | negSucc m =>
      simp only [intNatEquiv_negSucc, Int.natAbs_negSucc, Complex.ofRealCLM_apply, z, w, mul_pow, ← Complex.exp_nat_mul]
      rw [show ((Int.negSucc m : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
          (q : ℂ) * ((θ : ℂ) * Complex.I) + ((q + m + 1 : ℕ) : ℂ) * -((θ : ℂ) * Complex.I) by
            simp only [Int.cast_negSucc]; push_cast; ring, Complex.exp_add]; push_cast
      rw [show 2 * q + (m + 1) = q + (q + m + 1) by omega, pow_add, show q + (m + 1) = q + m + 1 by omega]; ring
  have hZsum := hZ.prod_fiberwise hfiber
  have hsumN : Summable (fun m : ℕ => if m = 0 then (besselI 0 β : ℂ) * Complex.exp (((0 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
      else (besselI (m : ℤ).natAbs β : ℂ) * Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
        (besselI (-(m : ℤ)).natAbs β : ℂ) * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => 2 * ((|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4)))
      (((hasSum_real_exp (|β| / 2)).summable.mul_right _).mul_left 2) fun m => ?_
    have hb := abs_besselI_le m β
    by_cases hm : m = 0
    · subst hm; simp only [ite_true, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_nonneg (besselI 0 β)]
    · simp only [hm, ite_false, Int.natAbs_natCast, Int.natAbs_neg]
      have h1 : ‖(besselI m β : ℂ) * Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = |besselI m β| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have h2 : ‖(besselI m β : ℂ) * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ = |besselI m β| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = (((-(m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖_‖ ≤ ‖(besselI m β : ℂ) * Complex.exp (((m : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ +
            ‖(besselI m β : ℂ) * Complex.exp (((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ = 2 * |besselI m β| := by rw [h1, h2]; ring
        _ ≤ 2 * ((|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4)) := by linarith
  have hN : HasSum (fun m : ℕ => ((if m = 0 then besselI 0 β else 2 * besselI m β * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ))
      ((Real.exp (β * Real.cos θ) : ℝ) : ℂ) :=
    (hasSum_int_pair hZsum hsumN).congr_fun fun m => by
      by_cases hm : m = 0
      · subst hm; simp
      · simp only [hm, ite_false, Int.natAbs_natCast, Int.natAbs_neg, Int.cast_neg, Int.cast_natCast,
          Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos, Complex.ofReal_natCast, neg_mul]
        ring
  exact Complex.reCLM.hasSum hN

private lemma integral_cos_mul_cos_zero_pi (m k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if m = k then (if k = 0 then Real.pi else Real.pi / 2) else 0 := by
  have hcos : ∀ z : ℤ, ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((z : ℝ) * θ) = if z = 0 then Real.pi else 0 := fun z => by
    by_cases hz : z = 0
    · subst hz; simp
    · rw [if_neg hz, intervalIntegral.integral_comp_mul_left (f := Real.cos) (Int.cast_ne_zero.mpr hz),
        integral_cos, mul_zero, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero]
  have hrew : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ => (Real.cos ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) + Real.cos ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ)) / 2 :=
    funext fun θ => by
      rw [show ((((m : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) = (m : ℝ) * θ - (k : ℝ) * θ by push_cast; ring,
        show ((((m : ℤ) + (k : ℤ) : ℤ) : ℝ) * θ) = (m : ℝ) * θ + (k : ℝ) * θ by push_cast; ring,
        Real.cos_sub, Real.cos_add]; ring
  rw [hrew, intervalIntegral.integral_div,
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi),
    hcos ((m : ℤ) - (k : ℤ)), hcos ((m : ℤ) + (k : ℤ))]
  by_cases hmk : m = k
  · subst hmk; by_cases hk : m = 0
    · subst hk; simp
    · simp [hk, show ((m : ℤ) + (m : ℤ)) ≠ 0 by omega]
  · rw [if_neg hmk, if_neg (by omega : (m : ℤ) - (k : ℤ) ≠ 0), if_neg (by omega : (m : ℤ) + (k : ℤ) ≠ 0)]; ring

/-- Exact identity `∫_0^π exp(β cos θ) cos(k θ) dθ = π I_k(β)` for all `k : ℕ`, `β : ℝ`. -/
theorem besselInt_eq_pi_mul_besselI (k : ℕ) (β : ℝ) : besselInt k β = Real.pi * besselI k β := by
  let F : ℕ → ℝ → ℝ := fun m θ =>
    (if m = 0 then besselI 0 β else 2 * besselI m β * Real.cos ((m : ℝ) * θ)) * Real.cos ((k : ℝ) * θ)
  have hF_int : ∀ m, Integrable (F m) (volume.restrict (Set.Ioc 0 Real.pi)) := fun m =>
    (by by_cases hm : m = 0 <;> simp [F, hm] <;> fun_prop : Continuous (F m)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hdom : Summable (fun m : ℕ => Real.pi * (2 * ((|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4)))) :=
    (((hasSum_real_exp (|β| / 2)).summable.mul_right _).mul_left 2).mul_left Real.pi
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
      have hbound : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
          ‖F m θ‖ ≤ 2 * ((|β| / 2) ^ m / (m.factorial : ℝ) * Real.exp (β ^ 2 / 4)) := fun θ _ => by
        simp only [F, Real.norm_eq_abs]
        have hb := abs_besselI_le m β; have hc := Real.abs_cos_le_one ((k : ℝ) * θ)
        by_cases hm : m = 0
        · subst hm; simp only [ite_true, abs_mul]
          have h1 := mul_le_of_le_one_right (abs_nonneg (besselI 0 β)) hc
          nlinarith [abs_nonneg (besselI 0 β), hb]
        · simp only [hm, ite_false, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : |Real.cos ((m : ℝ) * θ)| * |Real.cos ((k : ℝ) * θ)| ≤ 1 :=
            mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) hc
          nlinarith [abs_nonneg (besselI m β), hb]
      simpa [setIntegral_const, Real.volume_real_Ioc_of_le Real.pi_pos.le, smul_eq_mul] using
        setIntegral_mono_on (hF_int m).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hbound)
      hdom
  rw [show (∫ θ in Set.Ioc (0 : ℝ) Real.pi, ∑' m : ℕ, F m θ) = besselInt k β by
    rw [besselInt, intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ =>
      ((hasSum_exp_cos_bessel β θ).mul_right (Real.cos ((k : ℝ) * θ))).tsum_eq)] at hhasSum
  have heval : ∀ m : ℕ, (if m = k then Real.pi * besselI k β else 0) = ∫ θ in Set.Ioc (0 : ℝ) Real.pi, F m θ := fun m => by
    symm; rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
    by_cases hm : m = 0
    · subst hm; simp only [F, ite_true, intervalIntegral.integral_const_mul]
      have h0 := integral_cos_mul_cos_zero_pi 0 k
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, one_mul] at h0
      rw [h0]
      by_cases hk : 0 = k
      · subst hk; simp; ring
      · simp [hk]
    · simp only [F, hm, ite_false]
      rw [show (fun θ => 2 * besselI m β * Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
          fun θ => (2 * besselI m β) * (Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) from funext fun _ => by ring,
        intervalIntegral.integral_const_mul, integral_cos_mul_cos_zero_pi m k]
      by_cases hmk : m = k
      · subst hmk; simp [hm]; ring
      · simp [hmk]
  exact (hhasSum.congr_fun heval).unique (hasSum_ite_eq k (Real.pi * besselI k β))

/-- Spin-`n/2` plaquette character coefficient `c_n(β) = ∫_{SU(2)} exp((β/2) Re Tr U) χ_n(U) dμ(U)`. -/
def plaqCharCoeff (n : ℕ) (β : ℝ) : ℝ := ∫ U, linkWeight β U * su2CharOnGroup n U ∂su2HaarMeasure

/-- Exact Weyl integration formula `c_n(β) = (2/π) ∫_0^π exp(β cos θ) sin((n+1) θ) sin θ dθ`. -/
theorem plaqCharCoeff_eq_weyl_integral (n : ℕ) (β : ℝ) :
    plaqCharCoeff n β = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      Real.exp (β * Real.cos θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
  have hC := su2_haar_weyl_integration_zero_pi su2HaarMeasure
    (fun g => ((linkWeight β g * su2CharOnGroup n g : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_linkWeight β).mul (continuous_su2CharOnGroup n)))
    (fun g h => by simp [linkWeight_conj, su2CharOnGroup_conj])
  rw [integral_ofReal_su2] at hC
  have hR : plaqCharCoeff n β = (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
      linkWeight β (su2Torus θ) * su2CharOnGroup n (su2Torus θ) * Real.sin θ ^ 2 := by
    apply Complex.ofReal_injective
    rw [plaqCharCoeff, hC, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
    congr 1; exact intervalIntegral.integral_congr fun θ _ => by push_cast; ring
  rw [hR]; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [linkWeight_torus, su2CharOnGroup_torus,
    show Real.exp (β * Real.cos θ) * su2SpinCharReal n θ * Real.sin θ ^ 2 =
      Real.exp (β * Real.cos θ) * (Real.sin θ * su2SpinCharReal n θ) * Real.sin θ by ring,
    su2_weyl_character_formula_real]

lemma plaqCharCoeff_zero (β : ℝ) : plaqCharCoeff 0 β = linkPartition β := by
  simp [plaqCharCoeff, su2CharOnGroup_zero, linkPartition]

/-- Exact Bessel difference formula `c_n(β) = I_n(β) - I_{n+2}(β)` for all `n : ℕ`, `β : ℝ`. -/
theorem plaqCharCoeff_eq_besselI_sub (n : ℕ) (β : ℝ) :
    plaqCharCoeff n β = besselI n β - besselI (n + 2) β := by
  rw [plaqCharCoeff_eq_weyl_integral]
  have hrew : (fun θ : ℝ => Real.exp (β * Real.cos θ) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ) =
      fun θ => (1 / 2 : ℝ) * (Real.exp (β * Real.cos θ) * Real.cos ((n : ℝ) * θ) -
        Real.exp (β * Real.cos θ) * Real.cos (((n + 2 : ℕ) : ℝ) * θ)) := funext fun θ => by
    rw [show (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
      show ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)
      ((by fun_prop : Continuous _).intervalIntegrable 0 Real.pi)]
  change (2 / Real.pi) * ((1 / 2 : ℝ) * (besselInt n β - besselInt (n + 2) β)) = _
  rw [besselInt_eq_pi_mul_besselI, besselInt_eq_pi_mul_besselI]; field_simp [Real.pi_ne_zero]

/-- Exact Bessel formula `c_n(β) = (2(n+1)/β) I_{n+1}(β)` for all `n : ℕ`, `β ≠ 0`. -/
theorem plaqCharCoeff_eq_besselI_of_ne_zero (n : ℕ) {β : ℝ} (hβ : β ≠ 0) :
    plaqCharCoeff n β = (2 * ((n : ℝ) + 1) / β) * besselI (n + 1) β := by
  rw [plaqCharCoeff_eq_weyl_integral, show (fun θ : ℝ => Real.exp (β * Real.cos θ) *
      Real.sin (((n + 1 : ℕ) : ℝ) * θ) * Real.sin θ) = fun θ => Real.exp (β * Real.cos θ) *
      Real.sin (((n : ℝ) + 1) * θ) * Real.sin θ from funext fun θ => by push_cast; rfl,
    integral_exp_cos_sin_mul_sin n hβ, besselInt_eq_pi_mul_besselI]; field_simp [Real.pi_ne_zero, hβ]

lemma plaqCharCoeff_neg (n : ℕ) (β : ℝ) : plaqCharCoeff n (-β) = (-1 : ℝ) ^ n * plaqCharCoeff n β := by
  rw [plaqCharCoeff_eq_besselI_sub, plaqCharCoeff_eq_besselI_sub, besselI_neg, besselI_neg,
    pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]; ring

theorem plaqCharCoeff_zero_pos (β : ℝ) : 0 < plaqCharCoeff 0 β := by
  rw [plaqCharCoeff_zero]; exact linkPartition_pos β

/-- Lower bound `c_n(β) ≥ (β/2)^n / n!` for all `β > 0` and `n : ℕ`. -/
theorem plaqCharCoeff_ge_leading (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    (β / 2) ^ n / (n.factorial : ℝ) ≤ plaqCharCoeff n β := by
  rw [plaqCharCoeff_eq_besselI_of_ne_zero n hβ.ne']
  have h2 := mul_le_mul_of_nonneg_left (besselI_ge_leading (n + 1) hβ.le) (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1) / β)
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have hsimp : (2 * ((n : ℝ) + 1) / β) * ((β / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) = (β / 2) ^ n / (n.factorial : ℝ) := by
    rw [hfac, pow_succ]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hβ.ne', hn, hnf]
  linarith

theorem plaqCharCoeff_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < plaqCharCoeff n β :=
  lt_of_lt_of_le (by positivity) (plaqCharCoeff_ge_leading n hβ)

/-- Non-perturbative lower bound `1 ≤ c_0(β)` for all `β ∈ ℝ`. -/
theorem plaqCharCoeff_zero_ge_one (β : ℝ) : 1 ≤ plaqCharCoeff 0 β := by
  rcases lt_trichotomy β 0 with hlt | rfl | hgt
  · have h := plaqCharCoeff_ge_leading 0 (neg_pos.mpr hlt); rw [plaqCharCoeff_neg] at h; simpa using h
  · rw [plaqCharCoeff_zero, linkPartition]; simp [linkWeight]
  · simpa using plaqCharCoeff_ge_leading 0 hgt

/-- Sharp factorial upper bound `|c_n(β)| ≤ (|β|/2)^n / n! · exp(β²/4)` for all `n : ℕ`, `β : ℝ`. -/
theorem abs_plaqCharCoeff_le (n : ℕ) (β : ℝ) :
    |plaqCharCoeff n β| ≤ (|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 4) := by
  have hpos_case : ∀ x : ℝ, 0 < x → plaqCharCoeff n x ≤ (x / 2) ^ n / (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := fun x hx => by
    rw [plaqCharCoeff_eq_besselI_sub]
    have hsub : besselI n x - besselI (n + 2) x ≤ besselI n x := by linarith [besselI_pos (n + 2) hx]
    simpa [abs_of_pos hx] using hsub.trans ((le_abs_self _).trans (abs_besselI_le n x))
  rcases lt_trichotomy β 0 with hlt | rfl | hgt
  · have h := hpos_case (-β) (neg_pos.mpr hlt); rw [plaqCharCoeff_neg] at h
    have hnn : 0 ≤ (-1 : ℝ) ^ n * plaqCharCoeff n β := by rw [← plaqCharCoeff_neg]; exact (plaqCharCoeff_pos n (neg_pos.mpr hlt)).le
    have habs : |plaqCharCoeff n β| = (-1 : ℝ) ^ n * plaqCharCoeff n β := by
      rw [← abs_of_nonneg hnn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    simpa [abs_of_neg hlt, neg_sq] using habs.le.trans h
  · rw [plaqCharCoeff_eq_besselI_sub]; simp only [abs_zero, zero_div, zero_pow_eq]
    have hb0 : ∀ k : ℕ, besselI (k + 1) 0 = 0 := fun k => by
      unfold besselI; simp_rw [show ∀ q : ℕ, ((0 : ℝ) / 2) ^ (2 * q + (k + 1)) / ((q.factorial : ℝ) * ((q + (k + 1)).factorial : ℝ)) = 0 from
        fun q => by simp]; exact tsum_zero
    cases n with
    | zero =>
      have h0 : besselI 0 0 = 1 := by unfold besselI; rw [tsum_eq_single 0 (fun q hq => by simp [hq])]; simp
      simp [h0, hb0 1]
    | succ m => simp [hb0 m, hb0 (m + 2)]
  · rw [abs_of_pos (plaqCharCoeff_pos n hgt), abs_of_pos hgt]; exact hpos_case β hgt

/-- Dimension-normalized plaquette character ratio `a_n(β) = c_n(β) / ((n + 1) c_0(β)) = I_{n+1}(β) / I_1(β)`. -/
def charRatio (n : ℕ) (β : ℝ) : ℝ := plaqCharCoeff n β / (((n : ℝ) + 1) * plaqCharCoeff 0 β)
lemma charRatio_eq_linkEigenvalue (n : ℕ) (β : ℝ) : charRatio n β = linkEigenvalue n β := by
  rw [charRatio, plaqCharCoeff_zero, plaqCharCoeff, linkEigenvalue]; rfl
lemma charRatio_zero (β : ℝ) : charRatio 0 β = 1 := by
  rw [charRatio_eq_linkEigenvalue]; exact linkEigenvalue_zero β
lemma charRatio_eq_besselI_div (n : ℕ) {β : ℝ} (hβ : β ≠ 0) : charRatio n β = besselI (n + 1) β / besselI 1 β := by
  rw [charRatio_eq_linkEigenvalue, linkEigenvalue_eq_besselRatio n hβ,
    besselInt_eq_pi_mul_besselI, besselInt_eq_pi_mul_besselI, mul_div_mul_left _ _ Real.pi_ne_zero]
lemma charRatio_pos (n : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < charRatio n β :=
  div_pos (plaqCharCoeff_pos n hβ) (mul_pos (by positivity) (plaqCharCoeff_zero_pos β))

/-- Sharp factorial upper bound `|a_n(β)| ≤ (|β|/2)^n / (n+1)! · exp(β²/4)` for all `n : ℕ`, `β : ℝ`. -/
theorem abs_charRatio_le (n : ℕ) (β : ℝ) :
    |charRatio n β| ≤ (|β| / 2) ^ n / ((n + 1).factorial : ℝ) * Real.exp (β ^ 2 / 4) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc0 : (1 : ℝ) ≤ plaqCharCoeff 0 β := plaqCharCoeff_zero_ge_one β
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  rw [charRatio, abs_div, abs_mul, abs_of_pos hn1, abs_of_pos (lt_of_lt_of_le zero_lt_one hc0)]
  calc |plaqCharCoeff n β| / (((n : ℝ) + 1) * plaqCharCoeff 0 β)
      ≤ |plaqCharCoeff n β| / ((n : ℝ) + 1) := div_le_div_of_nonneg_left (abs_nonneg _) hn1 (le_mul_of_one_le_right hn1.le hc0)
    _ ≤ ((|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 4)) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (abs_plaqCharCoeff_le n β) hn1.le
    _ = (|β| / 2) ^ n / ((n + 1).factorial : ℝ) * Real.exp (β ^ 2 / 4) := by
        rw [hfac]; have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp [hn1.ne', hnf]

/-- Summability of `∑ (n + 1)² |a_n(β)|` for every `β ∈ ℝ`. -/
theorem summable_sq_weight_abs_charRatio (β : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |charRatio n β|) := by
  have h1 : Summable (fun n : ℕ => (|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 4)) :=
    (hasSum_real_exp (|β| / 2)).summable.mul_right _
  have h2 : Summable (fun n : ℕ => (n : ℝ) * ((|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 4))) := by
    rw [← summable_nat_add_iff 1]
    exact (h1.mul_left (|β| / 2)).congr fun n => by
      rw [Nat.factorial_succ, pow_succ]; push_cast
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn, hnf]; ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h2.add h1)
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
  have hstep : ((n : ℝ) + 1) ^ 2 * |charRatio n β| ≤
      ((n : ℝ) + 1) * ((|β| / 2) ^ n / (n.factorial : ℝ) * Real.exp (β ^ 2 / 4)) :=
    (mul_le_mul_of_nonneg_left (abs_charRatio_le n β) (sq_nonneg _)).trans_eq <| by
      rw [hfac]; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn, hnf]
  linarith

theorem summable_sq_weight_charRatio {β : ℝ} (hβ : 0 < β) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * charRatio n β) :=
  (summable_sq_weight_abs_charRatio β).congr fun n => by rw [abs_of_pos (charRatio_pos n hβ)]

theorem summable_weight_abs_charRatio (β : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * |charRatio n β|) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) (abs_nonneg _))
    (summable_sq_weight_abs_charRatio β)

/-- Explicit strong-coupling bound `∑_{n ≥ 1} (n + 1) a_n(β) ≤ exp(β²/4) (exp(β/2) - 1)` (`β > 0`). -/
theorem tsum_weight_charRatio_le {β : ℝ} (hβ : 0 < β) :
    ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β ≤
      Real.exp (β ^ 2 / 4) * (Real.exp (β / 2) - 1) := by
  have h0 : HasSum (fun n : ℕ => (β / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp (β / 2) - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (hasSum_real_exp (β / 2))
  have hdom := h0.mul_left (Real.exp (β ^ 2 / 4))
  have hlhs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β) :=
    ((summable_weight_abs_charRatio β).comp_injective Nat.succ_injective).congr fun n => by
      simp [abs_of_pos (charRatio_pos (n + 1) hβ)]
  calc ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) * charRatio (n + 1) β
      ≤ ∑' n : ℕ, Real.exp (β ^ 2 / 4) * ((β / 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) :=
        hlhs.tsum_le_tsum (fun n => by
          have hb := abs_charRatio_le (n + 1) β; rw [abs_of_pos (charRatio_pos (n + 1) hβ), abs_of_pos hβ] at hb
          have hfac : ((n + 2).factorial : ℝ) = (((n + 1 : ℕ) : ℝ) + 1) * ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq <| by
            rw [hfac]; have hn : (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
            have hnf : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hn, hnf]) hdom.summable
    _ = Real.exp (β ^ 2 / 4) * (Real.exp (β / 2) - 1) := hdom.tsum_eq

theorem tendsto_charRatio_strong_coupling_bound :
    Filter.Tendsto (fun β : ℝ => Real.exp (β ^ 2 / 4) * (Real.exp (β / 2) - 1)) (nhds 0) (nhds 0) := by
  have hc : Continuous (fun β : ℝ => Real.exp (β ^ 2 / 4) * (Real.exp (β / 2) - 1)) := by fun_prop
  simpa using (hc.continuousAt (x := 0)).tendsto


end
end EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
