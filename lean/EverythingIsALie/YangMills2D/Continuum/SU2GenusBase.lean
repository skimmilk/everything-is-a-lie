/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SU2.CharacterExpansion
import EverythingIsALie.Lie.Representations.SU2ClebschGordan
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Exact `SU(2)` Haar Handle-Gluing, Commutator Integration, and Plaquette Convolution

Establishes the exact group-integration foundation for 2D non-Abelian `SU(2)` Yang–Mills theory
on closed orientable surfaces `Σ_g` of arbitrary genus `g : ℕ`:

1. Full-group Clebsch–Gordan character product and triple-character Haar fusion integrals,
   plus `L²` completeness (orthogonality-to-zero) for continuous class functions on `CompactSU 2`.
2. Exact Haar conjugacy-averaging (Schur) identity
   `∫ A, χ_n(A B A⁻¹ C) dμ(A) = (χ_n(B) / (n + 1)) χ_n(C)`,
   exact single-handle commutator integration
   `∫ A, ∫ B, χ_n(A B A⁻¹ B⁻¹ C) dμ(B) dμ(A) = (1 / (n + 1)²) χ_n(C)`,
   and exact iterated `g`-handle integration against the ordered `4g`-gon commutator word
   `∏_{i=0}^{g-1} [A_i, B_i]`.
3. Exact Haar convolution `su2Conv`, `P`-fold plaquette convolution `su2ConvPow` (`P ≥ 1`),
   and list-folded convolution `su2ConvList` for absolutely convergent Peter–Weyl character series.
-/

namespace EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion MeasureTheory
noncomputable section

instance instSecondCountableTopologyCompactSU2 : SecondCountableTopology (CompactSU 2) :=
  su2EquivS3.isEmbedding.secondCountableTopology

private lemma continuous_integral_compact {X Y : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {F : X × Y → ℝ} (hF : Continuous F) :
    Continuous (fun x : X => ∫ y : Y, F (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
  · intro x; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x; exact Filter.Eventually.of_forall fun y => hM (x, y) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const)

/-! ### 1. Full-Group `SU(2)` Clebsch–Gordan Identities and Class-Function Completeness -/

lemma continuous_su2Torus_map : Continuous su2Torus :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop) _

lemma su2CharOnGroup_one_unit (n : ℕ) : su2CharOnGroup n 1 = (n : ℝ) + 1 := by
  rw [← su2Torus_zero, su2CharOnGroup_torus]
  apply Complex.ofReal_injective
  rw [su2SpinCharReal_coe, su2SpinGroupRep_char_torus]; simp

lemma su2CharOnGroup_torus_one (θ : ℝ) : su2CharOnGroup 1 (su2Torus θ) = 2 * Real.cos θ := by
  rw [su2CharOnGroup_one]
  have htr : (su2Torus θ).1.trace = Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-((θ : ℂ) * Complex.I)) := by
    simp [su2Torus, Matrix.trace, Fin.sum_univ_two]
  rw [htr, Complex.add_re, Complex.exp_ofReal_mul_I_re,
    show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring

lemma su2CharOnGroup_mul_comm (n : ℕ) (X Y : CompactSU 2) :
    su2CharOnGroup n (X * Y) = su2CharOnGroup n (Y * X) := by
  have h := su2CharOnGroup_conj n (X * Y) X⁻¹
  rw [show X⁻¹ * (X * Y) * X⁻¹⁻¹ = Y * X by group] at h; exact h.symm

/-- Full-group `SU(2)` Clebsch–Gordan character product identity
`χ_m(U) χ_n(U) = ∑_{k=0}^{min m n} χ_{m + n - 2k}(U)` for all `m, n : ℕ` and `U ∈ CompactSU 2`. -/
theorem su2CharOnGroup_mul_clebschGordan (m n : ℕ) (U : CompactSU 2) :
    su2CharOnGroup m U * su2CharOnGroup n U =
      ∑ k ∈ Finset.range (min m n + 1), su2CharOnGroup (m + n - 2 * k) U := by
  obtain ⟨h, hh⟩ := su2_exists_conj_torus U
  rw [← su2CharOnGroup_conj m U h, ← su2CharOnGroup_conj n U h, hh, su2CharOnGroup_torus, su2CharOnGroup_torus,
    su2_clebsch_gordan_character_real]
  exact Finset.sum_congr rfl fun k _ => by rw [← su2CharOnGroup_conj (m + n - 2 * k) U h, hh, su2CharOnGroup_torus]

/-- Exact Haar triple-character fusion integral on `CompactSU 2`:
`∫ χ_j(U) χ_m(U) χ_n(U) dμ(U) = 1` if `su2ClebschGordanAllowed j m n`, else `0`. -/
theorem integral_su2CharOnGroup_triple (j m n : ℕ) :
    ∫ U, su2CharOnGroup j U * su2CharOnGroup m U * su2CharOnGroup n U ∂su2HaarMeasure =
      if su2ClebschGordanAllowed j m n then 1 else 0 := by
  have hrew : (fun U : CompactSU 2 => su2CharOnGroup j U * su2CharOnGroup m U * su2CharOnGroup n U) =
      fun U => ∑ k ∈ Finset.range (min j m + 1), su2CharOnGroup (j + m - 2 * k) U * su2CharOnGroup n U :=
    funext fun U => by rw [su2CharOnGroup_mul_clebschGordan, Finset.sum_mul]
  rw [hrew, integral_finsetSum (f := fun k U => su2CharOnGroup (j + m - 2 * k) U * su2CharOnGroup n U) _ fun k _ =>
    ((continuous_su2CharOnGroup _).mul (continuous_su2CharOnGroup n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp_rw [integral_su2CharOnGroup_mul]
  by_cases hallow : su2ClebschGordanAllowed j m n
  · rw [if_pos hallow]; obtain ⟨hlo, hhi, hdvd⟩ := hallow
    rw [Finset.sum_eq_single ((j + m - n) / 2)
      (fun k hk hne => if_neg (by rw [Finset.mem_range] at hk; omega))
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim), if_pos (by omega)]
  · rw [if_neg hallow]
    refine Finset.sum_eq_zero fun k hk => if_neg fun heq => hallow ?_
    rw [Finset.mem_range] at hk; exact ⟨by omega, by omega, ⟨j + m - k, by omega⟩⟩

/-- Every continuous conjugation-invariant function on `CompactSU 2` orthogonal to all irreducible
characters `su2CharOnGroup m` vanishes identically. -/
theorem su2_classFn_eq_zero_of_orthogonal_chars {h : CompactSU 2 → ℝ}
    (hc : Continuous h) (hconj : ∀ U V : CompactSU 2, h (V * U * V⁻¹) = h U)
    (horth : ∀ m : ℕ, ∫ U, h U * su2CharOnGroup m U ∂su2HaarMeasure = 0) :
    ∀ U : CompactSU 2, h U = 0 := by
  have hpow : ∀ (d m : ℕ), ∫ U, h U * (su2CharOnGroup m U * (su2CharOnGroup 1 U) ^ d) ∂su2HaarMeasure = 0 := by
    intro d; induction d with
    | zero => intro m; simpa using horth m
    | succ d ih =>
      intro m
      have hrew : (fun U : CompactSU 2 => h U * (su2CharOnGroup m U * (su2CharOnGroup 1 U) ^ (d + 1))) =
          fun U => ∑ k ∈ Finset.range (min m 1 + 1),
            h U * (su2CharOnGroup (m + 1 - 2 * k) U * (su2CharOnGroup 1 U) ^ d) := funext fun U => by
        rw [pow_succ', ← mul_assoc (su2CharOnGroup m U), su2CharOnGroup_mul_clebschGordan, Finset.sum_mul, Finset.mul_sum]
      rw [hrew, integral_finsetSum (f := fun k U => h U * (su2CharOnGroup (m + 1 - 2 * k) U * (su2CharOnGroup 1 U) ^ d))
        _ fun k _ => (hc.mul ((continuous_su2CharOnGroup _).mul ((continuous_su2CharOnGroup 1).pow d))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_eq_zero fun k _ => ih (m + 1 - 2 * k)
  have hpoly : ∀ P : Polynomial ℝ, ∫ U, h U * P.eval (su2CharOnGroup 1 U) ∂su2HaarMeasure = 0 := by
    intro P; induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      simp_rw [Polynomial.eval_add, mul_add]
      have hip : Integrable (fun U => h U * p.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
        (hc.mul (p.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hiq : Integrable (fun U => h U * q.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
        (hc.mul (q.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hip hiq, hp, hq, add_zero]
    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, show ∀ U, h U * (a * (su2CharOnGroup 1 U) ^ n) =
          a * (h U * (su2CharOnGroup 0 U * (su2CharOnGroup 1 U) ^ n)) from fun U => by
        rw [su2CharOnGroup_zero]; ring, integral_const_mul, hpow n 0, mul_zero]
  let F : ℝ → ℝ := fun x => h (su2Torus (Real.arccos (x / 2)))
  have hF_cont : ContinuousOn F (Set.Icc (-2 : ℝ) 2) :=
    (hc.comp (continuous_su2Torus_map.comp (Real.continuous_arccos.comp (continuous_id.div_const 2)))).continuousOn
  have hF_eq : ∀ U : CompactSU 2, F (su2CharOnGroup 1 U) = h U := fun U => by
    obtain ⟨k, hk⟩ := su2_exists_conj_torus U; set θ := Real.arccos (U.1 0 0).re
    have h1 : su2CharOnGroup 1 U = 2 * Real.cos θ := by rw [← su2CharOnGroup_conj 1 U k, hk, su2CharOnGroup_torus_one]
    rw [h1, ← hconj U k, hk]; simp only [F]
    rw [show 2 * Real.cos θ / 2 = Real.cos θ by ring, Real.arccos_cos (Real.arccos_nonneg _) (Real.arccos_le_pi _)]
  have hmem : ∀ U : CompactSU 2, su2CharOnGroup 1 U ∈ Set.Icc (-2 : ℝ) 2 := fun U =>
    abs_le.mp (by have := abs_su2CharOnGroup_le 1 U; norm_num at this; exact this)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (Set.mem_univ _))
  have hsq_le : ∀ ε : ℝ, 0 < ε → ∫ U, (h U) ^ 2 ∂su2HaarMeasure ≤ M * ε := fun ε hε => by
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-2 : ℝ) 2 F hF_cont ε hε
    have hint_sq : Integrable (fun U => (h U) ^ 2) su2HaarMeasure :=
      (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_P : Integrable (fun U => h U * P.eval (su2CharOnGroup 1 U)) su2HaarMeasure :=
      (hc.mul (P.continuous.comp (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_diff : Integrable (fun U => h U * (h U - P.eval (su2CharOnGroup 1 U))) su2HaarMeasure :=
      (hc.mul (hc.sub (P.continuous.comp (continuous_su2CharOnGroup 1)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff : ∫ U, (h U) ^ 2 ∂su2HaarMeasure = ∫ U, h U * (h U - P.eval (su2CharOnGroup 1 U)) ∂su2HaarMeasure := by
      rw [show (fun U => h U * (h U - P.eval (su2CharOnGroup 1 U))) = fun U => (h U) ^ 2 - h U * P.eval (su2CharOnGroup 1 U) from
        funext fun U => by ring, integral_sub hint_sq hint_P, hpoly P, sub_zero]
    rw [hdiff]
    calc ∫ U, h U * (h U - P.eval (su2CharOnGroup 1 U)) ∂su2HaarMeasure
        ≤ ∫ _U, M * ε ∂su2HaarMeasure := integral_mono hint_diff (integrable_const _) fun U => by
          have h1 : |h U| ≤ M := by simpa [Real.norm_eq_abs] using hM U (Set.mem_univ _)
          have h2 : |h U - P.eval (su2CharOnGroup 1 U)| ≤ ε := by
            rw [← hF_eq U, abs_sub_comm]; exact (hP (su2CharOnGroup 1 U) (hmem U)).le
          exact (le_abs_self _).trans <| by rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hMnn
      _ = M * ε := by simp
  have hsq_zero : ∫ U, (h U) ^ 2 ∂su2HaarMeasure = 0 := by
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      have h1 := hsq_le ((∫ U, (h U) ^ 2 ∂su2HaarMeasure) / (2 * (M + 1))) (by positivity)
      have h2 : M * ((∫ U, (h U) ^ 2 ∂su2HaarMeasure) / (2 * (M + 1))) < ∫ U, (h U) ^ 2 ∂su2HaarMeasure := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (M + 1))]; nlinarith
      linarith
    · exact integral_nonneg fun U => sq_nonneg (h U)
  have hae : (fun U : CompactSU 2 => (h U) ^ 2) =ᵐ[su2HaarMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (h U))
      ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hsq_zero
  intro U; exact sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq hae (hc.pow 2) continuous_const) U)

/-! ### 2. Exact Haar Conjugacy-Averaging, Handle Commutator, and `g`-Handle Integration -/

/-- **Haar conjugacy-averaging (Schur) identity for `SU(2)` characters:**
`∫_{SU(2)} χ_n(A B A⁻¹ C) dμ(A) = (χ_n(B) / (n + 1)) χ_n(C)` for all `n : ℕ`, `B, C ∈ SU(2)`. -/
theorem integral_su2CharOnGroup_conj_mul (n : ℕ) (B C : CompactSU 2) :
    ∫ A, su2CharOnGroup n (A * B * A⁻¹ * C) ∂su2HaarMeasure =
      (su2CharOnGroup n B / ((n : ℝ) + 1)) * su2CharOnGroup n C := by
  let g : CompactSU 2 → ℝ := fun U => ∫ A, su2CharOnGroup n (A * B * A⁻¹ * U) ∂su2HaarMeasure
  let h : CompactSU 2 → ℝ := fun U => g U - (su2CharOnGroup n B / ((n : ℝ) + 1)) * su2CharOnGroup n U
  suffices hh : ∀ U : CompactSU 2, h U = 0 by exact sub_eq_zero.mp (hh C)
  have hg_cont : Continuous g :=
    continuous_integral_compact (F := fun p : CompactSU 2 × CompactSU 2 => su2CharOnGroup n (p.2 * B * p.2⁻¹ * p.1))
      ((continuous_su2CharOnGroup n).comp (((continuous_snd.mul continuous_const).mul continuous_snd.inv).mul continuous_fst))
  have hg_conj : ∀ U V : CompactSU 2, g (V * U * V⁻¹) = g U := fun U V => by
    simp only [g]
    rw [← integral_mul_left_eq_self (μ := su2HaarMeasure) (fun A => su2CharOnGroup n (A * B * A⁻¹ * (V * U * V⁻¹))) V]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
    dsimp only; rw [show V * A * B * (V * A)⁻¹ * (V * U * V⁻¹) = V * (A * B * A⁻¹ * U) * V⁻¹ by group, su2CharOnGroup_conj]
  refine su2_classFn_eq_zero_of_orthogonal_chars (hg_cont.sub (continuous_const.mul (continuous_su2CharOnGroup n)))
    (fun U V => by simp only [h, hg_conj, su2CharOnGroup_conj]) fun m => ?_
  have hint_g : Integrable (fun U => g U * su2CharOnGroup m U) su2HaarMeasure :=
    (hg_cont.mul (continuous_su2CharOnGroup m)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun U => ((su2CharOnGroup n B / ((n : ℝ) + 1)) * su2CharOnGroup n U) * su2CharOnGroup m U) su2HaarMeasure :=
    ((continuous_const.mul (continuous_su2CharOnGroup n)).mul (continuous_su2CharOnGroup m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun U => h U * su2CharOnGroup m U) = fun U =>
      g U * su2CharOnGroup m U - ((su2CharOnGroup n B / ((n : ℝ) + 1)) * su2CharOnGroup n U) * su2CharOnGroup m U from
      funext fun U => by simp only [h]; ring, integral_sub hint_g hint_c]
  have hterm1 : ∫ U, g U * su2CharOnGroup m U ∂su2HaarMeasure =
      if n = m then su2CharOnGroup n B / ((n : ℝ) + 1) else 0 := by
    have hswap : ∫ U, (∫ A, su2CharOnGroup n (A * B * A⁻¹ * U) * su2CharOnGroup m U ∂su2HaarMeasure) ∂su2HaarMeasure =
        ∫ A, (∫ U, su2CharOnGroup n (A * B * A⁻¹ * U) * su2CharOnGroup m U ∂su2HaarMeasure) ∂su2HaarMeasure :=
      integral_integral_swap ((((continuous_su2CharOnGroup n).comp
        (((continuous_snd.mul continuous_const).mul continuous_snd.inv).mul continuous_fst)).mul
        ((continuous_su2CharOnGroup m).comp continuous_fst)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp_rw [show ∀ U : CompactSU 2, g U * su2CharOnGroup m U =
        ∫ A, su2CharOnGroup n (A * B * A⁻¹ * U) * su2CharOnGroup m U ∂su2HaarMeasure from fun U => (integral_mul_const _ _).symm]
    rw [hswap]
    have heval : ∀ A : CompactSU 2, ∫ U, su2CharOnGroup n (A * B * A⁻¹ * U) * su2CharOnGroup m U ∂su2HaarMeasure =
        if n = m then su2CharOnGroup n B / ((n : ℝ) + 1) else 0 := fun A => by
      rw [show (fun U : CompactSU 2 => su2CharOnGroup n (A * B * A⁻¹ * U) * su2CharOnGroup m U) =
          fun U => su2CharOnGroup n ((A * B * A⁻¹) * U) * su2CharOnGroup m (U⁻¹ * 1) from
        funext fun U => by rw [mul_one, su2CharOnGroup_inv], integral_su2CharOnGroup_conv n m (A * B * A⁻¹) 1]
      split_ifs with hnm
      · subst hnm; rw [mul_one, su2CharOnGroup_conj]
      · rfl
    simp_rw [heval, integral_const]; simp
  have hterm2 : ∫ U, ((su2CharOnGroup n B / ((n : ℝ) + 1)) * su2CharOnGroup n U) * su2CharOnGroup m U ∂su2HaarMeasure =
      if n = m then su2CharOnGroup n B / ((n : ℝ) + 1) else 0 := by
    simp_rw [mul_assoc, integral_const_mul, integral_su2CharOnGroup_mul]; split_ifs <;> ring
  rw [hterm1, hterm2, sub_self]

/-- **Exact single-handle commutator integration formula on `CompactSU 2`:**
`∫ A, ∫ B, χ_n(A B A⁻¹ B⁻¹ C) dμ(B) dμ(A) = (1 / (n + 1)²) χ_n(C)`. -/
theorem integral_su2CharOnGroup_comm_mul (n : ℕ) (C : CompactSU 2) :
    ∫ A, (∫ B, su2CharOnGroup n (A * B * A⁻¹ * B⁻¹ * C) ∂su2HaarMeasure) ∂su2HaarMeasure =
      (1 / ((n : ℝ) + 1) ^ 2) * su2CharOnGroup n C := by
  have hswap : ∫ A, (∫ B, su2CharOnGroup n (A * B * A⁻¹ * B⁻¹ * C) ∂su2HaarMeasure) ∂su2HaarMeasure =
      ∫ B, (∫ A, su2CharOnGroup n (A * B * A⁻¹ * (B⁻¹ * C)) ∂su2HaarMeasure) ∂su2HaarMeasure := by
    simp_rw [show ∀ A B : CompactSU 2, A * B * A⁻¹ * B⁻¹ * C = A * B * A⁻¹ * (B⁻¹ * C) from fun _ _ => by group]
    exact integral_integral_swap (((continuous_su2CharOnGroup n).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
        (continuous_snd.inv.mul continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hswap]
  simp_rw [integral_su2CharOnGroup_conj_mul n _ _, div_mul_eq_mul_div,
    show ∀ B : CompactSU 2, su2CharOnGroup n B * su2CharOnGroup n (B⁻¹ * C) / ((n : ℝ) + 1) =
      (1 / ((n : ℝ) + 1)) * (su2CharOnGroup n (1 * B) * su2CharOnGroup n (B⁻¹ * C)) from fun B => by
        rw [one_mul]; ring,
    integral_const_mul, integral_su2CharOnGroup_conv n n 1 C]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [ite_true, one_mul]; field_simp [hn]

/-- Standard ordered `4g`-gon commutator word `∏_{i=0}^{g-1} A_i B_i A_i⁻¹ B_i⁻¹` on `Σ_g`. -/
def handleWord : (g : ℕ) → (Fin g → CompactSU 2) → (Fin g → CompactSU 2) → CompactSU 2
  | 0, _, _ => 1
  | g + 1, A, B => (A 0 * B 0 * (A 0)⁻¹ * (B 0)⁻¹) * handleWord g (fun i => A i.succ) (fun i => B i.succ)

lemma handleWord_eq_list_prod :
    ∀ (g : ℕ) (A B : Fin g → CompactSU 2),
      handleWord g A B = (List.ofFn fun i : Fin g => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod
  | 0, _, _ => by simp [handleWord]
  | g + 1, A, B => by simp only [handleWord, List.ofFn_succ, List.prod_cons, handleWord_eq_list_prod g]

lemma continuous_handleWord :
    ∀ g : ℕ, Continuous (fun p : (Fin g → CompactSU 2) × (Fin g → CompactSU 2) => handleWord g p.1 p.2)
  | 0 => continuous_const
  | g + 1 =>
    ((((continuous_apply 0 |>.comp continuous_fst).mul (continuous_apply 0 |>.comp continuous_snd)).mul
      ((continuous_apply 0 |>.comp continuous_fst).inv)).mul ((continuous_apply 0 |>.comp continuous_snd).inv)).mul
      ((continuous_handleWord g).comp ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)))

/-- Iterated `g`-handle Haar integral of a function `f : CompactSU 2 → ℝ`.
For `g = 0` (`S²`) this evaluates `f 1`; each added handle integrates over `(A, B) ∈ SU(2)²`
against the commutator `A B A⁻¹ B⁻¹`. -/
def iterHandleIntegral : (g : ℕ) → (CompactSU 2 → ℝ) → ℝ
  | 0, f => f 1
  | g + 1, f =>
      ∫ A, (∫ B, iterHandleIntegral g (fun W => f (A * B * A⁻¹ * B⁻¹ * W)) ∂su2HaarMeasure) ∂su2HaarMeasure

/-- `iterHandleIntegral g f` equals the product Haar integral of `f (handleWord g A B)` over
`SU(2)^g × SU(2)^g` for every continuous `f : CompactSU 2 → ℝ`. -/
theorem iterHandleIntegral_eq_pi_integral (g : ℕ) :
    ∀ {f : CompactSU 2 → ℝ}, Continuous f →
      iterHandleIntegral g f =
        ∫ p : (Fin g → CompactSU 2) × (Fin g → CompactSU 2),
          f (handleWord g p.1 p.2) ∂((haarProd (Fin g)).prod (haarProd (Fin g))) := by
  induction g with
  | zero => intro f _; simp only [iterHandleIntegral, handleWord, integral_const]; simp
  | succ g ih =>
    intro f hf
    let e : (Fin (g + 1) → CompactSU 2) ≃ᵐ CompactSU 2 × (Fin g → CompactSU 2) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g + 1) => CompactSU 2) 0
    have he_mp : MeasurePreserving e (haarProd (Fin (g + 1))) (su2HaarMeasure.prod (haarProd (Fin g))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => su2HaarMeasure) 0
    rw [integral_prod (fun p : (Fin (g + 1) → CompactSU 2) × (Fin (g + 1) → CompactSU 2) => f (handleWord (g + 1) p.1 p.2))
      ((hf.comp (continuous_handleWord (g + 1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hsplitB : ∀ A : Fin (g + 1) → CompactSU 2,
        ∫ B : Fin (g + 1) → CompactSU 2, f (handleWord (g + 1) A B) ∂(haarProd (Fin (g + 1))) =
          ∫ B0 : CompactSU 2, (∫ B' : Fin g → CompactSU 2,
            f (A 0 * B0 * (A 0)⁻¹ * B0⁻¹ * handleWord g (fun i => A i.succ) B') ∂(haarProd (Fin g))) ∂su2HaarMeasure := by
      intro A
      let φ : CompactSU 2 × (Fin g → CompactSU 2) → ℝ :=
        fun q => f (A 0 * q.1 * (A 0)⁻¹ * q.1⁻¹ * handleWord g (fun i => A i.succ) q.2)
      have hφ_cont : Continuous φ :=
        hf.comp ((((continuous_const.mul continuous_fst).mul continuous_const).mul continuous_fst.inv).mul
          ((continuous_handleWord g).comp (continuous_const.prodMk continuous_snd)))
      have hrew : ∀ B : Fin (g + 1) → CompactSU 2, f (handleWord (g + 1) A B) = φ (e B) := fun _ => rfl
      simp_rw [hrew]
      rw [he_mp.integral_comp' φ, integral_prod φ (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [hsplitB]
    let inner : (CompactSU 2 × (Fin g → CompactSU 2)) × CompactSU 2 → ℝ := fun r =>
      ∫ B' : Fin g → CompactSU 2, f (r.1.1 * r.2 * r.1.1⁻¹ * r.2⁻¹ * handleWord g r.1.2 B') ∂(haarProd (Fin g))
    have hinner_cont : Continuous inner :=
      continuous_integral_compact
        (F := fun p : ((CompactSU 2 × (Fin g → CompactSU 2)) × CompactSU 2) × (Fin g → CompactSU 2) =>
          f (p.1.1.1 * p.1.2 * p.1.1.1⁻¹ * p.1.2⁻¹ * handleWord g p.1.1.2 p.2))
        (hf.comp ((((((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul (continuous_snd.comp continuous_fst)).mul
          (continuous_fst.comp (continuous_fst.comp continuous_fst)).inv).mul (continuous_snd.comp continuous_fst).inv).mul
          ((continuous_handleWord g).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))))
    let ψ : CompactSU 2 × (Fin g → CompactSU 2) → ℝ := fun q => ∫ B0 : CompactSU 2, inner (q, B0) ∂su2HaarMeasure
    have hψ_cont : Continuous ψ := continuous_integral_compact hinner_cont
    have hψ_rew : ∀ A : Fin (g + 1) → CompactSU 2,
        (∫ B0 : CompactSU 2, (∫ B' : Fin g → CompactSU 2,
          f (A 0 * B0 * (A 0)⁻¹ * B0⁻¹ * handleWord g (fun i => A i.succ) B') ∂(haarProd (Fin g))) ∂su2HaarMeasure) =
        ψ (e A) := fun _ => rfl
    simp_rw [hψ_rew]
    rw [he_mp.integral_comp' ψ, integral_prod ψ (hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [iterHandleIntegral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A0 => ?_)
    dsimp only [ψ]
    have hsub_cont : Continuous (Function.uncurry fun (A' : Fin g → CompactSU 2) (B0 : CompactSU 2) => inner ((A0, A'), B0)) :=
      hinner_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    rw [integral_integral_swap (hsub_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun B0 => ?_)
    dsimp only [inner]
    have hf' : Continuous (fun W : CompactSU 2 => f (A0 * B0 * A0⁻¹ * B0⁻¹ * W)) :=
      hf.comp (continuous_const.mul continuous_id)
    rw [ih hf', integral_prod (fun p : (Fin g → CompactSU 2) × (Fin g → CompactSU 2) =>
        f (A0 * B0 * A0⁻¹ * B0⁻¹ * handleWord g p.1 p.2))
        ((hf'.comp (continuous_handleWord g)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]

/-- **Exact `g`-handle character integration formula:**
for all `g, n : ℕ` and `C ∈ CompactSU 2`,
`iterHandleIntegral g (fun W => χ_n(W * C)) = (1 / (n + 1)^{2g}) χ_n(C)`. -/
theorem iterHandleIntegral_su2CharOnGroup_mul (g n : ℕ) :
    ∀ C : CompactSU 2,
      iterHandleIntegral g (fun W => su2CharOnGroup n (W * C)) =
        (1 / ((n : ℝ) + 1) ^ (2 * g)) * su2CharOnGroup n C := by
  induction g with
  | zero => intro C; simp [iterHandleIntegral]
  | succ g ih =>
    intro C; simp only [iterHandleIntegral]
    have hinner : ∀ A B : CompactSU 2,
        iterHandleIntegral g (fun W => su2CharOnGroup n (A * B * A⁻¹ * B⁻¹ * W * C)) =
          (1 / ((n : ℝ) + 1) ^ (2 * g)) * su2CharOnGroup n (A * B * A⁻¹ * B⁻¹ * C) := fun A B => by
      set X : CompactSU 2 := A * B * A⁻¹ * B⁻¹
      have hconj : (fun W => su2CharOnGroup n (X * W * C)) = fun W => su2CharOnGroup n (W * (C * X)) :=
        funext fun W => by rw [mul_assoc X W C, su2CharOnGroup_mul_comm n X (W * C), mul_assoc W C X]
      rw [hconj, ih (C * X), su2CharOnGroup_mul_comm n C X]
    simp_rw [hinner, integral_const_mul, integral_su2CharOnGroup_comm_mul n C]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * (g + 1) = 2 * g + 2 by omega, pow_add]; field_simp [hn]

/-- Exact `g`-handle integral of a single irreducible character `χ_n` (evaluated at `C = 1`). -/
theorem iterHandleIntegral_su2CharOnGroup (g n : ℕ) :
    iterHandleIntegral g (su2CharOnGroup n) = (1 / ((n : ℝ) + 1) ^ (2 * g)) * ((n : ℝ) + 1) := by
  simpa [mul_one, su2CharOnGroup_one_unit] using iterHandleIntegral_su2CharOnGroup_mul g n 1

/-- Dominated `tsum`-commutation for `iterHandleIntegral g` under a uniform summable bound. -/
theorem hasSum_iterHandleIntegral (g : ℕ) {F : ℕ → CompactSU 2 → ℝ} {f : CompactSU 2 → ℝ}
    (hF_cont : ∀ n, Continuous (F n)) (hf_cont : Continuous f)
    (hsum : ∀ U, HasSum (fun n => F n U) (f U))
    {M : ℕ → ℝ} (hM_sum : Summable M) (hM_bound : ∀ n U, |F n U| ≤ M n) :
    HasSum (fun n => iterHandleIntegral g (F n)) (iterHandleIntegral g f) := by
  rw [iterHandleIntegral_eq_pi_integral g hf_cont]
  simp_rw [fun n => iterHandleIntegral_eq_pi_integral g (hF_cont n)]
  let μ := (haarProd (Fin g)).prod (haarProd (Fin g))
  have hG_int : ∀ n, Integrable (fun p : (Fin g → CompactSU 2) × (Fin g → CompactSU 2) => F n (handleWord g p.1 p.2)) μ :=
    fun n => ((hF_cont n).comp (continuous_handleWord g)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ p, ‖F n (handleWord g p.1 p.2)‖ ∂μ
          ≤ ∫ _p, M n ∂μ := integral_mono (hG_int n).norm (integrable_const _) fun p => by
            rw [Real.norm_eq_abs]; exact hM_bound n _
        _ = M n := by simp [μ]) hM_sum
  rwa [show (∫ p, ∑' n, F n (handleWord g p.1 p.2) ∂μ) = ∫ p, f (handleWord g p.1 p.2) ∂μ from
    integral_congr_ae (Filter.Eventually.of_forall fun p => (hsum _).tsum_eq)] at hhi

/-- **Migdal–Witten genus-`g` character integration theorem:**
if `f` is continuous with `f(U) = ∑_{n=0}^∞ (n + 1) a_n χ_n(U)` and `∑ (n + 1)² |a_n| < ∞`, then
`iterHandleIntegral g f = ∑_{n=0}^∞ (n + 1)^{2 - 2g} a_n`. -/
theorem hasSum_iterHandleIntegral_char (g : ℕ) {f : CompactSU 2 → ℝ} {a : ℕ → ℝ}
    (hf : Continuous f) (ha : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |a n|))
    (hsum : ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * a n * su2CharOnGroup n U) (f U)) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) * a n) (iterHandleIntegral g f) := by
  have hhi := hasSum_iterHandleIntegral g (F := fun n U => ((n : ℝ) + 1) * a n * su2CharOnGroup n U)
    (fun n => continuous_const.mul (continuous_su2CharOnGroup n)) hf hsum ha fun n U => by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n U) (by positivity)).trans_eq (by ring)
  refine hhi.congr_fun fun n => ?_
  have hscale : ∀ (c : ℝ) (φ : CompactSU 2 → ℝ), Continuous φ →
      iterHandleIntegral g (fun W => c * φ W) = c * iterHandleIntegral g φ := fun c φ hφ => by
    have hcf : Continuous (fun W => c * φ W) := continuous_const.mul hφ
    rw [iterHandleIntegral_eq_pi_integral g hcf, iterHandleIntegral_eq_pi_integral g hφ, integral_const_mul]
  rw [hscale (((n : ℝ) + 1) * a n) (su2CharOnGroup n) (continuous_su2CharOnGroup n),
    iterHandleIntegral_su2CharOnGroup g n]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [zpow_sub₀ hn, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    show ((2 : ℕ) : ℤ) * (g : ℤ) = ((2 * g : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  field_simp [hn]

/-! ### 3. Exact Haar Convolution and `P`-Fold Plaquette Convolution (`P ≥ 1`) -/

/-- Group convolution `(f₁ * f₂)(U) = ∫_{SU(2)} f₁(U V⁻¹) f₂(V) dμ(V)` on `CompactSU 2`. -/
def su2Conv (f₁ f₂ : CompactSU 2 → ℝ) (U : CompactSU 2) : ℝ :=
  ∫ V, f₁ (U * V⁻¹) * f₂ V ∂su2HaarMeasure

lemma continuous_su2Conv {f₁ f₂ : CompactSU 2 → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (su2Conv f₁ f₂) :=
  continuous_integral_compact (F := fun p : CompactSU 2 × CompactSU 2 => f₁ (p.1 * p.2⁻¹) * f₂ p.2)
    ((hf₁.comp (continuous_fst.mul continuous_snd.inv)).mul (hf₂.comp continuous_snd))

/-- Exact convolution of two irreducible `SU(2)` characters:
`(χ_m * χ_n)(U) = (δ_{mn} / (n + 1)) χ_n(U)`. -/
theorem su2Conv_su2CharOnGroup (m n : ℕ) (U : CompactSU 2) :
    su2Conv (su2CharOnGroup m) (su2CharOnGroup n) U =
      if m = n then su2CharOnGroup n U / ((n : ℝ) + 1) else 0 := by
  unfold su2Conv
  rw [← integral_su2_inv (fun V => su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V)
    (((continuous_su2CharOnGroup m).comp (continuous_const.mul continuous_inv)).mul (continuous_su2CharOnGroup n))]
  simp_rw [inv_inv, show ∀ V : CompactSU 2, su2CharOnGroup n V⁻¹ = su2CharOnGroup n (V⁻¹ * 1) from fun V => by rw [mul_one]]
  simpa [mul_one] using integral_su2CharOnGroup_conv m n U 1

/-- Exact Haar convolution of two absolutely convergent Peter–Weyl character series:
if `f₁ = ∑ (n+1) a_n χ_n` and `f₂ = ∑ (n+1) b_n χ_n`, then `f₁ * f₂ = ∑ (n+1) (a_n b_n) χ_n`. -/
theorem su2Conv_hasSum_char {f₁ f₂ : CompactSU 2 → ℝ} {a b : ℕ → ℝ}
    (hf₁ : Continuous f₁) (ha : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |a n|))
    (hb : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |b n|))
    (hsum₁ : ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * a n * su2CharOnGroup n U) (f₁ U))
    (hsum₂ : ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * b n * su2CharOnGroup n U) (f₂ U)) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |a n * b n|) ∧
      ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * (a n * b n) * su2CharOnGroup n U) (su2Conv f₁ f₂ U) := by
  have hb_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |b n| ≤ B := by
    refine ⟨∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * |b k|, tsum_nonneg fun _ => by positivity, fun n => ?_⟩
    exact (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (hb.le_tsum n fun _ _ => by positivity)
  obtain ⟨B, _, hB⟩ := hb_bdd
  have hab_sum : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |a n * b n|) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => by
      rw [abs_mul]; calc ((n : ℝ) + 1) ^ 2 * (|a n| * |b n|)
          = (((n : ℝ) + 1) ^ 2 * |a n|) * |b n| := by ring
        _ ≤ (((n : ℝ) + 1) ^ 2 * |a n|) * B := mul_le_mul_of_nonneg_left (hB n) (by positivity)) (ha.mul_right B)
  refine ⟨hab_sum, fun U => ?_⟩
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hf₁.continuousOn
  have hM₁nn : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ 1 (Set.mem_univ _))
  let G : ℕ → CompactSU 2 → ℝ := fun n V => f₁ (U * V⁻¹) * (((n : ℝ) + 1) * b n * su2CharOnGroup n V)
  have hG_int : ∀ n, Integrable (G n) su2HaarMeasure := fun n =>
    ((hf₁.comp (continuous_const.mul continuous_inv)).mul (continuous_const.mul (continuous_su2CharOnGroup n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ V, ‖G n V‖ ∂su2HaarMeasure
          ≤ ∫ _V, M₁ * (((n : ℝ) + 1) ^ 2 * |b n|) ∂su2HaarMeasure :=
            integral_mono (hG_int n).norm (integrable_const _) fun V => by
              simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              have h1 : |f₁ (U * V⁻¹)| ≤ M₁ := by simpa [Real.norm_eq_abs] using hM₁ (U * V⁻¹) (Set.mem_univ _)
              exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le n V) (by positivity))
                (by positivity) hM₁nn).trans_eq (by ring)
        _ = M₁ * (((n : ℝ) + 1) ^ 2 * |b n|) := by simp) (hb.mul_left M₁)
  rw [show (∫ V, ∑' n, G n V ∂su2HaarMeasure) = su2Conv f₁ f₂ U from
    integral_congr_ae (Filter.Eventually.of_forall fun V => ((hsum₂ V).mul_left _).tsum_eq)] at hhi
  refine hhi.congr_fun fun n => ?_
  have hinner : ∫ V, f₁ (U * V⁻¹) * su2CharOnGroup n V ∂su2HaarMeasure = a n * su2CharOnGroup n U := by
    let H : ℕ → CompactSU 2 → ℝ := fun m V => ((m : ℝ) + 1) * a m * su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V
    have hH_int : ∀ m, Integrable (H m) su2HaarMeasure := fun m =>
      ((continuous_const.mul ((continuous_su2CharOnGroup m).comp (continuous_const.mul continuous_inv))).mul
        (continuous_su2CharOnGroup n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hhi2 := hasSum_integral_of_summable_integral_norm hH_int <|
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun m => by
        calc ∫ V, ‖H m V‖ ∂su2HaarMeasure
            ≤ ∫ _V, (((m : ℝ) + 1) ^ 2 * |a m|) * ((n : ℝ) + 1) ∂su2HaarMeasure :=
              integral_mono (hH_int m).norm (integrable_const _) fun V => by
                simp only [H, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
                exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_su2CharOnGroup_le m _) (by positivity))
                  (abs_su2CharOnGroup_le n V) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          _ = (((m : ℝ) + 1) ^ 2 * |a m|) * ((n : ℝ) + 1) := by simp) (ha.mul_right _)
    rw [show (∫ V, ∑' m, H m V ∂su2HaarMeasure) = ∫ V, f₁ (U * V⁻¹) * su2CharOnGroup n V ∂su2HaarMeasure from
      integral_congr_ae (Filter.Eventually.of_forall fun V => ((hsum₁ (U * V⁻¹)).mul_right _).tsum_eq)] at hhi2
    have heval : ∀ m : ℕ, (if m = n then a n * su2CharOnGroup n U else 0) = ∫ V, H m V ∂su2HaarMeasure := fun m => by
      symm
      rw [show H m = fun V => (((m : ℝ) + 1) * a m) * (su2CharOnGroup m (U * V⁻¹) * su2CharOnGroup n V) from
          funext fun V => by simp only [H]; ring, integral_const_mul]
      change (((m : ℝ) + 1) * a m) * su2Conv (su2CharOnGroup m) (su2CharOnGroup n) U = _
      rw [su2Conv_su2CharOnGroup]
      split_ifs with hmn
      · subst hmn
        have hn : (m : ℝ) + 1 ≠ 0 := by positivity
        rw [show (((m : ℝ) + 1) * a m) * (su2CharOnGroup m U / ((m : ℝ) + 1)) =
            a m * su2CharOnGroup m U * (((m : ℝ) + 1) / ((m : ℝ) + 1)) by ring, div_self hn, mul_one]
      · simp
    exact (hhi2.congr_fun heval).unique (hasSum_ite_eq n _)
  rw [show G n = fun V => (((n : ℝ) + 1) * b n) * (f₁ (U * V⁻¹) * su2CharOnGroup n V) from
      funext fun V => by simp only [G]; ring, integral_const_mul, hinner]; ring

/-- `P`-fold iterated Haar convolution `f^{*P}` on `CompactSU 2` (`P ≥ 1`). -/
def su2ConvPow (f : CompactSU 2 → ℝ) : ℕ → CompactSU 2 → ℝ
  | 0 => fun _ => 0
  | 1 => f
  | P + 2 => su2Conv (su2ConvPow f (P + 1)) f

lemma su2ConvPow_one (f : CompactSU 2 → ℝ) : su2ConvPow f 1 = f := rfl

lemma su2ConvPow_succ (f : CompactSU 2 → ℝ) {P : ℕ} (hP : 1 ≤ P) :
    su2ConvPow f (P + 1) = su2Conv (su2ConvPow f P) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hP; rfl

lemma continuous_su2ConvPow {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    ∀ P : ℕ, Continuous (su2ConvPow f P)
  | 0 => continuous_const
  | 1 => hf
  | P + 2 => continuous_su2Conv (continuous_su2ConvPow hf (P + 1)) hf

/-- **Exact `P`-plaquette convolution theorem (`P ≥ 1`):**
if `f` is continuous with `f(U) = ∑_{n=0}^∞ (n + 1) a_n χ_n(U)` and `∑ (n + 1)² |a_n| < ∞`, then
`(f^{*P})(U) = ∑_{n=0}^∞ (n + 1) a_n^P χ_n(U)` with `∑ (n + 1)² |a_n^P| < ∞`. -/
theorem su2ConvPow_hasSum_char {f : CompactSU 2 → ℝ} {a : ℕ → ℝ}
    (hf : Continuous f) (ha : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |a n|))
    (hsum : ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * a n * su2CharOnGroup n U) (f U))
    {P : ℕ} (hP : 1 ≤ P) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * |(a n) ^ P|) ∧
      ∀ U : CompactSU 2, HasSum (fun n : ℕ => ((n : ℝ) + 1) * (a n) ^ P * su2CharOnGroup n U) (su2ConvPow f P U) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hP
  clear hP
  induction k with
  | zero =>
    refine ⟨ha.congr fun n => by simp, fun U => ?_⟩
    simpa [su2ConvPow_one] using hsum U
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, su2ConvPow_succ f (by omega)]
    have hstep := su2Conv_hasSum_char (continuous_su2ConvPow hf (k + 1)) ih.1 ha ih.2 hsum
    exact ⟨hstep.1.congr fun n => by rw [← pow_succ (a n) (k + 1)],
      fun U => (hstep.2 U).congr_fun fun n => by rw [← pow_succ (a n) (k + 1)]⟩

/-- Left-folded convolution of a nonempty list of weights on `CompactSU 2`. -/
def su2ConvList (f₀ : CompactSU 2 → ℝ) (fs : List (CompactSU 2 → ℝ)) : CompactSU 2 → ℝ :=
  fs.foldl su2Conv f₀

lemma su2ConvList_nil (f₀ : CompactSU 2 → ℝ) : su2ConvList f₀ [] = f₀ := rfl

lemma su2ConvList_cons (f₀ f₁ : CompactSU 2 → ℝ) (fs : List (CompactSU 2 → ℝ)) :
    su2ConvList f₀ (f₁ :: fs) = su2ConvList (su2Conv f₀ f₁) fs := rfl

end
end EverythingIsALie.YangMills2D.SU2
