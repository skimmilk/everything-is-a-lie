/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.OSGevreyState

/-!
# Inductive Multi-Cut OS Derivative Bounds (`E0'` + Iterated OS Cauchy–Schwarz)

Combines the structural Gevrey-2 bound (`OSGevreyState`) with `E0'` linear growth
(`phi4R2HDSchwinger_euclidAct_os_linear_growth`) and the sharp single-cut Cauchy estimate
(`dirHDOSMkCLin_inner_derivLCIter_shift_norm_le`) to prove the uniform joint multi-variable
derivative bound for all `m > 0`, `lam ≥ 0`, `d : ℕ`, and `ε ∈ (0, 1]`:

1. `norm_mkCLin_le_of_hasGevreyBound`: `E0'` + Gevrey-2 `supNorm` Hilbert-norm estimate.
2. `norm_regStateVec_deriv_le`: headline inductive bound (via `m = Nat.clog 2 (N_tot + 1)`)
   `‖dirHDOSMkCLin (regStatePoly ε d α β τ y)‖ ≤ C_d * ε⁻¹^N_d * (∏ 2^{α_j+β_j} α_j! β_j! / τ_j^{α_j+β_j}) * (1 + ∑(α_j+β_j))^{D_d} * ∏ (1 + τ_j)^d`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

private lemma prod_factorial_le_sum_factorial {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

/-- **Hilbert-Norm Bound from `HasGevreyBound` + `E0'`:**
for any `P` satisfying `HasGevreyBound ε hε n deg weight P` (`0 < ε ≤ 1`),
`‖mkCLin P‖ ≤ weight * (2 * n)^n * A^n * C₀^n * ε⁻¹^(2*n + deg) * 32^deg * (deg!)^2`. -/
lemma norm_mkCLin_le_of_hasGevreyBound :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2},
      HasGevreyBound ε hε n deg weight P →
      ‖dirHDOSMkCLin hm hlam P‖ ≤
        weight * ((2 * n : ℝ) ^ n * A ^ n * (max 1 (gevreyNormConst ^ 2)) ^ n *
          ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) := by
  obtain ⟨A₀, hA₀, hE0⟩ := phi4R2HDSchwinger_euclidAct_os_linear_growth hm hlam (R := 2) (by omega)
  let A : ℝ := max 1 A₀
  have hA1 : 1 ≤ A := le_max_left _ _
  let C₀ : ℝ := max 1 (gevreyNormConst ^ 2)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  refine ⟨A, hA1, fun {ε} hε hε1 {n deg weight P} hP => ?_⟩
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm (k : Fin K) :
      ‖dirHDOSMkCLin hm hlam (Finsupp.single (l k) (c k))‖ ≤
        ‖c k‖ * ((2 * n : ℝ) ^ n * A ^ n * C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) := by
    rw [dirHDOSMkCLin_single, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases hl k with ⟨hlen, a, b, p, hsum, hget⟩
    have hnorm_sq : ‖dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
        (Finsupp.single (l k) 1)‖ ^ 2 ≤
        ((2 * n : ℝ) ^ n * A ^ n * C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) ^ 2 := by
      have hsq_eq : ‖dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
          (Finsupp.single (l k) 1)‖ ^ 2 =
          dirHDInfListSchwinger m hm lam hlam (((l k).map fun f => f.fn.reflect1) ++ (l k).map PosTestFnR2.fn) := by
        have hv : dirHDOSMkCLin hm hlam (Finsupp.single (l k) 1) =
            dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
              (Finsupp.single (l k) 1) := by
          rw [dirHDOSMkCLin_single, one_smul]
        have hre : ((‖dirHDOSMkCLin hm hlam (Finsupp.single (l k) 1)‖ ^ 2 : ℝ) : ℂ) =
            ⟪dirHDOSMkCLin hm hlam (Finsupp.single (l k) 1),
             dirHDOSMkCLin hm hlam (Finsupp.single (l k) 1)⟫_ℂ := by
          simp [inner_self_eq_norm_sq_to_K]
        rw [dirHDOSMkCLin_inner, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)] at hre
        have h1 := congr_arg Complex.re hre
        rw [hv] at h1
        simpa [← Complex.ofReal_pow] using h1
      rw [hsq_eq]; refine (le_abs_self _).trans ?_
      let g_base (i : Fin (2 * n)) : TestFnR2 :=
        if hi : i.1 < n then ((gevreyScaledBump ε hε).fn.partialIter (a ⟨i.1, hi⟩) (b ⟨i.1, hi⟩)).reflect1
        else (gevreyScaledBump ε hε).fn.partialIter (a ⟨i.1 - n, by omega⟩) (b ⟨i.1 - n, by omega⟩)
      let shift (i : Fin (2 * n)) : ℝ × ℝ :=
        if hi : i.1 < n then (-(p ⟨i.1, hi⟩).1, (p ⟨i.1, hi⟩).2) else p ⟨i.1 - n, by omega⟩
      have hsupp_rho : (gevreyScaledBump ε hε).fn.SupportedIn 1 := fun x hx => by
        have hball : x ∉ euclidOpenDisk ε := fun hm => by
          have hlt : x.1 ^ 2 + x.2 ^ 2 < 1 := by
            have : ε ^ 2 ≤ 1 := by nlinarith [hε, hε1]
            exact lt_of_lt_of_le hm this
          push_cast at hx
          rcases hx with h | h | h | h
          · have : 1 ≤ x.1 ^ 2 := by nlinarith [h]
            nlinarith [sq_nonneg x.2]
          · have : 1 ≤ x.1 ^ 2 := by nlinarith [h]
            nlinarith [sq_nonneg x.2]
          · have : 1 ≤ x.2 ^ 2 := by nlinarith [h]
            nlinarith [sq_nonneg x.1]
          · have : 1 ≤ x.2 ^ 2 := by nlinarith [h]
            nlinarith [sq_nonneg x.1]
        exact (gevreyScaledBump ε hε).diskSupp x hball
      have hsupp_g (i : Fin (2 * n)) : (g_base i).SupportedIn 2 := by
        dsimp only [g_base]; split_ifs with hi
        · intro x hx
          push_cast at hx
          exact TestFnR2.partialIter_supportedIn _ _ hsupp_rho (-x.1, x.2) (by
            push_cast
            rcases hx with h | h | h | h
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inl (by linarith)
            · exact Or.inr (Or.inr (Or.inl (by linarith)))
            · exact Or.inr (Or.inr (Or.inr (by linarith))))
        · intro x hx
          push_cast at hx
          exact TestFnR2.partialIter_supportedIn _ _ hsupp_rho x (by
            push_cast
            rcases hx with h | h | h | h
            · exact Or.inl (by linarith)
            · exact Or.inr (Or.inl (by linarith))
            · exact Or.inr (Or.inr (Or.inl (by linarith)))
            · exact Or.inr (Or.inr (Or.inr (by linarith))))
      have hact_eq : dirHDInfListSchwinger m hm lam hlam (((l k).map fun f => f.fn.reflect1) ++ (l k).map PosTestFnR2.fn) =
          phi4R2HDSchwinger m hm lam hlam (2 * n) (fun i => (g_base i).euclidAct 0 (shift i)) := by
        unfold dirHDInfListSchwinger phi4R2HDSchwinger
        have hlen2 : (((l k).map fun f => f.fn.reflect1) ++ (l k).map PosTestFnR2.fn).length = 2 * n := by
          simp [hlen]; omega
        have hcongr : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (f : Fin n₁ → TestFnR2) (g : Fin n₂ → TestFnR2),
            (∀ i : Fin n₁, f i = g (i.cast heq)) →
            dirHDInfSchwinger m hm lam hlam n₁ f = dirHDInfSchwinger m hm lam hlam n₂ g := by
          intro n₁ n₂ heq f g hfg; subst heq; congr 1; funext i; exact hfg i
        refine hcongr hlen2 _ _ fun i => ?_
        have heu_tr (f : TestFnR2) (q : ℝ × ℝ) : f.euclidAct 0 q = f.translate q := by
          ext x; simp [TestFnR2.euclidAct, rot2D]
        rw [heu_tr]
        by_cases hi : i.1 < n
        · rw [List.get_eq_getElem, List.getElem_append_left (by simp [hlen, hi]), List.getElem_map]
          simp only [g_base, shift, Fin.val_cast, hi, ↓reduceDIte]
          have hgi := hget ⟨i.1, hi⟩
          rw [List.get_eq_getElem] at hgi; simp only [Fin.val_cast] at hgi
          rw [hgi]; ext x
          simp only [TestFnR2.reflect1_toFun, TestFnR2.translate_toFun]
          congr 1; ext <;> ring
        · have hi2 : i.1 - n < n := by have hlt := i.2; omega
          rw [List.get_eq_getElem, List.getElem_append_right (by simp [hlen]; omega), List.getElem_map]
          simp only [List.length_map, hlen, g_base, shift, Fin.val_cast, hi, ↓reduceDIte]
          have hgi := hget ⟨i.1 - n, hi2⟩
          rw [List.get_eq_getElem] at hgi; simp only [Fin.val_cast] at hgi
          exact hgi
      rw [hact_eq]
      have hE0_bd := hE0 (2 * n) g_base (fun _ => 0) shift hsupp_g
      refine hE0_bd.trans ?_
      have hfac_bd : ((2 * n).factorial : ℝ) ≤ (2 * n : ℝ) ^ (2 * n) := by
        exact_mod_cast Nat.factorial_le_pow (2 * n)
      have hA_bd : A₀ ^ (2 * n) ≤ A ^ (2 * n) := pow_le_pow_left₀ hA₀.le (le_max_right _ _) _
      have hprod_g : ∏ i : Fin (2 * n), (g_base i).supNorm =
          (∏ i : Fin n, ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).supNorm) ^ 2 := by
        have hcast : (∏ i : Fin (2 * n), (g_base i).supNorm) =
            ∏ i : Fin (n + n), (g_base (i.cast (by omega))).supNorm :=
          Finset.prod_equiv (finCongr (by omega)) (by simp) fun _ _ => rfl
        rw [hcast, Fin.prod_univ_add, sq]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => by simp [g_base, i.2, TestFnR2.supNorm_reflect1]
        · refine Finset.prod_congr rfl fun i _ => by simp [g_base]
      have hprod_gev : ∏ i : Fin n, ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).supNorm ≤
          C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2) := by
        have hstep (i : Fin n) : ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).supNorm ≤
            C₀ * ε⁻¹ ^ (2 + a i + b i) * (32 : ℝ) ^ (a i + b i) *
              (((a i).factorial : ℝ) * ((b i).factorial : ℝ)) ^ 2 := by
          have h1 := gevreyScaledBump_partialIter_supNorm_le hε (a i) (b i)
          have hC : gevreyNormConst ^ 2 ≤ C₀ := le_max_right _ _
          have h2 : gevreyNormConst ^ 2 * ε⁻¹ ^ (2 + a i + b i) * (32 : ℝ) ^ (a i + b i) *
              (((a i).factorial : ℝ) ^ 2 * ((b i).factorial : ℝ) ^ 2) ≤
              C₀ * ε⁻¹ ^ (2 + a i + b i) * (32 : ℝ) ^ (a i + b i) *
                (((a i).factorial : ℝ) * ((b i).factorial : ℝ)) ^ 2 := by
            rw [mul_pow]
            have hnn : (0 : ℝ) ≤ ε⁻¹ ^ (2 + a i + b i) * (32 : ℝ) ^ (a i + b i) *
              (((a i).factorial : ℝ) ^ 2 * ((b i).factorial : ℝ) ^ 2) := by positivity
            have hmul := mul_le_mul_of_nonneg_right hC hnn
            linarith
          exact h1.trans h2
        refine (Finset.prod_le_prod (fun _ _ => TestFnR2.supNorm_nonneg _) fun i _ => hstep i).trans ?_
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow]
        have hexp1 : ∑ i : Fin n, (2 + a i + b i) = 2 * n + deg := by
          have hsplit : (∑ i : Fin n, (2 + a i + b i)) = (∑ _i : Fin n, 2) + ∑ i : Fin n, (a i + b i) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by omega
          rw [hsplit, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        rw [hexp1, hsum]
        have hfac_prod : ∏ i : Fin n, ((a i).factorial : ℝ) * ((b i).factorial : ℝ) ≤ (deg.factorial : ℝ) := by
          have hnat : ∏ i : Fin n, (a i).factorial * (b i).factorial ≤ deg.factorial := by
            rw [← hsum]
            calc ∏ i : Fin n, (a i).factorial * (b i).factorial
                ≤ ∏ i : Fin n, (a i + b i).factorial :=
                  Finset.prod_le_prod' fun i _ =>
                    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (a i) (b i))
              _ ≤ (∑ i : Fin n, (a i + b i)).factorial := prod_factorial_le_sum_factorial Finset.univ _
          exact_mod_cast hnat
        have hfac_sq : (∏ i : Fin n, ((a i).factorial : ℝ) * ((b i).factorial : ℝ)) ^ 2 ≤ (deg.factorial : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hfac_prod 2
        exact mul_le_mul_of_nonneg_left hfac_sq (by positivity)
      rw [hprod_g]
      have hprod_sq : (∏ i : Fin n, ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).supNorm) ^ 2 ≤
          (C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => TestFnR2.supNorm_nonneg _) hprod_gev 2
      calc ((2 * n).factorial : ℝ) * A₀ ^ (2 * n) * (∏ i : Fin n, ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).supNorm) ^ 2
          ≤ ((2 * n : ℝ) ^ (2 * n) * A ^ (2 * n)) *
              (C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) ^ 2 :=
            mul_le_mul (mul_le_mul hfac_bd hA_bd (by positivity) (by positivity)) hprod_sq (sq_nonneg _) (by positivity)
        _ = ((2 * n : ℝ) ^ n * A ^ n * C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]; ring
    exact le_of_sq_le_sq hnorm_sq (by positivity)
  calc ∑ k : Fin K, ‖dirHDOSMkCLin hm hlam (Finsupp.single (l k) (c k))‖
      ≤ ∑ k : Fin K, ‖c k‖ * ((2 * n : ℝ) ^ n * A ^ n * C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k : Fin K, ‖c k‖) * ((2 * n : ℝ) ^ n * A ^ n * C₀ ^ n * ε⁻¹ ^ (2 * n + deg) * (32 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hcw (by positivity)

/-! ### Headline Inductive Multi-Cut Derivative Bound -/

private lemma iter_sq_bound {x : ℕ → ℝ} {K : ℝ} (hx : ∀ r, 0 ≤ x r) (hK : 0 ≤ K)
    (hstep : ∀ r, (x r) ^ 2 ≤ K * x (r + 1)) :
    ∀ r : ℕ, (x 0) ^ (2 ^ r) ≤ K ^ (2 ^ r - 1) * x r
  | 0 => by simp
  | r + 1 => by
    have ih := iter_sq_bound hx hK hstep r
    have hsq := pow_le_pow_left₀ (pow_nonneg (hx 0) _) ih 2
    rw [← pow_mul, mul_comm (2 ^ r) 2, ← pow_succ', mul_pow, ← pow_mul] at hsq
    refine hsq.trans ((mul_le_mul_of_nonneg_left (hstep r) (by positivity)).trans_eq ?_)
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have hexp : (2 ^ r - 1) * 2 + 1 = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    rw [← mul_assoc, ← pow_succ, hexp]

/-- **Headline Inductive Multi-Cut OS Derivative Bound (OS 1975):**
for every `d : ℕ`, there exist `C_d ≥ 1` and `N_d, D_d : ℕ` (independent of `ε, α, β, τ, y`) such
that for ALL `ε ∈ (0, 1]`, ALL multi-indices `α, β : Fin d → ℕ`, ALL `τ : Fin d → ℝ` with `∀ j, 0 < τ j`,
and ALL `y : Fin d → ℝ`,
`‖mkCLin (regStatePoly ε d α β τ y)‖ ≤ C_d * ε⁻¹^N_d * (∏ 2^{α_j+β_j} α_j! β_j! / τ_j^{α_j+β_j}) * (1 + ∑(α_j+β_j))^{D_d} * ∏ (1 + τ_j)^d`. -/
theorem norm_regStateVec_deriv_le (d : ℕ) :
    ∃ (C_d : ℝ) (N_d D_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (α β : Fin d → ℕ)
        (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → ℝ),
        ‖dirHDOSMkCLin hm hlam (regStatePoly ε hε d α β τ hτ y)‖ ≤
          C_d * ε⁻¹ ^ N_d *
            (∏ j : Fin d, (2 : ℝ) ^ (α j + β j) * ((α j).factorial : ℝ) * ((β j).factorial : ℝ) / (τ j) ^ (α j + β j)) *
            (1 + (∑ j : Fin d, (α j + β j) : ℝ)) ^ D_d *
            ∏ j : Fin d, (1 + τ j) ^ d := by
  obtain ⟨A, hA1, hGev⟩ := norm_mkCLin_le_of_hasGevreyBound hm hlam
  let C₀ : ℝ := max 1 (gevreyNormConst ^ 2)
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  induction d with
  | zero =>
    refine ⟨max 1 (2 * A * C₀), 2, 0, le_max_left _ _, fun {ε} hε hε1 _ _ _ _ _ => ?_⟩
    have h0 := hGev hε hε1 (hasGevreyBound_base ε hε)
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, add_zero,
      pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_pow, pow_one, regStatePoly] at h0 ⊢
    calc _ ≤ 2 * A * C₀ * ε⁻¹ ^ 2 := by simpa [C₀] using h0
      _ ≤ max 1 (2 * A * C₀) * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  | succ d ih =>
    rcases ih with ⟨C_d, N_d, D_d, hCd1, hIH⟩
    let K_step : ℝ := 64 * ((d + 1 : ℕ) : ℝ) * (4 * ((d + 2 : ℕ) : ℝ)) ^ (d + 2) * (A * C₀) ^ (d + 2)
    have hK_ge1 : 1 ≤ K_step := by
      have h1 : (1 : ℝ) ≤ 64 * ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : (1 : ℝ) ≤ (4 * ((d + 2 : ℕ) : ℝ)) ^ (d + 2) := one_le_pow₀ (by push_cast; linarith)
      have h3 : (1 : ℝ) ≤ (A * C₀) ^ (d + 2) := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hA1 hC₀1)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    refine ⟨C_d * K_step, N_d + (2 * d + 5), D_d + (d + 4), one_le_mul_of_one_le_of_one_le hCd1 hK_ge1,
      fun {ε} hε hε1 α β τ hτ y => ?_⟩
    have hεinv1 : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr hε1
    let α' : Fin d → ℕ := fun j => α j.succ
    let β' : Fin d → ℕ := fun j => β j.succ
    let τ' : Fin d → ℝ := fun j => τ j.succ
    let hτ' : ∀ j, 0 < τ' j := fun j => hτ j.succ
    let y' : Fin d → ℝ := fun j => y j.succ
    let tail : CPosPolyR2 := regStatePoly ε hε d α' β' τ' hτ' y'
    let R : CPosPolyR2 := CPosPolyR2.timeShift (τ 0) (hτ 0).le
      (CPosPolyR2.spaceShift (y 0) (CPosPolyR2.derivLCIter (α 0) (β 0) tail))
    let N_tot : ℕ := ∑ j : Fin (d + 1), (α j + β j)
    let N_tail : ℕ := ∑ j : Fin d, (α' j + β' j)
    have hN_eq : N_tot = (α 0 + β 0) + N_tail := Fin.sum_univ_succ _
    let U_d : ℝ := C_d * ε⁻¹ ^ N_d *
      (∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j)) *
      (1 + (N_tail : ℝ)) ^ D_d * ∏ j : Fin d, (1 + τ' j) ^ d
    have htail_le : ‖dirHDOSMkCLin hm hlam tail‖ ≤ U_d := by
      simpa only [U_d, N_tail, Nat.cast_sum, Nat.cast_add] using hIH hε hε1 α' β' τ' hτ' y'
    let K_tilde : ℝ := ((2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0)) * U_d
    have hK_pos : 0 < K_tilde := by
      have hU_pos : 0 < U_d := by
        have h1 : 0 < ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j) :=
          Finset.prod_pos fun j _ => by have := hτ' j; have := Nat.factorial_pos (α' j); have := Nat.factorial_pos (β' j); positivity
        have h2 : 0 < ∏ j : Fin d, (1 + τ' j) ^ d := Finset.prod_pos fun j _ => pow_pos (by linarith [hτ' j]) d
        positivity
      have h0 : 0 < (2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0) := by
        have := hτ 0; have := Nat.factorial_pos (α 0); have := Nat.factorial_pos (β 0); positivity
      exact mul_pos h0 hU_pos
    let W : ℕ → ℝ := fun r => ‖dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 ^ r) R)‖
    have hW_step (r : ℕ) : (W r) ^ 2 ≤ K_tilde * W (r + 1) := by
      have hsq : (W r) ^ 2 = ‖⟪dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 ^ r) R),
          dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 ^ r) R)⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      rw [hsq, inner_prependPrefix_eq hm hlam ε hε (2 ^ r) R R, show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ']]
      have hcauchy := dirHDOSMkCLin_inner_derivLCIter_shift_norm_le hm hlam (α 0) (β 0)
        (dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 ^ (r + 1)) R)) tail (hτ 0) (y 0)
      refine hcauchy.trans ?_
      dsimp only [K_tilde, W]
      have h0 : 0 ≤ (2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0) := by
        have := hτ 0; positivity
      have hmul := mul_le_mul_of_nonneg_left htail_le
        (mul_nonneg h0 (norm_nonneg (dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 ^ (r + 1)) R))))
      linarith
    let m_opt : ℕ := Nat.clog 2 (N_tot + 1)
    let P_m : ℕ := 2 ^ m_opt
    have hPm_ge : N_tot + 1 ≤ P_m := Nat.le_pow_clog (by norm_num) (N_tot + 1)
    have hPm_pos : 0 < P_m := by omega
    have hPm_le : P_m ≤ 2 * (N_tot + 1) := by
      by_cases h0 : N_tot = 0
      · simp [P_m, m_opt, h0]
      · have hclog : 1 ≤ m_opt := Nat.clog_pos (by norm_num) (by omega)
        have hlt : 2 ^ (m_opt - 1) < N_tot + 1 := by
          by_contra hnot; push Not at hnot
          have := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hnot; omega
        have hpow : P_m = 2 * 2 ^ (m_opt - 1) := by dsimp [P_m]; rw [← pow_succ', Nat.sub_add_cancel hclog]
        omega
    have hiter := iter_sq_bound (fun _ => norm_nonneg _) hK_pos.le hW_step m_opt
    let M : ℝ := K_step * ε⁻¹ ^ (2 * d + 5) * (1 + (N_tot : ℝ)) ^ (d + 4) * ∏ j : Fin (d + 1), (1 + τ j)
    have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => by linarith [hτ j])
    have hK_lower : 1 ≤ K_tilde * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot := by
      have hfac_ge1 (j : Fin (d + 1)) : 1 ≤ (2 : ℝ) ^ (α j + β j) * ((α j).factorial : ℝ) * ((β j).factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (α j + β j) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ ((α j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (α j)
        have h3 : (1 : ℝ) ≤ ((β j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (β j)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
      have hU_ge : ∏ j : Fin d, ((1 + τ' j) ^ (α' j + β' j))⁻¹ ≤ U_d := by
        have hprod_ge : ∏ j : Fin d, ((1 + τ' j) ^ (α' j + β' j))⁻¹ ≤
            ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j) :=
          Finset.prod_le_prod (fun j _ => inv_nonneg.mpr (pow_nonneg (by linarith [hτ' j]) _)) fun j _ => by
            rw [div_eq_mul_inv]
            have hinv : ((1 + τ' j) ^ (α' j + β' j))⁻¹ ≤ ((τ' j) ^ (α' j + β' j))⁻¹ :=
              inv_anti₀ (pow_pos (hτ' j) _) (pow_le_pow_left₀ (hτ' j).le (by linarith) _)
            exact hinv.trans (le_mul_of_one_le_left (inv_nonneg.mpr (pow_nonneg (hτ' j).le _)) (hfac_ge1 j.succ))
        have hpref1 : 1 ≤ C_d * ε⁻¹ ^ N_d := one_le_mul_of_one_le_of_one_le hCd1 (one_le_pow₀ hεinv1)
        have hN1 : 1 ≤ (1 + (N_tail : ℝ)) ^ D_d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N_tail])
        have htau1 : 1 ≤ ∏ j : Fin d, (1 + τ' j) ^ d := Finset.one_le_prod fun j _ => one_le_pow₀ (by linarith [hτ' j])
        have hnn : 0 ≤ ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j) :=
          Finset.prod_nonneg fun j _ => by have := hτ' j; positivity
        calc ∏ j : Fin d, ((1 + τ' j) ^ (α' j + β' j))⁻¹
            ≤ ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j) := hprod_ge
          _ ≤ (C_d * ε⁻¹ ^ N_d) * _ := le_mul_of_one_le_left hnn hpref1
          _ ≤ _ * (1 + (N_tail : ℝ)) ^ D_d := le_mul_of_one_le_right (by positivity) hN1
          _ ≤ U_d := le_mul_of_one_le_right (by positivity) htau1
      have h0_ge : ((1 + τ 0) ^ (α 0 + β 0))⁻¹ ≤
          (2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0) := by
        rw [div_eq_mul_inv]
        exact (inv_anti₀ (pow_pos (hτ 0) _) (pow_le_pow_left₀ (hτ 0).le (by linarith) _)).trans
          (le_mul_of_one_le_left (inv_nonneg.mpr (pow_nonneg (hτ 0).le _)) (hfac_ge1 0))
      have hK_ge : ∏ j : Fin (d + 1), ((1 + τ j) ^ (α j + β j))⁻¹ ≤ K_tilde := by
        rw [Fin.prod_univ_succ]
        exact mul_le_mul h0_ge hU_ge (Finset.prod_nonneg fun j _ => inv_nonneg.mpr (pow_nonneg (by linarith [hτ' j]) _))
          (by have := hτ 0; positivity)
      have hprod_ge1 : ∏ j : Fin (d + 1), (1 + τ j) ^ (α j + β j) ≤ (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot := by
        rw [← Finset.prod_pow]
        exact Finset.prod_le_prod (fun j _ => pow_nonneg (by linarith [hτ j]) _) fun j _ =>
          pow_le_pow_right₀ (by linarith [hτ j]) (Finset.single_le_sum (f := fun i => α i + β i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      have hpos_p : 0 < ∏ j : Fin (d + 1), (1 + τ j) ^ (α j + β j) :=
        Finset.prod_pos fun j _ => pow_pos (by linarith [hτ j]) _
      calc (1 : ℝ) = (∏ j : Fin (d + 1), ((1 + τ j) ^ (α j + β j))⁻¹) * ∏ j : Fin (d + 1), (1 + τ j) ^ (α j + β j) := by
            rw [Finset.prod_inv_distrib, inv_mul_cancel₀ hpos_p.ne']
        _ ≤ K_tilde * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot :=
            mul_le_mul hK_ge hprod_ge1 hpos_p.le hK_pos.le
    have hWm_le : W m_opt * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot ≤ M ^ P_m := by
      have hG_tail := hasGevreyBound_regStatePoly ε hε d α' β' τ' hτ' y'
      have hG_R := hasGevreyBound_timeShift (hasGevreyBound_spaceShift
        (hasGevreyBound_derivLCIter hG_tail (α 0) (β 0)) (y 0)) (hτ 0).le
      have hG_Wm := hasGevreyBound_prependPrefix hG_R P_m
      have hdeg_eq : N_tail + α 0 + β 0 = N_tot := by rw [hN_eq]; omega
      have hWm_raw := hGev hε hε1 hG_Wm
      rw [hdeg_eq] at hWm_raw
      have hwt : (2 * ((d + 1 : ℕ) : ℝ)) ^ (α 0 + β 0) * (2 * ((d + 1 : ℕ) : ℝ)) ^ N_tail =
          (2 * ((d + 1 : ℕ) : ℝ)) ^ N_tot := by rw [← pow_add, hN_eq]
      rw [hwt] at hWm_raw
      have hNlePm : N_tot ≤ P_m := by omega
      have h1 : (2 * ((d + 1 : ℕ) : ℝ)) ^ N_tot * (32 : ℝ) ^ N_tot ≤ (64 * ((d + 1 : ℕ) : ℝ)) ^ P_m := by
        rw [← mul_pow, show 2 * ((d + 1 : ℕ) : ℝ) * 32 = 64 * ((d + 1 : ℕ) : ℝ) by ring]
        exact pow_le_pow_right₀ (by push_cast; linarith) hNlePm
      have h2 : (2 * ((P_m + (d + 1) : ℕ) : ℝ)) ^ (P_m + (d + 1)) ≤
          ((4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2)) ^ P_m := by
        rw [← pow_mul]
        have hbase : 2 * ((P_m + (d + 1) : ℕ) : ℝ) ≤ 4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) := by
          have hPm_r : (P_m : ℝ) ≤ 2 * ((N_tot : ℝ) + 1) := by exact_mod_cast hPm_le
          have h1 : (d + 1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) := by
            have hle1 : (1 : ℝ) ≤ 1 + (N_tot : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N_tot]
            have hle2 : (d + 1 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
            exact hle2.trans (le_mul_of_one_le_right (by positivity) hle1)
          have h2 : (P_m : ℝ) ≤ ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) := by
            have hle : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
            calc (P_m : ℝ) ≤ 2 * (1 + (N_tot : ℝ)) := by linarith
              _ ≤ ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
          push_cast at h1 h2 ⊢; linarith
        have hexp : P_m + (d + 1) ≤ (d + 2) * P_m := by
          have hmul : d + 1 ≤ (d + 1) * P_m := Nat.le_mul_of_pos_right (d + 1) hPm_pos
          have hsplit : (d + 2) * P_m = P_m + (d + 1) * P_m := by ring
          omega
        have hbase_ge1 : (1 : ℝ) ≤ 4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ)) :=
          one_le_mul_of_one_le_of_one_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) d])
            (by linarith [Nat.cast_nonneg (α := ℝ) N_tot])
        calc (2 * ((P_m + (d + 1) : ℕ) : ℝ)) ^ (P_m + (d + 1))
            ≤ (4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (P_m + (d + 1)) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ ≤ (4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ ((d + 2) * P_m) :=
              pow_le_pow_right₀ hbase_ge1 hexp
      have h3 : (A * C₀) ^ (P_m + (d + 1)) ≤ ((A * C₀) ^ (d + 2)) ^ P_m := by
        rw [← pow_mul]
        have hmul : d + 1 ≤ (d + 1) * P_m := Nat.le_mul_of_pos_right (d + 1) hPm_pos
        have hsplit : (d + 2) * P_m = P_m + (d + 1) * P_m := by ring
        exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hA1 hC₀1) (by omega)
      have h4 : ε⁻¹ ^ (2 * (P_m + (d + 1)) + N_tot) ≤ (ε⁻¹ ^ (2 * d + 5)) ^ P_m := by
        rw [← pow_mul]
        have hmul : 2 * (d + 1) ≤ 2 * (d + 1) * P_m := Nat.le_mul_of_pos_right _ hPm_pos
        have hsplit : (2 * d + 5) * P_m = 2 * P_m + 2 * (d + 1) * P_m + P_m := by ring
        exact pow_le_pow_right₀ hεinv1 (by omega)
      have h5 : ((N_tot.factorial : ℝ) ^ 2) ≤ ((1 + (N_tot : ℝ)) ^ 2) ^ P_m := by
        have hfn : (N_tot.factorial : ℝ) ≤ (1 + (N_tot : ℝ)) ^ N_tot :=
          (by exact_mod_cast Nat.factorial_le_pow N_tot : (N_tot.factorial : ℝ) ≤ (N_tot : ℝ) ^ N_tot).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
        calc ((N_tot.factorial : ℝ) ^ 2) ≤ ((1 + (N_tot : ℝ)) ^ N_tot) ^ 2 := pow_le_pow_left₀ (by positivity) hfn 2
          _ = ((1 + (N_tot : ℝ)) ^ 2) ^ N_tot := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((1 + (N_tot : ℝ)) ^ 2) ^ P_m := pow_le_pow_right₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N_tot])) hNlePm
      have h6 : (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot ≤ (∏ j : Fin (d + 1), (1 + τ j)) ^ P_m :=
        pow_le_pow_right₀ (Finset.one_le_prod fun j _ => by linarith [hτ j]) hNlePm
      have hrearr : W m_opt * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot ≤
          ((2 * ((d + 1 : ℕ) : ℝ)) ^ N_tot * (32 : ℝ) ^ N_tot) *
          (2 * ((P_m + (d + 1) : ℕ) : ℝ)) ^ (P_m + (d + 1)) *
          (A * C₀) ^ (P_m + (d + 1)) *
          ε⁻¹ ^ (2 * (P_m + (d + 1)) + N_tot) *
          ((N_tot.factorial : ℝ) ^ 2) *
          (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot := by
        refine (mul_le_mul_of_nonneg_right hWm_raw (pow_nonneg (Finset.prod_nonneg fun j _ => by linarith [hτ j]) _)).trans_eq ?_
        dsimp only [C₀]; rw [mul_pow A (max 1 (gevreyNormConst ^ 2))]; ring
      refine hrearr.trans ?_
      have hnn12 : 0 ≤ (64 * ((d + 1 : ℕ) : ℝ)) ^ P_m * ((4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2)) ^ P_m := by positivity
      have hnn123 : 0 ≤ (64 * ((d + 1 : ℕ) : ℝ)) ^ P_m * ((4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2)) ^ P_m *
          ((A * C₀) ^ (d + 2)) ^ P_m := mul_nonneg hnn12 (by positivity)
      have hnn1234 : 0 ≤ (64 * ((d + 1 : ℕ) : ℝ)) ^ P_m * ((4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2)) ^ P_m *
          ((A * C₀) ^ (d + 2)) ^ P_m * (ε⁻¹ ^ (2 * d + 5)) ^ P_m := mul_nonneg hnn123 (by positivity)
      have hnn12345 : 0 ≤ (64 * ((d + 1 : ℕ) : ℝ)) ^ P_m * ((4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2)) ^ P_m *
          ((A * C₀) ^ (d + 2)) ^ P_m * (ε⁻¹ ^ (2 * d + 5)) ^ P_m * ((1 + (N_tot : ℝ)) ^ 2) ^ P_m := mul_nonneg hnn1234 (by positivity)
      have hm12 := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hm123 := mul_le_mul hm12 h3 (by positivity) hnn12
      have hm1234 := mul_le_mul hm123 h4 (by positivity) hnn123
      have hm12345 := mul_le_mul hm1234 h5 (by positivity) hnn1234
      have hprod_all := mul_le_mul hm12345 h6
        (pow_nonneg (Finset.prod_nonneg fun j _ => by linarith [hτ j]) _) hnn12345
      refine hprod_all.trans_eq ?_
      simp only [← mul_pow]
      refine congr_arg (· ^ P_m) ?_
      dsimp only [M, K_step]
      have h1_pow : (4 * ((d + 2 : ℕ) : ℝ) * (1 + (N_tot : ℝ))) ^ (d + 2) =
          (4 * ((d + 2 : ℕ) : ℝ)) ^ (d + 2) * (1 + (N_tot : ℝ)) ^ (d + 2) := mul_pow _ _ _
      have h2_pow : (1 + (N_tot : ℝ)) ^ (d + 2) * (1 + (N_tot : ℝ)) ^ 2 = (1 + (N_tot : ℝ)) ^ (d + 4) := by
        rw [← pow_add]
      rw [h1_pow]
      set t1 := (64 * ((d + 1 : ℕ) : ℝ))
      set t2 := (4 * ((d + 2 : ℕ) : ℝ)) ^ (d + 2)
      set t3 := (A * C₀) ^ (d + 2)
      set t4 := ε⁻¹ ^ (2 * d + 5)
      set t5 := (1 + (N_tot : ℝ)) ^ (d + 2)
      set t6 := (1 + (N_tot : ℝ)) ^ 2
      set t7 := ∏ j : Fin (d + 1), (1 + τ j)
      calc t1 * (t2 * t5) * t3 * t4 * t6 * t7
          = (t1 * t2 * t3) * t4 * (t5 * t6) * t7 := by ring
        _ = (t1 * t2 * t3) * t4 * (1 + (N_tot : ℝ)) ^ (d + 4) * t7 := by rw [h2_pow]
    have hW0_pow : (W 0) ^ P_m ≤ (K_tilde * M) ^ P_m := by
      have hWm_K : W m_opt ≤ K_tilde * M ^ P_m := by
        have hpos_t : 0 < (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot :=
          pow_pos (Finset.prod_pos fun j _ => by linarith [hτ j]) _
        have hmul := mul_le_mul_of_nonneg_right hK_lower (pow_nonneg hM_nn P_m)
        have h1 : W m_opt * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot ≤
            (K_tilde * M ^ P_m) * (∏ j : Fin (d + 1), (1 + τ j)) ^ N_tot :=
          hWm_le.trans (by linarith)
        exact le_of_mul_le_mul_right h1 hpos_t
      calc (W 0) ^ P_m ≤ K_tilde ^ (P_m - 1) * W m_opt := hiter
        _ ≤ K_tilde ^ (P_m - 1) * (K_tilde * M ^ P_m) := mul_le_mul_of_nonneg_left hWm_K (by positivity)
        _ = (K_tilde * M) ^ P_m := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hPm_pos, ← mul_pow]
    have hW0_le : W 0 ≤ K_tilde * M :=
      le_of_pow_le_pow_left₀ hPm_pos.ne' (mul_nonneg hK_pos.le hM_nn) hW0_pow
    change W 0 ≤ _
    refine hW0_le.trans ?_
    have hN_le : (1 + (N_tail : ℝ)) ^ D_d ≤ (1 + (N_tot : ℝ)) ^ D_d :=
      pow_le_pow_left₀ (by positivity) (by
        have hle : (N_tail : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (show N_tail ≤ N_tot by omega)
        linarith) D_d
    have htau_prod : (∏ j : Fin d, (1 + τ' j) ^ d) * (∏ j : Fin (d + 1), (1 + τ j)) ≤
        ∏ j : Fin (d + 1), (1 + τ j) ^ (d + 1) := by
      rw [Fin.prod_univ_succ (f := fun j : Fin (d + 1) => (1 + τ j)),
        Fin.prod_univ_succ (f := fun j : Fin (d + 1) => (1 + τ j) ^ (d + 1))]
      have h0 : 1 + τ 0 ≤ (1 + τ 0) ^ (d + 1) := le_self_pow₀ (by linarith [hτ 0]) (by omega)
      have hrest : (∏ j : Fin d, (1 + τ' j) ^ d) * (∏ j : Fin d, (1 + τ' j)) =
          ∏ j : Fin d, (1 + τ' j) ^ (d + 1) := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => (pow_succ _ _).symm
      calc (∏ j : Fin d, (1 + τ' j) ^ d) * ((1 + τ 0) * ∏ j : Fin d, (1 + τ' j))
          = (1 + τ 0) * ((∏ j : Fin d, (1 + τ' j) ^ d) * ∏ j : Fin d, (1 + τ' j)) := by ring
        _ = (1 + τ 0) * ∏ j : Fin d, (1 + τ' j) ^ (d + 1) := by rw [hrest]
        _ ≤ (1 + τ 0) ^ (d + 1) * ∏ j : Fin d, (1 + τ' j) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right h0 (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ' j]) _)
    have hN_cast : (∑ j : Fin (d + 1), ((α j : ℝ) + (β j : ℝ))) = (N_tot : ℝ) := by
      dsimp only [N_tot]; push_cast; rfl
    rw [hN_cast]
    dsimp only [K_tilde, U_d, M]
    rw [Fin.prod_univ_succ (f := fun j : Fin (d + 1) =>
        (2 : ℝ) ^ (α j + β j) * ((α j).factorial : ℝ) * ((β j).factorial : ℝ) / (τ j) ^ (α j + β j)),
      pow_add ε⁻¹ N_d (2 * d + 5), pow_add (1 + (N_tot : ℝ)) D_d (d + 4)]
    have hstep1 :
        ((2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0)) *
        (C_d * ε⁻¹ ^ N_d *
          (∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j)) *
          (1 + (N_tail : ℝ)) ^ D_d * ∏ j : Fin d, (1 + τ' j) ^ d) *
        (K_step * ε⁻¹ ^ (2 * d + 5) * (1 + (N_tot : ℝ)) ^ (d + 4) * ∏ j : Fin (d + 1), (1 + τ j)) =
        (C_d * K_step * (ε⁻¹ ^ N_d * ε⁻¹ ^ (2 * d + 5)) *
          (((2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0)) *
            ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j)) *
          (1 + (N_tot : ℝ)) ^ (d + 4)) *
        ((1 + (N_tail : ℝ)) ^ D_d * ((∏ j : Fin d, (1 + τ' j) ^ d) * ∏ j : Fin (d + 1), (1 + τ j))) := by ring
    rw [hstep1]
    have hstep2 : (1 + (N_tail : ℝ)) ^ D_d * ((∏ j : Fin d, (1 + τ' j) ^ d) * ∏ j : Fin (d + 1), (1 + τ j)) ≤
        (1 + (N_tot : ℝ)) ^ D_d * ∏ j : Fin (d + 1), (1 + τ j) ^ (d + 1) :=
      mul_le_mul hN_le htau_prod
        (mul_nonneg (Finset.prod_nonneg fun j _ => pow_nonneg (by linarith [hτ' j]) _)
          (Finset.prod_nonneg fun j _ => by linarith [hτ j])) (by positivity)
    have hpref_nn : 0 ≤ C_d * K_step * (ε⁻¹ ^ N_d * ε⁻¹ ^ (2 * d + 5)) *
        (((2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0)) *
          ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j)) *
        (1 + (N_tot : ℝ)) ^ (d + 4) := by
      have h0 : 0 ≤ (2 : ℝ) ^ (α 0 + β 0) * ((α 0).factorial : ℝ) * ((β 0).factorial : ℝ) / (τ 0) ^ (α 0 + β 0) := by
        have := hτ 0; positivity
      have h1 : 0 ≤ ∏ j : Fin d, (2 : ℝ) ^ (α' j + β' j) * ((α' j).factorial : ℝ) * ((β' j).factorial : ℝ) / (τ' j) ^ (α' j + β' j) :=
        Finset.prod_nonneg fun j _ => by have := hτ' j; positivity
      positivity
    exact (mul_le_mul_of_nonneg_left hstep2 hpref_nn).trans_eq (by ring)

end

end SymmetryPhysics.QFT2D.Phi42D
