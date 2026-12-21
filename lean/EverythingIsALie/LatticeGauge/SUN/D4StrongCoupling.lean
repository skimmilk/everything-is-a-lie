/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SUN.D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.SU2.D4StrongCoupling

/-!
# All-Rank 4D Finite-Volume `SU(N)` Strong-Coupling Plaquette Bounds & Decoupled `R × T` Area Law

Lifts `LatticeSU2D4StrongCoupling` from `SU(2)` to **every `CompactSU N` (`N ≥ 2`, including
`SU(3)` QCD)** directly on `suNHaarMeasure N`, matching the `exp (β * suNReTr N U)` action
convention of `LatticeSUND4ReflectionPositivity`:

1. **Exact All-`N` Entrywise Boltzmann Integral & Fundamental-Character Second Moment:**
   `suNHaar_entry_exp_eq_plaqW` (`∫ exp(β Re Tr U) · U_{ij} dU = δ_{ij} W_p(N, β)`),
   `suNHaar_entry_zero`, `suNHaar_reTr_zero`, `suNHaar_norm_entry_sq` (`∫ ‖U_{ij}‖² dU = 1 / N`),
   and `suNHaar_norm_trace_sq` (`∫ ‖Tr U‖² dU = 1`).
2. **Exact Non-Perturbative Single-Plaquette & String-Tension Bounds (`N ≥ 2`):**
   `1 ≤ suNPlaqZ N β`, `suNPlaqW N 0 = 0`, `suNPlaqW N β < suNPlaqZ N β`,
   `0 < suNPlaqW N β` (for `β > 0`), `suNPlaqW N β ≤ (β / N) * exp (β * N)` (for `β ≥ 0`), and
   `log (N / β) - β * N ≤ suNStringTension2D N β` (for `β > 0`).
3. **Exact 4D `1 × 1` Single-Plaquette Evaluation, Decoupled `R × T` Area Law & `SU(3)` QCD:**
   `suN_4d_single_plaq_exact_and_bounds`, `suN_decoupled_prod_haar_exact`,
   `suN_decoupled_rect_wilson_area_law`, `su3_qcd_single_plaq_and_decoupled_area_law`, and
   `lattice_suN_d4_strong_coupling_master`.

**Scope boundary:** All results hold strictly on finite lattices (with the area law on decoupled
independent plaquette products). The 4D thermodynamic limit, uniform-in-volume 4D `SU(N)` area law,
continuum scaling `β → ∞`, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real
noncomputable section

/-! ### 1. Single-Plaquette Integrals & Elementary `CompactSU N` Symmetry Matrices -/

/-- Single-plaquette `SU(N)` partition function `Z_p(N, β) = ∫_{SU(N)} exp(β Re Tr U) dU`. -/
def suNPlaqZ (N : ℕ) (β : ℝ) : ℝ := ∫ U, Real.exp (β * suNReTr N U) ∂(suNHaarMeasure N)
/-- Single-plaquette `SU(N)` normalized-trace numerator `W_p(N, β) = ∫_{SU(N)} (Re Tr U / N) exp(β Re Tr U) dU`. -/
def suNPlaqW (N : ℕ) (β : ℝ) : ℝ := ∫ U, (suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U) ∂(suNHaarMeasure N)
/-- Exact decoupled/2D `SU(N)` string tension `σ_N(β) = -log (W_p(N, β) / Z_p(N, β))`. -/
def suNStringTension2D (N : ℕ) (β : ℝ) : ℝ := -Real.log (suNPlaqW N β / suNPlaqZ N β)

private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 :=
  (mul_eq_zero.mp (show (2 : ℂ) * z = 0 by linear_combination h)).resolve_left (by norm_num)
private lemma integral_complex_ofReal_suN (N : ℕ) {f : CompactSU N → ℝ} (hf : Continuous f) :
    (∫ U, ((f U : ℝ) : ℂ) ∂(suNHaarMeasure N)) = ((∫ U, f U ∂(suNHaarMeasure N) : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm (integrable_of_continuous_compact hf)
private def diagPhaseVec {N : ℕ} (i j : Fin N) : Fin N → ℂ :=
  fun k => if k = i then Complex.I else if k = j then -Complex.I else 1

/-- Diagonal phase element `diag(I_i, -I_j, 1, ..., 1) ∈ CompactSU N` for `i ≠ j`. -/
private def suNDiagPhase {N : ℕ} {i j : Fin N} (hij : i ≠ j) : CompactSU N :=
  ⟨Matrix.diagonal (diagPhaseVec i j), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext a b; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, diagPhaseVec]
        by_cases hai : a = i
        · simp [hai]
        · by_cases haj : a = j
          · subst haj; simp [hij.symm]
          · simp [hai, haj]
      · simp [hab, Ne.symm hab]
    · rw [Matrix.det_diagonal]
      have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ (diagPhaseVec i j) (Finset.mem_univ i),
        ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin N)).erase i) (diagPhaseVec i j) hj_mem,
        Finset.prod_eq_one fun k hk => by simp [diagPhaseVec, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]]
      simp [diagPhaseVec, hij.symm]⟩

private lemma suNDiagPhase_mul_entry {N : ℕ} {i j : Fin N} (hij : i ≠ j) (U : CompactSU N) (a b : Fin N) :
    (suNDiagPhase hij * U).1 a b = diagPhaseVec i j a * U.1 a b := Matrix.diagonal_mul (diagPhaseVec i j) U.1 a b

private lemma suNDiagPhase_conj_ij {N : ℕ} {i j : Fin N} (hij : i ≠ j) (U : CompactSU N) :
    (suNDiagPhase hij * U * (suNDiagPhase hij)⁻¹).1 i j = -U.1 i j := by
  change ((suNDiagPhase hij * U).1 * star (Matrix.diagonal (diagPhaseVec i j))) i j = -U.1 i j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ _) h), suNDiagPhase_mul_entry]
  simp only [↓reduceIte, diagPhaseVec, hij.symm, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
  calc Complex.I * U.1 i j * Complex.I = (Complex.I * Complex.I) * U.1 i j := by ring
    _ = -U.1 i j := by rw [Complex.I_mul_I]; ring

/-- Diagonal sign element `diag(-1_i, -1_j, 1, ..., 1) = (suNDiagPhase hij)² ∈ CompactSU N`. -/
private def suNDiagSign {N : ℕ} {i j : Fin N} (hij : i ≠ j) : CompactSU N := suNDiagPhase hij * suNDiagPhase hij

private lemma suNDiagSign_mul_entry {N : ℕ} {i j : Fin N} (hij : i ≠ j) (U : CompactSU N) (a b : Fin N) :
    (suNDiagSign hij * U).1 a b = (if a = i ∨ a = j then (-1 : ℂ) else 1) * U.1 a b := by
  rw [suNDiagSign, mul_assoc, suNDiagPhase_mul_entry, suNDiagPhase_mul_entry]
  by_cases hai : a = i
  · simp [hai, diagPhaseVec, ← mul_assoc]
  · by_cases haj : a = j
    · subst haj; simp [hij.symm, diagPhaseVec, ← mul_assoc]
    · simp [hai, haj, diagPhaseVec]

private lemma suNReTr_suNDiagSign_lt {N : ℕ} {i j : Fin N} (hij : i ≠ j) : suNReTr N (suNDiagSign hij) < (N : ℝ) := by
  rw [suNReTr_eq_sum_diag, show (N : ℝ) = ∑ _k : Fin N, (1 : ℝ) by simp]
  refine Finset.sum_lt_sum (fun k _ => (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_suN_entry_le_one N _ k k)))
    ⟨i, Finset.mem_univ i, ?_⟩
  have h := suNDiagSign_mul_entry hij (1 : CompactSU N) i i; rw [mul_one] at h; rw [h]
  change (((if i = i ∨ i = j then (-1 : ℂ) else 1) * (1 : Matrix (Fin N) (Fin N) ℂ) i i).re) < 1; simp

/-- Signed coordinate swap `S ∈ CompactSU N` swapping `i` and `j` with `S i j = 1`, `S j i = -1`. -/
private def suNSignedSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j) : CompactSU N :=
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j; let s : Fin N → ℂ := fun a => if a = j then -1 else 1
  ⟨(Matrix.diagonal s).submatrix id σ, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; refine ⟨?_, ?_⟩
    · ext a c; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (σ a) (fun b _ hb => by simp [show a ≠ σ b from fun h => hb (by rw [h, Equiv.swap_apply_self])])
        (fun h => absurd (Finset.mem_univ _) h), Equiv.swap_apply_self, if_pos rfl]
      by_cases hac : a = c
      · subst hac; simp only [↓reduceIte, s]; split_ifs <;> simp
      · simp [hac, Ne.symm hac]
    · have htr : (Matrix.diagonal s).transpose = Matrix.diagonal s := by
        ext a b; by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, htr, Matrix.det_diagonal,
        Equiv.Perm.sign_swap hij, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j),
        Finset.prod_eq_one fun a ha => by simp [s, (Finset.mem_erase.mp ha).1]]; simp [s]⟩

private lemma suNSignedSwap_conj_diag {N : ℕ} {i j : Fin N} (hij : i ≠ j) (U : CompactSU N) :
    (suNSignedSwap hij * U * (suNSignedSwap hij)⁻¹).1 i i = U.1 j j := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j; let s : Fin N → ℂ := fun a => if a = j then -1 else 1
  let M : Matrix (Fin N) (Fin N) ℂ := (Matrix.diagonal s).submatrix id σ
  have hL : (M * U.1) i j = U.1 j j := by
    simp only [M, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [show i ≠ σ b from fun h => hb (by have := congrArg σ h; simpa [σ] using this.symm)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [σ, s, hij]
  change ((M * U.1) * star M) i i = U.1 j j
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun b _ hb => by
    simp [M, Matrix.star_apply, show i ≠ σ b from fun h => hb (by have := congrArg σ h; simpa [σ] using this.symm)])
    (fun h => absurd (Finset.mem_univ _) h), hL]; simp [M, Matrix.star_apply, σ, s, hij]

private lemma suNSignedSwap_mul_right_norm {N : ℕ} {i j : Fin N} (hij : i ≠ j) (U : CompactSU N) (a : Fin N) :
    ‖(U * suNSignedSwap hij).1 a i‖ = ‖U.1 a j‖ := by
  let σ : Equiv.Perm (Fin N) := Equiv.swap i j; let s : Fin N → ℂ := fun k => if k = j then -1 else 1
  change ‖(U.1 * (Matrix.diagonal s).submatrix id σ) a i‖ = ‖U.1 a j‖
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [σ, hb]) (fun h => absurd (Finset.mem_univ _) h)]; simp [σ, s]

/-! ### 2. Exact Entrywise `SU(N)` Boltzmann Integral & Fundamental-Character Second Moment -/

/-- **Exact Elementary Entrywise `SU(N)` Boltzmann Integral** for every `N : ℕ`:
`∫_{SU(N)} exp(β Re Tr U) · U_{ij} dU = δ_{ij} W_p(N, β)`. -/
theorem suNHaar_entry_exp_eq_plaqW (N : ℕ) (β : ℝ) (i j : Fin N) :
    ∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1 i j ∂(suNHaarMeasure N) =
      if i = j then ((suNPlaqW N β : ℝ) : ℂ) else 0 := by
  let F : Fin N → Fin N → CompactSU N → ℂ := fun a b U => ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1 a b
  have hFc : ∀ a b, Continuous (F a b) := fun a b =>
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))).mul (continuous_suN_entry N a b)
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hdiag_eq : ∀ k : Fin N, ∫ U, F k k U ∂(suNHaarMeasure N) = ∫ U, F i i U ∂(suNHaarMeasure N) := fun k => by
      by_cases hki : k = i
      · subst hki; rfl
      · rw [← mp_integral_comp (measurePreserving_left_right_mul_suN N (suNSignedSwap (Ne.symm hki)) (suNSignedSwap (Ne.symm hki))⁻¹) (hFc i i)]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [F, suNReTr_conj, suNSignedSwap_conj_diag])
    have hsum : (N : ℂ) * (∫ U, F i i U ∂(suNHaarMeasure N)) = ∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace ∂(suNHaarMeasure N) := by
      calc (N : ℂ) * (∫ U, F i i U ∂(suNHaarMeasure N)) = ∑ k : Fin N, ∫ U, F k k U ∂(suNHaarMeasure N) := by simp [hdiag_eq]
        _ = ∫ U, (∑ k : Fin N, F k k U) ∂(suNHaarMeasure N) := (integral_finsetSum _ fun k _ => integrable_of_continuous_compact (hFc k k)).symm
        _ = ∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace ∂(suNHaarMeasure N) :=
            integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [F, Matrix.trace, Matrix.diag, ← Finset.mul_sum])
    have htr_c : Continuous (fun U : CompactSU N => ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace) :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))).mul (continuous_finsetSum _ fun k _ => continuous_suN_entry N k k)
    have h2 : (2 : ℂ) * ((N : ℂ) * (∫ U, F i i U ∂(suNHaarMeasure N))) = (2 : ℂ) * ((N : ℂ) * ((suNPlaqW N β : ℝ) : ℂ)) := by
      rw [hsum]
      calc (2 : ℂ) * (∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace ∂(suNHaarMeasure N))
          = (∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace ∂(suNHaarMeasure N)) + (∫ U, ((Real.exp (β * suNReTr N U⁻¹) : ℝ) : ℂ) * (U⁻¹).1.trace ∂(suNHaarMeasure N)) := by
            rw [mp_integral_comp (measurePreserving_inv_suN N) htr_c]; ring
        _ = ∫ U, (((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1.trace + ((Real.exp (β * suNReTr N U⁻¹) : ℝ) : ℂ) * (U⁻¹).1.trace) ∂(suNHaarMeasure N) :=
            (integral_add (integrable_of_continuous_compact htr_c) (integrable_of_continuous_compact (htr_c.comp continuous_inv))).symm
        _ = ∫ U, (((2 * (N : ℝ) * ((suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U)) : ℝ) : ℂ)) ∂(suNHaarMeasure N) :=
            integral_congr_ae (Filter.Eventually.of_forall fun U => by
              dsimp only; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
              have hinv_tr : (U⁻¹).1.trace = star U.1.trace := by change (star U.1).trace = star U.1.trace; simp [Matrix.trace, Matrix.diag, Matrix.star_apply]
              rw [suNReTr_inv, hinv_tr, ← mul_add, Complex.star_def, Complex.add_conj, ← Complex.ofReal_mul]
              congr 1; change Real.exp (β * suNReTr N U) * (2 * suNReTr N U) = _; field_simp [hN0])
        _ = (2 : ℂ) * ((N : ℂ) * ((suNPlaqW N β : ℝ) : ℂ)) := by
            rw [integral_complex_ofReal_suN N (f := fun U => 2 * (N : ℝ) * ((suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U)))
              (continuous_const.mul (((suNReTr_continuous N).div_const _).mul (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))))),
              integral_const_mul]; unfold suNPlaqW; push_cast; ring
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (Nat.cast_ne_zero.mpr (Fin.pos i).ne')) (by rw [mul_assoc, h2, mul_assoc])
  · simp only [hij, ↓reduceIte]
    exact complex_eq_zero_of_eq_neg <| by
      calc ∫ U, F i j U ∂(suNHaarMeasure N) = ∫ U, F i j (suNDiagPhase hij * U * (suNDiagPhase hij)⁻¹) ∂(suNHaarMeasure N) :=
            (mp_integral_comp (measurePreserving_left_right_mul_suN N (suNDiagPhase hij) (suNDiagPhase hij)⁻¹) (hFc i j)).symm
        _ = ∫ U, -(F i j U) ∂(suNHaarMeasure N) := integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [F, suNReTr_conj, suNDiagPhase_conj_ij hij U, mul_neg])
        _ = -(∫ U, F i j U ∂(suNHaarMeasure N)) := integral_neg _

/-- Every matrix entry has Haar mean zero on `CompactSU N` for `N ≥ 2`. -/
theorem suNHaar_entry_zero {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) : ∫ U, U.1 i j ∂(suNHaarMeasure N) = 0 := by
  let k : Fin N := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hki : k ≠ i := by
    intro h; simp only [k] at h; split_ifs at h with h0
    · have hv := congrArg Fin.val h; dsimp at hv; omega
    · have hv := congrArg Fin.val h; dsimp at hv; exact h0 hv.symm
  exact complex_eq_zero_of_eq_neg <| by
    calc ∫ U, U.1 i j ∂(suNHaarMeasure N) = ∫ U, (suNDiagSign hki.symm * U).1 i j ∂(suNHaarMeasure N) :=
          (mp_integral_comp (measurePreserving_mul_left (suNHaarMeasure N) (suNDiagSign hki.symm)) (continuous_suN_entry N i j)).symm
      _ = ∫ U, -(U.1 i j) ∂(suNHaarMeasure N) := integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [suNDiagSign_mul_entry]; simp)
      _ = -(∫ U, U.1 i j ∂(suNHaarMeasure N)) := integral_neg _

/-- Real trace `suNReTr N` has Haar mean zero on `CompactSU N` for `N ≥ 2`. -/
theorem suNHaar_reTr_zero {N : ℕ} (hN : 2 ≤ N) : ∫ U, suNReTr N U ∂(suNHaarMeasure N) = 0 := by
  simp_rw [suNReTr_eq_sum_diag]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous_compact (f := fun U : CompactSU N => (U.1 i i).re) (Complex.continuous_re.comp (continuous_suN_entry N i i))]
  refine Finset.sum_eq_zero fun i _ => ?_; change ∫ U, Complex.reCLM (U.1 i i) ∂(suNHaarMeasure N) = 0
  rw [Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact (continuous_suN_entry N i i)), suNHaar_entry_zero hN i i, map_zero]

/-- Exact entry second moment `∫_{SU(N)} ‖U_{ij}‖² dU = 1 / N` for every `N : ℕ` and `i, j : Fin N`. -/
theorem suNHaar_norm_entry_sq (N : ℕ) (i j : Fin N) : ∫ U, ‖U.1 i j‖ ^ 2 ∂(suNHaarMeasure N) = (1 : ℝ) / (N : ℝ) := by
  have hc : ∀ k : Fin N, Continuous (fun U : CompactSU N => ‖U.1 i k‖ ^ 2) := fun k => (continuous_norm.comp (continuous_suN_entry N i k)).pow 2
  have heq : ∀ k : Fin N, ∫ U, ‖U.1 i k‖ ^ 2 ∂(suNHaarMeasure N) = ∫ U, ‖U.1 i j‖ ^ 2 ∂(suNHaarMeasure N) := fun k => by
    by_cases hkj : k = j
    · subst hkj; rfl
    · rw [← mp_integral_comp (measurePreserving_mul_right (suNHaarMeasure N) (suNSignedSwap hkj)) (hc k)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [suNSignedSwap_mul_right_norm])
  have hrow : ∀ U : CompactSU N, ∑ k : Fin N, ‖U.1 i k‖ ^ 2 = 1 := fun U => by
    have hre := congrArg Complex.re (congrFun (congrFun U.2.1.2 i) i)
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : (N : ℝ) * (∫ U, ‖U.1 i j‖ ^ 2 ∂(suNHaarMeasure N)) = 1 := by
    calc (N : ℝ) * (∫ U, ‖U.1 i j‖ ^ 2 ∂(suNHaarMeasure N)) = ∑ k : Fin N, ∫ U, ‖U.1 i k‖ ^ 2 ∂(suNHaarMeasure N) := by simp [heq]
      _ = ∫ U, (∑ k : Fin N, ‖U.1 i k‖ ^ 2) ∂(suNHaarMeasure N) := (integral_finsetSum _ fun k _ => integrable_of_continuous_compact (hc k)).symm
      _ = ∫ _U : CompactSU N, (1 : ℝ) ∂(suNHaarMeasure N) := integral_congr_ae (Filter.Eventually.of_forall hrow)
      _ = 1 := by simp
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  field_simp [hN0]; linarith

/-- Fundamental-character Schur orthogonality: `∫_{SU(N)} ‖Tr U‖² dU = 1` for every `N ≥ 1`. -/
theorem suNHaar_norm_trace_sq {N : ℕ} (hN : 0 < N) : ∫ U, ‖U.1.trace‖ ^ 2 ∂(suNHaarMeasure N) = 1 := by
  have hoff : ∀ i j : Fin N, i ≠ j → ∫ U, U.1 i i * star (U.1 j j) ∂(suNHaarMeasure N) = 0 := fun i j hij =>
    complex_eq_zero_of_eq_neg <| by
      have hc : Continuous (fun U : CompactSU N => U.1 i i * star (U.1 j j)) := (continuous_suN_entry N i i).mul (continuous_star.comp (continuous_suN_entry N j j))
      calc ∫ U, U.1 i i * star (U.1 j j) ∂(suNHaarMeasure N) = ∫ U, (suNDiagPhase hij * U).1 i i * star ((suNDiagPhase hij * U).1 j j) ∂(suNHaarMeasure N) :=
            (mp_integral_comp (measurePreserving_mul_left (suNHaarMeasure N) (suNDiagPhase hij)) hc).symm
        _ = ∫ U, -(U.1 i i * star (U.1 j j)) ∂(suNHaarMeasure N) :=
            integral_congr_ae (Filter.Eventually.of_forall fun U => by
              dsimp only; rw [suNDiagPhase_mul_entry, suNDiagPhase_mul_entry]
              simp only [diagPhaseVec, ↓reduceIte, hij.symm, star_mul, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
              calc Complex.I * U.1 i i * ((starRingEnd ℂ) (U.1 j j) * Complex.I) = (Complex.I * Complex.I) * (U.1 i i * (starRingEnd ℂ) (U.1 j j)) := by ring
                _ = -(U.1 i i * (starRingEnd ℂ) (U.1 j j)) := by rw [Complex.I_mul_I]; ring)
        _ = -(∫ U, U.1 i i * star (U.1 j j) ∂(suNHaarMeasure N)) := integral_neg _
  have hexp : ∀ U : CompactSU N, ‖U.1.trace‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, (U.1 i i * star (U.1 j j)).re := fun U => by
    have h1 : (U.1.trace * star U.1.trace).re = ‖U.1.trace‖ ^ 2 := by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← h1]; simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]; exact Finset.sum_comm
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_of_continuous_compact (f := fun U : CompactSU N => ∑ j : Fin N, (U.1 i i * star (U.1 j j)).re)
    (continuous_finsetSum _ fun j _ => Complex.continuous_re.comp ((continuous_suN_entry N i i).mul (continuous_star.comp (continuous_suN_entry N j j))))]
  have hinner : ∀ i : Fin N, ∫ U, (∑ j : Fin N, (U.1 i i * star (U.1 j j)).re) ∂(suNHaarMeasure N) = (1 : ℝ) / (N : ℝ) := fun i => by
    rw [integral_finsetSum _ fun j _ => integrable_of_continuous_compact (f := fun U : CompactSU N => (U.1 i i * star (U.1 j j)).re)
      (Complex.continuous_re.comp ((continuous_suN_entry N i i).mul (continuous_star.comp (continuous_suN_entry N j j))))]
    rw [Finset.sum_eq_single i (fun j _ hji => by
      change ∫ U, Complex.reCLM (U.1 i i * star (U.1 j j)) ∂(suNHaarMeasure N) = 0
      rw [Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact (f := fun U : CompactSU N => U.1 i i * star (U.1 j j))
        ((continuous_suN_entry N i i).mul (continuous_star.comp (continuous_suN_entry N j j)))), hoff i j hji.symm, map_zero])
      (fun h => absurd (Finset.mem_univ _) h), ← suNHaar_norm_entry_sq N i i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re])
  simp_rw [hinner]; simp [Nat.cast_ne_zero.mpr hN.ne']

/-- Second-moment trace bound `∫_{SU(N)} (Re Tr U)² dU ≤ 1` for every `N ≥ 1`. -/
theorem suNHaar_reTr_sq_le_one {N : ℕ} (hN : 0 < N) : ∫ U, (suNReTr N U) ^ 2 ∂(suNHaarMeasure N) ≤ 1 := by
  rw [← suNHaar_norm_trace_sq hN]
  refine integral_mono (integrable_of_continuous_compact ((suNReTr_continuous N).pow 2))
    (integrable_of_continuous_compact ((continuous_norm.comp (continuous_finsetSum _ fun k _ => continuous_suN_entry N k k)).pow 2)) fun U => ?_
  have hle : |suNReTr N U| ≤ ‖U.1.trace‖ := Complex.abs_re_le_norm U.1.trace
  nlinarith [sq_abs (suNReTr N U), abs_nonneg (suNReTr N U), norm_nonneg U.1.trace]

/-! ### 3. Exact Non-Perturbative Single-Plaquette & String-Tension Bounds (`N ≥ 2`) -/

theorem suNPlaqZ_pos (N : ℕ) (β : ℝ) : 0 < suNPlaqZ N β := by
  have hge : ∀ U : CompactSU N, Real.exp (-(|β| * (N : ℝ))) ≤ Real.exp (β * suNReTr N U) := fun U =>
    Real.exp_le_exp.mpr <| by
      have hmul : |β * suNReTr N U| ≤ |β| * (N : ℝ) := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_suNReTr_le N U) (abs_nonneg β)
      linarith [(abs_le.mp hmul).1]
  exact lt_of_lt_of_le (Real.exp_pos _) <|
    (show Real.exp (-(|β| * (N : ℝ))) = ∫ _U : CompactSU N, _ ∂(suNHaarMeasure N) by simp).trans_le
      (integral_mono (integrable_const _) (integrable_of_continuous_compact (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))) hge)

theorem suNPlaqZ_zero (N : ℕ) : suNPlaqZ N 0 = 1 := by simp [suNPlaqZ]

theorem suNPlaqZ_ge_one {N : ℕ} (hN : 2 ≤ N) (β : ℝ) : 1 ≤ suNPlaqZ N β := by
  have hlin : ∫ U, (1 + β * suNReTr N U) ∂(suNHaarMeasure N) = 1 := by
    rw [integral_add (integrable_const (1 : ℝ)) (integrable_of_continuous_compact (f := fun U : CompactSU N => β * suNReTr N U) (continuous_const.mul (suNReTr_continuous N))),
      integral_const_mul, suNHaar_reTr_zero hN]; simp
  rw [← hlin]
  exact integral_mono (integrable_of_continuous_compact (f := fun U : CompactSU N => 1 + β * suNReTr N U) (continuous_const.add (continuous_const.mul (suNReTr_continuous N))))
    (integrable_of_continuous_compact (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))))
    fun U => by linarith [Real.add_one_le_exp (β * suNReTr N U)]

theorem suNPlaqW_zero {N : ℕ} (hN : 2 ≤ N) : suNPlaqW N 0 = 0 := by simp [suNPlaqW, integral_div, suNHaar_reTr_zero hN]

private lemma suNHaar_integral_pos_of_nonneg_of_pos {N : ℕ} {f : CompactSU N → ℝ}
    (hf : Continuous f) (hnn : ∀ U, 0 ≤ f U) {U₀ : CompactSU N} (hpos : 0 < f U₀) : 0 < ∫ U, f U ∂(suNHaarMeasure N) := by
  let s : Set (CompactSU N) := {U | f U₀ / 2 < f U}; have hs_open : IsOpen s := isOpen_lt continuous_const hf
  have hs_pos : 0 < (suNHaarMeasure N).real s := ENNReal.toReal_pos (hs_open.measure_ne_zero (suNHaarMeasure N) ⟨U₀, by show f U₀ / 2 < f U₀; linarith⟩) (measure_ne_top _ _)
  refine lt_of_lt_of_le (mul_pos hs_pos (half_pos hpos)) ?_
  rw [show (suNHaarMeasure N).real s * (f U₀ / 2) = ∫ U, s.indicator (fun _ => f U₀ / 2) U ∂(suNHaarMeasure N) by rw [integral_indicator hs_open.measurableSet, setIntegral_const, smul_eq_mul]]
  refine integral_mono ((integrable_const (f U₀ / 2)).indicator hs_open.measurableSet) (integrable_of_continuous_compact hf) fun U => ?_
  by_cases hU : U ∈ s
  · rw [Set.indicator_of_mem hU]; exact le_of_lt hU
  · rw [Set.indicator_of_notMem hU]; exact hnn U

theorem suNPlaqW_lt_suNPlaqZ {N : ℕ} (hN : 2 ≤ N) (β : ℝ) : suNPlaqW N β < suNPlaqZ N β := by
  let f : CompactSU N → ℝ := fun U => (1 - suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U)
  have hf : Continuous f := (continuous_const.sub ((suNReTr_continuous N).div_const _)).mul (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hnn : ∀ U : CompactSU N, 0 ≤ f U := fun U => mul_nonneg (sub_nonneg.mpr ((div_le_one hNpos).mpr (le_trans (le_abs_self _) (abs_suNReTr_le N U)))) (Real.exp_pos _).le
  let i0 : Fin N := ⟨0, by omega⟩; let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have hpos : 0 < f (suNDiagSign h01) := mul_pos (sub_pos.mpr ((div_lt_one hNpos).mpr (suNReTr_suNDiagSign_lt h01))) (Real.exp_pos _)
  have hdiff : ∫ U, f U ∂(suNHaarMeasure N) = suNPlaqZ N β - suNPlaqW N β := by
    rw [show f = fun U => Real.exp (β * suNReTr N U) - (suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U) from funext fun U => by dsimp [f]; ring]
    exact integral_sub (integrable_of_continuous_compact (f := fun U : CompactSU N => Real.exp (β * suNReTr N U)) (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))))
      (integrable_of_continuous_compact (f := fun U : CompactSU N => (suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U)) (((suNReTr_continuous N).div_const _).mul (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))))
  linarith [suNHaar_integral_pos_of_nonneg_of_pos hf hnn hpos]

private lemma suNPlaqW_eq_sub_one {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    suNPlaqW N β = ∫ U, (suNReTr N U / (N : ℝ)) * (Real.exp (β * suNReTr N U) - 1) ∂(suNHaarMeasure N) := by
  have h1 : Integrable (fun U : CompactSU N => (suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U)) (suNHaarMeasure N) :=
    integrable_of_continuous_compact (((suNReTr_continuous N).div_const _).mul (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))))
  have h2 : Integrable (fun U : CompactSU N => suNReTr N U / (N : ℝ)) (suNHaarMeasure N) := integrable_of_continuous_compact ((suNReTr_continuous N).div_const _)
  rw [show (fun U : CompactSU N => (suNReTr N U / (N : ℝ)) * (Real.exp (β * suNReTr N U) - 1)) =
      fun U => (suNReTr N U / (N : ℝ)) * Real.exp (β * suNReTr N U) - suNReTr N U / (N : ℝ) from funext fun U => by ring,
    integral_sub h1 h2, integral_div, suNHaar_reTr_zero hN, zero_div, sub_zero]; rfl

theorem suNPlaqW_pos_of_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) : 0 < suNPlaqW N β := by
  rw [suNPlaqW_eq_sub_one hN β]; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine suNHaar_integral_pos_of_nonneg_of_pos
    (((suNReTr_continuous N).div_const _).mul ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).sub continuous_const))
    (fun U => by
      rcases le_or_gt 0 (suNReTr N U) with hge | hlt
      · exact mul_nonneg (div_nonneg hge hNpos.le) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hβ.le hge)))
      · exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hlt.le hNpos.le)
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ.le hlt.le))))
    (U₀ := 1) (by rw [suNReTr_one, div_self hNpos.ne', one_mul, sub_pos, Real.one_lt_exp_iff]; exact mul_pos hβ hNpos)

private lemma abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht)), abs_of_nonneg ht]
    have h2 : (-t + 1) * Real.exp t ≤ 1 := by
      calc (-t + 1) * Real.exp t ≤ Real.exp (-t) * Real.exp t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  · rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr ht)), abs_of_neg ht]
    linarith [Real.add_one_le_exp t, le_mul_of_one_le_right (show (0 : ℝ) ≤ -t by linarith) (Real.one_le_exp (show (0 : ℝ) ≤ -t by linarith))]

/-- Sharp strong-coupling plaquette numerator bound `W_p(N, β) ≤ (β / N) * exp (β * N)` for all `N ≥ 2`, `β ≥ 0`. -/
theorem suNPlaqW_le_beta_exp {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    suNPlaqW N β ≤ (β / (N : ℝ)) * Real.exp (β * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [suNPlaqW_eq_sub_one hN β]
  have hpt : ∀ U : CompactSU N, (suNReTr N U / (N : ℝ)) * (Real.exp (β * suNReTr N U) - 1) ≤ ((β / (N : ℝ)) * Real.exp (β * (N : ℝ))) * (suNReTr N U) ^ 2 := fun U => by
    set x := suNReTr N U
    calc (x / (N : ℝ)) * (Real.exp (β * x) - 1) ≤ (|x| / (N : ℝ)) * |Real.exp (β * x) - 1| := (le_abs_self _).trans_eq (by rw [abs_mul, abs_div, abs_of_pos hNpos])
      _ ≤ (|x| / (N : ℝ)) * (|β * x| * Real.exp |β * x|) := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le (β * x)) (div_nonneg (abs_nonneg x) hNpos.le)
      _ ≤ (|x| / (N : ℝ)) * ((β * |x|) * Real.exp (β * (N : ℝ))) := by
          rw [abs_mul, abs_of_nonneg hβ]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_suNReTr_le N U) hβ)) (mul_nonneg hβ (abs_nonneg x))) (div_nonneg (abs_nonneg x) hNpos.le)
      _ = ((β / (N : ℝ)) * Real.exp (β * (N : ℝ))) * x ^ 2 := by rw [← sq_abs x]; ring
  calc ∫ U, (suNReTr N U / (N : ℝ)) * (Real.exp (β * suNReTr N U) - 1) ∂(suNHaarMeasure N)
      ≤ ∫ U, ((β / (N : ℝ)) * Real.exp (β * (N : ℝ))) * (suNReTr N U) ^ 2 ∂(suNHaarMeasure N) :=
        integral_mono (integrable_of_continuous_compact (((suNReTr_continuous N).div_const _).mul ((Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))).sub continuous_const)))
          (integrable_of_continuous_compact (continuous_const.mul ((suNReTr_continuous N).pow 2))) hpt
    _ = ((β / (N : ℝ)) * Real.exp (β * (N : ℝ))) * ∫ U, (suNReTr N U) ^ 2 ∂(suNHaarMeasure N) := integral_const_mul _ _
    _ ≤ ((β / (N : ℝ)) * Real.exp (β * (N : ℝ))) * 1 := mul_le_mul_of_nonneg_left (suNHaar_reTr_sq_le_one (by omega)) (mul_nonneg (div_nonneg hβ hNpos.le) (Real.exp_pos _).le)
    _ = (β / (N : ℝ)) * Real.exp (β * (N : ℝ)) := mul_one _

/-- Positivity and strong-coupling lower bound on the `SU(N)` string tension for all `N ≥ 2`, `β > 0`. -/
theorem suNStringTension2D_pos_and_lower_bound {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    0 < suNStringTension2D N β ∧ Real.log ((N : ℝ) / β) - β * (N : ℝ) ≤ suNStringTension2D N β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWpos := suNPlaqW_pos_of_pos hN hβ; have hZpos := suNPlaqZ_pos N β
  have hratio_pos : 0 < suNPlaqW N β / suNPlaqZ N β := div_pos hWpos hZpos
  have hratio_le : suNPlaqW N β / suNPlaqZ N β ≤ (β / (N : ℝ)) * Real.exp (β * (N : ℝ)) :=
    (div_le_div_of_nonneg_left hWpos.le zero_lt_one (suNPlaqZ_ge_one hN β)).trans (by simpa using suNPlaqW_le_beta_exp hN hβ.le)
  refine ⟨neg_pos.mpr (Real.log_neg hratio_pos ((div_lt_one hZpos).mpr (suNPlaqW_lt_suNPlaqZ hN β))), ?_⟩
  have hlog := Real.log_le_log hratio_pos hratio_le
  rw [Real.log_mul (div_pos hβ hNpos).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_div hβ.ne' hNpos.ne'] at hlog
  rw [suNStringTension2D, Real.log_div hNpos.ne' hβ.ne']; linarith

/-! ### 4. Exact 4D `1 × 1` Single-Plaquette Evaluation & Non-Perturbative Bounds -/

def plaqExpectSUN4D (N : ℕ) (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : ℝ :=
  (∫ U, (suNReTr N (plaqSUN_4D U p) / (N : ℝ)) * wilsonBoltzmannSUN_4D N β U ∂(suNConfigMeasure4D N L)) / partitionFnSUN4D N L β

private lemma unitPlaq4D_eq_zero_suN (p : Plaq4D unitPlaqL4) : p = unitPlaq0 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμν hμ hν
  fin_cases μ <;> fin_cases ν <;> try exact absurd hμν (by decide)
  all_goals try (simp [unitPlaqL4] at hμ hν)
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun σ => ?_)))
  fin_cases σ
  · exact hμ
  · exact hν
  · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [unitPlaqL4] using (v 2).2))
  · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [unitPlaqL4] using (v 3).2))

theorem suN_4d_single_plaq_pushforward (N : ℕ) {f : CompactSU N → ℝ} (hf : Continuous f) :
    ∫ U, f (plaqSUN_4D U unitPlaq0) ∂(suNConfigMeasure4D N unitPlaqL4) = ∫ V, f V ∂(suNHaarMeasure N) := by
  let e0 : SU2Link4D unitPlaqL4 := mkLink4D (fun _ => 0) 0 (by decide)
  let splitL : CompactSU N × ({e : SU2Link4D unitPlaqL4 // e ≠ e0} → CompactSU N) → SUNConfig4D N unitPlaqL4 :=
    fun p e => if h : e = e0 then p.1 else p.2 ⟨e, h⟩
  have hcont : Continuous splitL := continuous_pi fun e => by unfold splitL; split_ifs; exact continuous_fst; exact (continuous_apply _).comp continuous_snd
  have hmp : MeasurePreserving splitL ((suNHaarMeasure N).prod (Measure.pi fun _ : {e : SU2Link4D unitPlaqL4 // e ≠ e0} => suNHaarMeasure N)) (suNConfigMeasure4D N unitPlaqL4) := by
    refine ⟨hcont.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hs),
      show splitL ⁻¹' (Set.univ.pi s) = s e0 ×ˢ Set.univ.pi (fun e : {e : SU2Link4D unitPlaqL4 // e ≠ e0} => s e.1) from by
        ext ⟨u0, uR⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, splitL]
        refine ⟨fun h => ⟨by simpa using h e0, fun e => by simpa [e.2] using h e.1⟩, fun ⟨h0, hR⟩ e => ?_⟩
        by_cases he : e = e0
        · subst he; simpa using h0
        · simpa [he] using hR ⟨e, he⟩,
      Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase (Finset.univ : Finset (SU2Link4D unitPlaqL4)) (fun e => suNHaarMeasure N (s e)) (Finset.mem_univ e0)]
    congr 1; exact (Finset.prod_subtype (Finset.univ.erase e0) (p := fun e => e ≠ e0) (fun _ => by simp) (fun e => suNHaarMeasure N (s e))).symm
  have hfc : Continuous (fun U : SUNConfig4D N unitPlaqL4 => f (plaqSUN_4D U unitPlaq0)) := hf.comp (plaqSUN_4D_continuous unitPlaq0)
  rw [← mp_integral_comp hmp hfc, integral_prod_symm (fun p => f (plaqSUN_4D (splitL p) unitPlaq0)) (integrable_of_continuous_compact (hfc.comp hcont))]
  have hinner : ∀ uR : {e : SU2Link4D unitPlaqL4 // e ≠ e0} → CompactSU N,
      (∫ u0, f (plaqSUN_4D (splitL (u0, uR)) unitPlaq0) ∂(suNHaarMeasure N)) = ∫ V, f V ∂(suNHaarMeasure N) := fun uR => by
    let e2 : SU2Link4D unitPlaqL4 := mkLink4D (step4D (fun _ => 0) 0 (by decide)) 1 (by decide)
    let e3 : SU2Link4D unitPlaqL4 := mkLink4D (step4D (fun _ => 0) 1 (by decide)) 0 (by decide)
    let e4 : SU2Link4D unitPlaqL4 := mkLink4D (fun _ => 0) 1 (by decide)
    have h2 : e2 ≠ e0 := by decide
    have h3 : e3 ≠ e0 := by decide
    have h4 : e4 ≠ e0 := by decide
    set rest : CompactSU N := uR ⟨e2, h2⟩ * (uR ⟨e3, h3⟩)⁻¹ * (uR ⟨e4, h4⟩)⁻¹
    simp_rw [show ∀ u0 : CompactSU N, plaqSUN_4D (splitL (u0, uR)) unitPlaq0 = u0 * rest from fun u0 => by
      change splitL (u0, uR) e0 * splitL (u0, uR) e2 * (splitL (u0, uR) e3)⁻¹ * (splitL (u0, uR) e4)⁻¹ = u0 * rest
      simp only [splitL, ↓reduceDIte, h2, h3, h4, rest]; group]
    exact mp_integral_comp (measurePreserving_mul_right (suNHaarMeasure N) rest) hf
  simp_rw [hinner]; simp

/-- **Exact 4D `1 × 1` Single-Plaquette Evaluation & Non-Perturbative Bounds** for all `N ≥ 2`. -/
theorem suN_4d_single_plaq_exact_and_bounds {N : ℕ} (hN : 2 ≤ N) (β : ℝ) :
    partitionFnSUN4D N unitPlaqL4 β = suNPlaqZ N β ∧ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β = suNPlaqW N β / suNPlaqZ N β ∧
    plaqExpectSUN4D N unitPlaqL4 unitPlaq0 0 = 0 ∧ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β < 1 ∧
    (0 < β → 0 < plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β) ∧
    (0 ≤ β → 0 ≤ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β ∧ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β ≤ (β / (N : ℝ)) * Real.exp (β * (N : ℝ))) := by
  have hW : ∀ b U, wilsonBoltzmannSUN_4D (L := unitPlaqL4) N b U = Real.exp (b * suNReTr N (plaqSUN_4D U unitPlaq0)) := fun b U => by
    simp only [wilsonBoltzmannSUN_4D, wilsonActionSUN_4D]
    rw [Finset.sum_eq_single unitPlaq0 (fun p _ hp => absurd (unitPlaq4D_eq_zero_suN p) hp) (fun h => absurd (Finset.mem_univ _) h)]
  have hZ : ∀ b, partitionFnSUN4D N unitPlaqL4 b = suNPlaqZ N b := fun b => by
    unfold partitionFnSUN4D; simp_rw [hW b]
    exact suN_4d_single_plaq_pushforward N (f := fun V => Real.exp (b * suNReTr N V)) (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N)))
  have hP : ∀ b, plaqExpectSUN4D N unitPlaqL4 unitPlaq0 b = suNPlaqW N b / suNPlaqZ N b := fun b => by
    unfold plaqExpectSUN4D; simp_rw [hW b]; rw [hZ b]; congr 1
    exact suN_4d_single_plaq_pushforward N (f := fun V => (suNReTr N V / (N : ℝ)) * Real.exp (b * suNReTr N V))
      (((suNReTr_continuous N).div_const _).mul (Real.continuous_exp.comp (continuous_const.mul (suNReTr_continuous N))))
  refine ⟨hZ β, hP β, by rw [hP 0, suNPlaqW_zero hN, zero_div], by rw [hP β]; exact (div_lt_one (suNPlaqZ_pos N β)).mpr (suNPlaqW_lt_suNPlaqZ hN β),
    fun hβ => by rw [hP β]; exact div_pos (suNPlaqW_pos_of_pos hN hβ) (suNPlaqZ_pos N β), fun hβ => ?_⟩
  rw [hP β]; rcases eq_or_lt_of_le hβ with rfl | hpos
  · simp [suNPlaqW_zero hN]
  · exact ⟨(div_pos (suNPlaqW_pos_of_pos hN hpos) (suNPlaqZ_pos N β)).le,
      (div_le_div_of_nonneg_left (suNPlaqW_pos_of_pos hN hpos).le zero_lt_one (suNPlaqZ_ge_one hN β)).trans (by simpa using suNPlaqW_le_beta_exp hN hβ)⟩

/-! ### 5. Exact Finite-Volume Decoupled `R × T` Non-Abelian `SU(N)` Wilson-Loop Area Law -/

def suNProdBoltzmann (N n : ℕ) (β : ℝ) (V : Fin n → CompactSU N) : ℝ := ∏ i : Fin n, Real.exp (β * suNReTr N (V i))
def suNProdHolonomy (N n : ℕ) (V : Fin n → CompactSU N) : CompactSU N := ((List.finRange n).map V).prod
private lemma suNProdBoltzmann_continuous (N n : ℕ) (β : ℝ) : Continuous (suNProdBoltzmann N n β) :=
  continuous_finsetProd _ fun i _ => Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp (continuous_apply i)))
private lemma suNProdHolonomy_continuous (N n : ℕ) : Continuous (suNProdHolonomy N n) := by
  induction n with
  | zero => exact show Continuous (fun _ : Fin 0 → CompactSU N => (1 : CompactSU N)) from continuous_const
  | succ n ih =>
    rw [show suNProdHolonomy N (n + 1) = fun V => V 0 * suNProdHolonomy N n (fun i => V i.succ) from funext fun V => by simp [suNProdHolonomy, List.finRange_succ, List.map_map, Function.comp_def]]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun i => continuous_apply i.succ))

/-- **Exact Non-Abelian `SU(N)` Product-Haar Partition Function & Entrywise Wilson-Loop Integral.** -/
theorem suN_decoupled_prod_haar_exact (N n : ℕ) (β : ℝ) :
    (∫ V, suNProdBoltzmann N n β V ∂(Measure.pi fun _ : Fin n => suNHaarMeasure N)) = (suNPlaqZ N β) ^ n ∧
    ∀ i j : Fin N, (∫ V, ((suNProdBoltzmann N n β V : ℝ) : ℂ) * (suNProdHolonomy N n V).1 i j ∂(Measure.pi fun _ : Fin n => suNHaarMeasure N)) =
      if i = j then (((suNPlaqW N β) ^ n : ℝ) : ℂ) else 0 := by
  induction n with
  | zero => exact ⟨by simp [suNProdBoltzmann], fun i j => by simp [suNProdBoltzmann, suNProdHolonomy, Matrix.one_apply]⟩
  | succ n ih =>
    let μn := Measure.pi fun _ : Fin n => suNHaarMeasure N
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => suNHaarMeasure N) 0).symm
    have hB : ∀ p : CompactSU N × (Fin n → CompactSU N), suNProdBoltzmann N (n + 1) β (Fin.cons p.1 p.2) = Real.exp (β * suNReTr N p.1) * suNProdBoltzmann N n β p.2 := fun p => by simp [suNProdBoltzmann, Fin.prod_univ_succ]
    have hH : ∀ p : CompactSU N × (Fin n → CompactSU N), suNProdHolonomy N (n + 1) (Fin.cons p.1 p.2) = p.1 * suNProdHolonomy N n p.2 := fun p => by simp [suNProdHolonomy, List.finRange_succ, List.map_map, Function.comp_def]
    have hsymm : ∀ p : CompactSU N × (Fin n → CompactSU N), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU N) 0).symm p = Fin.cons p.1 p.2 := fun p => by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    refine ⟨?_, fun i j => ?_⟩
    · rw [← mp_integral_comp hmp (suNProdBoltzmann_continuous N (n + 1) β)]; simp_rw [hsymm, hB]
      rw [integral_prod_mul (μ := suNHaarMeasure N) (ν := μn) (fun u => Real.exp (β * suNReTr N u)) (suNProdBoltzmann N n β), ih.1, pow_succ']; rfl
    · have hc : Continuous (fun V : Fin (n + 1) → CompactSU N => ((suNProdBoltzmann N (n + 1) β V : ℝ) : ℂ) * (suNProdHolonomy N (n + 1) V).1 i j) :=
        (Complex.continuous_ofReal.comp (suNProdBoltzmann_continuous N (n + 1) β)).mul ((continuous_suN_entry N i j).comp (suNProdHolonomy_continuous N (n + 1)))
      rw [← mp_integral_comp hmp hc, show (fun p : CompactSU N × (Fin n → CompactSU N) =>
          ((suNProdBoltzmann N (n + 1) β ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU N) 0).symm p) : ℝ) : ℂ) *
            (suNProdHolonomy N (n + 1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU N) 0).symm p)).1 i j) =
          fun p => ∑ k : Fin N, (((Real.exp (β * suNReTr N p.1) : ℝ) : ℂ) * p.1.1 i k) * (((suNProdBoltzmann N n β p.2 : ℝ) : ℂ) * (suNProdHolonomy N n p.2).1 k j) from funext fun p => by
            rw [hsymm, hB, hH, Complex.ofReal_mul]; change (_ * _) * (p.1.1 * (suNProdHolonomy N n p.2).1) i j = _
            rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, integral_finsetSum]
      · have hprod : ∀ k : Fin N, (∫ p : CompactSU N × (Fin n → CompactSU N), (((Real.exp (β * suNReTr N p.1) : ℝ) : ℂ) * p.1.1 i k) * (((suNProdBoltzmann N n β p.2 : ℝ) : ℂ) * (suNProdHolonomy N n p.2).1 k j) ∂((suNHaarMeasure N).prod μn)) =
            (if i = k then ((suNPlaqW N β : ℝ) : ℂ) else 0) * (if k = j then (((suNPlaqW N β) ^ n : ℝ) : ℂ) else 0) := fun k => by
          rw [integral_prod_mul (μ := suNHaarMeasure N) (ν := μn) (fun u => ((Real.exp (β * suNReTr N u) : ℝ) : ℂ) * u.1 i k) (fun vs => ((suNProdBoltzmann N n β vs : ℝ) : ℂ) * (suNProdHolonomy N n vs).1 k j), suNHaar_entry_exp_eq_plaqW, ih.2]
        rw [Finset.sum_congr rfl fun k _ => hprod k, Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]; split_ifs <;> [rw [← Complex.ofReal_mul, ← pow_succ']; simp]
      · intro k _; exact integrable_of_continuous_compact <|
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp continuous_fst)))).mul ((continuous_suN_entry N i k).comp continuous_fst)).mul
          ((Complex.continuous_ofReal.comp ((suNProdBoltzmann_continuous N n β).comp continuous_snd)).mul ((continuous_suN_entry N k j).comp ((suNProdHolonomy_continuous N n).comp continuous_snd)))

/-- **Exact Finite-Volume Decoupled `R × T` Non-Abelian `SU(N)` Wilson-Loop Area Law & Strong-Coupling Bound.** -/
theorem suN_decoupled_rect_wilson_area_law {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (R T : ℕ) :
    let μ := Measure.pi (fun _ : Fin (R * T) => suNHaarMeasure N)
    ((∫ V, (suNReTr N (suNProdHolonomy N (R * T) V) / (N : ℝ)) * suNProdBoltzmann N (R * T) β V ∂μ) /
      (∫ V, suNProdBoltzmann N (R * T) β V ∂μ)) = Real.exp (-suNStringTension2D N β * (R * T : ℝ)) ∧
    0 < suNStringTension2D N β ∧ Real.log ((N : ℝ) / β) - β * (N : ℝ) ≤ suNStringTension2D N β := by
  dsimp only; set μ := Measure.pi (fun _ : Fin (R * T) => suNHaarMeasure N)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnum : ∫ V, (suNReTr N (suNProdHolonomy N (R * T) V) / (N : ℝ)) * suNProdBoltzmann N (R * T) β V ∂μ = (suNPlaqW N β) ^ (R * T) := by
    have hrew : ∀ V : Fin (R * T) → CompactSU N,
        (suNReTr N (suNProdHolonomy N (R * T) V) / (N : ℝ)) * suNProdBoltzmann N (R * T) β V =
          (1 / (N : ℝ)) * ∑ i : Fin N, Complex.reCLM (((suNProdBoltzmann N (R * T) β V : ℝ) : ℂ) * (suNProdHolonomy N (R * T) V).1 i i) := fun V => by
      rw [suNReTr_eq_sum_diag, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      change ((suNProdHolonomy N (R * T) V).1 i i).re / (N : ℝ) * suNProdBoltzmann N (R * T) β V =
        1 / (N : ℝ) * (((suNProdBoltzmann N (R * T) β V : ℝ) : ℂ) * (suNProdHolonomy N (R * T) V).1 i i).re
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp_rw [hrew]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_of_continuous_compact
      (f := fun V : Fin (R * T) → CompactSU N => Complex.reCLM (((suNProdBoltzmann N (R * T) β V : ℝ) : ℂ) * (suNProdHolonomy N (R * T) V).1 i i))
      (Complex.reCLM.continuous.comp ((Complex.continuous_ofReal.comp (suNProdBoltzmann_continuous N (R * T) β)).mul ((continuous_suN_entry N i i).comp (suNProdHolonomy_continuous N (R * T)))))]
    have hdiag : ∀ i : Fin N, ∫ V, Complex.reCLM (((suNProdBoltzmann N (R * T) β V : ℝ) : ℂ) * (suNProdHolonomy N (R * T) V).1 i i) ∂μ = (suNPlaqW N β) ^ (R * T) := fun i => by
      have hc : Continuous (fun V : Fin (R * T) → CompactSU N => ((suNProdBoltzmann N (R * T) β V : ℝ) : ℂ) * (suNProdHolonomy N (R * T) V).1 i i) :=
        (Complex.continuous_ofReal.comp (suNProdBoltzmann_continuous N (R * T) β)).mul ((continuous_suN_entry N i i).comp (suNProdHolonomy_continuous N (R * T)))
      rw [Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact hc), (suN_decoupled_prod_haar_exact N (R * T) β).2 i i]
      simp only [↓reduceIte, Complex.reCLM_apply, Complex.ofReal_re]
    simp_rw [hdiag]; simp [hN0]
  have hst := suNStringTension2D_pos_and_lower_bound hN hβ
  have hratio_pos : 0 < suNPlaqW N β / suNPlaqZ N β := div_pos (suNPlaqW_pos_of_pos hN hβ) (suNPlaqZ_pos N β)
  refine ⟨?_, hst.1, hst.2⟩
  rw [hnum, (suN_decoupled_prod_haar_exact N (R * T) β).1, ← div_pow, suNStringTension2D, neg_neg,
    show Real.log (suNPlaqW N β / suNPlaqZ N β) * ((R : ℝ) * (T : ℝ)) = ((R * T : ℕ) : ℝ) * Real.log (suNPlaqW N β / suNPlaqZ N β) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hratio_pos]

/-! ### 6. Concrete `SU(3)` QCD Specialization & All-`N` Master Theorem -/

/-- **Concrete `SU(3)` QCD Sanity Check & Specialization:** exact `1 × 1` 4D plaquette bounds and
decoupled `R × T` Wilson-loop area law at `N = 3`. -/
theorem su3_qcd_single_plaq_and_decoupled_area_law {β : ℝ} (hβ : 0 < β) (R T : ℕ) :
    partitionFnSUN4D 3 unitPlaqL4 β = suNPlaqZ 3 β ∧ plaqExpectSUN4D 3 unitPlaqL4 unitPlaq0 β = suNPlaqW 3 β / suNPlaqZ 3 β ∧
    plaqExpectSUN4D 3 unitPlaqL4 unitPlaq0 0 = 0 ∧ 0 < plaqExpectSUN4D 3 unitPlaqL4 unitPlaq0 β ∧
    plaqExpectSUN4D 3 unitPlaqL4 unitPlaq0 β < 1 ∧ plaqExpectSUN4D 3 unitPlaqL4 unitPlaq0 β ≤ (β / 3) * Real.exp (3 * β) ∧
    (let μ := Measure.pi (fun _ : Fin (R * T) => suNHaarMeasure 3);
      ((∫ V, (suNReTr 3 (suNProdHolonomy 3 (R * T) V) / 3) * suNProdBoltzmann 3 (R * T) β V ∂μ) /
        (∫ V, suNProdBoltzmann 3 (R * T) β V ∂μ)) = Real.exp (-suNStringTension2D 3 β * (R * T : ℝ))) ∧
    0 < suNStringTension2D 3 β ∧ Real.log (3 / β) - 3 * β ≤ suNStringTension2D 3 β := by
  have h1 := suN_4d_single_plaq_exact_and_bounds (N := 3) (by decide) β
  have h2 := suN_decoupled_rect_wilson_area_law (N := 3) (by decide) hβ R T
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2.1 hβ, h1.2.2.2.1, by simpa [mul_comm] using (h1.2.2.2.2.2 hβ.le).2,
    by simpa using h2.1, h2.2.1, by simpa [mul_comm] using h2.2.2⟩

/-- **Master Theorem for All-Rank 4D Finite-Volume `SU(N)` Reflection Positivity, Strong-Coupling Plaquette Bounds & Decoupled Area Law.** -/
theorem lattice_suN_d4_strong_coupling_master :
    (∀ (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ), IsProbabilityMeasure (suNConfigMeasure4D N L) ∧ 0 < partitionFnSUN4D N L β) ∧
    (∀ (N Lx Ly Lz T : ℕ) (β : ℝ), 0 ≤ β → ∀ (F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ), Continuous F → SupportedInPosHalfSUN4D F → 0 ≤ osExpectSUN_4D N β F F) ∧
    (∀ (N Lx Ly Lz T : ℕ) (β : ℝ), osExpectSUN_4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β (fun _ => 1) (fun _ => 1) = 1) ∧
    (∀ (N : ℕ) (β : ℝ) (i j : Fin N), ∫ U, ((Real.exp (β * suNReTr N U) : ℝ) : ℂ) * U.1 i j ∂(suNHaarMeasure N) = if i = j then ((suNPlaqW N β : ℝ) : ℂ) else 0) ∧
    (∀ (N : ℕ), 0 < N → ∫ U, ‖U.1.trace‖ ^ 2 ∂(suNHaarMeasure N) = 1) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ,
      partitionFnSUN4D N unitPlaqL4 β = suNPlaqZ N β ∧ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β = suNPlaqW N β / suNPlaqZ N β ∧
      plaqExpectSUN4D N unitPlaqL4 unitPlaq0 0 = 0 ∧ plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β < 1 ∧
      (0 < β → 0 < plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β) ∧
      (0 ≤ β → plaqExpectSUN4D N unitPlaqL4 unitPlaq0 β ≤ (β / (N : ℝ)) * Real.exp (β * (N : ℝ)))) ∧
    (∀ (N : ℕ), 2 ≤ N → ∀ β : ℝ, 0 < β → ∀ R T : ℕ,
      let μ := Measure.pi (fun _ : Fin (R * T) => suNHaarMeasure N)
      ((∫ V, (suNReTr N (suNProdHolonomy N (R * T) V) / (N : ℝ)) * suNProdBoltzmann N (R * T) β V ∂μ) /
        (∫ V, suNProdBoltzmann N (R * T) β V ∂μ)) = Real.exp (-suNStringTension2D N β * (R * T : ℝ)) ∧
      0 < suNStringTension2D N β ∧ Real.log ((N : ℝ) / β) - β * (N : ℝ) ≤ suNStringTension2D N β) :=
  ⟨fun N L β => ⟨inferInstance, partitionFnSUN4D_pos N L β⟩, fun N _ _ _ _ _ hβ _ hFc hFs => suN_4d_os_reflection_positivity N hβ hFc hFs,
   fun N _ _ _ _ β => osExpectSUN_4D_const_one N β, fun N β i j => suNHaar_entry_exp_eq_plaqW N β i j, fun _ hN => suNHaar_norm_trace_sq hN,
   fun _ hN β => let h := suN_4d_single_plaq_exact_and_bounds hN β; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun hβ => (h.2.2.2.2.2 hβ).2⟩,
   fun _ hN _ hβ R T => suN_decoupled_rect_wilson_area_law hN hβ R T⟩

end
end EverythingIsALie.LatticeGauge.SUND4
