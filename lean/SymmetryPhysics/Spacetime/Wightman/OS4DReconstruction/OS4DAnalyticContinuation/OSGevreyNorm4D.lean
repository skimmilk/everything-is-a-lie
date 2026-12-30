/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.OSGevreyState4D

/-!
# `(E0')` + 4D Gevrey-2 Hilbert-Norm Bound

Combines `HasGevreyBound4D` with `E.linear_growth` (`(E0')` on `S0Config m` with total Schwartz
seminorm order `≤ s * m` and arbitrary factorial exponent `β ≥ 0`) and
`seminorm_prodSchwartz_le_sum` to prove `norm_osEmbed_le_of_hasGevreyBound4D`: an explicit
Hilbert-norm bound on `osEmbed1975 E P` whose seminorm order grows linearly `s_E * n` in the
factor count `n` and whose time-derivative growth is Gevrey-2 `(deg!)^2`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: Elementary Combinatorial & Reflection Helpers -/

lemma prod_factorial_le_sum_factorial {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    ∏ i ∈ s, (f i).factorial ≤ (∑ i ∈ s, f i).factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (Nat.mul_le_mul_left _ ih).trans
      (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add _ _))

lemma factorial_add_le_pow_mul (a l : ℕ) :
    ((a + l).factorial : ℝ) ≤ (2 : ℝ) ^ (a + l) * (a.factorial : ℝ) * (l.factorial : ℝ) := by
  have hch : (a + l).choose a ≤ 2 ^ (a + l) :=
    (Finset.single_le_sum (f := fun i => (a + l).choose i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega))).trans_eq (Nat.sum_range_choose (a + l))
  have hmul : (a + l).choose a * (a.factorial * l.factorial) = (a + l).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a l)
    simpa [Nat.add_sub_cancel_left, mul_assoc] using this
  have hnat : (a + l).factorial ≤ 2 ^ (a + l) * (a.factorial * l.factorial) := by
    rw [← hmul]; exact Nat.mul_le_mul_right _ hch
  have hreal : ((a + l).factorial : ℝ) ≤ ((2 ^ (a + l) * (a.factorial * l.factorial) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [mul_assoc] using hreal

lemma one_add_sum_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma thetaTestFn_timeDeriv1 (f : TestFn4D) :
    thetaTestFn (timeDeriv1TestFn f) = -(timeDeriv1TestFn (thetaTestFn f)) := by
  ext x
  rw [thetaTestFn_apply, neg_apply, timeDeriv1TestFn_apply, timeDeriv1TestFn_apply]
  have hline (s : ℝ) : timeReflect4D (x + s • euclidTimeVec 1) = timeReflect4D x - s • euclidTimeVec 1 := by
    ext μ; fin_cases μ <;> simp [timeReflect4D, euclidTimeVec]; ring
  have h1 : HasDerivAt (fun s : ℝ => thetaTestFn f (x + s • euclidTimeVec 1))
      (fderiv ℝ (⇑(thetaTestFn f)) x (euclidTimeVec 1)) 0 := by
    have hf : HasFDerivAt (⇑(thetaTestFn f)) (fderiv ℝ (⇑(thetaTestFn f)) x) (x + (0 : ℝ) • euclidTimeVec 1) := by
      simpa using (((thetaTestFn f).smooth ⊤).differentiable (by simp) x).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => x + s • euclidTimeVec 1) (euclidTimeVec 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (euclidTimeVec 1)).const_add x
    simpa [Function.comp_def] using hf.comp_hasDerivAt 0 hl
  have h2 : HasDerivAt (fun s : ℝ => thetaTestFn f (x + s • euclidTimeVec 1))
      (-(star (fderiv ℝ (⇑f) (timeReflect4D x) (euclidTimeVec 1)))) 0 := by
    have hfn : (fun s : ℝ => thetaTestFn f (x + s • euclidTimeVec 1)) =
        fun s => Complex.conjCLE (f (timeReflect4D x - s • euclidTimeVec 1)) := by
      ext s; simp [thetaTestFn_apply, hline s]
    rw [hfn]
    have hl : HasDerivAt (fun s : ℝ => timeReflect4D x - s • euclidTimeVec 1) (-(euclidTimeVec 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (euclidTimeVec 1)).const_sub (timeReflect4D x)
    have hf : HasFDerivAt (⇑f) (fderiv ℝ (⇑f) (timeReflect4D x)) (timeReflect4D x - (0 : ℝ) • euclidTimeVec 1) := by
      simpa using ((f.smooth ⊤).differentiable (by simp) (timeReflect4D x)).hasFDerivAt
    have hc : HasDerivAt (fun s : ℝ => f (timeReflect4D x - s • euclidTimeVec 1))
        (-(fderiv ℝ (⇑f) (timeReflect4D x) (euclidTimeVec 1))) 0 := by
      simpa [Function.comp_def, map_neg] using hf.comp_hasDerivAt 0 hl
    have hcomp := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hc
    simpa [Function.comp_def, map_neg] using hcomp
  have hu := h1.unique h2
  rw [hu, neg_neg]

private lemma thetaTestFn_timeDerivTestFn (a : ℕ) (f : TestFn4D) :
    thetaTestFn (timeDerivTestFn a f) = ((-1 : ℂ) ^ a) • timeDerivTestFn a (thetaTestFn f) := by
  induction a with
  | zero => simp [timeDerivTestFn]
  | succ a ih =>
    rw [timeDerivTestFn, thetaTestFn_timeDeriv1, ih, timeDeriv1TestFn_smul, pow_succ]
    ext x; simp [timeDerivTestFn]

private lemma norm_timeReflect4D (p : Momentum) : ‖timeReflect4D p‖ = ‖p‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg p)).mpr fun μ => by
      fin_cases μ
      · simpa [timeReflect4D, Real.norm_eq_abs] using norm_le_pi_norm p 0
      · simpa [timeReflect4D] using norm_le_pi_norm p 1
      · simpa [timeReflect4D] using norm_le_pi_norm p 2
      · simpa [timeReflect4D] using norm_le_pi_norm p 3
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun μ => by
      fin_cases μ
      · have h := norm_le_pi_norm (timeReflect4D p) 0; simpa [timeReflect4D] using h
      · have h := norm_le_pi_norm (timeReflect4D p) 1; simpa [timeReflect4D] using h
      · have h := norm_le_pi_norm (timeReflect4D p) 2; simpa [timeReflect4D] using h
      · have h := norm_le_pi_norm (timeReflect4D p) 3; simpa [timeReflect4D] using h

private lemma two_pow_sq_eq_four_pow (k : ℕ) : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

private lemma sum_filter_card_eq {L m : ℕ} (μ : Fin L → Fin m) :
    ∑ i : Fin m, (Finset.univ.filter (fun r : Fin L => μ r = i)).card = L := by
  have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin m)))
    (t := fun i : Fin m => Finset.univ.filter (fun r : Fin L => μ r = i))
    (fun i _ j _ hij => Finset.disjoint_filter.mpr fun r _ h1 h2 => hij (h1.symm.trans h2))
  have hunion : (Finset.univ : Finset (Fin m)).biUnion
      (fun i : Fin m => Finset.univ.filter (fun r : Fin L => μ r = i)) = Finset.univ := by
    ext r; simp
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h
  exact h.symm

private lemma pref_sq_bound {C₁ C₂ Ks A : ℝ} {n : ℕ} (hC₂ : 0 ≤ C₂)
    (hKs : 0 ≤ Ks) (hA1 : 1 ≤ A) (hC1A : C₁ ≤ A) (hC2Ks : max 1 C₂ * Ks ≤ A) :
    C₁ * C₂ ^ (2 * n) * (Ks ^ n) ^ 2 ≤ (A ^ (n + 1)) ^ 2 := by
  have hC1_sq : C₁ ≤ A ^ 2 := hC1A.trans (by nlinarith)
  have hC2_le : C₂ ^ (2 * n) ≤ (max 1 C₂) ^ (2 * n) := pow_le_pow_left₀ hC₂ (le_max_right _ _) _
  calc C₁ * C₂ ^ (2 * n) * (Ks ^ n) ^ 2
      ≤ A ^ 2 * (max 1 C₂) ^ (2 * n) * (Ks ^ n) ^ 2 := by gcongr
    _ = A ^ 2 * ((max 1 C₂ * Ks) ^ n) ^ 2 := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]; ring
    _ ≤ A ^ 2 * (A ^ n) ^ 2 := by gcongr
    _ = (A ^ (n + 1)) ^ 2 := by rw [pow_succ]; ring

private lemma comb_M_bound (s n : ℕ) (hn : 0 < n) :
    let M : ℕ := s * (2 * n)
    ((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * n : ℕ) : ℝ) ^ (M + 1) * ((M.factorial : ℝ) ^ 8) ≤
      (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 := by
  intro M
  have hM1 : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ ((s + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2 := by
    have hnat : M + 1 ≤ (s + 1) * (2 * n + 1) := by dsimp only [M]; nlinarith
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (mul_pow _ _ _)
  have h2n_M : ((2 * n : ℕ) : ℝ) ^ (M + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (2 * s * n + 2 * n) := by
    have h1 : ((2 * n : ℕ) : ℝ) ^ (M + 1) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (M + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (2 * n)) _
    exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos (2 * n)) (by dsimp only [M]; nlinarith))
  have hMfac : ((M.factorial : ℝ) ^ 8) ≤
      ((s + 1 : ℕ) : ℝ) ^ (16 * s * n) * ((2 * n + 1 : ℕ) : ℝ) ^ (16 * s * n) := by
    have h1 : M.factorial ≤ M ^ M := Nat.factorial_le_pow M
    have h2 : (M : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
      have : M ≤ (s + 1) * (2 * n + 1) := by dsimp only [M]; nlinarith
      exact_mod_cast this
    have h3 : (M.factorial : ℝ) ≤ (((s + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) ^ M :=
      (by exact_mod_cast h1 : (M.factorial : ℝ) ≤ (M : ℝ) ^ M).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 M)
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h3 8).trans_eq ?_
    rw [← pow_mul, mul_pow]
    have hM8 : M * 8 = 16 * s * n := by dsimp only [M]; ring
    rw [hM8]
  have hs_pow : ((s + 1 : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (16 * s * n) ≤
      (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos s) (by nlinarith)
  have h2n_pow : ((2 * n + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ (2 * s * n + 2 * n) *
      ((2 * n + 1 : ℕ) : ℝ) ^ (16 * s * n) ≤ (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 := by
    rw [← pow_add, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_pos (2 * n)) (by nlinarith)
  calc ((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * n : ℕ) : ℝ) ^ (M + 1) * ((M.factorial : ℝ) ^ 8)
      ≤ (((s + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ 2) *
          ((2 * n + 1 : ℕ) : ℝ) ^ (2 * s * n + 2 * n) *
          (((s + 1 : ℕ) : ℝ) ^ (16 * s * n) * ((2 * n + 1 : ℕ) : ℝ) ^ (16 * s * n)) := by gcongr
    _ = (((s + 1 : ℕ) : ℝ) ^ 2 * ((s + 1 : ℕ) : ℝ) ^ (16 * s * n)) *
          (((2 * n + 1 : ℕ) : ℝ) ^ 2 * ((2 * n + 1 : ℕ) : ℝ) ^ (2 * s * n + 2 * n) *
            ((2 * n + 1 : ℕ) : ℝ) ^ (16 * s * n)) := by ring
    _ ≤ (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 := by gcongr

/-! ### Section 2: `(E0')` + 4D Gevrey-2 Hilbert-Norm Bound -/

/-- **Hilbert-Norm Bound from `HasGevreyBound4D` + `E.linear_growth`:**
there exist `A_E ≥ 1` and `s_E β_E : ℕ` (depending ONLY on `E`) such that for ALL `ε ∈ (0, 1]`,
`n deg : ℕ`, `0 ≤ rad`, `weight`, and `P : OrderedBorchersAlg` satisfying `HasGevreyBound4D ε hε n deg rad weight P`:
`‖osEmbed1975 E P‖ ≤ weight * A_E^(n + 1) * (2*n + 1)^(β_E * n) * (1 + rad)^(s_E * n) * ε⁻¹^((4 + 4*s_E)*n + deg) * 128^deg * (deg!)^2`. -/
theorem norm_osEmbed_le_of_hasGevreyBound4D (E : OS1975SchwingerSystem4D) :
    ∃ (A_E : ℝ) (s_E β_E : ℕ), 1 ≤ A_E ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {n deg : ℕ} {rad weight : ℝ}
        (_hrad_nn : 0 ≤ rad) {P : OrderedBorchersAlg},
        HasGevreyBound4D ε hε n deg rad weight P →
        ‖osEmbed1975 E P‖ ≤
          weight * A_E ^ (n + 1) * ((2 * n + 1 : ℕ) : ℝ) ^ (β_E * n) *
            (1 + rad) ^ (s_E * n) * ε⁻¹ ^ ((4 + 4 * s_E) * n + deg) *
            (128 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2) := by
  obtain ⟨C₁, C₂, β, s, hC₁, hC₂, hβ, hE0'⟩ := E.linear_growth
  let β_E : ℕ := Nat.ceil β + 9 * s + 2
  have hβ_le : β ≤ (Nat.ceil β : ℝ) := Nat.le_ceil β
  let Cg : ℝ := max 1 gevreyNormConst
  have hCg1 : 1 ≤ Cg := le_max_left _ _
  let K_s : ℝ := Cg ^ 4 * (8 : ℝ) ^ s * (32 : ℝ) ^ (4 * s) * (4 : ℝ) ^ s * ((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)
  have hKs1 : 1 ≤ K_s := by
    have h1 : (1 : ℝ) ≤ Cg ^ 4 := one_le_pow₀ hCg1
    have h2 : (1 : ℝ) ≤ (8 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (32 : ℝ) ^ (4 * s) := one_le_pow₀ (by norm_num)
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have h5 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) ^ (8 * s + 1) :=
      one_le_pow₀ (by exact_mod_cast Nat.succ_pos s)
    dsimp only [K_s]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
  let A_E : ℝ := max (max 1 C₁) (max 1 C₂ * K_s)
  have hAE1 : 1 ≤ A_E := (le_max_left 1 C₁).trans (le_max_left _ _)
  have hC1_le : C₁ ≤ A_E := (le_max_right 1 C₁).trans (le_max_left _ _)
  have hC2Ks_le : max 1 C₂ * K_s ≤ A_E := le_max_right _ _
  refine ⟨A_E, s, β_E, hAE1, fun {ε} hε hε1 {n deg} {rad weight} hrad_nn {P} hP => ?_⟩
  have hεinv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hsingle (k : Fin K) :
      ‖osEmbed1975 E (Finsupp.single (l k) (c k))‖ ≤
        ‖c k‖ * (A_E ^ (n + 1) * ((2 * n + 1 : ℕ) : ℝ) ^ (β_E * n) *
          (1 + rad) ^ (s * n) * ε⁻¹ ^ ((4 + 4 * s) * n + deg) * (128 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) := by
    rw [show Finsupp.single (l k) (c k) = c k • Finsupp.single (l k) 1 by simp, map_smul, norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rcases hl k with ⟨hlen, a, p, hsum, hrad, hget⟩
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [osEmbed1975_norm_sq, osInner1975_single_single, star_one, one_mul, one_mul]
    refine (Complex.re_le_norm _).trans ?_
    let f2n : Fin (2 * n) → TestFn4D := fun i =>
      if hi : i.1 < n then thetaTestFn ((l k).1[n - 1 - i.1]'(by omega)).1
      else ((l k).1[i.1 - n]'(by omega)).1
    have hlen2 : (osWordReflect (l k).1 ++ (l k).1.map Subtype.val).length = 2 * n := by
      simp [osWordReflect, hlen]; omega
    have hf2n_eq : ∀ i : Fin (osWordReflect (l k).1 ++ (l k).1.map Subtype.val).length,
        (osWordReflect (l k).1 ++ (l k).1.map Subtype.val)[i.1] = f2n (i.cast hlen2) := fun i => by
      by_cases hi : i.1 < n
      · have hlu : i.1 < (osWordReflect (l k).1).length := by simp [osWordReflect, hlen]; exact hi
        rw [List.getElem_append_left hlu]; dsimp only [f2n]; rw [dif_pos (by simpa using hi)]
        simp only [osWordReflect, List.getElem_map, List.getElem_reverse, hlen]; rfl
      · have hge : (osWordReflect (l k).1).length ≤ i.1 := by simp [osWordReflect, hlen]; omega
        rw [List.getElem_append_right hge]; dsimp only [f2n]; rw [dif_neg (by simpa using hi)]
        simp only [osWordReflect, List.length_map, List.length_reverse, hlen, List.getElem_map]; rfl
    have hmem2n : prodSchwartz f2n ∈ ZeroAtCoincidences (2 * n) :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen2
        (orderedReflectAppend_mem_zeroAtCoincidences (l k) (l k)) hf2n_eq
    have heval : evalOrderedPair E.S (l k) (l k) = E.S (2 * n) ⟨prodSchwartz f2n, hmem2n⟩ :=
      evalS0List_eq_of_len_eq E.S hlen2 _ f2n _ hmem2n hf2n_eq
    rw [heval]
    refine (hE0' (2 * n) f2n hmem2n).trans ?_
    by_cases hn0 : n = 0
    · subst hn0
      have hdeg0 : deg = 0 := by simpa using hsum.symm
      subst hdeg0
      have hsn0 : SchwartzMap.seminorm ℂ 0 0 (prodSchwartz f2n) ≤ 1 := by
        refine SchwartzMap.seminorm_le_bound ℂ 0 0 _ zero_le_one fun x => ?_
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
        change ‖(∏ i : Fin 0, f2n i (x i))‖ ≤ 1
        simp
      have hsum0 : ∑ q ∈ Finset.Iic (s * 0) ×ˢ Finset.Iic (s * 0),
          SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n) ≤ 1 := by
        have hI0 : (Finset.Iic (s * 0) ×ˢ Finset.Iic (s * 0) : Finset (ℕ × ℕ)) = {(0, 0)} := by
          rw [mul_zero]; rfl
        rw [hI0, Finset.sum_singleton]; exact hsn0
      have hC1_sq : C₁ ≤ A_E ^ 2 := hC1_le.trans (by nlinarith)
      simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Real.one_rpow,
        zero_add, one_pow, pow_one]
      calc C₁ * ∑ q ∈ Finset.Iic 0 ×ˢ Finset.Iic 0, SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n)
          ≤ C₁ * 1 := mul_le_mul_of_nonneg_left (by simpa using hsum0) hC₁
        _ ≤ A_E ^ 2 := by linarith
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have h2n_pos : 0 < 2 * n := by omega
      -- Bound each factor `(K_i, L_i)` seminorm of `f2n i` via `seminorm_trans_timeDeriv_gevreyBump4D_le`.
      let a2n : Fin (2 * n) → ℕ := fun i =>
        a (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩)
      have ha2n_sum : ∑ i : Fin (2 * n), a2n i = 2 * deg := by
        have hsplit : (∑ i : Fin (2 * n), a2n i) = ∑ i : Fin (n + n),
            a (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩) :=
          Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ => rfl
        rw [hsplit, Fin.sum_univ_add, two_mul]
        congr 1
        · let rev : Fin n ≃ Fin n :=
            Equiv.ofBijective (fun j : Fin n => (⟨n - 1 - j.1, by omega⟩ : Fin n))
              ⟨fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega),
               fun j => ⟨⟨n - 1 - j.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
          exact (Fintype.sum_equiv rev _ _ fun j => by
            simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, rev]; rfl).trans hsum
        · exact (Finset.sum_congr rfl fun j _ => by simp).trans hsum
      have ha2n_fac : (∏ i : Fin (2 * n), ((a2n i).factorial : ℝ)) ≤ (deg.factorial : ℝ) ^ 2 := by
        have hsplit : (∏ i : Fin (2 * n), ((a2n i).factorial : ℝ)) = ∏ i : Fin (n + n),
            ((a (if hi : i.1 < n then ⟨n - 1 - i.1, by omega⟩ else ⟨i.1 - n, by omega⟩)).factorial : ℝ) :=
          Fintype.prod_equiv (finCongr (by omega)) _ _ fun _ => rfl
        rw [hsplit, Fin.prod_univ_add, sq]
        have hhalf : (∏ j : Fin n, ((a j).factorial : ℝ)) ≤ (deg.factorial : ℝ) := by
          rw [← hsum]; exact_mod_cast prod_factorial_le_sum_factorial Finset.univ a
        have hleft : (∏ x : Fin n, ((a (if h : (Fin.castAdd n x).1 < n then ⟨n - 1 - (Fin.castAdd n x).1, by omega⟩
            else ⟨(Fin.castAdd n x).1 - n, by omega⟩)).factorial : ℝ)) = ∏ j : Fin n, ((a j).factorial : ℝ) := by
          let rev : Fin n ≃ Fin n :=
            Equiv.ofBijective (fun j : Fin n => (⟨n - 1 - j.1, by omega⟩ : Fin n))
              ⟨fun i j h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega),
               fun j => ⟨⟨n - 1 - j.1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
          exact Fintype.prod_equiv rev _ _ fun j => by simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, rev]; rfl
        have hright : (∏ x : Fin n, ((a (if h : (Fin.natAdd n x).1 < n then ⟨n - 1 - (Fin.natAdd n x).1, by omega⟩
            else ⟨(Fin.natAdd n x).1 - n, by omega⟩)).factorial : ℝ)) = ∏ j : Fin n, ((a j).factorial : ℝ) :=
          Finset.prod_congr rfl fun j _ => by simp
        rw [hleft, hright]
        exact mul_le_mul hhalf hhalf (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hfactor_i (i : Fin (2 * n)) (ki li : ℕ) :
          SchwartzMap.seminorm ℂ ki li (f2n i) ≤
            (8 : ℝ) ^ li * Cg ^ 4 * (1 + rad) ^ ki * ε⁻¹ ^ (4 + 4 * li + a2n i) *
              (32 : ℝ) ^ (4 * li) * (4 : ℝ) ^ li * (128 : ℝ) ^ (a2n i) *
              ((a2n i).factorial : ℝ) ^ 2 * ((li.factorial : ℝ) ^ 2) ^ 4 := by
        have hstep (q : Momentum) (hq : ‖q‖ ≤ rad) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) (ai : ℕ) :
            SchwartzMap.seminorm ℂ ki li (sgn • euclidTransTestFn q (timeDerivTestFn ai (gevreyBump4D ε hε))) ≤
              (8 : ℝ) ^ li * Cg ^ 4 * (1 + rad) ^ ki * ε⁻¹ ^ (4 + 4 * li + ai) *
                (32 : ℝ) ^ (4 * li) * (4 : ℝ) ^ li * (128 : ℝ) ^ ai *
                ((ai.factorial : ℝ) ^ 2) * ((li.factorial : ℝ) ^ 2) ^ 4 := by
          rw [map_smul_eq_mul, hsgn, one_mul]
          refine (seminorm_trans_timeDeriv_gevreyBump4D_le hε hε1 ki li ai q).trans ?_
          have hfac_sq : (((ai + li).factorial : ℝ) ^ 2) ≤
              (4 : ℝ) ^ ai * (4 : ℝ) ^ li * ((ai.factorial : ℝ) ^ 2) * ((li.factorial : ℝ) ^ 2) := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_add_le_pow_mul ai li) 2
            refine h1.trans_eq ?_
            rw [pow_add, mul_pow, mul_pow, mul_pow, two_pow_sq_eq_four_pow, two_pow_sq_eq_four_pow]
          have hrad_k : (1 + ‖q‖) ^ ki ≤ (1 + rad) ^ ki := pow_le_pow_left₀ (by positivity) (by linarith) ki
          have h32 : (32 : ℝ) ^ (ai + 4 * li) = (32 : ℝ) ^ ai * (32 : ℝ) ^ (4 * li) := pow_add _ _ _
          have h128 : (32 : ℝ) ^ ai * (4 : ℝ) ^ ai = (128 : ℝ) ^ ai := by rw [← mul_pow]; norm_num
          calc (8 : ℝ) ^ li * Cg ^ 4 * (1 + ‖q‖) ^ ki * ε⁻¹ ^ (4 + 4 * li + ai) *
                (32 : ℝ) ^ (ai + 4 * li) * (((ai + li).factorial : ℝ) ^ 2 * ((li.factorial : ℝ) ^ 2) ^ 3)
              ≤ (8 : ℝ) ^ li * Cg ^ 4 * (1 + rad) ^ ki * ε⁻¹ ^ (4 + 4 * li + ai) *
                  ((32 : ℝ) ^ ai * (32 : ℝ) ^ (4 * li)) *
                  (((4 : ℝ) ^ ai * (4 : ℝ) ^ li * ((ai.factorial : ℝ) ^ 2) * ((li.factorial : ℝ) ^ 2)) *
                    ((li.factorial : ℝ) ^ 2) ^ 3) := by rw [h32]; gcongr
            _ = (8 : ℝ) ^ li * Cg ^ 4 * (1 + rad) ^ ki * ε⁻¹ ^ (4 + 4 * li + ai) *
                  (32 : ℝ) ^ (4 * li) * (4 : ℝ) ^ li * ((32 : ℝ) ^ ai * (4 : ℝ) ^ ai) *
                  ((ai.factorial : ℝ) ^ 2) * ((li.factorial : ℝ) ^ 2) ^ 4 := by ring
            _ = _ := by rw [h128]
        dsimp only [f2n, a2n]; split_ifs with hi
        · set j : Fin n := ⟨n - 1 - i.1, by omega⟩
          have hth : thetaTestFn ((l k).1[j.1]'(hlen.symm ▸ j.isLt)).1 =
              (star ((-1 : ℂ) ^ a j) * (-1 : ℂ) ^ a j) •
                euclidTransTestFn (timeReflect4D (p j)) (timeDerivTestFn (a j) (gevreyBump4D ε hε)) := by
            rw [hget j, thetaTestFn_smul, thetaTestFn_euclidTrans, thetaTestFn_timeDerivTestFn,
              thetaTestFn_gevreyBump4D hε]
            ext x; simp [euclidTransTestFn_apply, mul_assoc]
          rw [hth]
          exact hstep (timeReflect4D (p j)) (by rw [norm_timeReflect4D]; exact hrad j)
            (star ((-1 : ℂ) ^ a j) * (-1 : ℂ) ^ a j) (by simp) (a j)
        · set j : Fin n := ⟨i.1 - n, by omega⟩
          rw [hget j]
          exact hstep (p j) (hrad j) ((-1 : ℂ) ^ a j) (by simp) (a j)
      -- Bound `∑_{K,L ≤ 2*s*n} seminorm K L (prodSchwartz f2n)` using `seminorm_prodSchwartz_le_sum`.
      set M : ℕ := s * (2 * n)
      have hterm_KL (K L : ℕ) (hK : K ≤ M) (hL : L ≤ M) :
          SchwartzMap.seminorm ℂ K L (prodSchwartz f2n) ≤
            ((2 * n : ℕ) : ℝ) ^ (M + 1) *
              (Cg ^ 4) ^ (2 * n) * (8 : ℝ) ^ M * (32 : ℝ) ^ (4 * M) * (4 : ℝ) ^ M *
              ((M.factorial : ℝ) ^ 8) *
              (1 + rad) ^ M * ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) * (128 : ℝ) ^ (2 * deg) * ((deg.factorial : ℝ) ^ 4) := by
        refine (seminorm_prodSchwartz_le_sum h2n_pos K L f2n).trans ?_
        have hmu (j₀ : Fin (2 * n)) (μ : Fin L → Fin (2 * n)) :
            (∏ i : Fin (2 * n), SchwartzMap.seminorm ℂ (if i = j₀ then K else 0)
              (Finset.univ.filter (fun r => μ r = i)).card (f2n i)) ≤
            (Cg ^ 4) ^ (2 * n) * (8 : ℝ) ^ M * (32 : ℝ) ^ (4 * M) * (4 : ℝ) ^ M *
              ((M.factorial : ℝ) ^ 8) *
              (1 + rad) ^ M * ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) * (128 : ℝ) ^ (2 * deg) * ((deg.factorial : ℝ) ^ 4) := by
          let li : Fin (2 * n) → ℕ := fun i => (Finset.univ.filter (fun r => μ r = i)).card
          have hli_sum : ∑ i : Fin (2 * n), li i = L := sum_filter_card_eq μ
          have hki_sum : ∑ i : Fin (2 * n), (if i = j₀ then K else 0) = K := by simp
          refine (Finset.prod_le_prod (fun i _ => apply_nonneg (SchwartzMap.seminorm ℂ _ _) (f2n i))
            fun i _ => hfactor_i i (if i = j₀ then K else 0) (li i)).trans ?_
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow, Finset.prod_pow, Finset.prod_pow]
          have h4l_sum : ∑ i : Fin (2 * n), 4 * li i = 4 * L := by rw [← Finset.mul_sum, hli_sum]
          have heps_sum : ∑ i : Fin (2 * n), (4 + 4 * li i + a2n i) = 8 * n + 4 * L + 2 * deg := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul, h4l_sum, ha2n_sum]; omega
          have hli_fac : (∏ i : Fin (2 * n), ((li i).factorial : ℝ)) ≤ (M.factorial : ℝ) := by
            have h1 : (∏ i : Fin (2 * n), (li i).factorial) ≤ L.factorial := by
              rw [← hli_sum]; exact prod_factorial_le_sum_factorial Finset.univ li
            exact_mod_cast h1.trans (Nat.factorial_le hL)
          rw [hli_sum, hki_sum, h4l_sum, heps_sum, ha2n_sum]
          have h8 : (8 : ℝ) ^ L ≤ (8 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hL
          have h32 : (32 : ℝ) ^ (4 * L) ≤ (32 : ℝ) ^ (4 * M) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h4 : (4 : ℝ) ^ L ≤ (4 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hL
          have hradM : (1 + rad) ^ K ≤ (1 + rad) ^ M := pow_le_pow_right₀ (by linarith) hK
          have hepsM : ε⁻¹ ^ (8 * n + 4 * L + 2 * deg) ≤ ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) :=
            pow_le_pow_right₀ hεinv1 (by omega)
          have ha4 : (∏ i : Fin (2 * n), ((a2n i).factorial : ℝ)) ^ 2 ≤ (deg.factorial : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) ha2n_fac 2
            simpa [← pow_mul] using this
          have hl8 : ((∏ i : Fin (2 * n), ((li i).factorial : ℝ)) ^ 2) ^ 4 ≤ (M.factorial : ℝ) ^ 8 := by
            rw [← pow_mul]
            exact pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hli_fac 8
          calc (8 : ℝ) ^ L * (Cg ^ 4) ^ (2 * n) * (1 + rad) ^ K * ε⁻¹ ^ (8 * n + 4 * L + 2 * deg) *
                (32 : ℝ) ^ (4 * L) * (4 : ℝ) ^ L * (128 : ℝ) ^ (2 * deg) *
                (∏ i : Fin (2 * n), ((a2n i).factorial : ℝ)) ^ 2 *
                ((∏ i : Fin (2 * n), ((li i).factorial : ℝ)) ^ 2) ^ 4
              ≤ (8 : ℝ) ^ M * (Cg ^ 4) ^ (2 * n) * (1 + rad) ^ M * ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) *
                (32 : ℝ) ^ (4 * M) * (4 : ℝ) ^ M * (128 : ℝ) ^ (2 * deg) *
                (deg.factorial : ℝ) ^ 4 * (M.factorial : ℝ) ^ 8 := by gcongr
            _ = _ := by ring
        refine (Finset.sum_le_sum fun j₀ _ => Finset.sum_le_sum fun μ _ => hmu j₀ μ).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        have hcard : ((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) ^ L : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (M + 1) := by
          push_cast; rw [← pow_succ']
          exact pow_le_pow_right₀ (by exact_mod_cast h2n_pos) (by omega)
        set R_body : ℝ := (Cg ^ 4) ^ (2 * n) * (8 : ℝ) ^ M * (32 : ℝ) ^ (4 * M) * (4 : ℝ) ^ M *
          ((M.factorial : ℝ) ^ 8) * (1 + rad) ^ M * ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) *
          (128 : ℝ) ^ (2 * deg) * ((deg.factorial : ℝ) ^ 4)
        have hRb_nn : 0 ≤ R_body := by positivity
        have hstep := mul_le_mul_of_nonneg_right hcard hRb_nn
        calc ((2 * n : ℕ) : ℝ) * ((((2 * n : ℕ) ^ L : ℕ) : ℝ) * R_body)
            = (((2 * n : ℕ) : ℝ) * (((2 * n : ℕ) ^ L : ℕ) : ℝ)) * R_body := by ring
          _ ≤ ((2 * n : ℕ) : ℝ) ^ (M + 1) * R_body := hstep
          _ = _ := by dsimp only [R_body]; ring
      set P_K : ℝ := (Cg ^ 4) ^ (2 * n) * (8 : ℝ) ^ M * (32 : ℝ) ^ (4 * M) * (4 : ℝ) ^ M
      set R_tail : ℝ := (1 + rad) ^ M * ε⁻¹ ^ (8 * n + 4 * M + 2 * deg) * (128 : ℝ) ^ (2 * deg) *
        ((deg.factorial : ℝ) ^ 4)
      have hPK_nn : 0 ≤ P_K := by positivity
      have hRt_nn : 0 ≤ R_tail := by positivity
      have hsum_KL : (∑ q ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n)) ≤
          ((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * n : ℕ) : ℝ) ^ (M + 1) * ((M.factorial : ℝ) ^ 8) * P_K * R_tail := by
        refine (Finset.sum_le_sum fun q hq => hterm_KL q.1 q.2
          (Finset.mem_Iic.mp (Finset.mem_product.mp hq).1)
          (Finset.mem_Iic.mp (Finset.mem_product.mp hq).2)).trans ?_
        rw [Finset.sum_const, Finset.card_product, Nat.card_Iic, nsmul_eq_mul]
        dsimp only [P_K, R_tail]; push_cast; rw [sq]; ring_nf; exact le_rfl
      -- Absorb `(M + 1)^2 * (2n)^(M + 1) * (M!)^8` into `((s + 1)^(8s + 1))^2n * ((2n + 1)^((9s + 2)*n))^2`.
      have hcomb_M : ((M + 1 : ℕ) : ℝ) ^ 2 * ((2 * n : ℕ) : ℝ) ^ (M + 1) * ((M.factorial : ℝ) ^ 8) ≤
          (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 :=
        comb_M_bound s n hn_pos
      have hfac_rpow : ((Nat.factorial (2 * n) : ℝ) ^ β) ≤ (((2 * n + 1 : ℕ) : ℝ) ^ (Nat.ceil β * n)) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
        have h2 : ((Nat.factorial (2 * n) : ℝ) ^ β) ≤ (Nat.factorial (2 * n) : ℝ) ^ (Nat.ceil β : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hβ_le
        rw [Real.rpow_natCast] at h2
        have h3 : (Nat.factorial (2 * n) : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ (2 * n) := by
          have hnat : (2 * n).factorial ≤ (2 * n) ^ (2 * n) := Nat.factorial_le_pow (2 * n)
          exact (by exact_mod_cast hnat : ((2 * n).factorial : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n)).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ (2 * n)) _)
        refine h2.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) h3 (Nat.ceil β)).trans_eq ?_)
        rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hpref : C₁ * C₂ ^ (2 * n) * (K_s ^ n) ^ 2 ≤ (A_E ^ (n + 1)) ^ 2 :=
        pref_sq_bound hC₂ (le_trans zero_le_one hKs1) hAE1 hC1_le hC2Ks_le
      have hKs_sq : P_K * (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) = (K_s ^ n) ^ 2 := by
        dsimp only [P_K, K_s, M]
        simp only [mul_pow, ← pow_mul]
        congr 1; congr 1; congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring
      have hβ_comb : (((2 * n + 1 : ℕ) : ℝ) ^ (Nat.ceil β * n)) ^ 2 *
          (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 =
          (((2 * n + 1 : ℕ) : ℝ) ^ (β_E * n)) ^ 2 := by
        rw [← mul_pow, ← pow_add]; congr 2; dsimp only [β_E]; ring
      have hrem_sq : R_tail =
          ((1 + rad) ^ (s * n) * ε⁻¹ ^ ((4 + 4 * s) * n + deg) * (128 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) ^ 2 := by
        dsimp only [R_tail, M]
        simp only [mul_pow, ← pow_mul]
        congr 1; congr 1; congr 1
        · congr 1; ring
        · congr 1; ring
        · congr 1; ring
      have hsum_nn : 0 ≤ ∑ q ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n) :=
        Finset.sum_nonneg fun _ _ => apply_nonneg _ _
      have hstep1 : C₁ * C₂ ^ (2 * n) * ((Nat.factorial (2 * n) : ℝ) ^ β) *
            (∑ q ∈ Finset.Iic M ×ˢ Finset.Iic M, SchwartzMap.seminorm ℂ q.1 q.2 (prodSchwartz f2n)) ≤
          C₁ * C₂ ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ (Nat.ceil β * n)) ^ 2 *
            ((((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 *
              P_K * R_tail) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac_rpow (mul_nonneg hC₁ (pow_nonneg hC₂ _)))
          (hsum_KL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb_M hPK_nn) hRt_nn))
          hsum_nn (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hC₂ _)) (sq_nonneg _))
      have hrearr : C₁ * C₂ ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ (Nat.ceil β * n)) ^ 2 *
            ((((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n) * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2 *
              P_K * R_tail) =
          (C₁ * C₂ ^ (2 * n) * (P_K * (((s + 1 : ℕ) : ℝ) ^ (8 * s + 1)) ^ (2 * n))) *
            ((((2 * n + 1 : ℕ) : ℝ) ^ (Nat.ceil β * n)) ^ 2 * (((2 * n + 1 : ℕ) : ℝ) ^ ((9 * s + 2) * n)) ^ 2) *
            R_tail := by ring
      rw [hrearr, hKs_sq, hβ_comb, hrem_sq] at hstep1
      refine hstep1.trans ?_
      have hstep2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpref (sq_nonneg (((2 * n + 1 : ℕ) : ℝ) ^ (β_E * n))))
        (sq_nonneg ((1 + rad) ^ (s * n) * ε⁻¹ ^ ((4 + 4 * s) * n + deg) * (128 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)))
      exact hstep2.trans_eq (by ring)
  calc ∑ k : Fin K, ‖osEmbed1975 E (Finsupp.single (l k) (c k))‖
      ≤ ∑ k : Fin K, ‖c k‖ * (A_E ^ (n + 1) * ((2 * n + 1 : ℕ) : ℝ) ^ (β_E * n) *
          (1 + rad) ^ (s * n) * ε⁻¹ ^ ((4 + 4 * s) * n + deg) * (128 : ℝ) ^ deg * ((deg.factorial : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun k _ => hsingle k
    _ = (∑ k : Fin K, ‖c k‖) * _ := (Finset.sum_mul _ _ _).symm
    _ ≤ weight * _ := mul_le_mul_of_nonneg_right hcw (by positivity)
    _ = _ := by ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
