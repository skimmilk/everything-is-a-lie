/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4SpinWave

/-!
# Uniform 4D Torus Green's Function Bound & 3-Form Hodge Laplacian Identity on `T⁴(M)`

Provides the periodic 4D torus Fourier and Hodge-Laplacian backbone for the box-size-uniform
`L^∞` Sobolev bound on `op3Inv`:

1. `sum_inv_lapEig4_le`: `(1 / M⁴) ∑_{p ≠ 0} 1 / lapEig M p ≤ 4` for every `M ≥ 2`.
2. `fourier_inversion1` & `torus_sobolev1_sq_le`: for any zero-mean 1-cochain `A` on `T⁴(M)`
   (`M ≥ 2`), `(A (edgeCell (isoL M) μ x))² ≤ 4 * ⟨A, Δ₁ A⟩`.
3. `cochainDot_dual1Of3_hodgeLap1_eq`: mapping a 3-cochain `ω` on `T⁴(M)` to its complementary
   1-cochain `dual1Of3 ω` obeys `⟨dual1Of3 ω, Δ₁ (dual1Of3 ω)⟩ = ‖d₂* ω‖₂² + ‖d₃ ω‖₂²`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave

noncomputable section

/-! ### 1. Uniform 4D Torus Green's Function Bound & Fourier Inversion -/

section TorusGreen4D

/-- Uniform 4D torus discrete Green's function bound `(1 / M⁴) ∑_{p ≠ 0} 1 / λ(p) ≤ 4` for `M ≥ 2`. -/
theorem sum_inv_lapEig4_le (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    (1 / ((M : ℝ) ^ 4)) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
      1 / lapEig M p ≤ 4 := by
  classical
  let tail3 : Vertex (isoL M) → (Fin 3 → ZMod M) := fun p j => p j.succ
  let eqv : Vertex (isoL M) ≃ ZMod M × (Fin 3 → ZMod M) :=
    { toFun := fun p => (p 0, tail3 p)
      invFun := fun pq => Fin.cons pq.1 pq.2
      left_inv := fun p => funext fun i => by cases i using Fin.cases <;> rfl
      right_inv := fun ⟨a, q⟩ => Prod.ext rfl (funext fun j => rfl) }
  let S := (Finset.univ : Finset (Vertex (isoL M))).erase 0
  let S3 := S.filter fun p => tail3 p ≠ 0
  let S1 := S.filter fun p => tail3 p = 0
  have hSplit : (∑ p ∈ S, 1 / lapEig M p) = (∑ p ∈ S3, 1 / lapEig M p) + ∑ p ∈ S1, 1 / lapEig M p :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => tail3 p ≠ 0) _).symm.trans
      (by congr 1; exact Finset.sum_congr (by ext p; simp [S1]) fun _ _ => rfl)
  have hLapSplit : ∀ p : Vertex (isoL M), lapEig M p =
      4 * (Real.sin (Real.pi * ((p 0).val : ℝ) / (M : ℝ))) ^ 2 +
      ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((tail3 p j).val : ℝ) / (M : ℝ))) ^ 2 := fun p => by
    unfold lapEig; rw [Fin.sum_univ_succ]
  have hS3Le : (∑ p ∈ S3, 1 / lapEig M p) ≤ (27 / 8 : ℝ) * (M : ℝ) ^ 4 := by
    let g : ZMod M × (Fin 3 → ZMod M) → ℝ := fun pq =>
      1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((pq.2 j).val : ℝ) / (M : ℝ))) ^ 2)
    have hMapSub : S3.image eqv ⊆ (Finset.univ : Finset (ZMod M)) ×ˢ
        ((Finset.univ : Finset (Fin 3 → ZMod M)).erase 0) := fun pq hpq => by
      rcases Finset.mem_image.mp hpq with ⟨p, hp, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩⟩
    have hTermLe : ∀ p ∈ S3, 1 / lapEig M p ≤ g (eqv p) := fun p hp => by
      have hqNe : tail3 p ≠ 0 := (Finset.mem_filter.mp hp).2
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, tail3 p j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hqNe (funext h)
      have hPos3 : 0 < ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((tail3 p j).val : ℝ) / (M : ℝ))) ^ 2 := by
        have hPosJ : 0 < 4 * (Real.sin (Real.pi * ((tail3 p j₀).val : ℝ) / (M : ℝ))) ^ 2 := by
          have hvPos : 0 < (tail3 p j₀).val :=
            Nat.pos_of_ne_zero fun h0 => hj₀ ((ZMod.val_eq_zero _).mp h0)
          have hvLt : (tail3 p j₀).val < M := (tail3 p j₀).val_lt
          have hMPos : (0 : ℝ) < (M : ℝ) := by positivity
          have hSin : 0 < Real.sin (Real.pi * ((tail3 p j₀).val : ℝ) / (M : ℝ)) :=
            Real.sin_pos_of_pos_of_lt_pi (by positivity)
              (by rw [div_lt_iff₀ hMPos]; nlinarith [Real.pi_pos, (show ((tail3 p j₀).val : ℝ) < (M : ℝ) by exact_mod_cast hvLt)])
          positivity
        exact lt_of_lt_of_le hPosJ
          (Finset.single_le_sum (f := fun j : Fin 3 => 4 * (Real.sin (Real.pi * ((tail3 p j).val : ℝ) / (M : ℝ))) ^ 2)
            (fun _ _ => by positivity) (Finset.mem_univ j₀))
      refine one_div_le_one_div_of_le hPos3 ?_
      simp only [eqv, Equiv.coe_fn_mk]; rw [hLapSplit p]
      linarith [show (0 : ℝ) ≤ 4 * (Real.sin (Real.pi * ((p 0).val : ℝ) / (M : ℝ))) ^ 2 by positivity]
    calc ∑ p ∈ S3, 1 / lapEig M p
        ≤ ∑ p ∈ S3, g (eqv p) := Finset.sum_le_sum hTermLe
      _ = ∑ pq ∈ S3.image eqv, g pq := (Finset.sum_image fun _ _ _ _ h => eqv.injective h).symm
      _ ≤ ∑ pq ∈ (Finset.univ : Finset (ZMod M)) ×ˢ ((Finset.univ : Finset (Fin 3 → ZMod M)).erase 0), g pq :=
          Finset.sum_le_sum_of_subset_of_nonneg hMapSub fun pq _ _ => by
            dsimp only [g]; exact one_div_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (M : ℝ) * ∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod M)).erase 0,
            1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (M : ℝ))) ^ 2) := by
          rw [Finset.sum_product]; simp [g, ZMod.card]
      _ ≤ (M : ℝ) * ((27 / 8 : ℝ) * (M : ℝ) ^ 3) := by
          have h3 := sum_inv_lapEig3_le M hM
          have hMPos : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
          have h3' : (∑ q ∈ (Finset.univ : Finset (Fin 3 → ZMod M)).erase 0,
              1 / (∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((q j).val : ℝ) / (M : ℝ))) ^ 2)) ≤
              (27 / 8 : ℝ) * (M : ℝ) ^ 3 := by
            rw [one_div_mul_eq_div, div_le_iff₀ hMPos] at h3; exact h3
          exact mul_le_mul_of_nonneg_left h3' (Nat.cast_nonneg _)
      _ = (27 / 8 : ℝ) * (M : ℝ) ^ 4 := by ring
  have hS1Le : (∑ p ∈ S1, 1 / lapEig M p) ≤ (1 / 32 : ℝ) * (M : ℝ) ^ 4 := by
    have hTerm1 : ∀ p ∈ S1, 1 / lapEig M p ≤ ((M : ℝ) ^ 2) / 16 := fun p hp => by
      have hpS := (Finset.mem_filter.mp hp).1
      have hTail0 : tail3 p = 0 := (Finset.mem_filter.mp hp).2
      have hp0Ne : p 0 ≠ 0 := fun h0 => Finset.ne_of_mem_erase hpS (funext fun i => by
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun hTail0 j)
      let d : ℕ := min (p 0).val (M - (p 0).val)
      have hd1 : 1 ≤ d := by
        have hpos : 0 < (p 0).val := Nat.pos_of_ne_zero fun h0 => hp0Ne ((ZMod.val_eq_zero _).mp h0)
        have hlt : (p 0).val < M := (p 0).val_lt
        dsimp only [d]; omega
      have hMPos : (0 : ℝ) < (M : ℝ) := by positivity
      have hEqSin : Real.sin (Real.pi * ((p 0).val : ℝ) / (M : ℝ)) = Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
        dsimp only [d]; by_cases h : (p 0).val ≤ M - (p 0).val
        · rw [min_eq_left h]
        · rw [min_eq_right (le_of_not_ge h), ← Real.sin_pi_sub]; congr 1
          rw [Nat.cast_sub (p 0).val_lt.le]; field_simp [hMPos.ne']
      have hdLe : (d : ℝ) ≤ (M : ℝ) / 2 := by
        have h2 : 2 * d ≤ M := by dsimp only [d]; omega
        have h2R : 2 * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
        linarith
      have hJ := Real.mul_le_sin (by positivity)
        (show Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 by
          rw [div_le_div_iff₀ hMPos (by norm_num)]; nlinarith [Real.pi_pos])
      have hSimp : 2 / Real.pi * (Real.pi * (d : ℝ) / (M : ℝ)) = 2 * (d : ℝ) / (M : ℝ) := by
        field_simp [Real.pi_ne_zero, hMPos.ne']
      rw [hSimp] at hJ
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hLb : 16 / (M : ℝ) ^ 2 ≤ lapEig M p := by
        have hSinSq : 4 / (M : ℝ) ^ 2 ≤ (Real.sin (Real.pi * ((p 0).val : ℝ) / (M : ℝ))) ^ 2 := by
          rw [hEqSin]
          have h1 : 2 / (M : ℝ) ≤ Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) :=
            (div_le_div_of_nonneg_right (by linarith) hMPos.le).trans hJ
          calc 4 / (M : ℝ) ^ 2 = (2 / (M : ℝ)) ^ 2 := by ring
            _ ≤ (Real.sin (Real.pi * (d : ℝ) / (M : ℝ))) ^ 2 :=
                sq_le_sq' (by linarith [show (0 : ℝ) ≤ 2 / (M : ℝ) by positivity]) h1
        rw [hLapSplit p]
        have hNonneg : 0 ≤ ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((tail3 p j).val : ℝ) / (M : ℝ))) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc 16 / (M : ℝ) ^ 2 = 4 * (4 / (M : ℝ) ^ 2) := by ring
          _ ≤ 4 * (Real.sin (Real.pi * ((p 0).val : ℝ) / (M : ℝ))) ^ 2 +
              ∑ j : Fin 3, 4 * (Real.sin (Real.pi * ((tail3 p j).val : ℝ) / (M : ℝ))) ^ 2 := by linarith
      exact (one_div_le_one_div_of_le (by positivity) hLb).trans_eq (by field_simp)
    have hCard1 : S1.card ≤ M := by
      have hInj : Set.InjOn (fun p : Vertex (isoL M) => p 0) S1 := fun p₁ hp₁ p₂ hp₂ h0 =>
        funext fun i => by
          cases i using Fin.cases with
          | zero => exact h0
          | succ j =>
            have h1 : p₁ j.succ = 0 := congrFun (Finset.mem_filter.mp hp₁).2 j
            have h2 : p₂ j.succ = 0 := congrFun (Finset.mem_filter.mp hp₂).2 j
            rw [h1, h2]
      calc S1.card = (S1.image (fun p => p 0)).card := (Finset.card_image_of_injOn hInj).symm
        _ ≤ Fintype.card (ZMod M) := Finset.card_le_univ _
        _ = M := ZMod.card M
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hM3 : (0 : ℝ) ≤ (M : ℝ) ^ 3 := by positivity
    calc ∑ p ∈ S1, 1 / lapEig M p
        ≤ ∑ _p ∈ S1, ((M : ℝ) ^ 2 / 16) := Finset.sum_le_sum hTerm1
      _ = (S1.card : ℝ) * ((M : ℝ) ^ 2 / 16) := by simp
      _ ≤ (M : ℝ) * ((M : ℝ) ^ 2 / 16) := mul_le_mul_of_nonneg_right (by exact_mod_cast hCard1) (by positivity)
      _ ≤ (1 / 32 : ℝ) * (M : ℝ) ^ 4 := by
          have hDiff : 0 ≤ ((M : ℝ) - 2) * (M : ℝ) ^ 3 := mul_nonneg (by linarith) hM3
          linarith [show (1 / 32 : ℝ) * (M : ℝ) ^ 4 - (M : ℝ) * ((M : ℝ) ^ 2 / 16) =
            (1 / 32 : ℝ) * (((M : ℝ) - 2) * (M : ℝ) ^ 3) by ring]
  rw [hSplit, one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ 4)]
  have hM4 : (0 : ℝ) ≤ (M : ℝ) ^ 4 := by positivity
  linarith

/-- Exact 4D torus Fourier inversion for a 1-cochain `A` at polarization `μ` and site `x`. -/
lemma fourier_inversion1 (M : ℕ) [NeZero M] (A : SCochain ℝ (isoL M) 1) (μ : Fin 4)
    (x : Vertex (isoL M)) :
    (A (edgeCell (isoL M) μ x) : ℂ) =
      (1 / ((M : ℂ) ^ 4)) * ∑ p : Vertex (isoL M), fourierCoeff1 M A μ p * torusChar M p x := by
  have hOrth : ∀ y : Vertex (isoL M),
      (∑ p : Vertex (isoL M), star (torusChar M p y) * torusChar M p x) =
        if x = y then ((M : ℂ) ^ 4) else 0 := fun y => by
    let δ (z : Vertex (isoL M)) : SCochain ℝ (isoL M) 1 :=
      fun e => if e = edgeCell (isoL M) μ z then 1 else 0
    have hFδ : ∀ (z : Vertex (isoL M)) (ν : Fin 4) (p : Vertex (isoL M)),
        fourierCoeff1 M (δ z) ν p = if ν = μ then star (torusChar M p z) else 0 := fun z ν p => by
      unfold fourierCoeff1
      by_cases hν : ν = μ
      · subst hν; rw [if_pos rfl, Finset.sum_eq_single z]
        · simp [δ]
        · intro w _ hw; simp [δ, edgeCell, hw]
        · intro h; exact absurd (Finset.mem_univ z) h
      · rw [if_neg hν]; refine Finset.sum_eq_zero fun w _ => ?_
        have hne : edgeCell (isoL M) ν w ≠ edgeCell (isoL M) μ z := fun h =>
          hν (dir1Equiv.injective (congrArg Prod.fst h))
        simp [δ, hne]
    have hDot : cochainDot ℝ (δ y) (δ x) = if x = y then 1 else 0 := by
      unfold cochainDot; rw [Finset.sum_eq_single (edgeCell (isoL M) μ y)]
      · by_cases hxy : x = y
        · subst hxy; simp [δ]
        · have hne : edgeCell (isoL M) μ y ≠ edgeCell (isoL M) μ x := fun h => hxy (congrArg Prod.snd h).symm
          simp [δ, hxy, hne]
      · intro e _ hne; simp [δ, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP := parseval_cochainDot M (δ y) (δ x)
    rw [hDot] at hP
    simp_rw [hFδ] at hP
    rw [Finset.sum_eq_single μ (fun ν _ hν => by simp [hν]) (fun h => absurd (Finset.mem_univ μ) h)] at hP
    simp only [↓reduceIte, star_star] at hP
    have hMne : ((M : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 (Nat.cast_ne_zero.mpr (NeZero.ne M))
    have hP' := congrArg (fun z : ℂ => ((M : ℂ) ^ 4) * z) hP
    simp only [← mul_assoc, mul_one_div_cancel hMne, one_mul] at hP'
    rw [← hP']; by_cases hxy : x = y <;> simp [hxy]
  have hExpand : (∑ p : Vertex (isoL M), fourierCoeff1 M A μ p * torusChar M p x) =
      ∑ y : Vertex (isoL M), (A (edgeCell (isoL M) μ y) : ℂ) *
        ∑ p : Vertex (isoL M), star (torusChar M p y) * torusChar M p x := by
    unfold fourierCoeff1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hExpand]; simp_rw [hOrth]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy.symm]) (fun h => absurd (Finset.mem_univ x) h),
    if_pos rfl]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hM0]

/-- Pointwise Sobolev bound for any zero-mean 1-cochain `A` on `T⁴(M)` (`M ≥ 2`):
`(A(μ, x))² ≤ 4 * ⟨A, Δ₁ A⟩`. -/
theorem torus_sobolev1_sq_le (M : ℕ) [NeZero M] (hM : 2 ≤ M) (A : SCochain ℝ (isoL M) 1)
    (hZero : ∀ μ : Fin 4, ∑ x : Vertex (isoL M), A (edgeCell (isoL M) μ x) = 0)
    (μ : Fin 4) (x : Vertex (isoL M)) :
    (A (edgeCell (isoL M) μ x)) ^ 2 ≤ 4 * cochainDot ℝ A (hodgeLap1 ℝ (isoL M) A) := by
  have hF0 : fourierCoeff1 M A μ 0 = 0 := by
    unfold fourierCoeff1
    simp only [torusChar, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero,
      Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, star_one, mul_one]
    rw [← Complex.ofReal_sum, hZero μ, Complex.ofReal_zero]
  have hNormInv : |A (edgeCell (isoL M) μ x)| ≤
      (1 / ((M : ℝ) ^ 4)) * ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
        ‖fourierCoeff1 M A μ p‖ := by
    have hInv := congrArg (fun z : ℂ => ‖z‖) (fourier_inversion1 M A μ x)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_one, norm_pow,
      Complex.norm_natCast] at hInv
    rw [hInv, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex (isoL M))), hF0, zero_mul, zero_add]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (by positivity)
    rw [norm_mul]
    have hT1 : ‖torusChar M p x‖ = 1 := by
      unfold torusChar
      have hArg : 2 * Real.pi * Complex.I * ((∑ ν : Fin 4, ((p ν).val * (x ν).val : ℕ)) : ℂ) / (M : ℂ) =
          ((2 * Real.pi * ((∑ ν : Fin 4, ((p ν).val * (x ν).val : ℕ)) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hArg, Complex.norm_exp_ofReal_mul_I]
    rw [hT1, mul_one]
  let S := (Finset.univ : Finset (Vertex (isoL M))).erase 0
  have hCS : (∑ p ∈ S, ‖fourierCoeff1 M A μ p‖) ^ 2 ≤
      (∑ p ∈ S, 1 / lapEig M p) * ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A μ p‖ ^ 2 := by
    have hEq : ∑ p ∈ S, ‖fourierCoeff1 M A μ p‖ =
        ∑ p ∈ S, (1 / Real.sqrt (lapEig M p)) * (Real.sqrt (lapEig M p) * ‖fourierCoeff1 M A μ p‖) :=
      Finset.sum_congr rfl fun p hp => by
        have hlp := lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)
        have hs : Real.sqrt (lapEig M p) ≠ 0 := (Real.sqrt_pos.mpr hlp).ne'
        field_simp [hs]
    rw [hEq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun p hp => by
        rw [div_pow, one_pow, Real.sq_sqrt (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).le]
    · refine Finset.sum_congr rfl fun p hp => by
        rw [mul_pow, Real.sq_sqrt (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).le]
  have hDir : (1 / ((M : ℝ) ^ 4)) * ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A μ p‖ ^ 2 ≤
      cochainDot ℝ A (hodgeLap1 ℝ (isoL M) A) := by
    have hP := congrArg Complex.re (parseval_cochainDot M A (hodgeLap1 ℝ (isoL M) A))
    rw [Complex.ofReal_re] at hP
    have hRHS : ((1 / ((M : ℂ) ^ 4)) * ∑ ν : Fin 4, ∑ p : Vertex (isoL M),
          fourierCoeff1 M A ν p * star (fourierCoeff1 M (hodgeLap1 ℝ (isoL M) A) ν p)).re =
        (1 / ((M : ℝ) ^ 4)) * ∑ ν : Fin 4, ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 := by
      have hTerm : ∀ ν p, fourierCoeff1 M A ν p * star (fourierCoeff1 M (hodgeLap1 ℝ (isoL M) A) ν p) =
          ((lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 : ℝ) : ℂ) := fun ν p => by
        rw [fourierCoeff1_hodgeLap1 M hM A ν p, star_mul, Complex.star_def, Complex.conj_ofReal,
          ← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        congr 1; ring
      simp_rw [hTerm]
      have hLap0 : lapEig M 0 = 0 := by unfold lapEig; simp
      have hEach : ∀ ν : Fin 4,
          (∑ p : Vertex (isoL M), ((lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 : ℝ) : ℂ)) =
          ((∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 : ℝ) : ℂ) := fun ν => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex (isoL M))), hLap0, zero_mul,
          Complex.ofReal_zero, zero_add, Complex.ofReal_sum]
      simp_rw [hEach]
      have hCast : (1 / ((M : ℂ) ^ 4)) * ∑ ν : Fin 4, ((∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 : ℝ) : ℂ) =
          (((1 / ((M : ℝ) ^ 4)) * ∑ ν : Fin 4, ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hCast, Complex.ofReal_re]
    rw [hRHS] at hP
    rw [hP]
    refine mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun ν : Fin 4 => ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A ν p‖ ^ 2)
        (fun ν _ => Finset.sum_nonneg fun p hp =>
          mul_nonneg (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).le (sq_nonneg _))
        (Finset.mem_univ μ)) (by positivity)
  calc (A (edgeCell (isoL M) μ x)) ^ 2 = |A (edgeCell (isoL M) μ x)| ^ 2 := (sq_abs _).symm
    _ ≤ ((1 / ((M : ℝ) ^ 4)) * ∑ p ∈ S, ‖fourierCoeff1 M A μ p‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hNormInv 2
    _ = ((1 / ((M : ℝ) ^ 4)) ^ 2) * (∑ p ∈ S, ‖fourierCoeff1 M A μ p‖) ^ 2 := mul_pow _ _ _
    _ ≤ ((1 / ((M : ℝ) ^ 4)) ^ 2) * ((∑ p ∈ S, 1 / lapEig M p) * ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A μ p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = ((1 / ((M : ℝ) ^ 4)) * ∑ p ∈ S, 1 / lapEig M p) *
          ((1 / ((M : ℝ) ^ 4)) * ∑ p ∈ S, lapEig M p * ‖fourierCoeff1 M A μ p‖ ^ 2) := by ring
    _ ≤ 4 * cochainDot ℝ A (hodgeLap1 ℝ (isoL M) A) :=
        mul_le_mul (sum_inv_lapEig4_le M hM) hDir
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun p hp =>
            mul_nonneg (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).le (sq_nonneg _))) (by norm_num)

end TorusGreen4D

/-! ### 2. 3-Form Hodge Laplacian Identification on `T⁴(M)` -/

section HodgeLap3

/-- The 3-cell orientation `Finset.univ.erase μ` missing direction `μ`. -/
def dir3Compl (μ : Fin 4) : Dir 3 :=
  ⟨Finset.univ.erase μ, by simp⟩

/-- Bijection `Fin 4 ≃ Dir 3` sending `μ ↦ Finset.univ.erase μ`. -/
def dir3ComplEquiv : Fin 4 ≃ Dir 3 where
  toFun := dir3Compl
  invFun I := (Finset.univ \ I.1).min' (by
    rw [Finset.nonempty_iff_ne_empty]; intro h
    have hc : (Finset.univ \ I.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]
    rw [h, Finset.card_empty] at hc; omega)
  left_inv μ := by
    have hSet : Finset.univ \ (dir3Compl μ).1 = {μ} := by ext ν; simp [dir3Compl]
    simp [hSet]
  right_inv I := Subtype.ext (by
    have hCard : (Finset.univ \ I.1).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hCard
    have hNe : (Finset.univ \ I.1).Nonempty := by rw [ha]; exact Finset.singleton_nonempty a
    have hMin : (Finset.univ \ I.1).min' hNe = a := by
      have hm : (Finset.univ \ I.1).min' hNe ∈ ({a} : Finset (Fin 4)) := ha ▸ Finset.min'_mem _ hNe
      exact Finset.mem_singleton.mp hm
    ext ν; simp only [dir3Compl, Finset.mem_erase, Finset.mem_univ, and_true, hMin]
    have hIff : ν ∉ I.1 ↔ ν = a := by have := Finset.ext_iff.mp ha ν; simpa using this
    tauto)

/-- 1-cochain obtained from a 3-cochain `ω` by mapping each direction `μ` to `dir3Compl μ`. -/
def dual1Of3 {M : ℕ} (ω : SCochain ℝ (isoL M) 3) : SCochain ℝ (isoL M) 1 :=
  fun e => ω (dir3Compl (dir1Equiv.symm e.1), e.2)

@[simp] lemma dual1Of3_edgeCell {M : ℕ} (ω : SCochain ℝ (isoL M) 3) (μ : Fin 4) (x : Vertex (isoL M)) :
    dual1Of3 ω (edgeCell (isoL M) μ x) = ω (dir3Compl μ, x) := by
  unfold dual1Of3 edgeCell; change ω (dir3Compl (dir1Equiv.symm (dir1Equiv μ)), x) = _
  rw [Equiv.symm_apply_apply]

/-- **Exact 3-Form Hodge Laplacian Identification on `T⁴(M)`:**
`⟨dual1Of3 ω, Δ₁ (dual1Of3 ω)⟩ = ‖d₂* ω‖₂² + ‖d₃ ω‖₂²` for every 3-cochain `ω` on `T⁴(M)`. -/
theorem cochainDot_dual1Of3_hodgeLap1_eq {M : ℕ} [NeZero M] (ω : SCochain ℝ (isoL M) 3) :
    cochainDot ℝ (dual1Of3 ω) (hodgeLap1 ℝ (isoL M) (dual1Of3 ω)) =
      cochainDot ℝ (sdAdj ℝ (isoL M) 2 ω) (sdAdj ℝ (isoL M) 2 ω) +
        cochainDot ℝ (sd ℝ (isoL M) 3 ω) (sd ℝ (isoL M) 3 ω) := by
  have hApply : ∀ (μ : Fin 4) (x : Vertex (isoL M)),
      sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) (dir3Compl μ, x) +
        sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω) (dir3Compl μ, x) =
      hodgeLap1 ℝ (isoL M) (dual1Of3 ω) (edgeCell (isoL M) μ x) := fun μ x => by
    have hSignU : ∀ ν : Fin 4, (orientSign ν Finset.univ : ℝ) * (orientSign ν Finset.univ : ℝ) = 1 := fun ν => by
      have h := congrArg (Int.cast (R := ℝ)) (orientSign_sq ν Finset.univ); push_cast at h; exact h
    have h3 : sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω) (dir3Compl μ, x) =
        ∑ ν : Fin 4, (orientSign μ Finset.univ : ℝ) * (orientSign ν Finset.univ : ℝ) *
          ((ω (dir3Compl ν, x - stepVec (isoL M) μ + stepVec (isoL M) ν) - ω (dir3Compl ν, x - stepVec (isoL M) μ)) -
           (ω (dir3Compl ν, x + stepVec (isoL M) ν) - ω (dir3Compl ν, x))) := by
      simp only [sdAdj, sd, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single μ (fun ρ _ hρ => by
        rw [dif_neg (not_not.mpr (by simp [dir3Compl, hρ]))]) (fun h => absurd (Finset.mem_univ μ) h)]
      have hμNot : μ ∉ (dir3Compl μ).1 := by simp [dir3Compl]
      rw [dif_pos hμNot]
      have hIns : insert μ (dir3Compl μ).1 = Finset.univ := Finset.insert_erase (Finset.mem_univ μ)
      simp only [hIns, Finset.mem_univ, ↓reduceDIte]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hDirEq : (⟨Finset.univ.erase ν, card_erase_of_mem (by decide) (Finset.mem_univ ν)⟩ : Dir 3) =
          dir3Compl ν := rfl
      rw [hDirEq]; ring
    have h2 : sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) (dir3Compl μ, x) =
        ∑ ν : Fin 4, if ν = μ then 0 else
          (2 * ω (dir3Compl μ, x) - ω (dir3Compl μ, x + stepVec (isoL M) ν) - ω (dir3Compl μ, x - stepVec (isoL M) ν)) -
          (orientSign μ Finset.univ : ℝ) * (orientSign ν Finset.univ : ℝ) *
            ((ω (dir3Compl ν, x - stepVec (isoL M) μ + stepVec (isoL M) ν) - ω (dir3Compl ν, x - stepVec (isoL M) μ)) -
             (ω (dir3Compl ν, x + stepVec (isoL M) ν) - ω (dir3Compl ν, x))) := by
      simp only [sd, sdAdj, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun ν _ => ?_
      by_cases hEq : ν = μ
      · subst hEq; rw [dif_neg (by simp [dir3Compl]), if_pos rfl]
      · have hνIn : ν ∈ (dir3Compl μ).1 := by simp [dir3Compl, hEq]
        rw [dif_pos hνIn, if_neg hEq]
        let F : Finset (Fin 4) := (dir3Compl μ).1.erase ν
        have hSub : ∀ y : Vertex (isoL M),
            (∑ ρ : Fin 4, if hρ : ρ ∉ F then (orientSign ρ (insert ρ F) : ℝ) *
              (ω (⟨insert ρ F, card_insert_of_not_mem (card_erase_of_mem (dir3Compl μ).2 hνIn) hρ⟩, y - stepVec (isoL M) ρ) -
               ω (⟨insert ρ F, card_insert_of_not_mem (card_erase_of_mem (dir3Compl μ).2 hνIn) hρ⟩, y)) else 0) =
            (orientSign ν (dir3Compl μ).1 : ℝ) * (ω (dir3Compl μ, y - stepVec (isoL M) ν) - ω (dir3Compl μ, y)) +
            (orientSign μ (dir3Compl ν).1 : ℝ) * (ω (dir3Compl ν, y - stepVec (isoL M) μ) - ω (dir3Compl ν, y)) := fun y => by
          rw [Finset.sum_eq_add ν μ hEq (fun ρ _ hρ => by
            rw [dif_neg (not_not.mpr (by simp [F, dir3Compl, hρ.1, hρ.2]))])
            (fun h => absurd (Finset.mem_univ ν) h) (fun h => absurd (Finset.mem_univ μ) h)]
          have hνNotF : ν ∉ F := Finset.notMem_erase ν _
          have hμNotF : μ ∉ F := by simp [F, dir3Compl]
          rw [dif_pos hνNotF, dif_pos hμNotF]
          have hInsν : insert ν F = (dir3Compl μ).1 := Finset.insert_erase hνIn
          have hInsμ : insert μ F = (dir3Compl ν).1 := by
            ext ρ; simp only [F, dir3Compl, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
            by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;> simp [h1, h2, hEq, Ne.symm hEq]
          have hd1 : (⟨insert ν F, card_insert_of_not_mem (card_erase_of_mem (dir3Compl μ).2 hνIn) hνNotF⟩ : Dir 3) =
              dir3Compl μ := Subtype.ext hInsν
          have hd2 : (⟨insert μ F, card_insert_of_not_mem (card_erase_of_mem (dir3Compl μ).2 hνIn) hμNotF⟩ : Dir 3) =
              dir3Compl ν := Subtype.ext hInsμ
          rw [hd1, hd2, hInsν, hInsμ]
        change (orientSign ν (dir3Compl μ).1 : ℝ) * ((∑ ρ : Fin 4, if hρ : ρ ∉ F then _ else 0) -
          (∑ ρ : Fin 4, if hρ : ρ ∉ F then _ else 0)) = _
        rw [hSub (x + stepVec (isoL M) ν), hSub x]
        have hSqν : (orientSign ν (dir3Compl μ).1 : ℝ) * (orientSign ν (dir3Compl μ).1 : ℝ) = 1 := by
          have h := congrArg (Int.cast (R := ℝ)) (orientSign_sq ν (dir3Compl μ).1); push_cast at h; exact h
        have hAnti : (orientSign ν (dir3Compl μ).1 : ℝ) * (orientSign μ (dir3Compl ν).1 : ℝ) =
            -((orientSign μ Finset.univ : ℝ) * (orientSign ν Finset.univ : ℝ)) := by
          have hAC' : (orientSign μ Finset.univ : ℝ) * (orientSign ν (dir3Compl μ).1 : ℝ) +
              (orientSign ν Finset.univ : ℝ) * (orientSign μ (dir3Compl ν).1 : ℝ) = 0 := by
            exact_mod_cast orientSign_anticomm (Ne.symm hEq) (Finset.mem_univ μ) (Finset.mem_univ ν)
          set a : ℝ := (orientSign μ Finset.univ : ℝ)
          set b : ℝ := (orientSign ν (dir3Compl μ).1 : ℝ)
          set c : ℝ := (orientSign ν Finset.univ : ℝ)
          set d : ℝ := (orientSign μ (dir3Compl ν).1 : ℝ)
          have hcc : c * c = 1 := hSignU ν
          have hbb : b * b = 1 := hSqν
          linear_combination (b * c) * hAC' - (b * d) * hcc - (a * c) * hbb
        have hShift1 : x + stepVec (isoL M) ν - stepVec (isoL M) ν = x := add_sub_cancel_right _ _
        have hShift2 : x + stepVec (isoL M) ν - stepVec (isoL M) μ = x - stepVec (isoL M) μ + stepVec (isoL M) ν := by abel
        rw [hShift1, hShift2]
        linear_combination (2 * ω (dir3Compl μ, x) - ω (dir3Compl μ, x + stepVec (isoL M) ν) -
            ω (dir3Compl μ, x - stepVec (isoL M) ν)) * hSqν +
          ((ω (dir3Compl ν, x - stepVec (isoL M) μ + stepVec (isoL M) ν) - ω (dir3Compl ν, x - stepVec (isoL M) μ)) -
           (ω (dir3Compl ν, x + stepVec (isoL M) ν) - ω (dir3Compl ν, x))) * hAnti
    rw [h2, h3, ← Finset.sum_add_distrib, hodgeLap1_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [dual1Of3_edgeCell]
    by_cases hEq : ν = μ
    · subst ν; rw [if_pos rfl, zero_add, hSignU μ, one_mul, sub_add_cancel]; ring
    · rw [if_neg hEq]; ring
  have hRHS : cochainDot ℝ (sdAdj ℝ (isoL M) 2 ω) (sdAdj ℝ (isoL M) 2 ω) +
        cochainDot ℝ (sd ℝ (isoL M) 3 ω) (sd ℝ (isoL M) 3 ω) =
      cochainDot ℝ ω (sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) + sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω)) := by
    have hAdd : ∀ f g₁ g₂ : SCochain ℝ (isoL M) 3,
        cochainDot ℝ f (g₁ + g₂) = cochainDot ℝ f g₁ + cochainDot ℝ f g₂ := fun f g₁ g₂ => by
      unfold cochainDot; simp [mul_add, Finset.sum_add_distrib]
    have hComm : ∀ {k} (f g : SCochain ℝ (isoL M) k), cochainDot ℝ f g = cochainDot ℝ g f := fun f g => by
      unfold cochainDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hAdd, hComm ω (sd ℝ (isoL M) 2 _),
      cochainDot_sd_eq_sdAdj, hComm ω (sdAdj ℝ (isoL M) 3 _), ← cochainDot_sd_eq_sdAdj]
  rw [hRHS]
  let eqv1 : Fin 4 × Vertex (isoL M) ≃ Cell (isoL M) 1 := edgeCellEquiv (isoL M)
  let eqv3 : Fin 4 × Vertex (isoL M) ≃ Cell (isoL M) 3 := Equiv.prodCongr dir3ComplEquiv (Equiv.refl _)
  unfold cochainDot
  rw [← Fintype.sum_equiv eqv1 _ _ (fun _ => rfl), ← Fintype.sum_equiv eqv3 _ _ (fun _ => rfl)]
  refine Finset.sum_congr rfl fun ⟨μ, x⟩ _ => ?_
  change dual1Of3 ω (edgeCell (isoL M) μ x) * hodgeLap1 ℝ (isoL M) (dual1Of3 ω) (edgeCell (isoL M) μ x) =
    ω (dir3Compl μ, x) * (sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) (dir3Compl μ, x) +
      sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω) (dir3Compl μ, x))
  rw [dual1Of3_edgeCell, hApply μ x]

end HodgeLap3

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
