/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.UnimodularLatticeSignature

/-!
# Van der Blij's Theorem and Even Unimodular Mod-8 Signature Divisibility

This module proves Van der Blij's theorem (`8 ∣ (wᵀ Q w - latticeSignature Q)` for every
unimodular symmetric integer matrix `Q` and characteristic vector `w`) via multidimensional complex
Gaussian Poisson summation, spectral diagonalization of the Fourier transform, and the `t → 0⁺`
asymptotic limit, together with its immediate corollary `8 ∣ latticeSignature Q` for every even
unimodular lattice.
-/

namespace EverythingIsALie.Topology.VanDerBlij

open Matrix Complex Real MeasureTheory Filter _root_.Topology
open scoped Matrix BigOperators Real

noncomputable section

/-- **Van der Blij's Theorem:** For every unimodular symmetric integer matrix `Q` and every
characteristic (Wu) vector `w` of `Q`, `8 ∣ (wᵀ Q w - σ(Q))`. -/
theorem van_der_blij {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det) {w : Fin n → ℤ} (hChar : IsCharacteristic Q w) :
    (8 : ℤ) ∣ (w ⬝ᵥ (Q *ᵥ w) - latticeSignature Q) := by
  cases n with
  | zero =>
    have hsig : latticeSignature Q = 0 := by rw [latticeSignature_eq hSymm]; simp
    simp [dotProduct, hsig]
  | succ r =>
    let N := r + 1
    let hH := isHermitian_latticeReal hSymm
    let lam : Fin N → ℝ := hH.eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := hH.eigenvectorUnitary
    have hlam_ne : ∀ j : Fin N, lam j ≠ 0 := eigenvalues_ne_zero_of_isUnit_det hSymm hUnim
    have hUU : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hH.eigenvectorUnitary
    have hUUT : Uᵀ * U = 1 := by
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : latticeReal Q = U * diagonal lam * Uᵀ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
    have hUTQ : Uᵀ * latticeReal Q = diagonal lam * Uᵀ := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUUT, Matrix.one_mul]
    let b_w : Fin N → ℂ := fun i => -(I / 2) * ((Q *ᵥ w) i : ℂ)
    let A_fn : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t =>
      (t : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - I • (Q.map (Int.cast : ℤ → ℂ))
    have hA_symm : ∀ t : ℝ, (A_fn t).IsSymm := fun t => by
      ext i j; by_cases hij : i = j <;> simp [A_fn, hij, eq_comm, hSymm.apply i j]
    have hA_re : ∀ t : ℝ, realPart (A_fn t) = t • (1 : Matrix (Fin N) (Fin N) ℝ) := fun t => by
      ext i j; by_cases hij : i = j <;> simp [realPart, A_fn, hij]
    have hA_pos : ∀ t : ℝ, 0 < t → (realPart (A_fn t)).PosDef := fun t ht => by
      rw [hA_re t]
      refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
      · ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]
      · simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        have hpos : 0 < x ⬝ᵥ x := by
          rw [dotProduct]
          have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          exact lt_of_lt_of_le (mul_self_pos.mpr hi)
            (Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i))
        exact mul_pos ht hpos
    have hLHS_eq : ∀ (t : ℝ), 0 < t →
        (t : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, gaussFn (A_fn t) b_w (fun i => (k i : ℝ))) =
          ∏ _i : Fin N, ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2)) := by
      intro t ht
      have hterm : ∀ k : Fin N → ℤ,
          gaussFn (A_fn t) b_w (fun i => (k i : ℝ)) =
            ∏ i : Fin N, Complex.exp (-π * (t : ℂ) * (k i : ℂ) ^ 2) := by
        intro k
        rw [gaussFn, ← Complex.exp_sum]
        have hquad_k : quadC (A_fn t) (fun i => (k i : ℝ)) =
            (t : ℂ) * (∑ i : Fin N, (k i : ℂ) ^ 2) - I * ((k ⬝ᵥ (Q *ᵥ k) : ℤ) : ℂ) := by
          simp only [quadC, A_fn, Matrix.sub_apply, Matrix.smul_apply, one_apply, map_apply, smul_eq_mul,
            sub_mul, Finset.sum_sub_distrib, Complex.ofReal_intCast]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [sq, mul_assoc]
          · simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]; simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have hlin_k : linC b_w (fun i => (k i : ℝ)) = -(I / 2) * ((k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) := by
          simp only [linC, b_w, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
            Complex.ofReal_intCast]
          exact Finset.sum_congr rfl fun i _ => by ring
        rcases (show (2 : ℤ) ∣ (k ⬝ᵥ (Q *ᵥ k) - k ⬝ᵥ (Q *ᵥ w)) by have := hChar k; omega) with ⟨q, hq⟩
        have hexp_one : Complex.exp (π * I * (((k ⬝ᵥ (Q *ᵥ k) - k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ))) = 1 := by
          rw [hq, Complex.exp_eq_one_iff]; exact ⟨q, by push_cast; ring⟩
        have harg : -π * quadC (A_fn t) (fun i => (k i : ℝ)) + 2 * π * linC b_w (fun i => (k i : ℝ)) =
            (∑ i : Fin N, -π * (t : ℂ) * (k i : ℂ) ^ 2) +
              π * I * (((k ⬝ᵥ (Q *ᵥ k) - k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) := by
          rw [hquad_k, hlin_k, ← Finset.mul_sum]; push_cast; ring
        rw [harg, Complex.exp_add, hexp_one, mul_one]
      simp_rw [hterm]
      have hsumm : Summable (fun k : ℤ => ‖Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2)‖) := by
        refine (summable_exp_neg_mul_int_sq (mul_pos pi_pos ht)).congr fun k => ?_
        rw [Complex.norm_exp]; congr 1
        have : (-π * (t : ℂ) * (k : ℂ) ^ 2) = ((-π * t * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_re]; ring
      rw [tsum_prod_fin_int _ (fun _ => hsumm), Finset.prod_mul_distrib]
      congr 1; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Complex.cpow_nat_mul]; congr 1; ring
    have hLHS_lim : Tendsto
        (fun t : ℝ => (t : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, gaussFn (A_fn t) b_w (fun i => (k i : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa only [Complex.ofReal_zero, add_zero] using tendsto_shifted_theta 0
      have hprod : Tendsto
          (fun t : ℝ => ∏ _i : Fin N, ((t : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * (k : ℂ) ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using tendsto_finsetProd (Finset.univ : Finset (Fin N)) (fun _ _ => h1)
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hLHS_eq t ht).symm
    let eQ : (Fin N → ℤ) ≃ (Fin N → ℤ) :=
      { toFun := fun k => Q *ᵥ k
        invFun := fun m => Q.det • (Q.adjugate *ᵥ m)
        left_inv := fun k => by
          dsimp only
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
            smul_smul, det_sq_eq_one_of_isUnit hUnim, one_smul]
        right_inv := fun m => by
          dsimp only
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
            Matrix.one_mulVec, smul_smul, det_sq_eq_one_of_isUnit hUnim, one_smul] }
    let v_k : (Fin N → ℤ) → (Fin N → ℝ) := fun k i => (k i : ℝ) + (w i : ℝ) / 2
    let y_k : (Fin N → ℤ) → (Fin N → ℝ) := fun k => Uᵀ *ᵥ v_k k
    let Z_fn : ℝ → (Fin N → ℤ) → ℂ := fun t k =>
      π * (t : ℂ) ^ 2 * ∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * (lam j : ℂ)))
    let S_full : ℝ → ℂ := fun t =>
      (t : ℂ) ^ ((N : ℂ) / 2) *
        ∑' k : Fin N → ℤ, Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k)
    let S_main : ℝ → ℂ := fun t =>
      (t : ℂ) ^ ((N : ℂ) / 2) *
        ∑' k : Fin N → ℤ, Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2)
    have hynorm_r : ∀ k : Fin N → ℤ, ∑ j : Fin N, (y_k k j) ^ 2 = ∑ i : Fin N, (v_k k i) ^ 2 := fun k => by
      have hr : (y_k k) ⬝ᵥ (y_k k) = (v_k k) ⬝ᵥ (v_k k) := by
        dsimp only [y_k]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hr
    have hRHS_eq : ∀ (t : ℝ), 0 < t →
        (t : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, gaussFn (A_fn t) b_w (fun i => (k i : ℝ))) =
          (∏ j : Fin N, ((t : ℂ) - I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ))) *
            Complex.exp (-π * I / 4 * ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) * S_full t := by
      intro t ht
      rw [gaussian_poisson_summation (A_fn t) (hA_symm t) (hA_pos t ht) b_w, ← eQ.tsum_eq]
      have hterm_k : ∀ k : Fin N → ℤ,
          (∫ x : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) *
              gaussFn (A_fn t) b_w x) =
            (∏ j : Fin N, ((t : ℂ) - I * (lam j : ℂ)) ^ (-(1 / 2 : ℂ))) *
              Complex.exp (-π * I / 4 * ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) *
              Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) := by
        intro k
        have hF := fourier_lattice_gaussian_eq hSymm w ht (fun i => ((eQ k i : ℤ) : ℝ))
        simp only [Complex.ofReal_intCast] at hF
        change (∫ x : Fin N → ℝ, Complex.exp (-2 * π * I * ∑ i : Fin N, ((eQ k i : ℤ) : ℂ) * (x i : ℂ)) *
          gaussFn (A_fn t) b_w x) = _
        rw [hF, mul_assoc, ← Complex.exp_add]; congr 1
        have hu_k : Uᵀ *ᵥ (latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • (fun i => ((eQ k i : ℤ) : ℝ))) =
            fun j => 2 * lam j * y_k k j := by
          have hvec : latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • (fun i => ((eQ k i : ℤ) : ℝ)) =
              (2 : ℝ) • (latticeReal Q *ᵥ v_k k) := by
            have heQ_r : (fun i : Fin N => ((eQ k i : ℤ) : ℝ)) = latticeReal Q *ᵥ (fun j => (k j : ℝ)) := by
              ext i; simp [eQ, latticeReal, Matrix.mulVec, dotProduct]
            have hv_eq : (2 : ℝ) • v_k k = (fun j => (w j : ℝ)) + (2 : ℝ) • (fun j => (k j : ℝ)) := by
              ext j; simp [v_k]; ring
            rw [← Matrix.mulVec_smul, hv_eq, Matrix.mulVec_add, Matrix.mulVec_smul, heQ_r]
          rw [hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUTQ]
          ext j; simp only [Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, y_k]; ring
        have hynorm : (∑ j : Fin N, (y_k k j : ℂ) ^ 2) = ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2 := by
          exact_mod_cast hynorm_r k
        have hyQ : (∑ j : Fin N, (lam j : ℂ) * (y_k k j : ℂ) ^ 2) =
            ((k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) + ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) / 4 := by
          have hr : ∑ j : Fin N, lam j * (y_k k j) ^ 2 = (v_k k) ⬝ᵥ (latticeReal Q *ᵥ v_k k) := by
            have h1 : (v_k k) ⬝ᵥ (latticeReal Q *ᵥ v_k k) = (y_k k) ⬝ᵥ (diagonal lam *ᵥ y_k k) := by
              calc (v_k k) ⬝ᵥ (latticeReal Q *ᵥ v_k k)
                  = (v_k k) ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ (Uᵀ *ᵥ v_k k))) := by
                    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                _ = (y_k k) ⬝ᵥ (diagonal lam *ᵥ y_k k) := by
                    dsimp only [y_k]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
            exact Finset.sum_congr rfl fun j _ => by ring
          have hv_exp : (v_k k) ⬝ᵥ (latticeReal Q *ᵥ v_k k) =
              ((k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℝ) + ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℝ) / 4 := by
            have hv_split : v_k k = (fun i => (k i : ℝ)) + (1 / 2 : ℝ) • (fun i => (w i : ℝ)) := by
              ext i; simp [v_k, div_eq_inv_mul]
            have hcast_dot : ∀ a b : Fin N → ℤ,
                (fun i => (a i : ℝ)) ⬝ᵥ (latticeReal Q *ᵥ (fun i => (b i : ℝ))) = ((a ⬝ᵥ (Q *ᵥ b) : ℤ) : ℝ) :=
              fun a b => by simp only [dotProduct, Matrix.mulVec, latticeReal, Matrix.map_apply]; push_cast; rfl
            rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
              add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              hcast_dot k k, hcast_dot w k, hcast_dot k w, hcast_dot w w,
              show w ⬝ᵥ (Q *ᵥ k) = k ⬝ᵥ (Q *ᵥ w) by
                rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]]
            push_cast; ring
          have hcast_sum : (∑ j : Fin N, (lam j : ℂ) * (y_k k j : ℂ) ^ 2) =
              ((∑ j : Fin N, lam j * (y_k k j) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast_sum, hr, hv_exp]; push_cast; rfl
        have hscalar : ∀ j : Fin N,
            -π / (4 * ((t : ℂ) - I * (lam j : ℂ))) * ((2 * lam j * y_k k j : ℝ) : ℂ) ^ 2 =
              -π * I * (lam j : ℂ) * (y_k k j : ℂ) ^ 2 - π * (t : ℂ) * (y_k k j : ℂ) ^ 2 +
                π * (t : ℂ) ^ 2 * ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * (lam j : ℂ))) := by
          intro j
          have hne_z : (t : ℂ) - I * (lam j : ℂ) ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp at this; linarith
          push_cast; field_simp [hne_z]; ring_nf; simp only [Complex.I_sq]; ring
        have hsum_split : (∑ j : Fin N, -π / (4 * ((t : ℂ) - I * (lam j : ℂ))) *
              (((Uᵀ *ᵥ (latticeReal Q *ᵥ (fun i => (w i : ℝ)) + (2 : ℝ) • (fun i => ((eQ k i : ℤ) : ℝ)))) j : ℝ) : ℂ) ^ 2) =
            -π * I * ((k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) +
              (-π * I / 4 * ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) +
                (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k)) := by
          rw [hu_k]; simp_rw [hscalar, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : (∑ j : Fin N, -π * I * (lam j : ℂ) * (y_k k j : ℂ) ^ 2) =
              -π * I * ∑ j : Fin N, (lam j : ℂ) * (y_k k j : ℂ) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          have h2 : (∑ j : Fin N, π * (t : ℂ) * (y_k k j : ℂ) ^ 2) =
              π * (t : ℂ) * ∑ j : Fin N, (y_k k j : ℂ) ^ 2 := by rw [Finset.mul_sum]
          have h3 : (∑ j : Fin N, π * (t : ℂ) ^ 2 * ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * (lam j : ℂ)))) = Z_fn t k := by
            dsimp only [Z_fn]; rw [Finset.mul_sum]
          rw [h1, h2, h3, hyQ, hynorm]; ring
        rcases (show (2 : ℤ) ∣ (k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w)) by have := hChar k; omega) with ⟨q, hq⟩
        have hexp_k1 : Complex.exp (-π * I * ((k ⬝ᵥ (Q *ᵥ k) + k ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) = 1 := by
          rw [hq, Complex.exp_eq_one_iff]; exact ⟨-q, by push_cast; ring⟩
        rw [hsum_split, Complex.exp_add, hexp_k1, one_mul]
      simp_rw [hterm_k, tsum_mul_left]; dsimp only [S_full]; ring
    have hS_main_lim : Tendsto S_main (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hfactor : ∀ (t : ℝ), 0 < t →
          S_main t = ∏ i : Fin N, ((t : ℂ) ^ (1 / 2 : ℂ) *
            ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2)) := by
        intro t ht; dsimp only [S_main]
        have hterm : ∀ k : Fin N → ℤ,
            Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) =
              ∏ i : Fin N, Complex.exp (-π * (t : ℂ) * ((k i : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2) := fun k => by
          rw [Finset.mul_sum, Complex.exp_sum]; exact Finset.prod_congr rfl fun i _ => by congr 1; simp [v_k]
        simp_rw [hterm]
        have hsumm : ∀ i : Fin N,
            Summable (fun k : ℤ => ‖Complex.exp (-π * (t : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2)‖) := fun i => by
          refine (summable_shifted_exp_neg_sq ht ((w i : ℝ) / 2)).congr fun k => ?_
          rw [Complex.norm_exp]; congr 1
          have : (-π * (t : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2) =
              ((-π * t * ((k : ℝ) + (w i : ℝ) / 2) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [tsum_prod_fin_int _ hsumm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        congr 1; rw [← Complex.cpow_nat_mul]; congr 1; ring
      have hprod : Tendsto
          (fun t : ℝ => ∏ i : Fin N, ((t : ℂ) ^ (1 / 2 : ℂ) *
            ∑' k : ℤ, Complex.exp (-π * (t : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using tendsto_finsetProd (Finset.univ : Finset (Fin N))
          (fun i _ => tendsto_shifted_theta ((w i : ℝ) / 2))
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hfactor t ht).symm
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => |lam j|)
    have hlamMin_pos : 0 < lamMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => abs_pos.mpr (hlam_ne j)
    have hdiff_zero : Tendsto (fun t : ℝ => S_full t - S_main t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      let B_fn : ℝ → ℝ := fun t =>
        (4 * t / lamMin) * (2 : ℝ) ^ N *
          ∏ i : Fin N, ((t / 4) ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2))
      have hB_lim : Tendsto B_fn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hth : ∀ i : Fin N,
            Tendsto (fun t : ℝ => (t / 4) ^ (1 / 2 : ℝ) *
              ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          intro i
          have hdiv4 : Tendsto (fun t : ℝ => t / 4) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa using (((continuous_id (X := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).div_const 4)
              (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact div_pos ht (by norm_num))
          have hc : Tendsto
              (fun t : ℝ => (((t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
                ∑' k : ℤ, Complex.exp (-π * ((t / 4 : ℝ) : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2)).re)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
            rw [← Complex.one_re]
            exact (Complex.continuous_re.tendsto 1).comp ((tendsto_shifted_theta ((w i : ℝ) / 2)).comp hdiv4)
          refine hc.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          have ht4 : 0 < t / 4 := div_pos ht (by norm_num)
          have hcast_t : ((t / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((t / 4) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
            simpa using (Complex.ofReal_cpow ht4.le (1 / 2 : ℝ)).symm
          have hcast_sum : (∑' k : ℤ, Complex.exp (-π * ((t / 4 : ℝ) : ℂ) * ((k : ℂ) + ((w i : ℝ) / 2 : ℝ)) ^ 2)) =
              ((∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]; exact tsum_congr fun k => by rw [Complex.ofReal_exp]; congr 1; push_cast; ring
          simp only [hcast_t, hcast_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hprod1 : Tendsto (fun t : ℝ => ∏ i : Fin N, ((t / 4) ^ (1 / 2 : ℝ) *
            ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa using tendsto_finsetProd Finset.univ (fun i _ => hth i)
        have hlin0 : Tendsto (fun t : ℝ => (4 * t / lamMin) * (2 : ℝ) ^ N)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((((continuous_id (X := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).const_mul 4).div_const lamMin |>.mul_const ((2 : ℝ) ^ N)
        simpa only [zero_mul] using hlin0.mul hprod1
      refine squeeze_zero_norm' ?_ hB_lim
      have hev_le : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), t ≤ lamMin :=
        nhdsWithin_le_nhds (Iic_mem_nhds hlamMin_pos)
      filter_upwards [self_mem_nhdsWithin, hev_le] with t (ht : 0 < t) htle
      have ht4 : 0 < t / 4 := div_pos ht (by norm_num)
      have hterm_bd : ∀ k : Fin N → ℤ,
          ‖Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) -
              Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2)‖ ≤
            (4 * t / lamMin) * Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) := by
        intro k
        have hZ_norm : ‖Z_fn t k‖ ≤ (π * t ^ 2 / lamMin) * ∑ i : Fin N, (v_k k i) ^ 2 := by
          dsimp only [Z_fn]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_pow, Complex.norm_real,
            Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg ht.le]
          have hsum_le : ‖∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * (lam j : ℂ)))‖ ≤
              (∑ j : Fin N, (y_k k j) ^ 2) / lamMin := by
            rw [Finset.sum_div]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            have hden : lamMin ≤ ‖(t : ℂ) - I * (lam j : ℂ)‖ :=
              (Finset.inf'_le _ (Finset.mem_univ j)).trans
                (by have him : |((t : ℂ) - I * (lam j : ℂ)).im| = |lam j| := by simp
                    rw [← him]; exact Complex.abs_im_le_norm _)
            exact div_le_div_of_nonneg_left (sq_nonneg _) hlamMin_pos hden
          calc π * t ^ 2 * ‖∑ j : Fin N, ((y_k k j : ℂ) ^ 2 / ((t : ℂ) - I * (lam j : ℂ)))‖
              ≤ π * t ^ 2 * ((∑ j : Fin N, (y_k k j) ^ 2) / lamMin) :=
                mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = (π * t ^ 2 / lamMin) * ∑ i : Fin N, (v_k k i) ^ 2 := by rw [hynorm_r k]; ring
        have hZ_re : (Z_fn t k).re ≤ (1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2 := by
          have hre_exact : (Z_fn t k).re =
              π * t ^ 2 * ∑ j : Fin N, (y_k k j) ^ 2 * (t / (t ^ 2 + (lam j) ^ 2)) := by
            dsimp only [Z_fn]
            have hcoef : (π : ℂ) * (t : ℂ) ^ 2 = ((π * t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
            rw [hcoef, Complex.re_ofReal_mul, Complex.re_sum]; congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            have hnsq : Complex.normSq ((t : ℂ) - I * (lam j : ℂ)) = t ^ 2 + (lam j) ^ 2 := by
              simp [Complex.normSq_apply, sq]
            rw [div_eq_mul_inv, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.inv_re, hnsq]
            simp [div_eq_mul_inv]
          rw [hre_exact, ← hynorm_r k, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          have hlj : t ^ 2 ≤ (lam j) ^ 2 := by
            have hle_abs : t ≤ |lam j| := htle.trans (Finset.inf'_le _ (Finset.mem_univ j))
            nlinarith [sq_abs (lam j), abs_nonneg (lam j), ht.le]
          have hfrac : t ^ 2 / (t ^ 2 + (lam j) ^ 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have hmul : π * t ^ 2 * ((y_k k j) ^ 2 * (t / (t ^ 2 + (lam j) ^ 2))) =
              π * t * (y_k k j) ^ 2 * (t ^ 2 / (t ^ 2 + (lam j) ^ 2)) := by ring
          rw [hmul]
          have hnn : 0 ≤ π * t * (y_k k j) ^ 2 := by positivity
          nlinarith
        have hfac : Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) -
            Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) =
            Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) *
              (Complex.exp (Z_fn t k) - 1) := by rw [Complex.exp_add]; ring
        rw [hfac, norm_mul, Complex.norm_exp]
        have hre_main : (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2).re =
            -π * t * ∑ i : Fin N, (v_k k i) ^ 2 := by
          have : (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) =
              ((-π * t * ∑ i : Fin N, (v_k k i) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hre_main]
        have hsum_nn : 0 ≤ ∑ i : Fin N, (v_k k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hmax_le : max 0 (Z_fn t k).re ≤ (1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2 :=
          max_le (by positivity) hZ_re
        have h1 := mul_le_mul_of_nonneg_left
          ((cexp_sub_one_norm_le (Z_fn t k)).trans
            (mul_le_mul hZ_norm (Real.exp_le_exp.mpr hmax_le) (Real.exp_pos _).le (by positivity)))
          (Real.exp_pos (-π * t * ∑ i : Fin N, (v_k k i) ^ 2)).le
        have hu_ineq : (1 / 4) * π * t * (∑ i : Fin N, (v_k k i) ^ 2) *
            Real.exp (-((1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2)) ≤ 1 := by
          set u := (1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2
          calc u * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
                mul_le_mul_of_nonneg_right (le_trans (by linarith) (Real.add_one_le_exp u)) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        refine h1.trans ?_
        have hcomb : Real.exp (-π * t * ∑ i : Fin N, (v_k k i) ^ 2) *
            ((π * t ^ 2 / lamMin * ∑ i : Fin N, (v_k k i) ^ 2) *
              Real.exp ((1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2)) =
            (4 * t / lamMin) * Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) *
              (((1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2) *
                Real.exp (-((1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2))) := by
          have hexp_eq : Real.exp (-π * t * ∑ i : Fin N, (v_k k i) ^ 2) *
              Real.exp ((1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2) =
              Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) *
                Real.exp (-((1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-π * t * ∑ i : Fin N, (v_k k i) ^ 2) *
                ((π * t ^ 2 / lamMin * ∑ i : Fin N, (v_k k i) ^ 2) *
                  Real.exp ((1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2))
              = (π * t ^ 2 / lamMin * ∑ i : Fin N, (v_k k i) ^ 2) *
                  (Real.exp (-π * t * ∑ i : Fin N, (v_k k i) ^ 2) *
                    Real.exp ((1 / 2) * π * t * ∑ i : Fin N, (v_k k i) ^ 2)) := by ring
            _ = (π * t ^ 2 / lamMin * ∑ i : Fin N, (v_k k i) ^ 2) *
                  (Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) *
                    Real.exp (-((1 / 4) * π * t * ∑ i : Fin N, (v_k k i) ^ 2))) := by rw [hexp_eq]
            _ = _ := by ring
        rw [hcomb]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hu_ineq (by positivity)
      have hsumm_t4 : Summable (fun k : Fin N → ℤ =>
          Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2)) :=
        (summable_prod_fin_int_nonneg (fun i k => Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2))
          (fun _ _ => (Real.exp_pos _).le) (fun i => summable_shifted_exp_neg_sq ht4 ((w i : ℝ) / 2))).congr
          fun k => by rw [← Real.exp_sum, Finset.mul_sum]
      have hsumm_main : Summable (fun k : Fin N → ℤ =>
          Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2)) := by
        refine Summable.of_norm_bounded hsumm_t4 fun k => ?_
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre : (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2).re =
            -π * t * ∑ i : Fin N, (v_k k i) ^ 2 := by
          have : (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) =
              ((-π * t * ∑ i : Fin N, (v_k k i) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.ofReal_re]
        rw [hre]; have hnn : 0 ≤ ∑ i : Fin N, (v_k k i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hpi_t : 0 < π * t := mul_pos pi_pos ht; nlinarith
      have hsumm_diff : Summable (fun k : Fin N → ℤ =>
          ‖Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) -
            Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd (hsumm_t4.mul_left _)
      have hsumm_full : Summable (fun k : Fin N → ℤ =>
          Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k)) := by
        simpa only [sub_add_cancel] using hsumm_diff.of_norm.add hsumm_main
      have hnorm_tpow : ‖(t : ℂ) ^ ((N : ℂ) / 2)‖ = t ^ ((N : ℝ) / 2) := by
        have h1 : (t : ℂ) ^ ((N : ℂ) / 2) = ((t ^ ((N : ℝ) / 2) : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_cpow ht.le ((N : ℝ) / 2)).symm
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
      have htsum_t4_factor : t ^ ((N : ℝ) / 2) * (∑' k : Fin N → ℤ, Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2)) =
          (2 : ℝ) ^ N * ∏ i : Fin N, ((t / 4) ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2)) := by
        have h1 : (∑' k : Fin N → ℤ, (Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) : ℂ)) =
            ∏ i : Fin N, ∑' k : ℤ, (Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2) : ℂ) := by
          have hsumm_i : ∀ i : Fin N, Summable (fun k : ℤ => ‖(Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2) : ℂ)‖) :=
            fun i => (summable_shifted_exp_neg_sq ht4 ((w i : ℝ) / 2)).congr fun k => by
              rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [← tsum_prod_fin_int _ hsumm_i]
          exact tsum_congr fun k => by rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum]
        have h1r : (∑' k : Fin N → ℤ, Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2)) =
            ∏ i : Fin N, ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2) := by
          apply Complex.ofReal_injective; rw [Complex.ofReal_tsum, Complex.ofReal_prod]
          simp_rw [Complex.ofReal_tsum]; exact h1
        rw [h1r, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc]
        congr 1
        have h2 : (2 : ℝ) * (t / 4) ^ (1 / 2 : ℝ) = t ^ (1 / 2 : ℝ) := by
          rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) ^ (1 / 2 : ℝ) = 2 by
              rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
          ring
        calc t ^ ((N : ℝ) / 2) = (t ^ (1 / 2 : ℝ)) ^ N := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
          _ = ((2 : ℝ) * (t / 4) ^ (1 / 2 : ℝ)) ^ N := by rw [h2]
          _ = (2 : ℝ) ^ N * ((t / 4) ^ (1 / 2 : ℝ)) ^ N := mul_pow _ _ _
      dsimp only [S_full, S_main, B_fn]
      rw [← mul_sub, norm_mul, hnorm_tpow, ← hsumm_full.tsum_sub hsumm_main]
      calc t ^ ((N : ℝ) / 2) *
            ‖∑' k : Fin N → ℤ, (Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) -
              Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2))‖
          ≤ t ^ ((N : ℝ) / 2) *
            ∑' k : Fin N → ℤ, ‖Complex.exp (-π * (t : ℂ) * (∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2) + Z_fn t k) -
              Complex.exp (-π * (t : ℂ) * ∑ i : Fin N, ((v_k k i : ℝ) : ℂ) ^ 2)‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsumm_diff) (Real.rpow_nonneg ht.le _)
        _ ≤ t ^ ((N : ℝ) / 2) *
            ∑' k : Fin N → ℤ, (4 * t / lamMin) * Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2) :=
            mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum hterm_bd hsumm_diff (hsumm_t4.mul_left _))
              (Real.rpow_nonneg ht.le _)
        _ = (4 * t / lamMin) * (t ^ ((N : ℝ) / 2) *
            ∑' k : Fin N → ℤ, Real.exp (-π * (t / 4) * ∑ i : Fin N, (v_k k i) ^ 2)) := by
            rw [tsum_mul_left]; ring
        _ = (4 * t / lamMin) * (2 : ℝ) ^ N *
            ∏ i : Fin N, ((t / 4) ^ (1 / 2 : ℝ) * ∑' k : ℤ, Real.exp (-π * (t / 4) * ((k : ℝ) + (w i : ℝ) / 2) ^ 2)) := by
            rw [htsum_t4_factor]; ring
    have hS_full_lim : Tendsto S_full (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hS_main_lim
    have hRHS_lim : Tendsto
        (fun t : ℝ => (t : ℂ) ^ ((N : ℂ) / 2) * (∑' k : Fin N → ℤ, gaussFn (A_fn t) b_w (fun i => (k i : ℝ))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Complex.exp (π * I / 4 * ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)))) := by
      have hprod := ((tendsto_eigenvalue_prefactor hSymm hUnim).mul_const
        (Complex.exp (-π * I / 4 * ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)))).mul hS_full_lim
      have hlim_eq : Complex.exp (π * I / 4 * (latticeSignature Q : ℂ)) *
          Complex.exp (-π * I / 4 * ((w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) * 1 =
          Complex.exp (π * I / 4 * ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) := by
        rw [mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hRHS_eq t ht).symm
    have hexp_eq : Complex.exp (π * I / 4 * ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) = 1 :=
      tendsto_nhds_unique hRHS_lim hLHS_lim
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have hdiv_c : ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ) = ((8 * m : ℤ) : ℂ) := by
      have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero) Complex.I_ne_zero
      apply mul_left_cancel₀ hpiI
      calc (π : ℂ) * I * ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)
          = 4 * (π * I / 4 * ((latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) : ℤ) : ℂ)) := by ring
        _ = 4 * ((m : ℂ) * (2 * π * I)) := by rw [hm]
        _ = (π : ℂ) * I * ((8 * m : ℤ) : ℂ) := by push_cast; ring
    have hdiv_z : latticeSignature Q - w ⬝ᵥ (Q *ᵥ w) = 8 * m := Int.cast_injective hdiv_c
    exact ⟨-m, by linarith⟩

/-- **Even Unimodular Signature Theorem:** Every even unimodular symmetric integer lattice has
signature divisible by `8`. -/
theorem even_unimodular_signature_dvd_eight {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ}
    (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det)
    (hEven : ∀ x : Fin n → ℤ, (2 : ℤ) ∣ x ⬝ᵥ (Q *ᵥ x)) :
    (8 : ℤ) ∣ latticeSignature Q := by
  have h0 : IsCharacteristic Q 0 := fun x => by
    obtain ⟨k, hk⟩ := hEven x
    simp [Matrix.mulVec_zero, dotProduct_zero, hk]
  have hvb := van_der_blij hSymm hUnim h0
  simp only [Matrix.mulVec_zero, dotProduct_zero, zero_sub, dvd_neg] at hvb
  exact hvb

end

end EverythingIsALie.Topology.VanDerBlij
