/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Schur Upper-Triangularization & 4-Regularized Carleman Determinant

Provides the finite-dimensional matrix analysis needed for the non-perturbative all-orders
Schwinger determinant limit at arbitrary coupling `e ∈ ℝ`:

1. **Schur Upper-Triangularization over `ℂ` (`exists_unitary_upperTriangular`,
   `exists_schur_eigs`):**
   Every complex square matrix `T` is unitarily similar to an upper-triangular matrix `R`, yielding
   eigenvalues `lam i` with `det(1 + z • T) = ∏_i (1 + z * lam i)`, `Tr(T^k) = ∑_i (lam i)^k`,
   the Schur inequality `∑_i ‖lam i‖⁴ ≤ ∑_{k, l} ‖(T²) k l‖²`, and the row-sum bound
   `‖lam i‖ ≤ sup_k ∑_l ‖T k l‖`.
2. **4-Regularized Carleman Determinant (`carlemanDet4`, `differentiable_carlemanDet4`,
   `norm_carlemanDet4_le`, `carlemanDet4_eq_exp_tsum`):**
   Proves the global entire growth bound `‖det_4(1 + z T)‖ ≤ exp(24 ‖z‖⁴ ‖T²‖_{HS}²)` for all
   `z ∈ ℂ`, and the exact convergent trace-log series `exp(∑_{n ≥ 4} ((-1)^{n-1}/n) z^n Tr(T^n))`
   on the small disk `‖z‖ * B < 1`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open Filter Topology

noncomputable section

/-! ### 1. Schur Upper-Triangularization & Eigenvalue Identities over `ℂ` -/

private lemma upperTriangular_pow {N : ℕ} {R : Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ i j : Fin N, j < i → R i j = 0) :
    ∀ (k : ℕ), (∀ i j : Fin N, j < i → (R ^ k) i j = 0) ∧
      (∀ i : Fin N, (R ^ k) i i = (R i i) ^ k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp⟩
    simp [ne_of_gt hij]
  | succ k ih =>
    obtain ⟨ih_tri, ih_diag⟩ := ih
    constructor
    · intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ => ?_
      rcases lt_or_ge m i with hmi | him
      · rw [ih_tri i m hmi, zero_mul]
      · rw [hR m j (lt_of_lt_of_le hij him), mul_zero]
    · intro i
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [ih_diag i, pow_succ]
      · intro m _ hmi
        rcases lt_or_gt_of_ne hmi with hlt | hgt
        · rw [ih_tri i m hlt, zero_mul]
        · rw [hR m i hgt, mul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim

/-- **Schur Upper-Triangularization over `ℂ`:**
every `A : Matrix (Fin N) (Fin N) ℂ` is unitarily similar to an upper-triangular matrix `R`. -/
theorem exists_unitary_upperTriangular :
    ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ),
      ∃ U R : Matrix (Fin N) (Fin N) ℂ,
        Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ (∀ i j : Fin N, j < i → R i j = 0) ∧ Uᴴ * A * U = R := by
  intro N
  induction N with
  | zero =>
    intro A
    refine ⟨1, A, by simp, by simp, fun i => i.elim0, by simp⟩
  | succ N ih =>
    intro A
    have hdeg : A.charpoly.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic A).ne_zero,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact_mod_cast Nat.succ_ne_zero N
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A.charpoly hdeg
    have hdet0 : (μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) - A).det = 0 := by
      have h1 : A.charpoly.eval μ = 0 := Polynomial.IsRoot.def.mp hμ
      have h2 : (A.charmatrix.map (Polynomial.evalRingHom μ)).det = A.charpoly.eval μ := by
        exact (RingHom.map_det (Polynomial.evalRingHom μ) A.charmatrix).symm
      have h3 : A.charmatrix.map (Polynomial.evalRingHom μ) = μ • 1 - A := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.charmatrix, Matrix.scalar_apply]
        · simp [Matrix.charmatrix, Matrix.scalar_apply, hij]
      rw [← h3, h2, h1]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hAv : A.mulVec v = μ • v := by
      have h1 : (μ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)).mulVec v - A.mulVec v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact (sub_eq_zero.mp h1).symm
    let vE : EuclideanSpace ℂ (Fin (N + 1)) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := by
      intro h0; apply hv_ne; ext i
      have := congrArg (fun w : EuclideanSpace ℂ (Fin (N + 1)) => w i) h0
      simpa [vE] using this
    have hvE_pos : 0 < ‖vE‖ := norm_pos_iff.mpr hvE_ne
    let u₀ : EuclideanSpace ℂ (Fin (N + 1)) := ((‖vE‖⁻¹ : ℝ) : ℂ) • vE
    have hu₀_norm : ‖u₀‖ = 1 := by
      simp [u₀, norm_smul, inv_mul_cancel₀ hvE_pos.ne']
    have horth : Orthonormal ℂ (({(0 : Fin (N + 1))} : Set (Fin (N + 1))).domRestrict (fun _ => u₀)) := by
      rw [orthonormal_iff_ite]
      intro a b
      have hab : a = b := Subtype.ext (by
        have ha : a.1 = 0 := a.2; have hb : b.1 = 0 := b.2; rw [ha, hb])
      subst hab; simp [inner_self_eq_norm_sq_to_K, hu₀_norm]
    have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin (N + 1))) = Fintype.card (Fin (N + 1)) := by
      simp [finrank_euclideanSpace]
    obtain ⟨b, hb0⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0' : b 0 = u₀ := hb0 0 (Set.mem_singleton 0)
    let U₁ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j => b j i
    have hU₁_unit : U₁ᴴ * U₁ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hin := (orthonormal_iff_ite.mp b.orthonormal) i j
      rw [PiLp.inner_apply] at hin
      have hrew : ∑ k : Fin (N + 1), U₁ᴴ i k * U₁ k j =
          ∑ k : Fin (N + 1), inner ℂ (b i k) (b j k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [U₁, Matrix.conjTranspose_apply, RCLike.inner_apply, mul_comm]
      rw [hrew, hin]
    let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U₁ᴴ * A * U₁
    have hB_col0 : ∀ i : Fin (N + 1), B i 0 = if i = 0 then μ else 0 := by
      intro i
      have hAu₀ : A.mulVec (fun k => b 0 k) = μ • (fun k => b 0 k) := by
        have hfun : (fun k => b 0 k) = ((‖vE‖⁻¹ : ℝ) : ℂ) • v := by
          ext k; simp [hb0', u₀, vE]
        rw [hfun, Matrix.mulVec_smul, hAv, smul_comm]
      have hAU : (A * U₁) = Matrix.of fun r j => (A.mulVec fun k => b j k) r := by
        ext r j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, U₁]
      have hcalc : B i 0 = ∑ k : Fin (N + 1), U₁ᴴ i k * (A.mulVec fun r => b 0 r) k := by
        dsimp only [B]; rw [Matrix.mul_assoc, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => by rw [hAU, Matrix.of_apply]
      rw [hcalc, hAu₀]
      have hpull : ∑ k : Fin (N + 1), U₁ᴴ i k * (μ • fun r => b 0 r) k =
          μ * (U₁ᴴ * U₁) i 0 := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by simp [U₁]; ring
      rw [hpull, hU₁_unit, Matrix.one_apply]
      split_ifs <;> simp
    let B' : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => B i.succ j.succ
    obtain ⟨V, R', hV1, _, hR'tri, hVR'⟩ := ih B'
    let U₂ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases 0 (fun j' => V i' j') j) i
    have hU₂_00 : U₂ 0 0 = 1 := rfl
    have hU₂_0s : ∀ j : Fin N, U₂ 0 j.succ = 0 := fun _ => rfl
    have hU₂_s0 : ∀ i : Fin N, U₂ i.succ 0 = 0 := fun _ => rfl
    have hU₂_ss : ∀ i j : Fin N, U₂ i.succ j.succ = V i j := fun _ _ => rfl
    have hU₂_unit : U₂ᴴ * U₂ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_s0]
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_0s, hU₂_s0, (Fin.succ_ne_zero j').symm]
      · simp [Matrix.conjTranspose_apply, hU₂_00, hU₂_0s, hU₂_s0, Fin.succ_ne_zero i']
      · simp only [Matrix.conjTranspose_apply, hU₂_0s, hU₂_ss, Fin.succ_inj]
        have h := congrFun (congrFun hV1 i') j'
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := U₁ * U₂
    let R : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Uᴴ * A * U
    have hU_unit : Uᴴ * U = 1 := by
      dsimp only [U]; rw [Matrix.conjTranspose_mul]
      calc U₂ᴴ * U₁ᴴ * (U₁ * U₂) = U₂ᴴ * (U₁ᴴ * U₁) * U₂ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU₁_unit, Matrix.mul_one, hU₂_unit]
    have hU_unit' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU_unit
    have hR_eq : R = U₂ᴴ * B * U₂ := by
      dsimp only [R, U, B]; rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have hR_tri : ∀ i j : Fin (N + 1), j < i → R i j = 0 := by
      intro i j hij
      rw [hR_eq, Matrix.mul_apply]
      revert hij
      refine Fin.cases (fun hij => (Fin.not_lt_zero j hij).elim) (fun i' => ?_) i
      refine Fin.cases (fun _ => ?_) (fun j' hij => ?_) j
      · rw [Fin.sum_univ_succ]
        have h2 : ∑ k : Fin N, (U₂ᴴ * B) i'.succ k.succ * U₂ k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hU₂_s0, mul_zero]
        rw [h2, add_zero, hU₂_00, mul_one, Matrix.mul_apply, Fin.sum_univ_succ]
        have h3 : ∑ k : Fin N, U₂ᴴ i'.succ k.succ * B k.succ 0 = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hB_col0 k.succ, if_neg (Fin.succ_ne_zero k), mul_zero]
        rw [h3, add_zero]
        simp [Matrix.conjTranspose_apply, hU₂_0s]
      · have hij' : j' < i' := Fin.succ_lt_succ_iff.mp hij
        rw [Fin.sum_univ_succ, hU₂_0s, mul_zero, zero_add]
        have hmid : ∀ k : Fin N, (U₂ᴴ * B) i'.succ k.succ = (Vᴴ * B') i' k := fun k => by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [Matrix.conjTranspose_apply, hU₂_0s, hU₂_ss, B', Matrix.mul_apply]
        simp_rw [hmid, hU₂_ss]
        have hVR : (Vᴴ * B' * V) i' j' = R' i' j' := congrFun (congrFun hVR' i') j'
        rw [← Matrix.mul_apply, hVR, hR'tri i' j' hij']
    exact ⟨U, R, hU_unit, hU_unit', hR_tri, rfl⟩

private lemma trace_conjTranspose_mul_re {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) :
    ((Matrix.trace (Mᴴ * M)).re : ℝ) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma trace_unitary_conj_hs {N : ℕ} {U X Y : Matrix (Fin N) (Fin N) ℂ}
    (hU2 : U * Uᴴ = 1) (hY : Uᴴ * X * U = Y) :
    Matrix.trace (Yᴴ * Y) = Matrix.trace (Xᴴ * X) := by
  have h1 : Yᴴ * Y = Uᴴ * (Xᴴ * X) * U := by
    rw [← hY, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
  rw [h1, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, hU2, Matrix.one_mul]

/-- **Complete Schur Eigenvalue Package for Any Finite Complex Matrix `T`:**
gives `lam : Fin (Fintype.card ι) → ℂ` satisfying determinant, power-trace, Schur-`L⁴` / `T²`
Hilbert–Schmidt, and row-sum bounds simultaneously. -/
theorem exists_schur_eigs {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    ∃ lam : Fin (Fintype.card ι) → ℂ,
      (∀ z : ℂ, (1 + z • T).det = ∏ i, (1 + z * lam i)) ∧
      (∀ k : ℕ, Matrix.trace (T ^ k) = ∑ i, lam i ^ k) ∧
      (∑ i, ‖lam i‖ ^ 4 ≤ ∑ k : ι, ∑ l : ι, ‖(T ^ 2) k l‖ ^ 2) ∧
      (∀ B : ℝ, (∀ k : ι, ∑ l : ι, ‖T k l‖ ≤ B) → ∀ i, ‖lam i‖ ≤ B) := by
  let e := Fintype.equivFin ι
  let A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := Matrix.reindex e e T
  obtain ⟨U, R, hU1, hU2, hRtri, hUR⟩ := exists_unitary_upperTriangular A
  refine ⟨fun i => R i i, ?_, ?_, ?_, ?_⟩
  · intro z
    have hdet_re : (1 + z • T).det = (1 + z • A).det := by
      have h1 : Matrix.reindex e e (1 + z • T) = 1 + z • A := by
        ext i j; simp [A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [← h1, Matrix.det_reindex_self]
    have hsim : Uᴴ * (1 + z • A) * U = 1 + z • R := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU1, Matrix.mul_smul, Matrix.smul_mul, hUR]
    have hdet_sim : (1 + z • A).det = (1 + z • R).det := by
      have h1 := congrArg Matrix.det hsim
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU1, Matrix.det_one,
        one_mul] at h1
      exact h1
    have htri_z : (1 + z • R).BlockTriangular id := fun i j hij => by
      have hne : i ≠ j := ne_of_gt hij
      simp [hne, hRtri i j hij]
    rw [hdet_re, hdet_sim, Matrix.det_of_isUpperTriangular htri_z]
    exact Finset.prod_congr rfl fun i _ => by simp
  · intro k
    have hpow_re : Matrix.reindex e e (T ^ k) = A ^ k :=
      map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) T k
    have htr_re : Matrix.trace (T ^ k) = Matrix.trace (A ^ k) := by
      rw [← hpow_re]; unfold Matrix.trace
      exact Fintype.sum_equiv e (fun i => (T ^ k) i i)
        (fun j => (Matrix.reindex e e (T ^ k)) j j)
        fun i => by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hpow_sim : ∀ m : ℕ, Uᴴ * (A ^ m) * U = R ^ m := fun m => by
      induction m with
      | zero => simp [hU1]
      | succ m ih =>
        rw [pow_succ, pow_succ, ← ih, ← hUR]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
    have htr_sim : Matrix.trace (A ^ k) = Matrix.trace (R ^ k) := by
      rw [← hpow_sim k, Matrix.trace_mul_cycle, hU2, Matrix.one_mul]
    rw [htr_re, htr_sim]; unfold Matrix.trace
    exact Finset.sum_congr rfl fun i _ => (upperTriangular_pow hRtri k).2 i
  · have hR2 : Uᴴ * (A ^ 2) * U = R ^ 2 := by
      rw [sq, sq, ← hUR]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U, hU2, Matrix.one_mul]
    have hpow_re : Matrix.reindex e e (T ^ 2) = A ^ 2 :=
      map_pow (Matrix.reindexAlgEquiv ℂ ℂ e) T 2
    have hhs_eq : (∑ i, ∑ j, ‖(R ^ 2) i j‖ ^ 2 : ℝ) = ∑ k : ι, ∑ l : ι, ‖(T ^ 2) k l‖ ^ 2 := by
      rw [← trace_conjTranspose_mul_re (R ^ 2), trace_unitary_conj_hs hU2 hR2,
        trace_conjTranspose_mul_re (A ^ 2), ← hpow_re]
      exact (Fintype.sum_equiv e (fun k => ∑ l : ι, ‖(T ^ 2) k l‖ ^ 2)
        (fun i => ∑ j, ‖(Matrix.reindex e e (T ^ 2)) i j‖ ^ 2) fun k =>
          Fintype.sum_equiv e (fun l => ‖(T ^ 2) k l‖ ^ 2)
            (fun j => ‖(Matrix.reindex e e (T ^ 2)) (e k) j‖ ^ 2)
            fun l => by simp [Matrix.reindex_apply, Matrix.submatrix_apply]).symm
    rw [← hhs_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag : (R ^ 2) i i = R i i ^ 2 := (upperTriangular_pow hRtri 2).2 i
    have h4 : ‖R i i‖ ^ 4 = ‖(R ^ 2) i i‖ ^ 2 := by rw [hdiag, norm_pow]; ring
    rw [h4]
    exact Finset.single_le_sum (f := fun j => ‖(R ^ 2) i j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · intro B hB i
    have hdet0 : (R i i • (1 : Matrix ι ι ℂ) - T).det = 0 := by
      have hre : Matrix.reindex e e (R i i • (1 : Matrix ι ι ℂ) - T) = R i i • 1 - A := by
        ext a b; simp [A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      have hsim : Uᴴ * (R i i • 1 - A) * U = R i i • 1 - R := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hU1, hUR]
      have hdet1 : (R i i • (1 : Matrix ι ι ℂ) - T).det = (R i i • 1 - R).det := by
        have hd1 : (R i i • (1 : Matrix ι ι ℂ) - T).det = (R i i • 1 - A).det := by
          rw [← hre, Matrix.det_reindex_self]
        have hd2 := congrArg Matrix.det hsim
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU1, Matrix.det_one,
          one_mul] at hd2
        exact hd1.trans hd2
      have htri : (R i i • 1 - R).BlockTriangular id := fun a b hab => by
        have hne : a ≠ b := ne_of_gt hab
        simp [hne, hRtri a b hab]
      rw [hdet1, Matrix.det_of_isUpperTriangular htri]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hTv : T.mulVec v = R i i • v := by
      have h1 : (R i i • (1 : Matrix ι ι ℂ)).mulVec v - T.mulVec v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact (sub_eq_zero.mp h1).symm
    have hne_univ : (Finset.univ : Finset ι).Nonempty := ⟨e.symm i, Finset.mem_univ _⟩
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : ι => ‖v k‖) hne_univ
    have hvk_pos : 0 < ‖v k₀‖ := by
      by_contra hle; push Not at hle
      apply hv_ne; ext k
      exact norm_eq_zero.mp (le_antisymm ((hk₀ k (Finset.mem_univ k)).trans hle) (norm_nonneg _))
    have hmul : ‖R i i‖ * ‖v k₀‖ ≤ B * ‖v k₀‖ := by
      have h1 : ‖R i i‖ * ‖v k₀‖ = ‖(T.mulVec v) k₀‖ := by
        rw [hTv, Pi.smul_apply, smul_eq_mul, norm_mul]
      rw [h1, Matrix.mulVec, dotProduct]
      calc ‖∑ l : ι, T k₀ l * v l‖
          ≤ ∑ l : ι, ‖T k₀ l * v l‖ := norm_sum_le _ _
        _ ≤ ∑ l : ι, ‖T k₀ l‖ * ‖v k₀‖ := Finset.sum_le_sum fun l _ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hk₀ l (Finset.mem_univ l)) (norm_nonneg _)
        _ = (∑ l : ι, ‖T k₀ l‖) * ‖v k₀‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ B * ‖v k₀‖ := mul_le_mul_of_nonneg_right (hB k₀) hvk_pos.le
    exact le_of_mul_le_mul_right hmul hvk_pos

/-! ### 2. 4-Regularized Carleman Determinant & Entire Growth Bound -/

/-- 4-regularized Carleman determinant
`det_4(1 + z T) = det(1 + z T) exp(-z Tr(T) + (z²/2) Tr(T²) - (z³/3) Tr(T³))`. -/
def carlemanDet4 {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) (T : Matrix ι ι ℂ) : ℂ :=
  (1 + z • T).det *
    Complex.exp (-z * Matrix.trace T + z ^ 2 / 2 * Matrix.trace (T ^ 2) -
      z ^ 3 / 3 * Matrix.trace (T ^ 3))

/-- `z ↦ carlemanDet4 z T` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_carlemanDet4 {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) :
    Differentiable ℂ (fun z : ℂ => carlemanDet4 z T) := by
  obtain ⟨lam, hdet, _, _, _⟩ := exists_schur_eigs T
  have heq : (fun z : ℂ => carlemanDet4 z T) = fun z =>
      (∏ i, (1 + z * lam i)) *
        Complex.exp (-z * Matrix.trace T + z ^ 2 / 2 * Matrix.trace (T ^ 2) -
          z ^ 3 / 3 * Matrix.trace (T ^ 3)) := funext fun z => by
    unfold carlemanDet4; rw [hdet z]
  rw [heq]
  have hprod : Differentiable ℂ (fun z : ℂ => ∏ i, (1 + z * lam i)) := by
    have hfun : (fun z : ℂ => ∏ i : Fin (Fintype.card ι), (1 + z * lam i)) =
        ∏ i : Fin (Fintype.card ι), (fun z : ℂ => 1 + z * lam i) := by
      ext z; simp [Finset.prod_apply]
    rw [hfun]
    exact Differentiable.finsetProd fun i _ =>
      (differentiable_const 1).add (differentiable_id.mul (differentiable_const (lam i)))
  exact hprod.mul (Complex.differentiable_exp.comp (by fun_prop))

/-- Elementary global Carleman inequality:
`‖(1 + w) exp(-w + w²/2 - w³/3)‖ ≤ exp(24 * ‖w‖⁴)` for ALL `w ∈ ℂ`. -/
theorem norm_carleman_factor_le (w : ℂ) :
    ‖(1 + w) * Complex.exp (-w + w ^ 2 / 2 - w ^ 3 / 3)‖ ≤ Real.exp (24 * ‖w‖ ^ 4) := by
  by_cases hw : ‖w‖ ≤ 1 / 2
  · have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
    have hne : 1 + w ≠ 0 := by
      intro h0
      have h1 : ‖(1 : ℂ)‖ = ‖-w‖ := by rw [show (1 : ℂ) = -w by linear_combination h0]
      simp at h1; linarith
    have hlog := Complex.hasSum_taylorSeries_log hw1
    have hshift := (hasSum_nat_add_iff' 4).mpr hlog
    have hhead : ∑ i ∈ Finset.range 4, (-1 : ℂ) ^ (i + 1) * w ^ i / (i : ℂ) =
        w - w ^ 2 / 2 + w ^ 3 / 3 := by
      simp [Finset.sum_range_succ]; ring
    rw [hhead] at hshift
    have hrem_eq : Complex.log (1 + w) + (-w + w ^ 2 / 2 - w ^ 3 / 3) =
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 4 + 1) * w ^ (n + 4) / ((n + 4 : ℕ) : ℂ) := by
      linear_combination hshift.tsum_eq.symm
    have hrem_bd : ‖∑' n : ℕ, (-1 : ℂ) ^ (n + 4 + 1) * w ^ (n + 4) / ((n + 4 : ℕ) : ℂ)‖ ≤
        ‖w‖ ^ 4 := by
      have hgeom : Summable (fun n : ℕ => (‖w‖ ^ 4 / 4) * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
      have hle_n : ∀ n : ℕ, ‖(-1 : ℂ) ^ (n + 4 + 1) * w ^ (n + 4) / ((n + 4 : ℕ) : ℂ)‖ ≤
          (‖w‖ ^ 4 / 4) * (1 / 2 : ℝ) ^ n := fun n => by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast, pow_add, mul_comm (‖w‖ ^ n)]
        have h4 : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ n + 4 by omega)
        have hwn : ‖w‖ ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg _) hw n
        calc ‖w‖ ^ 4 * ‖w‖ ^ n / ((n + 4 : ℕ) : ℝ)
            ≤ ‖w‖ ^ 4 * (1 / 2 : ℝ) ^ n / 4 :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hwn (by positivity))
                (by norm_num) h4
          _ = (‖w‖ ^ 4 / 4) * (1 / 2 : ℝ) ^ n := by ring
      calc ‖∑' n : ℕ, (-1 : ℂ) ^ (n + 4 + 1) * w ^ (n + 4) / ((n + 4 : ℕ) : ℂ)‖
          ≤ ∑' n : ℕ, ‖(-1 : ℂ) ^ (n + 4 + 1) * w ^ (n + 4) / ((n + 4 : ℕ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_n hgeom)
        _ ≤ ∑' n : ℕ, (‖w‖ ^ 4 / 4) * (1 / 2 : ℝ) ^ n :=
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle_n hgeom).tsum_le_tsum hle_n hgeom
        _ = (‖w‖ ^ 4 / 4) * (1 - 1 / 2 : ℝ)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        _ ≤ ‖w‖ ^ 4 := by nlinarith [pow_nonneg (norm_nonneg w) 4]
    rw [← Complex.exp_log hne, ← Complex.exp_add, Complex.norm_exp, hrem_eq]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hrem_bd.trans ?_))
    nlinarith [pow_nonneg (norm_nonneg w) 4]
  · push Not at hw
    have hw_ge : 1 / 2 ≤ ‖w‖ := hw.le
    rw [norm_mul, Complex.norm_exp]
    have h1w : ‖1 + w‖ ≤ Real.exp ‖w‖ := by
      have h := norm_add_le (1 : ℂ) w
      rw [norm_one] at h; linarith [Real.add_one_le_exp ‖w‖]
    have hexp_re : (-w + w ^ 2 / 2 - w ^ 3 / 3).re ≤ ‖w‖ + ‖w‖ ^ 2 / 2 + ‖w‖ ^ 3 / 3 := by
      refine (Complex.re_le_norm _).trans ?_
      calc ‖-w + w ^ 2 / 2 - w ^ 3 / 3‖
          ≤ ‖-w + w ^ 2 / 2‖ + ‖w ^ 3 / 3‖ := norm_sub_le _ _
        _ ≤ (‖-w‖ + ‖w ^ 2 / 2‖) + ‖w ^ 3 / 3‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖w‖ + ‖w‖ ^ 2 / 2 + ‖w‖ ^ 3 / 3 := by simp [norm_pow]
    have hpoly : ‖w‖ + (‖w‖ + ‖w‖ ^ 2 / 2 + ‖w‖ ^ 3 / 3) ≤ 24 * ‖w‖ ^ 4 := by
      have hsq : (1 / 4 : ℝ) ≤ ‖w‖ ^ 2 := by nlinarith
      have hcube : (1 / 8 : ℝ) ≤ ‖w‖ ^ 3 := by nlinarith
      have h1 : ‖w‖ ≤ 8 * ‖w‖ ^ 4 := by nlinarith
      have h2 : ‖w‖ ^ 2 ≤ 4 * ‖w‖ ^ 4 := by nlinarith
      have h3 : ‖w‖ ^ 3 ≤ 2 * ‖w‖ ^ 4 := by nlinarith
      linarith
    calc ‖1 + w‖ * Real.exp (-w + w ^ 2 / 2 - w ^ 3 / 3).re
        ≤ Real.exp ‖w‖ * Real.exp (‖w‖ + ‖w‖ ^ 2 / 2 + ‖w‖ ^ 3 / 3) :=
          mul_le_mul h1w (Real.exp_le_exp.mpr hexp_re) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (‖w‖ + (‖w‖ + ‖w‖ ^ 2 / 2 + ‖w‖ ^ 3 / 3)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (24 * ‖w‖ ^ 4) := Real.exp_le_exp.mpr hpoly

/-- **Global Uniform Entire Growth Bound on `carlemanDet4 z T`:**
`‖det_4(1 + z T)‖ ≤ exp(24 ‖z‖⁴ ∑_{k, l} ‖(T²) k l‖²)` for ALL `z ∈ ℂ`. -/
theorem norm_carlemanDet4_le {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) (T : Matrix ι ι ℂ) :
    ‖carlemanDet4 z T‖ ≤ Real.exp (24 * ‖z‖ ^ 4 * ∑ k : ι, ∑ l : ι, ‖(T ^ 2) k l‖ ^ 2) := by
  obtain ⟨lam, hdet, htr, hschur, _⟩ := exists_schur_eigs T
  have hfac : carlemanDet4 z T =
      ∏ i, ((1 + z * lam i) * Complex.exp (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3)) := by
    unfold carlemanDet4
    rw [hdet z, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    have ht1 := htr 1; simp only [pow_one] at ht1
    rw [ht1, htr 2, htr 3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac, norm_prod]
  calc ∏ i, ‖(1 + z * lam i) * Complex.exp (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3)‖
      ≤ ∏ i, Real.exp (24 * ‖z * lam i‖ ^ 4) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_carleman_factor_le (z * lam i)
    _ = Real.exp (∑ i, 24 * ‖z * lam i‖ ^ 4) := (Real.exp_sum _ _).symm
    _ = Real.exp (24 * ‖z‖ ^ 4 * ∑ i, ‖lam i‖ ^ 4) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, mul_pow]; ring
    _ ≤ Real.exp (24 * ‖z‖ ^ 4 * ∑ k : ι, ∑ l : ι, ‖(T ^ 2) k l‖ ^ 2) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hschur (by positivity))

/-- **Small-Disk Exact Convergent Trace-Log Series for `carlemanDet4 z T`:**
whenever `∀ k, ∑ l, ‖T k l‖ ≤ B` and `‖z‖ * B < 1`,
`carlemanDet4 z T = exp(∑'_{n : ℕ} ((-1)^{n+3} / (n+4)) z^{n+4} Tr(T^{n+4}))`. -/
theorem carlemanDet4_eq_exp_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) {B : ℝ} (hB : ∀ k : ι, ∑ l : ι, ‖T k l‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ * B < 1) :
    carlemanDet4 z T =
      Complex.exp (∑' n : ℕ, ((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) *
        z ^ (n + 4) * Matrix.trace (T ^ (n + 4))) := by
  obtain ⟨lam, hdet, htr, _, hrow⟩ := exists_schur_eigs T
  have hzw : ∀ i, ‖z * lam i‖ < 1 := fun i => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hrow B hB i) (norm_nonneg z)).trans_lt hz
  have h1i : ∀ i, 1 + z * lam i ≠ 0 := fun i h0 => by
    have h1 : ‖(1 : ℂ)‖ = ‖-(z * lam i)‖ := by rw [show (1 : ℂ) = -(z * lam i) by linear_combination h0]
    have h2 : ‖z * lam i‖ < 1 := hzw i
    rw [norm_one, norm_neg] at h1; linarith
  have hterm_i : ∀ i, HasSum
      (fun n : ℕ => ((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) * (z * lam i) ^ (n + 4))
      (Complex.log (1 + z * lam i) + (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3)) := by
    intro i
    have hlog := Complex.hasSum_taylorSeries_log (hzw i)
    have hshift := (hasSum_nat_add_iff' 4).mpr hlog
    have hhead : ∑ k ∈ Finset.range 4, (-1 : ℂ) ^ (k + 1) * (z * lam i) ^ k / (k : ℂ) =
        z * lam i - (z * lam i) ^ 2 / 2 + (z * lam i) ^ 3 / 3 := by
      simp [Finset.sum_range_succ]; ring
    rw [hhead] at hshift
    have hlim_eq : Complex.log (1 + z * lam i) - (z * lam i - (z * lam i) ^ 2 / 2 + (z * lam i) ^ 3 / 3) =
        Complex.log (1 + z * lam i) + (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3) := by ring
    rw [hlim_eq] at hshift
    refine hshift.congr_fun fun n => ?_
    have hsign : (-1 : ℂ) ^ (n + 4 + 1) = (-1 : ℂ) ^ (n + 3) := by
      rw [show n + 4 + 1 = (n + 3) + 2 by omega, pow_add]; norm_num
    rw [hsign]; ring
  have hsum_all : HasSum
      (fun n : ℕ => ((-1 : ℂ) ^ (n + 3) / ((n + 4 : ℕ) : ℂ)) * z ^ (n + 4) * Matrix.trace (T ^ (n + 4)))
      (∑ i, (Complex.log (1 + z * lam i) + (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3))) := by
    have hs := hasSum_sum fun i (_ : i ∈ Finset.univ) => hterm_i i
    refine hs.congr_fun fun n => ?_
    rw [htr (n + 4), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  rw [hsum_all.tsum_eq, Complex.exp_sum]
  have hfac : carlemanDet4 z T =
      ∏ i, ((1 + z * lam i) * Complex.exp (-(z * lam i) + (z * lam i) ^ 2 / 2 - (z * lam i) ^ 3 / 3)) := by
    unfold carlemanDet4
    rw [hdet z, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    have ht1 := htr 1; simp only [pow_one] at ht1
    rw [ht1, htr 2, htr 3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfac]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.exp_add, Complex.exp_log (h1i i)]

end

end SymmetryPhysics.QFT2D.Schwinger2D
