/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU3ConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SUNGeneralWeyl
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# All-Rank Compact `SU(N)` Haar Measure, Maximal-Torus Conjugacy, and Character Density

Establishes the structural prerequisites for the genuine Haar-measure Weyl integration formula on
compact `SU(N)` at every rank (`N ≥ 2`):
1. Existence, bi-invariance, and uniqueness of the normalized Haar probability measure
   `suNHaarMeasure N` on the compact Hausdorff second-countable group `CompactSU N`.
2. Maximal-torus conjugacy: every `U ∈ CompactSU N` is conjugate in `CompactSU N` to
   `suNTorus N θ` for some `θ : Fin (N - 1) → ℝ`.
3. Characteristic-polynomial separation of conjugacy classes:
   `(∃ V : CompactSU N, V * U * V⁻¹ = W) ↔ U.1.charpoly = W.1.charpoly`.
4. Elementary symmetric eigenvalue functions `suNElemSymm N k`, their `star`-conjugation law,
   Stone–Weierstrass uniform approximation by elementary symmetric polynomials, Jacobi–Trudi Schur
   class functions `suNSchurClassFn`, full-group Pieri expansion, and uniform approximation by
   finite `ℂ`-linear combinations of dominant Schur class functions.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators InnerProductSpace ENNReal Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Compact Topology and Bi-Invariant Haar Measure on `CompactSU N` -/

/-- `CompactSU N` is compact for every `N : ℕ`. -/
theorem compactSUN_compactSpace (N : ℕ) : CompactSpace (CompactSU N) := inferInstance
private def suNUnivPositiveCompact (N : ℕ) : PositiveCompacts (CompactSU N) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSU N`. -/
def suNHaarMeasure (N : ℕ) : Measure (CompactSU N) := Measure.haarMeasure (suNUnivPositiveCompact N)
/-- `suNHaarMeasure N` is a genuine Mathlib `Measure.IsHaarMeasure`. -/
instance suNHaarMeasure_isHaarMeasure (N : ℕ) : Measure.IsHaarMeasure (suNHaarMeasure N) := Measure.isHaarMeasure_haarMeasure _
/-- `suNHaarMeasure N` is a probability measure (`suNHaarMeasure N Set.univ = 1`). -/
instance suNHaarMeasure_isProbability (N : ℕ) : IsProbabilityMeasure (suNHaarMeasure N) := ⟨Measure.haarMeasure_self⟩
/-- Uniqueness of the normalized Haar probability measure on `CompactSU N`. -/
theorem suNHaarMeasure_unique (N : ℕ) (μ : Measure (CompactSU N)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = suNHaarMeasure N := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (suNHaarMeasure N)
/-- `suNHaarMeasure N` is right-invariant (unimodularity of the compact group `CompactSU N`). -/
instance suNHaarMeasure_isMulRightInvariant (N : ℕ) : Measure.IsMulRightInvariant (suNHaarMeasure N) := ⟨fun g => by
  let μ' : Measure (CompactSU N) := Measure.map (· * g) (suNHaarMeasure N)
  have hprob : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) (suNHaarMeasure N)) = Measure.map (· * g) (suNHaarMeasure N)
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSU N => h * (x * g)) (suNHaarMeasure N) = _
    rw [show (fun x : CompactSU N => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have hhaar : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact suNHaarMeasure_unique N μ'⟩

/-! ### 2. Unitary Diagonalization and Maximal-Torus Conjugacy in `CompactSU N` -/

private lemma suNTorusDiag_eq (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) : suNTorusDiag N θ i = Complex.exp ((suNAngle N θ i : ℂ) * Complex.I) := by
  change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) = _; simp
private lemma suNTorusDiag_ne_zero (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) : suNTorusDiag N θ i ≠ 0 := by rw [suNTorusDiag_eq]; exact Complex.exp_ne_zero _
private lemma suN_unitary_exists_orthonormal_eigenvectors :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (_hn : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E) (_hT : ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ),
      ∃ (v : Fin n → E) (d : Fin n → ℂ), Orthonormal ℂ v ∧ ∀ i, T (v i) = d i • v i
  | 0, _, _, _, _, _, _, _ => ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | n + 1, E, _, _, _, hn, T, hT => by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T; obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      have hnorm_pos : (0 : ℝ) < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne; let v : E := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
      have hv_norm : ‖v‖ = 1 := by simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]; exact inv_mul_cancel₀ hnorm_pos.ne'
      have hv_ne : v ≠ 0 := fun h => zero_ne_one (by rwa [h, norm_zero] at hv_norm)
      have hv_eig : T v = μ • v := by rw [map_smul, Module.End.mem_eigenspace_iff.mp hv₀_mem, smul_comm]
      have hμ_ne : μ ≠ 0 := fun h0 => by have h1 := hT v v; rw [hv_eig, h0, zero_smul, inner_zero_left, inner_self_eq_norm_sq_to_K, hv_norm] at h1; norm_num at h1
      let K : Submodule ℂ E := (Submodule.span ℂ ({v} : Set E))ᗮ
      have hTK : ∀ w ∈ K, T w ∈ K := fun w hw => by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢; have h1 := hT v w; rw [hv_eig, inner_smul_left, hw] at h1; exact (mul_eq_zero.mp h1).resolve_left (by simp [hμ_ne])
      have hfinK : Module.finrank ℂ K = n := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({v} : Set E)); rw [finrank_span_singleton hv_ne, hn] at hadd; change Module.finrank ℂ (Submodule.span ℂ ({v} : Set E))ᗮ = n; omega
      obtain ⟨w, d', hw_orth, hw_eig⟩ := suN_unitary_exists_orthonormal_eigenvectors n hfinK (T.restrict hTK) (fun x y => hT x.1 y.1)
      exact ⟨Fin.cons v (fun i => (w i : E)), Fin.cons μ d',
        ⟨fun i => Fin.cases hv_norm (fun j => hw_orth.1 j) i, fun i j => Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j' _ => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w j').2) j)
          (fun i' => Fin.cases (fun _ => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w i').2) (fun j' h => hw_orth.2 (fun heq => h (congrArg Fin.succ heq))) j) i⟩,
        fun i => Fin.cases hv_eig (fun j => congrArg Subtype.val (hw_eig j)) i⟩
private lemma suN_norm_eq_one_of_mul_star {z : ℂ} (hz : z * star z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by have hre := congrArg Complex.re hz; rwa [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg z]

/-- Every element `U ∈ CompactSU N` (`N ≥ 2`) is conjugate in `CompactSU N` to a maximal torus element `suNTorus N θ`. -/
theorem suN_exists_conj_torus {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    ∃ (V : CompactSU N) (θ : Fin (N - 1) → ℝ), V * U * V⁻¹ = suNTorus N θ := by
  have hiso : ∀ x y : EuclideanSpace ℂ (Fin N), ⟪Matrix.toEuclideanLin U.1 x, Matrix.toEuclideanLin U.1 y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
    rw [dotProduct_comm (U.1 *ᵥ y.ofLp), dotProduct_comm y.ofLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, show U.1ᴴ * U.1 = 1 from U.2.1.1, Matrix.vecMul_one]
  obtain ⟨v, d, hv_orth, hv_eig⟩ := suN_unitary_exists_orthonormal_eigenvectors N (by simp [finrank_euclideanSpace]) (Matrix.toEuclideanLin U.1) hiso
  let W : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => (v j).ofLp i
  have hWHW : Wᴴ * W = 1 := by
    ext j k; rw [show (Wᴴ * W) j k = ⟪v j, v k⟫_ℂ by simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    by_cases hjk : j = k
    · subst hjk; rw [Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K, hv_orth.1 j]; norm_num
    · rw [Matrix.one_apply_ne hjk]; exact hv_orth.2 hjk
  have hWWH : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hWHW)
  have hdiag : Wᴴ * U.1 * W = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, show U.1 * W = W * Matrix.diagonal d by ext i j; rw [Matrix.mul_diagonal]; simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm, Matrix.toLpLin_apply] using congrArg (fun z : EuclideanSpace ℂ (Fin N) => z.ofLp i) (hv_eig j), ← Matrix.mul_assoc, hWHW, Matrix.one_mul]
  have hdetW_norm : ‖W.det‖ = 1 := suN_norm_eq_one_of_mul_star <| by rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hWWH, Matrix.det_one]
  let α : ℂ := Complex.exp (-((Complex.arg W.det / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hα_mul : α * star α = 1 := by rw [show star α = Complex.exp (((Complex.arg W.det / (N : ℝ) : ℝ) : ℂ) * Complex.I) by rw [Complex.star_def, ← Complex.exp_conj]; simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg], ← Complex.exp_add]; simp
  have hα_pow : α ^ N * W.det = 1 := by
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show W.det = Complex.exp ((Complex.arg W.det : ℂ) * Complex.I) by simpa [hdetW_norm] using (Complex.norm_mul_exp_arg_mul_I W.det).symm, ← Complex.exp_nat_mul, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; field_simp [hN0]; ring
  let P_su : CompactSU N := ⟨α • W, by rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; exact ⟨by simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star α) α, hα_mul, one_smul]; exact hWWH, by rw [Matrix.det_smul, Fintype.card_fin]; exact hα_pow⟩⟩
  let V : CompactSU N := P_su⁻¹; let D : CompactSU N := V * U * V⁻¹
  have hV_conj : D.1 = Matrix.diagonal d := by
    change V.1 * U.1 * V⁻¹.1 = Matrix.diagonal d
    rw [show V.1 = star α • Wᴴ by change star P_su.1 = _; simp [P_su, star_smul, Matrix.star_eq_conjTranspose], show V⁻¹.1 = α • W by simp [V, P_su], Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hα_mul, one_smul, hdiag]
  have hD_prod : ∏ i : Fin N, d i = 1 := by have hdetD : D.1.det = 1 := D.2.2; rwa [hV_conj, Matrix.det_diagonal] at hdetD
  have hd_norm : ∀ i : Fin N, ‖d i‖ = 1 := fun i => suN_norm_eq_one_of_mul_star <| by have hDunit := congrFun (congrFun D.2.1.2 i) i; rw [hV_conj] at hDunit; simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal] using hDunit
  let θ : Fin (N - 1) → ℝ := fun j => Complex.arg (d ⟨j.1, by omega⟩); let iL : Fin N := ⟨N - 1, by omega⟩
  have hdi_lt : ∀ i : Fin N, i.1 < N - 1 → suNTorusDiag N θ i = d i := fun i hi => by rw [suNTorusDiag_eq]; simpa [suNAngle, hi, θ, hd_norm i] using Complex.norm_mul_exp_arg_mul_I (d i)
  have hdi_last : suNTorusDiag N θ iL = d iL := by
    have hprod_ne : ∏ i ∈ Finset.univ.erase iL, d i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 => by have := hd_norm i; rw [h0, norm_zero] at this; exact zero_ne_one this
    have h1 := suNTorusDiag_prod N θ
    rw [← Finset.mul_prod_erase Finset.univ (suNTorusDiag N θ) (Finset.mem_univ iL), Finset.prod_congr rfl fun i hi => hdi_lt i (by have : i.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega)] at h1
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ iL)] at hD_prod; exact mul_right_cancel₀ hprod_ne (h1.trans hD_prod.symm)
  refine ⟨V, θ, Subtype.ext ?_⟩; change D.1 = Matrix.diagonal (suNTorusDiag N θ); rw [hV_conj]; congr 1; funext i
  exact if hi : i.1 < N - 1 then (hdi_lt i hi).symm else by rw [show i = iL from Fin.ext (by dsimp [iL]; omega)]; exact hdi_last.symm

/-! ### 3. Characteristic-Polynomial Separation of Conjugacy Classes in `CompactSU N` -/

private lemma compactSUN_charpoly_conj (N : ℕ) (V U : CompactSU N) : (V * U * V⁻¹).1.charpoly = U.1.charpoly := by
  change (V.1 * U.1 * V⁻¹.1).charpoly = U.1.charpoly; rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
private lemma exists_perm_of_prod_X_sub_C_eq :
    ∀ {n : ℕ} (x y : Fin n → ℂ), (∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))) = (∏ i : Fin n, (Polynomial.X - Polynomial.C (y i))) → ∃ σ : Equiv.Perm (Fin n), ∀ i, y i = x (σ i)
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | n + 1, x, y, h => by
      have heval := congrArg (Polynomial.eval (y 0)) h; simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
      rw [show (∏ i : Fin (n + 1), (y 0 - y i)) = 0 from Finset.prod_eq_zero (Finset.mem_univ 0) (sub_self (y 0)), Finset.prod_eq_zero_iff] at heval
      obtain ⟨j, _, hj⟩ := heval; have hy0 : y 0 = x j := sub_eq_zero.mp hj; let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j
      have hτ0 : x (τ 0) = y 0 := by simp [τ, hy0]
      have hreidx : (∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (x (τ i)))) = ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (y i)) := by rw [Equiv.prod_comp τ (fun i => Polynomial.X - Polynomial.C (x i))]; exact h
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hτ0] at hreidx
      obtain ⟨σ', hσ'⟩ := exists_perm_of_prod_X_sub_C_eq (fun i : Fin n => x (τ i.succ)) (fun i => y i.succ) (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (y 0)) hreidx)
      let lift : Equiv.Perm (Fin (n + 1)) := ⟨Fin.cases 0 (fun i => (σ' i).succ), Fin.cases 0 (fun i => (σ'.symm i).succ), fun i => Fin.cases rfl (fun k => by simp) i, fun i => Fin.cases rfl (fun k => by simp) i⟩
      exact ⟨lift.trans τ, fun i => Fin.cases (by simp [lift, hτ0]) (fun k => by simpa [lift] using hσ' k) i⟩
private lemma permMat_conj_diag {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Fin N → ℂ) :
    ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id) * Matrix.diagonal x * star ((1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id) = Matrix.diagonal (x ∘ σ) := by
  ext i k; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.star_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.diagonal_apply, Function.comp_apply]
  have hterm (j : Fin N) : ((if σ i = j then (1 : ℂ) else 0) * x j) * star (if σ k = j then (1 : ℂ) else 0) = if j = σ i then (if i = k then x (σ i) else 0) else 0 :=
    if hji : j = σ i then by subst hji; exact if hik : i = k then by subst hik; simp else by simp [show σ k ≠ σ i from fun h => hik (σ.injective h).symm, hik]
    else by simp [Ne.symm hji, hji]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private lemma sign_diag_unit {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (if i.1 = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) * star (if i.1 = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) = 1 :=
  if h : i.1 = 0 then by simp only [h, ↓reduceIte]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs] else by simp [h]
private def suNPermMat (N : ℕ) (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N)) : CompactSU N :=
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ); let d₀ : Fin N → ℂ := fun i => if i.1 = 0 then s else 1
  let P : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id
  ⟨Matrix.diagonal d₀ * P, by
    have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
    have hP_unit : P * star P = 1 := by simpa [P, Matrix.diagonal_one, Function.comp_def] using permMat_conj_diag σ (fun _ => 1)
    have hD_unit : Matrix.diagonal d₀ * star (Matrix.diagonal d₀) = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; ext i j
      exact if hij : i = j then by subst hij; have hu := sign_diag_unit σ i; change d₀ i * star (d₀ i) = 1 at hu; simpa [Matrix.diagonal] using hu else by simp [Matrix.diagonal, hij]
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨by calc Matrix.diagonal d₀ * P * star (Matrix.diagonal d₀ * P) = Matrix.diagonal d₀ * (P * star P) * star (Matrix.diagonal d₀) := by simp only [star_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hP_unit, Matrix.mul_one, hD_unit], ?_⟩
    rw [Matrix.det_mul, Matrix.det_diagonal, show P.det = s from by rw [Matrix.det_permute, Matrix.det_one, mul_one],
      show ∏ i : Fin N, d₀ i = s by rw [Finset.prod_eq_single (⟨0, by omega⟩ : Fin N) (fun i _ hi => by simp [d₀, show i.1 ≠ 0 from fun h => hi (Fin.ext h)]) (fun h => (h (Finset.mem_univ _)).elim)]; simp [d₀], hs_sq]⟩

/-- **Characteristic-polynomial separation of conjugacy classes in `CompactSU N` (`N ≥ 2`):** two elements `U, W ∈ CompactSU N` are conjugate in `CompactSU N` iff `U.1.charpoly = W.1.charpoly`. -/
theorem suN_conj_iff_charpoly_eq {N : ℕ} (hN : 2 ≤ N) (U W : CompactSU N) :
    (∃ V : CompactSU N, V * U * V⁻¹ = W) ↔ U.1.charpoly = W.1.charpoly := by
  refine ⟨by rintro ⟨V, rfl⟩; exact (compactSUN_charpoly_conj N V U).symm, fun hcp => ?_⟩
  obtain ⟨V₁, θ, hV₁⟩ := suN_exists_conj_torus hN U; obtain ⟨V₂, φ, hV₂⟩ := suN_exists_conj_torus hN W
  have hT_cp : (suNTorus N θ).1.charpoly = (suNTorus N φ).1.charpoly := by rw [← hV₁, ← hV₂, compactSUN_charpoly_conj, compactSUN_charpoly_conj, hcp]
  change (Matrix.diagonal (suNTorusDiag N θ)).charpoly = (Matrix.diagonal (suNTorusDiag N φ)).charpoly at hT_cp; rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal] at hT_cp
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq (suNTorusDiag N θ) (suNTorusDiag N φ) hT_cp; let P := suNPermMat N (by omega) σ
  have hP : P * suNTorus N θ * P⁻¹ = suNTorus N φ := Subtype.ext <| by
    let d₀ : Fin N → ℂ := fun i => if i.1 = 0 then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1; let Q : Matrix (Fin N) (Fin N) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ).submatrix σ id
    change (Matrix.diagonal d₀ * Q) * Matrix.diagonal (suNTorusDiag N θ) * star (Matrix.diagonal d₀ * Q) = Matrix.diagonal (suNTorusDiag N φ)
    rw [star_mul, show Matrix.diagonal d₀ * Q * Matrix.diagonal (suNTorusDiag N θ) * (star Q * star (Matrix.diagonal d₀)) = Matrix.diagonal d₀ * (Q * Matrix.diagonal (suNTorusDiag N θ) * star Q) * star (Matrix.diagonal d₀) by simp only [Matrix.mul_assoc],
      permMat_conj_diag σ _, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; dsimp [Pi.star_def, Function.comp_apply]; have hu := sign_diag_unit σ i; change d₀ i * star (d₀ i) = 1 at hu; rw [mul_comm (d₀ i), mul_assoc, ← Complex.star_def, hu, mul_one, ← hσ i]
  exact ⟨V₂⁻¹ * P * V₁, by calc (V₂⁻¹ * P * V₁) * U * (V₂⁻¹ * P * V₁)⁻¹ = V₂⁻¹ * (P * (V₁ * U * V₁⁻¹) * P⁻¹) * V₂ := by group
    _ = V₂⁻¹ * (V₂ * W * V₂⁻¹) * V₂ := by rw [hV₁, hP, hV₂]
    _ = W := by group⟩

/-! ### 4. Elementary Symmetric Eigenvalue Functions and Stone–Weierstrass Density -/

/-- The `k`-th nontrivial elementary symmetric eigenvalue function `e_{k+1}` on `CompactSU N`. -/
def suNElemSymm (N : ℕ) (k : Fin (N - 1)) (U : CompactSU N) : ℂ := (-1 : ℂ) ^ (k.1 + 1) * U.1.charpoly.coeff (N - 1 - k.1)
/-- Extended elementary symmetric eigenvalue function `e_r(U)` for all `r : ℕ`. -/
def suNElemSymmNat (N : ℕ) (U : CompactSU N) (r : ℕ) : ℂ := if r ≤ N then (-1 : ℂ) ^ r * U.1.charpoly.coeff (N - r) else 0
theorem suNElemSymm_conj (N : ℕ) (k : Fin (N - 1)) (V U : CompactSU N) : suNElemSymm N k (V * U * V⁻¹) = suNElemSymm N k U := by simp only [suNElemSymm, compactSUN_charpoly_conj]
private lemma suNElemSymmNat_conj (N : ℕ) (V U : CompactSU N) (r : ℕ) : suNElemSymmNat N (V * U * V⁻¹) r = suNElemSymmNat N U r := by simp only [suNElemSymmNat, compactSUN_charpoly_conj]
private lemma continuous_charpoly_coeff (N : ℕ) (d : ℕ) : Continuous (fun U : CompactSU N => U.1.charpoly.coeff d) := by
  have hcentry (i j : Fin N) : Continuous (fun U : CompactSU N => U.1 i j) := ((continuous_apply j).comp (continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i)).comp continuous_subtype_val
  have hprod_cont : ∀ (S : Finset (Fin N)) (f : Fin N → CompactSU N → Polynomial ℂ), (∀ i ∈ S, ∀ m, Continuous (fun U => (f i U).coeff m)) → ∀ m, Continuous (fun U => (∏ i ∈ S, f i U).coeff m) := fun S => by
    refine Finset.induction_on S (fun _ _ m => by simpa using continuous_const) fun a s ha ih f hf m => ?_
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]; exact continuous_finsetSum _ fun p _ => (hf a (Finset.mem_insert_self a s) p.1).mul (ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2)
  have hmat (i j : Fin N) (m : ℕ) : Continuous (fun U : CompactSU N => (Matrix.charmatrix U.1 i j).coeff m) := by
    rw [show (fun U : CompactSU N => (Matrix.charmatrix U.1 i j).coeff m) = fun U => (if i = j then (Polynomial.X : Polynomial ℂ).coeff m else 0) - if m = 0 then U.1 i j else 0 from
      funext fun U => if hij : i = j then by subst hij; cases m <;> simp [Matrix.charmatrix_apply_eq] else by cases m <;> simp [hij]]
    exact continuous_const.sub (if hm : m = 0 then by simpa [hm] using hcentry i j else by simpa [hm] using (continuous_const : Continuous fun _ : CompactSU N => (0 : ℂ)))
  rw [show (fun U : CompactSU N => U.1.charpoly.coeff d) = fun U => ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin N, Matrix.charmatrix U.1 (σ i) i).coeff d from
    funext fun U => by rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]; exact Finset.sum_congr rfl fun σ _ => by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hprod_cont Finset.univ (fun i U => Matrix.charmatrix U.1 (σ i) i) (fun i _ m => hmat (σ i) i m) d)
theorem continuous_suNElemSymm (N : ℕ) (k : Fin (N - 1)) : Continuous (suNElemSymm N k) := continuous_const.mul (continuous_charpoly_coeff N (N - 1 - k.1))
private lemma continuous_suNElemSymmNat (N : ℕ) (r : ℕ) : Continuous (fun U : CompactSU N => suNElemSymmNat N U r) :=
  if hr : r ≤ N then by simp only [suNElemSymmNat, hr, ↓reduceIte]; exact continuous_const.mul (continuous_charpoly_coeff N (N - r))
  else by simp only [suNElemSymmNat, hr, ↓reduceIte]; exact continuous_const
private def finsetElemSymm {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) (r : ℕ) : ℂ := ∑ I ∈ S.powersetCard r, ∏ i ∈ I, x i
private lemma finsetElemSymm_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (x : α → ℂ) (r : ℕ) :
    finsetElemSymm (insert a s) x (r + 1) = finsetElemSymm s x (r + 1) + x a * finsetElemSymm s x r := by
  unfold finsetElemSymm; rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1; rw [Finset.sum_image (fun I hI J hJ h => by
      have haI : a ∉ I := fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h'); have haJ : a ∉ J := fun h' => ha ((Finset.mem_powersetCard.mp hJ).1 h')
      simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using congrArg (fun T => T.erase a) h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun I hI => Finset.prod_insert fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h')
  · rw [Finset.disjoint_left]; intro T hT1 hT2; obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hT2; exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a I))
private lemma prod_X_sub_C_coeff {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    ∀ r ≤ S.card, (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).coeff (S.card - r) = (-1 : ℂ) ^ r * finsetElemSymm S x r := by
  refine Finset.induction_on S (fun r hr => by have hr0 : r = 0 := (by simpa using hr); subst hr0; simp [finsetElemSymm]) fun a s ha ih r hr => ?_
  have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree ≤ s.card := (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)
  rw [Finset.card_insert_of_notMem ha] at hr ⊢; rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases r with
  | zero =>
      have hc0 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Nat.sub_zero, Polynomial.coeff_X_mul, hc0, mul_zero, sub_zero, show s.card = s.card - 0 by rfl, ih 0 (Nat.zero_le _)]; simp [finsetElemSymm]
  | succ r =>
      by_cases hlast : r = s.card
      · subst hlast; have h0 : finsetElemSymm s x (s.card + 1) = 0 := by simp [finsetElemSymm, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)]
        rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub, show (0 : ℕ) = s.card - s.card by omega, ih s.card le_rfl, finsetElemSymm_insert ha, h0, zero_add, pow_succ]; ring
      · rw [show s.card + 1 - (r + 1) = (s.card - (r + 1)) + 1 by omega, Polynomial.coeff_X_mul, ih (r + 1) (by omega), show (s.card - (r + 1)) + 1 = s.card - r by omega, ih r (by omega), finsetElemSymm_insert ha, pow_succ]; ring
private lemma suNElemSymmNat_torus (N : ℕ) (θ : Fin (N - 1) → ℝ) (r : ℕ) : suNElemSymmNat N (suNTorus N θ) r = finsetElemSymm Finset.univ (suNTorusDiag N θ) r := by
  unfold suNElemSymmNat; by_cases hr : r ≤ N
  · rw [if_pos hr]; change (-1 : ℂ) ^ r * (Matrix.diagonal (suNTorusDiag N θ)).charpoly.coeff (N - r) = _; rw [Matrix.charpoly_diagonal]
    have hcoeff := prod_X_sub_C_coeff (Finset.univ : Finset (Fin N)) (suNTorusDiag N θ) r (by simpa using hr); simp only [Finset.card_univ, Fintype.card_fin] at hcoeff; rw [hcoeff, ← mul_assoc, ← mul_pow]; norm_num
  · rw [if_neg hr]; symm; simp [finsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Finset.univ : Finset (Fin N)).card < r by simp; omega)]
private lemma suNElemSymm_eq_nat (N : ℕ) (k : Fin (N - 1)) (U : CompactSU N) : suNElemSymm N k U = suNElemSymmNat N U (k.1 + 1) := by
  simp only [suNElemSymm, suNElemSymmNat, show k.1 + 1 ≤ N by omega, ↓reduceIte, show N - (k.1 + 1) = N - 1 - k.1 by omega]

/-- On `CompactSU N` (`N ≥ 2`), complex conjugation reverses the elementary symmetric functions: `star (e_{k+1}(U)) = e_{N - 1 - k}(U)`. -/
theorem suNElemSymm_star {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) (U : CompactSU N) :
    star (suNElemSymm N k U) = suNElemSymm N ⟨N - 2 - k.1, by omega⟩ U := by
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U
  rw [← suNElemSymm_conj N k V U, ← suNElemSymm_conj N ⟨N - 2 - k.1, by omega⟩ V U, hV, suNElemSymm_eq_nat, suNElemSymm_eq_nat, suNElemSymmNat_torus, suNElemSymmNat_torus]
  let x := suNTorusDiag N θ
  have hx_star (i : Fin N) : star (x i) = (x i)⁻¹ :=
    mul_left_cancel₀ (suNTorusDiag_ne_zero N θ i) ((by simp only [x, suNTorusDiag_eq, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_I] : x i * star (x i) = 1).trans (mul_inv_cancel₀ (suNTorusDiag_ne_zero N θ i)).symm)
  have hprod_compl (I : Finset (Fin N)) : ∏ i ∈ I, star (x i) = ∏ i ∈ Iᶜ, x i := by
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => suNTorusDiag_ne_zero N θ i)
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => by rw [hx_star, mul_inv_cancel₀ (suNTorusDiag_ne_zero N θ i)]), Finset.prod_mul_prod_compl, suNTorusDiag_prod]
  unfold finsetElemSymm; rw [star_sum]
  refine Finset.sum_bij (fun I _ => Iᶜ) ?_ (fun _ _ _ _ h => compl_injective h) ?_ (fun I _ => by rw [star_prod]; exact hprod_compl I)
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hI.2]; dsimp; omega⟩
  · intro J hJ; refine ⟨Jᶜ, ?_, compl_compl J⟩; rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hJ.2]; dsimp; omega⟩

/-- The tuple `(suNElemSymm N k U)_{k : Fin (N - 1)}` uniquely determines `U.1.charpoly`. -/
theorem suNElemSymm_eq_iff_charpoly_eq {N : ℕ} (hN : 2 ≤ N) (U W : CompactSU N) :
    (∀ k : Fin (N - 1), suNElemSymm N k U = suNElemSymm N k W) ↔ U.1.charpoly = W.1.charpoly := by
  refine ⟨fun h => ?_, fun h k => by simp [suNElemSymm, h]⟩; ext m; by_cases hmN : N < m
  · have hdeg (X : CompactSU N) : X.1.charpoly.natDegree = N := by simp [Matrix.charpoly_natDegree_eq_dim]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmN), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmN)]
  · by_cases hmEq : m = N
    · rw [hmEq]; have hlead (X : CompactSU N) : X.1.charpoly.coeff N = 1 := by have hm := (Matrix.charpoly_monic X.1).leadingCoeff; rwa [Polynomial.leadingCoeff, show X.1.charpoly.natDegree = N by simp [Matrix.charpoly_natDegree_eq_dim]] at hm
      rw [hlead U, hlead W]
    · by_cases hm0 : m = 0
      · rw [hm0]; have hc0 (X : CompactSU N) : X.1.charpoly.coeff 0 = (-1 : ℂ) ^ N := by
          obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN X; have hN0 := suNElemSymmNat_torus N θ N; rw [← hV, suNElemSymmNat_conj] at hN0
          have hps : Finset.powersetCard N (Finset.univ : Finset (Fin N)) = {Finset.univ} := by simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin N))
          rw [show finsetElemSymm Finset.univ (suNTorusDiag N θ) N = 1 by unfold finsetElemSymm; rw [hps, Finset.sum_singleton]; exact suNTorusDiag_prod N θ] at hN0
          simp only [suNElemSymmNat, le_refl, ↓reduceIte, Nat.sub_self] at hN0
          have hsign : (-1 : ℂ) ^ N * ((-1 : ℂ) ^ N * X.1.charpoly.coeff 0) = (-1 : ℂ) ^ N := by rw [hN0, mul_one]
          rw [← mul_assoc, ← mul_pow] at hsign; simpa using hsign
        rw [hc0 U, hc0 W]
      · let k : Fin (N - 1) := ⟨N - 1 - m, by omega⟩; have hk := h k; simp only [suNElemSymm, show N - 1 - k.1 = m from by dsimp [k]; omega] at hk
        exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hk

private def suNElemMap (N : ℕ) (U : CompactSU N) : Fin (N - 1) → ℂ := fun k => suNElemSymm N k U
private abbrev suNElemRange (N : ℕ) : Set (Fin (N - 1) → ℂ) := Set.range (suNElemMap N)
private lemma continuous_suNElemMap (N : ℕ) : Continuous (suNElemMap N) := continuous_pi (continuous_suNElemSymm N)
private instance compactSpace_suNElemRange (N : ℕ) : CompactSpace (suNElemRange N) := isCompact_iff_compactSpace.mp (isCompact_range (continuous_suNElemMap N))
private def elemCoord (N : ℕ) (k : Fin (N - 1)) : C(suNElemRange N, ℂ) := ⟨fun z => z.1 k, (continuous_apply k).comp continuous_subtype_val⟩
private def elemMonomial (N : ℕ) (α : Fin (N - 1) → ℕ) : C(suNElemRange N, ℂ) := ∏ k : Fin (N - 1), elemCoord N k ^ α k
private abbrev elemPolySubmodule (N : ℕ) : Submodule ℂ C(suNElemRange N, ℂ) := Submodule.span ℂ (Set.range (elemMonomial N))
private def elemPolyStarSubalgebra {N : ℕ} (hN : 2 ≤ N) : StarSubalgebra ℂ C(suNElemRange N, ℂ) where
  carrier := elemPolySubmodule N
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ => x * y ∈ elemPolySubmodule N) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨α, rfl⟩; refine Submodule.span_induction (p := fun y _ => elemMonomial N α * y ∈ elemPolySubmodule N) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨β, rfl⟩; rw [show elemMonomial N α * elemMonomial N β = elemMonomial N (α + β) by ext z; simp only [elemMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]]
    exact Submodule.subset_span ⟨α + β, rfl⟩
  one_mem' := by rw [show (1 : C(suNElemRange N, ℂ)) = elemMonomial N 0 by ext z; simp [elemMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(suNElemRange N, ℂ)) c = c • elemMonomial N 0 by ext z; simp [elemMonomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := by
    refine Submodule.span_induction (p := fun x _ => star x ∈ elemPolySubmodule N) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
    rintro _ ⟨α, rfl⟩; rw [show star (elemMonomial N α) = elemMonomial N (α ∘ Fin.rev) by
      ext ⟨z, U, rfl⟩; simp only [elemMonomial, elemCoord, ContinuousMap.star_apply, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, star_prod, star_pow, Function.comp_apply]
      have hst (k : Fin (N - 1)) : star (suNElemMap N U k) = suNElemMap N U (Fin.rev k) := by rw [← show (⟨N - 2 - k.1, by omega⟩ : Fin (N - 1)) = Fin.rev k from Fin.ext (by simp [Fin.val_rev]; omega)]; exact suNElemSymm_star hN k U
      simp_rw [hst]; exact Fintype.prod_equiv Fin.revPerm _ _ fun k => by simp]
    exact Submodule.subset_span ⟨α ∘ Fin.rev, rfl⟩

/-- **Stone–Weierstrass Uniform Approximation by Elementary Symmetric Eigenvalue Polynomials:**
every continuous class function on `CompactSU N` (`N ≥ 2`) is uniformly approximated within any `ε > 0` by a polynomial in `suNElemSymm N 0, …, suNElemSymm N (N - 2)`. -/
theorem suN_class_function_uniform_approx_by_elemSymm {N : ℕ} (hN : 2 ≤ N)
    (f : CompactSU N → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin (N - 1) → ℕ)) (c : (Fin (N - 1) → ℕ) → ℂ),
      ∀ U : CompactSU N, ‖f U - ∑ α ∈ S, c α * ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)‖ < ε := by
  let π : CompactSU N → suNElemRange N := fun U => ⟨suNElemMap N U, ⟨U, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_suNElemMap N).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : suNElemRange N → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ U : CompactSU N, fbar (π U) = f U := fun U => by
    obtain ⟨V, hV⟩ := (suN_conj_iff_charpoly_eq hN U (π U).2.choose).mpr ((suNElemSymm_eq_iff_charpoly_eq hN U (π U).2.choose).mp fun k => (congrFun (π U).2.choose_spec k).symm)
    change f (π U).2.choose = f U; rw [← hV, hclass]
  let F : C(suNElemRange N, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have hsep : (elemPolyStarSubalgebra hN).SeparatesPoints := fun x y hxy => by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (fun h => hxy (Subtype.ext h)); refine ⟨elemCoord N k, ⟨elemCoord N k, ?_, rfl⟩, hk⟩; show elemCoord N k ∈ elemPolySubmodule N
    rw [show elemCoord N k = elemMonomial N (Pi.single k 1) by ext z; simp only [elemMonomial, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply]; rw [Finset.prod_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne hjk]) (fun h => (h (Finset.mem_univ _)).elim)]; simp]
    exact Submodule.subset_span ⟨Pi.single k 1, rfl⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (elemPolyStarSubalgebra hN) hsep
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (show F ∈ closure (elemPolyStarSubalgebra hN : Set C(suNElemRange N, ℂ)) from show F ∈ (elemPolyStarSubalgebra hN).topologicalClosure from htop.symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show g ∈ elemPolySubmodule N from hg_mem); refine ⟨c.support, fun α => c α, fun U => ?_⟩
  rw [show (∑ α ∈ c.support, c α * ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) = g (π U) by
      simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, elemMonomial, elemCoord, suNElemMap, π] using congrArg (fun φ : C(suNElemRange N, ℂ) => φ (π U)) hc, ← hfbar_comp U]
  exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - g) (π U)) (by rwa [← dist_eq_norm])

/-! ### 5. Jacobi–Trudi Schur Class Functions, Pieri Expansion, and Schur Density -/

/-- Complete homogeneous symmetric eigenvalue functions `h_r(U)` on `CompactSU N`. -/
def suNCompleteHomog (N : ℕ) (U : CompactSU N) : ℕ → ℂ
  | 0 => 1
  | r + 1 => ∑ k : Fin (r + 1), (-1 : ℂ) ^ k.1 * suNElemSymmNat N U (k.1 + 1) * suNCompleteHomog N U (r - k.1)
private def suNCompleteHomogInt (N : ℕ) (U : CompactSU N) (m : ℤ) : ℂ := if 0 ≤ m then suNCompleteHomog N U m.toNat else 0
private lemma suNCompleteHomog_conj (N : ℕ) (V U : CompactSU N) : ∀ r : ℕ, suNCompleteHomog N (V * U * V⁻¹) r = suNCompleteHomog N U r
  | 0 => by simp [suNCompleteHomog]
  | r + 1 => by simp only [suNCompleteHomog, suNElemSymmNat_conj]; exact Finset.sum_congr rfl fun (k : Fin (r + 1)) _ => by rw [suNCompleteHomog_conj N V U (r - k.1)]
private lemma continuous_suNCompleteHomog (N : ℕ) : ∀ r : ℕ, Continuous (fun U : CompactSU N => suNCompleteHomog N U r)
  | 0 => by simp [suNCompleteHomog]; exact continuous_const
  | r + 1 => by simp only [suNCompleteHomog]; exact continuous_finsetSum _ fun (k : Fin (r + 1)) _ => (continuous_const.mul (continuous_suNElemSymmNat N (k.1 + 1))).mul (continuous_suNCompleteHomog N (r - k.1))
private lemma suNCompleteHomog_recurrence (N : ℕ) (U : CompactSU N) (r : ℕ) :
    ∑ m ∈ Finset.range (N + 1), (-1 : ℂ) ^ m * suNElemSymmNat N U m * suNCompleteHomogInt N U ((r + 1 : ℤ) - (m : ℤ)) = 0 := by
  let term : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * suNElemSymmNat N U m * suNCompleteHomogInt N U ((r + 1 : ℤ) - (m : ℤ)); let M : ℕ := max N (r + 1)
  have hsum_eq : ∑ m ∈ Finset.range (N + 1), term m = ∑ m ∈ Finset.range (r + 2), term m :=
    (Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ M + 1)) fun m _ hnot => by have : N < m := (by simp only [Finset.mem_range, not_lt] at hnot; omega); simp [term, suNElemSymmNat, show ¬ m ≤ N by omega]).trans
    (Finset.sum_subset (Finset.range_mono (by omega : r + 2 ≤ M + 1)) fun m _ hnot => by have : r + 1 < m := (by simp only [Finset.mem_range, not_lt] at hnot; omega); unfold term suNCompleteHomogInt; rw [if_neg (by omega), mul_zero]).symm
  change ∑ m ∈ Finset.range (N + 1), term m = 0; rw [hsum_eq, Finset.sum_range_succ']
  have he0 : suNElemSymmNat N U 0 = 1 := by simp only [suNElemSymmNat, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]; have hm := (Matrix.charpoly_monic U.1).leadingCoeff; rwa [Polynomial.leadingCoeff, show U.1.charpoly.natDegree = N by simp [Matrix.charpoly_natDegree_eq_dim]] at hm
  rw [show term 0 = suNCompleteHomog N U (r + 1) by unfold term suNCompleteHomogInt; rw [if_pos (by omega), he0]; simp, ← Fin.sum_univ_eq_sum_range,
    show (∑ k : Fin (r + 1), term (k.1 + 1)) = -suNCompleteHomog N U (r + 1) by rw [suNCompleteHomog, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by unfold term suNCompleteHomogInt; rw [if_pos (by omega), show ((r + 1 : ℤ) - ((k.1 + 1 : ℕ) : ℤ)).toNat = r - k.1 by omega, pow_succ]; ring, neg_add_cancel]

/-- **Jacobi–Trudi Schur Class Function** on `CompactSU N` (`N ≥ 2`), defined as `det (h_{lam_i + j - i}(U))`. -/
def suNSchurClassFn (N : ℕ) (_hN : 2 ≤ N) (lam : Fin N → ℕ) (U : CompactSU N) : ℂ :=
  (Matrix.of fun i j : Fin N => suNCompleteHomogInt N U ((lam i : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))).det
theorem suNSchurClassFn_conj {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) (V U : CompactSU N) : suNSchurClassFn N hN lam (V * U * V⁻¹) = suNSchurClassFn N hN lam U := by
  unfold suNSchurClassFn; congr 1; ext i j; simp only [Matrix.of_apply, suNCompleteHomogInt, suNCompleteHomog_conj]
theorem continuous_suNSchurClassFn {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) : Continuous (suNSchurClassFn N hN lam) := by
  unfold suNSchurClassFn; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <| continuous_finsetProd _ fun i _ =>
    if hm : 0 ≤ (lam (σ i) : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ) then by simp only [Matrix.of_apply, suNCompleteHomogInt, hm, ↓reduceIte]; exact continuous_suNCompleteHomog N _
    else by simp only [Matrix.of_apply, suNCompleteHomogInt, hm, ↓reduceIte]; exact continuous_const
theorem suNSchurClassFn_zero {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) : suNSchurClassFn N hN 0 U = 1 := by
  unfold suNSchurClassFn
  have hut : (Matrix.of fun i j : Fin N => suNCompleteHomogInt N U ((0 : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))).BlockTriangular id := fun i j hij => by
    change suNCompleteHomogInt N U ((0 : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) = 0; have : j.1 < i.1 := hij; unfold suNCompleteHomogInt; rw [if_neg (by omega)]
  change (Matrix.of fun i j : Fin N => suNCompleteHomogInt N U ((0 : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))).det = 1
  rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_eq_one fun i _ => by simp [suNCompleteHomogInt, suNCompleteHomog]

/-- **All-Rank Weyl Numerator Identity for `suNSchurClassFn`:** `suNWeylDenom N θ * suNSchurClassFn N hN lam (suNTorus N θ) = suNWeylAlt N (lam + ρ) θ`. -/
theorem suNWeylDenom_mul_suNSchurClassFn {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylDenom N θ * suNSchurClassFn N hN lam (suNTorus N θ) = suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ := by
  let x := suNTorusDiag N θ; let U := suNTorus N θ
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun k j => (-1 : ℂ) ^ (N - 1 - k.1) * finsetElemSymm (Finset.univ.erase j) x (N - 1 - k.1)
  have hpow : ∀ (j : Fin N) (n : ℕ), ∑ r : Fin N, (-1 : ℂ) ^ r.1 * finsetElemSymm (Finset.univ.erase j) x r.1 * suNCompleteHomogInt N U ((n : ℤ) - (r.1 : ℤ)) = x j ^ n := fun j n => by
    induction n with
    | zero => rw [pow_zero, Finset.sum_eq_single (⟨0, by omega⟩ : Fin N) (fun r _ hr => by have : r.1 ≠ 0 := fun h => hr (Fin.ext h); unfold suNCompleteHomogInt; rw [if_neg (by omega), mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)]; simp [finsetElemSymm, suNCompleteHomogInt, suNCompleteHomog]
    | succ n ih =>
        have hstep : (∑ r : Fin N, (-1 : ℂ) ^ r.1 * finsetElemSymm (Finset.univ.erase j) x r.1 * suNCompleteHomogInt N U (((n + 1 : ℕ) : ℤ) - (r.1 : ℤ))) -
            x j * (∑ r : Fin N, (-1 : ℂ) ^ r.1 * finsetElemSymm (Finset.univ.erase j) x r.1 * suNCompleteHomogInt N U ((n : ℤ) - (r.1 : ℤ))) = 0 := by
          rw [show (∑ r : Fin N, (-1 : ℂ) ^ r.1 * finsetElemSymm (Finset.univ.erase j) x r.1 * suNCompleteHomogInt N U (((n + 1 : ℕ) : ℤ) - (r.1 : ℤ))) = ∑ r ∈ Finset.range (N + 1), (-1 : ℂ) ^ r * finsetElemSymm (Finset.univ.erase j) x r * suNCompleteHomogInt N U ((n + 1 : ℤ) - (r : ℤ)) by
              rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]; simp [show finsetElemSymm (Finset.univ.erase j) x N = 0 by simp [finsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Finset.univ.erase j).card < N by simp; omega)]],
            show x j * (∑ r : Fin N, (-1 : ℂ) ^ r.1 * finsetElemSymm (Finset.univ.erase j) x r.1 * suNCompleteHomogInt N U ((n : ℤ) - (r.1 : ℤ))) = ∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * (x j * finsetElemSymm (Finset.univ.erase j) x r) * suNCompleteHomogInt N U ((n : ℤ) - (r : ℤ)) by
              rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ => by ring,
            Finset.sum_range_succ', add_sub_right_comm, ← Finset.sum_sub_distrib]
          have hrec := suNCompleteHomog_recurrence N U n; rw [Finset.sum_range_succ'] at hrec; convert hrec using 1; congr 1
          · refine Finset.sum_congr rfl fun k _ => ?_
            have he_ins : finsetElemSymm Finset.univ x (k + 1) = finsetElemSymm (Finset.univ.erase j) x (k + 1) + x j * finsetElemSymm (Finset.univ.erase j) x k := by simpa [Finset.insert_erase (Finset.mem_univ j)] using finsetElemSymm_insert (Finset.notMem_erase j Finset.univ) x k
            rw [suNElemSymmNat_torus, show finsetElemSymm Finset.univ (suNTorusDiag N θ) (k + 1) = finsetElemSymm (Finset.univ.erase j) x (k + 1) + x j * finsetElemSymm (Finset.univ.erase j) x k from he_ins, show (n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by push_cast; ring, pow_succ]; ring
          · rw [suNElemSymmNat_torus]; simp [finsetElemSymm]
        rw [ih] at hstep; rw [pow_succ']; linear_combination hstep
  have hmatMul (μ : Fin N → ℕ) : ((Matrix.of fun i k : Fin N => suNCompleteHomogInt N U ((μ i : ℤ) + (k.1 : ℤ) - (i.1 : ℤ))) * E).det = suNWeylAlt N (fun i => μ i + (N - 1 - i.1)) θ := by
    have hprod : (Matrix.of fun i k : Fin N => suNCompleteHomogInt N U ((μ i : ℤ) + (k.1 : ℤ) - (i.1 : ℤ))) * E = Matrix.of fun i j : Fin N => x j ^ (μ i + (N - 1 - i.1)) := by
      ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, E]; rw [← Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)]
      convert hpow j (μ i + (N - 1 - i.1)) using 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (μ i : ℤ) + ((Fin.revPerm k).1 : ℤ) - (i.1 : ℤ) = (((μ i + (N - 1 - i.1) : ℕ) : ℤ) - (k.1 : ℤ)) by simp only [Fin.revPerm_apply, Fin.val_rev]; omega, show N - 1 - (Fin.revPerm k).1 = k.1 by simp [Fin.revPerm_apply, Fin.val_rev]; omega]; ring
    rw [hprod, Matrix.det_apply]; unfold suNWeylAlt; exact Finset.sum_congr rfl fun σ _ => by
      simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]; congr 1; exact Finset.prod_congr rfl fun i _ => by simp only [x, suNTorusDiag_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hE_det : E.det = suNWeylDenom N θ := by
    have h0 := hmatMul 0; rw [Matrix.det_mul, show (Matrix.of fun i k : Fin N => suNCompleteHomogInt N U (((0 : Fin N → ℕ) i : ℤ) + (k.1 : ℤ) - (i.1 : ℤ))).det = 1 from suNSchurClassFn_zero hN U, one_mul] at h0
    rw [suNWeylDenom]; exact h0.trans (congrArg (fun s => suNWeylAlt N s θ) (funext fun i => by simp [suNRho]))
  unfold suNSchurClassFn; rw [← hE_det, mul_comm, ← Matrix.det_mul]; exact hmatMul lam

private lemma continuous_suNTorusDiag (N : ℕ) (i : Fin N) : Continuous (fun θ : Fin (N - 1) → ℝ => suNTorusDiag N θ i) := by
  simp_rw [suNTorusDiag_eq]; refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const); unfold suNAngle
  exact if h : i.1 < N - 1 then by simp only [h, ↓reduceDIte]; exact continuous_apply (⟨i.1, h⟩ : Fin (N - 1))
    else by simp only [h, ↓reduceDIte]; exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg
/-- The maximal torus parameterization `θ ↦ suNTorus N θ` is continuous. -/
theorem continuous_suNTorus (N : ℕ) : Continuous (suNTorus N) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
    if hij : i = j then by subst hij; simpa [suNTorus, Matrix.diagonal] using continuous_suNTorusDiag N i else by simpa [suNTorus, Matrix.diagonal, hij] using (continuous_const : Continuous fun _ : Fin (N - 1) → ℝ => (0 : ℂ))) _
private lemma eq_zero_of_suNWeylDenom_mul_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin (N - 1) → ℝ) → ℂ} (hG : Continuous G) (h0 : ∀ θ, suNWeylDenom N θ * G θ = 0) (θ : Fin (N - 1) → ℝ) : G θ = 0 := by
  let v : Fin (N - 1) → ℝ := fun j => (j.1 + 1 : ℝ)
  have hv_inj : Function.Injective (suNAngle N v) := fun i j hij => by
    have hsum : (0 : ℝ) ≤ ∑ k : Fin (N - 1), ((k.1 : ℝ) + 1) := Finset.sum_nonneg fun _ _ => by positivity
    unfold suNAngle at hij; by_cases hi : i.1 < N - 1 <;> by_cases hj : j.1 < N - 1
    · simp only [hi, hj, ↓reduceDIte, v] at hij; exact Fin.ext (by exact_mod_cast add_right_cancel hij)
    · simp only [hi, hj, ↓reduceDIte, v] at hij; linarith [show (0 : ℝ) < (i.1 : ℝ) + 1 by positivity]
    · simp only [hi, hj, ↓reduceDIte, v] at hij; linarith [show (0 : ℝ) < (j.1 : ℝ) + 1 by positivity]
    · exact Fin.ext (by omega)
  have hpair : ∀ p : Fin N × Fin N, p.1 < p.2 → ∀ᶠ t in 𝓝[>] (0 : ℝ), suNTorusDiag N (θ + t • v) p.1 ≠ suNTorusDiag N (θ + t • v) p.2 := fun ⟨i, j⟩ hij => by
    have hcont_t : Continuous (fun t : ℝ => suNTorusDiag N (θ + t • v) i - suNTorusDiag N (θ + t • v) j) := ((continuous_suNTorusDiag N i).sub (continuous_suNTorusDiag N j)).comp (continuous_const.add (continuous_id.smul continuous_const))
    by_cases heq0 : suNTorusDiag N θ i = suNTorusDiag N θ j
    · let b : ℝ := suNAngle N v i - suNAngle N v j; have hb_ne : b ≠ 0 := sub_ne_zero.mpr fun h => (ne_of_lt hij) (hv_inj h)
      filter_upwards [Ioo_mem_nhdsGT (div_pos (by positivity) (abs_pos.mpr hb_ne) : 0 < 2 * Real.pi / |b|)] with t ht hdiag
      have hfac (k : Fin N) : suNTorusDiag N (θ + t • v) k = suNTorusDiag N θ k * Complex.exp ((t * suNAngle N v k : ℝ) * Complex.I) := by
        rw [suNTorusDiag_eq, suNTorusDiag_eq, ← Complex.exp_add]; congr 1; unfold suNAngle
        exact if hk : k.1 < N - 1 then by simp [hk, Pi.add_apply, Pi.smul_apply]; ring else by simp [hk, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]; ring
      rw [hfac i, hfac j, heq0] at hdiag
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (mul_right_cancel₀ (Complex.exp_ne_zero _) <| by rw [← Complex.exp_add, one_mul, ← mul_left_cancel₀ (suNTorusDiag_ne_zero N θ j) hdiag]; congr 1; simp only [b]; push_cast; ring : Complex.exp ((t * b : ℝ) * Complex.I) = 1)
      have hreal : t * b = (m : ℝ) * (2 * Real.pi) := by have hC : ((t * b : ℝ) : ℂ) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hm ⊢; linear_combination hm); exact_mod_cast hC
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (fun hm0 => by rw [hm0, Int.cast_zero, zero_mul] at hreal; exact mul_ne_zero ht.1.ne' hb_ne hreal)
      have habs_lt : |t * b| < 2 * Real.pi := by rw [abs_mul, abs_of_pos ht.1]; exact (lt_div_iff₀ (abs_pos.mpr hb_ne)).mp ht.2
      have habs_ge : 2 * Real.pi ≤ |t * b| := by rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    · have hne0 : suNTorusDiag N (θ + (0 : ℝ) • v) i - suNTorusDiag N (θ + (0 : ℝ) • v) j ≠ 0 := by simpa [sub_ne_zero] using heq0
      filter_upwards [nhdsWithin_le_nhds (hcont_t.continuousAt.eventually_ne hne0)] with t ht; exact sub_ne_zero.mp ht
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), suNWeylDenom N (θ + t • v) ≠ 0 := by
    have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin N × Fin N, p.1 < p.2 → suNTorusDiag N (θ + t • v) p.1 ≠ suNTorusDiag N (θ + t • v) p.2 :=
      Filter.eventually_all.mpr fun p => if hp : p.1 < p.2 then (hpair p hp).mono fun _ ht _ => ht else Filter.Eventually.of_forall fun _ h => absurd h hp
    filter_upwards [hfin] with t ht; rw [suNWeylDenom_eq_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ht (i, j) (Finset.mem_filter.mp hj).2)
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 := hall.mono fun t ht => (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left ht
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))
private lemma suNWeylAlt_add_one' (N : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) : suNWeylAlt N (fun i => s i + 1) θ = suNWeylAlt N s θ := by
  unfold suNWeylAlt; refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  have h1 : ∏ i : Fin N, Complex.exp (((s (σ i) + 1 : ℕ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) = (∏ i : Fin N, suNTorusDiag N θ i) * ∏ i : Fin N, Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by rw [suNTorusDiag_eq, ← Complex.exp_add]; congr 1; push_cast; ring
  simpa [suNTorusDiag_prod] using h1
private lemma suN_elemSymm_pieri_weylAlt {N : ℕ} (k : Fin (N - 1)) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s θ * suNElemSymm N k (suNTorus N θ) = ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard (k.1 + 1), suNWeylAlt N (fun i => s i + if i ∈ J then 1 else 0) θ := by
  rw [suNElemSymm_eq_nat, suNElemSymmNat_torus]; unfold suNWeylAlt finsetElemSymm; rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun I _ => I.image σ) ?_ (fun _ _ _ _ h => Finset.image_injective σ.injective h) ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective I σ.injective).trans hI.2⟩
  · intro J hJ; refine ⟨J.image σ.symm, ?_, by ext a; simp⟩; rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective J σ.symm.injective).trans hJ.2⟩
  · intro I _; congr 1
    rw [show (∏ i ∈ I, suNTorusDiag N θ i) = ∏ i : Fin N, if i ∈ I then suNTorusDiag N θ i else 1 by rw [Finset.prod_ite_mem, Finset.univ_inter], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => if hi : i ∈ I then by have him : σ i ∈ I.image σ := Finset.mem_image_of_mem σ hi; simp only [hi, him, ↓reduceIte, suNTorusDiag_eq, ← Complex.exp_add]; congr 1; push_cast; ring
      else by have him : σ i ∉ I.image σ := fun h => (by obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp h; exact hi (σ.injective hae ▸ ha)); simp [hi, him]
private lemma strictAnti_shift_to_antitone {N : ℕ} {ν : Fin N → ℕ} (h : StrictAnti (fun i : Fin N => ν i + (N - 1 - i.1))) : Antitone ν := by
  have hstep : ∀ d : ℕ, ∀ i j : Fin N, i.1 + d = j.1 → ν j ≤ ν i := fun d => by
    induction d with
    | zero => intro i j hij; rw [Fin.ext hij]
    | succ d ih => intro i j hij; let mid : Fin N := ⟨i.1 + d, by omega⟩; have h1 := h (show mid < j from Fin.lt_def.mpr (by dsimp [mid]; omega)); have h2 := ih i mid rfl; have : N - 1 - mid.1 = (N - 1 - j.1) + 1 := (by dsimp [mid]; omega); dsimp only at h1; omega
  intro i j hij; exact hstep (j.1 - i.1) i j (by omega)
private lemma strictAnti_ge_last_add {N : ℕ} (hN : 1 ≤ N) {f : Fin N → ℕ} (hf : StrictAnti f) : ∀ i : Fin N, f ⟨N - 1, by omega⟩ + (N - 1 - i.1) ≤ f i := by
  have hstep : ∀ d : ℕ, ∀ i : Fin N, i.1 + d = N - 1 → f ⟨N - 1, by omega⟩ + d ≤ f i := fun d => by
    induction d with
    | zero => intro i hi; rw [show i = ⟨N - 1, by omega⟩ from Fin.ext (by omega)]; omega
    | succ d ih => intro i hi; let nxt : Fin N := ⟨i.1 + 1, by omega⟩; have h1 := hf (show i < nxt from Fin.lt_def.mpr (by dsimp [nxt]; omega)); have h2 := ih nxt (by dsimp [nxt]; omega); omega
  intro i; exact hstep (N - 1 - i.1) i (by omega)
private abbrev DomPart (N : ℕ) (hN : 2 ≤ N) := {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0}
private abbrev suNSchurSpan (N : ℕ) (hN : 2 ≤ N) : Submodule ℂ (CompactSU N → ℂ) := Submodule.span ℂ (Set.range fun lam : DomPart N hN => suNSchurClassFn N hN lam.1)
private lemma suNSchurSpan_mul_elemSymm {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) {h : CompactSU N → ℂ} (hh : h ∈ suNSchurSpan N hN) : (fun U => h U * suNElemSymm N k U) ∈ suNSchurSpan N hN := by
  refine Submodule.span_induction (p := fun h _ => (fun U => h U * suNElemSymm N k U) ∈ suNSchurSpan N hN) ?_
    (by rw [show (fun U => (0 : CompactSU N → ℂ) U * suNElemSymm N k U) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f g _ _ hf hg => by rw [show (fun U => (f + g) U * suNElemSymm N k U) = (fun U => f U * suNElemSymm N k U) + (fun U => g U * suNElemSymm N k U) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hg)
    (fun c f _ hf => by rw [show (fun U => (c • f) U * suNElemSymm N k U) = c • (fun U => f U * suNElemSymm N k U) from funext fun U => mul_assoc c (f U) (suNElemSymm N k U)]; exact Submodule.smul_mem _ c hf) hh
  rintro _ ⟨⟨μ, hμ_anti, hμ_last⟩, rfl⟩
  let s : Fin N → ℕ := fun i => μ i + (N - 1 - i.1); let sJ (J : Finset (Fin N)) : Fin N → ℕ := fun i => s i + if i ∈ J then 1 else 0
  let cJ (J : Finset (Fin N)) : ℕ := if (⟨N - 1, by omega⟩ : Fin N) ∈ J then 1 else 0; let νJ (J : Finset (Fin N)) : Fin N → ℕ := fun i => μ i + (if i ∈ J then 1 else 0) - cJ J
  let _ := Classical.decPred (fun J : Finset (Fin N) => StrictAnti (sJ J))
  let validJ : Finset (Finset (Fin N)) := ((Finset.univ : Finset (Fin N)).powersetCard (k.1 + 1)).filter (fun J => StrictAnti (sJ J))
  have hshift_of : ∀ J ∈ validJ, ∀ i : Fin N, νJ J i + (N - 1 - i.1) + cJ J = sJ J i := fun J hJ i => by
    have hi := strictAnti_ge_last_add (by omega) (Finset.mem_filter.mp hJ).2 i; rw [show sJ J ⟨N - 1, by omega⟩ = cJ J by simp [sJ, s, cJ, hμ_last]] at hi; dsimp only [νJ, sJ, s] at hi ⊢; omega
  have hν_valid : ∀ J ∈ validJ, Antitone (νJ J) ∧ νJ J ⟨N - 1, by omega⟩ = 0 := fun J hJ =>
    ⟨strictAnti_shift_to_antitone fun i j hij => by have hlt : sJ J j < sJ J i := (Finset.mem_filter.mp hJ).2 hij; have hi := hshift_of J hJ i; have hj := hshift_of J hJ j; dsimp only; omega, by simp [νJ, cJ, hμ_last]⟩
  have hpieri_torus : ∀ θ : Fin (N - 1) → ℝ, suNSchurClassFn N hN μ (suNTorus N θ) * suNElemSymm N k (suNTorus N θ) = ∑ J ∈ validJ, suNSchurClassFn N hN (νJ J) (suNTorus N θ) := fun θ => by
    have hG : Continuous (fun φ : Fin (N - 1) → ℝ => suNSchurClassFn N hN μ (suNTorus N φ) * suNElemSymm N k (suNTorus N φ) - ∑ J ∈ validJ, suNSchurClassFn N hN (νJ J) (suNTorus N φ)) :=
      (((continuous_suNSchurClassFn hN μ).comp (continuous_suNTorus N)).mul ((continuous_suNElemSymm N k).comp (continuous_suNTorus N))).sub (continuous_finsetSum _ fun J _ => (continuous_suNSchurClassFn hN (νJ J)).comp (continuous_suNTorus N))
    refine sub_eq_zero.mp (eq_zero_of_suNWeylDenom_mul_eq_zero hN hG (fun φ => ?_) θ)
    rw [mul_sub, ← mul_assoc, suNWeylDenom_mul_suNSchurClassFn hN μ φ, suN_elemSymm_pieri_weylAlt k s φ, Finset.mul_sum,
      ← Finset.sum_filter_of_ne (p := fun J => StrictAnti (sJ J)) (fun J _ hne => by
        by_contra hnot
        have hanti : Antitone (sJ J) := fun i j hij => if heq : i = j then by subst heq; exact le_rfl else by have : i.1 < j.1 := lt_of_le_of_ne hij (fun h => heq (Fin.ext h)); have := hμ_anti hij; dsimp only [sJ, s]; split_ifs <;> omega
        have hex : ∃ i j : Fin N, i < j ∧ sJ J i = sJ J j := by by_contra hno; push Not at hno; exact hnot fun i j hij => lt_of_le_of_ne (hanti hij.le) (Ne.symm (hno i j hij))
        obtain ⟨i, j, hij, heq⟩ := hex; exact hne (suNWeylAlt_eq_zero_of_eq (ne_of_lt hij) heq φ))]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun J hJ => ?_); rw [suNWeylDenom_mul_suNSchurClassFn hN (νJ J) φ]; change suNWeylAlt N (sJ J) φ = _
    exact if hc : (⟨N - 1, by omega⟩ : Fin N) ∈ J then by have hc1 : cJ J = 1 := if_pos hc; rw [show sJ J = fun i => (νJ J i + (N - 1 - i.1)) + 1 from funext fun i => by rw [← hshift_of J hJ i, hc1]]; exact suNWeylAlt_add_one' N _ φ
      else by have hc0 : cJ J = 0 := if_neg hc; congr 1; funext i; rw [← hshift_of J hJ i, hc0, add_zero]
  rw [show (fun U : CompactSU N => suNSchurClassFn N hN μ U * suNElemSymm N k U) = ∑ J ∈ validJ, suNSchurClassFn N hN (νJ J) from funext fun U => by
    obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U; rw [← suNSchurClassFn_conj hN μ V U, ← suNElemSymm_conj N k V U, hV, hpieri_torus θ, Finset.sum_apply]; exact Finset.sum_congr rfl fun J _ => by rw [← hV, suNSchurClassFn_conj]]
  exact Submodule.sum_mem _ fun J hJ => Submodule.subset_span ⟨⟨νJ J, hν_valid J hJ⟩, rfl⟩
private lemma suNSchurSpan_elemMonomial {N : ℕ} (hN : 2 ≤ N) (α : Fin (N - 1) → ℕ) :
    (fun U : CompactSU N => ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) ∈ suNSchurSpan N hN := by
  suffices h : ∀ d : ℕ, ∀ α : Fin (N - 1) → ℕ, (∑ k : Fin (N - 1), α k) = d → (fun U : CompactSU N => ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) ∈ suNSchurSpan N hN from h _ α rfl
  intro d; induction d with
  | zero => intro α hα; have h0 : ∀ k, α k = 0 := fun k => Nat.eq_zero_of_le_zero <| by have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k); omega
            rw [show (fun U : CompactSU N => ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) = suNSchurClassFn N hN 0 from funext fun U => by simp [h0, suNSchurClassFn_zero]]; exact Submodule.subset_span ⟨⟨0, antitone_const, rfl⟩, rfl⟩
  | succ d ih =>
      intro α hα; have hex : ∃ k₀ : Fin (N - 1), 0 < α k₀ := by by_contra hno; push Not at hno; have : ∑ k : Fin (N - 1), α k = 0 := Finset.sum_eq_zero fun k _ => Nat.le_zero.mp (hno k); omega
      obtain ⟨k₀, hk₀⟩ := hex; let α' : Fin (N - 1) → ℕ := Function.update α k₀ (α k₀ - 1); have hk₀' : α' k₀ = α k₀ - 1 := Function.update_self k₀ (α k₀ - 1) α
      have hsum' : ∑ k : Fin (N - 1), α' k = d := by
        have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ k₀); have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ k₀)
        rw [Finset.sum_congr rfl (fun k hk => Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _), hk₀'] at h2; omega
      rw [show (fun U : CompactSU N => ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) = fun U => (∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α' k)) * suNElemSymm N k₀ U from funext fun U => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
        have hp : ∏ k ∈ Finset.univ.erase k₀, suNElemSymm N k U ^ α' k = ∏ k ∈ Finset.univ.erase k₀, suNElemSymm N k U ^ α k := Finset.prod_congr rfl fun k hk => by rw [show α' k = α k from Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _]
        rw [hp, hk₀', show suNElemSymm N k₀ U ^ α k₀ = suNElemSymm N k₀ U ^ (α k₀ - 1) * suNElemSymm N k₀ U by conv_lhs => rw [show α k₀ = (α k₀ - 1) + 1 by omega]; exact pow_succ _ _]; ring]
      exact suNSchurSpan_mul_elemSymm hN k₀ (ih α' hsum')

/-- **Stone–Weierstrass Uniform Approximation by Schur Class Functions on `CompactSU N` (`N ≥ 2`):**
every continuous class function `f : CompactSU N → ℂ` can be uniformly approximated within any `ε > 0` by a finite `ℂ`-linear combination of dominant Schur class functions `suNSchurClassFn N hN lam`. -/
theorem suN_class_function_uniform_approx_by_schur {N : ℕ} (hN : 2 ≤ N)
    (f : CompactSU N → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0})
      (c : {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0} → ℂ),
      ∀ U : CompactSU N, ‖f U - ∑ lam ∈ S, c lam * suNSchurClassFn N hN lam.1 U‖ < ε := by
  obtain ⟨T, a, hT⟩ := suN_class_function_uniform_approx_by_elemSymm hN f hcont hclass hε
  have hmem : (fun U : CompactSU N => ∑ α ∈ T, a α * ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) ∈ suNSchurSpan N hN := by
    rw [show (fun U : CompactSU N => ∑ α ∈ T, a α * ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) = ∑ α ∈ T, a α • (fun U : CompactSU N => ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k)) from funext fun U => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ (a α) (suNSchurSpan_elemMonomial hN α)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem; refine ⟨c.support, fun lam => c lam, fun U => ?_⟩
  rw [show (∑ lam ∈ c.support, c lam * suNSchurClassFn N hN lam.1 U) = ∑ α ∈ T, a α * ∏ k : Fin (N - 1), (suNElemSymm N k U) ^ (α k) by simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc U]
  exact hT U

/-! ### 6. Sanity Checks and Master Summary Theorem -/

/-- Non-vacuity and separation sanity checks for `CompactSU N` (`N ≥ 2`): `suNHaarMeasure N Set.univ = 1`, `suNCenterZeta N` is not conjugate to `1`, and `suNSchurClassFn N hN 0 1 = 1`. -/
theorem compact_suN_conjugacy_and_density_sanity {N : ℕ} (hN : 2 ≤ N) :
    suNHaarMeasure N Set.univ = 1 ∧ ¬ (∃ V : CompactSU N, V * suNCenterZeta N * V⁻¹ = 1) ∧ suNSchurClassFn N hN 0 1 = 1 := by
  refine ⟨measure_univ, ?_, suNSchurClassFn_zero hN 1⟩
  rw [suN_conj_iff_charpoly_eq hN]; intro hcp
  have htr : suNElemSymm N ⟨0, by omega⟩ (suNCenterZeta N) = suNElemSymm N ⟨0, by omega⟩ 1 := by simp [suNElemSymm, hcp]
  have h1 : suNElemSymm N ⟨0, by omega⟩ (suNCenterZeta N) = (N : ℂ) * suNZeta N := by
    rw [suNElemSymm_eq_nat, suNCenterZeta, suNElemSymmNat_torus]; unfold finsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    simp_rw [show ∀ i : Fin N, suNTorusDiag N (fun _ => 2 * Real.pi / (N : ℝ)) i = suNZeta N from fun i => by simpa [suNCenterZeta, suNTorus] using congrFun (congrFun (suNCenterZeta_val (by omega : 1 ≤ N)) i) i]; simp
  have h2 : suNElemSymm N ⟨0, by omega⟩ 1 = (N : ℂ) := by
    rw [← suNTorus_zero N, suNElemSymm_eq_nat, suNElemSymmNat_torus]; unfold finsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]
    simp_rw [show ∀ i : Fin N, suNTorusDiag N 0 i = 1 from fun i => by simpa [suNTorus] using congrFun (congrFun (congrArg Subtype.val (suNTorus_zero N)) i) i]; simp
  rw [h1, h2] at htr
  have hζ1 : suNZeta N = 1 := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (N : ℂ) ≠ 0) (by linear_combination htr)
  have hle : N ≤ 1 := Nat.le_of_dvd one_pos ((suNZeta_pow_eq_one_iff (by omega) 1).mp (by simpa using hζ1)); omega

/-- Master summary theorem for all-rank (`N ≥ 2`) compact `SU(N)` Haar measure uniqueness, maximal-torus conjugacy, characteristic-polynomial separation of conjugacy classes, elementary symmetric `star`-conjugation, Jacobi–Trudi Weyl numerator identity, and Stone–Weierstrass uniform approximation by dominant Schur class functions. -/
theorem compact_suN_conjugacy_and_density_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ μ : Measure (CompactSU N), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = suNHaarMeasure N) ∧
    (∀ U : CompactSU N, ∃ (V : CompactSU N) (θ : Fin (N - 1) → ℝ), V * U * V⁻¹ = suNTorus N θ) ∧
    (∀ U W : CompactSU N, (∃ V : CompactSU N, V * U * V⁻¹ = W) ↔ U.1.charpoly = W.1.charpoly) ∧
    (∀ (k : Fin (N - 1)) (U : CompactSU N), star (suNElemSymm N k U) = suNElemSymm N ⟨N - 2 - k.1, by omega⟩ U) ∧
    (∀ (lam : Fin N → ℕ) (θ : Fin (N - 1) → ℝ), suNWeylDenom N θ * suNSchurClassFn N hN lam (suNTorus N θ) = suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ) ∧
    (∀ (f : CompactSU N → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0}) (c : {lam : Fin N → ℕ // Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0} → ℂ),
        ∀ U : CompactSU N, ‖f U - ∑ lam ∈ S, c lam * suNSchurClassFn N hN lam.1 U‖ < ε) :=
  ⟨fun μ _ _ => suNHaarMeasure_unique N μ, suN_exists_conj_torus hN, suN_conj_iff_charpoly_eq hN,
    suNElemSymm_star hN, suNWeylDenom_mul_suNSchurClassFn hN, fun f hcont hclass {_} hε => suN_class_function_uniform_approx_by_schur hN f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie