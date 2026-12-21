/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import EverythingIsALie.Lie.Representations.SU3ClebschGordan
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `SU(3)` Haar Measure, Maximal-Torus Conjugacy, Trace Separation, and Character Density

Establishes the structural prerequisites for the genuine Haar-measure Weyl integration formula on
compact `SU(3)`:
1. Existence, bi-invariance, and uniqueness of the normalized Haar probability measure
   `su3HaarMeasure` on the compact Hausdorff second-countable group `CompactSU 3`.
2. Maximal-torus conjugacy: every `U ∈ CompactSU 3` is conjugate in `CompactSU 3` to
   `su3Torus θ₁ θ₂` for some `(θ₁, θ₂) ∈ ℝ²`.
3. Characteristic polynomial identity `charpoly U = X³ - tr(U) X² + star(tr(U)) X - 1` and exact
   trace separation of conjugacy classes: `(∃ V, V * U * V⁻¹ = W) ↔ U.1.trace = W.1.trace`.
4. Full-group formulas for the trivial, fundamental, and antifundamental characters, full-group
   Pieri rules, and Stone–Weierstrass uniform approximation of every continuous class function on
   `CompactSU 3` by finite `ℂ`-linear combinations of `groupChar (su3GroupHarmonicRep p q)`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators InnerProductSpace ENNReal
open MeasureTheory TopologicalSpace
noncomputable section

private abbrev Mat3C := Matrix (Fin 3) (Fin 3) ℂ
private abbrev C3 := EuclideanSpace ℂ (Fin 3)

/-! ### 1. Compact Second-Countable Topology and Bi-Invariant Haar Measure on `CompactSU 3` -/

/-- `CompactSU 3` is compact. -/
theorem compactSU3_compactSpace : CompactSpace (CompactSU 3) := inferInstance
/-- `CompactSU n` is second-countable (as a subtype of `Matrix (Fin n) (Fin n) ℂ`). -/
instance instSecondCountableTopologyCompactSU (n : ℕ) : SecondCountableTopology (CompactSU n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    (inferInstance : SecondCountableTopology (Fin n → Fin n → ℂ))
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private def su3UnivPositiveCompact : PositiveCompacts (CompactSU 3) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSU 3`. -/
def su3HaarMeasure : Measure (CompactSU 3) := Measure.haarMeasure su3UnivPositiveCompact
/-- `su3HaarMeasure` is a genuine Mathlib `Measure.IsHaarMeasure`. -/
instance su3HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure su3HaarMeasure :=
  Measure.isHaarMeasure_haarMeasure su3UnivPositiveCompact
/-- `su3HaarMeasure` is a probability measure (`su3HaarMeasure Set.univ = 1`). -/
instance su3HaarMeasure_isProbability : IsProbabilityMeasure su3HaarMeasure :=
  ⟨Measure.haarMeasure_self⟩
/-- Uniqueness of the normalized Haar probability measure on `CompactSU 3`. -/
theorem su3HaarMeasure_unique (μ : Measure (CompactSU 3))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = su3HaarMeasure :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ su3HaarMeasure
/-- `su3HaarMeasure` is right-invariant (unimodularity of the compact group `CompactSU 3`). -/
instance su3HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant su3HaarMeasure := by
  refine ⟨fun g => ?_⟩
  let μ' : Measure (CompactSU 3) := Measure.map (· * g) su3HaarMeasure
  have hprob : IsProbabilityMeasure μ' := ⟨by
    simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hleft : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) su3HaarMeasure) = Measure.map (· * g) su3HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSU 3 => h * (x * g)) su3HaarMeasure = _
    rw [show (fun x : CompactSU 3 => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have hhaar : Measure.IsHaarMeasure μ' :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ
      (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact su3HaarMeasure_unique μ'

/-! ### 2. Unitary Diagonalization and Maximal-Torus Conjugacy in `CompactSU 3` -/

private lemma unitary_exists_orthonormal_eigenvectors :
    ∀ (n : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (_hn : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E) (_hT : ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ),
      ∃ (v : Fin n → E) (d : Fin n → ℂ), Orthonormal ℂ v ∧ ∀ i, T (v i) = d i • v i
  | 0, _, _, _, _, _, _, _ => ⟨Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | n + 1, E, _, _, _, hn, T, hT => by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hn]; exact Nat.succ_pos n)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      have hv₀_eig : T v₀ = μ • v₀ := Module.End.mem_eigenspace_iff.mp hv₀_mem
      have hnorm_pos : (0 : ℝ) < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
      let v : E := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
      have hv_norm : ‖v‖ = 1 := by
        simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hv_ne : v ≠ 0 := fun h => zero_ne_one (by rwa [h, norm_zero] at hv_norm)
      have hv_eig : T v = μ • v := by rw [map_smul, hv₀_eig, smul_comm]
      have hμ_ne : μ ≠ 0 := fun h0 => by
        have h1 := hT v v; rw [hv_eig, h0, zero_smul, inner_zero_left, inner_self_eq_norm_sq_to_K, hv_norm] at h1; norm_num at h1
      let K : Submodule ℂ E := (Submodule.span ℂ ({v} : Set E))ᗮ
      have hTK : ∀ w ∈ K, T w ∈ K := fun w hw => by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hw ⊢
        have h1 := hT v w; rw [hv_eig, inner_smul_left, hw] at h1
        exact (mul_eq_zero.mp h1).resolve_left (by simp [hμ_ne])
      have hfinK : Module.finrank ℂ K = n := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({v} : Set E))
        rw [finrank_span_singleton hv_ne, hn] at hadd; change Module.finrank ℂ (Submodule.span ℂ ({v} : Set E))ᗮ = n; omega
      obtain ⟨w, d', hw_orth, hw_eig⟩ := unitary_exists_orthonormal_eigenvectors n hfinK (T.restrict hTK) (fun x y => hT x.1 y.1)
      refine ⟨Fin.cons v (fun i => (w i : E)), Fin.cons μ d',
        ⟨fun i => Fin.cases hv_norm (fun j => hw_orth.1 j) i, fun i j => ?_⟩,
        fun i => Fin.cases hv_eig (fun j => congrArg Subtype.val (hw_eig j)) i⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · exact Fin.cases (fun h => absurd rfl h) (fun j' _ => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w j').2) j
      · exact Fin.cases (fun _ => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w i').2)
          (fun j' h => hw_orth.2 (fun heq => h (congrArg Fin.succ heq))) j

private lemma matrix_toEuclideanLin_isometry (U : CompactSU 3) (x y : C3) :
    ⟪Matrix.toEuclideanLin U.1 x, Matrix.toEuclideanLin U.1 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hHU : U.1ᴴ * U.1 = 1 := U.2.1.1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [dotProduct_comm (U.1 *ᵥ y.ofLp), dotProduct_comm y.ofLp, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHU, Matrix.vecMul_one]

private lemma norm_eq_one_of_mul_star_eq_one {z : ℂ} (hz : z * star z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hz
    rwa [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg z]

/-- Every element `U ∈ CompactSU 3` is conjugate in `CompactSU 3` to a maximal torus element
`su3Torus θ₁ θ₂`. -/
theorem su3_exists_conj_torus (U : CompactSU 3) :
    ∃ (V : CompactSU 3) (θ₁ θ₂ : ℝ), V * U * V⁻¹ = su3Torus θ₁ θ₂ := by
  obtain ⟨v, d, hv_orth, hv_eig⟩ := unitary_exists_orthonormal_eigenvectors 3
    (by simp [finrank_euclideanSpace]) (Matrix.toEuclideanLin U.1) (matrix_toEuclideanLin_isometry U)
  let W : Mat3C := Matrix.of fun i j => (v j).ofLp i
  have hWHW : Wᴴ * W = 1 := by
    ext j k
    have hsum : (Wᴴ * W) j k = ⟪v j, v k⟫_ℂ := by
      simp only [W, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsum]; by_cases hjk : j = k
    · subst hjk; rw [Matrix.one_apply_eq, inner_self_eq_norm_sq_to_K, hv_orth.1 j]; norm_num
    · rw [Matrix.one_apply_ne hjk]; exact hv_orth.2 hjk
  have hWWH : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_unitaryGroup_iff'.mpr hWHW)
  have hUW : U.1 * W = W * Matrix.diagonal d := by
    ext i j; rw [Matrix.mul_diagonal]
    have heig_i : (U.1 *ᵥ (v j).ofLp) i = d j * (v j).ofLp i := by
      simpa [Matrix.toLpLin_apply] using congrArg (fun z : C3 => z.ofLp i) (hv_eig j)
    simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using heig_i
  have hdiag : Wᴴ * U.1 * W = Matrix.diagonal d := by
    rw [Matrix.mul_assoc, hUW, ← Matrix.mul_assoc, hWHW, Matrix.one_mul]
  have hdetW_norm : ‖W.det‖ = 1 := norm_eq_one_of_mul_star_eq_one <| by
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul, hWWH, Matrix.det_one]
  let α : ℂ := Complex.exp (-((Complex.arg W.det / 3 : ℝ) : ℂ) * Complex.I)
  have hα_star : star α = Complex.exp (((Complex.arg W.det / 3 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul, mul_neg, neg_neg]
  have hα_mul : α * star α = 1 := by rw [hα_star, ← Complex.exp_add]; simp
  have hα_cube : α ^ 3 * W.det = 1 := by
    have hWdet : W.det = Complex.exp ((Complex.arg W.det : ℂ) * Complex.I) := by
      simpa [hdetW_norm] using (Complex.norm_mul_exp_arg_mul_I W.det).symm
    rw [hWdet, ← Complex.exp_nat_mul, ← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  let P_su : CompactSU 3 := ⟨α • W, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact ⟨by simp only [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star α) α,
        hα_mul, one_smul]; exact hWWH, by rw [Matrix.det_smul, Fintype.card_fin]; exact hα_cube⟩⟩
  let V : CompactSU 3 := P_su⁻¹
  have hV_conj : (V * U * V⁻¹).1 = Matrix.diagonal d := by
    have hVval : V.1 = star α • Wᴴ := by
      change star P_su.1 = star α • Wᴴ; simp [P_su, star_smul, Matrix.star_eq_conjTranspose]
    have hVinv : V⁻¹.1 = α • W := by simp [V, P_su]
    change V.1 * U.1 * V⁻¹.1 = Matrix.diagonal d
    rw [hVval, hVinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hα_mul, one_smul, hdiag]
  let D : CompactSU 3 := V * U * V⁻¹
  have hD_prod : d 0 * d 1 * d 2 = 1 := by
    have hdetD : D.1.det = 1 := D.2.2; rwa [hV_conj, Matrix.det_diagonal, Fin.prod_univ_three] at hdetD
  have hd_norm : ∀ i : Fin 3, ‖d i‖ = 1 := fun i => norm_eq_one_of_mul_star_eq_one <| by
    have hDunit := congrFun (congrFun D.2.1.2 i) i; rw [hV_conj] at hDunit
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal] using hDunit
  let θ₁ : ℝ := Complex.arg (d 0); let θ₂ : ℝ := Complex.arg (d 1)
  have hd0 : su3TorusDiag θ₁ θ₂ 0 = d 0 := by simpa [su3TorusDiag, θ₁, hd_norm 0] using Complex.norm_mul_exp_arg_mul_I (d 0)
  have hd1 : su3TorusDiag θ₁ θ₂ 1 = d 1 := by simpa [su3TorusDiag, θ₂, hd_norm 1] using Complex.norm_mul_exp_arg_mul_I (d 1)
  have hd2 : su3TorusDiag θ₁ θ₂ 2 = d 2 := by
    have hne : d 0 * d 1 ≠ 0 := mul_ne_zero
      (fun h => by have h0 := hd_norm 0; rw [h, norm_zero] at h0; exact zero_ne_one h0)
      (fun h => by have h1 := hd_norm 1; rw [h, norm_zero] at h1; exact zero_ne_one h1)
    apply mul_left_cancel₀ hne; rw [← hd0, ← hd1, su3TorusDiag_prod, hd0, hd1, hD_prod]
  refine ⟨V, θ₁, θ₂, Subtype.ext ?_⟩; rw [hV_conj]
  change Matrix.diagonal d = Matrix.diagonal (su3TorusDiag θ₁ θ₂)
  congr 1; funext i; fin_cases i <;> simp [hd0, hd1, hd2]

/-! ### 3. `SU(3)` Characteristic Polynomial and Trace Separation of Conjugacy Classes -/

/-- For a torus element `su3Torus θ₁ θ₂`, `λ₀λ₁ + λ₁λ₂ + λ₂λ₀ = star (tr (su3Torus θ₁ θ₂))`. -/
theorem su3TorusDiag_symm2_eq_star_trace (θ₁ θ₂ : ℝ) :
    su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1 +
      su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2 +
      su3TorusDiag θ₁ θ₂ 2 * su3TorusDiag θ₁ θ₂ 0 = star (su3Torus θ₁ θ₂).1.trace := by
  have htr : (su3Torus θ₁ θ₂).1.trace = su3TorusDiag θ₁ θ₂ 0 + su3TorusDiag θ₁ θ₂ 1 + su3TorusDiag θ₁ θ₂ 2 := by
    simp [su3Torus, Matrix.trace, Fin.sum_univ_three]
  rw [htr, star_add, star_add]
  simp only [su3TorusDiag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h1 : Complex.exp (((θ₂ : ℂ) * Complex.I) + (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I))) =
      Complex.exp (-((θ₁ : ℂ) * Complex.I)) := by congr 1; push_cast; ring
  have h2 : Complex.exp ((-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) + ((θ₁ : ℂ) * Complex.I)) =
      Complex.exp (-((θ₂ : ℂ) * Complex.I)) := by congr 1; push_cast; ring
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]
  rw [show Complex.exp ((θ₁ : ℂ) * Complex.I + (θ₂ : ℂ) * Complex.I) =
      Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring, h1, h2]; ring

private lemma compactSU3_trace_conj (V U : CompactSU 3) : (V * U * V⁻¹).1.trace = U.1.trace := by
  change (V.1 * U.1 * V⁻¹.1).trace = U.1.trace
  rw [Matrix.trace_mul_cycle, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]

/-- **Characteristic polynomial identity for `CompactSU 3`:**
for every `U ∈ CompactSU 3`, `U.1.charpoly = X³ - tr(U) X² + star(tr(U)) X - 1`. -/
theorem su3_charpoly_eq (U : CompactSU 3) :
    U.1.charpoly =
      Polynomial.X ^ 3 - Polynomial.C U.1.trace * Polynomial.X ^ 2 +
      Polynomial.C (star U.1.trace) * Polynomial.X - 1 := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  have htr : U.1.trace = (su3Torus θ₁ θ₂).1.trace := by rw [← compactSU3_trace_conj V U, hV]
  have hcp : U.1.charpoly = (su3Torus θ₁ θ₂).1.charpoly := by
    have hmul : (V.1 * U.1 * V⁻¹.1).charpoly = U.1.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
    rw [← hmul]; exact congrArg Matrix.charpoly (congrArg Subtype.val hV)
  rw [hcp, htr]; change (Matrix.diagonal (su3TorusDiag θ₁ θ₂)).charpoly = _
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  have hsum : su3TorusDiag θ₁ θ₂ 0 + su3TorusDiag θ₁ θ₂ 1 + su3TorusDiag θ₁ θ₂ 2 = (su3Torus θ₁ θ₂).1.trace := by
    simp [su3Torus, Matrix.trace, Fin.sum_univ_three]
  rw [← su3TorusDiag_symm2_eq_star_trace θ₁ θ₂, ← hsum]; simp only [map_add, map_mul]
  have hC1 : Polynomial.C (su3TorusDiag θ₁ θ₂ 0) * Polynomial.C (su3TorusDiag θ₁ θ₂ 1) *
      Polynomial.C (su3TorusDiag θ₁ θ₂ 2) = 1 := by
    rw [← map_mul, ← map_mul, su3TorusDiag_prod, map_one]
  linear_combination -hC1

private lemma quad_roots_eq {a b c d : ℂ} (h1 : a + b = c + d) (h2 : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h0 : (a - c) * (a - d) = 0 := by linear_combination a * h1 - h2
  rcases mul_eq_zero.mp h0 with h | h
  · left; have hac : a = c := sub_eq_zero.mp h; exact ⟨hac, by linear_combination h1 - hac⟩
  · right; have had : a = d := sub_eq_zero.mp h; exact ⟨had, by linear_combination h1 - had⟩

private lemma cubic_roots_perm {x y : Fin 3 → ℂ} (h1 : x 0 + x 1 + x 2 = y 0 + y 1 + y 2)
    (h2 : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = y 0 * y 1 + y 1 * y 2 + y 2 * y 0)
    (h3 : x 0 * x 1 * x 2 = 1) (hy3 : y 0 * y 1 * y 2 = 1) : ∃ σ : Equiv.Perm (Fin 3), ∀ i, y i = x (σ i) := by
  have hx0_ne : x 0 ≠ 0 := fun h => by rw [h, zero_mul, zero_mul] at h3; exact zero_ne_one h3
  have hroot : (x 0 - y 0) * (x 0 - y 1) * (x 0 - y 2) = 0 := by linear_combination x 0 ^ 2 * h1 - x 0 * h2 + h3 - hy3
  have hcases : x 0 = y 0 ∨ x 0 = y 1 ∨ x 0 = y 2 := (mul_eq_zero.mp hroot).elim
    (fun h01 => (mul_eq_zero.mp h01).elim (fun h => Or.inl (sub_eq_zero.mp h)) (fun h => Or.inr (Or.inl (sub_eq_zero.mp h))))
    (fun h => Or.inr (Or.inr (sub_eq_zero.mp h)))
  rcases hcases with h0 | h0 | h0
  · rcases quad_roots_eq (a := x 1) (b := x 2) (c := y 1) (d := y 2) (by linear_combination h1 - h0)
        (mul_left_cancel₀ hx0_ne (by linear_combination h3 - hy3 - h0 * (y 1 * y 2))) with ⟨h11, h22⟩ | ⟨h12, h21⟩
    · exact ⟨1, fun i => by fin_cases i <;> simp [h0, h11, h22]⟩
    · exact ⟨Equiv.swap 1 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, h12, h21]⟩
  · rcases quad_roots_eq (a := x 1) (b := x 2) (c := y 0) (d := y 2) (by linear_combination h1 - h0)
        (mul_left_cancel₀ hx0_ne (by linear_combination h3 - hy3 - h0 * (y 0 * y 2))) with ⟨h10, h22⟩ | ⟨h12, h20⟩
    · exact ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, h10, h22]⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 0 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, h12, h20]⟩
  · rcases quad_roots_eq (a := x 1) (b := x 2) (c := y 0) (d := y 1) (by linear_combination h1 - h0)
        (mul_left_cancel₀ hx0_ne (by linear_combination h3 - hy3 - h0 * (y 0 * y 1))) with ⟨h10, h21⟩ | ⟨h11, h20⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, h10, h21]⟩
    · exact ⟨Equiv.swap 0 2, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def, h0, h11, h20]⟩

private def su3PermMat (σ : Equiv.Perm (Fin 3)) : CompactSU 3 :=
  let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let M : Mat3C := s • Matrix.of (fun i j => if j = σ i then (1 : ℂ) else 0)
  ⟨M, by
    have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
    have hs_star : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]; refine ⟨?_, ?_⟩
    · ext i k
      simp only [M, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_mul', hs_star, Matrix.one_apply]
      have hterm (j : Fin 3) : (s * if j = σ i then (1 : ℂ) else 0) * (s * star (if j = σ k then (1 : ℂ) else 0)) =
          if j = σ i then (if i = k then (1 : ℂ) else 0) else 0 := by
        by_cases hji : j = σ i
        · subst hji; by_cases hik : i = k; · subst hik; simp [hs_sq]
          · simp [show σ i ≠ σ k from fun h => hik (σ.injective h), hik]
        · simp [hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hperm : Matrix.of (fun i j : Fin 3 => if j = σ i then (1 : ℂ) else 0) = (1 : Mat3C).submatrix σ id := by
        ext i j; simp [Matrix.one_apply, eq_comm]
      rw [show M = s • ((1 : Mat3C).submatrix σ id) from congrArg (s • ·) hperm,
        Matrix.det_smul, Fintype.card_fin, Matrix.det_permute, Matrix.det_one, mul_one]
      calc s ^ 3 * s = (s * s) * (s * s) := by ring
        _ = 1 := by rw [hs_sq, mul_one]⟩

private lemma su3PermMat_conj_diagonal (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℂ) :
    (su3PermMat σ).1 * Matrix.diagonal x * (su3PermMat σ)⁻¹.1 = Matrix.diagonal (x ∘ σ) := by
  change (su3PermMat σ).1 * Matrix.diagonal x * star (su3PermMat σ).1 = Matrix.diagonal (x ∘ σ); ext i k
  simp only [su3PermMat, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, smul_eq_mul, star_mul', Function.comp_apply]
  set s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have hs_sq : s * s = 1 := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hs_star : star s = s := by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [s, h]
  have hinner (j : Fin 3) : (∑ l : Fin 3, (s * if l = σ i then (1 : ℂ) else 0) * if l = j then x l else 0) =
      if j = σ i then s * x (σ i) else 0 := by
    have ht (l : Fin 3) : (s * if l = σ i then (1 : ℂ) else 0) * (if l = j then x l else 0) =
        if l = σ i then (if j = σ i then s * x (σ i) else 0) else 0 := by
      by_cases hli : l = σ i
      · subst hli; by_cases hji : j = σ i; · subst hji; simp
        · simp [hji, Ne.symm hji]
      · simp [hli]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  have houter (j : Fin 3) : (if j = σ i then s * x (σ i) else 0) * (star s * star (if j = σ k then (1 : ℂ) else 0)) =
      if j = σ i then (if i = k then x (σ i) else 0) else 0 := by
    rw [hs_star]; by_cases hji : j = σ i
    · subst hji; by_cases hik : i = k
      · subst hik; simp only [ite_true, star_one, mul_one]; linear_combination x (σ i) * hs_sq
      · simp [show σ i ≠ σ k from fun h => hik (σ.injective h), hik]
    · simp [hji]
  simp_rw [houter, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Trace separation of conjugacy classes in `CompactSU 3`:**
two elements `U, W ∈ CompactSU 3` are conjugate in `CompactSU 3` iff `U.1.trace = W.1.trace`. -/
theorem su3_conj_iff_trace_eq (U W : CompactSU 3) :
    (∃ V : CompactSU 3, V * U * V⁻¹ = W) ↔ U.1.trace = W.1.trace := by
  constructor
  · rintro ⟨V, rfl⟩; exact (compactSU3_trace_conj V U).symm
  · intro htr
    obtain ⟨V₁, θ₁, θ₂, hV₁⟩ := su3_exists_conj_torus U
    obtain ⟨V₂, φ₁, φ₂, hV₂⟩ := su3_exists_conj_torus W
    have hT_tr : (su3Torus θ₁ θ₂).1.trace = (su3Torus φ₁ φ₂).1.trace := by
      rw [← hV₁, ← hV₂, compactSU3_trace_conj, compactSU3_trace_conj, htr]
    have h1 : su3TorusDiag θ₁ θ₂ 0 + su3TorusDiag θ₁ θ₂ 1 + su3TorusDiag θ₁ θ₂ 2 =
        su3TorusDiag φ₁ φ₂ 0 + su3TorusDiag φ₁ φ₂ 1 + su3TorusDiag φ₁ φ₂ 2 := by
      simpa [su3Torus, Matrix.trace, Fin.sum_univ_three] using hT_tr
    have h2 : su3TorusDiag θ₁ θ₂ 0 * su3TorusDiag θ₁ θ₂ 1 + su3TorusDiag θ₁ θ₂ 1 * su3TorusDiag θ₁ θ₂ 2 +
          su3TorusDiag θ₁ θ₂ 2 * su3TorusDiag θ₁ θ₂ 0 =
        su3TorusDiag φ₁ φ₂ 0 * su3TorusDiag φ₁ φ₂ 1 + su3TorusDiag φ₁ φ₂ 1 * su3TorusDiag φ₁ φ₂ 2 +
          su3TorusDiag φ₁ φ₂ 2 * su3TorusDiag φ₁ φ₂ 0 := by
      rw [su3TorusDiag_symm2_eq_star_trace, su3TorusDiag_symm2_eq_star_trace, hT_tr]
    obtain ⟨σ, hσ⟩ := cubic_roots_perm h1 h2 (su3TorusDiag_prod θ₁ θ₂) (su3TorusDiag_prod φ₁ φ₂)
    have hP : su3PermMat σ * su3Torus θ₁ θ₂ * (su3PermMat σ)⁻¹ = su3Torus φ₁ φ₂ := by
      apply Subtype.ext
      change (su3PermMat σ).1 * Matrix.diagonal (su3TorusDiag θ₁ θ₂) * (su3PermMat σ)⁻¹.1 =
        Matrix.diagonal (su3TorusDiag φ₁ φ₂)
      rw [su3PermMat_conj_diagonal]; congr 1; funext i; exact (hσ i).symm
    refine ⟨V₂⁻¹ * su3PermMat σ * V₁, ?_⟩
    calc (V₂⁻¹ * su3PermMat σ * V₁) * U * (V₂⁻¹ * su3PermMat σ * V₁)⁻¹
        = V₂⁻¹ * (su3PermMat σ * (V₁ * U * V₁⁻¹) * (su3PermMat σ)⁻¹) * V₂ := by group
      _ = V₂⁻¹ * (V₂ * W * V₂⁻¹) * V₂ := by rw [hV₁, hP, hV₂]
      _ = W := by group

/-! ### 4. Full-Group Characters, Pieri Rules, and Stone–Weierstrass Density -/

/-- The trivial character is identically `1` on `CompactSU 3`. -/
theorem su3_char_triv_group (U : CompactSU 3) : groupChar (su3GroupHarmonicRep 0 0) U = 1 := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  rw [← groupChar_conj (su3GroupHarmonicRep 0 0) V U, hV, su3_char_triv]
/-- The fundamental character on `CompactSU 3` equals the matrix trace: `χ_{1,0}(U) = tr(U)`. -/
theorem su3_char_fund_group (U : CompactSU 3) : groupChar (su3GroupHarmonicRep 1 0) U = U.1.trace := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  rw [← groupChar_conj (su3GroupHarmonicRep 1 0) V U, hV, su3_char_fund, ← compactSU3_trace_conj V U, hV]
  simp [su3Torus, su3TorusDiag, Matrix.trace, Fin.sum_univ_three]
/-- The antifundamental character on `CompactSU 3` equals `star (tr(U))`. -/
theorem su3_char_antifund_group (U : CompactSU 3) : groupChar (su3GroupHarmonicRep 0 1) U = star (U.1.trace) := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  rw [← groupChar_conj (su3GroupHarmonicRep 0 1) V U, hV, su3_char_antifund, ← compactSU3_trace_conj V U, hV]
  have htr : (su3Torus θ₁ θ₂).1.trace = Complex.exp ((θ₁ : ℂ) * Complex.I) + Complex.exp ((θ₂ : ℂ) * Complex.I) +
      Complex.exp (-(((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I)) := by simp [su3Torus, su3TorusDiag, Matrix.trace, Fin.sum_univ_three]
  rw [htr, Complex.star_def, map_add, map_add, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_conj]; simp [Complex.conj_I]
/-- Full-group fundamental Pieri rule on `CompactSU 3`. -/
theorem su3_pieri_fund_group (p q : ℕ) (U : CompactSU 3) :
    groupChar (su3GroupHarmonicRep p q) U * groupChar (su3GroupHarmonicRep 1 0) U =
      groupChar (su3GroupHarmonicRep (p + 1) q) U +
      (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) (q + 1)) U else 0) +
      (if 1 ≤ q then groupChar (su3GroupHarmonicRep p (q - 1)) U else 0) := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  have hc (r s : ℕ) : groupChar (su3GroupHarmonicRep r s) U = groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂) := by
    rw [← groupChar_conj (su3GroupHarmonicRep r s) V U, hV]
  rw [hc p q, hc 1 0, hc (p + 1) q, su3_pieri_fund p q θ₁ θ₂]; split_ifs <;> simp [hc]
/-- Full-group antifundamental Pieri rule on `CompactSU 3`. -/
theorem su3_pieri_antifund_group (p q : ℕ) (U : CompactSU 3) :
    groupChar (su3GroupHarmonicRep p q) U * groupChar (su3GroupHarmonicRep 0 1) U =
      groupChar (su3GroupHarmonicRep p (q + 1)) U +
      (if 1 ≤ q then groupChar (su3GroupHarmonicRep (p + 1) (q - 1)) U else 0) +
      (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) q) U else 0) := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := su3_exists_conj_torus U
  have hc (r s : ℕ) : groupChar (su3GroupHarmonicRep r s) U = groupChar (su3GroupHarmonicRep r s) (su3Torus θ₁ θ₂) := by
    rw [← groupChar_conj (su3GroupHarmonicRep r s) V U, hV]
  rw [hc p q, hc 0 1, hc p (q + 1), su3_pieri_antifund p q θ₁ θ₂]; split_ifs <;> simp [hc]

private abbrev su3CharSpan : Submodule ℂ (CompactSU 3 → ℂ) :=
  Submodule.span ℂ (Set.range fun pq : ℕ × ℕ => groupChar (su3GroupHarmonicRep pq.1 pq.2))

private lemma su3CharSpan_mul_of_gen (φ : CompactSU 3 → ℂ)
    (hgen : ∀ p q, (fun U => groupChar (su3GroupHarmonicRep p q) U * φ U) ∈ su3CharSpan)
    {h : CompactSU 3 → ℂ} (hh : h ∈ su3CharSpan) : (fun U => h U * φ U) ∈ su3CharSpan := by
  refine Submodule.span_induction (p := fun h _ => (fun U => h U * φ U) ∈ su3CharSpan) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨⟨p, q⟩, rfl⟩; exact hgen p q
  · rw [show (fun U => (0 : CompactSU 3 → ℂ) U * φ U) = 0 from funext fun _ => zero_mul _]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    rw [show (fun U => (f + g) U * φ U) = (fun U => f U * φ U) + (fun U => g U * φ U) from funext fun _ => add_mul _ _ _]
    exact Submodule.add_mem _ hf hg
  · intro c f _ hf
    rw [show (fun U => (c • f) U * φ U) = c • (fun U => f U * φ U) from funext fun U => mul_assoc c (f U) (φ U)]
    exact Submodule.smul_mem _ c hf

private lemma su3CharSpan_mul_trace {h : CompactSU 3 → ℂ} (hh : h ∈ su3CharSpan) :
    (fun U => h U * U.1.trace) ∈ su3CharSpan :=
  su3CharSpan_mul_of_gen (fun U => U.1.trace) (fun p q => by
    rw [show (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep p q) U * U.1.trace) =
        groupChar (su3GroupHarmonicRep (p + 1) q) +
        (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) (q + 1)) else 0) +
        (if 1 ≤ q then groupChar (su3GroupHarmonicRep p (q - 1)) else 0) from funext fun U => by
      rw [← su3_char_fund_group U, su3_pieri_fund_group]; split_ifs <;> simp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(p + 1, q), rfl⟩) ?_) ?_
    · split_ifs; exacts [Submodule.subset_span ⟨(p - 1, q + 1), rfl⟩, Submodule.zero_mem _]
    · split_ifs; exacts [Submodule.subset_span ⟨(p, q - 1), rfl⟩, Submodule.zero_mem _]) hh

private lemma su3CharSpan_mul_star_trace {h : CompactSU 3 → ℂ} (hh : h ∈ su3CharSpan) :
    (fun U => h U * star U.1.trace) ∈ su3CharSpan :=
  su3CharSpan_mul_of_gen (fun U => star U.1.trace) (fun p q => by
    rw [show (fun U : CompactSU 3 => groupChar (su3GroupHarmonicRep p q) U * star U.1.trace) =
        groupChar (su3GroupHarmonicRep p (q + 1)) +
        (if 1 ≤ q then groupChar (su3GroupHarmonicRep (p + 1) (q - 1)) else 0) +
        (if 1 ≤ p then groupChar (su3GroupHarmonicRep (p - 1) q) else 0) from funext fun U => by
      rw [← su3_char_antifund_group U, su3_pieri_antifund_group]; split_ifs <;> simp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span ⟨(p, q + 1), rfl⟩) ?_) ?_
    · split_ifs; exacts [Submodule.subset_span ⟨(p + 1, q - 1), rfl⟩, Submodule.zero_mem _]
    · split_ifs; exacts [Submodule.subset_span ⟨(p - 1, q), rfl⟩, Submodule.zero_mem _]) hh

private lemma su3CharSpan_trace_monomial (a b : ℕ) :
    (fun U : CompactSU 3 => U.1.trace ^ a * star U.1.trace ^ b) ∈ su3CharSpan := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      rw [show (fun U : CompactSU 3 => U.1.trace ^ 0 * star U.1.trace ^ 0) =
        groupChar (su3GroupHarmonicRep 0 0) from funext fun U => by simp [su3_char_triv_group]]
      exact Submodule.subset_span ⟨(0, 0), rfl⟩
    | succ b ih =>
      rw [show (fun U : CompactSU 3 => U.1.trace ^ 0 * star U.1.trace ^ (b + 1)) =
        fun U => (U.1.trace ^ 0 * star U.1.trace ^ b) * star U.1.trace from funext fun U => by simp [pow_succ]]
      exact su3CharSpan_mul_star_trace ih
  | succ a ih =>
    rw [show (fun U : CompactSU 3 => U.1.trace ^ (a + 1) * star U.1.trace ^ b) =
      fun U => (U.1.trace ^ a * star U.1.trace ^ b) * U.1.trace from funext fun U => by ring]
    exact su3CharSpan_mul_trace ih

private abbrev su3TraceRange : Set ℂ := Set.range (fun U : CompactSU 3 => U.1.trace)
private lemma continuous_su3Trace : Continuous (fun U : CompactSU 3 => U.1.trace) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
private instance compactSpace_su3TraceRange : CompactSpace su3TraceRange :=
  isCompact_iff_compactSpace.mp (isCompact_range continuous_su3Trace)
private def traceCoord : C(su3TraceRange, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
private def traceMonomial (ab : ℕ × ℕ) : C(su3TraceRange, ℂ) := traceCoord ^ ab.1 * star traceCoord ^ ab.2
private abbrev tracePolySubmodule : Submodule ℂ C(su3TraceRange, ℂ) := Submodule.span ℂ (Set.range traceMonomial)

private def tracePolyStarSubalgebra : StarSubalgebra ℂ C(su3TraceRange, ℂ) where
  carrier := tracePolySubmodule
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ => x * y ∈ tracePolySubmodule) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      refine Submodule.span_induction (p := fun y _ => traceMonomial (a, b) * y ∈ tracePolySubmodule) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨⟨c, d⟩, rfl⟩
        rw [show traceMonomial (a, b) * traceMonomial (c, d) = traceMonomial (a + c, b + d) by
          ext z; simp only [traceMonomial, ContinuousMap.mul_apply, ContinuousMap.pow_apply, pow_add]; ring]
        exact Submodule.subset_span ⟨(a + c, b + d), rfl⟩
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    · simp
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
  one_mem' := by
    rw [show (1 : C(su3TraceRange, ℂ)) = traceMonomial (0, 0) by ext z; simp [traceMonomial]]
    exact Submodule.subset_span ⟨(0, 0), rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    rw [show (algebraMap ℂ C(su3TraceRange, ℂ)) c = c • traceMonomial (0, 0) by ext z; simp [traceMonomial]]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 0), rfl⟩)
  star_mem' {x} hx := by
    refine Submodule.span_induction (p := fun x _ => star x ∈ tracePolySubmodule) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      rw [show star (traceMonomial (a, b)) = traceMonomial (b, a) by
        ext z; simp only [traceMonomial, ContinuousMap.star_apply, ContinuousMap.mul_apply,
          ContinuousMap.pow_apply, star_mul', star_pow, star_star, mul_comm]]
      exact Submodule.subset_span ⟨(b, a), rfl⟩
    · simp
    · intro u v _ _ hu hv; rw [star_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [star_smul]; exact Submodule.smul_mem _ (star c) hu

private lemma tracePolyStarSubalgebra_separatesPoints : tracePolyStarSubalgebra.SeparatesPoints := fun x y hxy =>
  ⟨traceCoord, ⟨traceCoord, show traceCoord ∈ tracePolySubmodule from by
      rw [show traceCoord = traceMonomial (1, 0) by ext z; simp [traceMonomial]]
      exact Submodule.subset_span ⟨(1, 0), rfl⟩, rfl⟩,
    fun h => hxy (Subtype.ext h)⟩

private lemma tracePoly_pullback_mem_su3CharSpan {g : C(su3TraceRange, ℂ)} (hg : g ∈ tracePolyStarSubalgebra) :
    (fun U : CompactSU 3 => g ⟨U.1.trace, ⟨U, rfl⟩⟩) ∈ su3CharSpan := by
  change g ∈ tracePolySubmodule at hg
  refine Submodule.span_induction (p := fun g _ => (fun U : CompactSU 3 => g ⟨U.1.trace, ⟨U, rfl⟩⟩) ∈ su3CharSpan) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨ab, rfl⟩; exact su3CharSpan_trace_monomial ab.1 ab.2
  · exact Submodule.zero_mem su3CharSpan
  · intro u v _ _ hu hv; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; exact Submodule.smul_mem _ c hu

/-- **Stone–Weierstrass Uniform Approximation of Continuous Class Functions on `CompactSU 3`:**
every continuous class function `f : CompactSU 3 → ℂ` can be uniformly approximated within any
`ε > 0` by a finite `ℂ`-linear combination of irreducible `SU(3)` characters
`groupChar (su3GroupHarmonicRep p q)`. -/
theorem su3_class_function_uniform_approx_by_characters
    (f : CompactSU 3 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
      ∀ U : CompactSU 3,
        ‖f U - ∑ pq ∈ S, c pq * groupChar (su3GroupHarmonicRep pq.1 pq.2) U‖ < ε := by
  let π : CompactSU 3 → su3TraceRange := fun U => ⟨U.1.trace, ⟨U, rfl⟩⟩
  have hπ_cont : Continuous π := continuous_su3Trace.subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π :=
    hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : su3TraceRange → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ U : CompactSU 3, fbar (π U) = f U := fun U => by
    obtain ⟨V, hV⟩ := (su3_conj_iff_trace_eq U (π U).2.choose).mpr (π U).2.choose_spec.symm
    change f (π U).2.choose = f U; rw [← hV, hclass]
  let F : C(su3TraceRange, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    tracePolyStarSubalgebra tracePolyStarSubalgebra_separatesPoints
  have hF_mem : F ∈ closure (tracePolyStarSubalgebra : Set C(su3TraceRange, ℂ)) :=
    show F ∈ tracePolyStarSubalgebra.topologicalClosure from htop.symm ▸ trivial
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hF_mem ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (tracePoly_pullback_mem_su3CharSpan hg_mem)
  refine ⟨c.support, fun pq => c pq, fun U => ?_⟩
  have hsum : (∑ pq ∈ c.support, c pq * groupChar (su3GroupHarmonicRep pq.1 pq.2) U) = g (π U) := by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc U
  rw [hsum, ← hfbar_comp U]
  calc ‖fbar (π U) - g (π U)‖ = ‖(F - g) (π U)‖ := rfl
    _ ≤ ‖F - g‖ := ContinuousMap.norm_coe_le_norm (F - g) (π U)
    _ = dist F g := (dist_eq_norm F g).symm
    _ < ε := hg_dist

/-! ### 5. Sanity Checks and Master Summary Theorem -/

/-- Non-vacuity and separation sanity checks for `CompactSU 3`:
1. `su3HaarMeasure Set.univ = 1`.
2. `su3CenterOmega` is not conjugate to `1` in `CompactSU 3` (traces `3 ω ≠ 3`).
3. Fundamental and antifundamental full-group characters agree with `tr` and `star tr` at `1`. -/
theorem compact_su3_conjugacy_and_density_sanity :
    su3HaarMeasure Set.univ = 1 ∧
    ¬ (∃ V : CompactSU 3, V * su3CenterOmega * V⁻¹ = 1) ∧
    groupChar (su3GroupHarmonicRep 1 0) 1 = 3 ∧
    groupChar (su3GroupHarmonicRep 0 1) 1 = 3 := by
  refine ⟨measure_univ, ?_, ?_, ?_⟩
  · rw [su3_conj_iff_trace_eq]; intro h
    have h1 : su3CenterOmega.1.trace = 3 * su3Omega := by rw [su3CenterOmega_val]; simp [Matrix.trace]
    have h2 : (1 : CompactSU 3).1.trace = 3 := by simp [Matrix.trace]
    rw [h1, h2] at h
    exact su3Omega_ne_one (mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) (by linear_combination h))
  · rw [su3_char_fund_group]; simp [Matrix.trace]
  · rw [su3_char_antifund_group]; simp [Matrix.trace]

/-- Master summary theorem for compact `SU(3)` Haar measure uniqueness, maximal-torus conjugacy,
characteristic polynomial, trace separation of conjugacy classes, and Stone–Weierstrass character
density. -/
theorem compact_su3_conjugacy_and_density_master :
    (∀ μ : Measure (CompactSU 3), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] →
      μ = su3HaarMeasure) ∧
    (∀ U : CompactSU 3, ∃ (V : CompactSU 3) (θ₁ θ₂ : ℝ), V * U * V⁻¹ = su3Torus θ₁ θ₂) ∧
    (∀ U : CompactSU 3, U.1.charpoly =
      Polynomial.X ^ 3 - Polynomial.C U.1.trace * Polynomial.X ^ 2 +
      Polynomial.C (star U.1.trace) * Polynomial.X - 1) ∧
    (∀ U W : CompactSU 3, (∃ V : CompactSU 3, V * U * V⁻¹ = W) ↔ U.1.trace = W.1.trace) ∧
    (∀ (f : CompactSU 3 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∀ {ε : ℝ}, 0 < ε → ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ),
        ∀ U : CompactSU 3,
          ‖f U - ∑ pq ∈ S, c pq * groupChar (su3GroupHarmonicRep pq.1 pq.2) U‖ < ε) :=
  ⟨fun μ _ _ => su3HaarMeasure_unique μ, su3_exists_conj_torus, su3_charpoly_eq,
    su3_conj_iff_trace_eq, fun f hcont hclass {_} hε =>
      su3_class_function_uniform_approx_by_characters f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie