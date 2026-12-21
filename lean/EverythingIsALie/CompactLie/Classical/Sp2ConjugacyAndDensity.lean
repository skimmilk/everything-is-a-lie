/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.Sp2Characters
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `Sp(2) = Spin(5)` Haar Measure, Maximal-Torus Conjugacy, and Character Density

Establishes the bi-invariant Haar probability measure `sp2HaarMeasure` on `CompactSp 2`,
all-`Sp(2)` maximal-torus conjugacy via the quaternionic symplectic spectral theorem,
conjugacy separation by `(sp2FundChar, sp2VecChar)` with explicit Weyl conjugators,
full-group continuous class characters `sp2ClassChar a b` matching `sp2Char a b` on
`sp2Torus`, and Stone–Weierstrass uniform approximation of continuous class functions.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators InnerProductSpace ENNReal
open MeasureTheory TopologicalSpace
noncomputable section

private abbrev Idx4 := Fin 2 ⊕ Fin 2
private abbrev Mat4S := Matrix Idx4 Idx4 ℂ
private abbrev C4 := EuclideanSpace ℂ Idx4
private abbrev J2 : Mat4S := Matrix.J (Fin 2) ℂ
private abbrev cis (k : ℤ) (θ : ℝ) : ℂ := Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)

private lemma cis_mul (a b : ℤ) (t : ℝ) : cis a t * cis b t = cis (a + b) t := by unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
private lemma cis_add_inv_eq_cos (θ : ℝ) : cis 1 θ + cis (-1) θ = 2 * (Real.cos θ : ℂ) := by rw [Complex.ofReal_cos, Complex.cos]; unfold cis; simp; ring
/-! ### 1. Compact Topology and Bi-Invariant Haar Measure on `CompactSp 2` -/
private lemma continuous_mat_entry {X : Type*} [TopologicalSpace X] {f : X → Mat4S} (hf : Continuous f) (i j : Idx4) :
    Continuous (fun x => f x i j) := (continuous_apply j).comp ((continuous_apply i).comp hf)
private lemma continuous_mat_mul {X : Type*} [TopologicalSpace X] {f g : X → Mat4S} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x) := continuous_pi fun i => continuous_pi fun j => by
  simp only [Matrix.mul_apply]; exact continuous_finsetSum _ fun k _ => (continuous_mat_entry hf i k).mul (continuous_mat_entry hg k j)
/-- `CompactSp 2` is a topological group. -/
instance instIsTopologicalGroupCompactSp2 : IsTopologicalGroup (CompactSp 2) where
  continuous_mul := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_mat_mul (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)) (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => continuous_star.comp (continuous_mat_entry (continuous_subtype_val.comp continuous_subtype_val) j i)
/-- `CompactSp 2` is compact as a closed subset of the compact unitary group `U(4)`. -/
instance compactSp2_compactSpace : CompactSpace (CompactSp 2) := by
  have hval : Continuous (fun U : Matrix.unitaryGroup Idx4 ℂ => U.1) := continuous_subtype_val
  have htr : Continuous (fun U : Matrix.unitaryGroup Idx4 ℂ => U.1ᵀ) := continuous_pi fun i => continuous_pi fun j => continuous_mat_entry hval j i
  exact isCompact_iff_compactSpace.mp (isClosed_eq (continuous_mat_mul (continuous_mat_mul htr continuous_const) hval) continuous_const : IsClosed {U : Matrix.unitaryGroup Idx4 ℂ | U.1ᵀ * J2 * U.1 = J2}).isCompact

instance instSecondCountableTopologyCompactSp2 : SecondCountableTopology (CompactSp 2) := by
  have : SecondCountableTopology Mat4S := (inferInstance : SecondCountableTopology (Idx4 → Idx4 → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup Idx4 ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instMeasurableSpaceCompactSp2 : MeasurableSpace (CompactSp 2) := borel (CompactSp 2)
instance instBorelSpaceCompactSp2 : BorelSpace (CompactSp 2) := ⟨rfl⟩

private def sp2UnivPositiveCompact : PositiveCompacts (CompactSp 2) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSp 2`. -/
def sp2HaarMeasure : Measure (CompactSp 2) := Measure.haarMeasure sp2UnivPositiveCompact
instance sp2HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure sp2HaarMeasure := Measure.isHaarMeasure_haarMeasure sp2UnivPositiveCompact
instance sp2HaarMeasure_isProbability : IsProbabilityMeasure sp2HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem sp2HaarMeasure_unique (μ : Measure (CompactSp 2)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = sp2HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ sp2HaarMeasure

instance sp2HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant sp2HaarMeasure := ⟨fun g => by
  let μ' : Measure (CompactSp 2) := Measure.map (· * g) sp2HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) sp2HaarMeasure) = Measure.map (· * g) sp2HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSp 2 => h * (x * g)) sp2HaarMeasure = _
    rw [show (fun x : CompactSp 2 => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact sp2HaarMeasure_unique μ'⟩

/-- The maximal torus parametrization `ℝ × ℝ → CompactSp 2` is continuous. -/
theorem continuous_sp2Torus : Continuous fun p : ℝ × ℝ => sp2Torus p.1 p.2 := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun j => ?_))
  change Continuous (fun p : ℝ × ℝ => Matrix.diagonal (sp2TorusDiag p.1 p.2) i j)
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]
    have hce (k : ℤ) (g : ℝ × ℝ → ℝ) (hg : Continuous g) : Continuous (fun p : ℝ × ℝ => cis k (g p)) :=
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp hg)).mul continuous_const)
    fin_cases i; exacts [hce 1 Prod.fst continuous_fst, hce 1 Prod.snd continuous_snd, hce (-1) Prod.fst continuous_fst, hce (-1) Prod.snd continuous_snd]
  · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuous_const

/-! ### 2. Quaternionic Symplectic Spectral Theorem and Maximal-Torus Conjugacy -/

private lemma J2_mul_self : J2 * J2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J2, Matrix.J, Matrix.mul_apply]
private lemma J2_transpose : J2ᵀ = -J2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [J2, Matrix.J]
private lemma star_J2_mulVec (v : Idx4 → ℂ) : star (J2 *ᵥ v) = J2 *ᵥ star v := by
  have hs (i j : Idx4) : star (J2 i j) = J2 i j := by fin_cases i <;> fin_cases j <;> simp [J2, Matrix.J]
  ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', hs, mul_comm]

private def qSigma (v : C4) : C4 := WithLp.toLp 2 (J2 *ᵥ star v.ofLp)
private lemma qSigma_smul (c : ℂ) (v : C4) : qSigma (c • v) = star c • qSigma v := by
  apply WithLp.ofLp_injective; ext i; simp only [qSigma, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_smul]; rw [Matrix.mulVec_smul]; rfl
private lemma qSigma_qSigma (v : C4) : qSigma (qSigma v) = -v := by
  apply WithLp.ofLp_injective; simp only [qSigma, WithLp.ofLp_toLp, WithLp.ofLp_neg, star_J2_mulVec, star_star, Matrix.mulVec_mulVec, J2_mul_self, Matrix.neg_mulVec, Matrix.one_mulVec]
private lemma inner_qSigma (x y : C4) : ⟪qSigma x, qSigma y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hJTJ : J2ᵀ * J2 = 1 := by rw [J2_transpose, Matrix.neg_mul, J2_mul_self, neg_neg]
  simp only [qSigma, EuclideanSpace.inner_eq_star_dotProduct, star_J2_mulVec, star_star]
  rw [dotProduct_comm (J2 *ᵥ star y.ofLp), Matrix.dotProduct_mulVec,
    show (J2 *ᵥ x.ofLp) ᵥ* J2 = x.ofLp ᵥ* (J2ᵀ * J2) by rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul], hJTJ, Matrix.vecMul_one, dotProduct_comm]
private lemma norm_qSigma (x : C4) : ‖qSigma x‖ = ‖x‖ := by
  have h := inner_qSigma x x; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr : ‖qSigma x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (qSigma x), norm_nonneg x]
private lemma inner_self_qSigma (x : C4) : ⟪x, qSigma x⟫_ℂ = 0 := by
  have h := inner_qSigma (qSigma x) x; rw [qSigma_qSigma, inner_neg_left] at h; linear_combination -h / 2

private lemma sp2_isometry (U : CompactSp 2) (x y : C4) :
    ⟪Matrix.toEuclideanLin U.1.1 x, Matrix.toEuclideanLin U.1.1 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hHU : U.1.1ᴴ * U.1.1 = 1 := U.1.2.1; simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [dotProduct_comm (U.1.1 *ᵥ y.ofLp), dotProduct_comm y.ofLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHU, Matrix.vecMul_one]

private lemma sp2_comm_qSigma (U : CompactSp 2) (v : C4) :
    Matrix.toEuclideanLin U.1.1 (qSigma v) = qSigma (Matrix.toEuclideanLin U.1.1 v) := by
  apply WithLp.ofLp_injective; simp only [qSigma, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hHT : U.1.1ᵀ * U.1.1ᴴᵀ = 1 := by rw [← Matrix.transpose_mul, show U.1.1ᴴ * U.1.1 = 1 from U.1.2.1, Matrix.transpose_one]
  have hUJ : U.1.1 * J2 = J2 * U.1.1ᴴᵀ := by
    calc U.1.1 * J2 = U.1.1 * J2 * (U.1.1ᵀ * U.1.1ᴴᵀ) := by rw [hHT, Matrix.mul_one]
      _ = (U.1.1 * J2 * U.1.1ᵀ) * U.1.1ᴴᵀ := by simp only [Matrix.mul_assoc]
      _ = J2 * U.1.1ᴴᵀ := by rw [compactSp_mul_J_transpose U]
  have hstar : star (U.1.1 *ᵥ v.ofLp) = U.1.1ᴴᵀ *ᵥ star v.ofLp := by
    ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  rw [hUJ, hstar, Matrix.mulVec_mulVec]

private lemma exists_unit_eigenvector_of_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →ₗ[ℂ] E) (hT : ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) : ∃ (v : E) (μ : ℂ), ‖v‖ = 1 ∧ ‖μ‖ = 1 ∧ T v = μ • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T; obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hpos : (0 : ℝ) < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne; let v : E := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  have hv_norm : ‖v‖ = 1 := by simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]; exact inv_mul_cancel₀ hpos.ne'
  have hv_eig : T v = μ • v := by rw [map_smul, Module.End.mem_eigenspace_iff.mp hv₀_mem, smul_comm]
  have hμ_unit : μ * star μ = 1 := by have h := hT v v; rw [hv_eig, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at h; simpa [mul_comm] using h
  have hμ_sq : ‖μ‖ ^ 2 = 1 := by have hre := congrArg Complex.re hμ_unit; rwa [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  exact ⟨v, μ, hv_norm, by nlinarith [norm_nonneg μ], hv_eig⟩

/-- Every element `U ∈ CompactSp 2` is conjugate in `CompactSp 2` to `sp2Torus θ₁ θ₂`. -/
theorem sp2_exists_conj_torus (U : CompactSp 2) :
    ∃ (V : CompactSp 2) (θ₁ θ₂ : ℝ), V * U * V⁻¹ = sp2Torus θ₁ θ₂ := by
  let T : C4 →ₗ[ℂ] C4 := Matrix.toEuclideanLin U.1.1; have hT : ∀ x y : C4, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := sp2_isometry U
  obtain ⟨v₁, μ₁, hv₁_norm, hμ₁_norm, hv₁_eig⟩ := exists_unit_eigenvector_of_isometry T hT
  let w₁ : C4 := qSigma v₁; have hw₁_norm : ‖w₁‖ = 1 := by rw [norm_qSigma, hv₁_norm]
  have hw₁_eig : T w₁ = star μ₁ • w₁ := by rw [sp2_comm_qSigma, hv₁_eig, qSigma_smul]
  have hμ₁_ne : μ₁ ≠ 0 := fun h => zero_ne_one (by rwa [h, norm_zero] at hμ₁_norm)
  let S : Submodule ℂ C4 := Submodule.span ℂ ({v₁, w₁} : Set C4); let W : Submodule ℂ C4 := Sᗮ
  have hmemW (x : C4) : x ∈ W ↔ ⟪v₁, x⟫_ℂ = 0 ∧ ⟪w₁, x⟫_ℂ = 0 := by
    simp only [W, S, Submodule.mem_orthogonal, Submodule.mem_span_pair]
    refine ⟨fun h => ⟨h v₁ ⟨1, 0, by simp⟩, h w₁ ⟨0, 1, by simp⟩⟩, fun ⟨h1, h2⟩ y ⟨a, b, hy⟩ => ?_⟩
    rw [← hy, inner_add_left, inner_smul_left, inner_smul_left, h1, h2, mul_zero, mul_zero, add_zero]
  have hTW : ∀ x ∈ W, T x ∈ W := fun x hx => by
    rw [hmemW] at hx ⊢
    exact ⟨(mul_eq_zero.mp (by simpa [hv₁_eig, inner_smul_left, hx.1] using hT v₁ x)).resolve_left (by simp [hμ₁_ne]),
      (mul_eq_zero.mp (by simpa [hw₁_eig, inner_smul_left, hx.2] using hT w₁ x)).resolve_left (by simp [hμ₁_ne])⟩
  have hσW : ∀ x ∈ W, qSigma x ∈ W := fun x hx => by
    rw [hmemW] at hx ⊢
    exact ⟨neg_eq_zero.mp (by have h1 := inner_qSigma w₁ x; rwa [show qSigma w₁ = -v₁ from qSigma_qSigma v₁, inner_neg_left,
        show ⟪x, w₁⟫_ℂ = 0 by rw [← inner_conj_symm, hx.2, map_zero]] at h1),
      by have h1 := inner_qSigma v₁ x; rwa [show ⟪x, v₁⟫_ℂ = 0 by rw [← inner_conj_symm, hx.1, map_zero]] at h1⟩
  have hfinW : 0 < Module.finrank ℂ W := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S; have h4 : Module.finrank ℂ C4 = 4 := by simp [C4, Idx4, finrank_euclideanSpace]
    have hS : Module.finrank ℂ S ≤ 2 := (finrank_span_le_card (R := ℂ) ({v₁, w₁} : Set C4)).trans <| by
      have : (({v₁, w₁} : Set C4).toFinset).card ≤ 2 := by rw [Set.toFinset_insert, Set.toFinset_singleton]; exact (Finset.card_insert_le _ _).trans (by norm_num)
      simpa using this
    change Module.finrank ℂ S + Module.finrank ℂ W = Module.finrank ℂ C4 at hadd; omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hfinW
  obtain ⟨v₂s, μ₂, hv₂_norm, hμ₂_norm, hv₂_eig⟩ := exists_unit_eigenvector_of_isometry (T.restrict hTW) (fun x y => hT x.1 y.1)
  let v₂ : C4 := v₂s.1; let w₂ : C4 := qSigma v₂
  have hv₂_norm' : ‖v₂‖ = 1 := hv₂_norm; have hw₂_norm : ‖w₂‖ = 1 := by rw [norm_qSigma]; exact hv₂_norm'
  have hv₂_eig' : T v₂ = μ₂ • v₂ := congrArg Subtype.val hv₂_eig; have hw₂_eig : T w₂ = star μ₂ • w₂ := by rw [sp2_comm_qSigma, hv₂_eig', qSigma_smul]
  let basis : Idx4 → C4 | Sum.inl ⟨0, _⟩ => v₁ | Sum.inl ⟨1, _⟩ => v₂ | Sum.inr ⟨0, _⟩ => w₁ | Sum.inr ⟨1, _⟩ => w₂
  let d : Idx4 → ℂ | Sum.inl ⟨0, _⟩ => μ₁ | Sum.inl ⟨1, _⟩ => μ₂ | Sum.inr ⟨0, _⟩ => star μ₁ | Sum.inr ⟨1, _⟩ => star μ₂
  have horth : ∀ i j : Idx4, ⟪basis i, basis j⟫_ℂ = if i = j then 1 else 0 := by
    have hv₁w₁ : ⟪v₁, w₁⟫_ℂ = 0 := inner_self_qSigma v₁; have hv₂w₂ : ⟪v₂, w₂⟫_ℂ = 0 := inner_self_qSigma v₂
    have hv₁v₂ := ((hmemW v₂).mp v₂s.2).1; have hw₁v₂ := ((hmemW v₂).mp v₂s.2).2
    have hv₁w₂ := ((hmemW w₂).mp (hσW v₂ v₂s.2)).1; have hw₁w₂ := ((hmemW w₂).mp (hσW v₂ v₂s.2)).2
    have hsym (a b : C4) (h : ⟪a, b⟫_ℂ = 0) : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
    intro i j; fin_cases i <;> fin_cases j <;> simp [basis, hv₁_norm, hv₂_norm', hw₁_norm, hw₂_norm, hv₁w₁, hsym _ _ hv₁w₁,
      hv₂w₂, hsym _ _ hv₂w₂, hv₁v₂, hsym _ _ hv₁v₂, hw₁v₂, hsym _ _ hw₁v₂, hv₁w₂, hsym _ _ hv₁w₂, hw₁w₂, hsym _ _ hw₁w₂]
  let Qm : Mat4S := Matrix.of fun i j => (basis j).ofLp i
  have hQHQ : Qmᴴ * Qm = 1 := by
    ext j k; rw [show (Qmᴴ * Qm) j k = ⟪basis j, basis k⟫_ℂ by
      simp only [Qm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _, horth, Matrix.one_apply]
  have hQ_symp : Qmᵀ * J2 * Qm = J2 := by
    ext j k
    have hjk : (Qmᵀ * J2 * Qm) j k = ⟪qSigma (basis k), basis j⟫_ℂ := by
      rw [Matrix.mul_assoc]; simp only [Qm, qSigma, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_J2_mulVec, star_star]
    have hσb : ∀ k : Idx4, qSigma (basis k) = match k with
        | Sum.inl ⟨0, _⟩ => basis (Sum.inr 0) | Sum.inl ⟨1, _⟩ => basis (Sum.inr 1) | Sum.inr ⟨0, _⟩ => -basis (Sum.inl 0) | Sum.inr ⟨1, _⟩ => -basis (Sum.inl 1) :=
      fun k => by fin_cases k <;> simp [basis, w₁, w₂, qSigma_qSigma]
    rw [hjk]; fin_cases j <;> fin_cases k <;> (simp only [hσb, inner_neg_left, horth]; simp [J2, Matrix.J])
  let Q : CompactSp 2 := ⟨⟨Qm, Matrix.mem_unitaryGroup_iff'.mpr hQHQ⟩, hQ_symp⟩
  have hUQ : U.1.1 * Qm = Qm * Matrix.diagonal d := by
    ext i j; rw [Matrix.mul_diagonal]
    have heig : T (basis j) = d j • basis j := by fin_cases j <;> simp [basis, d, hv₁_eig, hv₂_eig', hw₁_eig, hw₂_eig]
    simpa [Qm, T, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrArg (fun z : C4 => z.ofLp i) heig
  let θ₁ : ℝ := Complex.arg μ₁; let θ₂ : ℝ := Complex.arg μ₂
  have hμ1 : cis 1 θ₁ = μ₁ := by simpa [cis, θ₁, hμ₁_norm] using Complex.norm_mul_exp_arg_mul_I μ₁
  have hμ2 : cis 1 θ₂ = μ₂ := by simpa [cis, θ₂, hμ₂_norm] using Complex.norm_mul_exp_arg_mul_I μ₂
  have hst (θ : ℝ) (μ : ℂ) (h : cis 1 θ = μ) : cis (-1) θ = star μ := by rw [← h, Complex.star_def]; unfold cis; rw [← Complex.exp_conj]; simp [Complex.conj_I]
  have hd_eq : d = sp2TorusDiag θ₁ θ₂ := funext fun i => by fin_cases i; exacts [hμ1.symm, hμ2.symm, (hst θ₁ μ₁ hμ1).symm, (hst θ₂ μ₂ hμ2).symm]
  refine ⟨Q⁻¹, θ₁, θ₂, Subtype.ext <| Subtype.ext ?_⟩
  change (Q⁻¹).1.1 * U.1.1 * (Q⁻¹⁻¹).1.1 = Matrix.diagonal (sp2TorusDiag θ₁ θ₂)
  rw [show (Q⁻¹).1.1 = Qmᴴ from rfl, show (Q⁻¹⁻¹).1.1 = Qm by rw [inv_inv], Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, hQHQ, Matrix.one_mul, hd_eq]

/-! ### 3. Fundamental/Vector Characters, Explicit Weyl Conjugators, and Conjugacy Separation -/

/-- Fundamental `4`-dimensional character `χ₁(U) = Tr(U)` on `CompactSp 2`. -/
def sp2FundChar (U : CompactSp 2) : ℂ := Matrix.trace U.1.1
/-- Vector `5`-dimensional character `χ₂(U) = ((Tr U)² - Tr(U²)) / 2 - 1` on `CompactSp 2`. -/
def sp2VecChar (U : CompactSp 2) : ℂ := ((Matrix.trace U.1.1) ^ 2 - Matrix.trace (U.1.1 * U.1.1)) / 2 - 1

theorem continuous_sp2FundChar : Continuous sp2FundChar := by
  change Continuous (fun U : CompactSp 2 => ∑ i : Idx4, U.1.1 i i)
  exact continuous_finsetSum _ fun i _ => continuous_mat_entry (continuous_subtype_val.comp continuous_subtype_val) i i
theorem continuous_sp2VecChar : Continuous sp2VecChar := by
  have hM : Continuous (fun U : CompactSp 2 => U.1.1) := continuous_subtype_val.comp continuous_subtype_val
  exact (((continuous_sp2FundChar.pow 2).sub (continuous_finsetSum _ fun i _ => continuous_mat_entry (continuous_mat_mul hM hM) i i)).div_const 2).sub continuous_const

theorem sp2FundChar_conj (V U : CompactSp 2) : sp2FundChar (V * U * V⁻¹) = sp2FundChar U := by
  change (V.1.1 * U.1.1 * V⁻¹.1.1).trace = U.1.1.trace; rw [Matrix.trace_mul_cycle, show V⁻¹.1.1 * V.1.1 = 1 from V.1.2.1, Matrix.one_mul]
theorem sp2VecChar_conj (V U : CompactSp 2) : sp2VecChar (V * U * V⁻¹) = sp2VecChar U := by
  have h1 : V⁻¹.1.1 * V.1.1 = 1 := V.1.2.1
  have hsq : (V * U * V⁻¹).1.1 * (V * U * V⁻¹).1.1 = V.1.1 * (U.1.1 * U.1.1) * V⁻¹.1.1 := by
    change (V.1.1 * U.1.1 * V⁻¹.1.1) * (V.1.1 * U.1.1 * V⁻¹.1.1) = _
    calc (V.1.1 * U.1.1 * V⁻¹.1.1) * (V.1.1 * U.1.1 * V⁻¹.1.1) = V.1.1 * U.1.1 * (V⁻¹.1.1 * V.1.1) * U.1.1 * V⁻¹.1.1 := by simp only [Matrix.mul_assoc]
      _ = V.1.1 * (U.1.1 * U.1.1) * V⁻¹.1.1 := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  unfold sp2VecChar; rw [show (V * U * V⁻¹).1.1.trace = U.1.1.trace from sp2FundChar_conj V U, hsq, Matrix.trace_mul_cycle, h1, Matrix.one_mul]

theorem sp2FundChar_torus (θ₁ θ₂ : ℝ) : sp2FundChar (sp2Torus θ₁ θ₂) = 2 * (Real.cos θ₁ : ℂ) + 2 * (Real.cos θ₂ : ℂ) := by
  have htr : sp2FundChar (sp2Torus θ₁ θ₂) = cis 1 θ₁ + cis (-1) θ₁ + (cis 1 θ₂ + cis (-1) θ₂) := by
    simp only [sp2FundChar, sp2Torus, sp2TorusDiag, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  rw [htr, cis_add_inv_eq_cos, cis_add_inv_eq_cos]
theorem sp2VecChar_torus (θ₁ θ₂ : ℝ) : sp2VecChar (sp2Torus θ₁ θ₂) = 4 * (Real.cos θ₁ : ℂ) * (Real.cos θ₂ : ℂ) + 1 := by
  have hsq : ((sp2Torus θ₁ θ₂).1.1 * (sp2Torus θ₁ θ₂).1.1).trace = sp2FundChar (sp2Torus (θ₁ + θ₁) (θ₂ + θ₂)) :=
    congrArg Matrix.trace <| congrArg (fun U : CompactSp 2 => U.1.1) (sp2Torus_add θ₁ θ₂ θ₁ θ₂).symm
  have h2c (θ : ℝ) : (Real.cos (θ + θ) : ℂ) = 2 * (Real.cos θ : ℂ) ^ 2 - 1 := by rw [show θ + θ = 2 * θ by ring, Real.cos_two_mul]; push_cast; ring
  unfold sp2VecChar; rw [show (sp2Torus θ₁ θ₂).1.1.trace = sp2FundChar (sp2Torus θ₁ θ₂) from rfl, hsq, sp2FundChar_torus, sp2FundChar_torus, h2c θ₁, h2c θ₂]; ring

theorem sp2FundChar_star (U : CompactSp 2) : star (sp2FundChar U) = sp2FundChar U := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := sp2_exists_conj_torus U
  rw [← sp2FundChar_conj V U, hV, sp2FundChar_torus, Complex.star_def]; simp only [map_add, map_mul, map_ofNat, Complex.conj_ofReal]
theorem sp2VecChar_star (U : CompactSp 2) : star (sp2VecChar U) = sp2VecChar U := by
  obtain ⟨V, θ₁, θ₂, hV⟩ := sp2_exists_conj_torus U
  rw [← sp2VecChar_conj V U, hV, sp2VecChar_torus, Complex.star_def]; simp only [map_add, map_mul, map_one, map_ofNat, Complex.conj_ofReal]

private def mkBlockSp2 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (hU : Matrix.fromBlocks A B C D * (Matrix.fromBlocks A B C D)ᴴ = 1)
    (hS : (Matrix.fromBlocks A B C D)ᵀ * J2 * Matrix.fromBlocks A B C D = J2) : CompactSp 2 := ⟨⟨Matrix.fromBlocks A B C D, Matrix.mem_unitaryGroup_iff.mpr hU⟩, hS⟩

/-- Explicit Weyl conjugators in `CompactSp 2`: swap `θ₁ ↔ θ₂`, flip `θ₁ ↦ -θ₁`, flip `θ₂ ↦ -θ₂`. -/
def sp2WeylSwap : CompactSp 2 := mkBlockSp2 !![0, 1; 1, 0] 0 0 !![0, 1; 1, 0]
  (by rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  (by rw [Matrix.fromBlocks_transpose, show J2 = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
def sp2WeylFlip1 : CompactSp 2 := mkBlockSp2 !![0, 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1]
  (by rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  (by rw [Matrix.fromBlocks_transpose, show J2 = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
def sp2WeylFlip2 : CompactSp 2 := mkBlockSp2 !![1, 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0]
  (by rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two])
  (by rw [Matrix.fromBlocks_transpose, show J2 = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma sp2Torus_eq_fromBlocks (θ₁ θ₂ : ℝ) : (sp2Torus θ₁ θ₂).1.1 = Matrix.fromBlocks (Matrix.diagonal ![cis 1 θ₁, cis 1 θ₂]) 0 0 (Matrix.diagonal ![cis (-1) θ₁, cis (-1) θ₂]) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma cis_neg_one (θ : ℝ) : cis (-1) θ = cis 1 (-θ) ∧ cis 1 θ = cis (-1) (-θ) := ⟨by unfold cis; congr 1; push_cast; ring, by unfold cis; congr 1; push_cast; ring⟩
theorem sp2WeylSwap_conj (θ₁ θ₂ : ℝ) : sp2WeylSwap * sp2Torus θ₁ θ₂ * sp2WeylSwap⁻¹ = sp2Torus θ₂ θ₁ := Subtype.ext <| Subtype.ext <| by
  change sp2WeylSwap.1.1 * (sp2Torus θ₁ θ₂).1.1 * sp2WeylSwap.1.1ᴴ = (sp2Torus θ₂ θ₁).1.1; rw [sp2Torus_eq_fromBlocks, sp2Torus_eq_fromBlocks]
  simp only [sp2WeylSwap, mkBlockSp2, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
theorem sp2WeylFlip1_conj (θ₁ θ₂ : ℝ) : sp2WeylFlip1 * sp2Torus θ₁ θ₂ * sp2WeylFlip1⁻¹ = sp2Torus (-θ₁) θ₂ := Subtype.ext <| Subtype.ext <| by
  change sp2WeylFlip1.1.1 * (sp2Torus θ₁ θ₂).1.1 * sp2WeylFlip1.1.1ᴴ = (sp2Torus (-θ₁) θ₂).1.1; rw [sp2Torus_eq_fromBlocks, sp2Torus_eq_fromBlocks]
  simp only [sp2WeylFlip1, mkBlockSp2, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, (cis_neg_one θ₁).1, (cis_neg_one θ₁).2]
theorem sp2WeylFlip2_conj (θ₁ θ₂ : ℝ) : sp2WeylFlip2 * sp2Torus θ₁ θ₂ * sp2WeylFlip2⁻¹ = sp2Torus θ₁ (-θ₂) := Subtype.ext <| Subtype.ext <| by
  change sp2WeylFlip2.1.1 * (sp2Torus θ₁ θ₂).1.1 * sp2WeylFlip2.1.1ᴴ = (sp2Torus θ₁ (-θ₂)).1.1; rw [sp2Torus_eq_fromBlocks, sp2Torus_eq_fromBlocks]
  simp only [sp2WeylFlip2, mkBlockSp2, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, (cis_neg_one θ₂).1, (cis_neg_one θ₂).2]
private lemma sp2Torus_conj_of_cos_eq {θ₁ θ₂ φ₁ φ₂ : ℝ} (hc1 : Real.cos θ₁ = Real.cos φ₁) (hc2 : Real.cos θ₂ = Real.cos φ₂) : ∃ W : CompactSp 2, W * sp2Torus θ₁ θ₂ * W⁻¹ = sp2Torus φ₁ φ₂ := by
  have hcis {θ φ : ℝ} (hc : Real.cos θ = Real.cos φ) : cis 1 θ = cis 1 φ ∨ cis 1 (-θ) = cis 1 φ := by
    have h1 := Real.sin_sq_add_cos_sq θ; have h2 := Real.sin_sq_add_cos_sq φ; rw [hc] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.sin θ ^ 2 = Real.sin φ ^ 2) with hs | hs
    · left; simp only [cis, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    · right; simp only [cis, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hc, hs, neg_neg]
  obtain ⟨W₁, α₁, hW₁, hα₁⟩ : ∃ W₁ : CompactSp 2, ∃ α₁ : ℝ, W₁ * sp2Torus θ₁ θ₂ * W₁⁻¹ = sp2Torus α₁ θ₂ ∧ cis 1 α₁ = cis 1 φ₁ := (hcis hc1).elim (fun h => ⟨1, θ₁, by group, h⟩) (fun h => ⟨sp2WeylFlip1, -θ₁, sp2WeylFlip1_conj θ₁ θ₂, h⟩)
  obtain ⟨W₂, α₂, hW₂, hα₂⟩ : ∃ W₂ : CompactSp 2, ∃ α₂ : ℝ, W₂ * sp2Torus α₁ θ₂ * W₂⁻¹ = sp2Torus α₁ α₂ ∧ cis 1 α₂ = cis 1 φ₂ := (hcis hc2).elim (fun h => ⟨1, θ₂, by group, h⟩) (fun h => ⟨sp2WeylFlip2, -θ₂, sp2WeylFlip2_conj α₁ θ₂, h⟩)
  have hneg (α φ : ℝ) (h : cis 1 α = cis 1 φ) : cis (-1) α = cis (-1) φ := by have hs := congrArg star h; unfold cis at hs ⊢; simpa [Complex.star_def, ← Complex.exp_conj, Complex.conj_I] using hs
  have heq : sp2Torus α₁ α₂ = sp2Torus φ₁ φ₂ := Subtype.ext <| Subtype.ext <| by rw [sp2Torus_eq_fromBlocks, sp2Torus_eq_fromBlocks, hα₁, hα₂, hneg α₁ φ₁ hα₁, hneg α₂ φ₂ hα₂]
  exact ⟨W₂ * W₁, by calc (W₂ * W₁) * sp2Torus θ₁ θ₂ * (W₂ * W₁)⁻¹ = W₂ * (W₁ * sp2Torus θ₁ θ₂ * W₁⁻¹) * W₂⁻¹ := by group
    _ = sp2Torus φ₁ φ₂ := by rw [hW₁, hW₂, heq]⟩

/-- **Conjugacy separation in `CompactSp 2`:**
two elements `U, W ∈ CompactSp 2` are conjugate iff `sp2FundChar` and `sp2VecChar` agree. -/
theorem sp2_conj_iff_fund_vec_eq (U W : CompactSp 2) :
    (∃ V : CompactSp 2, V * U * V⁻¹ = W) ↔ sp2FundChar U = sp2FundChar W ∧ sp2VecChar U = sp2VecChar W := by
  refine ⟨fun ⟨V, hV⟩ => hV ▸ ⟨(sp2FundChar_conj V U).symm, (sp2VecChar_conj V U).symm⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨V₁, θ₁, θ₂, hV₁⟩ := sp2_exists_conj_torus U; obtain ⟨V₂, φ₁, φ₂, hV₂⟩ := sp2_exists_conj_torus W
  have hsum : Real.cos θ₁ + Real.cos θ₂ = Real.cos φ₁ + Real.cos φ₂ := by
    have hre := congrArg Complex.re (by rw [← sp2FundChar_torus, ← sp2FundChar_torus, ← hV₁, ← hV₂, sp2FundChar_conj, sp2FundChar_conj, h1] :
      2 * (Real.cos θ₁ : ℂ) + 2 * (Real.cos θ₂ : ℂ) = 2 * (Real.cos φ₁ : ℂ) + 2 * (Real.cos φ₂ : ℂ))
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre; linarith
  have hprod : Real.cos θ₁ * Real.cos θ₂ = Real.cos φ₁ * Real.cos φ₂ := by
    have hre := congrArg Complex.re (by rw [← sp2VecChar_torus, ← sp2VecChar_torus, ← hV₁, ← hV₂, sp2VecChar_conj, sp2VecChar_conj, h2] :
      4 * (Real.cos θ₁ : ℂ) * (Real.cos θ₂ : ℂ) + 1 = 4 * (Real.cos φ₁ : ℂ) * (Real.cos φ₂ : ℂ) + 1)
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre; linarith
  obtain ⟨P, hP⟩ : ∃ P : CompactSp 2, P * sp2Torus θ₁ θ₂ * P⁻¹ = sp2Torus φ₁ φ₂ := by
    rcases mul_eq_zero.mp (by linear_combination Real.cos θ₁ * hsum - hprod : (Real.cos θ₁ - Real.cos φ₁) * (Real.cos θ₁ - Real.cos φ₂) = 0) with hc | hc
    · exact sp2Torus_conj_of_cos_eq (sub_eq_zero.mp hc) (by linarith [sub_eq_zero.mp hc])
    · obtain ⟨P₀, hP₀⟩ := sp2Torus_conj_of_cos_eq (by linarith [sub_eq_zero.mp hc] : Real.cos θ₂ = Real.cos φ₁) (sub_eq_zero.mp hc)
      exact ⟨P₀ * sp2WeylSwap, by calc (P₀ * sp2WeylSwap) * sp2Torus θ₁ θ₂ * (P₀ * sp2WeylSwap)⁻¹ = P₀ * (sp2WeylSwap * sp2Torus θ₁ θ₂ * sp2WeylSwap⁻¹) * P₀⁻¹ := by group
        _ = sp2Torus φ₁ φ₂ := by rw [sp2WeylSwap_conj, hP₀]⟩
  exact ⟨V₂⁻¹ * P * V₁, by calc (V₂⁻¹ * P * V₁) * U * (V₂⁻¹ * P * V₁)⁻¹ = V₂⁻¹ * (P * (V₁ * U * V₁⁻¹) * P⁻¹) * V₂ := by group
    _ = V₂⁻¹ * (V₂ * W * V₂⁻¹) * V₂ := by rw [hV₁, hP, hV₂]
    _ = W := by group⟩

/-! ### 4. Full-Group Characters `sp2ClassChar` and Stone–Weierstrass Density -/

/-- Exact polynomial expression for the `(a, b)` character of `Sp(2)` in `(χ₁, χ₂)`. -/
def sp2CharPoly (a b : ℕ) (x₁ x₂ : ℂ) : ℂ :=
  match a, b with
  | 0, 0 => 1
  | 0, b + 1 => sp2CharPoly 0 b x₁ x₂ * x₂ - (if b = 0 then 0 else sp2CharPoly 2 (b - 1) x₁ x₂ + sp2CharPoly 0 (b - 1) x₁ x₂)
  | a + 1, b => sp2CharPoly a b x₁ x₂ * x₁ - (if a = 0 then 0 else sp2CharPoly (a - 1) b x₁ x₂ + sp2CharPoly (a - 1) (b + 1) x₁ x₂) -
      (if b = 0 then 0 else sp2CharPoly (a + 1) (b - 1) x₁ x₂)
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

/-- Full-group continuous class character `χ_{a,b} : CompactSp 2 → ℂ` for all `(a, b) ∈ ℕ²`. -/
def sp2ClassChar (a b : ℕ) (U : CompactSp 2) : ℂ := sp2CharPoly a b (sp2FundChar U) (sp2VecChar U)

private lemma continuous_sp2CharPoly (a b : ℕ) : Continuous (fun p : ℂ × ℂ => sp2CharPoly a b p.1 p.2) := by
  match a, b with
  | 0, 0 => rw [show (fun p : ℂ × ℂ => sp2CharPoly 0 0 p.1 p.2) = fun _ => 1 from funext fun _ => by rw [sp2CharPoly]]; exact continuous_const
  | 0, b + 1 =>
    rw [show (fun p : ℂ × ℂ => sp2CharPoly 0 (b + 1) p.1 p.2) = fun p => sp2CharPoly 0 b p.1 p.2 * p.2 - (if b = 0 then 0 else sp2CharPoly 2 (b - 1) p.1 p.2 + sp2CharPoly 0 (b - 1) p.1 p.2) from funext fun _ => by rw [sp2CharPoly]]
    refine ((continuous_sp2CharPoly 0 b).mul continuous_snd).sub ?_
    by_cases hb : b = 0; · simp only [hb, ↓reduceIte]; exact continuous_const
    · simp only [hb, ↓reduceIte]; exact (continuous_sp2CharPoly 2 (b - 1)).add (continuous_sp2CharPoly 0 (b - 1))
  | a + 1, b =>
    rw [show (fun p : ℂ × ℂ => sp2CharPoly (a + 1) b p.1 p.2) = fun p => sp2CharPoly a b p.1 p.2 * p.1 - (if a = 0 then 0 else sp2CharPoly (a - 1) b p.1 p.2 + sp2CharPoly (a - 1) (b + 1) p.1 p.2) - (if b = 0 then 0 else sp2CharPoly (a + 1) (b - 1) p.1 p.2) from funext fun _ => by rw [sp2CharPoly]]
    refine (((continuous_sp2CharPoly a b).mul continuous_fst).sub ?_).sub ?_
    · by_cases ha : a = 0; · simp only [ha, ↓reduceIte]; exact continuous_const
      · simp only [ha, ↓reduceIte]; exact (continuous_sp2CharPoly (a - 1) b).add (continuous_sp2CharPoly (a - 1) (b + 1))
    · by_cases hb : b = 0; · simp only [hb, ↓reduceIte]; exact continuous_const
      · simp only [hb, ↓reduceIte]; exact continuous_sp2CharPoly (a + 1) (b - 1)
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

theorem continuous_sp2ClassChar (a b : ℕ) : Continuous (sp2ClassChar a b) :=
  (continuous_sp2CharPoly a b).comp (continuous_sp2FundChar.prodMk continuous_sp2VecChar)
theorem sp2ClassChar_conj (a b : ℕ) (V U : CompactSp 2) : sp2ClassChar a b (V * U * V⁻¹) = sp2ClassChar a b U := by
  simp only [sp2ClassChar, sp2FundChar_conj, sp2VecChar_conj]

private lemma sp2_vec_pieri_weylAlt_zero (b : ℕ) (θ₁ θ₂ : ℝ) :
    sp2WeylAlt 0 b θ₁ θ₂ * sp2VecChar (sp2Torus θ₁ θ₂) =
      sp2WeylAlt 0 (b + 1) θ₁ θ₂ + (if b = 0 then 0 else sp2WeylAlt 2 (b - 1) θ₁ θ₂ + sp2WeylAlt 0 (b - 1) θ₁ θ₂) := by
  have hstep (m : ℤ) (t : ℝ) : (cis m t - cis (-m) t) * (cis 1 t + cis (-1) t) = (cis (m + 1) t - cis (-(m + 1)) t) + (cis (m - 1) t - cis (-(m - 1)) t) := by
    have h1 := cis_mul m 1 t; have h2 := cis_mul m (-1) t; have h3 := cis_mul (-m) 1 t; have h4 := cis_mul (-m) (-1) t
    rw [show m + -1 = m - 1 by ring] at h2; rw [show -m + 1 = -(m - 1) by ring] at h3; rw [show -m + -1 = -(m + 1) by ring] at h4; linear_combination h1 + h2 - h3 - h4
  have hmul (m₁ m₂ : ℤ) : sp2Alt m₁ m₂ θ₁ θ₂ * ((cis 1 θ₁ + cis (-1) θ₁) * (cis 1 θ₂ + cis (-1) θ₂)) =
      sp2Alt (m₁ + 1) (m₂ + 1) θ₁ θ₂ + sp2Alt (m₁ + 1) (m₂ - 1) θ₁ θ₂ + sp2Alt (m₁ - 1) (m₂ + 1) θ₁ θ₂ + sp2Alt (m₁ - 1) (m₂ - 1) θ₁ θ₂ := by
    simp only [sp2Alt_eq_det]
    change ((cis m₁ θ₁ - cis (-m₁) θ₁) * (cis m₂ θ₂ - cis (-m₂) θ₂) - (cis m₂ θ₁ - cis (-m₂) θ₁) * (cis m₁ θ₂ - cis (-m₁) θ₂)) * ((cis 1 θ₁ + cis (-1) θ₁) * (cis 1 θ₂ + cis (-1) θ₂)) = _
    linear_combination (cis m₂ θ₂ - cis (-m₂) θ₂) * (cis 1 θ₂ + cis (-1) θ₂) * hstep m₁ θ₁ + ((cis (m₁ + 1) θ₁ - cis (-(m₁ + 1)) θ₁) + (cis (m₁ - 1) θ₁ - cis (-(m₁ - 1)) θ₁)) * hstep m₂ θ₂ -
      (cis m₁ θ₂ - cis (-m₁) θ₂) * (cis 1 θ₂ + cis (-1) θ₂) * hstep m₂ θ₁ - ((cis (m₂ + 1) θ₁ - cis (-(m₂ + 1)) θ₁) + (cis (m₂ - 1) θ₁ - cis (-(m₂ - 1)) θ₁)) * hstep m₁ θ₂
  have hsh (a' b' : ℕ) (m₁ m₂ : ℤ) (h1 : m₁ = sp2Shifted1 a' b') (h2 : m₂ = sp2Shifted2 b') : sp2Alt m₁ m₂ θ₁ θ₂ = sp2WeylAlt a' b' θ₁ θ₂ := by rw [h1, h2]; rfl
  rw [show sp2VecChar (sp2Torus θ₁ θ₂) = (cis 1 θ₁ + cis (-1) θ₁) * (cis 1 θ₂ + cis (-1) θ₂) + 1 by rw [sp2VecChar_torus, cis_add_inv_eq_cos, cis_add_inv_eq_cos]; ring, mul_add, mul_one, sp2WeylAlt, hmul]
  have hpp := hsh 0 (b + 1) (sp2Shifted1 0 b + 1) (sp2Shifted2 b + 1) (by unfold sp2Shifted1; push_cast; ring) (by unfold sp2Shifted2; push_cast; ring)
  have hcan : sp2Alt (sp2Shifted1 0 b - 1) (sp2Shifted2 b + 1) θ₁ θ₂ + sp2Alt (sp2Shifted1 0 b) (sp2Shifted2 b) θ₁ θ₂ = 0 := by
    simp only [sp2Shifted1, sp2Shifted2, Nat.cast_zero, zero_add]; rw [show (b : ℤ) + 2 - 1 = (b : ℤ) + 1 by ring, show (b : ℤ) + 1 + 1 = (b : ℤ) + 2 by ring, sp2Alt_eq_det, sp2Alt_eq_det]; ring
  cases b with
  | zero => simp only [↓reduceIte, add_zero]; rw [hpp]; have h0 (m : ℤ) : sp2Alt m 0 θ₁ θ₂ = 0 := by simp [sp2Alt_eq_det]
            linear_combination (by simpa [sp2Shifted2] using h0 _ : sp2Alt (sp2Shifted1 0 0 + 1) (sp2Shifted2 0 - 1) θ₁ θ₂ = 0) +
              (by simpa [sp2Shifted2] using h0 _ : sp2Alt (sp2Shifted1 0 0 - 1) (sp2Shifted2 0 - 1) θ₁ θ₂ = 0) + hcan
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    linear_combination hpp + hsh 2 m (sp2Shifted1 0 (m + 1) + 1) (sp2Shifted2 (m + 1) - 1) (by unfold sp2Shifted1; push_cast; ring) (by unfold sp2Shifted2; push_cast; ring) +
      hsh 0 m (sp2Shifted1 0 (m + 1) - 1) (sp2Shifted2 (m + 1) - 1) (by unfold sp2Shifted1; push_cast; ring) (by unfold sp2Shifted2; push_cast; ring) + hcan

private lemma sp2WeylDenom_mul_classChar (a b : ℕ) (θ₁ θ₂ : ℝ) :
    sp2WeylDenom θ₁ θ₂ * sp2ClassChar a b (sp2Torus θ₁ θ₂) = sp2WeylAlt a b θ₁ θ₂ := by
  match a, b with
  | 0, 0 => simp only [sp2ClassChar]; rw [sp2CharPoly]; simp [sp2WeylDenom]
  | 0, b + 1 =>
    rw [show sp2ClassChar 0 (b + 1) (sp2Torus θ₁ θ₂) = sp2ClassChar 0 b (sp2Torus θ₁ θ₂) * sp2VecChar (sp2Torus θ₁ θ₂) -
        (if b = 0 then 0 else sp2ClassChar 2 (b - 1) (sp2Torus θ₁ θ₂) + sp2ClassChar 0 (b - 1) (sp2Torus θ₁ θ₂)) by simp only [sp2ClassChar]; rw [sp2CharPoly]]
    have ih0 := sp2WeylDenom_mul_classChar 0 b θ₁ θ₂; have hp := sp2_vec_pieri_weylAlt_zero b θ₁ θ₂
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte, sub_zero, add_zero] at hp ⊢; linear_combination sp2VecChar (sp2Torus θ₁ θ₂) * ih0 + hp
    · simp only [hb, ↓reduceIte] at hp ⊢; linear_combination sp2VecChar (sp2Torus θ₁ θ₂) * ih0 + hp - sp2WeylDenom_mul_classChar 2 (b - 1) θ₁ θ₂ - sp2WeylDenom_mul_classChar 0 (b - 1) θ₁ θ₂
  | a + 1, b =>
    rw [show sp2ClassChar (a + 1) b (sp2Torus θ₁ θ₂) = sp2ClassChar a b (sp2Torus θ₁ θ₂) * sp2FundChar (sp2Torus θ₁ θ₂) -
        (if a = 0 then 0 else sp2ClassChar (a - 1) b (sp2Torus θ₁ θ₂) + sp2ClassChar (a - 1) (b + 1) (sp2Torus θ₁ θ₂)) -
        (if b = 0 then 0 else sp2ClassChar (a + 1) (b - 1) (sp2Torus θ₁ θ₂)) by simp only [sp2ClassChar]; rw [sp2CharPoly]]
    have ih0 := sp2WeylDenom_mul_classChar a b θ₁ θ₂; have hp := sp2_fund_pieri_weylAlt a b θ₁ θ₂
    rw [show groupChar (spFundGroupRep 2) (sp2Torus θ₁ θ₂) = sp2FundChar (sp2Torus θ₁ θ₂) by rw [groupChar, char_spFundGroupRep]; rfl] at hp
    have hA : sp2WeylDenom θ₁ θ₂ * (if a = 0 then 0 else sp2ClassChar (a - 1) b (sp2Torus θ₁ θ₂) + sp2ClassChar (a - 1) (b + 1) (sp2Torus θ₁ θ₂)) =
        if a = 0 then 0 else sp2WeylAlt (a - 1) b θ₁ θ₂ + sp2WeylAlt (a - 1) (b + 1) θ₁ θ₂ := by
      by_cases ha : a = 0; · simp [ha]
      · simp only [ha, ↓reduceIte, mul_add]; exact congrArg₂ (· + ·) (sp2WeylDenom_mul_classChar (a - 1) b θ₁ θ₂) (sp2WeylDenom_mul_classChar (a - 1) (b + 1) θ₁ θ₂)
    have hB : sp2WeylDenom θ₁ θ₂ * (if b = 0 then 0 else sp2ClassChar (a + 1) (b - 1) (sp2Torus θ₁ θ₂)) = if b = 0 then 0 else sp2WeylAlt (a + 1) (b - 1) θ₁ θ₂ := by
      by_cases hb : b = 0; · simp [hb]
      · simp only [hb, ↓reduceIte]; exact sp2WeylDenom_mul_classChar (a + 1) (b - 1) θ₁ θ₂
    linear_combination sp2FundChar (sp2Torus θ₁ θ₂) * ih0 + hp - hA - hB
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

private lemma dense_sp2WeylDenom_ne_zero : Dense {p : ℝ × ℝ | sp2WeylDenom p.1 p.2 ≠ 0} := by
  have hsin {x y : ℝ} (hx : Real.sin x = 0) (hy : Real.sin y = 0) (hxy : |x - y| < Real.pi) : x = y := by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hx; obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hy
    rw [← hk, ← hm, show (k : ℝ) * Real.pi - (m : ℝ) * Real.pi = ((k - m : ℤ) : ℝ) * Real.pi by push_cast; ring, abs_mul, abs_of_pos Real.pi_pos] at hxy
    have habs : |(k - m : ℤ)| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by simpa [Int.cast_abs] using hxy : (|(k - m : ℤ)| : ℝ) * Real.pi < 1 * Real.pi) Real.pi_pos.le
    rcases abs_lt.mp habs with ⟨_, _⟩; rw [← hk, ← hm, show k = m by omega]
  rw [Metric.dense_iff]; rintro ⟨θ₁, θ₂⟩ r hr
  let δ : ℝ := min (r / 4) (Real.pi / 4); let t : Fin 5 → ℝ := fun j => ((j.1 : ℝ) + 1) * (δ / 6)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_pi : 3 * δ < Real.pi := by linarith [min_le_right (r / 4) (Real.pi / 4), Real.pi_pos]
  have hδ_r : 3 * δ < r := by linarith [min_le_left (r / 4) (Real.pi / 4)]
  have ht_pos (j : Fin 5) : 0 < t j := mul_pos (by positivity) (by positivity)
  have ht_lt (j : Fin 5) : t j < δ := by have hj : (j.1 : ℝ) + 1 ≤ 5 := (by exact_mod_cast Nat.succ_le_of_lt j.2); change ((j.1 : ℝ) + 1) * (δ / 6) < δ; nlinarith
  have ht_inj : Function.Injective t := fun i j h => Fin.ext <| by exact_mod_cast (by linarith [mul_right_cancel₀ (by positivity : δ / 6 ≠ 0) h] : (i.1 : ℝ) = (j.1 : ℝ))
  let B (a b : ℝ) := Finset.univ.filter fun j : Fin 5 => Real.sin (b + a * t j) = 0
  have hcard (a b : ℝ) (ha : a ≠ 0) (hab : |a| ≤ 3) : (B a b).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hti : |t i - t j| < δ := abs_lt.mpr ⟨by linarith [ht_pos i, ht_lt j], by linarith [ht_pos j, ht_lt i]⟩
    have hdiff : |(b + a * t i) - (b + a * t j)| < Real.pi := by rw [show (b + a * t i) - (b + a * t j) = a * (t i - t j) by ring, abs_mul]; nlinarith [abs_nonneg a, abs_nonneg (t i - t j)]
    exact ht_inj (mul_left_cancel₀ ha (by linarith [hsin hi hj hdiff]))
  have hB : (B 1 θ₁ ∪ B 3 θ₂ ∪ B 2 ((θ₁ + θ₂) / 2) ∪ B (-1) ((θ₁ - θ₂) / 2)).card < (Finset.univ : Finset (Fin 5)).card := by
    have hu : (B 1 θ₁ ∪ B 3 θ₂ ∪ B 2 ((θ₁ + θ₂) / 2) ∪ B (-1) ((θ₁ - θ₂) / 2)).card ≤
        (B 1 θ₁).card + (B 3 θ₂).card + (B 2 ((θ₁ + θ₂) / 2)).card + (B (-1) ((θ₁ - θ₂) / 2)).card :=
      (Finset.card_union_le _ _).trans <| Nat.add_le_add_right ((Finset.card_union_le _ _).trans <| Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
    linarith [hcard 1 θ₁ (by norm_num) (by norm_num), hcard 3 θ₂ (by norm_num) (by norm_num),
      hcard 2 ((θ₁ + θ₂) / 2) (by norm_num) (by norm_num), hcard (-1) ((θ₁ - θ₂) / 2) (by norm_num) (by norm_num)]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hj
  refine ⟨(θ₁ + t j, θ₂ + 3 * t j), by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact
    ⟨by rw [Real.dist_eq, show θ₁ + t j - θ₁ = t j by ring, abs_of_pos (ht_pos j)]; linarith [ht_lt j],
     by rw [Real.dist_eq, show θ₂ + 3 * t j - θ₂ = 3 * t j by ring, abs_of_pos (by linarith [ht_pos j])]; linarith [ht_lt j]⟩, ?_⟩
  change sp2WeylDenom (θ₁ + t j) (θ₂ + 3 * t j) ≠ 0
  rw [(sp2WeylDenom_eq_trig _ _).2, Complex.ofReal_ne_zero, show (θ₁ + t j + (θ₂ + 3 * t j)) / 2 = (θ₁ + θ₂) / 2 + 2 * t j by ring,
    show (θ₁ + t j - (θ₂ + 3 * t j)) / 2 = (θ₁ - θ₂) / 2 + (-1) * t j by ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by simpa using hj.1.1.1)) hj.1.1.2) hj.1.2) hj.2

/-- Exact agreement on the maximal torus: `sp2ClassChar a b (sp2Torus θ₁ θ₂) = sp2Char a b θ₁ θ₂`. -/
theorem sp2ClassChar_torus (a b : ℕ) (θ₁ θ₂ : ℝ) : sp2ClassChar a b (sp2Torus θ₁ θ₂) = sp2Char a b θ₁ θ₂ :=
  congrFun (Continuous.ext_on dense_sp2WeylDenom_ne_zero ((continuous_sp2ClassChar a b).comp continuous_sp2Torus)
    (sp2Char_continuous a b) fun p hp => by dsimp only [Function.comp_apply]; exact mul_left_cancel₀ hp (by rw [sp2WeylDenom_mul_classChar, sp2_weyl_character_formula])) (θ₁, θ₂)

private abbrev sp2CharSpan : Submodule ℂ (CompactSp 2 → ℂ) := Submodule.span ℂ (Set.range fun ab : ℕ × ℕ => sp2ClassChar ab.1 ab.2)
private def sp2Mono (i j : ℕ) (U : CompactSp 2) : ℂ := sp2FundChar U ^ i * sp2VecChar U ^ j
private def sp2LtLex (i j a b : ℕ) : Prop := i + 2 * j < a + 2 * b ∨ (i + 2 * j = a + 2 * b ∧ i < a)
private abbrev sp2MonoLt (a b : ℕ) : Submodule ℂ (CompactSp 2 → ℂ) := Submodule.span ℂ {f | ∃ i j, sp2LtLex i j a b ∧ f = sp2Mono i j}

private lemma sp2MonoLt_mul {a b a' b' : ℕ} (φ : CompactSp 2 → ℂ) (hgen : ∀ i j, sp2LtLex i j a b → (fun U => sp2Mono i j U * φ U) ∈ sp2MonoLt a' b')
    {g : CompactSp 2 → ℂ} (hg : g ∈ sp2MonoLt a b) : (fun U => g U * φ U) ∈ sp2MonoLt a' b' :=
  Submodule.span_induction (p := fun g _ => (fun U => g U * φ U) ∈ sp2MonoLt a' b')
    (fun _ (h : _ ∈ {f | ∃ i j, sp2LtLex i j a b ∧ f = sp2Mono i j}) => by rcases h with ⟨i, j, hij, rfl⟩; exact hgen i j hij)
    (by rw [show (fun U => (0 : CompactSp 2 → ℂ) U * φ U) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun u v _ _ hu hv => by rw [show (fun U => (u + v) U * φ U) = (fun U => u U * φ U) + (fun U => v U * φ U) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hu hv)
    (fun k u _ hu => by rw [show (fun U => (k • u) U * φ U) = k • (fun U => u U * φ U) from funext fun U => mul_assoc k (u U) _]; exact Submodule.smul_mem _ k hu) hg

private lemma sp2ClassChar_sub_mono_mem (a b : ℕ) : sp2ClassChar a b - sp2Mono a b ∈ sp2MonoLt a b := by
  have hcl {c d e f : ℕ} (h : sp2LtLex c d e f) (ih : sp2ClassChar c d - sp2Mono c d ∈ sp2MonoLt c d) : sp2ClassChar c d ∈ sp2MonoLt e f := by
    rw [show sp2ClassChar c d = (sp2ClassChar c d - sp2Mono c d) + sp2Mono c d by abel]
    exact Submodule.add_mem _ (Submodule.span_mono (fun _ (hx : _ ∈ {g | ∃ i j, sp2LtLex i j c d ∧ g = sp2Mono i j}) => by
      rcases hx with ⟨i, j, hij, rfl⟩; exact ⟨i, j, by unfold sp2LtLex at hij h ⊢; omega, rfl⟩) ih) (Submodule.subset_span ⟨c, d, h, rfl⟩)
  match a, b with
  | 0, 0 => rw [show sp2ClassChar 0 0 - sp2Mono 0 0 = 0 from funext fun U => by simp only [Pi.sub_apply, Pi.zero_apply, sp2ClassChar, sp2Mono, pow_zero, mul_one]; rw [sp2CharPoly]; ring]; exact Submodule.zero_mem _
  | 0, b + 1 =>
    rw [show sp2ClassChar 0 (b + 1) - sp2Mono 0 (b + 1) = (fun U => (sp2ClassChar 0 b - sp2Mono 0 b) U * sp2VecChar U) - (if b = 0 then 0 else sp2ClassChar 2 (b - 1) + sp2ClassChar 0 (b - 1)) from funext fun U => by simp only [Pi.sub_apply, sp2ClassChar, sp2Mono]; rw [sp2CharPoly]; split_ifs <;> simp [sp2ClassChar] <;> ring]
    refine Submodule.sub_mem _ (sp2MonoLt_mul sp2VecChar (fun i j hij => Submodule.subset_span ⟨i, j + 1, by unfold sp2LtLex at hij ⊢; omega, funext fun U => by simp [sp2Mono]; ring⟩) (sp2ClassChar_sub_mono_mem 0 b)) ?_
    by_cases hb : b = 0; · simp [hb]
    · simp only [hb, ↓reduceIte]; exact Submodule.add_mem _ (hcl (by unfold sp2LtLex; omega) (sp2ClassChar_sub_mono_mem 2 (b - 1))) (hcl (by unfold sp2LtLex; omega) (sp2ClassChar_sub_mono_mem 0 (b - 1)))
  | a + 1, b =>
    rw [show sp2ClassChar (a + 1) b - sp2Mono (a + 1) b = (fun U => (sp2ClassChar a b - sp2Mono a b) U * sp2FundChar U) - (if a = 0 then 0 else sp2ClassChar (a - 1) b + sp2ClassChar (a - 1) (b + 1)) - (if b = 0 then 0 else sp2ClassChar (a + 1) (b - 1)) from funext fun U => by simp only [Pi.sub_apply, sp2ClassChar, sp2Mono]; rw [sp2CharPoly]; split_ifs <;> simp [sp2ClassChar] <;> ring]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (sp2MonoLt_mul sp2FundChar (fun i j hij => Submodule.subset_span ⟨i + 1, j, by unfold sp2LtLex at hij ⊢; omega, funext fun U => by simp [sp2Mono]; ring⟩) (sp2ClassChar_sub_mono_mem a b)) ?_) ?_
    · by_cases ha : a = 0; · simp [ha]
      · simp only [ha, ↓reduceIte]; exact Submodule.add_mem _ (hcl (by unfold sp2LtLex; omega) (sp2ClassChar_sub_mono_mem (a - 1) b)) (hcl (by unfold sp2LtLex; omega) (sp2ClassChar_sub_mono_mem (a - 1) (b + 1)))
    · by_cases hb : b = 0; · simp [hb]
      · simp only [hb, ↓reduceIte]; exact hcl (by unfold sp2LtLex; omega) (sp2ClassChar_sub_mono_mem (a + 1) (b - 1))
termination_by (a + 2 * b, a)
decreasing_by all_goals (try simp only [Prod.lex_def]; omega)

private lemma sp2CharSpan_monomial (a b : ℕ) : sp2Mono a b ∈ sp2CharSpan := by
  have hle : sp2MonoLt a b ≤ sp2CharSpan := Submodule.span_le.mpr fun _ ⟨i, j, hij, hf⟩ => hf ▸ sp2CharSpan_monomial i j
  rw [show sp2Mono a b = sp2ClassChar a b - (sp2ClassChar a b - sp2Mono a b) by abel]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨(a, b), rfl⟩) (hle (sp2ClassChar_sub_mono_mem a b))
termination_by (a + 2 * b, a)
decreasing_by all_goals (simp only [sp2LtLex] at hij; simp only [Prod.lex_def]; omega)

private abbrev sp2CharRange : Set (ℂ × ℂ) := Set.range (fun U : CompactSp 2 => (sp2FundChar U, sp2VecChar U))
private instance compactSpace_sp2CharRange : CompactSpace sp2CharRange :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_sp2FundChar.prodMk continuous_sp2VecChar))
private def sp2Coord1 : C(sp2CharRange, ℂ) := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
private def sp2Coord2 : C(sp2CharRange, ℂ) := ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩
private def sp2Monomial (mn : ℕ × ℕ) : C(sp2CharRange, ℂ) := sp2Coord1 ^ mn.1 * sp2Coord2 ^ mn.2
private abbrev sp2PolySubmodule : Submodule ℂ C(sp2CharRange, ℂ) := Submodule.span ℂ (Set.range sp2Monomial)

private def sp2PolyStarSubalgebra : StarSubalgebra ℂ C(sp2CharRange, ℂ) where
  carrier := sp2PolySubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ sp2PolySubmodule)
    (fun _ (h : _ ∈ Set.range sp2Monomial) => by
      rcases h with ⟨⟨a, b⟩, rfl⟩
      exact Submodule.span_induction (p := fun y _ => sp2Monomial (a, b) * y ∈ sp2PolySubmodule)
        (fun _ (hy' : _ ∈ Set.range sp2Monomial) => by
          rcases hy' with ⟨⟨c, d⟩, rfl⟩
          rw [show sp2Monomial (a, b) * sp2Monomial (c, d) = sp2Monomial (a + c, b + d) by ext z; simp only [sp2Monomial, ContinuousMap.mul_apply, ContinuousMap.pow_apply, pow_add]; ring]
          exact Submodule.subset_span ⟨(a + c, b + d), rfl⟩)
        (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
  one_mem' := by rw [show (1 : C(sp2CharRange, ℂ)) = sp2Monomial (0, 0) by ext z; simp [sp2Monomial]]; exact Submodule.subset_span ⟨(0, 0), rfl⟩
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(sp2CharRange, ℂ)) c = c • sp2Monomial (0, 0) by ext z; simp [sp2Monomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(0, 0), rfl⟩)
  star_mem' {x} hx := by
    have hs1 : star sp2Coord1 = sp2Coord1 := by ext ⟨_, ⟨U, rfl⟩⟩; exact sp2FundChar_star U
    have hs2 : star sp2Coord2 = sp2Coord2 := by ext ⟨_, ⟨U, rfl⟩⟩; exact sp2VecChar_star U
    exact Submodule.span_induction (p := fun x _ => star x ∈ sp2PolySubmodule)
      (fun _ (h : _ ∈ Set.range sp2Monomial) => by rcases h with ⟨⟨a, b⟩, rfl⟩; rw [show star (sp2Monomial (a, b)) = sp2Monomial (a, b) by rw [sp2Monomial, star_mul', star_pow, star_pow, hs1, hs2, mul_comm]]; exact Submodule.subset_span ⟨(a, b), rfl⟩)
      (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
/-- **Stone–Weierstrass Uniform Approximation of Continuous Class Functions on `CompactSp 2`:**
every continuous class function `f : CompactSp 2 → ℂ` can be uniformly approximated within any
`ε > 0` by a finite `ℂ`-linear combination of `sp2ClassChar a b`. -/
theorem sp2_class_function_uniform_approx_by_chars (f : CompactSp 2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ), ∀ U : CompactSp 2, ‖f U - ∑ p ∈ S, c p * sp2ClassChar p.1 p.2 U‖ < ε := by
  let π : CompactSp 2 → sp2CharRange := fun U => ⟨(sp2FundChar U, sp2VecChar U), ⟨U, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_sp2FundChar.prodMk continuous_sp2VecChar).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : sp2CharRange → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ U : CompactSp 2, fbar (π U) = f U := fun U => by
    have hsp := Prod.mk.inj (π U).2.choose_spec; obtain ⟨V, hV⟩ := (sp2_conj_iff_fund_vec_eq U (π U).2.choose).mpr ⟨hsp.1.symm, hsp.2.symm⟩; change f (π U).2.choose = f U; rw [← hV, hclass]
  let F : C(sp2CharRange, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have hsep : sp2PolyStarSubalgebra.SeparatesPoints := fun x y hxy => by
    by_cases h1 : x.1.1 ≠ y.1.1
    · exact ⟨sp2Coord1, ⟨sp2Coord1, by rw [show sp2Coord1 = sp2Monomial (1, 0) by ext z; simp [sp2Monomial]]; exact Submodule.subset_span ⟨(1, 0), rfl⟩, rfl⟩, h1⟩
    · push Not at h1; exact ⟨sp2Coord2, ⟨sp2Coord2, by rw [show sp2Coord2 = sp2Monomial (0, 1) by ext z; simp [sp2Monomial]]; exact Submodule.subset_span ⟨(0, 1), rfl⟩, rfl⟩, fun h2 => hxy (Subtype.ext (Prod.ext h1 h2))⟩
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (show F ∈ sp2PolyStarSubalgebra.topologicalClosure from
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints sp2PolyStarSubalgebra hsep).symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (Submodule.span_induction (p := fun g _ => (fun U : CompactSp 2 => g (π U)) ∈ sp2CharSpan)
    (fun _ (h : _ ∈ Set.range sp2Monomial) => by rcases h with ⟨mn, rfl⟩; exact sp2CharSpan_monomial mn.1 mn.2)
    (Submodule.zero_mem _) (fun _ _ _ _ hu hv => Submodule.add_mem _ hu hv) (fun c _ _ hu => Submodule.smul_mem _ c hu) hg_mem)
  refine ⟨c.support, fun p => c p, fun U => ?_⟩
  rw [show (∑ p ∈ c.support, c p * sp2ClassChar p.1 p.2 U) = g (π U) by simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc U, ← hfbar_comp U]
  exact (ContinuousMap.norm_coe_le_norm (F - g) (π U)).trans_lt (by simpa [dist_eq_norm] using hg_dist)
/-! ### 5. Sanity Checks and Master Summary Theorem -/
/-- Non-vacuity and separation sanity checks for `CompactSp 2`. -/
theorem compact_sp2_conjugacy_and_density_sanity : sp2HaarMeasure Set.univ = 1 ∧ ¬ (∃ V : CompactSp 2, V * (-1) * V⁻¹ = 1) ∧ sp2ClassChar 0 0 1 = 1 ∧ sp2ClassChar 1 0 1 = 4 ∧ sp2ClassChar 0 1 1 = 5 := by
  refine ⟨measure_univ, ?_, ?_, ?_, ?_⟩
  · rw [sp2_conj_iff_fund_vec_eq]; rintro ⟨h, _⟩; rw [← sp2Torus_pi_pi, ← sp2Torus_zero, sp2FundChar_torus, sp2FundChar_torus] at h; norm_num at h
  · rw [← sp2Torus_zero, sp2ClassChar_torus, sp2Char_zero, sp2WeylDim_low.1]; norm_num
  · rw [← sp2Torus_zero, sp2ClassChar_torus, sp2Char_zero, sp2WeylDim_low.2.1]; norm_num
  · rw [← sp2Torus_zero, sp2ClassChar_torus, sp2Char_zero, sp2WeylDim_low.2.2.1]; norm_num
/-- Master summary theorem for compact `Sp(2) = Spin(5)` Haar measure uniqueness, maximal-torus conjugacy, conjugacy separation, torus character agreement, and uniform character density. -/
theorem compact_sp2_conjugacy_and_density_master :
    (∀ μ : Measure (CompactSp 2), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = sp2HaarMeasure) ∧
    (∀ U : CompactSp 2, ∃ (V : CompactSp 2) (θ₁ θ₂ : ℝ), V * U * V⁻¹ = sp2Torus θ₁ θ₂) ∧
    (∀ U W : CompactSp 2, (∃ V : CompactSp 2, V * U * V⁻¹ = W) ↔ sp2FundChar U = sp2FundChar W ∧ sp2VecChar U = sp2VecChar W) ∧
    (∀ (a b : ℕ) (θ₁ θ₂ : ℝ), sp2ClassChar a b (sp2Torus θ₁ θ₂) = sp2Char a b θ₁ θ₂) ∧
    (∀ (f : CompactSp 2 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ), ∀ U : CompactSp 2, ‖f U - ∑ p ∈ S, c p * sp2ClassChar p.1 p.2 U‖ < ε) :=
  ⟨fun μ _ _ => sp2HaarMeasure_unique μ, sp2_exists_conj_torus, sp2_conj_iff_fund_vec_eq, sp2ClassChar_torus, fun f hcont hclass {_} hε => sp2_class_function_uniform_approx_by_chars f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie