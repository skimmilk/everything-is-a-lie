/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl
import EverythingIsALie.CompactLie.Classical.Sp2HaarSchur
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# All-Rank Compact `Sp(k)` Haar Measure, Maximal-Torus Conjugacy, and Conjugacy Separation

Establishes the first half of the all-rank Haar-measure Weyl integration infrastructure on
compact `Sp(k)`:
1. Bi-invariant Haar probability measure `spKHaarMeasure k` on the compact group `CompactSp k`.
2. Maximal-torus conjugacy `spK_exists_conj_torus` via the all-rank quaternionic symplectic
   spectral theorem.
3. Explicit `W(C_k)` Weyl conjugators (`spKWeylPerm`, `spKWeylFlips`, `spKWeylFlip`),
   characteristic-polynomial separation `spK_conj_iff_charpoly_eq`, and real-valued elementary
   symmetric class functions `spKElemSymm k r`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators InnerProductSpace ENNReal Topology
open MeasureTheory TopologicalSpace
noncomputable section

abbrev SpIdx (k : ℕ) := Fin k ⊕ Fin k
private abbrev SpMat (k : ℕ) := Matrix (SpIdx k) (SpIdx k) ℂ
private abbrev SpVec (k : ℕ) := EuclideanSpace ℂ (SpIdx k)
private abbrev Jk (k : ℕ) : SpMat k := Matrix.J (Fin k) ℂ
abbrev eSp (n : ℤ) (θ : ℝ) : ℂ := Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

lemma eSp_mul (a b : ℤ) (t : ℝ) : eSp a t * eSp b t = eSp (a + b) t := by
  unfold eSp; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma star_eSp (n : ℤ) (t : ℝ) : star (eSp n t) = eSp (-n) t := by
  unfold eSp; rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
lemma eSp_add_inv_eq_cos (θ : ℝ) : eSp 1 θ + eSp (-1) θ = 2 * (Real.cos θ : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]; unfold eSp; simp; ring

/-! ### 1. Compact Topology, Bi-Invariant Haar Measure, and Maximal Torus on `CompactSp k` -/

private lemma continuous_spMat_entry {k : ℕ} {X : Type*} [TopologicalSpace X] {f : X → SpMat k}
    (hf : Continuous f) (i j : SpIdx k) : Continuous (fun x => f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hf)

/-- `CompactSp k` is compact for every `k : ℕ`. -/
theorem compactSpK_compactSpace (k : ℕ) : CompactSpace (CompactSp k) := inferInstance
instance instSecondCountableTopologyCompactSp (k : ℕ) : SecondCountableTopology (CompactSp k) := by
  have : SecondCountableTopology (SpMat k) := (inferInstance : SecondCountableTopology (SpIdx k → SpIdx k → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup (SpIdx k) ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

private def spKUnivPositiveCompact (k : ℕ) : PositiveCompacts (CompactSp k) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
/-- The unique normalized bi-invariant Haar probability measure on `CompactSp k`. -/
def spKHaarMeasure (k : ℕ) : Measure (CompactSp k) := Measure.haarMeasure (spKUnivPositiveCompact k)
instance spKHaarMeasure_isHaarMeasure (k : ℕ) : Measure.IsHaarMeasure (spKHaarMeasure k) := Measure.isHaarMeasure_haarMeasure _
instance spKHaarMeasure_isProbability (k : ℕ) : IsProbabilityMeasure (spKHaarMeasure k) := ⟨Measure.haarMeasure_self⟩
theorem spKHaarMeasure_unique (k : ℕ) (μ : Measure (CompactSp k)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = spKHaarMeasure k := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (spKHaarMeasure k)
instance spKHaarMeasure_isMulRightInvariant (k : ℕ) : Measure.IsMulRightInvariant (spKHaarMeasure k) := ⟨fun g => by
  let μ' : Measure (CompactSp k) := Measure.map (· * g) (spKHaarMeasure k)
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) (spKHaarMeasure k)) = Measure.map (· * g) (spKHaarMeasure k)
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable]
    change Measure.map (fun x : CompactSp k => h * (x * g)) (spKHaarMeasure k) = _
    rw [show (fun x : CompactSp k => h * (x * g)) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact spKHaarMeasure_unique k μ'⟩

/-- Maximal torus parametrization `T^k → CompactSp k` (`spKTorus k θ = spTorus k θ`). -/
abbrev spKTorus (k : ℕ) (θ : Fin k → ℝ) : CompactSp k := spTorus k θ
private lemma continuous_spTorusDiag (k : ℕ) (x : SpIdx k) : Continuous (fun θ : Fin k → ℝ => spTorusDiag k θ x) := by
  have hce (n : ℤ) (i : Fin k) : Continuous (fun θ : Fin k → ℝ => eSp n (θ i)) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const)
  rcases x with i | i; exacts [hce 1 i, hce (-1) i]
/-- The maximal torus parametrization `θ ↦ spKTorus k θ` is continuous. -/
theorem continuous_spKTorus (k : ℕ) : Continuous (spKTorus k) :=
  continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
    if hij : i = j then by subst hij; simpa [spKTorus, spTorus, Matrix.diagonal] using continuous_spTorusDiag k i
    else by simpa [spKTorus, spTorus, Matrix.diagonal, hij] using (continuous_const : Continuous fun _ : Fin k → ℝ => (0 : ℂ))

/-! ### 2. All-Rank Quaternionic Symplectic Spectral Theorem and Maximal-Torus Conjugacy -/

private lemma Jk_transpose (k : ℕ) : (Jk k)ᵀ = -Jk k := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Jk, Matrix.J, Matrix.one_apply, eq_comm]
private lemma star_Jk_mulVec {k : ℕ} (v : SpIdx k → ℂ) : star (Jk k *ᵥ v) = Jk k *ᵥ star v := by
  have hs (i j : SpIdx k) : star (Jk k i j) = Jk k i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [Jk, Matrix.J, Matrix.one_apply]
  ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, star_sum, star_mul', hs, mul_comm]

private def qSigmaK (k : ℕ) (v : SpVec k) : SpVec k := WithLp.toLp 2 (Jk k *ᵥ star v.ofLp)
private lemma qSigmaK_smul {k : ℕ} (c : ℂ) (v : SpVec k) : qSigmaK k (c • v) = star c • qSigmaK k v := by
  apply WithLp.ofLp_injective; ext i; simp only [qSigmaK, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, star_smul]; rw [Matrix.mulVec_smul]; rfl
private lemma qSigmaK_qSigmaK {k : ℕ} (v : SpVec k) : qSigmaK k (qSigmaK k v) = -v := by
  apply WithLp.ofLp_injective; simp only [qSigmaK, WithLp.ofLp_toLp, WithLp.ofLp_neg, star_Jk_mulVec, star_star, Matrix.mulVec_mulVec, Jk, Matrix.J_squared, Matrix.neg_mulVec, Matrix.one_mulVec]
private lemma inner_qSigmaK {k : ℕ} (x y : SpVec k) : ⟪qSigmaK k x, qSigmaK k y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hJTJ : (Jk k)ᵀ * Jk k = 1 := by rw [Jk_transpose, Matrix.neg_mul, Jk, Matrix.J_squared, neg_neg]
  simp only [qSigmaK, EuclideanSpace.inner_eq_star_dotProduct, star_Jk_mulVec, star_star]
  rw [dotProduct_comm (Jk k *ᵥ star y.ofLp), Matrix.dotProduct_mulVec,
    show (Jk k *ᵥ x.ofLp) ᵥ* Jk k = x.ofLp ᵥ* ((Jk k)ᵀ * Jk k) by rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul], hJTJ, Matrix.vecMul_one, dotProduct_comm]
private lemma norm_qSigmaK {k : ℕ} (x : SpVec k) : ‖qSigmaK k x‖ = ‖x‖ := by
  have h := inner_qSigmaK x x; rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have hr : ‖qSigmaK k x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (qSigmaK k x), norm_nonneg x]
private lemma inner_self_qSigmaK {k : ℕ} (x : SpVec k) : ⟪x, qSigmaK k x⟫_ℂ = 0 := by
  have h := inner_qSigmaK (qSigmaK k x) x; rw [qSigmaK_qSigmaK, inner_neg_left] at h; linear_combination -h / 2

private lemma spK_isometry {k : ℕ} (U : CompactSp k) (x y : SpVec k) :
    ⟪Matrix.toEuclideanLin U.1.1 x, Matrix.toEuclideanLin U.1.1 y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hHU : U.1.1ᴴ * U.1.1 = 1 := U.1.2.1; simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  rw [dotProduct_comm (U.1.1 *ᵥ y.ofLp), dotProduct_comm y.ofLp, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hHU, Matrix.vecMul_one]
private lemma spK_comm_qSigmaK {k : ℕ} (U : CompactSp k) (v : SpVec k) :
    Matrix.toEuclideanLin U.1.1 (qSigmaK k v) = qSigmaK k (Matrix.toEuclideanLin U.1.1 v) := by
  apply WithLp.ofLp_injective; simp only [qSigmaK, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hHT : U.1.1ᵀ * U.1.1ᴴᵀ = 1 := by rw [← Matrix.transpose_mul, show U.1.1ᴴ * U.1.1 = 1 from U.1.2.1, Matrix.transpose_one]
  have hUJ : U.1.1 * Jk k = Jk k * U.1.1ᴴᵀ := by
    calc U.1.1 * Jk k = U.1.1 * Jk k * (U.1.1ᵀ * U.1.1ᴴᵀ) := by rw [hHT, Matrix.mul_one]
      _ = (U.1.1 * Jk k * U.1.1ᵀ) * U.1.1ᴴᵀ := by simp only [Matrix.mul_assoc]
      _ = Jk k * U.1.1ᴴᵀ := by rw [compactSp_mul_J_transpose U]
  have hstar : star (U.1.1 *ᵥ v.ofLp) = U.1.1ᴴᵀ *ᵥ star v.ofLp := by
    ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.conjTranspose_apply, star_sum, star_mul', mul_comm]
  rw [hUJ, hstar, Matrix.mulVec_mulVec]

private lemma exists_unit_eigenvector_of_iso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (T : E →ₗ[ℂ] E) (hT : ∀ x y : E, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) : ∃ (v : E) (μ : ℂ), ‖v‖ = 1 ∧ ‖μ‖ = 1 ∧ T v = μ • v := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T; obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hpos : (0 : ℝ) < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne; let v : E := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  have hv_norm : ‖v‖ = 1 := by simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]; exact inv_mul_cancel₀ hpos.ne'
  have hv_eig : T v = μ • v := by rw [map_smul, Module.End.mem_eigenspace_iff.mp hv₀_mem, smul_comm]
  have hμ_unit : μ * star μ = 1 := by have h := hT v v; rw [hv_eig, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm] at h; simpa [mul_comm] using h
  have hμ_sq : ‖μ‖ ^ 2 = 1 := by have hre := congrArg Complex.re hμ_unit; rwa [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  exact ⟨v, μ, hv_norm, by nlinarith [norm_nonneg μ], hv_eig⟩

private lemma spK_exists_symp_eigenbasis {k : ℕ} (T : SpVec k →ₗ[ℂ] SpVec k)
    (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (hcomm : ∀ x, T (qSigmaK k x) = qSigmaK k (T x)) :
    ∀ (m : ℕ) (W : Submodule ℂ (SpVec k)), Module.finrank ℂ W = 2 * m →
      (∀ x ∈ W, T x ∈ W) → (∀ x ∈ W, qSigmaK k x ∈ W) →
      ∃ (v : Fin m → SpVec k) (μ : Fin m → ℂ), (∀ i, v i ∈ W) ∧ (∀ i, ‖v i‖ = 1) ∧ (∀ i, ‖μ i‖ = 1) ∧
        (∀ i, T (v i) = μ i • v i) ∧ (∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) ∧ (∀ i j, ⟪v i, qSigmaK k (v j)⟫_ℂ = 0)
  | 0, _, _, _, _ => ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, W, hfin, hTW, hσW => by
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
      obtain ⟨v₀s, μ₀, hv₀_norm, hμ₀_norm, hv₀_eig⟩ := exists_unit_eigenvector_of_iso (T.restrict hTW) (fun (x y : W) => hT x.1 y.1)
      let v₀ : SpVec k := v₀s.1; let w₀ : SpVec k := qSigmaK k v₀
      have hv₀W : v₀ ∈ W := v₀s.2; have hw₀W : w₀ ∈ W := hσW v₀ hv₀W
      have hv₀_n : ‖v₀‖ = 1 := hv₀_norm; have hw₀_n : ‖w₀‖ = 1 := by rw [norm_qSigmaK]; exact hv₀_n
      have hv₀_e : T v₀ = μ₀ • v₀ := congrArg Subtype.val hv₀_eig
      have hw₀_e : T w₀ = star μ₀ • w₀ := by rw [hcomm, hv₀_e, qSigmaK_smul]
      have hμ₀_ne : μ₀ ≠ 0 := fun h => zero_ne_one (by rwa [h, norm_zero] at hμ₀_norm)
      have hv₀w₀ : ⟪v₀, w₀⟫_ℂ = 0 := inner_self_qSigmaK v₀
      let S : Submodule ℂ (SpVec k) := Submodule.span ℂ ({v₀, w₀} : Set (SpVec k))
      let W' : Submodule ℂ (SpVec k) := W ⊓ Sᗮ
      have hmemW' (x : SpVec k) : x ∈ W' ↔ x ∈ W ∧ ⟪v₀, x⟫_ℂ = 0 ∧ ⟪w₀, x⟫_ℂ = 0 := by
        simp only [W', Submodule.mem_inf, Submodule.mem_orthogonal, S, Submodule.mem_span_pair]
        refine ⟨fun ⟨hxW, h⟩ => ⟨hxW, h v₀ ⟨1, 0, by simp⟩, h w₀ ⟨0, 1, by simp⟩⟩,
          fun ⟨hxW, h1, h2⟩ => ⟨hxW, fun z ⟨a, b, hz⟩ => by rw [← hz, inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp⟩⟩
      have hfinS : Module.finrank ℂ S = 2 := by
        let b : Fin 2 → SpVec k := ![v₀, w₀]
        have horth : Orthonormal ℂ b := ⟨fun i => by fin_cases i; exacts [hv₀_n, hw₀_n], fun i j hij => by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hv₀w₀
          · change ⟪w₀, v₀⟫_ℂ = 0; rw [← inner_conj_symm, hv₀w₀, map_zero]
          · exact absurd rfl hij⟩
        have hspan : S = Submodule.span ℂ (Set.range b) := congrArg (Submodule.span ℂ) <| by ext z; simp [b, or_comm]
        rw [hspan, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]
      have hfinW' : Module.finrank ℂ W' = 2 * m := by
        have htop : W ⊔ Sᗮ = ⊤ := top_le_iff.mp fun x _ => Submodule.mem_sup.mpr
          ⟨⟪v₀, x⟫_ℂ • v₀ + ⟪w₀, x⟫_ℂ • w₀, W.add_mem (W.smul_mem _ hv₀W) (W.smul_mem _ hw₀W),
           x - (⟪v₀, x⟫_ℂ • v₀ + ⟪w₀, x⟫_ℂ • w₀),
           (Submodule.mem_orthogonal S _).mpr fun z hz => by
             obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
             rw [inner_add_left, inner_smul_left, inner_smul_left]
             simp [inner_sub_right, inner_add_right, inner_smul_right, hv₀w₀, show ⟪w₀, v₀⟫_ℂ = 0 by rw [← inner_conj_symm, hv₀w₀, map_zero], inner_self_eq_norm_sq_to_K, hv₀_n, hw₀_n],
           by abel⟩
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W Sᗮ; rw [htop, finrank_top] at h1
        have h2 := Submodule.finrank_add_finrank_orthogonal S; change Module.finrank ℂ S + Module.finrank ℂ Sᗮ = Module.finrank ℂ (SpVec k) at h2
        change Module.finrank ℂ (W ⊓ Sᗮ : Submodule ℂ (SpVec k)) = 2 * m; omega
      have hTW' : ∀ x ∈ W', T x ∈ W' := fun x hx => by
        rw [hmemW'] at hx ⊢
        exact ⟨hTW x hx.1,
          (mul_eq_zero.mp (by simpa [hv₀_e, inner_smul_left, hx.2.1] using hT v₀ x)).resolve_left (by simp [hμ₀_ne]),
          (mul_eq_zero.mp (by simpa [hw₀_e, inner_smul_left, hx.2.2] using hT w₀ x)).resolve_left (by simp [hμ₀_ne])⟩
      have hσW' : ∀ x ∈ W', qSigmaK k x ∈ W' := fun x hx => by
        rw [hmemW'] at hx ⊢
        exact ⟨hσW x hx.1,
          neg_eq_zero.mp (by have h1 := inner_qSigmaK w₀ x; rwa [show qSigmaK k w₀ = -v₀ from qSigmaK_qSigmaK v₀, inner_neg_left, show ⟪x, w₀⟫_ℂ = 0 by rw [← inner_conj_symm, hx.2.2, map_zero]] at h1),
          by have h1 := inner_qSigmaK v₀ x; rwa [show ⟪x, v₀⟫_ℂ = 0 by rw [← inner_conj_symm, hx.2.1, map_zero]] at h1⟩
      obtain ⟨v', μ', hv'W', hv'_n, hμ'_n, hv'_e, hv'_orth, hv'_symp⟩ := spK_exists_symp_eigenbasis T hT hcomm m W' hfinW' hTW' hσW'
      refine ⟨Fin.cons v₀ v', Fin.cons μ₀ μ',
        fun i => Fin.cases hv₀W (fun j => ((hmemW' _).mp (hv'W' j)).1) i,
        fun i => Fin.cases hv₀_n hv'_n i,
        fun i => Fin.cases hμ₀_norm hμ'_n i,
        fun i => Fin.cases hv₀_e hv'_e i,
        fun i j => Fin.cases (Fin.cases (fun h => absurd rfl h) (fun j' _ => ((hmemW' _).mp (hv'W' j')).2.1) j)
          (fun i' => Fin.cases (fun _ => by simp only [Fin.cons_zero, Fin.cons_succ]; rw [← inner_conj_symm, ((hmemW' _).mp (hv'W' i')).2.1, map_zero]) (fun j' hij => hv'_orth i' j' (fun h => hij (congrArg Fin.succ h))) j) i,
        fun i j => Fin.cases (Fin.cases hv₀w₀ (fun j' => ((hmemW' _).mp (hσW' _ (hv'W' j'))).2.1) j)
          (fun i' => Fin.cases (by simp only [Fin.cons_zero, Fin.cons_succ]; rw [← inner_conj_symm, ((hmemW' _).mp (hv'W' i')).2.2, map_zero]) (fun j' => hv'_symp i' j') j) i⟩

/-- **All-Rank Maximal-Torus Conjugacy for `CompactSp k`:** every `U ∈ CompactSp k` is conjugate in `CompactSp k` to `spKTorus k θ`. -/
theorem spK_exists_conj_torus (k : ℕ) (U : CompactSp k) :
    ∃ (V : CompactSp k) (θ : Fin k → ℝ), V * U * V⁻¹ = spKTorus k θ := by
  let T : SpVec k →ₗ[ℂ] SpVec k := Matrix.toEuclideanLin U.1.1
  have hfin : Module.finrank ℂ (⊤ : Submodule ℂ (SpVec k)) = 2 * k := by
    rw [finrank_top, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨v, μ, _, hv_n, hμ_n, hv_e, hv_orth, hv_symp⟩ := spK_exists_symp_eigenbasis T (spK_isometry U) (spK_comm_qSigmaK U) k ⊤ hfin (fun _ _ => trivial) (fun _ _ => trivial)
  let basis : SpIdx k → SpVec k | Sum.inl i => v i | Sum.inr i => qSigmaK k (v i)
  let d : SpIdx k → ℂ | Sum.inl i => μ i | Sum.inr i => star (μ i)
  have horth : ∀ a b : SpIdx k, ⟪basis a, basis b⟫_ℂ = if a = b then 1 else 0 := fun a b => by
    have hsym (x y : SpVec k) (h : ⟪x, y⟫_ℂ = 0) : ⟪y, x⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
    rcases a with i | i <;> rcases b with j | j
    · by_cases h : i = j; · subst h; simp only [basis, ↓reduceIte]; rw [inner_self_eq_norm_sq_to_K, hv_n]; norm_num
      · simp [basis, h, hv_orth i j h]
    · simp [basis, hv_symp i j]
    · simp [basis, hsym _ _ (hv_symp j i)]
    · by_cases h : i = j; · subst h; simp only [basis, ↓reduceIte]; rw [inner_qSigmaK, inner_self_eq_norm_sq_to_K, hv_n]; norm_num
      · simp only [basis, Sum.inr.injEq, h, ↓reduceIte]; rw [inner_qSigmaK]; exact hv_orth j i (Ne.symm h)
  let Qm : SpMat k := Matrix.of fun i j => (basis j).ofLp i
  have hQHQ : Qmᴴ * Qm = 1 := by
    ext a b; rw [show (Qmᴴ * Qm) a b = ⟪basis a, basis b⟫_ℂ by
      simp only [Qm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _, horth, Matrix.one_apply]
  have hQ_symp : Qmᵀ * Jk k * Qm = Jk k := by
    ext a b
    have hab : (Qmᵀ * Jk k * Qm) a b = ⟪qSigmaK k (basis b), basis a⟫_ℂ := by
      rw [Matrix.mul_assoc]; simp only [Qm, qSigmaK, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_Jk_mulVec, star_star]
    rw [hab]; rcases a with i | i <;> rcases b with j | j
    · simp [basis, horth (Sum.inr j) (Sum.inl i), Jk, Matrix.J]
    · simp [basis, qSigmaK_qSigmaK, inner_neg_left, horth (Sum.inl j) (Sum.inl i), Jk, Matrix.J, Matrix.one_apply, eq_comm]
    · simp [basis, horth (Sum.inr j) (Sum.inr i), Jk, Matrix.J, Matrix.one_apply, eq_comm]
    · simp [basis, qSigmaK_qSigmaK, inner_neg_left, horth (Sum.inl j) (Sum.inr i), Jk, Matrix.J]
  let Q : CompactSp k := ⟨⟨Qm, Matrix.mem_unitaryGroup_iff'.mpr hQHQ⟩, hQ_symp⟩
  have hUQ : U.1.1 * Qm = Qm * Matrix.diagonal d := by
    ext a b; rw [Matrix.mul_diagonal]
    have heig : T (basis b) = d b • basis b := by
      rcases b with j | j
      · exact hv_e j
      · change Matrix.toEuclideanLin U.1.1 (qSigmaK k (v j)) = star (μ j) • qSigmaK k (v j)
        rw [spK_comm_qSigmaK, show Matrix.toEuclideanLin U.1.1 (v j) = μ j • v j from hv_e j, qSigmaK_smul]
    simpa [Qm, T, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using congrArg (fun z : SpVec k => z.ofLp a) heig
  let θ : Fin k → ℝ := fun i => Complex.arg (μ i)
  have hμ_eq (i : Fin k) : eSp 1 (θ i) = μ i := by simpa [eSp, θ, hμ_n i] using Complex.norm_mul_exp_arg_mul_I (μ i)
  have hd_eq : d = spTorusDiag k θ := funext fun a => by
    rcases a with i | i; · exact (hμ_eq i).symm
    · change star (μ i) = eSp (-1) (θ i); rw [← hμ_eq i, star_eSp]
  refine ⟨Q⁻¹, θ, Subtype.ext <| Subtype.ext ?_⟩
  change (Q⁻¹).1.1 * U.1.1 * (Q⁻¹⁻¹).1.1 = Matrix.diagonal (spTorusDiag k θ)
  rw [show (Q⁻¹).1.1 = Qmᴴ from rfl, show (Q⁻¹⁻¹).1.1 = Qm by rw [inv_inv], Matrix.mul_assoc, hUQ, ← Matrix.mul_assoc, hQHQ, Matrix.one_mul, hd_eq]

/-! ### 3. Weyl Conjugators, Characteristic-Polynomial Separation, and Real Elementary Symmetric Functions -/

private lemma spPermMat_conj_diag {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℂ) :
    ((1 : Matrix (Fin k) (Fin k) ℂ).submatrix σ id) * Matrix.diagonal x * star ((1 : Matrix (Fin k) (Fin k) ℂ).submatrix σ id) = Matrix.diagonal (x ∘ σ) := by
  ext i l; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
  simp only [Matrix.star_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.diagonal_apply, Function.comp_apply]
  have ht (j : Fin k) : ((if σ i = j then (1 : ℂ) else 0) * x j) * star (if σ l = j then (1 : ℂ) else 0) = if j = σ i then (if i = l then x (σ i) else 0) else 0 :=
    if hji : j = σ i then by subst hji; exact if hil : i = l then by subst hil; simp else by simp [show σ l ≠ σ i from fun h => hil (σ.injective h).symm, hil]
    else by simp [Ne.symm hji, hji]
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Explicit Weyl permutation conjugator in `CompactSp k` implementing `θ ↦ θ ∘ σ`. -/
def spKWeylPerm (k : ℕ) (σ : Equiv.Perm (Fin k)) : CompactSp k :=
  let P : Matrix (Fin k) (Fin k) ℂ := (1 : Matrix (Fin k) (Fin k) ℂ).submatrix σ id
  ⟨⟨Matrix.fromBlocks P 0 0 P, by
    have hP : P * Pᴴ = 1 := by simpa [P, Matrix.diagonal_one, Function.comp_def, Matrix.star_eq_conjTranspose] using spPermMat_conj_diag σ (fun _ => 1)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]; simp [hP, Matrix.fromBlocks_one]⟩,
   by
    change (Matrix.fromBlocks P 0 0 P)ᵀ * Jk k * Matrix.fromBlocks P 0 0 P = Jk k
    have hPT : Pᵀ = Pᴴ := by ext i j; simp [P, Matrix.one_apply]
    have hP' : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_unitaryGroup_iff.mpr (by simpa [P, Matrix.diagonal_one, Function.comp_def] using spPermMat_conj_diag σ (fun _ => 1))))
    rw [Matrix.fromBlocks_transpose, show Jk k = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hPT, hP']⟩

/-- Explicit Weyl sign-flip conjugator in `CompactSp k` flipping every coordinate with `ε i = true`. -/
def spKWeylFlips (k : ℕ) (ε : Fin k → Bool) : CompactSp k :=
  let A : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i => if ε i then 0 else 1
  let B : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i => if ε i then -1 else 0
  let C : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal fun i => if ε i then 1 else 0
  ⟨⟨Matrix.fromBlocks A B C A, by
    have hH (f : Fin k → ℂ) (hf : ∀ i, star (f i) = f i) : (Matrix.diagonal f)ᴴ = Matrix.diagonal f := by
      ext i j; by_cases h : i = j; · subst h; simp [hf]
      · simp [h, Ne.symm h]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      hH _ (fun i => by cases ε i <;> simp), hH _ (fun i => by cases ε i <;> simp), hH _ (fun i => by cases ε i <;> simp), Matrix.fromBlocks_multiply]
    have h1 : A * A + B * B = 1 := by ext i j; simp only [A, B, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp }; { simp [h] }
    have h2 : A * C + B * A = 0 := by ext i j; simp only [A, B, C, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp }; { simp [h] }
    have h3 : C * A + A * B = 0 := by ext i j; simp only [A, B, C, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp }; { simp [h] }
    have h4 : C * C + A * A = 1 := by ext i j; simp only [A, C, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp }; { simp [h] }
    change Matrix.fromBlocks (A * A + B * B) (A * C + B * A) (C * A + A * B) (C * C + A * A) = 1
    rw [h1, h2, h3, h4, Matrix.fromBlocks_one]⟩,
   by
    change (Matrix.fromBlocks A B C A)ᵀ * Jk k * Matrix.fromBlocks A B C A = Jk k
    rw [Matrix.fromBlocks_transpose, Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.diagonal_transpose,
      show Jk k = Matrix.fromBlocks 0 (-1) 1 0 from rfl, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, ← sub_eq_add_neg]
    congr 1 <;> (ext i j; simp only [A, B, C, Matrix.sub_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp }; { simp [h] })⟩

/-- Single-coordinate Weyl sign-flip conjugator `θ_r ↦ -θ_r` in `CompactSp k`. -/
def spKWeylFlip (k : ℕ) (r : Fin k) : CompactSp k := spKWeylFlips k fun i => decide (i = r)

private lemma spKTorus_eq_fromBlocks (k : ℕ) (θ : Fin k → ℝ) :
    (spKTorus k θ).1.1 = Matrix.fromBlocks (Matrix.diagonal fun i => eSp 1 (θ i)) 0 0 (Matrix.diagonal fun i => eSp (-1) (θ i)) := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> simp [spKTorus, spTorus, spTorusDiag, Matrix.diagonal]

theorem spKWeylPerm_conj (k : ℕ) (σ : Equiv.Perm (Fin k)) (θ : Fin k → ℝ) :
    spKWeylPerm k σ * spKTorus k θ * (spKWeylPerm k σ)⁻¹ = spKTorus k (θ ∘ σ) := Subtype.ext <| Subtype.ext <| by
  change (spKWeylPerm k σ).1.1 * (spKTorus k θ).1.1 * (spKWeylPerm k σ).1.1ᴴ = (spKTorus k (θ ∘ σ)).1.1
  rw [spKTorus_eq_fromBlocks, spKTorus_eq_fromBlocks]
  simp only [spKWeylPerm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.conjTranspose_zero]
  simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using congrArg₂ (fun X Y => Matrix.fromBlocks X 0 0 Y) (spPermMat_conj_diag σ fun i => eSp 1 (θ i)) (spPermMat_conj_diag σ fun i => eSp (-1) (θ i))

theorem spKWeylFlips_conj (k : ℕ) (ε : Fin k → Bool) (θ : Fin k → ℝ) :
    spKWeylFlips k ε * spKTorus k θ * (spKWeylFlips k ε)⁻¹ = spKTorus k (fun i => if ε i then -θ i else θ i) := Subtype.ext <| Subtype.ext <| by
  change (spKWeylFlips k ε).1.1 * (spKTorus k θ).1.1 * (spKWeylFlips k ε).1.1ᴴ = _
  rw [spKTorus_eq_fromBlocks, spKTorus_eq_fromBlocks]; dsimp only [spKWeylFlips]
  have h1 (t : ℝ) : eSp (-1) t = eSp 1 (-t) ∧ eSp 1 t = eSp (-1) (-t) := ⟨by unfold eSp; congr 1; push_cast; ring, by unfold eSp; congr 1; push_cast; ring⟩
  have hH (f : Fin k → ℂ) (hf : ∀ i, star (f i) = f i) : (Matrix.diagonal f)ᴴ = Matrix.diagonal f := by
    ext i j; by_cases h : i = j; · subst h; simp [hf]
    · simp [h, Ne.symm h]
  rw [Matrix.fromBlocks_conjTranspose, hH _ (fun i => by cases ε i <;> simp), hH _ (fun i => by cases ε i <;> simp), hH _ (fun i => by cases ε i <;> simp),
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 1 <;> (ext i j; simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.zero_apply]; by_cases h : i = j; { subst h; cases ε i <;> simp [(h1 (θ i)).1, (h1 (θ i)).2] }; { simp [h] })

theorem spKWeylFlip_conj (k : ℕ) (r : Fin k) (θ : Fin k → ℝ) :
    spKWeylFlip k r * spKTorus k θ * (spKWeylFlip k r)⁻¹ = spKTorus k (Function.update θ r (-θ r)) := by
  rw [spKWeylFlip, spKWeylFlips_conj]; congr 1; funext i; by_cases h : i = r <;> simp [h]

private lemma compactSp_charpoly_conj (k : ℕ) (V U : CompactSp k) : (V * U * V⁻¹).1.1.charpoly = U.1.1.charpoly := by
  change (V.1.1 * U.1.1 * V⁻¹.1.1).charpoly = U.1.1.charpoly
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1.1 * V.1.1 = 1 from V.1.2.1, Matrix.one_mul]

private lemma spTorus_charpoly (k : ℕ) (θ : Fin k → ℝ) :
    (spKTorus k θ).1.1.charpoly = ∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSp 1 (θ i))) * (Polynomial.X - Polynomial.C (eSp (-1) (θ i)))) := by
  change (Matrix.diagonal (spTorusDiag k θ)).charpoly = _
  rw [Matrix.charpoly_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]; rfl

private lemma exists_perm_cos_of_spTorus_charpoly_eq :
    ∀ {k : ℕ} (θ φ : Fin k → ℝ),
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSp 1 (θ i))) * (Polynomial.X - Polynomial.C (eSp (-1) (θ i))))) =
      (∏ i : Fin k, ((Polynomial.X - Polynomial.C (eSp 1 (φ i))) * (Polynomial.X - Polynomial.C (eSp (-1) (φ i))))) →
      ∃ σ : Equiv.Perm (Fin k), ∀ i, Real.cos (φ i) = Real.cos (θ (σ i))
  | 0, _, _, _ => ⟨1, fun i => i.elim0⟩
  | k + 1, θ, φ, h => by
      have heval := congrArg (Polynomial.eval (eSp 1 (φ 0))) h
      simp only [Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
      rw [show (∏ i : Fin (k + 1), ((eSp 1 (φ 0) - eSp 1 (φ i)) * (eSp 1 (φ 0) - eSp (-1) (φ i)))) = 0 from
          Finset.prod_eq_zero (Finset.mem_univ 0) (by simp), Finset.prod_eq_zero_iff] at heval
      obtain ⟨j, _, hj⟩ := heval
      have hpair : eSp 1 (φ 0) = eSp 1 (θ j) ∨ eSp 1 (φ 0) = eSp (-1) (θ j) := by
        rcases mul_eq_zero.mp hj with h1 | h1; exacts [Or.inl (sub_eq_zero.mp h1), Or.inr (sub_eq_zero.mp h1)]
      have hcos0 : Real.cos (φ 0) = Real.cos (θ j) := by
        have hre (t : ℝ) : (eSp 1 t).re = Real.cos t ∧ (eSp (-1) t).re = Real.cos t :=
          ⟨by rw [show eSp 1 t = Complex.exp ((t : ℂ) * Complex.I) by unfold eSp; simp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
           by rw [show eSp (-1) t = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) by unfold eSp; simp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]⟩
        rcases hpair with h1 | h1
        · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).1] at this
        · have := congrArg Complex.re h1; rwa [(hre (φ 0)).1, (hre (θ j)).2] at this
      have hfac : (Polynomial.X - Polynomial.C (eSp 1 (θ j))) * (Polynomial.X - Polynomial.C (eSp (-1) (θ j))) =
          (Polynomial.X - Polynomial.C (eSp 1 (φ 0))) * (Polynomial.X - Polynomial.C (eSp (-1) (φ 0))) := by
        rcases hpair with h1 | h1
        · have h2 : eSp (-1) (φ 0) = eSp (-1) (θ j) := by rw [← star_eSp 1, ← star_eSp 1, h1]
          rw [h1, h2]
        · have h2 : eSp (-1) (φ 0) = eSp 1 (θ j) := by have hs := congrArg star h1; simpa [star_eSp] using hs
          rw [← h1, ← h2, mul_comm]
      let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
      have hreidx : (∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSp 1 (θ (τ i)))) * (Polynomial.X - Polynomial.C (eSp (-1) (θ (τ i)))))) =
          ∏ i : Fin (k + 1), ((Polynomial.X - Polynomial.C (eSp 1 (φ i))) * (Polynomial.X - Polynomial.C (eSp (-1) (φ i)))) := by
        rw [Equiv.prod_comp τ (fun i => (Polynomial.X - Polynomial.C (eSp 1 (θ i))) * (Polynomial.X - Polynomial.C (eSp (-1) (θ i))))]; exact h
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show τ 0 = j by simp [τ], hfac] at hreidx
      have hne : (Polynomial.X - Polynomial.C (eSp 1 (φ 0))) * (Polynomial.X - Polynomial.C (eSp (-1) (φ 0))) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      obtain ⟨σ', hσ'⟩ := exists_perm_cos_of_spTorus_charpoly_eq (fun i : Fin k => θ (τ i.succ)) (fun i => φ i.succ) (mul_left_cancel₀ hne hreidx)
      let lift : Equiv.Perm (Fin (k + 1)) := ⟨Fin.cases 0 (fun i => (σ' i).succ), Fin.cases 0 (fun i => (σ'.symm i).succ), fun i => Fin.cases rfl (fun l => by simp) i, fun i => Fin.cases rfl (fun l => by simp) i⟩
      exact ⟨lift.trans τ, fun i => Fin.cases (by simp [lift, τ, hcos0]) (fun l => by simpa [lift] using hσ' l) i⟩

/-- **Characteristic-Polynomial Separation of Conjugacy Classes in `CompactSp k`:**
two elements `U, W ∈ CompactSp k` are conjugate in `CompactSp k` iff `U.1.1.charpoly = W.1.1.charpoly`. -/
theorem spK_conj_iff_charpoly_eq (k : ℕ) (U W : CompactSp k) :
    (∃ V : CompactSp k, V * U * V⁻¹ = W) ↔ U.1.1.charpoly = W.1.1.charpoly := by
  refine ⟨by rintro ⟨V, rfl⟩; exact (compactSp_charpoly_conj k V U).symm, fun hcp => ?_⟩
  obtain ⟨V₁, θ, hV₁⟩ := spK_exists_conj_torus k U; obtain ⟨V₂, φ, hV₂⟩ := spK_exists_conj_torus k W
  have hT_cp : (spKTorus k θ).1.1.charpoly = (spKTorus k φ).1.1.charpoly := by rw [← hV₁, ← hV₂, compactSp_charpoly_conj, compactSp_charpoly_conj, hcp]
  rw [spTorus_charpoly, spTorus_charpoly] at hT_cp
  obtain ⟨σ, hσ⟩ := exists_perm_cos_of_spTorus_charpoly_eq θ φ hT_cp
  have hcis {a b : ℝ} (hc : Real.cos a = Real.cos b) : eSp 1 a = eSp 1 b ∨ eSp 1 (-a) = eSp 1 b := by
    have h1 := Real.sin_sq_add_cos_sq a; have h2 := Real.sin_sq_add_cos_sq b; rw [hc] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.sin a ^ 2 = Real.sin b ^ 2) with hs | hs
    · left; simp only [eSp, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    · right; simp only [eSp, Int.cast_one, one_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, hc, hs, neg_neg]
  classical
  let ε : Fin k → Bool := fun i => decide (eSp 1 (θ (σ i)) ≠ eSp 1 (φ i))
  let P : CompactSp k := spKWeylFlips k ε * spKWeylPerm k σ
  have hP : P * spKTorus k θ * P⁻¹ = spKTorus k φ := by
    calc P * spKTorus k θ * P⁻¹ = spKWeylFlips k ε * (spKWeylPerm k σ * spKTorus k θ * (spKWeylPerm k σ)⁻¹) * (spKWeylFlips k ε)⁻¹ := by simp only [P]; group
      _ = spKTorus k (fun i => if ε i then -(θ (σ i)) else θ (σ i)) := by rw [spKWeylPerm_conj, spKWeylFlips_conj]; rfl
      _ = spKTorus k φ := Subtype.ext <| Subtype.ext <| by
        change Matrix.diagonal (spTorusDiag k _) = Matrix.diagonal (spTorusDiag k φ); congr 1; funext a
        have hpos (i : Fin k) : eSp 1 (if ε i then -(θ (σ i)) else θ (σ i)) = eSp 1 (φ i) := by
          by_cases h : eSp 1 (θ (σ i)) = eSp 1 (φ i)
          · simp [ε, h]
          · simp only [ε, decide_eq_true h, ↓reduceIte]; exact (hcis (hσ i).symm).resolve_left h
        rcases a with i | i; · exact hpos i
        · change eSp (-1) _ = eSp (-1) (φ i); rw [← star_eSp 1, ← star_eSp 1, hpos i]
  exact ⟨V₂⁻¹ * P * V₁, by calc (V₂⁻¹ * P * V₁) * U * (V₂⁻¹ * P * V₁)⁻¹ = V₂⁻¹ * (P * (V₁ * U * V₁⁻¹) * P⁻¹) * V₂ := by group
    _ = V₂⁻¹ * (V₂ * W * V₂⁻¹) * V₂ := by rw [hV₁, hP, hV₂]
    _ = W := by group⟩

/-- The `r`-th nontrivial elementary symmetric eigenvalue function `e_{r+1}(U)` on `CompactSp k`. -/
def spKElemSymm (k : ℕ) (r : Fin k) (U : CompactSp k) : ℂ := (-1 : ℂ) ^ (r.1 + 1) * U.1.1.charpoly.coeff (2 * k - 1 - r.1)
/-- Extended elementary symmetric eigenvalue function `e_r(U)` on `CompactSp k` for all `r : ℕ`. -/
def spKElemSymmNat (k : ℕ) (U : CompactSp k) (r : ℕ) : ℂ := if r ≤ 2 * k then (-1 : ℂ) ^ r * U.1.1.charpoly.coeff (2 * k - r) else 0
theorem spKElemSymm_conj (k : ℕ) (r : Fin k) (V U : CompactSp k) : spKElemSymm k r (V * U * V⁻¹) = spKElemSymm k r U := by simp only [spKElemSymm, compactSp_charpoly_conj]
lemma spKElemSymmNat_conj (k : ℕ) (V U : CompactSp k) (r : ℕ) : spKElemSymmNat k (V * U * V⁻¹) r = spKElemSymmNat k U r := by simp only [spKElemSymmNat, compactSp_charpoly_conj]

private lemma continuous_spCharpoly_coeff (k d : ℕ) : Continuous (fun U : CompactSp k => U.1.1.charpoly.coeff d) := by
  have hcentry (i j : SpIdx k) : Continuous (fun U : CompactSp k => U.1.1 i j) :=
    continuous_spMat_entry (continuous_subtype_val.comp continuous_subtype_val) i j
  have hprod_cont : ∀ (S : Finset (SpIdx k)) (f : SpIdx k → CompactSp k → Polynomial ℂ), (∀ i ∈ S, ∀ m, Continuous (fun U => (f i U).coeff m)) → ∀ m, Continuous (fun U => (∏ i ∈ S, f i U).coeff m) := fun S => by
    refine Finset.induction_on S (fun _ _ m => by simpa using continuous_const) fun a s ha ih f hf m => ?_
    simp_rw [Finset.prod_insert ha, Polynomial.coeff_mul]; exact continuous_finsetSum _ fun p _ => (hf a (Finset.mem_insert_self a s) p.1).mul (ih f (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2)
  have hmat (i j : SpIdx k) (m : ℕ) : Continuous (fun U : CompactSp k => (Matrix.charmatrix U.1.1 i j).coeff m) := by
    rw [show (fun U : CompactSp k => (Matrix.charmatrix U.1.1 i j).coeff m) = fun U => (if i = j then (Polynomial.X : Polynomial ℂ).coeff m else 0) - if m = 0 then U.1.1 i j else 0 from
      funext fun U => if hij : i = j then by subst hij; cases m <;> simp [Matrix.charmatrix_apply_eq] else by cases m <;> simp [hij]]
    exact continuous_const.sub (if hm : m = 0 then by simpa [hm] using hcentry i j else by simpa [hm] using (continuous_const : Continuous fun _ : CompactSp k => (0 : ℂ)))
  rw [show (fun U : CompactSp k => U.1.1.charpoly.coeff d) = fun U => ∑ σ : Equiv.Perm (SpIdx k), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : SpIdx k, Matrix.charmatrix U.1.1 (σ i) i).coeff d from
    funext fun U => by rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]; exact Finset.sum_congr rfl fun σ _ => by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul (hprod_cont Finset.univ (fun i U => Matrix.charmatrix U.1.1 (σ i) i) (fun i _ m => hmat (σ i) i m) d)

theorem continuous_spKElemSymm (k : ℕ) (r : Fin k) : Continuous (spKElemSymm k r) := continuous_const.mul (continuous_spCharpoly_coeff k (2 * k - 1 - r.1))
lemma continuous_spKElemSymmNat (k r : ℕ) : Continuous (fun U : CompactSp k => spKElemSymmNat k U r) :=
  if hr : r ≤ 2 * k then by simp only [spKElemSymmNat, hr, ↓reduceIte]; exact continuous_const.mul (continuous_spCharpoly_coeff k (2 * k - r))
  else by simp only [spKElemSymmNat, hr, ↓reduceIte]; exact continuous_const

def spFinsetElemSymm {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) (r : ℕ) : ℂ := ∑ I ∈ S.powersetCard r, ∏ i ∈ I, x i
lemma spFinsetElemSymm_insert {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (x : α → ℂ) (r : ℕ) :
    spFinsetElemSymm (insert a s) x (r + 1) = spFinsetElemSymm s x (r + 1) + x a * spFinsetElemSymm s x r := by
  unfold spFinsetElemSymm; rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1; rw [Finset.sum_image (fun I hI J hJ h => by
      have haI : a ∉ I := fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h'); have haJ : a ∉ J := fun h' => ha ((Finset.mem_powersetCard.mp hJ).1 h')
      simpa [Finset.erase_insert haI, Finset.erase_insert haJ] using congrArg (fun T => T.erase a) h), Finset.mul_sum]
    exact Finset.sum_congr rfl fun I hI => Finset.prod_insert fun h' => ha ((Finset.mem_powersetCard.mp hI).1 h')
  · rw [Finset.disjoint_left]; intro T hT1 hT2; obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hT2; exact ha ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self a I))
private lemma spProd_X_sub_C_coeff {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    ∀ r ≤ S.card, (∏ i ∈ S, (Polynomial.X - Polynomial.C (x i))).coeff (S.card - r) = (-1 : ℂ) ^ r * spFinsetElemSymm S x r := by
  refine Finset.induction_on S (fun r hr => by have hr0 : r = 0 := (by simpa using hr); subst hr0; simp [spFinsetElemSymm]) fun a s ha ih r hr => ?_
  have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree ≤ s.card := (Polynomial.natDegree_prod_le _ _).trans_eq (by simp)
  rw [Finset.card_insert_of_notMem ha] at hr ⊢; rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  cases r with
  | zero =>
      have hc0 : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff (s.card + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [Nat.sub_zero, Polynomial.coeff_X_mul, hc0, mul_zero, sub_zero, show s.card = s.card - 0 by rfl, ih 0 (Nat.zero_le _)]; simp [spFinsetElemSymm]
  | succ r =>
      by_cases hlast : r = s.card
      · subst hlast; have h0 : spFinsetElemSymm s x (s.card + 1) = 0 := by simp [spFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (Nat.lt_succ_self s.card)]
        rw [Nat.sub_self, Polynomial.coeff_X_mul_zero, zero_sub, show (0 : ℕ) = s.card - s.card by omega, ih s.card le_rfl, spFinsetElemSymm_insert ha, h0, zero_add, pow_succ]; ring
      · rw [show s.card + 1 - (r + 1) = (s.card - (r + 1)) + 1 by omega, Polynomial.coeff_X_mul, ih (r + 1) (by omega), show (s.card - (r + 1)) + 1 = s.card - r by omega, ih r (by omega), spFinsetElemSymm_insert ha, pow_succ]; ring

lemma spKElemSymmNat_torus (k : ℕ) (θ : Fin k → ℝ) (r : ℕ) : spKElemSymmNat k (spKTorus k θ) r = spFinsetElemSymm Finset.univ (spTorusDiag k θ) r := by
  have hcard : (Finset.univ : Finset (SpIdx k)).card = 2 * k := by simp [Fintype.card_sum, two_mul]
  unfold spKElemSymmNat; by_cases hr : r ≤ 2 * k
  · rw [if_pos hr]; change (-1 : ℂ) ^ r * (Matrix.diagonal (spTorusDiag k θ)).charpoly.coeff (2 * k - r) = _; rw [Matrix.charpoly_diagonal]
    have hcoeff := spProd_X_sub_C_coeff (Finset.univ : Finset (SpIdx k)) (spTorusDiag k θ) r (by omega); rw [hcard] at hcoeff; rw [hcoeff, ← mul_assoc, ← mul_pow]; norm_num
  · rw [if_neg hr]; symm; simp [spFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Finset.univ : Finset (SpIdx k)).card < r by omega)]
lemma spKElemSymm_eq_nat (k : ℕ) (r : Fin k) (U : CompactSp k) : spKElemSymm k r U = spKElemSymmNat k U (r.1 + 1) := by
  simp only [spKElemSymm, spKElemSymmNat, show r.1 + 1 ≤ 2 * k by omega, ↓reduceIte, show 2 * k - (r.1 + 1) = 2 * k - 1 - r.1 by omega]

private lemma spTorusDiag_swap (k : ℕ) (θ : Fin k → ℝ) (a : SpIdx k) :
    spTorusDiag k θ (Sum.swap a) = star (spTorusDiag k θ a) ∧ spTorusDiag k θ a * spTorusDiag k θ (Sum.swap a) = 1 := by
  rcases a with i | i <;> exact ⟨by simp [spTorusDiag, star_eSp], by simp [spTorusDiag, eSp_mul, eSp]⟩
lemma spFinsetElemSymm_symm_palin {k : ℕ} (S : Finset (Fin k)) (θ : Fin k → ℝ) (p : ℕ) (hp : p ≤ 2 * S.card) :
    let T : Finset (SpIdx k) := S.image Sum.inl ∪ S.image Sum.inr
    spFinsetElemSymm T (spTorusDiag k θ) (2 * S.card - p) = spFinsetElemSymm T (spTorusDiag k θ) p ∧
    star (spFinsetElemSymm T (spTorusDiag k θ) p) = spFinsetElemSymm T (spTorusDiag k θ) p := by
  intro T
  have hsw_inj : Function.Injective (Sum.swap : SpIdx k → SpIdx k) := fun a b h => by simpa [Sum.swap_swap] using congrArg Sum.swap h
  have hdisj : Disjoint (S.image Sum.inl : Finset (SpIdx k)) (S.image Sum.inr) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hTcard : T.card = 2 * S.card := by rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective, two_mul]
  have hTswap : ∀ a, a ∈ T ↔ Sum.swap a ∈ T := fun a => by rcases a with i | i <;> simp [T, Finset.mem_union, Finset.mem_image]
  have hTprod : ∏ a ∈ T, spTorusDiag k θ a = 1 := by
    rw [Finset.prod_union hdisj, Finset.prod_image (fun _ _ _ _ h => Sum.inl_injective h), Finset.prod_image (fun _ _ _ _ h => Sum.inr_injective h), ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => (spTorusDiag_swap k θ (Sum.inl i)).2
  have hne (a : SpIdx k) : spTorusDiag k θ a ≠ 0 := by rcases a with i | i <;> exact Complex.exp_ne_zero _
  have hstar : star (spFinsetElemSymm T (spTorusDiag k θ) p) = spFinsetElemSymm T (spTorusDiag k θ) p := by
    unfold spFinsetElemSymm; rw [star_sum]
    refine Finset.sum_bij (fun I _ => I.image Sum.swap) ?_ (fun _ _ _ _ h => Finset.image_injective hsw_inj h) ?_ ?_
    · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTswap b).mp (hI.1 hb), (Finset.card_image_of_injective _ hsw_inj).trans hI.2⟩
    · intro J hJ; refine ⟨J.image Sum.swap, ?_, by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by rw [← hba, ← hcb, Sum.swap_swap]; exact hc, fun ha => ⟨Sum.swap a, ⟨a, ha, rfl⟩, Sum.swap_swap a⟩⟩⟩
      rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨fun a ha => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha; exact (hTswap b).mp (hJ.1 hb), (Finset.card_image_of_injective _ hsw_inj).trans hJ.2⟩
    · intro I _; rw [star_prod, Finset.prod_image (fun _ _ _ _ h => hsw_inj h)]; exact Finset.prod_congr rfl fun a _ => (spTorusDiag_swap k θ a).1.symm
  refine ⟨?_, hstar⟩; rw [← hstar]; unfold spFinsetElemSymm; rw [star_sum]
  refine Finset.sum_bij (fun I _ => T \ I) ?_ (fun I hI J hJ h => by
    have hI' := (Finset.mem_powersetCard.mp hI).1; have hJ' := (Finset.mem_powersetCard.mp hJ).1
    simpa [Finset.sdiff_sdiff_eq_self hI', Finset.sdiff_sdiff_eq_self hJ'] using congrArg (fun K => T \ K) h) ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hI.1, hTcard, hI.2]; omega⟩
  · intro J hJ; rw [Finset.mem_powersetCard] at hJ; refine ⟨T \ J, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ.1, hTcard, hJ.2]⟩, Finset.sdiff_sdiff_eq_self hJ.1⟩
  · intro I hI; rw [star_prod]; apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun a _ => hne a)
    rw [Finset.prod_sdiff (Finset.mem_powersetCard.mp hI).1, hTprod, ← Finset.prod_mul_distrib]
    exact (Finset.prod_eq_one fun a _ => by rw [← (spTorusDiag_swap k θ a).1]; exact (spTorusDiag_swap k θ a).2).symm

private lemma spKElemSymmNat_palin_and_star (k : ℕ) (U : CompactSp k) (r : ℕ) (hr : r ≤ 2 * k) :
    spKElemSymmNat k U (2 * k - r) = spKElemSymmNat k U r ∧ star (spKElemSymmNat k U r) = spKElemSymmNat k U r := by
  obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U
  rw [← spKElemSymmNat_conj k V U (2 * k - r), ← spKElemSymmNat_conj k V U r, hV, spKElemSymmNat_torus, spKElemSymmNat_torus]
  have hT : (Finset.univ : Finset (Fin k)).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr = Finset.univ := by ext a; rcases a with i | i <;> simp
  simpa [hT, Fintype.card_fin] using spFinsetElemSymm_symm_palin (Finset.univ : Finset (Fin k)) θ r (by simpa using hr)

/-- Every `spKElemSymm k r` is real-valued (`star = id`) on `CompactSp k`. -/
theorem spKElemSymm_star (k : ℕ) (r : Fin k) (U : CompactSp k) : star (spKElemSymm k r U) = spKElemSymm k r U := by
  rw [spKElemSymm_eq_nat]; exact (spKElemSymmNat_palin_and_star k U (r.1 + 1) (by omega)).2

/-- The `k` real class functions `(spKElemSymm k r U)_{r : Fin k}` uniquely determine `U.1.1.charpoly`. -/
theorem spKElemSymm_eq_iff_charpoly_eq (k : ℕ) (U W : CompactSp k) :
    (∀ r : Fin k, spKElemSymm k r U = spKElemSymm k r W) ↔ U.1.1.charpoly = W.1.1.charpoly := by
  have hdeg (X : CompactSp k) : X.1.1.charpoly.natDegree = 2 * k := by simp [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, two_mul]
  have hlead (X : CompactSp k) : X.1.1.charpoly.coeff (2 * k) = 1 := by have hm := (Matrix.charpoly_monic X.1.1).leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg] at hm
  refine ⟨fun h => ?_, fun h r => by simp [spKElemSymm, h]⟩; ext m
  by_cases hmgt : 2 * k < m
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact hmgt)]
  · have hcoeff (X : CompactSp k) : X.1.1.charpoly.coeff m = (-1 : ℂ) ^ (2 * k - m) * spKElemSymmNat k X (2 * k - m) := by
      simp only [spKElemSymmNat, show 2 * k - m ≤ 2 * k by omega, ↓reduceIte, show 2 * k - (2 * k - m) = m by omega, ← mul_assoc, ← mul_pow]; norm_num
    rw [hcoeff U, hcoeff W]; congr 1
    by_cases hm0 : m = 0
    · subst hm0; rw [(spKElemSymmNat_palin_and_star k U 0 (by omega)).1, (spKElemSymmNat_palin_and_star k W 0 (by omega)).1]
      simp [spKElemSymmNat, hlead U, hlead W]
    · by_cases hmeq : m = 2 * k
      · subst hmeq; simp [spKElemSymmNat, hlead U, hlead W]
      · by_cases hhi : k ≤ m
        · let r : Fin k := ⟨2 * k - 1 - m, by omega⟩
          have hr := h r; rw [spKElemSymm_eq_nat, spKElemSymm_eq_nat] at hr; rwa [show r.1 + 1 = 2 * k - m by dsimp [r]; omega] at hr
        · rw [(spKElemSymmNat_palin_and_star k U m (by omega)).1, (spKElemSymmNat_palin_and_star k W m (by omega)).1]
          let r : Fin k := ⟨m - 1, by omega⟩
          have hr := h r; rw [spKElemSymm_eq_nat, spKElemSymm_eq_nat] at hr; rwa [show r.1 + 1 = m by dsimp [r]; omega] at hr

end
end EverythingIsALie.CompactLie