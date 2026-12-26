/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomDiskExpansion
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TubularNeighborhood

/-!
# Tubular Retraction of the Grassmannian and Euclidean Smooth Approximation

This module provides the geometric and analytic primitives used for smooth approximation into
`MO(k, N)`:

1. **Smooth embedding and tubular retraction of `Gr_k(ℝ^N) ⊂ ℝ^{N²}`:** `grEmbed k N` is a `C^∞`
   injective immersion (`contMDiff_grEmbed`, `mfderiv_grEmbed_injective`), yielding a canonical
   tubular neighborhood `grTubular k N` and uniform `δ`-tube retraction bound
   `exists_grTube_delta`.
2. **Smooth bump cutoffs and Euclidean smooth approximation:** `exists_smooth_cutoff` and
   `exists_contDiffOn_approx_of_isCompact` on any finite-dimensional real normed space.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tubular

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Smooth Tubular Retraction of `Grassmannian k N ⊂ ℝ^{N²}` -/

section GrassmannianTubularRetract

lemma gr_dim_le (k N : ℕ) : k * (N - k) ≤ N * N := by
  by_cases h : k ≤ N
  · exact Nat.mul_le_mul h (Nat.sub_le N k)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), mul_zero]; exact Nat.zero_le _

/-- Smooth Euclidean embedding `Gr_k(ℝ^N) ↪ ℝ^{N²}` sending `P` to its flattened projection matrix. -/
def grEmbed (k N : ℕ) (P : Grassmannian k N) : EuclideanSpace ℝ (Fin (N * N)) :=
  matToEuclid P.1

lemma grEmbed_injective (k N : ℕ) : Injective (grEmbed k N) := fun _ _ h =>
  Subtype.ext (by simpa [grEmbed] using congrArg euclidToMat h)

lemma norm_grProjVec_sub_le {k N : ℕ} (P Q : Grassmannian k N) (v : EuclideanSpace ℝ (Fin N)) :
    ‖grProjVec P v - grProjVec Q v‖ ≤ ‖grEmbed k N P - grEmbed k N Q‖ * ‖v‖ := by
  have hsq : ‖grProjVec P v - grProjVec Q v‖ ^ 2 ≤
      (‖grEmbed k N P - grEmbed k N Q‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL : ∀ i : Fin N, ‖(grProjVec P v - grProjVec Q v) i‖ ^ 2 ≤
        (∑ j : Fin N, (P.1 i j - Q.1 i j) ^ 2) * (∑ j : Fin N, (v j) ^ 2) := fun i => by
      have hdiff : (grProjVec P v - grProjVec Q v) i = ∑ j : Fin N, (P.1 i j - Q.1 i j) * v j := by
        change (P.1 *ᵥ v) i - (Q.1 *ᵥ v) i = _
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Real.norm_eq_abs, sq_abs, hdiff]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => P.1 i j - Q.1 i j) (fun j => v j)
    have hsum1 : ∑ i : Fin N, ‖(grProjVec P v - grProjVec Q v) i‖ ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin N, (P.1 i j - Q.1 i j) ^ 2) * (∑ j : Fin N, (v j) ^ 2) := by
      rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hL i
    have hsum2 : ∑ idx : Fin (N * N), ‖(grEmbed k N P - grEmbed k N Q) idx‖ ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, (P.1 i j - Q.1 i j) ^ 2 := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsymm : finProdFinEquiv.symm (finProdFinEquiv (j, i)) = (j, i) :=
        finProdFinEquiv.symm_apply_apply (j, i)
      change ‖P.1 (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2
          (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1 -
        Q.1 (finProdFinEquiv.symm (finProdFinEquiv (j, i))).2
          (finProdFinEquiv.symm (finProdFinEquiv (j, i))).1‖ ^ 2 = (P.1 i j - Q.1 i j) ^ 2
      rw [hsymm, Real.norm_eq_abs, sq_abs]
    rw [hsum2]
    simpa [Real.norm_eq_abs, sq_abs] using hsum1
  nlinarith [norm_nonneg (grProjVec P v - grProjVec Q v),
    mul_nonneg (norm_nonneg (grEmbed k N P - grEmbed k N Q)) (norm_nonneg v)]

lemma contDiffOn_mat_inv_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {s : Set E} {M : E → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x => M x i j) s)
    (hdet : ∀ x ∈ s, (M x).det ≠ 0) (i j : Fin k) : ContDiffOn ℝ ∞ (fun x => (M x)⁻¹ i j) s := by
  have hdet_fn : ∀ {F : Matrix (Fin k) (Fin k) ℝ → Matrix (Fin k) (Fin k) ℝ},
      (∀ a b, ContDiffOn ℝ ∞ (fun x => F (M x) a b) s) →
      ContDiffOn ℝ ∞ (fun x => (F (M x)).det) s := fun hF => by
    simp_rw [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun a _ => hF (σ a) a)
  have hadj : ContDiffOn ℝ ∞ (fun x => (M x).adjugate i j) s := by
    simp_rw [Matrix.adjugate_apply]
    exact hdet_fn (F := fun A => A.updateRow j (Pi.single i 1)) fun a b => by
      by_cases h : a = j
      · subst h; simp only [Matrix.updateRow_self]; exact contDiffOn_const
      · simp only [Matrix.updateRow_ne h]; exact hM a b
  exact (((hdet_fn (F := id) hM).inv hdet).mul hadj).congr fun x _ => by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']

/-- `grEmbed k N : Gr_k(ℝ^N) → ℝ^{N²}` is `C^∞` smooth. -/
theorem contMDiff_grEmbed (k N : ℕ) :
    ContMDiff (𝓡 (k * (N - k))) (𝓡 (N * N)) ∞ (grEmbed k N) := by
  intro P₀
  let e := Classical.choose (grChart_exists_mem P₀)
  have hP₀ : P₀ ∈ grChartSource e := Classical.choose_spec (grChart_exists_mem P₀)
  have hchart_mem : grChart e ∈ atlas (EuclideanSpace ℝ (Fin (k * (N - k)))) (Grassmannian k N) :=
    ⟨e, rfl⟩
  have hcd_entry : ∀ i j : Fin N, ContDiff ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => (graphProj e (euclidToMat y)).1 i j) := by
    intro i j
    rw [← contDiffOn_univ]
    have hA : ∀ b a, ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => euclidToMat y b a) univ :=
      fun b a => (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (a, b))).contDiff.contDiffOn
    have hB : ∀ r c, ContDiffOn ℝ ∞
        (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) => graphFrame e (euclidToMat y) r c) univ := fun r c => by
      dsimp [graphFrame]; cases e.symm r with | inl _ => exact contDiffOn_const | inr b => exact hA b c
    have hG0 : ∀ a₁ a₂, ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) =>
        (1 + (euclidToMat y)ᵀ * euclidToMat y : Matrix (Fin k) (Fin k) ℝ) a₁ a₂) univ := fun a₁ a₂ => by
      change ContDiffOn ℝ ∞ (fun y => (1 : Matrix (Fin k) (Fin k) ℝ) a₁ a₂ +
        ∑ b : Fin (N - k), euclidToMat y b a₁ * euclidToMat y b a₂) univ
      exact contDiffOn_const.add (ContDiffOn.sum fun b _ => (hA b a₁).mul (hA b a₂))
    have hG := contDiffOn_mat_inv_smooth hG0 (fun y _ => (isUnit_det_one_add_transpose_mul _).ne_zero)
    change ContDiffOn ℝ ∞ (fun y => ∑ a₂ : Fin k, (∑ a₁ : Fin k, graphFrame e (euclidToMat y) i a₁ *
        (1 + (euclidToMat y)ᵀ * euclidToMat y : Matrix (Fin k) (Fin k) ℝ)⁻¹ a₁ a₂) *
      graphFrame e (euclidToMat y) j a₂) univ
    exact ContDiffOn.sum fun a₂ _ => (ContDiffOn.sum fun a₁ _ => (hB i a₁).mul (hG a₁ a₂)).mul (hB j a₂)
  have hcomp_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (k * (N - k))) =>
      grEmbed k N ((grChart e).symm y)) := by
    refine (EuclideanSpace.equiv (Fin (N * N)) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun idx => ?_)
    exact hcd_entry (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1
  have hchart_md : ContMDiffAt (𝓡 (k * (N - k))) (𝓡 (k * (N - k))) ∞ (grChart e) P₀ :=
    (contMDiffOn_of_mem_maximalAtlas (I := 𝓡 (k * (N - k))) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓡 (k * (N - k))) (n := ∞) hchart_mem)).contMDiffAt
      ((isOpen_grChartSource e).mem_nhds hP₀)
  refine (hcomp_cd.contMDiff.contMDiffAt.comp P₀ hchart_md).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_grChartSource e).mem_nhds hP₀] with P hP
  simp [(grChart e).left_inv hP]

/-- `grEmbed k N : Gr_k(ℝ^N) → ℝ^{N²}` is a smooth immersion. -/
theorem mfderiv_grEmbed_injective (k N : ℕ) (P₀ : Grassmannian k N) :
    Injective (mfderiv (𝓡 (k * (N - k))) (𝓡 (N * N)) (grEmbed k N) P₀) := by
  let e := Classical.choose (grChart_exists_mem P₀)
  have hP₀ : P₀ ∈ grChartSource e := Classical.choose_spec (grChart_exists_mem P₀)
  let U : Set (EuclideanSpace ℝ (Fin (N * N))) := {y | (block11 e (euclidToMat y)).det ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage <| continuousOn_univ.mp <|
    continuousOn_matrix_det fun a₁ a₂ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e (Sum.inl a₂), e (Sum.inl a₁)))).continuous.continuousOn
  let g : EuclideanSpace ℝ (Fin (N * N)) → EuclideanSpace ℝ (Fin (k * (N - k))) :=
    fun y => matToEuclid (block21 e (euclidToMat y) * (block11 e (euclidToMat y))⁻¹)
  have hg_cd : ContDiffOn ℝ ∞ g U := by
    refine (EuclideanSpace.equiv (Fin (k * (N - k))) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]; intro idx
    have hB11 : ∀ a₁ a₂, ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (N * N)) =>
        block11 e (euclidToMat y) a₁ a₂) U := fun a₁ a₂ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e (Sum.inl a₂), e (Sum.inl a₁)))).contDiff.contDiffOn
    have hB21 : ∀ b a, ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (N * N)) =>
        block21 e (euclidToMat y) b a) U := fun b a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e (Sum.inl a), e (Sum.inr b)))).contDiff.contDiffOn
    have hinv := contDiffOn_mat_inv_smooth hB11 (fun _ hy => hy)
    change ContDiffOn ℝ ∞ (fun y => ∑ l : Fin k,
      block21 e (euclidToMat y) (finProdFinEquiv.symm idx).2 l *
        (block11 e (euclidToMat y))⁻¹ l (finProdFinEquiv.symm idx).1) U
    exact ContDiffOn.sum fun l _ => (hB21 _ l).mul (hinv l _)
  have hP₀U : grEmbed k N P₀ ∈ U := by
    change (block11 e (euclidToMat (matToEuclid P₀.1))).det ≠ 0
    rw [euclidToMat_matToEuclid]; exact hP₀
  have hg_md : MDifferentiableAt (𝓡 (N * N)) (𝓡 (k * (N - k))) g (grEmbed k N P₀) :=
    ((hg_cd.contDiffAt (hU_open.mem_nhds hP₀U)).contMDiffAt).mdifferentiableAt (by simp)
  have hemb_md : MDifferentiableAt (𝓡 (k * (N - k))) (𝓡 (N * N)) (grEmbed k N) P₀ :=
    (contMDiff_grEmbed k N P₀).mdifferentiableAt (by simp)
  have hcomp_eq : (g ∘ grEmbed k N) =ᶠ[𝓝 P₀] (chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) P₀) := by
    filter_upwards [(isOpen_grChartSource e).mem_nhds hP₀] with P _
    change matToEuclid (block21 e (euclidToMat (matToEuclid P.1)) *
      (block11 e (euclidToMat (matToEuclid P.1)))⁻¹) = grChart e P
    rw [euclidToMat_matToEuclid]; rfl
  have hcomp_mfd := mfderiv_comp P₀ hg_md hemb_md
  rw [hcomp_eq.mfderiv_eq] at hcomp_mfd
  have hchart_id : mfderiv (𝓡 (k * (N - k))) (𝓡 (k * (N - k)))
      (chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) P₀) P₀ =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 (k * (N - k))) P₀) := by
    have hmd_c : MDifferentiableAt (𝓡 (k * (N - k))) (𝓡 (k * (N - k)))
        (chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) P₀) P₀ :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 (k * (N - k))) (n := ∞)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 (k * (N - k))) P₀)).contMDiffAt
        ((chartAt _ P₀).open_source.mem_nhds (mem_chart_source _ P₀))).mdifferentiableAt (by simp)
    rw [hmd_c.mfderiv]
    have hev : writtenInExtChartAt (𝓡 (k * (N - k))) (𝓡 (k * (N - k))) P₀
        (chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) P₀) =ᶠ[𝓝 (extChartAt (𝓡 (k * (N - k))) P₀ P₀)] id := by
      filter_upwards [(chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) P₀).open_target.mem_nhds
        ((chartAt _ P₀).map_source (mem_chart_source _ P₀))] with y hy
      simp [writtenInExtChartAt, extChartAt, (chartAt _ P₀).right_inv hy]; rfl
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ, hev.fderiv_eq, fderiv_id]; rfl
  rw [hchart_id] at hcomp_mfd
  intro u v huv
  have h1 := DFunLike.congr_fun hcomp_mfd u
  have h2 := DFunLike.congr_fun hcomp_mfd v
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  change u = _ at h1; change v = _ at h2; rw [h1, h2, huv]

/-- Canonical tubular neighborhood of `Gr_k(ℝ^N)` inside `ℝ^{N²}`. -/
def grTubular (k N : ℕ) :
    TubularNeighborhood (gr_dim_le k N) (contMDiff_grEmbed k N) (mfderiv_grEmbed_injective k N) :=
  Classical.choice (compactSubmanifold_tubularNeighborhood (gr_dim_le k N)
    (contMDiff_grEmbed k N) (mfderiv_grEmbed_injective k N) (grEmbed_injective k N))

/-- Uniform `δ`-tube around `grEmbed k N (Gr_k(ℝ^N))` on which the tubular retraction stays inside
`grTubular.nbhd` and moves points by at most `η`. -/
theorem exists_grTube_delta (k N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ P : Grassmannian k N, ∀ Q : EuclideanSpace ℝ (Fin (N * N)),
      ‖Q - grEmbed k N P‖ < δ →
      ∃ hQ : Q ∈ (grTubular k N).nbhd,
        ‖grEmbed k N ((grTubular k N).retract ⟨Q, hQ⟩) - grEmbed k N P‖ < η := by
  let T := grTubular k N
  have hloc : ∀ P : Grassmannian k N, ∃ r > 0,
      Metric.ball (grEmbed k N P) (2 * r) ⊆ (T.nbhd : Set _) ∧
      ∀ Q (hQ : Q ∈ T.nbhd), ‖Q - grEmbed k N P‖ < 2 * r →
        ‖grEmbed k N (T.retract ⟨Q, hQ⟩) - grEmbed k N P‖ < η / 2 := fun P => by
    have hP_mem : grEmbed k N P ∈ T.nbhd := T.mem_nbhd_of_mem_range P
    have hcont : ContinuousAt (fun q : T.nbhd => grEmbed k N (T.retract q)) ⟨grEmbed k N P, hP_mem⟩ :=
      ((contMDiff_grEmbed k N).continuous.comp T.contMDiff_retract.continuous).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp T.nbhd.isOpen (grEmbed k N P) hP_mem
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := hcont (η / 2) (half_pos hη)
    let m := min r₁ r₂
    have hm_pos : 0 < m := lt_min hr₁ hr₂
    let r := m / 3
    have h2r_lt : 2 * r < m := by dsimp [r]; linarith
    refine ⟨r, by positivity,
      (Metric.ball_subset_ball (h2r_lt.trans_le (min_le_left _ _)).le).trans hr₁_sub,
      fun Q hQ hdist => ?_⟩
    have hd : dist (⟨Q, hQ⟩ : T.nbhd) ⟨grEmbed k N P, hP_mem⟩ < r₂ := by
      change dist Q (grEmbed k N P) < r₂
      rw [dist_eq_norm]
      exact hdist.trans (h2r_lt.trans_le (min_le_right _ _))
    simpa [dist_eq_norm, T.retract_apply_emb P] using hr₂_sub hd
  choose r hr_pos hr_sub hr_bound using hloc
  have hcov : (univ : Set (Grassmannian k N)) ⊆
      ⋃ P : Grassmannian k N, grEmbed k N ⁻¹' Metric.ball (grEmbed k N P) (r P) := fun P _ =>
    mem_iUnion.mpr ⟨P, Metric.mem_ball_self (hr_pos P)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun P => Metric.isOpen_ball.preimage (contMDiff_grEmbed k N).continuous) hcov
  by_cases hs_emp : s.Nonempty
  · let δ := s.inf' hs_emp r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_emp).mpr fun P _ => hr_pos P
    refine ⟨δ, hδ_pos, fun P Q hPQ => ?_⟩
    have hmem := hs (mem_univ P)
    simp only [mem_iUnion, exists_prop] at hmem
    rcases hmem with ⟨P₀, hP₀s, hPP₀⟩
    have hδ_le : δ ≤ r P₀ := Finset.inf'_le r hP₀s
    have hQP₀ : ‖Q - grEmbed k N P₀‖ < 2 * r P₀ := by
      have h1 : ‖grEmbed k N P - grEmbed k N P₀‖ < r P₀ := by simpa [dist_eq_norm] using hPP₀
      calc ‖Q - grEmbed k N P₀‖ = ‖(Q - grEmbed k N P) + (grEmbed k N P - grEmbed k N P₀)‖ := by abel_nf
        _ ≤ ‖Q - grEmbed k N P‖ + ‖grEmbed k N P - grEmbed k N P₀‖ := norm_add_le _ _
        _ < δ + r P₀ := add_lt_add hPQ h1
        _ ≤ 2 * r P₀ := by linarith
    have hQ : Q ∈ T.nbhd := hr_sub P₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hQP₀)
    refine ⟨hQ, ?_⟩
    have h1 := hr_bound P₀ Q hQ hQP₀
    have h2 : ‖grEmbed k N P - grEmbed k N P₀‖ < η / 2 := by
      have hP_lt : ‖grEmbed k N P - grEmbed k N P₀‖ < 2 * r P₀ := by
        have : ‖grEmbed k N P - grEmbed k N P₀‖ < r P₀ := by simpa [dist_eq_norm] using hPP₀
        linarith [hr_pos P₀]
      simpa [T.retract_apply_emb P] using hr_bound P₀ (grEmbed k N P) (T.mem_nbhd_of_mem_range P) hP_lt
    calc ‖grEmbed k N (T.retract ⟨Q, hQ⟩) - grEmbed k N P‖
        = ‖(grEmbed k N (T.retract ⟨Q, hQ⟩) - grEmbed k N P₀) -
            (grEmbed k N P - grEmbed k N P₀)‖ := by abel_nf
      _ ≤ ‖grEmbed k N (T.retract ⟨Q, hQ⟩) - grEmbed k N P₀‖ +
          ‖grEmbed k N P - grEmbed k N P₀‖ := norm_sub_le _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  · refine ⟨1, zero_lt_one, fun P _ _ => ?_⟩
    have hmem := hs (mem_univ P)
    simp only [Finset.not_nonempty_iff_eq_empty.mp hs_emp, Finset.notMem_empty, iUnion_of_empty,
      iUnion_empty, mem_empty_iff_false] at hmem

end GrassmannianTubularRetract

/-! ### 2. Smooth Bump Cutoffs and Euclidean Smooth Approximation -/

section EuclideanSmoothApprox

/-- Smooth cutoff function `ρ : E → [0, 1]` equal to `1` on an open neighborhood `W` of a compact
set `K` and with compact `tsupport ρ ⊆ U` inside an open set `U ⊇ K`. -/
theorem exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ρ : E → ℝ) (W : Set E),
      ContDiff ℝ ∞ ρ ∧ (∀ x, ρ x ∈ Set.Icc (0 : ℝ) 1) ∧
      IsOpen W ∧ K ⊆ W ∧ (∀ x ∈ W, ρ x = 1) ∧
      tsupport ρ ⊆ U ∧ IsCompact (tsupport ρ) := by
  have hrad : ∀ x ∈ K, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ U := fun x hx => by
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    exact ⟨R / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hRU⟩
  choose r hr_pos hr_sub using fun x : K => hrad x.1 x.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
  let bump : ∀ x : K, ContDiffBump x.1 := fun x => ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let b : K → E → ℝ := fun x y => bump x y
  let ρ : E → ℝ := fun y => Real.smoothTransition (∑ x ∈ s, b x y)
  let W : Set E := ⋃ x ∈ s, Metric.ball x.1 (r x)
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (ContDiff.sum fun x _ => (bump x).contDiff)
  have hρ_Icc : ∀ y, ρ y ∈ Set.Icc (0 : ℝ) 1 := fun y =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hρ_one : ∀ y ∈ W, ρ y = 1 := fun y hy => by
    rcases mem_iUnion₂.mp hy with ⟨x, hxs, hyx⟩
    apply Real.smoothTransition.one_of_one_le
    have hbx : b x y = 1 := (bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    calc (1 : ℝ) = b x y := hbx.symm
      _ ≤ ∑ x' ∈ s, b x' y :=
        Finset.single_le_sum (f := fun x' => b x' y) (fun x' _ => (bump x').nonneg) hxs
  let C : Set E := ⋃ x ∈ s, Metric.closedBall x.1 (2 * r x)
  have hC_compact : IsCompact C := s.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  have hsupp_sub : tsupport ρ ⊆ C := by
    refine closure_minimal (fun y hy => ?_) hC_compact.isClosed
    by_contra hyC
    have hsum0 : ∑ x ∈ s, b x y = 0 := Finset.sum_eq_zero fun x hxs => by
      have hy_not : y ∉ Metric.ball x.1 (2 * r x) := fun hb =>
        hyC (mem_biUnion hxs (Metric.ball_subset_closedBall hb))
      by_contra hne
      have : y ∈ Function.support (bump x) := hne
      rw [(bump x).support_eq] at this
      exact hy_not this
    exact hy (by simp [ρ, hsum0])
  exact ⟨ρ, W, hρ_cd, hρ_Icc, hW_open, hs, hρ_one,
    hsupp_sub.trans (iUnion₂_subset fun x _ => hr_sub x),
    hC_compact.of_isClosed_subset isClosed_closure hsupp_sub⟩

/-- Uniform `ε`-approximation of a continuous map `f : U → F` on a compact subset `C ⊆ U` by a
`C^∞` map `g` on an open neighborhood `V` of `C` with `V ⊆ U`. -/
theorem exists_contDiffOn_approx_of_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U C : Set E} (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    {f : E → F} (hf : ContinuousOn f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Set E) (g : E → F),
      IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ g V ∧ ∀ x ∈ V, ‖g x - f x‖ < ε := by
  have hloc : ∀ x ∈ C, ∃ r > 0, Metric.ball x (2 * r) ⊆ U ∧
      ∀ y ∈ Metric.ball x (2 * r), ‖f y - f x‖ < ε := fun x hx => by
    obtain ⟨R₁, hR₁, hR₁U⟩ := Metric.isOpen_iff.mp hU x (hCU hx)
    have hcont : ContinuousAt f x := hf.continuousAt (hU.mem_nhds (hCU hx))
    obtain ⟨R₂, hR₂, hR₂ε⟩ := Metric.continuousAt_iff.mp hcont ε hε
    let m := min R₁ R₂
    have hm_pos : 0 < m := lt_min hR₁ hR₂
    let r := m / 3
    have h2r_lt : 2 * r < m := by dsimp [r]; linarith
    refine ⟨r, by positivity,
      (Metric.ball_subset_ball (h2r_lt.trans_le (min_le_left _ _)).le).trans hR₁U,
      fun y hy => ?_⟩
    have hy2 : dist y x < R₂ := (Metric.mem_ball.mp hy).trans (h2r_lt.trans_le (min_le_right _ _))
    simpa [dist_eq_norm] using hR₂ε hy2
  choose r hr_pos hr_sub hr_dist using fun x : C => hloc x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩)
  let bump : ∀ x : C, ContDiffBump x.1 := fun x => ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let b : C → E → ℝ := fun x y => bump x y
  let S : E → ℝ := fun y => ∑ x ∈ s, b x y
  let V : Set E := {y | 0 < S y}
  let g : E → F := fun y => (S y)⁻¹ • ∑ x ∈ s, b x y • f x.1
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun x _ => (bump x).contDiff
  have hV_open : IsOpen V := isOpen_lt continuous_const hS_cd.continuous
  have hCV : C ⊆ V := fun y hy => by
    rcases mem_iUnion₂.mp (hs hy) with ⟨x, hxs, hyx⟩
    have h1 : b x y = 1 := (bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hyx)
    have hle : (1 : ℝ) ≤ S y :=
      h1 ▸ Finset.single_le_sum (f := fun x' => b x' y) (fun x' _ => (bump x').nonneg) hxs
    change 0 < S y; linarith
  have hVU : V ⊆ U := fun y hy => by
    have hne : ∃ x ∈ s, b x y ≠ 0 := by
      by_contra hall; push Not at hall
      linarith [show 0 < S y from hy, Finset.sum_eq_zero hall]
    rcases hne with ⟨x, _, hbx⟩
    have hmem : y ∈ Function.support (bump x) := hbx
    rw [(bump x).support_eq] at hmem
    exact hr_sub x hmem
  have hg_cd : ContDiffOn ℝ ∞ g V :=
    (hS_cd.contDiffOn.inv fun y hy => ne_of_gt hy).smul
      (ContDiffOn.sum fun x _ => (bump x).contDiff.contDiffOn.smul contDiffOn_const)
  refine ⟨V, g, hV_open, hCV, hVU, hg_cd, fun y hy => ?_⟩
  have hSpos : 0 < S y := hy
  have hdiff : g y - f y = (S y)⁻¹ • ∑ x ∈ s, b x y • (f x.1 - f y) := by
    simp only [g, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_smul, inv_mul_cancel₀ hSpos.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos)]
  have hsum_lt : ‖∑ x ∈ s, b x y • (f x.1 - f y)‖ < S y * ε := by
    calc ‖∑ x ∈ s, b x y • (f x.1 - f y)‖
        ≤ ∑ x ∈ s, ‖b x y • (f x.1 - f y)‖ := norm_sum_le _ _
      _ = ∑ x ∈ s, b x y * ‖f x.1 - f y‖ := Finset.sum_congr rfl fun x _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bump x).nonneg]
      _ < ∑ x ∈ s, b x y * ε := by
          refine Finset.sum_lt_sum (fun x _ => ?_) ?_
          · by_cases h0 : b x y = 0
            · simp [h0]
            · have hmem : y ∈ Metric.ball x.1 (2 * r x) := by
                have : y ∈ Function.support (bump x) := h0
                rwa [(bump x).support_eq] at this
              have hlt : ‖f x.1 - f y‖ < ε := by rw [norm_sub_rev]; exact hr_dist x y hmem
              exact mul_le_mul_of_nonneg_left hlt.le (bump x).nonneg
          · have hne : ∃ x ∈ s, b x y ≠ 0 := by
              by_contra hall; push Not at hall
              linarith [Finset.sum_eq_zero hall]
            rcases hne with ⟨x, hxs, hbx⟩
            have hmem : y ∈ Metric.ball x.1 (2 * r x) := by
              have : y ∈ Function.support (bump x) := hbx
              rwa [(bump x).support_eq] at this
            have hlt : ‖f x.1 - f y‖ < ε := by rw [norm_sub_rev]; exact hr_dist x y hmem
            exact ⟨x, hxs, mul_lt_mul_of_pos_left hlt
              (lt_of_le_of_ne (bump x).nonneg (Ne.symm hbx))⟩
      _ = S y * ε := by rw [← Finset.sum_mul]
  calc (S y)⁻¹ * ‖∑ x ∈ s, b x y • (f x.1 - f y)‖
      < (S y)⁻¹ * (S y * ε) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSpos)
    _ = ε := inv_mul_cancel_left₀ hSpos.ne' ε

end EuclideanSmoothApprox

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
