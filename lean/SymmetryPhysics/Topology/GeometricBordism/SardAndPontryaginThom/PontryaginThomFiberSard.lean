/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem

/-!
# Easy Sard Fiber-Injective Perturbation (`n + 1 < k`, `n + k + 2 ≤ N`)

Given a smooth family `A : M → (ℝ^{n+k} →L[ℝ] ℝ^N)` of linear maps on a compact smooth
`n`-manifold `e : M ↪ ℝ^{n+k}` that are injective on `normalSubspace n e x` at every `x : M`,
this module applies Sard's theorem (`sard_criticalValues_measure_zero`) in the matrix space
`ℝ^{(n+k) * N}` (`n + k + 2 ≤ N`) to produce a small constant linear perturbation `P` avoiding all
fiberwise kernels, yielding a continuous fiberwise-injective two-stage homotopy
`L : I × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` from `A` to `padVec`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

section SardFiberPerturbation

private lemma easy_sard_measure_zero_on {m d : ℕ} (hmd : m < d)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' U) = 0 := by
  have hall : criticalSetOn f U = U := by
    ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp at hle; omega
  rw [← hall]; exact sard_criticalValues_measure_zero hU hf

private def vecToMat {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) : Matrix (Fin N) (Fin m) ℝ :=
  fun a j => P (finProdFinEquiv (j, a))

private def matToVec {m N : ℕ} (M : Matrix (Fin N) (Fin m) ℝ) : EuclideanSpace ℝ (Fin (m * N)) :=
  (WithLp.equiv 2 (Fin (m * N) → ℝ)).symm fun idx =>
    M (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1

private lemma matToVec_vecToMat {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) :
    matToVec (vecToMat P) = P := by
  ext idx
  simp only [matToVec, vecToMat, WithLp.equiv_symm_apply]
  exact congrArg P (finProdFinEquiv.apply_symm_apply idx)

private def vecToCLM {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin N → ℝ)).symm (vecToMat P *ᵥ v)
      map_add' := fun u v => by ext a; change (vecToMat P *ᵥ (u + v)) a = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => by ext a; change (vecToMat P *ᵥ (c • u)) a = _; rw [Matrix.mulVec_smul]; rfl }

private lemma norm_vecToCLM_le {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N)))
    (v : EuclideanSpace ℝ (Fin m)) : ‖vecToCLM P v‖ ≤ ‖P‖ * ‖v‖ := by
  have hsq : ‖vecToCLM P v‖ ^ 2 ≤ (‖P‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hP_sum : ∑ idx : Fin (m * N), ‖P idx‖ ^ 2 = ∑ a : Fin N, ∑ j : Fin m, (vecToMat P a j) ^ 2 := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
        simp [vecToMat, Real.norm_eq_abs, sq_abs]
    rw [hP_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin m => vecToMat P a j) (fun j : Fin m => v j)
    have hv_eq : ∑ j : Fin m, (v j) ^ 2 = ∑ j : Fin m, ‖v j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have hlhs : ‖(vecToCLM P v) a‖ ^ 2 = (∑ j : Fin m, vecToMat P a j * v j) ^ 2 := by
      simp [vecToCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [hlhs, ← hv_eq]; exact hcs
  nlinarith [norm_nonneg (vecToCLM P v), mul_nonneg (norm_nonneg P) (norm_nonneg v)]

/-- **Easy Sard fiber perturbation (`n + 1 < k`, `n + k + 2 ≤ N`):**
Given a smooth family `A : M → (ℝ^{n+k} →L[ℝ] ℝ^N)` injective on `normalSubspace n e x`, there
exists a continuous family `L : I × M → (ℝ^{n+k} →L[ℝ] ℝ^N)` injective on `normalSubspace n e x`
for every `(s, x) ∈ I × M`, with `L (0, x) = A x` and `L (1, x) = padVec hN0`. -/
theorem exists_injective_normal_homotopy_to_padVec {n k N : ℕ} (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hA_cd : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ A)
    (hA_inj : ∀ x : M, ∀ v ∈ normalSubspace n e x, A x v = 0 → v = 0) :
    ∃ L : unitInterval × M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)),
      Continuous L ∧
      (∀ p : unitInterval × M, ∀ v ∈ normalSubspace n e p.2, L p v = 0 → v = 0) ∧
      (∀ x : M, L (0, x) = A x) ∧
      (∀ x : M, L (1, x) = padVec (by omega : n + k ≤ N)) := by
  have hN0 : n + k ≤ N := by omega
  let m : ℕ := n + k; have hm_pos : 1 ≤ m := by omega
  let m₁ : ℕ := m - 1; have hm_eq : m = m₁ + 1 := by omega
  let finM : Fin (m₁ + 1) ≃ Fin m := finCongr hm_eq.symm
  let D_of : (x : M) → NormalTrivData n m (Nat.le_add_right n k) e x := fun x =>
    Classical.choice (exists_normalTrivData (Nat.le_add_right n k) he himm x)
  obtain ⟨s_cov, hs_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (D_of x).W) (fun x => (D_of x).hW_open)
    (fun x _ => mem_iUnion.mpr ⟨x, (D_of x).hx₀W⟩)
  let badSet : M → Fin m → Set (EuclideanSpace ℝ (Fin (m * N))) := fun x₀ i =>
    {P | ∃ (x : M) (v : EuclideanSpace ℝ (Fin m)) (r : ℝ),
      x ∈ (D_of x₀).W ∧ v ∈ normalSubspace n e x ∧ v i ≠ 0 ∧
      vecToCLM P v = -(r • A x v + padVec hN0 v)}
  have hbad_zero : ∀ x₀ : M, ∀ i : Fin m, volume (badSet x₀ i) = 0 := fun x₀ i => by
    let D := D_of x₀
    let domDim : ℕ := n + (m - n) + 1 + m₁ * N
    have hdom_lt : domDim < m * N := by
      have h1 : m * N = m₁ * N + N := by rw [hm_eq, Nat.add_mul, one_mul]
      dsimp [domDim]; omega
    let projU : EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun a => q ⟨a.1, by omega⟩
          map_add' := fun _ _ => by ext a; rfl
          map_smul' := fun _ _ => by ext a; rfl }
    let projW : EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin (m - n)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun b => q ⟨n + b.1, by omega⟩
          map_add' := fun _ _ => by ext b; rfl
          map_smul' := fun _ _ => by ext b; rfl }
    let projR : EuclideanSpace ℝ (Fin domDim) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) ⟨n + (m - n), by omega⟩
    let projQ : Fin m₁ → EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun j =>
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun a =>
            q ⟨n + (m - n) + 1 + (finProdFinEquiv (j, a)).1, by
              have := (finProdFinEquiv (j, a)).2; omega⟩
          map_add' := fun _ _ => by ext a; rfl
          map_smul' := fun _ _ => by ext a; rfl }
    let vFn : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin m) := fun q =>
      normalProj n e (D.cM.symm (projU q)) (D.B (projW q))
    let U_dom : Set (EuclideanSpace ℝ (Fin domDim)) :=
      {q | projU q ∈ D.cM.target ∧ (vFn q) i ≠ 0}
    have hP_cd : ContDiffOn ℝ ∞ (fun u => normalProj n e (D.cM.symm u)) D.cM.target :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiff_normalProj he himm).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas D.hcM)))
    have hA_loc : ContDiffOn ℝ ∞ (fun u => A (D.cM.symm u)) D.cM.target :=
      contMDiffOn_iff_contDiffOn.mp (hA_cd.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas D.hcM)))
    have hvFn_cd : ContDiffOn ℝ ∞ vFn (projU ⁻¹' D.cM.target) :=
      (hP_cd.comp projU.contDiff.contDiffOn (mapsTo_preimage _ _)).clm_apply
        (D.B.comp projW).contDiff.contDiffOn
    have hU_open : IsOpen U_dom :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hvFn_cd.continuousOn).isOpen_inter_preimage
        (D.cM.open_target.preimage projU.continuous) isOpen_ne
    let i0 : Fin (m₁ + 1) := finM.symm i
    let vNorm : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin m) := fun q =>
      ((vFn q) i)⁻¹ • vFn q
    have hvNorm_cd : ContDiffOn ℝ ∞ vNorm U_dom :=
      (((EuclideanSpace.proj i).contDiff.comp_contDiffOn (hvFn_cd.mono fun _ hq => hq.1)).inv
        fun _ hq => hq.2).smul (hvFn_cd.mono fun _ hq => hq.1)
    let colI : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin N) := fun q =>
      -(projR q • (A (D.cM.symm (projU q)) (vNorm q)) + padVec hN0 (vNorm q)) -
        ∑ j : Fin m₁, (vNorm q (finM (i0.succAbove j))) • projQ j q
    have hcolI_cd : ContDiffOn ℝ ∞ colI U_dom := by
      have h1 : ContDiffOn ℝ ∞ (fun q => A (D.cM.symm (projU q)) (vNorm q)) U_dom :=
        (hA_loc.comp projU.contDiff.contDiffOn fun _ hq => hq.1).clm_apply hvNorm_cd
      have h2 : ContDiffOn ℝ ∞ (fun q => padVec hN0 (vNorm q)) U_dom :=
        (padVec hN0).contDiff.comp_contDiffOn hvNorm_cd
      have hsum : ContDiffOn ℝ ∞ (fun q => ∑ j : Fin m₁,
          (vNorm q (finM (i0.succAbove j))) • projQ j q) U_dom :=
        ContDiffOn.sum fun j _ =>
          ((EuclideanSpace.proj (finM (i0.succAbove j))).contDiff.comp_contDiffOn hvNorm_cd).smul
            (projQ j).contDiff.contDiffOn
      exact ((projR.contDiff.contDiffOn.smul h1).add h2).neg.sub hsum
    let colVec : EuclideanSpace ℝ (Fin domDim) → Fin m → EuclideanSpace ℝ (Fin N) := fun q col =>
      i0.succAboveCases (colI q) (fun j => projQ j q) (finM.symm col)
    let Ψ : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin (m * N)) := fun q =>
      matToVec fun a col => colVec q col a
    have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_dom := by
      refine (EuclideanSpace.equiv (Fin (m * N)) ℝ).symm.contDiff.comp_contDiffOn ?_
      rw [contDiffOn_pi]; intro idx
      let col := (finProdFinEquiv.symm idx).1; let a := (finProdFinEquiv.symm idx).2
      change ContDiffOn ℝ ∞ (fun q => colVec q col a) U_dom
      by_cases hcol : finM.symm col = i0
      · have hfn : (fun q => colVec q col a) = fun q => colI q a := funext fun q => by
          simp [colVec, hcol]
        rw [hfn]; exact (EuclideanSpace.proj a).contDiff.comp_contDiffOn hcolI_cd
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hcol
        have hfn : (fun q => colVec q col a) = fun q => projQ j q a := funext fun q => by
          simp [colVec, ← hj]
        rw [hfn]; exact (EuclideanSpace.proj a).contDiff.comp_contDiffOn (projQ j).contDiff.contDiffOn
    have hsub : badSet x₀ i ⊆ Ψ '' U_dom := by
      rintro P ⟨x, v, r, hxW, hv_norm, hvi, hPv⟩
      have hxu : D.cM x ∈ D.cM.target := D.cM.map_source (D.hW_sub hxW)
      obtain ⟨w, hw⟩ := (D.hA_bij x hxW).2 (D.σ v)
      have hv_eq : normalProj n e x (D.B w) = v := by
        have hF_range : LinearMap.range ((normalProj n e x).comp D.B).toLinearMap = normalSubspace n e x := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rintro _ ⟨w', rfl⟩; exact normalProj_mem e x _
          · have hF_inj : Injective ((normalProj n e x).comp D.B) := fun w₁ w₂ h =>
              (D.hA_bij x hxW).1 (congrArg D.σ h)
            rw [LinearMap.finrank_range_of_inj hF_inj, finrank_normalSubspace (himm x),
              finrank_euclideanSpace_fin]
        rw [← hF_range] at hv_norm; rcases hv_norm with ⟨w', hw'⟩
        have hww' : w = w' := (D.hA_bij x hxW).1 (by
          rw [hw]; exact congrArg D.σ hw'.symm)
        rw [hww']; exact hw'
      let q : EuclideanSpace ℝ (Fin domDim) := (WithLp.equiv 2 _).symm fun t =>
        if h1 : t.1 < n then D.cM x ⟨t.1, h1⟩
        else if h2 : t.1 < n + (m - n) then w ⟨t.1 - n, by omega⟩
        else if h3 : t.1 = n + (m - n) then r
        else
          let idxQ : Fin (m₁ * N) := ⟨t.1 - (n + (m - n) + 1), by have ht := t.2; dsimp [domDim] at ht; omega⟩
          let j := (finProdFinEquiv.symm idxQ).1
          let a := (finProdFinEquiv.symm idxQ).2
          vecToMat P a (finM (i0.succAbove j))
      have hqU : projU q = D.cM x := by ext a; simp [projU, q]
      have hqW : projW q = w := by
        ext b; simp only [projW, q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.equiv_symm_apply]
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun idx => w idx) (Fin.ext (by simp))
      have hqR : projR q = r := by
        change q ⟨n + (m - n), _⟩ = r
        simp only [q, WithLp.equiv_symm_apply]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos True.intro]
      have hqQ : ∀ j : Fin m₁, ∀ a : Fin N, projQ j q a = vecToMat P a (finM (i0.succAbove j)) :=
        fun j a => by
          simp only [projQ, q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.equiv_symm_apply]
          have hlt := (finProdFinEquiv (j, a)).2
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have heq_idx : (⟨n + (m - n) + 1 + (finProdFinEquiv (j, a)).1 - (n + (m - n) + 1),
              by omega⟩ : Fin (m₁ * N)) = finProdFinEquiv (j, a) := Fin.ext (by simp)
          rw [heq_idx, Equiv.symm_apply_apply]
      have hcx : D.cM.symm (projU q) = x := by rw [hqU, D.cM.left_inv (D.hW_sub hxW)]
      have hqv : vFn q = v := by simp [vFn, hcx, hqW, hv_eq]
      refine ⟨q, ⟨hqU ▸ hxu, hqv ▸ hvi⟩, ?_⟩
      rw [← matToVec_vecToMat P]; change matToVec _ = matToVec _; congr 1; ext a col
      change colVec q col a = vecToMat P a col
      have hcol_eq : col = finM (finM.symm col) := (finM.apply_symm_apply col).symm
      rw [hcol_eq]
      refine i0.succAboveCases ?_ ?_ (finM.symm col)
      · have hcol_i : colVec q (finM i0) = colI q := by simp [colVec]
        rw [hcol_i, show finM i0 = i from finM.apply_symm_apply i]
        have hv'_eq : vNorm q = (v i)⁻¹ • v := by simp [vNorm, hqv]
        have hPv' : vecToCLM P (vNorm q) = -(r • A x (vNorm q) + padVec hN0 (vNorm q)) := by
          rw [hv'_eq, map_smul, map_smul, map_smul, smul_comm r (v i)⁻¹, ← smul_add, ← smul_neg, hPv]
        have hsum_P : (vecToCLM P (vNorm q)) a =
            vecToMat P a i + ∑ j : Fin m₁, (vNorm q (finM (i0.succAbove j))) *
              vecToMat P a (finM (i0.succAbove j)) := by
          change ∑ col' : Fin m, vecToMat P a col' * vNorm q col' = _
          rw [← finM.sum_comp, Fin.sum_univ_succAbove _ i0]
          have hv'i : vNorm q i = 1 := by simp [vNorm, hqv, inv_mul_cancel₀ hvi]
          rw [show finM i0 = i from finM.apply_symm_apply i, hv'i, mul_one]
          congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin N) => u a) hPv'
        rw [hsum_P] at h1
        change (-(projR q • A (D.cM.symm (projU q)) (vNorm q) + padVec hN0 (vNorm q)) -
          ∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) • projQ j q) a = vecToMat P a i
        rw [hqR, hcx, PiLp.sub_apply]
        have hsum_q : (∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) • projQ j q) a =
            ∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) * vecToMat P a (finM (i0.succAbove j)) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, smul_eq_mul, hqQ j a]
        rw [hsum_q, ← h1]; ring
      · intro j
        have hcol_j : colVec q (finM (i0.succAbove j)) = projQ j q := by simp [colVec]
        rw [hcol_j]; exact hqQ j a
    exact measure_mono_null hsub (easy_sard_measure_zero_on hdom_lt hU_open hΨ_cd)
  let Bad : Set (EuclideanSpace ℝ (Fin (m * N))) := ⋃ x₀ ∈ s_cov, ⋃ i : Fin m, badSet x₀ i
  have hBad_zero : volume Bad = 0 :=
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun x₀ _ =>
      measure_iUnion_null fun i => hbad_zero x₀ i
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m * N))) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨P_vec, hP_ball, hP_not_bad⟩ : ∃ P_vec ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m * N))) (1 / 2),
      P_vec ∉ Bad := by
    by_contra hall; push Not at hall
    exact hball_pos.ne' (measure_mono_null hall hBad_zero)
  have hP_norm : ‖P_vec‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hP_ball
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) := vecToCLM P_vec
  have hP_le : ∀ v : EuclideanSpace ℝ (Fin m), ‖P v‖ ≤ (1 / 2) * ‖v‖ := fun v =>
    (norm_vecToCLM_le P_vec v).trans (mul_le_mul_of_nonneg_right hP_norm.le (norm_nonneg v))
  have hBP_inj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℝ (Fin m),
      (padVec hN0 + t • P) v = 0 → v = 0 := fun t ht v hv0 => by
    by_contra hne
    have h1 : ‖padVec hN0 v‖ = ‖v‖ := norm_padVec hN0 v
    have h2 : ‖t • P v‖ ≤ (1 / 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hP_le v)
    have h3 : padVec hN0 v = -(t • P v) := eq_neg_of_add_eq_zero_left hv0
    have h4 : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
      calc ‖v‖ = ‖padVec hN0 v‖ := h1.symm
        _ = ‖t • P v‖ := by rw [h3, norm_neg]
        _ ≤ (1 / 2) * ‖v‖ := h2
    linarith [norm_pos_iff.mpr hne]
  let L₁ : unitInterval × M → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun p =>
    (1 - 2 * (p.1 : ℝ)) • A p.2 + (2 * (p.1 : ℝ)) • (padVec hN0 + P)
  let L₂ : unitInterval × M → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun p =>
    padVec hN0 + (2 - 2 * (p.1 : ℝ)) • P
  let L : unitInterval × M → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N)) := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then L₁ p else L₂ p
  have hL₁_cont : Continuous L₁ :=
    (((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul
      (hA_cd.continuous.comp continuous_snd)).add
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).smul continuous_const))
  have hL₂_cont : Continuous L₂ :=
    continuous_const.add ((continuous_const.sub
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).smul continuous_const)
  have hL_cont : Continuous L := by
    let S₁ : Set (unitInterval × M) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let S₂ : Set (unitInterval × M) := {p | 1 / 2 ≤ (p.1 : ℝ)}
    have hS₁ : IsClosed S₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    rw [← continuousOn_univ, ← (eq_univ_of_forall fun p : unitInterval × M => le_total (p.1 : ℝ) (1 / 2) :
      S₁ ∪ S₂ = Set.univ)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
    · exact hL₁_cont.continuousOn.congr fun p hp => if_pos hp
    · exact hL₂_cont.continuousOn.congr fun p hp => by
        unfold L; split_ifs with hle
        · have heq : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
          ext v; simp [L₁, L₂, heq]; norm_num
        · rfl
  refine ⟨L, hL_cont, fun ⟨s, x⟩ v hv hL0 => ?_, fun x => by
      change (if (0 : ℝ) ≤ 1 / 2 then L₁ (0, x) else L₂ (0, x)) = A x
      rw [if_pos (by norm_num)]; ext v; simp [L₁],
    fun x => by
      change (if (1 : ℝ) ≤ 1 / 2 then L₁ (1, x) else L₂ (1, x)) = padVec hN0
      rw [if_neg (by norm_num)]; ext v; simp [L₂]⟩
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have hL_eq : L (s, x) = (1 - 2 * (s : ℝ)) • A x + (2 * (s : ℝ)) • (padVec hN0 + P) := if_pos hs
    rw [hL_eq] at hL0
    have hL0' : (1 - 2 * (s : ℝ)) • A x v + (2 * (s : ℝ)) • (padVec hN0 v + P v) = 0 := hL0
    by_cases hs0 : (s : ℝ) = 0
    · simp only [hs0, mul_zero, sub_zero, one_smul, zero_smul, add_zero] at hL0'
      exact hA_inj x v hv hL0'
    · have hs_pos : 0 < 2 * (s : ℝ) := by linarith [lt_of_le_of_ne s.2.1 (Ne.symm hs0)]
      by_contra hne
      obtain ⟨i, hvi⟩ : ∃ i : Fin m, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
      obtain ⟨x₀, hx₀s, hxW⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
      apply hP_not_bad
      refine mem_iUnion₂.mpr ⟨x₀, hx₀s, mem_iUnion.mpr ⟨i, x, v, (1 - 2 * (s : ℝ)) / (2 * (s : ℝ)),
        hxW, hv, hvi, ?_⟩⟩
      have hdiv : ((1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) • A x v + (padVec hN0 v + P v) = 0 := by
        have hmul := congrArg ((2 * (s : ℝ))⁻¹ • ·) hL0'
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, smul_zero] at hmul
        rw [div_eq_inv_mul]; exact hmul
      have hsum : ((1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) • A x v + padVec hN0 v + P v = 0 := by
        rw [add_assoc]; exact hdiv
      exact eq_neg_of_add_eq_zero_right hsum
  · push Not at hs
    have hL_eq : L (s, x) = padVec hN0 + (2 - 2 * (s : ℝ)) • P := if_neg (not_le.mpr hs)
    rw [hL_eq] at hL0
    exact hBP_inj (2 - 2 * (s : ℝ)) ⟨by linarith [s.2.2], by linarith⟩ v hL0

end SardFiberPerturbation

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
