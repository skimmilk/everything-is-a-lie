/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalSOEquivariance
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse

/-!
# Veronese Embedding of `ℝℙ²` into `ℝ⁶` and Its Antipodal Single-Flip Normal Frame

1. `stiefelToGr_padStiefel_eq_normalGaussMap`: any orthonormal `k`-frame in `ℝ^{n+k}` whose
   columns lie in `normalSubspace n e x` maps under `stiefelToGr ∘ padStiefel` to `normalGaussMap`.
2. Smooth Veronese embedding `veroneseRP2 : RealProjManifold 2 → EuclideanSpace ℝ (Fin 6)`
   (`[x₀ : x₁ : x₂] ↦ (x₀², x₁², x₂², √2 x₀ x₁, √2 x₀ x₂, √2 x₁ x₂)`), with `ContMDiff`,
   `Injective`, `veroneseRP2_imm`, and `mem_normalSubspace_veroneseRP2_of_eigenvector`.
3. Continuous orthonormal normal `4`-frame `veroneseNormalFrame : C(SmoothSphere 2, Stiefel 4 6)`
   spanning `normalSubspace 2 veroneseRP2 [x]` with antipodal single-flip law
   `veroneseNormalFrame (-x) = reflectFirstOrth 4 • veroneseNormalFrame x`.
-/

noncomputable section

open Set Function Filter Topology Matrix Metric
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Normal-Gauss Identification for Orthonormal Normal Frames -/

/-- If every column of `F : Stiefel k (n + k)` lies in `normalSubspace n e x`, then
`stiefelToGr (padStiefel hN F)` equals `normalGaussMap n e himm hN x`. -/
lemma stiefelToGr_padStiefel_eq_normalGaussMap {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN : n + k ≤ N) {x : M}
    (F : Stiefel k (n + k)) (hcols : ∀ a : Fin k, stiefelCol F a ∈ normalSubspace n e x) :
    stiefelToGr (padStiefel hN F) = normalGaussMap n e himm hN x := by
  let P := normalGaussMap n e himm hN x; let Q := stiefelToGr (padStiefel hN F)
  have hPF : P.1 * (padStiefel hN F).1 = (padStiefel hN F).1 := by
    ext i a
    have hcol : (fun j : Fin N => (padStiefel hN F).1 j a) = (padVec hN (stiefelCol F a) : Fin N → ℝ) := by
      funext j; by_cases hj : j.1 < n + k
      · change (if h : j.1 < n + k then F.1 ⟨j.1, h⟩ a else 0) = _; rw [dif_pos hj, padVec_apply_lt hN _ hj]; rfl
      · change (if h : j.1 < n + k then F.1 ⟨j.1, h⟩ a else 0) = _; rw [dif_neg hj, padVec_apply_ge hN _ (not_lt.mp hj)]
    change (P.1 *ᵥ fun j => (padStiefel hN F).1 j a) i = (padStiefel hN F).1 i a
    rw [hcol, congrFun (normalGaussMap_mulVec_padVec himm hN (hcols a)) i]; exact (congrFun hcol i).symm
  have hPQ : P.1 * Q.1 = Q.1 := by
    change P.1 * ((padStiefel hN F).1 * (padStiefel hN F).1ᵀ) = (padStiefel hN F).1 * (padStiefel hN F).1ᵀ
    rw [← Matrix.mul_assoc, hPF]
  have hQP : Q.1 * P.1 = Q.1 := by
    have := congrArg Matrix.transpose hPQ; rwa [Matrix.transpose_mul, Q.2.1, P.2.1] at this
  let D : Matrix (Fin N) (Fin N) ℝ := P.1 - Q.1
  have hDD : Dᵀ * D = D := by
    rw [show Dᵀ = D by simp only [D, Matrix.transpose_sub, P.2.1, Q.2.1]]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, P.2.2.1, Q.2.2.1, hPQ, hQP, sub_self, sub_zero]
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (D j i) ^ 2 = 0 := by
    have htr : (Dᵀ * D).trace = 0 := by rw [hDD]; simp only [D, Matrix.trace_sub, P.2.2.2, Q.2.2.2, sub_self]
    linarith [show (Dᵀ * D).trace = ∑ i : Fin N, ∑ j : Fin N, (D j i) ^ 2 by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]]
  refine Subtype.ext (eq_of_sub_eq_zero (by
    ext j i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg (D s r)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (D r i)).mp hi j (Finset.mem_univ j)))).symm

/-! ### 2. Isometric Embedding `Sym²(ℝ³) → ℝ⁶` and the Veronese Embedding `ℝℙ² ↪ ℝ⁶` -/

/-- Map a `3 × 3` matrix to its 6 upper-triangular entries scaled by `1` on the diagonal and
`√2` off-diagonal, so `⟪sym3ToVec A, sym3ToVec B⟫ = tr(A B)` for symmetric `A, B`. -/
def sym3ToVec (A : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![A 0 0, A 1 1, A 2 2, Real.sqrt 2 * A 0 1, Real.sqrt 2 * A 0 2, Real.sqrt 2 * A 1 2]

lemma sym3ToVec_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    sym3ToVec (A + B) = sym3ToVec A + sym3ToVec B := by ext i; fin_cases i <;> simp [sym3ToVec, mul_add]

lemma sym3ToVec_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    sym3ToVec (c • A) = c • sym3ToVec A := by ext i; fin_cases i <;> simp [sym3ToVec] <;> ring

lemma sym3ToVec_inner_eq_trace {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    ⟪sym3ToVec A, sym3ToVec B⟫ = (A * B).trace := by
  have hA10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1; have hA20 : A 2 0 = A 0 2 := congrFun (congrFun hA 0) 2
  have hA21 : A 2 1 = A 1 2 := congrFun (congrFun hA 1) 2; have hB10 : B 1 0 = B 0 1 := congrFun (congrFun hB 0) 1
  have hB20 : B 2 0 = B 0 2 := congrFun (congrFun hB 0) 2; have hB21 : B 2 1 = B 1 2 := congrFun (congrFun hB 1) 2
  rw [PiLp.inner_apply, Fin.sum_univ_six, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial, sym3ToVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hA10, hA20, hA21, hB10, hB20, hB21]
  linear_combination (A 0 1 * B 0 1 + A 0 2 * B 0 2 + A 1 2 * B 1 2) * Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private def outer3 (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => u i * v j

private lemma trace_outer3_mul (u v w z : Fin 3 → ℝ) :
    (outer3 u v * outer3 w z).trace = (∑ i : Fin 3, v i * w i) * (∑ j : Fin 3, u j * z j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outer3, Matrix.of_apply, Fin.sum_univ_three]; ring

private def symProdBilin :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => sym3ToVec (Matrix.of fun i j => (u i * v j + v i * u j) / 2)
          map_add' := fun _ _ => by ext k; fin_cases k <;> simp [sym3ToVec] <;> ring
          map_smul' := fun _ _ => by ext k; fin_cases k <;> simp [sym3ToVec] <;> ring }
      map_add' := fun _ _ => by ext v k; fin_cases k <;> simp [sym3ToVec] <;> ring
      map_smul' := fun _ _ => by ext v k; fin_cases k <;> simp [sym3ToVec] <;> ring }

/-- Rank-one symmetric matrix `v vᵀ` mapped into `ℝ⁶` via `sym3ToVec`. -/
def veroneseRaw (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) := sym3ToVec (outer3 v v)

private lemma veroneseRaw_eq_bilin (v : EuclideanSpace ℝ (Fin 3)) : veroneseRaw v = symProdBilin v v := by
  ext k; fin_cases k <;> simp [veroneseRaw, symProdBilin, sym3ToVec, outer3]

lemma contDiff_veroneseRaw : ContDiff ℝ ∞ veroneseRaw := by
  rw [show veroneseRaw = fun v => symProdBilin v v from funext veroneseRaw_eq_bilin]
  exact symProdBilin.contDiff.clm_apply contDiff_id

private lemma fderiv_veroneseRaw_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ veroneseRaw x v = sym3ToVec (outer3 x v + outer3 v x) := by
  have hfd : HasFDerivAt (fun u => symProdBilin u u)
      ((symProdBilin x).comp (ContinuousLinearMap.id ℝ _) +
        (symProdBilin.flip x).comp (ContinuousLinearMap.id ℝ _)) x := by
    simpa [ContinuousLinearMap.flip_apply] using (symProdBilin.hasFDerivAt (x := x)).clm_apply (hasFDerivAt_id x)
  rw [show veroneseRaw = fun u => symProdBilin u u from funext veroneseRaw_eq_bilin, hfd.fderiv]
  ext k; fin_cases k <;> simp [symProdBilin, sym3ToVec, outer3] <;> ring

/-- The Veronese embedding `ℝℙ² ↪ ℝ⁶`: `[x₀ : x₁ : x₂] ↦ (x₀², x₁², x₂², √2 x₀ x₁, √2 x₀ x₂, √2 x₁ x₂)`. -/
def veroneseRP2 : RealProjManifold 2 → EuclideanSpace ℝ (Fin 6) :=
  Quotient.lift (fun x : SmoothSphere 2 => veroneseRaw x.1) fun _ _ h => by
    rcases h with rfl | rfl
    · rfl
    · ext k; fin_cases k <;> simp [veroneseRaw, sym3ToVec, outer3]

@[simp] lemma veroneseRP2_mk (x : SmoothSphere 2) : veroneseRP2 (rpProj 2 x) = veroneseRaw x.1 := rfl

/-- The Veronese embedding `ℝℙ² ↪ ℝ⁶` is `C^∞` smooth. -/
theorem contMDiff_veroneseRP2 : ContMDiff (𝓡 2) (𝓡 6) ∞ veroneseRP2 := by
  intro p; obtain ⟨i, hi⟩ := rpAffineChart_exists_mem 2 p
  have hcm : rpAffineChart 2 i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (RealProjManifold 2) :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  have hcomp : ContMDiffAt (𝓡 2) (𝓡 6) ∞ (fun q => veroneseRaw (rpNormLift 2 i (rpAffineChart 2 i q)).1) p :=
    (contDiff_veroneseRaw.comp ((contDiff_rpNormLift_val 2 i).of_le le_top)).contMDiff.contMDiffAt.comp p
      ((contMDiffOn_of_mem_maximalAtlas hcm).contMDiffAt ((rpAffineChart 2 i).open_source.mem_nhds hi))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(rpAffineChart 2 i).open_source.mem_nhds hi] with q hq
  have hinv : rpProj 2 (rpNormLift 2 i (rpAffineChart 2 i q)) = q := (rpAffineChart 2 i).left_inv hq
  conv_lhs => rw [← hinv]
  rfl

/-- The Veronese embedding `ℝℙ² ↪ ℝ⁶` is injective. -/
theorem injective_veroneseRP2 : Injective veroneseRP2 := by
  intro p q hpq; induction p using Quotient.inductionOn with | h x => induction q using Quotient.inductionOn with | h y =>
  have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
  have h0 : x.1 0 * x.1 0 = y.1 0 * y.1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 0) hpq
  have h1 : x.1 1 * x.1 1 = y.1 1 * y.1 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 1) hpq
  have h2 : x.1 2 * x.1 2 = y.1 2 * y.1 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 2) hpq
  have h3 : x.1 0 * x.1 1 = y.1 0 * y.1 1 := mul_left_cancel₀ hsq2 (congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 3) hpq)
  have h4 : x.1 0 * x.1 2 = y.1 0 * y.1 2 := mul_left_cancel₀ hsq2 (congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 4) hpq)
  have h5 : x.1 1 * x.1 2 = y.1 1 * y.1 2 := mul_left_cancel₀ hsq2 (congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v 5) hpq)
  have hxy : ∀ i j : Fin 3, x.1 i * x.1 j = y.1 i * y.1 j := fun i j => by
    fin_cases i <;> fin_cases j <;> first
      | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
      | (change x.1 1 * x.1 0 = y.1 1 * y.1 0; rw [mul_comm (x.1 1), mul_comm (y.1 1)]; exact h3)
      | (change x.1 2 * x.1 0 = y.1 2 * y.1 0; rw [mul_comm (x.1 2), mul_comm (y.1 2)]; exact h4)
      | (change x.1 2 * x.1 1 = y.1 2 * y.1 1; rw [mul_comm (x.1 2), mul_comm (y.1 2)]; exact h5)
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, x.1 k ≠ 0 := by
    by_contra hall; push Not at hall; exact ne_zero_of_mem_unit_sphere x (PiLp.ext hall)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using hxy k k) with hpos | hneg
  · apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
    have hi := hxy i k; rw [← hpos] at hi; exact mul_right_cancel₀ hk hi
  · apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i
    have hi : x.1 i * x.1 k = (-(y.1 i)) * x.1 k := by
      have := hxy i k; rw [show y.1 k = -(x.1 k) by linarith] at this; linarith
    exact mul_right_cancel₀ hk hi

private lemma rpAffineChart_mfderiv_inj (p : RealProjManifold 2) (i : Fin 3)
    (hi : p ∈ (rpAffineChart 2 i).source) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i) p) := by
  have hcm : rpAffineChart 2 i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (RealProjManifold 2) :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  have hchart_at := (contMDiffOn_of_mem_maximalAtlas hcm).contMDiffAt ((rpAffineChart 2 i).open_source.mem_nhds hi)
  have hsymm_at := (contMDiffOn_symm_of_mem_maximalAtlas hcm).contMDiffAt ((rpAffineChart 2 i).open_target.mem_nhds (mem_univ (rpAffineChart 2 i p)))
  have hmd_id : (mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i).symm (rpAffineChart 2 i p)).comp
      (mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i) p) = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) := by
    rw [← mfderiv_comp p (hsymm_at.mdifferentiableAt (by simp)) (hchart_at.mdifferentiableAt (by simp))]
    have hev : ((rpAffineChart 2 i).symm ∘ rpAffineChart 2 i) =ᶠ[𝓝 p] id := by
      filter_upwards [(rpAffineChart 2 i).open_source.mem_nhds hi] with q hq; exact (rpAffineChart 2 i).left_inv hq
    rw [hev.mfderiv_eq, mfderiv_id]
  intro a b hab
  have ha := congrArg (fun f => f a) hmd_id; have hb := congrArg (fun f => f b) hmd_id
  simp only [ContinuousLinearMap.comp_apply] at ha hb; exact ha.symm.trans ((congrArg _ hab).trans hb)

private lemma rpNormLift_fderiv_orth_and_inj (i : Fin 3) (y₀ w : EuclideanSpace ℝ (Fin 2)) :
    (∑ r : Fin 3, (rpNormLift 2 i y₀).1 r * (fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀ w) r = 0) ∧
    (fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀ w = 0 → w = 0) := by
  let u₀ := rpNormLift 2 i y₀; let v₀ := fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀ w
  have hdiff : DifferentiableAt ℝ (fun y => (rpNormLift 2 i y).1) y₀ :=
    ((contDiff_rpNormLift_val 2 i).differentiable (by simp)) y₀
  constructor
  · have hconst : (fun y : EuclideanSpace ℝ (Fin 2) => ⟪(rpNormLift 2 i y).1, (rpNormLift 2 i y).1⟫) = fun _ => (1 : ℝ) :=
      funext fun y => by rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
    have hfd := hdiff.hasFDerivAt.inner ℝ hdiff.hasFDerivAt; rw [hconst] at hfd
    have hw := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f w) ((hasFDerivAt_const (1 : ℝ) y₀).unique hfd)
    have h0 : ⟪u₀.1, v₀⟫ + ⟪v₀, u₀.1⟫ = 0 := by
      simpa only [_root_.zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, u₀, v₀] using hw.symm
    rw [real_inner_comm u₀.1 v₀] at h0; have h0' : ⟪u₀.1, v₀⟫ = 0 := by linarith
    rw [PiLp.inner_apply] at h0'; simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h0'
  · intro hv0
    let n : EuclideanSpace ℝ (Fin 2) → ℝ := fun y => ‖rpLiftVec 2 i y‖⁻¹
    have hn_diff : DifferentiableAt ℝ n y₀ :=
      (((contDiff_rpLiftVec 2 i).norm ℝ (rpLiftVec_ne_zero 2 i)).inv
        (fun y => norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 i y))).differentiable (by simp) y₀
    have hcoord_fd : ∀ k : Fin 3, HasFDerivAt (fun y => (rpNormLift 2 i y).1 k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀)) y₀ :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp y₀ hdiff.hasFDerivAt
    have hci_fd : HasFDerivAt (fun y => (rpNormLift 2 i y).1 i) (fderiv ℝ n y₀) y₀ :=
      (funext fun y => by simp [rpNormLift, rpLiftVec, n] : (fun y => (rpNormLift 2 i y).1 i) = n) ▸ hn_diff.hasFDerivAt
    have hdn : fderiv ℝ n y₀ w = 0 := by
      simpa [v₀, hv0] using congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f w) (hci_fd.unique (hcoord_fd i))
    have hnne : n y₀ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (rpLiftVec_ne_zero 2 i y₀))
    apply PiLp.ext; intro j
    have hcj_fd := (funext fun y => by simp [rpNormLift, rpLiftVec, n] :
      (fun y => (rpNormLift 2 i y).1 (i.succAbove j)) = n * ⇑(EuclideanSpace.proj (𝕜 := ℝ) j)) ▸
      (hn_diff.hasFDerivAt.mul (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt)
    have hj := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f w) (hcj_fd.unique (hcoord_fd (i.succAbove j)))
    change n y₀ * w j + y₀ j * fderiv ℝ n y₀ w = (fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀ w) (i.succAbove j) at hj
    rw [hdn, mul_zero, add_zero, hv0, PiLp.zero_apply] at hj; exact (mul_eq_zero.mp hj).resolve_left hnne

private lemma veroneseRP2_mfderiv_eq_fderiv (p : RealProjManifold 2) (i : Fin 3)
    (hi : p ∈ (rpAffineChart 2 i).source) (t : TangentSpace (𝓡 2) p) :
    (mfderiv (𝓡 2) (𝓡 6) veroneseRP2 p t : EuclideanSpace ℝ (Fin 6)) =
      fderiv ℝ veroneseRaw (rpNormLift 2 i (rpAffineChart 2 i p)).1
        (fderiv ℝ (fun y => (rpNormLift 2 i y).1) (rpAffineChart 2 i p)
          (mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i) p t)) := by
  have hcm : rpAffineChart 2 i ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (RealProjManifold 2) :=
    IsManifold.subset_maximalAtlas ⟨i, rfl⟩
  have hchart_md : HasMFDerivAt (𝓡 2) (𝓡 2) (rpAffineChart 2 i) p (mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i) p) :=
    (((contMDiffOn_of_mem_maximalAtlas hcm).contMDiffAt ((rpAffineChart 2 i).open_source.mem_nhds hi)).mdifferentiableAt (by simp)).hasMFDerivAt
  let y₀ := rpAffineChart 2 i p; let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 6) := veroneseRaw ∘ fun y => (rpNormLift 2 i y).1
  have hg_ev : veroneseRP2 =ᶠ[𝓝 p] g ∘ rpAffineChart 2 i := by
    filter_upwards [(rpAffineChart 2 i).open_source.mem_nhds hi] with q hq
    have hinv : rpProj 2 (rpNormLift 2 i (rpAffineChart 2 i q)) = q := (rpAffineChart 2 i).left_inv hq
    calc veroneseRP2 q = veroneseRP2 (rpProj 2 (rpNormLift 2 i (rpAffineChart 2 i q))) := by rw [hinv]
      _ = (g ∘ rpAffineChart 2 i) q := veroneseRP2_mk _
  have hg_fd : HasFDerivAt g ((fderiv ℝ veroneseRaw (rpNormLift 2 i y₀).1).comp
      (fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀)) y₀ :=
    ((contDiff_veroneseRaw.differentiable (by simp)) (rpNormLift 2 i y₀).1).hasFDerivAt.comp
      y₀ (((contDiff_rpNormLift_val 2 i).differentiable (by simp)) y₀).hasFDerivAt
  rw [((hg_fd.hasMFDerivAt.comp p hchart_md).congr_of_eventuallyEq hg_ev).mfderiv]; rfl

private lemma veroneseRP2_mfderiv_repr (x : SmoothSphere 2) (t : TangentSpace (𝓡 2) (rpProj 2 x)) :
    ∃ v : EuclideanSpace ℝ (Fin 3), (∑ i : Fin 3, x.1 i * v i = 0) ∧
      (mfderiv (𝓡 2) (𝓡 6) veroneseRP2 (rpProj 2 x) t : EuclideanSpace ℝ (Fin 6)) =
        sym3ToVec (outer3 x.1 v + outer3 v x.1) ∧ (v = 0 → t = 0) := by
  obtain ⟨i, hi⟩ := rpAffineChart_exists_mem 2 (rpProj 2 x)
  let y₀ : EuclideanSpace ℝ (Fin 2) := rpAffineChart 2 i (rpProj 2 x)
  let w : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) (rpAffineChart 2 i) (rpProj 2 x) t
  let u₀ : SmoothSphere 2 := rpNormLift 2 i y₀; let v₀ : EuclideanSpace ℝ (Fin 3) := fderiv ℝ (fun y => (rpNormLift 2 i y).1) y₀ w
  have ⟨horth_raw, hv₀_inj⟩ := rpNormLift_fderiv_orth_and_inj i y₀ w
  have horth_u₀ : ∑ r : Fin 3, u₀.1 r * v₀ r = 0 := horth_raw
  have hchart_inj := rpAffineChart_mfderiv_inj (rpProj 2 x) i hi
  have hchain : (mfderiv (𝓡 2) (𝓡 6) veroneseRP2 (rpProj 2 x) t : EuclideanSpace ℝ (Fin 6)) =
      sym3ToVec (outer3 u₀.1 v₀ + outer3 v₀ u₀.1) :=
    (veroneseRP2_mfderiv_eq_fderiv (rpProj 2 x) i hi t).trans (fderiv_veroneseRaw_apply u₀.1 v₀)
  have hu₀_eq : u₀ = x ∨ u₀ = -x := rpProj_eq_iff.mp ((rpAffineChart 2 i).left_inv hi)
  rcases hu₀_eq with hpos | hneg
  · exact ⟨v₀, by rw [← hpos]; exact horth_u₀, by rw [hchain, hpos], fun hv => hchart_inj ((hv₀_inj hv).trans (map_zero _).symm)⟩
  · exact ⟨-v₀, by
      have hsum : ∑ r : Fin 3, (-x.1 r) * v₀ r = 0 := by simpa [hneg] using horth_u₀
      simpa [show (∑ r : Fin 3, x.1 r * (-v₀ r)) = ∑ r : Fin 3, (-x.1 r) * v₀ r from Finset.sum_congr rfl fun r _ => by ring] using hsum,
      by rw [hchain, hneg]; congr 1; ext r s; simp [outer3], fun hv => hchart_inj ((hv₀_inj (neg_eq_zero.mp hv)).trans (map_zero _).symm)⟩

private lemma sphere2_sq_sum (x : SmoothSphere 2) : ∑ i : Fin 3, x.1 i * x.1 i = 1 := by
  have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
  rw [EuclideanSpace.norm_sq_eq] at h1; simpa [sq] using h1

/-- The Veronese embedding `ℝℙ² ↪ ℝ⁶` is a smooth immersion. -/
theorem veroneseRP2_imm :
    ∀ p : RealProjManifold 2, Injective (mfderiv (𝓡 2) (𝓡 6) veroneseRP2 p) := by
  intro p; obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  change Injective (mfderiv (𝓡 2) (𝓡 6) veroneseRP2 (rpProj 2 x))
  intro t₁ t₂ h
  let u₁ : EuclideanSpace ℝ (Fin 2) := t₁; let u₂ : EuclideanSpace ℝ (Fin 2) := t₂
  suffices h0 : u₁ - u₂ = 0 from sub_eq_zero.mp h0
  obtain ⟨v, horth, hrepr, hvinj⟩ := veroneseRP2_mfderiv_repr x (u₁ - u₂)
  have hzero : sym3ToVec (outer3 x.1 v + outer3 v x.1) = 0 := by
    rw [← hrepr]
    let df : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 6) :=
      mfderiv (𝓡 2) (𝓡 6) veroneseRP2 (rpProj 2 x)
    change df (u₁ - u₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
  have hMs : (outer3 x.1 v + outer3 v x.1)ᵀ = outer3 x.1 v + outer3 v x.1 := by ext r s; simp [outer3, add_comm, mul_comm]
  have htr : ((outer3 x.1 v + outer3 v x.1) * (outer3 x.1 v + outer3 v x.1)).trace = 0 := by
    rw [← sym3ToVec_inner_eq_trace hMs hMs, hzero, inner_zero_left]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, trace_outer3_mul, trace_outer3_mul, trace_outer3_mul, trace_outer3_mul] at htr
  rw [horth, show ∑ i : Fin 3, v i * x.1 i = 0 by simpa [mul_comm] using horth, sphere2_sq_sum x] at htr
  have hvsq : ∑ i : Fin 3, v i * v i = 0 := by linarith
  exact hvinj (PiLp.ext fun r => mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg (v s)).mp hvsq r (Finset.mem_univ r))

/-- Any symmetric `3 × 3` matrix `A` having `x` as an eigenvector maps via `sym3ToVec` into
`normalSubspace 2 veroneseRP2 [x]`. -/
lemma mem_normalSubspace_veroneseRP2_of_eigenvector (x : SmoothSphere 2)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = A) (c : ℝ) (heig : A *ᵥ x.1 = c • x.1) :
    sym3ToVec A ∈ normalSubspace 2 veroneseRP2 (rpProj 2 x) := by
  rintro u ⟨t, rfl⟩; obtain ⟨v, horth, hrepr, _⟩ := veroneseRP2_mfderiv_repr x t
  let tv : EuclideanSpace ℝ (Fin 6) := mfderiv (𝓡 2) (𝓡 6) veroneseRP2 (rpProj 2 x) t
  change ⟪tv, sym3ToVec A⟫ = 0
  rw [show tv = sym3ToVec (outer3 x.1 v + outer3 v x.1) from hrepr, real_inner_comm]
  have hMs : (outer3 x.1 v + outer3 v x.1)ᵀ = outer3 x.1 v + outer3 v x.1 := by ext r s; simp [outer3, add_comm, mul_comm]
  rw [sym3ToVec_inner_eq_trace hA hMs, Matrix.mul_add, Matrix.trace_add]
  have h1 : (A * outer3 x.1 v).trace = ∑ i : Fin 3, (A *ᵥ x.1) i * v i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, outer3, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (A * outer3 v x.1).trace = ∑ i : Fin 3, (A *ᵥ x.1) i * v i := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, hA, show (outer3 v x.1)ᵀ = outer3 x.1 v from by ext r s; simp [outer3, mul_comm], Matrix.trace_mul_comm]; exact h1
  rw [h1, h2, heig, show ∑ i : Fin 3, (c • (x.1 : Fin 3 → ℝ)) i * v i = c * ∑ i : Fin 3, x.1 i * v i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_assoc], horth]; ring

/-! ### 3. Explicit Single-Flip Normal `4`-Frame on `S²` for `veroneseRP2` -/

private def tanU (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := ![1 - x 0 ^ 2 / (1 + x 2), -(x 0 * x 1) / (1 + x 2), -x 0]
private def tanV (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ := ![-(x 0 * x 1) / (1 + x 2), 1 - x 1 ^ 2 / (1 + x 2), -x 1]
private def matW0 (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.sqrt (3 / 2) • (outer3 x x - ((1 : ℝ) / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
private def matW1 (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt 2)⁻¹ • (outer3 (tanU x) (tanU x) - outer3 (tanV x) (tanV x))
private def matW2 (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt 2)⁻¹ • (outer3 (tanU x) (tanV x) + outer3 (tanV x) (tanU x))
private def matE3 : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt 3)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)
private def quatRot (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 - 2 * x 2 ^ 2, 2 * x 1 * x 2, 2 * x 0 * x 2;
     2 * x 1 * x 2, 1 - 2 * x 1 ^ 2, -(2 * x 0 * x 1);
     -(2 * x 0 * x 2), 2 * x 0 * x 1, 2 * x 0 ^ 2 - 1]
private def upperFrameVec (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 4) : EuclideanSpace ℝ (Fin 6) :=
  match a with
  | 0 => quatRot x 0 2 • sym3ToVec (matW0 x) + quatRot x 1 2 • sym3ToVec (matW1 x) + quatRot x 2 2 • sym3ToVec (matW2 x)
  | 1 => quatRot x 0 1 • sym3ToVec (matW0 x) + quatRot x 1 1 • sym3ToVec (matW1 x) + quatRot x 2 1 • sym3ToVec (matW2 x)
  | 2 => quatRot x 0 0 • sym3ToVec (matW0 x) + quatRot x 1 0 • sym3ToVec (matW1 x) + quatRot x 2 0 • sym3ToVec (matW2 x)
  | 3 => sym3ToVec matE3

private lemma tanUV_orthonormal (x : SmoothSphere 2) (hx : 0 ≤ x.1 2) :
    (∑ i : Fin 3, tanU x.1 i * x.1 i = 0) ∧ (∑ i : Fin 3, tanV x.1 i * x.1 i = 0) ∧
    (∑ i : Fin 3, tanU x.1 i * tanU x.1 i = 1) ∧ (∑ i : Fin 3, tanV x.1 i * tanV x.1 i = 1) ∧
    (∑ i : Fin 3, tanU x.1 i * tanV x.1 i = 0) := by
  have h1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have := sphere2_sq_sum x; rw [Fin.sum_univ_three] at this; linarith [sq (x.1 0), sq (x.1 1), sq (x.1 2)]
  have hd : 1 + x.1 2 ≠ 0 := by linarith
  simp only [Fin.sum_univ_three, tanU, tanV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by field_simp [hd]; linear_combination -x.1 0 * h1, by field_simp [hd]; linear_combination -x.1 1 * h1,
    by field_simp [hd]; linear_combination (x.1 0 ^ 2) * h1, by field_simp [hd]; linear_combination (x.1 1 ^ 2) * h1,
    by field_simp [hd]; linear_combination (x.1 0 * x.1 1) * h1⟩

private lemma matW_symm (x : EuclideanSpace ℝ (Fin 3)) :
    (matW0 x)ᵀ = matW0 x ∧ (matW1 x)ᵀ = matW1 x ∧ (matW2 x)ᵀ = matW2 x ∧ matE3ᵀ = matE3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j
  · simp [matW0, outer3, Matrix.one_apply, eq_comm, mul_comm]
  · simp [matW1, outer3, mul_comm]
  · simp only [Matrix.transpose_apply, matW2, Matrix.smul_apply, Matrix.add_apply, outer3, Matrix.of_apply, smul_eq_mul]; ring
  · simp [matE3, Matrix.one_apply, eq_comm]

private lemma upperFrameVec_orthonormal (x : SmoothSphere 2) (hx : 0 ≤ x.1 2) (a b : Fin 4) :
    ⟪upperFrameVec x.1 a, upperFrameVec x.1 b⟫ = if a = b then 1 else 0 := by
  have hxx := sphere2_sq_sum x
  have h1 : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    rw [Fin.sum_univ_three] at hxx; linarith [sq (x.1 0), sq (x.1 1), sq (x.1 2)]
  obtain ⟨hux, hvx, huu, hvv, huv⟩ := tanUV_orthonormal x hx
  have hxu : ∑ i : Fin 3, x.1 i * tanU x.1 i = 0 := by simpa [mul_comm] using hux
  have hxv : ∑ i : Fin 3, x.1 i * tanV x.1 i = 0 := by simpa [mul_comm] using hvx
  have hvu : ∑ i : Fin 3, tanV x.1 i * tanU x.1 i = 0 := by simpa [mul_comm] using huv
  obtain ⟨hsym0, hsym1, hsym2, hsym3⟩ := matW_symm x.1
  have htro : ∀ u v : Fin 3 → ℝ, (outer3 u v).trace = ∑ i : Fin 3, u i * v i := fun _ _ => rfl
  have htr1 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
  have hs2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2); have hs3 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hs32 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hw00 : ⟪sym3ToVec (matW0 x.1), sym3ToVec (matW0 x.1)⟫ = 1 := by
    rw [sym3ToVec_inner_eq_trace hsym0 hsym0]; simp only [matW0, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, trace_outer3_mul, htro, hxx, htr1, smul_eq_mul]; linear_combination (2 / 3) * hs32
  have hw11 : ⟪sym3ToVec (matW1 x.1), sym3ToVec (matW1 x.1)⟫ = 1 := by
    rw [sym3ToVec_inner_eq_trace hsym1 hsym1]; simp only [matW1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, trace_outer3_mul, huu, hvv, huv, hvu, smul_eq_mul]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]; linarith
  have hw22 : ⟪sym3ToVec (matW2 x.1), sym3ToVec (matW2 x.1)⟫ = 1 := by
    rw [sym3ToVec_inner_eq_trace hsym2 hsym2]; simp only [matW2, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, trace_outer3_mul, huu, hvv, huv, hvu, smul_eq_mul]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]; linarith
  have hw33 : ⟪sym3ToVec matE3, sym3ToVec matE3⟫ = 1 := by
    rw [sym3ToVec_inner_eq_trace hsym3 hsym3]; simp only [matE3, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htr1, smul_eq_mul]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]; linarith
  have hw01 : ⟪sym3ToVec (matW0 x.1), sym3ToVec (matW1 x.1)⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym0 hsym1]; simp only [matW0, matW1, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, trace_outer3_mul, htro, hxu, hxv, huu, hvv, smul_eq_mul]; ring
  have hw02 : ⟪sym3ToVec (matW0 x.1), sym3ToVec (matW2 x.1)⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym0 hsym2]; simp only [matW0, matW2, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, trace_outer3_mul, htro, hxu, hxv, huv, hvu, smul_eq_mul]; ring
  have hw12 : ⟪sym3ToVec (matW1 x.1), sym3ToVec (matW2 x.1)⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym1 hsym2]; simp only [matW1, matW2, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add, trace_outer3_mul, huu, hvv, huv, hvu, smul_eq_mul]; ring
  have hw03 : ⟪sym3ToVec (matW0 x.1), sym3ToVec matE3⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym0 hsym3]; simp only [matW0, matE3, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub, htro, hxx, htr1, smul_eq_mul]; ring
  have hw13 : ⟪sym3ToVec (matW1 x.1), sym3ToVec matE3⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym1 hsym3]; simp only [matW1, matE3, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_sub, htro, huu, hvv, smul_eq_mul]; ring
  have hw23 : ⟪sym3ToVec (matW2 x.1), sym3ToVec matE3⟫ = 0 := by
    rw [sym3ToVec_inner_eq_trace hsym2 hsym3]; simp only [matW2, matE3, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, htro, huv, hvu, smul_eq_mul]; ring
  have hw10 := (real_inner_comm _ _).trans hw01; have hw20 := (real_inner_comm _ _).trans hw02
  have hw21 := (real_inner_comm _ _).trans hw12
  have hQ : ∀ p q : Fin 3,
      quatRot x.1 0 p * quatRot x.1 0 q + quatRot x.1 1 p * quatRot x.1 1 q +
        quatRot x.1 2 p * quatRot x.1 2 q = if p = q then 1 else 0 := by
    intro p q; fin_cases p <;> fin_cases q <;> simp [quatRot] <;> first
      | linear_combination 4 * x.1 2 ^ 2 * h1 | linear_combination 4 * x.1 1 ^ 2 * h1
      | linear_combination 4 * x.1 0 ^ 2 * h1 | linear_combination (-4 * x.1 1 * x.1 2) * h1
      | linear_combination (-4 * x.1 0 * x.1 2) * h1 | linear_combination (4 * x.1 0 * x.1 1) * h1
  have hlin : ∀ p q : Fin 3,
      ⟪quatRot x.1 0 p • sym3ToVec (matW0 x.1) + quatRot x.1 1 p • sym3ToVec (matW1 x.1) +
        quatRot x.1 2 p • sym3ToVec (matW2 x.1),
       quatRot x.1 0 q • sym3ToVec (matW0 x.1) + quatRot x.1 1 q • sym3ToVec (matW1 x.1) +
        quatRot x.1 2 q • sym3ToVec (matW2 x.1)⟫ = if p = q then 1 else 0 := fun p q => by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      hw00, hw11, hw22, hw01, hw02, hw12, hw10, hw20, hw21]; rw [← hQ p q]; ring
  have hlin3 : ∀ p : Fin 3,
      ⟪quatRot x.1 0 p • sym3ToVec (matW0 x.1) + quatRot x.1 1 p • sym3ToVec (matW1 x.1) +
        quatRot x.1 2 p • sym3ToVec (matW2 x.1), sym3ToVec matE3⟫ = 0 := fun p => by
    simp only [inner_add_left, inner_smul_left, conj_trivial, hw03, hw13, hw23]; ring
  fin_cases a <;> fin_cases b <;> first
    | simpa [upperFrameVec] using hlin 2 2 | simpa [upperFrameVec] using hlin 2 1 | simpa [upperFrameVec] using hlin 2 0
    | simpa [upperFrameVec] using hlin 1 2 | simpa [upperFrameVec] using hlin 1 1 | simpa [upperFrameVec] using hlin 1 0
    | simpa [upperFrameVec] using hlin 0 2 | simpa [upperFrameVec] using hlin 0 1 | simpa [upperFrameVec] using hlin 0 0
    | simpa [upperFrameVec] using hlin3 2 | simpa [upperFrameVec] using hlin3 1 | simpa [upperFrameVec] using hlin3 0
    | (rw [real_inner_comm]; first | simpa [upperFrameVec] using hlin3 2 | simpa [upperFrameVec] using hlin3 1 | simpa [upperFrameVec] using hlin3 0)
    | simpa [upperFrameVec] using hw33

private lemma upperFrameVec_mem_normal (x : SmoothSphere 2) (hx : 0 ≤ x.1 2) (a : Fin 4) :
    upperFrameVec x.1 a ∈ normalSubspace 2 veroneseRP2 (rpProj 2 x) := by
  have hxx := sphere2_sq_sum x; obtain ⟨hux, hvx, _, _, _⟩ := tanUV_orthonormal x hx
  obtain ⟨hsym0, hsym1, hsym2, hsym3⟩ := matW_symm x.1
  have houter_mul : ∀ (u v w : Fin 3 → ℝ), outer3 u v *ᵥ w = (∑ j : Fin 3, v j * w j) • u :=
    fun u v w => by
      ext i; simp only [Matrix.mulVec, dotProduct, outer3, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hw0 := mem_normalSubspace_veroneseRP2_of_eigenvector x (matW0 x.1) hsym0 (Real.sqrt (3 / 2) * (2 / 3)) (by
    simp only [matW0, Matrix.smul_mulVec, Matrix.sub_mulVec, houter_mul, hxx, one_smul, Matrix.one_mulVec]; ext i; simp; ring)
  have hw1 := mem_normalSubspace_veroneseRP2_of_eigenvector x (matW1 x.1) hsym1 0 (by simp [matW1, Matrix.smul_mulVec, Matrix.sub_mulVec, houter_mul, hux, hvx])
  have hw2 := mem_normalSubspace_veroneseRP2_of_eigenvector x (matW2 x.1) hsym2 0 (by simp [matW2, Matrix.smul_mulVec, Matrix.add_mulVec, houter_mul, hux, hvx])
  have hw3 := mem_normalSubspace_veroneseRP2_of_eigenvector x matE3 hsym3 (Real.sqrt 3)⁻¹ (by simp [matE3, Matrix.smul_mulVec, Matrix.one_mulVec])
  fin_cases a <;> first | exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hw0) (Submodule.smul_mem _ _ hw1)) (Submodule.smul_mem _ _ hw2) | exact hw3

private lemma upperFrameVec_equator (x : SmoothSphere 2) (hx : x.1 2 = 0) (a : Fin 4) :
    upperFrameVec (-x.1) a = (if a.1 = 0 then (-1 : ℝ) else 1) • upperFrameVec x.1 a := by
  have h1 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
    have := sphere2_sq_sum x; rw [Fin.sum_univ_three, hx] at this; linarith [sq (x.1 0), sq (x.1 1)]
  let C : ℝ := x.1 0 ^ 2 - x.1 1 ^ 2; let S : ℝ := 2 * x.1 0 * x.1 1
  have htanU_neg : tanU (-x.1) = (-C) • tanU x.1 + (-S) • tanV x.1 := by
    ext r; fin_cases r <;> simp [tanU, tanV, hx, C, S] <;> first
      | linear_combination (-x.1 0 ^ 2 - 1) * h1 | linear_combination (-x.1 0 * x.1 1) * h1 | linear_combination (-x.1 0) * h1
  have htanV_neg : tanV (-x.1) = (-S) • tanU x.1 + C • tanV x.1 := by
    ext r; fin_cases r <;> simp [tanU, tanV, hx, C, S] <;> first
      | linear_combination (-x.1 0 * x.1 1) * h1 | linear_combination (-x.1 1 ^ 2 - 1) * h1 | linear_combination (-x.1 1) * h1
  have hW0 : matW0 (-x.1) = matW0 x.1 := by ext i j; simp [matW0, outer3]
  have hW1 : matW1 (-x.1) = (C ^ 2 - S ^ 2) • matW1 x.1 + (2 * C * S) • matW2 x.1 := by
    ext i j; simp only [matW1, matW2, outer3, htanU_neg, htanV_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hW2 : matW2 (-x.1) = (2 * C * S) • matW1 x.1 + (-(C ^ 2 - S ^ 2)) • matW2 x.1 := by
    ext i j; simp only [matW1, matW2, outer3, htanU_neg, htanV_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hQ_neg : quatRot (-x.1) = quatRot x.1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [quatRot]
  have hW1s : sym3ToVec (matW1 (-x.1)) = (C ^ 2 - S ^ 2) • sym3ToVec (matW1 x.1) + (2 * C * S) • sym3ToVec (matW2 x.1) := by
    rw [hW1, sym3ToVec_add, sym3ToVec_smul, sym3ToVec_smul]
  have hW2s : sym3ToVec (matW2 (-x.1)) = (2 * C * S) • sym3ToVec (matW1 x.1) + (-(C ^ 2 - S ^ 2)) • sym3ToVec (matW2 x.1) := by
    rw [hW2, sym3ToVec_add, sym3ToVec_smul, sym3ToVec_smul]
  have hCS : C ^ 2 + S ^ 2 = 1 := by dsimp only [C, S]; linear_combination (x.1 0 ^ 2 + x.1 1 ^ 2 + 1) * h1
  have hq02 : quatRot x.1 0 2 = 0 := by simp [quatRot, hx]
  have hq12 : quatRot x.1 1 2 = -S := by simp [quatRot, S]
  have hq22 : quatRot x.1 2 2 = C := by simp [quatRot, C]; linarith
  have hq01 : quatRot x.1 0 1 = 0 := by simp [quatRot, hx]
  have hq21 : quatRot x.1 2 1 = S := by simp [quatRot, S]
  have hq11 : quatRot x.1 1 1 = C := by simp [quatRot, C]; linarith
  fin_cases a
  · simp only [upperFrameVec, hQ_neg, hW0, hW1s, hW2s, hq02, hq12, hq22, zero_smul, zero_add, ↓reduceIte]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ = (S * (C ^ 2 + S ^ 2)) * sym3ToVec (matW1 x.1) k - (C * (C ^ 2 + S ^ 2)) * sym3ToVec (matW2 x.1) k := by ring
      _ = -1 * (-S * sym3ToVec (matW1 x.1) k + C * sym3ToVec (matW2 x.1) k) := by rw [hCS]; ring
  · simp only [upperFrameVec, hQ_neg, hW0, hW1s, hW2s, hq01, hq11, hq21, zero_smul, zero_add]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ = (C * (C ^ 2 + S ^ 2)) * sym3ToVec (matW1 x.1) k + (S * (C ^ 2 + S ^ 2)) * sym3ToVec (matW2 x.1) k := by ring
      _ = (if (1 : Fin 4).1 = 0 then (-1 : ℝ) else 1) *
          (C * sym3ToVec (matW1 x.1) k + S * sym3ToVec (matW2 x.1) k) := by rw [hCS]; simp
  · simp only [upperFrameVec, hQ_neg, hW0]
    ext k; simp [quatRot, hx]
  · simp [upperFrameVec]

private lemma continuousOn_upperFrameVec (a : Fin 4) :
    ContinuousOn (fun x : SmoothSphere 2 => upperFrameVec x.1 a) {x : SmoothSphere 2 | 0 ≤ x.1 2} := by
  let S : Set (SmoothSphere 2) := {x | 0 ≤ x.1 2}
  have hc : ∀ r : Fin 3, ContinuousOn (fun x : SmoothSphere 2 => x.1 r) S :=
    fun r => ((EuclideanSpace.proj r).continuous.comp continuous_subtype_val).continuousOn
  have hden : ∀ x ∈ S, 1 + x.1 2 ≠ 0 := fun x hx => by linarith [show (0 : ℝ) ≤ x.1 2 from hx]
  have htanU : ∀ r : Fin 3, ContinuousOn (fun x : SmoothSphere 2 => tanU x.1 r) S := fun r => by
    fin_cases r <;> first
      | exact continuousOn_const.sub (((hc 0).pow 2).div (continuousOn_const.add (hc 2)) hden)
      | exact (((hc 0).mul (hc 1)).neg).div (continuousOn_const.add (hc 2)) hden | exact (hc 0).neg
  have htanV : ∀ r : Fin 3, ContinuousOn (fun x : SmoothSphere 2 => tanV x.1 r) S := fun r => by
    fin_cases r <;> first
      | exact (((hc 0).mul (hc 1)).neg).div (continuousOn_const.add (hc 2)) hden
      | exact continuousOn_const.sub (((hc 1).pow 2).div (continuousOn_const.add (hc 2)) hden) | exact (hc 1).neg
  have hsym : ∀ (M : SmoothSphere 2 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j, ContinuousOn (fun x => M x i j) S) → ContinuousOn (fun x => sym3ToVec (M x)) S :=
    fun M hM => (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun k => by fin_cases k <;> first | exact hM _ _ | exact continuousOn_const.mul (hM _ _)
  have hW0 := hsym (fun x => matW0 x.1) fun i j => continuousOn_const.mul (((hc i).mul (hc j)).sub continuousOn_const)
  have hW1 := hsym (fun x => matW1 x.1) fun i j => continuousOn_const.mul (((htanU i).mul (htanU j)).sub ((htanV i).mul (htanV j)))
  have hW2 := hsym (fun x => matW2 x.1) fun i j => continuousOn_const.mul (((htanU i).mul (htanV j)).add ((htanV i).mul (htanU j)))
  have hQ : ∀ r s : Fin 3, ContinuousOn (fun x : SmoothSphere 2 => quatRot x.1 r s) S := fun r s => by
    fin_cases r <;> fin_cases s <;> simp only [quatRot, Matrix.of_apply] <;> first
      | exact continuousOn_const.sub (continuousOn_const.mul ((hc 2).pow 2))
      | exact continuousOn_const.sub (continuousOn_const.mul ((hc 1).pow 2))
      | exact (continuousOn_const.mul ((hc 0).pow 2)).sub continuousOn_const
      | exact (continuousOn_const.mul (hc 1)).mul (hc 2) | exact (continuousOn_const.mul (hc 0)).mul (hc 2)
      | exact (continuousOn_const.mul (hc 0)).mul (hc 1) | exact ((continuousOn_const.mul (hc 0)).mul (hc 1)).neg
      | exact ((continuousOn_const.mul (hc 0)).mul (hc 2)).neg
  fin_cases a <;> first
    | exact (((hQ 0 _).smul hW0).add ((hQ 1 _).smul hW1)).add ((hQ 2 _).smul hW2) | exact continuousOn_const

private def veroneseNormalFrameMat (x : SmoothSphere 2) : Matrix (Fin 6) (Fin 4) ℝ :=
  fun i a => if 0 ≤ x.1 2 then upperFrameVec x.1 a i
    else (if a.1 = 0 then (-1 : ℝ) else 1) * upperFrameVec (-x).1 a i

private lemma veroneseNormalFrameMat_orthonormal (x : SmoothSphere 2) :
    (veroneseNormalFrameMat x)ᵀ * veroneseNormalFrameMat x = 1 := by
  ext a b; rw [Matrix.mul_apply]; by_cases hx : 0 ≤ x.1 2
  · simp only [veroneseNormalFrameMat, Matrix.transpose_apply, if_pos hx]
    have h := upperFrameVec_orthonormal x hx a b
    rw [PiLp.inner_apply] at h; simpa [Matrix.one_apply, mul_comm] using h
  · have hnx : 0 ≤ (-x).1 2 := by change 0 ≤ -(x.1 2); linarith
    simp only [veroneseNormalFrameMat, Matrix.transpose_apply, if_neg hx]
    have h := upperFrameVec_orthonormal (-x) hnx a b
    have hsum : ∑ i : Fin 6, ((if a.1 = 0 then (-1 : ℝ) else 1) * upperFrameVec (-x).1 a i) *
        ((if b.1 = 0 then (-1 : ℝ) else 1) * upperFrameVec (-x).1 b i) =
        (if a.1 = 0 then (-1 : ℝ) else 1) * (if b.1 = 0 then (-1 : ℝ) else 1) *
        ⟪upperFrameVec (-x).1 a, upperFrameVec (-x).1 b⟫ := by
      rw [PiLp.inner_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hsum, h]; by_cases hab : a = b
    · subst hab; simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]; split_ifs <;> norm_num
    · simp [Matrix.one_apply_ne hab, hab]

private lemma continuous_veroneseNormalFrameMat_entry (i : Fin 6) (a : Fin 4) :
    Continuous (fun x : SmoothSphere 2 => veroneseNormalFrameMat x i a) := by
  have hcoord : Continuous (fun x : SmoothSphere 2 => x.1 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  let A : Set (SmoothSphere 2) := {x | 0 ≤ x.1 2}; let B : Set (SmoothSphere 2) := {x | x.1 2 ≤ 0}
  have hpos : ContinuousOn (fun x : SmoothSphere 2 => upperFrameVec x.1 a i) A :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (continuousOn_upperFrameVec a)
  have hneg : ContinuousOn (fun x : SmoothSphere 2 => (if a.1 = 0 then (-1 : ℝ) else 1) * upperFrameVec (-x).1 a i) B :=
    continuousOn_const.mul <| hpos.comp continuous_neg.continuousOn fun x hx => by have hx' : x.1 2 ≤ 0 := hx; change 0 ≤ -(x.1 2); linarith
  have hAB : A ∪ B = Set.univ := by ext x; simp [A, B, le_total]
  refine continuousOn_univ.mp (hAB ▸ ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le continuous_const hcoord) (isClosed_le hcoord continuous_const))
  · exact hpos.congr fun x hx => by simp only [veroneseNormalFrameMat, if_pos (show 0 ≤ x.1 2 from hx)]
  · refine hneg.congr fun x hx => ?_
    by_cases h0 : 0 ≤ x.1 2
    · simp only [veroneseNormalFrameMat, if_pos h0]
      have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v i) (upperFrameVec_equator x (le_antisymm hx h0) a)
      simp only [PiLp.smul_apply, smul_eq_mul] at heq
      change upperFrameVec x.1 a i = (if a.1 = 0 then (-1 : ℝ) else 1) * upperFrameVec (-x.1) a i
      rw [heq, ← mul_assoc]; split_ifs <;> ring
    · simp only [veroneseNormalFrameMat, if_neg h0]

/-- Continuous orthonormal normal `4`-frame on `S²` for `veroneseRP2 : ℝℙ² ↪ ℝ⁶`, reversing
its first column under the antipodal map `x ↦ -x`. -/
def veroneseNormalFrame : C(SmoothSphere 2, Stiefel 4 6) :=
  ⟨fun x => ⟨veroneseNormalFrameMat x, veroneseNormalFrameMat_orthonormal x⟩,
    continuous_induced_rng.mpr (continuous_pi fun i => continuous_pi fun a =>
      continuous_veroneseNormalFrameMat_entry i a)⟩

/-- Antipodal transformation law: `veroneseNormalFrame (-x) = diag(-1, 1, 1, 1) • veroneseNormalFrame x`. -/
theorem veroneseNormalFrame_neg (x : SmoothSphere 2) :
    veroneseNormalFrame (-x) = reflectFirstOrth 4 • veroneseNormalFrame x := by
  apply Subtype.ext; ext i a; rw [reflectFirstOrth_smul_apply]
  change veroneseNormalFrameMat (-x) i a = (if a.1 = 0 then (-1 : ℝ) else 1) * veroneseNormalFrameMat x i a
  have hneg2 : (-x).1 2 = -(x.1 2) := rfl
  simp only [veroneseNormalFrameMat, hneg2, neg_neg]
  rcases lt_trichotomy (x.1 2) 0 with hlt | heq0 | hgt
  · rw [if_pos (by linarith : 0 ≤ -(x.1 2)), if_neg (not_le.mpr hlt), ← mul_assoc]; split_ifs <;> ring
  · rw [if_pos (by linarith : 0 ≤ -(x.1 2)), if_pos (by linarith : 0 ≤ x.1 2)]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v i) (upperFrameVec_equator x heq0 a)
  · rw [if_neg (by linarith : ¬ 0 ≤ -(x.1 2)), if_pos (le_of_lt hgt)]

/-- `veroneseNormalFrame` spans `normalSubspace 2 veroneseRP2 [x]`, so its padded Grassmannian
image agrees with `normalGaussMap 2 veroneseRP2 veroneseRP2_imm hN [x]`. -/
theorem stiefelToGr_veroneseNormalFrame {N : ℕ} (hN : 2 + 4 ≤ N) (x : SmoothSphere 2) :
    stiefelToGr (padStiefel hN (veroneseNormalFrame x)) =
      normalGaussMap 2 veroneseRP2 veroneseRP2_imm hN (rpProj 2 x) := by
  refine stiefelToGr_padStiefel_eq_normalGaussMap veroneseRP2_imm hN (veroneseNormalFrame x) fun a => ?_
  by_cases hx : 0 ≤ x.1 2
  · rw [show stiefelCol (veroneseNormalFrame x) a = upperFrameVec x.1 a from
      PiLp.ext fun i => by change veroneseNormalFrameMat x i a = _; simp only [veroneseNormalFrameMat, if_pos hx]]
    exact upperFrameVec_mem_normal x hx a
  · rw [show stiefelCol (veroneseNormalFrame x) a = (if a.1 = 0 then (-1 : ℝ) else 1) • upperFrameVec (-x).1 a from
      PiLp.ext fun i => by change veroneseNormalFrameMat x i a = _; simp only [veroneseNormalFrameMat, if_neg hx]; rfl,
      ← rpProj_neg 2 x]
    exact Submodule.smul_mem _ _ (upperFrameVec_mem_normal (-x) (by change 0 ≤ -(x.1 2); linarith) a)

end SymmetryPhysics.Topology.GeometricBordism.Theta
