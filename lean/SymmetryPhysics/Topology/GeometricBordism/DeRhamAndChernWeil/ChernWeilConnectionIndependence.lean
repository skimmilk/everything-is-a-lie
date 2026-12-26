/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilPontryagin4D

/-!
# Universal Connection Independence of the First Pontryagin 4-Form

Proves that the Chern–Weil first Pontryagin 4-form `firstPontryaginCurvatureForm C` defines a
de Rham cohomology class (and hence top-degree integral on closed oriented 4-manifolds) completely
independent of the choice of `C : SmoothOrthogonalConnection d M`, even across unrelated open
covers and unrelated local orthonormal coframes:

1. **`GL(r, ℝ)` gauge conjugation (`matCurvature_gl_conj`):** For any smooth pointwise-invertible
   matrix pair `P, Q` (`P Q = Q P = I`), conjugating a connection 1-form `A` by `Ã = Q A P + Q dP`
   conjugates curvature `matCurvature Ã = Q (matCurvature A) P` and preserves `tr(Ω ∧ Ω)`.
2. **Smooth coframe change (`contMDiff_coframeChange`):** Given any `C₁, C₂ : SmoothOrthogonalConnection d M`,
   the local change-of-coframe matrices `P_{αβ}, Q_{αβ}` on `U_α ∩ V_β` are `C^∞` (via Cramer's
   rule `P = (det T₁)⁻¹ T₂ adj(T₁)` in charts).
3. **Universal connection independence:**
   - `firstPontryaginCurvatureForm_cohomologous_any`: `∃ η, dη = p₁(R_{C₂}) - p₁(R_{C₁})`.
   - `firstPontryaginClass_eq_any`: `[p₁(R_{C₁})] = [p₁(R_{C₂})] ∈ H⁴_{dR}(M)`.
   - `integralForm_firstPontryaginCurvatureForm_eq_any`: `∫_M p₁(R_{C₁}) = ∫_M p₁(R_{C₂})`
     on every compact Hausdorff oriented smooth closed 4-manifold `M`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

section GLGaugeAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private def matIsInvPair {r : ℕ} (P Q : MatSmoothFun I M r) : Prop :=
  ∀ x : M, matEval P x * matEval Q x = 1 ∧ matEval Q x * matEval P x = 1

private lemma matSmul_inv_cancel {r k : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
    (A : MatDiffForm I M r k) :
    matSmulLeft P (matSmulLeft Q A) = A ∧ matSmulLeft Q (matSmulLeft P A) = A := by
  constructor <;> (
    ext i j x v
    simp only [matSmulLeft, diffForm_sum_apply, DiffForm.smulFun_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
    have h1 : ∀ m, (∑ l : Fin r, P i l x * Q l m x) = if i = m then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hPQ x).1 i) m
    have h2 : ∀ m, (∑ l : Fin r, Q i l x * P l m x) = if i = m then 1 else 0 := fun m ↦ by
      simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hPQ x).2 i) m
    first | simp [h1] | simp [h2])

private lemma matWedge_smulRight_eq_smulLeft {r p q : ℕ} (G : MatSmoothFun I M r)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight A G) B = matWedge A (matSmulLeft G B) := by
  ext i j x v
  simp only [matWedge, matSmulRight, matSmulLeft, wedge_sum_left, wedge_sum_right,
    wedge_smulFun_left, wedge_smulFun_right, diffForm_sum_apply, DiffForm.smulFun_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]

private lemma matWedge_inv_middle {r p q : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight A P) (matSmulLeft Q B) = matWedge A B := by
  rw [matWedge_smulRight_eq_smulLeft, (matSmul_inv_cancel P Q hPQ B).1]

private lemma matDeriv_inv_pair {r : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q) :
    matSmulRight (matDeriv Q) P + matSmulLeft Q (matDeriv P) = 0 := Matrix.ext fun i j ↦ by
  have hcoe : ∀ x : M, (∑ l : Fin r, Q i l * P l j) x = ∑ l : Fin r, Q i l x * P l j x := fun x ↦ by
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hconst : (∑ l : Fin r, Q i l * P l j) = ⟨fun _ ↦ if i = j then (1 : ℝ) else 0, contMDiff_const⟩ := by
    ext x; rw [hcoe x]; simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hPQ x).2 i) j
  have hsum : extDeriv (DiffForm.ofSmoothFun (∑ l : Fin r, Q i l * P l j)) = 0 := by rw [hconst]; exact extDeriv_ofSmoothFun_const _
  have hlin : extDeriv (DiffForm.ofSmoothFun (∑ l : Fin r, Q i l * P l j)) =
      ∑ l : Fin r, extDeriv (DiffForm.ofSmoothFun (Q i l * P l j)) := by
    rw [← extDeriv_sum]; congr 1; ext x v; simp [DiffForm.ofSmoothFun, diffForm_sum_apply, hcoe]
  rw [hlin] at hsum; simp_rw [extDeriv_ofSmoothFun_mul, Finset.sum_add_distrib] at hsum
  simpa [matSmulRight, matSmulLeft, matDeriv] using hsum

private lemma matTrace_conj_inv {r k : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
    (A : MatDiffForm I M r k) : matTrace (matSmulRight (matSmulLeft Q A) P) = matTrace A := by
  ext x v; simp only [matTrace, matSmulRight, matSmulLeft, diffForm_sum_apply,
    DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc ∑ i, ∑ l, ∑ m, P l i x * (Q i m x * A m l x v)
      = ∑ l, ∑ m, (∑ i, P l i x * Q i m x) * A m l x v := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ l, ∑ m, (if l = m then (1 : ℝ) else 0) * A m l x v :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          rw [show (∑ i, P l i x * Q i m x) = if l = m then 1 else 0 by
            simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hPQ x).1 l) m]
    _ = ∑ l, A l l x v := by simp

/-- Curvature covariance under a general `GL(r, ℝ)` gauge transformation: for `P Q = Q P = I`,
conjugating `A` to `Q A P + Q dP` transforms curvature `Ω` to `Q Ω P`. -/
private lemma matCurvature_gl_conj {r : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
    (A : MatDiffForm I M r 1) :
    matCurvature (matSmulRight (matSmulLeft Q A) P + matSmulLeft Q (matDeriv P)) =
      matSmulRight (matSmulLeft Q (matCurvature A)) P := by
  let X := matSmulRight (matSmulLeft Q A) P; let Y := matSmulLeft Q (matDeriv P)
  have hdQ : matDeriv Q = -matSmulRight Y Q := by
    have h1 : matSmulRight (matDeriv Q) P = -Y := eq_neg_of_add_eq_zero_left (matDeriv_inv_pair P Q hPQ)
    have h2 : ∀ (W : MatDiffForm I M r 1), matSmulRight (matSmulRight W P) Q = W := fun W ↦ by
      ext i j x v; simp only [matSmulRight, diffForm_sum_apply, DiffForm.smulFun_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      have h : ∀ m, (∑ l, P m l x * Q l j x) = if m = j then 1 else 0 := fun m ↦ by
        simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hPQ x).1 m) j
      simp_rw [show ∀ m l, Q l j x * (P m l x * W i m x v) = (P m l x * Q l j x) * W i m x v from fun _ _ ↦ by ring,
        ← Finset.sum_mul, h]; simp
    rw [← h2 (matDeriv Q), h1]; ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_neg_distrib]
  have hneg_l : ∀ (U V : MatDiffForm I M r 1), matWedge (-U) V = -matWedge U V := fun U V ↦ by
    rw [show -U = (-1 : ℝ) • U by simp, matWedge_smul_left]; simp
  have hdX : matExtDeriv X = -matWedge Y X + matSmulRight (matSmulLeft Q (matExtDeriv A)) P - matWedge X Y := by
    dsimp only [X]
    rw [matExtDeriv_matSmulRight, matExtDeriv_matSmulLeft,
      show matCastDegree (by omega : 1 + 1 = 1 + 1) (matWedge (matDeriv Q) A) = matWedge (matDeriv Q) A from Matrix.ext fun i j ↦ DiffForm.castDegree_rfl _,
      show matSmulRight (matWedge (matDeriv Q) A + matSmulLeft Q (matExtDeriv A)) P =
        matSmulRight (matWedge (matDeriv Q) A) P + matSmulRight (matSmulLeft Q (matExtDeriv A)) P from by
        ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_add_distrib],
      show (-1 : ℝ) ^ (1 : ℕ) = -1 by norm_num, hdQ, hneg_l]
    have h1 : matSmulRight (-matWedge (matSmulRight Y Q) A) P = -matWedge Y X := by
      rw [show matSmulRight (-matWedge (matSmulRight Y Q) A) P = -matSmulRight (matWedge (matSmulRight Y Q) A) P from by
        ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_neg_distrib],
        ← matWedge_smulRight, matWedge_smulRight_eq_smulLeft, matSmulLeft_matSmulRight]
    have h2 : (-1 : ℝ) • matWedge (matSmulLeft Q A) (matDeriv P) = -matWedge X Y := by
      rw [neg_one_smul]; congr 1
      rw [show matWedge X Y = matWedge (matSmulRight (matSmulLeft Q A) P) (matSmulLeft Q (matDeriv P)) from rfl, matWedge_inv_middle P Q hPQ]
    rw [h1, h2]; abel
  have hdY : matExtDeriv Y = -matWedge Y Y := by
    dsimp only [Y]
    rw [matExtDeriv_matSmulLeft, show matExtDeriv (matDeriv P) = 0 from matExtDeriv_matExtDeriv _,
      show matSmulLeft Q (0 : MatDiffForm I M r 2) = 0 from Matrix.ext fun i j ↦ by ext x v; simp [matSmulLeft, diffForm_sum_apply], add_zero,
      show matCastDegree (by omega : 1 + 1 = 1 + 1) (matWedge (matDeriv Q) (matDeriv P)) = matWedge (matDeriv Q) (matDeriv P) from Matrix.ext fun i j ↦ DiffForm.castDegree_rfl _,
      hdQ, hneg_l]
    congr 1; exact matWedge_smulRight_eq_smulLeft Q Y (matDeriv P)
  have hXX : matWedge X X = matSmulRight (matSmulLeft Q (matWedge A A)) P := by
    dsimp only [X]
    rw [show matWedge (matSmulRight (matSmulLeft Q A) P) (matSmulRight (matSmulLeft Q A) P) =
        matWedge (matSmulRight (matSmulLeft Q A) P) (matSmulLeft Q (matSmulRight A P)) by rw [matSmulLeft_matSmulRight],
      matWedge_inv_middle P Q hPQ, matWedge_smulLeft, matWedge_smulRight, matSmulLeft_matSmulRight]
  have hRHS : matSmulRight (matSmulLeft Q (matCurvature A)) P =
      matSmulRight (matSmulLeft Q (matExtDeriv A)) P + matSmulRight (matSmulLeft Q (matWedge A A)) P := by
    ext i j x v; simp [matCurvature, matSmulLeft, matSmulRight, diffForm_sum_apply, mul_add, Finset.sum_add_distrib]
  change matExtDeriv (X + Y) + matWedge (X + Y) (X + Y) = _
  rw [hRHS, matExtDeriv_add, hdX, hdY, matWedge_add_left, matWedge_add_right, matWedge_add_right, hXX]; abel

end GLGaugeAlgebra

section SmoothCoframeChange

private lemma oneForm_sum_smul {d : ℕ} {ι : Type} (s : Finset ι)
    (α : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ) (c : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d)) :
    α (fun _ ↦ ∑ l ∈ s, c l • u l) = ∑ l ∈ s, c l * α (fun _ ↦ u l) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ α (fun _ ↦ v)
      map_add' := fun v w ↦ by
        have h := α.map_update_add (fun _ ↦ v) 0 v w
        have hu : ∀ z, Function.update (fun _ : Fin 1 ↦ v) 0 z = fun _ ↦ z := fun z ↦ funext fun i ↦ by fin_cases i; rfl
        rwa [hu (v + w), hu v, hu w] at h
      map_smul' := fun r v ↦ by
        have h := α.map_update_smul (fun _ ↦ v) 0 r v
        have hu : ∀ z, Function.update (fun _ : Fin 1 ↦ v) 0 z = fun _ ↦ z := fun z ↦ funext fun i ↦ by fin_cases i; rfl
        rwa [hu (r • v), hu v] at h }
  change L (∑ l ∈ s, c l • u l) = ∑ l ∈ s, c l * L (u l)
  rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]

private lemma contDiffAt_finset_prod {ι E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (s : Finset ι) (f : ι → E' → ℝ) {y₀ : E'} (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) y₀ := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_matrix_det {d : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {T : E' → Matrix (Fin d) (Fin d) ℝ} {y₀ : E'}
    (hT : ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ T y i j) y₀) :
    ContDiffAt ℝ ∞ (fun y ↦ (T y).det) y₀ := by
  have h : (fun y ↦ (T y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, T y (σ i) i := funext fun y ↦ Matrix.det_apply' (T y)
  rw [h]
  exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (contDiffAt_finset_prod _ _ fun i _ ↦ hT (σ i) i)

private lemma tangent_eq_sum_dualFrame {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C : SmoothOrthogonalConnection d M) (α : C.toBundleConnection.atlas.ι)
    (x : C.toBundleConnection.atlas.U α) (v : TangentSpace (𝓡 d) x.1) :
    v = ∑ l : Fin d, (C.coframe α l x (fun _ ↦ v)) • C.dualFrame α x l := by
  apply (C.coframe_bijective α x).1; ext k
  let w : EuclideanSpace ℝ (Fin d) := v
  have hlin := oneForm_sum_smul Finset.univ (C.coframe α k x)
    (fun l ↦ C.coframe α l x (fun _ ↦ w)) (fun l ↦ C.dualFrame α x l)
  exact (show C.coframe α k x (fun _ ↦ w) = ∑ l, C.coframe α l x (fun _ ↦ w) *
      C.coframe α k x (fun _ ↦ C.dualFrame α x l) by simp [C.coframe_dualFrame]).trans hlin.symm

private lemma contMDiff_coframeChange {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C₁ C₂ : SmoothOrthogonalConnection d M) (α : C₁.toBundleConnection.atlas.ι)
    (β : C₂.toBundleConnection.atlas.ι) (i j : Fin d) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun x : ↥(C₁.toBundleConnection.atlas.U α ⊓ C₂.toBundleConnection.atlas.U β) ↦
      C₂.coframe β i ⟨x.1, x.2.2⟩ (fun _ ↦ C₁.dualFrame α ⟨x.1, x.2.1⟩ j)) := by
  let U := C₁.toBundleConnection.atlas.U α; let V := C₂.toBundleConnection.atlas.U β
  let θ₁ : Fin d → DiffForm (𝓡 d) ↥(U ⊓ V) 1 := fun a ↦
    pullbackForm (opensInterL U V) (contMDiff_opensInterL U V) (C₁.coframe α a)
  let θ₂ : Fin d → DiffForm (𝓡 d) ↥(U ⊓ V) 1 := fun a ↦
    pullbackForm (opensInterR U V) (contMDiff_opensInterR U V) (C₂.coframe β a)
  let Mfn : ↥(U ⊓ V) → Matrix (Fin d) (Fin d) ℝ := fun x ↦
    Matrix.of fun a b ↦ C₂.coframe β a ⟨x.1, x.2.2⟩ (fun _ ↦ C₁.dualFrame α ⟨x.1, x.2.1⟩ b)
  have hθ₂_eq : ∀ (x : ↥(U ⊓ V)) (a : Fin d) (v : TangentSpace (𝓡 d) x.1),
      θ₂ a x (fun _ ↦ v) = ∑ l : Fin d, Mfn x a l * θ₁ l x (fun _ ↦ v) := fun x a v ↦ by
    let xU : U := opensInterL U V x; let xV : V := opensInterR U V x; let w : EuclideanSpace ℝ (Fin d) := v
    have hpbR : θ₂ a x (fun _ ↦ w) = C₂.coframe β a xV (fun _ ↦ w) :=
      congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ w)) (pullbackForm_opensInterR_eq _ _ x)
    have hpbL : ∀ l, θ₁ l x (fun _ ↦ w) = C₁.coframe α l xU (fun _ ↦ w) := fun l ↦
      congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ w)) (pullbackForm_opensInterL_eq _ _ x)
    have hv := tangent_eq_sum_dualFrame C₁ α xU w
    have hlin := oneForm_sum_smul Finset.univ (C₂.coframe β a xV)
      (fun l ↦ C₁.coframe α l xU (fun _ ↦ w)) (fun l ↦ C₁.dualFrame α xU l)
    calc θ₂ a x (fun _ ↦ w) = C₂.coframe β a xV (fun _ ↦ w) := hpbR
      _ = C₂.coframe β a xV (fun _ ↦ ∑ l, C₁.coframe α l xU (fun _ ↦ w) • C₁.dualFrame α xU l) := by
          congr 1; funext _; exact hv
      _ = ∑ l, C₁.coframe α l xU (fun _ ↦ w) * C₂.coframe β a xV (fun _ ↦ C₁.dualFrame α xU l) := hlin
      _ = ∑ l, Mfn x a l * θ₁ l x (fun _ ↦ w) := Finset.sum_congr rfl fun l _ ↦ by rw [hpbL l]; exact mul_comm _ _
  intro x₀
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x₀; let y₀ := extChartAt (𝓡 d) x₀ x₀
  let T₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    Matrix.of fun a k ↦ (formInChart (𝓡 d) (θ₁ a) e y) (fun _ ↦ stdBasis d k)
  let T₂ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    Matrix.of fun a k ↦ (formInChart (𝓡 d) (θ₂ a) e y) (fun _ ↦ stdBasis d k)
  have hy₀_nhds : (e.extend (𝓡 d)).target ∈ 𝓝 y₀ := by
    have ht : (e.extend (𝓡 d)).target = e.target := by ext z; simp
    rw [ht]; exact e.open_target.mem_nhds (mem_chart_target _ x₀)
  have hT₁_cd : ∀ a k, ContDiffAt ℝ ∞ (fun y ↦ T₁ y a k) y₀ := fun a k ↦
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (fun _ : Fin 1 ↦ stdBasis d k)).contDiff.contDiffAt.comp y₀
      (((θ₁ a).smooth_in_chart e (chart_mem_atlas _ x₀) y₀ (mem_extChartAt_target x₀)).contDiffAt hy₀_nhds)
  have hT₂_cd : ∀ a k, ContDiffAt ℝ ∞ (fun y ↦ T₂ y a k) y₀ := fun a k ↦
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (fun _ : Fin 1 ↦ stdBasis d k)).contDiff.contDiffAt.comp y₀
      (((θ₂ a).smooth_in_chart e (chart_mem_atlas _ x₀) y₀ (mem_extChartAt_target x₀)).contDiffAt hy₀_nhds)
  have hdet0 : (T₁ y₀).det ≠ 0 := by
    have hsymm : (e.extend (𝓡 d)).symm y₀ = x₀ := (extChartAt (𝓡 d) x₀).left_inv (mem_extChartAt_source x₀)
    have hctd : ∀ v : EuclideanSpace ℝ (Fin d), chartTangentDeriv (𝓡 d) e y₀ v = v := fun v ↦ by
      have hev : (𝓡 d).extendCoordChange e (chartAt _ ((e.extend (𝓡 d)).symm y₀)) =ᶠ[𝓝 y₀] id := by
        rw [hsymm]; filter_upwards [e.open_target.mem_nhds (mem_chart_target _ x₀)] with y hy; exact e.right_inv hy
      change (fderivWithin ℝ ((𝓡 d).extendCoordChange e (chartAt _ ((e.extend (𝓡 d)).symm y₀))) (Set.range (𝓡 d)) y₀) v = v
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]; rfl
    let x₀U : U := opensInterL U V x₀
    let vb : Fin d → EuclideanSpace ℝ (Fin d) := fun b ↦ C₁.dualFrame α x₀U b
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k b ↦ vb b k
    have hmul : T₁ y₀ * S = 1 := Matrix.ext fun a b ↦ by
      have hterm : ∀ k : Fin d, T₁ y₀ a k = C₁.coframe α a x₀U (fun _ ↦ stdBasis d k) := fun k ↦ by
        simp only [T₁, Matrix.of_apply, formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have harg : (fun _ : Fin 1 ↦ chartTangentDeriv (𝓡 d) e y₀ (stdBasis d k)) = fun _ ↦ stdBasis d k :=
          funext fun _ ↦ hctd (stdBasis d k)
        change θ₁ a ((e.extend (𝓡 d)).symm y₀) (fun _ ↦ chartTangentDeriv (𝓡 d) e y₀ (stdBasis d k)) = _
        rw [harg, hsymm]; exact congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ stdBasis d k))
          (pullbackForm_opensInterL_eq _ _ x₀)
      have hdecomp : vb b = ∑ k : Fin d, (vb b k) • stdBasis d k := by
        ext m; simp [Finset.sum_apply, stdBasis_apply, Pi.single_apply]
      have hlin := oneForm_sum_smul Finset.univ (C₁.coframe α a x₀U) (fun k ↦ vb b k) (stdBasis d)
      calc (T₁ y₀ * S) a b = ∑ k, C₁.coframe α a x₀U (fun _ ↦ stdBasis d k) * vb b k := by
            simp [Matrix.mul_apply, S, hterm]
        _ = ∑ k, vb b k * C₁.coframe α a x₀U (fun _ ↦ stdBasis d k) := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
        _ = C₁.coframe α a x₀U (fun _ ↦ ∑ k, vb b k • stdBasis d k) := hlin.symm
        _ = C₁.coframe α a x₀U (fun _ ↦ vb b) := by congr 1; funext _; exact hdecomp.symm
        _ = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by simpa [Matrix.one_apply] using C₁.coframe_dualFrame α x₀U a b
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  have hT₂_mul : ∀ y, T₂ y = Mfn ((e.extend (𝓡 d)).symm y) * T₁ y := fun y ↦ Matrix.ext fun a k ↦ by
    simp only [Matrix.mul_apply, T₁, T₂, Matrix.of_apply, formInChart,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact hθ₂_eq ((e.extend (𝓡 d)).symm y) a (chartTangentDeriv (𝓡 d) e y (stdBasis d k))
  have hadj_cd : ∀ a b, ContDiffAt ℝ ∞ (fun y ↦ (T₁ y).adjugate a b) y₀ := fun a b ↦ by
    have heq : (fun y ↦ (T₁ y).adjugate a b) = fun y ↦ ((T₁ y).updateRow b (Pi.single a 1)).det :=
      funext fun y ↦ Matrix.adjugate_apply (T₁ y) a b
    rw [heq]; refine contDiffAt_matrix_det fun p q ↦ ?_
    by_cases hp : p = b
    · subst hp; simpa [Matrix.updateRow_self] using contDiffAt_const
    · simpa [Matrix.updateRow_ne hp] using hT₁_cd p q
  have hdet_cd : ContDiffAt ℝ ∞ (fun y ↦ (T₁ y).det) y₀ := contDiffAt_matrix_det hT₁_cd
  have hrat_cd : ContDiffAt ℝ ∞
      (fun y ↦ ((T₁ y).det)⁻¹ * ∑ l : Fin d, T₂ y i l * (T₁ y).adjugate l j) y₀ :=
    (hdet_cd.inv hdet0).mul (ContDiffAt.sum fun l _ ↦ (hT₂_cd i l).mul (hadj_cd l j))
  have hev : (fun y ↦ Mfn ((e.extend (𝓡 d)).symm y) i j) =ᶠ[𝓝 y₀]
      (fun y ↦ ((T₁ y).det)⁻¹ * ∑ l : Fin d, T₂ y i l * (T₁ y).adjugate l j) := by
    filter_upwards [hdet_cd.continuousAt.eventually_ne hdet0] with y hy
    have hmat : T₂ y * (T₁ y).adjugate = (T₁ y).det • Mfn ((e.extend (𝓡 d)).symm y) := by
      rw [hT₂_mul y, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    have h1 := congrFun (congrFun hmat i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [h1, inv_mul_cancel_left₀ hy]
  have hcd_chart : ContDiffAt ℝ ∞ (fun y ↦ Mfn ((e.extend (𝓡 d)).symm y) i j) y₀ :=
    hrat_cd.congr_of_eventuallyEq hev
  rw [contMDiffAt_iff]
  refine ⟨?_, by rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]; exact hcd_chart⟩
  have hcont_y : ContinuousAt (fun y ↦ Mfn ((e.extend (𝓡 d)).symm y) i j) ((e.extend (𝓡 d)) x₀) := hcd_chart.continuousAt
  have hcont_x : ContinuousAt ((fun y ↦ Mfn ((e.extend (𝓡 d)).symm y) i j) ∘ (e.extend (𝓡 d))) x₀ :=
    hcont_y.comp (e.continuousAt_extend (I := 𝓡 d) (mem_chart_source _ x₀))
  refine hcont_x.congr (Filter.eventually_of_mem (e.open_source.mem_nhds (mem_chart_source _ x₀)) fun x hx ↦ ?_)
  simp only [Function.comp_def, (e.extend (𝓡 d)).left_inv (by rwa [e.extend_source])]; rfl

end SmoothCoframeChange

/-! ### Universal Connection Independence Theorems -/

section UniversalIndependence

/-- **Universal connection independence in `DiffForm`:** for any two smooth orthogonal tangent-bundle
connections `C₁, C₂` on a smooth `d`-manifold `M` (possibly with completely different covers and
orthonormal coframes), `p₁(R_{C₂}) - p₁(R_{C₁})` is globally exact. -/
theorem firstPontryaginCurvatureForm_cohomologous_any {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C₁ C₂ : SmoothOrthogonalConnection d M) :
    ∃ η : DiffForm (𝓡 d) M 3,
      extDeriv η = firstPontryaginCurvatureForm C₂ - firstPontryaginCurvatureForm C₁ := by
  let B₁ := C₁.toBundleConnection.atlas; let B₂ := C₂.toBundleConnection.atlas
  let U12 : B₁.ι × B₂.ι → Opens M := fun p ↦ B₁.U p.1 ⊓ B₂.U p.2
  let π₁ : ∀ p q : B₁.ι × B₂.ι, ↥(U12 q ⊓ U12 p) → ↥(B₁.U q.1 ⊓ B₁.U p.1) :=
    fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.2.1⟩
  let π₂ : ∀ p q : B₁.ι × B₂.ι, ↥(U12 q ⊓ U12 p) → ↥(B₂.U q.2 ⊓ B₂.U p.2) :=
    fun _ _ x ↦ ⟨x.1, x.2.1.2, x.2.2.2⟩
  have hπ₁ : ∀ p q, ContMDiff (𝓡 d) (𝓡 d) ∞ (π₁ p q) := fun _ _ ↦
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
  have hπ₂ : ∀ p q, ContMDiff (𝓡 d) (𝓡 d) ∞ (π₂ p q) := fun _ _ ↦
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
  let B₁₂ : SmoothOrthogonalBundleAtlas (𝓡 d) M d :=
    { ι := B₁.ι × B₂.ι, U := U12
      covers := fun x ↦ let ⟨α, hα⟩ := B₁.covers x; let ⟨β, hβ⟩ := B₂.covers x; ⟨(α, β), hα, hβ⟩
      g := fun p q ↦ matPullbackFun (π₁ p q) (hπ₁ p q) (B₁.g p.1 q.1)
      g_orth := fun p q x ↦ B₁.g_orth p.1 q.1 (π₁ p q x)
      g_self := fun p x ↦ B₁.g_self p.1 (π₁ p p x)
      g_cocycle := fun p q s x hs hq hp ↦ B₁.g_cocycle p.1 q.1 s.1 x hs.1 hq.1 hp.1 }
  let P : ∀ p : B₁₂.ι, MatSmoothFun (𝓡 d) ↥(B₁₂.U p) d := fun p i j ↦
    ⟨fun x ↦ C₂.coframe p.2 i ⟨x.1, x.2.2⟩ (fun _ ↦ C₁.dualFrame p.1 ⟨x.1, x.2.1⟩ j),
     contMDiff_coframeChange C₁ C₂ p.1 p.2 i j⟩
  let Q : ∀ p : B₁₂.ι, MatSmoothFun (𝓡 d) ↥(B₁₂.U p) d := fun p i j ↦
    ⟨fun x ↦ C₁.coframe p.1 i ⟨x.1, x.2.1⟩ (fun _ ↦ C₂.dualFrame p.2 ⟨x.1, x.2.2⟩ j),
     (contMDiff_coframeChange C₂ C₁ p.2 p.1 i j).comp
       (f := fun x : ↥(B₁₂.U p) ↦ (⟨x.1, x.2.2, x.2.1⟩ : ↥(B₂.U p.2 ⊓ B₁.U p.1)))
       ((ContMDiff.subtypeVal_comp_iff (B₂.U p.2 ⊓ B₁.U p.1) _).mp (contMDiff_opensVal (B₁₂.U p)))⟩
  have hPQ : ∀ p, matIsInvPair (P p) (Q p) := fun p x ↦ by
    let x1 : ↥(B₁.U p.1) := opensInterL (B₁.U p.1) (B₂.U p.2) x
    let x2 : ↥(B₂.U p.2) := opensInterR (B₁.U p.1) (B₂.U p.2) x
    constructor <;> (ext i j; simp only [matEval, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply, P, Q])
    · have hlin := oneForm_sum_smul Finset.univ (C₂.coframe p.2 i x2)
        (fun l ↦ C₁.coframe p.1 l x1 (fun _ ↦ C₂.dualFrame p.2 x2 j)) (fun l ↦ C₁.dualFrame p.1 x1 l)
      calc ∑ l, C₂.coframe p.2 i x2 (fun _ ↦ C₁.dualFrame p.1 x1 l) * C₁.coframe p.1 l x1 (fun _ ↦ C₂.dualFrame p.2 x2 j)
          = ∑ l, C₁.coframe p.1 l x1 (fun _ ↦ C₂.dualFrame p.2 x2 j) * C₂.coframe p.2 i x2 (fun _ ↦ C₁.dualFrame p.1 x1 l) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = C₂.coframe p.2 i x2 (fun _ ↦ ∑ l, C₁.coframe p.1 l x1 (fun _ ↦ C₂.dualFrame p.2 x2 j) • C₁.dualFrame p.1 x1 l) := hlin.symm
        _ = C₂.coframe p.2 i x2 (fun _ ↦ C₂.dualFrame p.2 x2 j) := by congr 1; funext _; exact (tangent_eq_sum_dualFrame C₁ p.1 x1 _).symm
        _ = if i = j then 1 else 0 := C₂.coframe_dualFrame p.2 x2 i j
    · have hlin := oneForm_sum_smul Finset.univ (C₁.coframe p.1 i x1)
        (fun l ↦ C₂.coframe p.2 l x2 (fun _ ↦ C₁.dualFrame p.1 x1 j)) (fun l ↦ C₂.dualFrame p.2 x2 l)
      calc ∑ l, C₁.coframe p.1 i x1 (fun _ ↦ C₂.dualFrame p.2 x2 l) * C₂.coframe p.2 l x2 (fun _ ↦ C₁.dualFrame p.1 x1 j)
          = ∑ l, C₂.coframe p.2 l x2 (fun _ ↦ C₁.dualFrame p.1 x1 j) * C₁.coframe p.1 i x1 (fun _ ↦ C₂.dualFrame p.2 x2 l) :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = C₁.coframe p.1 i x1 (fun _ ↦ ∑ l, C₂.coframe p.2 l x2 (fun _ ↦ C₁.dualFrame p.1 x1 j) • C₂.dualFrame p.2 x2 l) := hlin.symm
        _ = C₁.coframe p.1 i x1 (fun _ ↦ C₁.dualFrame p.1 x1 j) := by congr 1; funext _; exact (tangent_eq_sum_dualFrame C₂ p.2 x2 _).symm
        _ = if i = j then 1 else 0 := C₁.coframe_dualFrame p.1 x1 i j
  let A₁ : ∀ p : B₁₂.ι, MatDiffForm (𝓡 d) ↥(B₁₂.U p) d 1 := fun p ↦
    matPullback (opensInterL (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₁.toBundleConnection.conn p.1)
  let A₂ : ∀ p : B₁₂.ι, MatDiffForm (𝓡 d) ↥(B₁₂.U p) d 1 := fun p ↦
    matPullback (opensInterR (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterR _ _) (C₂.toBundleConnection.conn p.2)
  let A₂' : ∀ p : B₁₂.ι, MatDiffForm (𝓡 d) ↥(B₁₂.U p) d 1 := fun p ↦
    matSmulRight (matSmulLeft (Q p) (A₂ p)) (P p) + matSmulLeft (Q p) (matDeriv (P p))
  have hlaw₁ : ∀ p q, matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₁ p) =
      matSmulRight (matSmulLeft (B₁₂.g p q) (matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₁ q)))
        (matTranspose (B₁₂.g p q)) - matSmulRight (matDeriv (B₁₂.g p q)) (matTranspose (B₁₂.g p q)) := fun p q ↦ by
    have hL : matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₁ p) =
        matPullback (π₁ p q) (hπ₁ p q) (matPullback (opensInterR (B₁.U q.1) (B₁.U p.1)) (contMDiff_opensInterR _ _) (C₁.toBundleConnection.conn p.1)) :=
      Matrix.ext fun i j ↦ by dsimp only [matPullback, A₁]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    have hR : matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₁ q) =
        matPullback (π₁ p q) (hπ₁ p q) (matPullback (opensInterL (B₁.U q.1) (B₁.U p.1)) (contMDiff_opensInterL _ _) (C₁.toBundleConnection.conn q.1)) :=
      Matrix.ext fun i j ↦ by dsimp only [matPullback, A₁]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    rw [hL, hR, C₁.toBundleConnection.gauge_law p.1 q.1, matPullback_sub,
      matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulRight, matPullback_matDeriv]; rfl
  have hlaw₂ : ∀ p q, matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₂' p) =
      matSmulRight (matSmulLeft (B₁₂.g p q) (matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₂' q)))
        (matTranspose (B₁₂.g p q)) - matSmulRight (matDeriv (B₁₂.g p q)) (matTranspose (B₁₂.g p q)) := fun p q ↦ by
    let g₁ := B₁₂.g p q; let g₂ := matPullbackFun (π₂ p q) (hπ₂ p q) (B₂.g p.2 q.2)
    have hg₁ : matIsOrthogonal g₁ := B₁₂.g_orth p q; have hg₂ : matIsOrthogonal g₂ := fun x ↦ B₂.g_orth p.2 q.2 (π₂ p q x)
    let Pq := matPullbackFun (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (P q)
    let Qq := matPullbackFun (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (Q q)
    let Pp := matPullbackFun (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (P p)
    let Qp := matPullbackFun (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (Q p)
    let Aq := matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₂ q)
    let Ap := matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₂ p)
    have hPQq : matIsInvPair Pq Qq := fun x ↦ hPQ q ⟨x.1, x.2.1⟩
    have hAp : Ap = matSmulRight (matSmulLeft g₂ Aq) (matTranspose g₂) - matSmulRight (matDeriv g₂) (matTranspose g₂) := by
      have hL : Ap = matPullback (π₂ p q) (hπ₂ p q) (matPullback (opensInterR (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterR _ _) (C₂.toBundleConnection.conn p.2)) :=
        Matrix.ext fun i j ↦ by dsimp only [Ap, matPullback, A₂]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
      have hR : Aq = matPullback (π₂ p q) (hπ₂ p q) (matPullback (opensInterL (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₂.toBundleConnection.conn q.2)) :=
        Matrix.ext fun i j ↦ by dsimp only [Aq, matPullback, A₂]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
      rw [hL, hR, C₂.toBundleConnection.gauge_law p.2 q.2, matPullback_sub,
        matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulRight, matPullback_matDeriv]; rfl
    have hPp : ∀ i j (x : ↥(B₁₂.U q ⊓ B₁₂.U p)), Pp i j x = ∑ a : Fin d, ∑ b : Fin d, g₂ i a x * Pq a b x * g₁ j b x := fun i j x ↦ by
      let v0 : EuclideanSpace ℝ (Fin d) := C₁.dualFrame p.1 ⟨x.1, x.2.2.1⟩ j
      have hc2 := congrArg (fun η : DiffForm (𝓡 d) ↥(B₂.U q.2 ⊓ B₂.U p.2) 1 ↦ η (π₂ p q x) (fun _ ↦ v0)) (C₂.coframe_transition p.2 q.2 i)
      have hc2L : (pullbackForm (opensInterR (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterR _ _) (C₂.coframe p.2 i)) (π₂ p q x) (fun _ ↦ v0) =
          C₂.coframe p.2 i ⟨x.1, x.2.2.2⟩ (fun _ ↦ v0) :=
        congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterR_eq _ _ (π₂ p q x))
      have hc2R : (∑ a : Fin d, DiffForm.smulFun (B₂.g p.2 q.2 i a)
          (pullbackForm (opensInterL (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₂.coframe q.2 a))) (π₂ p q x) (fun _ ↦ v0) =
          ∑ a : Fin d, g₂ i a x * C₂.coframe q.2 a ⟨x.1, x.2.1.2⟩ (fun _ ↦ v0) :=
        (diffForm_sum_apply Finset.univ (fun a : Fin d ↦ DiffForm.smulFun (B₂.g p.2 q.2 i a)
          (pullbackForm (opensInterL (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₂.coframe q.2 a))) (π₂ p q x) (fun _ ↦ v0)).trans
          (Finset.sum_congr rfl fun a _ ↦ congrArg (g₂ i a x * ·)
            (congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterL_eq _ _ (π₂ p q x))))
      have hdual1 : v0 = ∑ b : Fin d, g₁ j b x • C₁.dualFrame q.1 ⟨x.1, x.2.1.1⟩ b := by
        let xq1 : ↥(B₁.U q.1) := ⟨x.1, x.2.1.1⟩; let xp1 : ↥(B₁.U p.1) := ⟨x.1, x.2.2.1⟩
        apply (C₁.coframe_bijective q.1 xq1).1; ext k
        have hLHS_k : C₁.coframe q.1 k xq1 (fun _ ↦ v0) = g₁ j k x := by
          have hs := fun l : Fin d ↦ congrArg (fun η : DiffForm (𝓡 d) ↥(B₁.U q.1 ⊓ B₁.U p.1) 1 ↦ η (π₁ p q x) (fun _ ↦ v0)) (C₁.coframe_transition p.1 q.1 l)
          have hmul : ∑ l : Fin d, g₁ l k x * C₁.coframe p.1 l xp1 (fun _ ↦ v0) = C₁.coframe q.1 k xq1 (fun _ ↦ v0) := by
            have h1 : ∀ l, C₁.coframe p.1 l xp1 (fun _ ↦ v0) = ∑ m : Fin d, g₁ l m x * C₁.coframe q.1 m xq1 (fun _ ↦ v0) := fun l ↦
              (congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterR_eq _ _ (π₁ p q x))).symm.trans
                ((hs l).trans <| (diffForm_sum_apply Finset.univ (fun m : Fin d ↦ DiffForm.smulFun (B₁.g p.1 q.1 l m)
                  (pullbackForm (opensInterL (B₁.U q.1) (B₁.U p.1)) (contMDiff_opensInterL _ _) (C₁.coframe q.1 m))) (π₁ p q x) (fun _ ↦ v0)).trans
                  (Finset.sum_congr rfl fun m _ ↦ congrArg (g₁ l m x * ·)
                    (congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterL_eq _ _ (π₁ p q x)))))
            simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
            have ho : ∀ m, (∑ l, g₁ l k x * g₁ l m x) = if k = m then 1 else 0 := fun m ↦ by
              simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (hg₁ x).1 k) m
            simp [ho]
          rw [← hmul]; simp [show ∀ l, C₁.coframe p.1 l xp1 (fun _ ↦ v0) = if l = j then 1 else 0 from fun l ↦ C₁.coframe_dualFrame p.1 xp1 l j]
        have hlin := oneForm_sum_smul Finset.univ (C₁.coframe q.1 k xq1) (fun b ↦ g₁ j b x) (fun b ↦ C₁.dualFrame q.1 xq1 b)
        exact hLHS_k.trans <| (show g₁ j k x = ∑ b, g₁ j b x * C₁.coframe q.1 k xq1 (fun _ ↦ C₁.dualFrame q.1 xq1 b) by simp [C₁.coframe_dualFrame]).trans hlin.symm
      let xq1 : ↥(B₁.U q.1) := ⟨x.1, x.2.1.1⟩; let xq2 : ↥(B₂.U q.2) := ⟨x.1, x.2.1.2⟩
      change C₂.coframe p.2 i ⟨x.1, x.2.2.2⟩ (fun _ ↦ v0) = _
      rw [← hc2L, hc2, hc2R]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hev2 : C₂.coframe q.2 a xq2 (fun _ ↦ v0) = ∑ b, g₁ j b x * C₂.coframe q.2 a xq2 (fun _ ↦ C₁.dualFrame q.1 xq1 b) :=
        (by congr 1; funext _; exact hdual1 : C₂.coframe q.2 a xq2 (fun _ ↦ _) = C₂.coframe q.2 a xq2 (fun _ ↦ _)).trans
          (oneForm_sum_smul Finset.univ (C₂.coframe q.2 a xq2) (fun b ↦ g₁ j b x) (fun b ↦ C₁.dualFrame q.1 xq1 b))
      rw [hev2, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      change g₂ i a x * (g₁ j b x * Pq a b x) = g₂ i a x * Pq a b x * g₁ j b x; ring
    have hQp : ∀ i j (x : ↥(B₁₂.U q ⊓ B₁₂.U p)), Qp i j x = ∑ a : Fin d, ∑ b : Fin d, g₁ i a x * Qq a b x * g₂ j b x := fun i j x ↦ by
      have hM : matEval Pp x = matEval g₂ x * matEval Pq x * (matEval g₁ x)ᵀ := Matrix.ext fun a b ↦ by
        simp only [matEval, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, hPp a b x]; rw [Finset.sum_comm]
      have hN : matEval Qp x = matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ := by
        have h1 : matEval Pp x * (matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ) = 1 := by
          calc matEval Pp x * (matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ)
              = matEval g₂ x * (matEval Pq x * (((matEval g₁ x)ᵀ * matEval g₁ x) * matEval Qq x)) * (matEval g₂ x)ᵀ := by rw [hM]; simp only [Matrix.mul_assoc]
            _ = matEval g₂ x * (matEval Pq x * matEval Qq x) * (matEval g₂ x)ᵀ := by rw [(hg₁ x).1, Matrix.one_mul]
            _ = 1 := by rw [(hPQq x).1, Matrix.mul_one, (hg₂ x).2]
        have hPQp : matEval Qp x * matEval Pp x = 1 := (hPQ p ⟨x.1, x.2.2⟩).2
        have h2 := congrArg (matEval Qp x * ·) h1
        rw [← Matrix.mul_assoc, hPQp, Matrix.one_mul, Matrix.mul_one] at h2; exact h2.symm
      have hNij := congrFun (congrFun hN i) j
      simp only [matEval, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at hNij; rw [hNij, Finset.sum_comm]
    have hdPp : matDeriv Pp = matSmulRight (matSmulRight (matDeriv g₂) Pq) (matTranspose g₁) +
        matSmulRight (matSmulLeft g₂ (matDeriv Pq)) (matTranspose g₁) + matSmulLeft g₂ (matSmulLeft Pq (matDeriv (matTranspose g₁))) := Matrix.ext fun i j ↦ by
      have hsum : ∀ (s : Finset (Fin d)) (f : Fin d → C^∞⟮𝓡 d, ↥(B₁₂.U q ⊓ B₁₂.U p); 𝓘(ℝ), ℝ⟯) (x : ↥(B₁₂.U q ⊓ B₁₂.U p)),
          (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := fun s f x ↦ by
        induction s using Finset.induction_on with | empty => rfl | insert c s hc ih => simp [Finset.sum_insert hc, ih]
      have hfun : Pp i j = ∑ a : Fin d, ∑ b : Fin d, g₂ i a * Pq a b * g₁ j b := by
        ext x; rw [hPp i j x, hsum]; exact Finset.sum_congr rfl fun a _ ↦ (hsum _ (fun b ↦ g₂ i a * Pq a b * g₁ j b) x).symm
      change extDeriv (DiffForm.ofSmoothFun (Pp i j)) = _
      have hof : DiffForm.ofSmoothFun (∑ a : Fin d, ∑ b : Fin d, g₂ i a * Pq a b * g₁ j b) =
          ∑ a : Fin d, ∑ b : Fin d, DiffForm.ofSmoothFun (g₂ i a * Pq a b * g₁ j b) := by
        ext x v; simp only [DiffForm.ofSmoothFun, diffForm_sum_apply, ContinuousAlternatingMap.constOfIsEmpty_apply]
        rw [hsum]; exact Finset.sum_congr rfl fun a _ ↦ hsum _ (fun b ↦ g₂ i a * Pq a b * g₁ j b) x
      rw [hfun, hof, extDeriv_sum]; simp_rw [extDeriv_sum, extDeriv_ofSmoothFun_mul]
      ext x v; simp only [Matrix.add_apply, matSmulRight, matSmulLeft, matDeriv, matTranspose,
        DiffForm.add_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        diffForm_sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib, ContMDiffMap.coe_mul, Pi.mul_apply]
      have hL1 : (∑ a : Fin d, ∑ b : Fin d, g₁ j b x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₂ i a)) x v +
          g₂ i a x * extDeriv (DiffForm.ofSmoothFun (Pq a b)) x v)) =
          (∑ b : Fin d, ∑ a : Fin d, g₁ j b x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₂ i a)) x v)) +
          (∑ b : Fin d, ∑ a : Fin d, g₁ j b x * (g₂ i a x * extDeriv (DiffForm.ofSmoothFun (Pq a b)) x v)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1 <;> rw [Finset.sum_comm]
      have hL2 : (∑ a : Fin d, ∑ b : Fin d, g₂ i a x * Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₁ j b)) x v) =
          ∑ a : Fin d, ∑ b : Fin d, g₂ i a x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₁ j b)) x v) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hL1, hL2]
    have hQp_left : ∀ (W : MatDiffForm (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d 1),
        matSmulLeft Qp W = matSmulLeft g₁ (matSmulLeft Qq (matSmulLeft (matTranspose g₂) W)) := fun W ↦ by
      ext i j x v; simp only [matSmulLeft, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hQp, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hPp_right : ∀ (W : MatDiffForm (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d 1),
        matSmulRight W Pp = matSmulRight (matSmulRight (matSmulRight W g₂) Pq) (matTranspose g₁) := fun W ↦ by
      ext i j x v; simp only [matSmulRight, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hPp, Finset.sum_mul, Finset.mul_sum]
      calc ∑ l, ∑ a, ∑ b, g₂ l a x * Pq a b x * g₁ j b x * W i l x v
          = ∑ a, ∑ l, ∑ b, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ l, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ l, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsmulL_add : ∀ (G : MatSmoothFun (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d) (U V : MatDiffForm (𝓡 d) _ d 1),
        matSmulLeft G (U + V) = matSmulLeft G U + matSmulLeft G V := fun _ _ _ ↦ by ext i j x v; simp [matSmulLeft, diffForm_sum_apply, Finset.sum_add_distrib]
    have hsmulL_sub : ∀ (G : MatSmoothFun (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d) (U V : MatDiffForm (𝓡 d) _ d 1),
        matSmulLeft G (U - V) = matSmulLeft G U - matSmulLeft G V := fun _ _ _ ↦ by ext i j x v; simp [matSmulLeft, diffForm_sum_apply, mul_sub, Finset.sum_sub_distrib]
    have hsmulR_add : ∀ (U V : MatDiffForm (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d 1) (G : MatSmoothFun (𝓡 d) _ d),
        matSmulRight (U + V) G = matSmulRight U G + matSmulRight V G := fun _ _ _ ↦ by ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_add_distrib]
    have hsmulR_sub : ∀ (U V : MatDiffForm (𝓡 d) ↥(B₁₂.U q ⊓ B₁₂.U p) d 1) (G : MatSmoothFun (𝓡 d) _ d),
        matSmulRight (U - V) G = matSmulRight U G - matSmulRight V G := fun _ _ _ ↦ by ext i j x v; simp [matSmulRight, diffForm_sum_apply, mul_sub, Finset.sum_sub_distrib]
    have hterm1 : matSmulRight (matSmulLeft Qp Ap) Pp =
        matSmulRight (matSmulLeft g₁ (matSmulRight (matSmulLeft Qq Aq) Pq)) (matTranspose g₁) -
        matSmulRight (matSmulLeft g₁ (matSmulLeft Qq (matSmulLeft (matTranspose g₂) (matSmulRight (matDeriv g₂) Pq)))) (matTranspose g₁) := by
      rw [hQp_left, hPp_right, hAp, hsmulL_sub, hsmulL_sub, hsmulL_sub, hsmulR_sub, hsmulR_sub, hsmulR_sub]; congr 1
      · rw [matSmulLeft_matSmulRight (matTranspose g₂), (matSmulLeft_orth_cancel g₂ hg₂ _).2,
          matSmulLeft_matSmulRight Qq, matSmulLeft_matSmulRight g₁, (matSmulRight_orth_cancel g₂ hg₂ _).2, ← matSmulLeft_matSmulRight g₁ Pq]
      · rw [matSmulLeft_matSmulRight (matTranspose g₂), matSmulLeft_matSmulRight Qq, matSmulLeft_matSmulRight g₁,
          (matSmulRight_orth_cancel g₂ hg₂ _).2, ← matSmulLeft_matSmulRight g₁ Pq, ← matSmulLeft_matSmulRight Qq Pq, ← matSmulLeft_matSmulRight (matTranspose g₂) Pq]
    have hterm2 : matSmulLeft Qp (matDeriv Pp) =
        matSmulRight (matSmulLeft g₁ (matSmulLeft Qq (matSmulLeft (matTranspose g₂) (matSmulRight (matDeriv g₂) Pq)))) (matTranspose g₁) +
        matSmulRight (matSmulLeft g₁ (matSmulLeft Qq (matDeriv Pq))) (matTranspose g₁) + matSmulLeft g₁ (matDeriv (matTranspose g₁)) := by
      rw [hQp_left, hdPp, hsmulL_add, hsmulL_add, hsmulL_add, hsmulL_add, hsmulL_add, hsmulL_add]; congr 1; congr 1
      · rw [matSmulLeft_matSmulRight, matSmulLeft_matSmulRight, matSmulLeft_matSmulRight]
      · rw [matSmulLeft_matSmulRight (matTranspose g₂), (matSmulLeft_orth_cancel g₂ hg₂ _).2, matSmulLeft_matSmulRight, matSmulLeft_matSmulRight]
      · rw [(matSmulLeft_orth_cancel g₂ hg₂ _).2, (matSmul_inv_cancel Pq Qq hPQq _).2]
    have hpbL : matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₂' p) =
        matSmulRight (matSmulLeft Qp Ap) Pp + matSmulLeft Qp (matDeriv Pp) := by
      dsimp only [A₂']; rw [matPullback_add, matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulLeft, matPullback_matDeriv]
    have hpbR : matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₂' q) =
        matSmulRight (matSmulLeft Qq Aq) Pq + matSmulLeft Qq (matDeriv Pq) := by
      dsimp only [A₂']; rw [matPullback_add, matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulLeft, matPullback_matDeriv]
    rw [hpbL, hpbR, hsmulL_add, hsmulR_add, hterm1, hterm2, eq_neg_of_add_eq_zero_right (matDeriv_orth_transpose g₁ hg₁)]; abel
  refine ⟨chernSimons3OfGauge B₁₂ A₁ A₂' hlaw₁ hlaw₂, diffForm_eq_of_cover B₁₂.U B₁₂.covers fun p ↦ ?_⟩
  rw [pullbackForm_extDeriv, cw_pullbackForm_sub, chernSimons3OfGauge, pullbackForm_glueLocalDiffForm, extDeriv_localCS3Raw]
  have htr2 : matTrace (matWedge (matCurvature (A₂' p)) (matCurvature (A₂' p))) =
      matTrace (matWedge (matCurvature (A₂ p)) (matCurvature (A₂ p))) := by
    rw [matCurvature_gl_conj (P p) (Q p) (hPQ p) (A₂ p),
      show matWedge (matSmulRight (matSmulLeft (Q p) (matCurvature (A₂ p))) (P p))
        (matSmulRight (matSmulLeft (Q p) (matCurvature (A₂ p))) (P p)) =
        matSmulRight (matSmulLeft (Q p) (matWedge (matCurvature (A₂ p)) (matCurvature (A₂ p)))) (P p) by
      rw [← matSmulLeft_matSmulRight (Q p) (P p), matWedge_smulLeft, matWedge_inv_middle (P p) (Q p) (hPQ p), matWedge_smulRight, matSmulLeft_matSmulRight],
      matTrace_conj_inv (P p) (Q p) (hPQ p)]
  have hpb1 : pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginCurvatureForm C₁) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature (A₁ p)) (matCurvature (A₁ p))) := by
    rw [firstPontryaginCurvatureForm, show pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁.toBundleConnection) =
        pullbackForm (opensInterL (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterL _ _)
          (pullbackForm (Subtype.val : ↥(B₁.U p.1) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁.toBundleConnection)) by rw [← pullbackForm_comp]; rfl,
      pullbackForm_firstPontryaginForm_open C₁.toBundleConnection p.1, localPontryagin4, pullbackForm_smul,
      matPullback_matTrace (I := 𝓡 d) (J := 𝓡 d), matPullback_matWedge (I := 𝓡 d) (J := 𝓡 d), localCurvature, matPullback_matCurvature]
  have hpb2 : pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginCurvatureForm C₂) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature (A₂ p)) (matCurvature (A₂ p))) := by
    rw [firstPontryaginCurvatureForm, show pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂.toBundleConnection) =
        pullbackForm (opensInterR (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterR _ _)
          (pullbackForm (Subtype.val : ↥(B₂.U p.2) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂.toBundleConnection)) by rw [← pullbackForm_comp]; rfl,
      pullbackForm_firstPontryaginForm_open C₂.toBundleConnection p.2, localPontryagin4, pullbackForm_smul,
      matPullback_matTrace (I := 𝓡 d) (J := 𝓡 d), matPullback_matWedge (I := 𝓡 d) (J := 𝓡 d), localCurvature, matPullback_matCurvature]
  rw [htr2, hpb1, hpb2]

/-- **Universal connection independence in de Rham cohomology:** `[p₁(R_{C₁})] = [p₁(R_{C₂})]`
for any two smooth orthogonal connections `C₁, C₂ : SmoothOrthogonalConnection d M`. -/
theorem firstPontryaginClass_eq_any {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C₁ C₂ : SmoothOrthogonalConnection d M) :
    firstPontryaginClass C₁.toBundleConnection = firstPontryaginClass C₂.toBundleConnection := by
  symm
  obtain ⟨η, hη⟩ := firstPontryaginCurvatureForm_cohomologous_any C₁ C₂
  rw [firstPontryaginClass, firstPontryaginClass, deRhamMk, deRhamMk,
    Submodule.Quotient.eq, exactForms, Submodule.mem_map]
  exact ⟨η, trivial, Subtype.ext hη⟩

/-- **Universal connection independence of the Pontryagin integral:** for any compact oriented
closed smooth 4-manifold `M` and any two smooth orthogonal tangent-bundle connections `C₁, C₂`,
`∫_M p₁(R_{C₁}) = ∫_M p₁(R_{C₂})`. -/
theorem integralForm_firstPontryaginCurvatureForm_eq_any {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    [CompactSpace M] [T2Space M]
    (O : OrientedAtlas (𝓡 4) M) (C₁ C₂ : SmoothOrthogonalConnection 4 M) :
    integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginCurvatureForm C₁) =
    integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginCurvatureForm C₂) := by
  obtain ⟨η, hη⟩ := firstPontryaginCurvatureForm_cohomologous_any C₁ C₂
  have h0 : integralForm (𝓡 4) (stdBasis 4) O
      (firstPontryaginCurvatureForm C₂ - firstPontryaginCurvatureForm C₁) = 0 := by
    rw [← hη]; exact integralForm_extDeriv_closed (d := 3) O η
  rw [sub_eq_add_neg, show -firstPontryaginCurvatureForm C₁ = (-1 : ℝ) • firstPontryaginCurvatureForm C₁ by simp,
    integralForm_add (𝓡 4) (stdBasis 4) (isClosed_range_euclidean 4),
    integralForm_smul (𝓡 4) (stdBasis 4)] at h0
  linarith

end UniversalIndependence

end SymmetryPhysics.Topology.GeometricBordism
