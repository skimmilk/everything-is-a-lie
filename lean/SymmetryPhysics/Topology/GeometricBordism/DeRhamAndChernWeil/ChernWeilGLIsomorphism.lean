/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilPontryagin4D

/-!
# `GL(r, ℝ)` Bundle-Isomorphism Invariance of the Chern–Weil First Pontryagin 4-Form

Establishes invariance of the Chern–Weil first Pontryagin 4-form `firstPontryaginForm` under
smooth `GL(r, ℝ)` bundle isomorphisms between orthogonal bundle atlases, together with reusable
smooth Cramer-rule and dual-frame evaluation helpers:

1. **Flat trivial vanishing (`firstPontryaginForm_flatTrivial`):** `p₁(flatTrivialConnection) = 0`.
2. **`GL(r, ℝ)` gauge covariance (`matCurvature_gl_conj`):** For pointwise-invertible smooth matrix
   families `P, Q` (`P Q = Q P = I`), conjugating `A` to `Q A P + Q dP` conjugates curvature to
   `Q Ω P` and preserves `tr(Ω ∧ Ω)`.
3. **Bundle-isomorphism invariance (`firstPontryaginForm_cohomologous_of_gl_intertwiner`,
   `firstPontryaginClass_eq_of_gl_intertwiner`,
   `integralForm_firstPontryaginForm_eq_of_gl_intertwiner`):** Any smooth `GL(r, ℝ)` intertwiner
   `P_{αβ}` between two rank-`r` orthogonal bundle connections `C₁, C₂` makes
   `p₁(C₂) - p₁(C₁)` globally exact.
4. **Smooth Cramer inversion and dual-frame evaluation (`matSmoothInv`,
   `contMDiff_eval_oneForm_dualFrame`, `dualFrame_transition`).**
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Flat Trivial Vanishing and `GL(r, ℝ)` Gauge Algebra -/

section GLGaugeAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Chern–Weil first Pontryagin 4-form of the flat trivial connection vanishes identically. -/
theorem firstPontryaginForm_flatTrivial (r : ℕ) :
    firstPontryaginForm (flatTrivialConnection I M r) = 0 := by
  refine diffForm_eq_of_cover (flatTrivialConnection I M r).atlas.U (flatTrivialConnection I M r).atlas.covers fun α ↦ ?_
  rw [pullbackForm_firstPontryaginForm_open, pullbackForm_zero]
  have hcurv : localCurvature (flatTrivialConnection I M r) α = 0 := Matrix.ext fun i j ↦ by
    change extDeriv (0 : DiffForm I _ 1) + ∑ _ : Fin r, DiffForm.wedge (0 : DiffForm I _ 1) (0 : DiffForm I _ 1) = 0
    simp [extDeriv_zero, DiffForm.wedge_zero_left]
  change (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (localCurvature (flatTrivialConnection I M r) α)
    (localCurvature (flatTrivialConnection I M r) α)) = 0
  rw [hcurv]; ext x v
  simp [matTrace, matWedge, DiffForm.wedge_zero_left]

/-- Pointwise inverse pair of smooth `r × r` matrix functions (`P Q = Q P = I`). -/
def matIsInvPair {r : ℕ} (P Q : MatSmoothFun I M r) : Prop :=
  ∀ x : M, matEval P x * matEval Q x = 1 ∧ matEval Q x * matEval P x = 1

lemma matSmul_inv_cancel {r k : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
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

lemma matWedge_smulRight_eq_smulLeft {r p q : ℕ} (G : MatSmoothFun I M r)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight A G) B = matWedge A (matSmulLeft G B) := by
  ext i j x v
  simp only [matWedge, matSmulRight, matSmulLeft, wedge_sum_left, wedge_sum_right,
    wedge_smulFun_left, wedge_smulFun_right, diffForm_sum_apply, DiffForm.smulFun_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; rw [Finset.sum_comm]

lemma matWedge_inv_middle {r p q : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight A P) (matSmulLeft Q B) = matWedge A B := by
  rw [matWedge_smulRight_eq_smulLeft, (matSmul_inv_cancel P Q hPQ B).1]

lemma matDeriv_inv_pair {r : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q) :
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

lemma matTrace_conj_inv {r k : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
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

/-- Curvature covariance under a `GL(r, ℝ)` gauge transformation: for `P Q = Q P = I`,
conjugating `A` to `Q A P + Q dP` transforms curvature `Ω` to `Q Ω P`. -/
theorem matCurvature_gl_conj {r : ℕ} (P Q : MatSmoothFun I M r) (hPQ : matIsInvPair P Q)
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

/-! ### 2. `GL(r, ℝ)` Bundle-Isomorphism Invariance of `firstPontryaginForm` -/

/-- A smooth `GL(r, ℝ)` intertwiner (smooth vector bundle isomorphism) between two rank-`r`
orthogonal bundle atlases `B₁` and `B₂`: smooth pointwise-invertible matrices `P_{αβ}, Q_{αβ}` on
`U_α ∩ V_β` satisfying `P_{α₂β₂} = g₂_{β₂β₁} P_{α₁β₁} g₁_{α₂α₁}ᵀ`. -/
structure GLBundleIntertwiner {r : ℕ}
    (B₁ B₂ : SmoothOrthogonalBundleAtlas I M r) where
  P : ∀ α : B₁.ι, ∀ β : B₂.ι, MatSmoothFun I ↥(B₁.U α ⊓ B₂.U β) r
  Q : ∀ α : B₁.ι, ∀ β : B₂.ι, MatSmoothFun I ↥(B₁.U α ⊓ B₂.U β) r
  inv_pair : ∀ α β, matIsInvPair (P α β) (Q α β)
  intertwine : ∀ α₁ α₂ β₁ β₂ (x : M) (hα₁ : x ∈ B₁.U α₁) (hα₂ : x ∈ B₁.U α₂)
    (hβ₁ : x ∈ B₂.U β₁) (hβ₂ : x ∈ B₂.U β₂),
    matEval (P α₂ β₂) ⟨x, hα₂, hβ₂⟩ =
      matEval (B₂.g β₂ β₁) ⟨x, hβ₁, hβ₂⟩ * matEval (P α₁ β₁) ⟨x, hα₁, hβ₁⟩ *
      (matEval (B₁.g α₂ α₁) ⟨x, hα₁, hα₂⟩)ᵀ

/-- **General `GL(r, ℝ)` bundle-isomorphism invariance:** if two rank-`r` smooth orthogonal bundle
connections `C₁, C₂` admit a smooth `GL(r, ℝ)` intertwiner between their atlases, then
`p₁(C₂) - p₁(C₁)` is globally exact. -/
theorem firstPontryaginForm_cohomologous_of_gl_intertwiner {r : ℕ}
    (C₁ C₂ : SmoothOrthogonalBundleConnection I M r)
    (Φ : GLBundleIntertwiner C₁.atlas C₂.atlas) :
    ∃ η : DiffForm I M 3, extDeriv η = firstPontryaginForm C₂ - firstPontryaginForm C₁ := by
  let P := Φ.P; let Q := Φ.Q; have hPQ := Φ.inv_pair; have hinter := Φ.intertwine
  let B₁ := C₁.atlas; let B₂ := C₂.atlas
  let U12 : B₁.ι × B₂.ι → Opens M := fun p ↦ B₁.U p.1 ⊓ B₂.U p.2
  let π₁ : ∀ p q : B₁.ι × B₂.ι, ↥(U12 q ⊓ U12 p) → ↥(B₁.U q.1 ⊓ B₁.U p.1) :=
    fun _ _ x ↦ ⟨x.1, x.2.1.1, x.2.2.1⟩
  let π₂ : ∀ p q : B₁.ι × B₂.ι, ↥(U12 q ⊓ U12 p) → ↥(B₂.U q.2 ⊓ B₂.U p.2) :=
    fun _ _ x ↦ ⟨x.1, x.2.1.2, x.2.2.2⟩
  have hπ₁ : ∀ p q, ContMDiff I I ∞ (π₁ p q) := fun _ _ ↦
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
  have hπ₂ : ∀ p q, ContMDiff I I ∞ (π₂ p q) := fun _ _ ↦
    (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
  let B₁₂ : SmoothOrthogonalBundleAtlas I M r :=
    { ι := B₁.ι × B₂.ι, U := U12
      covers := fun x ↦ let ⟨α, hα⟩ := B₁.covers x; let ⟨β, hβ⟩ := B₂.covers x; ⟨(α, β), hα, hβ⟩
      g := fun p q ↦ matPullbackFun (π₁ p q) (hπ₁ p q) (B₁.g p.1 q.1)
      g_orth := fun p q x ↦ B₁.g_orth p.1 q.1 (π₁ p q x)
      g_self := fun p x ↦ B₁.g_self p.1 (π₁ p p x)
      g_cocycle := fun p q s x hs hq hp ↦ B₁.g_cocycle p.1 q.1 s.1 x hs.1 hq.1 hp.1 }
  let A₁ : ∀ p : B₁₂.ι, MatDiffForm I ↥(B₁₂.U p) r 1 := fun p ↦
    matPullback (opensInterL (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₁.conn p.1)
  let A₂ : ∀ p : B₁₂.ι, MatDiffForm I ↥(B₁₂.U p) r 1 := fun p ↦
    matPullback (opensInterR (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2)
  let A₂' : ∀ p : B₁₂.ι, MatDiffForm I ↥(B₁₂.U p) r 1 := fun p ↦
    matSmulRight (matSmulLeft (Q p.1 p.2) (A₂ p)) (P p.1 p.2) + matSmulLeft (Q p.1 p.2) (matDeriv (P p.1 p.2))
  have hlaw₁ : ∀ p q, matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₁ p) =
      matSmulRight (matSmulLeft (B₁₂.g p q) (matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₁ q)))
        (matTranspose (B₁₂.g p q)) - matSmulRight (matDeriv (B₁₂.g p q)) (matTranspose (B₁₂.g p q)) := fun p q ↦ by
    have hL : matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₁ p) =
        matPullback (π₁ p q) (hπ₁ p q) (matPullback (opensInterR (B₁.U q.1) (B₁.U p.1)) (contMDiff_opensInterR _ _) (C₁.conn p.1)) :=
      Matrix.ext fun i j ↦ by dsimp only [matPullback, A₁]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    have hR : matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₁ q) =
        matPullback (π₁ p q) (hπ₁ p q) (matPullback (opensInterL (B₁.U q.1) (B₁.U p.1)) (contMDiff_opensInterL _ _) (C₁.conn q.1)) :=
      Matrix.ext fun i j ↦ by dsimp only [matPullback, A₁]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
    rw [hL, hR, C₁.gauge_law p.1 q.1, matPullback_sub,
      matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulRight, matPullback_matDeriv]; rfl
  have hlaw₂ : ∀ p q, matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₂' p) =
      matSmulRight (matSmulLeft (B₁₂.g p q) (matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₂' q)))
        (matTranspose (B₁₂.g p q)) - matSmulRight (matDeriv (B₁₂.g p q)) (matTranspose (B₁₂.g p q)) := fun p q ↦ by
    let g₁ := B₁₂.g p q; let g₂ := matPullbackFun (π₂ p q) (hπ₂ p q) (B₂.g p.2 q.2)
    have hg₁ : matIsOrthogonal g₁ := B₁₂.g_orth p q; have hg₂ : matIsOrthogonal g₂ := fun x ↦ B₂.g_orth p.2 q.2 (π₂ p q x)
    let Pq := matPullbackFun (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (P q.1 q.2)
    let Qq := matPullbackFun (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (Q q.1 q.2)
    let Pp := matPullbackFun (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (P p.1 p.2)
    let Qp := matPullbackFun (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (Q p.1 p.2)
    let Aq := matPullback (opensInterL (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterL _ _) (A₂ q)
    let Ap := matPullback (opensInterR (B₁₂.U q) (B₁₂.U p)) (contMDiff_opensInterR _ _) (A₂ p)
    have hPQq : matIsInvPair Pq Qq := fun x ↦ hPQ q.1 q.2 ⟨x.1, x.2.1⟩
    have hAp : Ap = matSmulRight (matSmulLeft g₂ Aq) (matTranspose g₂) - matSmulRight (matDeriv g₂) (matTranspose g₂) := by
      have hL : Ap = matPullback (π₂ p q) (hπ₂ p q) (matPullback (opensInterR (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2)) :=
        Matrix.ext fun i j ↦ by dsimp only [Ap, matPullback, A₂]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
      have hR : Aq = matPullback (π₂ p q) (hπ₂ p q) (matPullback (opensInterL (B₂.U q.2) (B₂.U p.2)) (contMDiff_opensInterL _ _) (C₂.conn q.2)) :=
        Matrix.ext fun i j ↦ by dsimp only [Aq, matPullback, A₂]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
      rw [hL, hR, C₂.gauge_law p.2 q.2, matPullback_sub,
        matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulRight, matPullback_matDeriv]; rfl
    have hM : ∀ x : ↥(B₁₂.U q ⊓ B₁₂.U p), matEval Pp x = matEval g₂ x * matEval Pq x * (matEval g₁ x)ᵀ := fun x ↦
      hinter q.1 p.1 q.2 p.2 x.1 x.2.1.1 x.2.2.1 x.2.1.2 x.2.2.2
    have hPp : ∀ i j (x : ↥(B₁₂.U q ⊓ B₁₂.U p)), Pp i j x = ∑ a : Fin r, ∑ b : Fin r, g₂ i a x * Pq a b x * g₁ j b x := fun i j x ↦ by
      have h1 := congrFun (congrFun (hM x) i) j
      simp only [matEval, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at h1
      rw [h1, Finset.sum_comm]
    have hQp : ∀ i j (x : ↥(B₁₂.U q ⊓ B₁₂.U p)), Qp i j x = ∑ a : Fin r, ∑ b : Fin r, g₁ i a x * Qq a b x * g₂ j b x := fun i j x ↦ by
      have hN : matEval Qp x = matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ := by
        have h1 : matEval Pp x * (matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ) = 1 := by
          calc matEval Pp x * (matEval g₁ x * matEval Qq x * (matEval g₂ x)ᵀ)
              = matEval g₂ x * (matEval Pq x * (((matEval g₁ x)ᵀ * matEval g₁ x) * matEval Qq x)) * (matEval g₂ x)ᵀ := by rw [hM x]; simp only [Matrix.mul_assoc]
            _ = matEval g₂ x * (matEval Pq x * matEval Qq x) * (matEval g₂ x)ᵀ := by rw [(hg₁ x).1, Matrix.one_mul]
            _ = 1 := by rw [(hPQq x).1, Matrix.mul_one, (hg₂ x).2]
        have hPQp : matEval Qp x * matEval Pp x = 1 := (hPQ p.1 p.2 ⟨x.1, x.2.2⟩).2
        have h2 := congrArg (matEval Qp x * ·) h1
        rw [← Matrix.mul_assoc, hPQp, Matrix.one_mul, Matrix.mul_one] at h2; exact h2.symm
      have hNij := congrFun (congrFun hN i) j
      simp only [matEval, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul] at hNij; rw [hNij, Finset.sum_comm]
    have hdPp : matDeriv Pp = matSmulRight (matSmulRight (matDeriv g₂) Pq) (matTranspose g₁) +
        matSmulRight (matSmulLeft g₂ (matDeriv Pq)) (matTranspose g₁) + matSmulLeft g₂ (matSmulLeft Pq (matDeriv (matTranspose g₁))) := Matrix.ext fun i j ↦ by
      have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → C^∞⟮I, ↥(B₁₂.U q ⊓ B₁₂.U p); 𝓘(ℝ), ℝ⟯) (x : ↥(B₁₂.U q ⊓ B₁₂.U p)),
          (∑ c ∈ s, f c) x = ∑ c ∈ s, f c x := fun s f x ↦ by
        induction s using Finset.induction_on with | empty => rfl | insert c s hc ih => simp [Finset.sum_insert hc, ih]
      have hfun : Pp i j = ∑ a : Fin r, ∑ b : Fin r, g₂ i a * Pq a b * g₁ j b := by
        ext x; rw [hPp i j x, hsum]; exact Finset.sum_congr rfl fun a _ ↦ (hsum _ (fun b ↦ g₂ i a * Pq a b * g₁ j b) x).symm
      change extDeriv (DiffForm.ofSmoothFun (Pp i j)) = _
      have hof : DiffForm.ofSmoothFun (∑ a : Fin r, ∑ b : Fin r, g₂ i a * Pq a b * g₁ j b) =
          ∑ a : Fin r, ∑ b : Fin r, DiffForm.ofSmoothFun (g₂ i a * Pq a b * g₁ j b) := by
        ext x v; simp only [DiffForm.ofSmoothFun, diffForm_sum_apply, ContinuousAlternatingMap.constOfIsEmpty_apply]
        rw [hsum]; exact Finset.sum_congr rfl fun a _ ↦ hsum _ (fun b ↦ g₂ i a * Pq a b * g₁ j b) x
      rw [hfun, hof, extDeriv_sum]; simp_rw [extDeriv_sum, extDeriv_ofSmoothFun_mul]
      ext x v; simp only [Matrix.add_apply, matSmulRight, matSmulLeft, matDeriv, matTranspose,
        DiffForm.add_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        diffForm_sum_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib, ContMDiffMap.coe_mul, Pi.mul_apply]
      have hL1 : (∑ a : Fin r, ∑ b : Fin r, g₁ j b x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₂ i a)) x v +
          g₂ i a x * extDeriv (DiffForm.ofSmoothFun (Pq a b)) x v)) =
          (∑ b : Fin r, ∑ a : Fin r, g₁ j b x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₂ i a)) x v)) +
          (∑ b : Fin r, ∑ a : Fin r, g₁ j b x * (g₂ i a x * extDeriv (DiffForm.ofSmoothFun (Pq a b)) x v)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]; congr 1 <;> rw [Finset.sum_comm]
      have hL2 : (∑ a : Fin r, ∑ b : Fin r, g₂ i a x * Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₁ j b)) x v) =
          ∑ a : Fin r, ∑ b : Fin r, g₂ i a x * (Pq a b x * extDeriv (DiffForm.ofSmoothFun (g₁ j b)) x v) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hL1, hL2]
    have hQp_left : ∀ (W : MatDiffForm I ↥(B₁₂.U q ⊓ B₁₂.U p) r 1),
        matSmulLeft Qp W = matSmulLeft g₁ (matSmulLeft Qq (matSmulLeft (matTranspose g₂) W)) := fun W ↦ by
      ext i j x v; simp only [matSmulLeft, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hQp, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    have hPp_right : ∀ (W : MatDiffForm I ↥(B₁₂.U q ⊓ B₁₂.U p) r 1),
        matSmulRight W Pp = matSmulRight (matSmulRight (matSmulRight W g₂) Pq) (matTranspose g₁) := fun W ↦ by
      ext i j x v; simp only [matSmulRight, matTranspose, diffForm_sum_apply, DiffForm.smulFun_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, hPp, Finset.sum_mul, Finset.mul_sum]
      calc ∑ l, ∑ a, ∑ b, g₂ l a x * Pq a b x * g₁ j b x * W i l x v
          = ∑ a, ∑ l, ∑ b, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_comm
        _ = ∑ a, ∑ b, ∑ l, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ b, ∑ a, ∑ l, g₂ l a x * Pq a b x * g₁ j b x * W i l x v := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsmulL_add : ∀ (G : MatSmoothFun I ↥(B₁₂.U q ⊓ B₁₂.U p) r) (U V : MatDiffForm I _ r 1),
        matSmulLeft G (U + V) = matSmulLeft G U + matSmulLeft G V := fun _ _ _ ↦ by ext i j x v; simp [matSmulLeft, diffForm_sum_apply, Finset.sum_add_distrib]
    have hsmulL_sub : ∀ (G : MatSmoothFun I ↥(B₁₂.U q ⊓ B₁₂.U p) r) (U V : MatDiffForm I _ r 1),
        matSmulLeft G (U - V) = matSmulLeft G U - matSmulLeft G V := fun _ _ _ ↦ by ext i j x v; simp [matSmulLeft, diffForm_sum_apply, mul_sub, Finset.sum_sub_distrib]
    have hsmulR_add : ∀ (U V : MatDiffForm I ↥(B₁₂.U q ⊓ B₁₂.U p) r 1) (G : MatSmoothFun I _ r),
        matSmulRight (U + V) G = matSmulRight U G + matSmulRight V G := fun _ _ _ ↦ by ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_add_distrib]
    have hsmulR_sub : ∀ (U V : MatDiffForm I ↥(B₁₂.U q ⊓ B₁₂.U p) r 1) (G : MatSmoothFun I _ r),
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
    rw [matCurvature_gl_conj (P p.1 p.2) (Q p.1 p.2) (hPQ p.1 p.2) (A₂ p),
      show matWedge (matSmulRight (matSmulLeft (Q p.1 p.2) (matCurvature (A₂ p))) (P p.1 p.2))
        (matSmulRight (matSmulLeft (Q p.1 p.2) (matCurvature (A₂ p))) (P p.1 p.2)) =
        matSmulRight (matSmulLeft (Q p.1 p.2) (matWedge (matCurvature (A₂ p)) (matCurvature (A₂ p)))) (P p.1 p.2) by
      rw [← matSmulLeft_matSmulRight (Q p.1 p.2) (P p.1 p.2), matWedge_smulLeft,
        matWedge_inv_middle (P p.1 p.2) (Q p.1 p.2) (hPQ p.1 p.2), matWedge_smulRight, matSmulLeft_matSmulRight],
      matTrace_conj_inv (P p.1 p.2) (Q p.1 p.2) (hPQ p.1 p.2)]
  have hpb1 : pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature (A₁ p)) (matCurvature (A₁ p))) := by
    rw [show pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁) =
        pullbackForm (opensInterL (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterL _ _)
          (pullbackForm (Subtype.val : ↥(B₁.U p.1) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁)) by rw [← pullbackForm_comp]; rfl,
      pullbackForm_firstPontryaginForm_open C₁ p.1, localPontryagin4, pullbackForm_smul,
      matPullback_matTrace (I := I) (J := I), matPullback_matWedge (I := I) (J := I), localCurvature, matPullback_matCurvature]
  have hpb2 : pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature (A₂ p)) (matCurvature (A₂ p))) := by
    rw [show pullbackForm (Subtype.val : ↥(B₁₂.U p) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂) =
        pullbackForm (opensInterR (B₁.U p.1) (B₂.U p.2)) (contMDiff_opensInterR _ _)
          (pullbackForm (Subtype.val : ↥(B₂.U p.2) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂)) by rw [← pullbackForm_comp]; rfl,
      pullbackForm_firstPontryaginForm_open C₂ p.2, localPontryagin4, pullbackForm_smul,
      matPullback_matTrace (I := I) (J := I), matPullback_matWedge (I := I) (J := I), localCurvature, matPullback_matCurvature]
  rw [htr2, hpb1, hpb2]

/-- `GL(r, ℝ)` bundle-isomorphism invariance of `firstPontryaginClass` in `H⁴_{dR}(M)`. -/
theorem firstPontryaginClass_eq_of_gl_intertwiner {r : ℕ}
    (C₁ C₂ : SmoothOrthogonalBundleConnection I M r)
    (Φ : GLBundleIntertwiner C₁.atlas C₂.atlas) :
    firstPontryaginClass C₁ = firstPontryaginClass C₂ := by
  symm; obtain ⟨η, hη⟩ := firstPontryaginForm_cohomologous_of_gl_intertwiner C₁ C₂ Φ
  rw [firstPontryaginClass, firstPontryaginClass, deRhamMk, deRhamMk,
    Submodule.Quotient.eq, exactForms, Submodule.mem_map]
  exact ⟨η, trivial, Subtype.ext hη⟩

/-- `GL(r, ℝ)` bundle-isomorphism invariance of `∫_M p₁(C)` on compact oriented closed 4-manifolds. -/
theorem integralForm_firstPontryaginForm_eq_of_gl_intertwiner {r : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold (𝓡 4) ∞ N] [CompactSpace N] [T2Space N]
    (O : OrientedAtlas (𝓡 4) N) (C₁ C₂ : SmoothOrthogonalBundleConnection (𝓡 4) N r)
    (Φ : GLBundleIntertwiner C₁.atlas C₂.atlas) :
    integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginForm C₁) =
    integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginForm C₂) := by
  obtain ⟨η, hη⟩ := firstPontryaginForm_cohomologous_of_gl_intertwiner C₁ C₂ Φ
  have h0 : integralForm (𝓡 4) (stdBasis 4) O (firstPontryaginForm C₂ - firstPontryaginForm C₁) = 0 := by
    rw [← hη]; exact integralForm_extDeriv_closed (d := 3) O η
  rw [sub_eq_add_neg, show -firstPontryaginForm C₁ = (-1 : ℝ) • firstPontryaginForm C₁ by simp,
    integralForm_add (𝓡 4) (stdBasis 4) (isClosed_range_euclidean 4),
    integralForm_smul (𝓡 4) (stdBasis 4)] at h0
  linarith

end GLGaugeAlgebra

/-! ### 3. Smooth Matrix Inversion and Dual-Frame Evaluation Helpers -/

section SmoothCramerAndDualFrame

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
lemma contMDiff_finset_prod {ι : Type*} (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i)) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using contMDiff_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma contMDiff_matDet {r : ℕ} (T : MatSmoothFun I M r) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (matEval T x).det) := by
  rw [show (fun x ↦ (matEval T x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, T (σ i) i x from funext fun x ↦ Matrix.det_apply' (matEval T x)]
  exact ContMDiff.sum fun σ _ ↦ contMDiff_const.mul (contMDiff_finset_prod _ _ fun i _ ↦ (T (σ i) i).contMDiff)

/-- Smooth inverse `Q = (det P)⁻¹ adj(P)` of any smooth matrix function `P` with pointwise nonzero
determinant. -/
def matSmoothInv {r : ℕ} (P : MatSmoothFun I M r) (hdet : ∀ x : M, (matEval P x).det ≠ 0) :
    MatSmoothFun I M r := fun i j ↦
  ⟨fun x ↦ ((matEval P x).det)⁻¹ * (matEval P x).adjugate i j, by
    have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ((matEval P x).det)⁻¹) := fun x ↦
      (contDiffAt_inv ℝ (hdet x)).contMDiffAt.comp x (contMDiff_matDet P x)
    have hadj : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (matEval P x).adjugate i j) := by
      let U : MatSmoothFun I M r := fun a b ↦
        if a = j then ⟨fun _ ↦ if b = i then (1 : ℝ) else 0, contMDiff_const⟩ else P a b
      have hEq : (fun x ↦ (matEval P x).adjugate i j) = fun x ↦ (matEval U x).det := funext fun x ↦ by
        rw [Matrix.adjugate_apply]; congr 1; ext a b
        by_cases ha : a = j
        · subst ha; simp [U, matEval, Matrix.updateRow_self, Pi.single_apply, eq_comm]
        · simp [U, matEval, ha]
      rw [hEq]; exact contMDiff_matDet U
    exact hinv.mul hadj⟩

lemma matIsInvPair_matSmoothInv {r : ℕ} (P : MatSmoothFun I M r)
    (hdet : ∀ x : M, (matEval P x).det ≠ 0) : matIsInvPair P (matSmoothInv P hdet) := fun x ↦ by
  have hQ : matEval (matSmoothInv P hdet) x = ((matEval P x).det)⁻¹ • (matEval P x).adjugate := Matrix.ext fun _ _ ↦ rfl
  rw [hQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_adjugate, Matrix.adjugate_mul,
    smul_smul, inv_mul_cancel₀ (hdet x), one_smul]; exact ⟨rfl, rfl⟩

end SmoothCramerAndDualFrame

section DualFrameSmoothness

variable {d : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

lemma oneForm_sum_smul' {ι : Type} (s : Finset ι)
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

lemma tangent_eq_sum_dualFrame' (C : SmoothOrthogonalConnection d M) (α : C.toBundleConnection.atlas.ι)
    (x : C.toBundleConnection.atlas.U α) (v : TangentSpace (𝓡 d) x.1) :
    v = ∑ l : Fin d, (C.coframe α l x (fun _ ↦ v)) • C.dualFrame α x l := by
  apply (C.coframe_bijective α x).1; ext k; let w : EuclideanSpace ℝ (Fin d) := v
  exact (show C.coframe α k x (fun _ ↦ w) = ∑ l, C.coframe α l x (fun _ ↦ w) *
      C.coframe α k x (fun _ ↦ C.dualFrame α x l) by simp [C.coframe_dualFrame]).trans
    (oneForm_sum_smul' Finset.univ (C.coframe α k x) (fun l ↦ C.coframe α l x (fun _ ↦ w)) (fun l ↦ C.dualFrame α x l)).symm

/-- Dual-frame transition law on `U_α ∩ U_β`: `e_β(j) = ∑_l g_{βα}(j, l) • e_α(l)`. -/
lemma dualFrame_transition (C : SmoothOrthogonalConnection d M) (β α : C.toBundleConnection.atlas.ι)
    (x : ↥(C.toBundleConnection.atlas.U α ⊓ C.toBundleConnection.atlas.U β)) (j : Fin d) :
    C.dualFrame β ⟨x.1, x.2.2⟩ j =
      ∑ l : Fin d, C.toBundleConnection.atlas.g β α j l x • C.dualFrame α ⟨x.1, x.2.1⟩ l := by
  let xα : ↥(C.toBundleConnection.atlas.U α) := ⟨x.1, x.2.1⟩
  let xβ : ↥(C.toBundleConnection.atlas.U β) := ⟨x.1, x.2.2⟩
  let v0 : EuclideanSpace ℝ (Fin d) := C.dualFrame β xβ j
  apply (C.coframe_bijective α xα).1; ext k
  have hLHS_k : C.coframe α k xα (fun _ ↦ v0) = C.toBundleConnection.atlas.g β α j k x := by
    have h1 : ∀ l, C.coframe β l xβ (fun _ ↦ v0) = ∑ m : Fin d, C.toBundleConnection.atlas.g β α l m x * C.coframe α m xα (fun _ ↦ v0) := fun l ↦ by
      have hs := congrArg (fun η : DiffForm (𝓡 d) _ 1 ↦ η x (fun _ ↦ v0)) (C.coframe_transition β α l)
      exact (congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterR_eq _ _ x)).symm.trans
        (hs.trans <| (diffForm_sum_apply Finset.univ (fun m : Fin d ↦ DiffForm.smulFun (C.toBundleConnection.atlas.g β α l m)
          (pullbackForm (opensInterL _ _) (contMDiff_opensInterL _ _) (C.coframe α m))) x (fun _ ↦ v0)).trans
          (Finset.sum_congr rfl fun m _ ↦ congrArg (C.toBundleConnection.atlas.g β α l m x * ·)
            (congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ v0)) (pullbackForm_opensInterL_eq _ _ x))))
    have hmul : ∑ l : Fin d, C.toBundleConnection.atlas.g β α l k x * C.coframe β l xβ (fun _ ↦ v0) = C.coframe α k xα (fun _ ↦ v0) := by
      simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← mul_assoc, ← Finset.sum_mul]
      have ho : ∀ m, (∑ l, C.toBundleConnection.atlas.g β α l k x * C.toBundleConnection.atlas.g β α l m x) = if k = m then 1 else 0 := fun m ↦ by
        simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (C.toBundleConnection.atlas.g_orth β α x).1 k) m
      simp [ho]
    rw [← hmul]; simp [show ∀ l, C.coframe β l xβ (fun _ ↦ v0) = if l = j then 1 else 0 from fun l ↦ C.coframe_dualFrame β xβ l j]
  exact hLHS_k.trans <| (show C.toBundleConnection.atlas.g β α j k x =
      ∑ l, C.toBundleConnection.atlas.g β α j l x * C.coframe α k xα (fun _ ↦ C.dualFrame α xα l) by simp [C.coframe_dualFrame]).trans
    (oneForm_sum_smul' Finset.univ (C.coframe α k xα) (fun l ↦ C.toBundleConnection.atlas.g β α j l x) (fun l ↦ C.dualFrame α xα l)).symm

/-- Evaluating any smooth 1-form `η` on `U_α ∩ V` against the dual frame `C.dualFrame α _ j`
produces a smooth (`C^∞`) scalar function. -/
lemma contMDiff_eval_oneForm_dualFrame (C : SmoothOrthogonalConnection d M)
    (α : C.toBundleConnection.atlas.ι) (V : Opens M) (η : DiffForm (𝓡 d) ↥V 1) (j : Fin d) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun x : ↥(C.toBundleConnection.atlas.U α ⊓ V) ↦
      η ⟨x.1, x.2.2⟩ (fun _ ↦ C.dualFrame α ⟨x.1, x.2.1⟩ j)) := by
  let U := C.toBundleConnection.atlas.U α
  let θ₁ : Fin d → DiffForm (𝓡 d) ↥(U ⊓ V) 1 := fun a ↦
    pullbackForm (opensInterL U V) (contMDiff_opensInterL U V) (C.coframe α a)
  let η' : DiffForm (𝓡 d) ↥(U ⊓ V) 1 := pullbackForm (opensInterR U V) (contMDiff_opensInterR U V) η
  let c : ↥(U ⊓ V) → Fin d → ℝ := fun x l ↦ η ⟨x.1, x.2.2⟩ (fun _ ↦ C.dualFrame α ⟨x.1, x.2.1⟩ l)
  have hη_eq : ∀ (x : ↥(U ⊓ V)) (v : TangentSpace (𝓡 d) x.1),
      η' x (fun _ ↦ v) = ∑ l : Fin d, c x l * θ₁ l x (fun _ ↦ v) := fun x v ↦ by
    let xU : U := opensInterL U V x; let xV : V := opensInterR U V x; let w : EuclideanSpace ℝ (Fin d) := v
    have hpbR : η' x (fun _ ↦ w) = η xV (fun _ ↦ w) :=
      congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ w)) (pullbackForm_opensInterR_eq _ _ x)
    have hpbL : ∀ l, θ₁ l x (fun _ ↦ w) = C.coframe α l xU (fun _ ↦ w) := fun l ↦
      congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ w)) (pullbackForm_opensInterL_eq _ _ x)
    calc η' x (fun _ ↦ w) = η xV (fun _ ↦ w) := hpbR
      _ = η xV (fun _ ↦ ∑ l, C.coframe α l xU (fun _ ↦ w) • C.dualFrame α xU l) := by
          congr 1; funext _; exact tangent_eq_sum_dualFrame' C α xU w
      _ = ∑ l, C.coframe α l xU (fun _ ↦ w) * η xV (fun _ ↦ C.dualFrame α xU l) :=
          oneForm_sum_smul' Finset.univ (η xV) _ _
      _ = ∑ l, c x l * θ₁ l x (fun _ ↦ w) := Finset.sum_congr rfl fun l _ ↦ by rw [hpbL l]; exact mul_comm _ _
  intro x₀
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x₀; let y₀ := extChartAt (𝓡 d) x₀ x₀
  let T₁ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    Matrix.of fun a k ↦ (formInChart (𝓡 d) (θ₁ a) e y) (fun _ ↦ stdBasis d k)
  let r₂ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun y k ↦
    (formInChart (𝓡 d) η' e y) (fun _ ↦ stdBasis d k)
  have hy₀_nhds : (e.extend (𝓡 d)).target ∈ 𝓝 y₀ := by
    have ht : (e.extend (𝓡 d)).target = e.target := by ext z; simp
    rw [ht]; exact e.open_target.mem_nhds (mem_chart_target _ x₀)
  have hT₁_cd : ∀ a k, ContDiffAt ℝ ∞ (fun y ↦ T₁ y a k) y₀ := fun a k ↦
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (fun _ : Fin 1 ↦ stdBasis d k)).contDiff.contDiffAt.comp y₀
      (((θ₁ a).smooth_in_chart e (chart_mem_atlas _ x₀) y₀ (mem_extChartAt_target x₀)).contDiffAt hy₀_nhds)
  have hr₂_cd : ∀ k, ContDiffAt ℝ ∞ (fun y ↦ r₂ y k) y₀ := fun k ↦
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ℝ (fun _ : Fin 1 ↦ stdBasis d k)).contDiff.contDiffAt.comp y₀
      ((η'.smooth_in_chart e (chart_mem_atlas _ x₀) y₀ (mem_extChartAt_target x₀)).contDiffAt hy₀_nhds)
  have hdet0 : (T₁ y₀).det ≠ 0 := by
    have hsymm : (e.extend (𝓡 d)).symm y₀ = x₀ := (extChartAt (𝓡 d) x₀).left_inv (mem_extChartAt_source x₀)
    have hctd : ∀ v : EuclideanSpace ℝ (Fin d), chartTangentDeriv (𝓡 d) e y₀ v = v := fun v ↦ by
      have hev : (𝓡 d).extendCoordChange e (chartAt _ ((e.extend (𝓡 d)).symm y₀)) =ᶠ[𝓝 y₀] id := by
        rw [hsymm]; filter_upwards [e.open_target.mem_nhds (mem_chart_target _ x₀)] with y hy; exact e.right_inv hy
      change (fderivWithin ℝ ((𝓡 d).extendCoordChange e (chartAt _ ((e.extend (𝓡 d)).symm y₀))) (Set.range (𝓡 d)) y₀) v = v
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, hev.fderiv_eq, fderiv_id]; rfl
    let x₀U : U := opensInterL U V x₀; let vb : Fin d → EuclideanSpace ℝ (Fin d) := fun b ↦ C.dualFrame α x₀U b
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k b ↦ vb b k
    have hmul : T₁ y₀ * S = 1 := Matrix.ext fun a b ↦ by
      have hterm : ∀ k : Fin d, T₁ y₀ a k = C.coframe α a x₀U (fun _ ↦ stdBasis d k) := fun k ↦ by
        simp only [T₁, Matrix.of_apply, formInChart, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        have harg : (fun _ : Fin 1 ↦ chartTangentDeriv (𝓡 d) e y₀ (stdBasis d k)) = fun _ ↦ stdBasis d k := funext fun _ ↦ hctd _
        change θ₁ a ((e.extend (𝓡 d)).symm y₀) (fun _ ↦ chartTangentDeriv (𝓡 d) e y₀ (stdBasis d k)) = _
        rw [harg, hsymm]; exact congrArg (fun φ : EuclideanSpace ℝ (Fin d) [⋀^Fin 1]→L[ℝ] ℝ ↦ φ (fun _ ↦ stdBasis d k))
          (pullbackForm_opensInterL_eq _ _ x₀)
      have hdecomp : vb b = ∑ k : Fin d, (vb b k) • stdBasis d k := by ext m; simp [Finset.sum_apply, stdBasis_apply, Pi.single_apply]
      calc (T₁ y₀ * S) a b = ∑ k, vb b k * C.coframe α a x₀U (fun _ ↦ stdBasis d k) := by
            simp only [Matrix.mul_apply, S, Matrix.of_apply, hterm]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = C.coframe α a x₀U (fun _ ↦ ∑ k, vb b k • stdBasis d k) :=
            (oneForm_sum_smul' Finset.univ (C.coframe α a x₀U) (fun k ↦ vb b k) (stdBasis d)).symm
        _ = C.coframe α a x₀U (fun _ ↦ vb b) := by congr 1; funext _; exact hdecomp.symm
        _ = (1 : Matrix (Fin d) (Fin d) ℝ) a b := by simpa [Matrix.one_apply] using C.coframe_dualFrame α x₀U a b
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  have hdet_of : ∀ (F : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
      (∀ p q, ContDiffAt ℝ ∞ (fun y ↦ F y p q) y₀) → ContDiffAt ℝ ∞ (fun y ↦ (F y).det) y₀ := fun F hF ↦ by
    have hprod : ∀ (s : Finset (Fin d)) (f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i ∈ s, ContDiffAt ℝ ∞ (f i) y₀) → ContDiffAt ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) y₀ := fun s f hf ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using contDiffAt_const
      | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    rw [show (fun y ↦ (F y).det) = fun y ↦ ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, F y (σ i) i from
      funext fun y ↦ Matrix.det_apply' (F y)]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul (hprod _ _ fun i _ ↦ hF (σ i) i)
  have hdet_cd : ContDiffAt ℝ ∞ (fun y ↦ (T₁ y).det) y₀ := hdet_of T₁ hT₁_cd
  have hadj_cd : ∀ a b, ContDiffAt ℝ ∞ (fun y ↦ (T₁ y).adjugate a b) y₀ := fun a b ↦ by
    rw [show (fun y ↦ (T₁ y).adjugate a b) = fun y ↦ ((T₁ y).updateRow b (Pi.single a 1)).det from funext fun y ↦ Matrix.adjugate_apply (T₁ y) a b]
    exact hdet_of _ fun p q ↦ by
      by_cases hp : p = b
      · subst hp; simpa [Matrix.updateRow_self] using contDiffAt_const
      · simpa [Matrix.updateRow_ne hp] using hT₁_cd p q
  have hrat_cd : ContDiffAt ℝ ∞ (fun y ↦ ((T₁ y).det)⁻¹ * ∑ l : Fin d, r₂ y l * (T₁ y).adjugate l j) y₀ :=
    (hdet_cd.inv hdet0).mul (ContDiffAt.sum fun l _ ↦ (hr₂_cd l).mul (hadj_cd l j))
  have hev : (fun y ↦ c ((e.extend (𝓡 d)).symm y) j) =ᶠ[𝓝 y₀]
      (fun y ↦ ((T₁ y).det)⁻¹ * ∑ l : Fin d, r₂ y l * (T₁ y).adjugate l j) := by
    filter_upwards [hdet_cd.continuousAt.eventually_ne hdet0] with y hy
    have hr₂_mul : ∀ l, r₂ y l = ∑ m : Fin d, c ((e.extend (𝓡 d)).symm y) m * T₁ y m l := fun l ↦
      hη_eq ((e.extend (𝓡 d)).symm y) (chartTangentDeriv (𝓡 d) e y (stdBasis d l))
    have hsum : ∑ l : Fin d, r₂ y l * (T₁ y).adjugate l j = (T₁ y).det * c ((e.extend (𝓡 d)).symm y) j := by
      simp_rw [hr₂_mul, Finset.sum_mul]; rw [Finset.sum_comm]
      have hm : ∀ m, ∑ l : Fin d, c ((e.extend (𝓡 d)).symm y) m * T₁ y m l * (T₁ y).adjugate l j =
          c ((e.extend (𝓡 d)).symm y) m * ((T₁ y * (T₁ y).adjugate) m j) := fun m ↦ by
        simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hm, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [hsum, inv_mul_cancel_left₀ hy]
  have hcd_chart : ContDiffAt ℝ ∞ (fun y ↦ c ((e.extend (𝓡 d)).symm y) j) y₀ := hrat_cd.congr_of_eventuallyEq hev
  rw [contMDiffAt_iff]
  refine ⟨?_, by rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]; exact hcd_chart⟩
  have hcont_y : ContinuousAt (fun y ↦ c ((e.extend (𝓡 d)).symm y) j) ((e.extend (𝓡 d)) x₀) := hcd_chart.continuousAt
  have hcont_x : ContinuousAt ((fun y ↦ c ((e.extend (𝓡 d)).symm y) j) ∘ (e.extend (𝓡 d))) x₀ :=
    hcont_y.comp (e.continuousAt_extend (I := 𝓡 d) (mem_chart_source _ x₀))
  refine hcont_x.congr (Filter.eventually_of_mem (e.open_source.mem_nhds (mem_chart_source _ x₀)) fun x hx ↦ ?_)
  simp only [Function.comp_def, (e.extend (𝓡 d)).left_inv (by rwa [e.extend_source])]; rfl

end DualFrameSmoothness

end SymmetryPhysics.Topology.GeometricBordism
