/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.MatrixDiffForms

/-!
# Smooth Orthogonal Bundle Connections, Curvature, and Second Bianchi Identity

This file defines smooth orthogonal vector bundle atlases and connections on smooth manifolds
(with or without boundary), together with curvature, gauge covariance, the second Bianchi
identity, functorial operations, and the tangent-bundle specialization:

- `SmoothOrthogonalBundleAtlas I M r`: open trivializing cover with smooth orthogonal transition
  matrices `g_{βα} : U_α ∩ U_β → O(r)` satisfying `g_{αα} = I` and `g_{γβ} g_{βα} = g_{γα}`.
- `SmoothOrthogonalBundleConnection I M r`: local `𝔰𝔬(r)`-valued connection 1-forms `A_α`
  satisfying `A_β = g_{βα} A_α g_{βα}ᵀ - (dg_{βα}) g_{βα}ᵀ` on overlaps.
- `localCurvature`: `Ω_α = dA_α + A_α ∧ A_α`, skew-symmetry (`localCurvature_skew`), gauge
  covariance (`localCurvature_gauge_cov`: `Ω_β = g_{βα} Ω_α g_{βα}ᵀ`), and the second Bianchi
  identity (`second_bianchi_identity`: `dΩ_α + A_α ∧ Ω_α - Ω_α ∧ A_α = 0`).
- `flatTrivialConnection`, `pullbackConnection`, `directSumConnection` (Whitney direct sum).
- `SmoothOrthogonalConnection d M`: tangent-bundle specialization pairing a rank-`d` orthogonal
  connection with a smooth pointwise-bijective local orthonormal coframe `θ_α` of `T^* M`
  satisfying `θ_β = g_{βα} θ_α`, with dual frame `dualFrame` and Euclidean witness.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Orthogonal Bundle Atlases, Connections, Curvature, and Second Bianchi Identity -/

section BundleConnections

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A smooth rank-`r` real vector bundle atlas with orthogonal transition functions
`g_{βα} : U_α ∩ U_β → O(r)` satisfying the cocycle condition. -/
structure SmoothOrthogonalBundleAtlas (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (r : ℕ) where
  ι : Type
  U : ι → Opens M
  covers : ∀ x : M, ∃ α, x ∈ U α
  g : ∀ β α : ι, MatSmoothFun I ↥(U α ⊓ U β) r
  g_orth : ∀ β α, matIsOrthogonal (g β α)
  g_self : ∀ α (x : ↥(U α ⊓ U α)), matEval (g α α) x = 1
  g_cocycle : ∀ γ β α (x : M) (hα : x ∈ U α) (hβ : x ∈ U β) (hγ : x ∈ U γ),
    matEval (g γ β) ⟨x, hβ, hγ⟩ * matEval (g β α) ⟨x, hα, hβ⟩ = matEval (g γ α) ⟨x, hα, hγ⟩

/-- A smooth orthogonal connection on a rank-`r` real vector bundle over `M`: local `𝔰𝔬(r)`-valued
connection 1-forms `A_α` satisfying `A_β = g_{βα} A_α g_{βα}ᵀ - (dg_{βα}) g_{βα}ᵀ`. -/
structure SmoothOrthogonalBundleConnection (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (r : ℕ) where
  atlas : SmoothOrthogonalBundleAtlas I M r
  conn : ∀ α : atlas.ι, MatDiffForm I ↥(atlas.U α) r 1
  conn_skew : ∀ α, matIsSkew (conn α)
  gauge_law : ∀ β α,
    matPullback (opensInterR (atlas.U α) (atlas.U β)) (contMDiff_opensInterR _ _) (conn β) =
      matSmulRight
        (matSmulLeft (atlas.g β α)
          (matPullback (opensInterL (atlas.U α) (atlas.U β)) (contMDiff_opensInterL _ _) (conn α)))
        (matTranspose (atlas.g β α)) -
      matSmulRight (matDeriv (atlas.g β α)) (matTranspose (atlas.g β α))

/-- Curvature 2-form `Ω = dA + A ∧ A` of any local `r × r` matrix-valued connection 1-form `A`. -/
def matCurvature {r : ℕ} (A : MatDiffForm I M r 1) : MatDiffForm I M r 2 :=
  matExtDeriv A + matWedge A A

/-- Local curvature 2-form `Ω_α = dA_α + A_α ∧ A_α` on `U_α`. -/
def localCurvature {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) (α : C.atlas.ι) :
    MatDiffForm I ↥(C.atlas.U α) r 2 :=
  matCurvature (C.conn α)

/-- Local curvature is skew-symmetric (`𝔰𝔬(r)`-valued): `Ω_αᵀ = -Ω_α`. -/
theorem localCurvature_skew {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) (α : C.atlas.ι) :
    matIsSkew (localCurvature C α) := by
  intro i j
  simp only [localCurvature, matCurvature, Matrix.add_apply, matExtDeriv, matWedge, neg_add]
  congr 1
  · rw [C.conn_skew α i j, show -(C.conn α i j) = (-1 : ℝ) • C.conn α i j by simp, extDeriv_smul]
    simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [C.conn_skew α l j, C.conn_skew α i l]
    have hneg : DiffForm.wedge (-C.conn α l j) (-C.conn α i l) =
        DiffForm.wedge (C.conn α l j) (C.conn α i l) := by
      rw [show -C.conn α l j = (-1 : ℝ) • C.conn α l j by simp,
        show -C.conn α i l = (-1 : ℝ) • C.conn α i l by simp,
        DiffForm.wedge_smul_left, DiffForm.wedge_smul_right, smul_smul]; norm_num
    rw [hneg]; ext x v
    have h1 := congrArg (fun η : DiffForm I _ 2 ↦ η x v)
      (DiffForm.wedge_comm (C.conn α i l) (C.conn α l j))
    simp only [mul_one, pow_one, neg_smul, one_smul, DiffForm.neg_apply,
      ContinuousAlternatingMap.neg_apply, DiffForm.castDegree_apply] at h1
    have hv : v ∘ finCongr (Nat.add_comm 1 1) = v := funext fun _ ↦ rfl
    rw [hv] at h1
    change DiffForm.wedge (C.conn α l j) (C.conn α i l) x v =
      -DiffForm.wedge (C.conn α i l) (C.conn α l j) x v
    linarith

/-- Gauge covariance of `matCurvature` under any smooth orthogonal gauge transformation `g`:
if `B = g A gᵀ - (dg) gᵀ`, then `matCurvature B = g (matCurvature A) gᵀ`. -/
theorem matCurvature_gauge_cov {r : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g)
    (A B : MatDiffForm I M r 1)
    (hB : B = matSmulRight (matSmulLeft g A) (matTranspose g) -
      matSmulRight (matDeriv g) (matTranspose g)) :
    matCurvature B = matSmulRight (matSmulLeft g (matCurvature A)) (matTranspose g) := by
  let X := matSmulRight (matSmulLeft g A) (matTranspose g)
  let Y := matSmulRight (matDeriv g) (matTranspose g)
  have hRHS : matSmulRight (matSmulLeft g (matCurvature A)) (matTranspose g) =
      matSmulRight (matSmulLeft g (matExtDeriv A)) (matTranspose g) +
      matSmulRight (matSmulLeft g (matWedge A A)) (matTranspose g) := by
    ext i j x v; simp [matCurvature, matSmulLeft, matSmulRight, diffForm_sum_apply, mul_add, Finset.sum_add_distrib]
  have hdgt : matDeriv (matTranspose g) = -matSmulLeft (matTranspose g) Y := by
    have h2 := congrArg (matSmulLeft (matTranspose g)) (eq_neg_of_add_eq_zero_right (matDeriv_orth_transpose g hg))
    rw [(matSmulLeft_orth_cancel g hg _).2] at h2
    rw [h2]; ext i j x v; simp [matSmulLeft, diffForm_sum_apply, Finset.sum_neg_distrib, Y]
  have hneg_r : ∀ (P Q : MatDiffForm I M r 1), matWedge P (-Q) = -matWedge P Q := fun P Q ↦ by
    rw [show -Q = 0 - Q by simp, matWedge_sub_right,
      show matWedge P (0 : MatDiffForm I M r 1) = 0 from Matrix.ext fun i j ↦ by simp [matWedge, DiffForm.wedge_zero_right],
      zero_sub]
  have hdX : matExtDeriv X = matWedge Y X +
      matSmulRight (matSmulLeft g (matExtDeriv A)) (matTranspose g) + matWedge X Y := by
    dsimp only [X]
    rw [matExtDeriv_matSmulRight, matExtDeriv_matSmulLeft,
      show matCastDegree (by omega : 1 + 1 = 1 + 1) (matWedge (matDeriv g) A) = matWedge (matDeriv g) A from
        Matrix.ext fun i j ↦ DiffForm.castDegree_rfl _,
      show matSmulRight (matWedge (matDeriv g) A + matSmulLeft g (matExtDeriv A)) (matTranspose g) =
        matSmulRight (matWedge (matDeriv g) A) (matTranspose g) +
        matSmulRight (matSmulLeft g (matExtDeriv A)) (matTranspose g) from by
        ext i j x v; simp [matSmulRight, diffForm_sum_apply, Finset.sum_add_distrib],
      show (-1 : ℝ) ^ (1 : ℕ) = -1 by norm_num, hdgt, hneg_r]
    have h1 : matSmulRight (matWedge (matDeriv g) A) (matTranspose g) = matWedge Y X := by
      rw [← matWedge_smulRight, ← matWedge_smulLeft_smulRight g hg (matDeriv g) (matSmulRight A (matTranspose g)),
        matSmulLeft_matSmulRight]
    have h2 : (-1 : ℝ) • (-matWedge (matSmulLeft g A) (matSmulLeft (matTranspose g) Y)) = matWedge X Y := by
      rw [show (-1 : ℝ) • (-matWedge (matSmulLeft g A) (matSmulLeft (matTranspose g) Y)) =
        matWedge (matSmulLeft g A) (matSmulLeft (matTranspose g) Y) by simp,
        show matWedge X Y = matWedge (matSmulRight (matSmulLeft g A) (matTranspose g))
          (matSmulLeft g (matSmulLeft (matTranspose g) Y)) by rw [(matSmulLeft_orth_cancel g hg Y).1],
        matWedge_smulLeft_smulRight g hg]
    rw [h1, h2]
  have hdY : matExtDeriv Y = matWedge Y Y := by
    dsimp only [Y]
    rw [matExtDeriv_matSmulRight, show matExtDeriv (matDeriv g) = 0 from matExtDeriv_matExtDeriv _,
      show matSmulRight (0 : MatDiffForm I M r 2) (matTranspose g) = 0 from
        Matrix.ext fun i j ↦ by ext x v; simp [matSmulRight, diffForm_sum_apply], zero_add,
      show (-1 : ℝ) ^ (1 : ℕ) = -1 by norm_num, hdgt, hneg_r,
      show (-1 : ℝ) • (-matWedge (matDeriv g) (matSmulLeft (matTranspose g) Y)) =
        matWedge (matDeriv g) (matSmulLeft (matTranspose g) Y) by simp,
      show matWedge Y Y = matWedge (matSmulRight (matDeriv g) (matTranspose g))
        (matSmulLeft g (matSmulLeft (matTranspose g) Y)) by rw [(matSmulLeft_orth_cancel g hg Y).1],
      matWedge_smulLeft_smulRight g hg]
  have hXX : matWedge X X = matSmulRight (matSmulLeft g (matWedge A A)) (matTranspose g) := by
    dsimp only [X]
    rw [show matWedge (matSmulRight (matSmulLeft g A) (matTranspose g))
        (matSmulRight (matSmulLeft g A) (matTranspose g)) =
        matWedge (matSmulRight (matSmulLeft g A) (matTranspose g))
          (matSmulLeft g (matSmulRight A (matTranspose g))) by rw [matSmulLeft_matSmulRight],
      matWedge_smulLeft_smulRight g hg, matWedge_smulLeft, matWedge_smulRight, matSmulLeft_matSmulRight]
  change matExtDeriv B + matWedge B B = _
  rw [hRHS, hB, matExtDeriv_sub, hdX, hdY, matWedge_sub_left, matWedge_sub_right, matWedge_sub_right, hXX]
  abel

/-- **Gauge covariance of curvature:** `Ω_β = g_{βα} Ω_α g_{βα}ᵀ` on `U_α ∩ U_β`. -/
theorem localCurvature_gauge_cov {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r)
    (β α : C.atlas.ι) :
    matPullback (opensInterR (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterR _ _)
        (localCurvature C β) =
      matSmulRight
        (matSmulLeft (C.atlas.g β α)
          (matPullback (opensInterL (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterL _ _)
            (localCurvature C α)))
        (matTranspose (C.atlas.g β α)) := by
  have hpb : ∀ {U V : Opens M} (f : U → V) (hf : ContMDiff I I ∞ f) (A : MatDiffForm I V r 1),
      matPullback f hf (matCurvature A) = matCurvature (matPullback f hf A) := fun f hf A ↦ by
    rw [matCurvature, matCurvature, ← matPullback_matExtDeriv, ← matPullback_matWedge]
    exact Matrix.ext fun i j ↦ pullbackForm_add f hf _ _
  simp only [localCurvature, hpb]
  exact matCurvature_gauge_cov (C.atlas.g β α) (C.atlas.g_orth β α) _ _ (C.gauge_law β α)

/-- Second Bianchi identity for any local matrix-valued connection 1-form `A`:
`d(Ω) + A ∧ Ω - Ω ∧ A = 0` where `Ω = dA + A ∧ A`. -/
theorem matCurvature_bianchi {r : ℕ} (A : MatDiffForm I M r 1) :
    matExtDeriv (matCurvature A) + matWedge A (matCurvature A) - matWedge (matCurvature A) A = 0 := by
  have hdΩ : matExtDeriv (matCurvature A) = matWedge (matExtDeriv A) A - matWedge A (matExtDeriv A) := by
    dsimp only [matCurvature]
    rw [matExtDeriv_add, matExtDeriv_matExtDeriv, zero_add, matExtDeriv_matWedge,
      show matCastDegree (by omega : 1 + 1 + 1 = 1 + 1 + 1) (matWedge (matExtDeriv A) A) =
        matWedge (matExtDeriv A) A from Matrix.ext fun i j ↦ DiffForm.castDegree_rfl _,
      show (-1 : ℝ) ^ (1 : ℕ) = -1 by norm_num]
    exact Matrix.ext fun i j ↦ by simp [sub_eq_add_neg]
  have hassoc : matWedge (matWedge A A) A = matWedge A (matWedge A A) := by
    have h := matWedge_assoc A A A
    rwa [show matCastDegree (Nat.add_assoc 1 1 1) (matWedge (matWedge A A) A) =
      matWedge (matWedge A A) A from Matrix.ext fun i j ↦ DiffForm.castDegree_rfl _] at h
  rw [hdΩ, matCurvature, matWedge_add_right, matWedge_add_left, hassoc]; abel

/-- **Second Bianchi Identity:** `dΩ_α + A_α ∧ Ω_α - Ω_α ∧ A_α = 0`. -/
theorem second_bianchi_identity {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) (α : C.atlas.ι) :
    matExtDeriv (localCurvature C α) +
      matWedge (C.conn α) (localCurvature C α) -
      matWedge (localCurvature C α) (C.conn α) = 0 :=
  matCurvature_bianchi (C.conn α)

end BundleConnections

/-! ### 2. Trivial, Pullback, and Whitney Direct Sum Connections -/

section Constructions

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Trivial rank-`r` orthogonal bundle atlas on `M`. -/
def trivialBundleAtlas (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (r : ℕ) : SmoothOrthogonalBundleAtlas I M r where
  ι := PUnit
  U _ := ⊤
  covers _ := ⟨PUnit.unit, trivial⟩
  g _ _ i j := ⟨fun _ ↦ if i = j then 1 else 0, contMDiff_const⟩
  g_orth _ _ x := by
    have h1 : matEval (fun i j : Fin r ↦ (⟨fun _ ↦ if i = j then 1 else 0, contMDiff_const⟩ :
        C^∞⟮I, ↥((⊤ : Opens M) ⊓ ⊤); 𝓘(ℝ), ℝ⟯)) x = 1 := Matrix.ext fun i j ↦ by simp [matEval, Matrix.one_apply]
    rw [h1, Matrix.transpose_one, mul_one]; exact ⟨rfl, rfl⟩
  g_self _ _ := Matrix.ext fun i j ↦ by simp [matEval, Matrix.one_apply]
  g_cocycle _ _ _ x _ _ _ := by
    have h1 : matEval (fun i j : Fin r ↦ (⟨fun _ ↦ if i = j then 1 else 0, contMDiff_const⟩ :
        C^∞⟮I, ↥((⊤ : Opens M) ⊓ ⊤); 𝓘(ℝ), ℝ⟯)) ⟨x, trivial, trivial⟩ = 1 :=
      Matrix.ext fun i j ↦ by simp [matEval, Matrix.one_apply]
    simp [h1]

/-- Flat trivial connection (`A = 0`, `Ω = 0`) on the trivial rank-`r` bundle over `M`. -/
def flatTrivialConnection (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (r : ℕ) : SmoothOrthogonalBundleConnection I M r where
  atlas := trivialBundleAtlas I M r
  conn _ := 0
  conn_skew _ _ _ := by simp
  gauge_law β α := Matrix.ext fun i j ↦ by
    have hd0 : ∀ a b, matDeriv ((trivialBundleAtlas I M r).g β α) a b = 0 := fun a b ↦
      extDeriv_ofSmoothFun_const _
    ext x v
    simp [matPullback, matSmulLeft, matSmulRight, hd0, pullbackForm_zero, diffForm_sum_apply]

/-- Smooth pullback of a bundle atlas along a `C^∞` map `f : M → N`. -/
def pullbackBundleAtlas {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (B : SmoothOrthogonalBundleAtlas J N r) : SmoothOrthogonalBundleAtlas I M r where
  ι := B.ι
  U α := ⟨f ⁻¹' (B.U α : Set N), (B.U α).isOpen.preimage hf.continuous⟩
  covers x := B.covers (f x)
  g β α := matPullbackFun (fun x : ↥(⟨f ⁻¹' (B.U α), _⟩ ⊓ ⟨f ⁻¹' (B.U β), _⟩ : Opens M) ↦
      (⟨f x.1, x.2.1, x.2.2⟩ : ↥(B.U α ⊓ B.U β)))
    ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))) (B.g β α)
  g_orth β α x := B.g_orth β α ⟨f x.1, x.2.1, x.2.2⟩
  g_self α x := B.g_self α ⟨f x.1, x.2.1, x.2.2⟩
  g_cocycle γ β α x hα hβ hγ := B.g_cocycle γ β α (f x) hα hβ hγ

private lemma gauge_law_pullback {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : MatSmoothFun J N r) (A B : MatDiffForm J N r 1)
    (hlaw : B = matSmulRight (matSmulLeft g A) (matTranspose g) - matSmulRight (matDeriv g) (matTranspose g)) :
    matPullback f hf B =
      matSmulRight (matSmulLeft (matPullbackFun f hf g) (matPullback f hf A))
        (matTranspose (matPullbackFun f hf g)) -
      matSmulRight (matDeriv (matPullbackFun f hf g)) (matTranspose (matPullbackFun f hf g)) := by
  rw [hlaw]
  have hsub : matPullback f hf (matSmulRight (matSmulLeft g A) (matTranspose g) -
      matSmulRight (matDeriv g) (matTranspose g)) =
      matPullback f hf (matSmulRight (matSmulLeft g A) (matTranspose g)) -
      matPullback f hf (matSmulRight (matDeriv g) (matTranspose g)) := Matrix.ext fun i j ↦ by ext x v; rfl
  rw [hsub, matPullback_matSmulRight, matPullback_matSmulLeft, matPullback_matSmulRight, matPullback_matDeriv]; rfl

/-- Smooth pullback of an orthogonal bundle connection along a `C^∞` map `f : M → N`. -/
def pullbackConnection {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (C : SmoothOrthogonalBundleConnection J N r) : SmoothOrthogonalBundleConnection I M r where
  atlas := pullbackBundleAtlas f hf C.atlas
  conn α := matPullback (fun x : ↥((pullbackBundleAtlas f hf C.atlas).U α) ↦ (⟨f x.1, x.2⟩ : C.atlas.U α))
    ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))) (C.conn α)
  conn_skew α i j := by
    ext x v; simp only [matPullback, pullbackForm_apply, DiffForm.neg_apply, ContinuousAlternatingMap.neg_apply]
    simpa [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrArg (fun η : DiffForm J ↥(C.atlas.U α) 1 ↦ η ⟨f x.1, x.2⟩
        (fun a ↦ mfderiv I J (fun z : ↥((pullbackBundleAtlas f hf C.atlas).U α) ↦ (⟨f z.1, z.2⟩ : C.atlas.U α)) x (v a)))
        (C.conn_skew α i j)
  gauge_law β α := by
    let f_ab : ↥((pullbackBundleAtlas f hf C.atlas).U α ⊓ (pullbackBundleAtlas f hf C.atlas).U β) →
        ↥(C.atlas.U α ⊓ C.atlas.U β) := fun x ↦ ⟨f x.1, x.2.1, x.2.2⟩
    have hf_ab : ContMDiff I J ∞ f_ab := (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
    have hL : matPullback (opensInterR _ _) (contMDiff_opensInterR _ _)
        (matPullback (fun x : ↥((pullbackBundleAtlas f hf C.atlas).U β) ↦ (⟨f x.1, x.2⟩ : C.atlas.U β))
          ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))) (C.conn β)) =
        matPullback f_ab hf_ab (matPullback (opensInterR (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterR _ _) (C.conn β)) :=
      Matrix.ext fun i j ↦ by simp only [matPullback, ← pullbackForm_comp]; rfl
    have hR : matPullback (opensInterL _ _) (contMDiff_opensInterL _ _)
        (matPullback (fun x : ↥((pullbackBundleAtlas f hf C.atlas).U α) ↦ (⟨f x.1, x.2⟩ : C.atlas.U α))
          ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))) (C.conn α)) =
        matPullback f_ab hf_ab (matPullback (opensInterL (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterL _ _) (C.conn α)) :=
      Matrix.ext fun i j ↦ by simp only [matPullback, ← pullbackForm_comp]; rfl
    rw [hL, hR]; exact gauge_law_pullback f_ab hf_ab (C.atlas.g β α) _ _ (C.gauge_law β α)

lemma localCurvature_pullbackConnection {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (C : SmoothOrthogonalBundleConnection J N r) (α : (pullbackConnection f hf C).atlas.ι) :
    localCurvature (pullbackConnection f hf C) α =
      matPullback (fun x : ↥((pullbackBundleAtlas f hf C.atlas).U α) ↦ (⟨f x.1, x.2⟩ : C.atlas.U α))
        ((ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _)))
        (localCurvature C α) := by
  dsimp only [localCurvature, matCurvature, pullbackConnection]
  rw [← matPullback_matExtDeriv, ← matPullback_matWedge]
  exact Matrix.ext fun i j ↦ (pullbackForm_add _ _ _ _).symm

/-- Whitney direct sum of two smooth orthogonal bundle atlases. -/
def directSumBundleAtlas {r₁ r₂ : ℕ} (B₁ : SmoothOrthogonalBundleAtlas I M r₁)
    (B₂ : SmoothOrthogonalBundleAtlas I M r₂) : SmoothOrthogonalBundleAtlas I M (r₁ + r₂) where
  ι := B₁.ι × B₂.ι
  U p := B₁.U p.1 ⊓ B₂.U p.2
  covers x := let ⟨α, hα⟩ := B₁.covers x; let ⟨β, hβ⟩ := B₂.covers x; ⟨(α, β), hα, hβ⟩
  g p q := matBlockDiagFun
    (matPullbackFun (fun x : ↥((B₁.U q.1 ⊓ B₂.U q.2) ⊓ (B₁.U p.1 ⊓ B₂.U p.2)) ↦
        (⟨x.1, x.2.1.1, x.2.2.1⟩ : ↥(B₁.U q.1 ⊓ B₁.U p.1)))
      ((ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)) (B₁.g p.1 q.1))
    (matPullbackFun (fun x : ↥((B₁.U q.1 ⊓ B₂.U q.2) ⊓ (B₁.U p.1 ⊓ B₂.U p.2)) ↦
        (⟨x.1, x.2.1.2, x.2.2.2⟩ : ↥(B₂.U q.2 ⊓ B₂.U p.2)))
      ((ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)) (B₂.g p.2 q.2))
  g_orth p q x := by
    constructor <;> (
      ext i j
      simp only [matEval, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type, matBlockDiagFun, Equiv.symm_apply_apply]
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hij : (i = j) ↔ (i₁ = j₁) := by rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
        simp only [hij]
        first
          | simpa [matEval, Matrix.mul_apply, Matrix.one_apply, matPullbackFun] using
              congrFun (congrFun (B₁.g_orth p.1 q.1 ⟨x.1, x.2.1.1, x.2.2.1⟩).1 i₁) j₁
          | simpa [matEval, Matrix.mul_apply, Matrix.one_apply, matPullbackFun] using
              congrFun (congrFun (B₁.g_orth p.1 q.1 ⟨x.1, x.2.1.1, x.2.2.1⟩).2 i₁) j₁
      · have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
        simp [hne]
      · have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
        simp [hne]
      · have hij : (i = j) ↔ (i₂ = j₂) := by rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
        simp only [hij]
        first
          | simpa [matEval, Matrix.mul_apply, Matrix.one_apply, matPullbackFun] using
              congrFun (congrFun (B₂.g_orth p.2 q.2 ⟨x.1, x.2.1.2, x.2.2.2⟩).1 i₂) j₂
          | simpa [matEval, Matrix.mul_apply, Matrix.one_apply, matPullbackFun] using
              congrFun (congrFun (B₂.g_orth p.2 q.2 ⟨x.1, x.2.1.2, x.2.2.2⟩).2 i₂) j₂)
  g_self p x := Matrix.ext fun i j ↦ by
    simp only [matEval, Matrix.of_apply, Matrix.one_apply, matBlockDiagFun]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · have hij : (i = j) ↔ (i₁ = j₁) := by rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
      simpa [matEval, Matrix.one_apply, matPullbackFun, hij] using
        congrFun (congrFun (B₁.g_self p.1 ⟨x.1, x.2.1.1, x.2.2.1⟩) i₁) j₁
    · have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
      simp [hne]
    · have hne : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
      simp [hne]
    · have hij : (i = j) ↔ (i₂ = j₂) := by rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj]; simp
      simpa [matEval, Matrix.one_apply, matPullbackFun, hij] using
        congrFun (congrFun (B₂.g_self p.2 ⟨x.1, x.2.1.2, x.2.2.2⟩) i₂) j₂
  g_cocycle p q s x hs hq hp := Matrix.ext fun i j ↦ by
    simp only [matEval, Matrix.mul_apply, Matrix.of_apply, ← finSumFinEquiv.sum_comp,
      Fintype.sum_sum_type, matBlockDiagFun, Equiv.symm_apply_apply]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
    · simpa [matEval, Matrix.mul_apply, matPullbackFun] using
        congrFun (congrFun (B₁.g_cocycle p.1 q.1 s.1 x hs.1 hq.1 hp.1) i₁) j₁
    · simp
    · simp
    · simpa [matEval, Matrix.mul_apply, matPullbackFun] using
        congrFun (congrFun (B₂.g_cocycle p.2 q.2 s.2 x hs.2 hq.2 hp.2) i₂) j₂

private lemma matBlockDiagForm_add {r₁ r₂ k : ℕ} (A₁ B₁ : MatDiffForm I M r₁ k) (A₂ B₂ : MatDiffForm I M r₂ k) :
    matBlockDiagForm A₁ A₂ + matBlockDiagForm B₁ B₂ = matBlockDiagForm (A₁ + B₁) (A₂ + B₂) := Matrix.ext fun i j ↦ by
  dsimp only [Matrix.add_apply, matBlockDiagForm]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
private lemma matBlockDiagForm_sub {r₁ r₂ k : ℕ} (A₁ B₁ : MatDiffForm I M r₁ k) (A₂ B₂ : MatDiffForm I M r₂ k) :
    matBlockDiagForm A₁ A₂ - matBlockDiagForm B₁ B₂ = matBlockDiagForm (A₁ - B₁) (A₂ - B₂) := Matrix.ext fun i j ↦ by
  dsimp only [Matrix.sub_apply, matBlockDiagForm]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp
private lemma matExtDeriv_matBlockDiagForm {r₁ r₂ k : ℕ} (A₁ : MatDiffForm I M r₁ k) (A₂ : MatDiffForm I M r₂ k) :
    matExtDeriv (matBlockDiagForm A₁ A₂) = matBlockDiagForm (matExtDeriv A₁) (matExtDeriv A₂) := Matrix.ext fun i j ↦ by
  dsimp only [matExtDeriv, matBlockDiagForm]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [extDeriv_zero]
private lemma matWedge_matBlockDiagForm {r₁ r₂ p q : ℕ} (A₁ : MatDiffForm I M r₁ p) (A₂ : MatDiffForm I M r₂ p)
    (B₁ : MatDiffForm I M r₁ q) (B₂ : MatDiffForm I M r₂ q) :
    matWedge (matBlockDiagForm A₁ A₂) (matBlockDiagForm B₁ B₂) = matBlockDiagForm (matWedge A₁ B₁) (matWedge A₂ B₂) := Matrix.ext fun i j ↦ by
  dsimp only [matWedge, matBlockDiagForm]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [DiffForm.wedge_zero_left, DiffForm.wedge_zero_right]
private lemma matSmulLeft_matBlockDiag {r₁ r₂ k : ℕ} (g₁ : MatSmoothFun I M r₁) (g₂ : MatSmoothFun I M r₂)
    (A₁ : MatDiffForm I M r₁ k) (A₂ : MatDiffForm I M r₂ k) :
    matSmulLeft (matBlockDiagFun g₁ g₂) (matBlockDiagForm A₁ A₂) = matBlockDiagForm (matSmulLeft g₁ A₁) (matSmulLeft g₂ A₂) := Matrix.ext fun i j ↦ by
  have h0 : ∀ η : DiffForm I M k, DiffForm.smulFun ⟨fun _ ↦ (0 : ℝ), contMDiff_const⟩ η = 0 := fun η ↦ by ext x v; change (0 : ℝ) * η x v = 0; ring
  have h1 : ∀ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, DiffForm.smulFun f (0 : DiffForm I M k) = 0 := fun f ↦ by ext x v; simp
  dsimp only [matSmulLeft, matBlockDiagFun, matBlockDiagForm]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [h0, h1]
private lemma matSmulRight_matBlockDiag {r₁ r₂ k : ℕ} (A₁ : MatDiffForm I M r₁ k) (A₂ : MatDiffForm I M r₂ k)
    (g₁ : MatSmoothFun I M r₁) (g₂ : MatSmoothFun I M r₂) :
    matSmulRight (matBlockDiagForm A₁ A₂) (matBlockDiagFun g₁ g₂) = matBlockDiagForm (matSmulRight A₁ g₁) (matSmulRight A₂ g₂) := Matrix.ext fun i j ↦ by
  have h0 : ∀ η : DiffForm I M k, DiffForm.smulFun ⟨fun _ ↦ (0 : ℝ), contMDiff_const⟩ η = 0 := fun η ↦ by ext x v; change (0 : ℝ) * η x v = 0; ring
  have h1 : ∀ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯, DiffForm.smulFun f (0 : DiffForm I M k) = 0 := fun f ↦ by ext x v; simp
  dsimp only [matSmulRight, matBlockDiagFun, matBlockDiagForm]; rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp only [Equiv.symm_apply_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [h0, h1]
private lemma matTranspose_matBlockDiagFun {r₁ r₂ : ℕ} (g₁ : MatSmoothFun I M r₁) (g₂ : MatSmoothFun I M r₂) :
    matTranspose (matBlockDiagFun g₁ g₂) = matBlockDiagFun (matTranspose g₁) (matTranspose g₂) := Matrix.ext fun i j ↦ by
  dsimp only [matTranspose, matBlockDiagFun]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> rfl
private lemma matDeriv_matBlockDiagFun {r₁ r₂ : ℕ} (g₁ : MatSmoothFun I M r₁) (g₂ : MatSmoothFun I M r₂) :
    matDeriv (matBlockDiagFun g₁ g₂) = matBlockDiagForm (matDeriv g₁) (matDeriv g₂) := Matrix.ext fun i j ↦ by
  dsimp only [matDeriv, matBlockDiagFun, matBlockDiagForm]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [extDeriv_ofSmoothFun_const]
private lemma matPullback_matBlockDiagForm {r₁ r₂ k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (A₁ : MatDiffForm J N r₁ k) (A₂ : MatDiffForm J N r₂ k) :
    matPullback f hf (matBlockDiagForm A₁ A₂) = matBlockDiagForm (matPullback f hf A₁) (matPullback f hf A₂) := Matrix.ext fun i j ↦ by
  dsimp only [matPullback, matBlockDiagForm]; cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [pullbackForm_zero]

/-- Whitney direct sum `C₁ ⊕ C₂` of two smooth orthogonal bundle connections. -/
def directSumConnection {r₁ r₂ : ℕ} (C₁ : SmoothOrthogonalBundleConnection I M r₁)
    (C₂ : SmoothOrthogonalBundleConnection I M r₂) :
    SmoothOrthogonalBundleConnection I M (r₁ + r₂) where
  atlas := directSumBundleAtlas C₁.atlas C₂.atlas
  conn p := matBlockDiagForm
    (matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (C₁.conn p.1))
    (matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2))
  conn_skew p i j := by
    dsimp only [matBlockDiagForm]
    rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
    · ext x v; simp only [matPullback, DiffForm.neg_apply, ContinuousAlternatingMap.neg_apply]
      exact congrArg (fun η : DiffForm I ↥(C₁.atlas.U p.1) 1 ↦ η ⟨x.1, x.2.1⟩ _) (C₁.conn_skew p.1 i₁ j₁)
    · simp
    · simp
    · ext x v; simp only [matPullback, DiffForm.neg_apply, ContinuousAlternatingMap.neg_apply]
      exact congrArg (fun η : DiffForm I ↥(C₂.atlas.U p.2) 1 ↦ η ⟨x.1, x.2.2⟩ _) (C₂.conn_skew p.2 i₂ j₂)
  gauge_law p q := by
    let Uq := C₁.atlas.U q.1 ⊓ C₂.atlas.U q.2; let Up := C₁.atlas.U p.1 ⊓ C₂.atlas.U p.2
    let π₁ : ↥(Uq ⊓ Up) → ↥(C₁.atlas.U q.1 ⊓ C₁.atlas.U p.1) := fun x ↦ ⟨x.1, x.2.1.1, x.2.2.1⟩
    let π₂ : ↥(Uq ⊓ Up) → ↥(C₂.atlas.U q.2 ⊓ C₂.atlas.U p.2) := fun x ↦ ⟨x.1, x.2.1.2, x.2.2.2⟩
    have hπ₁ : ContMDiff I I ∞ π₁ := (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
    have hπ₂ : ContMDiff I I ∞ π₂ := (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
    have hgoal :
        matPullback (opensInterR Uq Up) (contMDiff_opensInterR _ _) (matBlockDiagForm
          (matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (C₁.conn p.1))
          (matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2))) =
        matSmulRight (matSmulLeft (matBlockDiagFun (matPullbackFun π₁ hπ₁ (C₁.atlas.g p.1 q.1))
            (matPullbackFun π₂ hπ₂ (C₂.atlas.g p.2 q.2)))
          (matPullback (opensInterL Uq Up) (contMDiff_opensInterL _ _) (matBlockDiagForm
            (matPullback (opensInterL (C₁.atlas.U q.1) (C₂.atlas.U q.2)) (contMDiff_opensInterL _ _) (C₁.conn q.1))
            (matPullback (opensInterR (C₁.atlas.U q.1) (C₂.atlas.U q.2)) (contMDiff_opensInterR _ _) (C₂.conn q.2)))))
          (matTranspose (matBlockDiagFun (matPullbackFun π₁ hπ₁ (C₁.atlas.g p.1 q.1))
            (matPullbackFun π₂ hπ₂ (C₂.atlas.g p.2 q.2)))) -
        matSmulRight (matDeriv (matBlockDiagFun (matPullbackFun π₁ hπ₁ (C₁.atlas.g p.1 q.1))
            (matPullbackFun π₂ hπ₂ (C₂.atlas.g p.2 q.2))))
          (matTranspose (matBlockDiagFun (matPullbackFun π₁ hπ₁ (C₁.atlas.g p.1 q.1))
            (matPullbackFun π₂ hπ₂ (C₂.atlas.g p.2 q.2)))) := by
      rw [matPullback_matBlockDiagForm, matPullback_matBlockDiagForm, matTranspose_matBlockDiagFun,
        matDeriv_matBlockDiagFun, matSmulLeft_matBlockDiag, matSmulRight_matBlockDiag,
        matSmulRight_matBlockDiag, matBlockDiagForm_sub]
      congr 1
      · have hL : matPullback (opensInterR Uq Up) (contMDiff_opensInterR _ _)
            (matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (C₁.conn p.1)) =
            matPullback π₁ hπ₁ (matPullback (opensInterR (C₁.atlas.U q.1) (C₁.atlas.U p.1)) (contMDiff_opensInterR _ _) (C₁.conn p.1)) :=
          Matrix.ext fun i j ↦ by dsimp only [matPullback]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
        have hR : matPullback (opensInterL Uq Up) (contMDiff_opensInterL _ _)
            (matPullback (opensInterL (C₁.atlas.U q.1) (C₂.atlas.U q.2)) (contMDiff_opensInterL _ _) (C₁.conn q.1)) =
            matPullback π₁ hπ₁ (matPullback (opensInterL (C₁.atlas.U q.1) (C₁.atlas.U p.1)) (contMDiff_opensInterL _ _) (C₁.conn q.1)) :=
          Matrix.ext fun i j ↦ by dsimp only [matPullback]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
        rw [hL, hR]; exact gauge_law_pullback π₁ hπ₁ (C₁.atlas.g p.1 q.1) _ _ (C₁.gauge_law p.1 q.1)
      · have hL : matPullback (opensInterR Uq Up) (contMDiff_opensInterR _ _)
            (matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2)) =
            matPullback π₂ hπ₂ (matPullback (opensInterR (C₂.atlas.U q.2) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2)) :=
          Matrix.ext fun i j ↦ by dsimp only [matPullback]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
        have hR : matPullback (opensInterL Uq Up) (contMDiff_opensInterL _ _)
            (matPullback (opensInterR (C₁.atlas.U q.1) (C₂.atlas.U q.2)) (contMDiff_opensInterR _ _) (C₂.conn q.2)) =
            matPullback π₂ hπ₂ (matPullback (opensInterL (C₂.atlas.U q.2) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (C₂.conn q.2)) :=
          Matrix.ext fun i j ↦ by dsimp only [matPullback]; rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
        rw [hL, hR]; exact gauge_law_pullback π₂ hπ₂ (C₂.atlas.g p.2 q.2) _ _ (C₂.gauge_law p.2 q.2)
    exact hgoal

lemma localCurvature_directSumConnection {r₁ r₂ : ℕ}
    (C₁ : SmoothOrthogonalBundleConnection I M r₁)
    (C₂ : SmoothOrthogonalBundleConnection I M r₂) (p : C₁.atlas.ι × C₂.atlas.ι) :
    localCurvature (directSumConnection C₁ C₂) p =
      matBlockDiagForm
        (matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (localCurvature C₁ p.1))
        (matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (localCurvature C₂ p.2)) := by
  let A₁ := matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (C₁.conn p.1)
  let A₂ := matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (C₂.conn p.2)
  have h : matExtDeriv (matBlockDiagForm A₁ A₂) + matWedge (matBlockDiagForm A₁ A₂) (matBlockDiagForm A₁ A₂) =
      matBlockDiagForm
        (matPullback (opensInterL (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterL _ _) (localCurvature C₁ p.1))
        (matPullback (opensInterR (C₁.atlas.U p.1) (C₂.atlas.U p.2)) (contMDiff_opensInterR _ _) (localCurvature C₂ p.2)) := by
    rw [matExtDeriv_matBlockDiagForm, matWedge_matBlockDiagForm, matBlockDiagForm_add]
    congr 1 <;> (
      dsimp only [A₁, A₂, localCurvature, matCurvature]; rw [← matPullback_matExtDeriv, ← matPullback_matWedge]
      exact Matrix.ext fun i j ↦ (pullbackForm_add _ _ _ _).symm)
  exact h

end Constructions

/-! ### 3. Tangent-Bundle Orthogonal Connections and Concrete Witness -/

section TangentBundleConnection

/-- A smooth orthogonal (metric) connection on the tangent bundle `TM` of a smooth `d`-manifold
`M`: an orthogonal rank-`d` connection together with a smooth local orthonormal coframe `θ_α`
trivializing `T^* M|_{U_α}` with transition law `θ_β = g_{βα} θ_α`. -/
structure SmoothOrthogonalConnection (d : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] where
  toBundleConnection : SmoothOrthogonalBundleConnection (𝓡 d) M d
  coframe : ∀ α : toBundleConnection.atlas.ι,
    Fin d → DiffForm (𝓡 d) ↥(toBundleConnection.atlas.U α) 1
  coframe_bijective : ∀ (α : toBundleConnection.atlas.ι) (x : toBundleConnection.atlas.U α),
    Function.Bijective (fun v : TangentSpace (𝓡 d) x.1 ↦
      WithLp.toLp 2 (fun i : Fin d ↦ coframe α i x (fun _ ↦ v)))
  coframe_transition : ∀ (β α : toBundleConnection.atlas.ι) (i : Fin d),
    pullbackForm (opensInterR (toBundleConnection.atlas.U α) (toBundleConnection.atlas.U β))
      (contMDiff_opensInterR _ _) (coframe β i) =
    ∑ j : Fin d, DiffForm.smulFun (toBundleConnection.atlas.g β α i j)
      (pullbackForm (opensInterL (toBundleConnection.atlas.U α) (toBundleConnection.atlas.U β))
        (contMDiff_opensInterL _ _) (coframe α j))

/-- Pointwise orthonormal frame `e_0, …, e_{d-1} ∈ T_x M` dual to the local coframe `θ_α`. -/
def SmoothOrthogonalConnection.dualFrame {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C : SmoothOrthogonalConnection d M) (α : C.toBundleConnection.atlas.ι)
    (x : C.toBundleConnection.atlas.U α) : Fin d → TangentSpace (𝓡 d) x.1 :=
  fun k ↦ (Equiv.ofBijective _ (C.coframe_bijective α x)).symm (EuclideanSpace.single k (1 : ℝ))

lemma SmoothOrthogonalConnection.coframe_dualFrame {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C : SmoothOrthogonalConnection d M) (α : C.toBundleConnection.atlas.ι)
    (x : C.toBundleConnection.atlas.U α) (i k : Fin d) :
    C.coframe α i x (fun _ ↦ C.dualFrame α x k) = if i = k then 1 else 0 := by
  have h := (Equiv.ofBijective _ (C.coframe_bijective α x)).apply_symm_apply
    (EuclideanSpace.single k (1 : ℝ))
  have hi := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) h
  change C.coframe α i x (fun _ ↦ C.dualFrame α x k) = (EuclideanSpace.single k (1 : ℝ)) i at hi
  rw [PiLp.single_apply] at hi; exact hi

/-- Concrete non-vacuous witness: the flat Euclidean Levi-Civita connection on `T(ℝ^d)`. -/
def euclideanFlatConnection (d : ℕ) : SmoothOrthogonalConnection d (EuclideanSpace ℝ (Fin d)) where
  toBundleConnection := flatTrivialConnection (𝓡 d) (EuclideanSpace ℝ (Fin d)) d
  coframe _ i := pullbackForm (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _)
    (contMDiff_opensVal ⊤) (coordOneForm i)
  coframe_bijective _ x := by
    have hpt : ∀ (y : ↥(⊤ : Opens (EuclideanSpace ℝ (Fin d)))) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        pullbackForm (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _)
          (contMDiff_opensVal ⊤) (coordOneForm i) y (fun _ ↦ v) = v i := fun y v i ↦ by
      rw [pullbackForm_opensVal_eq]; rfl
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (fun i : Fin d ↦
        pullbackForm (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _)
          (contMDiff_opensVal ⊤) (coordOneForm i) x (fun _ ↦ v))) = id := by
      funext v; ext i; exact hpt x v i
    exact heq.symm ▸ bijective_id
  coframe_transition _ _ i := by
    ext x v
    rw [pullbackForm_opensInterR_eq, diffForm_sum_apply]
    simp only [DiffForm.smulFun_apply, pullbackForm_opensInterL_eq]
    change pullbackForm (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _)
        (contMDiff_opensVal ⊤) (coordOneForm i) ⟨x.1, trivial⟩ v =
      ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) *
        pullbackForm (Subtype.val : (⊤ : Opens (EuclideanSpace ℝ (Fin d))) → _)
          (contMDiff_opensVal ⊤) (coordOneForm j) ⟨x.1, trivial⟩ v
    simp

/-- Sanity check: the flat Euclidean connection on `ℝ⁴` has identically zero curvature. -/
example : localCurvature (euclideanFlatConnection 4).toBundleConnection PUnit.unit = 0 :=
  Matrix.ext fun i j ↦ by
    change extDeriv (0 : DiffForm (𝓡 4) ↥(⊤ : Opens (EuclideanSpace ℝ (Fin 4))) 1) +
      ∑ l : Fin 4, DiffForm.wedge (0 : DiffForm (𝓡 4) _ 1) (0 : DiffForm (𝓡 4) _ 1) = 0
    simp [extDeriv_zero, DiffForm.wedge_zero_left]

end TangentBundleConnection

end SymmetryPhysics.Topology.GeometricBordism
