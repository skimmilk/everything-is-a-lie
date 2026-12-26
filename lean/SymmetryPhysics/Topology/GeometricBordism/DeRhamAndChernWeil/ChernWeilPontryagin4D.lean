/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SmoothBundleConnection
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ManifoldStokes

/-!
# Chern–Weil First Pontryagin 4-Form and Chern–Simons Transgression

Constructs the global smooth Chern–Weil first Pontryagin 4-form of a smooth orthogonal bundle or
tangent connection and proves its core differential-geometric and cohomological properties:

1. **Global first Pontryagin 4-form (`firstPontryaginForm`, `firstPontryaginCurvatureForm`):**
   Glued from `-(1 / (8 π²)) • tr(Ω_α ∧ Ω_α)`.
2. **Closedness and de Rham class (`extDeriv_firstPontryaginForm`, `firstPontryaginClass`):**
   Proved from the second Bianchi identity and graded cyclic invariance of the trace.
3. **Chern–Simons transgression (`chernSimons3OfGauge`, `chernSimons3Form`,
   `extDeriv_chernSimons3Form`):**
   Explicit global smooth 3-form `TP₁(C₀, C₁)` with `d(TP₁(C₀, C₁)) = p₁(C₁) - p₁(C₀)` for any two
   connections on the same orthogonal bundle atlas (and more generally for any two local `GL(r)`
   connection 1-form families satisfying the same orthogonal gauge law).
4. **Pullback naturality, Whitney sum additivity, and Stokes vanishing on oriented boundaries.**
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Matrix-Form Trace and Algebra Helpers -/

section MatrixTraceAlgebra

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private lemma matWedge_conj {r p q : ℕ} (g : MatSmoothFun I M r) (hg : matIsOrthogonal g)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) :
    matWedge (matSmulRight (matSmulLeft g A) (matTranspose g))
      (matSmulRight (matSmulLeft g B) (matTranspose g)) =
    matSmulRight (matSmulLeft g (matWedge A B)) (matTranspose g) := by
  rw [← matSmulLeft_matSmulRight g (matTranspose g) A, matWedge_smulLeft, matWedge_smulRight,
    matWedge_smulLeft_smulRight g hg A B, matSmulLeft_matSmulRight]

private lemma extDeriv_neg' {k : ℕ} (η : DiffForm I M k) : extDeriv (-η) = -extDeriv η := by
  simpa using extDeriv_smul (-1 : ℝ) η

lemma cw_pullbackForm_sub {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (η₁ η₂ : DiffForm J N k) :
    pullbackForm f hf (η₁ - η₂) = pullbackForm f hf η₁ - pullbackForm f hf η₂ := by
  rw [sub_eq_add_neg, show -η₂ = (-1 : ℝ) • η₂ by simp, pullbackForm_add, pullbackForm_smul]
  simp [sub_eq_add_neg]

lemma matPullback_add {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (A B : MatDiffForm J N r k) : matPullback f hf (A + B) = matPullback f hf A + matPullback f hf B :=
  Matrix.ext fun i j ↦ pullbackForm_add f hf (A i j) (B i j)

lemma matPullback_sub {r k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (A B : MatDiffForm J N r k) : matPullback f hf (A - B) = matPullback f hf A - matPullback f hf B :=
  Matrix.ext fun i j ↦ cw_pullbackForm_sub f hf (A i j) (B i j)

lemma matPullback_matCurvature {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (A : MatDiffForm J N r 1) :
    matPullback f hf (matCurvature A) = matCurvature (matPullback f hf A) := by
  rw [matCurvature, matCurvature, ← matPullback_matExtDeriv, ← matPullback_matWedge]
  exact Matrix.ext fun i j ↦ pullbackForm_add f hf _ _

private lemma matTrace_castDegree {r p q : ℕ} (h : p = q) (A : MatDiffForm I M r p) :
    matTrace (matCastDegree h A) = DiffForm.castDegree h (matTrace A) := by
  ext x v; simp only [matTrace, matCastDegree, DiffForm.castDegree_apply, diffForm_sum_apply]

private lemma matTrace_wedge_assoc {r p q s : ℕ}
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q) (C : MatDiffForm I M r s) :
    DiffForm.castDegree (Nat.add_assoc p q s) (matTrace (matWedge (matWedge A B) C)) =
      matTrace (matWedge A (matWedge B C)) := by rw [← matTrace_castDegree, matWedge_assoc]

private lemma matCastDegree_rfl {r k : ℕ} (A : MatDiffForm I M r k) :
    matCastDegree rfl A = A := Matrix.ext fun i j ↦ DiffForm.castDegree_rfl (A i j)

private lemma matTrace_neg {r k : ℕ} (A : MatDiffForm I M r k) : matTrace (-A) = -matTrace A := by
  simpa using matTrace_smul (-1 : ℝ) A

private lemma matTrace_wedge_castRight {r p q₁ q₂ : ℕ} (h : q₁ = q₂)
    (A : MatDiffForm I M r p) (B : MatDiffForm I M r q₁) :
    matTrace (matWedge A (matCastDegree h B)) =
      DiffForm.castDegree (congrArg (p + ·) h) (matTrace (matWedge A B)) := by
  subst h; rw [matCastDegree_rfl, DiffForm.castDegree_rfl]

private lemma matTrace_cycle_121 {r : ℕ}
    (η : MatDiffForm I M r 1) (Ω : MatDiffForm I M r 2) (A : MatDiffForm I M r 1) :
    matTrace (matWedge η (matWedge Ω A)) = -matTrace (matWedge (matWedge A η) Ω) := by
  have h1 := matTrace_wedge_assoc η Ω A
  have h2 := matTrace_matWedge_comm (matWedge η Ω) A
  have h3 := matTrace_wedge_assoc A η Ω
  rw [show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num, neg_one_smul] at h2
  rw [← h1, h2]
  have h4 : DiffForm.castDegree (Nat.add_assoc 1 2 1)
      (-DiffForm.castDegree (Nat.add_comm 1 (1 + 2)) (matTrace (matWedge A (matWedge η Ω)))) =
      -DiffForm.castDegree (by omega : 1 + (1 + 2) = 1 + (2 + 1)) (matTrace (matWedge A (matWedge η Ω))) := by
    ext x v; rfl
  rw [h4, ← h3]; ext x v; rfl

private lemma matTrace_eta2_A_eta {r : ℕ} (η A : MatDiffForm I M r 1) :
    matTrace (matWedge (matWedge η η) (matWedge A η)) =
      -matTrace (matWedge (matWedge η η) (matWedge η A)) := by
  have ha := matTrace_wedge_assoc (matWedge η η) A η
  have hb := matTrace_matWedge_comm (matWedge (matWedge η η) A) η
  rw [show (-1 : ℝ) ^ (3 * 1) = -1 by norm_num, neg_one_smul] at hb
  have he : matWedge (matWedge η η) A =
      matCastDegree (by omega : 1 + (1 + 1) = 1 + 1 + 1) (matWedge η (matWedge η A)) := by
    rw [← matWedge_assoc η η A]; ext i j x v; simp [matCastDegree]
  rw [← ha, hb, he, matTrace_wedge_castRight, ← matTrace_wedge_assoc η η (matWedge η A)]; ext x v; rfl

private lemma matTrace_wedge4_self_eq_zero {r : ℕ} (η : MatDiffForm I M r 1) :
    matTrace (matWedge (matWedge η η) (matWedge η η)) = 0 := by
  ext x v; have hv := congrArg (fun φ : DiffForm I M 4 ↦ φ x v) (matTrace_eta2_A_eta η η)
  rw [DiffForm.neg_apply, ContinuousAlternatingMap.neg_apply] at hv
  change matTrace (matWedge (matWedge η η) (matWedge η η)) x v = 0; linarith

private lemma matTrace_eta2_comm_eq_zero {r : ℕ} (η A : MatDiffForm I M r 1) :
    matTrace (matWedge (matWedge η η) (matWedge A η + matWedge η A)) = 0 := by
  rw [matWedge_add_right, matTrace_add, matTrace_eta2_A_eta η A, neg_add_cancel]

private lemma extDeriv_matTrace_eta3 {r : ℕ} (η : MatDiffForm I M r 1) :
    extDeriv (matTrace (matWedge η (matWedge η η))) =
      (3 : ℝ) • matTrace (matWedge (matWedge η η) (matExtDeriv η)) := by
  rw [← matTrace_extDeriv, matExtDeriv_matWedge, matExtDeriv_matWedge,
    show (-1 : ℝ) ^ 1 = -1 by norm_num, neg_one_smul,
    matWedge_add_right, matWedge_smul_right, matTrace_add, matTrace_neg, matTrace_add, matTrace_smul]
  have h1 : matTrace (matCastDegree (by omega : 1 + 1 + (1 + 1) = 1 + (1 + 1) + 1)
      (matWedge (matExtDeriv η) (matWedge η η))) = matTrace (matWedge (matWedge η η) (matExtDeriv η)) := by
    rw [matTrace_castDegree, matTrace_matWedge_comm (matExtDeriv η) (matWedge η η),
      show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul]; ext x v; rfl
  have h2 : matTrace (matWedge η (matCastDegree (by omega : 1 + 1 + 1 = 1 + 1 + 1)
      (matWedge (matExtDeriv η) η))) = -matTrace (matWedge (matWedge η η) (matExtDeriv η)) := by
    rw [matCastDegree_rfl, matTrace_cycle_121 η (matExtDeriv η) η]
  have h3 : matTrace (matWedge η (matWedge η (matExtDeriv η))) =
      matTrace (matWedge (matWedge η η) (matExtDeriv η)) := by
    rw [← matTrace_wedge_assoc η η (matExtDeriv η)]; ext x v; rfl
  rw [h1, h2, h3]; ext x v
  simp only [DiffForm.add_apply, DiffForm.neg_apply, DiffForm.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring

private lemma matExtDeriv_matCurvature {r : ℕ} (A : MatDiffForm I M r 1) :
    matExtDeriv (matCurvature A) = matWedge (matCurvature A) A - matWedge A (matCurvature A) := by
  have h0 := matCurvature_bianchi A
  refine Matrix.ext fun i j ↦ ?_
  have hij := congrFun (congrFun h0 i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
  calc matExtDeriv (matCurvature A) i j
      = (matExtDeriv (matCurvature A) i j + matWedge A (matCurvature A) i j -
          matWedge (matCurvature A) A i j) +
        (matWedge (matCurvature A) A i j - matWedge A (matCurvature A) i j) := by abel
    _ = _ := by rw [hij, zero_add]

end MatrixTraceAlgebra

/-! ### 2. Global Chern–Weil First Pontryagin 4-Form and Closedness -/

section FirstPontryaginForm

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Local Chern–Weil first Pontryagin 4-form `-(1 / (8 π²)) • tr(Ω_α ∧ Ω_α)` on `U_α`. -/
def localPontryagin4 {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) (α : C.atlas.ι) :
    DiffForm I ↥(C.atlas.U α) 4 :=
  (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (localCurvature C α) (localCurvature C α))

/-- Overlap gauge invariance of the local Pontryagin 4-forms. -/
lemma localPontryagin4_overlap {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) (α β : C.atlas.ι) :
    pullbackForm (opensInterL (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterL _ _)
      (localPontryagin4 C α) =
    pullbackForm (opensInterR (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterR _ _)
      (localPontryagin4 C β) := by
  symm
  rw [localPontryagin4, localPontryagin4, pullbackForm_smul, pullbackForm_smul,
    matPullback_matTrace (I := I) (J := I), matPullback_matTrace (I := I) (J := I),
    matPullback_matWedge (I := I) (J := I), matPullback_matWedge (I := I) (J := I),
    localCurvature_gauge_cov C β α, matWedge_conj _ (C.atlas.g_orth β α),
    matTrace_conj _ (C.atlas.g_orth β α)]

/-- Global smooth Chern–Weil first Pontryagin 4-form of a smooth orthogonal bundle connection. -/
def firstPontryaginForm {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) : DiffForm I M 4 :=
  glueLocalDiffForm C.atlas.U C.atlas.covers (localPontryagin4 C) (localPontryagin4_overlap C)

lemma pullbackForm_firstPontryaginForm_open {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r)
    (α : C.atlas.ι) :
    pullbackForm (Subtype.val : C.atlas.U α → M) (contMDiff_opensVal (C.atlas.U α))
      (firstPontryaginForm C) = localPontryagin4 C α :=
  pullbackForm_glueLocalDiffForm C.atlas.U C.atlas.covers (localPontryagin4 C)
    (localPontryagin4_overlap C) α

lemma firstPontryaginForm_apply {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r)
    (α : C.atlas.ι) (x : C.atlas.U α) :
    firstPontryaginForm C x.1 = localPontryagin4 C α x :=
  glueLocalDiffForm_apply C.atlas.U C.atlas.covers (localPontryagin4 C)
    (localPontryagin4_overlap C) α x

/-- Global smooth Chern–Weil first Pontryagin 4-form `p₁(R_∇)` of a smooth orthogonal tangent-bundle
connection on a smooth `d`-manifold `M`. -/
def firstPontryaginCurvatureForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C : SmoothOrthogonalConnection d M) : DiffForm (𝓡 d) M 4 :=
  firstPontryaginForm C.toBundleConnection

/-- **Closedness of the first Pontryagin 4-form:** `d(p₁(C)) = 0`. -/
theorem extDeriv_firstPontryaginForm {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) :
    extDeriv (firstPontryaginForm C) = 0 := by
  refine diffForm_eq_of_cover C.atlas.U C.atlas.covers fun α ↦ ?_
  rw [pullbackForm_extDeriv, pullbackForm_firstPontryaginForm_open, pullbackForm_zero]
  simp only [localPontryagin4, extDeriv_smul]
  suffices h : extDeriv (matTrace (matWedge (localCurvature C α) (localCurvature C α))) = 0 by rw [h, smul_zero]
  set A := C.conn α; set Ω := localCurvature C α
  rw [← matTrace_extDeriv, matExtDeriv_matWedge, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_smul,
    matTrace_add, matTrace_castDegree]
  have hT1 : DiffForm.castDegree (by omega : 3 + 2 = 5) (matTrace (matWedge (matExtDeriv Ω) Ω)) =
      matTrace (matWedge Ω (matExtDeriv Ω)) := by
    rw [matTrace_matWedge_comm (matExtDeriv Ω) Ω, show (-1 : ℝ) ^ (3 * 2) = 1 by norm_num, one_smul]
    ext x v; rfl
  have hT2 : matTrace (matWedge Ω (matExtDeriv Ω)) = 0 := by
    rw [show matExtDeriv Ω = matWedge Ω A - matWedge A Ω from matExtDeriv_matCurvature A,
      matWedge_sub_right, matTrace_sub]
    have hL : matTrace (matWedge Ω (matWedge Ω A)) = matTrace (matWedge (matWedge Ω Ω) A) := by
      rw [← matTrace_wedge_assoc Ω Ω A]; ext x v; rfl
    have hR : matTrace (matWedge Ω (matWedge A Ω)) = matTrace (matWedge (matWedge Ω Ω) A) := by
      rw [← matTrace_wedge_assoc Ω A Ω, matTrace_matWedge_comm (matWedge Ω A) Ω,
        show (-1 : ℝ) ^ (3 * 2) = 1 by norm_num, one_smul, ← matTrace_wedge_assoc Ω Ω A]; ext x v; rfl
    rw [hL, hR, sub_self]
  rw [hT1, hT2, add_zero]

theorem extDeriv_firstPontryaginCurvatureForm {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (C : SmoothOrthogonalConnection d M) : extDeriv (firstPontryaginCurvatureForm C) = 0 :=
  extDeriv_firstPontryaginForm C.toBundleConnection

/-- First Pontryagin de Rham cohomology class `[p₁(C)] ∈ H⁴_{dR}(M)`. -/
def firstPontryaginClass {r : ℕ} (C : SmoothOrthogonalBundleConnection I M r) :
    DeRhamCohomology I M 4 :=
  deRhamMk I M (firstPontryaginForm C) (extDeriv_firstPontryaginForm C)

/-! ### 3. Chern–Simons Transgression (General Gauge Law and Same-Atlas Case) -/

/-- Local Chern–Simons transgression 3-form between any two matrix-valued connection 1-forms. -/
def localCS3Raw {r : ℕ} {U : Opens M} (A₀ A₁ : MatDiffForm I ↥U r 1) : DiffForm I ↥U 3 :=
  let η := A₁ - A₀
  (-(1 / (8 * Real.pi ^ 2))) •
    (matTrace (matWedge η (matCurvature A₀ + matCurvature A₁)) -
      (1 / 3 : ℝ) • matTrace (matWedge η (matWedge η η)))

/-- Global Chern–Simons transgression 3-form for any two local 1-form families `A₀, A₁` on an
orthogonal atlas `B` satisfying `B`'s gauge transformation law (no skew-symmetry required). -/
def chernSimons3OfGauge {r : ℕ} (B : SmoothOrthogonalBundleAtlas I M r)
    (A₀ A₁ : ∀ α : B.ι, MatDiffForm I ↥(B.U α) r 1)
    (hlaw₀ : ∀ β α, matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) (A₀ β) =
      matSmulRight (matSmulLeft (B.g β α)
        (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) (A₀ α)))
        (matTranspose (B.g β α)) - matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α)))
    (hlaw₁ : ∀ β α, matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) (A₁ β) =
      matSmulRight (matSmulLeft (B.g β α)
        (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) (A₁ α)))
        (matTranspose (B.g β α)) - matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α))) :
    DiffForm I M 3 :=
  glueLocalDiffForm B.U B.covers (fun α ↦ localCS3Raw (A₀ α) (A₁ α)) (fun α β ↦ by
    symm
    dsimp only [localCS3Raw]
    rw [pullbackForm_smul, pullbackForm_smul, cw_pullbackForm_sub, cw_pullbackForm_sub,
      pullbackForm_smul, pullbackForm_smul,
      matPullback_matTrace (I := I) (J := I), matPullback_matTrace (I := I) (J := I),
      matPullback_matTrace (I := I) (J := I), matPullback_matTrace (I := I) (J := I),
      matPullback_matWedge (I := I) (J := I), matPullback_matWedge (I := I) (J := I),
      matPullback_matWedge (I := I) (J := I), matPullback_matWedge (I := I) (J := I),
      matPullback_matWedge (I := I) (J := I), matPullback_matWedge (I := I) (J := I)]
    have hη : matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) (A₁ β - A₀ β) =
        matSmulRight (matSmulLeft (B.g β α)
          (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) (A₁ α - A₀ α)))
          (matTranspose (B.g β α)) := by
      rw [matPullback_sub, hlaw₁ β α, hlaw₀ β α, sub_sub_sub_cancel_right]
      ext i j x v
      simp only [Matrix.sub_apply, matSmulRight, matSmulLeft, matPullback, diffForm_sum_apply,
        DiffForm.sub_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.sub_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [cw_pullbackForm_sub]; simp only [DiffForm.sub_apply, ContinuousAlternatingMap.sub_apply]; ring
    have hcov₀ : matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) (matCurvature (A₀ β)) =
        matSmulRight (matSmulLeft (B.g β α)
          (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) (matCurvature (A₀ α))))
          (matTranspose (B.g β α)) := by
      rw [matPullback_matCurvature (I := I) (J := I), matPullback_matCurvature (I := I) (J := I)]
      exact matCurvature_gauge_cov (B.g β α) (B.g_orth β α) _ _ (hlaw₀ β α)
    have hcov₁ : matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _) (matCurvature (A₁ β)) =
        matSmulRight (matSmulLeft (B.g β α)
          (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _) (matCurvature (A₁ α))))
          (matTranspose (B.g β α)) := by
      rw [matPullback_matCurvature (I := I) (J := I), matPullback_matCurvature (I := I) (J := I)]
      exact matCurvature_gauge_cov (B.g β α) (B.g_orth β α) _ _ (hlaw₁ β α)
    have hΩ : matPullback (opensInterR (B.U α) (B.U β)) (contMDiff_opensInterR _ _)
          (matCurvature (A₀ β) + matCurvature (A₁ β)) =
        matSmulRight (matSmulLeft (B.g β α)
          (matPullback (opensInterL (B.U α) (B.U β)) (contMDiff_opensInterL _ _)
            (matCurvature (A₀ α) + matCurvature (A₁ α))))
          (matTranspose (B.g β α)) := by
      rw [matPullback_add, hcov₀, hcov₁]
      ext i j x v
      simp only [Matrix.add_apply, matSmulRight, matSmulLeft, matPullback, diffForm_sum_apply,
        DiffForm.add_apply, DiffForm.smulFun_apply, ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pullbackForm_add]; simp only [DiffForm.add_apply, ContinuousAlternatingMap.add_apply]; ring
    rw [hη, hΩ, matWedge_conj _ (B.g_orth β α), matWedge_conj _ (B.g_orth β α),
      matWedge_conj _ (B.g_orth β α), matTrace_conj _ (B.g_orth β α), matTrace_conj _ (B.g_orth β α)])

lemma extDeriv_localCS3Raw {r : ℕ} {U : Opens M} (A₀ A₁ : MatDiffForm I ↥U r 1) :
    extDeriv (localCS3Raw A₀ A₁) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature A₁) (matCurvature A₁)) -
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matCurvature A₀) (matCurvature A₀)) := by
  dsimp only [localCS3Raw]; rw [extDeriv_smul, ← smul_sub]; congr 1
  rw [sub_eq_add_neg, extDeriv_add, extDeriv_neg', extDeriv_smul]
  set η := A₁ - A₀; set Ω₀ := matCurvature A₀; set Ω₁ := matCurvature A₁
  have hA₁ : A₁ = A₀ + η := by dsimp only [η]; abel
  have hΩ_diff : Ω₁ - Ω₀ = matExtDeriv η + matWedge A₀ η + matWedge η A₀ + matWedge η η := by
    change (matExtDeriv A₁ + matWedge A₁ A₁) - (matExtDeriv A₀ + matWedge A₀ A₀) = _
    rw [hA₁, matExtDeriv_add, matWedge_add_left, matWedge_add_right, matWedge_add_right]; abel
  have hd_pair : ∀ (A ξ : MatDiffForm I ↥U r 1),
      extDeriv (matTrace (matWedge ξ (matCurvature A))) =
        matTrace (matWedge (matExtDeriv ξ + matWedge A ξ + matWedge ξ A) (matCurvature A)) := fun A ξ ↦ by
    rw [← matTrace_extDeriv, matExtDeriv_matWedge, show (-1 : ℝ) ^ 1 = -1 by norm_num, neg_one_smul,
      matTrace_add, matTrace_neg, matTrace_castDegree, matExtDeriv_matCurvature A,
      matWedge_sub_right, matTrace_sub, matTrace_cycle_121 ξ (matCurvature A) A]
    have hR : matTrace (matWedge ξ (matWedge A (matCurvature A))) =
        matTrace (matWedge (matWedge ξ A) (matCurvature A)) := by
      rw [← matTrace_wedge_assoc ξ A (matCurvature A)]; ext x v; rfl
    rw [hR, matWedge_add_left, matWedge_add_left, matTrace_add, matTrace_add, DiffForm.castDegree_rfl]; abel
  have hd0 : extDeriv (matTrace (matWedge η Ω₀)) =
      matTrace (matWedge Ω₁ Ω₀) - matTrace (matWedge Ω₀ Ω₀) - matTrace (matWedge (matWedge η η) Ω₀) := by
    rw [hd_pair A₀ η,
      show matExtDeriv η + matWedge A₀ η + matWedge η A₀ = (Ω₁ - Ω₀) - matWedge η η by rw [hΩ_diff]; abel,
      matWedge_sub_left, matWedge_sub_left, matTrace_sub, matTrace_sub]
  have hd1 : extDeriv (matTrace (matWedge η Ω₁)) =
      matTrace (matWedge Ω₁ Ω₁) - matTrace (matWedge Ω₀ Ω₁) + matTrace (matWedge (matWedge η η) Ω₁) := by
    rw [hd_pair A₁ η,
      show matExtDeriv η + matWedge A₁ η + matWedge η A₁ = (Ω₁ - Ω₀) + matWedge η η by
        rw [hA₁, matWedge_add_left, matWedge_add_right, hΩ_diff]; abel,
      matWedge_add_left, matWedge_sub_left, matTrace_add, matTrace_sub]
  have hcomm01 : matTrace (matWedge Ω₁ Ω₀) = matTrace (matWedge Ω₀ Ω₁) := by
    rw [matTrace_matWedge_comm Ω₁ Ω₀, show (-1 : ℝ) ^ (2 * 2) = 1 by norm_num, one_smul]; ext x v; rfl
  have hdiff_eta2 : matTrace (matWedge (matWedge η η) Ω₁) - matTrace (matWedge (matWedge η η) Ω₀) =
      matTrace (matWedge (matWedge η η) (matExtDeriv η)) := by
    rw [← matTrace_sub, ← matWedge_sub_right, hΩ_diff,
      show matExtDeriv η + matWedge A₀ η + matWedge η A₀ + matWedge η η =
        matExtDeriv η + (matWedge A₀ η + matWedge η A₀) + matWedge η η by abel,
      matWedge_add_right, matWedge_add_right, matTrace_add, matTrace_add,
      matTrace_eta2_comm_eq_zero η A₀, matTrace_wedge4_self_eq_zero η, add_zero, add_zero]
  rw [matWedge_add_right, matTrace_add, extDeriv_add, hd0, hd1, hcomm01, extDeriv_matTrace_eta3 η,
    smul_smul, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_smul]
  calc _ = (matTrace (matWedge Ω₁ Ω₁) - matTrace (matWedge Ω₀ Ω₀)) +
        ((matTrace (matWedge (matWedge η η) Ω₁) - matTrace (matWedge (matWedge η η) Ω₀)) -
          matTrace (matWedge (matWedge η η) (matExtDeriv η))) := by abel
    _ = _ := by rw [hdiff_eta2, sub_self, add_zero]

/-- Explicit global smooth Chern–Simons transgression 3-form `TP₁(C₀, C₁)` for any two connections
`C₀, C₁` on the same smooth orthogonal bundle atlas (`C₁.atlas = C₀.atlas`). -/
def chernSimons3Form {r : ℕ} (C₀ C₁ : SmoothOrthogonalBundleConnection I M r)
    (h : C₁.atlas = C₀.atlas) : DiffForm I M 3 := by
  rcases C₀ with ⟨B, A₀, _, hlaw₀⟩; rcases C₁ with ⟨B', A₁, _, hlaw₁⟩
  dsimp only at h; subst B'
  exact chernSimons3OfGauge B A₀ A₁ hlaw₀ hlaw₁

/-- **Chern–Simons transgression formula:** `d(TP₁(C₀, C₁)) = p₁(C₁) - p₁(C₀)`. -/
theorem extDeriv_chernSimons3Form {r : ℕ} (C₀ C₁ : SmoothOrthogonalBundleConnection I M r)
    (h : C₁.atlas = C₀.atlas) :
    extDeriv (chernSimons3Form C₀ C₁ h) = firstPontryaginForm C₁ - firstPontryaginForm C₀ := by
  rcases C₀ with ⟨B, A₀, hsk₀, hlaw₀⟩; rcases C₁ with ⟨B', A₁, hsk₁, hlaw₁⟩
  dsimp only at h; subst B'
  let C₀' : SmoothOrthogonalBundleConnection I M r := ⟨B, A₀, hsk₀, hlaw₀⟩
  let C₁' : SmoothOrthogonalBundleConnection I M r := ⟨B, A₁, hsk₁, hlaw₁⟩
  refine diffForm_eq_of_cover B.U B.covers fun α ↦ ?_
  rw [pullbackForm_extDeriv, cw_pullbackForm_sub, pullbackForm_firstPontryaginForm_open C₁' α,
    pullbackForm_firstPontryaginForm_open C₀' α]
  change extDeriv (pullbackForm (Subtype.val : B.U α → M) (contMDiff_opensVal (B.U α))
      (chernSimons3OfGauge B A₀ A₁ hlaw₀ hlaw₁)) = localPontryagin4 C₁' α - localPontryagin4 C₀' α
  rw [chernSimons3OfGauge, pullbackForm_glueLocalDiffForm]
  exact extDeriv_localCS3Raw (A₀ α) (A₁ α)

/-- **Connection independence on a fixed atlas:** `[p₁(C₁)] = [p₁(C₀)] ∈ H⁴_{dR}(M)`. -/
theorem firstPontryaginClass_eq_of_same_atlas {r : ℕ}
    (C₀ C₁ : SmoothOrthogonalBundleConnection I M r) (h : C₁.atlas = C₀.atlas) :
    firstPontryaginClass C₁ = firstPontryaginClass C₀ := by
  rw [firstPontryaginClass, firstPontryaginClass, deRhamMk, deRhamMk,
    Submodule.Quotient.eq, exactForms, Submodule.mem_map]
  exact ⟨chernSimons3Form C₀ C₁ h, trivial, Subtype.ext (extDeriv_chernSimons3Form C₀ C₁ h)⟩

/-! ### 4. Pullback Naturality, Whitney Sum Additivity, and Stokes Vanishing -/

/-- **Pullback naturality of `firstPontryaginForm`:** `f^* p₁(C) = p₁(f^* C)`. -/
theorem pullbackForm_firstPontryaginForm {r : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (C : SmoothOrthogonalBundleConnection J N r) :
    pullbackForm f hf (firstPontryaginForm C) = firstPontryaginForm (pullbackConnection f hf C) := by
  refine diffForm_eq_of_cover (pullbackBundleAtlas f hf C.atlas).U
    (pullbackBundleAtlas f hf C.atlas).covers fun α ↦ ?_
  have hR := pullbackForm_firstPontryaginForm_open (pullbackConnection f hf C) α
  let fα : ↥((pullbackBundleAtlas f hf C.atlas).U α) → ↥(C.atlas.U α) := fun x ↦ ⟨f x.1, x.2⟩
  have hfα : ContMDiff I J ∞ fα := (ContMDiff.subtypeVal_comp_iff _ _).mp (hf.comp (contMDiff_opensVal _))
  have h1 : pullbackForm (Subtype.val : (pullbackBundleAtlas f hf C.atlas).U α → M)
      (contMDiff_opensVal _) (pullbackForm f hf (firstPontryaginForm C)) =
      pullbackForm fα hfα (pullbackForm (Subtype.val : C.atlas.U α → N) (contMDiff_opensVal _)
        (firstPontryaginForm C)) := by rw [← pullbackForm_comp, ← pullbackForm_comp]; rfl
  rw [h1, pullbackForm_firstPontryaginForm_open C α]
  refine Eq.trans ?_ hR.symm
  dsimp only [localPontryagin4]
  rw [pullbackForm_smul, matPullback_matTrace (I := I) (J := J),
    matPullback_matWedge (I := I) (J := J), localCurvature_pullbackConnection f hf C α]; rfl

/-- **Whitney sum additivity of `firstPontryaginForm`:** `p₁(C₁ ⊕ C₂) = p₁(C₁) + p₁(C₂)`. -/
theorem firstPontryaginForm_directSum {r₁ r₂ : ℕ}
    (C₁ : SmoothOrthogonalBundleConnection I M r₁) (C₂ : SmoothOrthogonalBundleConnection I M r₂) :
    firstPontryaginForm (directSumConnection C₁ C₂) = firstPontryaginForm C₁ + firstPontryaginForm C₂ := by
  refine diffForm_eq_of_cover (directSumConnection C₁ C₂).atlas.U
    (directSumConnection C₁ C₂).atlas.covers fun ⟨α, β⟩ ↦ ?_
  rw [pullbackForm_firstPontryaginForm_open (directSumConnection C₁ C₂) (α, β), pullbackForm_add]
  have hpb1 : pullbackForm (Subtype.val : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) → M)
      (contMDiff_opensVal _) (firstPontryaginForm C₁) =
      pullbackForm (opensInterL (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterL _ _)
        (localPontryagin4 C₁ α) := by rw [← pullbackForm_firstPontryaginForm_open C₁ α, ← pullbackForm_comp]; rfl
  have hpb2 : pullbackForm (Subtype.val : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) → M)
      (contMDiff_opensVal _) (firstPontryaginForm C₂) =
      pullbackForm (opensInterR (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterR _ _)
        (localPontryagin4 C₂ β) := by rw [← pullbackForm_firstPontryaginForm_open C₂ β, ← pullbackForm_comp]; rfl
  change localPontryagin4 (directSumConnection C₁ C₂) (α, β) =
    pullbackForm (Subtype.val : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) → M) (contMDiff_opensVal _) (firstPontryaginForm C₁) +
    pullbackForm (Subtype.val : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) → M) (contMDiff_opensVal _) (firstPontryaginForm C₂)
  rw [hpb1, hpb2]
  have hcurv := localCurvature_directSumConnection C₁ C₂ (α, β)
  set Ω₁ := matPullback (opensInterL (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterL _ _) (localCurvature C₁ α)
  set Ω₂ := matPullback (opensInterR (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterR _ _) (localCurvature C₂ β)
  have hblk : matWedge (matBlockDiagForm Ω₁ Ω₂) (matBlockDiagForm Ω₁ Ω₂) =
      matBlockDiagForm (matWedge Ω₁ Ω₁) (matWedge Ω₂ Ω₂) := Matrix.ext fun i j ↦ by
    dsimp only [matWedge, matBlockDiagForm]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [DiffForm.wedge_zero_left, DiffForm.wedge_zero_right]
  have htr : matTrace (matBlockDiagForm (matWedge Ω₁ Ω₁) (matWedge Ω₂ Ω₂)) =
      matTrace (matWedge Ω₁ Ω₁) + matTrace (matWedge Ω₂ Ω₂) := by
    ext x v
    simp only [matTrace, matBlockDiagForm, DiffForm.add_apply,
      ContinuousAlternatingMap.add_apply, diffForm_sum_apply]
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; simp
  have h1 : localPontryagin4 (directSumConnection C₁ C₂) (α, β) =
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge Ω₁ Ω₁) +
      (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge Ω₂ Ω₂) := by
    have hcurv' : localPontryagin4 (directSumConnection C₁ C₂) (α, β) =
        (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (matBlockDiagForm Ω₁ Ω₂) (matBlockDiagForm Ω₁ Ω₂)) := by
      unfold localPontryagin4; rw [hcurv]; rfl
    rw [hcurv', hblk, htr]; ext x v; exact mul_add _ _ _
  have h2 : pullbackForm (opensInterL (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterL _ _)
        (localPontryagin4 C₁ α) = (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge Ω₁ Ω₁) := by
    unfold localPontryagin4
    rw [pullbackForm_smul, matPullback_matTrace (I := I) (J := I), matPullback_matWedge (I := I) (J := I)]
  have h3 : pullbackForm (opensInterR (C₁.atlas.U α) (C₂.atlas.U β)) (contMDiff_opensInterR _ _)
        (localPontryagin4 C₂ β) = (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge Ω₂ Ω₂) := by
    unfold localPontryagin4
    rw [pullbackForm_smul, matPullback_matTrace (I := I) (J := I), matPullback_matWedge (I := I) (J := I)]
  rw [h1, h2, h3]; rfl

/-- **Whitney sum additivity in de Rham cohomology.** -/
theorem firstPontryaginClass_directSum {r₁ r₂ : ℕ}
    (C₁ : SmoothOrthogonalBundleConnection I M r₁) (C₂ : SmoothOrthogonalBundleConnection I M r₂) :
    firstPontryaginClass (directSumConnection C₁ C₂) =
      firstPontryaginClass C₁ + firstPontryaginClass C₂ := by
  rw [firstPontryaginClass, firstPontryaginClass, firstPontryaginClass, deRhamMk, deRhamMk,
    deRhamMk, ← Submodule.Quotient.mk_add]
  congr 1; exact Subtype.ext (firstPontryaginForm_directSum C₁ C₂)

/-- **Bordism invariance (Stokes vanishing):** if an orthogonal bundle connection on `∂W` extends
over a compact oriented 5-manifold with boundary `W`, then `∫_{∂W} p₁(i^* C) = 0`. -/
theorem integralForm_boundary_firstPontryaginForm_eq_zero {r : ℕ}
    (W : OrientedCompactManifoldWithBoundary 4)
    (C : SmoothOrthogonalBundleConnection ((𝓡 4).prod (𝓡∂ 1)) W.carrier r) :
    integralForm (𝓡 4) (stdBasis 4) (boundaryOrientedAtlas W.orientedAtlas)
      (firstPontryaginForm (pullbackConnection
        (Subtype.val : ((𝓡 4).prod (𝓡∂ 1)).boundary W.carrier → W.carrier)
        contMDiff_boundary_val C)) = 0 := by
  rw [← pullbackForm_firstPontryaginForm _ contMDiff_boundary_val C,
    ← manifold_stokes_theorem W.orientedAtlas (firstPontryaginForm C), extDeriv_firstPontryaginForm C]
  exact integralForm_zero ((𝓡 4).prod (𝓡∂ 1)) (halfSpaceBasis 4) W.orientedAtlas

end FirstPontryaginForm

end SymmetryPhysics.Topology.GeometricBordism
