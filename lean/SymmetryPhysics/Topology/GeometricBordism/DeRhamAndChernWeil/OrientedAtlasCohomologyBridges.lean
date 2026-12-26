/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.FormIntegration
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.ConjComplexifyBundles
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralManifoldOrientation

/-!
# Oriented Atlas Bridges to Bundle and Local-Homology Orientations

Constructs canonical, sign-preserving bridges from `O : OrientedAtlas (𝓡 d) M` to the
cohomological and homological orientation structures on `M`:

1. `OrientedAtlas.neg` and `integralForm_neg`: atlas orientation reversal negates top-form integrals.
2. `orientedAtlasToBundleOrientation` and `orientedAtlasToBundleOrientation_neg`: lifts
   `O : OrientedAtlas (𝓡 d) M` to `OrientedVectorBundle d (TangentSpace (𝓡 d))` via
   `IntegralGLSign.linearEquiv_action_intStdThomClass`, mapping `O.neg` to `BundleOrientation.neg`.
3. `orientedAtlasToIntManifoldOrientation` and `orientedAtlasToIntManifoldOrientation_neg`: lifts
   `O : OrientedAtlas (𝓡 d) M` on a Hausdorff `d`-manifold to `IntManifoldOrientation d M` via
   Taylor linearization and convex-ball translation pair-homotopies paired with Kronecker duality,
   mapping `O.neg` to `IntManifoldOrientation.reverse`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold FiberBundle
open CategoryTheory Opposite Simplicial MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Orientation Reversal on `OrientedAtlas` and Determinant Sign Helpers -/

/-- Reverse the orientation of an oriented atlas by negating every chart sign. -/
def OrientedAtlas.neg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (O : OrientedAtlas I M) : OrientedAtlas I M :=
  { O with sign := fun i ↦ -O.sign i, oriented := fun i j y hy ↦ by simpa [mul_assoc] using O.oriented i j y hy }

@[simp] lemma OrientedAtlas.neg_neg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (O : OrientedAtlas I M) :
    O.neg.neg = O := by cases O; simp [OrientedAtlas.neg]

/-- Reversing the oriented atlas negates `integralForm`. -/
theorem integralForm_neg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [TopologicalSpace H] {n : ℕ} (I : ModelWithCorners ℝ E H) (b : Module.Basis (Fin n) ℝ E)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] (hI : IsClosed (Set.range I)) (O : OrientedAtlas I M) (η : DiffForm I M n) :
    integralForm I b O.neg η = -integralForm I b O η := by
  let ρ := Classical.choose (exists_pou_subordinate I O)
  have hρ := Classical.choose_spec (exists_pou_subordinate I O)
  rw [integralForm_eq_withPOU I b hI O.neg ρ hρ η, integralForm_eq_withPOU I b hI O ρ hρ η]
  unfold integralFormWithPOU; rw [← finsum_neg_distrib]
  refine finsum_congr fun i ↦ ?_
  unfold chartIntegral; dsimp [OrientedAtlas.neg]; simp [neg_mul]; rfl

private lemma units_int_mul_self (ε : ℤˣ) : (ε : ℤ) * (ε : ℤ) = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> decide

private lemma intMatSign_eq_units_mul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ε₁ ε₂ : ℤˣ}
    (hpos : 0 < ((ε₁ : ℤ) : ℝ) * ((ε₂ : ℤ) : ℝ) * M.det) : intMatSign M = (ε₁ : ℤ) * (ε₂ : ℤ) := by
  rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · simp [intMatSign, show 0 < M.det by simpa using hpos]
  · simp [intMatSign, show ¬0 < M.det from fun h ↦ by simp at hpos; linarith]
  · simp [intMatSign, show ¬0 < M.det from fun h ↦ by simp at hpos; linarith]
  · simp [intMatSign, show 0 < M.det by simpa using hpos]

private lemma bijective_of_det_ne_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : A.det ≠ 0) : Bijective A := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hL : u.inv.comp A.toLinearMap = LinearMap.id := by rw [← hu]; exact u.inv_val
  have hR : A.toLinearMap.comp u.inv = LinearMap.id := by rw [← hu]; exact u.val_inv
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨u.inv y, by simpa using LinearMap.congr_fun hR y⟩⟩
  have hx := LinearMap.congr_fun hL x; have hy := LinearMap.congr_fun hL y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy; rw [← hx, ← hy]; exact congrArg u.inv hxy
private lemma det_toMatrix'_conj_eucEquiv {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp
      (L.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap))).det = L.det := by
  change _ = LinearMap.det L.toLinearMap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap]; congr 1
private lemma mem_extendCoordChange_source {d : ℕ} {M : Type*} [TopologicalSpace M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))} {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    e₁ x ∈ ((𝓡 d).extendCoordChange e₁ e₂).source := by
  simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
    OpenPartialHomeomorph.extend_target, OpenPartialHomeomorph.extend_source, mem_inter_iff, mem_preimage]
  exact ⟨⟨e₁.map_source hx₁, mem_range_self _⟩, by change e₁.symm (e₁ x) ∈ e₂.source; rw [e₁.left_inv hx₁]; exact hx₂⟩
private lemma intTopRelCohomologyMap_comp_eq_b {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)}
    {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C} (hfg : ∀ x, g (f x) = h x)
    (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α ↦ congrArg (intRelCohomologyMk _ _ k)
    (Subtype.ext (funext fun _ ↦ congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))

/-! ### 2. Bridge 1: `OrientedAtlas (𝓡 d) M → OrientedVectorBundle d (TangentSpace (𝓡 d))` -/

section BundleBridge

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M]

/-- The local linear trivialization of `TM` induced by an atlas chart `e`. -/
abbrev tangentChartTriv (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin d))
      (Bundle.TotalSpace.proj : TangentBundle (𝓡 d) M → M) :=
  (tangentBundleCore (𝓡 d) M).localTriv ⟨e, he⟩

lemma tangentChartTriv_isLinear (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M) : (tangentChartTriv e he).IsLinear ℝ where
  linear b _ := ((tangentBundleCore (𝓡 d) M).coordChange (achart _ b) ⟨e, he⟩ b).isLinear

/-- Fiber map `T_x M → (Fin d → ℝ)` induced by an atlas chart `e` at `x ∈ e.source`. -/
def tangentChartFiberMap (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M) {x : M} (hx : x ∈ e.source) :
    C(TangentSpace (𝓡 d) x, Fin d → ℝ) :=
  ⟨fun v ↦ eucEquivFin d ((tangentChartTriv e he) (Bundle.TotalSpace.mk' _ x v)).2,
    (eucEquivFin d).continuous.comp
      ((continuous_snd.comp_continuousOn (tangentChartTriv e he).continuousOn_toFun).comp_continuous
        (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) x)
        (fun _ ↦ by rw [(tangentChartTriv e he).mem_source]; exact hx))⟩

lemma tangentChartFiberMap_mapsTo (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M) {x : M} (hx : x ∈ e.source) :
    Set.MapsTo (tangentChartFiberMap e he hx) {v | v ≠ 0} (finNonzero d) := fun v hv ↦ by
  let _ : (tangentChartTriv e he).IsLinear ℝ := tangentChartTriv_isLinear e he
  change eucEquivFin d ((tangentChartTriv e he) (Bundle.TotalSpace.mk' _ x v)).2 ≠ 0
  rw [← eucEquivFin_nonzero d, ← (tangentChartTriv e he).linearEquivAt_apply (R := ℝ) x hx v]
  exact ((tangentChartTriv e he).linearEquivAt ℝ x hx).map_ne_zero_iff.mpr hv

/-- Signed fiber Thom class in `H^d(T_x M, T_x M \ {0}; ℤ)` from a chart `(e, ε)` at `x`. -/
def chartFiberOri (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin d)) M) (ε : ℤˣ) {x : M} (hx : x ∈ e.source) :
    IntTopRelCohomology (TangentSpace (𝓡 d) x) {v | v ≠ 0} d :=
  (ε : ℤ) • intTopRelCohomologyMap (tangentChartFiberMap e he hx)
    (tangentChartFiberMap_mapsTo e he hx) d (intStdThomClass d)

/-- Any two overlapping charts in an `OrientedAtlas (𝓡 d) M` induce the same fiber orientation. -/
lemma chartFiberOri_eq_of_orientedAtlas (O : OrientedAtlas (𝓡 d) M) (i j : O.ι) {x : M}
    (hxi : x ∈ (O.chart i).source) (hxj : x ∈ (O.chart j).source) :
    chartFiberOri (O.chart i) (O.mem_atlas i) (O.sign i) hxi =
      chartFiberOri (O.chart j) (O.mem_atlas j) (O.sign j) hxj := by
  let ci : atlas (EuclideanSpace ℝ (Fin d)) M := ⟨O.chart i, O.mem_atlas i⟩
  let cj : atlas (EuclideanSpace ℝ (Fin d)) M := ⟨O.chart j, O.mem_atlas j⟩
  let L := (tangentBundleCore (𝓡 d) M).coordChange ci cj x
  have hpos : 0 < ((O.sign i : ℤ) : ℝ) * ((O.sign j : ℤ) : ℝ) * L.det :=
    O.oriented i j (O.chart i x) (mem_extendCoordChange_source hxi hxj)
  have hL_det_ne : L.det ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  let eFin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.trans
      ((LinearEquiv.ofBijective L.toLinearMap (bijective_of_det_ne_zero' hL_det_ne)).trans
        (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv)
  let Mmat := LinearMap.toMatrix' (eFin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  have hsign : intMatSign Mmat = (O.sign i : ℤ) * (O.sign j : ℤ) :=
    intMatSign_eq_units_mul ((det_toMatrix'_conj_eucEquiv L).symm ▸ hpos)
  have hact := linearEquiv_action_intStdThomClass eFin; dsimp only at hact
  rw [show intMatSign (LinearMap.toMatrix' (eFin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))) =
    (O.sign i : ℤ) * (O.sign j : ℤ) from hsign] at hact
  have hcomp_pt : ∀ v : TangentSpace (𝓡 d) x,
      eFin (tangentChartFiberMap (O.chart i) (O.mem_atlas i) hxi v) =
        tangentChartFiberMap (O.chart j) (O.mem_atlas j) hxj v := fun v ↦
    congrArg (eucEquivFin d) ((tangentBundleCore (𝓡 d) M).coordChange_comp (achart _ x) ci cj x
      ⟨⟨mem_chart_source _ x, hxi⟩, hxj⟩ v)
  let eFinC : C(Fin d → ℝ, Fin d → ℝ) := ⟨eFin, (matMulVecCont Mmat).continuous.congr fun v ↦
    congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' (eFin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))) v⟩
  have heFin_nz : Set.MapsTo eFinC (finNonzero d) (finNonzero d) :=
    fun v hv h0 ↦ hv (eFin.injective (by simpa [eFinC] using h0))
  unfold chartFiberOri
  rw [← intTopRelCohomologyMap_comp_eq_b (f := tangentChartFiberMap (O.chart i) (O.mem_atlas i) hxi)
      (g := eFinC) (hf := tangentChartFiberMap_mapsTo (O.chart i) (O.mem_atlas i) hxi)
      (hg := heFin_nz) hcomp_pt d (intStdThomClass d), hact, map_zsmul, smul_smul,
    show (O.sign j : ℤ) * ((O.sign i : ℤ) * (O.sign j : ℤ)) = (O.sign i : ℤ) by
      calc (O.sign j : ℤ) * ((O.sign i : ℤ) * (O.sign j : ℤ))
          = (O.sign i : ℤ) * ((O.sign j : ℤ) * (O.sign j : ℤ)) := by ring
        _ = (O.sign i : ℤ) := by rw [units_int_mul_self, mul_one]]

/-- Bridge 1: Any `O : OrientedAtlas (𝓡 d) M` induces an `OrientedVectorBundle d (TangentSpace (𝓡 d))`
whose fiber orientation in each chart `O.chart i` has sign `O.sign i`. -/
def orientedAtlasToBundleOrientation (O : OrientedAtlas (𝓡 d) M) :
    OrientedVectorBundle d (TangentSpace (𝓡 d) (M := M)) where
  ori x := chartFiberOri (O.chart (O.covers x).choose) (O.mem_atlas _)
    (O.sign (O.covers x).choose) (O.covers x).choose_spec
  local_compat x₀ := by
    obtain ⟨i, hxi⟩ := O.covers x₀
    refine ⟨tangentChartTriv (O.chart i) (O.mem_atlas i),
      tangentChartTriv_isLinear (O.chart i) (O.mem_atlas i), (O.sign i : ℤ), hxi,
      by rcases Int.units_eq_one_or (O.sign i) with h | h <;> simp [h], fun b hb ↦ ?_⟩
    exact chartFiberOri_eq_of_orientedAtlas O (O.covers b).choose i (O.covers b).choose_spec hb

/-- In any chart `O.chart i`, the bundle orientation agrees with `(O.sign i) • chartThomClass`. -/
lemma orientedAtlasToBundleOrientation_ori_eq_chart (O : OrientedAtlas (𝓡 d) M) (i : O.ι)
    {x : M} (hx : x ∈ (O.chart i).source) :
    (orientedAtlasToBundleOrientation O).ori x = chartFiberOri (O.chart i) (O.mem_atlas i) (O.sign i) hx :=
  chartFiberOri_eq_of_orientedAtlas O (O.covers x).choose i (O.covers x).choose_spec hx

/-- Orientation reversal on `OrientedAtlas (𝓡 d) M` maps directly to `BundleOrientation.neg`. -/
theorem orientedAtlasToBundleOrientation_neg (O : OrientedAtlas (𝓡 d) M) :
    orientedAtlasToBundleOrientation O.neg = (orientedAtlasToBundleOrientation O).neg := by
  have hori : (orientedAtlasToBundleOrientation O.neg).ori =
      (orientedAtlasToBundleOrientation O).neg.ori := by
    funext x; obtain ⟨i, hxi⟩ := O.covers x
    rw [orientedAtlasToBundleOrientation_ori_eq_chart O.neg i hxi]
    change _ = -(orientedAtlasToBundleOrientation O).ori x
    rw [orientedAtlasToBundleOrientation_ori_eq_chart O i hxi]; simp [OrientedAtlas.neg, chartFiberOri]; rfl
  cases h1 : orientedAtlasToBundleOrientation O.neg; cases h2 : (orientedAtlasToBundleOrientation O).neg
  rw [h1, h2] at hori; simp only at hori; subst hori; rfl

end BundleBridge

/-! ### 3. Bridge 2: `OrientedAtlas (𝓡 d) M → IntManifoldOrientation d M` -/

section ManifoldHomologyBridge

private def euclidToFinC (d : ℕ) : C(EuclideanSpace ℝ (Fin d), Fin d → ℝ) :=
  ⟨(finEuclidPairHomeo d).symm, (finEuclidPairHomeo d).symm.continuous⟩
private lemma euclidToFinC_mapsTo (d : ℕ) : Set.MapsTo (euclidToFinC d) (puncturedEuclid d) (finNonzero d) := fun y hy ↦
  (finEuclidPairHomeo_nz d ((finEuclidPairHomeo d).symm y)).mpr (by simpa [euclidToFinC] using hy)
private lemma intRelKronecker_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (u : IntTopRelCohomology Y B k) (z : IntTopRelHomology X A k) :
    intRelKronecker (topSSet Y) (subspaceSubcomplex Y B) k u (intTopRelHomologyMap f hf k z) =
      intRelKronecker (topSSet X) (subspaceSubcomplex X A) k (intTopRelCohomologyMap f hf k u) z :=
  Quotient.inductionOn₂' u z fun α c ↦ intKronecker_chainMap (topSSetMap f) k α.1 c.1

/-- Two pair-homotopic maps `(X, A) → (ℝ^d, ℝ^d \ {0})` induce the same map on `H_d(-; ℤ)`. -/
private lemma intEuclidRelHomologyMap_eq_of_pairHomotopy {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : Set X} {f g : C(X, EuclideanSpace ℝ (Fin d))} {hf : Set.MapsTo f A (puncturedEuclid d)}
    {hg : Set.MapsTo g A (puncturedEuclid d)} (H : ∃ H' : ContinuousMap.Homotopy f g,
      ∀ (t : unitInterval) (x : X), x ∈ A → H' (t, x) ∈ puncturedEuclid d) :
    intTopRelHomologyMap f hf d = intTopRelHomologyMap g hg d := by
  rcases H with ⟨H', hH'⟩
  have hcohom : intTopRelCohomologyMap ((euclidToFinC d).comp f)
      (fun x hx ↦ euclidToFinC_mapsTo d (hf hx)) d (intStdThomClass d) =
      intTopRelCohomologyMap ((euclidToFinC d).comp g)
      (fun x hx ↦ euclidToFinC_mapsTo d (hg hx)) d (intStdThomClass d) :=
    congrArg (fun φ ↦ φ (intStdThomClass d)) (intTopRelCohomologyMap_eq_of_pairHomotopy
      ⟨{ toFun := fun p ↦ euclidToFinC d (H' p), continuous_toFun := (euclidToFinC d).continuous.comp H'.continuous
         map_zero_left := fun x ↦ congrArg (euclidToFinC d) (H'.map_zero_left x)
         map_one_left := fun x ↦ congrArg (euclidToFinC d) (H'.map_one_left x) },
        fun t x hx ↦ euclidToFinC_mapsTo d (hH' t x hx)⟩ d)
  refine LinearMap.ext fun z ↦ (intEuclidLocalHomologyEquivInt d).injective ?_
  change intRelKronecker _ _ d (intStdThomClass d)
      (intTopRelHomologyMap (euclidToFinC d) (euclidToFinC_mapsTo d) d (intTopRelHomologyMap f hf d z)) =
    intRelKronecker _ _ d (intStdThomClass d)
      (intTopRelHomologyMap (euclidToFinC d) (euclidToFinC_mapsTo d) d (intTopRelHomologyMap g hg d z))
  rw [intTopRelHomologyMap_comp_apply (h := (euclidToFinC d).comp f) (hh := fun x hx ↦ euclidToFinC_mapsTo d (hf hx)) (fun _ ↦ rfl),
    intTopRelHomologyMap_comp_apply (h := (euclidToFinC d).comp g) (hh := fun x hx ↦ euclidToFinC_mapsTo d (hg hx)) (fun _ ↦ rfl),
    intRelKronecker_map ((euclidToFinC d).comp f) (fun x hx ↦ euclidToFinC_mapsTo d (hf hx)) d,
    intRelKronecker_map ((euclidToFinC d).comp g) (fun x hx ↦ euclidToFinC_mapsTo d (hg hx)) d, hcohom]

/-- Action of a linear equivalence `L : ℝ^d ≃L[ℝ] ℝ^d` on `H_d(ℝ^d, ℝ^d \ {0}; ℤ)`. -/
private lemma intEuclidRelHomologyMap_linearEquiv {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (z : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d) :
    intTopRelHomologyMap ⟨L, L.continuous⟩ (A := puncturedEuclid d) (B := puncturedEuclid d)
      (fun v (hv : v ∈ puncturedEuclid d) h0 ↦ hv (L.injective (by simpa using h0))) d z =
    intMatSign (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp
      (L.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap))) • z := by
  let eFin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv.trans
    (L.toLinearEquiv.trans (EuclideanSpace.equiv (Fin d) ℝ).toLinearEquiv)
  let Mmat := LinearMap.toMatrix' (eFin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  let eFinC : C(Fin d → ℝ, Fin d → ℝ) := ⟨eFin, (matMulVecCont Mmat).continuous.congr fun v ↦
    congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' (eFin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))) v⟩
  have heFin_nz : Set.MapsTo eFinC (finNonzero d) (finNonzero d) :=
    fun v hv h0 ↦ hv (eFin.injective (by simpa [eFinC] using h0))
  have hact := linearEquiv_action_intStdThomClass eFin; dsimp only at hact
  refine (intEuclidLocalHomologyEquivInt d).injective ?_; rw [map_zsmul]
  have hL_nz : Set.MapsTo (⟨L, L.continuous⟩ : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
      (puncturedEuclid d) (puncturedEuclid d) := fun v (hv : v ∈ puncturedEuclid d) h0 ↦ hv (L.injective (by simpa using h0))
  change intRelKronecker _ _ d (intStdThomClass d)
      (intTopRelHomologyMap (euclidToFinC d) (euclidToFinC_mapsTo d) d (intTopRelHomologyMap ⟨L, L.continuous⟩ hL_nz d z)) =
    intMatSign Mmat * intRelKronecker _ _ d (intStdThomClass d)
      (intTopRelHomologyMap (euclidToFinC d) (euclidToFinC_mapsTo d) d z)
  rw [intTopRelHomologyMap_comp_apply (h := eFinC.comp (euclidToFinC d))
      (hh := fun v hv ↦ heFin_nz (euclidToFinC_mapsTo d hv)) (fun _ ↦ rfl),
    ← intTopRelHomologyMap_comp_apply (f := euclidToFinC d) (g := eFinC) (h := eFinC.comp (euclidToFinC d))
      (hf := euclidToFinC_mapsTo d) (hg := heFin_nz) (hh := fun v hv ↦ heFin_nz (euclidToFinC_mapsTo d hv)) (fun _ ↦ rfl),
    intRelKronecker_map eFinC heFin_nz d (intStdThomClass d), hact, map_zsmul, LinearMap.smul_apply, smul_eq_mul]

/-- Local chart homology generator in `H_d(M, M \ {x}; ℤ)` from a chart `e` at `x ∈ e.source`. -/
def intLocalChartGen {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) :
    IntTopRelHomology M ({x}ᶜ : Set M) d :=
  (intChartLocalHomologyEquiv e hx d).symm ((intEuclidLocalHomologyEquivInt d).symm 1)

lemma intLocalChartGen_generates {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source) :
    Function.Bijective (LinearMap.toSpanSingleton ℤ (IntTopRelHomology M ({x}ᶜ : Set M) d)
      (intLocalChartGen e hx)) := by
  have hfac : LinearMap.toSpanSingleton ℤ _ (intLocalChartGen e hx) =
      ((intChartLocalHomologyEquiv e hx d).symm.toLinearMap).comp
        ((intEuclidLocalHomologyEquivInt d).symm.toLinearMap) := LinearMap.ext fun c ↦ by
    change c • (intChartLocalHomologyEquiv e hx d).symm ((intEuclidLocalHomologyEquivInt d).symm 1) =
      (intChartLocalHomologyEquiv e hx d).symm ((intEuclidLocalHomologyEquivInt d).symm c)
    rw [← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one]
  rw [hfac]
  exact (intChartLocalHomologyEquiv e hx d).symm.bijective.comp (intEuclidLocalHomologyEquivInt d).symm.bijective

private lemma excComplSingleton {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set X} {x : X}
    (hx : x ∈ U) : Uᶜ ⊆ interior ({x}ᶜ : Set X) := by
  rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx)

private lemma intTopRelHomology_excision_open_apply' {X : Type} [TopologicalSpace X] {A U : Set X}
    (hU : IsOpen U) (hExc : Uᶜ ⊆ interior A) (k : ℕ) (w : IntTopRelHomology ↥U (Subtype.val ⁻¹' A) k) :
    intTopRelHomology_excision_open hU hExc k w =
      intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h ↦ h) k w := rfl

private lemma intChartLocalHomologyEquiv_excision {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x : M} (hx : x ∈ e.source)
    (hExc : (e.source)ᶜ ⊆ interior ({x}ᶜ : Set M))
    (u : IntTopRelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) d) :
    intChartLocalHomologyEquiv e hx d (intTopRelHomology_excision_open e.open_source hExc d u) =
      intTopRelHomologyMap (A := Subtype.val ⁻¹' ({x}ᶜ : Set M)) (B := puncturedEuclid d)
        ⟨fun a : ↥e.source ↦ e a.1 - e x,
          (e.continuousOn.comp_continuous continuous_subtype_val fun a ↦ a.2).sub continuous_const⟩
        (fun a ha h0 ↦ ha (Set.mem_singleton_iff.mpr (e.injOn a.2 hx (sub_eq_zero.mp h0)))) d u := by
  unfold intChartLocalHomologyEquiv; simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  let τ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) := Homeomorph.subRight (e x)
  let φ : C(↥e.source, ↥(τ '' e.target)) := ⟨fun a ↦ ⟨τ (e a.1), ⟨e a.1, e.map_source a.2, rfl⟩⟩,
    (τ.continuous.comp (e.continuousOn.comp_continuous continuous_subtype_val fun a ↦ a.2)).subtype_mk _⟩
  have hφ : Set.MapsTo φ (Subtype.val ⁻¹' ({x}ᶜ : Set M)) (Subtype.val ⁻¹' puncturedEuclid d) :=
    fun a ha h0 ↦ ha (Set.mem_singleton_iff.mpr (e.injOn a.2 hx (sub_eq_zero.mp h0)))
  change intTopRelHomologyMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h ↦ h) d (intTopRelHomologyMap φ hφ d u) = _
  exact intTopRelHomologyMap_comp_apply (fun _ ↦ rfl) d u

private lemma chartTrans_smooth {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (he₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin d)) M) (he₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source ∧
      HasFDerivAt (e₁.symm.trans e₂) (fderiv ℝ (e₁.symm.trans e₂) (e₁ x)) (e₁ x) := by
  have hx_τ : e₁ x ∈ (e₁.symm.trans e₂).source := ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  have hcd : ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source := by
    simpa [ModelWithCorners.extendCoordChange] using
      (𝓡 d).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas he₁) (IsManifold.subset_maximalAtlas he₂)
  exact ⟨hcd, ((hcd.contDiffAt ((e₁.symm.trans e₂).open_source.mem_nhds hx_τ)).differentiableAt (by simp)).hasFDerivAt⟩

/-- Smooth chart transition changes `intLocalChartGen` by the sign of the Jacobian determinant. -/
private lemma intLocalChartGen_change {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (he₁ : e₁ ∈ atlas (EuclideanSpace ℝ (Fin d)) M) (he₂ : e₂ ∈ atlas (EuclideanSpace ℝ (Fin d)) M)
    {x : M} (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    let L := fderiv ℝ (e₁.symm.trans e₂) (e₁ x)
    let Mmat := LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp
      (L.toLinearMap.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap))
    intLocalChartGen e₁ hx₁ = intMatSign Mmat • intLocalChartGen e₂ hx₂ := by
  intro L Mmat
  obtain ⟨hτ_cd, hτ_diff⟩ := chartTrans_smooth he₁ he₂ hx₁ hx₂
  obtain ⟨_, hinv_diff⟩ := chartTrans_smooth he₂ he₁ hx₂ hx₁
  have hx_τ : e₁ x ∈ (e₁.symm.trans e₂).source := ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  have hτ_x : (e₁.symm.trans e₂) (e₁ x) = e₂ x := by simp [e₁.left_inv hx₁]
  have hcomp_id : ((e₂.symm.trans e₁) ∘ (e₁.symm.trans e₂)) =ᶠ[𝓝 (e₁ x)] id := by
    filter_upwards [(e₁.symm.trans e₂).open_source.mem_nhds hx_τ] with y hy
    have hy2 : e₁.symm y ∈ e₂.source := hy.2
    change e₁ (e₂.symm (e₂ (e₁.symm y))) = y; rw [e₂.left_inv hy2, e₁.right_inv hy.1]
  have hL_left : (fderiv ℝ (e₂.symm.trans e₁) (e₂ x)).comp L = ContinuousLinearMap.id ℝ _ := by
    have h1 := ((hτ_x.symm ▸ hinv_diff).comp (e₁ x) hτ_diff).unique ((hasFDerivAt_id (e₁ x)).congr_of_eventuallyEq hcomp_id)
    rwa [hτ_x] at h1
  have hL_inj : Injective L := fun u v huv ↦ by
    have hu := DFunLike.congr_fun hL_left u; have hv := DFunLike.congr_fun hL_left v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv; rw [← hu, ← hv, huv]
  let Leq : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofBijective L.toLinearMap ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  let τ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦ (e₁.symm.trans e₂) (v + e₁ x) - e₂ x
  have hτ₀_zero : τ₀ 0 = 0 := by simp [τ₀, e₁.left_inv hx₁]
  have hτ₀_diff : HasFDerivAt τ₀ L 0 := by
    have h1 : HasFDerivAt (e₁.symm.trans e₂) L (0 + e₁ x) := by rw [zero_add]; exact hτ_diff
    simpa [τ₀] using (h1.comp (0 : EuclideanSpace ℝ (Fin d)) ((hasFDerivAt_id _).add_const (e₁ x))).sub_const (e₂ x)
  let c : ℝ := (‖Leq.symm.toContinuousLinearMap‖ + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by positivity)
  have hc_bound : ∀ v, c * ‖v‖ ≤ ‖L v‖ := fun v ↦ by
    rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ‖Leq.symm.toContinuousLinearMap‖ + 1)]
    calc ‖v‖ = ‖Leq.symm (Leq v)‖ := (Leq.symm_apply_apply v).symm ▸ rfl
      _ ≤ ‖Leq.symm.toContinuousLinearMap‖ * ‖L v‖ := Leq.symm.toContinuousLinearMap.le_opNorm (L v)
      _ ≤ (‖Leq.symm.toContinuousLinearMap‖ + 1) * ‖L v‖ := by nlinarith [norm_nonneg (L v)]
  have hsmall : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), ‖τ₀ v - L v‖ ≤ (c / 2) * ‖v‖ := by
    filter_upwards [hτ₀_diff.isLittleO.bound (half_pos hc_pos)] with v hv; simpa [hτ₀_zero] using hv
  have hdom : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), v + e₁ x ∈ (e₁.symm.trans e₂).source :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using (e₁.symm.trans e₂).open_source.mem_nhds hx_τ)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp (hsmall.and hdom)
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  let eExcB := intTopRelHomology_excision_open Metric.isOpen_ball
    (excComplSingleton (Metric.mem_ball_self hr_pos : (0 : EuclideanSpace ℝ (Fin d)) ∈ B)) d
  let τB : C(↥B, EuclideanSpace ℝ (Fin d)) := ⟨fun v ↦ τ₀ v.1, (hτ_cd.continuousOn.comp_continuous
    (continuous_subtype_val.add continuous_const) (fun v ↦ (hr_ball v.1 v.2).2)).sub continuous_const⟩
  let LB : C(↥B, EuclideanSpace ℝ (Fin d)) := ⟨fun v ↦ L v.1, L.continuous.comp continuous_subtype_val⟩
  have hτB_nz : Set.MapsTo τB (Subtype.val ⁻¹' puncturedEuclid d) (puncturedEuclid d) := fun v (hv : v.1 ≠ 0) h0 ↦ by
    have : ‖L v.1‖ = ‖τ₀ v.1 - L v.1‖ := by rw [show τ₀ v.1 = 0 from h0, zero_sub, norm_neg]
    linarith [(hr_ball v.1 v.2).1, hc_bound v.1, mul_pos hc_pos (norm_pos_iff.mpr hv)]
  have hLB_nz : Set.MapsTo LB (Subtype.val ⁻¹' puncturedEuclid d) (puncturedEuclid d) :=
    fun v (hv : v.1 ≠ 0) h0 ↦ hv (hL_inj (by simpa [LB] using h0))
  have hH_eq : intTopRelHomologyMap τB hτB_nz d = intTopRelHomologyMap LB hLB_nz d :=
    intEuclidRelHomologyMap_eq_of_pairHomotopy
      ⟨{ toFun := fun ⟨t, v⟩ ↦ (1 - (t : ℝ)) • τB v + (t : ℝ) • LB v
         continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
           (τB.continuous.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul (LB.continuous.comp continuous_snd))
         map_zero_left := fun _ ↦ by simp
         map_one_left := fun _ ↦ by simp },
       fun t v (hv : v.1 ≠ 0) h0 ↦ by
        have hs : (1 - (t : ℝ)) • τ₀ v.1 + (t : ℝ) • L v.1 = L v.1 + (1 - (t : ℝ)) • (τ₀ v.1 - L v.1) := by ext i; simp; ring
        have hnorm_L : ‖L v.1‖ ≤ (c / 2) * ‖v.1‖ := by
          rw [eq_neg_of_add_eq_zero_left (hs.symm.trans h0), norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
          calc (1 - (t : ℝ)) * ‖τ₀ v.1 - L v.1‖ ≤ 1 * ‖τ₀ v.1 - L v.1‖ := mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (norm_nonneg _)
            _ ≤ (c / 2) * ‖v.1‖ := by rw [one_mul]; exact (hr_ball v.1 v.2).1
        linarith [hc_bound v.1, mul_pos hc_pos (norm_pos_iff.mpr hv)]⟩
  obtain ⟨w, hw⟩ := eExcB.surjective ((intEuclidLocalHomologyEquivInt d).symm 1)
  have hcomm_τ : intChartLocalHomologyEquiv e₂ hx₂ d (intLocalChartGen e₁ hx₁) = intTopRelHomologyMap τB hτB_nz d w := by
    let jB : C(↥B, M) := ⟨fun v ↦ e₁.symm (v.1 + e₁ x), e₁.continuousOn_symm.comp_continuous
      (continuous_subtype_val.add continuous_const) (fun v ↦ (hr_ball v.1 v.2).2.1)⟩
    let ι₁ : C(↥B, ↥e₁.source) := ⟨fun v ↦ ⟨jB v, e₁.map_target (hr_ball v.1 v.2).2.1⟩, jB.continuous.subtype_mk _⟩
    let ι₂ : C(↥B, ↥e₂.source) := ⟨fun v ↦ ⟨jB v, (hr_ball v.1 v.2).2.2⟩, jB.continuous.subtype_mk _⟩
    have hι₁_nz : Set.MapsTo ι₁ (Subtype.val ⁻¹' puncturedEuclid d) (Subtype.val ⁻¹' ({x}ᶜ : Set M)) :=
      fun v (hv : v.1 ≠ 0) hEq ↦ hv <| by
        have h1 : e₁ (e₁.symm (v.1 + e₁ x)) = e₁ x := congrArg e₁ (Set.mem_singleton_iff.mp hEq)
        rw [e₁.right_inv (hr_ball v.1 v.2).2.1] at h1; exact add_right_cancel (h1.trans (zero_add _).symm)
    have hι₂_nz : Set.MapsTo ι₂ (Subtype.val ⁻¹' puncturedEuclid d) (Subtype.val ⁻¹' ({x}ᶜ : Set M)) := hι₁_nz
    have hstep1 : intLocalChartGen e₁ hx₁ =
        intTopRelHomology_excision_open e₁.open_source (excComplSingleton hx₁) d (intTopRelHomologyMap ι₁ hι₁_nz d w) := by
      apply (intChartLocalHomologyEquiv e₁ hx₁ d).injective
      rw [intLocalChartGen, LinearEquiv.apply_symm_apply, ← hw, intChartLocalHomologyEquiv_excision]
      exact (intTopRelHomologyMap_comp_apply (h := ⟨Subtype.val, continuous_subtype_val⟩) (hh := fun _ h ↦ h)
        (fun v ↦ by change e₁ (e₁.symm (v.1 + e₁ x)) - e₁ x = v.1
                    rw [e₁.right_inv (hr_ball v.1 v.2).2.1, add_sub_cancel_right]) d w).symm
    have hstep2 : intTopRelHomology_excision_open e₁.open_source (excComplSingleton hx₁) d (intTopRelHomologyMap ι₁ hι₁_nz d w) =
        intTopRelHomology_excision_open e₂.open_source (excComplSingleton hx₂) d (intTopRelHomologyMap ι₂ hι₂_nz d w) := by
      rw [intTopRelHomology_excision_open_apply', intTopRelHomology_excision_open_apply']
      exact (intTopRelHomologyMap_comp_apply (h := jB) (hh := hι₁_nz) (fun _ ↦ rfl) d w).trans
        (intTopRelHomologyMap_comp_apply (h := jB) (hh := hι₁_nz) (fun _ ↦ rfl) d w).symm
    rw [hstep1, hstep2, intChartLocalHomologyEquiv_excision]
    exact intTopRelHomologyMap_comp_apply (h := τB) (hh := hτB_nz) (fun _ ↦ rfl) d w
  apply (intChartLocalHomologyEquiv e₂ hx₂ d).injective
  rw [map_zsmul, hcomm_τ, intLocalChartGen, LinearEquiv.apply_symm_apply, LinearMap.congr_fun hH_eq w]
  have hLB_fact : intTopRelHomologyMap LB hLB_nz d w =
      intTopRelHomologyMap ⟨Leq, Leq.continuous⟩ (A := puncturedEuclid d) (B := puncturedEuclid d)
        (fun v (hv : v ∈ puncturedEuclid d) h0 ↦ hv (Leq.injective (by simpa using h0))) d (eExcB w) :=
    (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' puncturedEuclid d) (B := puncturedEuclid d)
      (C := puncturedEuclid d) (f := ⟨Subtype.val, continuous_subtype_val⟩) (g := ⟨Leq, Leq.continuous⟩) (h := LB)
      (hf := fun _ h ↦ h) (hg := fun v (hv : v ∈ puncturedEuclid d) h0 ↦ hv (Leq.injective (by simpa using h0)))
      (hh := hLB_nz) (fun _ ↦ rfl) d w).symm
  rw [hLB_fact, hw, intEuclidRelHomologyMap_linearEquiv Leq]; rfl

/-- Chart-independence of `(O.sign i : ℤ) • intLocalChartGen (O.chart i) hxi`. -/
lemma orientedAtlas_intLocalChartGen_compat {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) (i j : O.ι) {x : M}
    (hxi : x ∈ (O.chart i).source) (hxj : x ∈ (O.chart j).source) :
    (O.sign i : ℤ) • intLocalChartGen (O.chart i) hxi =
      (O.sign j : ℤ) • intLocalChartGen (O.chart j) hxj := by
  have hchg := intLocalChartGen_change (O.mem_atlas i) (O.mem_atlas j) hxi hxj; dsimp only at hchg
  have hpos := O.oriented i j (O.chart i x) (mem_extendCoordChange_source hxi hxj)
  rw [show fderivWithin ℝ ((𝓡 d).extendCoordChange (O.chart i) (O.chart j)) (Set.range (𝓡 d)) (O.chart i x) =
      fderiv ℝ ((O.chart i).symm.trans (O.chart j)) (O.chart i x) by
    rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl] at hpos
  have hsign : intMatSign (LinearMap.toMatrix' ((EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.comp
      ((fderiv ℝ ((O.chart i).symm.trans (O.chart j)) (O.chart i x)).toLinearMap.comp
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearMap))) = (O.sign i : ℤ) * (O.sign j : ℤ) :=
    intMatSign_eq_units_mul ((det_toMatrix'_conj_eucEquiv _).symm ▸ hpos)
  rw [hchg, hsign, smul_smul, show (O.sign i : ℤ) * ((O.sign i : ℤ) * (O.sign j : ℤ)) = (O.sign j : ℤ) by
    calc (O.sign i : ℤ) * ((O.sign i : ℤ) * (O.sign j : ℤ))
        = ((O.sign i : ℤ) * (O.sign i : ℤ)) * (O.sign j : ℤ) := by ring
      _ = (O.sign j : ℤ) := by rw [units_int_mul_self, one_mul]]

/-- Within a single chart `e`, the local generators on a small ball around `x₀` are compatible. -/
private lemma intLocalChartGen_ball_compat {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x₀ : M} (hx₀ : x₀ ∈ e.source) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : x₀ ∈ U) (hUsub : U ⊆ e.source),
      ∃ α : IntTopRelHomology M Uᶜ d,
        ∀ y (hy : y ∈ U), intLocalRestrictMap y hy d α = intLocalChartGen e (hUsub hy) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source hx₀)
  let L : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (e x₀) (ε / 2)
  have hLU : L ⊆ e.target := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  let K : Set M := e.symm '' L
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hLU)
  have hKU : K ⊆ e.source := by rintro _ ⟨v, hv, rfl⟩; exact e.map_target (hLU hv)
  have heK : e '' K = L := Set.ext fun v ↦ ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [e.right_inv (hLU hw)],
    fun hv ↦ ⟨e.symm v, ⟨v, hv, rfl⟩, e.right_inv (hLU hv)⟩⟩
  have he_mem : ∀ {p : M}, p ∈ K → e p ∈ L := by rintro _ ⟨v, hv, rfl⟩; rwa [e.right_inv (hLU hv)]
  have hx₀K : x₀ ∈ K := ⟨e x₀, Metric.mem_closedBall_self (half_pos hε).le, e.left_inv hx₀⟩
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e x₀) (ε / 2)
  have hUK : U ⊆ K := fun y hy ↦ ⟨e y, Metric.ball_subset_closedBall hy.2, e.left_inv hy.1⟩
  obtain ⟨αK, hαK⟩ := (intRelHomology_chart_convex_iso_point e hKc hKU
    (heK.symm ▸ convex_closedBall _ _) hx₀K d).2 (intLocalChartGen e hx₀)
  let α : IntTopRelHomology M Uᶜ d := intTopRelHomologyMap (ContinuousMap.id M) (Set.compl_subset_compl.mpr hUK) d αK
  refine ⟨U, e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hx₀, Metric.mem_ball_self (half_pos hε)⟩, inter_subset_left, α, fun y hy ↦ ?_⟩
  rw [show intLocalRestrictMap y hy d α = intLocalRestrictMap y (hUK hy) d αK from intTopRelHomologyMap_comp_apply (fun _ ↦ rfl) d αK]
  apply (intChartLocalHomologyEquiv e hy.1 d).injective
  rw [intLocalChartGen, LinearEquiv.apply_symm_apply, show (intEuclidLocalHomologyEquivInt d).symm 1 =
    intChartLocalHomologyEquiv e hx₀ d (intLocalRestrictMap x₀ hx₀K d αK) from by rw [hαK, intLocalChartGen, LinearEquiv.apply_symm_apply]]
  have hExcK : (e.source)ᶜ ⊆ interior (Kᶜ : Set M) := by
    rw [hKc.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr hKU
  obtain ⟨w, rfl⟩ := (intTopRelHomology_excision_open e.open_source hExcK d).surjective αK
  let eC : C(↥e.source, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun u ↦ e u.1, e.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2⟩
  have heCK : Set.MapsTo eC (Subtype.val ⁻¹' Kᶜ) Lᶜ := fun u hu hmem ↦ hu ⟨e u.1, hmem, e.left_inv u.2⟩
  let β : IntTopRelHomology (EuclideanSpace ℝ (Fin d)) Lᶜ d := intTopRelHomologyMap eC heCK d w
  let T (z₀ : EuclideanSpace ℝ (Fin d)) : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) :=
    ⟨fun z ↦ z - z₀, continuous_id.sub continuous_const⟩
  have hT_nz : ∀ {z₀ : EuclideanSpace ℝ (Fin d)}, z₀ ∈ L → Set.MapsTo (T z₀) Lᶜ (puncturedEuclid d) :=
    fun hz₀ z hz h0 ↦ hz ((sub_eq_zero.mp h0) ▸ hz₀)
  have hchart_eq : ∀ (p : M) (hp : p ∈ K),
      intChartLocalHomologyEquiv e (hKU hp) d (intLocalRestrictMap p hp d (intTopRelHomology_excision_open e.open_source hExcK d w)) =
      intTopRelHomologyMap (T (e p)) (hT_nz (he_mem hp)) d β := fun p hp ↦ by
    have hsubP : Set.MapsTo (ContinuousMap.id ↥e.source) (Subtype.val ⁻¹' Kᶜ) (Subtype.val ⁻¹' ({p}ᶜ : Set M)) :=
      fun _ h hEq ↦ h (Set.mem_singleton_iff.mp hEq ▸ hp)
    have hcomm : intLocalRestrictMap p hp d (intTopRelHomology_excision_open e.open_source hExcK d w) =
        intTopRelHomology_excision_open e.open_source (excComplSingleton (hKU hp)) d
          (intTopRelHomologyMap (ContinuousMap.id ↥e.source) hsubP d w) := by
      rw [intTopRelHomology_excision_open_apply', intTopRelHomology_excision_open_apply']; dsimp only [intLocalRestrictMap]
      let jS : C(↥e.source, M) := ⟨Subtype.val, continuous_subtype_val⟩
      exact (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Kᶜ) (C := ({p}ᶜ : Set M))
          (f := jS) (g := ContinuousMap.id M) (h := jS) (hf := fun _ h ↦ h)
          (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hp)) (hh := fun _ h ↦ hsubP h) (fun _ ↦ rfl) d w).trans
        (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' ({p}ᶜ : Set M))
          (C := ({p}ᶜ : Set M)) (f := ContinuousMap.id ↥e.source) (g := jS) (h := jS)
          (hf := hsubP) (hg := fun _ h ↦ h) (hh := fun _ h ↦ hsubP h) (fun _ ↦ rfl) d w).symm
    rw [hcomm, intChartLocalHomologyEquiv_excision]
    exact (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Subtype.val ⁻¹' ({p}ᶜ : Set M))
        (C := puncturedEuclid d) (h := (T (e p)).comp eC) (hh := fun u hu ↦ hT_nz (he_mem hp) (heCK hu)) (fun _ ↦ rfl) d w).trans
      (intTopRelHomologyMap_comp_apply (A := Subtype.val ⁻¹' Kᶜ) (B := Lᶜ) (C := puncturedEuclid d)
        (f := eC) (g := T (e p)) (h := (T (e p)).comp eC) (hf := heCK) (hg := hT_nz (he_mem hp))
        (hh := fun u hu ↦ hT_nz (he_mem hp) (heCK hu)) (fun _ ↦ rfl) d w).symm
  rw [hchart_eq y (hUK hy), hchart_eq x₀ hx₀K]
  exact LinearMap.congr_fun (intEuclidRelHomologyMap_eq_of_pairHomotopy
    ⟨{ toFun := fun ⟨t, z⟩ ↦ z - ((1 - (t : ℝ)) • e y + (t : ℝ) • e x₀)
       continuous_toFun := continuous_snd.sub (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
         continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
       map_zero_left := fun _ ↦ by simp [T]
       map_one_left := fun _ ↦ by simp [T] },
     fun t z (hz : z ∈ Lᶜ) h0 ↦ hz <| (sub_eq_zero.mp h0) ▸ convex_closedBall (e x₀) (ε / 2)
       (he_mem (hUK hy)) (he_mem hx₀K) (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))⟩) β

/-- Bridge 2: Any `O : OrientedAtlas (𝓡 d) M` on a Hausdorff smooth `d`-manifold induces an
`IntManifoldOrientation d M` selecting `(O.sign i : ℤ) • intLocalChartGen (O.chart i)` in each chart. -/
def orientedAtlasToIntManifoldOrientation {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) : IntManifoldOrientation d M where
  localGen x := (O.sign (O.covers x).choose : ℤ) •
    intLocalChartGen (O.chart (O.covers x).choose) (O.covers x).choose_spec
  generates x := by
    let g := intLocalChartGen (O.chart (O.covers x).choose) (O.covers x).choose_spec
    have hfac : (LinearMap.toSpanSingleton ℤ _ ((O.sign (O.covers x).choose : ℤ) • g) : ℤ → _) =
        (LinearMap.toSpanSingleton ℤ _ g) ∘ (fun c : ℤ ↦ c * (O.sign (O.covers x).choose : ℤ)) :=
      funext fun c ↦ by change c • ((O.sign (O.covers x).choose : ℤ) • g) = (c * (O.sign (O.covers x).choose : ℤ)) • g; rw [mul_smul]
    rw [hfac]
    have hunit_bij : Function.Bijective (fun c : ℤ ↦ c * (O.sign (O.covers x).choose : ℤ)) := by
      rcases Int.units_eq_one_or (O.sign (O.covers x).choose) with h | h <;> rw [h]
      · simpa [Function.id_def] using Function.bijective_id (α := ℤ)
      · simpa using neg_involutive.bijective
    exact (intLocalChartGen_generates _ _).comp hunit_bij
  local_compat x₀ := by
    obtain ⟨i, hxi⟩ := O.covers x₀
    obtain ⟨U, hU, hx₀U, hUsub, α, hα⟩ := intLocalChartGen_ball_compat (O.chart i) hxi
    refine ⟨U, hU, hx₀U, (O.sign i : ℤ) • α, fun y hy ↦ ?_⟩
    rw [map_zsmul, hα y hy]
    exact (orientedAtlas_intLocalChartGen_compat O (O.covers y).choose i (O.covers y).choose_spec (hUsub hy)).symm

/-- In any chart `O.chart i`, the induced `IntManifoldOrientation` local generator equals
`(O.sign i : ℤ) • intLocalChartGen (O.chart i) hx`. -/
lemma orientedAtlasToIntManifoldOrientation_localGen_eq_chart {d : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] (O : OrientedAtlas (𝓡 d) M) (i : O.ι) {x : M}
    (hx : x ∈ (O.chart i).source) :
    (orientedAtlasToIntManifoldOrientation O).localGen x = (O.sign i : ℤ) • intLocalChartGen (O.chart i) hx :=
  orientedAtlas_intLocalChartGen_compat O (O.covers x).choose i (O.covers x).choose_spec hx

/-- Orientation reversal on `OrientedAtlas (𝓡 d) M` maps directly to `IntManifoldOrientation.reverse`. -/
theorem orientedAtlasToIntManifoldOrientation_neg {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (O : OrientedAtlas (𝓡 d) M) :
    orientedAtlasToIntManifoldOrientation O.neg = (orientedAtlasToIntManifoldOrientation O).reverse := by
  have hgen : (orientedAtlasToIntManifoldOrientation O.neg).localGen =
      (orientedAtlasToIntManifoldOrientation O).reverse.localGen := by
    funext x; obtain ⟨i, hxi⟩ := O.covers x
    rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart O.neg i hxi]
    change _ = -(orientedAtlasToIntManifoldOrientation O).localGen x
    rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart O i hxi]; simp [OrientedAtlas.neg]; rfl
  cases h1 : orientedAtlasToIntManifoldOrientation O.neg; cases h2 : (orientedAtlasToIntManifoldOrientation O).reverse
  rw [h1, h2] at hgen; simp only at hgen; subst hgen; rfl

end ManifoldHomologyBridge

end SymmetryPhysics.Topology.GeometricBordism
