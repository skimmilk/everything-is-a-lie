/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCollaredBoundary
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.OrientedAtlasCohomologyBridges
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ManifoldSignature

/-!
# Operations on Integral Manifold Orientations and Chart Compatibility

Provides functorial operations on `IntManifoldOrientation d M` and chart-level local generator
identities:

1. `IntManifoldOrientation.smulUnit` and `IntManifoldOrientation.comapHomeo`: unit scaling and
   homeomorphism pullback of integral manifold orientations, with
   `intManifoldFundamentalClass_comapHomeo` and `manifoldSignature_comapHomeo`.
2. `intLocalChartGen_change_of_pos`, `intLocalChartGen_local_compat`: chart-change sign identity
   and local compatibility for `intLocalChartGen e` on arbitrary smooth charts.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold CategoryTheory Opposite
open scoped Classical ContDiff BigOperators TensorProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

/-! ### 1. Unit Scaling and Homeomorphism Pullback -/

section OrientationOps

/-- Scale an integral manifold orientation by a unit `ε : ℤˣ` (`1 ↦ O`, `-1 ↦ O.reverse`). -/
def IntManifoldOrientation.smulUnit {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (ε : ℤˣ) (O : IntManifoldOrientation d M) :
    IntManifoldOrientation d M :=
  if ε = 1 then O else O.reverse

lemma IntManifoldOrientation.smulUnit_localGen {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (ε : ℤˣ) (O : IntManifoldOrientation d M) (x : M) :
    (O.smulUnit ε).localGen x = (ε : ℤ) • O.localGen x := by
  unfold IntManifoldOrientation.smulUnit
  rcases Int.units_eq_one_or ε with h | h <;> rw [h]
  · simp
  · rw [if_neg (by decide : (-1 : ℤˣ) ≠ 1)]
    change -O.localGen x = (-1 : ℤ) • O.localGen x; rw [neg_one_zsmul]

/-- Pull back an integral manifold orientation along a homeomorphism `φ : X ≃ₜ Y`. -/
def IntManifoldOrientation.comapHomeo {d : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    (O : IntManifoldOrientation d Y) (φ : X ≃ₜ Y) : IntManifoldOrientation d X := by
  have hφ_pt : ∀ x : X, ∀ u : X, u ∈ ({x}ᶜ : Set X) ↔ φ u ∈ ({φ x}ᶜ : Set Y) :=
    fun x u => not_congr ⟨fun h => congrArg φ h, fun h => φ.injective h⟩
  let eLoc (x : X) := intTopRelHomologyEquivOfPairHomeomorph φ (hφ_pt x) d
  refine ⟨fun x => (eLoc x).symm (O.localGen (φ x)), fun x => ?_, fun x => ?_⟩
  · have hfac : (LinearMap.toSpanSingleton ℤ _ ((eLoc x).symm (O.localGen (φ x))) : ℤ → _) =
        (eLoc x).symm ∘ LinearMap.toSpanSingleton ℤ _ (O.localGen (φ x)) :=
      funext fun c => by change c • (eLoc x).symm _ = (eLoc x).symm (c • _); rw [map_zsmul]
    rw [hfac]; exact (eLoc x).symm.bijective.comp (O.generates (φ x))
  · obtain ⟨V, hV, hφxV, α, hα⟩ := O.local_compat (φ x)
    let U : Set X := φ ⁻¹' V
    have hφU : ∀ u : X, u ∈ Uᶜ ↔ φ u ∈ Vᶜ := fun _ => Iff.rfl
    let eU := intTopRelHomologyEquivOfPairHomeomorph (A := Uᶜ) (B := Vᶜ) φ hφU d
    refine ⟨U, hV.preimage φ.continuous, hφxV, eU.symm α, fun y hy => (eLoc y).injective ?_⟩
    rw [(eLoc y).apply_symm_apply]
    have hcomm : ∀ β : IntTopRelHomology X Uᶜ d,
        eLoc y (intLocalRestrictMap y hy d β) = intLocalRestrictMap (φ y) hy d (eU β) := fun β => by
      dsimp only [eLoc, eU, intLocalRestrictMap]
      let φC : C(X, Y) := ⟨φ, φ.continuous⟩
      have hφy : Set.MapsTo φC Uᶜ ({φ y}ᶜ : Set Y) :=
        fun u hu hEq => hu ((φ.injective (Set.mem_singleton_iff.mp hEq)) ▸ hy)
      exact (intTopRelHomologyMap_comp_apply (A := Uᶜ) (B := ({y}ᶜ : Set X)) (C := ({φ y}ᶜ : Set Y))
          (f := ContinuousMap.id X) (g := φC) (h := φC) (hf := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy))
          (hg := fun u hu => (hφ_pt y u).mp hu) (hh := hφy) (fun _ => rfl) d β).trans
        (intTopRelHomologyMap_comp_apply (A := Uᶜ) (B := Vᶜ) (C := ({φ y}ᶜ : Set Y))
          (f := φC) (g := ContinuousMap.id Y) (h := φC) (hf := fun u hu => (hφU u).mp hu)
          (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy)) (hh := hφy) (fun _ => rfl) d β).symm
    rw [hcomm, eU.apply_symm_apply]; exact hα (φ y) hy

lemma intManifoldFundamentalClass_comapHomeo {d : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin d)) X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    (O : IntManifoldOrientation d Y) (φ : X ≃ₜ Y) :
    intTopHomologyMap ⟨φ, φ.continuous⟩ d (intManifoldFundamentalClass d X (O.comapHomeo φ)) =
      intManifoldFundamentalClass d Y O := by
  refine intManifoldFundamentalClass_unique fun y => ?_
  have haux : ∀ (x : X) (hx : φ x = y),
      intLocalHomologyMap Y y d (intTopHomologyMap ⟨φ, φ.continuous⟩ d (intManifoldFundamentalClass d X (O.comapHomeo φ))) =
        O.localGen y := by
    rintro x rfl
    have hφ_pt : ∀ u : X, u ∈ ({x}ᶜ : Set X) ↔ φ u ∈ ({φ x}ᶜ : Set Y) :=
      fun u => not_congr ⟨fun h => congrArg φ h, fun h => φ.injective h⟩
    have hcomm : intLocalHomologyMap Y (φ x) d (intTopHomologyMap ⟨φ, φ.continuous⟩ d (intManifoldFundamentalClass d X (O.comapHomeo φ))) =
        intTopRelHomologyEquivOfPairHomeomorph φ hφ_pt d
          (intLocalHomologyMap X x d (intManifoldFundamentalClass d X (O.comapHomeo φ))) := by
      generalize intManifoldFundamentalClass d X (O.comapHomeo φ) = z; exact Quotient.inductionOn' z fun _ => rfl
    rw [hcomm, intLocalHomologyMap_fundamentalClass]
    exact (intTopRelHomologyEquivOfPairHomeomorph φ hφ_pt d).apply_symm_apply (O.localGen (φ x))
  exact haux (φ.symm y) (φ.apply_symm_apply y)

lemma manifoldSignature_comapHomeo {k : ℕ} {X Y : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) Y]
    (O : IntManifoldOrientation (4 * k) Y) (φ : X ≃ₜ Y) :
    manifoldSignature k X (O.comapHomeo φ) = manifoldSignature k Y O := by
  have : Module.Finite ℝ (RealCohomology X (2 * k)) := realCohomology_finite (4 * k) X (O.comapHomeo φ) (2 * k)
  have : Module.Finite ℝ (RealCohomology Y (2 * k)) := realCohomology_finite (4 * k) Y O (2 * k)
  let eC : IntTopCohomology Y (2 * k) ≃ₗ[ℤ] IntTopCohomology X (2 * k) := (intTopCohomologyEquivOfHomeomorph φ (2 * k)).symm
  let eR : RealCohomology Y (2 * k) ≃ₗ[ℝ] RealCohomology X (2 * k) :=
    LinearEquiv.ofLinearMap (mapRealTensor eC.toLinearMap) (mapRealTensor eC.symm.toLinearMap)
      (LinearMap.ext fun u => TensorProduct.induction_on u (by simp)
        (fun r a => by change r ⊗ₜ[ℤ] eC (eC.symm a) = r ⊗ₜ[ℤ] a; rw [eC.apply_symm_apply])
        (fun _ _ h1 h2 => by simp [map_add, h1, h2]))
      (LinearMap.ext fun u => TensorProduct.induction_on u (by simp)
        (fun r a => by change r ⊗ₜ[ℤ] eC.symm (eC a) = r ⊗ₜ[ℤ] a; rw [eC.symm_apply_apply])
        (fun _ _ h1 h2 => by simp [map_add, h1, h2]))
  have hNat : ∀ (a b : IntTopCohomology Y (2 * k)) (μ : IntTopHomology X (4 * k)),
      intHomologyKronecker (topSSet Y) (2 * k + 2 * k) (intCup (topSSet Y) a b)
        (intHomologyCast (topSSet Y) (by omega : 4 * k = 2 * k + 2 * k) (intTopHomologyMap ⟨φ, φ.continuous⟩ (4 * k) μ)) =
      intHomologyKronecker (topSSet X) (2 * k + 2 * k)
        (intCup (topSSet X) (intTopCohomologyMap ⟨φ, φ.continuous⟩ (2 * k) a) (intTopCohomologyMap ⟨φ, φ.continuous⟩ (2 * k) b))
        (intHomologyCast (topSSet X) (by omega : 4 * k = 2 * k + 2 * k) μ) := fun a b μ => by
    have hcast : ∀ {m n : ℕ} (h : m = n) (z : IntTopHomology X m),
        intHomologyCast (topSSet Y) h (intTopHomologyMap ⟨φ, φ.continuous⟩ m z) =
          intTopHomologyMap ⟨φ, φ.continuous⟩ n (intHomologyCast (topSSet X) h z) := by rintro _ _ rfl _; rfl
    rw [hcast]
    generalize intHomologyCast (topSSet X) (by omega : 4 * k = 2 * k + 2 * k) μ = z
    exact Quotient.inductionOn₃' a b z fun α β c => by
      change intHomologyKronecker (topSSet Y) _ (intCup _ (intCohomologyMk _ _ α) (intCohomologyMk _ _ β))
          (intHomologyMk _ _ ⟨intChainMap (topSSetMap ⟨φ, φ.continuous⟩) _ c.1, _⟩) =
        intHomologyKronecker (topSSet X) _ (intCup _ (intCohomologyMk _ _ _) (intCohomologyMk _ _ _)) (intHomologyMk _ _ c)
      rw [intCup_mk, intCup_mk, intHomologyKronecker_mk, intHomologyKronecker_mk, intKronecker_chainMap]; rfl
  have hPair : ∀ a b : IntTopCohomology Y (2 * k),
      intIntersectionPairing k X (O.comapHomeo φ) (eC a) (eC b) = intIntersectionPairing k Y O a b := fun a b => by
    rw [intIntersectionPairing_apply, intIntersectionPairing_apply, ← intManifoldFundamentalClass_comapHomeo O φ]
    exact (hNat a b _).symm
  have hForm : ∀ u v : RealCohomology Y (2 * k),
      realIntersectionForm k X (O.comapHomeo φ) (eR u) (eR v) = realIntersectionForm k Y O u v := fun u v => by
    refine TensorProduct.induction_on u (by simp) (fun r₁ a => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    refine TensorProduct.induction_on v (by simp) (fun r₂ b => ?_) (fun _ _ h1 h2 => by simp [map_add, h1, h2])
    change realIntersectionForm k X (O.comapHomeo φ) (r₁ ⊗ₜ[ℤ] eC a) (r₂ ⊗ₜ[ℤ] eC b) = _
    rw [realIntersectionForm_tmul, realIntersectionForm_tmul, hPair]
  obtain ⟨P, N, hPN⟩ := exists_isPosNegSplitting (realIntersectionForm k Y O)
    (realIntersectionForm_symm_nondegenerate k Y O).1 (realIntersectionForm_symm_nondegenerate k Y O).2
  have hPNX : IsPosNegSplitting (realIntersectionForm k X (O.comapHomeo φ)) (P.map eR.toLinearMap) (N.map eR.toLinearMap) :=
    ⟨⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨⟨p, hp, hpx⟩, ⟨n, hn, hnx⟩⟩ => by
        have h0 : p = 0 := (Submodule.eq_bot_iff _).mp hPN.1.inf_eq_bot p ⟨hp, eR.injective (hpx.trans hnx.symm) ▸ hn⟩
        rw [← hpx, h0, map_zero]; rfl),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by
        obtain ⟨p, hp, n, hn, hsum⟩ := Submodule.mem_sup.mp (hPN.1.sup_eq_top.symm ▸ Submodule.mem_top : eR.symm x ∈ P ⊔ N)
        exact (by rw [← map_add, hsum, eR.apply_symm_apply] : eR p + eR n = x) ▸ Submodule.add_mem_sup ⟨p, hp, rfl⟩ ⟨n, hn, rfl⟩)⟩,
     fun x ⟨p, hp, hpx⟩ hx0 => by
       rw [← hpx]; change 0 < realIntersectionForm k X (O.comapHomeo φ) (eR p) (eR p); rw [hForm]
       exact hPN.2.1 p hp fun hp0 => hx0 (by rw [← hpx, hp0, map_zero]),
     fun x ⟨n, hn, hnx⟩ hx0 => by
       rw [← hnx]; change realIntersectionForm k X (O.comapHomeo φ) (eR n) (eR n) < 0; rw [hForm]
       exact hPN.2.2 n hn fun hn0 => hx0 (by rw [← hnx, hn0, map_zero])⟩
  dsimp only [manifoldSignature]
  rw [bilinSignature_eq_of_splitting _ _ hPNX, bilinSignature_eq_of_splitting _ _ hPN,
    (eR.submoduleMap P).symm.finrank_eq, (eR.submoduleMap N).symm.finrank_eq]

end OrientationOps

/-! ### 2. Chart-Change Sign and Local Compatibility for `intLocalChartGen` -/

section ChartLocalGen

private def restrictChartOpen {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)))
    {W : Set M} (hW : IsOpen W) (hWe : W ⊆ e.source) (w₀ : ↥W) :
    OpenPartialHomeomorph ↥W (EuclideanSpace ℝ (Fin d)) :=
  let U : Set (EuclideanSpace ℝ (Fin d)) := e '' W
  have hU_eq : U = e.target ∩ e.symm ⁻¹' W := Set.ext fun y =>
    ⟨fun ⟨x, hxW, hxy⟩ => ⟨hxy ▸ e.map_source (hWe hxW), by change e.symm y ∈ W; rw [← hxy, e.left_inv (hWe hxW)]; exact hxW⟩,
     fun ⟨hyT, hyW⟩ => ⟨e.symm y, hyW, e.right_inv hyT⟩⟩
  have hU : IsOpen U := hU_eq ▸ e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  { toFun := fun w => e w.1
    invFun := fun y => if hy : y ∈ U then ⟨e.symm y, by rcases hy with ⟨x, hxW, rfl⟩; rwa [e.left_inv (hWe hxW)]⟩ else w₀
    source := Set.univ, target := U
    map_source' := fun w _ => ⟨w.1, w.2, rfl⟩, map_target' := fun _ _ => Set.mem_univ _
    left_inv' := fun w _ => by have hw : e w.1 ∈ U := ⟨w.1, w.2, rfl⟩; simp only [dif_pos hw]; exact Subtype.ext (e.left_inv (hWe w.2))
    right_inv' := fun y hy => by simp only [dif_pos hy]; rcases hy with ⟨x, hxW, rfl⟩; rw [e.left_inv (hWe hxW)]
    open_source := isOpen_univ, open_target := hU
    continuousOn_toFun := (e.continuousOn.comp_continuous continuous_subtype_val fun w => hWe w.2).continuousOn
    continuousOn_invFun := by
      refine continuousOn_iff_continuous_domRestrict.mpr ?_
      have h1 : Continuous (fun y : ↥U => (⟨e.symm y.1, by rcases y.2 with ⟨x, hxW, hx⟩; rw [← hx, e.left_inv (hWe hxW)]; exact hxW⟩ : ↥W)) :=
        (e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => by rcases y.2 with ⟨x, hxW, hx⟩; rw [← hx]; exact e.map_source (hWe hxW)).subtype_mk _
      exact h1.congr fun y => by change _ = if hy : y.1 ∈ U then _ else w₀; simp [y.2] }

/-- Two smooth charts on `M` with transition determinant sign `ε` at `x₀` have local chart
generators differing by `ε : ℤˣ`. -/
lemma intLocalChartGen_change_of_pos {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    {e₁ e₂ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))}
    (h12 : ContDiffOn ℝ ∞ (e₁.symm.trans e₂) (e₁.symm.trans e₂).source)
    (h21 : ContDiffOn ℝ ∞ (e₂.symm.trans e₁) (e₂.symm.trans e₁).source)
    {x₀ : M} (hx₁ : x₀ ∈ e₁.source) (hx₂ : x₀ ∈ e₂.source) (ε : ℤˣ)
    (hdet : 0 < (ε : ℝ) * (fderiv ℝ (e₁.symm.trans e₂) (e₁ x₀)).det) :
    intLocalChartGen e₁ hx₁ = (ε : ℤ) • intLocalChartGen e₂ hx₂ := by
  let S : Set M := e₁.source ∩ e₂.source
  have hfd_cont : ContinuousOn (fun y : M => (ε : ℝ) * (fderiv ℝ (e₁.symm.trans e₂) (e₁ y)).det) S :=
    continuousOn_const.mul ((ContinuousLinearMap.continuous_det.comp_continuousOn
      ((h12.fderiv_of_isOpen (m := ∞) (e₁.symm.trans e₂).open_source (by simp)).continuousOn)).comp
      (e₁.continuousOn.mono Set.inter_subset_left) fun y hy =>
        ⟨e₁.map_source hy.1, by change e₁.symm (e₁ y) ∈ e₂.source; rw [e₁.left_inv hy.1]; exact hy.2⟩)
  let W : Set M := S ∩ (fun y => (ε : ℝ) * (fderiv ℝ (e₁.symm.trans e₂) (e₁ y)).det) ⁻¹' Ioi 0
  have hW : IsOpen W := hfd_cont.isOpen_inter_preimage (e₁.open_source.inter e₂.open_source) isOpen_Ioi
  have hx₀W : x₀ ∈ W := ⟨⟨hx₁, hx₂⟩, hdet⟩
  let w₀ : ↥W := ⟨x₀, hx₀W⟩
  let e₁W := restrictChartOpen e₁ hW (Set.inter_subset_left.trans Set.inter_subset_left) w₀
  let e₂W := restrictChartOpen e₂ hW (Set.inter_subset_left.trans Set.inter_subset_right) w₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥W :=
    { atlas := {e₁W, e₂W}, chartAt := fun _ => e₁W, mem_chart_source := fun _ => Set.mem_univ _, chart_mem_atlas := fun _ => Set.mem_insert _ _ }
  have htrans12 : ∀ v ∈ e₁W.target, (e₁W.symm.trans e₂W) v = (e₁.symm.trans e₂) v := fun v hv => by
    have hv' : v ∈ e₁ '' W := hv; change e₂ (if hy : v ∈ e₁ '' W then _ else w₀).1 = e₂ (e₁.symm v); rw [dif_pos hv']
  have htrans21 : ∀ v ∈ e₂W.target, (e₂W.symm.trans e₁W) v = (e₂.symm.trans e₁) v := fun v hv => by
    have hv' : v ∈ e₂ '' W := hv; change e₁ (if hy : v ∈ e₂ '' W then _ else w₀).1 = e₁ (e₂.symm v); rw [dif_pos hv']
  have hCD12 : ContDiffOn ℝ ∞ (e₁W.symm.trans e₂W) (e₁W.symm.trans e₂W).source := by
    rw [show (e₁W.symm.trans e₂W).source = e₁W.target by ext v; simp [e₁W, e₂W, restrictChartOpen]]
    exact (h12.mono (by rintro _ ⟨x, hxW, rfl⟩; exact ⟨e₁.map_source hxW.1.1, by change e₁.symm (e₁ x) ∈ e₂.source; rw [e₁.left_inv hxW.1.1]; exact hxW.1.2⟩)).congr htrans12
  have hCD21 : ContDiffOn ℝ ∞ (e₂W.symm.trans e₁W) (e₂W.symm.trans e₁W).source := by
    rw [show (e₂W.symm.trans e₁W).source = e₂W.target by ext v; simp [e₁W, e₂W, restrictChartOpen]]
    exact (h21.mono (by rintro _ ⟨x, hxW, rfl⟩; exact ⟨e₂.map_source hxW.1.2, by change e₂.symm (e₂ x) ∈ e₁.source; rw [e₂.left_inv hxW.1.2]; exact hxW.1.1⟩)).congr htrans21
  let _ : IsManifold (𝓡 d) ∞ ↥W := isManifold_of_contDiffOn (𝓡 d) ∞ ↥W fun c₁ c₂ hc₁ hc₂ => by
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
      exact (contDiffOn_id : ContDiffOn ℝ ∞ id _).congr fun v hv => e₁W.right_inv hv.1.1
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hCD12
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hCD21
    · simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
      exact (contDiffOn_id : ContDiffOn ℝ ∞ id _).congr fun v hv => e₂W.right_inv hv.1.1
  let OA : OrientedAtlas (𝓡 d) ↥W :=
    { ι := Bool, chart := fun b => if b then e₂W else e₁W, sign := fun b => if b then ε else 1
      mem_atlas := fun b => by
        cases b
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      covers := fun _ => ⟨false, Set.mem_univ _⟩
      oriented := fun i j v hv => by
        rw [show fderivWithin ℝ ((𝓡 d).extendCoordChange _ _) (Set.range (𝓡 d)) v = fderiv ℝ ((if i then e₂W else e₁W).symm.trans (if j then e₂W else e₁W)) v by
          rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl]
        cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, mul_one]
        · have hev : ((e₁W.symm.trans e₁W) : _ → _) =ᶠ[𝓝 v] id :=
            Filter.eventuallyEq_of_mem (e₁W.open_target.mem_nhds hv.1.2) fun u hu => e₁W.right_inv hu
          rw [hev.fderiv_eq, fderiv_id]; simp [ContinuousLinearMap.det]
        · have hvT : v ∈ e₁W.target := hv.1.2
          rcases hvT with ⟨x, hxW, rfl⟩
          have hev : ((e₁W.symm.trans e₂W) : _ → _) =ᶠ[𝓝 (e₁ x)] (e₁.symm.trans e₂) :=
            Filter.eventuallyEq_of_mem (e₁W.open_target.mem_nhds ⟨x, hxW, rfl⟩) htrans12
          rw [hev.fderiv_eq]; exact hxW.2
        · have hvT : v ∈ e₂W.target := hv.1.2
          rcases hvT with ⟨x, hxW, rfl⟩
          have h21_x : (e₂W.symm.trans e₁W) (e₂ x) = e₁ x :=
            (htrans21 (e₂ x) ⟨x, hxW, rfl⟩).trans (by change e₁ (e₂.symm (e₂ x)) = e₁ x; rw [e₂.left_inv hxW.1.2])
          have hchain := ((h21_x.symm ▸ (hCD12.contDiffAt ((e₁W.symm.trans e₂W).open_source.mem_nhds ⟨⟨x, hxW, rfl⟩, Set.mem_univ _⟩)).differentiableAt (by simp) |>.hasFDerivAt).comp
            (e₂ x) ((hCD21.contDiffAt ((e₂W.symm.trans e₁W).open_source.mem_nhds ⟨⟨x, hxW, rfl⟩, Set.mem_univ _⟩)).differentiableAt (by simp) |>.hasFDerivAt)).unique
            ((hasFDerivAt_id (e₂ x)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (e₂W.open_target.mem_nhds ⟨x, hxW, rfl⟩) fun u hu => by
              change e₂W (e₁W.symm (e₁W (e₂W.symm u))) = u; rw [e₁W.left_inv (Set.mem_univ _), e₂W.right_inv hu]))
          rw [h21_x] at hchain
          have hev : ((e₁W.symm.trans e₂W) : _ → _) =ᶠ[𝓝 (e₁ x)] (e₁.symm.trans e₂) :=
            Filter.eventuallyEq_of_mem (e₁W.open_target.mem_nhds ⟨x, hxW, rfl⟩) htrans12
          have hdet_mul : (fderiv ℝ (e₁.symm.trans e₂) (e₁ x)).det * (fderiv ℝ (e₂W.symm.trans e₁W) (e₂ x)).det = 1 := by
            rw [← hev.fderiv_eq]; change LinearMap.det _ * LinearMap.det _ = 1
            rw [← LinearMap.det_comp, show ((fderiv ℝ (e₁W.symm.trans e₂W) (e₁ x)).toLinearMap.comp (fderiv ℝ (e₂W.symm.trans e₁W) (e₂ x)).toLinearMap) =
              ((fderiv ℝ (e₁W.symm.trans e₂W) (e₁ x)).comp (fderiv ℝ (e₂W.symm.trans e₁W) (e₂ x))).toLinearMap from rfl, hchain]
            exact LinearMap.det_id
          have hεsq : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
          exact pos_of_mul_pos_right (show 0 < ((ε : ℝ) * (fderiv ℝ (e₁.symm.trans e₂) (e₁ x)).det) *
            ((ε : ℝ) * (fderiv ℝ (e₂W.symm.trans e₁W) (e₂ x)).det) by
              calc _ = ((ε : ℝ) * (ε : ℝ)) * ((fderiv ℝ (e₁.symm.trans e₂) (e₁ x)).det * (fderiv ℝ (e₂W.symm.trans e₁W) (e₂ x)).det) := by ring
                _ = 1 := by rw [hεsq, hdet_mul, one_mul]
                _ > 0 := zero_lt_one) hxW.2.le
        · have hεsq : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
          have hev : ((e₂W.symm.trans e₂W) : _ → _) =ᶠ[𝓝 v] id :=
            Filter.eventuallyEq_of_mem (e₂W.open_target.mem_nhds hv.1.2) fun u hu => e₂W.right_inv hu
          rw [hev.fderiv_eq, fderiv_id]; simp [ContinuousLinearMap.det, hεsq] }
  have hW_compat := orientedAtlas_intLocalChartGen_compat OA false true (x := w₀) (Set.mem_univ _) (Set.mem_univ _)
  simp only [OA, Bool.false_eq_true, ↓reduceIte, Units.val_one, one_zsmul] at hW_compat
  have hExcW : Wᶜ ⊆ interior ({x₀}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (Set.mem_singleton_iff.mp hEq ▸ hx₀W)
  have hSubW : (Subtype.val ⁻¹' ({x₀}ᶜ : Set M) : Set ↥W) = ({w₀}ᶜ : Set ↥W) := by ext u; simp [w₀, Subtype.ext_iff]
  let eExc := (intTopRelHomologyEquivOfEq hSubW.symm d).trans (intTopRelHomology_excision_open hW hExcW d)
  have hpush : ∀ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (hWe : W ⊆ e.source) (hx : x₀ ∈ e.source),
      eExc (intLocalChartGen (restrictChartOpen e hW hWe w₀) (Set.mem_univ w₀)) = intLocalChartGen e hx := fun e hWe hx => by
    apply (intChartLocalHomologyEquiv e hx d).injective; rw [intLocalChartGen, LinearEquiv.apply_symm_apply]
    let eW := restrictChartOpen e hW hWe w₀
    have hw₀S : w₀ ∈ eW.source := Set.mem_univ w₀
    have hfac : ∀ z : IntTopRelHomology ↥W ({w₀}ᶜ : Set ↥W) d,
        intChartLocalHomologyEquiv e hx d (eExc z) = intChartLocalHomologyEquiv eW hw₀S d z := fun z => by
      have haux : ∀ (S : Set ↥W) (hS : S = ({w₀}ᶜ : Set ↥W))
          (h1 : Set.MapsTo (⟨fun u : ↥W => (⟨u.1, hWe u.2⟩ : ↥e.source), continuous_subtype_val.subtype_mk _⟩ : C(↥W, ↥e.source)) S (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)))
          (h2 : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)) S ({x₀}ᶜ : Set M)),
          intChartLocalHomologyEquiv e hx d (intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)) h2 d (intTopRelHomologyEquivOfEq hS.symm d z)) =
            intChartLocalHomologyEquiv eW hw₀S d z := by
        rintro _ rfl h1 h2; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
        have heq1 : intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥W, M)) h2 d z =
            intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥e.source, M)) (A := Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) (B := ({x₀}ᶜ : Set M)) (fun _ h => h) d
              (intTopRelHomologyMap (⟨fun u : ↥W => (⟨u.1, hWe u.2⟩ : ↥e.source), continuous_subtype_val.subtype_mk _⟩ : C(↥W, ↥e.source)) h1 d z) :=
          (intTopRelHomologyMap_comp_apply (f := ⟨fun u : ↥W => (⟨u.1, hWe u.2⟩ : ↥e.source), continuous_subtype_val.subtype_mk _⟩)
            (g := ⟨Subtype.val, continuous_subtype_val⟩) (h := ⟨Subtype.val, continuous_subtype_val⟩)
            (hf := h1) (hg := fun _ h => h) (hh := h2) (fun _ => rfl) d z).symm
        rw [heq1, intChartLocalHomologyEquiv_excision]
        let jU : C(↥W, ↥eW.source) := ⟨fun u => ⟨u, Set.mem_univ u⟩, continuous_id.subtype_mk _⟩
        have hzU : z = intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥eW.source, ↥W)) (A := Subtype.val ⁻¹' ({w₀}ᶜ : Set ↥W)) (B := ({w₀}ᶜ : Set ↥W)) (fun _ h => h) d
            (intTopRelHomologyMap jU (fun _ h => h) d z) :=
          ((intTopRelHomologyMap_comp_apply (f := jU) (g := ⟨Subtype.val, continuous_subtype_val⟩)
            (h := ContinuousMap.id ↥W) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) d z).trans
            (intTopRelHomologyMap_id_apply d z)).symm
        conv_rhs => rw [hzU]
        rw [intChartLocalHomologyEquiv_excision eW hw₀S d]
        let gW : C(↥W, EuclideanSpace ℝ (Fin d)) :=
          ⟨fun u => e u.1 - e x₀, (e.continuousOn.comp_continuous continuous_subtype_val fun u => hWe u.2).sub continuous_const⟩
        have hgW : Set.MapsTo gW ({w₀}ᶜ : Set ↥W) (puncturedEuclid d) :=
          fun u hu h0 => hu (Subtype.ext (e.injOn (hWe u.2) hx (sub_eq_zero.mp h0)))
        exact (intTopRelHomologyMap_comp_apply (h := gW) (hh := hgW) (fun _ => rfl) d z).trans
          (intTopRelHomologyMap_comp_apply (h := gW) (hh := hgW) (fun _ => rfl) d z).symm
      exact haux (Subtype.val ⁻¹' ({x₀}ᶜ : Set M)) hSubW (fun _ h => h) (fun _ h => h)
    rw [hfac]; exact (intChartLocalHomologyEquiv eW hw₀S d).apply_symm_apply _
  have hres := congrArg eExc hW_compat
  rw [map_zsmul, hpush e₁ _ hx₁, hpush e₂ _ hx₂] at hres; exact hres

/-- Local compatibility of `intLocalChartGen e` around any point `x₀ ∈ e.source`. -/
lemma intLocalChartGen_local_compat {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {x₀ : M} (hx₀ : x₀ ∈ e.source) :
    ∃ (U : Set M) (_ : IsOpen U) (_ : x₀ ∈ U) (hU : U ⊆ e.source),
      ∃ α : IntTopRelHomology M Uᶜ d,
        ∀ y (hy : y ∈ U), intLocalRestrictMap y hy d α = intLocalChartGen e (hU hy) := by
  let w₀ : ↥e.source := ⟨x₀, hx₀⟩; let eS := restrictChartOpen e e.open_source Subset.rfl w₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin d)) ↥e.source :=
    { atlas := {eS}, chartAt := fun _ => eS, mem_chart_source := fun _ => Set.mem_univ _, chart_mem_atlas := fun _ => Set.mem_singleton _ }
  let _ : IsManifold (𝓡 d) ∞ ↥e.source := isManifold_of_contDiffOn (𝓡 d) ∞ ↥e.source fun c₁ c₂ hc₁ hc₂ => by
    rcases Set.mem_singleton_iff.mp hc₁ with rfl; rcases Set.mem_singleton_iff.mp hc₂ with rfl
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
    exact (contDiffOn_id : ContDiffOn ℝ ∞ id _).congr fun v hv => eS.right_inv hv.1.1
  let OA : OrientedAtlas (𝓡 d) ↥e.source :=
    { ι := PUnit, chart := fun _ => eS, sign := fun _ => 1, mem_atlas := fun _ => Set.mem_singleton _,
      covers := fun _ => ⟨PUnit.unit, Set.mem_univ _⟩
      oriented := fun _ _ v hv => by
        rw [show fderivWithin ℝ ((𝓡 d).extendCoordChange eS eS) (Set.range (𝓡 d)) v = fderiv ℝ (eS.symm.trans eS) v by
          rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl]
        simp only [Units.val_one, Int.cast_one, one_mul]
        have hev : ((eS.symm.trans eS) : _ → _) =ᶠ[𝓝 v] id :=
          Filter.eventuallyEq_of_mem (eS.open_target.mem_nhds hv.1.2) fun u hu => eS.right_inv hu
        rw [hev.fderiv_eq, fderiv_id]; simp [ContinuousLinearMap.det] }
  obtain ⟨V, hV, hw₀V, αV, hαV⟩ := (orientedAtlasToIntManifoldOrientation OA).local_compat w₀
  let U : Set M := Subtype.val '' V
  let valC : C(↥e.source, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hUV : Set.MapsTo valC Vᶜ Uᶜ := fun u hu ⟨v, hv, hvu⟩ => hu (Subtype.ext hvu ▸ hv)
  let α := intTopRelHomologyMap (A := Vᶜ) (B := Uᶜ) valC hUV d αV
  refine ⟨U, e.open_source.isOpenMap_subtype_val V hV, ⟨w₀, hw₀V, rfl⟩, by rintro _ ⟨u, _, rfl⟩; exact u.2, α, fun y hy => ?_⟩
  rcases hy with ⟨u, huV, rfl⟩
  have hloc := hαV u huV; rw [orientedAtlasToIntManifoldOrientation_localGen_eq_chart OA PUnit.unit (Set.mem_univ u)] at hloc
  simp only [OA, Units.val_one, one_zsmul] at hloc
  apply (intChartLocalHomologyEquiv e u.2 d).injective; rw [intLocalChartGen, LinearEquiv.apply_symm_apply]
  have hsubU : (Subtype.val ⁻¹' ({u.1}ᶜ : Set M) : Set ↥e.source) = ({u}ᶜ : Set ↥e.source) := by ext z; simp [Subtype.ext_iff]
  have huU : u.1 ∈ U := ⟨u, huV, rfl⟩
  have h1 : intLocalRestrictMap u.1 huU d α =
      intTopRelHomologyMap valC (A := Subtype.val ⁻¹' ({u.1}ᶜ : Set M)) (B := ({u.1}ᶜ : Set M)) (fun _ h => h) d
        (intTopRelHomologyEquivOfEq hsubU.symm d (intLocalRestrictMap u huV d αV)) := by
    have haux : ∀ (S : Set ↥e.source) (hS : S = ({u}ᶜ : Set ↥e.source)) (hM2 : Set.MapsTo valC S ({u.1}ᶜ : Set M)),
        intLocalRestrictMap u.1 huU d α =
          intTopRelHomologyMap valC hM2 d (intTopRelHomologyEquivOfEq hS.symm d (intLocalRestrictMap u huV d αV)) := by
      rintro _ rfl hM2; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
      have hM : Set.MapsTo valC Vᶜ ({u.1}ᶜ : Set M) := fun z hz hEq => hz (by
        have hzu : z = u := Subtype.ext (Set.mem_singleton_iff.mp hEq); exact hzu ▸ huV)
      exact (intTopRelHomologyMap_comp_apply (A := Vᶜ) (B := Uᶜ) (C := ({u.1}ᶜ : Set M))
          (f := valC) (g := ContinuousMap.id M) (h := valC) (hf := hUV)
          (hg := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr huU)) (hh := hM) (fun _ => rfl) d αV).trans
        (intTopRelHomologyMap_comp_apply (A := Vᶜ) (B := ({u}ᶜ : Set ↥e.source)) (C := ({u.1}ᶜ : Set M))
          (f := ContinuousMap.id ↥e.source) (g := valC) (h := valC)
          (hf := Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr huV)) (hg := hM2) (hh := hM) (fun _ => rfl) d αV).symm
    exact haux (Subtype.val ⁻¹' ({u.1}ᶜ : Set M)) hsubU (fun _ h => h)
  rw [h1, intChartLocalHomologyEquiv_excision, hloc]
  let gE : C(↥e.source, EuclideanSpace ℝ (Fin d)) :=
    ⟨fun z => e z.1 - e u.1, (e.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).sub continuous_const⟩
  have huS : u ∈ eS.source := Set.mem_univ u
  have haux : ∀ (S : Set ↥e.source) (hS : S = ({u}ᶜ : Set ↥e.source)) (hM : Set.MapsTo gE S (puncturedEuclid d))
      (w : IntTopRelHomology ↥e.source ({u}ᶜ : Set ↥e.source) d),
      intTopRelHomologyMap gE hM d (intTopRelHomologyEquivOfEq hS.symm d w) = intChartLocalHomologyEquiv eS huS d w := by
    rintro _ rfl hM w; simp only [intTopRelHomologyEquivOfEq, LinearEquiv.refl_apply]
    let jU : C(↥e.source, ↥eS.source) := ⟨fun z => ⟨z, Set.mem_univ z⟩, continuous_id.subtype_mk _⟩
    have hwU : w = intTopRelHomologyMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥eS.source, ↥e.source))
        (A := Subtype.val ⁻¹' ({u}ᶜ : Set ↥e.source)) (B := ({u}ᶜ : Set ↥e.source)) (fun _ h => h) d
        (intTopRelHomologyMap jU (fun _ h => h) d w) :=
      ((intTopRelHomologyMap_comp_apply (f := jU) (g := ⟨Subtype.val, continuous_subtype_val⟩)
        (h := ContinuousMap.id ↥e.source) (hf := fun _ h => h) (hg := fun _ h => h) (hh := fun _ h => h) (fun _ => rfl) d w).trans
        (intTopRelHomologyMap_id_apply d w)).symm
    conv_rhs => rw [hwU]
    rw [intChartLocalHomologyEquiv_excision eS huS d]
    exact (intTopRelHomologyMap_comp_apply (h := gE) (hh := hM) (fun _ => rfl) d w).symm
  rw [haux (Subtype.val ⁻¹' ({u.1}ᶜ : Set M)) hsubU (fun z hz h0 => hz (e.injOn z.2 u.2 (sub_eq_zero.mp h0)))]
  exact (intChartLocalHomologyEquiv eS huS d).apply_symm_apply _

end ChartLocalGen

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
