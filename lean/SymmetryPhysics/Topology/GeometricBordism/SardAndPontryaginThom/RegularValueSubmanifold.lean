/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Bordism
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Regular-Value Submanifold Theorem

This file proves the regular-value submanifold theorem for `C^∞` maps in Euclidean spaces and
between boundaryless smooth manifolds:
1. Local submersion straightening (`exists_submersionChartData`) for `f : ℝ^m → ℝ^k` (`k ≤ m`).
2. Euclidean regular-value theorem (`chartedSpaceRegularLevelSetOn`, `isManifold_regularLevelSetOn`,
   `contMDiff_regularLevelSetOn_val`).
3. Manifold-to-manifold regular-value theorem (`IsManifoldRegularValue`,
   `chartedSpaceManifoldRegularLevelSet`, `isManifold_manifoldRegularLevelSet`,
   `contMDiff_manifoldRegularLevelSet_val`, `regularLevelSetSingularManifold`).
4. Concrete sanity checks (`S^n = {x ∈ ℝ^{n+1} | ‖x‖² = 1}` and the fiber of `rpProj n : S^n → ℝℙ^n`).
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Classical

namespace SymmetryPhysics.Topology.GeometricBordism.Transversality

/-! ### 1. Local submersion straightening in Euclidean space -/

section SubmersionStraightening

private lemma bijective_of_det_ne_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (h : A.det ≠ 0) : Bijective A := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
  have hL : u.inv.comp A.toLinearMap = LinearMap.id := by rw [← hu]; exact u.inv_val
  have hR : A.toLinearMap.comp u.inv = LinearMap.id := by rw [← hu]; exact u.val_inv
  refine ⟨fun x y hxy => ?_, fun y => ⟨u.inv y, by simpa using LinearMap.congr_fun hR y⟩⟩
  have hx := LinearMap.congr_fun hL x; have hy := LinearMap.congr_fun hL y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy]; exact congrArg u.inv hxy

private lemma det_ne_zero_of_bijective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hbij : Bijective A) : A.det ≠ 0 := by
  let e : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective A.toLinearMap hbij
  exact ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).mp
    ⟨⟨A.toLinearMap, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply,
      LinearMap.ext e.symm_apply_apply⟩, rfl⟩).ne_zero

private theorem exists_smooth_localDiffeo_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {U : Set E} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {a : E} (ha : a ∈ U)
    (A : E ≃L[ℝ] F) (hA : HasFDerivAt Φ (A : E →L[ℝ] F) a) :
    ∃ ψ : OpenPartialHomeomorph E F,
      a ∈ ψ.source ∧ ψ.source ⊆ U ∧ (∀ z ∈ ψ.source, ψ z = Φ z) ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target := by
  have hΦAt := hΦ.contDiffAt (hU.mem_nhds ha)
  let ψ₀ := hΦAt.toOpenPartialHomeomorph Φ hA (by simp)
  have hcomp_cont : ContinuousOn (fun z => (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ z)).det)
      U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ E F E A.symm.toContinuousLinearMap).continuous.comp_continuousOn
        (hΦ.fderiv_of_isOpen (m := ∞) hU (by simp)).continuousOn)
  let V : Set E := ψ₀.source ∩ (U ∩ {z | (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ z)).det ≠ 0})
  have hV_open : IsOpen V := ψ₀.open_source.inter (hcomp_cont.isOpen_inter_preimage hU isOpen_ne)
  have ha_det : (A.symm.toContinuousLinearMap.comp (fderiv ℝ Φ a)).det ≠ 0 := by
    rw [hA.fderiv]
    exact det_ne_zero_of_bijective ⟨fun u v h => by simpa using h, fun u => ⟨u, by simp⟩⟩
  have haψ₀ := hΦAt.mem_toOpenPartialHomeomorph_source hA (by simp)
  let ψ := ψ₀.restrOpen V hV_open
  refine ⟨ψ, ⟨haψ₀, haψ₀, ha, ha_det⟩, fun z hz => hz.2.2.1, fun _ _ => rfl, fun w hw => ?_⟩
  have hzV : ψ₀.symm w ∈ V := hw.2
  have hbij_comp := bijective_of_det_ne_zero' hzV.2.2
  have hbij_fd : Bijective (fderiv ℝ Φ (ψ₀.symm w)) :=
    ⟨fun u v huv => hbij_comp.1 (by simp [huv]),
      fun y => let ⟨u, hu⟩ := hbij_comp.2 (A.symm y); ⟨u, A.symm.injective hu⟩⟩
  let Az : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective (fderiv ℝ Φ (ψ₀.symm w)).toLinearMap hbij_fd).toContinuousLinearEquiv
  have hΦz : ContDiffAt ℝ ∞ ψ₀ (ψ₀.symm w) := hΦ.contDiffAt (hU.mem_nhds hzV.2.1)
  have hfd_z : HasFDerivAt (ψ₀ : E → F) (Az : E →L[ℝ] F) (ψ₀.symm w) :=
    (hΦz.differentiableAt (by simp)).hasFDerivAt
  exact (ψ₀.contDiffAt_symm hw.1 hfd_z hΦz).contDiffWithinAt

/-- Local straightening data for a `C^∞` submersion `f : ℝ^m → ℝ^k` (`k ≤ m`) at `x₀ ∈ U`. -/
structure SubmersionChartData (m k : ℕ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (U : Set (EuclideanSpace ℝ (Fin m))) (x₀ : EuclideanSpace ℝ (Fin m)) where
  π : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - k))
  ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin (m - k)) × EuclideanSpace ℝ (Fin k))
  mem_source : x₀ ∈ ψ.source
  source_subset : ψ.source ⊆ U
  eq_pair : ∀ z ∈ ψ.source, ψ z = (π z, f z)
  contDiffOn_symm : ContDiffOn ℝ ∞ ψ.symm ψ.target

/-- Existence of local submersion straightening data around `x₀ ∈ U` where `Df(x₀)` is surjective. -/
theorem exists_submersionChartData {m k : ℕ} (hkm : k ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {x₀ : EuclideanSpace ℝ (Fin m)} (hx₀ : x₀ ∈ U) (hsurj : Surjective (fderiv ℝ f x₀)) :
    Nonempty (SubmersionChartData m k f U x₀) := by
  let L := fderiv ℝ f x₀
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := LinearMap.ker L.toLinearMap
  have hrank : Module.finrank ℝ K = m - k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrange : Module.finrank ℝ (LinearMap.range L.toLinearMap) = k := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    rw [hrange, hdom] at hrn
    change k + Module.finrank ℝ K = m at hrn
    omega
  let α : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m - k)) :=
    LinearEquiv.ofFinrankEq K (EuclideanSpace ℝ (Fin (m - k))) (by simp [hrank])
  let π : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m - k)) :=
    α.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  let Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m - k)) × EuclideanSpace ℝ (Fin k) :=
    fun z => (π z, f z)
  have hDΦ : HasFDerivAt Φ (π.prod L) x₀ :=
    π.hasFDerivAt.prodMk ((hf.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (π.prod L) := by
    intro u v huv
    suffices ∀ w, (π.prod L) w = 0 → w = 0 from sub_eq_zero.mp (this _ (by rw [map_sub, huv, sub_self]))
    intro w hw
    have hwK : w ∈ K := congrArg Prod.snd hw
    have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hwK⟩
    have hπw : α (K.orthogonalProjectionOnto w) = 0 := congrArg Prod.fst hw
    rw [hproj] at hπw
    exact congrArg Subtype.val (α.injective (by simpa using hπw : α ⟨w, hwK⟩ = α 0))
  have hdim_eq : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (m - k)) × EuclideanSpace ℝ (Fin k)) := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]; omega
  let A : EuclideanSpace ℝ (Fin m) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m - k)) × EuclideanSpace ℝ (Fin k) :=
    (LinearEquiv.ofBijective (π.prod L).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩).toContinuousLinearEquiv
  obtain ⟨ψ, hxψ, hψU, hψ_eq, hψ_symm⟩ :=
    exists_smooth_localDiffeo_equiv hU (π.contDiff.contDiffOn.prodMk hf) hx₀ A hDΦ
  exact ⟨⟨π, ψ, hxψ, hψU, hψ_eq, hψ_symm⟩⟩

end SubmersionStraightening

/-! ### 2. Euclidean regular-value submanifold theorem -/

section EuclideanRegularLevelSet

/-- The level set `{x ∈ U | f x = y}` with the subspace topology. -/
abbrev RegularLevelSetOn {m k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (U : Set (EuclideanSpace ℝ (Fin m))) (y : EuclideanSpace ℝ (Fin k)) : Type :=
  {x : EuclideanSpace ℝ (Fin m) // x ∈ U ∧ f x = y}

/-- Global regular level set `{x ∈ ℝ^m | f x = y}`. -/
abbrev RegularLevelSet {m k : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (y : EuclideanSpace ℝ (Fin k)) : Type :=
  RegularLevelSetOn f Set.univ y

/-- Submanifold chart on `RegularLevelSetOn f U y` induced by `SubmersionChartData`. -/
def regularLevelSetChart {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin k)}
    (x₀ : RegularLevelSetOn f U y) (d : SubmersionChartData m k f U x₀.1) :
    OpenPartialHomeomorph (RegularLevelSetOn f U y) (EuclideanSpace ℝ (Fin (m - k))) where
  toFun x := (d.ψ x.1).1
  invFun u :=
    if hu : (u, y) ∈ d.ψ.target then
      ⟨d.ψ.symm (u, y), d.source_subset (d.ψ.map_target hu), by
        have h1 := d.eq_pair (d.ψ.symm (u, y)) (d.ψ.map_target hu)
        rw [d.ψ.right_inv hu] at h1; exact (congrArg Prod.snd h1).symm⟩
    else x₀
  source := {x : RegularLevelSetOn f U y | x.1 ∈ d.ψ.source}
  target := {u : EuclideanSpace ℝ (Fin (m - k)) | (u, y) ∈ d.ψ.target}
  map_source' x hx := by
    have hpair : d.ψ x.1 = ((d.ψ x.1).1, y) :=
      Prod.ext rfl (by rw [d.eq_pair x.1 hx]; exact x.2.2)
    change ((d.ψ x.1).1, y) ∈ d.ψ.target; rw [← hpair]; exact d.ψ.map_source hx
  map_target' u hu := by
    have hu' : (u, y) ∈ d.ψ.target := hu
    show (if _ : (u, y) ∈ d.ψ.target then (⟨d.ψ.symm (u, y), _⟩ : RegularLevelSetOn f U y) else x₀).1 ∈ d.ψ.source
    rw [dif_pos hu']; exact d.ψ.map_target hu'
  left_inv' x hx := by
    have hpair : d.ψ x.1 = ((d.ψ x.1).1, y) := Prod.ext rfl (by rw [d.eq_pair x.1 hx]; exact x.2.2)
    have hmem : ((d.ψ x.1).1, y) ∈ d.ψ.target := by rw [← hpair]; exact d.ψ.map_source hx
    apply Subtype.ext
    show (if _ : ((d.ψ x.1).1, y) ∈ d.ψ.target then (⟨d.ψ.symm ((d.ψ x.1).1, y), _⟩ : RegularLevelSetOn f U y) else x₀).1 = x.1
    rw [dif_pos hmem]; change d.ψ.symm ((d.ψ x.1).1, y) = x.1; rw [← hpair, d.ψ.left_inv hx]
  right_inv' u hu := by
    have hu' : (u, y) ∈ d.ψ.target := hu
    show (d.ψ (if _ : (u, y) ∈ d.ψ.target then (⟨d.ψ.symm (u, y), _⟩ : RegularLevelSetOn f U y) else x₀).1).1 = u
    rw [dif_pos hu']; exact congrArg Prod.fst (d.ψ.right_inv hu')
  open_source := d.ψ.open_source.preimage continuous_subtype_val
  open_target := d.ψ.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    continuous_fst.comp_continuousOn (d.ψ.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hx => hx)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    refine (d.ψ.continuousOn_invFun.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun u => u.2).congr fun u => ?_
    have hu' : (u.1, y) ∈ d.ψ.target := u.2
    show d.ψ.symm (u.1, y) = (if _ : (u.1, y) ∈ d.ψ.target then (⟨d.ψ.symm (u.1, y), _⟩ : RegularLevelSetOn f U y) else x₀).1
    rw [dif_pos hu']

private lemma regularLevelSetChart_symm_val {m k : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin k)}
    (x₀ : RegularLevelSetOn f U y) (d : SubmersionChartData m k f U x₀.1)
    {u : EuclideanSpace ℝ (Fin (m - k))} (hu : (u, y) ∈ d.ψ.target) :
    ((regularLevelSetChart x₀ d).symm u).1 = d.ψ.symm (u, y) := by
  show (if h : (u, y) ∈ d.ψ.target then (⟨d.ψ.symm (u, y), _⟩ : RegularLevelSetOn f U y)
    else x₀).1 = d.ψ.symm (u, y)
  rw [dif_pos hu]

/-- Charted space structure on `RegularLevelSetOn f U y` for a regular value `y`. -/
@[instance_reducible]
def chartedSpaceRegularLevelSetOn {m k : ℕ} (hkm : k ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin k)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, f x = y → Surjective (fderiv ℝ f x)) :
    ChartedSpace (EuclideanSpace ℝ (Fin (m - k))) (RegularLevelSetOn f U y) where
  atlas := {e | ∃ (x₀ : RegularLevelSetOn f U y) (d : SubmersionChartData m k f U x₀.1),
    e = regularLevelSetChart x₀ d}
  chartAt x₀ := regularLevelSetChart x₀
    (Classical.choice (exists_submersionChartData hkm hU hf x₀.2.1 (hreg x₀.1 x₀.2.1 x₀.2.2)))
  mem_chart_source x₀ :=
    (Classical.choice (exists_submersionChartData hkm hU hf x₀.2.1
      (hreg x₀.1 x₀.2.1 x₀.2.2))).mem_source
  chart_mem_atlas x₀ := ⟨x₀, _, rfl⟩

/-- **Euclidean regular-value submanifold theorem**: `RegularLevelSetOn f U y` is a `C^∞`
boundaryless `(m - k)`-manifold. -/
theorem isManifold_regularLevelSetOn {m k : ℕ} (hkm : k ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin k)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, f x = y → Surjective (fderiv ℝ f x)) :
    letI := chartedSpaceRegularLevelSetOn hkm hU hf hreg
    IsManifold (𝓡 (m - k)) ∞ (RegularLevelSetOn f U y) := by
  let _ := chartedSpaceRegularLevelSetOn hkm hU hf hreg
  refine isManifold_of_contDiffOn (𝓡 (m - k)) ∞ (RegularLevelSetOn f U y) ?_
  rintro _ _ ⟨x₁, d₁, rfl⟩ ⟨x₂, d₂, rfl⟩
  have hg : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (m - k)) => d₂.π (d₁.ψ.symm (u, y)))
      {u | (u, y) ∈ d₁.ψ.target} :=
    d₂.π.contDiff.comp_contDiffOn
      (d₁.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu => hu)
  refine hg.congr_mono ?_ fun u hu => by
    have hu' : u ∈ ((regularLevelSetChart x₁ d₁).symm.trans (regularLevelSetChart x₂ d₂)).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
    exact hu'.1
  intro u hu
  have hu' : u ∈ ((regularLevelSetChart x₁ d₁).symm.trans (regularLevelSetChart x₂ d₂)).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  have hu1 : (u, y) ∈ d₁.ψ.target := hu'.1
  have hu2 : d₁.ψ.symm (u, y) ∈ d₂.ψ.source := by
    have hmem : ((regularLevelSetChart x₁ d₁).symm u).1 ∈ d₂.ψ.source := hu'.2
    rwa [regularLevelSetChart_symm_val x₁ d₁ hu1] at hmem
  change (d₂.ψ ((regularLevelSetChart x₁ d₁).symm u).1).1 = d₂.π (d₁.ψ.symm (u, y))
  rw [regularLevelSetChart_symm_val x₁ d₁ hu1]
  exact congrArg Prod.fst (d₂.eq_pair (d₁.ψ.symm (u, y)) hu2)

/-- The inclusion `RegularLevelSetOn f U y → ℝ^m` is `C^∞` smooth. -/
theorem contMDiff_regularLevelSetOn_val {m k : ℕ} (hkm : k ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {y : EuclideanSpace ℝ (Fin k)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hreg : ∀ x ∈ U, f x = y → Surjective (fderiv ℝ f x)) :
    letI := chartedSpaceRegularLevelSetOn hkm hU hf hreg
    ContMDiff (𝓡 (m - k)) (𝓡 m) ∞ (fun x : RegularLevelSetOn f U y => x.1) := by
  let _ := chartedSpaceRegularLevelSetOn hkm hU hf hreg
  have _ := isManifold_regularLevelSetOn hkm hU hf hreg
  intro x₀; rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let d := Classical.choice (exists_submersionChartData hkm hU hf x₀.2.1 (hreg x₀.1 x₀.2.1 x₀.2.2))
  have htarget := (regularLevelSetChart x₀ d).open_target.mem_nhds
    ((regularLevelSetChart x₀ d).map_source d.mem_source)
  have hcd : ContDiffOn ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (m - k)) => d.ψ.symm (u, y))
      {u | (u, y) ∈ d.ψ.target} :=
    d.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu => hu
  refine ((hcd.contDiffAt htarget).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [htarget] with u hu
  exact regularLevelSetChart_symm_val x₀ d hu

end EuclideanRegularLevelSet

/-! ### 3. Manifold-to-manifold regular-value submanifold theorem -/

section ManifoldRegularLevelSet

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- `y : N` is a regular value of `f : M → N` if `mfderiv (𝓡 m) (𝓡 k) f x` is surjective on
`f ⁻¹' {y}`. -/
def IsManifoldRegularValue (m k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (f : M → N) (y : N) : Prop :=
  ∀ x : M, f x = y → Surjective (mfderiv (𝓡 m) (𝓡 k) f x)

/-- The level set `{x : M // f x = y}` with the subspace topology. -/
abbrev ManifoldRegularLevelSet (f : M → N) (y : N) : Type _ :=
  {x : M // f x = y}

theorem compactSpace_manifoldRegularLevelSet [CompactSpace M] [T2Space N] {f : M → N}
    (hf : Continuous f) (y : N) : CompactSpace (ManifoldRegularLevelSet f y) :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hf).isCompact

/-- Local manifold submersion chart data around `x₀ ∈ f ⁻¹' {y}`. -/
structure ManifoldSubmersionData (m k : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    (f : M → N) (y : N) (x₀ : ManifoldRegularLevelSet f y) where
  cM : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin m))
  cN : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin k))
  hcM : cM ∈ atlas (EuclideanSpace ℝ (Fin m)) M
  hcN : cN ∈ atlas (EuclideanSpace ℝ (Fin k)) N
  hxM : x₀.1 ∈ cM.source
  hyN : y ∈ cN.source
  d : SubmersionChartData m k (cN ∘ f ∘ cM.symm)
    (cM.target ∩ cM.symm ⁻¹' (cM.source ∩ f ⁻¹' cN.source)) (cM x₀.1)

private theorem exists_manifoldSubmersionData {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) {y : N}
    (hreg : IsManifoldRegularValue m k f y) (x₀ : ManifoldRegularLevelSet f y) :
    Nonempty (ManifoldSubmersionData m k f y x₀) := by
  let cM := chartAt (EuclideanSpace ℝ (Fin m)) x₀.1
  let cN := chartAt (EuclideanSpace ℝ (Fin k)) y
  have hxM := mem_chart_source (EuclideanSpace ℝ (Fin m)) x₀.1
  have hyN := mem_chart_source (EuclideanSpace ℝ (Fin k)) y
  let U := cM.target ∩ cM.symm ⁻¹' (cM.source ∩ f ⁻¹' cN.source)
  have hU_open : IsOpen U :=
    cM.continuousOn_invFun.isOpen_inter_preimage cM.open_target
      (cM.open_source.inter (cN.open_source.preimage hf.continuous))
  have hxU : cM x₀.1 ∈ U :=
    ⟨cM.map_source hxM, by rw [cM.left_inv hxM]; exact hxM,
      by change f (cM.symm (cM x₀.1)) ∈ cN.source; rw [cM.left_inv hxM, x₀.2]; exact hyN⟩
  have hfloc_smooth : ContDiffOn ℝ ∞ (cN ∘ f ∘ cM.symm) U := by
    have hcm_symm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ cM.symm cM.target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀.1)
    have hcn_to : ContMDiffOn (𝓡 k) (𝓡 k) ∞ cN cN.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 k) y)
    exact contMDiffOn_iff_contDiffOn.mp
      (hcn_to.comp (hf.comp_contMDiffOn (hcm_symm.mono inter_subset_left)) fun _ hz => hz.2.2)
  have hsurj_loc : Surjective (fderiv ℝ (cN ∘ f ∘ cM.symm) (cM x₀.1)) := by
    have hmfd := ((hf x₀.1).mdifferentiableAt (by simp)).mfderiv
    have hchartN : chartAt (EuclideanSpace ℝ (Fin k)) (f x₀.1) = cN := by rw [x₀.2]
    have hfeq : fderiv ℝ (cN ∘ f ∘ cM.symm) (cM x₀.1) = mfderiv (𝓡 m) (𝓡 k) f x₀.1 := by
      rw [hmfd]; simp [writtenInExtChartAt, extChartAt, cM, hchartN, fderivWithin_univ]
    rw [hfeq]; exact hreg x₀.1 x₀.2
  obtain ⟨d⟩ := exists_submersionChartData hkm hU_open hfloc_smooth hxU hsurj_loc
  exact ⟨⟨cM, cN, chart_mem_atlas _ x₀.1, chart_mem_atlas _ y, hxM, hyN, d⟩⟩

/-- Submanifold chart on `ManifoldRegularLevelSet f y` induced by `ManifoldSubmersionData`. -/
def manifoldRegularLevelSetChart {m k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    {f : M → N} {y : N} (x₀ : ManifoldRegularLevelSet f y)
    (D : ManifoldSubmersionData m k f y x₀) :
    OpenPartialHomeomorph (ManifoldRegularLevelSet f y) (EuclideanSpace ℝ (Fin (m - k))) where
  toFun x := (D.d.ψ (D.cM x.1)).1
  invFun u :=
    if hu : (u, D.cN y) ∈ D.d.ψ.target then
      ⟨D.cM.symm (D.d.ψ.symm (u, D.cN y)), by
        have hsrc := D.d.source_subset (D.d.ψ.map_target hu)
        have hpair := D.d.eq_pair (D.d.ψ.symm (u, D.cN y)) (D.d.ψ.map_target hu)
        rw [D.d.ψ.right_inv hu] at hpair
        exact D.cN.injOn hsrc.2.2 D.hyN (congrArg Prod.snd hpair).symm⟩
    else x₀
  source := {x : ManifoldRegularLevelSet f y | x.1 ∈ D.cM.source ∧ D.cM x.1 ∈ D.d.ψ.source}
  target := {u : EuclideanSpace ℝ (Fin (m - k)) | (u, D.cN y) ∈ D.d.ψ.target}
  map_source' x hx := by
    have hpair : D.d.ψ (D.cM x.1) = ((D.d.ψ (D.cM x.1)).1, D.cN y) :=
      Prod.ext rfl (by rw [D.d.eq_pair (D.cM x.1) hx.2]; simp [D.cM.left_inv hx.1, x.2])
    change ((D.d.ψ (D.cM x.1)).1, D.cN y) ∈ D.d.ψ.target; rw [← hpair]; exact D.d.ψ.map_source hx.2
  map_target' u hu := by
    have hu' : (u, D.cN y) ∈ D.d.ψ.target := hu
    have hsrc := D.d.source_subset (D.d.ψ.map_target hu')
    show (if _ : (u, D.cN y) ∈ D.d.ψ.target then (⟨D.cM.symm (D.d.ψ.symm (u, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1 ∈ D.cM.source ∧
      D.cM (if _ : (u, D.cN y) ∈ D.d.ψ.target then (⟨D.cM.symm (D.d.ψ.symm (u, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1 ∈ D.d.ψ.source
    rw [dif_pos hu']
    change D.cM.symm (D.d.ψ.symm (u, D.cN y)) ∈ D.cM.source ∧ D.cM (D.cM.symm (D.d.ψ.symm (u, D.cN y))) ∈ D.d.ψ.source
    rw [D.cM.right_inv hsrc.1]; exact ⟨hsrc.2.1, D.d.ψ.map_target hu'⟩
  left_inv' x hx := by
    have hpair : D.d.ψ (D.cM x.1) = ((D.d.ψ (D.cM x.1)).1, D.cN y) :=
      Prod.ext rfl (by rw [D.d.eq_pair (D.cM x.1) hx.2]; simp [D.cM.left_inv hx.1, x.2])
    have hmem : ((D.d.ψ (D.cM x.1)).1, D.cN y) ∈ D.d.ψ.target := by rw [← hpair]; exact D.d.ψ.map_source hx.2
    apply Subtype.ext
    show (if _ : ((D.d.ψ (D.cM x.1)).1, D.cN y) ∈ D.d.ψ.target then (⟨D.cM.symm (D.d.ψ.symm ((D.d.ψ (D.cM x.1)).1, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1 = x.1
    rw [dif_pos hmem]; change D.cM.symm (D.d.ψ.symm ((D.d.ψ (D.cM x.1)).1, D.cN y)) = x.1
    rw [← hpair, D.d.ψ.left_inv hx.2, D.cM.left_inv hx.1]
  right_inv' u hu := by
    have hu' : (u, D.cN y) ∈ D.d.ψ.target := hu
    have hsrc := D.d.source_subset (D.d.ψ.map_target hu')
    show (D.d.ψ (D.cM (if _ : (u, D.cN y) ∈ D.d.ψ.target then (⟨D.cM.symm (D.d.ψ.symm (u, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1)).1 = u
    rw [dif_pos hu']; change (D.d.ψ (D.cM (D.cM.symm (D.d.ψ.symm (u, D.cN y))))).1 = u
    rw [D.cM.right_inv hsrc.1]; exact congrArg Prod.fst (D.d.ψ.right_inv hu')
  open_source :=
    (D.cM.continuousOn_toFun.isOpen_inter_preimage D.cM.open_source D.d.ψ.open_source).preimage continuous_subtype_val
  open_target := D.d.ψ.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    continuous_fst.comp_continuousOn (D.d.ψ.continuousOn_toFun.comp
      (D.cM.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hx => hx.1) fun _ hx => hx.2)
  continuousOn_invFun := by
    refine continuousOn_iff_continuous_domRestrict.mpr (continuous_induced_rng.mpr ?_)
    refine (D.cM.continuousOn_invFun.comp_continuous (D.d.ψ.continuousOn_invFun.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun u => u.2)
      fun u => (D.d.source_subset (D.d.ψ.map_target u.2)).1).congr fun u => ?_
    have hu' : (u.1, D.cN y) ∈ D.d.ψ.target := u.2
    show D.cM.symm (D.d.ψ.symm (u.1, D.cN y)) = (if _ : (u.1, D.cN y) ∈ D.d.ψ.target then (⟨D.cM.symm (D.d.ψ.symm (u.1, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1
    rw [dif_pos hu']

private lemma manifoldRegularLevelSetChart_symm_val {m k : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    {f : M → N} {y : N} (x₀ : ManifoldRegularLevelSet f y)
    (D : ManifoldSubmersionData m k f y x₀) {u : EuclideanSpace ℝ (Fin (m - k))}
    (hu : (u, D.cN y) ∈ D.d.ψ.target) :
    ((manifoldRegularLevelSetChart x₀ D).symm u).1 = D.cM.symm (D.d.ψ.symm (u, D.cN y)) := by
  show (if h : (u, D.cN y) ∈ D.d.ψ.target then
    (⟨D.cM.symm (D.d.ψ.symm (u, D.cN y)), _⟩ : ManifoldRegularLevelSet f y) else x₀).1 = _
  rw [dif_pos hu]

/-- Charted space structure on `ManifoldRegularLevelSet f y`. -/
@[instance_reducible]
def chartedSpaceManifoldRegularLevelSet {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) {y : N}
    (hreg : IsManifoldRegularValue m k f y) :
    ChartedSpace (EuclideanSpace ℝ (Fin (m - k))) (ManifoldRegularLevelSet f y) where
  atlas := {e | ∃ (x₀ : ManifoldRegularLevelSet f y) (D : ManifoldSubmersionData m k f y x₀),
    e = manifoldRegularLevelSetChart x₀ D}
  chartAt x₀ := manifoldRegularLevelSetChart x₀
    (Classical.choice (exists_manifoldSubmersionData hkm hf hreg x₀))
  mem_chart_source x₀ :=
    ⟨(Classical.choice (exists_manifoldSubmersionData hkm hf hreg x₀)).hxM,
      (Classical.choice (exists_manifoldSubmersionData hkm hf hreg x₀)).d.mem_source⟩
  chart_mem_atlas x₀ := ⟨x₀, _, rfl⟩

/-- **Manifold regular-value submanifold theorem**: `ManifoldRegularLevelSet f y` is a `C^∞`
boundaryless `(m - k)`-manifold. -/
theorem isManifold_manifoldRegularLevelSet {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) {y : N}
    (hreg : IsManifoldRegularValue m k f y) :
    letI := chartedSpaceManifoldRegularLevelSet hkm hf hreg
    IsManifold (𝓡 (m - k)) ∞ (ManifoldRegularLevelSet f y) := by
  let _ := chartedSpaceManifoldRegularLevelSet hkm hf hreg
  refine isManifold_of_contDiffOn (𝓡 (m - k)) ∞ (ManifoldRegularLevelSet f y) ?_
  rintro _ _ ⟨x₁, D₁, rfl⟩ ⟨x₂, D₂, rfl⟩
  let S := ((manifoldRegularLevelSetChart x₁ D₁).symm.trans
    (manifoldRegularLevelSetChart x₂ D₂)).source
  have htrans : ContDiffOn ℝ ∞ (D₁.cM.symm.trans D₂.cM) (D₁.cM.symm.trans D₂.cM).source := by
    have hcomp := (IsManifold.compatible_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) D₁.hcM)
      (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞) D₂.hcM)).1
    simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
      hcomp
  have hg : ContDiffOn ℝ ∞
      (fun u : EuclideanSpace ℝ (Fin (m - k)) =>
        D₂.d.π ((D₁.cM.symm.trans D₂.cM) (D₁.d.ψ.symm (u, D₁.cN y)))) S := by
    refine D₂.d.π.contDiff.comp_contDiffOn (htrans.comp
      (D₁.d.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hu => hu.1) fun u hu => ?_)
    have hu1 : (u, D₁.cN y) ∈ D₁.d.ψ.target := hu.1
    have hu2 : ((manifoldRegularLevelSetChart x₁ D₁).symm u).1 ∈ D₂.cM.source := hu.2.1
    rw [manifoldRegularLevelSetChart_symm_val x₁ D₁ hu1] at hu2
    exact ⟨(D₁.d.source_subset (D₁.d.ψ.map_target hu1)).1, hu2⟩
  refine hg.congr_mono ?_ fun u hu => by
    simpa [S, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  intro u hu
  have hu' : u ∈ S := by simpa [S, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  have hu1 : (u, D₁.cN y) ∈ D₁.d.ψ.target := hu'.1
  have hu2 : D₂.cM ((manifoldRegularLevelSetChart x₁ D₁).symm u).1 ∈ D₂.d.ψ.source := hu'.2.2
  rw [manifoldRegularLevelSetChart_symm_val x₁ D₁ hu1] at hu2
  change (D₂.d.ψ (D₂.cM ((manifoldRegularLevelSetChart x₁ D₁).symm u).1)).1 =
    D₂.d.π (D₂.cM (D₁.cM.symm (D₁.d.ψ.symm (u, D₁.cN y))))
  rw [manifoldRegularLevelSetChart_symm_val x₁ D₁ hu1]
  exact congrArg Prod.fst (D₂.d.eq_pair (D₂.cM (D₁.cM.symm (D₁.d.ψ.symm (u, D₁.cN y)))) hu2)

/-- The inclusion `ManifoldRegularLevelSet f y → M` is `C^∞` smooth. -/
theorem contMDiff_manifoldRegularLevelSet_val {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) {y : N}
    (hreg : IsManifoldRegularValue m k f y) :
    letI := chartedSpaceManifoldRegularLevelSet hkm hf hreg
    ContMDiff (𝓡 (m - k)) (𝓡 m) ∞ (fun x : ManifoldRegularLevelSet f y => x.1) := by
  let _ := chartedSpaceManifoldRegularLevelSet hkm hf hreg
  have _ := isManifold_manifoldRegularLevelSet hkm hf hreg
  intro x₀
  let D := Classical.choice (exists_manifoldSubmersionData hkm hf hreg x₀)
  have htarget := (manifoldRegularLevelSetChart x₀ D).open_target.mem_nhds
    ((manifoldRegularLevelSetChart x₀ D).map_source ⟨D.hxM, D.d.mem_source⟩)
  have hcomp : ContMDiffOn (𝓡 (m - k)) (𝓡 m) ∞
      (fun u : EuclideanSpace ℝ (Fin (m - k)) => D.cM.symm (D.d.ψ.symm (u, D.cN y)))
      {u | (u, D.cN y) ∈ D.d.ψ.target} :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 m) (n := ∞)
      D.hcM)).comp ((D.d.contDiffOn_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hu => hu).contMDiffOn) fun u hu => (D.d.source_subset (D.d.ψ.map_target hu)).1
  have hmem_atlas : manifoldRegularLevelSetChart x₀ D ∈
      atlas (EuclideanSpace ℝ (Fin (m - k))) (ManifoldRegularLevelSet f y) := ⟨x₀, D, rfl⟩
  have hchart_smooth : ContMDiffAt (𝓡 (m - k)) (𝓡 (m - k)) ∞
      (manifoldRegularLevelSetChart x₀ D) x₀ :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓡 (m - k)) (n := ∞)
      hmem_atlas)).contMDiffAt
      ((manifoldRegularLevelSetChart x₀ D).open_source.mem_nhds ⟨D.hxM, D.d.mem_source⟩)
  refine ((hcomp.contMDiffAt htarget).comp x₀ hchart_smooth).congr_of_eventuallyEq ?_
  filter_upwards [(manifoldRegularLevelSetChart x₀ D).open_source.mem_nhds ⟨D.hxM, D.d.mem_source⟩]
    with x hx
  have hleft := congrArg Subtype.val ((manifoldRegularLevelSetChart x₀ D).left_inv hx)
  rw [manifoldRegularLevelSetChart_symm_val x₀ D
    ((manifoldRegularLevelSetChart x₀ D).map_source hx)] at hleft
  exact hleft.symm

/-- When `M` is compact and `N` is `T2Space`, `ManifoldRegularLevelSet f y` packages as a smooth
closed `SingularManifold PUnit ∞ (𝓡 (m - k))`. -/
def regularLevelSetSingularManifold {m k : ℕ} (hkm : k ≤ m)
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] [IsManifold (𝓡 k) ∞ N] [T2Space N]
    {f : M → N} (hf : ContMDiff (𝓡 m) (𝓡 k) ∞ f) {y : N}
    (hreg : IsManifoldRegularValue m k f y) : SingularManifold PUnit ∞ (𝓡 (m - k)) :=
  letI := chartedSpaceManifoldRegularLevelSet hkm hf hreg
  haveI := isManifold_manifoldRegularLevelSet hkm hf hreg
  haveI := compactSpace_manifoldRegularLevelSet hf.continuous y
  { M := ManifoldRegularLevelSet f y, f := fun _ => PUnit.unit, hf := continuous_const }

end ManifoldRegularLevelSet

/-! ### 4. Concrete sanity checks -/

section SanityChecks
open Generators

/-- The squared-norm map `ℝ^{n+1} → ℝ¹`, `x ↦ ‖x‖²`. -/
def normSqMap (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 => ‖x‖ ^ 2)

theorem contDiff_normSqMap (n : ℕ) : ContDiff ℝ ∞ (normSqMap n) :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)).contDiff.comp
    ((contDiff_norm_sq ℝ).of_le le_top)

theorem normSqMap_regularValue_one (n : ℕ) :
    ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      normSqMap n x = WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) →
      Surjective (fderiv ℝ (normSqMap n) x) := by
  intro x _ hx y
  have hx1 : ‖x‖ ^ 2 = 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hx
  have hnorm_sq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  change ∃ a, fderiv ℝ (L ∘ fun z : EuclideanSpace ℝ (Fin (n + 1)) => ‖z‖ ^ 2) x a = y
  rw [(L.hasFDerivAt.comp x hnorm_sq).fderiv]
  refine ⟨((y 0) / 2) • x, ?_⟩
  apply PiLp.ext; intro i; fin_cases i
  simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, hx1, mul_one, smul_eq_mul, L]
  change (2 : ℝ) * (y 0 / 2) = y 0; ring

/-- Sanity check 1: `S^n = {x ∈ ℝ^{n+1} | ‖x‖² = 1}` is a nonempty smooth boundaryless `n`-manifold
as a regular level set of `normSqMap n`. -/
theorem sphere_as_regularLevelSet_isManifold (n : ℕ) :
    letI := chartedSpaceRegularLevelSetOn (Nat.le_add_left 1 n) isOpen_univ
      (contDiff_normSqMap n).contDiffOn (normSqMap_regularValue_one n)
    IsManifold (𝓡 ((n + 1) - 1)) ∞
      (RegularLevelSet (normSqMap n) (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))) ∧
    Nonempty (RegularLevelSet (normSqMap n) (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))) :=
  ⟨isManifold_regularLevelSetOn (Nat.le_add_left 1 n) isOpen_univ
      (contDiff_normSqMap n).contDiffOn (normSqMap_regularValue_one n),
   ⟨⟨EuclideanSpace.single 0 1, trivial, by apply PiLp.ext; intro i; fin_cases i; simp [normSqMap]⟩⟩⟩

/-- Sanity check 2: `rpProj n : S^n → ℝℙ^n` has `[e_0]` as a regular value, giving a compact
`0`-dimensional `SingularManifold` fiber with two distinct points. -/
theorem rpProj_isManifoldRegularValue (n : ℕ) :
    IsManifoldRegularValue n n (rpProj n) (rpBasepoint n) := fun x _ =>
  ((isLocalDiffeomorph_rpProj n x).mfderivToContinuousLinearEquiv (by simp)).surjective

def rpProjFiberSingularManifold (n : ℕ) : SingularManifold PUnit ∞ (𝓡 0) :=
  Nat.sub_self n ▸ regularLevelSetSingularManifold (le_refl n)
    (contMDiff_rpProj n) (rpProj_isManifoldRegularValue n)

theorem rpProjFiber_nontrivial (n : ℕ) :
    Nontrivial (ManifoldRegularLevelSet (rpProj n) (rpBasepoint n)) :=
  ⟨⟨smoothSphereBasepoint n, rfl⟩, ⟨-smoothSphereBasepoint n, rpProj_neg n _⟩, fun h =>
    ne_neg_of_mem_unit_sphere ℝ (smoothSphereBasepoint n) (congrArg Subtype.val h)⟩
end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.Transversality
