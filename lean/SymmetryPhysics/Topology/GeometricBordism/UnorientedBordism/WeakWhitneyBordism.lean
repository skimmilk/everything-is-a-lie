/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.SmoothBordismCore

/-!
# Weak Whitney Embedding and Boundaryless Interior Manifolds

This module establishes:
1. `snocVec : (ℝ^m × ℝ) ≃L[ℝ] ℝ^{m+1}` and `easy_sard_measure_zero_on` (`p < D`).
2. `exists_shear_step_on_compact`: generic shear projection `f - u • a` on a compact subset `K` of
   a boundaryless smooth `m`-manifold (`2 * m < D`), avoiding secant and tangent degeneracies with
   parameter `a` in any nonempty open set `W_open ⊆ ℝ^D`.
3. `exists_weak_whitney_embedding`: every compact Hausdorff smooth `n`-manifold embeds smoothly
   into `EuclideanSpace ℝ (Fin d)` whenever `2 * n + 1 ≤ d`.
4. `InteriorManifold n W`: smooth boundaryless `𝓡 (n + 1)`-manifold structure on the interior of
   any smooth manifold with boundary modelled on `(𝓡 n).prod (𝓡∂ 1)`, together with transfer of
   `ContMDiffAt` and `mfderiv` injectivity.
-/

noncomputable section

open Set Function Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Coordinate splitting `snocVec` and easy Sard on open sets -/

section ShearHelpers

/-- Linear isometry equivalence `ℝ^m × ℝ ≃L[ℝ] ℝ^{m+1}` appending a trailing scalar coordinate. -/
def snocVec (m : ℕ) : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toFun := fun p => (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm
      (Fin.snoc (α := fun _ => ℝ) (fun i => p.1 i) p.2)
    invFun := fun w => (projVec (Nat.le_succ m) w, w (Fin.last m))
    map_add' := fun p q => by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [WithLp.equiv_symm_apply, PiLp.add_apply]
    map_smul' := fun c p => by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
        simp [WithLp.equiv_symm_apply, PiLp.smul_apply]
    left_inv := fun ⟨v, _⟩ => Prod.ext
      (by ext j; change Fin.snoc (α := fun _ => ℝ) (fun i => v i) _ j.castSucc = v j; simp)
      (by simp)
    right_inv := fun w => by
      ext i; refine Fin.lastCases (by simp)
        (fun j => by simp only [Fin.snoc_castSucc, WithLp.equiv_symm_apply, projVec_apply]; rfl) i
    continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i =>
      Fin.lastCases (by convert continuous_snd using 1; ext ⟨v, t⟩; simp)
        (fun j => by convert (EuclideanSpace.proj j).continuous.comp continuous_fst using 1
                     ext ⟨v, t⟩; simp) i
    continuous_invFun := (projVec (Nat.le_succ m)).continuous.prodMk
      (EuclideanSpace.proj (Fin.last m)).continuous }

@[simp] lemma snocVec_last {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    snocVec m (v, t) (Fin.last m) = t := by simp [snocVec]
@[simp] lemma snocVec_castSucc {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) (j : Fin m) :
    snocVec m (v, t) j.castSucc = v j := by simp [snocVec]
@[simp] lemma projVec_snocVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    projVec (Nat.le_succ m) (snocVec m (v, t)) = v := by
  ext j; exact snocVec_castSucc v t j

lemma snocVec_zero_eq_padVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    snocVec m (v, 0) = padVec (Nat.le_succ m) v := by
  ext i; refine Fin.lastCases
    (by rw [snocVec_last, padVec_apply_ge (Nat.le_succ m) v (i := Fin.last m) (le_refl m)])
    (fun j => by rw [snocVec_castSucc, padVec_apply_lt (Nat.le_succ m) v (i := j.castSucc) j.2]; rfl) i
lemma inner_snocVec {m : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin m)) (t₁ t₂ : ℝ) :
    ⟪snocVec m (v₁, t₁), snocVec m (v₂, t₂)⟫ = ⟪v₁, v₂⟫ + t₁ * t₂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_castSucc,
    snocVec_castSucc, snocVec_last, mul_comm t₁ t₂]
lemma norm_sq_snocVec {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    ‖snocVec m (v, t)‖ ^ 2 = ‖v‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_snocVec, sq]
lemma abs_last_le_norm {m : ℕ} (w : EuclideanSpace ℝ (Fin (m + 1))) :
    |w (Fin.last m)| ≤ ‖w‖ := by
  have h := norm_sq_snocVec (projVec (Nat.le_succ m) w) (w (Fin.last m))
  rw [show snocVec m (projVec (Nat.le_succ m) w, w (Fin.last m)) = w from (snocVec m).apply_symm_apply w] at h
  have hsq : |w (Fin.last m)| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [sq_abs]; nlinarith [norm_nonneg (projVec (Nat.le_succ m) w)]
  nlinarith [abs_nonneg (w (Fin.last m)), norm_nonneg w]

/-- Linear equivalence `ℝ^{m + m} ≃L[ℝ] ℝ^m × ℝ^m`. -/
def doubleSplitEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + m)) ≃L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv

/-- Easy Sard on open subsets: if `p < D`, a `C^∞` map from an open subset of `ℝ^p` into `ℝ^D`
has Lebesgue measure-zero image. -/
theorem easy_sard_measure_zero_on {p D : ℕ} (hpD : p < D)
    {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin D)}
    {V : Set (EuclideanSpace ℝ (Fin p))} (hV : IsOpen V) (hg : ContDiffOn ℝ ∞ g V) :
    volume (g '' V) = 0 := by
  have hall : criticalSetOn g V = V := by
    ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp at hle; omega
  rw [← hall]; exact sard_criticalValues_measure_zero hV hg

private lemma mfderiv_chart_symm_surjective {m : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
    (x₀ : U) {x : U} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin m)) x₀).source) :
    Surjective (mfderiv (𝓡 m) (𝓡 m) (chartAt (EuclideanSpace ℝ (Fin m)) x₀).symm
      ((chartAt (EuclideanSpace ℝ (Fin m)) x₀) x)) := by
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 m) (c x)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 m) (c.symm (c x))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin m)))
  have hmd_s : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (c x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 m) (𝓡 m) c (c.symm (c x)) :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀)).contMDiffAt
      (c.open_source.mem_nhds (c.map_target (c.map_source hx)))).mdifferentiableAt (by simp)
  have heq : c ∘ c.symm =ᶠ[𝓝 (c x)] id :=
    Filter.eventuallyEq_of_mem (c.open_target.mem_nhds (c.map_source hx)) fun _ hw => c.right_inv hw
  have hcomp := mfderiv_comp (c x) hmd_c hmd_s; rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  have hinj : Injective (mfderiv (𝓡 m) (𝓡 m) c.symm (c x)) := fun v₁ v₂ hv => by
    have h1 := DFunLike.congr_fun hcomp v₁; have h2 := DFunLike.congr_fun hcomp v₂
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    change v₁ = _ at h1; change v₂ = _ at h2; rw [h1, h2, hv]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj

/-- **Generic shear projection on a compact subset**: given a smooth map `(f, u) : U → ℝ^D × ℝ`
from a boundaryless smooth `m`-manifold `U` which is an injective immersion on a compact set
`K ⊆ U`, and `2 * m < D`, any nonempty open set `W_open ⊆ ℝ^D` contains a shear vector `a` such
that `x ↦ f x - u x • a` is a smooth injective immersion on `K`. -/
theorem exists_shear_step_on_compact {m D : ℕ} (hmD : 2 * m < D)
    {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin m)) U]
    [IsManifold (𝓡 m) ∞ U]
    {K : Set U} (hK : IsCompact K)
    {f : U → EuclideanSpace ℝ (Fin D)} {u : U → ℝ}
    (hf : ContMDiff (𝓡 m) (𝓡 D) ∞ f) (hu : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ u)
    (hinj : Set.InjOn (fun x => (f x, u x)) K)
    (himm : ∀ x ∈ K, ∀ v : TangentSpace (𝓡 m) x,
      mfderiv (𝓡 m) (𝓡 D) f x v = 0 → mfderiv (𝓡 m) 𝓘(ℝ, ℝ) u x v = 0 → v = 0)
    {W_open : Set (EuclideanSpace ℝ (Fin D))} (hW_open : IsOpen W_open) (hW_ne : W_open.Nonempty) :
    ∃ a ∈ W_open,
      Set.InjOn (fun x => f x - u x • a) K ∧
      ∀ x ∈ K, Injective (mfderiv (𝓡 m) (𝓡 D) (fun y => f y - u y • a) x) := by
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover
    (fun x : U => (chartAt (EuclideanSpace ℝ (Fin m)) x).source)
    (fun x => (chartAt (EuclideanSpace ℝ (Fin m)) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  let du : ∀ x : U, TangentSpace (𝓡 m) x → ℝ := fun x v => mfderiv (𝓡 m) 𝓘(ℝ, ℝ) u x v
  let df : ∀ x : U, TangentSpace (𝓡 m) x → EuclideanSpace ℝ (Fin D) := fun x v => mfderiv (𝓡 m) (𝓡 D) f x v
  let B_sec : Set (EuclideanSpace ℝ (Fin D)) :=
    {a | ∃ x ∈ K, ∃ y ∈ K, u x ≠ u y ∧ f x - f y = (u x - u y) • a}
  let B_tan : Set (EuclideanSpace ℝ (Fin D)) :=
    {a | ∃ x ∈ K, ∃ v : TangentSpace (𝓡 m) x, du x v ≠ 0 ∧ df x v = (du x v) • a}
  let e2 := doubleSplitEquiv m
  let p₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e2.toContinuousLinearMap
  let p₂ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))).comp e2.toContinuousLinearMap
  have h2m : m + m < D := by omega
  have hsec_null : volume B_sec = 0 := by
    let gSec : U → U → EuclideanSpace ℝ (Fin (m + m)) → EuclideanSpace ℝ (Fin D) := fun x₀ y₀ z =>
      let c₁ := chartAt (EuclideanSpace ℝ (Fin m)) x₀
      let c₂ := chartAt (EuclideanSpace ℝ (Fin m)) y₀
      (u (c₁.symm (p₁ z)) - u (c₂.symm (p₂ z)))⁻¹ • (f (c₁.symm (p₁ z)) - f (c₂.symm (p₂ z)))
    let VSec : U → U → Set (EuclideanSpace ℝ (Fin (m + m))) := fun x₀ y₀ =>
      let c₁ := chartAt (EuclideanSpace ℝ (Fin m)) x₀
      let c₂ := chartAt (EuclideanSpace ℝ (Fin m)) y₀
      {z | p₁ z ∈ c₁.target ∧ p₂ z ∈ c₂.target ∧ u (c₁.symm (p₁ z)) ≠ u (c₂.symm (p₂ z))}
    have hsub : B_sec ⊆ ⋃ x₀ ∈ s, ⋃ y₀ ∈ s, gSec x₀ y₀ '' VSec x₀ y₀ := by
      rintro a ⟨x, hxK, y, hyK, hune, hfeq⟩
      obtain ⟨x₀, hx₀s, hxc⟩ := mem_iUnion₂.mp (hs_cov hxK)
      obtain ⟨y₀, hy₀s, hyc⟩ := mem_iUnion₂.mp (hs_cov hyK)
      let c₁ := chartAt (EuclideanSpace ℝ (Fin m)) x₀; let c₂ := chartAt (EuclideanSpace ℝ (Fin m)) y₀
      refine mem_iUnion₂.mpr ⟨x₀, hx₀s, mem_iUnion₂.mpr ⟨y₀, hy₀s, ⟨e2.symm (c₁ x, c₂ y), ?_, ?_⟩⟩⟩
      · simp [VSec, p₁, p₂, c₁, c₂, c₁.map_source hxc, c₂.map_source hyc, c₁.left_inv hxc, c₂.left_inv hyc, hune]
      · simp only [gSec, p₁, p₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, c₁, c₂, c₁.left_inv hxc, c₂.left_inv hyc]
        rw [hfeq, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hune), one_smul]
    refine measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr fun x₀ _ =>
      (measure_biUnion_null_iff s.countable_toSet).mpr fun y₀ _ => ?_)
    let c₁ := chartAt (EuclideanSpace ℝ (Fin m)) x₀; let c₂ := chartAt (EuclideanSpace ℝ (Fin m)) y₀
    have hloc : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : U → F},
        ContMDiff (𝓡 m) 𝓘(ℝ, F) ∞ h → ∀ (q₀ : U) (π : EuclideanSpace ℝ (Fin (m + m)) →L[ℝ] EuclideanSpace ℝ (Fin m)),
        ContDiffOn ℝ ∞ (fun z => h ((chartAt (EuclideanSpace ℝ (Fin m)) q₀).symm (π z)))
          (π ⁻¹' (chartAt (EuclideanSpace ℝ (Fin m)) q₀).target) := fun hh q₀ π =>
      contMDiffOn_iff_contDiffOn.mp ((hh.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) q₀))).comp π.contDiff.contMDiff.contMDiffOn (mapsTo_preimage _ _))
    have hu₁ := hloc hu x₀ p₁; have hu₂ := hloc hu y₀ p₂
    have hf₁ := hloc hf x₀ p₁; have hf₂ := hloc hf y₀ p₂
    have hVopen : IsOpen (VSec x₀ y₀) := by
      have heq : VSec x₀ y₀ = (p₁ ⁻¹' c₁.target ∩ p₂ ⁻¹' c₂.target) ∩
          (fun z => u (c₁.symm (p₁ z)) - u (c₂.symm (p₂ z))) ⁻¹' {t | t ≠ 0} := by
        ext z; simp only [VSec, mem_ofPred_eq, mem_inter_iff, mem_preimage, sub_ne_zero, and_assoc]; rfl
      rw [heq]; exact ((hu₁.continuousOn.mono inter_subset_left).sub (hu₂.continuousOn.mono inter_subset_right)).isOpen_inter_preimage
        ((c₁.open_target.preimage p₁.continuous).inter (c₂.open_target.preimage p₂.continuous)) isOpen_ne
    exact easy_sard_measure_zero_on h2m hVopen
      ((((hu₁.mono fun _ hz => hz.1).sub (hu₂.mono fun _ hz => hz.2.1)).inv fun _ hz => sub_ne_zero.mpr hz.2.2).smul
        ((hf₁.mono fun _ hz => hz.1).sub (hf₂.mono fun _ hz => hz.2.1)))
  have htan_null : volume B_tan = 0 := by
    let gTan : U → EuclideanSpace ℝ (Fin (m + m)) → EuclideanSpace ℝ (Fin D) := fun x₀ z =>
      let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
      (fderiv ℝ (u ∘ c.symm) (p₁ z) (p₂ z))⁻¹ • fderiv ℝ (f ∘ c.symm) (p₁ z) (p₂ z)
    let VTan : U → Set (EuclideanSpace ℝ (Fin (m + m))) := fun x₀ =>
      let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
      {z | p₁ z ∈ c.target ∧ fderiv ℝ (u ∘ c.symm) (p₁ z) (p₂ z) ≠ 0}
    have hsub : B_tan ⊆ ⋃ x₀ ∈ s, gTan x₀ '' VTan x₀ := by
      rintro a ⟨x, hxK, v, huv, hfv⟩
      obtain ⟨x₀, hx₀s, hxc⟩ := mem_iUnion₂.mp (hs_cov hxK)
      let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
      have hcx : c.symm (c x) = x := c.left_inv hxc
      have hmd_s : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (c x) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hxc))).mdifferentiableAt (by simp)
      obtain ⟨w, hw⟩ := mfderiv_chart_symm_surjective x₀ hxc (cast (congrArg (TangentSpace (𝓡 m)) hcx.symm) v)
      have h1 : ∀ {x₁ : U} (hx₁ : x₁ = x) (v₁ : TangentSpace (𝓡 m) x₁),
          v₁ = cast (congrArg (TangentSpace (𝓡 m)) hx₁.symm) v →
          (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) u x₁ v₁ : ℝ) = du x v ∧
          (mfderiv (𝓡 m) (𝓡 D) f x₁ v₁ : EuclideanSpace ℝ (Fin D)) = df x v := by
        rintro _ rfl _ rfl; exact ⟨rfl, rfl⟩
      have hdu : fderiv ℝ (u ∘ c.symm) (c x) w = du x v := by
        rw [← mfderiv_eq_fderiv (𝕜 := ℝ)]
        exact (DFunLike.congr_fun (mfderiv_comp (c x) ((hu _).mdifferentiableAt (by simp)) hmd_s) w).trans (h1 hcx _ hw).1
      have hdf : fderiv ℝ (f ∘ c.symm) (c x) w = df x v := by
        rw [← mfderiv_eq_fderiv (𝕜 := ℝ)]
        exact (DFunLike.congr_fun (mfderiv_comp (c x) ((hf _).mdifferentiableAt (by simp)) hmd_s) w).trans (h1 hcx _ hw).2
      refine mem_iUnion₂.mpr ⟨x₀, hx₀s, ⟨e2.symm (c x, w), ?_, ?_⟩⟩
      · simp only [VTan, p₁, p₂, mem_ofPred_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨c.map_source hxc, by rw [hdu]; exact huv⟩
      · simp only [gTan, p₁, p₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply, c, hdu, hdf]
        rw [hfv, smul_smul, inv_mul_cancel₀ huv, one_smul]
    refine measure_mono_null hsub ((measure_biUnion_null_iff s.countable_toSet).mpr fun x₀ _ => ?_)
    let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
    have hu_loc : ContDiffOn ℝ ∞ (u ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.mp (hu.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀)))
    have hf_loc : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓡 m) x₀)))
    have hdu_sm : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (u ∘ c.symm) (p₁ z) (p₂ z)) (p₁ ⁻¹' c.target) :=
      ((hu_loc.fderiv_of_isOpen (m := ∞) c.open_target (by simp)).comp p₁.contDiff.contDiffOn
        (mapsTo_preimage _ _)).clm_apply p₂.contDiff.contDiffOn
    have hdf_sm : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (f ∘ c.symm) (p₁ z) (p₂ z)) (p₁ ⁻¹' c.target) :=
      ((hf_loc.fderiv_of_isOpen (m := ∞) c.open_target (by simp)).comp p₁.contDiff.contDiffOn
        (mapsTo_preimage _ _)).clm_apply p₂.contDiff.contDiffOn
    have hVopen : IsOpen (VTan x₀) := by
      have heq : VTan x₀ = (p₁ ⁻¹' c.target) ∩ (fun z => fderiv ℝ (u ∘ c.symm) (p₁ z) (p₂ z)) ⁻¹' {t | t ≠ 0} := by
        ext z; simp only [VTan, mem_ofPred_eq, mem_inter_iff, mem_preimage]; rfl
      rw [heq]; exact hdu_sm.continuousOn.isOpen_inter_preimage (c.open_target.preimage p₁.continuous) isOpen_ne
    exact easy_sard_measure_zero_on h2m hVopen
      (((hdu_sm.mono fun _ hz => hz.1).inv fun _ hz => hz.2).smul (hdf_sm.mono fun _ hz => hz.1))
  have hnot_sub : ¬ W_open ⊆ B_sec ∪ B_tan := fun hsub =>
    (hW_open.measure_pos volume hW_ne).ne' (measure_mono_null hsub (measure_union_null hsec_null htan_null))
  obtain ⟨a, haW, ha_good⟩ := Set.not_subset.mp hnot_sub
  refine ⟨a, haW, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have hsub : f x - f y = (u x - u y) • a := by rw [sub_smul]; exact sub_eq_sub_iff_sub_eq_sub.mp hxy
    by_cases hu_eq : u x = u y
    · exact hinj hx hy (Prod.ext (by rw [hu_eq, sub_self, zero_smul] at hsub; exact sub_eq_zero.mp hsub) hu_eq)
    · exact (ha_good (Or.inl ⟨x, hx, y, hy, hu_eq, hsub⟩)).elim
  · let L : EuclideanSpace ℝ (Fin D) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin D) :=
      ContinuousLinearMap.fst ℝ _ _ - (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ _ _) a)
    have hmf_f := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hmf_u := ((hu x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hfu : HasMFDerivAt (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin D) × ℝ) (fun y => (f y, u y)) x
        ((mfderiv (𝓡 m) (𝓡 D) f x).prod (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) u x)) :=
      ⟨hmf_f.1.prodMk hmf_u.1, hmf_f.2.prodMk hmf_u.2⟩
    have hcomp := (L.hasFDerivAt.hasMFDerivAt.comp x hfu).mfderiv
    have hmf_eq : ∀ v : TangentSpace (𝓡 m) x,
        (mfderiv (𝓡 m) (𝓡 D) (fun y => f y - u y • a) x v : EuclideanSpace ℝ (Fin D)) =
          df x v - (du x v) • a := fun v => DFunLike.congr_fun hcomp v
    intro v₁ v₂ hv
    have h0 : (mfderiv (𝓡 m) (𝓡 D) (fun y => f y - u y • a) x (v₁ - v₂) : EuclideanSpace ℝ (Fin D)) = 0 := by
      rw [map_sub, hv, sub_self]
    rw [hmf_eq] at h0
    have hfeq : df x (v₁ - v₂) = (du x (v₁ - v₂)) • a := sub_eq_zero.mp h0
    by_cases hu0 : du x (v₁ - v₂) = 0
    · exact sub_eq_zero.mp (himm x hx (v₁ - v₂) (by change df x (v₁ - v₂) = 0; rw [hfeq, hu0, zero_smul]) hu0)
    · exact (ha_good (Or.inr ⟨x, hx, v₁ - v₂, hu0, hfeq⟩)).elim

end ShearHelpers

/-! ### 2. Weak Whitney embedding theorem (`M^n ↪ ℝ^d` for `2 * n + 1 ≤ d`) -/

section WeakWhitney

private theorem exists_weak_whitney_drop {n d : ℕ} (hd : 2 * n + 1 ≤ d)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [CompactSpace M] :
    ∀ k : ℕ, (∃ e : M → EuclideanSpace ℝ (Fin (d + k)),
      ContMDiff (𝓡 n) (𝓡 (d + k)) ∞ e ∧ Injective e ∧
      ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (d + k)) e x)) →
    ∃ e : M → EuclideanSpace ℝ (Fin d),
      ContMDiff (𝓡 n) (𝓡 d) ∞ e ∧ Injective e ∧
      ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 d) e x)
  | 0, h => h
  | k + 1, ⟨e, he, he_inj, he_imm⟩ => by
    apply exists_weak_whitney_drop hd k
    let pr : EuclideanSpace ℝ (Fin (d + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + k)) := projVec (Nat.le_succ (d + k))
    let lc : EuclideanSpace ℝ (Fin (d + k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (d + k))
    have hf : ContMDiff (𝓡 n) (𝓡 (d + k)) ∞ (pr ∘ e) := pr.contDiff.contMDiff.comp he
    have hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (lc ∘ e) := lc.contDiff.contMDiff.comp he
    have hinj : Set.InjOn (fun x => ((pr ∘ e) x, (lc ∘ e) x)) Set.univ := fun _ _ _ _ hxy =>
      he_inj ((snocVec (d + k)).symm.injective hxy)
    have himm : ∀ x ∈ Set.univ, ∀ v : TangentSpace (𝓡 n) x,
        mfderiv (𝓡 n) (𝓡 (d + k)) (pr ∘ e) x v = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (lc ∘ e) x v = 0 → v = 0 := by
      intro x _ v hfv huv
      set w : EuclideanSpace ℝ (Fin (d + k + 1)) := mfderiv (𝓡 n) (𝓡 (d + k + 1)) e x v
      have h1 : pr w = 0 := by
        have hc := DFunLike.congr_fun (mfderiv_comp x pr.differentiableAt.mdifferentiableAt ((he x).mdifferentiableAt (by simp))) v
        rw [mfderiv_eq_fderiv, pr.fderiv] at hc; exact hc.symm.trans hfv
      have h2 : lc w = 0 := by
        have hc := DFunLike.congr_fun (mfderiv_comp x lc.differentiableAt.mdifferentiableAt ((he x).mdifferentiableAt (by simp))) v
        rw [mfderiv_eq_fderiv, lc.fderiv] at hc; exact hc.symm.trans huv
      exact he_imm x (by rw [map_zero]; exact (snocVec (d + k)).symm.injective (Prod.ext h1 h2))
    obtain ⟨a, _, ha_inj, ha_imm⟩ := exists_shear_step_on_compact (by omega : 2 * n < d + k)
      isCompact_univ hf hu hinj himm isOpen_univ ⟨0, mem_univ _⟩
    exact ⟨fun x => pr (e x) - lc (e x) • a,
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).contMDiff.comp (hf.prodMk_space hu),
      injOn_univ.mp ha_inj, fun x => ha_imm x (mem_univ x)⟩

/-- **Weak Whitney Embedding Theorem**: every compact Hausdorff smooth `n`-manifold embeds smoothly
into `EuclideanSpace ℝ (Fin d)` for every `d ≥ 2 * n + 1`. -/
theorem exists_weak_whitney_embedding {n d : ℕ} (hd : 2 * n + 1 ≤ d)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ e : M → EuclideanSpace ℝ (Fin d),
      ContMDiff (𝓡 n) (𝓡 d) ∞ e ∧ Injective e ∧
      ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 d) e x) := by
  obtain ⟨L, e₀, he₀, he₀_emb, he₀_imm⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := M)
  by_cases hLd : L ≤ d
  · refine ⟨padVec hLd ∘ e₀, (padVec hLd).contDiff.contMDiff.comp he₀,
      (padVec_injective hLd).comp he₀_emb.injective, fun x => ?_⟩
    have hc := mfderiv_comp x (padVec hLd).differentiableAt.mdifferentiableAt ((he₀ x).mdifferentiableAt (by simp))
    rw [hc, mfderiv_eq_fderiv, (padVec hLd).fderiv]
    exact (padVec_injective hLd).comp (he₀_imm x)
  · have hdl : d ≤ L := le_of_not_ge hLd
    let eqL : EuclideanSpace ℝ (Fin L) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + (L - d))) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Nat.add_sub_of_le hdl])).toContinuousLinearEquiv
    refine exists_weak_whitney_drop hd (L - d) ⟨eqL ∘ e₀, eqL.contDiff.contMDiff.comp he₀,
      eqL.injective.comp he₀_emb.injective, fun x => ?_⟩
    have hc := mfderiv_comp x eqL.differentiableAt.mdifferentiableAt ((he₀ x).mdifferentiableAt (by simp))
    rw [hc, mfderiv_eq_fderiv, eqL.fderiv]
    exact eqL.injective.comp (he₀_imm x)

end WeakWhitney

/-! ### 3. Smooth boundaryless `𝓡 (n + 1)` structure on the interior of a manifold with boundary -/

section InteriorManifold

/-- Linear equivalence `(ℝ^n × ℝ^1) ≃L[ℝ] ℝ^{n+1}`. -/
def prodFinOneEquiv (n : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  { toFun := fun p => snocVec n (p.1, p.2 0)
    invFun := fun y => (projVec (Nat.le_succ n) y, (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ => y (Fin.last n))
    map_add' := fun p q => by
      change snocVec n (p.1 + q.1, p.2 0 + q.2 0) = snocVec n (p.1, p.2 0) + snocVec n (q.1, q.2 0)
      rw [← map_add]; rfl
    map_smul' := fun c p => by
      change snocVec n (c • p.1, c * p.2 0) = c • snocVec n (p.1, p.2 0)
      rw [← map_smul]; rfl
    left_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (by ext i; rw [Subsingleton.elim i 0]; simp)
    right_inv := fun y => by
      ext i; refine Fin.lastCases (by simp) (fun j => by rw [snocVec_castSucc]; rfl) i
    continuous_toFun := (snocVec n).continuous.comp (continuous_fst.prodMk ((EuclideanSpace.proj 0).continuous.comp continuous_snd))
    continuous_invFun := (projVec (Nat.le_succ n)).continuous.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (EuclideanSpace.proj (Fin.last n)).continuous)) }

/-- The open interior of a smooth manifold with boundary modelled on `(𝓡 n).prod (𝓡∂ 1)`,
equipped with a boundaryless `𝓡 (n + 1)` smooth manifold structure. -/
structure InteriorManifold (n : ℕ) (W : Type*) [TopologicalSpace W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W] where
  val : W
  isInt : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint val

namespace InteriorManifold

variable {n : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]

instance : TopologicalSpace (InteriorManifold n W) :=
  TopologicalSpace.induced InteriorManifold.val inferInstance
instance [T2Space W] : T2Space (InteriorManifold n W) :=
  T2Space.of_injective_continuous (fun a b h => by cases a; cases b; cases h; rfl) continuous_induced_dom
lemma val_injective : Injective (InteriorManifold.val (n := n) (W := W)) := fun a b h => by
  cases a; cases b; cases h; rfl
lemma continuous_val : Continuous (InteriorManifold.val (n := n) (W := W)) := continuous_induced_dom
lemma isInducing_val : IsInducing (InteriorManifold.val (n := n) (W := W)) := ⟨rfl⟩
lemma isOpenEmbedding_val [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] :
    Topology.IsOpenEmbedding (InteriorManifold.val (n := n) (W := W)) :=
  ⟨⟨⟨rfl⟩, val_injective⟩, by
    have hr : Set.range (InteriorManifold.val (n := n) (W := W)) = ((𝓡 n).prod (𝓡∂ 1)).interior W := by
      ext w; exact ⟨fun ⟨z, hz⟩ => hz ▸ z.isInt, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
    rw [hr]; exact ((𝓡 n).prod (𝓡∂ 1)).isOpen_interior enatTop_ne_zero⟩

/-- Open partial homeomorphism from `{p | 0 < p.2.1 0}` in `ℝ^n × EuclideanHalfSpace 1` to
`{y | 0 < y (Fin.last n)}` in `ℝ^{n+1}`. -/
def halfPosChart (n : ℕ) :
    OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))
      (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun p := snocVec n (p.1, p.2.1 0)
  invFun y := (projVec (Nat.le_succ n) y, mkHalfClamped (y (Fin.last n)))
  source := {p | 0 < p.2.1 0}; target := {y | 0 < y (Fin.last n)}
  map_source' _ hp := by simpa using hp
  map_target' y hy := lt_max_of_lt_left (show 0 < y (Fin.last n) from hy)
  left_inv' p hp := Prod.ext (by simp)
    (by ext i; rw [Subsingleton.elim i 0]; simp [mkHalfClamped_val_zero, max_eq_left (show 0 < p.2.1 0 from hp).le])
  right_inv' y hy := by
    ext i; refine Fin.lastCases (by simp [mkHalfClamped_val_zero, max_eq_left (show 0 < y (Fin.last n) from hy).le])
      (fun j => by rw [snocVec_castSucc]; rfl) i
  open_source := isOpen_lt continuous_const (continuous_halfCoord.comp continuous_snd)
  open_target := isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous
  continuousOn_toFun := ((snocVec n).continuous.comp (continuous_fst.prodMk (continuous_halfCoord.comp continuous_snd))).continuousOn
  continuousOn_invFun := ((projVec (Nat.le_succ n)).continuous.prodMk
    (continuous_mkHalfClamped.comp (EuclideanSpace.proj (Fin.last n)).continuous)).continuousOn

/-- Open partial homeomorphism identifying `InteriorManifold n W` with `interior W`. -/
def valOpenHomeo [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] (z₀ : InteriorManifold n W) :
    OpenPartialHomeomorph (InteriorManifold n W) W where
  toFun := InteriorManifold.val
  invFun w := if hw : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w then ⟨w, hw⟩ else z₀
  source := Set.univ
  target := ((𝓡 n).prod (𝓡∂ 1)).interior W
  map_source' z _ := z.isInt; map_target' _ _ := mem_univ _; left_inv' z _ := by simp [z.isInt]
  right_inv' w hw := by
    have hw' : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w := hw
    change (if h : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w then (⟨w, h⟩ : InteriorManifold n W) else z₀).val = w
    rw [dif_pos hw']
  open_source := isOpen_univ; open_target := ((𝓡 n).prod (𝓡∂ 1)).isOpen_interior enatTop_ne_zero
  continuousOn_toFun := continuous_val.continuousOn
  continuousOn_invFun w hw := by
    have hw' : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w := hw
    rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr
      ((((𝓡 n).prod (𝓡∂ 1)).isOpen_interior enatTop_ne_zero).mem_nhds hw), isInducing_val.tendsto_nhds_iff]
    rw [show (if h : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w then (⟨w, h⟩ : InteriorManifold n W) else z₀).val = w
      from by rw [dif_pos hw']]
    exact tendsto_id.congr' (Filter.eventuallyEq_of_mem
      ((((𝓡 n).prod (𝓡∂ 1)).isOpen_interior enatTop_ne_zero).mem_nhds hw) fun w' hw'' =>
        by have h' : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w' := hw''
           change w' = (if h : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint w' then (⟨w', h⟩ : InteriorManifold n W) else z₀).val
           rw [dif_pos h'])

/-- Lift a boundary-manifold chart `e` of `W` to a boundaryless `ℝ^{n+1}`-chart on `InteriorManifold n W`. -/
def liftChart [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] (z₀ : InteriorManifold n W)
    (e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))) :
    OpenPartialHomeomorph (InteriorManifold n W) (EuclideanSpace ℝ (Fin (n + 1))) :=
  ((valOpenHomeo z₀).trans e).trans (halfPosChart n)

lemma mem_interior_range_prod_iff (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) :
    p ∈ interior (Set.range ((𝓡 n).prod (𝓡∂ 1))) ↔ 0 < p.2 0 := by
  have hrange : interior (Set.range ((𝓡 n).prod (𝓡∂ 1))) =
      interior (Set.range (𝓡 n)) ×ˢ interior (Set.range (𝓡∂ 1)) := by
    rw [← interior_prod_eq, ← range_prodMap, modelWithCorners_prod_coe]
  rw [hrange, mem_prod, (𝓡 n).range_eq_univ, interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
  simp

lemma mem_liftChart_source [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] (z₀ : InteriorManifold n W)
    {e : OpenPartialHomeomorph W (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1))}
    (he : e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W)
    {z : InteriorManifold n W} (hz : z.val ∈ e.source) :
    z ∈ (liftChart z₀ e).source := by
  have hint := (((𝓡 n).prod (𝓡∂ 1)).isInteriorPoint_iff_of_mem_atlas enatTop_ne_zero he hz).mp z.isInt
  have hmem : ((𝓡 n).prod (𝓡∂ 1)) (e z.val) ∈ interior (Set.range ((𝓡 n).prod (𝓡∂ 1))) :=
    interior_mono (fun _ h => e.extend_target_subset_range h) hint
  exact ⟨⟨mem_univ z, hz⟩, (mem_interior_range_prod_iff _).mp hmem⟩

/-- Boundaryless `ChartedSpace` structure on `InteriorManifold n W` modelled on `ℝ^{n+1}`. -/
instance instChartedSpaceInteriorManifold [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] :
    ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) (InteriorManifold n W) where
  atlas := {φ | ∃ (z₀ : InteriorManifold n W) (e : OpenPartialHomeomorph W _),
    e ∈ atlas (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W ∧ φ = liftChart z₀ e}
  chartAt z := liftChart z (chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) z.val)
  mem_chart_source z := mem_liftChart_source z (chart_mem_atlas _ z.val) (mem_chart_source _ z.val)
  chart_mem_atlas z := ⟨z, chartAt _ z.val, chart_mem_atlas _ z.val, rfl⟩

/-- `InteriorManifold n W` is a `C^∞` boundaryless `(n + 1)`-manifold modelled on `𝓡 (n + 1)`. -/
instance instIsManifoldInteriorManifold [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W] :
    IsManifold (𝓡 (n + 1)) ∞ (InteriorManifold n W) := by
  refine isManifold_of_contDiffOn (𝓡 (n + 1)) ∞ (InteriorManifold n W) ?_
  rintro _ _ ⟨z₁, e₁, he₁, rfl⟩ ⟨z₂, e₂, he₂, rfl⟩
  let J := (𝓡 n).prod (𝓡∂ 1)
  have hcomp : ContDiffOn ℝ ∞ (J ∘ (e₂ ∘ e₁.symm) ∘ J.symm)
      (J.symm ⁻¹' e₁.target ∩ J.symm ⁻¹' (e₁.symm ⁻¹' e₂.source) ∩ Set.range J) :=
    (IsManifold.compatible_of_mem_maximalAtlas (I := J) (n := ∞)
      (IsManifold.subset_maximalAtlas (I := J) (n := ∞) he₁)
      (IsManifold.subset_maximalAtlas (I := J) (n := ∞) he₂)).1
  let S := ((liftChart z₁ e₁).symm.trans (liftChart z₂ e₂)).source
  have hmaps : MapsTo (prodFinOneEquiv n).symm S
      (J.symm ⁻¹' e₁.target ∩ J.symm ⁻¹' (e₁.symm ⁻¹' e₂.source) ∩ Set.range J) := by
    intro y hy
    have hsym : J.symm ((prodFinOneEquiv n).symm y) = (halfPosChart n).symm y := by
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
    have hmem_range : (prodFinOneEquiv n).symm y ∈ Set.range J := by
      refine ⟨(halfPosChart n).symm y, Prod.ext rfl ?_⟩
      ext i; rw [Subsingleton.elim i 0]
      change max (y (Fin.last n)) 0 = y (Fin.last n); exact max_eq_left (show 0 < y (Fin.last n) from hy.1.1).le
    refine ⟨⟨?_, ?_⟩, hmem_range⟩
    · change J.symm ((prodFinOneEquiv n).symm y) ∈ e₁.target; rw [hsym]; exact hy.1.2.1
    · change e₁.symm (J.symm ((prodFinOneEquiv n).symm y)) ∈ e₂.source
      rw [hsym]; have h2 : ((valOpenHomeo z₁).symm (e₁.symm ((halfPosChart n).symm y))).val ∈ e₂.source := hy.2.1.2
      rwa [show ((valOpenHomeo z₁).symm (e₁.symm ((halfPosChart n).symm y))).val =
        e₁.symm ((halfPosChart n).symm y) from (valOpenHomeo z₁).right_inv hy.1.2.2] at h2
  refine ((prodFinOneEquiv n).contDiff.comp_contDiffOn
    (hcomp.comp (prodFinOneEquiv n).symm.contDiff.contDiffOn hmaps)).congr_mono ?_ ?_
  · intro y hy
    have hsym : J.symm ((prodFinOneEquiv n).symm y) = (halfPosChart n).symm y := by
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
    have hyS : y ∈ S := by simpa [S, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy
    have hint : e₁.symm ((halfPosChart n).symm y) ∈ (valOpenHomeo z₁).target := hyS.1.2.2
    change halfPosChart n (e₂ ((valOpenHomeo z₁) ((valOpenHomeo z₁).symm (e₁.symm ((halfPosChart n).symm y))))) =
      prodFinOneEquiv n (J (e₂ (e₁.symm (J.symm ((prodFinOneEquiv n).symm y)))))
    rw [hsym, (valOpenHomeo z₁).right_inv hint]; rfl
  · intro y hy; simpa [S, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy

/-- Any map `f : W → F` that is `C^∞` at `z.val` in the manifold-with-boundary structure is `C^∞`
at `z` on the boundaryless interior manifold `InteriorManifold n W`. -/
theorem contMDiffAt_comp_val [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W → F} {z : InteriorManifold n W}
    (hf : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ f z.val) :
    ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, F) ∞ (f ∘ InteriorManifold.val) z := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) z.val
  have hpos : 0 < (e z.val).2.1 0 := (mem_liftChart_source z (chart_mem_atlas _ z.val) (mem_chart_source _ z.val)).2
  have hcd_at : ContDiffAt ℝ ∞ (f ∘ e.symm ∘ J.symm) (J (e z.val)) :=
    (contMDiffAt_iff.mp hf).2.contDiffAt (mem_interior_iff_mem_nhds.mp ((mem_interior_range_prod_iff _).mpr hpos))
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt.comp continuous_val.continuousAt, ?_⟩
  have hcomp : ContDiffAt ℝ ∞ ((f ∘ e.symm ∘ J.symm) ∘ (prodFinOneEquiv n).symm) ((liftChart z e) z) := by
    have hpt : (prodFinOneEquiv n).symm ((liftChart z e) z) = J (e z.val) :=
      (prodFinOneEquiv n).symm_apply_apply (J (e z.val))
    exact (hpt ▸ hcd_at).comp _ (prodFinOneEquiv n).symm.contDiff.contDiffAt
  have hy₀ : (liftChart z e) z ∈ (liftChart z e).target :=
    (liftChart z e).map_source (mem_liftChart_source z (chart_mem_atlas _ z.val) (mem_chart_source _ z.val))
  refine (hcomp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(liftChart z e).open_target.mem_nhds hy₀] with y hy
  have hsym : J.symm ((prodFinOneEquiv n).symm y) = (halfPosChart n).symm y := by
    refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
  change f ((valOpenHomeo z) ((valOpenHomeo z).symm (e.symm ((halfPosChart n).symm y)))) =
    f (e.symm (J.symm ((prodFinOneEquiv n).symm y)))
  rw [hsym, (valOpenHomeo z).right_inv hy.2.2]

theorem contMDiff_comp_val [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W → F} (hf : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ f) :
    ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, F) ∞ (f ∘ InteriorManifold.val (n := n)) :=
  fun z => contMDiffAt_comp_val (hf z.val)

/-- Injectivity of `mfderiv` transfers from `W` to `InteriorManifold n W` at every interior point. -/
theorem injective_mfderiv_comp_val [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : W → F} {z : InteriorManifold n W}
    (hf : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ f z.val)
    (hinj : Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) f z.val)) :
    Injective (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, F) (f ∘ InteriorManifold.val) z) := by
  let J := (𝓡 n).prod (𝓡∂ 1)
  let e := chartAt (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) z.val
  have hpos : 0 < (e z.val).2.1 0 := (mem_liftChart_source z (chart_mem_atlas _ z.val) (mem_chart_source _ z.val)).2
  have hmem_nhds : Set.range J ∈ 𝓝 (J (e z.val)) :=
    mem_interior_iff_mem_nhds.mp ((mem_interior_range_prod_iff _).mpr hpos)
  have hdiffW : DifferentiableAt ℝ (f ∘ e.symm ∘ J.symm) (J (e z.val)) :=
    ((contMDiffAt_iff.mp hf).2.contDiffAt hmem_nhds).differentiableAt (by simp)
  have hW : HasMFDerivAt J 𝓘(ℝ, F) f z.val (fderiv ℝ (f ∘ e.symm ∘ J.symm) (J (e z.val))) :=
    ⟨hf.continuousAt, hdiffW.hasFDerivAt.hasFDerivWithinAt⟩
  have hy₀ : (liftChart z e) z ∈ (liftChart z e).target :=
    (liftChart z e).map_source (mem_liftChart_source z (chart_mem_atlas _ z.val) (mem_chart_source _ z.val))
  have hpt : (prodFinOneEquiv n).symm ((liftChart z e) z) = J (e z.val) :=
    (prodFinOneEquiv n).symm_apply_apply (J (e z.val))
  have heq : (f ∘ InteriorManifold.val) ∘ (liftChart z e).symm =ᶠ[𝓝 ((liftChart z e) z)]
      (f ∘ e.symm ∘ J.symm) ∘ (prodFinOneEquiv n).symm := by
    filter_upwards [(liftChart z e).open_target.mem_nhds hy₀] with y hy
    have hsym : J.symm ((prodFinOneEquiv n).symm y) = (halfPosChart n).symm y := by
      refine Prod.ext rfl ?_; ext i; rw [Subsingleton.elim i 0]; rfl
    change f ((valOpenHomeo z) ((valOpenHomeo z).symm (e.symm ((halfPosChart n).symm y)))) =
      f (e.symm (J.symm ((prodFinOneEquiv n).symm y)))
    rw [hsym, (valOpenHomeo z).right_inv hy.2.2]
  have hI : HasMFDerivAt (𝓡 (n + 1)) 𝓘(ℝ, F) (f ∘ InteriorManifold.val) z
      ((fderiv ℝ (f ∘ e.symm ∘ J.symm) (J (e z.val))).comp (prodFinOneEquiv n).symm.toContinuousLinearMap) :=
    ⟨(contMDiffAt_comp_val hf).continuousAt,
      (((show HasFDerivAt (f ∘ e.symm ∘ J.symm) (fderiv ℝ (f ∘ e.symm ∘ J.symm) (J (e z.val)))
        ((prodFinOneEquiv n).symm ((liftChart z e) z)) by rw [hpt]; exact hdiffW.hasFDerivAt).comp
        ((liftChart z e) z) (prodFinOneEquiv n).symm.hasFDerivAt).congr_of_eventuallyEq heq).hasFDerivWithinAt⟩
  rw [hI.mfderiv]; intro v₁ v₂ hv
  exact (prodFinOneEquiv n).symm.injective (hinj (by rw [hW.mfderiv]; exact hv))

end InteriorManifold

end InteriorManifold

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
