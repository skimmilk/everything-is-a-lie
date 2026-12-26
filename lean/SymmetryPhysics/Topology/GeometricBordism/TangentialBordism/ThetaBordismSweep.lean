/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismTrans
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar-Sweep Immersion Engine and Horizontal Ambient Shifts

Constructs:
1. `planarSweepPsi`, `contDiff_planarSweepPsi`, `hasFDerivAt_planarSweepPsi`, and
   `planarSweep_smooth_imm_gauss`: a unified smooth planar-sweep engine in the
   `(e_j, e_{n+k})`-plane whose differential is `Q(u) ∘ S_λ` (planar rotation by `β(u)` composed
   with vertical speed scaling `λ = x_j β'(u) + V(u)`), proving its normal Gauss map is
   `planarRot (β u) • normalGaussMap e x`.
2. `ThetaSingularManifold.shift` and `ThetaBordism.shift`: horizontal ambient translation by any
   vector `v ∈ ℝ^{n+k}`, preserving `θ`-structures pointwise.
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Unified Planar-Sweep Engine -/

section PlanarSweep

/-- Planar sweep map `Ψ : ℝ^{m+1} → ℝ^{m+1}` rotating the `(e_j, e_m)`-plane by angle `β(u)`
along the curve `(a(u), b(u))`, where `u = z_m` is the last coordinate. -/
def planarSweepPsi {m : ℕ} (j : Fin m) (a b β : ℝ → ℝ)
    (z : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i : Fin (m + 1) =>
    if i = Fin.castSucc j then z (Fin.castSucc j) * Real.cos (β (z (Fin.last m))) + a (z (Fin.last m))
    else if i = Fin.last m then z (Fin.castSucc j) * Real.sin (β (z (Fin.last m))) + b (z (Fin.last m))
    else z i

lemma contDiff_planarSweepPsi {m : ℕ} (j : Fin m) {a b β : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (planarSweepPsi j a b β) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  have hpi : ∀ r : Fin (m + 1), ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) => z r) :=
    fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff
  have hcomp : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin (m + 1)) =>
      fun i : Fin (m + 1) => (planarSweepPsi j a b β z).ofLp i) := by
    rw [contDiff_pi]; intro i
    by_cases h1 : i = Fin.castSucc j
    · subst h1
      have : (fun z => (planarSweepPsi j a b β z).ofLp (Fin.castSucc j)) =
          fun z => z (Fin.castSucc j) * Real.cos (β (z (Fin.last m))) + a (z (Fin.last m)) := by
        ext z; simp [planarSweepPsi]
      rw [this]
      exact ((hpi _).mul (Real.contDiff_cos.comp (hβ.comp (hpi _)))).add (ha.comp (hpi _))
    · by_cases h2 : i = Fin.last m
      · subst h2
        have hne : Fin.last m ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
        have : (fun z => (planarSweepPsi j a b β z).ofLp (Fin.last m)) =
            fun z => z (Fin.castSucc j) * Real.sin (β (z (Fin.last m))) + b (z (Fin.last m)) := by
          ext z; simp [planarSweepPsi, hne]
        rw [this]
        exact ((hpi _).mul (Real.contDiff_sin.comp (hβ.comp (hpi _)))).add (hb.comp (hpi _))
      · have : (fun z => (planarSweepPsi j a b β z).ofLp i) = fun z => z i := by
          ext z; simp [planarSweepPsi, h1, h2]
        rw [this]; exact hpi i
  exact e.contDiff.comp hcomp

/-- Linearized derivative of `planarSweepPsi`: rotation by `β(u)` in the `(e_j, e_m)`-plane
composed with scaling the last coordinate by `λ = z_j β'(u) + V(u)`. -/
def planarSweepDeriv {m : ℕ} (j : Fin m) (θ lam : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i : Fin (m + 1) =>
        if i = Fin.castSucc j then v (Fin.castSucc j) * Real.cos θ - lam * Real.sin θ * v (Fin.last m)
        else if i = Fin.last m then v (Fin.castSucc j) * Real.sin θ + lam * Real.cos θ * v (Fin.last m)
        else v i
      map_add' := fun v w => by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

lemma hasFDerivAt_planarSweepPsi {m : ℕ} (j : Fin m) {a b β V : ℝ → ℝ}
    (ha : ∀ u, HasDerivAt a (-V u * Real.sin (β u)) u)
    (hb : ∀ u, HasDerivAt b (V u * Real.cos (β u)) u)
    (hβ : Differentiable ℝ β) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (planarSweepPsi j a b β)
      (planarSweepDeriv j (β (z (Fin.last m)))
        (z (Fin.castSucc j) * deriv β (z (Fin.last m)) + V (z (Fin.last m)))) z := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm
  let lam := z (Fin.castSucc j) * deriv β (z (Fin.last m)) + V (z (Fin.last m))
  let L := planarSweepDeriv j (β (z (Fin.last m))) lam
  have hpi : ∀ r : Fin (m + 1), HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w r)
      (EuclideanSpace.proj (𝕜 := ℝ) r) z := fun r => (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt
  have hβz : HasDerivAt β (deriv β (z (Fin.last m))) (z (Fin.last m)) := (hβ _).hasDerivAt
  have hcoords : ∀ i : Fin (m + 1),
      HasFDerivAt (fun w => (planarSweepPsi j a b β w).ofLp i) ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) z := by
    intro i
    by_cases h1 : i = Fin.castSucc j
    · subst h1
      have hfn : (fun w => (planarSweepPsi j a b β w).ofLp (Fin.castSucc j)) =
          fun w => w (Fin.castSucc j) * Real.cos (β (w (Fin.last m))) + a (w (Fin.last m)) := by
        ext w; simp [planarSweepPsi]
      rw [hfn]
      have hcos : HasDerivAt (fun u => Real.cos (β u))
          (-Real.sin (β (z (Fin.last m))) * deriv β (z (Fin.last m))) (z (Fin.last m)) :=
        (Real.hasDerivAt_cos _).comp _ hβz
      have h1d := ((hpi (Fin.castSucc j)).mul (hcos.comp_hasFDerivAt z (hpi (Fin.last m)))).add
        ((ha _).comp_hasFDerivAt z (hpi (Fin.last m)))
      refine h1d.congr_fderiv ?_
      ext v; simp [L, lam, planarSweepDeriv]; ring
    · by_cases h2 : i = Fin.last m
      · subst h2
        have hne : Fin.last m ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
        have hfn : (fun w => (planarSweepPsi j a b β w).ofLp (Fin.last m)) =
            fun w => w (Fin.castSucc j) * Real.sin (β (w (Fin.last m))) + b (w (Fin.last m)) := by
          ext w; simp [planarSweepPsi, hne]
        rw [hfn]
        have hsin : HasDerivAt (fun u => Real.sin (β u))
            (Real.cos (β (z (Fin.last m))) * deriv β (z (Fin.last m))) (z (Fin.last m)) :=
          (Real.hasDerivAt_sin _).comp _ hβz
        have h2d := ((hpi (Fin.castSucc j)).mul (hsin.comp_hasFDerivAt z (hpi (Fin.last m)))).add
          ((hb _).comp_hasFDerivAt z (hpi (Fin.last m)))
        refine h2d.congr_fderiv ?_
        ext v; simp [L, lam, planarSweepDeriv, hne]; ring
      · have hfn : (fun w => (planarSweepPsi j a b β w).ofLp i) = fun w => w i := by
          ext w; simp [planarSweepPsi, h1, h2]
        rw [hfn]
        refine (hpi i).congr_fderiv ?_
        ext v; simp [L, planarSweepDeriv, h1, h2]
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp z (hasFDerivAt_pi.mpr hcoords)
  refine hcomp.congr_fderiv ?_
  ext v i; simp [e, L, lam]

/-- Orthogonal linear isometry `Q(θ)` given by `planarRot (Fin.castSucc j) (Fin.last m) θ`. -/
def planarRotIso {m : ℕ} (j : Fin m) (θ : ℝ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  let A := planarRot (N := m + 1) (Fin.castSucc j) (Fin.last m) (Fin.castSucc_lt_last j).ne θ
  have hAtA : A.1ᵀ * A.1 = 1 := by
    have h := A.2.1.1; rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hAAt : A.1 * A.1ᵀ = 1 := by
    have h := A.2.1.2; rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  { toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toEuclideanLin A.1) (Matrix.toEuclideanLin A.1ᵀ)
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLpLin_apply]
        rw [Matrix.mulVec_mulVec, hAAt, Matrix.one_mulVec])
      (by
        ext v i
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLpLin_apply]
        rw [Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec])
    norm_map' := fun v => by
      simp only [LinearEquiv.coe_ofLinearMap, Matrix.toLpLin_apply, EuclideanSpace.norm_eq]
      congr 1; simp only [Real.norm_eq_abs, sq_abs]
      have hdot : ∀ u : Fin (m + 1) → ℝ, ∑ i, (u i) ^ 2 = dotProduct u u := fun u => by
        simp [dotProduct, sq]
      rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec] }

lemma planarSweepDeriv_eq_planarRotIso {m : ℕ} (j : Fin m) (θ lam : ℝ)
    (w : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    planarSweepDeriv j θ lam (snocVec m (w, r)) =
      planarRotIso j θ (snocVec m (w, lam * r)) := by
  ext i
  have hne : Fin.castSucc j ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
  have hA : (planarRotIso j θ (snocVec m (w, lam * r))).ofLp i =
      (planarRotMat (Fin.castSucc j) (Fin.last m) θ *ᵥ (snocVec m (w, lam * r)).ofLp) i := rfl
  rw [hA, planarRotMat_mulVec _ _ hne]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [planarSweepDeriv, hne.symm, snocVec, Fin.snoc]; ring
  · by_cases hk : k = j
    · subst hk; simp [planarSweepDeriv, snocVec, Fin.snoc]; ring
    · have h1 : Fin.castSucc k ≠ Fin.castSucc j := fun h => hk (Fin.castSucc_injective _ h)
      have h2 : Fin.castSucc k ≠ Fin.last m := (Fin.castSucc_lt_last k).ne
      simp [planarSweepDeriv, h1, h2, snocVec, Fin.snoc]

/-- Straight product embedding `ProdOpen M I → ℝ^{n+k+1}` given by `(x, u) ↦ (e x, u)`. -/
def straightProdEmb {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin (n + k))) (I : TopologicalSpace.Opens ℝ) :
    ProdOpen M I → EuclideanSpace ℝ (Fin (n + k + 1)) :=
  fun p => snocVec (n + k) (e p.1.1, p.1.2.1)

lemma straightProdEmb_smooth_imm_gauss {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (I : TopologicalSpace.Opens ℝ) :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ (straightProdEmb e I) ∧
    (∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p)) ∧
    (∀ p (v : TangentSpace (𝓡 (n + 1)) p), ∃ (vx : TangentSpace (𝓡 n) p.1.1) (r : ℝ),
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v : EuclideanSpace ℝ (Fin (n + k + 1))) =
        snocVec (n + k) (mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx, r)) ∧
    (∀ p (vx : TangentSpace (𝓡 n) p.1.1) (r : ℝ), ∃ v : TangentSpace (𝓡 (n + 1)) p,
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v : EuclideanSpace ℝ (Fin (n + k + 1))) =
        snocVec (n + k) (mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx, r)) := by
  let φ := (ProdOpen.diffeo (n := n) (M := M) (I := I)).symm
  let g : M × I → EuclideanSpace ℝ (Fin (n + k + 1)) := fun q => snocVec (n + k) (e q.1, q.2.1)
  have hsnoc_cd : ContMDiff ((𝓡 (n + k)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) ∞ (snocVec (n + k)) := fun q => by
    rw [contMDiffAt_iff]
    exact ⟨(snocVec (n + k)).continuous.continuousAt, by
      simpa [extChartAt, chartAt_self_eq, ModelWithCorners.prod, Function.comp_def] using
        (snocVec (n + k)).contDiff.contDiffWithinAt⟩
  have hg : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) ∞ g :=
    hsnoc_cd.comp <|
      (he.comp contMDiff_fst).prodMk ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := I)).comp contMDiff_snd)
  have hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ (straightProdEmb e I) := hg.comp φ.contMDiff
  have hmd_g : ∀ q (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) q),
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) g q v : EuclideanSpace ℝ (Fin (n + k + 1))) =
        snocVec (n + k) (mfderiv (𝓡 n) (𝓡 (n + k)) e q.1 v.1, v.2) := fun q v => by
    have h1 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k)) (fun p : M × I => e p.1) q
        ((mfderiv (𝓡 n) (𝓡 (n + k)) e q.1).comp (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 n) q.1) (TangentSpace 𝓘(ℝ, ℝ) q.2))) :=
      ((he q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) q)
    have h2 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × I => p.2.1) q
        ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) q.1) (TangentSpace 𝓘(ℝ, ℝ) q.2))) :=
      (hasMFDerivAt_opens_real_val I q.2).comp q (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) q)
    have h3 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 (n + k)).prod 𝓘(ℝ, ℝ)) (fun p : M × I => (e p.1, p.2.1)) q
        (((mfderiv (𝓡 n) (𝓡 (n + k)) e q.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))) := h1.prodMk h2
    have h4 : HasMFDerivAt ((𝓡 (n + k)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (snocVec (n + k)) (e q.1, q.2.1)
        (snocVec (n + k)).toContinuousLinearMap :=
      (snocVec (n + k)).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    exact DFunLike.congr_fun (h4.comp q h3).mfderiv v
  have hφ_bij : ∀ p, Bijective (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p) := fun p => by
    have h1 := mfderiv_comp p (φ.symm.contMDiff.mdifferentiable (by simp) _) (φ.contMDiff.mdifferentiable (by simp) p)
    have h2 := mfderiv_comp (φ p) (φ.contMDiff.mdifferentiable (by simp) _) (φ.symm.contMDiff.mdifferentiable (by simp) (φ p))
    rw [show φ.symm ∘ φ = id from funext φ.symm_apply_apply, mfderiv_id] at h1
    rw [show φ ∘ φ.symm = id from funext φ.apply_symm_apply, mfderiv_id] at h2
    refine ⟨fun v₁ v₂ hv => (DFunLike.congr_fun h1 v₁).trans ((congrArg _ hv).trans (DFunLike.congr_fun h1 v₂).symm),
      fun w => ⟨mfderiv _ _ φ.symm (φ p) w, (DFunLike.congr_fun h2 w).symm⟩⟩
  have hcomp_p : ∀ p (v : TangentSpace (𝓡 (n + 1)) p),
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v : EuclideanSpace ℝ (Fin (n + k + 1))) =
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) g (φ p) (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v) :
          EuclideanSpace ℝ (Fin (n + k + 1))) := fun p v =>
    DFunLike.congr_fun (mfderiv_comp p ((hg (φ p)).mdifferentiableAt (by simp)) ((φ.contMDiff p).mdifferentiableAt (by simp))) v
  refine ⟨hE, fun p v₁ v₂ hv => ?_, fun p v => ?_, fun p vx r => ?_⟩
  · have h1 := (hcomp_p p v₁).trans (hmd_g (φ p) _)
    have h2 := (hcomp_p p v₂).trans (hmd_g (φ p) _)
    have hsn := (snocVec (n + k)).injective (h1.symm.trans (hv.trans h2))
    have hfst : (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v₁).1 =
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v₂).1 := he_imm p.1.1 (congrArg Prod.fst hsn)
    have hsnd : (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v₁).2 =
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v₂).2 :=
      congrArg (fun a : EuclideanSpace ℝ (Fin (n + k)) × ℝ => a.2) hsn
    exact (hφ_bij p).1 (Prod.ext hfst hsnd)
  · exact ⟨(mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v).1,
      (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) φ p v).2,
      (hcomp_p p v).trans (hmd_g (φ p) _)⟩
  · obtain ⟨v, hv⟩ := (hφ_bij p).2 (vx, r)
    exact ⟨v, (hcomp_p p v).trans (by rw [hv]; exact hmd_g (φ p) (vx, r))⟩

/-- Main planar-sweep immersion & normal Gauss map theorem: for any `C^∞` sweep `(a, b, β, V)` with
`(e x)_j β'(u) + V(u) ≠ 0`, `E = planarSweepPsi j a b β ∘ straightProdEmb e I` is a smooth immersion
whose normal Gauss map is `planarRot jN lastN (β u) • normalGaussMap e x`. -/
lemma planarSweep_smooth_imm_gauss {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (hN1 : n + k + 1 ≤ N)
    (I : TopologicalSpace.Opens ℝ) (j : Fin (n + k)) {a b β V : ℝ → ℝ}
    (ha_cd : ContDiff ℝ ∞ a) (hb_cd : ContDiff ℝ ∞ b) (hβ_cd : ContDiff ℝ ∞ β)
    (ha : ∀ u, HasDerivAt a (-V u * Real.sin (β u)) u)
    (hb : ∀ u, HasDerivAt b (V u * Real.cos (β u)) u)
    (hlam : ∀ (x : M) (u : I), (e x) j * deriv β u.1 + V u.1 ≠ 0) :
    let E := planarSweepPsi j a b β ∘ straightProdEmb e I
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E ∧
    ∃ hE_imm : ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p),
      ∀ p : ProdOpen M I,
        bordismNormalGaussMap n E hE_imm hN1 p =
          planarRot (N := N) ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩
            ⟨n + k, hN1⟩ (fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)) (β p.1.2.1) •
            normalGaussMap n e he_imm (Nat.le_of_succ_le hN1) p.1.1 := by
  intro E
  obtain ⟨hS_cd, hS_imm, hS_mem, hS_surj⟩ := straightProdEmb_smooth_imm_gauss he he_imm I
  have hΨ_cd : ContDiff ℝ ∞ (planarSweepPsi j a b β) := contDiff_planarSweepPsi j ha_cd hb_cd hβ_cd
  have hE_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := hΨ_cd.contMDiff.comp hS_cd
  have hcomp_apply : ∀ (p : ProdOpen M I) (v : TangentSpace (𝓡 (n + 1)) p),
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p v : EuclideanSpace ℝ (Fin (n + k + 1))) =
        planarSweepDeriv j (β p.1.2.1) ((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1)
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v) := fun p v => by
    have h1 := mfderiv_comp p ((hΨ_cd.contMDiff _).mdifferentiableAt (by simp)) ((hS_cd p).mdifferentiableAt (by simp))
    have hfd := (hasFDerivAt_planarSweepPsi j ha hb (hβ_cd.differentiable (by simp)) (straightProdEmb e I p)).fderiv
    have h2 : ∀ w : EuclideanSpace ℝ (Fin (n + k + 1)),
        (mfderiv (𝓡 (n + k + 1)) (𝓡 (n + k + 1)) (planarSweepPsi j a b β) (straightProdEmb e I p) w :
          EuclideanSpace ℝ (Fin (n + k + 1))) =
          planarSweepDeriv j (β p.1.2.1) ((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1) w := fun w => by
      rw [mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun hfd w).trans (by simp [straightProdEmb, snocVec, Fin.snoc])
    exact (DFunLike.congr_fun h1 v).trans (h2 _)
  have hE_imm : ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p) := fun p v₁ v₂ hv => by
    obtain ⟨vx₁, r₁, hv₁⟩ := hS_mem p v₁; obtain ⟨vx₂, r₂, hv₂⟩ := hS_mem p v₂
    let w₁ : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx₁
    let w₂ : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx₂
    have h1 : (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p v₁ : EuclideanSpace ℝ (Fin (n + k + 1))) =
        planarRotIso j (β p.1.2.1) (snocVec (n + k) (w₁, ((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1) * r₁)) :=
      (hcomp_apply p v₁).trans (by rw [hv₁]; exact planarSweepDeriv_eq_planarRotIso j _ _ w₁ r₁)
    have h2 : (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p v₂ : EuclideanSpace ℝ (Fin (n + k + 1))) =
        planarRotIso j (β p.1.2.1) (snocVec (n + k) (w₂, ((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1) * r₂)) :=
      (hcomp_apply p v₂).trans (by rw [hv₂]; exact planarSweepDeriv_eq_planarRotIso j _ _ w₂ r₂)
    have hsn := (snocVec (n + k)).injective ((planarRotIso j (β p.1.2.1)).injective (h1.symm.trans (hv.trans h2)))
    have hfst : w₁ = w₂ := congrArg Prod.fst hsn
    have hr : r₁ = r₂ := mul_left_cancel₀ (hlam p.1.1 p.1.2) (congrArg Prod.snd hsn)
    exact hS_imm p (hv₁.trans (by change snocVec (n + k) (w₁, r₁) = _; rw [hfst, hr]; exact hv₂.symm))
  refine ⟨hE_cd, hE_imm, fun p => ?_⟩
  let Q := planarRotIso j (β p.1.2.1)
  let A := planarRot (N := N) ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩
    ⟨n + k, hN1⟩ (fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)) (β p.1.2.1)
  have hQ_tan : tangentSubspace (n + 1) E p = (tangentSubspace (n + 1) (straightProdEmb e I) p).map Q.toLinearMap := by
    ext w; constructor
    · rintro ⟨v, rfl⟩; obtain ⟨vx, r, hv⟩ := hS_mem p v
      let wx : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx
      obtain ⟨v', hv'⟩ := hS_surj p vx (((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1) * r)
      refine ⟨mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v', ⟨v', rfl⟩, ?_⟩
      change Q _ = (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p v : EuclideanSpace ℝ (Fin (n + k + 1)))
      rw [hv', hcomp_apply p v, hv]
      exact (planarSweepDeriv_eq_planarRotIso j _ _ wx r).symm
    · rintro ⟨u, ⟨v, rfl⟩, rfl⟩; obtain ⟨vx, r, hv⟩ := hS_mem p v
      let wx : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx
      obtain ⟨v', hv'⟩ := hS_surj p vx (r / ((e p.1.1) j * deriv β p.1.2.1 + V p.1.2.1))
      refine ⟨v', ?_⟩
      change (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p v' : EuclideanSpace ℝ (Fin (n + k + 1))) =
        Q (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v)
      rw [hcomp_apply p v', hv', planarSweepDeriv_eq_planarRotIso j _ _ wx _, hv,
        mul_div_cancel₀ _ (hlam p.1.1 p.1.2)]
  have hAQ : ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)), A.1 *ᵥ padVec hN1 v = padVec hN1 (Q v) := fun v => by
    have hpad : ∀ (w : EuclideanSpace ℝ (Fin (n + k + 1))) (r : Fin N),
        (padVec hN1 w).ofLp r = if h : r.1 < n + k + 1 then w.ofLp ⟨r.1, h⟩ else 0 := fun _ _ => rfl
    ext i
    have hneN : (⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ : Fin N) ≠ ⟨n + k, hN1⟩ :=
      fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)
    change (planarRotMat (⟨j.1, _⟩ : Fin N) ⟨n + k, hN1⟩ (β p.1.2.1) *ᵥ (padVec hN1 v).ofLp) i = _
    rw [planarRotMat_mulVec _ _ hneN]
    by_cases hi : i.1 < n + k + 1
    · have hQ' : (padVec hN1 (Q v)).ofLp i = (planarRotMat (Fin.castSucc j) (Fin.last (n + k))
          (β p.1.2.1) *ᵥ v.ofLp) ⟨i.1, hi⟩ := by
        rw [hpad, dif_pos hi]; rfl
      rw [hQ', planarRotMat_mulVec _ _ (Fin.castSucc_lt_last j).ne]
      have hpad_j : (padVec hN1 v).ofLp ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ = v.ofLp (Fin.castSucc j) := by
        rw [hpad, dif_pos (Nat.lt_succ_of_lt j.2)]; rfl
      have hpad_l : (padVec hN1 v).ofLp ⟨n + k, hN1⟩ = v.ofLp (Fin.last (n + k)) := by
        rw [hpad, dif_pos (Nat.lt_succ_self (n + k))]; rfl
      have hpad_i : (padVec hN1 v).ofLp i = v.ofLp ⟨i.1, hi⟩ := by rw [hpad, dif_pos hi]
      by_cases h1 : i.1 = j.1
      · have h1N : i = ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ := Fin.ext h1
        have h1m : (⟨i.1, hi⟩ : Fin (n + k + 1)) = Fin.castSucc j := Fin.ext h1
        rw [if_pos h1N, if_pos h1m, hpad_j, hpad_l]
      · by_cases h2 : i.1 = n + k
        · have h2N : i = ⟨n + k, hN1⟩ := Fin.ext h2
          have h2m : (⟨i.1, hi⟩ : Fin (n + k + 1)) = Fin.last (n + k) := Fin.ext h2
          have hne1 : i ≠ ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ := fun h => h1 (congrArg Fin.val h)
          have hne1m : (⟨i.1, hi⟩ : Fin (n + k + 1)) ≠ Fin.castSucc j := fun h => h1 (congrArg Fin.val h)
          rw [if_neg hne1, if_pos h2N, if_neg hne1m, if_pos h2m, hpad_j, hpad_l]
        · have hne1 : i ≠ ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ := fun h => h1 (congrArg Fin.val h)
          have hne2 : i ≠ ⟨n + k, hN1⟩ := fun h => h2 (congrArg Fin.val h)
          have hne1m : (⟨i.1, hi⟩ : Fin (n + k + 1)) ≠ Fin.castSucc j := fun h => h1 (congrArg Fin.val h)
          have hne2m : (⟨i.1, hi⟩ : Fin (n + k + 1)) ≠ Fin.last (n + k) := fun h => h2 (congrArg Fin.val h)
          rw [if_neg hne1, if_neg hne2, if_neg hne1m, if_neg hne2m, hpad_i]
    · have hne1 : i ≠ ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩ := fun h => hi (by rw [h]; exact Nat.lt_succ_of_lt j.2)
      have hne2 : i ≠ ⟨n + k, hN1⟩ := fun h => hi (by rw [h]; exact Nat.lt_succ_self _)
      rw [if_neg hne1, if_neg hne2, hpad, hpad, dif_neg hi, dif_neg hi]
  let E_rot : ProdOpen M I → EuclideanSpace ℝ (Fin (n + k + 1)) := fun u => Q (straightProdEmb e I u) + 0
  have hQ_deriv : ∀ u (t : TangentSpace (𝓡 (n + 1)) u),
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E_rot u t : EuclideanSpace ℝ (Fin (n + k + 1))) =
        Q (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) u t) := fun u t => by
    have haff : HasFDerivAt (fun v => Q v + 0) Q.toContinuousLinearEquiv.toContinuousLinearMap (straightProdEmb e I u) := by
      simpa using (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const 0
    exact DFunLike.congr_fun (haff.hasMFDerivAt.comp u ((hS_cd u).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv t
  have hErot_imm : ∀ u, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E_rot u) := fun u v₁ v₂ hv =>
    hS_imm u (Q.injective ((hQ_deriv u v₁).symm.trans (hv.trans (hQ_deriv u v₂))))
  have hErot_tan : tangentSubspace (n + 1) E p = tangentSubspace (n + 1) E_rot p := by
    rw [hQ_tan]; ext w; constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, hQ_deriv p t⟩
    · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, (hQ_deriv p t).symm⟩
  have hErot_norm : normalSubspace (n + 1) E p = normalSubspace (n + 1) E_rot p := by
    unfold normalSubspace; rw [hErot_tan]
  rw [bordismNormalGaussMap_eq_of_normalSubspace_eq hE_imm hErot_imm hN1 hErot_norm,
    bordismNormalGaussMap_comp_isometry hS_cd hS_imm hN1 Q 0 A hAQ hErot_imm p]
  congr 1
  have hstr : ∀ w : EuclideanSpace ℝ (Fin (n + k + 1)),
      w ∈ normalSubspace (n + 1) (straightProdEmb e I) p ↔
        w (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) w ∈ normalSubspace n e p.1.1 := fun w => by
    constructor
    · intro hw
      have hlast : w (Fin.last (n + k)) = 0 := by
        obtain ⟨v0, hv0⟩ := hS_surj p 0 1
        let tv0 : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v0
        have h0 : inner ℝ tv0 w = 0 := (Submodule.mem_orthogonal _ _).mp hw tv0 ⟨v0, rfl⟩
        have htv0 : tv0 = snocVec (n + k) (0, 1) := by
          have h0' : (mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 0 : EuclideanSpace ℝ (Fin (n + k))) = 0 := map_zero _
          exact hv0.trans (congrArg (fun a => snocVec (n + k) (a, 1)) h0')
        rw [htv0] at h0
        have hin : inner ℝ (snocVec (n + k) (0, 1)) w = w (Fin.last (n + k)) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc]; simp [snocVec, Fin.snoc]
        linarith
      refine ⟨hlast, ?_⟩
      unfold normalSubspace; rw [Submodule.mem_orthogonal]; rintro u ⟨vx, hvx⟩
      obtain ⟨v1, hv1⟩ := hS_surj p vx 0
      let tv1 : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v1
      have h1 : inner ℝ tv1 w = 0 := (Submodule.mem_orthogonal _ _).mp hw tv1 ⟨v1, rfl⟩
      have htv1 : tv1 = snocVec (n + k) (u, 0) :=
        hv1.trans (congrArg (fun a => snocVec (n + k) (a, 0)) hvx)
      rw [htv1] at h1
      have hw_eq : w = snocVec (n + k) (projVec (Nat.le_succ (n + k)) w, 0) := by
        ext i; refine Fin.lastCases (by simp [snocVec, Fin.snoc, hlast])
          (fun r => by simp [snocVec, Fin.snoc, projVec]; rfl) i
      rw [hw_eq, inner_snocVec, zero_mul, add_zero] at h1; exact h1
    · rintro ⟨hlast, hproj⟩
      have hw_eq : w = snocVec (n + k) (projVec (Nat.le_succ (n + k)) w, 0) := by
        ext i; refine Fin.lastCases (by simp [snocVec, Fin.snoc, hlast])
          (fun r => by simp [snocVec, Fin.snoc, projVec]; rfl) i
      unfold normalSubspace; rw [Submodule.mem_orthogonal]; rintro y ⟨v, rfl⟩
      obtain ⟨vx, r, hv⟩ := hS_mem p v
      let wx : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e p.1.1 vx
      let tv : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (straightProdEmb e I) p v
      change inner ℝ tv w = 0
      have htv : tv = snocVec (n + k) (wx, r) := hv
      rw [htv, hw_eq, inner_snocVec, mul_zero, add_zero]
      exact (Submodule.mem_orthogonal _ _).mp hproj wx ⟨vx, rfl⟩
  exact bordismNormalGaussMap_eq_normalGaussMap_of_straight he_imm hS_imm hN1 hstr

end PlanarSweep

/-! ### 2. Horizontal Ambient Translations -/

section HorizontalShift

/-- Embed `v ∈ ℝ^m` into `ℝ^{m+1}` with last coordinate `0`. -/
def padLastZero {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  snocVec m (v, 0)

@[simp] lemma padLastZero_last {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    padLastZero v (Fin.last m) = 0 := by simp [padLastZero, snocVec, Fin.snoc]

@[simp] lemma snocVec_add_padLastZero {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    snocVec m (x, t) + padLastZero v = snocVec m (x + v, t) := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [padLastZero, snocVec, Fin.snoc]

/-- Translate an embedded `θ`-manifold `s` by a constant vector `v ∈ ℝ^{n+k}`. -/
def ThetaSingularManifold.shift {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X]
    (v : EuclideanSpace ℝ (Fin (n + k))) (s : ThetaSingularManifold n k N hN θ X) :
    ThetaSingularManifold n k N hN θ X where
  M := s.M; e := fun x => s.e x + v
  e_smooth := s.e_smooth.add contMDiff_const
  e_imm := fun x => mfderiv_add_const_injective s.e_smooth v x (s.e_imm x)
  e_inj := fun _ _ h => s.e_inj (add_right_cancel h)
  f := s.f
  lift := ⟨s.lift.lift, fun x => (s.lift.map_lift x).trans (normalGaussMap_add_const s.e_smooth s.e_imm hN v x).symm⟩

private def reindexOpensDiffeo {n : ℕ} {M U : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {I : TopologicalSpace.Opens ℝ} {O₁ O₂ : TopologicalSpace.Opens U}
    (hO : ∀ z : U, z ∈ O₁ ↔ z ∈ O₂)
    (C : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × I) O₁ ∞) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × I) O₂ ∞ where
  toEquiv := C.toEquiv.trans ⟨fun q => ⟨q.1, (hO q.1).mp q.2⟩, fun q => ⟨q.1, (hO q.1).mpr q.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  contMDiff_toFun := contMDiff_opens_mk (U := O₂) <|
    (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := O₁)).comp C.contMDiff
  contMDiff_invFun := C.symm.contMDiff.comp <| contMDiff_opens_mk (U := O₁)
    (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := O₂))

/-- Translate an entire collared `θ`-bordism `B` horizontally by `v ∈ ℝ^{n+k}`. -/
def ThetaBordism.shift {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X}
    (v : EuclideanSpace ℝ (Fin (n + k))) (B : ThetaBordism hN1 s t) :
    ThetaBordism hN1 (s.shift v) (t.shift v) where
  L := B.L; L_pos := B.L_pos; δ := B.δ; δ_pos := B.δ_pos; δ_lt := B.δ_lt; U := B.U
  E := fun z => B.E z + padLastZero v
  E_smooth := B.E_smooth.add contMDiff_const
  E_imm := fun z => mfderiv_add_const_injective B.E_smooth (padLastZero v) z (B.E_imm z)
  E_inj := fun _ _ h => B.E_inj (add_right_cancel h)
  tau_bounds := fun z => by simpa [padLastZero_last] using B.tau_bounds z
  slab_compact := by simpa [padLastZero_last] using B.slab_compact
  F := B.F
  leftCollar := reindexOpensDiffeo
    (fun z => by change B.E z _ < B.δ ↔ (B.E z + padLastZero v) _ < B.δ; simp [padLastZero_last]) B.leftCollar
  rightCollar := reindexOpensDiffeo
    (fun z => by change B.L - B.δ < B.E z _ ↔ B.L - B.δ < (B.E z + padLastZero v) _; simp [padLastZero_last]) B.rightCollar
  leftCollar_E := fun x r => by
    change B.E (B.leftCollar (x, r)).1 + padLastZero v = snocVec (n + k) (s.e x + v, r.1)
    rw [B.leftCollar_E x r, snocVec_add_padLastZero]
  rightCollar_E := fun x r => by
    change B.E (B.rightCollar (x, r)).1 + padLastZero v = snocVec (n + k) (t.e x + v, r.1)
    rw [B.rightCollar_E x r, snocVec_add_padLastZero]
  leftCollar_F := B.leftCollar_F; rightCollar_F := B.rightCollar_F
  lift := ⟨B.lift.lift, fun z => (B.lift.map_lift z).trans (bordismNormalGaussMap_add_const B.E_smooth B.E_imm hN1 (padLastZero v) z).symm⟩
  leftCollar_lift := B.leftCollar_lift; rightCollar_lift := B.rightCollar_lift

end HorizontalShift

end SymmetryPhysics.Topology.GeometricBordism.Theta
