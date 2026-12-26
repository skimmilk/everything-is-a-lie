/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismBowl
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SphereSimplyConnected
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinFrameMat2

/-!
# Normal-Frame Orientation Alignment on an Embedded Spin Circle

Proves `thetaBordismGroup_s1_exists_det_pos`: for any `Spin`-singular 1-manifold `s` on
`(SmoothSphere 1, s1Embed k)` (`2 < k`, `1 + k + 2 ≤ N`), there exists a `Spin`-bordant manifold
on `(SmoothSphere 1, s1Embed k)` whose normal frame at `(1, 0) ∈ S¹` has positive orientation
(`det (Fᵀ * padStiefel (s1NormalFrame k (1, 0))) = 1`). When the initial determinant is `-1`, an
ambient `SO(1 + k)` half-turn `planarRot 1 2 (φ(τ) π)` followed by `reflS1` reverses the sign of
the normal-frame determinant along the vertical fiber over `(1, 0)` by connectedness of `[0, 1]`.
-/

noncomputable section

open Matrix Set Metric Topology TopologicalSpace Manifold ContDiff Function Filter
open scoped RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### Orientation Alignment via Ambient `SO(1 + k)` Half-Turn -/

section PancakeFlip

/-- Smooth reflection `(x₀, x₁) ↦ (x₀, -x₁)` on `S¹`. -/
private def reflS1Diffeo : Diffeomorph (𝓡 1) (𝓡 1) (SmoothSphere 1) (SmoothSphere 1) ∞ :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := reflectCoord (1 : Fin 2)
  { toEquiv :=
      { toFun := fun x => ⟨Q x.1, by simp [Q, norm_eq_of_mem_sphere x]⟩
        invFun := fun x => ⟨Q x.1, by simp [Q, norm_eq_of_mem_sphere x]⟩
        left_inv := fun x => Subtype.ext (Q.left_inv x.1)
        right_inv := fun x => Subtype.ext (Q.right_inv x.1) }
    contMDiff_toFun := (Q.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1) (m := ∞))).codRestrict_sphere (n := 1) _
    contMDiff_invFun := (Q.toContinuousLinearEquiv.contDiff.contMDiff.comp (contMDiff_coe_sphere (n := 1) (m := ∞))).codRestrict_sphere (n := 1) _ }

/-- Basepoint `(1, 0) ∈ SmoothSphere 1`. -/
def s1BasePt : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![1, 0], by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩

/-- For any `F : Stiefel k (1 + k)` with the same Grassmannian projection as `F₀ : Stiefel k (1 + k)`,
`frameMat1 t F` factors through `frameMat1 t F₀` with determinant multiplied by `det (Fᵀ * F₀)`. -/
private lemma frameMat1_det_of_same_gr {k : ℕ} (t : EuclideanSpace ℝ (Fin (1 + k)))
    {F F₀ : Stiefel k (1 + k)} (hgr : F.1 * F.1ᵀ = F₀.1 * F₀.1ᵀ) :
    (frameMat1 t F).det = (frameMat1 t F₀).det * (F.1ᵀ * F₀.1).det := by
  let A : Matrix (Fin k) (Fin k) ℝ := F.1ᵀ * F₀.1
  let e : Fin 1 ⊕ Fin k ≃ Fin (1 + k) := finSumFinEquiv
  let B : Matrix (Fin (1 + k)) (Fin (1 + k)) ℝ :=
    Matrix.reindex e e (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 Aᵀ)
  have hF_eq : F.1 = F₀.1 * Aᵀ := by
    calc F.1 = (F.1 * F.1ᵀ) * F.1 := by rw [Matrix.mul_assoc, F.2, Matrix.mul_one]
      _ = F₀.1 * (F.1ᵀ * F₀.1)ᵀ := by rw [hgr, Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hmul : frameMat1 t F = frameMat1 t F₀ * B := by
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_one]
    refine Fin.addCases (fun c0 => ?_) (fun j => ?_) c
    · rw [Subsingleton.elim c0 0]
      have h0 : B (Fin.castAdd k (0 : Fin 1)) (Fin.castAdd k 0) = 1 := by
        simp [B, e, ← finSumFinEquiv_apply_left]
      have hsum : ∑ i : Fin k, frameMat1 t F₀ r (Fin.natAdd 1 i) * B (Fin.natAdd 1 i) (Fin.castAdd k 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [B, e, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
      rw [h0, mul_one, hsum, add_zero, frameMat1_castAdd, frameMat1_castAdd]
    · have h0 : B (Fin.castAdd k (0 : Fin 1)) (Fin.natAdd 1 j) = 0 := by
        simp [B, e, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
      rw [h0, mul_zero, zero_add, frameMat1_natAdd, hF_eq, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [frameMat1_natAdd]; simp [B, e, ← finSumFinEquiv_apply_right]
  rw [hmul, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]

private def halfTurnα (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2) * Real.pi
private lemma contDiff_halfTurnα : ContDiff ℝ ∞ halfTurnα :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const
private lemma halfTurnα_zero {t : ℝ} (ht : t ≤ 1 / 4) : halfTurnα t = 0 := by
  dsimp only [halfTurnα]; rw [Real.smoothTransition.zero_of_nonpos (x := 2 * t - 1 / 2) (by linarith), zero_mul]
private lemma halfTurnα_pi {t : ℝ} (ht : 3 / 4 ≤ t) : halfTurnα t = Real.pi := by
  dsimp only [halfTurnα]; rw [Real.smoothTransition.one_of_one_le (x := 2 * t - 1 / 2) (by linarith), one_mul]

private def halfTurnR {k : ℕ} (hk : 2 < k) (t : ℝ) : Matrix.specialOrthogonalGroup (Fin (1 + k)) ℝ :=
  planarRot ⟨1, by omega⟩ ⟨2, by omega⟩ (fun h => by have := congrArg Fin.val h; simp at this) (halfTurnα t)

private lemma contDiff_halfTurnR {k : ℕ} (hk : 2 < k) (i j : Fin (1 + k)) :
    ContDiff ℝ ∞ (fun t => (halfTurnR hk t).1 i j) := by
  change ContDiff ℝ ∞ (fun t => planarRotMat ⟨1, by omega⟩ ⟨2, by omega⟩ (halfTurnα t) i j)
  dsimp only [planarRotMat]; split_ifs <;>
    first | exact Real.contDiff_cos.comp contDiff_halfTurnα | exact (Real.contDiff_sin.comp contDiff_halfTurnα).neg
          | exact Real.contDiff_sin.comp contDiff_halfTurnα | exact contDiff_const

private abbrev halfTurnJ : Opens ℝ := ⟨Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8), isOpen_Ioo⟩

private def halfTurnE {k : ℕ} (hk : 2 < k) (p : ProdOpen (SmoothSphere 1) halfTurnJ) :
    EuclideanSpace ℝ (Fin (1 + k + 1)) :=
  snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk p.val.2.1).1 *ᵥ s1Embed k (by omega) p.val.1), p.val.2.1)

private lemma halfTurnE_smooth {k : ℕ} (hk : 2 < k) :
    ContMDiff (𝓡 2) (𝓡 (1 + k + 1)) ∞ (halfTurnE hk) := by
  have hmul : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (1 + k)) =>
      (WithLp.toLp 2 ((halfTurnR hk q.1).1 *ᵥ q.2) : EuclideanSpace ℝ (Fin (1 + k)))) :=
    (EuclideanSpace.equiv (Fin (1 + k)) ℝ).symm.contDiff.comp <| contDiff_pi.mpr fun i => by
      change ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (1 + k)) => ∑ j : Fin (1 + k), (halfTurnR hk q.1).1 i j * q.2 j)
      exact ContDiff.sum fun j _ => ((contDiff_halfTurnR hk i j).comp contDiff_fst).mul
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (1 + k)) →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  exact (snocVec (1 + k)).contDiff.contMDiff.comp <|
    (hmul.contMDiff.comp ((contMDiff_subtype_val.comp (contMDiff_snd.comp ProdOpen.diffeo.symm.contMDiff)).prodMk_space
      ((contMDiff_s1Embed k (by omega)).comp (contMDiff_fst.comp ProdOpen.diffeo.symm.contMDiff)))).prodMk_space
      (contMDiff_subtype_val.comp (contMDiff_snd.comp ProdOpen.diffeo.symm.contMDiff))

private lemma halfTurnE_inj {k : ℕ} (hk : 2 < k) : Injective (halfTurnE hk) := by
  intro ⟨⟨x₁, r₁⟩⟩ ⟨⟨x₂, r₂⟩⟩ h
  have hp := (snocVec (1 + k)).injective h
  have hr : r₁ = r₂ := Subtype.ext (Prod.mk.inj hp).2; subst hr
  have h1 : (halfTurnR hk r₁.1).1 *ᵥ (s1Embed k (by omega) x₁ : Fin (1 + k) → ℝ) =
      (halfTurnR hk r₁.1).1 *ᵥ (s1Embed k (by omega) x₂ : Fin (1 + k) → ℝ) :=
    funext fun i => congrArg (fun v : EuclideanSpace ℝ (Fin (1 + k)) => v i) (Prod.mk.inj hp).1
  have h2 := congrArg ((halfTurnR hk r₁.1).1ᵀ *ᵥ ·) h1
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp (halfTurnR hk r₁.1).2.1,
    Matrix.one_mulVec, Matrix.one_mulVec] at h2
  exact congrArg ProdOpen.mk (Prod.ext (injective_s1Embed k (by omega) (PiLp.ext fun i => congrFun h2 i)) rfl)

private lemma halfTurnE_imm {k : ℕ} (hk : 2 < k) (p : ProdOpen (SmoothSphere 1) halfTurnJ) :
    Injective (mfderiv (𝓡 2) (𝓡 (1 + k + 1)) (halfTurnE hk) p) := by
  have hE_sm := halfTurnE_smooth hk
  let d := ProdOpen.diffeo (n := 1) (M := SmoothSphere 1) (I := halfTurnJ)
  have hcomp := mfderiv_comp p.val ((hE_sm (d p.val)).mdifferentiableAt (by simp)) ((d.contMDiff p.val).mdifferentiableAt (by simp))
  have hker : ∀ v : TangentSpace ((𝓡 1).prod 𝓘(ℝ, ℝ)) p.val,
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 (1 + k + 1)) (halfTurnE hk ∘ d) p.val v = 0 → v = 0 := fun v hv => by
    have hv0 : (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 (1 + k + 1)) (halfTurnE hk ∘ d) p.val v :
        EuclideanSpace ℝ (Fin (1 + k + 1))) = 0 := hv
    have hmd := (((hE_sm (d p.val)).comp p.val (d.contMDiff p.val)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hlast : v.2 = 0 := by
      let lc : EuclideanSpace ℝ (Fin (1 + k + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last (1 + k))
      have hlc := (lc.hasFDerivAt.hasMFDerivAt.comp p.val hmd).mfderiv
      rw [show lc ∘ (halfTurnE hk ∘ d) = fun q : SmoothSphere 1 × halfTurnJ => q.2.1 from funext fun q => snocVec_last _ _] at hlc
      have hsnd : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (Prod.snd : SmoothSphere 1 × halfTurnJ → halfTurnJ) p.val
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) := hasMFDerivAt_snd p.val
      have h2 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : SmoothSphere 1 × halfTurnJ => q.2.1) p.val v = v.2 :=
        congrArg (fun L => L v) ((hasMFDerivAt_opens_val_real p.val.2).comp p.val hsnd).mfderiv
      exact h2.symm.trans ((congrArg (fun L => L v) hlc : _ = lc _).trans ((congrArg lc hv0).trans (map_zero lc)))
    have hpr0 : (mfderiv (𝓡 1) (𝓡 (1 + k)) (fun x => WithLp.toLp 2 ((halfTurnR hk p.val.2.1).1 *ᵥ s1Embed k (by omega) x)) p.val.1 v.1 :
        EuclideanSpace ℝ (Fin (1 + k))) = 0 := by
      let pr : EuclideanSpace ℝ (Fin (1 + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (1 + k)) := projVec (Nat.le_succ (1 + k))
      have hincl : HasMFDerivAt (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun x : SmoothSphere 1 => (x, p.val.2)) p.val.1
          ((ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) p.val.1)).prod 0) :=
        (hasMFDerivAt_id (I := 𝓡 1) p.val.1).prodMk (hasMFDerivAt_const p.val.2 p.val.1)
      have hc1 := ((pr.hasFDerivAt.hasMFDerivAt.comp p.val hmd).comp p.val.1 hincl).mfderiv
      rw [show (⇑pr ∘ halfTurnE hk ∘ ⇑d) ∘ (fun x : SmoothSphere 1 => (x, p.val.2)) =
          fun x => WithLp.toLp 2 ((halfTurnR hk p.val.2.1).1 *ᵥ s1Embed k (by omega) x) from funext fun x => projVec_snocVec _ _] at hc1
      have h3 := congrArg (fun L => L v.1) hc1
      change _ = pr (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 (1 + k + 1)) (halfTurnE hk ∘ d) p.val
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) v.1)) at h3
      rw [show ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prod (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) v.1 = v from
        Prod.ext rfl hlast.symm] at h3
      exact h3.trans ((congrArg pr hv0).trans (map_zero pr))
    let L := (Matrix.toEuclideanLin (halfTurnR hk p.val.2.1).1).toContinuousLinearMap
    have hL := (L.hasFDerivAt.hasMFDerivAt.comp p.val.1 ((contMDiff_s1Embed k (by omega) p.val.1).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    let w0 : EuclideanSpace ℝ (Fin (1 + k)) := mfderiv (𝓡 1) (𝓡 (1 + k)) (s1Embed k (by omega)) p.val.1 v.1
    have h1 : (halfTurnR hk p.val.2.1).1 *ᵥ (w0 : Fin (1 + k) → ℝ) = 0 :=
      funext fun i => congrArg (fun w : EuclideanSpace ℝ (Fin (1 + k)) => w i) ((congrArg (fun T => T v.1) hL).symm.trans hpr0)
    have h2 := congrArg ((halfTurnR hk p.val.2.1).1ᵀ *ᵥ ·) h1
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp (halfTurnR hk p.val.2.1).2.1,
      Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact Prod.ext (s1Embed_imm k (by omega) p.val.1 ((PiLp.ext fun i => congrFun h2 i).trans (map_zero _).symm)) hlast
  intro w₁ w₂ hw
  obtain ⟨a₁, rfl⟩ := prodOpen_diffeo_mfderiv_surj p w₁; obtain ⟨a₂, rfl⟩ := prodOpen_diffeo_mfderiv_surj p w₂
  exact congrArg _ (sub_eq_zero.mp (hker (a₁ - a₂) (by rw [map_sub, hcomp]; exact sub_eq_zero.mpr hw)))

private lemma mem_tangentSubspace_of_hasDerivAt {m d : ℕ} {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] {E : U → EuclideanSpace ℝ (Fin d)}
    (hE_sm : ContMDiff (𝓡 m) (𝓡 d) ∞ E) {path : ℝ → U} {t₀ : ℝ} {x₀ : U}
    (hpath_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 m) ∞ path t₀) (hpath0 : path t₀ = x₀)
    {v : EuclideanSpace ℝ (Fin d)} (hder : HasDerivAt (E ∘ path) v t₀) :
    v ∈ tangentSubspace m E x₀ := by
  have hcomp := mfderiv_comp t₀ (by rw [hpath0]; exact (hE_sm _).mdifferentiableAt (by simp))
    (hpath_at.mdifferentiableAt (by simp))
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 m) path t₀ (1 : ℝ), ?_⟩
  have h1 : (mfderiv (𝓡 m) (𝓡 d) E x₀) (mfderiv 𝓘(ℝ, ℝ) (𝓡 m) path t₀ (1 : ℝ)) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (E ∘ path) t₀) (1 : ℝ) := by
    rw [← hpath0]; exact (congrArg (fun T => T (1 : ℝ)) hcomp).symm
  exact h1.trans <| (congrArg (fun (T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) => T (1 : ℝ))
    hder.hasFDerivAt.hasMFDerivAt.mfderiv).trans ((ContinuousLinearMap.toSpanSingleton_apply ℝ _ 1).trans (one_smul ℝ _))

private lemma halfTurnE_v2_tan {k : ℕ} (hk : 2 < k) (r₀ : halfTurnJ) :
    EuclideanSpace.single (Fin.last (1 + k)) (1 : ℝ) ∈ tangentSubspace 2 (halfTurnE hk) ⟨(s1BasePt, r₀)⟩ := by
  let e1 : Fin (1 + k) := ⟨1, by omega⟩; let e2 : Fin (1 + k) := ⟨2, by omega⟩
  let path : ℝ → ProdOpen (SmoothSphere 1) halfTurnJ := fun r =>
    if h : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) then ⟨(s1BasePt, ⟨r, h⟩)⟩ else ⟨(s1BasePt, r₀)⟩
  have hpath_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ path r₀.1 := by
    let f_aux : ℝ → ProdOpen (SmoothSphere 1) halfTurnJ := fun r =>
      ProdOpen.diffeo (n := 1) (M := SmoothSphere 1) (I := halfTurnJ) (s1BasePt,
        (⟨if h : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) then r else r₀.1, by split_ifs with h; exact h; exact r₀.2⟩ : halfTurnJ))
    have hcd : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ f_aux r₀.1 :=
      (ProdOpen.diffeo (n := 1) (M := SmoothSphere 1) (I := halfTurnJ)).contMDiff.contMDiffAt.comp r₀.1 <|
        contMDiffAt_const.prodMk (contMDiffAt_opens_mk <| contMDiffAt_id.congr_of_eventuallyEq <|
          Filter.Eventually.mono (isOpen_Ioo.mem_nhds r₀.2) fun r (hr : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) => dif_pos hr)
    exact hcd.congr_of_eventuallyEq <| Filter.Eventually.mono (isOpen_Ioo.mem_nhds r₀.2) fun r (hr : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) => by
      dsimp only [path, f_aux]; rw [dif_pos hr]
      exact congrArg ProdOpen.mk (Prod.ext rfl (Subtype.ext (by change r = if h : r ∈ _ then r else _; rw [dif_pos hr])))
  have hev : (halfTurnE hk ∘ path) =ᶠ[𝓝 r₀.1] fun r => snocVec (1 + k) (s1Embed k (by omega) s1BasePt, r) := by
    filter_upwards [isOpen_Ioo.mem_nhds r₀.2] with r hr
    change halfTurnE hk (path r) = _; dsimp only [path]; rw [dif_pos hr]
    refine congrArg (snocVec (1 + k)) (Prod.ext ?_ rfl); ext i
    change (planarRotMat e1 e2 (halfTurnα r) *ᵥ s1Embed k (by omega) s1BasePt) i = s1Embed k (by omega) s1BasePt i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (0 : Fin (1 + k))]
    · have h01 : (0 : Fin (1 + k)) ≠ e1 := fun h => by have := congrArg Fin.val h; simp [e1] at this
      have h02 : (0 : Fin (1 + k)) ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e2] at this
      by_cases hi0 : i = 0; · subst hi0; simp [planarRotMat, h01, h02]
      simp only [planarRotMat, h01, h02, hi0, and_false, ↓reduceIte, zero_mul]
      by_cases hlt : i.1 < 2
      · rw [show i = e1 from Fin.ext (by have := Fin.val_ne_of_ne hi0; change i.1 ≠ 0 at this; dsimp [e1]; omega),
          s1Embed, padVec_apply_lt (by omega) _ (by show (1 : ℕ) < 2; omega)]; simp [s1BasePt, e1]
      · rw [s1Embed, padVec_apply_ge (by omega) _ (not_lt.mp hlt)]
    · intro j _ hj; by_cases hlt : j.1 < 2
      · rw [show j = e1 from Fin.ext (by have := Fin.val_ne_of_ne hj; change j.1 ≠ 0 at this; dsimp [e1]; omega),
          s1Embed, padVec_apply_lt (by omega) _ (by show (1 : ℕ) < 2; omega)]; simp [s1BasePt, e1]
      · rw [s1Embed, padVec_apply_ge (by omega) _ (not_lt.mp hlt), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hder : HasDerivAt (halfTurnE hk ∘ path) (EuclideanSpace.single (Fin.last (1 + k)) (1 : ℝ)) r₀.1 :=
    ((((snocVec (1 + k)).hasFDerivAt.comp r₀.1
      ((hasFDerivAt_const (s1Embed k (by omega) s1BasePt) r₀.1).prodMk (hasFDerivAt_id r₀.1))).hasDerivAt).congr_of_eventuallyEq hev).congr_deriv <| by
        ext i; refine Fin.lastCases (by simp) (fun j => by simp [Fin.castSucc_ne_last]) i
  exact mem_tangentSubspace_of_hasDerivAt (halfTurnE_smooth hk) hpath_at (dif_pos r₀.2) hder

private lemma halfTurnR_one_s1Embed {k : ℕ} (hk : 2 < k) (x : SmoothSphere 1) :
    WithLp.toLp 2 ((halfTurnR hk 1).1 *ᵥ s1Embed k (by omega) x) = s1Embed k (by omega) (reflS1Diffeo x) := by
  let e1 : Fin (1 + k) := ⟨1, by omega⟩; let e2 : Fin (1 + k) := ⟨2, by omega⟩
  have h12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e1, e2] at this
  have hR1_mat : (halfTurnR hk 1).1 = planarRotMat e1 e2 Real.pi := by dsimp only [halfTurnR, planarRot, e1, e2]; rw [halfTurnα_pi (by norm_num)]
  ext i; rw [hR1_mat]; change (planarRotMat e1 e2 Real.pi *ᵥ s1Embed k (by omega) x) i = s1Embed k (by omega) (reflS1Diffeo x) i
  rw [Matrix.mulVec, dotProduct]
  by_cases hi1 : i = e1
  · subst hi1; rw [Finset.sum_eq_single e1 (fun j _ hj => by
      by_cases hj2 : j = e2; · subst hj2; simp [planarRotMat, h12.symm, Real.sin_pi]
      simp [planarRotMat, hj, hj2, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h),
      show planarRotMat e1 e2 Real.pi e1 e1 = -1 by simp [planarRotMat, Real.cos_pi], neg_one_mul]
    change -((s1Embed k (by omega) x) e1) = (s1Embed k (by omega) ⟨reflectCoord (1 : Fin 2) x.1, _⟩) e1
    rw [s1Embed, s1Embed, padVec_apply_lt (by omega) _ (by dsimp [e1]; omega), padVec_apply_lt (by omega) _ (by dsimp [e1]; omega)]; simp [reflectCoord, e1]
  · by_cases hi2 : i = e2
    · subst hi2; rw [Finset.sum_eq_single e2 (fun j _ hj => by
        by_cases hj1 : j = e1; · subst hj1; simp [planarRotMat, h12.symm, Real.sin_pi]
        simp [planarRotMat, hj, hj1, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h),
        s1Embed, s1Embed, padVec_apply_ge (by omega) _ (by dsimp [e2]; omega), padVec_apply_ge (by omega) _ (by dsimp [e2]; omega), mul_zero]
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [planarRotMat, hi1, hi2, Ne.symm hj]) (fun h => absurd (Finset.mem_univ _) h),
        show planarRotMat e1 e2 Real.pi i i = 1 by simp [planarRotMat, hi1, hi2], one_mul]
      by_cases hlt : i.1 < 2
      · rw [show i = ⟨0, by omega⟩ from Fin.ext (by have := Fin.val_ne_of_ne hi1; dsimp [e1] at this ⊢; omega)]
        change (s1Embed k (by omega) x) ⟨0, by omega⟩ = (s1Embed k (by omega) ⟨reflectCoord (1 : Fin 2) x.1, _⟩) ⟨0, by omega⟩
        rw [s1Embed, s1Embed, padVec_apply_lt (by omega) _ (by show (0 : ℕ) < 2; omega), padVec_apply_lt (by omega) _ (by show (0 : ℕ) < 2; omega)]; simp [reflectCoord]
      · simp [s1Embed, padVec_apply_ge (by omega : 2 ≤ 1 + k) _ (not_lt.mp hlt)]

private lemma halfTurnE_v1_tan {k : ℕ} (hk : 2 < k) (r₀ : halfTurnJ) :
    snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ
        (EuclideanSpace.single ⟨1, by omega⟩ 1 : EuclideanSpace ℝ (Fin (1 + k)))), 0) ∈
      tangentSubspace 2 (halfTurnE hk) ⟨(s1BasePt, r₀)⟩ := by
  let e1 : Fin (1 + k) := ⟨1, by omega⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let γc : ℝ → SmoothSphere 1 := fun θ => ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq]⟩
  let path : ℝ → ProdOpen (SmoothSphere 1) halfTurnJ := fun θ => ⟨(γc θ, r₀)⟩
  have hpath_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ path :=
    ProdOpen.diffeo.contMDiff.comp <| ((((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact Real.contDiff_cos
      · exact Real.contDiff_sin)).contMDiff).codRestrict_sphere (n := 1) _).prodMk contMDiff_const
  have hpath0 : path 0 = ⟨(s1BasePt, r₀)⟩ := congrArg ProdOpen.mk <| Prod.ext
    (Subtype.ext (by ext i; fin_cases i <;> simp [γc, s1BasePt])) rfl
  have hder : HasDerivAt (halfTurnE hk ∘ path)
      (snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ (EuclideanSpace.single e1 1 : EuclideanSpace ℝ (Fin (1 + k)))), 0)) 0 := by
    let L := (snocVec (1 + k)).toContinuousLinearMap.comp
      (((Matrix.toEuclideanLin (halfTurnR hk r₀.1).1).toContinuousLinearMap.comp (padVec (by omega : 2 ≤ 1 + k))).prod 0)
    rw [show halfTurnE hk ∘ path = fun θ => L (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) + snocVec (1 + k) (0, r₀.1) from
      funext fun θ => by
        change snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ padVec (by omega) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])), r₀.1) =
          snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ padVec (by omega) (WithLp.toLp 2 ![Real.cos θ, Real.sin θ])), 0) +
            snocVec (1 + k) (0, r₀.1)
        rw [← map_add]; congr 1; simp]
    let toE2 : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => if i = 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hcs : HasDerivAt (fun θ => (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)))
        (WithLp.toLp 2 ![0, 1]) 0 :=
      ((toE2.hasFDerivAt.comp 0 ((Real.hasDerivAt_cos 0).hasFDerivAt.prodMk (Real.hasDerivAt_sin 0).hasFDerivAt)).hasDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ => by ext i; fin_cases i <;> simp [toE2])).congr_deriv
        (by ext i; fin_cases i <;> simp [toE2])
    refine ((L.hasFDerivAt.comp_hasDerivAt 0 hcs).add_const _).congr_deriv ?_
    change snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ padVec (by omega) (WithLp.toLp 2 ![0, 1])), 0) =
      snocVec (1 + k) (WithLp.toLp 2 ((halfTurnR hk r₀.1).1 *ᵥ (EuclideanSpace.single e1 1 : EuclideanSpace ℝ (Fin (1 + k)))), 0)
    refine congrArg (snocVec (1 + k)) (Prod.ext (congrArg (WithLp.toLp 2) (congrArg ((halfTurnR hk r₀.1).1 *ᵥ ·) ?_)) rfl)
    ext i; by_cases hi : i.1 < 2
    · rw [padVec_apply_lt _ _ hi]
      by_cases h0 : i.1 = 0
      · rw [show (⟨i.1, hi⟩ : Fin 2) = 0 from Fin.ext h0]; simp [show i ≠ e1 from fun h => by have := congrArg Fin.val h; simp [e1] at this; omega]
      · rw [show (⟨i.1, hi⟩ : Fin 2) = 1 from Fin.ext (by change i.1 = 1; omega), show i = e1 from Fin.ext (by dsimp [e1]; omega)]; simp
    · rw [padVec_apply_ge _ _ (not_lt.mp hi)]; simp [show i ≠ e1 from fun h => hi (by rw [h]; dsimp [e1]; omega)]
  exact mem_tangentSubspace_of_hasDerivAt (halfTurnE_smooth hk) (hpath_sm 0) hpath0 hder

private lemma unpadStiefel_transpose_mul {d k N : ℕ} (hN : d ≤ N) (F : Stiefel k N) (G : Stiefel k d)
    (htail : ∀ i : Fin N, d ≤ i.1 → ∀ a : Fin k, F.1 i a = 0) :
    F.1ᵀ * (padStiefel hN G).1 = (unpadStiefel hN F htail).1ᵀ * G.1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_pad_zero hN _ fun i hi => by
    simp [padStiefel, show ¬ i.1 < d by omega]]
  exact Finset.sum_congr rfl fun r _ => by simp [unpadStiefel, padStiefel]

private lemma continuous_unitInterval_pm_one_const (f : unitInterval → ℝ)
    (hf : Continuous f) (hsq : ∀ u, (f u) ^ 2 = 1) : f 0 = f 1 := by
  have hsub : Set.range f ⊆ ({-1, 1} : Set ℝ) := by
    rintro _ ⟨u, rfl⟩; rcases sq_eq_one_iff.mp (hsq u) with h | h <;> simp [h]
  by_contra hne
  have h01 : (0 : ℝ) ∈ Set.range f := by
    rcases sq_eq_one_iff.mp (hsq 0) with h0 | h0 <;> rcases sq_eq_one_iff.mp (hsq 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact (isConnected_range hf).Icc_subset ⟨1, h1⟩ ⟨0, h0⟩ (by norm_num)
    · exact (isConnected_range hf).Icc_subset ⟨0, h0⟩ ⟨1, h1⟩ (by norm_num)
    · exact absurd (h0.trans h1.symm) hne
  have := hsub h01; norm_num at this

/-- For any `Spin`-lift `lift0` on `(SmoothSphere 1, s1Embed k)` (`2 < k`, `1 + k + 2 ≤ N`), there
exists a `Spin`-bordant lift `lift'` on `(SmoothSphere 1, s1Embed k)` whose normal frame at `(1, 0)`
has positive orientation relative to `s1NormalFrame k (1, 0)`. -/
theorem thetaBordismGroup_s1_exists_det_pos {k N m : ℕ} (hk : 2 < k) (hN2 : 1 + k + 2 ≤ N)
    (lift0 : NormalThetaStructure (spinStructure k N m)
      ⟨normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega),
        continuous_normalGaussMap (contMDiff_s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega)⟩) :
    ∃ (lift' : NormalThetaStructure (spinStructure k N m)
        ⟨normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega),
          continuous_normalGaussMap (contMDiff_s1Embed k (by omega)) (s1Embed_imm k (by omega)) (by omega)⟩),
      (ThetaBordismGroup.mk
          { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
            e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
            f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift0 } :
          ThetaBordismGroup 1 k N (Nat.le_trans (by decide) (Nat.add_le_add_left hk.le 1)) hN2 (spinStructure k N m) PUnit) =
        ThetaBordismGroup.mk
          { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
            e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
            f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift' } ∧
      ∀ (p : SpinPrincipal k N m), Quotient.mk _ p = lift'.lift s1BasePt →
        ((p.frame.1ᵀ * (padStiefel (by omega : 1 + k ≤ N) (s1NormalFrame k (by omega) s1BasePt)).1).det = 1) := by
  have hN : 1 + k ≤ N := by omega
  have hN1 : 1 + k + 1 ≤ N := by omega
  let ngS1 : C(SmoothSphere 1, Grassmannian k N) :=
    ⟨normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) hN,
      continuous_normalGaussMap (contMDiff_s1Embed k (by omega)) (s1Embed_imm k (by omega)) hN⟩
  let s0 : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit :=
    { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
      e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
      f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift0 }
  have hmk_s0 : (ThetaBordismGroup.mk s0 : ThetaBordismGroup 1 k N (by omega) hN2 (spinStructure k N m) PUnit) =
      ThetaBordismGroup.mk s0 := rfl
  have hdet_inv : ∀ (L : NormalThetaStructure (spinStructure k N m) ngS1) (p₁ p₂ : SpinPrincipal k N m),
      Quotient.mk _ p₁ = L.lift s1BasePt → Quotient.mk _ p₂ = L.lift s1BasePt →
      (p₁.frame.1ᵀ * (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1).det =
        (p₂.frame.1ᵀ * (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1).det := fun L p₁ p₂ hp₁ hp₂ => by
    obtain ⟨g, hg⟩ := Quotient.exact (hp₁.trans hp₂.symm)
    have hF : p₁.frame.1 = p₂.frame.1 * (spinToSO k g).1ᵀ := (congrArg (fun q : SpinPrincipal k N m => q.frame.1) hg).symm
    rw [hF, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp (spinToSO k g).2).2, one_mul]
  have hdet_pm : ∀ (L : NormalThetaStructure (spinStructure k N m) ngS1) (p : SpinPrincipal k N m),
      Quotient.mk _ p = L.lift s1BasePt →
      ((p.frame.1ᵀ * (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1).det) ^ 2 = 1 := fun L p hp => by
    let F₀ := padStiefel hN (s1NormalFrame k (by omega) s1BasePt)
    have hgr : p.frame.1 * p.frame.1ᵀ = F₀.1 * F₀.1ᵀ := congrArg Subtype.val <|
      (spinLift_stiefelToGr L hp).trans (s1NormalFrame_toGr (by omega) hN s1BasePt).symm
    have h := congrArg Matrix.det (show (p.frame.1ᵀ * F₀.1)ᵀ * (p.frame.1ᵀ * F₀.1) = 1 by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc p.frame.1, hgr,
        Matrix.mul_assoc, ← Matrix.mul_assoc F₀.1ᵀ, F₀.2, Matrix.one_mul])
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (p.frame.1ᵀ * F₀.1).det]
  obtain ⟨p₀, hp₀⟩ := Quotient.exists_rep (lift0.lift s1BasePt)
  rcases sq_eq_one_iff.mp (hdet_pm lift0 p₀ hp₀) with hpos | hneg
  · exact ⟨lift0, hmk_s0, fun p hp => (hdet_inv lift0 p p₀ hp hp₀).trans hpos⟩
  · -- Perform the ambient `SO(1 + k)` half-turn `halfTurnR hk` followed by `reflS1Diffeo`
    let e1 : Fin (1 + k) := ⟨1, by omega⟩; let e2 : Fin (1 + k) := ⟨2, by omega⟩
    have h12 : e1 ≠ e2 := fun h => by have := congrArg Fin.val h; simp [e1, e2] at this
    let R := halfTurnR hk; let J := halfTurnJ; let E := halfTurnE hk
    have hE_sm := halfTurnE_smooth hk; have hE_inj := halfTurnE_inj hk; have hE_imm := halfTurnE_imm hk
    let e₁ : SmoothSphere 1 → EuclideanSpace ℝ (Fin (1 + k)) := s1Embed k (by omega) ∘ reflS1Diffeo
    have he₁_sm : ContMDiff (𝓡 1) (𝓡 (1 + k)) ∞ e₁ := (contMDiff_s1Embed k (by omega)).comp reflS1Diffeo.contMDiff
    have he₁_inj : Injective e₁ := (injective_s1Embed k (by omega)).comp reflS1Diffeo.injective
    have he₁_imm : ∀ x, Injective (mfderiv (𝓡 1) (𝓡 (1 + k)) e₁ x) := fun x w₁ w₂ hw => by
      have hcomp := mfderiv_comp x ((contMDiff_s1Embed k (by omega) (reflS1Diffeo x)).mdifferentiableAt (by simp))
        ((reflS1Diffeo.contMDiff x).mdifferentiableAt (by simp))
      have hinv := mfderiv_comp x ((reflS1Diffeo.symm.contMDiff (reflS1Diffeo x)).mdifferentiableAt (by simp))
        ((reflS1Diffeo.contMDiff x).mdifferentiableAt (by simp))
      rw [show (reflS1Diffeo.symm ∘ reflS1Diffeo : SmoothSphere 1 → SmoothSphere 1) = id from funext reflS1Diffeo.symm_apply_apply, mfderiv_id] at hinv
      have h1 := s1Embed_imm k (by omega) (reflS1Diffeo x) (by simpa [e₁, hcomp] using hw)
      exact (congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x => L w₁) hinv).trans
        ((congrArg _ h1).trans (congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x => L w₂) hinv).symm)
    have hleft_E : ∀ (x : SmoothSphere 1) (r : ℝ) (hr : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 4)),
        E ⟨(x, ⟨r, hr.1, by linarith [hr.2]⟩)⟩ = snocVec (1 + k) (s1Embed k (by omega) x, r) := fun x r hr => by
      dsimp only [E, halfTurnE, halfTurnR]; rw [halfTurnα_zero (le_of_lt hr.2), planarRot_zero]; simp
    have hright_E : ∀ (x : SmoothSphere 1) (r : ℝ) (hr : r ∈ Set.Ioo (3 / 4 : ℝ) (1 + 1 / 8)),
        E ⟨(x, ⟨r, by linarith [hr.1], hr.2⟩)⟩ = snocVec (1 + k) (e₁ x, r) := fun x r hr => by
      dsimp only [E, halfTurnE, e₁]
      rw [show halfTurnR hk r = R 1 by dsimp only [R, halfTurnR]; rw [halfTurnα_pi (le_of_lt hr.1), halfTurnα_pi (by norm_num)], halfTurnR_one_s1Embed hk x]; rfl
    have hgaussL : ∀ (x : SmoothSphere 1) (r : ℝ) (hr : r ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 4)),
        bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, ⟨r, hr.1, by linarith [hr.2]⟩)⟩ = normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) hN x :=
      fun x r hr => bordismNormalGaussMap_eq_normalGaussMap_of_straight (s1Embed_imm k (by omega)) hE_imm hN1
        (normalSubspace_prodOpen_straight (contMDiff_s1Embed k (by omega)) (s1Embed_imm k (by omega)) hE_sm hE_imm (fun _ h => ⟨h.1, by linarith [h.2]⟩) hleft_E x r hr)
    have hgaussR : ∀ (x : SmoothSphere 1) (r : ℝ) (hr : r ∈ Set.Ioo (3 / 4 : ℝ) (1 + 1 / 8)),
        bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, ⟨r, by linarith [hr.1], hr.2⟩)⟩ = normalGaussMap 1 e₁ he₁_imm hN x :=
      fun x r hr => bordismNormalGaussMap_eq_normalGaussMap_of_straight he₁_imm hE_imm hN1
        (normalSubspace_prodOpen_straight he₁_sm he₁_imm hE_sm hE_imm (fun _ h => ⟨by linarith [h.1], h.2⟩) hright_E x r hr)
    let τOf : unitInterval → J := fun u => ⟨1 / 8 + u.1 * (3 / 4), by linarith [u.2.1], by linarith [u.2.2]⟩
    have hτ0 : τOf 0 = ⟨1 / 8, by norm_num, by norm_num⟩ := Subtype.ext (by simp [τOf])
    have hτ1 : τOf 1 = ⟨7 / 8, by norm_num, by norm_num⟩ := Subtype.ext (by simp [τOf]; norm_num)
    let P : C(unitInterval × SmoothSphere 1, Grassmannian k N) :=
      ⟨fun q => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(q.2, τOf q.1)⟩,
        (continuous_bordismNormalGaussMap hE_sm hE_imm hN1).comp <| ProdOpen.toProdHomeo.symm.continuous.comp <|
          continuous_snd.prodMk ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp continuous_fst |>.subtype_mk _)⟩
    obtain ⟨G, hG0, hGmap, _⟩ := exists_thetaHomotopy_lift (spinStructure k N m) P lift0.lift fun x =>
      (lift0.map_lift x).trans ((hgaussL x (1 / 8) (by norm_num)).symm.trans
        (congrArg (fun r => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r)⟩) hτ0.symm))
    let lift₁ : NormalThetaStructure (spinStructure k N m) ⟨normalGaussMap 1 e₁ he₁_imm hN, continuous_normalGaussMap he₁_sm he₁_imm hN⟩ :=
      ⟨⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        fun x => (hGmap 1 x).trans ((congrArg (fun r => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r)⟩) hτ1).trans
          (hgaussR x (7 / 8) (by norm_num)))⟩
    let s₁ : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit :=
      { M := SmoothSphere 1, e := e₁, e_smooth := he₁_sm, e_inj := he₁_inj, e_imm := he₁_imm,
        f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift₁ }
    let B : ThetaBordism hN1 s0 s₁ :=
      { L := 1, L_pos := zero_lt_one, δ := 1 / 8, δ_pos := by norm_num, δ_lt := by norm_num
        U := ProdOpen (SmoothSphere 1) J, E := E, E_smooth := hE_sm, E_inj := hE_inj, E_imm := hE_imm
        tau_bounds := fun ⟨⟨_, r⟩⟩ => by have hr : -(1 / 8 : ℝ) < r.1 ∧ r.1 < 1 + 1 / 8 := r.2; simp only [E, halfTurnE, snocVec_last]; exact hr
        slab_compact := by simpa [E, halfTurnE, snocVec_last] using prodOpen_isCompact_Icc (M := SmoothSphere 1) (by norm_num : (-(1 / 8 : ℝ)) < 0) (by norm_num : (1 : ℝ) < 1 + 1 / 8)
        leftCollar := prodOpenSubCollar (M := SmoothSphere 1) (a := -(1 / 8)) (b := 1 + 1 / 8) (c := -(1 / 8)) (d := 1 / 8)
          le_rfl (by norm_num) (fun p => E p (Fin.last (1 + k)) < 1 / 8)
          (isOpen_lt ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous) continuous_const)
          fun ⟨⟨_, r⟩⟩ => by have hr : -(1 / 8 : ℝ) < r.1 := r.2.1; simp only [E, halfTurnE, snocVec_last, Set.mem_Ioo]; exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
        rightCollar := prodOpenSubCollar (M := SmoothSphere 1) (a := -(1 / 8)) (b := 1 + 1 / 8) (c := 1 - 1 / 8) (d := 1 + 1 / 8)
          (by norm_num) le_rfl (fun p => 1 - 1 / 8 < E p (Fin.last (1 + k)))
          (isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous))
          fun ⟨⟨_, r⟩⟩ => by have hr : r.1 < 1 + 1 / 8 := r.2.2; simp only [E, halfTurnE, snocVec_last, Set.mem_Ioo]; exact ⟨fun h => ⟨h, hr⟩, fun h => h.1⟩
        leftCollar_E := fun x r => hleft_E x r.1 ⟨r.2.1, by linarith [r.2.2]⟩
        rightCollar_E := fun y r => hright_E y r.1 ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
        F := ContinuousMap.const _ PUnit.unit, leftCollar_F := fun _ _ => rfl, rightCollar_F := fun _ _ => rfl
        lift := ⟨⟨fun p => G (clampUnit ((p.val.2.1 - 1 / 8) / (3 / 4)), p.val.1),
            G.continuous.comp ((continuous_clampUnit.comp (((continuous_subtype_val.comp
              (continuous_snd.comp ProdOpen.toProdHomeo.continuous)).sub continuous_const).div_const _)).prodMk
              (continuous_fst.comp ProdOpen.toProdHomeo.continuous))⟩,
          fun ⟨⟨x, r⟩⟩ => by
            change (spinStructure k N m).map (G (clampUnit ((r.1 - 1 / 8) / (3 / 4)), x)) = bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r)⟩
            by_cases hL : r.1 ≤ 1 / 8
            · rw [clampUnit_of_nonpos (by linarith), hGmap 0 x]
              exact (congrArg (fun r' => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r')⟩) hτ0).trans
                ((hgaussL x (1 / 8) (by norm_num)).trans (hgaussL x r.1 ⟨r.2.1, by linarith⟩).symm)
            · by_cases hR : 7 / 8 ≤ r.1
              · rw [clampUnit_of_one_le (by linarith), hGmap 1 x]
                exact (congrArg (fun r' => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r')⟩) hτ1).trans
                  ((hgaussR x (7 / 8) (by norm_num)).trans (hgaussR x r.1 ⟨by linarith, r.2.2⟩).symm)
              · rw [hGmap]; exact congrArg (fun r' => bordismNormalGaussMap 1 E hE_imm hN1 ⟨(x, r')⟩) (Subtype.ext (by
                  dsimp only [τOf, clampUnit]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring))⟩
        leftCollar_lift := fun x r => by change G (clampUnit ((r.1 - 1 / 8) / (3 / 4)), x) = lift0.lift x; rw [clampUnit_of_nonpos (by linarith [r.2.2]), hG0 x]
        rightCollar_lift := fun y r => by change G (clampUnit ((r.1 - 1 / 8) / (3 / 4)), y) = lift₁.lift y; rw [clampUnit_of_one_le (by linarith [r.2.1])]; rfl }
    -- Pull `lift₁` back along `reflS1Diffeo` (`reflS1Diffeo s1BasePt = s1BasePt`)
    have hng_refl : ∀ x, normalGaussMap 1 e₁ he₁_imm hN (reflS1Diffeo.symm x) =
        normalGaussMap 1 (s1Embed k (by omega)) (s1Embed_imm k (by omega)) hN x := fun x => Subtype.ext <| by
      have hcomp := mfderiv_comp (reflS1Diffeo.symm x)
        (by rw [reflS1Diffeo.apply_symm_apply]; exact (contMDiff_s1Embed k (by omega) x).mdifferentiableAt (by simp))
        ((reflS1Diffeo.contMDiff (reflS1Diffeo.symm x)).mdifferentiableAt (by simp))
      rw [reflS1Diffeo.apply_symm_apply] at hcomp
      have hsurj : Surjective (mfderiv (𝓡 1) (𝓡 1) reflS1Diffeo (reflS1Diffeo.symm x)) := fun w =>
        ⟨mfderiv (𝓡 1) (𝓡 1) reflS1Diffeo.symm x w, by
          have hi := mfderiv_comp x ((reflS1Diffeo.contMDiff (reflS1Diffeo.symm x)).mdifferentiableAt (by simp))
            ((reflS1Diffeo.symm.contMDiff x).mdifferentiableAt (by simp))
          rw [show (reflS1Diffeo ∘ reflS1Diffeo.symm : SmoothSphere 1 → SmoothSphere 1) = id from funext reflS1Diffeo.apply_symm_apply, mfderiv_id] at hi
          exact (congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x => L w) hi).symm⟩
      have hsub : normalSubspace 1 e₁ (reflS1Diffeo.symm x) = normalSubspace 1 (s1Embed k (by omega)) x :=
        congrArg Submodule.orthogonal <| by
          ext v; constructor
          · rintro ⟨u, rfl⟩; exact ⟨mfderiv (𝓡 1) (𝓡 1) reflS1Diffeo (reflS1Diffeo.symm x) u, (congrArg (fun L => L u) hcomp).symm⟩
          · rintro ⟨w, rfl⟩; obtain ⟨u, rfl⟩ := hsurj w; exact ⟨u, congrArg (fun L => L u) hcomp⟩
      ext a b; change (padVec hN ((normalSubspace 1 e₁ _).starProjection _)) a =
        (padVec hN ((normalSubspace 1 (s1Embed k (by omega)) x).starProjection _)) a
      rw [hsub]
    let lift' : NormalThetaStructure (spinStructure k N m) ngS1 :=
      ⟨⟨fun x => lift₁.lift (reflS1Diffeo.symm x), lift₁.lift.continuous.comp reflS1Diffeo.symm.continuous⟩,
        fun x => (lift₁.map_lift _).trans (hng_refl x)⟩
    let s' : ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit :=
      { M := SmoothSphere 1, e := s1Embed k (by omega), e_smooth := contMDiff_s1Embed k (by omega),
        e_inj := injective_s1Embed k (by omega), e_imm := s1Embed_imm k (by omega),
        f := ContinuousMap.const (SmoothSphere 1) PUnit.unit, lift := lift' }
    have B₂ : ThetaBordism hN1 s₁ s' :=
      ThetaBordism.ofDiffeomorph hN1 reflS1Diffeo (fun _ => rfl) (fun _ => rfl)
        (fun x => by change lift₁.lift (reflS1Diffeo.symm (reflS1Diffeo x)) = lift₁.lift x; rw [reflS1Diffeo.symm_apply_apply])
    -- Track `det (frameMat2 (v₁ u) v₂ (Fq u))` along `u ↦ G (u, s1BasePt)` directly
    obtain ⟨q, hq⟩ := exists_path_lift_spinPrincipal k N m
      ⟨fun u => G (u, s1BasePt), G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hgr_u : ∀ u : unitInterval, stiefelToGr (q u).frame = bordismNormalGaussMap 1 E hE_imm hN1 ⟨(s1BasePt, τOf u)⟩ :=
      fun u => (congrArg (spinStructure k N m).map (hq u)).trans (hGmap u s1BasePt)
    let v₁ : unitInterval → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun u =>
      snocVec (1 + k) (WithLp.toLp 2 ((R (τOf u).1).1 *ᵥ (EuclideanSpace.single e1 1 : EuclideanSpace ℝ (Fin (1 + k)))), 0)
    let v₂ : EuclideanSpace ℝ (Fin (1 + k + 1)) := EuclideanSpace.single (Fin.last (1 + k)) 1
    let Fq : unitInterval → Stiefel k (1 + k + 1) := fun u =>
      unpadStiefel hN1 (q u).frame fun _ hi a =>
        stiefel_tail_zero_of_bordismNormalGaussMap hE_imm hN1 (hgr_u u) hi a
    let detPath : unitInterval → ℝ := fun u => (frameMat2 (v₁ u) v₂ (Fq u)).det
    have hdetPath_cont : Continuous detPath := by
      have hv1_c : Continuous v₁ := (snocVec (1 + k)).continuous.comp <|
        ((EuclideanSpace.equiv (Fin (1 + k)) ℝ).symm.continuous.comp <| continuous_pi fun i =>
          continuous_finsetSum (Finset.univ : Finset (Fin (1 + k))) fun j _ =>
            ((contDiff_halfTurnR hk i j).continuous.comp
              (continuous_const.add ((continuous_subtype_val : Continuous fun u : unitInterval => (u : ℝ)).mul continuous_const))).mul
              continuous_const).prodMk continuous_const
      have hqF_c : Continuous (fun u : unitInterval => (q u).frame.1) :=
        continuous_subtype_val.comp (continuous_fst.comp (principalTotalHomeoProd.continuous.comp q.continuous))
      have hFq_c : Continuous (fun u => (Fq u).1) := continuous_matrix fun r a => by
        change Continuous (fun u => (q u).frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩ a)
        exact (continuous_apply a).comp (show Continuous (fun u => (q u).frame.1 ⟨r.1, lt_of_lt_of_le r.2 hN1⟩) from
          (continuous_apply (⟨r.1, lt_of_lt_of_le r.2 hN1⟩ : Fin N)).comp hqF_c)
      exact continuous_id.matrix_det.comp (continuous_matrix fun r j => by
        refine fin_cases_2 (P := fun j => Continuous fun u : unitInterval => frameMat2 (v₁ u) v₂ (Fq u) r j) ?_ ?_ (fun a => ?_) j
        · simp only [frameMat2_zero]; exact (EuclideanSpace.proj r).continuous.comp hv1_c
        · simp only [frameMat2_last]; exact continuous_const
        · simp only [frameMat2_norm]; exact (continuous_apply a).comp ((continuous_apply r).comp hFq_c))
    have hdetPath_sq : ∀ u : unitInterval, (detPath u) ^ 2 = 1 := fun u => by
      have hv1_norm : ‖v₁ u‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ((R (τOf u).1).1 *ᵥ (EuclideanSpace.single e1 1 : EuclideanSpace ℝ (Fin (1 + k)))) : EuclideanSpace ℝ (Fin (1 + k)))‖ ^ 2 = 1 := by
          have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin (1 + k)) ℝ).mp (R (τOf u).1).2.1) e1) e1
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
          rw [EuclideanSpace.norm_sq_eq]; convert h using 1
          exact Finset.sum_congr rfl fun r _ => by simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq]
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, show v₁ u = _ from rfl, inner_snocVec,
          real_inner_self_eq_norm_sq, hsq]; norm_num
      have horth := frameMat2_orth (v₂ := v₂) (F := Fq u) hv1_norm
        (by rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp [v₂])
        (by rw [EuclideanSpace.inner_single_right]; simp [v₁])
        (fun a => by rw [stiefelCol_unpadStiefel]; exact stiefel_orth_tangent_of_bordismNormalGaussMap hE_imm hN1 (hgr_u u) (halfTurnE_v1_tan hk (τOf u)) a)
        (fun a => by rw [stiefelCol_unpadStiefel]; exact stiefel_orth_tangent_of_bordismNormalGaussMap hE_imm hN1 (hgr_u u) (halfTurnE_v2_tan hk (τOf u)) a)
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp horth)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; rw [sq]; exact h
    have hdet_eq : detPath 0 = detPath 1 := continuous_unitInterval_pm_one_const detPath hdetPath_cont hdetPath_sq
    have hq0_eq : Quotient.mk _ (q 0) = lift0.lift s1BasePt := (hq 0).trans (hG0 s1BasePt)
    have hq1_eq : Quotient.mk _ (q 1) = lift'.lift s1BasePt := by
      have hrb : reflS1Diffeo.symm s1BasePt = s1BasePt := Subtype.ext <| by
        change (reflectCoord (1 : Fin 2) s1BasePt.1 : EuclideanSpace ℝ (Fin 2)) = s1BasePt.1
        ext i; fin_cases i <;> simp [reflectCoord, s1BasePt]
      exact (hq 1).trans (congrArg (fun x => G (1, x)) hrb.symm)
    let mkFq : ∀ (u : unitInterval) (L : NormalThetaStructure (spinStructure k N m) ngS1),
        Quotient.mk _ (q u) = L.lift s1BasePt → Stiefel k (1 + k) := fun u L hqu =>
      unpadStiefel hN (q u).frame fun _ hi a =>
        stiefel_tail_zero_of_normalGaussMap (s1Embed_imm k (by omega)) hN (spinLift_stiefelToGr L hqu) hi a
    have hFq_pad : ∀ u L hqu, Fq u = padStiefel (Nat.le_succ (1 + k)) (mkFq u L hqu) := fun u L hqu => Subtype.ext <| by
      ext r a; dsimp only [Fq, mkFq, unpadStiefel, padStiefel, Matrix.of_apply]
      split_ifs with hr
      · rfl
      · exact stiefel_tail_zero_of_normalGaussMap (s1Embed_imm k (by omega)) hN (spinLift_stiefelToGr L hqu) (not_lt.mp hr) a
    have hgr_pt : ∀ u L hqu, (mkFq u L hqu).1 * (mkFq u L hqu).1ᵀ =
        (s1NormalFrame k (by omega) s1BasePt).1 * (s1NormalFrame k (by omega) s1BasePt).1ᵀ := fun u L hqu => by
      have h : (q u).frame.1 * (q u).frame.1ᵀ = (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1 *
          (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1ᵀ :=
        congrArg Subtype.val ((spinLift_stiefelToGr L hqu).trans (s1NormalFrame_toGr (by omega) hN s1BasePt).symm)
      ext r c; have hrc := congrFun (congrFun h ⟨r.1, lt_of_lt_of_le r.2 hN⟩) ⟨c.1, lt_of_lt_of_le c.2 hN⟩
      rw [Matrix.mul_apply, Matrix.mul_apply] at hrc ⊢
      refine (Finset.sum_congr rfl fun j _ => rfl).trans (hrc.trans (Finset.sum_congr rfl fun j _ => ?_))
      dsimp only [padStiefel, Matrix.transpose_apply, Matrix.of_apply]; rw [dif_pos r.2, dif_pos c.2]
    have hA_pt : ∀ u L hqu, ((q u).frame.1ᵀ * (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1) =
        (mkFq u L hqu).1ᵀ * (s1NormalFrame k (by omega) s1BasePt).1 := fun u L hqu =>
      unpadStiefel_transpose_mul hN (q u).frame (s1NormalFrame k (by omega) s1BasePt) _
    have hv2_snoc : v₂ = snocVec (1 + k) (0, 1) := by ext i; refine Fin.lastCases (by simp [v₂]) (fun j => by simp [v₂, Fin.castSucc_ne_last]) i
    have hdp0 : detPath 0 = (frameMat1 (EuclideanSpace.single e1 1) (mkFq 0 lift0 hq0_eq)).det := by
      have hv10 : v₁ 0 = snocVec (1 + k) (EuclideanSpace.single e1 1, 0) := by
        dsimp only [v₁, R, halfTurnR, τOf]; rw [halfTurnα_zero (by norm_num), planarRot_zero]
        refine congrArg (snocVec (1 + k)) (Prod.ext ?_ rfl)
        ext i; simp [Matrix.one_apply]
      dsimp only [detPath]; rw [hv10, hv2_snoc, hFq_pad 0 lift0 hq0_eq, frameMat2_snoc_det, one_mul]
    have hdp1 : detPath 1 = -(frameMat1 (EuclideanSpace.single e1 1) (mkFq 1 lift' hq1_eq)).det := by
      have hv11 : v₁ 1 = snocVec (1 + k) (-(EuclideanSpace.single e1 1), 0) := by
        dsimp only [v₁, R, halfTurnR, τOf]; rw [halfTurnα_pi (by norm_num)]
        refine congrArg (snocVec (1 + k)) (Prod.ext ?_ rfl); ext i
        change (planarRotMat e1 e2 Real.pi *ᵥ (EuclideanSpace.single e1 1 : EuclideanSpace ℝ (Fin (1 + k)))) i = _
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e1 (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hi1 : i = e1; · subst hi1; simp [planarRotMat]
        by_cases hi2 : i = e2; · subst hi2; simp [planarRotMat, h12, h12.symm]
        simp [planarRotMat, hi1, hi2]
      dsimp only [detPath]; rw [hv11, hv2_snoc, hFq_pad 1 lift' hq1_eq, frameMat2_snoc_det, one_mul, frameMat1_neg_det]
    have hdet_std_ne : (frameMat1 (EuclideanSpace.single e1 1) (s1NormalFrame k (by omega) s1BasePt)).det ≠ 0 := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ ℝ).mp <|
        frameMat1_orth (t := EuclideanSpace.single e1 1) (F := s1NormalFrame k (by omega) s1BasePt) (by simp) fun a => by
          rw [EuclideanSpace.inner_single_left]; by_cases ha : a.1 = 0
          · simp [stiefelCol, s1NormalFrame, ha, s1BasePt, e1]
          · simp [stiefelCol, s1NormalFrame, ha, show (e1 : Fin (1 + k)).1 ≠ a.1 + 1 by dsimp [e1]; omega])
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; intro h0; rw [h0, mul_zero] at h; norm_num at h
    have hdet_q1 : ((q 1).frame.1ᵀ * (padStiefel hN (s1NormalFrame k (by omega) s1BasePt)).1).det = 1 := by
      rw [hdp0, hdp1, frameMat1_det_of_same_gr _ (hgr_pt 0 lift0 hq0_eq), frameMat1_det_of_same_gr _ (hgr_pt 1 lift' hq1_eq),
        ← hA_pt 0 lift0 hq0_eq, ← hA_pt 1 lift' hq1_eq, (hdet_inv lift0 (q 0) p₀ hq0_eq hp₀).trans hneg] at hdet_eq
      exact mul_left_cancel₀ hdet_std_ne (by linarith)
    exact ⟨lift', hmk_s0.trans (ThetaBordismGroup.sound ⟨B.trans B₂⟩),
      fun p hp => (hdet_inv lift' p (q 1) hp hq1_eq).trans hdet_q1⟩

end PancakeFlip
end SymmetryPhysics.Topology.GeometricBordism.Theta
