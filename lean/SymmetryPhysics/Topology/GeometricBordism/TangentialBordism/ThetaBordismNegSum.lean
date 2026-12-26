/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismTranslate

/-!
# Coordinate Reflection, Orientation Reversal, and Disjoint Sums

This file constructs the geometric operations on `ThetaSingularManifold` used for negatives and
disjoint sums:
- `reflectCoord`: linear isometry negating a single coordinate in `ℝ^m`.
- `normalGaussMap_comp_isometry`: `SO(N)`-equivariance of `normalGaussMap` under a linear isometry
  lifted to `SO(N)`.
- `ThetaSingularManifold.neg`: reflects coordinate `0` in `ℝ^{n+k}` and lifts the normal
  `θ`-structure by the half-turn `planarRot 0 (n + k) π ∈ SO(N)`.
- `mfderiv_sumElim_inl`/`inr`, `normalSubspace_sumElim_inl`/`inr`: derivative and normal-space
  identities for maps out of disjoint unions of manifolds.
- `ThetaSingularManifold.disjointSum`: disjoint union of two disjointly embedded `θ`-manifolds.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Coordinate reflection and `ThetaSingularManifold.neg` -/

section ReflectionNeg

/-- Linear isometry of `ℝ^m` negating coordinate `j` and fixing all other coordinates. -/
def reflectCoord {m : ℕ} (j : Fin m) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 fun i => if i = j then -v i else v i
  invFun v := WithLp.toLp 2 fun i => if i = j then -v i else v i
  left_inv v := by ext i; dsimp only; split_ifs <;> simp
  right_inv v := by ext i; dsimp only; split_ifs <;> simp
  map_add' u v := by ext i; dsimp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' c v := by ext i; dsimp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖if i = j then -v i else v i‖ ^ 2 = ‖v i‖ ^ 2
    split_ifs <;> simp

@[simp] lemma reflectCoord_apply_eq {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ (Fin m)) :
    reflectCoord j v j = -v j := by simp [reflectCoord]

lemma reflectCoord_apply_ne {m : ℕ} {j i : Fin m} (hne : i ≠ j) (v : EuclideanSpace ℝ (Fin m)) :
    reflectCoord j v i = v i := by simp [reflectCoord, hne]

lemma reflectCoord_add_single {m : ℕ} (j : Fin m) (v : EuclideanSpace ℝ (Fin m)) (c : ℝ) :
    reflectCoord j (v + c • EuclideanSpace.single j (1 : ℝ)) =
      reflectCoord j v + (-c) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [reflectCoord_apply_ne hi, hi]

/-- Orthogonal equivariance of `normalGaussMap` under a linear isometry `Q` lifted to `A ∈ SO(N)`. -/
lemma normalGaussMap_comp_isometry {n k N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))}
    (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (hN : n + k ≤ N)
    (Q : EuclideanSpace ℝ (Fin (n + k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + k)))
    (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (hAQ : ∀ v : EuclideanSpace ℝ (Fin (n + k)),
      A.1 *ᵥ padVec hN v = (padVec hN (Q v) : Fin N → ℝ))
    (himm' : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) (fun u => Q (e u)) x)) (x : M) :
    normalGaussMap n (fun u => Q (e u)) himm' hN x = A • normalGaussMap n e himm hN x := by
  let e' : M → EuclideanSpace ℝ (Fin (n + k)) := fun u => Q (e u)
  have hQ_deriv : ∀ t : TangentSpace (𝓡 n) x,
      (mfderiv (𝓡 n) (𝓡 (n + k)) e' x t : EuclideanSpace ℝ (Fin (n + k))) =
        Q (mfderiv (𝓡 n) (𝓡 (n + k)) e x t) := fun t => by
    have hc := (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp x
      ((he x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun hc t
  have hconj : ∀ v, normalProj n e' x (Q v) = Q (normalProj n e x v) := fun v => by
    have hmem : Q (normalProj n e x v) ∈ normalSubspace n e' x := by
      rintro u ⟨t, hu⟩
      let tv : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x t
      have hu' : u = Q tv := hu.symm.trans (hQ_deriv t)
      rw [hu', Q.inner_map_map]
      exact Submodule.inner_right_of_mem_orthogonal
        (show tv ∈ tangentSubspace n e x from ⟨t, rfl⟩) (normalProj_mem e x v)
    have horth : Q (v - normalProj n e x v) ∈ (normalSubspace n e' x)ᗮ := by
      have htan : v - normalProj n e x v ∈ tangentSubspace n e x := by
        have hsp := (tangentSubspace n e x).starProjection_add_starProjection_orthogonal v
        change v - (tangentSubspace n e x)ᗮ.starProjection v ∈ _
        rw [sub_eq_of_eq_add hsp.symm]; exact Submodule.starProjection_apply_mem _ v
      rcases htan with ⟨t, ht⟩
      intro u hu
      let tv' : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e' x t
      have hqt : Q (v - normalProj n e x v) = tv' := by
        have ht' : (mfderiv (𝓡 n) (𝓡 (n + k)) e x t : EuclideanSpace ℝ (Fin (n + k))) = v - normalProj n e x v := ht
        rw [← ht']; exact (hQ_deriv t).symm
      rw [hqt]; exact Submodule.inner_left_of_mem_orthogonal (show tv' ∈ tangentSubspace n e' x from ⟨t, rfl⟩) hu
    have hdec : Q v = Q (normalProj n e x v) + Q (v - normalProj n e x v) := by
      rw [← map_add, add_sub_cancel]
    conv_lhs => rw [hdec]
    rw [map_add, normalProj_eq_self hmem]
    change Q (normalProj n e x v) + (normalSubspace n e' x).starProjection _ = _
    rw [(normalSubspace n e' x).starProjection_apply_eq_zero_iff.mpr horth, add_zero]
  have hAt : ∀ w : EuclideanSpace ℝ (Fin N),
      projVec hN (WithLp.toLp 2 (A.1ᵀ *ᵥ (w : Fin N → ℝ))) = Q.symm (projVec hN w) := fun w => by
    apply ext_inner_left ℝ; intro v
    rw [← inner_padVec_left]
    have h1 : ⟪padVec hN v, WithLp.toLp 2 (A.1ᵀ *ᵥ (w : Fin N → ℝ))⟫ =
        ⟪WithLp.toLp 2 (A.1 *ᵥ (padVec hN v : Fin N → ℝ)), w⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
        simp [Matrix.transpose_apply]; ring
    rw [h1, show WithLp.toLp 2 (A.1 *ᵥ (padVec hN v : Fin N → ℝ)) = padVec hN (Q v) from
      PiLp.ext fun i => congrFun (hAQ v) i, inner_padVec_left,
      ← Q.inner_map_map v (Q.symm (projVec hN w)), Q.apply_symm_apply]
  apply Subtype.ext; ext a b
  have hact : (A • normalGaussMap n e himm hN x).1 a b =
      (A.1 *ᵥ ((normalGaussMap n e himm hN x).1 *ᵥ (A.1ᵀ *ᵥ (EuclideanSpace.single b (1 : ℝ) : Fin N → ℝ)))) a := by
    change (A.1 * (normalGaussMap n e himm hN x).1 * A.1ᵀ) a b = _
    have hmul : (A.1 * (normalGaussMap n e himm hN x).1 * A.1ᵀ) a b =
        ((A.1 * (normalGaussMap n e himm hN x).1 * A.1ᵀ) *ᵥ (EuclideanSpace.single b (1 : ℝ) : Fin N → ℝ)) a := by
      simp [Matrix.mulVec, dotProduct, PiLp.single_apply]
    rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hact]
  set w0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (A.1ᵀ *ᵥ (EuclideanSpace.single b (1 : ℝ) : Fin N → ℝ))
  have hlin : (normalGaussMap n e himm hN x).1 *ᵥ (w0 : Fin N → ℝ) =
      (padVec hN (normalProj n e x (projVec hN w0)) : Fin N → ℝ) := by
    ext i
    have hw : w0 = ∑ c : Fin N, w0 c • EuclideanSpace.single c (1 : ℝ) := by
      ext j
      change EuclideanSpace.proj j w0 = EuclideanSpace.proj j (∑ c : Fin N, w0 c • EuclideanSpace.single c (1 : ℝ))
      rw [map_sum]; simp [PiLp.single_apply]
    conv_rhs => rw [hw, map_sum, map_sum, map_sum]
    change (∑ c : Fin N, (normalGaussMap n e himm hN x).1 i c * w0 c) =
      EuclideanSpace.proj i (∑ c : Fin N, padVec hN (normalProj n e x (projVec hN (w0 c • EuclideanSpace.single c (1 : ℝ)))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [map_smul, smul_eq_mul]
    change (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single c (1 : ℝ))))) i * w0 c =
      w0 c * (padVec hN (normalProj n e x (projVec hN (EuclideanSpace.single c (1 : ℝ))))) i
    ring
  rw [show (A.1ᵀ *ᵥ (EuclideanSpace.single b (1 : ℝ) : Fin N → ℝ)) = (w0 : Fin N → ℝ) from rfl, hlin]
  change (padVec hN (normalProj n e' x (projVec hN (EuclideanSpace.single b (1 : ℝ))))) a =
    (A.1 *ᵥ padVec hN (normalProj n e x (projVec hN w0))) a
  rw [hAQ, hAt, ← hconj, Q.apply_symm_apply]

/-- Orientation-reversed `θ`-singular manifold obtained by reflecting coordinate `0` in `ℝ^{n+k}`
and acting on the `θ`-lift by the half-turn `planarRot 0 (n + k) π ∈ SO(N)`. -/
def ThetaSingularManifold.neg {n k N : ℕ} (hpos : 0 < n + k) {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X) : ThetaSingularManifold n k N hN θ X :=
  let j0 : Fin (n + k) := ⟨0, hpos⟩
  let jN : Fin N := ⟨0, by omega⟩
  let lastN : Fin N := ⟨n + k, by omega⟩
  let hneN : jN ≠ lastN := fun h => by have := congrArg Fin.val h; dsimp [jN, lastN] at this; omega
  let R := planarRot (N := N) jN lastN hneN Real.pi
  let Q := reflectCoord j0
  have he' : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (fun x => Q (s.e x)) :=
    Q.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff.comp s.e_smooth
  have he'_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) (fun u => Q (s.e u)) x) := fun x => by
    have hcomp : mfderiv (𝓡 n) (𝓡 (n + k)) (fun u => Q (s.e u)) x =
        Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv (𝓡 n) (𝓡 (n + k)) s.e x) :=
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp x
        ((s.e_smooth x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [hcomp]; exact Q.injective.comp (s.e_imm x)
  have hRQ : ∀ v : EuclideanSpace ℝ (Fin (n + k)),
      R.1 *ᵥ padVec hN v = (padVec hN (Q v) : Fin N → ℝ) := fun v => by
    ext i
    change (planarRotMat jN lastN Real.pi *ᵥ (padVec hN v : Fin N → ℝ)) i = _
    rw [planarRotMat_mulVec jN lastN hneN Real.pi]
    simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, zero_add]
    by_cases hi1 : i = jN
    · subst hi1; rw [if_pos rfl, padVec_apply_lt hN _ hpos, padVec_apply_lt hN _ hpos]
      exact (reflectCoord_apply_eq j0 v).symm
    · rw [if_neg hi1]
      by_cases hi2 : i = lastN
      · subst hi2; rw [if_pos rfl, padVec_apply_ge hN _ (le_refl _), padVec_apply_ge hN _ (le_refl _), neg_zero]
      · rw [if_neg hi2]
        by_cases hlt : i.1 < n + k
        · rw [padVec_apply_lt hN _ hlt, padVec_apply_lt hN _ hlt]
          have hne0 : (⟨i.1, hlt⟩ : Fin (n + k)) ≠ j0 := fun h =>
            hi1 (Fin.ext (by simpa [j0, jN] using congrArg Fin.val h))
          exact (reflectCoord_apply_ne hne0 v).symm
        · rw [padVec_apply_ge hN _ (not_lt.mp hlt), padVec_apply_ge hN _ (not_lt.mp hlt)]
  { M := s.M
    e := fun x => Q (s.e x)
    e_smooth := he'
    e_inj := Q.injective.comp s.e_inj
    e_imm := he'_imm
    f := s.f
    lift :=
      { lift := ⟨fun x => SOEquivariantStructure.act R (s.lift.lift x),
          SOEquivariantStructure.continuous_act.comp (continuous_const.prodMk s.lift.lift.continuous)⟩
        map_lift := fun x => by
          change θ.map (SOEquivariantStructure.act R (s.lift.lift x)) =
            normalGaussMap n (fun u => Q (s.e u)) he'_imm hN x
          rw [SOEquivariantStructure.map_act, s.lift.map_lift]
          exact (normalGaussMap_comp_isometry s.e_smooth s.e_imm hN Q R hRQ he'_imm x).symm } }

end ReflectionNeg

/-! ### 2. Disjoint union of disjointly embedded manifolds -/

section DisjointSum

private lemma mfderiv_inl_bijective {d : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    (x : M₁) :
    ∃ inv : TangentSpace (𝓡 d) (Sum.inl x : M₁ ⊕ M₂) → TangentSpace (𝓡 d) x,
      (∀ u, inv (mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x u) = u) ∧
      (∀ w, mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x (inv w) = w) := by
  let g : M₁ ⊕ M₂ → M₁ := Sum.elim id (fun _ => x)
  have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g := contMDiff_id.sumElim contMDiff_const
  have hinl : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inl : M₁ → M₁ ⊕ M₂) := ContMDiff.inl
  refine ⟨fun w => mfderiv (𝓡 d) (𝓡 d) g (.inl x) w, fun u => ?_, fun w => ?_⟩
  · have hc := (((hg (.inl x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hinl x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hid : mfderiv (𝓡 d) (𝓡 d) (g ∘ (Sum.inl : M₁ → M₁ ⊕ M₂)) x = ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [hid] at hc
    exact (DFunLike.congr_fun hc u).symm
  · have hev : ((Sum.inl : M₁ → M₁ ⊕ M₂) ∘ g) =ᶠ[𝓝 (.inl x)] id := by
      filter_upwards [isOpen_range_inl.mem_nhds ⟨x, rfl⟩] with z hz
      rcases hz with ⟨a, rfl⟩; rfl
    have hc := (((hinl x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (Sum.inl x)
      ((hg (.inl x)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc w).symm

private lemma mfderiv_inr_bijective {d : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    (y : M₂) :
    ∃ inv : TangentSpace (𝓡 d) (Sum.inr y : M₁ ⊕ M₂) → TangentSpace (𝓡 d) y,
      (∀ u, inv (mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y u) = u) ∧
      (∀ w, mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y (inv w) = w) := by
  let g : M₁ ⊕ M₂ → M₂ := Sum.elim (fun _ => y) id
  have hg : ContMDiff (𝓡 d) (𝓡 d) ∞ g := contMDiff_const.sumElim contMDiff_id
  have hinr : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inr : M₂ → M₁ ⊕ M₂) := ContMDiff.inr
  refine ⟨fun w => mfderiv (𝓡 d) (𝓡 d) g (.inr y) w, fun u => ?_, fun w => ?_⟩
  · have hc := (((hg (.inr y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((hinr y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have hid : mfderiv (𝓡 d) (𝓡 d) (g ∘ (Sum.inr : M₂ → M₁ ⊕ M₂)) y = ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [hid] at hc
    exact (DFunLike.congr_fun hc u).symm
  · have hev : ((Sum.inr : M₂ → M₁ ⊕ M₂) ∘ g) =ᶠ[𝓝 (.inr y)] id := by
      filter_upwards [isOpen_range_inr.mem_nhds ⟨y, rfl⟩] with z hz
      rcases hz with ⟨b, rfl⟩; rfl
    have hc := (((hinr y).mdifferentiableAt (by simp)).hasMFDerivAt.comp (Sum.inr y)
      ((hg (.inr y)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [hev.mfderiv_eq, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc w).symm

lemma mfderiv_sumElim_inl {d D : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    {f₁ : M₁ → EuclideanSpace ℝ (Fin D)} {f₂ : M₂ → EuclideanSpace ℝ (Fin D)}
    (hf₁ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₁) (hf₂ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₂) (x : M₁) :
    Injective (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x)) ↔ Injective (mfderiv (𝓡 d) (𝓡 D) f₁ x) := by
  have hsum : ContMDiff (𝓡 d) (𝓡 D) ∞ (Sum.elim f₁ f₂) := hf₁.sumElim hf₂
  have hinl : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inl : M₁ → M₁ ⊕ M₂) := ContMDiff.inl
  have h1 : ∀ u : TangentSpace (𝓡 d) x,
      (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x) (mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x u) :
        EuclideanSpace ℝ (Fin D)) = mfderiv (𝓡 d) (𝓡 D) f₁ x u := fun u => by
    have hc := (((hsum (.inl x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hinl x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun hc u).symm
  obtain ⟨inv, hinvL, hinvR⟩ := mfderiv_inl_bijective (d := d) (M₂ := M₂) x
  constructor
  · intro hinj u₁ u₂ hu
    rw [← hinvL u₁, ← hinvL u₂]; congr 1; apply hinj
    exact (h1 u₁).trans (hu.trans (h1 u₂).symm)
  · intro hinj w₁ w₂ hw
    rw [← hinvR w₁, ← hinvR w₂]; congr 1; apply hinj
    have hw' : (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x) (mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x (inv w₁)) :
        EuclideanSpace ℝ (Fin D)) =
        mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x) (mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x (inv w₂)) := by
      rw [hinvR w₁, hinvR w₂]; exact hw
    exact (h1 (inv w₁)).symm.trans (hw'.trans (h1 (inv w₂)))

lemma mfderiv_sumElim_inr {d D : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    {f₁ : M₁ → EuclideanSpace ℝ (Fin D)} {f₂ : M₂ → EuclideanSpace ℝ (Fin D)}
    (hf₁ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₁) (hf₂ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₂) (y : M₂) :
    Injective (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y)) ↔ Injective (mfderiv (𝓡 d) (𝓡 D) f₂ y) := by
  have hsum : ContMDiff (𝓡 d) (𝓡 D) ∞ (Sum.elim f₁ f₂) := hf₁.sumElim hf₂
  have hinr : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inr : M₂ → M₁ ⊕ M₂) := ContMDiff.inr
  have h1 : ∀ u : TangentSpace (𝓡 d) y,
      (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y) (mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y u) :
        EuclideanSpace ℝ (Fin D)) = mfderiv (𝓡 d) (𝓡 D) f₂ y u := fun u => by
    have hc := (((hsum (.inr y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((hinr y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun hc u).symm
  obtain ⟨inv, hinvL, hinvR⟩ := mfderiv_inr_bijective (d := d) (M₁ := M₁) y
  constructor
  · intro hinj u₁ u₂ hu
    rw [← hinvL u₁, ← hinvL u₂]; congr 1; apply hinj
    exact (h1 u₁).trans (hu.trans (h1 u₂).symm)
  · intro hinj w₁ w₂ hw
    rw [← hinvR w₁, ← hinvR w₂]; congr 1; apply hinj
    have hw' : (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y) (mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y (inv w₁)) :
        EuclideanSpace ℝ (Fin D)) =
        mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y) (mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y (inv w₂)) := by
      rw [hinvR w₁, hinvR w₂]; exact hw
    exact (h1 (inv w₁)).symm.trans (hw'.trans (h1 (inv w₂)))

lemma normalSubspace_sumElim_inl {d D : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    {f₁ : M₁ → EuclideanSpace ℝ (Fin D)} {f₂ : M₂ → EuclideanSpace ℝ (Fin D)}
    (hf₁ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₁) (hf₂ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₂) (x : M₁) :
    normalSubspace d (Sum.elim f₁ f₂) (.inl x) = normalSubspace d f₁ x := by
  have hsum : ContMDiff (𝓡 d) (𝓡 D) ∞ (Sum.elim f₁ f₂) := hf₁.sumElim hf₂
  have hinl : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inl : M₁ → M₁ ⊕ M₂) := ContMDiff.inl
  have h1 : ∀ u : TangentSpace (𝓡 d) x,
      (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x) (mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x u) :
        EuclideanSpace ℝ (Fin D)) = mfderiv (𝓡 d) (𝓡 D) f₁ x u := fun u => by
    have hc := (((hsum (.inl x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((hinl x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun hc u).symm
  obtain ⟨inv, _, hinvR⟩ := mfderiv_inl_bijective (d := d) (M₂ := M₂) x
  have htan : tangentSubspace d (Sum.elim f₁ f₂) (.inl x) = tangentSubspace d f₁ x := by
    ext v; constructor
    · rintro ⟨w, rfl⟩
      exact ⟨inv w, (h1 (inv w)).symm.trans (congrArg (fun z => (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inl x) z : EuclideanSpace ℝ (Fin D))) (hinvR w))⟩
    · rintro ⟨u, rfl⟩; exact ⟨mfderiv (𝓡 d) (𝓡 d) (Sum.inl : M₁ → M₁ ⊕ M₂) x u, h1 u⟩
  exact congrArg Submodule.orthogonal htan

lemma normalSubspace_sumElim_inr {d D : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₁] [IsManifold (𝓡 d) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M₂] [IsManifold (𝓡 d) ∞ M₂]
    {f₁ : M₁ → EuclideanSpace ℝ (Fin D)} {f₂ : M₂ → EuclideanSpace ℝ (Fin D)}
    (hf₁ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₁) (hf₂ : ContMDiff (𝓡 d) (𝓡 D) ∞ f₂) (y : M₂) :
    normalSubspace d (Sum.elim f₁ f₂) (.inr y) = normalSubspace d f₂ y := by
  have hsum : ContMDiff (𝓡 d) (𝓡 D) ∞ (Sum.elim f₁ f₂) := hf₁.sumElim hf₂
  have hinr : ContMDiff (𝓡 d) (𝓡 d) ∞ (Sum.inr : M₂ → M₁ ⊕ M₂) := ContMDiff.inr
  have h1 : ∀ u : TangentSpace (𝓡 d) y,
      (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y) (mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y u) :
        EuclideanSpace ℝ (Fin D)) = mfderiv (𝓡 d) (𝓡 D) f₂ y u := fun u => by
    have hc := (((hsum (.inr y)).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((hinr y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun hc u).symm
  obtain ⟨inv, _, hinvR⟩ := mfderiv_inr_bijective (d := d) (M₁ := M₁) y
  have htan : tangentSubspace d (Sum.elim f₁ f₂) (.inr y) = tangentSubspace d f₂ y := by
    ext v; constructor
    · rintro ⟨w, rfl⟩
      exact ⟨inv w, (h1 (inv w)).symm.trans (congrArg (fun z => (mfderiv (𝓡 d) (𝓡 D) (Sum.elim f₁ f₂) (.inr y) z : EuclideanSpace ℝ (Fin D))) (hinvR w))⟩
    · rintro ⟨u, rfl⟩; exact ⟨mfderiv (𝓡 d) (𝓡 d) (Sum.inr : M₂ → M₁ ⊕ M₂) y u, h1 u⟩
  exact congrArg Submodule.orthogonal htan

/-- Disjoint union of two `θ`-singular manifolds whose embeddings in `ℝ^{n+k}` have disjoint images. -/
def ThetaSingularManifold.disjointSum {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N hN θ X) (hdisj : ∀ x y, s.e x ≠ t.e y) :
    ThetaSingularManifold n k N hN θ X :=
  have he_imm : ∀ z : s.M ⊕ t.M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) (Sum.elim s.e t.e) z) := by
    rintro (x | y)
    · exact (mfderiv_sumElim_inl s.e_smooth t.e_smooth x).mpr (s.e_imm x)
    · exact (mfderiv_sumElim_inr s.e_smooth t.e_smooth y).mpr (t.e_imm y)
  { M := s.M ⊕ t.M
    e := Sum.elim s.e t.e
    e_smooth := s.e_smooth.sumElim t.e_smooth
    e_inj := by
      rintro (x₁ | y₁) (x₂ | y₂) h
      · exact congrArg Sum.inl (s.e_inj h)
      · exact absurd h (hdisj x₁ y₂)
      · exact absurd h.symm (hdisj x₂ y₁)
      · exact congrArg Sum.inr (t.e_inj h)
    e_imm := he_imm
    f := ⟨Sum.elim s.f t.f, s.f.continuous.sumElim t.f.continuous⟩
    lift :=
      { lift := ⟨Sum.elim s.lift.lift t.lift.lift, s.lift.lift.continuous.sumElim t.lift.lift.continuous⟩
        map_lift := by
          rintro (x | y)
          · change θ.map (s.lift.lift x) = normalGaussMap n (Sum.elim s.e t.e) he_imm hN (.inl x)
            rw [s.lift.map_lift]; apply Subtype.ext; ext a b
            change (padVec hN ((normalSubspace n s.e x).starProjection _)) a =
              (padVec hN ((normalSubspace n (Sum.elim s.e t.e) (.inl x)).starProjection _)) a
            rw [normalSubspace_sumElim_inl s.e_smooth t.e_smooth x]
          · change θ.map (t.lift.lift y) = normalGaussMap n (Sum.elim s.e t.e) he_imm hN (.inr y)
            rw [t.lift.map_lift]; apply Subtype.ext; ext a b
            change (padVec hN ((normalSubspace n t.e y).starProjection _)) a =
              (padVec hN ((normalSubspace n (Sum.elim s.e t.e) (.inr y)).starProjection _)) a
            rw [normalSubspace_sumElim_inr s.e_smooth t.e_smooth y] } }

end DisjointSum

end SymmetryPhysics.Topology.GeometricBordism.Theta
