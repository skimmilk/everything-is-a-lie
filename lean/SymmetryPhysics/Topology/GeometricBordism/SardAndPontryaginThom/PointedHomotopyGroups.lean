/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Compactification.OnePoint.Sphere
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PointedHomotopyCore
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj

/-!
# Sphere Bridge and Compactly Supported Maps for Homotopy Groups

Building on `PointedHomotopyCore` and Mathlib's `HomotopyGroup.Pi`, this file constructs:

1. Stereographic homeomorphisms
   `onePointEuclideanHomeoSphere m : OnePoint (EuclideanSpace ℝ (Fin m)) ≃ₜ SmoothSphere m`
   (sending `∞` to `smoothSphereBasepoint m = e₀`) and
   `puncturedSphereHomeoEuclidean m : {x : SmoothSphere m // x ≠ smoothSphereBasepoint m} ≃ₜ ℝ^m`.
2. The quotient homeomorphism `cubeQuotientHomeoSphere m : CubeQuotient m ≃ₜ SmoothSphere m`
   (`1 ≤ m`) and the bijection
   `spherePointedHomotopyClassEquivPi m x₀ : PointedHomotopyClass (smoothSphereBasepoint m) x₀ ≃ π_ m X x₀`
   (for all `m : ℕ`), compatible with postcomposition / `inducedMap`.
3. Canonical extensions of compactly supported and open-ball-supported continuous maps `ℝ^m → X`
   to pointed maps `(SmoothSphere m, smoothSphereBasepoint m) →* (X, x₀)` and classes in
   `π_ m X x₀` / `PointedHomotopyGroup m X x₀`, with compactly supported homotopy invariance.
4. Sanity checks: constant maps `ℝ^m → X` at `x₀` give `1` in `π_ m X x₀` and `0` in
   `PointedHomotopyGroup m X x₀`, and `PointedHomotopyClass (smoothSphereBasepoint 0) false` for
   `Bool` is nontrivial.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped unitInterval Topology Topology.Homotopy
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

/-! ### 1. Canonical stereographic homeomorphism `OnePoint (ℝ^m) ≃ₜ SmoothSphere m` -/

private lemma inner_basepoint_eq_zero_coord (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    @inner ℝ _ _ (smoothSphereBasepoint m : EuclideanSpace ℝ (Fin (m + 1))) v = v 0 := by
  simpa [smoothSphereBasepoint] using
    (EuclideanSpace.inner_single_left (0 : Fin (m + 1)) (1 : ℝ) v)

/-- Canonical linear isometry equivalence identifying `ℝ^m` with `(ℝ ∙ e₀)ᗮ` in `ℝ^{m+1}`. -/
def consZeroLinearIsometryEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ]
      (ℝ ∙ (smoothSphereBasepoint m : EuclideanSpace ℝ (Fin (m + 1))))ᗮ where
  toFun y := ⟨WithLp.toLp 2 (Fin.cons (0 : ℝ) (WithLp.ofLp y)), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_basepoint_eq_zero_coord]; rfl⟩
  invFun w := WithLp.toLp 2 (fun i : Fin m => w.1 i.succ)
  map_add' _ _ := Subtype.ext <| by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' _ _ := Subtype.ext <| by ext i; refine Fin.cases ?_ ?_ i <;> simp
  left_inv _ := by ext i; simp
  right_inv w := Subtype.ext <| by
    ext i; refine Fin.cases ?_ (fun _ => by simp) i
    have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    rw [inner_basepoint_eq_zero_coord] at hw; simp [hw]
  norm_map' y := by
    let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons (0 : ℝ) (WithLp.ofLp y))
    change ‖v‖ = ‖y‖
    have hsq : ‖v‖ ^ 2 = ‖y‖ ^ 2 := by simp [v, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    nlinarith [norm_nonneg y, norm_nonneg v]

/-- Canonical stereographic homeomorphism `OnePoint (ℝ^m) ≃ₜ SmoothSphere m` sending `∞` to
`smoothSphereBasepoint m = e₀`. -/
def onePointEuclideanHomeoSphere (m : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin m)) ≃ₜ SmoothSphere m :=
  (consZeroLinearIsometryEquiv m).toHomeomorph.onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (norm_eq_of_mem_sphere (smoothSphereBasepoint m)))

@[simp] theorem onePointEuclideanHomeoSphere_infty (m : ℕ) :
    onePointEuclideanHomeoSphere m OnePoint.infty = smoothSphereBasepoint m := by
  simp [onePointEuclideanHomeoSphere, onePointHyperplaneHomeoUnitSphere]

@[simp] theorem onePointEuclideanHomeoSphere_symm_basepoint (m : ℕ) :
    (onePointEuclideanHomeoSphere m).symm (smoothSphereBasepoint m) = OnePoint.infty := by
  rw [Homeomorph.symm_apply_eq]; exact (onePointEuclideanHomeoSphere_infty m).symm

theorem onePointEuclideanHomeoSphere_coe_ne_basepoint (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    onePointEuclideanHomeoSphere m (y : OnePoint _) ≠ smoothSphereBasepoint m := fun h => by
  have := congrArg (onePointEuclideanHomeoSphere m).symm h; simp at this

private lemma sphere_eq_or_coe (m : ℕ) (z : SmoothSphere m) :
    z = smoothSphereBasepoint m ∨
      ∃ y : EuclideanSpace ℝ (Fin m), z = onePointEuclideanHomeoSphere m y := by
  cases hz : (onePointEuclideanHomeoSphere m).symm z using OnePoint.rec with
  | infty => left; simpa using congrArg (onePointEuclideanHomeoSphere m) hz
  | coe y => right; exact ⟨y, by simpa using congrArg (onePointEuclideanHomeoSphere m) hz⟩

/-- Stereographic projection homeomorphism `SmoothSphere m \ {e₀} ≃ₜ EuclideanSpace ℝ (Fin m)`. -/
def puncturedSphereHomeoEuclidean (m : ℕ) :
    {x : SmoothSphere m // x ≠ smoothSphereBasepoint m} ≃ₜ EuclideanSpace ℝ (Fin m) :=
  let st := stereographic (norm_eq_of_mem_sphere (smoothSphereBasepoint m))
  { toFun := fun x => (consZeroLinearIsometryEquiv m).symm (st x.1)
    invFun := fun y => ⟨onePointEuclideanHomeoSphere m y, onePointEuclideanHomeoSphere_coe_ne_basepoint m y⟩
    left_inv := fun x => Subtype.ext <| by
      change st.symm ((consZeroLinearIsometryEquiv m) ((consZeroLinearIsometryEquiv m).symm (st x.1))) = x.1
      rw [LinearIsometryEquiv.apply_symm_apply]; exact st.left_inv (by simpa [st] using x.2)
    right_inv := fun y => by
      change (consZeroLinearIsometryEquiv m).symm (st (st.symm (consZeroLinearIsometryEquiv m y))) = y
      rw [st.right_inv (mem_univ _)]; exact (consZeroLinearIsometryEquiv m).symm_apply_apply y
    continuous_toFun := (consZeroLinearIsometryEquiv m).symm.continuous.comp
      (st.continuousOn_toFun.comp_continuous continuous_subtype_val fun x => by simpa [st] using x.2)
    continuous_invFun :=
      ((onePointEuclideanHomeoSphere m).continuous.comp OnePoint.continuous_coe).subtype_mk _ }

/-! ### 2. Cube-to-sphere quotient `I^m / ∂I^m ≃ₜ SmoothSphere m` and `π_m` bridge -/

/-- Algebraic homeomorphism `(0, 1) → ℝ`, `s ↦ (2s - 1) / (1 - |2s - 1|)`. -/
def openUnitToReal (s : ℝ) : ℝ := (2 * s - 1) / (1 - |2 * s - 1|)

private lemma realToUnit_mem_Ioo (u : ℝ) :
    0 < (u / (1 + |u|) + 1) / 2 ∧ (u / (1 + |u|) + 1) / 2 < 1 := by
  have hpos : 0 < 1 + |u| := by positivity
  have h1 : -1 < u / (1 + |u|) := by rw [lt_div_iff₀ hpos]; linarith [neg_abs_le u]
  have h2 : u / (1 + |u|) < 1 := by rw [div_lt_iff₀ hpos]; linarith [le_abs_self u]
  exact ⟨by linarith, by linarith⟩

/-- Inverse algebraic map `ℝ → I`, `u ↦ (u / (1 + |u|) + 1) / 2`, landing in `(0, 1)`. -/
def realToUnit (u : ℝ) : I :=
  ⟨(u / (1 + |u|) + 1) / 2, (realToUnit_mem_Ioo u).1.le, (realToUnit_mem_Ioo u).2.le⟩

private lemma continuous_realToUnit : Continuous realToUnit := by
  refine Continuous.subtype_mk ?_ _
  have hdenom : ∀ u : ℝ, 1 + |u| ≠ 0 := fun u => ne_of_gt (by positivity)
  fun_prop (disch := assumption)

private lemma openUnitToReal_realToUnit (u : ℝ) : openUnitToReal (realToUnit u : ℝ) = u := by
  have hpos : 0 < 1 + |u| := by positivity
  have h2 : 2 * ((u / (1 + |u|) + 1) / 2) - 1 = u / (1 + |u|) := by ring
  rw [openUnitToReal, realToUnit, h2, abs_div, abs_of_pos hpos]; field_simp [ne_of_gt hpos]; ring

private lemma realToUnit_openUnitToReal {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    realToUnit (openUnitToReal (s : ℝ)) = s := by
  have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (fun h => h0 (Subtype.ext h.symm))
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun h => h1 (Subtype.ext h))
  have hden : 0 < 1 - |2 * (s : ℝ) - 1| := by
    have := abs_lt.mpr (show -1 < 2 * (s : ℝ) - 1 ∧ 2 * (s : ℝ) - 1 < 1 by constructor <;> linarith)
    linarith
  apply Subtype.ext
  change (openUnitToReal (s : ℝ) / (1 + |openUnitToReal (s : ℝ)|) + 1) / 2 = (s : ℝ)
  rw [openUnitToReal, abs_div, abs_of_pos hden]; field_simp [ne_of_gt hden]; ring

/-- Coordinatewise map from the interior of `I^m` to `ℝ^m`. -/
def cubeInteriorToEuclidean (m : ℕ) (t : I^(Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => openUnitToReal (t i : ℝ))

/-- Coordinatewise map from `ℝ^m` into the interior of `I^m`. -/
def euclideanToCube (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) : I^(Fin m) :=
  fun i => realToUnit (y i)

private lemma euclideanToCube_notMem_boundary (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    euclideanToCube m y ∉ Cube.boundary (Fin m) := by
  rintro ⟨i, hi | hi⟩
  · exact (ne_of_gt (realToUnit_mem_Ioo (y i)).1) (congrArg Subtype.val hi)
  · exact (ne_of_lt (realToUnit_mem_Ioo (y i)).2) (congrArg Subtype.val hi)

private lemma cubeInteriorToEuclidean_euclideanToCube (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    cubeInteriorToEuclidean m (euclideanToCube m y) = y := by
  ext i; exact openUnitToReal_realToUnit (y i)

private lemma euclideanToCube_cubeInteriorToEuclidean (m : ℕ) {t : I^(Fin m)}
    (ht : t ∉ Cube.boundary (Fin m)) : euclideanToCube m (cubeInteriorToEuclidean m t) = t := by
  ext i
  exact congrArg Subtype.val
    (realToUnit_openUnitToReal (fun h => ht ⟨i, Or.inl h⟩) (fun h => ht ⟨i, Or.inr h⟩))

private lemma continuous_euclideanToCube (m : ℕ) : Continuous (euclideanToCube m) :=
  continuous_pi fun i => continuous_realToUnit.comp (EuclideanSpace.proj i).continuous

private lemma isClosed_cubeBoundary (m : ℕ) : IsClosed (Cube.boundary (Fin m)) := by
  have heq : Cube.boundary (Fin m) =
      ⋃ i : Fin m, ({t : I^(Fin m) | t i = 0} ∪ {t : I^(Fin m) | t i = 1}) := by
    ext t; simp [Cube.boundary]
  rw [heq]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private lemma continuousOn_cubeInteriorToEuclidean (m : ℕ) :
    ContinuousOn (cubeInteriorToEuclidean m) (Cube.boundary (Fin m))ᶜ := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp_continuousOn <|
    continuousOn_pi.mpr fun i t ht => ?_
  have hs0 : (0 : ℝ) < t i := lt_of_le_of_ne (t i).2.1 fun h => ht ⟨i, Or.inl (Subtype.ext h.symm)⟩
  have hs1 : (t i : ℝ) < 1 := lt_of_le_of_ne (t i).2.2 fun h => ht ⟨i, Or.inr (Subtype.ext h)⟩
  have hden : 1 - |2 * (t i : ℝ) - 1| ≠ 0 := by
    linarith [abs_lt.mpr (show -1 < 2 * (t i : ℝ) - 1 ∧ 2 * (t i : ℝ) - 1 < 1 by constructor <;> linarith)]
  have hti : ContinuousAt (fun t : I^(Fin m) => (t i : ℝ)) t :=
    (continuous_subtype_val.comp (continuous_apply i)).continuousAt
  exact (((continuousAt_const.mul hti).sub continuousAt_const).div
    (continuousAt_const.sub ((continuousAt_const.mul hti).sub continuousAt_const).abs) hden).continuousWithinAt

open scoped Classical in
/-- Continuous collapse map `I^m → OnePoint (ℝ^m)` sending `∂I^m` to `∞`. -/
def cubeToOnePoint (m : ℕ) : C(I^(Fin m), OnePoint (EuclideanSpace ℝ (Fin m))) where
  toFun t :=
    if t ∈ Cube.boundary (Fin m) then OnePoint.infty else (cubeInteriorToEuclidean m t : OnePoint _)
  continuous_toFun := by
    rw [continuous_def]; intro U hU
    by_cases hinf : OnePoint.infty ∈ U
    · have hK := (OnePoint.isOpen_iff_of_mem hinf).mp hU
      set K : Set (EuclideanSpace ℝ (Fin m)) :=
        (((↑) : EuclideanSpace ℝ (Fin m) → OnePoint _) ⁻¹' U)ᶜ
      have hpre : ((fun t : I^(Fin m) => if t ∈ Cube.boundary (Fin m) then OnePoint.infty
          else (cubeInteriorToEuclidean m t : OnePoint _)) ⁻¹' U)ᶜ = euclideanToCube m '' K := by
        ext t; constructor
        · intro ht
          by_cases hbd : t ∈ Cube.boundary (Fin m)
          · exact absurd (by simpa [hbd] using hinf) ht
          · exact ⟨cubeInteriorToEuclidean m t, by simpa [K, hbd] using ht,
              euclideanToCube_cubeInteriorToEuclidean m hbd⟩
        · rintro ⟨y, hy, rfl⟩
          simpa [K, euclideanToCube_notMem_boundary, cubeInteriorToEuclidean_euclideanToCube] using hy
      rw [← isClosed_compl_iff, hpre]
      exact (hK.2.image (continuous_euclideanToCube m)).isClosed
    · have hV := (OnePoint.isOpen_iff_of_notMem hinf).mp hU
      have hpre : (fun t : I^(Fin m) => if t ∈ Cube.boundary (Fin m) then OnePoint.infty
          else (cubeInteriorToEuclidean m t : OnePoint _)) ⁻¹' U =
          (Cube.boundary (Fin m))ᶜ ∩ cubeInteriorToEuclidean m ⁻¹'
            (((↑) : EuclideanSpace ℝ (Fin m) → OnePoint _) ⁻¹' U) := by
        ext t; by_cases hbd : t ∈ Cube.boundary (Fin m) <;> simp [hbd, hinf]
      rw [hpre]
      exact (continuousOn_cubeInteriorToEuclidean m).isOpen_inter_preimage
        (isClosed_cubeBoundary m).isOpen_compl hV

/-- Continuous collapse map `I^m → SmoothSphere m` sending `∂I^m` to `smoothSphereBasepoint m`. -/
def cubeToSphere (m : ℕ) : C(I^(Fin m), SmoothSphere m) :=
  (⟨onePointEuclideanHomeoSphere m, (onePointEuclideanHomeoSphere m).continuous⟩ :
    C(OnePoint (EuclideanSpace ℝ (Fin m)), SmoothSphere m)).comp (cubeToOnePoint m)

theorem cubeToSphere_of_mem_boundary (m : ℕ) {t : I^(Fin m)}
    (ht : t ∈ Cube.boundary (Fin m)) : cubeToSphere m t = smoothSphereBasepoint m := by
  simp [cubeToSphere, cubeToOnePoint, ht]

theorem cubeToSphere_euclideanToCube (m : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    cubeToSphere m (euclideanToCube m y) = onePointEuclideanHomeoSphere m y := by
  simp [cubeToSphere, cubeToOnePoint, euclideanToCube_notMem_boundary,
    cubeInteriorToEuclidean_euclideanToCube]

/-- Equivalence relation on `I^m` collapsing the boundary `∂I^m` to a single point. -/
def cubeBoundarySetoid (m : ℕ) : Setoid (I^(Fin m)) where
  r x y := x = y ∨ (x ∈ Cube.boundary (Fin m) ∧ y ∈ Cube.boundary (Fin m))
  iseqv := ⟨fun _ => Or.inl rfl,
    fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
    fun h₁ h₂ => h₁.elim (fun e => e ▸ h₂) fun ⟨hx, hy⟩ =>
      h₂.elim (fun e => e ▸ Or.inr ⟨hx, hy⟩) fun ⟨_, hz⟩ => Or.inr ⟨hx, hz⟩⟩

/-- Quotient space `I^m / ∂I^m`. -/
abbrev CubeQuotient (m : ℕ) : Type := Quotient (cubeBoundarySetoid m)

/-- Explicit homeomorphism `I^m / ∂I^m ≃ₜ SmoothSphere m` for `1 ≤ m`. -/
def cubeQuotientHomeoSphere (m : ℕ) [Nonempty (Fin m)] : CubeQuotient m ≃ₜ SmoothSphere m := by
  let f : CubeQuotient m → SmoothSphere m :=
    Quotient.lift (cubeToSphere m) fun x y h => h.elim (congrArg _) fun ⟨hx, hy⟩ => by
      rw [cubeToSphere_of_mem_boundary m hx, cubeToSphere_of_mem_boundary m hy]
  have hf_inj : Injective f := fun a b hab =>
    Quotient.inductionOn₂ a b (fun x y hxy => Quotient.sound <| by
      change cubeToSphere m x = cubeToSphere m y at hxy
      have h1 : cubeToOnePoint m x = cubeToOnePoint m y :=
        (onePointEuclideanHomeoSphere m).injective hxy
      by_cases hx : x ∈ Cube.boundary (Fin m) <;> by_cases hy : y ∈ Cube.boundary (Fin m)
      · exact Or.inr ⟨hx, hy⟩
      · simp [cubeToOnePoint, hx, hy] at h1
      · simp [cubeToOnePoint, hx, hy] at h1
      · left
        have heq : cubeInteriorToEuclidean m x = cubeInteriorToEuclidean m y := by
          simpa [cubeToOnePoint, hx, hy] using h1
        rw [← euclideanToCube_cubeInteriorToEuclidean m hx,
          ← euclideanToCube_cubeInteriorToEuclidean m hy, heq]) hab
  have hf_surj : Surjective f := fun z => by
    rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩
    · exact ⟨Quotient.mk _ (fun _ => 0),
        cubeToSphere_of_mem_boundary m ⟨Classical.arbitrary (Fin m), Or.inl rfl⟩⟩
    · exact ⟨Quotient.mk _ (euclideanToCube m y), cubeToSphere_euclideanToCube m y⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)
    (continuous_quot_lift _ (cubeToSphere m).continuous)

/-- Extend a continuous homotopy `I × ℝ^m → X` approaching `x₀` uniformly near `∞` to a
continuous map `I × SmoothSphere m → X` equal to `x₀` along `I × {e₀}`. -/
private def onePointHomotopyToSphere {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : C(I × EuclideanSpace ℝ (Fin m), X))
    (hH : ∀ U ∈ 𝓝 x₀, ∃ K : Set (EuclideanSpace ℝ (Fin m)),
      IsCompact K ∧ ∀ s : I, ∀ y ∉ K, H (s, y) ∈ U) :
    C(I × SmoothSphere m, X) := by
  let H1 : I × OnePoint (EuclideanSpace ℝ (Fin m)) → X :=
    fun sz => sz.2.elim x₀ (fun y => H (sz.1, y))
  have hH1_cont : Continuous H1 := by
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, z₀⟩
    cases z₀ using OnePoint.rec with
    | infty =>
      rw [ContinuousAt, Filter.tendsto_def]; intro U hU
      have hU' : U ∈ 𝓝 x₀ := hU
      obtain ⟨K, hK, hHK⟩ := hH U hU'
      let V : Set (OnePoint (EuclideanSpace ℝ (Fin m))) :=
        (((↑) : EuclideanSpace ℝ (Fin m) → OnePoint _) '' K)ᶜ
      have hVopen : IsOpen V := OnePoint.isOpen_compl_image_coe.mpr ⟨hK.isClosed, hK⟩
      refine mem_of_superset
        ((isOpen_univ.prod hVopen).mem_nhds ⟨mem_univ s₀, OnePoint.infty_notMem_image_coe⟩) ?_
      rintro ⟨s, z⟩ ⟨_, hzV⟩
      cases z using OnePoint.rec with
      | infty => exact show x₀ ∈ U from mem_of_mem_nhds hU'
      | coe y => exact hHK s y fun hy => hzV ⟨y, hy, rfl⟩
    | coe y₀ =>
      have hemb : Topology.IsOpenEmbedding
          (Prod.map (_root_.id : I → I)
            ((↑) : EuclideanSpace ℝ (Fin m) → OnePoint (EuclideanSpace ℝ (Fin m)))) :=
        Topology.IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      exact (hemb.continuousAt_iff (x := (s₀, y₀))).mp H.continuous.continuousAt
  exact ⟨fun sz => H1 (sz.1, (onePointEuclideanHomeoSphere m).symm sz.2),
    hH1_cont.comp (continuous_fst.prodMk
      ((onePointEuclideanHomeoSphere m).symm.continuous.comp continuous_snd))⟩

private lemma tendsto_genLoop_euclideanToCube {m : ℕ} {X : Type*} [TopologicalSpace X]
    {x₀ : X} (p : Ω^ (Fin m) X x₀) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin m) => p (euclideanToCube m y))
      (coclosedCompact (EuclideanSpace ℝ (Fin m))) (𝓝 x₀) := by
  rw [hasBasis_coclosedCompact.tendsto_left_iff]; intro U hU
  obtain ⟨W, hWU, hWopen, hx₀W⟩ := mem_nhds_iff.mp hU
  let Kcube : Set (I^(Fin m)) := (p.1 ⁻¹' W)ᶜ
  have hKcube_sub : Kcube ⊆ (Cube.boundary (Fin m))ᶜ := fun t ht hbd =>
    ht (show p.1 t ∈ W by rw [p.2 t hbd]; exact hx₀W)
  have hK_comp : IsCompact (cubeInteriorToEuclidean m '' Kcube) :=
    (hWopen.preimage p.1.continuous).isClosed_compl.isCompact.image_of_continuousOn
      ((continuousOn_cubeInteriorToEuclidean m).mono hKcube_sub)
  refine ⟨_, ⟨hK_comp.isClosed, hK_comp⟩, fun y hy => hWU ?_⟩
  by_contra hnot
  have : cubeInteriorToEuclidean m (euclideanToCube m y) ∈ cubeInteriorToEuclidean m '' Kcube :=
    ⟨_, hnot, rfl⟩
  rw [cubeInteriorToEuclidean_euclideanToCube] at this; exact hy this

/-- Canonical bijection between pointed maps `(SmoothSphere m, e₀) →* (X, x₀)` and generalized
loops `Ω^ (Fin m) X x₀` (for every `m : ℕ`, including `m = 0`). -/
def pointedMapEquivGenLoop (m : ℕ) {X : Type*} [TopologicalSpace X] (x₀ : X) :
    PointedMap (smoothSphereBasepoint m) x₀ ≃ Ω^ (Fin m) X x₀ where
  toFun f := ⟨f.toContinuousMap.comp (cubeToSphere m), fun t ht => by
    simp [cubeToSphere_of_mem_boundary m ht, f.map_base]⟩
  invFun p :=
    { toContinuousMap := (OnePoint.continuousMapMk
        (p.1.comp ⟨euclideanToCube m, continuous_euclideanToCube m⟩) x₀
        (tendsto_genLoop_euclideanToCube p)).comp
        ⟨(onePointEuclideanHomeoSphere m).symm, (onePointEuclideanHomeoSphere m).symm.continuous⟩
      map_base := by simp [OnePoint.continuousMapMk] }
  left_inv f := by
    ext z; rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩
    · simp [OnePoint.continuousMapMk]
    · show ((onePointEuclideanHomeoSphere m).symm (onePointEuclideanHomeoSphere m y)).elim x₀
        (fun w => f (cubeToSphere m (euclideanToCube m w))) = f (onePointEuclideanHomeoSphere m y)
      simp [cubeToSphere_euclideanToCube]
  right_inv p := by
    ext t; by_cases hbd : t ∈ Cube.boundary (Fin m)
    · simp [cubeToSphere_of_mem_boundary m hbd, OnePoint.continuousMapMk]; exact (p.2 t hbd).symm
    · have hcs : (onePointEuclideanHomeoSphere m).symm (cubeToSphere m t) =
          (cubeInteriorToEuclidean m t : OnePoint _) := by simp [cubeToSphere, cubeToOnePoint, hbd]
      show ((onePointEuclideanHomeoSphere m).symm (cubeToSphere m t)).elim x₀
        (fun w => p (euclideanToCube m w)) = p t
      rw [hcs]; simp [euclideanToCube_cubeInteriorToEuclidean m hbd]

theorem pointedHomotopic_iff_genLoop_homotopic (m : ℕ) {X : Type*} [TopologicalSpace X]
    {x₀ : X} (f g : PointedMap (smoothSphereBasepoint m) x₀) :
    PointedHomotopic f g ↔
      GenLoop.Homotopic (pointedMapEquivGenLoop m x₀ f) (pointedMapEquivGenLoop m x₀ g) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨⟨⟨fun q => H (q.1, cubeToSphere m q.2),
      H.continuous.comp (continuous_fst.prodMk ((cubeToSphere m).continuous.comp continuous_snd))⟩,
      fun t => H.apply_zero (cubeToSphere m t), fun t => H.apply_one (cubeToSphere m t)⟩, ?_⟩⟩
    intro s t ht
    change H (s, cubeToSphere m t) = f (cubeToSphere m t)
    rw [cubeToSphere_of_mem_boundary m ht]; exact H.eq_fst s (mem_singleton _)
  · rintro ⟨H⟩
    let p := pointedMapEquivGenLoop m x₀ f
    let HEuc : C(I × EuclideanSpace ℝ (Fin m), X) :=
      ⟨fun q => H (q.1, euclideanToCube m q.2),
        H.continuous.comp (continuous_fst.prodMk ((continuous_euclideanToCube m).comp continuous_snd))⟩
    have hHEuc : ∀ U ∈ 𝓝 x₀, ∃ K : Set (EuclideanSpace ℝ (Fin m)),
        IsCompact K ∧ ∀ s : I, ∀ y ∉ K, HEuc (s, y) ∈ U := by
      intro U hU; obtain ⟨W, hWU, hWopen, hx₀W⟩ := mem_nhds_iff.mp hU
      let Kcube : Set (I^(Fin m)) := Prod.snd '' (H.toContinuousMap ⁻¹' W)ᶜ
      have hKcube_sub : Kcube ⊆ (Cube.boundary (Fin m))ᶜ := by
        rintro t ⟨⟨s, t'⟩, hst, rfl⟩ hbd
        exact hst (show H (s, t') ∈ W by rw [H.eq_fst s hbd, p.2 t' hbd]; exact hx₀W)
      have hK_comp : IsCompact (cubeInteriorToEuclidean m '' Kcube) :=
        ((hWopen.preimage H.continuous).isClosed_compl.isCompact.image
          continuous_snd).image_of_continuousOn
            ((continuousOn_cubeInteriorToEuclidean m).mono hKcube_sub)
      refine ⟨_, hK_comp, fun s y hy => hWU ?_⟩
      by_contra hnot
      have hyK : y ∈ cubeInteriorToEuclidean m '' Kcube := by
        rw [← cubeInteriorToEuclidean_euclideanToCube m y]
        exact ⟨_, ⟨(s, euclideanToCube m y), hnot, rfl⟩, rfl⟩
      exact hy hyK
    let Hsph := onePointHomotopyToSphere HEuc hHEuc
    refine ⟨⟨⟨Hsph, ?_, ?_⟩, ?_⟩⟩
    · intro z; rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩
      · simp [Hsph, onePointHomotopyToSphere, f.map_base]
      · simpa [Hsph, onePointHomotopyToSphere, HEuc, p, pointedMapEquivGenLoop,
          cubeToSphere_euclideanToCube] using H.apply_zero (euclideanToCube m y)
    · intro z; rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩
      · simp [Hsph, onePointHomotopyToSphere, g.map_base]
      · simpa [Hsph, onePointHomotopyToSphere, HEuc, pointedMapEquivGenLoop,
          cubeToSphere_euclideanToCube] using H.apply_one (euclideanToCube m y)
    · intro s z hz; rcases mem_singleton_iff.mp hz with rfl
      simp [Hsph, onePointHomotopyToSphere, f.map_base]

/-- Equivalence `[(SmoothSphere m, e₀), (X, x₀)]_* ≃ π_ m X x₀`. -/
def spherePointedHomotopyClassEquivPi (m : ℕ) {X : Type*} [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyClass (smoothSphereBasepoint m) x₀ ≃ π_ m X x₀ :=
  Quotient.congr (pointedMapEquivGenLoop m x₀) (pointedHomotopic_iff_genLoop_homotopic m)

/-- Equivalence `[(SmoothSphere m, e₀), (X, x₀)]_* ≃ PointedHomotopyGroup m X x₀`. -/
def spherePointedHomotopyClassEquivPointedHomotopyGroup (m : ℕ)
    {X : Type*} [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyClass (smoothSphereBasepoint m) x₀ ≃ PointedHomotopyGroup m X x₀ :=
  (spherePointedHomotopyClassEquivPi m x₀).trans Additive.ofMul

theorem spherePointedHomotopyClassEquivPi_postcomp (m : ℕ)
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (g : PointedMap x₀ y₀) (c : PointedHomotopyClass (smoothSphereBasepoint m) x₀) :
    spherePointedHomotopyClassEquivPi m y₀ (PointedHomotopyClass.postcomp g c) =
      inducedMap m g.toContinuousMap g.map_base (spherePointedHomotopyClassEquivPi m x₀ c) := by
  refine Quotient.inductionOn c fun _ => rfl

/-! ### 3. Compactly supported and ball-supported maps `ℝ^m → X` -/

section CompactSupport

variable {m : ℕ} {X : Type*} [TopologicalSpace X]

private lemma tendsto_of_compact_support (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀) :
    Tendsto f (coclosedCompact (EuclideanSpace ℝ (Fin m))) (𝓝 x₀) :=
  hasBasis_coclosedCompact.tendsto_left_iff.mpr fun _ hs =>
    ⟨K, ⟨hK.isClosed, hK⟩, fun y hy => by rw [hf y hy]; exact mem_of_mem_nhds hs⟩

/-- Canonical extension of a continuous map `f : ℝ^m → X` equal to `x₀` outside a compact set `K`
to a pointed map `(SmoothSphere m, smoothSphereBasepoint m) →* (X, x₀)`. -/
def extendOfCompactSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀) :
    PointedMap (smoothSphereBasepoint m) x₀ :=
  ⟨(OnePoint.continuousMapMk f x₀ (tendsto_of_compact_support f x₀ hK hf)).comp
    ⟨(onePointEuclideanHomeoSphere m).symm, (onePointEuclideanHomeoSphere m).symm.continuous⟩,
    by simp [OnePoint.continuousMapMk]⟩

@[simp] theorem extendOfCompactSupport_apply_base (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀) :
    extendOfCompactSupport f x₀ hK hf (smoothSphereBasepoint m) = x₀ :=
  (extendOfCompactSupport f x₀ hK hf).map_base

@[simp] theorem extendOfCompactSupport_apply_coe (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀)
    (y : EuclideanSpace ℝ (Fin m)) :
    extendOfCompactSupport f x₀ hK hf (onePointEuclideanHomeoSphere m y) = f y :=
  show ((onePointEuclideanHomeoSphere m).symm (onePointEuclideanHomeoSphere m y)).elim x₀ f = f y by
    simp

/-- Specialization of `extendOfCompactSupport` to maps equal to `x₀` outside `Metric.ball 0 R`. -/
def extendOfBallSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X) (R : ℝ)
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, f y = x₀) :
    PointedMap (smoothSphereBasepoint m) x₀ :=
  extendOfCompactSupport f x₀ (isCompact_closedBall 0 R)
    fun y hy => hf y fun hb => hy (ball_subset_closedBall hb)

/-- Class in `π_ m X x₀` of a compactly supported map `ℝ^m → X`. -/
def piClassOfCompactSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀) : π_ m X x₀ :=
  spherePointedHomotopyClassEquivPi m x₀ (PointedHomotopyClass.mk (extendOfCompactSupport f x₀ hK hf))

/-- Class in `π_ m X x₀` of a ball-supported map `ℝ^m → X`. -/
def piClassOfBallSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X) (R : ℝ)
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, f y = x₀) : π_ m X x₀ :=
  spherePointedHomotopyClassEquivPi m x₀ (PointedHomotopyClass.mk (extendOfBallSupport f x₀ R hf))

/-- Class in `PointedHomotopyGroup m X x₀` of a compactly supported map `ℝ^m → X`. -/
def homotopyGroupClassOfCompactSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hf : ∀ y ∉ K, f y = x₀) :
    PointedHomotopyGroup m X x₀ :=
  Additive.ofMul (piClassOfCompactSupport f x₀ hK hf)

/-- Class in `PointedHomotopyGroup m X x₀` of a ball-supported map `ℝ^m → X`. -/
def homotopyGroupClassOfBallSupport (f : C(EuclideanSpace ℝ (Fin m), X)) (x₀ : X) (R : ℝ)
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, f y = x₀) :
    PointedHomotopyGroup m X x₀ :=
  Additive.ofMul (piClassOfBallSupport f x₀ R hf)

/-- A homotopy `I × ℝ^m → X` equal to `x₀` outside a common compact set `K ⊆ ℝ^m` induces a
pointed homotopy between the extended sphere maps. -/
theorem extendOfCompactSupport_homotopic {f g : C(EuclideanSpace ℝ (Fin m), X)} {x₀ : X}
    {Kf Kg K : Set (EuclideanSpace ℝ (Fin m))} (hKf : IsCompact Kf) (hKg : IsCompact Kg)
    (hK : IsCompact K) (hf : ∀ y ∉ Kf, f y = x₀) (hg : ∀ y ∉ Kg, g y = x₀)
    (H : C(I × EuclideanSpace ℝ (Fin m), X)) (hH0 : ∀ y, H (0, y) = f y)
    (hH1 : ∀ y, H (1, y) = g y) (hHK : ∀ s : I, ∀ y ∉ K, H (s, y) = x₀) :
    PointedHomotopic (extendOfCompactSupport f x₀ hKf hf) (extendOfCompactSupport g x₀ hKg hg) := by
  let Hsph := onePointHomotopyToSphere H fun U hU =>
    ⟨K, hK, fun s y hy => by rw [hHK s y hy]; exact mem_of_mem_nhds hU⟩
  refine ⟨⟨⟨Hsph, ?_, ?_⟩, ?_⟩⟩
  · intro z; rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩ <;>
      simp [Hsph, onePointHomotopyToSphere, hH0]
  · intro z; rcases sphere_eq_or_coe m z with rfl | ⟨y, rfl⟩ <;>
      simp [Hsph, onePointHomotopyToSphere, hH1]
  · intro s z hz; rcases mem_singleton_iff.mp hz with rfl; simp [Hsph, onePointHomotopyToSphere]

theorem homotopyGroupClassOfCompactSupport_eq_of_homotopy
    {f g : C(EuclideanSpace ℝ (Fin m), X)} {x₀ : X} {Kf Kg K : Set (EuclideanSpace ℝ (Fin m))}
    (hKf : IsCompact Kf) (hKg : IsCompact Kg) (hK : IsCompact K)
    (hf : ∀ y ∉ Kf, f y = x₀) (hg : ∀ y ∉ Kg, g y = x₀)
    (H : C(I × EuclideanSpace ℝ (Fin m), X)) (hH0 : ∀ y, H (0, y) = f y)
    (hH1 : ∀ y, H (1, y) = g y) (hHK : ∀ s : I, ∀ y ∉ K, H (s, y) = x₀) :
    homotopyGroupClassOfCompactSupport f x₀ hKf hf =
      homotopyGroupClassOfCompactSupport g x₀ hKg hg :=
  congrArg (fun c => Additive.ofMul (spherePointedHomotopyClassEquivPi m x₀ c))
    (PointedHomotopyClass.sound (extendOfCompactSupport_homotopic hKf hKg hK hf hg H hH0 hH1 hHK))

theorem homotopyGroupClassOfBallSupport_eq_of_homotopy
    {f g : C(EuclideanSpace ℝ (Fin m), X)} {x₀ : X} {Rf Rg R : ℝ}
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rf, f y = x₀)
    (hg : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rg, g y = x₀)
    (H : C(I × EuclideanSpace ℝ (Fin m), X)) (hH0 : ∀ y, H (0, y) = f y)
    (hH1 : ∀ y, H (1, y) = g y)
    (hHR : ∀ s : I, ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, H (s, y) = x₀) :
    homotopyGroupClassOfBallSupport f x₀ Rf hf = homotopyGroupClassOfBallSupport g x₀ Rg hg :=
  homotopyGroupClassOfCompactSupport_eq_of_homotopy
    (isCompact_closedBall 0 Rf) (isCompact_closedBall 0 Rg) (isCompact_closedBall 0 R)
    (fun y hy => hf y fun hb => hy (ball_subset_closedBall hb))
    (fun y hy => hg y fun hb => hy (ball_subset_closedBall hb))
    H hH0 hH1 (fun s y hy => hHR s y fun hb => hy (ball_subset_closedBall hb))

end CompactSupport

/-! ### 4. Sanity checks -/

/-- The constant map `ℝ^m → X` at `x₀` yields `1` in `π_ m X x₀` (`1 ≤ m`). -/
theorem piClassOfCompactSupport_const_eq_one (m : ℕ) [Nonempty (Fin m)]
    {X : Type*} [TopologicalSpace X] (x₀ : X) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsCompact K) :
    piClassOfCompactSupport (ContinuousMap.const (EuclideanSpace ℝ (Fin m)) x₀) x₀ hK
      (fun _ _ => rfl) = 1 := by
  change Quotient.mk (GenLoop.Homotopic.setoid (Fin m) x₀) _ = ⟦GenLoop.const⟧
  apply Quotient.sound
  have heq : pointedMapEquivGenLoop m x₀
      (extendOfCompactSupport (ContinuousMap.const _ x₀) x₀ hK (fun _ _ => rfl)) =
      GenLoop.const := by
    ext t
    change extendOfCompactSupport (ContinuousMap.const _ x₀) x₀ hK (fun _ _ => rfl)
      (cubeToSphere m t) = x₀
    rcases sphere_eq_or_coe m (cubeToSphere m t) with h | ⟨y, hy⟩
    · rw [h]; exact extendOfCompactSupport_apply_base _ _ _ _
    · rw [hy]; exact extendOfCompactSupport_apply_coe _ _ _ _ y
  rw [heq]

/-- The constant map `ℝ^m → X` at `x₀` yields `0` in `PointedHomotopyGroup m X x₀` (`1 ≤ m`). -/
theorem homotopyGroupClassOfCompactSupport_const_eq_zero (m : ℕ) [Nonempty (Fin m)]
    {X : Type*} [TopologicalSpace X] (x₀ : X) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsCompact K) :
    homotopyGroupClassOfCompactSupport (ContinuousMap.const (EuclideanSpace ℝ (Fin m)) x₀) x₀ hK
      (fun _ _ => rfl) = 0 :=
  (congrArg Additive.ofMul (piClassOfCompactSupport_const_eq_one m x₀ hK) : _)

/-- The constant map `ℝ^m → X` at `x₀` yields `0` via `homotopyGroupClassOfBallSupport`. -/
theorem homotopyGroupClassOfBallSupport_const_eq_zero (m : ℕ) [Nonempty (Fin m)]
    {X : Type*} [TopologicalSpace X] (x₀ : X) (R : ℝ) :
    homotopyGroupClassOfBallSupport (ContinuousMap.const (EuclideanSpace ℝ (Fin m)) x₀) x₀ R
      (fun _ _ => rfl) = 0 :=
  homotopyGroupClassOfCompactSupport_const_eq_zero m x₀ (isCompact_closedBall 0 R)

/-- Non-vacuity: `PointedHomotopyClass (smoothSphereBasepoint 0) false` for `Bool` is nontrivial. -/
theorem spherePointedHomotopyClass_bool_nontrivial :
    Nontrivial (PointedHomotopyClass (smoothSphereBasepoint 0) false) := by
  let f₀ := PointedMap.const (smoothSphereBasepoint 0) false
  let f₁ := (pointedMapEquivGenLoop 0 false).symm ⟨ContinuousMap.const _ true, fun _ ⟨i, _⟩ => i.elim0⟩
  refine ⟨PointedHomotopyClass.mk f₀, PointedHomotopyClass.mk f₁, fun h => ?_⟩
  rcases PointedHomotopyClass.exact h with ⟨H⟩
  let z : SmoothSphere 0 := onePointEuclideanHomeoSphere 0 (0 : EuclideanSpace ℝ (Fin 0))
  let γ : C(I, Bool) := ⟨fun t => H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have huniv : γ ⁻¹' {γ 0} = Set.univ :=
    (isClopen_iff.mp ((isClopen_discrete {γ 0}).preimage γ.continuous)).resolve_left
      (Set.nonempty_iff_ne_empty.mp ⟨0, rfl⟩)
  have hconst : γ 1 = γ 0 := show (1 : I) ∈ γ ⁻¹' {γ 0} by rw [huniv]; trivial
  have h0 : γ 0 = false := by change H (0, z) = false; rw [H.apply_zero]; rfl
  have h1 : γ 1 = true := by
    change H (1, z) = true; rw [H.apply_one]
    show ((onePointEuclideanHomeoSphere 0).symm
      (onePointEuclideanHomeoSphere 0 (0 : EuclideanSpace ℝ (Fin 0)))).elim false (fun _ => true) = true
    simp
  rw [h0, h1] at hconst; exact Bool.noConfusion hconst

end SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
