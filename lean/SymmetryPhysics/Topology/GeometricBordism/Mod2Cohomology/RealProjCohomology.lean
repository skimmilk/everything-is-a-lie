/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomologyBase

/-!
# Mod-2 Cohomology Ring and Steenrod Squares of Real Projective Spaces `ℝℙ^N`

Determines the complete mod-2 singular cohomology ring `H^*(RealProjManifold N; 𝔽₂)` and its
Steenrod operations `Sq¹`, `Sq²` for every `N : ℕ` by induction on `N` via `Th(γ₁ over ℝℙ^N) ≃ₜ ℝℙ^{N+1}`
(`thomTautLineHomeomorphRealProj`) and the mod-2 Thom isomorphism (`thomSpaceIso`):

1. **General line-bundle Thom-shift identities:** `thomLineShiftEquiv`, `thomLineShiftEquiv_cup_eq`,
   and `thomLineZeroIncl_pullback_u` for any rank-1 normed vector bundle `E → B` with `Th(E) ≃ₜ Y`.
2. **Cohomology ring of `ℝℙ^N`:** `rpCohomologyEquivZMod2 N t ht : H^t(ℝℙ^N; 𝔽₂) ≃ₗ 𝔽₂`
   sending `rpGenPow N t ↦ 1` (`rpGenPow_ne_zero`), and `rpCohomology_subsingleton_of_gt`.
3. **Steenrod square formulas:** `rpGen_sq1`, `rpGenPow_sq1` (`Sq¹ x^t = t · x^{t+1}`), and
   `rpGenPow_sq2` (`Sq² x^t = C(t, 2) · x^{t+2}`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. General Rank-1 Thom-Shift Multiplicative Identities -/

private def thomLineDiskZero {B : Type} [TopologicalSpace B]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E] :
    C(B, DiskBundle (EuclideanSpace ℝ (Fin 1)) E) :=
  ⟨fun b => ⟨zeroSection (EuclideanSpace ℝ (Fin 1)) E b, by
      show ‖(0 : E b)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩,
    (zeroSection (EuclideanSpace ℝ (Fin 1)) E).continuous.subtype_mk _⟩

section LineBundleShift

variable {B Y : Type} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Y]
  (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E]
  (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E => ‖p.2‖))
  (e : ThomSpace (EuclideanSpace ℝ (Fin 1)) E ≃ₜ Y)

private lemma thomCupEquiv_apply_one (m : ℕ) (x : topCohomology B m) :
    thomCupEquiv 1 E m x =
      cupRelRight (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E)) (subspaceSubcomplex _ (nonzeroSet _ E))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) m x)
        (thomClass 1 E) := rfl

omit [TopologicalSpace B] [CompactSpace B] [∀ b, NormedSpace ℝ (E b)]
  [FiberBundle (EuclideanSpace ℝ (Fin 1)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E] in
private lemma thomShiftPt_iff (x : ThomSpace (EuclideanSpace ℝ (Fin 1)) E) :
    x ∈ ({thomBasepoint (EuclideanSpace ℝ (Fin 1)) E} : Set _) ↔
      e x ∈ ({e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)} : Set _) := by
  simp only [Set.mem_singleton_iff]; exact e.injective.eq_iff.symm

/-- Shift isomorphism `H^m(B; 𝔽₂) ≃ₗ H^{m+1}(Y; 𝔽₂)` induced by `Th(E) ≃ₜ Y` for a line bundle `E → B`. -/
def thomLineShiftEquiv (m : ℕ) : topCohomology B m ≃ₗ[ZMod 2] topCohomology Y (m + 1) :=
  (thomSpaceIso E hnorm m).trans <|
    (topPairHomeomorphEquiv e (thomShiftPt_iff E e) (m + 1)).symm.trans
      (relToAbsPointEquiv Y (e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)) m)

/-- Zero-section inclusion `B → D(E) → Th(E) ≃ₜ Y`. -/
def thomLineZeroIncl : C(B, Y) :=
  ⟨fun b => e (thomMk (thomLineDiskZero E b)),
    e.continuous.comp (continuous_thomMk.comp (thomLineDiskZero E).continuous)⟩

private lemma thomLineShiftEquiv_disk_eq (m : ℕ) (x : topCohomology B m)
    (z : topRelCohomology Y {e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)} (m + 1)) :
    relToAbsPointEquiv Y (e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)) m z = thomLineShiftEquiv E hnorm e m x ↔
      thomQuotRelEquiv E hnorm (m + 1) (topPairHomeomorphEquiv e (thomShiftPt_iff E e) (m + 1) z) =
        diskSphereRelEquiv E hnorm (m + 1) (diskBundleRelEquiv E hnorm (m + 1) (thomCupEquiv 1 E m x)) := by
  let e1 := relToAbsPointEquiv Y (e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)) m
  let e2 := topPairHomeomorphEquiv e (thomShiftPt_iff E e) (m + 1)
  let eQ := thomQuotRelEquiv E hnorm (m + 1)
  have hback : eQ (e2 (e2.symm ((thomSpaceRelCohomologyEquiv E hnorm (m + 1)).symm (thomCupEquiv 1 E m x)))) =
      diskSphereRelEquiv E hnorm (m + 1) (diskBundleRelEquiv E hnorm (m + 1) (thomCupEquiv 1 E m x)) := by
    rw [e2.apply_symm_apply]; exact eQ.apply_symm_apply _
  exact ⟨fun h => by rw [e1.injective h]; exact hback,
    fun h => congrArg e1 (e2.injective (eQ.injective (h.trans hback.symm)))⟩

private lemma thomLineShiftEquiv_u_disk :
    thomQuotRelEquiv E hnorm 1
      (topPairHomeomorphEquiv e (thomShiftPt_iff E e) 1
        ((relToAbsPointEquiv Y (e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)) 0).symm
          (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B))))) =
    diskSphereRelEquiv E hnorm 1 (diskBundleRelEquiv E hnorm 1 (thomClass 1 E)) := by
  have h1 := (thomLineShiftEquiv_disk_eq E hnorm e 0 (cohomologyOne (topSSet B)) _).mp
    ((relToAbsPointEquiv Y (e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)) 0).apply_symm_apply _)
  have h2 : thomCupEquiv 1 E 0 (cohomologyOne (topSSet B)) = thomClass 1 E := by
    rw [thomCupEquiv_apply_one]; change cupRelRight _ _ (cohomologyOne _) _ = _; rw [cupRelRight_one]; rfl
  rwa [h2] at h1

private lemma relToAbs_topRelMap {X₁ X₂ : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {A₁ : Set X₁} {A₂ : Set X₂} (f : C(X₁, X₂)) (hf : Set.MapsTo f A₁ A₂) (n : ℕ)
    (x : topRelCohomology X₂ A₂ n) :
    relToAbs (topSSet X₁) (subspaceSubcomplex X₁ A₁) n (topRelCohomologyMap f hf n x) =
      Mod2CapProduct.cohomologyMap (topSSetMap f) n (relToAbs (topSSet X₂) (subspaceSubcomplex X₂ A₂) n x) :=
  relToAbs_natural (topSSetMap f) (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact hf (hσ ⟨t, rfl⟩)) n x

/-- Multiplicative shift identity: cupping with `u := thomLineShiftEquiv 0 1` equals
`thomLineShiftEquiv m ∘ thomLineZeroIncl^*`. -/
private lemma thomLineShiftEquiv_cup_eq (m : ℕ) (y : topCohomology Y m) :
    cup (topSSet Y) y (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B))) =
      thomLineShiftEquiv E hnorm e m (Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl E e)) m y) := by
  let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)
  let uRel := (relToAbsPointEquiv Y pInf 0).symm (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B)))
  let z := cupRelRight (topSSet Y) (subspaceSubcomplex Y {pInf}) y uRel
  have hz_abs : relToAbsPointEquiv Y pInf m z =
      cup (topSSet Y) y (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B))) := by
    rw [relToAbsPointEquiv_apply, relToAbs_cupRelRight]
    congr 1; exact (relToAbsPointEquiv Y pInf 0).apply_symm_apply _
  rw [← hz_abs, thomLineShiftEquiv_disk_eq]
  let qD : C(DiskBundle (EuclideanSpace ℝ (Fin 1)) E, Y) := ⟨fun d => e (thomMk d), e.continuous.comp continuous_thomMk⟩
  let pD : C(DiskBundle (EuclideanSpace ℝ (Fin 1)) E, B) := ⟨fun d => d.1.1, (FiberBundle.continuous_proj _ E).comp continuous_subtype_val⟩
  have hbound : ∀ sd : unitInterval × DiskBundle (EuclideanSpace ℝ (Fin 1)) E,
      ‖(Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2)).2‖ ≤ 1 := fun sd => by
    change ‖(1 - (sd.1 : ℝ)) • sd.2.1.2‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr sd.1.2.2)]
    nlinarith [sd.1.2.1, sd.1.2.2, sd.2.2, norm_nonneg sd.2.1.2]
  have hH : ContinuousMap.Homotopy qD ((thomLineZeroIncl E e).comp pD) :=
    { toFun := fun sd => e (thomMk ⟨Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) sd.2.1.1 ((1 - (sd.1 : ℝ)) • sd.2.1.2),
        hbound sd⟩)
      continuous_toFun := e.continuous.comp (continuous_thomMk.comp
        ((continuous_bundle_smul E (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
          (continuous_subtype_val.comp continuous_snd)).subtype_mk hbound))
      map_zero_left := fun ⟨⟨_, _⟩, _⟩ => congrArg (fun d => e (thomMk d))
        (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
      map_one_left := fun ⟨⟨b, v⟩, _⟩ => congrArg (fun d => e (thomMk d))
        (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
          change (1 - (1 : ℝ)) • v = (0 : E b); rw [sub_self, zero_smul])))) }
  have hqcup : thomQuotRelEquiv E hnorm (m + 1) (topPairHomeomorphEquiv e (thomShiftPt_iff E e) (m + 1) z) =
      cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap qD) m y)
        (diskSphereRelEquiv E hnorm 1 (diskBundleRelEquiv E hnorm 1 (thomClass 1 E))) := by
    rw [topPairHomeomorphEquiv_cupRelRight, thomQuotRelEquiv_apply]
    refine (topRelCohomologyMap_cupRelRight (f := ⟨thomMk, continuous_thomMk⟩)
      (hAB := fun p (hp : p ∈ diskSphereSet _ E) => thomMk_eq_basepoint_of_norm_eq_one p hp) _ _).trans ?_
    rw [← thomQuotRelEquiv_apply E hnorm, thomLineShiftEquiv_u_disk E hnorm e,
      topCohomologyMap_comp_eq_t (h := qD) (fun _ => rfl)]
  have hdcup : diskSphereRelEquiv E hnorm (m + 1) (diskBundleRelEquiv E hnorm (m + 1)
        (thomCupEquiv 1 E m (Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl E e)) m y))) =
      cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ((thomLineZeroIncl E e).comp pD)) m y)
        (diskSphereRelEquiv E hnorm 1 (diskBundleRelEquiv E hnorm 1 (thomClass 1 E))) := by
    rw [thomCupEquiv_apply_one, diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
    have h1 := topRelCohomologyMap_cupRelRight (f := ⟨Subtype.val, continuous_subtype_val⟩)
      (hAB := fun _ (hp : _ ∈ diskNonzeroSet _ E) => hp)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) m
        (Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl E e)) m y)) (thomClass 1 E)
    have h2 := topRelCohomologyMap_cupRelRight (f := ContinuousMap.id _)
      (hAB := fun p (hp : p ∈ diskSphereSet _ E) => by
        intro hv; change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at hv; rw [hv, norm_zero] at hp; exact zero_ne_one hp)
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) m
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj _ E⟩) m
          (Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl E e)) m y)))
      (diskBundleRelEquiv E hnorm 1 (thomClass 1 E))
    refine (congrArg (topRelCohomologyMap (ContinuousMap.id _) _ (m + 1)) h1).trans (h2.trans ?_)
    rw [topCohomologyMap_id_t (fun _ => rfl), ← diskSphereRelEquiv_apply E hnorm,
      topCohomologyMap_comp_eq_t (h := pD) (fun _ => rfl),
      topCohomologyMap_comp_eq_t (h := (thomLineZeroIncl E e).comp pD) (fun _ => rfl)]
  rw [hqcup, hdcup, topCohomologyMap_eq_of_homotopy hH m]

/-- Pulling back `thomLineShiftEquiv 0 1` along `thomLineZeroIncl` yields `w_1(E)`. -/
private lemma thomLineZeroIncl_pullback_u :
    Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl E e)) 1
      (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B))) = bundleSWClass 1 E 1 := by
  let pInf := e (thomBasepoint (EuclideanSpace ℝ (Fin 1)) E)
  let uRel := (relToAbsPointEquiv Y pInf 0).symm (thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B)))
  have habs := congrArg (relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin 1)) E))
    (subspaceSubcomplex _ (diskSphereSet _ E)) 1) (thomLineShiftEquiv_u_disk E hnorm e)
  have hlhs : relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin 1)) E))
      (subspaceSubcomplex _ (diskSphereSet _ E)) 1
      (thomQuotRelEquiv E hnorm 1 (topPairHomeomorphEquiv e (thomShiftPt_iff E e) 1 uRel)) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨thomMk, continuous_thomMk⟩) 1
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) 1 (relToAbs _ _ 1 uRel)) := by
    rw [thomQuotRelEquiv_apply]
    refine (relToAbs_natural (topSSetMap ⟨thomMk, continuous_thomMk⟩)
      (fun _ _ hσ => by rintro _ ⟨t, rfl⟩; exact thomMk_eq_basepoint_of_norm_eq_one _ (hσ ⟨t, rfl⟩)) 1 _).trans ?_
    congr 1
    exact relToAbs_topRelMap ⟨e, e.continuous⟩ (fun a ha => (thomShiftPt_iff E e a).mp ha) 1 uRel
  have hrhs : relToAbs (topSSet (DiskBundle (EuclideanSpace ℝ (Fin 1)) E))
      (subspaceSubcomplex _ (diskSphereSet _ E)) 1
      (diskSphereRelEquiv E hnorm 1 (diskBundleRelEquiv E hnorm 1 (thomClass 1 E))) =
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Subtype.val, continuous_subtype_val⟩) 1
        (relToAbs _ _ 1 (thomClass 1 E)) := by
    rw [diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
    refine (relToAbs_topRelMap (ContinuousMap.id _)
      (fun d hd => by
        change ‖d.1.2‖ = 1 at hd; intro hv; change d.1.2 = 0 at hv
        rw [hv, norm_zero] at hd; exact zero_ne_one hd) 1 _).trans ?_
    rw [topCohomologyMap_id_t (fun _ => rfl)]
    exact relToAbs_topRelMap ⟨Subtype.val, continuous_subtype_val⟩ (fun _ hd => hd) 1 (thomClass 1 E)
  rw [hlhs, hrhs] at habs
  have hpull := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap (thomLineDiskZero E)) 1) habs
  rw [topCohomologyMap_comp_eq_t (h := ⟨fun b => thomMk (thomLineDiskZero E b),
        continuous_thomMk.comp (thomLineDiskZero E).continuous⟩) (fun _ => rfl),
    topCohomologyMap_comp_eq_t (h := thomLineZeroIncl E e) (fun _ => rfl),
    topCohomologyMap_comp_eq_t (h := zeroSection _ E) (fun _ => rfl), ← bundleSWClass_top_eq_euler 1 E] at hpull
  have hu_eq : relToAbs (topSSet Y) (subspaceSubcomplex Y {pInf}) 1 uRel =
      thomLineShiftEquiv E hnorm e 0 (cohomologyOne (topSSet B)) :=
    (relToAbsPointEquiv Y pInf 0).apply_symm_apply _
  rwa [hu_eq] at hpull

end LineBundleShift

/-! ### 2. Cohomology Ring of `RealProjManifold N` -/

/-- Shift isomorphism `H^m(ℝℙ^N; 𝔽₂) ≃ₗ H^{m+1}(ℝℙ^{N+1}; 𝔽₂)` via `Th(γ₁ over ℝℙ^N) ≃ₜ ℝℙ^{N+1}`. -/
def rpShiftEquiv (N m : ℕ) :
    topCohomology (RealProjManifold N) m ≃ₗ[ZMod 2] topCohomology (RealProjManifold (N + 1)) (m + 1) :=
  thomLineShiftEquiv (TautLineFiber N) (continuous_tautLineFiber_norm N) (thomTautLineHomeomorphRealProj N) m

private def rpZeroHomeomorphPUnit : RealProjManifold 0 ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit; invFun _ := rpBasepoint 0
  left_inv p := by
    induction p using Quotient.inductionOn with
    | h x =>
      have hx : (x.1 0) ^ 2 = 1 := by
        have h := congrArg (· ^ 2) (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2 : ‖x.1‖ = 1)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa using h
      apply rpProj_eq_iff.mpr; rcases sq_eq_one_iff.mp hx with hx1 | hx1
      · left; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i; exact hx1.symm
      · right; apply Subtype.ext; apply PiLp.ext; intro i; fin_cases i
        change (smoothSphereBasepoint 0).1 0 = -x.1 0; simp [smoothSphereBasepoint, hx1]
  right_inv _ := rfl; continuous_toFun := continuous_const; continuous_invFun := continuous_const

/-- `H^0(ℝℙ^N; 𝔽₂) ≃ₗ 𝔽₂` for every `N : ℕ`. -/
def rpCohomologyZeroEquiv (N : ℕ) : topCohomology (RealProjManifold N) 0 ≃ₗ[ZMod 2] ZMod 2 :=
  match N with
  | 0 => (topCohomologyHomeomorphEquiv rpZeroHomeomorphPUnit 0).symm.trans punitCohomologyZeroEquiv
  | N + 1 =>
    haveI : Subsingleton (topRelCohomology (RealProjManifold (N + 1))
        {thomTautLineHomeomorphRealProj N (thomBasepoint _ (TautLineFiber N))} 0) :=
      (topPairHomeomorphEquiv (thomTautLineHomeomorphRealProj N)
        (thomShiftPt_iff (TautLineFiber N) (thomTautLineHomeomorphRealProj N)) 0).toEquiv.subsingleton_congr.mpr <|
        (thomSpaceRelCohomologyEquiv (TautLineFiber N) (continuous_tautLineFiber_norm N) 0).toEquiv.subsingleton_congr.mpr
          (thom_relCohomology_lt_subsingleton 1 (TautLineFiber N) Nat.zero_lt_one)
    cohomologyZeroEquivOfRelZero (RealProjManifold (N + 1))
      (thomTautLineHomeomorphRealProj N (thomBasepoint _ (TautLineFiber N)))

private lemma rpCohomologyZeroEquiv_one (N : ℕ) :
    rpCohomologyZeroEquiv N (cohomologyOne (topSSet (RealProjManifold N))) = 1 := by cases N <;> rfl

/-- `H^t(ℝℙ^N; 𝔽₂) = 0` for all `t > N`. -/
theorem rpCohomology_subsingleton_of_gt (N t : ℕ) (h : N < t) :
    Subsingleton (topCohomology (RealProjManifold N) t) := by
  induction N generalizing t with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (topCohomologyHomeomorphEquiv rpZeroHomeomorphPUnit (k + 1)).toEquiv.subsingleton_congr.mp (punit_cohomology_pos_subsingleton k)
  | succ N ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact (rpShiftEquiv N m).toEquiv.subsingleton_congr.mp (ih m (Nat.lt_of_succ_lt_succ h))

private def rpCohomologyRankOneEquiv (N t : ℕ) (h : t ≤ N) :
    topCohomology (RealProjManifold N) t ≃ₗ[ZMod 2] ZMod 2 :=
  match N, t with
  | N, 0 => rpCohomologyZeroEquiv N
  | 0, m + 1 => absurd h (Nat.not_succ_le_zero m)
  | N + 1, m + 1 => (rpShiftEquiv N m).symm.trans (rpCohomologyRankOneEquiv N m (Nat.le_of_succ_le_succ h))

private lemma rpGen_succ_eq_shift_one (N : ℕ) :
    rpGen (N + 1) = rpShiftEquiv N 0 (cohomologyOne (topSSet (RealProjManifold N))) := by
  let e := rpCohomologyRankOneEquiv (N + 1) 1 (Nat.succ_le_succ (Nat.zero_le N))
  apply e.injective; have hz : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have h1 : e (rpGen (N + 1)) ≠ 0 := fun h => rpGen_succ_ne_zero N (e.injective (h.trans (map_zero e).symm))
  have h2 : e (rpShiftEquiv N 0 (cohomologyOne (topSSet (RealProjManifold N)))) ≠ 0 := fun h => by
    have := congrArg (rpCohomologyZeroEquiv N) ((rpShiftEquiv N 0).injective ((e.injective (h.trans (map_zero e).symm)).trans (map_zero _).symm))
    rw [rpCohomologyZeroEquiv_one, map_zero] at this; exact one_ne_zero this
  rw [hz _ h1, hz _ h2]

private lemma rpZeroIncl_pullback_rpGenPow (N t : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (thomLineZeroIncl (TautLineFiber N) (thomTautLineHomeomorphRealProj N)))
      t (rpGenPow (N + 1) t) = rpGenPow N t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rpGenPow_succ, rpGenPow_succ, topCohomologyMap_cup_t, ih, rpGen_succ_eq_shift_one N]
    exact congrArg (cup (topSSet (RealProjManifold N)) (rpGenPow N t))
      (thomLineZeroIncl_pullback_u (TautLineFiber N) (continuous_tautLineFiber_norm N) (thomTautLineHomeomorphRealProj N))

lemma rpGenPow_succ_eq_shift (N t : ℕ) : rpGenPow (N + 1) (t + 1) = rpShiftEquiv N t (rpGenPow N t) := by
  rw [rpGenPow_succ, rpGen_succ_eq_shift_one N, rpShiftEquiv,
    thomLineShiftEquiv_cup_eq (TautLineFiber N) (continuous_tautLineFiber_norm N) (thomTautLineHomeomorphRealProj N),
    rpZeroIncl_pullback_rpGenPow]; rfl

/-- **Non-vanishing of cup powers:** `x_N^t ≠ 0` in `H^t(ℝℙ^N; 𝔽₂)` for every `t ≤ N`. -/
theorem rpGenPow_ne_zero (N t : ℕ) (h : t ≤ N) : rpGenPow N t ≠ 0 := by
  induction N generalizing t with
  | zero =>
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero h
    intro h0; have := congrArg (rpCohomologyZeroEquiv 0) h0
    rw [rpGenPow_zero, rpCohomologyZeroEquiv_one, map_zero] at this; exact one_ne_zero this
  | succ N ih =>
    cases t with
    | zero =>
      intro h0; have := congrArg (rpCohomologyZeroEquiv (N + 1)) h0
      rw [rpGenPow_zero, rpCohomologyZeroEquiv_one, map_zero] at this; exact one_ne_zero this
    | succ m =>
      rw [rpGenPow_succ_eq_shift]
      exact fun h0 => ih m (Nat.le_of_succ_le_succ h) ((rpShiftEquiv N m).injective (h0.trans (map_zero _).symm))

/-- Canonical `𝔽₂`-linear isomorphism `H^t(ℝℙ^N; 𝔽₂) ≃ₗ 𝔽₂` for `t ≤ N` sending `x_N^t ↦ 1`. -/
def rpCohomologyEquivZMod2 (N t : ℕ) (ht : t ≤ N) :
    topCohomology (RealProjManifold N) t ≃ₗ[ZMod 2] ZMod 2 := by
  let f : ZMod 2 →ₗ[ZMod 2] topCohomology (RealProjManifold N) t :=
    { toFun := fun c => c • rpGenPow N t, map_add' := fun a b => add_smul a b _, map_smul' := fun r a => smul_assoc r a _ }
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  refine (LinearEquiv.ofBijective f ⟨fun a b hab => ?_, fun y => ?_⟩).symm
  · rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
    · rfl
    · exact absurd (by simpa [f] using hab.symm) (rpGenPow_ne_zero N t ht)
    · exact absurd (by simpa [f] using hab) (rpGenPow_ne_zero N t ht)
    · rfl
  · let e := rpCohomologyRankOneEquiv N t ht
    have he1 : e (rpGenPow N t) = 1 :=
      (hz (e (rpGenPow N t))).resolve_left fun h0 => rpGenPow_ne_zero N t ht (e.injective (h0.trans (map_zero e).symm))
    exact ⟨e y, e.injective (by change e (e y • rpGenPow N t) = e y; rw [map_smul, he1, smul_eq_mul, mul_one])⟩

@[simp] lemma rpCohomologyEquivZMod2_symm_apply (N t : ℕ) (ht : t ≤ N) (c : ZMod 2) :
    (rpCohomologyEquivZMod2 N t ht).symm c = c • rpGenPow N t := rfl

@[simp] lemma rpCohomologyEquivZMod2_genPow (N t : ℕ) (ht : t ≤ N) :
    rpCohomologyEquivZMod2 N t ht (rpGenPow N t) = 1 := by
  apply (rpCohomologyEquivZMod2 N t ht).symm.injective
  rw [LinearEquiv.symm_apply_apply, rpCohomologyEquivZMod2_symm_apply, one_smul]

/-! ### 3. Steenrod Square Action on `H^*(ℝℙ^N; 𝔽₂)` -/

/-- `Sq¹ x_N = x_N²`. -/
theorem rpGen_sq1 (N : ℕ) :
    ssetSq (topSSet (RealProjManifold N)) 1 1 (rpGen N) = cup (topSSet (RealProjManifold N)) (rpGen N) (rpGen N) :=
  ssetSq_self_eq_cup (topSSet (RealProjManifold N)) 1 (rpGen N)

private lemma cup_rpGenPow_rpGen_sq (N t : ℕ) :
    Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) (Nat.add_assoc t 1 1).symm
      (cup (topSSet (RealProjManifold N)) (rpGenPow N t)
        (cup (topSSet (RealProjManifold N)) (rpGen N) (rpGen N))) = rpGenPow N (t + 2) := by
  rw [← cup_assoc]
  have hc : ∀ {a b : ℕ} (h : a = b) (z : topCohomology (RealProjManifold N) a),
      Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h.symm
        (Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h z) = z := by rintro _ _ rfl _; rfl
  rw [hc]; rfl

/-- `Sq¹ (x_N^t) = t · x_N^{t + 1}` in `H^{t + 1}(ℝℙ^N; 𝔽₂)`. -/
theorem rpGenPow_sq1 (N t : ℕ) :
    ssetSq (topSSet (RealProjManifold N)) t 1 (rpGenPow N t) = (t : ZMod 2) • rpGenPow N (t + 1) := by
  induction t with
  | zero => rw [rpGenPow_zero, ssetSq_of_gt _ Nat.zero_lt_one, Nat.cast_zero, zero_smul]
  | succ t ih =>
    rw [rpGenPow_succ, ssetSq_cup_cartan, Fin.sum_univ_two]
    change Mod2CapProduct.cohomologyCast _ (by omega : (t + 0) + (1 + 1) = (t + 1) + 1)
        (cup _ (ssetSq _ t 0 (rpGenPow N t)) (ssetSq _ 1 1 (rpGen N))) +
      Mod2CapProduct.cohomologyCast _ (by omega : (t + 1) + (1 + 0) = (t + 1) + 1)
        (cup _ (ssetSq _ t 1 (rpGenPow N t)) (ssetSq _ 1 0 (rpGen N))) = _
    rw [ssetSq_zero, ssetSq_zero, rpGen_sq1, ih, cup_rpGenPow_rpGen_sq N t,
      show Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) (by omega : (t + 1) + (1 + 0) = (t + 1) + 1)
        (cup _ ((t : ZMod 2) • rpGenPow N (t + 1)) (rpGen N)) = (t : ZMod 2) • rpGenPow N (t + 2) from by
        simp only [LinearMap.smul_apply, map_smul]; rfl,
      show rpGenPow N (t + 2) + (t : ZMod 2) • rpGenPow N (t + 2) = (1 + (t : ZMod 2)) • rpGenPow N (t + 2) from by
        rw [add_smul, one_smul], Nat.cast_add, Nat.cast_one, add_comm (1 : ZMod 2)]

/-- `Sq² (x_N^t) = C(t, 2) · x_N^{t + 2}` in `H^{t + 2}(ℝℙ^N; 𝔽₂)`. -/
theorem rpGenPow_sq2 (N t : ℕ) :
    ssetSq (topSSet (RealProjManifold N)) t 2 (rpGenPow N t) = (Nat.choose t 2 : ZMod 2) • rpGenPow N (t + 2) := by
  induction t with
  | zero => rw [rpGenPow_zero, ssetSq_of_gt _ (by omega : 0 < 2), Nat.choose_zero_succ, Nat.cast_zero, zero_smul]
  | succ t ih =>
    rw [rpGenPow_succ, ssetSq_cup_cartan, Fin.sum_univ_three]
    change Mod2CapProduct.cohomologyCast _ (by omega : (t + 0) + (1 + 2) = (t + 1) + 2)
        (cup _ (ssetSq _ t 0 (rpGenPow N t)) (ssetSq _ 1 2 (rpGen N))) +
      Mod2CapProduct.cohomologyCast _ (by omega : (t + 1) + (1 + 1) = (t + 1) + 2)
        (cup _ (ssetSq _ t 1 (rpGenPow N t)) (ssetSq _ 1 1 (rpGen N))) +
      Mod2CapProduct.cohomologyCast _ (by omega : (t + 2) + (1 + 0) = (t + 1) + 2)
        (cup _ (ssetSq _ t 2 (rpGenPow N t)) (ssetSq _ 1 0 (rpGen N))) = _
    rw [ssetSq_of_gt _ (by omega : 1 < 2), map_zero, map_zero, zero_add, ssetSq_zero, rpGen_sq1,
      rpGenPow_sq1 N t, ih,
      show Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) (by omega : (t + 1) + (1 + 1) = (t + 1) + 2)
        (cup _ ((t : ZMod 2) • rpGenPow N (t + 1)) (cup _ (rpGen N) (rpGen N))) = (t : ZMod 2) • rpGenPow N (t + 3) from by
        simp only [LinearMap.smul_apply, map_smul]; congr 1; exact cup_rpGenPow_rpGen_sq N (t + 1),
      show Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) (by omega : (t + 2) + (1 + 0) = (t + 1) + 2)
        (cup _ ((Nat.choose t 2 : ZMod 2) • rpGenPow N (t + 2)) (rpGen N)) = (Nat.choose t 2 : ZMod 2) • rpGenPow N (t + 3) from by
        simp only [LinearMap.smul_apply, map_smul]; rfl,
      ← add_smul, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]

/-! ### 4. Sanity Checks -/

/-- Non-vacuous sanity check: on `ℝℙ⁴`, `x⁴ ≠ 0`, `H⁵(ℝℙ⁴; 𝔽₂) = 0`, `Sq¹ x = x²`,
`Sq²(x²) = x⁴`, and `Sq²(x) = 0`. -/
theorem realProjCohomology_rp4_sanity :
    rpGenPow 4 4 ≠ 0 ∧
    Subsingleton (topCohomology (RealProjManifold 4) 5) ∧
    ssetSq (topSSet (RealProjManifold 4)) 1 1 (rpGen 4) = rpGenPow 4 2 ∧
    ssetSq (topSSet (RealProjManifold 4)) 2 2 (rpGenPow 4 2) = rpGenPow 4 4 ∧
    ssetSq (topSSet (RealProjManifold 4)) 1 2 (rpGen 4) = 0 :=
  ⟨rpGenPow_ne_zero 4 4 le_rfl, rpCohomology_subsingleton_of_gt 4 5 (by omega),
   by rw [rpGen_sq1, rpGenPow_succ, rpGenPow_one], by rw [rpGenPow_sq2]; simp,
   ssetSq_of_gt _ (by omega : 1 < 2) _⟩

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
