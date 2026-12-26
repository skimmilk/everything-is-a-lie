/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.DoldTautBundle
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomology
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ComplexProjCohomology

/-!
# Bundle Pullbacks and Disk-Bundle Collapse Map for Dold Manifolds

Establishes the pullback Stiefel–Whitney class identities for the tautological rank-2 bundle
`DoldTautFiber m n → DoldManifold m n` and constructs the disk-bundle collapse map
`doldDiskMap : D(DoldTautFiber m n) → DoldManifold m (n + 1)`:

1. `doldZeroIncl_pullback_w1_w2`: along `j : ℝℙ^m → P(m, n)`, `j^* w_1 = rpGen m` and `j^* w_2 = 0`.
2. `doldStepIncl_pullback_w`: along `z_0 : P(m, n) → P(m, n + 1)`, `z_0^* w_k = w_k`.
3. `doldFiberIncl_pullback_w2`: along `i_fiber : ℂℙ^n → P(m, n)`, `i_fiber^* w_2 = cpGen n`.
4. `doldBaseSet`, `doldNorm0`, `diskBundleDold_compact_t2`, `doldDiskMap`, `doldDiskMap_apply_eq`,
   `doldDiskMap_norm0`, `doldDiskMap_mapsTo_sphere`, and `doldDiskMap_zeroSection`.
-/

noncomputable section

open Metric Set Function Topology FiberBundle CategoryTheory Opposite Simplicial
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.Dold

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Bundle Pullbacks of `DoldTautFiber m n` -/

section BundlePullbacks

private lemma trivialBundle_sw_pos (B : Type) [TopologicalSpace B] [CompactSpace B]
    (k : ℕ) (hk : 0 < k) : bundleSWClass 1 (Bundle.Trivial B (EuclideanSpace ℝ (Fin 1))) k = 0 := by
  let c : C(B, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial B (EuclideanSpace ℝ (Fin 1))),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨fun p => Bundle.TotalSpace.mk' _ PUnit.unit p.2, continuous_iff_continuousAt.mpr fun _ =>
      (FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1))
        (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) _).mpr
        ⟨continuousAt_const, ((FiberBundle.continuousAt_totalSpace (F := EuclideanSpace ℝ (Fin 1))
          (E := Bundle.Trivial B (EuclideanSpace ℝ (Fin 1))) id).mp continuousAt_id).2⟩⟩
  have hpull := bundleSWClassGen_pullback (eucEquivFin 1) (eucEquivFin_nonzero 1)
    (eucEquivFin 1) (eucEquivFin_nonzero 1) c φ (fun _ => rfl)
    (fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩) k
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  change bundleSWClass 1 _ (j + 1) = Mod2CapProduct.cohomologyMap (topSSetMap c) (j + 1)
    (bundleSWClass 1 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) (j + 1)) at hpull
  rw [hpull, @Subsingleton.elim _ (punit_cohomology_pos_subsingleton j) (bundleSWClass 1 _ (j + 1)) 0, map_zero]

private lemma bundleSWClass_whitney_two {B : Type} [TopologicalSpace B] [CompactSpace B]
    (E₁ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E₁)]
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℝ (E₁ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E₁]
    (E₂ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) E₂)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin 1)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 1)) E₂]
    (E₃ : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E₃)]
    [∀ b, TopologicalSpace (E₃ b)] [∀ b, AddCommGroup (E₃ b)] [∀ b, Module ℝ (E₃ b)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₃] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₃]
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E₃,
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (fun b => E₁ b × E₂ b)))
    (hproj : ∀ p, (φ p).1 = p.1)
    (hfib : ∀ b : B, ∃ e : E₃ b ≃ₜ E₁ b × E₂ b,
      (∀ v, φ (Bundle.TotalSpace.mk' _ b v) = Bundle.TotalSpace.mk' _ b (e v)) ∧ (∀ v, v ≠ 0 ↔ e v ≠ 0))
    (n : ℕ) :
    bundleSWClass 2 E₃ n =
      ∑ i : Fin (n + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (n - i.val) = n)
        (cup (topSSet B) (bundleSWClass 1 E₁ i.val) (bundleSWClass 1 E₂ (n - i.val))) :=
  bundleSWClass_whitney_product (r₁ := 1) (r₂ := 1) E₁ E₂ E₃ φ hproj hfib n

/-- Pullback of `DoldTautFiber m n` along `doldZeroIncl m n : ℝℙ^m → P(m, n)`. -/
abbrev DoldZeroPullback (m n : ℕ) : RealProjManifold m → Type :=
  Bundle.Pullback (doldZeroIncl m n) (DoldTautFiber m n)

instance (m n : ℕ) (p : DoldManifold m n) : Nonempty (DoldTautFiber m n p) := ⟨0⟩
instance (m n : ℕ) (p : RealProjManifold m) : NormedAddCommGroup (DoldZeroPullback m n p) :=
  inferInstanceAs (NormedAddCommGroup (DoldTautFiber m n (doldZeroIncl m n p)))
instance (m n : ℕ) (p : RealProjManifold m) : NormedSpace ℝ (DoldZeroPullback m n p) :=
  inferInstanceAs (NormedSpace ℝ (DoldTautFiber m n (doldZeroIncl m n p)))

/-- Pullback of `w_1(DoldTautFiber m n)` and `w_2(DoldTautFiber m n)` along `j : ℝℙ^m → P(m, n)`:
`j^* w_1 = rpGen m` and `j^* w_2 = 0`. -/
theorem doldZeroIncl_pullback_w1_w2 (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) 1 (bundleSWClass 2 (DoldTautFiber m n) 1) =
      rpGen m ∧
    Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) 2 (bundleSWClass 2 (DoldTautFiber m n) 2) =
      0 := by
  let F₁ := EuclideanSpace ℝ (Fin 1)
  let F₂ := EuclideanSpace ℝ (Fin 2)
  let E₁ : RealProjManifold m → Type := Bundle.Trivial (RealProjManifold m) F₁
  let E₂ : RealProjManifold m → Type := TautLineFiber m
  have : ∀ p, FiniteDimensional ℝ (DoldZeroPullback m n p) := fun p =>
    inferInstanceAs (FiniteDimensional ℝ ↥(DoldTautSubmodule m n (doldZeroIncl m n p)))
  have : ∀ p, FiniteDimensional ℝ (E₂ p) := fun p =>
    inferInstanceAs (FiniteDimensional ℝ ↥(TautSubmodule (realProjHomeomorphGrassmannian m p)))
  have hpull_pb : ∀ k, bundleSWClass 2 (DoldZeroPullback m n) k =
      Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) k (bundleSWClass 2 (DoldTautFiber m n) k) :=
    fun k => bundleSWClassGen_pullback (eucEquivFin 2) (eucEquivFin_nonzero 2)
      (eucEquivFin 2) (eucEquivFin_nonzero 2) (doldZeroIncl m n)
      ⟨Bundle.Pullback.lift (doldZeroIncl m n), Pullback.continuous_lift F₂ (DoldTautFiber m n) (doldZeroIncl m n)⟩
      (fun _ => rfl) (fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩) k
  have hmem_taut : ∀ (p : RealProjManifold m) (w : DoldZeroPullback m n p),
      (WithLp.toLp 2 fun a : Fin (m + 1) => (w : DoldTautFiber m n (doldZeroIncl m n p)).1 (Sum.inr (a, 0))) ∈
        TautSubmodule (realProjHomeomorphGrassmannian m p) := fun p w => by
    obtain ⟨x, rfl⟩ : ∃ x, rpProj m x = p := Quotient.mk_surjective p
    obtain ⟨u, hu, huw⟩ := (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).2
    obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n (complexSphereBasepoint n) u).mp hu
    have hvec : (WithLp.toLp 2 fun a : Fin (m + 1) =>
        (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).1 (Sum.inr (a, 0))) = c.im • x.1 := by
      apply PiLp.ext; intro a
      rw [← huw]; change x.1 a * (u 0).im = c.im * x.1 a
      rw [hc]; simp [complexSphereBasepoint]; ring
    rw [hvec]; ext a; simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul]
    have hx : ∑ b : Fin (m + 1), x.1 b * x.1 b = 1 := by
      have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs, sq_abs, _root_.sq] using h
    calc ∑ b, (x.1 a * x.1 b) * (c.im * x.1 b)
        = c.im * x.1 a * ∑ b, x.1 b * x.1 b := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = c.im * x.1 a := by rw [hx, mul_one]
  let φ : C(Bundle.TotalSpace F₂ (DoldZeroPullback m n),
      Bundle.TotalSpace (F₁ × F₁) (fun p => E₁ p × E₂ p)) :=
    ⟨fun p => Bundle.TotalSpace.mk' (F₁ × F₁) (E := fun q => E₁ q × E₂ q) p.1
        (WithLp.toLp 2 (fun _ : Fin 1 => (p.2 : DoldTautFiber m n (doldZeroIncl m n p.1)).1 (Sum.inl 0)),
         ⟨WithLp.toLp 2 fun a => (p.2 : DoldTautFiber m n (doldZeroIncl m n p.1)).1 (Sum.inr (a, 0)), hmem_taut p.1 p.2⟩), by
      have hlift : Continuous (fun p : Bundle.TotalSpace F₂ (DoldZeroPullback m n) =>
          (p.2 : DoldTautFiber m n (doldZeroIncl m n p.1)).1) :=
        continuous_snd.comp ((isInducing_doldTautEmbed m n).continuous.comp
          (Pullback.continuous_lift F₂ (DoldTautFiber m n) (doldZeroIncl m n)))
      rw [(FiberBundle.Prod.isInducing_diag F₁ E₁ F₁ E₂).continuous_iff]
      refine Continuous.prodMk ?_ ?_
      · exact continuous_iff_continuousAt.mpr fun p =>
          (FiberBundle.continuousAt_totalSpace (F := F₁) (E := E₁) _).mpr
            ⟨(FiberBundle.continuous_proj F₂ (DoldZeroPullback m n)).continuousAt,
              ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ : Fin 1 =>
                (EuclideanSpace.proj (Sum.inl (0 : Fin (n + 1)))).continuous.comp hlift)).continuousAt⟩
      · rw [(inducing_pullbackTotalSpaceEmbedding F₁ (TautFiber 1 (m + 1)) (realProjHomeomorphGrassmannian m)).continuous_iff]
        refine (FiberBundle.continuous_proj F₂ (DoldZeroPullback m n)).prodMk ?_
        rw [(isInducing_tautEmbed 1 (m + 1)).continuous_iff]
        exact ((realProjHomeomorphGrassmannian m).continuous.comp
            (FiberBundle.continuous_proj F₂ (DoldZeroPullback m n))).prodMk
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp (continuous_pi fun a =>
            (EuclideanSpace.proj (Sum.inr (a, (0 : Fin (n + 1))))).continuous.comp hlift))⟩
  have hfib : ∀ p : RealProjManifold m, ∃ e : DoldZeroPullback m n p ≃ₜ E₁ p × E₂ p,
      (∀ v, φ (Bundle.TotalSpace.mk' F₂ p v) = Bundle.TotalSpace.mk' (F₁ × F₁) (E := fun q => E₁ q × E₂ q) p (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0) := fun p => by
    let f : DoldZeroPullback m n p →ₗ[ℝ] E₁ p × E₂ p :=
      { toFun := fun w => (WithLp.toLp 2 (fun _ : Fin 1 => (w : DoldTautFiber m n (doldZeroIncl m n p)).1 (Sum.inl 0)),
          ⟨WithLp.toLp 2 fun a => (w : DoldTautFiber m n (doldZeroIncl m n p)).1 (Sum.inr (a, 0)), hmem_taut p w⟩)
        map_add' := fun _ _ => Prod.ext (PiLp.ext fun k => by fin_cases k; rfl) (Subtype.ext (PiLp.ext fun _ => rfl))
        map_smul' := fun _ _ => Prod.ext (PiLp.ext fun k => by fin_cases k; rfl) (Subtype.ext (PiLp.ext fun _ => rfl)) }
    have hnz : ∀ w : DoldZeroPullback m n p, w ≠ 0 ↔ f w ≠ 0 := fun w => by
      obtain ⟨x, rfl⟩ : ∃ x, rpProj m x = p := Quotient.mk_surjective p
      obtain ⟨u, hu, huw⟩ := (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).2
      obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n (complexSphereBasepoint n) u).mp hu
      have hw_eq : ∀ (b : Fin (n + 1)), u b = if b = 0 then c else 0 := fun b => by
        rw [hc]; by_cases hb : b = 0 <;> simp [hb, complexSphereBasepoint]
      constructor
      · intro h h0
        apply h; apply Subtype.ext
        have hre : c.re = 0 := by
          have h1 : (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).1 (Sum.inl 0) = 0 :=
            congrArg (fun z : E₁ (rpProj m x) × E₂ (rpProj m x) => z.1 0) h0
          rw [← huw] at h1; change (u 0).re = 0 at h1; rw [hw_eq 0] at h1; simpa using h1
        have him : c.im = 0 := by
          have h2 : c.im • x.1 = 0 := by
            apply PiLp.ext; intro a
            have ha : (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).1 (Sum.inr (a, 0)) = 0 :=
              congrArg (fun z : E₁ (rpProj m x) × E₂ (rpProj m x) => z.2.1 a) h0
            rw [← huw] at ha; change x.1 a * (u 0).im = 0 at ha
            rw [hw_eq 0] at ha; simp only [↓reduceIte] at ha; change c.im * x.1 a = 0; linarith
          exact (smul_eq_zero.mp h2).resolve_right (ne_zero_of_mem_unit_sphere x)
        have hc0 : c = 0 := Complex.ext hre him
        change (w : DoldTautFiber m n (doldZeroIncl m n (rpProj m x))).1 = 0
        rw [← huw, hc, hc0, zero_smul, map_zero]
      · intro h h0; exact h (by rw [h0, map_zero])
    have hinj : Injective f := LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun w hw => by
      by_contra h; exact (hnz w).mp h hw)
    have hsurj : Surjective f := by
      rintro ⟨t, v⟩
      obtain ⟨x, rfl⟩ : ∃ x, rpProj m x = p := Quotient.mk_surjective p
      have hv : ∃ s : ℝ, v.1 = s • x.1 := by
        refine ⟨∑ b : Fin (m + 1), x.1 b * v.1 b, PiLp.ext fun a => ?_⟩
        have hvP := congrFun v.2 a; simp only [Matrix.mulVec, dotProduct] at hvP
        rw [← hvP, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_; change (x.1 a * x.1 b) * v.1 b = _; ring
      obtain ⟨s, hs⟩ := hv
      let c : ℂ := ⟨t 0, s⟩
      refine ⟨⟨doldTautVecLin m n x (c • (complexSphereBasepoint n).1),
        ⟨c • (complexSphereBasepoint n).1, smul_mem_tautComplexSubmodule n _ c, rfl⟩⟩, Prod.ext ?_ (Subtype.ext ?_)⟩
      · apply PiLp.ext; intro k; fin_cases k; simp [f, doldTautVecLin, complexSphereBasepoint, c]
      · apply PiLp.ext; intro a; rw [hs]
        change x.1 a * (c * (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)) 0).im = s * x.1 a
        simp [c]; ring
    let eLin : DoldZeroPullback m n p ≃ₗ[ℝ] E₁ p × E₂ p := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    exact ⟨eLin.toContinuousLinearEquiv.toHomeomorph, fun _ => rfl, hnz⟩
  have hwhit : ∀ k, Mod2CapProduct.cohomologyMap (topSSetMap (doldZeroIncl m n)) k (bundleSWClass 2 (DoldTautFiber m n) k) =
      ∑ i : Fin (k + 1), topCohomologyCast (by have := i.isLt; omega : i.val + (k - i.val) = k)
        (cup (topSSet (RealProjManifold m)) (bundleSWClass 1 E₁ i.val) (bundleSWClass 1 E₂ (k - i.val))) :=
    fun k => (hpull_pb k).symm.trans (bundleSWClass_whitney_two E₁ E₂ (DoldZeroPullback m n) φ (fun _ => rfl) hfib k)
  refine ⟨?_, ?_⟩
  · rw [hwhit 1, Fin.sum_univ_two]
    change topCohomologyCast _ (cup _ (bundleSWClass 1 E₁ 0) (bundleSWClass 1 E₂ 1)) +
      topCohomologyCast _ (cup _ (bundleSWClass 1 E₁ 1) (bundleSWClass 1 E₂ 0)) = rpGen m
    rw [bundleSWClass_zero, trivialBundle_sw_pos _ 1 Nat.zero_lt_one,
      show cup (topSSet (RealProjManifold m)) 0 (bundleSWClass 1 E₂ 0) = 0 by simp, map_zero, add_zero]
    exact cup_one_left _ (rpGen m)
  · rw [hwhit 2, Fin.sum_univ_three]
    change topCohomologyCast _ (cup _ (bundleSWClass 1 E₁ 0) (bundleSWClass 1 E₂ 2)) +
      topCohomologyCast _ (cup _ (bundleSWClass 1 E₁ 1) (bundleSWClass 1 E₂ 1)) +
      topCohomologyCast _ (cup _ (bundleSWClass 1 E₁ 2) (bundleSWClass 1 E₂ 0)) = 0
    rw [bundleSWClass_of_gt 1 E₂ (by omega : 1 < 2), trivialBundle_sw_pos _ 1 Nat.zero_lt_one,
      trivialBundle_sw_pos _ 2 (by omega : 0 < 2)]
    simp

/-- Pullback of `w_k(DoldTautFiber m (n + 1))` along `z_0 : P(m, n) → P(m, n + 1)` equals
`w_k(DoldTautFiber m n)`. -/
theorem doldStepIncl_pullback_w (m n k : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldStepIncl m n)) k
      (bundleSWClass 2 (DoldTautFiber m (n + 1)) k) =
    bundleSWClass 2 (DoldTautFiber m n) k := by
  let padFn : DoldAmbient m n → DoldAmbient m (n + 1) := fun w =>
    WithLp.toLp 2 fun idx => match idx with
      | Sum.inl b => Fin.cases (0 : ℝ) (fun j => w (Sum.inl j)) b
      | Sum.inr (a, b) => Fin.cases (0 : ℝ) (fun j => w (Sum.inr (a, j))) b
  let pad : DoldAmbient m n →ₗᵢ[ℝ] DoldAmbient m (n + 1) :=
    { toFun := padFn
      map_add' := fun _ _ => by
        apply PiLp.ext; rintro (b | ⟨a, b⟩)
        · refine Fin.cases (by simp [padFn]) (fun _ => rfl) b
        · refine Fin.cases (by simp [padFn]) (fun _ => rfl) b
      map_smul' := fun _ _ => by
        apply PiLp.ext; rintro (b | ⟨a, b⟩)
        · refine Fin.cases (by simp [padFn]) (fun _ => rfl) b
        · refine Fin.cases (by simp [padFn]) (fun _ => rfl) b
      norm_map' := fun w => by
        change ‖padFn w‖ = ‖w‖
        have hsq : ‖padFn w‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
            Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
          simp only [padFn, Fin.cases_zero, Fin.cases_succ, norm_zero, zero_pow two_ne_zero, zero_add]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fin.sum_univ_succ]; simp
        nlinarith [norm_nonneg w, norm_nonneg (padFn w)] }
  have hpad_vec : ∀ (x : SmoothSphere m) (v : EuclideanSpace ℂ (Fin (n + 1))),
      pad (doldTautVecLin m n x v) = doldTautVecLin m (n + 1) x (complexZeroCons v) := fun x v => by
    apply PiLp.ext; rintro (b | ⟨a, b⟩)
    · refine Fin.cases (by simp [pad, padFn, doldTautVecLin, complexZeroCons]) (fun _ => rfl) b
    · refine Fin.cases (by simp [pad, padFn, doldTautVecLin, complexZeroCons]) (fun _ => rfl) b
  have hmem : ∀ (p : DoldManifold m n) (w : DoldTautFiber m n p),
      pad w.1 ∈ DoldTautSubmodule m (n + 1) (doldStepIncl m n p) := fun p w => by
    obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
    obtain ⟨v, hv, hvw⟩ := w.2
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
    obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v).mp hv
    refine ⟨complexZeroCons v, ?_, ?_⟩
    · have hcz : complexZeroCons v = c • complexZeroCons z.1 := by
        apply PiLp.ext; intro b; refine Fin.cases (by simp [complexZeroCons]) (fun j => ?_) b
        rw [hc]; rfl
      rw [hcz]; exact smul_mem_tautComplexSubmodule (n + 1) _ c
    · rw [← hvw]; exact (hpad_vec x v).symm
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m (n + 1))) :=
    ⟨fun p => Bundle.TotalSpace.mk (doldStepIncl m n p.1) ⟨pad p.2.1, hmem p.1 p.2⟩, by
      rw [(isInducing_doldTautEmbed m (n + 1)).continuous_iff]
      exact ((doldStepIncl m n).continuous.comp (continuous_fst.comp (isInducing_doldTautEmbed m n).continuous)).prodMk
        (pad.continuous.comp (continuous_snd.comp (isInducing_doldTautEmbed m n).continuous))⟩
  have hfib : ∀ p, ∃ e : DoldTautFiber m n p ≃ₜ DoldTautFiber m (n + 1) (doldStepIncl m n p),
      (∀ v, φ (Bundle.TotalSpace.mk' _ p v) = Bundle.TotalSpace.mk' _ (doldStepIncl m n p) (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0) := fun p => by
    have : FiniteDimensional ℝ (DoldTautFiber m n p) := inferInstanceAs (FiniteDimensional ℝ ↥(DoldTautSubmodule m n p))
    have : FiniteDimensional ℝ (DoldTautFiber m (n + 1) (doldStepIncl m n p)) :=
      inferInstanceAs (FiniteDimensional ℝ ↥(DoldTautSubmodule m (n + 1) (doldStepIncl m n p)))
    let f : DoldTautFiber m n p →ₗ[ℝ] DoldTautFiber m (n + 1) (doldStepIncl m n p) :=
      { toFun := fun w => ⟨pad w.1, hmem p w⟩, map_add' := fun _ _ => Subtype.ext (map_add pad _ _),
        map_smul' := fun _ _ => Subtype.ext (map_smul pad _ _) }
    have hnz : ∀ w, w ≠ 0 ↔ f w ≠ 0 := fun w =>
      ⟨fun h h0 => h (Subtype.ext (pad.injective ((congrArg Subtype.val h0).trans (map_zero pad).symm))), fun h h0 => h (by rw [h0, map_zero])⟩
    have hsurj : Surjective f := by
      rintro ⟨w, hw⟩; obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
      obtain ⟨u, hu, huw⟩ := hw; obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
      obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff (n + 1) _ u).mp hu
      refine ⟨⟨doldTautVecLin m n x (c • z.1), ⟨c • z.1, smul_mem_tautComplexSubmodule n z c, rfl⟩⟩, Subtype.ext ?_⟩
      change pad (doldTautVecLin m n x (c • z.1)) = w; rw [hpad_vec, ← (huw : doldTautVecLin m (n + 1) x u = w)]
      exact congrArg (doldTautVecLin m (n + 1) x) (by rw [hc]; exact PiLp.ext fun b => Fin.cases (by simp [complexZeroCons]) (fun _ => rfl) b)
    exact ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun w hw => by
      by_contra h; exact (hnz w).mp h hw), hsurj⟩).toContinuousLinearEquiv.toHomeomorph, fun _ => rfl, hnz⟩
  exact (bundleSWClassGen_pullback (eucEquivFin 2) (eucEquivFin_nonzero 2)
    (eucEquivFin 2) (eucEquivFin_nonzero 2) (doldStepIncl m n) φ (fun _ => rfl) hfib k).symm

/-- Pullback of `w_2(DoldTautFiber m n)` along the fiber inclusion `i_fiber : ℂℙ^n → P(m, n)`
equals `cpGen n`. -/
theorem doldFiberIncl_pullback_w2 (m n : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap (doldFiberIncl m n)) 2
      (bundleSWClass 2 (DoldTautFiber m n) 2) = cpGen n := by
  let x₀ := smoothSphereBasepoint m
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) :=
    ⟨fun p => Bundle.TotalSpace.mk (doldFiberIncl m n p.1) ⟨doldTautVecLin m n x₀ p.2.1, ⟨p.2.1, p.2.2, rfl⟩⟩, by
      rw [(isInducing_doldTautEmbed m n).continuous_iff]
      exact ((doldFiberIncl m n).continuous.comp (continuous_fst.comp (isInducing_cpTautEmbed n).continuous)).prodMk
        ((doldTautVecLin m n x₀).continuous.comp (continuous_snd.comp (isInducing_cpTautEmbed n).continuous))⟩
  have hfib : ∀ q, ∃ e : TautComplexLineFiber n q ≃ₜ DoldTautFiber m n (doldFiberIncl m n q),
      (∀ v, φ (Bundle.TotalSpace.mk' _ q v) = Bundle.TotalSpace.mk' _ (doldFiberIncl m n q) (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0) := fun q => by
    have : FiniteDimensional ℝ (TautComplexLineFiber n q) := inferInstanceAs (FiniteDimensional ℝ ↥(TautComplexSubmodule n q))
    have : FiniteDimensional ℝ (DoldTautFiber m n (doldFiberIncl m n q)) :=
      inferInstanceAs (FiniteDimensional ℝ ↥(DoldTautSubmodule m n (doldFiberIncl m n q)))
    let f : TautComplexLineFiber n q →ₗ[ℝ] DoldTautFiber m n (doldFiberIncl m n q) :=
      { toFun := fun v => ⟨doldTautVecLin m n x₀ v.1, ⟨v.1, v.2, rfl⟩⟩,
        map_add' := fun _ _ => Subtype.ext (map_add (doldTautVecLin m n x₀) _ _),
        map_smul' := fun _ _ => Subtype.ext (map_smul (doldTautVecLin m n x₀) _ _) }
    have hnz : ∀ v, v ≠ 0 ↔ f v ≠ 0 := fun v =>
      ⟨fun h h0 => h (Subtype.ext ((doldTautVecLin m n x₀).injective ((congrArg Subtype.val h0).trans (map_zero _).symm))),
        fun h h0 => h (by rw [h0, map_zero])⟩
    exact ⟨(LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun v hv => by
      by_contra h; exact (hnz v).mp h hv), fun ⟨_, u, hu, huw⟩ => ⟨⟨u, hu⟩, Subtype.ext huw⟩⟩).toContinuousLinearEquiv.toHomeomorph,
      fun _ => rfl, hnz⟩
  exact (bundleSWClassGen_pullback (eucEquivFin 2) (eucEquivFin_nonzero 2)
    (eucEquivFin 2) (eucEquivFin_nonzero 2) (doldFiberIncl m n) φ (fun _ => rfl) hfib 2).symm

end BundlePullbacks

/-! ### 2. Base Subspace, `doldNorm0`, and Disk-Bundle Collapse Map `doldDiskMap` -/

section DiskMap

/-- Base subspace `P(m, 0) ≅ ℝℙ^m` embedded in `P(m, n)` via `doldZeroIncl m n`. -/
def doldBaseSet (m n : ℕ) : Set (DoldManifold m n) := Set.range (doldZeroIncl m n)

private def cpNorm0 (n : ℕ) : ComplexProjManifold (n + 1) → ℝ :=
  Quotient.lift (fun w : ComplexSphere (n + 1) => ‖w.1 0‖) fun z w ⟨u, hu⟩ => by
    have h0 : w.1 0 = (u : ℂ) * z.1 0 :=
      (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 2)) => v 0) hu).symm
    rw [h0, norm_mul, Circle.norm_coe, one_mul]

/-- Well-defined continuous function `|w_0|` on `DoldManifold m (n + 1)`. -/
def doldNorm0 (m n : ℕ) : DoldManifold m (n + 1) → ℝ :=
  Quotient.lift (fun xp => cpNorm0 n xp.2) fun _ b h => by
    rcases h with rfl | rfl; · rfl
    obtain ⟨w, hw⟩ : ∃ w, cpProj (n + 1) w = b.2 := Quotient.mk_surjective b.2
    change cpNorm0 n (cpConj (n + 1) b.2) = cpNorm0 n b.2
    rw [← hw]; change ‖star (w.1 0)‖ = ‖w.1 0‖; exact norm_star _

lemma continuous_doldNorm0 (m n : ℕ) : Continuous (doldNorm0 m n) := by
  have hcp : Continuous (cpNorm0 n) :=
    (isQuotientMap_cpProj (n + 1)).continuous_iff.mpr
      (continuous_norm.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (n + 2))).continuous.comp
        continuous_subtype_val))
  exact (isQuotientMap_doldProj m (n + 1)).continuous_iff.mpr (hcp.comp continuous_snd)

lemma mem_doldBaseSet_iff (m n : ℕ) (p : DoldManifold m (n + 1)) :
    p ∈ doldBaseSet m (n + 1) ↔ doldNorm0 m n p = 1 := by
  obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m (n + 1) xp = p := Quotient.mk_surjective p
  obtain ⟨w, rfl⟩ : ∃ w, cpProj (n + 1) w = q := Quotient.mk_surjective q
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ : ∃ y, rpProj m y = r := Quotient.mk_surjective r
    rw [← hr]; change ‖(complexSphereBasepoint (n + 1)).1 0‖ = 1; simp [complexSphereBasepoint]
  · intro h1
    have hnorm : ‖w.1 0‖ = 1 := h1
    have htail : ∀ j : Fin (n + 1), w.1 j.succ = 0 := fun j => by
      have hs := congrArg (· ^ 2) (norm_eq_of_mem_sphere w)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, hnorm] at hs
      have hsum0 : ∑ k : Fin (n + 1), ‖w.1 k.succ‖ ^ 2 = 0 := by linarith
      have hj0 : ‖w.1 j.succ‖ ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun k _ => sq_nonneg ‖w.1 k.succ‖) (Finset.mem_univ j)).trans hsum0.le)
          (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
    refine ⟨rpProj m x, ?_⟩
    change doldProj m (n + 1) (x, cpBasepoint (n + 1)) = doldProj m (n + 1) (x, cpProj (n + 1) w)
    refine congrArg (fun q => doldProj m (n + 1) (x, q)) ?_
    refine cpProj_eq_iff.mpr ⟨mkCircle (w.1 0) hnorm, PiLp.ext fun k => Fin.cases ?_ (fun j => ?_) k⟩
    · simp [complexSphereBasepoint, mkCircle]
    · simp [complexSphereBasepoint, htail j]

/-- Prepend a complex scalar at coordinate `0` of `ℂ^{n + 1}`. -/
def complexConsDold {n : ℕ} (c : ℂ) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons c fun j => w j)

lemma norm_sq_complexConsDold {n : ℕ} (c : ℂ) (w : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖complexConsDold c w‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [complexConsDold]

private def doldDiskSurj (m n : ℕ) :
    (SmoothSphere m × ComplexSphere n) × Metric.closedBall (0 : ℂ) 1 →
      DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) :=
  fun ⟨⟨x, z⟩, c⟩ => ⟨Bundle.TotalSpace.mk (doldProj m n (x, cpProj n z))
    ⟨doldTautVecLin m n x (c.1 • z.1), ⟨c.1 • z.1, smul_mem_tautComplexSubmodule n z c.1, rfl⟩⟩, by
    change ‖doldTautVecLin m n x (c.1 • z.1)‖ ≤ 1
    rw [(doldTautVecLin m n x).norm_map, norm_smul, norm_eq_of_mem_sphere z, mul_one]
    have h := c.2; rwa [Metric.mem_closedBall, dist_zero_right] at h⟩

private lemma continuous_doldDiskSurj (m n : ℕ) : Continuous (doldDiskSurj m n) :=
  Continuous.subtype_mk (by
    rw [(isInducing_doldTautEmbed m n).continuous_iff]
    refine ((continuous_doldProj m n).comp
      ((continuous_fst.comp continuous_fst).prodMk ((continuous_cpProj n).comp (continuous_snd.comp continuous_fst)))).prodMk ?_
    refine (EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun idx => ?_)
    have hcz : ∀ b : Fin (n + 1),
        Continuous (fun a : (SmoothSphere m × ComplexSphere n) × Metric.closedBall (0 : ℂ) 1 => a.2.1 * a.1.2.1 b) := fun b =>
      (continuous_subtype_val.comp continuous_snd).mul
        ((EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    rcases idx with b | ⟨a, b⟩
    · exact Complex.continuous_re.comp (hcz b)
    · exact ((EuclideanSpace.proj a).continuous.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
        (Complex.continuous_im.comp (hcz b))) _

private lemma surjective_doldDiskSurj (m n : ℕ) : Surjective (doldDiskSurj m n) := by
  rintro ⟨⟨p, w⟩, hw_le⟩
  obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
  obtain ⟨v, hv, hvw⟩ := w.2
  obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v).mp hv
  have hc_le : ‖c‖ ≤ 1 := by
    have h1 : ‖w.1‖ ≤ 1 := hw_le
    rw [← hvw, show (doldTautVecLin m n x).toLinearMap v = doldTautVecLin m n x v from rfl,
      (doldTautVecLin m n x).norm_map, hc, norm_smul, norm_eq_of_mem_sphere z, mul_one] at h1
    exact h1
  refine ⟨((x, z), ⟨c, by rw [Metric.mem_closedBall, dist_zero_right]; exact hc_le⟩),
    Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩
  change doldTautVecLin m n x (c • z.1) = w.1; rw [← hc]; exact hvw

lemma diskBundleDold_compact_t2 (m n : ℕ) :
    T2Space (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) ∧
    CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hT2 : T2Space (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) :=
    T2Space.of_injective_continuous (fun ⟨⟨pa, _⟩, _⟩ ⟨⟨pb, _⟩, _⟩ hab => Subtype.ext (by
      have h1 : pa = pb := congrArg Prod.fst hab; subst h1
      exact congrArg (Bundle.TotalSpace.mk pa) (Subtype.ext (congrArg Prod.snd hab))))
      ((isInducing_doldTautEmbed m n).continuous.comp continuous_subtype_val)
  exact ⟨hT2, isCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr (surjective_doldDiskSurj m n)]
    exact isCompact_range (continuous_doldDiskSurj m n))⟩

private def doldDiskRaw (m n : ℕ) :
    (SmoothSphere m × ComplexSphere n) × Metric.closedBall (0 : ℂ) 1 → DoldManifold m (n + 1) :=
  fun ⟨⟨x, z⟩, c⟩ =>
    doldProj m (n + 1) (x, cpProj (n + 1) ⟨complexConsDold (star c.1)
      (((Real.sqrt (1 - ‖c.1‖ ^ 2) : ℝ) : ℂ) • z.1), by
      have hc1 : ‖c.1‖ ≤ 1 := by have h := c.2; rwa [Metric.mem_closedBall, dist_zero_right] at h
      have hsq1 : ‖c.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c.1]
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖complexConsDold (star c.1) (((Real.sqrt (1 - ‖c.1‖ ^ 2) : ℝ) : ℂ) • z.1)‖ ^ 2 = 1 := by
        rw [norm_sq_complexConsDold, norm_star, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq1), norm_eq_of_mem_sphere z]; ring
      nlinarith [norm_nonneg (complexConsDold (star c.1) (((Real.sqrt (1 - ‖c.1‖ ^ 2) : ℝ) : ℂ) • z.1))]⟩)

private lemma continuous_doldDiskRaw (m n : ℕ) : Continuous (doldDiskRaw m n) :=
  (continuous_doldProj m (n + 1)).comp <|
    (continuous_fst.comp continuous_fst).prodMk <| (continuous_cpProj (n + 1)).comp <| Continuous.subtype_mk
      ((piToComplexEuclid (n + 2)).continuous.comp <| continuous_pi fun k =>
        Fin.cases (continuous_star.comp (continuous_subtype_val.comp continuous_snd))
          (fun j => (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
            ((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).pow 2)))).mul
            ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp
              (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))) k) _

private lemma doldDiskRaw_desc (m n : ℕ)
    {a b : (SmoothSphere m × ComplexSphere n) × Metric.closedBall (0 : ℂ) 1}
    (hq : doldDiskSurj m n a = doldDiskSurj m n b) :
    doldDiskRaw m n a = doldDiskRaw m n b := by
  rcases a with ⟨⟨x₁, z₁⟩, c₁⟩; rcases b with ⟨⟨x₂, z₂⟩, c₂⟩
  have hp_eq : doldProj m n (x₁, cpProj n z₁) = doldProj m n (x₂, cpProj n z₂) := congrArg (fun d => d.1.1) hq
  have hw_eq : doldTautVecLin m n x₁ (c₁.1 • z₁.1) = doldTautVecLin m n x₂ (c₂.1 • z₂.1) :=
    congrArg (fun d => d.1.2.1) hq
  rcases doldProj_eq_iff.mp hp_eq with hpos | hneg
  · have hx : x₁ = x₂ := congrArg Prod.fst hpos; subst hx
    obtain ⟨u, hu⟩ := cpProj_eq_iff.mp (congrArg Prod.snd hpos)
    have hv : c₁.1 • z₁.1 = c₂.1 • z₂.1 := (doldTautVecLin m n x₁).injective hw_eq
    have hc_eq : c₁.1 = c₂.1 * (u : ℂ) := by
      rw [← hu, smul_smul] at hv; exact smul_left_injective ℂ (ne_zero_of_mem_unit_sphere z₁) hv
    have hc_norm : ‖c₁.1‖ = ‖c₂.1‖ := by rw [hc_eq, norm_mul, Circle.norm_coe, mul_one]
    refine congrArg (fun q => doldProj m (n + 1) (x₁, q)) ?_
    refine cpProj_eq_iff.mpr ⟨u, PiLp.ext fun k => Fin.cases ?_ (fun j => ?_) k⟩
    · change (u : ℂ) * star c₁.1 = star c₂.1; rw [hc_eq, star_mul]
      calc (u : ℂ) * (star (u : ℂ) * star c₂.1) = ((u : ℂ) * star (u : ℂ)) * star c₂.1 := by ring
        _ = star c₂.1 := by rw [circle_mul_star, one_mul]
    · change (u : ℂ) * (((Real.sqrt (1 - ‖c₁.1‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
        ((Real.sqrt (1 - ‖c₂.1‖ ^ 2) : ℝ) : ℂ) * z₂.1 j
      have hz2j : z₂.1 j = (u : ℂ) * z₁.1 j := (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v j) hu).symm
      rw [hc_norm, hz2j]; ring
  · have hx : x₁ = -x₂ := congrArg Prod.fst hneg; subst hx
    obtain ⟨u, hu⟩ := cpProj_eq_iff.mp (congrArg Prod.snd hneg)
    have hv : (star c₁.1) • (complexSphereConj n z₁).1 = c₂.1 • z₂.1 := by
      apply (doldTautVecLin m n x₂).injective
      rw [← hw_eq, ← doldTautVecLin_neg_conj m n x₂]
      congr 1; apply PiLp.ext; intro b; simp [complexSphereConj]
    have hconj_u : ((u⁻¹ : Circle) : ℂ) • (complexSphereConj n z₁).1 = z₂.1 := by
      apply PiLp.ext; intro b
      have hb := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => star (v b)) hu
      simp only [complexSphereConj, complexVecConj_apply, PiLp.smul_apply, smul_eq_mul, star_mul, star_star] at hb ⊢
      change ((u⁻¹ : Circle) : ℂ) * star (z₁.1 b) = z₂.1 b
      rw [Circle.coe_inv_eq_conj, ← RCLike.star_def, mul_comm]; exact hb
    have hc_eq : star c₁.1 = c₂.1 * ((u⁻¹ : Circle) : ℂ) := by
      rw [← hconj_u, smul_smul] at hv
      exact smul_left_injective ℂ (ne_zero_of_mem_unit_sphere (complexSphereConj n z₁)) hv
    have hc_norm : ‖c₁.1‖ = ‖c₂.1‖ := by
      have := congrArg norm hc_eq; rwa [norm_star, norm_mul, Circle.norm_coe, mul_one] at this
    change doldProj m (n + 1) (-x₂, _) = doldProj m (n + 1) (x₂, _)
    rw [← doldProj_inv m (n + 1) (x₂, _)]
    refine congrArg (fun q => doldProj m (n + 1) (-x₂, q)) ?_
    refine cpProj_eq_iff.mpr ⟨u, PiLp.ext fun k => Fin.cases ?_ (fun j => ?_) k⟩
    · change (u : ℂ) * star c₁.1 = star (star c₂.1)
      rw [hc_eq, star_star, Circle.coe_inv_eq_conj, ← RCLike.star_def]
      calc (u : ℂ) * (c₂.1 * star (u : ℂ)) = ((u : ℂ) * star (u : ℂ)) * c₂.1 := by ring
        _ = c₂.1 := by rw [circle_mul_star, one_mul]
    · change (u : ℂ) * (((Real.sqrt (1 - ‖c₁.1‖ ^ 2) : ℝ) : ℂ) * z₁.1 j) =
        star (((Real.sqrt (1 - ‖c₂.1‖ ^ 2) : ℝ) : ℂ) * z₂.1 j)
      have hz2j : star (z₂.1 j) = (u : ℂ) * z₁.1 j :=
        (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v j) hu).symm
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← RCLike.star_def, hc_norm, hz2j]; ring

/-- Disk-bundle collapse map `q : D(E_{m, n}) → P(m, n + 1)` sending
`(x, [z], c · z) ↦ [x, [star c, √(1 - |c|²) z]]`. -/
def doldDiskMap (m n : ℕ) :
    C(DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n), DoldManifold m (n + 1)) := by
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  haveI : T2Space (DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) := (diskBundleDold_compact_t2 m n).1
  refine ⟨fun d => doldDiskRaw m n (Classical.choose (surjective_doldDiskSurj m n d)), ?_⟩
  exact (IsQuotientMap.of_surjective_continuous (surjective_doldDiskSurj m n)
    (continuous_doldDiskSurj m n)).continuous_iff.mpr (by
      convert continuous_doldDiskRaw m n using 1
      ext a; exact doldDiskRaw_desc m n (Classical.choose_spec (surjective_doldDiskSurj m n (doldDiskSurj m n a))))

/-- Explicit formula for `doldDiskMap` on `(x, [z], c · z)`. -/
lemma doldDiskMap_apply_eq (m n : ℕ) (x : SmoothSphere m) (z : ComplexSphere n) (c : ℂ)
    (hc : ‖c‖ ≤ 1)
    (d : DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n))
    (hp : d.1.1 = doldProj m n (x, cpProj n z))
    (hw : d.1.2.1 = doldTautVecLin m n x (c • z.1)) :
    doldDiskMap m n d = doldProj m (n + 1) (x, cpProj (n + 1) ⟨complexConsDold (star c)
      (((Real.sqrt (1 - ‖c‖ ^ 2) : ℝ) : ℂ) • z.1), by
      have hsq1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c]
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖complexConsDold (star c) (((Real.sqrt (1 - ‖c‖ ^ 2) : ℝ) : ℂ) • z.1)‖ ^ 2 = 1 := by
        rw [norm_sq_complexConsDold, norm_star, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hsq1), norm_eq_of_mem_sphere z]; ring
      nlinarith [norm_nonneg (complexConsDold (star c) (((Real.sqrt (1 - ‖c‖ ^ 2) : ℝ) : ℂ) • z.1))]⟩) := by
  have hmem : c ∈ Metric.closedBall (0 : ℂ) 1 := by rw [Metric.mem_closedBall, dist_zero_right]; exact hc
  have hd_eq : d = doldDiskSurj m n ((x, z), ⟨c, hmem⟩) :=
    Subtype.ext (Bundle.TotalSpace.ext hp ((Subtype.heq_iff_coe_eq fun _ => by rw [hp]; rfl).mpr hw))
  rw [hd_eq]
  exact doldDiskRaw_desc m n (Classical.choose_spec (surjective_doldDiskSurj m n (doldDiskSurj m n ((x, z), ⟨c, hmem⟩))))

lemma doldDiskMap_norm0 (m n : ℕ) (d : DiskBundle (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) :
    doldNorm0 m n (doldDiskMap m n d) = ‖d.1.2‖ := by
  obtain ⟨⟨p, w⟩, hw_le⟩ := d
  obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
  obtain ⟨v, hv, hvw⟩ := w.2
  obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v).mp hv
  have hw_eq : w.1 = doldTautVecLin m n x (c • z.1) := by rw [← hc]; exact hvw.symm
  have hnorm_w : ‖w‖ = ‖c‖ := by
    change ‖w.1‖ = ‖c‖; rw [hw_eq, (doldTautVecLin m n x).norm_map, norm_smul, norm_eq_of_mem_sphere z, mul_one]
  have hc_le : ‖c‖ ≤ 1 := hnorm_w ▸ hw_le
  rw [doldDiskMap_apply_eq m n x z c hc_le ⟨⟨doldProj m n (x, cpProj n z), w⟩, hw_le⟩ rfl hw_eq]
  change ‖star c‖ = ‖w‖
  rw [norm_star, hnorm_w]

lemma doldDiskMap_mapsTo_sphere (m n : ℕ) :
    Set.MapsTo (doldDiskMap m n)
      (diskSphereSet (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n)) (doldBaseSet m (n + 1)) := fun d hd =>
  (mem_doldBaseSet_iff m n _).mpr ((doldDiskMap_norm0 m n d).trans hd)

lemma doldDiskMap_zeroSection (m n : ℕ) (p : DoldManifold m n) :
    doldDiskMap m n ⟨zeroSection (EuclideanSpace ℝ (Fin 2)) (DoldTautFiber m n) p, by
      show ‖(0 : DoldTautFiber m n p)‖ ≤ 1; rw [norm_zero]; exact zero_le_one⟩ = doldStepIncl m n p := by
  obtain ⟨⟨x, q⟩, rfl⟩ : ∃ xp, doldProj m n xp = p := Quotient.mk_surjective p
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = q := Quotient.mk_surjective q
  rw [doldDiskMap_apply_eq m n x z 0 (by simp) _ rfl (by change (0 : DoldAmbient m n) = _; simp)]
  refine congrArg (fun r => doldProj m (n + 1) (x, r)) ?_
  congr 1; apply Subtype.ext; apply PiLp.ext; intro k
  refine Fin.cases (by simp [complexConsDold, complexZeroCons]) (fun j => by simp [complexConsDold, complexZeroCons]) k

end DiskMap

end SymmetryPhysics.Topology.GeometricBordism.Dold
