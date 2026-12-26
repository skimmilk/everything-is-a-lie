/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrDuality
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.OrientedTautPontryaginNonzero

/-!
# Rational Cohomology of `BSO(k, N)` and `MSO(k, N)` in Low Degrees

Computes the low-degree rational cohomology of oriented Grassmannians `Gr̃_k(ℝ^N)` and
oriented Thom spaces `MSO(k, N)` in the stable range `k ≥ 5`, `N ≥ k + 6`:

1. **Rational Gysin rank-nullity induction (`orientedGr_finrank_ge_five`):** using
   `orientedSphereBundleDualHomeo`, `orientedGrPerpHomeo`, `ratTensorGysin_exact_at_*`, and
   `mapRatTensorMod_intGysinCup_eq_zero_of_odd`, establishes the Betti numbers `(1, 0, 0, 0, 1, 0)`
   of `Gr̃_k(ℝ^N)` in degrees `0..5` for all `k ≥ 5` and `N ≥ k + 6`.
2. **Generators of `H^{≤5}(Gr̃_k(ℝ^N); ℚ)` and `H^{≤k+5}(MSO(k, N); ℚ)`:**
   `ratCohomology_orientedGr_zero`, `ratCohomology_orientedGr_vanish`,
   `ratCohomology_orientedGr_four`, `ratCohomology_mso_lt`, `ratCohomology_mso_k`,
   `ratCohomology_mso_vanish`, and `ratCohomology_mso_k_add_4`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Finite-Dimensionality and Exact-Sequence `finrank` Helpers -/

section LinearAlgebraHelpers

private lemma mapRatTensorMod_zero_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    mapRatTensorMod (0 : A →ₗ[ℤ] B) = 0 :=
  LinearMap.ext fun z => TensorProduct.induction_on z (by simp) (fun q a => by simp [mapRatTensorMod]) (fun _ _ h1 h2 => by simp [map_add, h1, h2])

private lemma mapRatTensorMod_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B) (hf : Function.Injective f) :
    Function.Injective (mapRatTensorMod f) := by
  rw [← LinearMap.ker_eq_bot, mapRatTensorMod_exact (0 : A →ₗ[ℤ] A) f (by rw [LinearMap.ker_eq_bot.mpr hf, LinearMap.range_zero]),
    mapRatTensorMod_zero_eq_zero, LinearMap.range_zero]

private lemma mapRatTensorMod_surjective {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →ₗ[ℤ] B) (hf : Function.Surjective f) :
    Function.Surjective (mapRatTensorMod f) := by
  rw [← LinearMap.range_eq_top, ← mapRatTensorMod_exact f (0 : B →ₗ[ℤ] B) (by rw [LinearMap.ker_zero, LinearMap.range_eq_top.mpr hf]),
    mapRatTensorMod_zero_eq_zero, LinearMap.ker_zero]

private def mapRatTensorModEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃ₗ[ℤ] B) : TensorProduct ℤ ℚ A ≃ₗ[ℚ] TensorProduct ℤ ℚ B :=
  LinearEquiv.ofBijective (mapRatTensorMod e.toLinearMap) ⟨mapRatTensorMod_injective _ e.injective, mapRatTensorMod_surjective _ e.surjective⟩

private lemma finiteDimensional_ratCohomology_of_finite_homology (S : SSet.{0}) (n : ℕ) (h : Module.Finite ℤ (IntHomology S n)) :
    FiniteDimensional ℚ (RatCohomology S n) := by
  obtain ⟨s, hs⟩ := h
  let ev : (IntHomology S n →ₗ[ℤ] ℚ) →ₗ[ℚ] (s → ℚ) := { toFun := fun φ x => φ x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := fun φ₁ φ₂ hφ => LinearMap.ext fun z =>
    Submodule.span_induction (p := fun w _ => φ₁ w = φ₂ w) (fun x hx => congrFun hφ ⟨x, hx⟩) (by simp)
      (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun m _ _ h1 => by simp [h1]) (hs ▸ Submodule.mem_top : z ∈ Submodule.span ℤ (s : Set _))
  have : FiniteDimensional ℚ (IntHomology S n →ₗ[ℤ] ℚ) := Module.Finite.of_injective ev hinj
  exact Module.Finite.equiv (ratKroneckerEquiv S n).symm

private lemma finrank_middle_of_exact_ses {A B C : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [FiniteDimensional ℚ C] (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : LinearMap.ker g = LinearMap.range f) :
    Module.finrank ℚ B = Module.finrank ℚ A + Module.finrank ℚ C := by
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hrg : Module.finrank ℚ (LinearMap.range g) = Module.finrank ℚ C := by rw [LinearMap.range_eq_top.mpr hg, finrank_top]
  have hker : Module.finrank ℚ (LinearMap.ker g) = Module.finrank ℚ A := by rw [hex]; exact LinearMap.finrank_range_of_inj hf
  omega

private lemma finrank_zero_of_exact_between_zeros {A B C : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [FiniteDimensional ℚ C] (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C)
    (hex : LinearMap.ker g = LinearMap.range f) (hA : Module.finrank ℚ A = 0) (hC : Module.finrank ℚ C = 0) : Module.finrank ℚ B = 0 := by
  have : Subsingleton A := Module.finrank_zero_iff.mp hA; have : Subsingleton C := Module.finrank_zero_iff.mp hC
  have h1 : LinearMap.ker g = ⊤ := eq_top_iff.mpr fun x _ => Subsingleton.elim (g x) 0
  have h2 : LinearMap.range f = ⊥ := eq_bot_iff.mpr fun _ ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero]; rfl
  rw [h1, h2] at hex
  have : Subsingleton B := subsingleton_of_forall_eq 0 fun x => (Submodule.mem_bot ℚ).mp (hex ▸ trivial)
  exact Module.finrank_zero_of_subsingleton

private lemma finrank_eq_of_exact_between_zeros {A B C D : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] [FiniteDimensional ℚ C] [FiniteDimensional ℚ D]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] D) (hex1 : LinearMap.ker g = LinearMap.range f) (hex2 : LinearMap.ker h = LinearMap.range g)
    (hA : Module.finrank ℚ A = 0) (hD : Module.finrank ℚ D = 0) : Module.finrank ℚ B = Module.finrank ℚ C := by
  have : Subsingleton A := Module.finrank_zero_iff.mp hA; have : Subsingleton D := Module.finrank_zero_iff.mp hD
  have hginj : Function.Injective g := LinearMap.ker_eq_bot.mp (hex1.trans (eq_bot_iff.mpr fun _ ⟨a, ha⟩ => by rw [← ha, Subsingleton.elim a 0, map_zero]; rfl))
  have hgsurj : Function.Surjective g := LinearMap.range_eq_top.mp (hex2.symm.trans (eq_top_iff.mpr fun c _ => Subsingleton.elim (h c) 0))
  exact (LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩).finrank_eq

private abbrev RatTenCoh (X : Type) [TopologicalSpace X] (d : ℕ) : Type :=
  TensorProduct ℤ ℚ (IntTopCohomology X d)

private def ratTenCohEquivOfHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (d : ℕ) : RatTenCoh Y d ≃ₗ[ℚ] RatTenCoh X d :=
  mapRatTensorModEquiv (intTopCohomologyEquivOfHomeomorph e d).symm

private lemma finiteDimensional_ratTenCoh_orientedGr {k N : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    FiniteDimensional ℚ (RatTenCoh (OrientedGrassmannian k N) d) := by
  have := finiteDimensional_ratCohomology_of_finite_homology (topSSet (OrientedGrassmannian k N)) d
    (orientedGr_intHomology_finite hk d)
  exact Module.Finite.equiv (LinearEquiv.ofBijective (intTensorRatToRat (topSSet (OrientedGrassmannian k N)) d)
    (orientedGr_intTensorRatToRat_bijective hk d)).symm

private lemma finiteDimensional_ratTenCoh_orientedSphere {k N : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    FiniteDimensional ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d) := by
  have := finiteDimensional_ratCohomology_of_finite_homology
    (topSSet (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle)) d
    (orientedSphereBundle_intHomology_finite hk d)
  have hbij := intTensorRatToRat_bijective
    (topSSet (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle)) d
    (orientedSphereBundle_intHomology_finite hk d)
    (Or.inr (orientedSphereBundle_intHomology_finite hk (d - 1)))
  exact Module.Finite.equiv (LinearEquiv.ofBijective _ hbij).symm

end LinearAlgebraHelpers

/-! ### 2. Rational Gysin Induction for `H^{≤5}(Gr̃_k(ℝ^N); ℚ)` -/

section RationalBSOInduction

private abbrev bsoBetti (k N d : ℕ) : ℕ :=
  Module.finrank ℚ (RatTenCoh (orientedStructure k N).B d)

private def orientedGysinSphereEquiv {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) {d : ℕ} (hd : d < N - k) :
    RatTenCoh (OrientedGrassmannian (k - 1) N) d ≃ₗ[ℚ]
    RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d := by
  haveI : CompactSpace (orientedStructure (N - k + 1) N).B := instCompactSpaceOrientedGrassmannian (N - k + 1) N
  have hpull := intGysinPullback_bijective_of_lt_pred (r := N - k + 1) (orientedStructure (N - k + 1) N).tautBundle
    (orientedTautOrientation (N - k + 1) N) (orientedStructure (N - k + 1) N).continuous_norm (by omega : d + 1 < N - k + 1)
  let e1 : RatTenCoh (OrientedGrassmannian (k - 1) N) d ≃ₗ[ℚ] RatTenCoh (OrientedGrassmannian (N - k + 1) N) d := by
    have hsub : N - (k - 1) = N - k + 1 := by omega
    exact hsub ▸ (ratTenCohEquivOfHomeo (orientedGrPerpHomeo (m := k - 1) (N := N) (by omega) (by omega)) d).symm
  let e2 : RatTenCoh (OrientedGrassmannian (N - k + 1) N) d ≃ₗ[ℚ]
      RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin (N - k + 1))) (orientedStructure (N - k + 1) N).tautBundle) d :=
    mapRatTensorModEquiv (LinearEquiv.ofBijective _ hpull)
  exact e1.trans (e2.trans (ratTenCohEquivOfHomeo (orientedSphereBundleDualHomeo hk hkN) d))

private lemma orientedGysin_sphere_finrank {k N : ℕ} (hk : 2 ≤ k) (hkN : k < N) {d : ℕ} (hd : d < N - k) :
    Module.finrank ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) d) =
      bsoBetti (k - 1) N d :=
  (orientedGysinSphereEquiv hk hkN hd).symm.finrank_eq

private lemma bsoBetti_zero_pos {k N : ℕ} (hk : 1 ≤ k) (hkN : k < N) : 1 ≤ bsoBetti k N 0 := by
  have : FiniteDimensional ℚ (RatTenCoh (orientedStructure k N).B 0) :=
    finiteDimensional_ratTenCoh_orientedGr (k := k) (N := N) hk 0
  let F : Stiefel k N := ⟨fun i j => if i.1 = j.1 then 1 else 0, by
    ext a b
    change (∑ i : Fin N, (if i.1 = a.1 then (1 : ℝ) else 0) * (if i.1 = b.1 then 1 else 0)) = if a = b then 1 else 0
    rw [Finset.sum_eq_single ⟨a.1, lt_trans a.2 hkN⟩]
    · simp [Fin.ext_iff]
    · intro i _ hi; have : i.1 ≠ a.1 := fun h => hi (Fin.ext h); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hone : (1 : ℚ) ⊗ₜ[ℤ] intCohomologyOne (topSSet (OrientedGrassmannian k N)) ≠ 0 := fun h0 => by
    have h1 := congrArg (intTensorRatToRat (topSSet (OrientedGrassmannian k N)) 0) h0
    rw [intTensorRatToRat_tmul, one_smul, map_zero] at h1
    let σ₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ :=
      ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => Quotient.mk _ F, continuous_const⟩
    have hk0 := congrArg (fun x => ratKronecker (topSSet (OrientedGrassmannian k N)) 0 x
      (intHomologyMk _ 0 ⟨intSimplexChain _ σ₀, trivial⟩)) h1
    rw [map_zero] at hk0
    change ratKroneckerChain _ 0 (fun _ => (1 : ℚ)) (intSimplexChain _ σ₀) = 0 at hk0
    rw [ratKroneckerChain_simplex] at hk0; exact one_ne_zero hk0
  exact Nat.pos_of_ne_zero fun h0 => hone (Subsingleton.elim (α := RatTenCoh (orientedStructure k N).B 0)
    (h := Module.finrank_zero_iff.mp h0) _ 0)

private lemma bsoBetti_one {N : ℕ} (hN : 7 ≤ N) :
    bsoBetti 1 N 0 = 1 ∧ (∀ d, 1 ≤ d → d ≤ 5 → bsoBetti 1 N d = 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have e : OrientedGrassmannian 1 (m + 1) ≃ₜ SmoothSphere m := orientedGrassmannianOneHomeomorphSphere m
  have h0 : bsoBetti 1 (m + 1) 0 = 1 := by
    obtain ⟨⟨eH0⟩, _, _⟩ := (intTopHomology_sphere m).2 (by omega : 1 ≤ m)
    let eH : IntTopHomology (OrientedGrassmannian 1 (m + 1)) 0 ≃ₗ[ℤ] ℤ :=
      (intTopHomologyEquivOfHomeomorph (e.trans (smoothSphereHomeomorphSphere m)) 0).trans eH0
    let eHom : (IntTopHomology (OrientedGrassmannian 1 (m + 1)) 0 →ₗ[ℤ] ℚ) ≃ₗ[ℚ] ℚ :=
      { toFun := fun φ => φ (eH.symm 1)
        invFun := fun q => (LinearMap.toSpanSingleton ℤ ℚ q).comp eH.toLinearMap
        left_inv := fun φ => LinearMap.ext fun z => by
          change (eH z) • φ (eH.symm 1) = φ z
          rw [← map_zsmul]; congr 1; apply eH.injective; simp
        right_inv := fun q => by simp
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let eTen : RatTenCoh (OrientedGrassmannian 1 (m + 1)) 0 ≃ₗ[ℚ] ℚ :=
      (LinearEquiv.ofBijective _ (orientedGr_intTensorRatToRat_bijective (k := 1) (N := m + 1) le_rfl 0)).trans
        ((ratKroneckerEquiv (topSSet (OrientedGrassmannian 1 (m + 1))) 0).trans eHom)
    change Module.finrank ℚ (RatTenCoh (OrientedGrassmannian 1 (m + 1)) 0) = 1
    rw [eTen.finrank_eq, Module.finrank_self]
  refine ⟨h0, fun d hd1 hd5 => ?_⟩
  have : Subsingleton (IntTopCohomology (SmoothSphere m) d) :=
    intTopCohomology_smoothSphere_ne_subsingleton m (by omega) (by omega) (by omega)
  have : Subsingleton (RatTenCoh (SmoothSphere m) d) := ⟨fun x y => by
    have hz : ∀ z : RatTenCoh (SmoothSphere m) d, z = 0 := fun z =>
      TensorProduct.induction_on z rfl (fun q a => by rw [Subsingleton.elim a 0, TensorProduct.tmul_zero])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [hz x, hz y]⟩
  have hsub : Subsingleton (RatTenCoh (OrientedGrassmannian 1 (m + 1)) d) :=
    (ratTenCohEquivOfHomeo e d).toEquiv.subsingleton_congr.mp inferInstance
  change Module.finrank ℚ (RatTenCoh (OrientedGrassmannian 1 (m + 1)) d) = 0
  exact Module.finrank_zero_of_subsingleton

private lemma bsoBetti_pullback_inj {k N d : ℕ} (hd : d < k) :
    Function.Injective (mapRatTensorMod (intGysinPullback k (orientedStructure k N).tautBundle d)) := by
  have : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  exact mapRatTensorMod_injective _ (intGysinPullback_injective_of_lt k (orientedStructure k N).tautBundle
    (orientedTautOrientation k N) (orientedStructure k N).continuous_norm hd)

private lemma bsoBetti_pullback_bij {k N d : ℕ} (hd : d + 1 < k) :
    Function.Bijective (mapRatTensorMod (intGysinPullback k (orientedStructure k N).tautBundle d)) := by
  have : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  have hbij := intGysinPullback_bijective_of_lt_pred k (orientedStructure k N).tautBundle
    (orientedTautOrientation k N) (orientedStructure k N).continuous_norm hd
  exact ⟨mapRatTensorMod_injective _ hbij.1, mapRatTensorMod_surjective _ hbij.2⟩

private lemma bsoBetti_odd_step {r' N : ℕ} (hr : 1 ≤ r') (hodd : Odd (r' + 1)) (hN : r' + 1 + 6 ≤ N)
    {d : ℕ} (hd : d ≤ 5) :
    (d < r' → bsoBetti (r' + 1) N d = bsoBetti r' N d) ∧
    (r' ≤ d → bsoBetti (r' + 1) N d + bsoBetti (r' + 1) N (d - r') = bsoBetti r' N d) := by
  have : CompactSpace (orientedStructure (r' + 1) N).B := instCompactSpaceOrientedGrassmannian (r' + 1) N
  have : FiniteDimensional ℚ (RatTenCoh (orientedStructure (r' + 1) N).B d) :=
    finiteDimensional_ratTenCoh_orientedGr (by omega) d
  have : FiniteDimensional ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) (orientedStructure (r' + 1) N).tautBundle) d) :=
    finiteDimensional_ratTenCoh_orientedSphere (by omega) d
  have hs := orientedGysin_sphere_finrank (k := r' + 1) (N := N) (by omega) (by omega) (d := d) (by omega)
  constructor
  · intro hlt
    have he := LinearEquiv.ofBijective _ (bsoBetti_pullback_bij (k := r' + 1) (N := N) (by omega : d + 1 < r' + 1))
    rw [bsoBetti]; exact he.finrank_eq.trans hs
  · intro hge
    obtain ⟨j, hj⟩ : ∃ j, d = j + r' := ⟨d - r', by omega⟩
    have : FiniteDimensional ℚ (RatTenCoh (orientedStructure (r' + 1) N).B j) :=
      finiteDimensional_ratTenCoh_orientedGr (by omega) j
    have : FiniteDimensional ℚ (RatTenCoh (orientedStructure (r' + 1) N).B (j + r')) :=
      finiteDimensional_ratTenCoh_orientedGr (by omega) (j + r')
    have : FiniteDimensional ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) (orientedStructure (r' + 1) N).tautBundle) (j + r')) :=
      finiteDimensional_ratTenCoh_orientedSphere (by omega) (j + r')
    have hcup0_prev : mapRatTensorMod (intGysinCup (r' + 1) (orientedStructure (r' + 1) N).tautBundle
        (orientedTautOrientation (r' + 1) N) j) = 0 :=
      mapRatTensorMod_intGysinCup_eq_zero_of_odd hodd (orientedTautOrientation (r' + 1) N) j
    have hinj : Function.Injective (mapRatTensorMod (intGysinPullback (r' + 1) (orientedStructure (r' + 1) N).tautBundle (j + r'))) := by
      by_cases hj0 : j = 0
      · subst hj0; exact bsoBetti_pullback_inj (k := r' + 1) (N := N) (by omega)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hex := ratTensorGysin_exact_at_base r' (orientedStructure (r' + 1) N).tautBundle
          (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j'
        have hc0 := mapRatTensorMod_intGysinCup_eq_zero_of_odd hodd (orientedTautOrientation (r' + 1) N) j'
        have hcast : j' + 1 + r' = j' + (r' + 1) := by omega
        rw [hcast, ← LinearMap.ker_eq_bot, hex, hc0, LinearMap.range_zero]
    have hsurj : Function.Surjective (mapRatTensorMod (intGysinPush r' (orientedStructure (r' + 1) N).tautBundle
        (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j)) := by
      rw [← LinearMap.range_eq_top, ← ratTensorGysin_exact_at_cup r' _ (orientedTautOrientation (r' + 1) N) _ j,
        hcup0_prev, LinearMap.ker_zero]
    have hses := finrank_middle_of_exact_ses _ _ hinj hsurj
      (ratTensorGysin_exact_at_sphere r' (orientedStructure (r' + 1) N).tautBundle
        (orientedTautOrientation (r' + 1) N) (orientedStructure (r' + 1) N).continuous_norm j)
    subst hj
    have hs' : Module.finrank ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin (r' + 1))) (orientedStructure (r' + 1) N).tautBundle) (j + r')) =
        bsoBetti r' N (j + r') := by simpa [Nat.add_sub_cancel] using hs
    have hsub : j + r' - r' = j := by omega
    rw [hsub]; exact hses.symm.trans hs'

private lemma bsoBetti_two {N : ℕ} (hN : 8 ≤ N) :
    bsoBetti 2 N 0 = 1 ∧ bsoBetti 2 N 1 = 0 ∧ bsoBetti 2 N 2 = 1 ∧
    bsoBetti 2 N 3 = 0 ∧ bsoBetti 2 N 4 = 1 ∧ bsoBetti 2 N 5 = 0 := by
  have : CompactSpace (orientedStructure 2 N).B := instCompactSpaceOrientedGrassmannian 2 N
  obtain ⟨h10, h1pos⟩ := bsoBetti_one (N := N) (by omega)
  have hs : ∀ d ≤ 5, Module.finrank ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin 2)) (orientedStructure 2 N).tautBundle) d) =
      bsoBetti 1 N d := fun d hd => orientedGysin_sphere_finrank (k := 2) (N := N) le_rfl (by omega) (by omega)
  have hfinG : ∀ d, FiniteDimensional ℚ (RatTenCoh (orientedStructure 2 N).B d) :=
    fun d => finiteDimensional_ratTenCoh_orientedGr (k := 2) (N := N) (by omega) d
  have hfinS : ∀ d, FiniteDimensional ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin 2)) (orientedStructure 2 N).tautBundle) d) :=
    fun d => finiteDimensional_ratTenCoh_orientedSphere (k := 2) (N := N) (by omega) d
  have hb0 : bsoBetti 2 N 0 = 1 := by
    have := hfinG 0; have := hfinS 0
    have hle := LinearMap.finrank_le_finrank_of_injective (bsoBetti_pullback_inj (k := 2) (N := N) (d := 0) (by omega))
    have hge := bsoBetti_zero_pos (k := 2) (N := N) (by omega) (by omega)
    rw [hs 0 (by omega), h10] at hle; exact le_antisymm hle hge
  have hb1 : bsoBetti 2 N 1 = 0 := by
    have := hfinG 1; have := hfinS 1
    have hle := LinearMap.finrank_le_finrank_of_injective (bsoBetti_pullback_inj (k := 2) (N := N) (d := 1) (by omega))
    rw [hs 1 (by omega), h1pos 1 le_rfl (by omega)] at hle; exact Nat.eq_zero_of_le_zero hle
  have hb_step : ∀ j ≤ 3, bsoBetti 2 N j = bsoBetti 2 N (j + 2) := fun j hj => by
    have := hfinG j; have := hfinG (j + 2); have := hfinS (j + 1); have := hfinS (j + 2)
    exact finrank_eq_of_exact_between_zeros _ _ _
      (ratTensorGysin_exact_at_cup 1 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N)
        (orientedStructure 2 N).continuous_norm j)
      (ratTensorGysin_exact_at_base 1 (orientedStructure 2 N).tautBundle (orientedTautOrientation 2 N)
        (orientedStructure 2 N).continuous_norm j)
      (by rw [hs (j + 1) (by omega), h1pos (j + 1) (by omega) (by omega)])
      (by rw [hs (j + 2) (by omega), h1pos (j + 2) (by omega) (by omega)])
  exact ⟨hb0, hb1, (hb_step 0 (by omega)).symm.trans hb0, (hb_step 1 (by omega)).symm.trans hb1,
    (hb_step 2 (by omega)).symm.trans ((hb_step 0 (by omega)).symm.trans hb0),
    (hb_step 3 (by omega)).symm.trans ((hb_step 1 (by omega)).symm.trans hb1)⟩

private lemma bsoBetti_three {N : ℕ} (hN : 9 ≤ N) :
    bsoBetti 3 N 0 = 1 ∧ bsoBetti 3 N 1 = 0 ∧ bsoBetti 3 N 2 = 0 ∧
    bsoBetti 3 N 3 = 0 ∧ bsoBetti 3 N 4 = 1 ∧ bsoBetti 3 N 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoBetti_two (N := N) (by omega)
  have s := fun d hd => bsoBetti_odd_step (r' := 2) (N := N) (by omega) ⟨1, rfl⟩ (by omega) (d := d) hd
  have a0 : bsoBetti 3 N 0 = 1 := ((s 0 (by omega)).1 (by omega)).trans h0
  have a1 : bsoBetti 3 N 1 = 0 := ((s 1 (by omega)).1 (by omega)).trans h1
  have a2 : bsoBetti 3 N 2 = 0 := by have h := (s 2 (by omega)).2 (by omega); norm_num at h; omega
  have a3 : bsoBetti 3 N 3 = 0 := by have h := (s 3 (by omega)).2 (by omega); norm_num at h; omega
  have a4 : bsoBetti 3 N 4 = 1 := by have h := (s 4 (by omega)).2 (by omega); norm_num at h; omega
  have a5 : bsoBetti 3 N 5 = 0 := by have h := (s 5 (by omega)).2 (by omega); norm_num at h; omega
  exact ⟨a0, a1, a2, a3, a4, a5⟩

private lemma bsoBetti_four {N : ℕ} (hN : 10 ≤ N) :
    bsoBetti 4 N 0 = 1 ∧ bsoBetti 4 N 1 = 0 ∧ bsoBetti 4 N 2 = 0 ∧
    bsoBetti 4 N 3 = 0 ∧ bsoBetti 4 N 4 = 2 ∧ bsoBetti 4 N 5 = 0 := by
  have : CompactSpace (orientedStructure 4 N).B := instCompactSpaceOrientedGrassmannian 4 N
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoBetti_three (N := N) (by omega)
  have hs : ∀ d ≤ 5, Module.finrank ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) d) =
      bsoBetti 3 N d := fun d hd => orientedGysin_sphere_finrank (k := 4) (N := N) (by omega) (by omega) (by omega)
  have hfinG : ∀ d, FiniteDimensional ℚ (RatTenCoh (orientedStructure 4 N).B d) :=
    fun d => finiteDimensional_ratTenCoh_orientedGr (k := 4) (N := N) (by omega) d
  have hfinS : ∀ d, FiniteDimensional ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) d) :=
    fun d => finiteDimensional_ratTenCoh_orientedSphere (k := 4) (N := N) (by omega) d
  have a0 : bsoBetti 4 N 0 = 1 := ((LinearEquiv.ofBijective _ (bsoBetti_pullback_bij (k := 4) (N := N) (d := 0) (by omega))).finrank_eq.trans (hs 0 (by omega))).trans h0
  have a1 : bsoBetti 4 N 1 = 0 := ((LinearEquiv.ofBijective _ (bsoBetti_pullback_bij (k := 4) (N := N) (d := 1) (by omega))).finrank_eq.trans (hs 1 (by omega))).trans h1
  have a2 : bsoBetti 4 N 2 = 0 := ((LinearEquiv.ofBijective _ (bsoBetti_pullback_bij (k := 4) (N := N) (d := 2) (by omega))).finrank_eq.trans (hs 2 (by omega))).trans h2
  have a3 : bsoBetti 4 N 3 = 0 := by
    have := hfinG 3; have := hfinS 3
    have hle := LinearMap.finrank_le_finrank_of_injective (bsoBetti_pullback_inj (k := 4) (N := N) (d := 3) (by omega))
    rw [hs 3 (by omega), h3] at hle; exact Nat.eq_zero_of_le_zero hle
  have a4 : bsoBetti 4 N 4 = 2 := by
    have := hfinG 0; have := hfinG 1; have := hfinG 4; have := hfinS 3; have := hfinS 4
    have hS3 : Subsingleton (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin 4)) (orientedStructure 4 N).tautBundle) 3) :=
      Module.finrank_zero_iff.mp (by rw [hs 3 (by omega), h3])
    have hG1 : Subsingleton (RatTenCoh (orientedStructure 4 N).B 1) := Module.finrank_zero_iff.mp a1
    have hcinj : Function.Injective (mapRatTensorMod (intGysinCup 4 (orientedStructure 4 N).tautBundle (orientedTautOrientation 4 N) 0)) := by
      rw [← LinearMap.ker_eq_bot, ratTensorGysin_exact_at_cup 3 _ (orientedTautOrientation 4 N)
        (orientedStructure 4 N).continuous_norm 0]
      exact eq_bot_iff.mpr fun _ ⟨s, hs0⟩ => by rw [← hs0, hS3.elim s 0, map_zero]; rfl
    have hpsurj : Function.Surjective (mapRatTensorMod (intGysinPullback 4 (orientedStructure 4 N).tautBundle 4)) := by
      rw [← LinearMap.range_eq_top, ← ratTensorGysin_exact_at_sphere 3 _ (orientedTautOrientation 4 N)
        (orientedStructure 4 N).continuous_norm 1]
      exact eq_top_iff.mpr fun _ _ => hG1.elim _ 0
    have hses := finrank_middle_of_exact_ses _ _ hcinj hpsurj
      (ratTensorGysin_exact_at_base 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 0)
    rw [hs 4 (by omega), h4] at hses; change bsoBetti 4 N 4 = bsoBetti 4 N 0 + 1 at hses; omega
  have a5 : bsoBetti 4 N 5 = 0 := by
    have := hfinG 1; have := hfinG 5; have := hfinS 5
    exact finrank_zero_of_exact_between_zeros _ _
      (ratTensorGysin_exact_at_base 3 _ (orientedTautOrientation 4 N) (orientedStructure 4 N).continuous_norm 1) a1 (by rw [hs 5 (by omega), h5])
  exact ⟨a0, a1, a2, a3, a4, a5⟩

private lemma bsoBetti_five {N : ℕ} (hN : 11 ≤ N) :
    bsoBetti 5 N 0 = 1 ∧ bsoBetti 5 N 1 = 0 ∧ bsoBetti 5 N 2 = 0 ∧
    bsoBetti 5 N 3 = 0 ∧ bsoBetti 5 N 4 = 1 ∧ bsoBetti 5 N 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := bsoBetti_four (N := N) (by omega)
  have s := fun d hd => bsoBetti_odd_step (r' := 4) (N := N) (by omega) ⟨2, rfl⟩ (by omega) (d := d) hd
  have a0 : bsoBetti 5 N 0 = 1 := ((s 0 (by omega)).1 (by omega)).trans h0
  have a1 : bsoBetti 5 N 1 = 0 := ((s 1 (by omega)).1 (by omega)).trans h1
  have a2 : bsoBetti 5 N 2 = 0 := ((s 2 (by omega)).1 (by omega)).trans h2
  have a3 : bsoBetti 5 N 3 = 0 := ((s 3 (by omega)).1 (by omega)).trans h3
  have a4 : bsoBetti 5 N 4 = 1 := by have h := (s 4 (by omega)).2 (by omega); norm_num at h; omega
  have a5 : bsoBetti 5 N 5 = 0 := by have h := (s 5 (by omega)).2 (by omega); norm_num at h; omega
  exact ⟨a0, a1, a2, a3, a4, a5⟩

theorem orientedGr_finrank_ge_five {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    bsoBetti k N 0 = 1 ∧ bsoBetti k N 1 = 0 ∧ bsoBetti k N 2 = 0 ∧
    bsoBetti k N 3 = 0 ∧ bsoBetti k N 4 = 1 ∧ bsoBetti k N 5 = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; exact bsoBetti_five hN
    · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := ih (by omega) (by omega)
      have hs : ∀ d ≤ 5, Module.finrank ℚ (RatTenCoh (SphereBundle (EuclideanSpace ℝ (Fin (m + 1))) (orientedStructure (m + 1) N).tautBundle) d) =
          bsoBetti m N d := fun d hd => orientedGysin_sphere_finrank (k := m + 1) (N := N) (by omega) (by omega) (by omega)
      have hbij := fun d (hd : d ≤ 4) =>
        (LinearEquiv.ofBijective _ (bsoBetti_pullback_bij (k := m + 1) (N := N) (d := d) (by omega))).finrank_eq.trans (hs d (by omega))
      have h5' : bsoBetti (m + 1) N 5 = 0 := by
        have := finiteDimensional_ratTenCoh_orientedGr (k := m + 1) (N := N) (by omega) 5
        have := finiteDimensional_ratTenCoh_orientedSphere (k := m + 1) (N := N) (by omega) 5
        have hle := LinearMap.finrank_le_finrank_of_injective (bsoBetti_pullback_inj (k := m + 1) (N := N) (d := 5) (by omega))
        rw [hs 5 (by omega), h5] at hle; exact Nat.eq_zero_of_le_zero hle
      exact ⟨(hbij 0 (by omega)).trans h0, (hbij 1 (by omega)).trans h1, (hbij 2 (by omega)).trans h2,
        (hbij 3 (by omega)).trans h3, (hbij 4 (by omega)).trans h4, h5'⟩

end RationalBSOInduction

/-! ### 3. Main Theorems for `H^{≤5}(Gr̃_k(ℝ^N); ℚ)` and `H^{≤k+5}(MSO(k, N); ℚ)` -/

section MainTheorems

private def ratCohEquivRatOfFinrankOne {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (hdim : Module.finrank ℚ V = 1) (v : V) (hv : v ≠ 0) :
    ℚ ≃ₗ[ℚ] V :=
  let f : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  have hinj : Function.Injective f := fun a b h => by
    change a • v = b • v at h
    have : (a - b) • v = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv)
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_self, hdim])).mp hinj
  LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- `H^0(Gr̃_k(ℝ^N); ℚ) ≃ₗ[ℚ] ℚ` (`k ≥ 5`, `N ≥ k + 6`), generated by `1`. -/
def ratCohomology_orientedGr_zero {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ℚ ≃ₗ[ℚ] RatTopCohomology (OrientedGrassmannian k N) 0 := by
  haveI := finiteDimensional_ratCohomology_of_finite_homology (topSSet (OrientedGrassmannian k N)) 0
    (orientedGr_intHomology_finite (by omega) 0)
  have hbij := orientedGr_intTensorRatToRat_bijective (k := k) (N := N) (by omega) 0
  have hdim : Module.finrank ℚ (RatTopCohomology (OrientedGrassmannian k N) 0) = 1 :=
    (LinearEquiv.ofBijective _ hbij).symm.finrank_eq.trans (orientedGr_finrank_ge_five hk hN).1
  have hone : ratCohomologyOne (topSSet (OrientedGrassmannian k N)) ≠ 0 := fun h0 => by
    let F : Stiefel k N := ⟨fun i j => if i.1 = j.1 then 1 else 0, by
      ext a b
      change (∑ i : Fin N, (if i.1 = a.1 then (1 : ℝ) else 0) * (if i.1 = b.1 then 1 else 0)) = if a = b then 1 else 0
      rw [Finset.sum_eq_single ⟨a.1, by omega⟩]; · simp [Fin.ext_iff]
      · intro i _ hi; have : i.1 ≠ a.1 := fun h => hi (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h⟩
    let σ₀ : (topSSet (OrientedGrassmannian k N)) _⦋0⦌ :=
      ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => Quotient.mk _ F, continuous_const⟩
    have hk0 := congrArg (fun x => ratKronecker _ 0 x (intHomologyMk _ 0 ⟨intSimplexChain _ σ₀, trivial⟩)) h0
    rw [map_zero] at hk0
    change ratKroneckerChain _ 0 (ratCochainOne _) (intSimplexChain _ σ₀) = 0 at hk0
    rw [ratKroneckerChain_simplex] at hk0; exact one_ne_zero hk0
  exact ratCohEquivRatOfFinrankOne hdim (ratCohomologyOne _) hone

/-- `H^d(Gr̃_k(ℝ^N); ℚ) = 0` for `d ∈ {1, 2, 3, 5}` (`k ≥ 5`, `N ≥ k + 6`). -/
theorem ratCohomology_orientedGr_vanish {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N)
    {d : ℕ} (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5) :
    Subsingleton (RatTopCohomology (OrientedGrassmannian k N) d) := by
  have := finiteDimensional_ratCohomology_of_finite_homology (topSSet (OrientedGrassmannian k N)) d
    (orientedGr_intHomology_finite (by omega) d)
  have hbij := orientedGr_intTensorRatToRat_bijective (k := k) (N := N) (by omega) d
  have hdim : Module.finrank ℚ (RatTopCohomology (OrientedGrassmannian k N) d) = 0 := by
    rw [(LinearEquiv.ofBijective _ hbij).symm.finrank_eq]
    obtain ⟨_, h1, h2, h3, _, h5⟩ := orientedGr_finrank_ge_five hk hN
    rcases hd with rfl | rfl | rfl | rfl <;> assumption
  exact Module.finrank_zero_iff.mp hdim

/-- `H^4(Gr̃_k(ℝ^N); ℚ) ≃ₗ[ℚ] ℚ` (`k ≥ 5`, `N ≥ k + 6`), generated by `p₁(γ_k)`. -/
def ratCohomology_orientedGr_four {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ℚ ≃ₗ[ℚ] RatTopCohomology (orientedStructure k N).B 4 := by
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  haveI := finiteDimensional_ratCohomology_of_finite_homology (topSSet (orientedStructure k N).B) 4
    (orientedGr_intHomology_finite (by omega) 4)
  have hbij := orientedGr_intTensorRatToRat_bijective (k := k) (N := N) (by omega) 4
  have hdim : Module.finrank ℚ (RatTopCohomology (orientedStructure k N).B 4) = 1 :=
    (LinearEquiv.ofBijective _ hbij).symm.finrank_eq.trans (orientedGr_finrank_ge_five hk hN).2.2.2.2.1
  exact ratCohEquivRatOfFinrankOne hdim
    (intToRatCohomology (topSSet (orientedStructure k N).B) 4 (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1))
    (orientedTaut_p1_intToRat_ne_zero (by omega) (by omega))

/-- Integral Thom class `U ∈ H^k(MSO(k, N); ℤ)` mapped from `1 ∈ H^0(Gr̃_k(ℝ^N); ℤ)`. -/
def msoIntThomClass (k N : ℕ) (hk : 1 ≤ k) : IntTopCohomology (Mθ (orientedStructure k N)) k :=
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  intCohomologyCast (topSSet (Mθ (orientedStructure k N))) (zero_add k)
    (intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
      (orientedStructure k N).continuous_norm (k := 0) (by omega) (intCohomologyOne _))

/-- Integral Thom-Pontryagin class `Φ(p₁(γ_k)) ∈ H^{4+k}(MSO(k, N); ℤ)`. -/
def msoIntThomP1Class (k N : ℕ) : IntTopCohomology (Mθ (orientedStructure k N)) (4 + k) :=
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
    (orientedStructure k N).continuous_norm (k := 4) (by omega)
    (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1)

private def msoRatThomEquiv {k N : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    RatTopCohomology (orientedStructure k N).B j ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (j + k) := by
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  let eInt := intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
    (orientedStructure k N).continuous_norm (k := j) (by omega)
  let e1 := LinearEquiv.ofBijective (intTensorRatToRat (topSSet (orientedStructure k N).B) j)
    (orientedGr_intTensorRatToRat_bijective hk j)
  let e2 := LinearEquiv.ofBijective (intTensorRatToRat (topSSet (Mθ (orientedStructure k N))) (j + k))
    (mso_intTensorRatToRat_bijective hk (j + k))
  exact e1.symm.trans ((mapRatTensorModEquiv eInt).trans e2)

private lemma msoRatThomEquiv_intToRat {k N : ℕ} (hk : 1 ≤ k) (j : ℕ)
    (x : IntTopCohomology (orientedStructure k N).B j) :
    haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
    msoRatThomEquiv hk j (intToRatCohomology _ j x) =
      intToRatCohomology (topSSet (Mθ (orientedStructure k N))) (j + k)
        (intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
          (orientedStructure k N).continuous_norm (k := j) (by omega) x) := by
  have : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  let eInt := intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
    (orientedStructure k N).continuous_norm (k := j) (by omega)
  let e1 : ℚ ⊗[ℤ] IntTopCohomology (orientedStructure k N).B j ≃ₗ[ℚ] RatTopCohomology (orientedStructure k N).B j :=
    LinearEquiv.ofBijective (intTensorRatToRat (topSSet (orientedStructure k N).B) j)
      (orientedGr_intTensorRatToRat_bijective hk j)
  let e2 : ℚ ⊗[ℤ] IntTopCohomology (Mθ (orientedStructure k N)) (j + k) ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (j + k) :=
    LinearEquiv.ofBijective (intTensorRatToRat (topSSet (Mθ (orientedStructure k N))) (j + k))
      (mso_intTensorRatToRat_bijective hk (j + k))
  have hx : intToRatCohomology (topSSet (orientedStructure k N).B) j x = e1 ((1 : ℚ) ⊗ₜ[ℤ] x) := by
    change intToRatCohomology _ j x = (1 : ℚ) • intToRatCohomology _ j x; rw [one_smul]
  change e2 (mapRatTensorModEquiv eInt (e1.symm (intToRatCohomology (topSSet (orientedStructure k N).B) j x))) = _
  rw [hx, e1.symm_apply_apply]
  change intTensorRatToRat _ (j + k) ((1 : ℚ) ⊗ₜ[ℤ] eInt x) = _
  rw [intTensorRatToRat_tmul, one_smul]

theorem ratCohomology_mso_lt {k N : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd1 : 1 ≤ d) (hdk : d < k) :
    Subsingleton (RatTopCohomology (Mθ (orientedStructure k N)) d) := by
  have : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  have : Subsingleton (IntTopCohomology (Mθ (orientedStructure k N)) d) :=
    intThomSpace_lt_subsingleton (orientedStructure k N).tautBundle (orientedTautOrientation k N)
      (orientedStructure k N).continuous_norm hd1 hdk
  have : Subsingleton (RatTenCoh (Mθ (orientedStructure k N)) d) := ⟨fun x y => by
    have hz : ∀ z : RatTenCoh (Mθ (orientedStructure k N)) d, z = 0 := fun z =>
      TensorProduct.induction_on z rfl (fun q a => by rw [Subsingleton.elim a 0, TensorProduct.tmul_zero])
        (fun _ _ h1 h2 => by rw [h1, h2, add_zero])
    rw [hz x, hz y]⟩
  exact (LinearEquiv.ofBijective _ (mso_intTensorRatToRat_bijective hk d)).toEquiv.subsingleton_congr.mp inferInstance

theorem ratCohomology_mso_vanish {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N)
    {d : ℕ} (hd : d = k + 1 ∨ d = k + 2 ∨ d = k + 3 ∨ d = k + 5) :
    Subsingleton (RatTopCohomology (Mθ (orientedStructure k N)) d) := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact (show RatTopCohomology (Mθ (orientedStructure k N)) (1 + k) ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (k + 1) from
      by rw [Nat.add_comm]).toEquiv.subsingleton_congr.mp
      ((msoRatThomEquiv (by omega) 1).toEquiv.subsingleton_congr.mp (ratCohomology_orientedGr_vanish hk hN (Or.inl rfl)))
  · exact (show RatTopCohomology (Mθ (orientedStructure k N)) (2 + k) ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (k + 2) from
      by rw [Nat.add_comm]).toEquiv.subsingleton_congr.mp
      ((msoRatThomEquiv (by omega) 2).toEquiv.subsingleton_congr.mp (ratCohomology_orientedGr_vanish hk hN (Or.inr (Or.inl rfl))))
  · exact (show RatTopCohomology (Mθ (orientedStructure k N)) (3 + k) ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (k + 3) from
      by rw [Nat.add_comm]).toEquiv.subsingleton_congr.mp
      ((msoRatThomEquiv (by omega) 3).toEquiv.subsingleton_congr.mp (ratCohomology_orientedGr_vanish hk hN (Or.inr (Or.inr (Or.inl rfl)))))
  · exact (show RatTopCohomology (Mθ (orientedStructure k N)) (5 + k) ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (k + 5) from
      by rw [Nat.add_comm]).toEquiv.subsingleton_congr.mp
      ((msoRatThomEquiv (by omega) 5).toEquiv.subsingleton_congr.mp (ratCohomology_orientedGr_vanish hk hN (Or.inr (Or.inr (Or.inr rfl)))))

/-- `H^k(MSO(k, N); ℚ) ≃ₗ[ℚ] ℚ` (`k ≥ 5`, `N ≥ k + 6`), generated by `msoIntThomClass k N`. -/
def ratCohomology_mso_k {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ℚ ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) k := by
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  haveI := finiteDimensional_ratCohomology_of_finite_homology (topSSet (Mθ (orientedStructure k N))) k
    (mso_intHomology_finite (by omega) k)
  let e0 := (ratCohomology_orientedGr_zero hk hN).trans (msoRatThomEquiv (k := k) (N := N) (by omega) 0)
  have hdim : Module.finrank ℚ (RatTopCohomology (Mθ (orientedStructure k N)) k) = 1 := by
    have h0k : 0 + k = k := zero_add k
    have := e0.finrank_eq; rw [Module.finrank_self] at this; rw [h0k] at this; exact this.symm
  have hne : intToRatCohomology (topSSet (Mθ (orientedStructure k N))) k (msoIntThomClass k N (by omega)) ≠ 0 := fun h0 => by
    have h0k : intToRatCohomology (topSSet (Mθ (orientedStructure k N))) (0 + k)
        (intThomSpaceIso (orientedStructure k N).tautBundle (orientedTautOrientation k N)
          (orientedStructure k N).continuous_norm (k := 0) (by omega) (intCohomologyOne _)) = 0 := by
      have hcast : ∀ {a b : ℕ} (hab : a = b) (u : IntTopCohomology (Mθ (orientedStructure k N)) a),
          intToRatCohomology _ b (intCohomologyCast _ hab u) = 0 → intToRatCohomology _ a u = 0 := by
        rintro _ _ rfl u hu; exact hu
      exact hcast (zero_add k) _ h0
    have h1 : intToRatCohomology (topSSet (orientedStructure k N).B) 0 (intCohomologyOne _) = 0 :=
      (msoRatThomEquiv (k := k) (N := N) (by omega) 0).injective
        ((msoRatThomEquiv_intToRat (by omega) 0 _).trans (h0k.trans (map_zero _).symm))
    have h2 : ratCohomologyOne (topSSet (OrientedGrassmannian k N)) = 0 := h1
    have h3 : (ratCohomology_orientedGr_zero hk hN) 1 = (ratCohomology_orientedGr_zero hk hN) 0 := by
      change (1 : ℚ) • ratCohomologyOne _ = (0 : ℚ) • ratCohomologyOne _; rw [h2, smul_zero, smul_zero]
    exact one_ne_zero ((ratCohomology_orientedGr_zero hk hN).injective h3)
  exact ratCohEquivRatOfFinrankOne hdim (intToRatCohomology _ k (msoIntThomClass k N (by omega))) hne

/-- `H^{4+k}(MSO(k, N); ℚ) ≃ₗ[ℚ] ℚ` (`k ≥ 5`, `N ≥ k + 6`), generated by `msoIntThomP1Class k N`. -/
def ratCohomology_mso_k_add_4 {k N : ℕ} (hk : 5 ≤ k) (hN : k + 6 ≤ N) :
    ℚ ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure k N)) (4 + k) := by
  haveI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  haveI := finiteDimensional_ratCohomology_of_finite_homology (topSSet (Mθ (orientedStructure k N))) (4 + k)
    (mso_intHomology_finite (by omega) (4 + k))
  let e4 := (ratCohomology_orientedGr_four hk hN).trans (msoRatThomEquiv (k := k) (N := N) (by omega) 4)
  have hdim : Module.finrank ℚ (RatTopCohomology (Mθ (orientedStructure k N)) (4 + k)) = 1 := by
    have := e4.finrank_eq; rw [Module.finrank_self] at this; exact this.symm
  have hne : intToRatCohomology (topSSet (Mθ (orientedStructure k N))) (4 + k) (msoIntThomP1Class k N) ≠ 0 := fun h0 => by
    exact orientedTaut_p1_intToRat_ne_zero (k := k) (N := N) (by omega) (by omega)
      ((msoRatThomEquiv (k := k) (N := N) (by omega) 4).injective
        ((msoRatThomEquiv_intToRat (by omega) 4 _).trans (h0.trans (map_zero _).symm)))
  exact ratCohEquivRatOfFinrankOne hdim (intToRatCohomology _ (4 + k) (msoIntThomP1Class k N)) hne

/-- Concrete non-vacuous sanity check at `k = 5, N = 11`: `H^4(Gr̃_5(ℝ^11); ℚ) ≃ ℚ`,
`H^9(MSO(5, 11); ℚ) ≃ ℚ`, and `H^6(MSO(5, 11); ℚ) = 0`. -/
theorem rationalBSOCohomology_sanity :
    Nonempty (ℚ ≃ₗ[ℚ] RatTopCohomology (orientedStructure 5 11).B 4) ∧
    Nonempty (ℚ ≃ₗ[ℚ] RatTopCohomology (Mθ (orientedStructure 5 11)) 9) ∧
    Subsingleton (RatTopCohomology (Mθ (orientedStructure 5 11)) 6) :=
  ⟨⟨ratCohomology_orientedGr_four le_rfl (by omega)⟩,
   ⟨ratCohomology_mso_k_add_4 le_rfl (by omega)⟩,
   ratCohomology_mso_vanish le_rfl (by omega) (Or.inl rfl)⟩

end MainTheorems

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
