/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.PontryaginBordismInvariance
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomIsomorphism

/-!
# Non-Bounding of `ℝℙ²` and Nontriviality of `𝔑_2` and `π_{2+k}(MO(k, N))`

Combining the unconditional Stiefel–Whitney computation `w_2[ℝℙ²] = 1`
(`SmoothWuAndStiefelWhitney.realProj2_swNumber_values`), Pontryagin's theorem on the vanishing of
Wu-formula Stiefel–Whitney numbers on boundaries (`PontryaginBordismInvariance`), the equivalence
between uncollared and collared smooth bordism (`UncollaredBordismEquiv`), and the
Pontryagin–Thom isomorphism (`PontryaginThomIsomorphism`), this module proves:

1. **`rp2_does_not_bound`:** `swNumber 2 (RealProjManifold 2) [2] = 1`, `ℝℙ²` admits no collared
   smooth null-bordism, `[ℝℙ²] ≠ 0` in `UnorientedBordismGroup 2 PUnit`, and
   `Nontrivial (UnorientedBordismGroup 2 PUnit)`.
2. **`rp2_does_not_bound_uncollared`:** `ℝℙ²` bounds no compact Hausdorff smooth `3`-manifold with
   boundary (with zero collar assumptions), and `[ℝℙ²] ≠ 0` in `UncollaredBordismGroup 2 PUnit`.
3. **Stable homotopy-group nontriviality (`nontrivial_pi_MO_two`, `nontrivial_pi_MO_6_4_8`):**
   transporting `[ℝℙ²] ≠ 0 ∈ 𝔑_2(pt)` across `pontryaginThomEquiv` yields
   `Nontrivial (PointedHomotopyGroup (2 + k) (MO k N) (moBase k N))` for all `3 < k` and
   `k + 4 ≤ N`, and concretely `Nontrivial (PointedHomotopyGroup 6 (MO 4 8) (moBase 4 8))`.
-/

noncomputable section

open Manifold ContDiff
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.SmoothWuAndStiefelWhitney
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism

/-- `T2Space` instance on `(rpSingularManifold n).M` (definitionally `RealProjManifold n`). -/
instance instT2SpaceRpSingularManifold (n : ℕ) : T2Space (rpSingularManifold n).M :=
  inferInstanceAs (T2Space (RealProjManifold n))

/-! ### 1. `ℝℙ²` Does Not Bound -/

/-- `ℝℙ²` admits no collared smooth null-bordism. -/
theorem rp2_does_not_bound_smooth :
    IsEmpty (SmoothBordism (HausdorffSingularManifold.ofSingular (rpSingularManifold 2))
      (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 2))) :=
  ⟨fun B ↦ by
    have h0 : swNumber 2 (RealProjManifold 2) [2] = 0 :=
      pontryagin_sw_numbers_vanish_of_nullbordant 2
        (HausdorffSingularManifold.ofSingular (rpSingularManifold 2)) ⟨B⟩ [2] rfl
    exact one_ne_zero (realProj2_swNumber_values.1.symm.trans h0)⟩

/-- The smooth bordism class `[ℝℙ²]` is nonzero in `UnorientedBordismGroup 2 PUnit`. -/
theorem rp2_class_ne_zero :
    (UnorientedBordismGroupK.mk
      (HausdorffSingularManifold.ofSingular (rpSingularManifold 2)) :
      UnorientedBordismGroup 2 PUnit) ≠ 0 := by
  intro h0
  have hval := congrArg (swNumberHom 2 [2] rfl) h0
  change swNumber 2 (RealProjManifold 2) [2] = swNumberHom 2 [2] rfl 0 at hval
  rw [map_zero] at hval
  exact one_ne_zero (realProj2_swNumber_values.1.symm.trans hval)

/-- **Non-bounding of `ℝℙ²` and nontriviality of `𝔑_2(pt)`:**
1. The Wu-formula Stiefel–Whitney number `w_2[ℝℙ²]` equals `1 ∈ 𝔽₂`;
2. There is no collared smooth null-bordism of `ℝℙ²`;
3. The bordism class `[ℝℙ²]` is nonzero in `UnorientedBordismGroup 2 PUnit`;
4. `UnorientedBordismGroup 2 PUnit` is nontrivial. -/
theorem rp2_does_not_bound :
    swNumber 2 (RealProjManifold 2) [2] = 1 ∧
    IsEmpty (SmoothBordism (HausdorffSingularManifold.ofSingular (rpSingularManifold 2))
      (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 2))) ∧
    (UnorientedBordismGroupK.mk
      (HausdorffSingularManifold.ofSingular (rpSingularManifold 2)) :
      UnorientedBordismGroup 2 PUnit) ≠ 0 ∧
    Nontrivial (UnorientedBordismGroup 2 PUnit) :=
  ⟨realProj2_swNumber_values.1, rp2_does_not_bound_smooth, rp2_class_ne_zero,
    ⟨_, 0, rp2_class_ne_zero⟩⟩

/-- **Uncollared non-bounding of `ℝℙ²`:** `ℝℙ²` is not the boundary of any compact Hausdorff
`C^∞` `3`-manifold with boundary (with no boundary collar assumed in the data). -/
theorem rp2_does_not_bound_uncollared :
    IsEmpty (UncollaredSmoothBordism
      (HausdorffSingularManifold.ofSingular (rpSingularManifold 2))
      (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 2))) :=
  ⟨fun U ↦ rp2_does_not_bound_smooth.false U.exists_smoothBordism.some⟩

/-- The uncollared bordism class `[ℝℙ²]` is nonzero in `UncollaredBordismGroup 2 PUnit`. -/
theorem rp2_uncollared_class_ne_zero :
    (UncollaredBordismGroup.mk
      (HausdorffSingularManifold.ofSingular (rpSingularManifold 2)) :
      UncollaredBordismGroup 2 PUnit) ≠ 0 := by
  intro h0
  have hval := congrArg (uncollaredSwNumberHom 2 [2] rfl) h0
  change swNumber 2 (RealProjManifold 2) [2] = uncollaredSwNumberHom 2 [2] rfl 0 at hval
  rw [map_zero] at hval
  exact one_ne_zero (realProj2_swNumber_values.1.symm.trans hval)

/-- `UncollaredBordismGroup 2 PUnit` is nontrivial. -/
theorem nontrivial_uncollaredBordismGroup_two :
    Nontrivial (UncollaredBordismGroup 2 PUnit) :=
  ⟨_, 0, rp2_uncollared_class_ne_zero⟩

/-! ### 2. Nontriviality of `π_{2+k}(MO(k, N))` via the Pontryagin–Thom Isomorphism -/

/-- For every `k` and `N` in the stable range `3 < k`, `k + 4 ≤ N`, the homotopy group
`π_{2 + k}(MO(k, N))` is nontrivial, witnessed by the image of `[ℝℙ²] ≠ 0 ∈ 𝔑_2(pt)` under
`pontryaginThomEquiv`. -/
theorem nontrivial_pi_MO_two (k N : ℕ) (hk : 3 < k) (hN : k + 4 ≤ N) :
    Nontrivial (PointedHomotopyGroup (2 + k) (MO k N) (moBase k N)) := by
  have : Nontrivial (Fin (2 + k)) := fin_nontrivial_of_two_le (by omega)
  refine ⟨pontryaginThomEquiv.{0} 2 k N hk (by omega)
    (UnorientedBordismGroupK.mk
      (HausdorffSingularManifold.ofSingular (rpSingularManifold.{0} 2))),
    0, fun h0 ↦ rp2_class_ne_zero.{0} ?_⟩
  have h0' : pontryaginThomHom.{0} 2 k N hk (by omega)
      (UnorientedBordismGroupK.mk
        (HausdorffSingularManifold.ofSingular (rpSingularManifold.{0} 2))) =
      pontryaginThomHom.{0} 2 k N hk (by omega) 0 := by
    rw [map_zero]; exact h0
  exact pontryaginThomHom_injective.{0} 2 k N hk (by omega) h0'

/-- Concrete witness (`n = 2, k = 4, N = 8`): `π_6(MO(4, 8))` is nontrivial. -/
theorem nontrivial_pi_MO_6_4_8 :
    Nontrivial (PointedHomotopyGroup 6 (MO 4 8) (moBase 4 8)) :=
  nontrivial_pi_MO_two 4 8 (by omega) (by omega)

end SymmetryPhysics.Topology.GeometricBordism
