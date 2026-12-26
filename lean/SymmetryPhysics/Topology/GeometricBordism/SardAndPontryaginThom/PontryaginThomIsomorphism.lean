/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomLeftInverse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomTubeHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomFiberHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomFiberSard

/-!
# The Pontryagin–Thom Isomorphism `𝔑_n ≃+ π_{n+k}(MO(k, N))`

Combines the left inverse (`PontryaginThomLeftInverse.lean`), tube expansion and linearization
(`PontryaginThomTubeHomotopy.lean`), fiberwise-injective normal bundle homotopy
(`PontryaginThomFiberHomotopy.lean`), and Easy Sard matrix perturbation
(`PontryaginThomFiberSard.lean`) to prove the Pontryagin–Thom theorem in the stable range
`n + 1 < k`, `n + k + 2 ≤ N`:

1. `pontryaginThomHom_comp_inv`: right inverse `pontryaginThomHom (pontryaginThomInv α) = α`.
2. `pontryaginThomHom_surjective`: surjectivity of `pontryaginThomHom n k N hk hN`.
3. `pontryaginThom_isomorphism`: bijectivity `Function.Bijective (pontryaginThomHom n k N hk hN)`.
4. `pontryaginThomEquiv`: explicit `AddEquiv` `𝔑_n ≃+ π_{n+k}(MO(k, N))` with two-sided inverse
   `pontryaginThomInv n k N`.
5. Concrete sanity check `nontrivial_pi_MO_zero`: `Nontrivial (π_k(MO(k, N)))` for `1 < k` and
   `k + 2 ≤ N` deduced from `ZeroDimBordismNonzero.point_ne_zero` and `pontryaginThomEquiv`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Right Inverse and Surjectivity of `pontryaginThomHom` -/

section RightInverse

private lemma contMDiff_scaled_fderiv_zeroPreimage {n k N : ℕ}
    (h : BallSupportedMO (n + k) k N)
    (T_h : TransverseZeroData h.toContinuousMap Set.univ) (c_scale : ℝ) :
    letI := chartedSpaceZeroPreimage h T_h
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (fun x : ZeroPreimage h => c_scale • fderiv ℝ T_h.fiberVec x.1) := by
  let _ := chartedSpaceZeroPreimage h T_h
  have _ := isManifold_zeroPreimage h T_h
  have hfd_cd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ T_h.fiberVec z) T_h.nbhd :=
    T_h.contDiffOn_fiber.fderiv_of_isOpen (m := ∞) T_h.isOpen_nbhd (by simp)
  have hsmul_cd : ContDiff ℝ ∞
      (fun L : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N) => c_scale • L) :=
    (contDiff_const (c := c_scale)).smul contDiff_id
  intro x₀
  have hx₀D : x₀.1 ∈ T_h.nbhd := T_h.zero_subset ⟨mem_univ _, x₀.2⟩
  have h1 : ContMDiffAt (𝓡 (n + k))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞
      (fun z => c_scale • fderiv ℝ T_h.fiberVec z) x₀.1 :=
    (hsmul_cd.contDiffAt.comp x₀.1 (hfd_cd.contDiffAt (T_h.isOpen_nbhd.mem_nhds hx₀D))).contMDiffAt
  exact h1.comp x₀ (contMDiff_zeroPreimage_val h T_h x₀)

/-- **Right inverse of the Pontryagin–Thom homomorphism:**
`pontryaginThomHom n k N hk hN (pontryaginThomInv n k N α) = α` for all
`α ∈ π_{n+k}(MO(k, N))` whenever `n + 1 < k` and `n + k + 2 ≤ N`. -/
theorem pontryaginThomHom_comp_inv (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (α : PointedHomotopyGroup (n + k) (MO k N) (moBase k N)) :
    pontryaginThomHom n k N hk hN (pontryaginThomInv n k N α) = α := by
  have hN0 : n + k ≤ N := by omega
  have : Nonempty (Fin (n + k)) := fin_nonempty_of_one_le (by omega)
  obtain ⟨f, hf_eq⟩ := exists_ballSupportedMO_of_homotopyClass (n + k) k N α
  obtain ⟨h, hh_eq, ⟨T_h⟩⟩ := exists_transverse_approx_mo f
  have hα : h.homotopyClass = α := hh_eq.trans hf_eq
  rw [← hα, pontryaginThomInv_eq_mk_of_transverse h T_h]
  change pontryaginThomClass n k N hk hN (zeroPreimageManifold h T_h) = h.homotopyClass
  let _ := chartedSpaceZeroPreimage h T_h
  have _ := isManifold_zeroPreimage h T_h
  obtain ⟨T_M⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k)
    (contMDiff_zeroPreimage_val h T_h) (mfderiv_zeroPreimage_val_injective h T_h) Subtype.val_injective
  have hpt : pontryaginThomClass n k N hk hN (zeroPreimageManifold h T_h) = ptHomotopyClass T_M hN0 :=
    pontryaginThomClass_eq_ptHomotopyClass hk hN (s := zeroPreimageManifold h T_h)
      (contMDiff_zeroPreimage_val h T_h) Subtype.val_injective
      (mfderiv_zeroPreimage_val_injective h T_h) T_M
  rw [hpt]
  rcases isEmpty_or_nonempty (ZeroPreimage h) with hEmpty | hNe
  · rw [homotopyClass_eq_zero_of_isEmpty_zeroPreimage h hEmpty]
    exact ptHomotopyClass_of_isEmpty (by omega : 1 ≤ n + k) T_M hN0
  · obtain ⟨ε, c_scale, hε0, hε_lt, hc1, hA_bdy, f_lin, hf_supp, hflin_eq, hh_eq_flin⟩ :=
      exists_linearized_tube_homotopy h T_h hNe T_M
    have hc_pos : 0 < c_scale := lt_of_lt_of_le zero_lt_one hc1
    have hA_inj : ∀ x : ZeroPreimage h,
        ∀ v ∈ normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x,
          (c_scale • fderiv ℝ T_h.fiberVec x.1) v = 0 → v = 0 := fun x v hv h0 => by
      have hfv0 : fderiv ℝ T_h.fiberVec x.1 v = 0 :=
        (smul_eq_zero.mp h0).resolve_left hc_pos.ne'
      exact fderiv_fiberVec_injOn_normal x v hv hfv0
    obtain ⟨L, hL_cont, hL_inj, hL0, hL1⟩ :=
      exists_injective_normal_homotopy_to_padVec hk hN
        (contMDiff_zeroPreimage_val h T_h) (mfderiv_zeroPreimage_val_injective h T_h)
        (contMDiff_scaled_fderiv_zeroPreimage h T_h c_scale) hA_inj
    have hP₀_iff : ∀ (x : ZeroPreimage h) (w : EuclideanSpace ℝ (Fin N)),
        w ∈ Submodule.map (c_scale • fderiv ℝ T_h.fiberVec x.1).toLinearMap
          (normalSubspace n (Subtype.val : ZeroPreimage h → EuclideanSpace ℝ (Fin (n + k))) x) ↔
        (T_h.baseProj x.1 (T_h.zero_subset ⟨mem_univ _, x.2⟩)).1 *ᵥ w = (w : Fin N → ℝ) := fun x w => by
      rw [← fderiv_fiberVec_range_normal x (T_h.zero_subset ⟨mem_univ _, x.2⟩)]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨c_scale • v, Submodule.smul_mem _ _ hv, by simp [map_smul]⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨c_scale⁻¹ • v, Submodule.smul_mem _ _ hv, ?_⟩
        change c_scale • fderiv ℝ T_h.fiberVec x.1 (c_scale⁻¹ • v) = fderiv ℝ T_h.fiberVec x.1 v
        rw [map_smul, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hflin_eq_pt := homotopyClass_eq_ptHomotopyClass_of_normal_homotopy hN0 T_M hε0 hε_lt
      hf_supp hflin_eq hP₀_iff hA_bdy hL_cont hL_inj hL0 hL1
    exact (hh_eq_flin.trans hflin_eq_pt).symm

/-- **Surjectivity of the Pontryagin–Thom homomorphism:**
`pontryaginThomHom n k N hk hN : 𝔑_n(pt) →+ π_{n+k}(MO(k, N))` is surjective for `n + 1 < k` and
`n + k + 2 ≤ N`. -/
theorem pontryaginThomHom_surjective (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    Surjective (pontryaginThomHom n k N hk hN) :=
  Function.RightInverse.surjective (pontryaginThomHom_comp_inv n k N hk hN)

end RightInverse

/-! ### 2. Pontryagin–Thom Isomorphism and Explicit `AddEquiv` -/

section MainTheorem

/-- **Pontryagin–Thom Isomorphism:**
For `n + 1 < k` and `n + k + 2 ≤ N`, the Pontryagin–Thom homomorphism
`pontryaginThomHom n k N hk hN` is a bijection (with explicit two-sided inverse
`pontryaginThomInv n k N`), yielding `𝔑_n ≃+ π_{n+k}(MO(k, N))`. -/
theorem pontryaginThom_isomorphism (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    Function.Bijective (pontryaginThomHom n k N hk hN) :=
  ⟨pontryaginThomHom_injective n k N hk hN, pontryaginThomHom_surjective n k N hk hN⟩

/-- Explicit additive group isomorphism `𝔑_n(pt) ≃+ π_{n+k}(MO(k, N))` (`n + 1 < k`,
`n + k + 2 ≤ N`) with inverse `pontryaginThomInv n k N`. -/
def pontryaginThomEquiv (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    UnorientedBordismGroup n PUnit ≃+
      PointedHomotopyGroup (n + k) (MO k N) (moBase k N) :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  { toFun := pontryaginThomHom n k N hk hN
    invFun := pontryaginThomInv n k N
    left_inv := pontryaginThomInv_comp_hom n k N hk hN
    right_inv := pontryaginThomHom_comp_inv n k N hk hN
    map_add' := (pontryaginThomHom n k N hk hN).map_add }

@[simp] lemma pontryaginThomEquiv_apply (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (x : UnorientedBordismGroup n PUnit) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    pontryaginThomEquiv n k N hk hN x = pontryaginThomHom n k N hk hN x := rfl

@[simp] lemma pontryaginThomEquiv_symm_apply (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (α : PointedHomotopyGroup (n + k) (MO k N) (moBase k N)) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    (pontryaginThomEquiv n k N hk hN).symm α = pontryaginThomInv n k N α := rfl

end MainTheorem

/-! ### 3. Concrete Non-Vacuous Sanity Checks -/

section SanityChecks

/-- Concrete non-vacuous sanity check: for all `1 < k` and `k + 2 ≤ N`, the homotopy group
`π_k(MO(k, N))` is nontrivial, witnessed by the image of `[Unit] ≠ 0 ∈ 𝔑_0(pt)` under
`pontryaginThomEquiv`. -/
theorem nontrivial_pi_MO_zero (k N : ℕ) (hk : 1 < k) (hN : k + 2 ≤ N) :
    Nontrivial (PointedHomotopyGroup (0 + k) (MO k N) (moBase k N)) := by
  let _ : Nontrivial (Fin (0 + k)) := fin_nontrivial_of_two_le (by omega)
  exact ⟨pontryaginThomEquiv.{0} 0 k N hk (by omega)
    (UnorientedBordismGroupK.mk (pointSingularManifold :
      HausdorffSingularManifold.{0} PUnit.{1} (∞ : WithTop ℕ∞) (𝓡 0))), 0,
    pontryaginThomHom_point_ne_zero.{0} k N hk hN⟩

/-- Concrete numerical witness (`n = 0, k = 2, N = 4`): `π_2(MO(2, 4))` is nontrivial. -/
theorem nontrivial_pi_MO_2_4 :
    Nontrivial (PointedHomotopyGroup (0 + 2) (MO 2 4) (moBase 2 4)) :=
  nontrivial_pi_MO_zero 2 4 (by omega) (by omega)

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
