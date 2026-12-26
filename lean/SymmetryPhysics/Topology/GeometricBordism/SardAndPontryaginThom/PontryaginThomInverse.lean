/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HomotopyPreimageBordism

/-!
# Pontryagin–Thom Inverse Map `π_{n+k}(MO(k, N)) → 𝔑_n`

Combines the zero-section transversality theorems (`ZeroSectionTransversality.lean`), the smooth
preimage manifold construction (`ZeroPreimageManifold.lean`), and the collared homotopy bordism
(`HomotopyPreimageBordism.lean`) to define the Pontryagin–Thom inverse map:

1. `zeroPreimageManifold_bordant_of_homotopyClass_eq`: transverse ball-supported maps representing
   the same pointed homotopy class have smoothly bordant zero-section preimages.
2. `pontryaginThomInv`: well-defined map
   `PointedHomotopyGroup (n + k) (MO k N) (moBase k N) → UnorientedBordismGroup n PUnit`.
3. `pontryaginThomInv_eq_mk_of_transverse`: direct evaluation on any ball-supported transverse map.
4. Concrete sanity checks:
   - The constant basepoint map `ℝ^{n+k} → {∞}` is vacuously transverse with empty preimage and
     maps to `0 ∈ UnorientedBordismGroup n PUnit` (`pontryaginThomInv_constBase`,
     `pontryaginThomInv_zero`).
   - Non-vacuous concrete witness (`n = 0, k = 1, N = 1`): `pointTestMap : BallSupportedMO 1 1 1`
     is transverse to the zero section with singleton preimage `{0}` and satisfies
     `pontryaginThomInv 0 1 1 pointTestMap.homotopyClass = UnorientedBordismGroupK.mk pointSingularManifold`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Well-Defined Pontryagin–Thom Inverse Map -/

section PontryaginThomInv

/-- Two ball-supported transverse maps representing the same pointed homotopy class in
`π_{n+k}(MO(k, N))` have smoothly bordant zero-section preimages. -/
theorem zeroPreimageManifold_bordant_of_homotopyClass_eq {n k N : ℕ}
    {h₀ h₁ : BallSupportedMO (n + k) k N}
    (T₀ : TransverseZeroData h₀.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toContinuousMap Set.univ)
    (heq : h₀.homotopyClass = h₁.homotopyClass) :
    SmoothBordant (zeroPreimageManifold h₀ T₀) (zeroPreimageManifold h₁ T₁) := by
  obtain ⟨R, H, _, hH0, hH1, hHR⟩ := exists_ballSupported_homotopy_of_eq heq
  obtain ⟨G, hGL, hGR, hGRball, ⟨TG⟩⟩ := exists_transverse_homotopy_mo T₀ T₁ H hH0 hH1 hHR
  exact ⟨transverseHomotopyBordism hGL hGR hGRball TG⟩

/-- **Pontryagin–Thom inverse map**
`π_{n+k}(MO(k, N)) → 𝔑_n`: lifts a class to a ball-supported map, perturbs it to be smooth and
transverse to the zero section, and takes the unoriented bordism class of its compact `n`-manifold
preimage. -/
def pontryaginThomInv (n k N : ℕ) :
    PointedHomotopyGroup (n + k) (MO k N) (moBase k N) → UnorientedBordismGroup n PUnit :=
  fun α =>
    let f := Classical.choose (exists_ballSupportedMO_of_homotopyClass (n + k) k N α)
    let hT := Classical.choose_spec (exists_transverse_approx_mo f)
    let h := Classical.choose (exists_transverse_approx_mo f)
    UnorientedBordismGroupK.mk (zeroPreimageManifold h (Classical.choice hT.2))

/-- For any ball-supported transverse map `h` with witness `T`, `pontryaginThomInv` evaluates
directly on `h.homotopyClass` to the bordism class of `zeroPreimageManifold h T`. -/
theorem pontryaginThomInv_eq_mk_of_transverse {n k N : ℕ}
    (h : BallSupportedMO (n + k) k N) (T : TransverseZeroData h.toContinuousMap Set.univ) :
    pontryaginThomInv n k N h.homotopyClass =
      UnorientedBordismGroupK.mk (zeroPreimageManifold h T) := by
  unfold pontryaginThomInv
  set f := Classical.choose (exists_ballSupportedMO_of_homotopyClass (n + k) k N h.homotopyClass)
  have hf : f.homotopyClass = h.homotopyClass :=
    Classical.choose_spec (exists_ballSupportedMO_of_homotopyClass (n + k) k N h.homotopyClass)
  set h' := Classical.choose (exists_transverse_approx_mo f)
  have hh' := Classical.choose_spec (exists_transverse_approx_mo f)
  exact Quotient.sound (zeroPreimageManifold_bordant_of_homotopyClass_eq
    (Classical.choice hh'.2) T (hh'.1.trans hf))

end PontryaginThomInv

/-! ### 2. Concrete Sanity Checks -/

section SanityChecks

private lemma moBase_not_mem_zeroSection {k N : ℕ} : moBase k N ∉ zeroSection k N := by
  rintro ⟨P, hP⟩
  have h0 : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm
  simp at h0

/-- The constant basepoint map `ℝ^m → {∞}` is vacuously transverse to the zero section. -/
def constBase_transverseZeroData (m k N : ℕ) :
    TransverseZeroData (BallSupportedMO.constBase m k N).toContinuousMap Set.univ where
  nbhd := ∅
  isOpen_nbhd := isOpen_empty
  zero_subset := fun _ ⟨_, hxz⟩ => absurd hxz moBase_not_mem_zeroSection
  baseProj := fun _ h => h.elim
  baseEmb := fun _ => 0
  fiberVec := fun _ => 0
  baseEmb_eq := fun _ h => h.elim
  eq_mkMO := fun _ h => h.elim
  fiberVec_mem := fun _ h => h.elim
  fiberVec_norm_lt := fun _ h => h.elim
  contDiffOn_base := contDiffOn_const
  contDiffOn_fiber := contDiffOn_const
  transverse := fun _ _ hxz => absurd hxz moBase_not_mem_zeroSection

theorem isEmpty_zeroPreimage_constBase (m k N : ℕ) :
    IsEmpty (ZeroPreimage (BallSupportedMO.constBase m k N)) :=
  ⟨fun ⟨_, hxz⟩ => moBase_not_mem_zeroSection hxz⟩

/-- **Sanity Check 1**: the constant basepoint map `ℝ^{n+k} → {∞}` maps to `0 ∈ 𝔑_n`. -/
theorem pontryaginThomInv_constBase (n k N : ℕ) :
    pontryaginThomInv n k N (BallSupportedMO.constBase (n + k) k N).homotopyClass = 0 := by
  rw [pontryaginThomInv_eq_mk_of_transverse _ (constBase_transverseZeroData (n + k) k N)]
  have hEmpty : IsEmpty (ZeroPreimage (BallSupportedMO.constBase (n + k) k N)) :=
    isEmpty_zeroPreimage_constBase (n + k) k N
  refine Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    { toEquiv :=
        { toFun := fun x => (hEmpty.false x).elim
          invFun := fun e => e.elim
          left_inv := fun x => (hEmpty.false x).elim
          right_inv := fun e => e.elim }
      contMDiff_toFun := fun x => (hEmpty.false x).elim
      contMDiff_invFun := fun e => e.elim }
    (fun x => (hEmpty.false x).elim)⟩

/-- **Sanity Check 1 (pointed homotopy group zero)**: `pontryaginThomInv n k N 0 = 0` (`1 ≤ n + k`). -/
theorem pontryaginThomInv_zero (n k N : ℕ) [Nonempty (Fin (n + k))] :
    pontryaginThomInv n k N 0 = 0 := by
  have h0 : (BallSupportedMO.constBase (n + k) k N).homotopyClass = 0 :=
    homotopyGroupClassOfBallSupport_const_eq_zero (n + k) (moBase k N) 1
  rw [← h0]; exact pontryaginThomInv_constBase n k N

/-- **Sanity Check 2 (non-vacuous concrete witness, `n = 0, k = 1, N = 1`)**: the map
`x ↦ mkMO 1 x : ℝ¹ → MO(1, 1)` is ball-supported and transverse to the zero section with singleton
preimage `{0}`, and `pontryaginThomInv 0 1 1` sends its class to `[pointSingularManifold]`. -/
private def grPointOne : Grassmannian 1 1 :=
  ⟨1, Matrix.transpose_one, Matrix.one_mul 1, by simp [Matrix.trace, Matrix.diag]⟩

private lemma grProjVec_pointOne (x : EuclideanSpace ℝ (Fin 1)) : grProjVec grPointOne x = x :=
  grProjVec_eq_self (by change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (x : Fin 1 → ℝ) = _; simp)

def pointTestMap : BallSupportedMO 1 1 1 where
  toContinuousMap := ⟨(fun p : Grassmannian 1 1 × EuclideanSpace ℝ (Fin 1) => mkMO p.1 p.2) ∘
      fun x => (grPointOne, x),
    (continuous_mkMO 1 1).comp (continuous_const.prodMk continuous_id)⟩
  radius := 1
  radius_pos := zero_lt_one
  support_ball := fun x hx => by
    have hge : 1 ≤ ‖x‖ := by
      have hnot : ¬ dist x 0 < 1 := hx; simpa [dist_zero_right] using hnot
    change mkMO grPointOne x = moBase 1 1
    exact mkMO_of_one_le_norm (by rw [grProjVec_pointOne]; exact hge)

def pointTestMap_transverse : TransverseZeroData pointTestMap.toContinuousMap Set.univ where
  nbhd := Metric.ball 0 1
  isOpen_nbhd := Metric.isOpen_ball
  zero_subset := fun x ⟨_, hx⟩ => by
    have hx0 : x = 0 := by
      change mkMO grPointOne x ∈ zeroSection 1 1 at hx
      rwa [mkMO_mem_zeroSection_iff, grProjVec_pointOne] at hx
    simp [hx0]
  baseProj := fun _ _ => grPointOne
  baseEmb := fun _ => grEmbed 1 1 grPointOne
  fiberVec := id
  baseEmb_eq := fun _ _ => rfl
  eq_mkMO := fun _ _ => rfl
  fiberVec_mem := fun x _ => by change (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (x : Fin 1 → ℝ) = _; simp
  fiberVec_norm_lt := fun x hx => by simpa [Metric.mem_ball, dist_zero_right] using hx
  contDiffOn_base := contDiffOn_const
  contDiffOn_fiber := contDiffOn_id
  transverse := fun x _ hxz => by
    have hx0 : x = 0 := by
      change mkMO grPointOne x ∈ zeroSection 1 1 at hxz
      rwa [mkMO_mem_zeroSection_iff, grProjVec_pointOne] at hxz
    refine ⟨by simp [hx0], fun _ e _ => ?_⟩
    have hlin : tautProjCLM e ∘ (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
        tautProjCLM e := rfl
    rw [hlin, (tautProjCLM e).hasFDerivAt.fderiv]
    intro y; refine ⟨y, ?_⟩
    ext i; rw [Subsingleton.elim i 0]
    have he0 : e (Sum.inl 0) = 0 := Subsingleton.elim _ _
    change y (e (Sum.inl 0)) = y 0; rw [he0]

theorem pontryaginThomInv_pointTestMap :
    pontryaginThomInv 0 1 1 pointTestMap.homotopyClass =
      UnorientedBordismGroupK.mk pointSingularManifold := by
  have heval := pontryaginThomInv_eq_mk_of_transverse (n := 0) (k := 1) (N := 1)
    pointTestMap pointTestMap_transverse
  rw [heval]
  have hzero_mem : pointTestMap.toContinuousMap 0 ∈ zeroSection 1 1 := by
    change mkMO grPointOne 0 ∈ zeroSection 1 1
    rw [mkMO_mem_zeroSection_iff, grProjVec_pointOne]
  have huniq : ∀ x : ZeroPreimage pointTestMap, x = ⟨0, hzero_mem⟩ := fun ⟨x, hx⟩ => by
    apply Subtype.ext
    change mkMO grPointOne x ∈ zeroSection 1 1 at hx
    rwa [mkMO_mem_zeroSection_iff, grProjVec_pointOne] at hx
  refine Quotient.sound ⟨SmoothBordism.ofDiffeomorph
    { toEquiv :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨0, hzero_mem⟩
          left_inv := fun x => (huniq x).symm
          right_inv := fun () => rfl }
      contMDiff_toFun := contMDiff_const
      contMDiff_invFun := contMDiff_const }
    (fun _ => rfl)⟩

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
