/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.BSpinLowCohomology
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinInduceSetup

/-!
# Low-Degree Mod-2 Cohomology of `MSpin`: `H^*(MSpin; 𝔽₂) ≅ 𝒜 ⊗_{𝒜(1)} 𝔽₂` Below Degree `8`

Combines the low-degree cohomology calculation of `BSpin(k, N, m)` (`bSpin_low_cohomology` in
`BSpinLowCohomology`) with the Thom-space change-of-rings homomorphism (`mspinA1InduceHom` in
`MSpinInduceSetup`) to establish the stable `𝒜`-module isomorphism

`H̃^{*+k}(Mθ (spinStructure k N m); 𝔽₂) ≅ 𝒜 ⊗_{𝒜(1)} 𝔽₂`

in all degrees `t < 8` for `8 ≤ k` and `k + 10 ≤ N` (`mspin_cohomology_iso_induceA1_below_eight`),
together with exact low-degree `𝔽₂`-dimensions `1, 0, 0, 0, 1, 0, 1, 1` for `t = 0..7`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology

open SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.SteenrodA1Algebra

/-- Canonical left `𝒜`-module map
`(𝒜 ⊗_{𝒜(1)} 𝔽₂)_t →ₗ[ZMod 2] H̃^{t+k}(Mθ (spinStructure k N m); 𝔽₂)`
sending `a ⊗ 1 ↦ a • U_Spin` in the stable range `2 ≤ k`, `k + 4 ≤ N` (and `0` outside). -/
def mspinA1InduceMap (k N m t : ℕ) :
    (induceA1ToA trivialA1Module).carrier t →ₗ[ZMod 2]
      topRelCohomology (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)} (t + k) :=
  if h : 2 ≤ k ∧ k + 4 ≤ N then
    (mspinA1InduceHom k N m
      (bSpin_w1_eq_zero (k := k) (N := N) (m := m) (by omega) (by omega))
      (bSpin_w2_eq_zero (k := k) (N := N) (m := m) h.1 h.2)).toFun t
  else 0

lemma mspinA1InduceMap_eq_hom {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) (t : ℕ) :
    mspinA1InduceMap k N m t =
      (mspinA1InduceHom k N m
        (bSpin_w1_eq_zero (k := k) (N := N) (m := m) (by omega) (by omega))
        (bSpin_w2_eq_zero (k := k) (N := N) (m := m) hk hN)).toFun t :=
  dif_pos ⟨hk, hN⟩

/-- `mspinA1InduceMap` sends the degree-`0` generator `1 ⊗ 1` to the Thom class `U_Spin`. -/
theorem mspinA1InduceMap_one {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    letI : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
    mspinA1InduceMap k N m 0 induceTrivialOne =
      thomSpaceClass (spinStructure k N m).tautBundle (spinStructure k N m).continuous_norm := by
  let _ : CompactSpace (spinStructure k N m).B := instCompactSpacePrincipalClassifyingSpace
  rw [mspinA1InduceMap_eq_hom hk hN 0]
  exact thomA1InduceHom_one (spinStructure k N m).tautBundle (spinStructure k N m).continuous_norm _ _

/-- Global `𝒜`-linearity of `mspinA1InduceMap` in all degrees `p, t : ℕ` (`2 ≤ k`, `k + 4 ≤ N`). -/
theorem mspinA1InduceMap_actA {k N m : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N)
    (p t : ℕ) (a : steenrodDeg p) (x : (induceA1ToA trivialA1Module).carrier t) :
    mspinA1InduceMap k N m (t + p) ((induceA1ToA trivialA1Module).actA p t a x) =
      relCohomologyCast (topSSet (Mθ (spinStructure k N m)))
        (subspaceSubcomplex (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)})
        (by omega : t + k + p = t + p + k)
        (topRelSteenrodAct (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)}
          p (t + k) a (mspinA1InduceMap k N m t x)) := by
  rw [mspinA1InduceMap_eq_hom hk hN (t + p), mspinA1InduceMap_eq_hom hk hN t]
  exact (mspinA1InduceHom k N m
    (bSpin_w1_eq_zero (k := k) (N := N) (m := m) (by omega) (by omega))
    (bSpin_w2_eq_zero (k := k) (N := N) (m := m) hk hN)).map_actA p t a x

/-- **Main Theorem (`H^*(MSpin; 𝔽₂) ≅ 𝒜 ⊗_{𝒜(1)} 𝔽₂` below degree `8`):**
In the stable range (`k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`), the canonical left `𝒜`-module map
`mspinA1InduceMap k N m t : (induceA1ToA trivialA1Module).carrier t →ₗ[ZMod 2]
    topRelCohomology (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)} (t + k)`
sending `a ⊗ 1 ↦ a • U_Spin` is bijective for every `t < 8` and commutes with the `𝒜`-action
in degrees `p + t < 8`. -/
theorem mspin_cohomology_iso_induceA1_below_eight
    (k N m : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (_hm : 8 ≤ m) :
    (∀ t < 8, Function.Bijective (mspinA1InduceMap k N m t)) ∧
    (∀ p t, p + t < 8 → ∀ (a : steenrodDeg p) (x : (induceA1ToA trivialA1Module).carrier t),
      mspinA1InduceMap k N m (t + p) ((induceA1ToA trivialA1Module).actA p t a x) =
        relCohomologyCast (topSSet (Mθ (spinStructure k N m)))
          (subspaceSubcomplex (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)})
          (by omega : t + k + p = t + p + k)
          (topRelSteenrodAct (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)}
            p (t + k) a (mspinA1InduceMap k N m t x))) := by
  have hlow := bSpin_low_cohomology (k := k) (N := N) (m := m) hk hN
  refine ⟨fun t ht => ?_, fun p t _ a x => mspinA1InduceMap_actA (by omega) (by omega) p t a x⟩
  rw [mspinA1InduceMap_eq_hom (by omega) (by omega) t]
  exact mspinA1InduceMap_bijective_of_bSpin_low k N m
    (bSpin_w1_eq_zero (k := k) (N := N) (m := m) (by omega) (by omega))
    (bSpin_w2_eq_zero (k := k) (N := N) (m := m) (by omega) (by omega))
    hlow.1 hlow.2.1 hlow.2.2.1 hlow.2.2.2.1 hlow.2.2.2.2.1 hlow.2.2.2.2.2.1
    hlow.2.2.2.2.2.2.1 hlow.2.2.2.2.2.2.2 t ht

/-- Exact `𝔽₂`-dimensions of `H̃^{t+k}(MSpin(k, N, m); 𝔽₂)` for `t = 0..7`:
`1, 0, 0, 0, 1, 0, 1, 1`. -/
theorem mspin_cohomology_finrank_below_eight {k N m : ℕ} (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) :
    let H := fun t => topRelCohomology (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)} (t + k)
    Module.finrank (ZMod 2) (H 0) = 1 ∧ Module.finrank (ZMod 2) (H 1) = 0 ∧
    Module.finrank (ZMod 2) (H 2) = 0 ∧ Module.finrank (ZMod 2) (H 3) = 0 ∧
    Module.finrank (ZMod 2) (H 4) = 1 ∧ Module.finrank (ZMod 2) (H 5) = 0 ∧
    Module.finrank (ZMod 2) (H 6) = 1 ∧ Module.finrank (ZMod 2) (H 7) = 1 := by
  have hbij := (mspin_cohomology_iso_induceA1_below_eight k N m hk hN hm).1
  have hdim : ∀ t < 8,
      Module.finrank (ZMod 2)
        (topRelCohomology (Mθ (spinStructure k N m)) {mthetaBase (spinStructure k N m)} (t + k)) =
      Module.finrank (ZMod 2) ((induceA1ToA trivialA1Module).carrier t) := fun t ht =>
    (LinearEquiv.ofBijective (mspinA1InduceMap k N m t) (hbij t ht)).finrank_eq.symm
  have hr := finrank_induceTrivial_below_eight
  exact ⟨(hdim 0 (by decide)).trans hr.1, (hdim 1 (by decide)).trans hr.2.1,
    (hdim 2 (by decide)).trans hr.2.2.1, (hdim 3 (by decide)).trans hr.2.2.2.1,
    (hdim 4 (by decide)).trans hr.2.2.2.2.1, (hdim 5 (by decide)).trans hr.2.2.2.2.2.1,
    (hdim 6 (by decide)).trans hr.2.2.2.2.2.2.1, (hdim 7 (by decide)).trans hr.2.2.2.2.2.2.2⟩

/-- Concrete non-vacuous sanity check at `k = 8, N = 18, m = 8`: the `MSpin` map is bijective in
degrees `0, 4, 6, 7`, sends `1 ⊗ 1` to the nonzero Thom class `U_Spin`, and yields exact
dimensions `1, 0, 1` in shifted degrees `4, 5, 7`. -/
theorem mspinCohomology_sanity :
    Function.Bijective (mspinA1InduceMap 8 18 8 4) ∧
    Function.Bijective (mspinA1InduceMap 8 18 8 6) ∧
    Function.Bijective (mspinA1InduceMap 8 18 8 7) ∧
    mspinA1InduceMap 8 18 8 0 induceTrivialOne ≠ 0 ∧
    Module.finrank (ZMod 2)
      (topRelCohomology (Mθ (spinStructure 8 18 8)) {mthetaBase (spinStructure 8 18 8)} (4 + 8)) = 1 ∧
    Module.finrank (ZMod 2)
      (topRelCohomology (Mθ (spinStructure 8 18 8)) {mthetaBase (spinStructure 8 18 8)} (5 + 8)) = 0 ∧
    Module.finrank (ZMod 2)
      (topRelCohomology (Mθ (spinStructure 8 18 8)) {mthetaBase (spinStructure 8 18 8)} (7 + 8)) = 1 := by
  have hmain := (mspin_cohomology_iso_induceA1_below_eight 8 18 8 (by decide) (by decide) (by decide)).1
  have hdim := mspin_cohomology_finrank_below_eight (k := 8) (N := 18) (m := 8) (by decide) (by decide) (by decide)
  have h1ne : mspinA1InduceMap 8 18 8 0 induceTrivialOne ≠ 0 := fun h0 => by
    have htriv : induceTrivialOne = 0 := (hmain 0 (by decide)).1 (h0.trans (map_zero _).symm)
    exact mspinInduceSetup_sanity.2.2.2 (by rw [htriv, map_zero])
  exact ⟨hmain 4 (by decide), hmain 6 (by decide), hmain 7 (by decide), h1ne,
    hdim.2.2.2.2.1, hdim.2.2.2.2.2.1, hdim.2.2.2.2.2.2.2⟩

end SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology
