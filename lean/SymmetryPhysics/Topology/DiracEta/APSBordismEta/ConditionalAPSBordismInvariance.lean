/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.DiracEta.APSBordismEta.SpectralFlowReducedEta
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.LocalIndexDensityVanishing
import SymmetryPhysics.Topology.DiracEta.APSBordismEta.ConcreteReducedEtaValues

/-!
# Explicitly Conditional Atiyah–Patodi–Singer (`APS`) Bordism Invariance of `(η + h)/2 mod ℤ`

**Important Scope Notice:** The analytic elliptic boundary-value PDE proof of the
Atiyah–Patodi–Singer index theorem on arbitrary compact Riemannian manifolds with boundary remains
open in this library. Every theorem in this file that invokes `APSBoundaryIndexHypothesis` is
therefore **explicitly conditional**, and its declaration name carries the `conditional_` prefix.

## Main Results
1. **`APSBoundaryIndexHypothesis`:** structured statement of the full APS index theorem
   `(bulkDiracIndex W : ℝ) = localIndexIntegral W - ξ(∂W)`, keeping `localIndexIntegral W`
   explicitly in the general formula.
2. **`conditional_aps_xi_mod_int_eq_localIndex`:** proves `ξ(∂W) ≡ localIndexIntegral W (mod ℤ)`
   for every compact bulk manifold `W`, keeping the bulk local index-density integral.
3. **`conditional_aps_xi_bordism_invariant_of_zero_localIndex` & `conditional_aps_xi_bordism_hom`:**
   proves that whenever `localIndexIntegral W = 0` for every bulk bordism `W` (for example,
   flat-bundle differences `ch(0) - rk(E) = 0`, `(4k + 2)`-dimensional `Spin-ℤ_m` bordisms, or
   odd-dimensional `Pin^±` bordisms, whose local densities vanish unconditionally by
   `LocalIndexDensityVanishing`), `ξ mod ℤ` is a genuine bordism homomorphism
   `BordismGroup D →+ AddCircle (1 : ℝ)`.
4. **`conditional_aps_flat_bundle_rho_bordism_invariant`:** proves that even when the untwisted
   local index integral is nonzero, the flat-bundle difference `ρ(M) = ξ_E(M) - rk(E) ξ_1(M) mod ℤ`
   is a bordism invariant.
5. **`conditional_aps_nonzero_localIndex_counterexample`:** formal example showing that the
   vanishing-density hypothesis cannot be dropped (no Riemannian manifold with boundary is
   constructed; only the index-density number `-1/8` from Fubini–Study `ℂℙ²(c)` is proved from
   geometry, while `ClosedMfd` and `BulkMfd` are formal integers consistent with
   `APSBoundaryIndexHypothesis`).
6. **`conditional_aps_rp5_rp4_rp2_bordism_detectors`:** proves conditionally on
   `APSBoundaryIndexHypothesis` and vanishing local index density that `ξ mod ℤ` forces the
   bordism order to be divisible by `16` on `ℝℙ⁵` (`Spin-ℤ₄`), `16` on `ℝℙ⁴` (`Pin⁺`), `8` on
   `ℝℙ²` (`Pin⁻`), `9` on `L₅(3; 1, 1, 1)`, and `5` on `L₅(5; 1, 1, 1)`, together with
   integer-indexed formal data consistent with the hypothesis (no geometric bulk bordisms `W` are
   constructed).
-/

namespace SymmetryPhysics.Topology.DiracEta.APSBordismEta

open SymmetryPhysics.Topology.Hirzebruch
open SymmetryPhysics.Topology.Curvature4D
open SymmetryPhysics.Topology.VanDerBlij
open SymmetryPhysics.Topology.InhomogeneousLensSpace5D
open SymmetryPhysics.Topology.RP4PinPlusDiracEta
open SymmetryPhysics.Topology.RP2PinMinusDiracEta

noncomputable section

/-! ## Part 1: Structured Bordism Data and `APSBoundaryIndexHypothesis` -/

/-- Structured geometric-spectral data for a bordism theory equipped with closed manifolds,
compact bulk manifolds with boundary, disjoint union, orientation reversal, boundary Dirac
spectral invariants `(η, h)`, bulk local index-density integral `∫_W Â(R) ∧ ch(F)`, and bulk
APS Fredholm index `ind(D_W) ∈ ℤ`. -/
structure APSBordismData where
  ClosedMfd : Type
  BulkMfd : Type
  emptyMfd : ClosedMfd
  disjointUnion : ClosedMfd → ClosedMfd → ClosedMfd
  revOrientation : ClosedMfd → ClosedMfd
  boundary : BulkMfd → ClosedMfd
  eta : ClosedMfd → ℝ
  zeroDim : ClosedMfd → ℕ
  localIndexIntegral : BulkMfd → ℝ
  bulkDiracIndex : BulkMfd → ℤ
  eta_empty : eta emptyMfd = 0
  zeroDim_empty : zeroDim emptyMfd = 0
  eta_union : ∀ M₁ M₂, eta (disjointUnion M₁ M₂) = eta M₁ + eta M₂
  zeroDim_union : ∀ M₁ M₂, zeroDim (disjointUnion M₁ M₂) = zeroDim M₁ + zeroDim M₂
  eta_rev : ∀ M, eta (revOrientation M) = -eta M
  zeroDim_rev : ∀ M, zeroDim (revOrientation M) = zeroDim M

namespace APSBordismData

/-- Reduced `η`-invariant `ξ(M) = (η(M) + h(M)) / 2` on a closed manifold `M`. -/
def xi (D : APSBordismData) (M : D.ClosedMfd) : ℝ := reducedEta (D.eta M) (D.zeroDim M)

/-- Mod-`ℤ` reduced `η`-invariant `ξ(M) mod ℤ ∈ AddCircle (1 : ℝ)`. -/
def xiModInt (D : APSBordismData) (M : D.ClosedMfd) : AddCircle (1 : ℝ) :=
  reducedEtaModInt (D.eta M) (D.zeroDim M)

/-- `n`-fold disjoint union `M ⊔ ... ⊔ M`. -/
def iterUnion (D : APSBordismData) : ℕ → D.ClosedMfd → D.ClosedMfd
  | 0, _ => D.emptyMfd
  | n + 1, M => D.disjointUnion M (D.iterUnion n M)

/-- `M` bounds a compact bulk manifold `W`. -/
def IsNullBordant (D : APSBordismData) (M : D.ClosedMfd) : Prop :=
  ∃ W : D.BulkMfd, D.boundary W = M

/-- `M₁` is bordant to `M₂` via a compact bulk manifold `W` with `∂W = M₁ ⊔ (-M₂)`. -/
def IsBordant (D : APSBordismData) (M₁ M₂ : D.ClosedMfd) : Prop :=
  ∃ W : D.BulkMfd, D.boundary W = D.disjointUnion M₁ (D.revOrientation M₂)

theorem xi_empty (D : APSBordismData) : D.xi D.emptyMfd = 0 := by
  simp [xi, reducedEta, D.eta_empty, D.zeroDim_empty]

theorem xiModInt_empty (D : APSBordismData) : D.xiModInt D.emptyMfd = 0 := by
  change (D.xi D.emptyMfd : AddCircle (1 : ℝ)) = 0
  rw [xi_empty]; rfl

theorem xi_union (D : APSBordismData) (M₁ M₂ : D.ClosedMfd) :
    D.xi (D.disjointUnion M₁ M₂) = D.xi M₁ + D.xi M₂ := by
  simp only [xi, reducedEta, D.eta_union, D.zeroDim_union, Nat.cast_add]; ring

theorem xiModInt_union (D : APSBordismData) (M₁ M₂ : D.ClosedMfd) :
    D.xiModInt (D.disjointUnion M₁ M₂) = D.xiModInt M₁ + D.xiModInt M₂ := by
  change (D.xi (D.disjointUnion M₁ M₂) : AddCircle (1 : ℝ)) =
    (D.xi M₁ : AddCircle (1 : ℝ)) + (D.xi M₂ : AddCircle (1 : ℝ))
  rw [xi_union, QuotientAddGroup.mk_add]

theorem xi_rev (D : APSBordismData) (M : D.ClosedMfd) :
    D.xi (D.revOrientation M) = -D.xi M + (D.zeroDim M : ℝ) := by
  simp only [xi, reducedEta, D.eta_rev, D.zeroDim_rev]; ring

theorem xiModInt_rev (D : APSBordismData) (M : D.ClosedMfd) :
    D.xiModInt (D.revOrientation M) = -D.xiModInt M := by
  change (D.xi (D.revOrientation M) : AddCircle (1 : ℝ)) = -(D.xi M : AddCircle (1 : ℝ))
  rw [xi_rev, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, addCircleOne_coe_nat, add_zero]

theorem xiModInt_iterUnion (D : APSBordismData) (n : ℕ) (M : D.ClosedMfd) :
    D.xiModInt (D.iterUnion n M) = n • D.xiModInt M := by
  induction n with
  | zero => simp [iterUnion, xiModInt_empty]
  | succ n ih => rw [iterUnion, xiModInt_union, ih, succ_nsmul']

/-! ### Universal Bordism Quotient Group `BordismGroup D` -/

/-- Subgroup of formal `ℤ`-linear combinations of closed manifolds generated by empty-manifold,
disjoint-union, orientation-reversal, and null-bordism relations. -/
def bordismRelations (D : APSBordismData) : AddSubgroup (D.ClosedMfd →₀ ℤ) :=
  AddSubgroup.closure
    ({ Finsupp.single D.emptyMfd (1 : ℤ) } ∪
     { x | ∃ M₁ M₂ : D.ClosedMfd,
       x = Finsupp.single (D.disjointUnion M₁ M₂) 1 - (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) } ∪
     { x | ∃ M : D.ClosedMfd,
       x = Finsupp.single (D.revOrientation M) 1 + Finsupp.single M 1 } ∪
     { x | ∃ W : D.BulkMfd, x = Finsupp.single (D.boundary W) 1 })

/-- Universal bordism abelian group associated to `D`. -/
abbrev BordismGroup (D : APSBordismData) : Type :=
  (D.ClosedMfd →₀ ℤ) ⧸ D.bordismRelations

/-- Canonical bordism class `[M] ∈ BordismGroup D` of a closed manifold `M`. -/
def bordismClass (D : APSBordismData) (M : D.ClosedMfd) : D.BordismGroup :=
  QuotientAddGroup.mk (Finsupp.single M 1)

theorem bordismClass_empty (D : APSBordismData) : D.bordismClass D.emptyMfd = 0 := by
  rw [bordismClass, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inl rfl)))

theorem bordismClass_union (D : APSBordismData) (M₁ M₂ : D.ClosedMfd) :
    D.bordismClass (D.disjointUnion M₁ M₂) = D.bordismClass M₁ + D.bordismClass M₂ := by
  rw [bordismClass, bordismClass, bordismClass, ← QuotientAddGroup.mk_add, ← sub_eq_zero,
    ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inl (Or.inr ⟨M₁, M₂, rfl⟩)))

theorem bordismClass_rev (D : APSBordismData) (M : D.ClosedMfd) :
    D.bordismClass (D.revOrientation M) = -D.bordismClass M := by
  rw [bordismClass, bordismClass, ← add_eq_zero_iff_eq_neg, ← QuotientAddGroup.mk_add,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inl (Or.inr ⟨M, rfl⟩))

theorem bordismClass_eq_zero_of_nullBordant (D : APSBordismData) {M : D.ClosedMfd}
    (h : D.IsNullBordant M) : D.bordismClass M = 0 := by
  rcases h with ⟨W, rfl⟩
  rw [bordismClass, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure (Or.inr ⟨W, rfl⟩)

theorem bordismClass_eq_of_bordant (D : APSBordismData) {M₁ M₂ : D.ClosedMfd}
    (h : D.IsBordant M₁ M₂) : D.bordismClass M₁ = D.bordismClass M₂ := by
  have h0 : D.bordismClass (D.disjointUnion M₁ (D.revOrientation M₂)) = 0 :=
    D.bordismClass_eq_zero_of_nullBordant h
  rw [D.bordismClass_union, D.bordismClass_rev, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

theorem bordismClass_iterUnion (D : APSBordismData) (n : ℕ) (M : D.ClosedMfd) :
    D.bordismClass (D.iterUnion n M) = n • D.bordismClass M := by
  induction n with
  | zero => simp [iterUnion, bordismClass_empty]
  | succ n ih => rw [iterUnion, bordismClass_union, ih, succ_nsmul']

end APSBordismData

/-- **Explicit Atiyah–Patodi–Singer Boundary Index Hypothesis (`APSBoundaryIndexHypothesis`):**
For every compact bulk manifold with boundary `W`, the integer APS Fredholm index of the bulk
Dirac operator equals the bulk local index-density integral minus the boundary reduced
`η`-invariant:
`ind(D_W) = localIndexIntegral W - ξ(∂W)`.

Notice that `localIndexIntegral W` is kept explicitly in the general formula; the analytic PDE
proof on arbitrary Riemannian manifolds with boundary remains open. -/
def APSBoundaryIndexHypothesis (D : APSBordismData) : Prop :=
  ∀ W : D.BulkMfd, (D.bulkDiracIndex W : ℝ) = D.localIndexIntegral W - D.xi (D.boundary W)

/-! ## Part 2: General Conditional APS Formula & Zero-Local-Anomaly Bordism Invariance -/

/-- **General Conditional APS Formula (Keeping the Bulk Local Index Integral):**
Conditionally on `APSBoundaryIndexHypothesis D`, for every compact bulk manifold `W`,
`ξ(∂W) ≡ localIndexIntegral W (mod ℤ)`. -/
theorem conditional_aps_xi_mod_int_eq_localIndex {D : APSBordismData}
    (hAPS : APSBoundaryIndexHypothesis D) (W : D.BulkMfd) :
    D.xiModInt (D.boundary W) = (D.localIndexIntegral W : AddCircle (1 : ℝ)) ∧
    ∃ k : ℤ, D.xi (D.boundary W) - D.localIndexIntegral W = (k : ℝ) := by
  have hdiff : D.xi (D.boundary W) - D.localIndexIntegral W = ((-D.bulkDiracIndex W : ℤ) : ℝ) := by
    have hW := hAPS W
    push_cast
    linarith
  refine ⟨(addCircleOne_coe_eq_coe_iff _ _).mpr ⟨-D.bulkDiracIndex W, hdiff⟩,
    ⟨-D.bulkDiracIndex W, hdiff⟩⟩

/-- **Conditional APS Difference Formula Across a Bordism `W`:**
Conditionally on `APSBoundaryIndexHypothesis D`, if `W` is a bordism with
`∂W = M₁ ⊔ (-M₂)`, then `ξ(M₁) - ξ(M₂) ≡ localIndexIntegral W (mod ℤ)`. -/
theorem conditional_aps_xi_diff_eq_localIndex {D : APSBordismData}
    (hAPS : APSBoundaryIndexHypothesis D) {M₁ M₂ : D.ClosedMfd} {W : D.BulkMfd}
    (hW : D.boundary W = D.disjointUnion M₁ (D.revOrientation M₂)) :
    D.xiModInt M₁ - D.xiModInt M₂ = (D.localIndexIntegral W : AddCircle (1 : ℝ)) := by
  have h := (conditional_aps_xi_mod_int_eq_localIndex hAPS W).1
  rw [hW, D.xiModInt_union, D.xiModInt_rev, ← sub_eq_add_neg] at h
  exact h

/-- **Conditional APS Bordism Homomorphism (`BordismGroup D →+ AddCircle 1`):**
Conditionally on `APSBoundaryIndexHypothesis D` and vanishing bulk local index integral
`∀ W, localIndexIntegral W = 0`, `ξ mod ℤ` descends to an additive group homomorphism
`BordismGroup D →+ AddCircle (1 : ℝ)` sending `[M] ↦ ξ(M) mod ℤ`. -/
def conditional_aps_xi_bordism_hom (D : APSBordismData)
    (hAPS : APSBoundaryIndexHypothesis D)
    (hZero : ∀ W : D.BulkMfd, D.localIndexIntegral W = 0) :
    D.BordismGroup →+ AddCircle (1 : ℝ) :=
  let liftF : (D.ClosedMfd →₀ ℤ) →+ AddCircle (1 : ℝ) :=
    Finsupp.liftAddHom fun M =>
      { toFun := fun k : ℤ => k • D.xiModInt M
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul (D.xiModInt M) a b }
  QuotientAddGroup.lift D.bordismRelations liftF fun x hx => by
    refine AddSubgroup.closure_induction (p := fun y _ => liftF y = 0) ?_ (map_zero liftF)
      (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
      (fun a _ ha => by rw [map_neg, ha, neg_zero]) hx
    rintro y (((rfl | ⟨M₁, M₂, rfl⟩) | ⟨M, rfl⟩) | ⟨W, rfl⟩)
    · simp [liftF, D.xiModInt_empty]
    · rw [map_sub, map_add]
      simp [liftF, D.xiModInt_union]
    · rw [map_add]
      simp [liftF, D.xiModInt_rev]
    · simp only [liftF, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        one_zsmul]
      have hW := (conditional_aps_xi_mod_int_eq_localIndex hAPS W).1
      rw [hZero W] at hW
      exact hW.trans (QuotientAddGroup.mk_zero _)

@[simp]
theorem conditional_aps_xi_bordism_hom_apply (D : APSBordismData)
    (hAPS : APSBoundaryIndexHypothesis D)
    (hZero : ∀ W : D.BulkMfd, D.localIndexIntegral W = 0) (M : D.ClosedMfd) :
    conditional_aps_xi_bordism_hom D hAPS hZero (D.bordismClass M) = D.xiModInt M := by
  change (Finsupp.liftAddHom fun N =>
    ({ toFun := fun k : ℤ => k • D.xiModInt N, map_zero' := zero_zsmul _,
       map_add' := fun a b => add_zsmul (D.xiModInt N) a b } : ℤ →+ AddCircle (1 : ℝ)))
      (Finsupp.single M 1) = D.xiModInt M
  simp

/-- **Conditional APS Bordism Invariance Under Vanishing Local Index Density:**
Conditionally on `APSBoundaryIndexHypothesis D`, if `localIndexIntegral W = 0` for every bulk
bordism `W` (for instance, flat-bundle differences `ch(0) - rk(E) = 0`, `(4k + 2)`-dimensional
`Spin-ℤ_m` bordisms, or odd-dimensional `Pin^±` bordisms by `LocalIndexDensityVanishing`), then:
1. `ξ mod ℤ` is invariant across bordisms (`IsBordant M₁ M₂ → ξ(M₁) ≡ ξ(M₂) (mod ℤ)`);
2. `ξ mod ℤ` vanishes on null-bordant manifolds (`IsNullBordant M → ξ(M) ≡ 0 (mod ℤ)`);
3. `ξ mod ℤ` factors as a genuine bordism group homomorphism `BordismGroup D →+ AddCircle (1 : ℝ)`. -/
theorem conditional_aps_xi_bordism_invariant_of_zero_localIndex {D : APSBordismData}
    (hAPS : APSBoundaryIndexHypothesis D)
    (hZero : ∀ W : D.BulkMfd, D.localIndexIntegral W = 0) :
    (∀ M₁ M₂ : D.ClosedMfd, D.IsBordant M₁ M₂ → D.xiModInt M₁ = D.xiModInt M₂) ∧
    (∀ M : D.ClosedMfd, D.IsNullBordant M → D.xiModInt M = 0) ∧
    ∃ φ : D.BordismGroup →+ AddCircle (1 : ℝ), ∀ M : D.ClosedMfd, φ (D.bordismClass M) = D.xiModInt M := by
  let φ := conditional_aps_xi_bordism_hom D hAPS hZero
  refine ⟨fun M₁ M₂ hB => ?_, fun M hN => ?_, ⟨φ, conditional_aps_xi_bordism_hom_apply D hAPS hZero⟩⟩
  · have hc := congrArg φ (D.bordismClass_eq_of_bordant hB)
    simpa [φ] using hc
  · have hc := congrArg φ (D.bordismClass_eq_zero_of_nullBordant hN)
    simpa [φ] using hc

/-- **Conditional APS Flat-Bundle `ρ`-Invariant Bordism Invariance:**
For a rank-`r` flat bundle `E` over the same manifold family as the untwisted operator (where
`localIndexIntegral_E W = r · localIndexIntegral_1 W` by Layer 1's
`flat_bundle_twisted_minus_untwisted_density_zero`), even if the untwisted local index integral
`localIndexIntegral_1 W` is nonzero, the reduced flat-bundle difference
`ρ(M) = ξ_E(M) - r · ξ_1(M)` is conditionally a bordism invariant modulo `ℤ`. -/
theorem conditional_aps_flat_bundle_rho_bordism_invariant
    {D₁ D_E : APSBordismData} {r : ℕ}
    (hClosed : D_E.ClosedMfd = D₁.ClosedMfd)
    (hBulk : D_E.BulkMfd = D₁.BulkMfd)
    (hBdy : ∀ W : D₁.BulkMfd, D_E.boundary (hBulk.symm ▸ W) = hClosed.symm ▸ D₁.boundary W)
    (hFlat : ∀ W : D₁.BulkMfd,
      D_E.localIndexIntegral (hBulk.symm ▸ W) = (r : ℝ) * D₁.localIndexIntegral W)
    (hAPS₁ : APSBoundaryIndexHypothesis D₁)
    (hAPS_E : APSBoundaryIndexHypothesis D_E)
    (W : D₁.BulkMfd) :
    ((D_E.xi (hClosed.symm ▸ D₁.boundary W) - (r : ℝ) * D₁.xi (D₁.boundary W) : ℝ) :
      AddCircle (1 : ℝ)) = 0 := by
  have h1 := hAPS₁ W
  have hE := hAPS_E (hBulk.symm ▸ W)
  rw [hFlat W, hBdy W] at hE
  rw [addCircleOne_coe_eq_zero_iff]
  refine ⟨(r : ℤ) * D₁.bulkDiracIndex W - D_E.bulkDiracIndex (hBulk.symm ▸ W), ?_⟩
  push_cast
  linear_combination hE - (r : ℝ) * h1

/-- **Conditional APS Torsion-Order Lower Bound:**
Conditionally on `APSBoundaryIndexHypothesis D` and `∀ W, D.localIndexIntegral W = 0`, if
`n • [M] = 0` in `BordismGroup D` (in particular, if `n` copies of `M` bound a compact bulk
manifold), then `addOrderOf (D.xiModInt M) ∣ n`. -/
theorem conditional_aps_bordism_order_dvd {D : APSBordismData}
    (hAPS : APSBoundaryIndexHypothesis D)
    (hZero : ∀ W : D.BulkMfd, D.localIndexIntegral W = 0)
    (M : D.ClosedMfd) (n : ℕ) (hn : n • D.bordismClass M = 0) :
    addOrderOf (D.xiModInt M) ∣ n := by
  let φ := conditional_aps_xi_bordism_hom D hAPS hZero
  have h0 : n • D.xiModInt M = 0 := by
    have h := congrArg φ hn
    rw [map_nsmul, map_zero, conditional_aps_xi_bordism_hom_apply] at h
    exact h
  exact addOrderOf_dvd_of_nsmul_eq_zero h0

/-! ## Part 3: Formal Non-Vanishing Local-Index Example Using `ℂℙ²` and `K3` Index-Density Numbers -/

/-- Formal integer-indexed `APSBordismData` instance (`ClosedMfd := ℤ`, `BulkMfd := ℤ`) pairing
the proved Fubini–Study `ℂℙ²(c)` (`c > 0`) `Â₁`-integral `-(p₁ · Vol)/24 = -1/8 ∉ ℤ`
(`four_dim_aHat_nonzero_contrast`) with entered boundary values `η(k) = -k/4`, `h = 0`, and
`bulkDiracIndex = 0`. No Riemannian manifold with boundary is constructed (`ℂℙ²` itself is closed
and non-spin); only the index-density number `-1/8` is proved from geometry. -/
def cp2CurvedBulkData (c : ℝ) : APSBordismData where
  ClosedMfd := ℤ
  BulkMfd := ℤ
  emptyMfd := 0
  disjointUnion := (· + ·)
  revOrientation := Neg.neg
  boundary := id
  eta k := (k : ℝ) * (-(1 / 4 : ℝ))
  zeroDim _ := 0
  localIndexIntegral k := (k : ℝ) * (-(pontryagin1Density4D (riemannCP2 c) * volCP2 c) / 24)
  bulkDiracIndex _ := 0
  eta_empty := by simp
  zeroDim_empty := rfl
  eta_union k₁ k₂ := by push_cast; ring
  zeroDim_union _ _ := rfl
  eta_rev k := by push_cast; ring
  zeroDim_rev _ := rfl

/-- Formal integer-indexed `APSBordismData` instance using the proved `K3` `Â₁` number
`AHatPoly1 (-48) = 2 ∈ ℤ`, empty boundary (`ClosedMfd := Unit`, `ξ = 0`), and
`bulkDiracIndex k = 2 * k`. -/
def k3ClosedSpinBulkData : APSBordismData where
  ClosedMfd := Unit
  BulkMfd := ℤ
  emptyMfd := ()
  disjointUnion _ _ := ()
  revOrientation _ := ()
  boundary _ := ()
  eta _ := 0
  zeroDim _ := 0
  localIndexIntegral k := (k : ℝ) * ((AHatPoly1 (3 * (latticeSignature k3Form : ℚ)) : ℚ) : ℝ)
  bulkDiracIndex k := 2 * k
  eta_empty := rfl
  zeroDim_empty := rfl
  eta_union _ _ := by simp
  zeroDim_union _ _ := rfl
  eta_rev _ := by simp
  zeroDim_rev _ := rfl

/-- **Formal Example Showing That the Vanishing-Density Hypothesis Cannot Be Dropped:**
No Riemannian manifold with boundary is constructed; only the index-density number `-1/8`
(from Fubini–Study `ℂℙ²(c)`) and the `K3` number `2` are proved from geometry, while the
`APSBordismData` carriers are formal integers consistent with `APSBoundaryIndexHypothesis`.
For every `c > 0`:
1. `cp2CurvedBulkData c` satisfies `APSBoundaryIndexHypothesis`.
2. The formal class `1 : ℤ` is null-bordant (`IsNullBordant _ 1`) with non-integral density
   `localIndexIntegral 1 = -(p₁(ℂℙ²(c)) · Vol)/24 = -1/8 ∉ ℤ`, and satisfies `xiModInt 1 ≠ 0`.
3. By contrast, `k3ClosedSpinBulkData` satisfies `APSBoundaryIndexHypothesis` with integral
   density `localIndexIntegral 1 = 2 = bulkDiracIndex 1` and `xiModInt () = 0`. -/
theorem conditional_aps_nonzero_localIndex_counterexample (c : ℝ) (hc : 0 < c) :
    let D := cp2CurvedBulkData c
    APSBoundaryIndexHypothesis D ∧
    D.IsNullBordant (1 : ℤ) ∧
    D.localIndexIntegral (1 : ℤ) = -(1 / 8 : ℝ) ∧
    (¬ ∃ k : ℤ, D.localIndexIntegral (1 : ℤ) = (k : ℝ)) ∧
    D.xiModInt (1 : ℤ) ≠ 0 ∧
    (APSBoundaryIndexHypothesis k3ClosedSpinBulkData ∧
      k3ClosedSpinBulkData.localIndexIntegral (1 : ℤ) = 2 ∧
      k3ClosedSpinBulkData.bulkDiracIndex (1 : ℤ) = 2 ∧
      k3ClosedSpinBulkData.xiModInt () = 0) := by
  intro D
  have hcp2 := (four_dim_aHat_nonzero_contrast c hc).1
  have hAPS_D : APSBoundaryIndexHypothesis D := by
    intro (k : ℤ)
    simp only [D, cp2CurvedBulkData, APSBordismData.xi, reducedEta, hcp2]
    change ((0 : ℤ) : ℝ) = (k : ℝ) * -(1 / 8 : ℝ) - ((k : ℝ) * -(1 / 4 : ℝ) + ((0 : ℕ) : ℝ)) / 2
    push_cast; ring
  have hNull : D.IsNullBordant (1 : ℤ) := ⟨(1 : ℤ), rfl⟩
  have hLoc : D.localIndexIntegral (1 : ℤ) = -(1 / 8 : ℝ) := by
    simp [D, cp2CurvedBulkData, hcp2]
  have hNotInt : ¬ ∃ k : ℤ, D.localIndexIntegral (1 : ℤ) = (k : ℝ) := by
    rw [hLoc]
    rintro ⟨k, hk⟩
    have h8 : (-1 : ℤ) = 8 * k := by
      exact_mod_cast (show (-1 : ℝ) = ((8 * k : ℤ) : ℝ) by push_cast; linarith)
    omega
  have hXiNe : D.xiModInt (1 : ℤ) ≠ 0 := by
    intro h0
    have hxi : reducedEta (D.eta (1 : ℤ)) (D.zeroDim (1 : ℤ)) = -(1 / 8 : ℝ) := by
      simp [D, cp2CurvedBulkData, reducedEta]; norm_num
    have hint := (addCircleOne_coe_eq_zero_iff _).mp h0
    rw [hxi] at hint
    exact hNotInt (by rwa [hLoc])
  have hAPS_K3 : APSBoundaryIndexHypothesis k3ClosedSpinBulkData := by
    intro (k : ℤ)
    have hk3 := (four_dim_aHat_nonzero_contrast c hc).2.2.1
    simp only [k3ClosedSpinBulkData, APSBordismData.xi, reducedEta, hk3]
    push_cast; ring
  have hK3Loc : k3ClosedSpinBulkData.localIndexIntegral (1 : ℤ) = 2 := by
    have hk3 := (four_dim_aHat_nonzero_contrast c hc).2.2.1
    simp [k3ClosedSpinBulkData, hk3]
  exact ⟨hAPS_D, hNull, hLoc, hNotInt, hXiNe,
    ⟨hAPS_K3, hK3Loc, by show 2 * (1 : ℤ) = 2; norm_num, k3ClosedSpinBulkData.xiModInt_empty⟩⟩

/-! ## Part 4: Conditional Bordism-Order Divisibility Bounds and Formal Consistency Data -/

/-- Formal integer-indexed zero-local-anomaly `APSBordismData` (`ClosedMfd := ℤ`, `BulkMfd := ℤ`,
boundary map `k ↦ d * k`, `eta m = m * η₀`, `h = 0`, `localIndexIntegral = 0`, entered index
`k ↦ k * idx₁`) consistent with `APSBoundaryIndexHypothesis` when `d * (η₀ / 2) = -idx₁`.
No geometric bulk bordism `W` is constructed. -/
def cyclicZeroLocalAnomalyData (η₀ : ℝ) (d : ℕ) (idx₁ : ℤ) : APSBordismData where
  ClosedMfd := ℤ
  BulkMfd := ℤ
  emptyMfd := 0
  disjointUnion := (· + ·)
  revOrientation := Neg.neg
  boundary k := (d : ℤ) * k
  eta m := (m : ℝ) * η₀
  zeroDim _ := 0
  localIndexIntegral _ := 0
  bulkDiracIndex k := k * idx₁
  eta_empty := by simp
  zeroDim_empty := rfl
  eta_union m₁ m₂ := by push_cast; ring
  zeroDim_union _ _ := rfl
  eta_rev m := by push_cast; ring
  zeroDim_rev _ := rfl

/-- Formal integer-indexed data consistent with `APSBoundaryIndexHypothesis` using the proved `ℝℙ⁵`
value `η = -1/8` (`ξ = -1/16`), formal boundary multiplication by `16`, and entered index `1`
(no geometric bulk bordism `W` is constructed). -/
def spinZ4RP5WitnessData : APSBordismData :=
  cyclicZeroLocalAnomalyData (lens5DDonnellyEta 2 ![1, 1, 1] 1) 16 1

/-- Formal integer-indexed data consistent with `APSBoundaryIndexHypothesis` using the proved `ℝℙ⁴`
value `η = 1/8` (`ξ = 1/16`), formal boundary multiplication by `16`, and entered index `-1`
(no geometric bulk bordism `W` is constructed). -/
def pinPlusRP4WitnessData : APSBordismData :=
  cyclicZeroLocalAnomalyData etaPinPlusRP4.re 16 (-1)

/-- Formal integer-indexed data consistent with `APSBoundaryIndexHypothesis` using the proved `ℝℙ²`
value `η = 1/4` (`ξ = 1/8`), formal boundary multiplication by `8`, and entered index `-1`
(no geometric bulk bordism `W` is constructed). -/
def pinMinusRP2WitnessData : APSBordismData :=
  cyclicZeroLocalAnomalyData etaPinMinusRP2 8 (-1)

/-- **Conditional Bordism-Order Divisibility Bounds for `ℝℙ⁵`, `ℝℙ⁴`, `ℝℙ²`, and `L₅(m)`:**
1. For **any** `APSBordismData` satisfying `APSBoundaryIndexHypothesis` with vanishing bulk local
   index integral (motivated by Layer 1's `local_index_density_vanishes_dim_6_5_3` in bulk
   dimensions `6`, `5`, and `3`), `ξ mod ℤ` forces the bordism order to be divisible by `16` on
   `ℝℙ⁵` (`Spin-ℤ₄`), `16` on `ℝℙ⁴` (`Pin⁺`), `8` on `ℝℙ²` (`Pin⁻`), `9` on `L₅(3; 1, 1, 1)`, and
   `5` on `L₅(5; 1, 1, 1)`.
2. The integer-indexed formal data `spinZ4RP5WitnessData`, `pinPlusRP4WitnessData`, and
   `pinMinusRP2WitnessData` witness consistency of `APSBoundaryIndexHypothesis` with vanishing
   local index density and formal class orders `16`, `16`, and `8` (no geometric bulk bordisms
   are constructed). -/
theorem conditional_aps_rp5_rp4_rp2_bordism_detectors :
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D → (∀ W, D.localIndexIntegral W = 0) →
      ∀ M : D.ClosedMfd, D.eta M = lens5DDonnellyEta 2 ![1, 1, 1] 1 → D.zeroDim M = 0 →
        addOrderOf (D.xiModInt M) = 16 ∧
        ∀ n : ℕ, n • D.bordismClass M = 0 → 16 ∣ n) ∧
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D → (∀ W, D.localIndexIntegral W = 0) →
      ∀ M : D.ClosedMfd, D.eta M = etaPinPlusRP4.re → D.zeroDim M = 0 →
        addOrderOf (D.xiModInt M) = 16 ∧
        ∀ n : ℕ, n • D.bordismClass M = 0 → 16 ∣ n) ∧
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D → (∀ W, D.localIndexIntegral W = 0) →
      ∀ M : D.ClosedMfd, D.eta M = etaPinMinusRP2 → D.zeroDim M = 0 →
        addOrderOf (D.xiModInt M) = 8 ∧
        ∀ n : ℕ, n • D.bordismClass M = 0 → 8 ∣ n) ∧
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D → (∀ W, D.localIndexIntegral W = 0) →
      ∀ M : D.ClosedMfd, D.eta M = lens5DDonnellyEta 3 ![1, 1, 1] 1 → D.zeroDim M = 0 →
        addOrderOf (D.xiModInt M) = 9 ∧
        ∀ n : ℕ, n • D.bordismClass M = 0 → 9 ∣ n) ∧
    (∀ (D : APSBordismData), APSBoundaryIndexHypothesis D → (∀ W, D.localIndexIntegral W = 0) →
      ∀ M : D.ClosedMfd, D.eta M = lens5DDonnellyEta 5 ![1, 1, 1] 1 → D.zeroDim M = 0 →
        addOrderOf (D.xiModInt M) = 5 ∧
        ∀ n : ℕ, n • D.bordismClass M = 0 → 5 ∣ n) ∧
    (APSBoundaryIndexHypothesis spinZ4RP5WitnessData ∧
      addOrderOf (spinZ4RP5WitnessData.bordismClass (1 : ℤ)) = 16 ∧
     APSBoundaryIndexHypothesis pinPlusRP4WitnessData ∧
      addOrderOf (pinPlusRP4WitnessData.bordismClass (1 : ℤ)) = 16 ∧
     APSBoundaryIndexHypothesis pinMinusRP2WitnessData ∧
      addOrderOf (pinMinusRP2WitnessData.bordismClass (1 : ℤ)) = 8) := by
  have hdet : ∀ (D : APSBordismData) (hAPS : APSBoundaryIndexHypothesis D)
      (hZero : ∀ W, D.localIndexIntegral W = 0) (M : D.ClosedMfd) (η₀ : ℝ) (d : ℕ),
      D.eta M = η₀ → D.zeroDim M = 0 → addOrderOf (reducedEtaModInt η₀ 0) = d →
      addOrderOf (D.xiModInt M) = d ∧ ∀ n : ℕ, n • D.bordismClass M = 0 → d ∣ n := by
    intro D hAPS hZero M η₀ d hη hh hord
    have hxi : D.xiModInt M = reducedEtaModInt η₀ 0 := by
      simp [APSBordismData.xiModInt, hη, hh]
    rw [hxi, hord]
    exact ⟨rfl, fun n hn => by
      have hdvd := conditional_aps_bordism_order_dvd hAPS hZero M n hn
      rwa [hxi, hord] at hdvd⟩
  have hW_rp5 : APSBoundaryIndexHypothesis spinZ4RP5WitnessData := by
    intro (k : ℤ)
    simp only [spinZ4RP5WitnessData, cyclicZeroLocalAnomalyData, APSBordismData.xi, reducedEta,
      lens5D_homogeneous_small_values.1]
    push_cast; ring
  have hW_rp4 : APSBoundaryIndexHypothesis pinPlusRP4WitnessData := by
    intro (k : ℤ)
    simp only [pinPlusRP4WitnessData, cyclicZeroLocalAnomalyData, APSBordismData.xi, reducedEta,
      etaPinPlusRP4_eq]
    change ((k * -1 : ℤ) : ℝ) = 0 - (((16 * k : ℤ) : ℝ) * (1 / 8 : ℂ).re + (0 : ℕ)) / 2
    norm_num; ring
  have hW_rp2 : APSBoundaryIndexHypothesis pinMinusRP2WitnessData := by
    intro (k : ℤ)
    simp only [pinMinusRP2WitnessData, cyclicZeroLocalAnomalyData, APSBordismData.xi, reducedEta,
      etaPinMinusRP2_eq]
    change ((k * -1 : ℤ) : ℝ) = 0 - (((8 * k : ℤ) : ℝ) * (1 / 4 : ℝ) + (0 : ℕ)) / 2
    norm_num; ring
  have hord_witness : ∀ (η₀ : ℝ) (d : ℕ) (idx₁ : ℤ), 0 < d →
      APSBoundaryIndexHypothesis (cyclicZeroLocalAnomalyData η₀ d idx₁) →
      addOrderOf (reducedEtaModInt η₀ 0) = d →
      addOrderOf ((cyclicZeroLocalAnomalyData η₀ d idx₁).bordismClass (1 : ℤ)) = d := by
    intro η₀ d idx₁ hd hAPS hord
    have hzero : ∀ W, (cyclicZeroLocalAnomalyData η₀ d idx₁).localIndexIntegral W = 0 := fun _ => rfl
    have hbd : d • (cyclicZeroLocalAnomalyData η₀ d idx₁).bordismClass (1 : ℤ) = 0 := by
      have hiter : ∀ m : ℕ, (cyclicZeroLocalAnomalyData η₀ d idx₁).iterUnion m (1 : ℤ) = (m : ℤ) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          change (cyclicZeroLocalAnomalyData η₀ d idx₁).disjointUnion (1 : ℤ)
            ((cyclicZeroLocalAnomalyData η₀ d idx₁).iterUnion m (1 : ℤ)) = ((m + 1 : ℕ) : ℤ)
          rw [ih]
          change (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ)
          push_cast; ring
      rw [← (cyclicZeroLocalAnomalyData η₀ d idx₁).bordismClass_iterUnion d (1 : ℤ), hiter d]
      exact (cyclicZeroLocalAnomalyData η₀ d idx₁).bordismClass_eq_zero_of_nullBordant
        ⟨(1 : ℤ), by simp [cyclicZeroLocalAnomalyData]⟩
    refine (addOrderOf_eq_iff hd).mpr ⟨hbd, fun m hm_lt hm_pos hm0 => ?_⟩
    have hdvd := (hdet (cyclicZeroLocalAnomalyData η₀ d idx₁) hAPS hzero (1 : ℤ) η₀ d
      (by simp [cyclicZeroLocalAnomalyData]) rfl hord).2 m hm0
    exact not_lt_of_ge (Nat.le_of_dvd hm_pos hdvd) hm_lt
  refine ⟨fun D hAPS hZero M hη hh => hdet D hAPS hZero M _ 16 hη hh xiRP5_values_and_order.2.2.1,
    fun D hAPS hZero M hη hh => hdet D hAPS hZero M _ 16 hη hh xiRP4_values_and_order.2.2.1,
    fun D hAPS hZero M hη hh => hdet D hAPS hZero M _ 8 hη hh xiRP2_values_and_order.2.2.1,
    fun D hAPS hZero M hη hh => hdet D hAPS hZero M _ 9 hη hh xiLens5D_homogeneous_benchmarks.2.1.2,
    fun D hAPS hZero M hη hh => hdet D hAPS hZero M _ 5 hη hh xiLens5D_homogeneous_benchmarks.2.2.2.2,
    ⟨hW_rp5, hord_witness _ 16 1 (by omega) hW_rp5 xiRP5_values_and_order.2.2.1,
     hW_rp4, hord_witness _ 16 (-1) (by omega) hW_rp4 xiRP4_values_and_order.2.2.1,
     hW_rp2, hord_witness _ 8 (-1) (by omega) hW_rp2 xiRP2_values_and_order.2.2.1⟩⟩

end

end SymmetryPhysics.Topology.DiracEta.APSBordismEta
