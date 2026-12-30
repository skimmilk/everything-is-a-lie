/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1OSHilbert
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.Z2OSHilbert

/-!
# Infinite-Volume States, Site-Plane OS Reflection Positivity & Transfer Semigroups for 4D `U(1)` Villain and Pure `ℤ₂`

Master module bundling the full infinite-volume free-boundary-condition state constructions,
exact **site-plane Osterwalder–Schrader reflection positivity across the `t = 0` hyperplane**,
complete complex OS Hilbert spaces, self-adjoint contractive transfer semigroups `T_t`, and
unconditional `dim ≥ 2` non-triviality theorems for:

1. **4D Compact `U(1)` Villain Lattice Gauge Theory (`∀ β > 0`):**
   - Full local gauge-invariant Wilson-loop `*-algebra` `U1LocalObs` spanned by arbitrary finite
     closed integer 1-currents `J : LinkZ4 →₀ ℤ` (`∂J = 0`), with multiplication
     `W_{J₁} · W_{J₂} = W_{J₁ + J₂}`, adjoint `W_J^* = W_{-J}`, `ℤ⁴`-translations, and
     site-plane reflection `Θ` across `t = 0`.
   - Exhaustion-independent, `ℤ⁴`-translation-invariant, coupling-`β`-monotone, normalized,
     Hermitian, positive free-BC infinite-volume state `u1BulkState β : U1LocalObs →ₗ[ℂ] ℂ`
     (constructed via general-current Ginibre `G₂` box-volume monotonicity), agreeing identically
     with `U1Deconfinement.u1VillainBulkWilson` on `(0, 3)`-plane rectangular loops.
   - Exact infinite-volume **site-plane OS reflection positivity across `t = 0`**
     (`0 ≤ (u1BulkState β (Θ F * F)).re` and `(u1BulkState β (Θ F * F)).im = 0` for every
     `F ∈ U1PosTimeObs`), complete complex OS Hilbert space `U1BulkOSHilbert β hβ`, unit vacuum
     `u1BulkOSVacuum β hβ`, self-adjoint contractive transfer semigroup `u1BulkOSTransfer β hβ t`
     (`T_0 = 1`, `T_{s + t} = T_s ∘L T_t`, `T_t = T_1 ^ t`, `IsSelfAdjoint (T_t)`, `‖T_t‖ ≤ 1`,
     `T_t Ω = Ω`, `0 ≤ ⟪v, T_{2k} v⟫_ℂ`), and `dim ≥ 2` for every `β > 0`.

2. **4D Pure `ℤ₂` Wilson Lattice Gauge Theory (`∀ β ≥ 0`, including `β = 0`):**
   - Exact parallel construction on the full local gauge-invariant `*-algebra` `Z2LocalObs`
     spanned by arbitrary finite closed mod-2 1-chains `J : LinkZ4 →₀ ZMod 2` (`∂J = 0`),
     exhaustion-independent, `ℤ⁴`-translation-invariant, coupling-monotone, normalized,
     Hermitian, positive free-BC state `z2BulkState β : Z2LocalObs →ₗ[ℂ] ℂ` via general-chain
     GKS-II monotonicity, agreeing identically with `Z2D4Bulk.wilsonRectBulkLimit` on
     `(0, 1)`-plane rectangular loops.
   - Exact infinite-volume **site-plane OS reflection positivity across `t = 0`**, complete complex
     OS Hilbert space `Z2BulkOSHilbert β hβ`, unit vacuum `z2BulkOSVacuum β hβ`, self-adjoint
     contractive transfer semigroup `z2BulkOSTransfer β hβ t`, and `dim ≥ 2` for every `β ≥ 0`.

## Scope and Distinctions

- **Free-boundary-condition states:** Both `u1BulkState β` and `z2BulkState β` are proved to be
  exhaustion-independent free-BC infinite-volume states on the local gauge-invariant Wilson-loop
  `*-algebras`. Uniqueness of the infinite-volume Gibbs state (boundary-condition independence)
  and area/perimeter decay laws for arbitrary non-rectangular loops are separate statements not
  proved here.
- **Site-plane reflection across `t = 0` vs. link-midpoint reflection across `t = 1/2`:**
  This module uses **site-plane reflection across `t = 0`**, under which spatial links lying in
  the `t = 0` hyperplane are fixed geometrically by `Θ`, the transfer operator `T_1` is a
  self-adjoint contraction (`T_1^* = T_1`, `‖T_1‖ ≤ 1`, `T_{2k} = (T_1 ^ k)^* T_1 ^ k ≥ 0`),
  and `dim ℋ_OS(β) ≥ 2` holds for all `β > 0` (`U(1)`) and all `β ≥ 0` (`ℤ₂`, including `β = 0`).
  Positivity of the single-step operator `T_1 ≥ 0` requires link-midpoint reflection across
  `t = 1/2` (which conversely yields a 1-dimensional OS space at `β = 0` in `ℤ₂`) and is not
  claimed from site-plane reflection.
- **Time-zero witness for `dim ≥ 2`:** The `dim ≥ 2` witness in both theories uses a spatial
  plaquette loop lying in the `t = 0` reflection hyperplane and does not establish a non-vacuum
  state surviving one step of time evolution (`T_1`); in particular, for `ℤ₂` at `β = 0`, `T_1`
  maps the `t = 0` plaquette state to `0`.
- **Continuum and massless-photon limits:** Scaling/continuum limits and massless-photon
  dispersion are outside the scope of this lattice construction.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Master Theorem for 4D Compact `U(1)` Villain LGT (`∀ β > 0`) -/

/-- **4D Compact `U(1)` Villain Infinite-Volume Site-Plane OS Master Theorem (`∀ β > 0`):**
For EVERY coupling `β > 0`, the free-boundary-condition infinite-volume expectation
`u1BulkState β : U1LocalObs →ₗ[ℂ] ℂ` on the full local gauge-invariant Wilson-loop `*-algebra`
exists independently of the box exhaustion, is normalized, Hermitian, positive,
`ℤ⁴`-translation-invariant, coupling-monotone, agrees with `u1VillainBulkWilson` on all
`(0, 3)`-plane rectangles, satisfies exact **site-plane OS reflection positivity across `t = 0`**,
and reconstructs a complete complex OS Hilbert space `U1BulkOSHilbert β hβ` (`dim ≥ 2`) with
unit vacuum `Ω_β` and self-adjoint contractive transfer semigroup `T_t = T_1 ^ t` (`‖T_t‖ ≤ 1`,
`T_t Ω_β = Ω_β`, `T_{2k} ≥ 0`). -/
theorem u1_d4_villain_infinite_volume_os_master {β : ℝ} (hβ : 0 < β) :
    -- (1) Exhaustion-independent free-BC limit on all finite closed integer 1-currents
    (∀ (lo : ℕ → SiteZ4) (L : ℕ → (Fin 4 → ℕ)), IsExhaustionU1 lo L →
      ∀ J : ClosedCurrentZ4,
        Tendsto (fun n => u1CurrentBoxExpect (lo n) (L n) J.1 β) atTop (nhds (u1BulkWilson β J))) ∧
    -- (2) Normalization, Hermiticity, state positivity & ℤ⁴-translation invariance
    u1BulkState β 1 = 1 ∧
    (∀ F : U1LocalObs, u1BulkState β (u1ObsStar F) = starRingEnd ℂ (u1BulkState β F)) ∧
    (∀ F : U1LocalObs, 0 ≤ (u1BulkState β (u1ObsStar F * F)).re ∧
      (u1BulkState β (u1ObsStar F * F)).im = 0) ∧
    (∀ (w : SiteZ4) (F : U1LocalObs), u1BulkState β (u1ObsTranslate w F) = u1BulkState β F) ∧
    -- (3) Coupling monotonicity & exact agreement with rectangular Villain Wilson loops
    (∀ (J : ClosedCurrentZ4) (β₂ : ℝ), β ≤ β₂ → u1BulkWilson β J ≤ u1BulkWilson β₂ J) ∧
    (∀ (v₀ : SiteZ4) (q : ℤ) (R T : ℕ), 1 ≤ R → 1 ≤ T →
      u1BulkWilson β (rectCurrentZ4 v₀ q R T) = u1VillainBulkWilson β v₀ q R T) ∧
    -- (4) Exact infinite-volume site-plane OS reflection positivity across `t = 0`
    (∀ F : U1PosTimeObs,
      0 ≤ (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).re ∧
      (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).im = 0) ∧
    -- (5) OS Hilbert space inner product, unit vacuum & self-adjoint contractive transfer semigroup
    (∀ F G : U1PosTimeObs,
      ⟪u1BulkOSEmbed β hβ F, u1BulkOSEmbed β hβ G⟫_ℂ =
        u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal G)) ∧
    ‖u1BulkOSVacuum β hβ‖ = 1 ∧
    u1BulkOSTransfer β hβ 0 = 1 ∧
    (∀ s t : ℕ, u1BulkOSTransfer β hβ (s + t) =
      (u1BulkOSTransfer β hβ s).comp (u1BulkOSTransfer β hβ t)) ∧
    (∀ t : ℕ, u1BulkOSTransfer β hβ t = (u1BulkOSTransfer β hβ 1) ^ t) ∧
    (∀ t : ℕ, IsSelfAdjoint (u1BulkOSTransfer β hβ t)) ∧
    (∀ t : ℕ, ‖u1BulkOSTransfer β hβ t‖ ≤ 1) ∧
    (∀ t : ℕ, u1BulkOSTransfer β hβ t (u1BulkOSVacuum β hβ) = u1BulkOSVacuum β hβ) ∧
    (∀ (t : ℕ) (F : U1PosTimeObs),
      u1BulkOSTransfer β hβ t (u1BulkOSEmbed β hβ F) = u1BulkOSEmbed β hβ (u1PosTimeShift t F)) ∧
    (∀ (k : ℕ) (v : U1BulkOSHilbert β hβ),
      0 ≤ (⟪v, u1BulkOSTransfer β hβ (2 * k) v⟫_ℂ).re ∧
      (⟪v, u1BulkOSTransfer β hβ (2 * k) v⟫_ℂ).im = 0) ∧
    -- (6) Unconditional `dim ≥ 2` via `t = 0` spatial plaquette fluctuation
    (let v := osFluctuation (u1OSKernelData β hβ) refSpatialPlaqCurrentZ4;
      ⟪u1BulkOSVacuum β hβ, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ v ≠ 0 ∧
        LinearIndependent ℂ ![u1BulkOSVacuum β hβ, v] ∧
        (2 : Cardinal) ≤ Module.rank ℂ (U1BulkOSHilbert β hβ)) :=
  ⟨fun lo L hEx J => tendsto_u1CurrentBoxExpect_arbitrary_exhaustion lo L hEx J hβ,
   u1BulkState_one hβ,
   fun F => u1BulkState_star hβ F,
   fun F => u1BulkState_pos hβ F,
   fun w F => u1BulkState_translate hβ w F,
   fun J _ hLe => u1BulkWilson_mono_beta J hβ hLe,
   fun v₀ q R T hR hT => u1BulkWilson_rect_eq_u1VillainBulkWilson v₀ q R T hR hT hβ,
   fun F => u1BulkState_sitePlane_reflection_positive hβ F,
   fun F G => u1BulkOSEmbed_inner hβ F G,
   u1BulkOSVacuum_norm hβ,
   u1BulkOSTransfer_zero hβ,
   fun s t => u1BulkOSTransfer_add hβ s t,
   fun t => u1BulkOSTransfer_eq_pow hβ t,
   fun t => u1BulkOSTransfer_isSelfAdjoint hβ t,
   fun t => u1BulkOSTransfer_norm_le_one hβ t,
   fun t => u1BulkOSTransfer_vacuum hβ t,
   fun t F => u1BulkOSTransfer_embed hβ t F,
   fun k v => u1BulkOSTransfer_even_pos hβ k v,
   u1BulkOSHilbert_nontrivial hβ⟩

/-! ### 2. Master Theorem for 4D Pure `ℤ₂` Wilson LGT (`∀ β ≥ 0`) -/

/-- **4D Pure `ℤ₂` Wilson Infinite-Volume Site-Plane OS Master Theorem (`∀ β ≥ 0`):**
For EVERY coupling `β ≥ 0` (including `β = 0`), the free-boundary-condition infinite-volume
expectation `z2BulkState β : Z2LocalObs →ₗ[ℂ] ℂ` on the full local gauge-invariant Wilson-loop
`*-algebra` exists independently of the box exhaustion, is normalized, Hermitian, positive,
`ℤ⁴`-translation-invariant, coupling-monotone, agrees with `Z2D4Bulk.wilsonRectBulkLimit` on all
`(0, 1)`-plane rectangles, satisfies exact **site-plane OS reflection positivity across `t = 0`**,
and reconstructs a complete complex OS Hilbert space `Z2BulkOSHilbert β hβ` (`dim ≥ 2`) with
unit vacuum `Ω_β` and self-adjoint contractive transfer semigroup `T_t = T_1 ^ t` (`‖T_t‖ ≤ 1`,
`T_t Ω_β = Ω_β`, `T_{2k} ≥ 0`). -/
theorem z2_d4_wilson_infinite_volume_os_master {β : ℝ} (hβ : 0 ≤ β) :
    -- (1) Exhaustion-independent free-BC limit on all finite closed mod-2 1-chains
    (∀ (lo : ℕ → SiteZ4) (L : ℕ → (Fin 4 → ℕ)), IsExhaustionZ4 lo L →
      ∀ J : ClosedChainZ2,
        Tendsto (fun n => z2ChainBoxExpect (lo n) (L n) J.1 β) atTop (nhds (z2BulkWilson β J))) ∧
    -- (2) Normalization, Hermiticity, state positivity & ℤ⁴-translation invariance
    z2BulkState β 1 = 1 ∧
    (∀ F : Z2LocalObs, z2BulkState β (z2ObsStar F) = starRingEnd ℂ (z2BulkState β F)) ∧
    (∀ F : Z2LocalObs, 0 ≤ (z2BulkState β (z2ObsStar F * F)).re ∧
      (z2BulkState β (z2ObsStar F * F)).im = 0) ∧
    (∀ (w : SiteZ4) (F : Z2LocalObs), z2BulkState β (z2ObsTranslate w F) = z2BulkState β F) ∧
    -- (3) Coupling monotonicity & exact agreement with rectangular ℤ₂ Wilson loops
    (∀ (J : ClosedChainZ2) (β₂ : ℝ), β ≤ β₂ → z2BulkWilson β J ≤ z2BulkWilson β₂ J) ∧
    (∀ (v₀ : SiteZ4) (R T : ℕ),
      z2BulkWilson β (rectChainZ2 v₀ R T) = wilsonRectBulkLimit v₀ R T β) ∧
    -- (4) Exact infinite-volume site-plane OS reflection positivity across `t = 0`
    (∀ F : Z2PosTimeObs,
      0 ≤ (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).re ∧
      (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).im = 0) ∧
    -- (5) OS Hilbert space inner product, unit vacuum & self-adjoint contractive transfer semigroup
    (∀ F G : Z2PosTimeObs,
      ⟪z2BulkOSEmbed β hβ F, z2BulkOSEmbed β hβ G⟫_ℂ =
        z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal G)) ∧
    ‖z2BulkOSVacuum β hβ‖ = 1 ∧
    z2BulkOSTransfer β hβ 0 = 1 ∧
    (∀ s t : ℕ, z2BulkOSTransfer β hβ (s + t) =
      (z2BulkOSTransfer β hβ s).comp (z2BulkOSTransfer β hβ t)) ∧
    (∀ t : ℕ, z2BulkOSTransfer β hβ t = (z2BulkOSTransfer β hβ 1) ^ t) ∧
    (∀ t : ℕ, IsSelfAdjoint (z2BulkOSTransfer β hβ t)) ∧
    (∀ t : ℕ, ‖z2BulkOSTransfer β hβ t‖ ≤ 1) ∧
    (∀ t : ℕ, z2BulkOSTransfer β hβ t (z2BulkOSVacuum β hβ) = z2BulkOSVacuum β hβ) ∧
    (∀ (t : ℕ) (F : Z2PosTimeObs),
      z2BulkOSTransfer β hβ t (z2BulkOSEmbed β hβ F) = z2BulkOSEmbed β hβ (z2PosTimeShift t F)) ∧
    (∀ (k : ℕ) (v : Z2BulkOSHilbert β hβ),
      0 ≤ (⟪v, z2BulkOSTransfer β hβ (2 * k) v⟫_ℂ).re ∧
      (⟪v, z2BulkOSTransfer β hβ (2 * k) v⟫_ℂ).im = 0) ∧
    -- (6) Unconditional `dim ≥ 2` via `t = 0` spatial plaquette fluctuation (including `β = 0`)
    (let v := osFluctuation (z2OSKernelData β hβ) refSpatialPlaqChainZ2;
      ⟪z2BulkOSVacuum β hβ, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ v ≠ 0 ∧
        LinearIndependent ℂ ![z2BulkOSVacuum β hβ, v] ∧
        (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert β hβ)) :=
  ⟨fun lo L hEx J => tendsto_z2ChainBoxExpect_arbitrary_exhaustion lo L hEx J hβ,
   z2BulkState_one hβ,
   fun F => z2BulkState_star F,
   fun F => z2BulkState_pos hβ F,
   fun w F => z2BulkState_translate hβ w F,
   fun J _ hLe => z2BulkWilson_mono_beta J hβ hLe,
   fun v₀ R T => z2BulkWilson_rect_eq_wilsonRectBulkLimit v₀ R T hβ,
   fun F => z2BulkState_sitePlane_reflection_positive hβ F,
   fun F G => z2BulkOSEmbed_inner hβ F G,
   z2BulkOSVacuum_norm hβ,
   z2BulkOSTransfer_zero hβ,
   fun s t => z2BulkOSTransfer_add hβ s t,
   fun t => z2BulkOSTransfer_eq_pow hβ t,
   fun t => z2BulkOSTransfer_isSelfAdjoint hβ t,
   fun t => z2BulkOSTransfer_norm_le_one hβ t,
   fun t => z2BulkOSTransfer_vacuum hβ t,
   fun t F => z2BulkOSTransfer_embed hβ t F,
   fun k v => z2BulkOSTransfer_even_pos hβ k v,
   z2BulkOSHilbert_nontrivial hβ⟩

/-! ### 3. Joint Master Theorem & Explicit Non-Vacuous Sanity Witnesses -/

/-- **Combined Infinite-Volume Site-Plane OS Master Theorem** for 4D compact `U(1)` Villain
(`∀ β > 0`) and 4D pure `ℤ₂` Wilson (`∀ β ≥ 0`) lattice gauge theories. -/
theorem infinite_volume_os_u1_and_z2_master :
    (∀ {β : ℝ} (hβ : 0 < β),
      u1BulkState β 1 = 1 ∧
      (∀ F : U1LocalObs, 0 ≤ (u1BulkState β (u1ObsStar F * F)).re ∧
        (u1BulkState β (u1ObsStar F * F)).im = 0) ∧
      (∀ F : U1PosTimeObs,
        0 ≤ (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).re ∧
        (u1BulkState β (u1ObsSitePlaneReflect (u1PosToLocal F) * u1PosToLocal F)).im = 0) ∧
      ‖u1BulkOSVacuum β hβ‖ = 1 ∧
      (∀ t : ℕ, IsSelfAdjoint (u1BulkOSTransfer β hβ t) ∧ ‖u1BulkOSTransfer β hβ t‖ ≤ 1) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (U1BulkOSHilbert β hβ)) ∧
    (∀ {β : ℝ} (hβ : 0 ≤ β),
      z2BulkState β 1 = 1 ∧
      (∀ F : Z2LocalObs, 0 ≤ (z2BulkState β (z2ObsStar F * F)).re ∧
        (z2BulkState β (z2ObsStar F * F)).im = 0) ∧
      (∀ F : Z2PosTimeObs,
        0 ≤ (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).re ∧
        (z2BulkState β (z2ObsSitePlaneReflect (z2PosToLocal F) * z2PosToLocal F)).im = 0) ∧
      ‖z2BulkOSVacuum β hβ‖ = 1 ∧
      (∀ t : ℕ, IsSelfAdjoint (z2BulkOSTransfer β hβ t) ∧ ‖z2BulkOSTransfer β hβ t‖ ≤ 1) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert β hβ)) :=
  ⟨fun hβ => ⟨u1BulkState_one hβ, fun F => u1BulkState_pos hβ F,
      fun F => u1BulkState_sitePlane_reflection_positive hβ F, u1BulkOSVacuum_norm hβ,
      fun t => ⟨u1BulkOSTransfer_isSelfAdjoint hβ t, u1BulkOSTransfer_norm_le_one hβ t⟩,
      (u1BulkOSHilbert_nontrivial hβ).2.2.2.2⟩,
   fun hβ => ⟨z2BulkState_one hβ, fun F => z2BulkState_pos hβ F,
      fun F => z2BulkState_sitePlane_reflection_positive hβ F, z2BulkOSVacuum_norm hβ,
      fun t => ⟨z2BulkOSTransfer_isSelfAdjoint hβ t, z2BulkOSTransfer_norm_le_one hβ t⟩,
      (z2BulkOSHilbert_nontrivial hβ).2.2.2.2⟩⟩

/-- Non-vacuous witness for 4D compact `U(1)` Villain at `β = 1`: verifies unit vacuum,
orthogonal nonzero `t = 0` plaquette fluctuation, `dim ≥ 2`, self-adjoint contractive transfer
operator `T_1`, even-step positivity `T_2 ≥ 0`, and rectangular Wilson-loop agreement. -/
theorem u1_d4_villain_os_witness_beta_one :
    let hβ : (0 : ℝ) < 1 := zero_lt_one
    let Ω := u1BulkOSVacuum 1 hβ
    let v := osFluctuation (u1OSKernelData 1 hβ) refSpatialPlaqCurrentZ4
    let T₁ := u1BulkOSTransfer 1 hβ 1
    ‖Ω‖ = 1 ∧ ⟪Ω, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ LinearIndependent ℂ ![Ω, v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (U1BulkOSHilbert 1 hβ) ∧
      IsSelfAdjoint T₁ ∧ ‖T₁‖ ≤ 1 ∧ T₁ Ω = Ω ∧
      0 ≤ (⟪v, u1BulkOSTransfer 1 hβ 2 v⟫_ℂ).re ∧
      u1BulkWilson 1 (rectCurrentZ4 0 1 1 1) = u1VillainBulkWilson 1 0 1 1 1 := by
  have hβ : (0 : ℝ) < 1 := zero_lt_one
  have hNT := u1BulkOSHilbert_nontrivial hβ
  exact ⟨u1BulkOSVacuum_norm hβ, hNT.1, hNT.2.1, hNT.2.2.2.1, hNT.2.2.2.2,
    u1BulkOSTransfer_isSelfAdjoint hβ 1, u1BulkOSTransfer_norm_le_one hβ 1,
    u1BulkOSTransfer_vacuum hβ 1, (u1BulkOSTransfer_even_pos hβ 1 _).1,
    u1BulkWilson_rect_eq_u1VillainBulkWilson 0 1 1 1 le_rfl le_rfl hβ⟩

/-- Non-vacuous witness for 4D pure `ℤ₂` Wilson at `β = 0`: confirms genuine `dim ≥ 2` under
site-plane reflection across `t = 0` even at zero coupling (where `ω₀(W_p) = 0` and
`ω₀(Θ(W_p) W_p) = 1`), together with unit vacuum and self-adjoint contractive transfer operator. -/
theorem z2_d4_wilson_os_witness_beta_zero :
    let hβ : (0 : ℝ) ≤ 0 := le_rfl
    let Ω := z2BulkOSVacuum 0 hβ
    let v := osFluctuation (z2OSKernelData 0 hβ) refSpatialPlaqChainZ2
    let T₁ := z2BulkOSTransfer 0 hβ 1
    ‖Ω‖ = 1 ∧ ⟪Ω, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ LinearIndependent ℂ ![Ω, v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert 0 hβ) ∧
      IsSelfAdjoint T₁ ∧ ‖T₁‖ ≤ 1 ∧ T₁ Ω = Ω ∧
      0 ≤ (⟪v, z2BulkOSTransfer 0 hβ 2 v⟫_ℂ).re ∧
      z2BulkWilson 0 (rectChainZ2 0 1 1) = wilsonRectBulkLimit 0 1 1 0 := by
  have hβ : (0 : ℝ) ≤ 0 := le_rfl
  have hNT := z2BulkOSHilbert_nontrivial hβ
  exact ⟨z2BulkOSVacuum_norm hβ, hNT.1, hNT.2.1, hNT.2.2.2.1, hNT.2.2.2.2,
    z2BulkOSTransfer_isSelfAdjoint hβ 1, z2BulkOSTransfer_norm_le_one hβ 1,
    z2BulkOSTransfer_vacuum hβ 1, (z2BulkOSTransfer_even_pos hβ 1 _).1,
    z2BulkWilson_rect_eq_wilsonRectBulkLimit 0 1 1 hβ⟩

/-- Non-vacuous witness for 4D pure `ℤ₂` Wilson at `β = 1`: verifies unit vacuum, orthogonal
nonzero `t = 0` plaquette fluctuation, `dim ≥ 2`, self-adjoint contractive transfer operator,
even-step positivity `T_2 ≥ 0`, and rectangular Wilson-loop agreement. -/
theorem z2_d4_wilson_os_witness_beta_one :
    let hβ : (0 : ℝ) ≤ 1 := zero_le_one
    let Ω := z2BulkOSVacuum 1 hβ
    let v := osFluctuation (z2OSKernelData 1 hβ) refSpatialPlaqChainZ2
    let T₁ := z2BulkOSTransfer 1 hβ 1
    ‖Ω‖ = 1 ∧ ⟪Ω, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ LinearIndependent ℂ ![Ω, v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (Z2BulkOSHilbert 1 hβ) ∧
      IsSelfAdjoint T₁ ∧ ‖T₁‖ ≤ 1 ∧ T₁ Ω = Ω ∧
      0 ≤ (⟪v, z2BulkOSTransfer 1 hβ 2 v⟫_ℂ).re ∧
      z2BulkWilson 1 (rectChainZ2 0 1 1) = wilsonRectBulkLimit 0 1 1 1 := by
  have hβ : (0 : ℝ) ≤ 1 := zero_le_one
  have hNT := z2BulkOSHilbert_nontrivial hβ
  exact ⟨z2BulkOSVacuum_norm hβ, hNT.1, hNT.2.1, hNT.2.2.2.1, hNT.2.2.2.2,
    z2BulkOSTransfer_isSelfAdjoint hβ 1, z2BulkOSTransfer_norm_le_one hβ 1,
    z2BulkOSTransfer_vacuum hβ 1, (z2BulkOSTransfer_even_pos hβ 1 _).1,
    z2BulkWilson_rect_eq_wilsonRectBulkLimit 0 1 1 hβ⟩

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
