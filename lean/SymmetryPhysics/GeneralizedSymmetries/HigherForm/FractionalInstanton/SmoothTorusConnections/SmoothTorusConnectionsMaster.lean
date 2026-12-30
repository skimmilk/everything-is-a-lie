/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.SmoothTorusConnections.ClutchedBundleGlobalConnection

/-!
# Master Theorem: All Smooth (`C²`) Connections on Twisted `T⁴` Bundles

This module packages the upgrade of the 4D `T⁴` fractional-instanton theorems from constant-curvature
maximal-torus connections to **all smooth (`C²`) non-abelian connections** on fixed twisted
`'t Hooft` `PSU(N)`, `SO(3)`, `SO(2k + 1)`, `PSO(4k + 2)`, and `PSO(4k)` bundles over `T⁴`, together
with smooth `SU(N)` gauge invariance and exact all-smooth-connection integer clutching shifts.

## Main Results

1. **Exact Non-Abelian Relative Chern–Simons Transgression (`relative_chern_simons_transgression_master`):**
   - For any two `C²` matrix-valued 1-forms `A₀, A₁` over `𝕜 ∈ {ℝ, ℂ}`, the relative Chern–Simons
     4-current `J^μ` equals the transgression integral
     `∫₀¹ ε^{μνρσ} Tr(a_ν F(t)_{ρσ}) dt` and satisfies the exact pointwise divergence identity
     `∑_μ ∂_μ J^μ = (1/4) ε^{μνρσ} (Tr(F₁_{μν} F₁_{ρσ}) - Tr(F₀_{μν} F₀_{ρσ}))`.
   - When `A₀` and `A₁` obey the same twisted transition functions `Ω_μ`, the difference
     `a = A₁ - A₀` is proved to transform homogeneously in the adjoint bundle
     (`a_ν(x + e_μ) = Ω_μ a_ν Ω_μ⁻¹`), making `J^ρ` strictly `ℤ⁴`-periodic.
2. **All-Smooth-Connection Fractional Instanton Charges on `T⁴`
   (`all_smooth_torus_connections_fractional_instanton_master`):**
   - By 4D Fubini + 1D FTC on `[0, 1]⁴`, every `C²` connection on a fixed twisted bundle has
     **identically the same** 4D Chern–Weil charge (not merely modulo `ℤ`) as the constant-curvature
     reference connection:
     - `PSU(N)` (`N ≥ 1`): `Q(A) = -((N - 1) / (2 N)) 𝒫(B)` (genuinely fractional on `T⁴` for `N ≥ 2`);
     - `SO(3)`: `Q(A) = -(1 / 4) 𝒫(w₂)` (genuinely fractional on `T⁴`);
     - `SO(2k + 1)` (`k ≥ 2`): `Q(A) = -(1 / 2) 𝒫(w₂)` (always an integer on `T⁴`, since `𝒫(w₂)` is even on `T⁴`);
     - `PSO(4k + 2)` (`k ≥ 0`): `Q(A) = -((2k + 1) / 8) 𝒫(w₂)` (genuinely fractional on `T⁴`);
     - `PSO(4k)` (`k ≥ 1`): `Q(A) = -(k / 4) 𝒫(B_s + B_c) + (1 / 2) (B_s ∪ B_c)` (genuinely fractional on `T⁴`).
3. **Genuinely Non-Abelian, Non-Constant-Curvature Witnesses
   (`nonabelian_fractional_instanton_witnesses_master`):**
   - Explicit `C²` connections on twisted `PSU(3)` (`Q = -2/3`) and `PSO(6)` (`Q = -3/4`) bundles
     with `[A₁, A₂] ≠ 0`, non-constant curvature `F₀₁(x₀) ≠ F₀₁(x₂)`, and non-self-commuting
     curvature both at a single point (`[F₀₁(x₀), F₂₃(x₀)] ≠ 0`) and at distinct points
     (`x₀ ≠ x₁ ∧ [F₀₁(x₀), F₂₃(x₁)] ≠ 0`), plus `SO(3)` and `PSU(2)` fractional witnesses (`-1/2`).
4. **Smooth `SU(N)` Gauge Invariance and Global Clutched-Bundle Integer Shifts
   (`smooth_suN_gauge_and_clutching_shift_master`):**
   - Pointwise and integrated Chern–Weil invariance under any `C²` `SU(N)` gauge transformation,
     preserving the `'t Hooft` cocycle factor `z_{μν}`.
   - Explicit `C³`, strictly `ℤ³`-periodic clutching maps `periodicHedgehog k : T³ → SU(2) ↪ SU(N)`
     with unconditionally proved integer Maurer–Cartan degree `deg = k ∈ ℤ` (`deg = 1` at `k = 1`).
   - Global `C²` connection `clutchedGlobalConnection` satisfying the exact global twisted boundary
     condition for `clutchedTHooftTransition` at every `x ∈ ℝ⁴` and every `μ, ν ∈ Fin 4`, proving
     that **every** smooth `C²` connection `A : SmoothClutchedSUNConnection N _ n k` on the clutched
     bundle has exact 4D Chern–Weil charge `Q₀ + k` while the `'t Hooft` flux cocycle `z_{μν}` is
     unchanged, with concrete `PSU(3)` degree-1 witness shifting `-2/3` to `+1/3 = -2/3 + 1`.

## Scope and Limitations

This development proves exact fractional topological charge for **every** smooth (`C²`) connection
on any fixed twisted `'t Hooft` bundle over `T⁴` (with explicit `'t Hooft` transition functions),
together with smooth `SU(N)` gauge invariance and exact all-smooth-connection integer shifts for
every bundle obtained by clutching a 3-face transition by a smooth `SU(2) ↪ SU(N)` map of arbitrary
degree `k ∈ ℤ`. A full classification of all smooth principal `PSU(N)` / `PSO(N)` bundles over
general closed 4-manifolds (or a general obstruction-theoretic proof that any two smooth principal
`PSU(N)` bundles with the same `w₂` have Chern–Weil charges differing by an integer without fixing
a common transition atlas or clutching family) lies outside the scope of this module.
-/

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections

open Matrix Complex Real MeasureTheory Set
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open SymmetryPhysics.GeneralizedSymmetries.GKKSAnomaly4D
open SymmetryPhysics.Gauge.ChernSimonsWindingBase
open SymmetryPhysics.Gauge.ChernSimonsLevelQuantization
open scoped Matrix BigOperators Real Matrix.Norms.Elementwise

noncomputable section

/-- **Master Theorem 1 (Exact Non-Abelian Relative Chern–Simons Transgression & Adjoint Tensoriality):**
For arbitrary `C²` matrix-valued 1-forms `A₀, A₁` over `𝕜 ∈ {ℝ, ℂ}`, packages:
1. Transgression integral representation `J^μ(x) = ∫₀¹ ε^{μνρσ} Tr(a_ν F(t)_{ρσ}) dt`.
2. Exact pointwise divergence identity `∑_μ ∂_μ J^μ = (1/4) ε^{μνρσ} (Tr(F₁ F₁) - Tr(F₀ F₀))`.
3. Proved adjoint tensoriality `a_ν(x + e_μ) = Ω_μ a_ν Ω_μ⁻¹` from the twisted boundary condition.
4. Strict `ℤ⁴`-periodicity of `J^ρ` when `A₀, A₁` share transition functions `Ω_μ`. -/
theorem relative_chern_simons_transgression_master {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Ω ΩInv : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    {A₀ A₁ : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) 𝕜}
    (hΩ_inv : ∀ μ y, Ω μ y * ΩInv μ y = 1)
    (hΩ_c2 : ∀ μ, ContDiff ℝ 2 (Ω μ)) (hΩInv_c2 : ∀ μ, ContDiff ℝ 2 (ΩInv μ))
    (hA₀_c2 : ∀ ν, ContDiff ℝ 2 (A₀ ν)) (hA₁_c2 : ∀ ν, ContDiff ℝ 2 (A₁ ν))
    (hbc₀ : ∀ μ ν y, A₀ ν (shiftCoord y μ) = gaugeTransform4D (Ω μ) (ΩInv μ) A₀ ν y)
    (hbc₁ : ∀ μ ν y, A₁ ν (shiftCoord y μ) = gaugeTransform4D (Ω μ) (ΩInv μ) A₁ ν y) :
    (∀ μ x, relChernSimonsCurrent A₀ A₁ μ x =
      ∫ t in (0 : ℝ)..1,
        ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (leviCivita4 μ ν ρ σ : 𝕜) *
            Matrix.trace ((A₁ ν x - A₀ ν x) *
              ymCurvature (fun α y => A₀ α y + (t : 𝕜) • (A₁ α y - A₀ α y)) ρ σ x)) ∧
    (∀ x, (∑ μ : Fin 4, partialDeriv4 (relChernSimonsCurrent A₀ A₁ μ) μ x) =
      (1 / 4 : 𝕜) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (leviCivita4 μ ν ρ σ : 𝕜) *
          (Matrix.trace (ymCurvature A₁ μ ν x * ymCurvature A₁ ρ σ x) -
           Matrix.trace (ymCurvature A₀ μ ν x * ymCurvature A₀ ρ σ x))) ∧
    (∀ μ ν x, A₁ ν (shiftCoord x μ) - A₀ ν (shiftCoord x μ) =
      Ω μ x * (A₁ ν x - A₀ ν x) * ΩInv μ x) ∧
    (∀ μ ρ x, relChernSimonsCurrent A₀ A₁ ρ (shiftCoord x μ) =
      relChernSimonsCurrent A₀ A₁ ρ x) :=
  ⟨fun μ x => (relChernSimonsCurrent_eq_transgression_integral
      (fun ν => (hA₀_c2 ν).differentiable (by norm_num) x)
      (fun ν => (hA₁_c2 ν).differentiable (by norm_num) x) μ).symm,
   fun x => relChernSimonsCurrent_div_eq
      (fun ν => (hA₀_c2 ν).contDiffAt) (fun ν => (hA₁_c2 ν).contDiffAt),
   fun μ ν x => diff_adjoint_tensoriality (hbc₀ μ ν x) (hbc₁ μ ν x),
   fun μ ρ x => relChernSimonsCurrent_periodic_of_same_bc (hΩ_inv μ) (hΩ_c2 μ) (hΩInv_c2 μ)
      hA₀_c2 hA₁_c2 (hbc₀ μ) (hbc₁ μ) ρ x⟩

/-- **Master Theorem 2 (All Smooth `C²` Connections on Twisted `T⁴` Bundles):**
For EVERY smooth `C²` connection on any fixed twisted `'t Hooft` `PSU(N)`, `SO(3)`, `SO(2k + 1)`,
`PSO(4k + 2)`, or `PSO(4k)` bundle on `T⁴`, the exact 4D Chern–Weil integral equals the topological
formula determined by the `'t Hooft` flux (`SO(3)`, `PSU(N)` for `N ≥ 2`, `PSO(4k+2)`, and
`PSO(4k)` yield genuinely fractional charges on `T⁴`; `SO(2k+1)` for `k ≥ 2` is always integer). -/
theorem all_smooth_torus_connections_fractional_instanton_master :
    (∀ {N : ℕ} (_hN : 1 ≤ N) (n : THooftFluxTensor) (A : SmoothTwistedSUNConnection N n),
      chernWeilIntegral4D A.A = (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ (n : THooftFluxTensor) (A : SmoothTwistedSO3Connection n),
      so3InstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
        (so3FracInstanton t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ {k : ℕ} (_hk : 2 ≤ k) (n : THooftFluxTensor) (A : SmoothTwistedSOOddConnection k n),
      soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
        (soOddFracInstanton t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ (k : ℕ) (n : THooftFluxTensor) (A : SmoothTwistedPSO4kPlus2Connection k n),
      soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
        (pso4kPlus2FracInstanton k t4Form (fluxVecOfTensor n) : ℝ)) ∧
    (∀ {k : ℕ} (_hk : 1 ≤ k) (n_s n_c : THooftFluxTensor)
      (A : SmoothTwistedPSO4kConnection k n_s n_c),
      soInstantonIntegral (fun x μ ν => ymCurvature A.A μ ν x) =
        (pso4kFracInstanton k t4Form (fluxVecOfTensor n_s) (fluxVecOfTensor n_c) : ℝ)) :=
  ⟨fun hN n A => smooth_psun_chernWeilIntegral4D_eq hN n A,
   fun n A => smooth_so3_instantonIntegral_eq n A,
   fun hk n A => smooth_soOdd_instantonIntegral_eq hk n A,
   fun k n A => smooth_pso4kPlus2_instantonIntegral_eq k n A,
   fun hk n_s n_c A => smooth_pso4k_instantonIntegral_eq hk n_s n_c A⟩

/-- **Master Theorem 3 (Genuinely Non-Abelian, Non-Constant-Curvature Fractional Witnesses):**
Provides non-vacuous smooth `C²` witnesses on twisted `T⁴` bundles with genuinely fractional
4D Chern–Weil charges:
- `PSU(3)` with `Q = -2/3` (`[A₁, A₂] ≠ 0`, non-constant curvature, non-commuting curvature at both
  a single point and distinct points `x ≠ y`),
- `PSO(6)` with `Q = -3/4` (same four non-abelian/non-constant curvature properties),
- `SO(3)` and `PSU(2)` fractional witnesses with `Q = -1/2`. -/
theorem nonabelian_fractional_instanton_witnesses_master :
    (chernWeilIntegral4D nonAbelianPSU3Connection.A = -(2 / 3 : ℝ)) ∧
    (∃ x y : Fin 4 → ℝ, x ≠ y ∧
      ymCurvature nonAbelianPSU3Connection.A 0 1 x * ymCurvature nonAbelianPSU3Connection.A 2 3 y ≠
        ymCurvature nonAbelianPSU3Connection.A 2 3 y * ymCurvature nonAbelianPSU3Connection.A 0 1 x ∧
      ymCurvature nonAbelianPSU3Connection.A 0 1 x ≠
        ymCurvature nonAbelianPSU3Connection.A 0 1 ![1 / 2, 0, 0, 0]) ∧
    (soInstantonIntegral (fun x μ ν => ymCurvature nonAbelianPSO6Connection.A μ ν x) =
      -(3 / 4 : ℝ)) ∧
    (∃ x y : Fin 4 → ℝ, x ≠ y ∧
      ymCurvature nonAbelianPSO6Connection.A 0 1 x * ymCurvature nonAbelianPSO6Connection.A 2 3 y ≠
        ymCurvature nonAbelianPSO6Connection.A 2 3 y * ymCurvature nonAbelianPSO6Connection.A 0 1 x ∧
      ymCurvature nonAbelianPSO6Connection.A 0 1 x ≠
        ymCurvature nonAbelianPSO6Connection.A 0 1 ![1 / 2, 0, 0, 0]) ∧
    (so3InstantonIntegral (fun x μ ν => ymCurvature (constSOCartanConnection (by omega)
        (so3FluxPhi t4UnitFluxTensor)).A μ ν x) = -(1 / 2 : ℝ)) ∧
    (chernWeilIntegral4D (constTHooftConnection (N := 2) (by omega) t4UnitFluxTensor).A =
      -(1 / 2 : ℝ)) := by
  refine ⟨nonAbelianPSU3Connection_charge, ?_, nonAbelianPSO6Connection_charge, ?_, ?_, ?_⟩
  · have h := nonAbelianPSU3Connection_nontrivial
    exact ⟨0, ![1 / 4, 0, 0, 0], h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩
  · have h := nonAbelianPSO6Connection_nontrivial
    exact ⟨0, ![1 / 4, 0, 0, 0], h.2.2.1.1, h.2.2.1.2, h.2.2.2⟩
  · rw [smooth_so3_instantonIntegral_eq t4UnitFluxTensor
      (constSOCartanConnection (by omega) (so3FluxPhi t4UnitFluxTensor)),
      fluxVecOfTensor_t4UnitFluxTensor]
    unfold so3FracInstanton; rw [t4_pontryagin_unit]; norm_num
  · rw [smooth_psun_chernWeilIntegral4D_eq (by omega) t4UnitFluxTensor
      (constTHooftConnection (N := 2) (by omega) t4UnitFluxTensor),
      fluxVecOfTensor_t4UnitFluxTensor]
    unfold psunFracInstanton; rw [t4_pontryagin_unit]; norm_num

/-- **Master Theorem 4 (Smooth `SU(N)` Gauge Invariance & Global Clutched-Bundle Integer Shifts):**
Packages:
1. Integrated 4D Chern–Weil invariance under arbitrary `C²` `SU(N)` gauge transformations.
2. Unconditionally proved integer Maurer–Cartan degree `deg(periodicHedgehog k) = k ∈ ℤ` on `T³`
   (with concrete degree-1 witness `deg = 1`).
3. Exact all-smooth-connection integer shift: for EVERY `N ≥ 3`, `'t Hooft` flux `n`, `k : ℤ`, and
   EVERY smooth `C²` connection `A : SmoothClutchedSUNConnection N _ n k` obeying the global twisted
   boundary condition of the clutched bundle `clutchedTHooftTransition` (which has unchanged
   `'t Hooft` cocycle `z_{μν}`), `chernWeilIntegral4D A.A = Q₀ + k`.
4. Concrete global degree-1 witness `clutchedGlobalConnection (by omega : 3 ≤ 3) t4UnitFluxTensor 1`
   on twisted `PSU(3)` shifting `-2/3` to `+1/3 = -2/3 + 1`. -/
theorem smooth_suN_gauge_and_clutching_shift_master :
    (∀ {N : ℕ} {g : (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ}
      {A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin N) (Fin N) ℂ},
      (∀ y, g y ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) →
      ContDiff ℝ 2 g → (∀ ν, ContDiff ℝ 2 (A ν)) →
      chernWeilIntegral4D (suNGaugeTransform g A) = chernWeilIntegral4D A) ∧
    (∀ k : ℤ, ∫ y in (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1),
      wzDensity (periodicHedgehog k) y = (k : ℝ)) ∧
    (∫ y in (Set.univ.pi fun _ : Fin 3 => Set.Icc (0 : ℝ) 1),
      wzDensity (periodicHedgehog 1) y = 1) ∧
    (∀ {N : ℕ} (hN : 3 ≤ N) (n : THooftFluxTensor) (k : ℤ)
      (A : SmoothClutchedSUNConnection N (by omega) n k),
      chernWeilIntegral4D A.A =
        (psunFracInstanton N t4Form (fluxVecOfTensor n) : ℝ) + (k : ℝ)) ∧
    (chernWeilIntegral4D (clutchedGlobalConnection (N := 3) (by omega) t4UnitFluxTensor 1).A =
      chernWeilIntegral4D (constTHooftConnection (N := 3) (by omega) t4UnitFluxTensor).A + 1 ∧
     chernWeilIntegral4D (clutchedGlobalConnection (N := 3) (by omega) t4UnitFluxTensor 1).A =
      1 / 3) := by
  refine ⟨fun hg_su hg_c2 hA_c2 => chernWeilIntegral4D_suNGaugeTransform hg_su hg_c2 hA_c2,
    fun k => integral_unitCube3_wzDensity_periodicHedgehog k,
    integral_unitCube3_wzDensity_periodicHedgehog_one.1,
    fun hN n k A => smooth_clutched_psun_chernWeilIntegral4D_eq hN n k A, ?_⟩
  have h0 : chernWeilIntegral4D (constTHooftConnection (N := 3) (by omega) t4UnitFluxTensor).A =
      -(2 / 3 : ℝ) := by
    rw [smooth_psun_chernWeilIntegral4D_eq (by omega) t4UnitFluxTensor
      (constTHooftConnection (N := 3) (by omega) t4UnitFluxTensor),
      fluxVecOfTensor_t4UnitFluxTensor]
    unfold psunFracInstanton; rw [t4_pontryagin_unit]; norm_num
  have h1 : chernWeilIntegral4D (clutchedGlobalConnection (N := 3) (by omega) t4UnitFluxTensor 1).A =
      1 / 3 := by
    rw [smooth_clutched_psun_chernWeilIntegral4D_eq (by omega) t4UnitFluxTensor 1
      (clutchedGlobalConnection (N := 3) (by omega) t4UnitFluxTensor 1),
      fluxVecOfTensor_t4UnitFluxTensor]
    unfold psunFracInstanton; rw [t4_pontryagin_unit]; norm_num
  exact ⟨by linarith, h1⟩

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.SmoothTorusConnections
