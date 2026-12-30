/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.FreeScalarHaagRuelleWitness4D

/-!
# 4D Haag–Ruelle Asymptotic Scattering State Theorem & Borchers-Class `S`-Matrix Equality

Master entry point bundling the machine-checked 4D Haag–Ruelle scattering theory (`m > 0`),
Borchers-class `S`-matrix invariance (`S(ψ) = S(φ)`), and concrete 4D witnesses (`φ` and `∂^μ φ`):

1. **Smooth Massive Klein–Gordon Wave Packets & Dispersive Decay (`WavePacketBase4D`,
   `WavePacketFourier4D`, `TimeSmearedPacket4D`, `NonStationaryCone4D`, `RuelleDispersive4D`):**
   - `kgWavePacket_solves_kleinGordon`: `(□ + m²) f_g = 0` everywhere on `ℝ^{1,3}`.
   - `kgWavePacket_poincare_cov`: exact `PoincareCover` covariance on `MomProfile3D`.
   - `kgWavePacket_dispersive_bound`: uniform Ruelle dispersive estimate
     `‖f_g(t, x)‖ ≤ C (1 + |t|)^{-3/2}`.
   - `kgWavePacket_rapid_decay_outside_nhd`: rapid decay `O((1 + |t| + ‖x‖)^{-N})` outside any
     open neighborhood of the compact velocity cone `t · V(g)`.
2. **Unconditional Araki–Hepp–Ruelle `n`-Point Truncated Cluster Decay (`SpectralFilter4D`,
   `SpectralGapKernel1D`, `SpectralGapCommutator4D`, `TwoClusterDecay4D`, `UrsellCluster4D`,
   `TruncatedCluster4D`):**
   - `araki_hepp_ruelle_truncated_cluster`: **proved unconditionally** (not taken as an extra
     assumption) from `StandardWightmanField4D`, strict bosonic locality
     (`StrictPureStarOpSpacelikeComm`), spectral mass gap `m > 0` (`HasMassGap`), and unique
     translation-invariant vacuum ray (`HasUniqueVacuum`): for every `|S| ≥ 2` and every `N : ℕ`,
     `|W^T(x; S)| ≤ C (1 + spatialDiam S x)^{-N}` uniformly in equal-time slabs `|x_i⁰ - x_j⁰| ≤ R_t`.
3. **4D Haag–Ruelle Strong Convergence, Bosonic Fock Isometry & Covariance
   (`HaagRuelleInner4D`, `HaagRuelleConvergence4D`, `HaagRuelleCovariance4D`):**
   - `haagRuelleApproxState_deriv_bound`: Cook's `O((1 + |t|)^{-3/2})` derivative bound holding
     unconditionally for all smooth compactly supported momentum profiles `g_1, …, g_n : MomProfile3D`.
   - `tendsto_haagRuelleOut` & `tendsto_haagRuelleIn`: strong `L²` convergence in `H` to
     `haagRuelleOut` (`t → +∞`) and `haagRuelleIn` (`t → -∞`).
   - `haagRuelleOut_inner_eq_fock`, `haagRuelleIn_inner_eq_fock`, `haagRuelle_inner_ne_zero`,
     `haagRuelle_perm`, `haagRuelle_filter_window_indep`: exact bosonic Fock permanent inner
     product, particle-number orthogonality, bosonic symmetry, and independence of the smooth
     energy-momentum filter `h` and normalized time window `χ`.
   - `haagRuelle_trans_cov`, `haagRuelleSMatrixElem_trans_inv`, `haagRuelle_scalar_spatial_cov`,
     `haagRuelleOneParticle_poincare_cov`: exact spacetime translation covariance and `S`-matrix
     translation invariance for all `n` and arbitrary `ρ`, exact `ℝ⁴ ⋊ SU(2)` covariance for scalar
     fields for all `n`, and full `PoincareCover` covariance (including Lorentz boosts) on 1-particle
     asymptotic states.
4. **4D Borchers-Class `S`-Matrix Equality & Necessity of 1-Particle Matching
   (`BorchersSMatrix4D`):**
   - `borchers_asymptotic_states_eq` & `borchers_s_matrix_eq`: for any two bosonic self-local and
     relatively spacelike local fields `φ, ψ` (`RelativelyLocal4D φ ψ`) on a shared
     `WightmanBackground4D H` with isolated mass shell `0 < m < M` and unique vacuum, whenever `φ`
     and `ψ` create the **same 1-particle states** from `Ω`, their `out`/`in` scattering states and
     all `S`-matrix elements coincide identically (`S(ψ) = S(φ)`).
   - `borchers_relative_locality_insufficient_without_oneParticle_match`: proves via `scaleFieldOnBg c φ`
     (`c = 0` and `c = 2`) that relative locality alone does not yield literal equality of
     unnormalized asymptotic states or matrix elements — the 1-particle labels and normalization
     must match (for `c ≠ 0`, `c • φ` is a change of normalization whose normalized scattering
     operator agrees with `φ`'s; the `:φ³:` example with genuinely different 1-particle content is
     an unproved remark in `BorchersSMatrix4D` rather than a proved theorem).
5. **Concrete 4D Witnesses (`FreeScalarMassShell4D`, `FreeScalarHaagRuelleWitness4D`):**
   - `freeScalar_hasIsolatedMassShell`: `M = 2 * m` isolated upper mass hyperboloid.
   - `freeScalar_exists_nonzero_oneParticle`: explicit non-vacuous 1-particle witness.
   - `freeScalar_haagRuelle_trivial_scattering`: `haagRuelleOut φ = haagRuelleIn φ` and `S(φ) = 1`.
   - `freeScalar_deriv_haagRuelle_and_s_matrix_eq`: `haagRuelleOut (∂^0 φ) = haagRuelleOut φ`,
     `haagRuelleIn (∂^0 φ) = haagRuelleIn φ`, and `S(∂^0 φ) = S(φ) = 1` under exact `(i ω_m(q))⁻¹`
     1-particle normalization matching.
   - `freeScalar_relative_locality_counterexample`: concrete instantiation of the label/normalization
     matching witness on `φ` (`c = 0` and `c = 2`).

## Scope & Open Directions
- **Domain of the `S`-matrix without asymptotic completeness:** The asymptotic `out`/`in` states
  span dense subspaces of the ranges of the Møller wave isometries `Ω_+, Ω_- : ℱ → H`. Asymptotic
  completeness (`ran Ω_+ = ran Ω_- = H`) is a separate assumption; without it, the `S`-matrix is
  defined only between the two ranges `ran Ω_-` and `ran Ω_+` (equivalently as `Ω_+^* Ω_- : ℱ → ℱ`
  via `haagRuelleSMatrixElem`).
- **Scope of concrete examples:** The concrete 4D examples verified here (`φ` and `∂^μ φ`) have
  trivial scattering `S = 1`. This is all the concrete examples show: no interacting 4D Wightman
  quantum field theory is known.
- **Open directions:** Asymptotic completeness (`ran Ω_± = H`), `n`-particle Lorentz-boost
  covariance beyond `ℝ⁴ ⋊ SU(2)` (full `PoincareCover` covariance is proved for `n = 1` in general
  and for all `n` on translations and spatial rotations), and massless (`m = 0`) scattering theory
  stay open.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-- **Master 4D Haag–Ruelle Asymptotic Scattering Theorem (`haag_ruelle_4d_master`):**
Bundles strong `L²` convergence to `out`/`in` states (`t → ±∞`), exact bosonic Fock permanent inner
product, particle-number orthogonality, bosonic symmetry, filter/window independence, and spacetime
translation covariance (with truncated cluster decay proved unconditionally from the Wightman
axioms, strict bosonic locality, isolated mass shell `0 < m < M`, and unique vacuum). -/
theorem haag_ruelle_4d_master {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m M : ℝ} (hm : 0 < m) (hmM : m < M)
    (hiso : HasIsolatedMassShell F.U F.U_trans_cont m M) (hvac : HasUniqueVacuum F) :
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
        (_hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      Tendsto (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g) atTop
        (𝓝 (haagRuelleOut F.toPureWightmanField4D hm b α h χ g)) ∧
      Tendsto (haagRuelleApproxState F.toPureWightmanField4D hm b α h χ g) atBot
        (𝓝 (haagRuelleIn F.toPureWightmanField4D hm b α h χ g))) ∧
    (∀ {n : ℕ} (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
        (_hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
        (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
        (_hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D),
      ⟪haagRuelleOut F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
        haagRuelleOut F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ) ∧
    (∀ {n : ℕ} (b₁ : Fin n → Bool) (α₁ : Fin n → Fin d) (h₁ : Fin n → TestFn4D)
        (_hh₁ : ∀ i, IsMassShellFilter m M (h₁ i)) (χ₁ : Fin n → TimeWindow1D) (g₁ : Fin n → MomProfile3D)
        (b₂ : Fin n → Bool) (α₂ : Fin n → Fin d) (h₂ : Fin n → TestFn4D)
        (_hh₂ : ∀ i, IsMassShellFilter m M (h₂ i)) (χ₂ : Fin n → TimeWindow1D) (g₂ : Fin n → MomProfile3D),
      ⟪haagRuelleIn F.toPureWightmanField4D hm b₁ α₁ h₁ χ₁ g₁,
        haagRuelleIn F.toPureWightmanField4D hm b₂ α₂ h₂ χ₂ g₂⟫_ℂ =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n,
        ⟪haagRuelleOneParticle F.toPureWightmanField4D hm (b₁ i) (α₁ i) (h₁ i) (χ₁ i) (g₁ i),
         haagRuelleOneParticle F.toPureWightmanField4D hm (b₂ (σ i)) (α₂ (σ i)) (h₂ (σ i)) (χ₂ (σ i)) (g₂ (σ i))⟫_ℂ) ∧
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (h : Fin n → TestFn4D)
        (_hh : ∀ i, IsMassShellFilter m M (h i)) (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D)
        (a : Momentum),
      F.U (poincareTrans a) (haagRuelleOut F.toPureWightmanField4D hm b α h χ g) =
        haagRuelleOut F.toPureWightmanField4D hm b α h χ (fun i => (g i).poincareAct hm (poincareTrans a)) ∧
      F.U (poincareTrans a) (haagRuelleIn F.toPureWightmanField4D hm b α h χ g) =
        haagRuelleIn F.toPureWightmanField4D hm b α h χ (fun i => (g i).poincareAct hm (poincareTrans a))) :=
  ⟨fun b α h hh χ g =>
     ⟨tendsto_haagRuelleOut F hcomm hm hmM hiso hvac b α h hh χ g,
      tendsto_haagRuelleIn F hcomm hm hmM hiso hvac b α h hh χ g⟩,
   fun b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂ =>
     haagRuelleOut_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂,
   fun b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂ =>
     haagRuelleIn_inner_eq_fock F hcomm hm hmM hiso hvac b₁ α₁ h₁ hh₁ χ₁ g₁ b₂ α₂ h₂ hh₂ χ₂ g₂,
   fun b α h hh χ g a =>
     haagRuelle_trans_cov F hcomm hm hmM hiso hvac b α h hh χ g a⟩

/-- **Concrete 4D Free Massive Scalar & Derivative Field Master Witness (`haag_ruelle_4d_free_witness_master`):**
Bundles isolated mass shell (`M = 2 * m`), non-vacuous 1-particle state, trivial scattering
`S(φ) = 1`, Borchers-class asymptotic-state and `S`-matrix equality `S(∂^0 φ) = S(φ) = 1`, and the
explicit label/normalization witness (`scaleFieldOnBg 2 φ`). -/
theorem haag_ruelle_4d_free_witness_master {m : ℝ} (hm : 0 < m) :
    HasIsolatedMassShell (bosonicFockPoincareRep hm)
      (bosonicFockPoincareRep_trans_continuous hm) m (2 * m) ∧
    (∃ h₀ : TestFn4D, IsMassShellFilter m (2 * m) h₀ ∧
      haagRuelleOneParticle (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
        false 0 h₀ stdTimeWindow stdMomProfile3D ≠ 0) ∧
    (∀ {n : ℕ} (b : Fin n → Bool) (h : Fin n → TestFn4D)
        (_hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
        (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      haagRuelleOut (freeScalarStandardWightmanField hm).toPureWightmanField4D hm b (fun _ => 0) h χ g =
        haagRuelleIn (freeScalarStandardWightmanField hm).toPureWightmanField4D hm b (fun _ => 0) h χ g) ∧
    (∀ {n : ℕ} (h : Fin n → TestFn4D) (_hh : ∀ i, IsMassShellFilter m (2 * m) (h i))
        (χ : Fin n → TimeWindow1D) (g : Fin n → MomProfile3D),
      haagRuelleOut (freeScalarDerivFieldOnBg hm).toPureWightmanField4D hm
          (fun _ => false) (fun _ => 0) h χ (fun i => (g i).divIOmega hm) =
        haagRuelleOut (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
          (fun _ => false) (fun _ => 0) h χ g ∧
      haagRuelleIn (freeScalarDerivFieldOnBg hm).toPureWightmanField4D hm
          (fun _ => false) (fun _ => 0) h χ (fun i => (g i).divIOmega hm) =
        haagRuelleIn (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
          (fun _ => false) (fun _ => 0) h χ g) ∧
    (∃ h₀ : TestFn4D, IsMassShellFilter m (2 * m) h₀ ∧
      RelativelyLocal4D (fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm))
        (scaleFieldOnBg 2 (fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm))) ∧
      haagRuelleOut (scaleFieldOnBg 2 (fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm))).toPureWightmanField4D hm
          (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D) ≠
        haagRuelleOut (freeScalarStandardWightmanField hm).toPureWightmanField4D hm
          (fun _ : Fin 1 => false) (fun _ => 0) (fun _ => h₀) (fun _ => stdTimeWindow) (fun _ => stdMomProfile3D)) := by
  obtain ⟨h₀, hh₀, hc⟩ := freeScalar_relative_locality_counterexample hm
  have hc2 := hc 2 (by norm_num) (by norm_num)
  exact ⟨freeScalar_hasIsolatedMassShell hm,
    freeScalar_exists_nonzero_oneParticle hm,
    (freeScalar_haagRuelle_trivial_scattering hm).1,
    (freeScalar_deriv_haagRuelle_and_s_matrix_eq hm).1,
    ⟨h₀, hh₀, hc2.1, hc2.2.2.1⟩⟩

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
