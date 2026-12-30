/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.OSHilbert.VacuumDegeneracy
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.StrongCouplingPhase
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.UnconditionalPhi4R2MassGap

/-!
# Broken-Phase `φ⁴₂` Infinite-Volume `ℝ²` OS Hilbert Space and Degenerate Vacuum Subspace

Master entry point assembling the Osterwalder–Schrader Hilbert-space reconstruction and vacuum
degeneracy proof for the `ℤ₂`-symmetric periodic continuum double-well `φ⁴₂` limit
`dwR2SchwingerSym`:

1. **Infinite-Volume `ℝ²` OS Reflection Positivity (`dwR2_os_reflection_positivity`):**
   exact reflection positivity on `PosPolyR2` passed from finite-volume periodic tori `T²_{2^k}`
   along the diagonal subsequence `dwR2Subseq`.
2. **Reconstructed OS Hilbert Space (`DwR2OSHilbert`), Symmetries, and `ℤ₂` Parity Unitary (`Π`):**
   complete real Hilbert space with unit vacuum `‖Ω₀‖ = 1`, strongly continuous spatial
   translation unitary group `U_a`, strongly continuous self-adjoint contractive transfer
   semigroup `T_t` (`t ≥ 0`), and unitary `ℤ₂` field-flip involution `Π` (`Π² = 1`, `Π Ω₀ = Ω₀`,
   `[Π, T_t] = 0`, `[Π, U_a] = 0`, `Π (Φ(f) Ω₀) = -Φ(f) Ω₀`).
3. **Degenerate Vacuum Subspace (`dim ≥ 2`), Zero Spectral Gap, and Non-Clustering
   (`phi4_2d_broken_phase_os_hilbert_master`):**
   exhibits an orthogonal `ℤ₂`-odd spacetime-translation-invariant vacuum `Ω_odd ⊥ Ω₀` and
   orthogonal `Π`-exchanged invariant vacua `Ω_± = (√2)⁻¹ (Ω₀ ± Ω_odd)`, proves
   `2 ≤ Module.rank ℝ V_inv` (with an explicit 2-dimensional invariant subspace `W ≤ V_inv`),
   rules out vacuum uniqueness and any positive spectral gap above `Ω₀`, and proves strict failure
   of cluster decomposition.
4. **Concrete Witness and Weak-vs-Strong-Coupling Contrast
   (`phi4_2d_broken_phase_os_hilbert_witness`, `phi4_2d_weak_vs_strong_coupling_vacuum_contrast`):**
   instantiates at `(m = 1, lam = 1)` and contrasts the degenerate broken-phase vacuum against
   the unique vacuum and spectral mass gap `μ = 1` at weak coupling (`UnconditionalPhi4R2MassGap`).

Note: `dwR2SchwingerSym` is extracted along a subsequence of periodic tori `T²_{2^k}` with no
proved rotation symmetry; consequently, neither Lorentz covariance nor infinite-volume Gibbs-state
purity/extremality of `Ω_±` is claimed.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- **Master Theorem — Broken-Phase `φ⁴₂` Infinite-Volume `ℝ²` OS Hilbert Space & Vacuum Degeneracy:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, the `ℤ₂`-symmetric periodic
continuum limit `dwR2SchwingerSym` satisfies:
1. Exact infinite-volume `ℝ²` OS reflection positivity on `PosPolyR2`;
2. Complete OS Hilbert space `DwR2OSHilbert` with unit vacuum `Ω₀`, strongly continuous spatial
   translation unitary group `U_a`, strongly continuous self-adjoint contractive transfer
   semigroup `T_t` (`t ≥ 0`) commuting with `U_a`, and unitary `ℤ₂` parity involution `Π`
   (`Π² = 1`, `Π Ω₀ = Ω₀`, `[Π, T_t] = 0`, `[Π, U_a] = 0`, `Π (Φ(f) Ω₀) = -Φ(f) Ω₀`);
3. Orthogonal `ℤ₂`-odd spacetime-translation-invariant vacuum `Ω_odd ⊥ Ω₀`, orthogonal
   `Π`-exchanged invariant vacua `Ω_+ ⊥ Ω_-`, and invariant vacuum subspace degeneracy
   `2 ≤ Module.rank ℝ V_inv` with an explicit 2-dimensional subspace `W ≤ V_inv`;
4. Failure of vacuum uniqueness (`∀ t > 0`), zero spectral gap above `Ω₀` (`∀ μ > 0, ∀ t > 0`),
   and strict failure of cluster decomposition on positive-time polynomials.
(The infinite-volume limit is extracted along a subsequence of periodic tori with no proved
rotation symmetry; neither Lorentz covariance nor purity/extremality of `Ω_±` is claimed.) -/
theorem phi4_2d_broken_phase_os_hilbert_master {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    let H := DwR2OSHilbert m hm lam hlam σ hσ_res
    let Ω₀ := dwR2OSVacuum m hm lam hlam σ hσ_res
    let T := dwR2TransferCLM m hm lam hlam σ hσ_res
    let U := dwR2SpaceUnitary m hm lam hlam σ hσ_res
    let P := dwR2ParityUnitary m hm lam hlam σ hσ_res
    let V := dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res
    -- (1) Exact infinite-volume ℝ² OS reflection positivity
    (∀ Q : PosPolyR2, 0 ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res Q Q) ∧
    -- (2) Vacuum, spatial unitaries, transfer semigroup, strong continuity, and ℤ₂ parity unitary
    (‖Ω₀‖ = 1 ∧ Ω₀ ≠ 0) ∧
    ((∀ u, U 0 u = u) ∧
     (∀ a b u, U (a + b) u = U a (U b u)) ∧
     (∀ a, U a Ω₀ = Ω₀) ∧
     (∀ u, Continuous fun a : ℝ => dwR2SpaceCLM m hm lam hlam σ hσ_res a u)) ∧
    ((∀ (t : ℝ) (ht : 0 ≤ t), ‖T t ht‖ ≤ 1) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t) (u v : H), ⟪T t ht u, v⟫_ℝ = ⟪u, T t ht v⟫_ℝ) ∧
     (T 0 le_rfl = ContinuousLinearMap.id ℝ H) ∧
     (∀ (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t),
       T (s + t) (add_nonneg hs ht) = (T s hs).comp (T t ht)) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t), T t ht Ω₀ = Ω₀) ∧
     (∀ (a t : ℝ) (ht : 0 ≤ t) (u : H), T t ht (U a u) = U a (T t ht u)) ∧
     (∀ u, Continuous fun t : {t : ℝ // 0 ≤ t} => T t.1 t.2 u)) ∧
    ((∀ u, P (P u) = u) ∧
     (P Ω₀ = Ω₀) ∧
     (∀ (a : ℝ) (u : H), P (U a u) = U a (P u)) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t) (u : H), P (T t ht u) = T t ht (P u)) ∧
     (∀ f : PosTestFnR2, P (dwR2OSMk m hm lam hlam σ hσ_res (Finsupp.single [f] 1)) =
       -dwR2OSMk m hm lam hlam σ hσ_res (Finsupp.single [f] 1))) ∧
    -- (3) Orthogonal odd invariant vacuum, Π-exchanged orthogonal vacua, and dim(V) ≥ 2
    (∃ Ω_odd : H, ‖Ω_odd‖ = 1 ∧ ⟪Ω₀, Ω_odd⟫_ℝ = 0 ∧ P Ω_odd = -Ω_odd ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), T t ht Ω_odd = Ω_odd) ∧ (∀ a : ℝ, U a Ω_odd = Ω_odd)) ∧
    (∃ Ω_plus Ω_minus : H, ‖Ω_plus‖ = 1 ∧ ‖Ω_minus‖ = 1 ∧ ⟪Ω_plus, Ω_minus⟫_ℝ = 0 ∧
      P Ω_plus = Ω_minus ∧ P Ω_minus = Ω_plus ∧ Ω_plus ∈ V ∧ Ω_minus ∈ V) ∧
    ((2 : Cardinal) ≤ Module.rank ℝ V ∧ ∃ W : Submodule ℝ H, W ≤ V ∧ Module.finrank ℝ W = 2) ∧
    -- (4) Failure of vacuum uniqueness, zero spectral gap, and strict failure of clustering
    (∀ (t : ℝ) (ht : 0 < t), ¬∀ u : H, T t ht.le u = u ↔ u ∈ ℝ ∙ Ω₀) ∧
    (∀ (μ t : ℝ) (_hμ : 0 < μ) (ht : 0 < t),
      ¬∀ u : H, u ∈ (ℝ ∙ Ω₀)ᗮ → ‖T t ht.le u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
    (∃ (Pf Pg : PosPolyR2) (δ : ℝ), 0 < δ ∧
      dwR2VacuumExp m hm lam hlam σ hσ_res Pf = 0 ∧
      dwR2VacuumExp m hm lam hlam σ hσ_res Pg = 0 ∧
      (∀ (t : ℝ) (ht : 0 ≤ t),
        δ ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res Pf (posPolyTimeShift t ht Pf)) ∧
      (∀ (C μ : ℝ), 0 ≤ C → 0 < μ →
        ¬∀ (t : ℝ) (ht : 0 ≤ t),
          |dwR2OSBilinFun m hm lam hlam σ hσ_res Pf (posPolyTimeShift t ht Pf) -
            (dwR2VacuumExp m hm lam hlam σ hσ_res Pf) ^ 2| ≤ C * Real.exp (-μ * t)) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (a : ℝ),
        σ ^ 2 / 8 ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res Pg
          (posPolyTimeShift t ht (posPolySpaceShift a Pf)))) := by
  intro hσ_res H Ω₀ T U P V
  exact ⟨dwR2_os_reflection_positivity m hm lam hlam σ hσ_res,
    ⟨dwR2OSVacuum_norm m hm lam hlam σ hσ_res, dwR2OSVacuum_ne_zero m hm lam hlam σ hσ_res⟩,
    ⟨dwR2SpaceUnitary_zero m hm lam hlam σ hσ_res,
     dwR2SpaceUnitary_add m hm lam hlam σ hσ_res,
     dwR2SpaceUnitary_vacuum m hm lam hlam σ hσ_res,
     dwR2SpaceCLM_strong_continuous m hm lam hlam σ hσ_res⟩,
    ⟨fun _ ht => dwR2TransferCLM_opNorm_le m hm lam hlam σ hσ_res ht,
     fun _ ht u v => dwR2TransferCLM_symm m hm lam hlam σ hσ_res ht u v,
     dwR2TransferCLM_zero m hm lam hlam σ hσ_res,
     fun _ _ hs ht => dwR2TransferCLM_add m hm lam hlam σ hσ_res hs ht,
     fun _ ht => dwR2TransferCLM_vacuum m hm lam hlam σ hσ_res ht,
     fun a _ ht u => dwR2TransferCLM_comm_spaceUnitary m hm lam hlam σ hσ_res a ht u,
     dwR2TransferCLM_strong_continuous m hm lam hlam σ hσ_res⟩,
    ⟨dwR2ParityUnitary_invol m hm lam hlam σ hσ_res,
     dwR2ParityUnitary_vacuum m hm lam hlam σ hσ_res,
     dwR2ParityUnitary_comm_spaceUnitary m hm lam hlam σ hσ_res,
     fun _ ht u => dwR2ParityUnitary_comm_transferCLM m hm lam hlam σ hσ_res ht u,
     dwR2ParityUnitary_single_one m hm lam hlam σ hσ_res⟩,
    dwR2_exists_odd_invariant_vacuum hm hlam hσ,
    dwR2_exists_broken_orthogonal_vacua hm hlam hσ,
    dwR2_invariantVacuumSubspace_rank_ge_two hm hlam hσ,
    fun _ ht => dwR2_nonunique_vacuum hm hlam hσ ht,
    fun _ _ hμ ht => dwR2_no_mass_gap_above_vacuum hm hlam hσ hμ ht,
    dwR2_failure_of_cluster_decomposition hm hlam hσ⟩

/-- **Non-Vacuous Concrete Witness (`m = 1, lam = 1`):**
instantiates `phi4_2d_broken_phase_os_hilbert_master` at unit mass and coupling alongside
`phi4_2d_strong_coupling_phase_transition_witness`, confirming explicit vacuum degeneracy
`dim(V_inv) ≥ 2`, two orthogonal `ℤ₂`-even/odd invariant vacua, zero spectral gap, and strict
failure of cluster decomposition. -/
theorem phi4_2d_broken_phase_os_hilbert_witness :
    let σ : ℝ := dwSSBThreshold zero_lt_one zero_lt_one
    let hσ : dwRescaleThreshold zero_lt_one zero_lt_one ≤ σ :=
      dwSSBThreshold_ge_rescale zero_lt_one zero_lt_one
    let H := DwR2OSHilbert 1 zero_lt_one 1 zero_lt_one σ hσ
    let Ω₀ := dwR2OSVacuum 1 zero_lt_one 1 zero_lt_one σ hσ
    let T := dwR2TransferCLM 1 zero_lt_one 1 zero_lt_one σ hσ
    let U := dwR2SpaceUnitary 1 zero_lt_one 1 zero_lt_one σ hσ
    let P := dwR2ParityUnitary 1 zero_lt_one 1 zero_lt_one σ hσ
    let V := dwR2InvariantVacuumSubspace 1 zero_lt_one 1 zero_lt_one σ hσ
    2 ≤ σ ∧
    ‖Ω₀‖ = 1 ∧
    (∃ Ω_odd : H, ‖Ω_odd‖ = 1 ∧ ⟪Ω₀, Ω_odd⟫_ℝ = 0 ∧ P Ω_odd = -Ω_odd ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), T t ht Ω_odd = Ω_odd) ∧ (∀ a : ℝ, U a Ω_odd = Ω_odd)) ∧
    ((2 : Cardinal) ≤ Module.rank ℝ V ∧ ∃ W : Submodule ℝ H, W ≤ V ∧ Module.finrank ℝ W = 2) ∧
    (∀ (t : ℝ) (ht : 0 < t), ¬∀ u : H, T t ht.le u = u ↔ u ∈ ℝ ∙ Ω₀) ∧
    (∀ (μ t : ℝ) (_hμ : 0 < μ) (ht : 0 < t),
      ¬∀ u : H, u ∈ (ℝ ∙ Ω₀)ᗮ → ‖T t ht.le u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
    (1 / 2 : ℝ) ≤ dwR2SchwingerPlus 1 zero_lt_one 1 zero_lt_one σ hσ 1 (fun _ => unitBumpR2) := by
  intro σ hσ H Ω₀ T U P V
  have hσ2 : 2 ≤ σ := dwSSBThreshold_ge_two zero_lt_one zero_lt_one
  have hmag : (1 / 2 : ℝ) ≤ dwR2SchwingerPlus 1 zero_lt_one 1 zero_lt_one σ hσ 1 (fun _ => unitBumpR2) := by
    have h1 := dwR2SchwingerPlus_unitBump_ge zero_lt_one zero_lt_one (le_refl σ)
    linarith
  obtain ⟨_, ⟨hΩ₀, _⟩, _, _, _, hodd, _, hdim, hnonuniq, hnogap, _⟩ :=
    phi4_2d_broken_phase_os_hilbert_master zero_lt_one zero_lt_one (le_refl σ)
  exact ⟨hσ2, hΩ₀, hodd, hdim, hnonuniq, hnogap, hmag⟩

/-- **Contrast Between Two Separate Continuum 2D `φ⁴₂` Constructions (Weak-Coupling Half-Dirichlet
vs. Deep-Well Periodic Double-Well):**
juxtaposes two distinct continuum `φ⁴₂` constructions in a single theorem (note: no theorem here
links the Half-Dirichlet and periodic double-well constructions, which are not proved to be the
same theory):
1. **Weak-coupling Half-Dirichlet construction (`m = mCluster0, lam = 1`, `UnconditionalPhi4R2MassGap`):**
   spectral mass gap `μ = 1` on `(ℝ ∙ Ω_weak)ᗮ` and unique vacuum `T_t^{weak} u = u ↔ u ∈ ℝ ∙ Ω_weak` (`∀ t > 0`);
2. **Deep-well periodic double-well subsequential construction (`m = 1, lam = 1, σ = dwSSBThreshold 1 1 ≥ 2`):**
   degenerate invariant vacuum subspace (`2 ≤ Module.rank ℝ V_inv`, explicit 2D subspace `W ≤ V_inv`),
   orthogonal `ℤ₂`-odd invariant vacuum `Ω_odd ⊥ Ω₀`, failure of vacuum uniqueness (`∀ t > 0`),
   and zero spectral gap above `Ω₀` (`∀ μ > 0, ∀ t > 0`). -/
theorem phi4_2d_weak_vs_strong_coupling_vacuum_contrast :
    let mW : ℝ := mCluster0
    let hmW : 0 < mW := mCluster0_pos
    let hMB := unconditionalDirichletHDMonotoneAndBounded mW hmW 1 zero_le_one
    let σ : ℝ := dwSSBThreshold zero_lt_one zero_lt_one
    let hσ : dwRescaleThreshold zero_lt_one zero_lt_one ≤ σ :=
      dwSSBThreshold_ge_rescale zero_lt_one zero_lt_one
    -- Weak-coupling phase: mass gap `μ = 1` and unique vacuum
    ((∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert mW hmW 1 zero_le_one hMB),
        u ∈ (ℝ ∙ dirHDOSVacuum mW hmW 1 zero_le_one hMB)ᗮ →
        ‖dirHDTransferCLM mW hmW 1 zero_le_one hMB t ht u‖ ≤ Real.exp (-t) * ‖u‖) ∧
     (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert mW hmW 1 zero_le_one hMB),
        dirHDTransferCLM mW hmW 1 zero_le_one hMB t ht.le u = u ↔
          u ∈ ℝ ∙ dirHDOSVacuum mW hmW 1 zero_le_one hMB)) ∧
    -- Strong-coupling broken phase: degenerate vacuum subspace (`dim ≥ 2`) and zero spectral gap
    ((2 : Cardinal) ≤ Module.rank ℝ (dwR2InvariantVacuumSubspace 1 zero_lt_one 1 zero_lt_one σ hσ) ∧
     (∀ (t : ℝ) (ht : 0 < t),
       ¬∀ u : DwR2OSHilbert 1 zero_lt_one 1 zero_lt_one σ hσ,
         dwR2TransferCLM 1 zero_lt_one 1 zero_lt_one σ hσ t ht.le u = u ↔
           u ∈ ℝ ∙ dwR2OSVacuum 1 zero_lt_one 1 zero_lt_one σ hσ) ∧
     (∀ (μ t : ℝ) (_hμ : 0 < μ) (ht : 0 < t),
       ¬∀ u : DwR2OSHilbert 1 zero_lt_one 1 zero_lt_one σ hσ,
         u ∈ (ℝ ∙ dwR2OSVacuum 1 zero_lt_one 1 zero_lt_one σ hσ)ᗮ →
         ‖dwR2TransferCLM 1 zero_lt_one 1 zero_lt_one σ hσ t ht.le u‖ ≤
           Real.exp (-μ * t) * ‖u‖)) := by
  intro mW hmW hMB σ hσ
  obtain ⟨_, _, _, hgapW, huniqW, _⟩ := phi4_2d_R2_weak_coupling_mass_gap_witness
  obtain ⟨_, _, _, ⟨hrankS, _⟩, hnonuniqS, hnogapS, _⟩ := phi4_2d_broken_phase_os_hilbert_witness
  exact ⟨⟨hgapW, huniqW⟩, ⟨hrankS, hnonuniqS, hnogapS⟩⟩

end

end SymmetryPhysics.QFT2D.Phi42D
