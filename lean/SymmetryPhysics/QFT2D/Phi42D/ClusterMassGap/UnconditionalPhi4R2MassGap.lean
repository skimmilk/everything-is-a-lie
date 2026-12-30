/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBoxDecay
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterScaling

/-!
# Unconditional Continuum Weak-Coupling `φ⁴₂` Mass Gap and Unique Vacuum on `ℝ²`

Assembles the fine-lattice BBF cluster expansion (`ContinuumClusterDecay`), the exact
odd-subdivision lattice-to-continuum bridge (`ContinuumClusterBridge`, `ContinuumClusterBoxDecay`),
exact `φ⁴₂` spatial scaling (`ContinuumClusterScaling`), and the Osterwalder–Schrader real-time
spectral bridge (`unconditional_phi4_2d_R2_os_realtime_master`) to prove an **unconditional
continuum weak-coupling spectral mass gap and unique vacuum** for interacting `φ⁴₂` on `ℝ²`
(`phi4R2HDSchwinger`):

1. **Strictly `(δ, L)`-free weak-coupling constants (`phi4R2WeakCouplingThreshold`,
   `phi4R2MassGapRate`):**
   explicit positive constants `c₀ = 1 / mCluster0 ^ 2 > 0` and `c₁ = 1 / mCluster0 > 0`
   depending only on universal mathematical constants, independent of lattice spacing `δ` and
   box size `L`.
2. **Infinite-volume `ℝ²` exponential clustering (`phi4R2HD_list_connected_decay_ref`,
   `phi4R2HD_list_connected_decay_weak`, `phi4R2HD_os_connected_decay_weak`):**
   passes `L → ∞` along `dirSquare 0 (0, 0) (2 (k + 1))` via `phi4R2HDSchwinger_tendsto_of_cofinal`,
   extends from large `t` to all `t ≥ 0`, rescales from `mCluster0` to the full weak-coupling cone
   `0 < m`, `0 ≤ lam ≤ phi4R2WeakCouplingThreshold * m ^ 2`, and lifts to all `PosPolyR2`.
3. **Unconditional Weak-Coupling Mass Gap & Unique Vacuum
   (`unconditional_phi4_2d_R2_weak_coupling_mass_gap`):**
   for every `m > 0` and `0 ≤ lam ≤ phi4R2WeakCouplingThreshold * m ^ 2`, proves:
   - `‖dirHDTransferCLM m hm lam hlam hMB t ht u‖ ≤ Real.exp (-(phi4R2MassGapRate * m) * t) * ‖u‖`
     for all `t ≥ 0` and all `u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ`;
   - `dirHDTransferCLM m hm lam hlam hMB t ht.le u = u ↔ u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam hMB`
     for all `t > 0` (unique vacuum);
   - strict positivity of the continuum two-point function on `smoothBumpR2 1`.
4. **Concrete Interacting Witness (`phi4_2d_R2_weak_coupling_mass_gap_witness`):**
   explicit non-vacuous interacting parameter point `(m = mCluster0, lam = 1 > 0)` satisfying
   the weak-coupling cone and exhibiting spectral mass gap `μ = 1` and unique vacuum.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Strictly `(δ, L)`-Free Weak-Coupling Threshold and Mass-Gap Rate -/

/-- Explicit `(δ, L)`-independent weak-coupling threshold `c₀ = 1 / mCluster0² > 0`.
Every `(m, lam)` with `0 < m` and `0 ≤ lam ≤ phi4R2WeakCouplingThreshold * m ^ 2`
lies in the continuum weak-coupling cluster-expansion regime. -/
def phi4R2WeakCouplingThreshold : ℝ := 1 / mCluster0 ^ 2

/-- Explicit `(δ, L)`-independent continuum mass-gap rate `c₁ = 1 / mCluster0 > 0`.
Every `(m, lam)` in the weak-coupling cone has continuum spectral mass gap
`μ = phi4R2MassGapRate * m > 0`. -/
def phi4R2MassGapRate : ℝ := 1 / mCluster0

theorem phi4R2WeakCouplingThreshold_pos : 0 < phi4R2WeakCouplingThreshold :=
  div_pos zero_lt_one (pow_pos mCluster0_pos 2)

theorem phi4R2MassGapRate_pos : 0 < phi4R2MassGapRate :=
  div_pos zero_lt_one mCluster0_pos

/-! ### 2. Infinite-Volume `ℝ²` Exponential Clustering at Reference Mass `m ≥ mCluster0` -/

private theorem isCofinal_dirSquare_double_seq :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k : ℕ => dirSquare 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ))) := by
  intro R hR
  obtain ⟨N, hN⟩ := isCofinal_dirSquare_seq 0 (0, 0) R hR
  refine ⟨N, fun k hk x hx => ?_⟩
  have hmem := hN k hk hx
  rw [mem_dirSquare_zero_iff] at hmem ⊢
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  exact ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩,
         ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩

/-- Infinite-volume `ℝ²` exponential list-monomial clustering at any `m ≥ mCluster0`, `0 ≤ lam ≤ 1`,
with `(δ, L)`-independent exponential decay rate `1`. -/
theorem phi4R2HD_list_connected_decay_ref {m lam : ℝ} (hm : mCluster0 ≤ m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (l₁ l₂ : List TestFnR2) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |dirHDInfListSchwinger m hm_pos lam hlam0 (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm_pos lam hlam0 l₁ *
          dirHDInfListSchwinger m hm_pos lam hlam0 l₂| ≤
        C * Real.exp (-1 * t) := by
  intro hm_pos
  let R₁ : ℕ := (l₁.map TestFnR2.suppRadius).foldr max 1
  let R₂ : ℕ := (l₂.map TestFnR2.suppRadius).foldr max 1
  let T₀ : ℝ := 2 * ((R₁ + R₂ : ℕ) : ℝ) + 10
  obtain ⟨C₀, hC₀_nn, hbox⟩ := dirHDSchwinger_connected_decay_box hm hlam0 hlam1 l₁ l₂
  refine dirHDInfListSchwinger_connected_decay_of_large_t hm_pos hlam0 l₁ l₂
    (T₀ := T₀) (by positivity) hC₀_nn fun t ht => ?_
  let l₂t := l₂.map (TestFnR2.translate (t, 0))
  let l_all := l₁ ++ l₂t
  let Λ : ℕ → Set (ℝ × ℝ) := fun k => dirSquare 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ))
  have hΛsq : ∀ k, IsDirSquare (Λ k) := fun k => ⟨0, (0, 0), 2 * ((k + 1 : ℕ) : ℝ), by positivity, rfl⟩
  have hlim_all := phi4R2HDSchwinger_tendsto_of_cofinal hm_pos hlam0 hΛsq
    isCofinal_dirSquare_double_seq l_all.length (fun i => l_all.get i)
  have hlim_1 := phi4R2HDSchwinger_tendsto_of_cofinal hm_pos hlam0 hΛsq
    isCofinal_dirSquare_double_seq l₁.length (fun i => l₁.get i)
  have hlim_2t := phi4R2HDSchwinger_tendsto_of_cofinal hm_pos hlam0 hΛsq
    isCofinal_dirSquare_double_seq l₂t.length (fun i => l₂t.get i)
  -- Translate invariance in `ℝ²`: `dirHDInfListSchwinger l₂t = dirHDInfListSchwinger l₂`
  have htr2 : phi4R2HDSchwinger m hm_pos lam hlam0 l₂t.length (fun i => l₂t.get i) =
      dirHDInfListSchwinger m hm_pos lam hlam0 l₂ := by
    unfold dirHDInfListSchwinger
    have hlen : l₂t.length = l₂.length := List.length_map _
    have hcast : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (g₁ : Fin k₁ → TestFnR2) (g₂ : Fin k₂ → TestFnR2),
        (∀ i : Fin k₁, g₁ i = g₂ (Fin.cast hk i)) →
        phi4R2HDSchwinger m hm_pos lam hlam0 k₁ g₁ = phi4R2HDSchwinger m hm_pos lam hlam0 k₂ g₂ := by
      intro k₁ k₂ hk g₁ g₂ hfg; subst hk; congr 1; funext i; exact hfg i
    calc phi4R2HDSchwinger m hm_pos lam hlam0 l₂t.length (fun i => l₂t.get i)
        = phi4R2HDSchwinger m hm_pos lam hlam0 l₂.length (fun i => (l₂.get i).translate (t, 0)) :=
          hcast hlen _ _ fun i => by
            change (l₂.map (TestFnR2.translate (t, 0)))[i.1] = (l₂[i.1]'(hlen ▸ i.2)).translate (t, 0)
            exact List.getElem_map _
      _ = phi4R2HDSchwinger m hm_pos lam hlam0 l₂.length (fun i => l₂.get i) :=
          phi4R2HDSchwinger_translate hm_pos hlam0 (t, 0) l₂.length (fun i => l₂.get i)
      _ = dirHDInfSchwinger m hm_pos lam hlam0 l₂.length (fun i => l₂.get i) := rfl
  rw [htr2] at hlim_2t
  have hlim_abs := (hlim_all.sub (hlim_1.mul hlim_2t)).abs
  change |phi4R2HDSchwinger m hm_pos lam hlam0 l_all.length (fun i => l_all.get i) -
      phi4R2HDSchwinger m hm_pos lam hlam0 l₁.length (fun i => l₁.get i) *
        dirHDInfListSchwinger m hm_pos lam hlam0 l₂| ≤ C₀ * Real.exp (-1 * t)
  rw [show (-1 : ℝ) * t = -t by ring]
  refine le_of_tendsto hlim_abs ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈t⌉₊ + R₁ + R₂ + 6)] with k hk
  have hk1 : ⌈t⌉₊ + R₁ + R₂ + 6 ≤ k + 1 := by omega
  have h2k : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
  have hbd := hbox t ht (k + 1) hk1
  dsimp only [Λ]
  rw [dirHDSchwingerSet_dirSquare m hm_pos lam hlam0 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k,
    dirHDSchwingerSet_dirSquare m hm_pos lam hlam0 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k,
    dirHDSchwingerSet_dirSquare m hm_pos lam hlam0 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k]
  exact hbd

/-! ### 3. Scaling to the Full Weak-Coupling Cone `0 < m`, `0 ≤ lam ≤ c₀ * m²` -/

/-- Infinite-volume `ℝ²` exponential list-monomial clustering for every `m > 0` and
`0 ≤ lam ≤ phi4R2WeakCouplingThreshold * m ^ 2` at the `(δ, L)`-free rate
`μ = phi4R2MassGapRate * m > 0`. -/
theorem phi4R2HD_list_connected_decay_weak {m lam : ℝ} (hm : 0 < m) (hlam0 : 0 ≤ lam)
    (hweak : lam ≤ phi4R2WeakCouplingThreshold * m ^ 2) :
    ∀ l₁ l₂ : List TestFnR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      |dirHDInfListSchwinger m hm lam hlam0 (l₁ ++ l₂.map (TestFnR2.translate (t, 0))) -
        dirHDInfListSchwinger m hm lam hlam0 l₁ *
          dirHDInfListSchwinger m hm lam hlam0 l₂| ≤
        C * Real.exp (-(phi4R2MassGapRate * m) * t) := by
  have hlam'1 : lam * (mCluster0 / m) ^ 2 ≤ 1 := by
    have hpos : 0 < mCluster0 ^ 2 := pow_pos mCluster0_pos 2
    have hm2 : 0 < m ^ 2 := pow_pos hm 2
    have hmul := mul_le_mul_of_nonneg_right hweak (div_nonneg hpos.le hm2.le)
    have hcancel : phi4R2WeakCouplingThreshold * m ^ 2 * (mCluster0 ^ 2 / m ^ 2) = 1 := by
      unfold phi4R2WeakCouplingThreshold; field_simp [mCluster0_pos.ne', hm.ne']
    rw [div_pow]; linarith
  have hres := dirHDInfListSchwinger_connected_decay_of_rescale (μ₀ := 1) hm mCluster0_pos hlam0
    (phi4R2HD_list_connected_decay_ref le_rfl (mul_nonneg hlam0 (sq_nonneg _)) hlam'1)
  have hrate : (1 : ℝ) * (m / mCluster0) = phi4R2MassGapRate * m := by
    unfold phi4R2MassGapRate; ring
  simpa only [hrate] using hres

/-- Infinite-volume `ℝ²` exponential clustering on all `PosPolyR2` Osterwalder–Schrader
observables in the weak-coupling cone `0 < m`, `0 ≤ lam ≤ phi4R2WeakCouplingThreshold * m ^ 2`. -/
theorem phi4R2HD_os_connected_decay_weak {m lam : ℝ} (hm : 0 < m) (hlam0 : 0 ≤ lam)
    (hweak : lam ≤ phi4R2WeakCouplingThreshold * m ^ 2) :
    ∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |dirHDInfOSBilinFun m hm lam hlam0 P (posPolyTimeShift t ht P) -
        (dirHDVacuumExp m hm lam hlam0 P) ^ 2| ≤
        C * Real.exp (-(phi4R2MassGapRate * m) * t) :=
  dirHDInfOSBilinFun_connected_decay_of_list_decay hm hlam0
    (phi4R2HD_list_connected_decay_weak hm hlam0 hweak)

/-! ### 4. Headline Master Theorem: Unconditional Continuum Weak-Coupling `φ⁴₂` Mass Gap -/

/-- **Unconditional Continuum Weak-Coupling `φ⁴₂` Mass Gap and Unique Vacuum on `ℝ²`:**
there exist explicit, strictly `(δ, L)`-independent universal positive constants
`c₀ = phi4R2WeakCouplingThreshold > 0` and `c₁ = phi4R2MassGapRate > 0` such that for EVERY
mass `m > 0` and EVERY coupling `0 ≤ lam ≤ c₀ * m ^ 2`, the infinite-volume continuum
Half-Dirichlet `φ⁴₂` theory on `ℝ²` (`phi4R2HDSchwinger m hm lam hlam0`) with OS Hilbert
space `DirHDOSHilbert` and transfer semigroup `dirHDTransferCLM` satisfies unconditionally:

1. **Exponential clustering on all `PosPolyR2`** at the `(δ, L)`-free rate `μ = c₁ * m > 0`;
2. **Continuum spectral mass gap `μ = c₁ * m > 0`:**
   `‖T_t u‖ ≤ exp (-μ * t) * ‖u‖` for all `t ≥ 0` and all `u ∈ (ℝ ∙ Ω)ᗮ`;
3. **Unique vacuum:**
   `T_t u = u ↔ u ∈ ℝ ∙ Ω` for every `t > 0`;
4. **Strict two-point positivity:**
   `0 < phi4R2HDSchwinger m hm lam hlam0 2 (fun _ => TestFnR2.smoothBumpR2 1)` (this ensures the
   reconstructed Hilbert space is non-trivial, though it also holds for the free field and does not
   by itself separate the theory from a free field). -/
theorem unconditional_phi4_2d_R2_weak_coupling_mass_gap {m lam : ℝ} (hm : 0 < m)
    (hlam0 : 0 ≤ lam) (hweak : lam ≤ phi4R2WeakCouplingThreshold * m ^ 2) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam0
    let μ : ℝ := phi4R2MassGapRate * m
    0 < μ ∧
    (∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      |dirHDInfOSBilinFun m hm lam hlam0 P (posPolyTimeShift t ht P) -
        (dirHDVacuumExp m hm lam hlam0 P) ^ 2| ≤ C * Real.exp (-μ * t)) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam0 hMB),
      u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam0 hMB)ᗮ →
      ‖dirHDTransferCLM m hm lam hlam0 hMB t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
    (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam0 hMB),
      dirHDTransferCLM m hm lam hlam0 hMB t ht.le u = u ↔
        u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam0 hMB) ∧
    0 < phi4R2HDSchwinger m hm lam hlam0 2 (fun _ => TestFnR2.smoothBumpR2 1) := by
  intro hMB μ
  have hμ : 0 < μ := mul_pos phi4R2MassGapRate_pos hm
  have hclust := phi4R2HD_os_connected_decay_weak hm hlam0 hweak
  have hspec := (unconditional_phi4_2d_R2_os_realtime_master hm hlam0).2.2.2.2.1 hμ hclust
  exact ⟨hμ, hclust, hspec.1, hspec.2, phi4R2HDSchwinger_twoPoint_pos hm hlam0⟩

/-! ### 5. Concrete Non-Vacuous Interacting Witness `(m = mCluster0, lam = 1)` -/

/-- **Concrete Interacting Continuum Witness (`phi4_2d_R2_weak_coupling_mass_gap_witness`):**
instantiates `unconditional_phi4_2d_R2_weak_coupling_mass_gap` at the explicit interacting
parameter point `(m = mCluster0 > 0, lam = 1 > 0)` in the weak-coupling cone, confirming
non-vacuity with explicit spectral mass gap `μ = phi4R2MassGapRate * mCluster0 = 1 > 0`,
unique vacuum, and strictly positive two-point function. -/
theorem phi4_2d_R2_weak_coupling_mass_gap_witness :
    let m : ℝ := mCluster0
    let hm : 0 < m := mCluster0_pos
    let lam : ℝ := 1
    let hlam0 : 0 ≤ lam := zero_le_one
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam0
    0 < lam ∧
    lam ≤ phi4R2WeakCouplingThreshold * m ^ 2 ∧
    phi4R2MassGapRate * m = 1 ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam0 hMB),
      u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam0 hMB)ᗮ →
      ‖dirHDTransferCLM m hm lam hlam0 hMB t ht u‖ ≤ Real.exp (-t) * ‖u‖) ∧
    (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam0 hMB),
      dirHDTransferCLM m hm lam hlam0 hMB t ht.le u = u ↔
        u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam0 hMB) ∧
    0 < phi4R2HDSchwinger m hm lam hlam0 2 (fun _ => TestFnR2.smoothBumpR2 1) := by
  intro m hm lam hlam0 hMB
  have hweak : lam ≤ phi4R2WeakCouplingThreshold * m ^ 2 := by
    dsimp only [lam, m, phi4R2WeakCouplingThreshold]
    have hne : mCluster0 ^ 2 ≠ 0 := (pow_pos mCluster0_pos 2).ne'
    rw [one_div, inv_mul_cancel₀ hne]
  have hrate : phi4R2MassGapRate * m = 1 := by
    dsimp only [m, phi4R2MassGapRate]; field_simp [mCluster0_pos.ne']
  obtain ⟨_, _, hgap, huniq, hpos2⟩ :=
    unconditional_phi4_2d_R2_weak_coupling_mass_gap hm hlam0 hweak
  refine ⟨zero_lt_one, hweak, hrate, ?_, huniq, hpos2⟩
  intro t ht u hu
  simpa only [hrate, neg_mul, one_mul] using hgap t ht u hu

end

end SymmetryPhysics.QFT2D.Phi42D
