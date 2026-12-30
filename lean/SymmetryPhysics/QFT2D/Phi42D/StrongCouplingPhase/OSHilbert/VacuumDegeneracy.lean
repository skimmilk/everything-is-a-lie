/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.OSHilbert.DwR2OSStrongContinuity
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.OSHilbert.HilbertInvariantProjection
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Degenerate Vacuum Subspace (`dim ≥ 2`) in the Broken-Phase `φ⁴₂` OS Hilbert Space

Proves vacuum degeneracy, zero spectral gap above the vacuum, and strict failure of cluster
decomposition in the reconstructed infinite-volume `ℝ²` OS Hilbert space `DwR2OSHilbert` of the
`ℤ₂`-symmetric periodic continuum double-well `φ⁴₂` limit `dwR2SchwingerSym` for every
`σ ≥ dwSSBThreshold hm hlam`:

1. **Invariant Vacuum Subspace (`dwR2InvariantVacuumSubspace`):** closed subspace of vectors fixed
   by the transfer semigroup `T_t` (`t ≥ 0`) and spatial translation unitary group `U_a` (`a ∈ ℝ`).
2. **Orthogonal `ℤ₂`-Odd Invariant Vacuum (`dwR2_exists_odd_invariant_vacuum`):** pairs the
   positive-time shifted test functions `fPos = f₀.translate (3, 0)` and
   `gPos = f₀.reflect1.translate (3, 0)` so that time reflection cancels cleanly
   (`⟪w, T_t (U_a v)⟫_ℝ = S_{sym}^{(2)}(![f₀, f₀.translate (6 + t, a)]) ≥ σ² / 8`), then applies
   `exists_min_norm_fixed_of_contraction_family` to extract a normalized `ℤ₂`-odd invariant vacuum
   `Ω_odd ⊥ Ω₀` (`‖Ω_odd‖ = 1`, `Π Ω_odd = -Ω_odd`, `T_t Ω_odd = Ω_odd`, `U_a Ω_odd = Ω_odd`).
3. **Orthogonal `Π`-Exchanged Vacua (`dwR2_exists_broken_orthogonal_vacua`):**
   `Ω_± = (√2)⁻¹ (Ω₀ ± Ω_odd)` are orthonormal spacetime-translation-invariant vacua exchanged by `Π`.
   (Note: `dwR2SchwingerSym` is extracted along a subsequence of periodic tori with no proved
   rotation symmetry, so neither Lorentz covariance nor infinite-volume Gibbs-state purity or
   extremality of `Ω_±` is claimed.)
4. **Dimension `≥ 2`, Zero Spectral Gap, and Non-Clustering (`dwR2_invariantVacuumSubspace_rank_ge_two`,
   `dwR2_nonunique_vacuum`, `dwR2_no_mass_gap_above_vacuum`, `dwR2_failure_of_cluster_decomposition`).**
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Spacetime-Translation-Invariant Vacuum Subspace -/

/-- Closed subspace of spacetime-translation-invariant vacuum vectors in `DwR2OSHilbert`:
`{u | (∀ t ≥ 0, T_t u = u) ∧ (∀ a : ℝ, U_a u = u)}`. -/
def dwR2InvariantVacuumSubspace (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    Submodule ℝ (DwR2OSHilbert m hm lam hlam σ hσ) where
  carrier := {u | (∀ (t : ℝ) (ht : 0 ≤ t), dwR2TransferCLM m hm lam hlam σ hσ t ht u = u) ∧
                  (∀ a : ℝ, dwR2SpaceUnitary m hm lam hlam σ hσ a u = u)}
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ => map_zero _⟩
  add_mem' := fun {u v} hu hv =>
    ⟨fun t ht => by rw [map_add, hu.1 t ht, hv.1 t ht],
     fun a => by rw [map_add, hu.2 a, hv.2 a]⟩
  smul_mem' := fun c {u} hu =>
    ⟨fun t ht => by rw [map_smul, hu.1 t ht],
     fun a => by rw [map_smul, hu.2 a]⟩

theorem mem_dwR2InvariantVacuumSubspace_iff (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (u : DwR2OSHilbert m hm lam hlam σ hσ) :
    u ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ ↔
      (∀ (t : ℝ) (ht : 0 ≤ t), dwR2TransferCLM m hm lam hlam σ hσ t ht u = u) ∧
      (∀ a : ℝ, dwR2SpaceUnitary m hm lam hlam σ hσ a u = u) := Iff.rfl

theorem dwR2OSVacuum_mem_invariantVacuumSubspace (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    dwR2OSVacuum m hm lam hlam σ hσ ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ :=
  ⟨fun _ ht => dwR2TransferCLM_vacuum m hm lam hlam σ hσ ht,
   fun a => dwR2SpaceUnitary_vacuum m hm lam hlam σ hσ a⟩

/-! ### 2. Positive-Time Shifted LRO Pair and Odd Invariant Vacuum Extraction -/

private def lroPosTest (f₀ : TestFnR2) (hf₀ : f₀.SupportedIn 2) : PosTestFnR2 where
  fn := f₀.translate (3, 0)
  posSupp := fun x hx => by
    simp only [TestFnR2.translate_toFun]
    exact hf₀ (x.1 - 3, x.2 - 0) (Or.inl (by norm_num; linarith))

private def lroReflPosTest (f₀ : TestFnR2) (hf₀ : f₀.SupportedIn 2) : PosTestFnR2 where
  fn := f₀.reflect1.translate (3, 0)
  posSupp := fun x hx => by
    simp only [TestFnR2.translate_toFun, TestFnR2.reflect1_toFun]
    exact hf₀ (-(x.1 - 3), x.2 - 0) (Or.inr (Or.inl (by norm_num; linarith)))

private lemma dwR2OSBilinFun_lroPair (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ)
    (f₀ : TestFnR2) (hf₀ : f₀.SupportedIn 2) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    dwR2OSBilinFun m hm lam hlam σ hσ
      (Finsupp.single [lroReflPosTest f₀ hf₀] 1)
      (posPolyTimeShift t ht (posPolySpaceShift a (Finsupp.single [lroPosTest f₀ hf₀] 1))) =
      dwR2SchwingerSym m hm lam hlam σ hσ 2 ![f₀, f₀.translate (6 + t, a)] := by
  simp only [posPolySpaceShift, posPolyTimeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    List.map_cons, List.map_nil]
  unfold dwR2OSBilinFun
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [one_mul, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold dwR2ListSchwingerSym
  rw [← dwR2SchwingerSym_translate m hm lam hlam σ hσ (3, 0)]
  congr 1; funext i; fin_cases i
  · ext x
    change (((lroReflPosTest f₀ hf₀).fn.reflect1).translate (3, 0)).toFun x = f₀.toFun x
    simp only [lroReflPosTest, TestFnR2.translate_toFun, TestFnR2.reflect1_toFun]
    congr 1; ext <;> dsimp <;> ring
  · ext x
    change ((((lroPosTest f₀ hf₀).translateSpace a).translateTime t ht).fn.translate (3, 0)).toFun x =
      (f₀.translate (6 + t, a)).toFun x
    simp only [lroPosTest, PosTestFnR2.translateTime, PosTestFnR2.translateSpace,
      TestFnR2.translate_toFun]
    congr 1; ext <;> dsimp <;> ring

private lemma dwR2_odd_vacuum_and_lro_core {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    let H := DwR2OSHilbert m hm lam hlam σ hσ_res
    let Ω₀ := dwR2OSVacuum m hm lam hlam σ hσ_res
    let T := dwR2TransferCLM m hm lam hlam σ hσ_res
    let U := dwR2SpaceUnitary m hm lam hlam σ hσ_res
    let P := dwR2ParityUnitary m hm lam hlam σ hσ_res
    ∃ (Ω_odd : H) (fPos gPos : PosTestFnR2) (δ : ℝ),
      0 < δ ∧
      ‖Ω_odd‖ = 1 ∧
      ⟪Ω₀, Ω_odd⟫_ℝ = 0 ∧
      P Ω_odd = -Ω_odd ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), T t ht Ω_odd = Ω_odd) ∧
      (∀ a : ℝ, U a Ω_odd = Ω_odd) ∧
      dwR2VacuumExp m hm lam hlam σ hσ_res (Finsupp.single [fPos] 1) = 0 ∧
      dwR2VacuumExp m hm lam hlam σ hσ_res (Finsupp.single [gPos] 1) = 0 ∧
      (∀ (t : ℝ) (ht : 0 ≤ t),
        δ ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res (Finsupp.single [fPos] 1)
          (posPolyTimeShift t ht (Finsupp.single [fPos] 1))) ∧
      (∀ (t : ℝ) (ht : 0 ≤ t) (a : ℝ),
        σ ^ 2 / 8 ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res (Finsupp.single [gPos] 1)
          (posPolyTimeShift t ht (posPolySpaceShift a (Finsupp.single [fPos] 1)))) := by
  intro hσ_res H Ω₀ T U P
  obtain ⟨f₀, _, _, hf₀_supp, hlro⟩ := dwR2SchwingerSym_uniform_lro hm hlam hσ
  let fPos : PosTestFnR2 := lroPosTest f₀ hf₀_supp
  let gPos : PosTestFnR2 := lroReflPosTest f₀ hf₀_supp
  let Pf : PosPolyR2 := Finsupp.single [fPos] 1
  let Pg : PosPolyR2 := Finsupp.single [gPos] 1
  let v : H := dwR2OSMk m hm lam hlam σ hσ_res Pf
  let w : H := dwR2OSMk m hm lam hlam σ hσ_res Pg
  let F : {t : ℝ // 0 ≤ t} × ℝ → (H →L[ℝ] H) :=
    fun p => (T p.1.1 p.1.2).comp (dwR2SpaceCLM m hm lam hlam σ hσ_res p.2)
  have hF_norm : ∀ p u, ‖F p u‖ ≤ ‖u‖ := fun p u => by
    dsimp only [F]
    exact (dwR2TransferCLM_norm_le m hm lam hlam σ hσ_res p.1.2 _).trans_eq
      (dwR2SpaceCLM_norm m hm lam hlam σ hσ_res p.2 u)
  have hF_id : ∃ p₀ : {t : ℝ // 0 ≤ t} × ℝ, F p₀ = ContinuousLinearMap.id ℝ H := by
    refine ⟨(⟨0, le_rfl⟩, 0), ?_⟩
    dsimp only [F, T]
    rw [dwR2TransferCLM_zero, dwR2SpaceCLM_zero]; rfl
  have hF_comp : ∀ p q : {t : ℝ // 0 ≤ t} × ℝ, ∃ r : {t : ℝ // 0 ≤ t} × ℝ, (F p).comp (F q) = F r := fun p q => by
    refine ⟨(⟨p.1.1 + q.1.1, add_nonneg p.1.2 q.1.2⟩, p.2 + q.2), ?_⟩
    ext u
    dsimp only [F, T, ContinuousLinearMap.comp_apply]
    rw [← dwR2SpaceUnitary_apply, ← dwR2TransferCLM_comm_spaceUnitary m hm lam hlam σ hσ_res p.2 q.1.2,
      dwR2SpaceUnitary_apply, ← ContinuousLinearMap.comp_apply, ← dwR2TransferCLM_add,
      dwR2SpaceCLM_add, ContinuousLinearMap.comp_apply]
  have hJ_comm : ∀ p u, dwR2ParityCLM m hm lam hlam σ hσ_res (F p u) =
      F p (dwR2ParityCLM m hm lam hlam σ hσ_res u) := fun p u => by
    dsimp only [F, T, ContinuousLinearMap.comp_apply]
    rw [← dwR2ParityUnitary_apply, dwR2ParityUnitary_comm_transferCLM,
      ← dwR2SpaceUnitary_apply, dwR2ParityUnitary_comm_spaceUnitary,
      dwR2SpaceUnitary_apply, dwR2ParityUnitary_apply]
  have hv_odd : dwR2ParityCLM m hm lam hlam σ hσ_res v = -v :=
    dwR2ParityUnitary_single_one m hm lam hlam σ hσ_res fPos
  have hw_odd : dwR2ParityCLM m hm lam hlam σ hσ_res w = -w :=
    dwR2ParityUnitary_single_one m hm lam hlam σ hσ_res gPos
  have hF_lro : ∀ p : {t : ℝ // 0 ≤ t} × ℝ, σ ^ 2 / 8 ≤ ⟪w, F p v⟫_ℝ := fun p => by
    dsimp only [F, T, w, v, ContinuousLinearMap.comp_apply]
    rw [dwR2SpaceCLM_mk, dwR2TransferCLM_mk, dwR2OSMk_inner,
      dwR2OSBilinFun_lroPair m hm lam hlam σ hσ_res f₀ hf₀_supp p.1.2 p.2]
    exact hlro (6 + p.1.1, p.2)
  obtain ⟨u, hu_fix, hu_odd, hu_lro, hu_var⟩ :=
    exists_min_norm_fixed_of_contraction_family F hF_norm hF_id hF_comp
      (dwR2ParityCLM m hm lam hlam σ hσ_res) hJ_comm hv_odd hF_lro
  have hσ2 : 2 ≤ σ := (dwSSBThreshold_ge_two hm hlam).trans hσ
  have hc_pos : 0 < σ ^ 2 / 8 := by nlinarith
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hu_lro; linarith
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let Ω_odd : H := ‖u‖⁻¹ • u
  have hΩ_odd_norm : ‖Ω_odd‖ = 1 := by
    dsimp only [Ω_odd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_norm_pos), inv_mul_cancel₀ hu_norm_pos.ne']
  have hΩ_odd_parity : P Ω_odd = -Ω_odd := by
    dsimp only [Ω_odd, P]
    rw [dwR2ParityUnitary_apply, map_smul, hu_odd, smul_neg]
  have hΩ_odd_orth : ⟪Ω₀, Ω_odd⟫_ℝ = 0 :=
    dwR2OSVacuum_inner_odd_eq_zero m hm lam hlam σ hσ_res hΩ_odd_parity
  have hΩ_odd_T : ∀ (t : ℝ) (ht : 0 ≤ t), T t ht Ω_odd = Ω_odd := fun t ht => by
    have hfix_t := hu_fix (⟨t, ht⟩, 0)
    dsimp only [F] at hfix_t
    rw [dwR2SpaceCLM_zero, ContinuousLinearMap.comp_id] at hfix_t
    dsimp only [Ω_odd]; rw [map_smul, hfix_t]
  have hΩ_odd_U : ∀ a : ℝ, U a Ω_odd = Ω_odd := fun a => by
    have hfix_a := hu_fix (⟨0, le_rfl⟩, a)
    dsimp only [F, T] at hfix_a
    rw [dwR2TransferCLM_zero, ContinuousLinearMap.id_comp] at hfix_a
    dsimp only [Ω_odd, U]; rw [dwR2SpaceUnitary_apply, map_smul, hfix_a]
  have hvac_f : dwR2VacuumExp m hm lam hlam σ hσ_res Pf = 0 := by
    rw [dwR2VacuumExp_eq_inner]
    exact dwR2OSVacuum_inner_odd_eq_zero m hm lam hlam σ hσ_res hv_odd
  have hvac_g : dwR2VacuumExp m hm lam hlam σ hσ_res Pg = 0 := by
    rw [dwR2VacuumExp_eq_inner]
    exact dwR2OSVacuum_inner_odd_eq_zero m hm lam hlam σ hσ_res hw_odd
  -- Variational bound gives `‖u‖ ≤ ⟪Ω_odd, v⟫_ℝ`, hence `‖u‖² ≤ ⟪v, T_t v⟫_ℝ` for all `t ≥ 0`.
  have hinner_ge : ‖u‖ ≤ ⟪Ω_odd, v⟫_ℝ := by
    dsimp only [Ω_odd]; rw [inner_smul_left, RCLike.conj_to_real]
    have h1 := mul_le_mul_of_nonneg_left hu_var (inv_pos.mpr hu_norm_pos).le
    have h2 : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by field_simp [hu_norm_pos.ne']
    linarith
  have hself_lro : ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖u‖ ^ 2 ≤ dwR2OSBilinFun m hm lam hlam σ hσ_res Pf (posPolyTimeShift t ht Pf) := fun t ht => by
    rw [← dwR2OSMk_inner m hm lam hlam σ hσ_res, ← dwR2TransferCLM_mk m hm lam hlam σ hσ_res ht Pf]
    change ‖u‖ ^ 2 ≤ ⟪v, T t ht v⟫_ℝ
    let α : ℝ := ⟪Ω_odd, v⟫_ℝ
    let v_perp : H := v - α • Ω_odd
    have hv_eq : v = α • Ω_odd + v_perp := by dsimp [v_perp]; abel
    have hperp_orth : ⟪Ω_odd, v_perp⟫_ℝ = 0 := by
      dsimp only [v_perp, α]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ_odd_norm]; ring
    have hTv_eq : T t ht v = α • Ω_odd + T t ht v_perp := by
      conv_lhs => rw [hv_eq]
      rw [map_add, map_smul, hΩ_odd_T t ht]
    have hcross1 : ⟪Ω_odd, T t ht v_perp⟫_ℝ = 0 := by
      rw [← dwR2TransferCLM_symm m hm lam hlam σ hσ_res ht, hΩ_odd_T t ht, hperp_orth]
    have hcross2 : ⟪v_perp, Ω_odd⟫_ℝ = 0 := by rw [real_inner_comm, hperp_orth]
    have hΩ_self : ⟪Ω_odd, Ω_odd⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hΩ_odd_norm]; norm_num
    have hdecomp : ⟪v, T t ht v⟫_ℝ = α ^ 2 + ⟪v_perp, T t ht v_perp⟫_ℝ := by
      rw [hTv_eq]
      conv_lhs => rw [hv_eq]
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left Ω_odd (α • Ω_odd) α, real_inner_smul_right Ω_odd Ω_odd α,
        real_inner_smul_left Ω_odd (T t ht v_perp) α, real_inner_smul_right v_perp Ω_odd α,
        hΩ_self, hcross1, hcross2]
      ring
    have hnn : 0 ≤ ⟪v_perp, T t ht v_perp⟫_ℝ := dwR2TransferCLM_nonneg m hm lam hlam σ hσ_res ht v_perp
    have hsq_le : ‖u‖ ^ 2 ≤ α ^ 2 := by nlinarith
    linarith
  refine ⟨Ω_odd, fPos, gPos, ‖u‖ ^ 2, sq_pos_of_pos hu_norm_pos, hΩ_odd_norm, hΩ_odd_orth,
    hΩ_odd_parity, hΩ_odd_T, hΩ_odd_U, hvac_f, hvac_g, hself_lro, fun t ht a => ?_⟩
  rw [dwR2OSBilinFun_lroPair m hm lam hlam σ hσ_res f₀ hf₀_supp ht a]
  exact hlro (6 + t, a)

/-! ### 3. Headline Theorems: Orthogonal Odd Vacuum, Broken Vacua, `dim ≥ 2`, Zero Gap, Non-Clustering -/

/-- **Existence of an Orthogonal `ℤ₂`-Odd Spacetime-Translation-Invariant Vacuum:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, the OS Hilbert space
`DwR2OSHilbert` contains a unit vector `Ω_odd` orthogonal to `Ω₀`, odd under the `ℤ₂` parity
unitary `Π` (`Π Ω_odd = -Ω_odd`), and invariant under all time shifts `T_t` (`t ≥ 0`) and spatial
translations `U_a` (`a ∈ ℝ`). -/
theorem dwR2_exists_odd_invariant_vacuum {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    ∃ Ω_odd : DwR2OSHilbert m hm lam hlam σ hσ_res,
      ‖Ω_odd‖ = 1 ∧
      ⟪dwR2OSVacuum m hm lam hlam σ hσ_res, Ω_odd⟫_ℝ = 0 ∧
      dwR2ParityUnitary m hm lam hlam σ hσ_res Ω_odd = -Ω_odd ∧
      (∀ (t : ℝ) (ht : 0 ≤ t), dwR2TransferCLM m hm lam hlam σ hσ_res t ht Ω_odd = Ω_odd) ∧
      (∀ a : ℝ, dwR2SpaceUnitary m hm lam hlam σ hσ_res a Ω_odd = Ω_odd) := by
  intro hσ_res
  obtain ⟨Ω_odd, _, _, _, _, hnorm, horth, hpar, hT, hU, _, _, _, _⟩ :=
    dwR2_odd_vacuum_and_lro_core hm hlam hσ
  exact ⟨Ω_odd, hnorm, horth, hpar, hT, hU⟩

/-- **Two Orthogonal `Π`-Exchanged Spacetime-Translation-Invariant Vacua (`Ω_+ ⊥ Ω_-`):**
sets `Ω_± = (√2)⁻¹ (Ω₀ ± Ω_odd)`, yielding two orthonormal invariant vacua exchanged by `Π`.
(Extremality/purity of `Ω_±` as infinite-volume Gibbs states is not claimed.) -/
theorem dwR2_exists_broken_orthogonal_vacua {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    ∃ Ω_plus Ω_minus : DwR2OSHilbert m hm lam hlam σ hσ_res,
      ‖Ω_plus‖ = 1 ∧ ‖Ω_minus‖ = 1 ∧ ⟪Ω_plus, Ω_minus⟫_ℝ = 0 ∧
      dwR2ParityUnitary m hm lam hlam σ hσ_res Ω_plus = Ω_minus ∧
      dwR2ParityUnitary m hm lam hlam σ hσ_res Ω_minus = Ω_plus ∧
      Ω_plus ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res ∧
      Ω_minus ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res := by
  intro hσ_res
  obtain ⟨Ω_odd, hnorm, horth, hpar, hT, hU⟩ := dwR2_exists_odd_invariant_vacuum hm hlam hσ
  let Ω₀ := dwR2OSVacuum m hm lam hlam σ hσ_res
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hs_sq : s ^ 2 = 1 / 2 := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let Ω_plus : DwR2OSHilbert m hm lam hlam σ hσ_res := s • (Ω₀ + Ω_odd)
  let Ω_minus : DwR2OSHilbert m hm lam hlam σ hσ_res := s • (Ω₀ - Ω_odd)
  have hΩ₀_norm : ‖Ω₀‖ = 1 := dwR2OSVacuum_norm m hm lam hlam σ hσ_res
  have hnorm_p : ‖Ω_plus‖ = 1 := by
    have hsq : ‖Ω_plus‖ ^ 2 = 1 := by
      dsimp only [Ω_plus]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq,
        norm_add_sq_real, hΩ₀_norm, hnorm, horth]; norm_num
    nlinarith [norm_nonneg Ω_plus]
  have hnorm_m : ‖Ω_minus‖ = 1 := by
    have hsq : ‖Ω_minus‖ ^ 2 = 1 := by
      dsimp only [Ω_minus]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow, hs_sq,
        norm_sub_sq_real, hΩ₀_norm, hnorm, horth]; norm_num
    nlinarith [norm_nonneg Ω_minus]
  have hΩ_odd_orth : ⟪Ω_odd, Ω₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  have horth_pm : ⟪Ω_plus, Ω_minus⟫_ℝ = 0 := by
    dsimp only [Ω_plus, Ω_minus]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hΩ₀_norm, hnorm,
      horth, hΩ_odd_orth]
    ring
  have hpar_p : dwR2ParityUnitary m hm lam hlam σ hσ_res Ω_plus = Ω_minus := by
    dsimp only [Ω_plus, Ω_minus]
    rw [map_smul, map_add, dwR2ParityUnitary_vacuum, hpar, sub_eq_add_neg]
  have hpar_m : dwR2ParityUnitary m hm lam hlam σ hσ_res Ω_minus = Ω_plus := by
    rw [← hpar_p, dwR2ParityUnitary_invol]
  have hmem_odd : Ω_odd ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res := ⟨hT, hU⟩
  have hmem_0 : Ω₀ ∈ dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res :=
    dwR2OSVacuum_mem_invariantVacuumSubspace m hm lam hlam σ hσ_res
  exact ⟨Ω_plus, Ω_minus, hnorm_p, hnorm_m, horth_pm, hpar_p, hpar_m,
    Submodule.smul_mem _ s (Submodule.add_mem _ hmem_0 hmem_odd),
    Submodule.smul_mem _ s (Submodule.sub_mem _ hmem_0 hmem_odd)⟩

/-- **Vacuum Subspace Degeneracy (`dim ≥ 2`):**
the invariant vacuum subspace `dwR2InvariantVacuumSubspace` has Hilbert-space rank `≥ 2` and
contains an explicit 2-dimensional subspace `W = span {Ω₀, Ω_odd}` with `Module.finrank ℝ W = 2`. -/
theorem dwR2_invariantVacuumSubspace_rank_ge_two {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    let V := dwR2InvariantVacuumSubspace m hm lam hlam σ hσ_res
    (2 : Cardinal) ≤ Module.rank ℝ V ∧
      ∃ W : Submodule ℝ (DwR2OSHilbert m hm lam hlam σ hσ_res), W ≤ V ∧ Module.finrank ℝ W = 2 := by
  intro hσ_res V
  obtain ⟨Ω_odd, hnorm, horth, _, hT, hU⟩ := dwR2_exists_odd_invariant_vacuum hm hlam hσ
  let Ω₀ := dwR2OSVacuum m hm lam hlam σ hσ_res
  have hΩ₀_norm : ‖Ω₀‖ = 1 := dwR2OSVacuum_norm m hm lam hlam σ hσ_res
  have hΩ₀_orth : ⟪Ω₀, Ω_odd⟫_ℝ = 0 := horth
  have hΩ_odd_orth : ⟪Ω_odd, Ω₀⟫_ℝ = 0 := by rw [real_inner_comm, hΩ₀_orth]
  let e : Fin 2 → DwR2OSHilbert m hm lam hlam σ hσ_res := ![Ω₀, Ω_odd]
  have he_on : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j
    · simp [e, hΩ₀_norm]
    · simp [e, hΩ₀_orth]
    · simp [e, hΩ_odd_orth]
    · simp [e, hnorm]
  have he_li : LinearIndependent ℝ e := he_on.linearIndependent
  let eV : Fin 2 → V := ![⟨Ω₀, dwR2OSVacuum_mem_invariantVacuumSubspace m hm lam hlam σ hσ_res⟩,
                          ⟨Ω_odd, ⟨hT, hU⟩⟩]
  have heV_li : LinearIndependent ℝ eV := by
    refine LinearIndependent.of_comp V.subtype ?_
    have hcomp : (V.subtype ∘ eV) = e := by funext i; fin_cases i <;> rfl
    rwa [hcomp]
  have hrank : (2 : Cardinal) ≤ Module.rank ℝ V := by
    have hcard := heV_li.cardinal_lift_le_rank
    simpa using hcard
  let W : Submodule ℝ (DwR2OSHilbert m hm lam hlam σ hσ_res) := Submodule.span ℝ (Set.range e)
  have hW_le : W ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact dwR2OSVacuum_mem_invariantVacuumSubspace m hm lam hlam σ hσ_res
    · exact ⟨hT, hU⟩
  have hW_fin : Module.finrank ℝ W = 2 := by
    simpa using finrank_span_eq_card he_li
  exact ⟨hrank, W, hW_le, hW_fin⟩

/-- **Failure of Vacuum Uniqueness:** for every `t > 0`, `T_t u = u ↔ u ∈ ℝ ∙ Ω₀` fails strictly. -/
theorem dwR2_nonunique_vacuum {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) {t : ℝ} (ht : 0 < t) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    ¬(∀ u : DwR2OSHilbert m hm lam hlam σ hσ_res,
      dwR2TransferCLM m hm lam hlam σ hσ_res t ht.le u = u ↔
        u ∈ ℝ ∙ dwR2OSVacuum m hm lam hlam σ hσ_res) := by
  intro hσ_res hall
  obtain ⟨Ω_odd, hnorm, horth, _, hT, _⟩ := dwR2_exists_odd_invariant_vacuum hm hlam hσ
  have hmem := (hall Ω_odd).mp (hT t ht.le)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h0 : c = 0 := by
    have h1 := horth
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq, dwR2OSVacuum_norm] at h1
    linarith
  rw [h0, zero_smul] at hc
  rw [← hc, norm_zero] at hnorm
  norm_num at hnorm

/-- **Zero Spectral Gap Above the Vacuum:** for every `μ > 0` and `t > 0`, there is no exponential
contraction `‖T_t u‖ ≤ exp (-μ t) ‖u‖` on `(ℝ ∙ Ω₀)ᗮ`. -/
theorem dwR2_no_mass_gap_above_vacuum {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    ¬(∀ u : DwR2OSHilbert m hm lam hlam σ hσ_res,
      u ∈ (ℝ ∙ dwR2OSVacuum m hm lam hlam σ hσ_res)ᗮ →
      ‖dwR2TransferCLM m hm lam hlam σ hσ_res t ht.le u‖ ≤ Real.exp (-μ * t) * ‖u‖) := by
  intro hσ_res hgap
  obtain ⟨Ω_odd, hnorm, horth, _, hT, _⟩ := dwR2_exists_odd_invariant_vacuum hm hlam hσ
  have hperp : Ω_odd ∈ (ℝ ∙ dwR2OSVacuum m hm lam hlam σ hσ_res)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr horth
  have hbd := hgap Ω_odd hperp
  rw [hT t ht.le, hnorm, mul_one] at hbd
  have hlt : Real.exp (-μ * t) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  linarith

/-- **Strict Failure of Cluster Decomposition:**
exhibits explicit positive-time polynomials `P_f, P_g : PosPolyR2` with zero vacuum expectation
such that:
1. `P_f` has a uniform strictly positive lower bound `δ ≤ B(P_f, τ_t P_f)` for all `t ≥ 0`
   (ruling out exponential clustering `|B(P, τ_t P) - ⟨P⟩²| ≤ C exp (-μ t)` for every `C ≥ 0, μ > 0`);
2. `σ² / 8 ≤ B(P_g, τ_t σ_a P_f)` uniformly for all `t ≥ 0` and all `a ∈ ℝ`. -/
theorem dwR2_failure_of_cluster_decomposition {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    ∃ (Pf Pg : PosPolyR2) (δ : ℝ),
      0 < δ ∧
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
          (posPolyTimeShift t ht (posPolySpaceShift a Pf))) := by
  intro hσ_res
  obtain ⟨_, fPos, gPos, δ, hδ, _, _, _, _, _, hvac_f, hvac_g, hself, hpair⟩ :=
    dwR2_odd_vacuum_and_lro_core hm hlam hσ
  refine ⟨Finsupp.single [fPos] 1, Finsupp.single [gPos] 1, δ, hδ, hvac_f, hvac_g, hself, ?_, hpair⟩
  intro C μ hC hμ hclust
  let t : ℝ := max 0 (Real.log ((C + 1) / δ) / μ) + 1
  have ht : 0 ≤ t := by positivity
  have h1 := hclust t ht
  rw [hvac_f, zero_pow (by norm_num), sub_zero] at h1
  have h2 := hself t ht
  have hle : δ ≤ C * Real.exp (-μ * t) := h2.trans ((le_abs_self _).trans h1)
  have hlog_lt : Real.log ((C + 1) / δ) < μ * t := by
    have ht_gt : Real.log ((C + 1) / δ) / μ < t := by
      dsimp only [t]; linarith [le_max_right (0 : ℝ) (Real.log ((C + 1) / δ) / μ)]
    have hmul := (div_lt_iff₀ hμ).mp ht_gt
    linarith
  have hexp_gt : (C + 1) / δ < Real.exp (μ * t) := by
    rw [← Real.exp_log (by positivity : 0 < (C + 1) / δ)]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hexp_lt : Real.exp (-μ * t) < δ / (C + 1) := by
    rw [neg_mul, Real.exp_neg, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have hmul := (div_lt_iff₀ hδ).mp hexp_gt
    linarith
  have hC_lt : C * Real.exp (-μ * t) < δ := by
    rcases eq_or_lt_of_le hC with rfl | hCpos
    · simpa using hδ
    · calc C * Real.exp (-μ * t) < C * (δ / (C + 1)) := mul_lt_mul_of_pos_left hexp_lt hCpos
        _ = δ * (C / (C + 1)) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hδ
        _ = δ := mul_one δ
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
