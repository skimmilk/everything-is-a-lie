/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.TFIMResolventBounds

/-!
# Exact Quantum Phase Transition of the 1+1D Transverse-Field Ising Chain

Establishes the complete exact phase diagram of `isingHam L g = -∑ Z_j Z_{j+1} - g ∑ X_j` on
`Hilb L = (ℂ²)^⊗L` for every chain length `L ≥ 2` across all three coupling regimes:

1. **Disordered / Paramagnetic Phase (`g > 1`, `disordered_phase_unique_gs_and_gap`):**
   Unique ground state (`finrank = 1`, in `P = +1`), strict sector separation
   `E_0^{NS}(L, g) < E_0^R(L, g)`, and volume-uniform spectral gap `≥ 2(g - 1) > 0` across all
   `2^L - 1` excited eigenstates.
2. **Critical Point (`g = 1`, `critical_phase_exact_gap_and_gapless`):**
   Exact Ramond zero mode `ε(0, 1) = 0`, unique ground state (`finrank = 1`), exact finite-size
   gap `Δ_L(1) = E_0^R(L, 1) - E_0^{NS}(L, 1) = 2 tan(π / (4L))` with `0 < Δ_L(1) ≤ π / L`, and
   thermodynamic gaplessness `Tendsto criticalGap atTop (nhds 0)`.
3. **Ordered / Topological Phase (`0 ≤ g < 1`, `ordered_phase_two_state_manifold_and_gap`):**
   The two lowest eigenstates sit in opposite parity sectors (`P = +1` and `P = -1`) with
   `E_0^{NS}(L, g) ≤ E_0^R(L, g)`, exact 2-fold ground-state degeneracy (`finrank = 2`) at `g = 0`,
   and uniform excitation gap `≥ 2(1 - g) > 0` above the 2-state ground manifold for all `L ≥ 2`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.JordanWigner

open EverythingIsALie.GeneralizedSymmetries.KramersWannier

/-! ### 1. Sector Excitation Lower Bounds -/

private lemma cos_NS_le_cos_zero {L : ℕ} [NeZero L] (m : Fin L) :
    Real.cos (momentum L .NS m) ≤ Real.cos (Real.pi / L) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hpiL : Real.pi / L ≤ Real.pi := by rw [div_le_iff₀ hL]; nlinarith [Real.pi_pos]
  have hlo : Real.pi / L ≤ momentum L .NS m := by
    unfold momentum; rw [div_le_div_iff_of_pos_right hL]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m.val]
  have hhi : momentum L .NS m ≤ 2 * Real.pi - Real.pi / L := by
    unfold momentum
    have hm : (m.val : ℝ) + 1 ≤ L := by exact_mod_cast m.isLt
    rw [show 2 * Real.pi - Real.pi / L = (2 * (L : ℝ) - 1) * Real.pi / L by field_simp [ne_of_gt hL]]
    rw [div_le_div_iff_of_pos_right hL]; nlinarith [Real.pi_pos]
  by_cases hle : momentum L .NS m ≤ Real.pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpiL⟩
      ⟨momentum_nonneg .NS m, hle⟩ hlo
  · push Not at hle
    rw [← Real.cos_two_pi_sub (momentum L .NS m)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, hpiL⟩
      ⟨by linarith [momentum_lt_two_pi .NS m], by linarith⟩ (by linarith)

private lemma dispersion_NS_ge_min {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g) (m : Fin L) :
    dispersion (Real.pi / L) g ≤ dispersion (momentum L .NS m) g := by
  unfold dispersion
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [cos_NS_le_cos_zero m])) (by norm_num)

private lemma physFockEnergy_even_excited_ge {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g)
    {occ : Fin L → Bool} (heven : Even (occCount occ)) (hne : occ ≠ occNS0 L) :
    E0_NS L g + 2 * dispersion (Real.pi / L) g ≤ physFockEnergy L g occ := by
  have hge2 : 2 ≤ (Finset.univ.filter fun m : Fin L => occ m = true).card := by
    have hpos : 0 < occCount occ := by
      by_contra h0; push Not at h0
      have hc0 : (Finset.univ.filter fun m : Fin L => occ m = true) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
      apply hne; funext m
      have hnot : m ∉ Finset.univ.filter (fun m : Fin L => occ m = true) := by rw [hc0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact Bool.eq_false_iff.mpr hnot
    rcases heven with ⟨k, hk⟩; unfold occCount at hpos hk; omega
  rcases Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun m : Fin L => occ m = true).card) with
    ⟨m₁, hm₁, m₂, hm₂, h12⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
  have hdiff : physFockEnergy L g occ - E0_NS L g =
      ∑ m : Fin L, if occ m then dispersion (momentum L .NS m) g else 0 := by
    unfold physFockEnergy physSector fockEnergy E0_NS
    rw [if_pos heven, show -(1 / 2 : ℝ) * ∑ m : Fin L, dispersion (momentum L .NS m) g =
      -((1 / 2 : ℝ) * ∑ m : Fin L, dispersion (momentum L .NS m) g) by ring,
      sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [signedModeEnergy_eq_dispersion_of_nonneg .NS hg m (Or.inl rfl)]
    cases occ m <;> simp <;> ring
  have hsum_ge : dispersion (momentum L .NS m₁) g + dispersion (momentum L .NS m₂) g ≤
      ∑ m : Fin L, if occ m then dispersion (momentum L .NS m) g else 0 := by
    calc _ = ∑ m ∈ ({m₁, m₂} : Finset (Fin L)), if occ m then dispersion (momentum L .NS m) g else 0 := by
          rw [Finset.sum_pair h12, hm₁, hm₂]; simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => by
          split_ifs <;> [exact dispersion_nonneg _ _; exact le_refl 0]
  linarith [dispersion_NS_ge_min hg m₁, dispersion_NS_ge_min hg m₂]

private lemma physFockEnergy_odd_diff {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g)
    {occ : Fin L → Bool} (hodd : ¬Even (occCount occ)) :
    physFockEnergy L g occ - E0_R L g =
      (if occ ⟨0, NeZero.pos L⟩ then 0 else 2 * (1 - g)) +
        ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
          if occ m then dispersion (momentum L .R m) g else 0 := by
  unfold physFockEnergy physSector fockEnergy E0_R
  rw [if_neg hodd, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos L⟩ : Fin L)),
    Finset.mul_sum]
  set S1 := ∑ x ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
    signedModeEnergy L .R g x * ((if occ x = true then (1 : ℝ) else 0) - 1 / 2)
  set S2 := ∑ i ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
    (1 / 2 : ℝ) * dispersion (momentum L .R i) g
  have hrest : S1 + S2 = ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
      if occ m then dispersion (momentum L .R m) g else 0 := by
    dsimp only [S1, S2]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m.val ≠ 0 := fun h => (Finset.ne_of_mem_erase hm) (Fin.ext h)
    rw [signedModeEnergy_eq_dispersion_of_nonneg .R hg m (Or.inr hm0)]
    cases occ m <;> simp <;> ring
  have h0 : signedModeEnergy L .R g ⟨0, NeZero.pos L⟩ *
      ((if occ ⟨0, NeZero.pos L⟩ = true then (1 : ℝ) else 0) - 1 / 2) - (g - 1) =
      if occ ⟨0, NeZero.pos L⟩ = true then 0 else 2 * (1 - g) := by
    rw [signedModeEnergy_R_zero]
    cases occ ⟨0, NeZero.pos L⟩ <;> simp <;> ring
  linarith

private lemma physFockEnergy_odd_ge {L : ℕ} [NeZero L] {g : ℝ} (hg : 0 ≤ g)
    {occ : Fin L → Bool} (hodd : ¬Even (occCount occ)) :
    E0_R L g ≤ physFockEnergy L g occ := by
  have hdiff := physFockEnergy_odd_diff hg hodd
  by_cases h0 : occ ⟨0, NeZero.pos L⟩ = true
  · have hnn : 0 ≤ ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
        if occ m then dispersion (momentum L .R m) g else 0 :=
      Finset.sum_nonneg fun m _ => by split_ifs <;> [exact dispersion_nonneg _ _; exact le_refl 0]
    rw [if_pos h0, zero_add] at hdiff; linarith
  · have hpos : 0 < (Finset.univ.filter fun m : Fin L => occ m = true).card := by
      rcases Nat.not_even_iff_odd.mp hodd with ⟨k, hk⟩; unfold occCount at hk; omega
    rcases Finset.card_pos.mp hpos with ⟨m₁, hm₁⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁
    have hm1ne : m₁ ≠ ⟨0, NeZero.pos L⟩ := fun h => h0 (h ▸ hm₁)
    have hge1 : dispersion (momentum L .R m₁) g ≤
        ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
          if occ m then dispersion (momentum L .R m) g else 0 :=
      le_trans (by simp [hm₁])
        (Finset.single_le_sum (fun m _ => by split_ifs <;> [exact dispersion_nonneg _ _; exact le_refl 0])
          (Finset.mem_erase.mpr ⟨hm1ne, Finset.mem_univ m₁⟩))
    have hdisp := dispersion_ge_two_abs_sub (momentum L .R m₁) hg
    have habs : 2 * (g - 1) ≤ 2 * |1 - g| := by linarith [neg_le_abs (1 - g)]
    rw [if_neg h0] at hdiff; linarith

/-! ### 2. Disordered (`g > 1`), Critical (`g = 1`), and Ordered (`0 ≤ g < 1`) Phase Theorems -/

/-- **Disordered / Paramagnetic Phase (`g > 1`):** Unique ground state (`P = +1`, `finrank = 1`)
with strict sector separation `E_0^{NS} < E_0^R` and volume-uniform spectral gap `≥ 2(g - 1) > 0`
for EVERY chain length `L ≥ 2`. -/
theorem disordered_phase_unique_gs_and_gap {L : ℕ} [NeZero L] (hL : 2 ≤ L) {g : ℝ} (hg : 1 < g) :
    E0_NS L g < E0_R L g ∧
    2 * (g - 1) ≤ E0_R L g - E0_NS L g ∧
    Module.finrank ℂ (LinearMap.ker (isingHam L g - (E0_NS L g : ℂ) • (1 : Op L))) = 1 ∧
    (∀ occ : Fin L → Bool, occ ≠ occNS0 L → E0_NS L g + 2 * (g - 1) ≤ physFockEnergy L g occ) ∧
    (∀ (c : ℂ) (ψ : Hilb L), ψ ≠ 0 → isingHam L g ψ = c • ψ → c ≠ (E0_NS L g : ℂ) →
      E0_NS L g + 2 * (g - 1) ≤ c.re) := by
  have hg0 : 0 < g := by linarith
  have hR_gap : 2 * (g - 1) < E0_R L g - E0_NS L g := by
    rw [E0_R_eq_disordered (le_of_lt hg), E0_NS]; linarith [sum_dispersion_NS_gt_R (L := L) hg0]
  have hexc : ∀ occ : Fin L → Bool, occ ≠ occNS0 L → E0_NS L g + 2 * (g - 1) ≤ physFockEnergy L g occ := by
    intro occ hne
    by_cases he : Even (occCount occ)
    · have h1 := physFockEnergy_even_excited_ge (le_of_lt hg0) he hne
      have h2 := dispersion_ge_two_abs_sub (Real.pi / L) (le_of_lt hg0)
      rw [abs_of_neg (by linarith : 1 - g < 0)] at h2; linarith
    · linarith [physFockEnergy_odd_ge (le_of_lt hg0) he]
  have hfin : Module.finrank ℂ (LinearMap.ker (isingHam L g - (E0_NS L g : ℂ) • (1 : Op L))) = 1 := by
    rw [isingHam_eigenspace_finrank hL g (E0_NS L g)]
    have hset : (Finset.univ.filter fun occ : Fin L → Bool => physFockEnergy L g occ = E0_NS L g) =
        {occNS0 L} := by
      ext occ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun heq => by by_contra hne; linarith [hexc occ hne],
        by rintro rfl; exact physFockEnergy_occNS0 (le_of_lt hg0)⟩
    rw [hset, Finset.card_singleton]
  refine ⟨by linarith, le_of_lt hR_gap, hfin, hexc, fun c ψ hψ heig hcne => ?_⟩
  rcases isingHam_eigenvalue_mem_spectrum hL g hψ heig with ⟨occ, rfl⟩
  have hne : occ ≠ occNS0 L := fun h => hcne (by subst h; rw [physFockEnergy_occNS0 (le_of_lt hg0)])
  simpa using hexc occ hne

/-- Finite-size critical gap `Δ_L(1) = 2 tan(π / (4L))` (`0` for `L = 0`). -/
noncomputable def criticalGap (L : ℕ) : ℝ := 2 * Real.tan (Real.pi / (4 * L))

private lemma tan_quarter_le_two_sin_half {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    2 * Real.tan (Real.pi / (4 * L)) ≤ 4 * Real.sin (Real.pi / (2 * L)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hα : 0 < Real.pi / (4 * L) := by positivity
  have hα3 : Real.pi / (4 * L) ≤ Real.pi / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (4 * L)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hα3
  have hs_nn : 0 ≤ Real.sin (Real.pi / (4 * L)) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos]))
  have hc_pos : 0 < Real.cos (Real.pi / (4 * L)) := by linarith
  rw [Real.tan_eq_sin_div_cos, show Real.pi / (2 * L) = 2 * (Real.pi / (4 * L)) by ring,
    Real.sin_two_mul, show 2 * (Real.sin (Real.pi / (4 * L)) / Real.cos (Real.pi / (4 * L))) =
      (2 / Real.cos (Real.pi / (4 * L))) * Real.sin (Real.pi / (4 * L)) by ring]
  have hc_bnd : 2 / Real.cos (Real.pi / (4 * L)) ≤ 8 * Real.cos (Real.pi / (4 * L)) := by
    rw [div_le_iff₀ hc_pos]; nlinarith
  nlinarith

/-- **Critical Point (`g = 1`, 2D Ising CFT):** Exact Ramond zero mode `ε(0, 1) = 0`, unique
ground state, exact finite-size gap `Δ_L(1) = E_0^R(L, 1) - E_0^{NS}(L, 1) = 2 tan(π / (4L))`,
bound `0 < Δ_L(1) ≤ π / L` for all `L ≥ 2`, and thermodynamic gaplessness `Δ_L(1) → 0`. -/
theorem critical_phase_exact_gap_and_gapless :
    (∀ (L : ℕ) [NeZero L] (_ : 2 ≤ L),
      dispersion (momentum L .R ⟨0, NeZero.pos L⟩) 1 = 0 ∧
      signedModeEnergy L .R 1 ⟨0, NeZero.pos L⟩ = 0 ∧
      E0_R L 1 - E0_NS L 1 = criticalGap L ∧
      0 < criticalGap L ∧
      criticalGap L ≤ Real.pi / L ∧
      Module.finrank ℂ (LinearMap.ker (isingHam L 1 - (E0_NS L 1 : ℂ) • (1 : Op L))) = 1 ∧
      (∀ occ : Fin L → Bool, occ ≠ occNS0 L → E0_R L 1 ≤ physFockEnergy L 1 occ)) ∧
    Filter.Tendsto criticalGap Filter.atTop (nhds 0) := by
  have hbound : ∀ (L : ℕ) [NeZero L], 2 ≤ L → 0 < criticalGap L ∧ criticalGap L ≤ Real.pi / L := by
    intro L _ hL
    have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hα : 0 < Real.pi / (4 * L) := by positivity
    have hα3 : Real.pi / (4 * L) ≤ Real.pi / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (4 * L)) := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hα3
    have hsin_le : Real.sin (Real.pi / (4 * L)) ≤ Real.pi / (4 * L) := by
      have hint : ∫ t in (0 : ℝ)..(Real.pi / (4 * L)), Real.cos t = Real.sin (Real.pi / (4 * L)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Real.hasDerivAt_sin t)
          (Real.continuous_cos.intervalIntegrable _ _)]; simp
      rw [← hint]
      calc ∫ t in (0 : ℝ)..(Real.pi / (4 * L)), Real.cos t
          ≤ ∫ t in (0 : ℝ)..(Real.pi / (4 * L)), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (le_of_lt hα)
              (Real.continuous_cos.intervalIntegrable _ _) intervalIntegrable_const
              fun t _ => Real.cos_le_one t
        _ = Real.pi / (4 * L) := by simp
    have hcos_pos : 0 < Real.cos (Real.pi / (4 * L)) := by linarith
    refine ⟨mul_pos (by norm_num) (by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])) hcos_pos), ?_⟩
    unfold criticalGap; rw [Real.tan_eq_sin_div_cos]
    calc 2 * (Real.sin (Real.pi / (4 * L)) / Real.cos (Real.pi / (4 * L)))
        ≤ 2 * ((Real.pi / (4 * L)) / (1 / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsin_le (by norm_num) hcos_ge) (by norm_num)
      _ = Real.pi / L := by ring
  refine ⟨fun L _ hL => ?_, ?_⟩
  · have hzero : dispersion (momentum L .R ⟨0, NeZero.pos L⟩) 1 = 0 := by
      simp [momentum, dispersion_at_zero_k]
    have hszero : signedModeEnergy L .R 1 ⟨0, NeZero.pos L⟩ = 0 := by
      rw [signedModeEnergy_R_zero]; norm_num
    have hgap : E0_R L 1 - E0_NS L 1 = criticalGap L := critical_gap_exact
    obtain ⟨hpos, hle⟩ := hbound L hL
    have hexc : ∀ occ : Fin L → Bool, occ ≠ occNS0 L → E0_R L 1 ≤ physFockEnergy L 1 occ := by
      intro occ hne
      by_cases he : Even (occCount occ)
      · have h1 := physFockEnergy_even_excited_ge zero_le_one he hne
        have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
        have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * L)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
        have hdisp : dispersion (Real.pi / L) 1 = 4 * Real.sin (Real.pi / (2 * L)) := by
          rw [dispersion_at_one, show Real.pi / L / 2 = Real.pi / (2 * L) by ring, abs_of_nonneg hsin_nn]
        have htrig := tan_quarter_le_two_sin_half hL
        unfold criticalGap at hgap; linarith
      · exact physFockEnergy_odd_ge zero_le_one he
    have hfin : Module.finrank ℂ (LinearMap.ker (isingHam L 1 - (E0_NS L 1 : ℂ) • (1 : Op L))) = 1 := by
      rw [isingHam_eigenspace_finrank hL 1 (E0_NS L 1)]
      have hset : (Finset.univ.filter fun occ : Fin L → Bool => physFockEnergy L 1 occ = E0_NS L 1) =
          {occNS0 L} := by
        ext occ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun heq => by by_contra hne; linarith [hexc occ hne],
          by rintro rfl; exact physFockEnergy_occNS0 zero_le_one⟩
      rw [hset, Finset.card_singleton]
    exact ⟨hzero, hszero, hgap, hpos, hle, hfin, hexc⟩
  · refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat Real.pi)
    · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have : NeZero L := ⟨by omega⟩; exact le_of_lt (hbound L hL).1
    · filter_upwards [Filter.eventually_ge_atTop 2] with L hL
      have : NeZero L := ⟨by omega⟩; exact (hbound L hL).2

/-- **Ordered / Topological Phase (`0 ≤ g < 1`):** The two lowest states (`occNS0` in `P = +1` and
`occR0` in `P = -1`) sit in opposite parity sectors with `E_0^{NS} ≤ E_0^R` (exact degeneracy
`E_0^{NS} = E_0^R = -L` and `finrank = 2` at `g = 0`), and every other eigenstate sits uniformly
at least `2(1 - g) > 0` above `E_0^R` for ALL `L ≥ 2`. -/
theorem ordered_phase_two_state_manifold_and_gap {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1) :
    E0_NS L g ≤ E0_R L g ∧
    etaOp L (physFockState L g (occNS0 L)) = physFockState L g (occNS0 L) ∧
    etaOp L (physFockState L g (occR0 L)) = -physFockState L g (occR0 L) ∧
    (∀ occ : Fin L → Bool, occ ≠ occNS0 L → occ ≠ occR0 L →
      E0_R L g + 2 * (1 - g) ≤ physFockEnergy L g occ) ∧
    (g = 0 → E0_NS L 0 = -(L : ℝ) ∧ E0_R L 0 = -(L : ℝ) ∧
      Module.finrank ℂ (LinearMap.ker (isingHam L 0 - (-(L : ℝ) : ℂ) • (1 : Op L))) = 2) := by
  have hNS_zero : E0_NS L 0 = -(L : ℝ) := by
    unfold E0_NS dispersion; simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero,
      zero_mul, sub_zero, Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; ring
  have hR_zero : E0_R L 0 = -(L : ℝ) := by
    rw [E0_R_eq_ordered (by norm_num)]; unfold dispersion
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, zero_mul, sub_zero,
      Real.sqrt_one, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hle_R : E0_NS L g ≤ E0_R L g := by
    rcases eq_or_lt_of_le hg0 with rfl | hgpos
    · rw [hNS_zero, hR_zero]
    · exact le_of_lt (sub_pos.mp (ordered_splitting_le_critical hgpos (le_of_lt hg1)).1)
  have hP_NS : etaOp L (physFockState L g (occNS0 L)) = physFockState L g (occNS0 L) := by
    rw [etaOp_physFockState, occCount_occNS0, if_pos Even.zero, one_smul]
  have hP_R : etaOp L (physFockState L g (occR0 L)) = -physFockState L g (occR0 L) := by
    rw [etaOp_physFockState, occCount_occR0, if_neg Nat.not_even_one, neg_one_smul]
  have hexc : ∀ occ : Fin L → Bool, occ ≠ occNS0 L → occ ≠ occR0 L →
      E0_R L g + 2 * (1 - g) ≤ physFockEnergy L g occ := by
    intro occ hneNS hneR
    by_cases he : Even (occCount occ)
    · have h1 := physFockEnergy_even_excited_ge hg0 he hneNS
      have hdisp_g : 2 * (1 - g) ≤ dispersion (Real.pi / L) g := by
        have := dispersion_ge_two_abs_sub (Real.pi / L) hg0
        rwa [abs_of_pos (sub_pos.mpr hg1)] at this
      rcases eq_or_lt_of_le hg0 with rfl | hgpos
      · linarith
      · have hsplit := (ordered_splitting_le_critical (L := L) hgpos (le_of_lt hg1)).2
        have hdisp_sin : 4 * Real.sqrt g * Real.sin (Real.pi / (2 * L)) ≤ dispersion (Real.pi / L) g := by
          unfold dispersion
          have hrad : (2 * Real.sqrt g * Real.sin (Real.pi / (2 * L))) ^ 2 ≤
              1 + g ^ 2 - 2 * g * Real.cos (Real.pi / L) := by
            have hc := Real.cos_two_mul (Real.pi / (2 * L))
            have hs := Real.sin_sq_add_cos_sq (Real.pi / (2 * L))
            rw [show 2 * (Real.pi / (2 * L)) = Real.pi / L by ring] at hc
            rw [mul_pow, mul_pow, Real.sq_sqrt hg0]; nlinarith [sq_nonneg (1 - g)]
          have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
          have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
          have hnn : 0 ≤ 2 * Real.sqrt g * Real.sin (Real.pi / (2 * L)) :=
            mul_nonneg (by positivity) (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]))
          have hsq : 2 * Real.sqrt g * Real.sin (Real.pi / (2 * L)) ≤
              Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (Real.pi / L)) := by
            rw [← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hrad
          linarith
        have hsqrt_trig : 2 * Real.sqrt g * Real.tan (Real.pi / (4 * L)) ≤
            4 * Real.sqrt g * Real.sin (Real.pi / (2 * L)) := by
          have := mul_le_mul_of_nonneg_left (tan_quarter_le_two_sin_half hL) (Real.sqrt_nonneg g)
          linarith
        linarith
    · have hdiff := physFockEnergy_odd_diff hg0 he
      by_cases h0 : occ ⟨0, NeZero.pos L⟩ = true
      · have hex : ∃ m₁ : Fin L, m₁ ≠ ⟨0, NeZero.pos L⟩ ∧ occ m₁ = true := by
          by_contra hall; push Not at hall; apply hneR; funext m
          by_cases hm : m = ⟨0, NeZero.pos L⟩
          · subst hm; simpa [occR0] using h0
          · have hm0 : m.val ≠ 0 := fun h => hm (Fin.ext h)
            simp [occR0, hm0, Bool.eq_false_iff.mpr (hall m hm)]
        rcases hex with ⟨m₁, hm1ne, hm1⟩
        have hge1 : dispersion (momentum L .R m₁) g ≤
            ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
              if occ m then dispersion (momentum L .R m) g else 0 :=
          le_trans (by simp [hm1])
            (Finset.single_le_sum (fun m _ => by split_ifs <;> [exact dispersion_nonneg _ _; exact le_refl 0])
              (Finset.mem_erase.mpr ⟨hm1ne, Finset.mem_univ m₁⟩))
        have hd := dispersion_ge_two_abs_sub (momentum L .R m₁) hg0
        rw [abs_of_pos (sub_pos.mpr hg1)] at hd
        rw [if_pos h0, zero_add] at hdiff; linarith
      · have hnn : 0 ≤ ∑ m ∈ Finset.univ.erase (⟨0, NeZero.pos L⟩ : Fin L),
            if occ m then dispersion (momentum L .R m) g else 0 :=
          Finset.sum_nonneg fun m _ => by split_ifs <;> [exact dispersion_nonneg _ _; exact le_refl 0]
        rw [if_neg h0] at hdiff; linarith
  refine ⟨hle_R, hP_NS, hP_R, hexc, fun hg_eq0 => ?_⟩
  subst hg_eq0; refine ⟨hNS_zero, hR_zero, ?_⟩
  rw [show (-((L : ℝ) : ℂ)) = ((-(L : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    isingHam_eigenspace_finrank hL 0 (-(L : ℝ))]
  have hne0 : occNS0 L ≠ occR0 L := fun h => by
    have := congrFun h ⟨0, NeZero.pos L⟩; simp [occNS0, occR0] at this
  have hset : (Finset.univ.filter fun occ : Fin L → Bool => physFockEnergy L 0 occ = -(L : ℝ)) =
      {occNS0 L, occR0 L} := by
    ext occ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro heq; by_contra hnot; push Not at hnot; linarith [hexc occ hnot.1 hnot.2]
    · rintro (rfl | rfl)
      · rw [physFockEnergy_occNS0 (le_refl 0), hNS_zero]
      · rw [physFockEnergy_occR0 (le_refl 0), hR_zero]
  rw [hset, Finset.card_pair hne0]

end EverythingIsALie.GeneralizedSymmetries.JordanWigner
