/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D4BulkExpectation

/-!
# Coupled 4D `ℤ₂` Lattice Gauge Theory: Bulk `ℤ⁴` Infinite-Volume Limit, Exhaustion Independence & Translation Invariance

Builds on `LatticeZ2D4BulkExpectation.lean` to establish the true bulk `ℤ⁴` thermodynamic limit of
coupled 4D Euclidean `ℤ₂` Wegner lattice gauge theory:
- Two-sided `ℓ∞` boundary distance `plaqDistToBoxBdry` / `polyDistToBoxBdry` to all 8 faces of an
  arbitrary finite box `[lo₁, lo₁ + L₁]`, and exponential boundary-sensitivity decay
  `surfNbhd_ratio_diff_le_box` via `polymerRatio_diff_le_metric`.
- Uniform comparison between any two sufficiently large boxes
  (`wilsonRectBulkExpect_close_of_large_boxes`) via a common bounding superbox.
- Convergence along centered cubes `[-n, n]⁴` (`tendsto_wilsonRectBulk_centeredBox`) to a unique
  strictly positive bulk limit `wilsonRectBulkLimit v₀ R T β` obeying the strict two-sided
  area-law sandwich.
- Exhaustion independence (`tendsto_wilsonRectBulk_arbitrary_exhaustion`) for ANY sequence of
  boxes `(loSeq k, LSeq k)` exhausting `ℤ⁴`.
- Full bulk `ℤ⁴` translation invariance (`wilsonRectBulkLimit_translation_invariant`), sanity
  checks, and master summary theorem `coupled_4d_z2_bulk_thermodynamic_limit_master`.
-/

namespace EverythingIsALie.LatticeGauge.Z2D4Bulk
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.Z2D4 EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.PolymerCluster Filter Topology
open scoped BigOperators

/-! ### 1. Minimal-Surface Bound & Volume-Uniform Bulk Area Law -/

private lemma card_ge_rect_area_bulk {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hIn : RectInBox lo L v₀ R T) {γ₀ : Finset PlaqZ4} (hγ₀ : γ₀ ∈ boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)) :
    R * T ≤ γ₀.card := by
  classical
  set x₀ := (v₀ 0 - lo 0).toNat; set y₀ := (v₀ 1 - lo 1).toNat
  have hX : x₀ + R ≤ L 0 := by have := hIn.1; have := hIn.2.1; omega
  have hY : y₀ + T ≤ L 1 := by have := hIn.2.2.1; have := hIn.2.2.2.1; omega
  set z₀ : Fin (L 2 + 1) := ⟨(v₀ 2 - lo 2).toNat, by have := hIn.2.2.2.2.1; have := hIn.2.2.2.2.2.1; omega⟩
  set t₀ : Fin (L 3 + 1) := ⟨(v₀ 3 - lo 3).toNat, by have := hIn.2.2.2.2.2.2.1; have := hIn.2.2.2.2.2.2.2; omega⟩
  set rect4 := shiftedRectPlaq4D x₀ y₀ R T hX hY z₀ t₀
  have hRectMap : rect4.map (shiftedEmbedPlaq4D lo) = rectPlaqAtZ4 v₀ R T := shiftedRectPlaq4D_map_eq lo L v₀ R T hIn
  rcases (mem_boundaryConnectedSpansIn_iff.mp hγ₀).1 with ⟨hSub, hBdry⟩
  let S : Finset (Plaq4D L) := Finset.univ.filter (fun p => shiftedEmbedPlaq4D lo p ∈ γ₀)
  have hMap : S.map (shiftedEmbedPlaq4D lo) = γ₀ := by
    ext q; simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
      have hq' := hSub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
      rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  have hBdry4 : ∀ e : Link4D L, boundary4D S e = boundary4D rect4 e := fun e => by
    rw [← boundaryZ4_shiftedMap_embedLink lo S, ← boundaryZ4_shiftedMap_embedLink lo rect4, hMap, hRectMap]; exact hBdry _
  have hCol : ∀ ab : Fin R × Fin T, ∃ p ∈ S, (p.2.2.1 0).1 = x₀ + ab.1.1 ∧ (p.2.2.1 1).1 = y₀ + ab.2.1 := by
    rintro ⟨a, b⟩; set U := hypercolumnFluxConfig4D (L := L) ⟨x₀ + a.1, by omega⟩ ⟨y₀ + b.1, by omega⟩
    have hRectSum : (∑ p ∈ rect4, plaqZ2_4D U p) = 1 := by
      dsimp only [rect4]; rw [shiftedRectPlaq4D, Finset.sum_map, Finset.sum_eq_single (a, b)]
      · simp [U, plaqZ2_4D_hypercolumnFluxConfig4D, shiftedRectPlaqEmb4D_apply, rectSite4D]
      · rintro ⟨a', b'⟩ _ hne; simp only [U, plaqZ2_4D_hypercolumnFluxConfig4D, shiftedRectPlaqEmb4D_apply, rectSite4D]
        split_ifs with hxy
        · exact absurd (Prod.ext (Fin.ext (Nat.add_left_cancel hxy.2.2.1)) (Fin.ext (Nat.add_left_cancel hxy.2.2.2))) hne
        · rfl
      · intro hAbs; exact absurd (Finset.mem_univ _) hAbs
    have hSSum : (∑ p ∈ S, plaqZ2_4D U p) = 1 := by
      rw [sum_plaqZ2_4D_eq_sum_boundary4D, Finset.sum_congr rfl (fun e _ => by rw [hBdry4 e]), ← sum_plaqZ2_4D_eq_sum_boundary4D, hRectSum]
    have hEx : ∃ p ∈ S, plaqZ2_4D U p ≠ 0 := by
      by_contra hAll; rw [Finset.sum_eq_zero fun p hp => Classical.byContradiction fun hne => hAll ⟨p, hp, hne⟩] at hSSum; exact zero_ne_one hSSum
    rcases hEx with ⟨p, hpS, hpNe⟩; rw [plaqZ2_4D_hypercolumnFluxConfig4D] at hpNe
    split_ifs at hpNe with hC
    · exact ⟨p, hpS, hC.2.2.1, hC.2.2.2⟩
    · exact absurd rfl hpNe
  let f : Fin R × Fin T → Plaq4D L := fun ab => Classical.choose (hCol ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hCol (a₁, b₁))).2; have h2 := (Classical.choose_spec (hCol (a₂, b₂))).2
    have hEq' : Classical.choose (hCol (a₁, b₁)) = Classical.choose (hCol (a₂, b₂)) := hEq
    exact Prod.ext (Fin.ext (by rw [hEq'] at h1; omega)) (Fin.ext (by rw [hEq'] at h1; omega))
  rw [← hMap, Finset.card_map]; simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hCol ab)).1) hInj

/-- **Volume-Uniform Coupled 4D Bulk Area Law:** For every finite box `[lo, lo + L]` containing
the loop `(v₀, R, T)` (`R, T ≥ 1`) in the strong-coupling window `0 < β`, `2^46 * tanh β < 1`,
`(tanh β)^(R * T) ≤ wilsonRectBulkExpect lo L v₀ R T β ≤ thermoAreaPrefactor β * exp (-thermoStringTension β * (R * T))`. -/
theorem wilsonRectBulkExpect_area_law (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ)
    (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hIn : RectInBox lo L v₀ R T)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkExpect lo L v₀ R T β ∧
      wilsonRectBulkExpect lo L v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) := by
  have ht0 := tanh_pos_of_pos hβ
  have hLow : (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkExpect lo L v₀ R T β := by
    rw [wilsonRectBulkExpect, dif_pos hIn]
    have h := wilsonSurfaceExpect4D_ge_tanh_pow L
      (shiftedRectPlaq4D (v₀ 0 - lo 0).toNat (v₀ 1 - lo 1).toNat R T
        (by have := hIn.1; have := hIn.2.1; omega)
        (by have := hIn.2.2.1; have := hIn.2.2.2.1; omega)
        ⟨(v₀ 2 - lo 2).toNat, by have := hIn.2.2.2.2.1; have := hIn.2.2.2.2.2.1; omega⟩
        ⟨(v₀ 3 - lo 3).toNat, by have := hIn.2.2.2.2.2.2.1; have := hIn.2.2.2.2.2.2.2; omega⟩) hβ.le
    simpa [shiftedRectPlaq4D] using h
  refine ⟨hLow, ?_⟩
  have hPos : 0 ≤ wilsonRectBulkExpect lo L v₀ R T β := le_trans (pow_nonneg ht0.le _) hLow
  have hAll : (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)).filter (fun S => R * T ≤ S.card) =
      boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T) :=
    Finset.filter_true_of_mem fun S hS => card_ge_rect_area_bulk hIn hS
  have hBound : wilsonRectBulkExpect lo L v₀ R T β ≤
      (2 : ℝ) ^ (12 * (R + T)) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
    rw [← Real.norm_of_nonneg hPos, ← Complex.norm_real, wilsonRectBulkExpect_eq_polymer_sum lo L v₀ R T hIn β]
    exact (norm_sum_le _ _).trans (hAll ▸ spansIn_tail_sum_le (shiftedBoxPlaqs lo L) v₀ R T (R * T) hβ hHighT)
  have hUpperExp : Real.exp (-thermoStringTension β * (R * T : ℝ)) = ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
    rw [show -thermoStringTension β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) by unfold thermoStringTension; push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (mul_pos (by positivity) (Real.exp_pos 1)) ht0) _)]
  have hPowPerim : (2 : ℝ) ^ (12 * (R + T)) ≤ ((2 : ℝ) ^ 24) ^ (R * T) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
  rw [hUpperExp, thermoAreaPrefactor]
  calc _ ≤ ((2 : ℝ) ^ 24) ^ (R * T) / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) ^ (R * T) :=
          hBound.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPowPerim (by linarith [(thermo_window_bounds hβ hHighT).2.1])) (pow_nonneg (by positivity) _))
    _ = 1 / (1 - (2 : ℝ) ^ 20 * Real.exp 1 * Real.tanh β) * ((2 : ℝ) ^ 44 * Real.exp 1 * Real.tanh β) ^ (R * T) := by
          rw [div_eq_mul_one_div, mul_right_comm, ← mul_pow]; norm_num; ring

/-! ### 2. Two-Sided Boundary Distance & Exponential Boundary-Sensitivity Decay in `ℤ⁴` -/

lemma plaqLoHi_step_of_sharesLink {p q : PlaqZ4} (h : sharesLinkZ4 p q) (ρ : Fin 4) :
    plaqLoZ4 p ρ - 1 ≤ plaqLoZ4 q ρ ∧ plaqHiZ4 q ρ ≤ plaqHiZ4 p ρ + 1 := by
  have hEdge : ∀ {r : PlaqZ4} {e : LinkZ4}, e ∈ plaqEdgesZ4 r →
      plaqLoZ4 r ρ ≤ e.2 ρ ∧ e.2 ρ ≤ plaqLoZ4 r ρ + 1 ∧
      plaqHiZ4 r ρ - 1 ≤ e.2 ρ + (if ρ = e.1 then 1 else 0) ∧ e.2 ρ + (if ρ = e.1 then 1 else 0) ≤ plaqHiZ4 r ρ := by
    intro r e he; rcases r with ⟨⟨⟨α, β⟩, hlt⟩, v⟩; have hne := ne_of_lt hlt
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> by_cases h1 : ρ = α <;> by_cases h2 : ρ = β <;>
      simp [plaqLoZ4, plaqHiZ4, stepZ4, h1, h2, hne, hne.symm]
  rcases h with ⟨e, hep, heq⟩; have hp := hEdge hep; have hq := hEdge heq; omega

/-- Two-sided `ℓ∞` distance from plaquette `p` to the complement of `[lo, lo + L]` (0 iff `p ∉ [lo, lo + L]`). -/
def plaqDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (p : PlaqZ4) : ℕ :=
  (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty fun ρ =>
    min (plaqLoZ4 p ρ - lo ρ + 1).toNat (lo ρ + (L ρ : ℤ) - plaqHiZ4 p ρ + 1).toNat

/-- Two-sided distance from polymer `γ` to the complement of `[lo, lo + L]`. -/
def polyDistToBoxBdry (lo : SiteZ4) (L : Fin 4 → ℕ) (γ : Polymer4D) : ℕ :=
  γ.plaqs.inf' γ.nonempty (plaqDistToBoxBdry lo L)

lemma plaqDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {p : PlaqZ4} (hp : p ∉ shiftedBoxPlaqs lo L) :
    plaqDistToBoxBdry lo L p = 0 := by
  rw [mem_shiftedBoxPlaqs_iff] at hp; push Not at hp; rcases hp with ⟨ρ, hρ⟩
  have hLe := Finset.inf'_le (f := fun σ : Fin 4 => min (plaqLoZ4 p σ - lo σ + 1).toNat (lo σ + (L σ : ℤ) - plaqHiZ4 p σ + 1).toNat) (Finset.mem_univ ρ)
  have h0 : min (plaqLoZ4 p ρ - lo ρ + 1).toNat (lo ρ + (L ρ : ℤ) - plaqHiZ4 p ρ + 1).toNat = 0 := by
    by_cases h1 : lo ρ ≤ plaqLoZ4 p ρ
    · have := hρ h1; exact Nat.eq_zero_of_le_zero ((min_le_right _ _).trans (by omega))
    · exact Nat.eq_zero_of_le_zero ((min_le_left _ _).trans (by omega))
  exact Nat.eq_zero_of_le_zero (hLe.trans_eq h0)

lemma plaqDistToBoxBdry_le_add_one_of_sharesLink (lo : SiteZ4) (L : Fin 4 → ℕ) {p q : PlaqZ4} (h : sharesLinkZ4 p q) :
    plaqDistToBoxBdry lo L p ≤ plaqDistToBoxBdry lo L q + 1 := by
  have ⟨ρ, _, hρ⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin 4))) Finset.univ_nonempty
    (fun σ => min (plaqLoZ4 q σ - lo σ + 1).toNat (lo σ + (L σ : ℤ) - plaqHiZ4 q σ + 1).toNat)
  have hStep := plaqLoHi_step_of_sharesLink h ρ
  have hLe := Finset.inf'_le (f := fun σ : Fin 4 => min (plaqLoZ4 p σ - lo σ + 1).toNat (lo σ + (L σ : ℤ) - plaqHiZ4 p σ + 1).toNat) (Finset.mem_univ ρ)
  change plaqDistToBoxBdry lo L p ≤ _ at hLe
  change plaqDistToBoxBdry lo L q = _ at hρ
  omega

private lemma plaqDistToBoxBdry_le_of_reach_in (lo : SiteZ4) (L : Fin 4 → ℕ) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S → Relation.ReflTransGen (adjInZ4 S) p q →
      plaqDistToBoxBdry lo L p ≤ plaqDistToBoxBdry lo L q + (n - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩; exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have := ih (n - 1) (by omega) (S.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have := plaqDistToBoxBdry_le_add_one_of_sharesLink lo L hpr; omega

lemma polyDistToBoxBdry_eq_zero_of_not_mem {lo : SiteZ4} {L : Fin 4 → ℕ} {γ : Polymer4D} (hγ : γ ∉ shiftedBoxPolymers lo L) :
    polyDistToBoxBdry lo L γ = 0 := by
  rw [shiftedBoxPolymers, mem_polymersIn_iff, Finset.not_subset] at hγ; rcases hγ with ⟨p, hpγ, hpNot⟩
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le (plaqDistToBoxBdry lo L) hpγ).trans_eq (plaqDistToBoxBdry_eq_zero_of_not_mem hpNot))

lemma polyDistToBoxBdry_tri (lo : SiteZ4) (L : Fin 4 → ℕ) {γ γ' : Polymer4D} (hInc : incompat4D γ γ') :
    polyDistToBoxBdry lo L γ ≤ polyDistToBoxBdry lo L γ' + γ'.plaqs.card := by
  rcases hInc with ⟨p, hp, p', hp', hSh⟩
  rcases Finset.exists_mem_eq_inf' γ'.nonempty (plaqDistToBoxBdry lo L) with ⟨q', hq', hEq⟩
  have h1 := Finset.inf'_le (plaqDistToBoxBdry lo L) hp
  have h2 := plaqDistToBoxBdry_le_add_one_of_sharesLink lo L hSh
  have h3 := plaqDistToBoxBdry_le_of_reach_in lo L γ'.plaqs.card γ'.plaqs rfl hp' (γ'.connected p' hp' q' hq')
  have h4 : 1 ≤ γ'.plaqs.card := Finset.card_pos.mpr γ'.nonempty
  change polyDistToBoxBdry lo L γ ≤ _ at h1
  change polyDistToBoxBdry lo L γ' = _ at hEq
  omega

/-- **Two-Sided Exponential Boundary-Sensitivity Decay in `ℤ⁴`:** For any nested boxes
`[lo₁, lo₁ + L₁] ⊆ [lo₂, lo₂ + L₂]` and any core `γ₀` at margin `≥ d` from all 8 faces of `[lo₁, lo₁ + L₁]`,
the polymer ratio changes by at most `3 |γ₀| e^{|γ₀|} e^{-d}`. -/
theorem surfNbhd_ratio_diff_le_box {lo₀ lo₁ lo₂ : SiteZ4} {L₀ L₁ L₂ : Fin 4 → ℕ} {d : ℕ}
    (h12 : BoxLe lo₁ L₁ lo₂ L₂) (hMar : BoxMargin lo₀ L₀ lo₁ L₁ d) {γ₀ : Finset PlaqZ4} (hγ₀Box : γ₀ ⊆ shiftedBoxPlaqs lo₀ L₀)
    {β : ℝ} (hβ : 0 ≤ β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    ‖polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo₂ L₂ \ surfNbhd (shiftedBoxPolymers lo₂ L₂) γ₀) / polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo₂ L₂) -
     polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo₁ L₁ \ surfNbhd (shiftedBoxPolymers lo₁ L₁) γ₀) / polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo₁ L₁)‖ ≤
      3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by
  set B := shiftedBoxPolymers lo₂ L₂; set A := shiftedBoxPolymers lo₁ L₁
  set TB := surfNbhd B γ₀; set TA := surfNbhd A γ₀; set E := TB \ A
  have hAB : A ⊆ B := shiftedBoxPolymers_mono h12
  have hTATB : TA ⊆ TB := fun γ hγ => Finset.mem_filter.mpr ⟨hAB (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
  have hTAsubA : TA ⊆ A := surfNbhd_subset A γ₀
  have hUnionT : TA ∪ E = TB := by
    ext γ; simp only [Finset.mem_union, E, Finset.mem_sdiff, TA, TB, surfNbhd, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun ⟨hA, hT⟩ => ⟨hAB hA, hT⟩) (fun ⟨hB, _⟩ => hB),
      fun ⟨hB, hT⟩ => by by_cases hA : γ ∈ A; exact Or.inl ⟨hA, hT⟩; exact Or.inr ⟨⟨hB, hT⟩, hA⟩⟩
  have hDisjT : Disjoint TA E := Finset.disjoint_left.mpr fun γ h1 h2 => (Finset.mem_sdiff.mp h2).2 (hTAsubA h1)
  have hEsub : E ⊆ B \ TA := fun γ hγ => Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hγ).1).1, fun hTA => (Finset.mem_sdiff.mp hγ).2 (hTAsubA hTA)⟩
  have hDecB := koteckyPreissDecayCond_polymersIn (shiftedBoxPlaqs lo₂ L₂) hβ hHighT; have hKPB := hDecB.toKoteckyPreissCond
  have hSumTB : ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) ≤ (γ₀.card : ℝ) := sum_surfNbhd_polymersIn_le (shiftedBoxPlaqs lo₂ L₂) γ₀ hβ hHighT
  have hSumTAx : ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ) ≤ (γ₀.card : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
  have hMarginTouch : ∀ γ ∈ TB, d ≤ polyDistToBoxBdry lo₁ L₁ γ + γ.plaqs.card := fun γ hγ => by
    rcases (Finset.mem_filter.mp hγ).2 with ⟨p, hpγ₀, p', hp'γ, hSh⟩
    rcases Finset.exists_mem_eq_inf' γ.nonempty (plaqDistToBoxBdry lo₁ L₁) with ⟨q', hq', hEq⟩
    have hpDist : d + 1 ≤ plaqDistToBoxBdry lo₁ L₁ p := by
      rw [plaqDistToBoxBdry, Finset.le_inf'_iff]; intro ρ _
      have hp0 := (mem_shiftedBoxPlaqs_iff.mp (hγ₀Box hpγ₀)) ρ; have hm := hMar ρ; omega
    have h1 := plaqDistToBoxBdry_le_add_one_of_sharesLink lo₁ L₁ hSh
    have h2 := plaqDistToBoxBdry_le_of_reach_in lo₁ L₁ γ.plaqs.card γ.plaqs rfl hp'γ (γ.connected p' hp'γ q' hq')
    have h3 : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty
    change polyDistToBoxBdry lo₁ L₁ γ = _ at hEq; omega
  have hExpSub : ∀ u : ℝ, Real.exp u - 1 ≤ u * Real.exp u := fun u => by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
  have hPiece1 : ‖polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B‖ ≤
      (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by
    have hEq : B \ TB = (B \ TA) \ E := by
      rw [← hUnionT]; ext γ; simp only [Finset.mem_sdiff, Finset.mem_union]; exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, fun h => h2 (Or.inl h)⟩, fun h => h2 (Or.inr h)⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun h => h.elim h2 h3⟩⟩
    have hneBTA := polymerZ_ne_zero incompat4D_refl incompat4D_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset)
    set zBTB := polymerZ incompat4D (z4D β) (B \ TB); set zBTA := polymerZ incompat4D (z4D β) (B \ TA); set zB := polymerZ incompat4D (z4D β) B
    rw [show zBTB / zB - zBTA / zB = (zBTA / zB) * (zBTB / zBTA - 1) by field_simp [hneBTA], norm_mul,
      show zBTB = polymerZ incompat4D (z4D β) ((B \ TA) \ E) by simp only [zBTB, hEq]]
    have hR1 : ‖zBTA / zB‖ ≤ Real.exp (∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ)) :=
      polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKPB (hTAsubA.trans hAB)
    have hR2 : ‖polymerZ incompat4D (z4D β) ((B \ TA) \ E) / zBTA - 1‖ ≤
        (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) * Real.exp (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) :=
      (polymerZ_sdiff_ratio_sub_one_le incompat4D_refl incompat4D_symm (hKPB.mono (A := B \ TA) Finset.sdiff_subset) hEsub).trans (hExpSub _)
    have hSumE : ∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ) ≤ (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hZero := polyDistToBoxBdry_eq_zero_of_not_mem (Finset.mem_sdiff.mp hγ).2
            have hCardGe : d ≤ γ.plaqs.card := by have := hMarginTouch γ (Finset.mem_sdiff.mp hγ).1; omega
            have hExpLe : Real.exp (a4D γ) ≤ Real.exp (-(d : ℝ)) * Real.exp (a4D γ + b4D γ) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; unfold b4D
              have : (d : ℝ) ≤ (γ.plaqs.card : ℝ) := by exact_mod_cast hCardGe
              linarith
            exact (mul_le_mul_of_nonneg_left hExpLe (norm_nonneg _)).trans_eq (by ring)
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    have hExpTB : Real.exp (∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ)) * Real.exp (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) ≤ Real.exp (γ₀.card : ℝ) := by
      rw [← Real.exp_add, ← Finset.sum_union hDisjT, hUnionT]
      exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by unfold b4D; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _)).trans hSumTB)
    have hProd := mul_le_mul hR1 hR2 (norm_nonneg _) (Real.exp_nonneg _)
    calc _ ≤ (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ)) * (Real.exp (∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ)) * Real.exp (∑ γ ∈ E, ‖z4D β γ‖ * Real.exp (a4D γ))) := by linarith [hProd]
      _ ≤ ((γ₀.card : ℝ) * Real.exp (-(d : ℝ))) * Real.exp (γ₀.card : ℝ) :=
          mul_le_mul hSumE hExpTB (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _))
      _ = (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by ring
  have hPiece2 : ‖polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B - polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A‖ ≤
      2 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by
    have hM := polymerRatio_diff_le_metric incompat4D_refl incompat4D_symm (size := fun γ => γ.plaqs.card) (dist := polyDistToBoxBdry lo₁ L₁) (δ := 1) (by norm_num)
      hAB hTAsubA hDecB (fun γ _ => le_trans (by omega : 1 ≤ 6) (card_polymer4D_ge_six γ)) (fun γ _ => by unfold a4D b4D; linarith)
      (fun γ hγ => polyDistToBoxBdry_eq_zero_of_not_mem (Finset.mem_sdiff.mp hγ).2) (fun γ _ γ' _ hInc => polyDistToBoxBdry_tri lo₁ L₁ hInc)
    have hSumW : ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ) * (1 + a4D γ) * Real.exp (-(1 : ℝ) * (polyDistToBoxBdry lo₁ L₁ γ : ℝ)) ≤ (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by
      calc _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TA, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ => ?_
            have hD := hMarginTouch γ (hTATB hγ)
            have h1 : (1 + a4D γ) * Real.exp (-(1 : ℝ) * (polyDistToBoxBdry lo₁ L₁ γ : ℝ)) ≤ Real.exp (-(d : ℝ)) * Real.exp (b4D γ) := by
              have hle : a4D γ + -(1 : ℝ) * (polyDistToBoxBdry lo₁ L₁ γ : ℝ) ≤ -(d : ℝ) + b4D γ := by
                unfold a4D b4D; have : (d : ℝ) ≤ (polyDistToBoxBdry lo₁ L₁ γ : ℝ) + (γ.plaqs.card : ℝ) := by exact_mod_cast hD
                linarith
              exact (((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a4D γ)] : 1 + a4D γ ≤ Real.exp (a4D γ)) (Real.exp_nonneg _)).trans_eq (Real.exp_add _ _).symm).trans
                (Real.exp_le_exp.mpr hle)).trans_eq (Real.exp_add _ _)
            calc _ = ‖z4D β γ‖ * Real.exp (a4D γ) * ((1 + a4D γ) * Real.exp (-(1 : ℝ) * (polyDistToBoxBdry lo₁ L₁ γ : ℝ))) := by ring
              _ ≤ ‖z4D β γ‖ * Real.exp (a4D γ) * (Real.exp (-(d : ℝ)) * Real.exp (b4D γ)) := mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
              _ = Real.exp (-(d : ℝ)) * (‖z4D β γ‖ * Real.exp (a4D γ + b4D γ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (-(d : ℝ)) * ∑ γ ∈ TB, ‖z4D β γ‖ * Real.exp (a4D γ + b4D γ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hTATB fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ ≤ (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by nlinarith [Real.exp_pos (-(d : ℝ))]
    calc _ ≤ 2 * ((γ₀.card : ℝ) * Real.exp (-(d : ℝ))) * Real.exp (γ₀.card : ℝ) :=
          hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hSumW (by norm_num)) (Real.exp_le_exp.mpr hSumTAx) (Real.exp_nonneg _) (by positivity))
      _ = 2 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(d : ℝ)) := by ring
  set x := polymerZ incompat4D (z4D β) (B \ TB) / polymerZ incompat4D (z4D β) B
  set y := polymerZ incompat4D (z4D β) (B \ TA) / polymerZ incompat4D (z4D β) B
  set w := polymerZ incompat4D (z4D β) (A \ TA) / polymerZ incompat4D (z4D β) A
  have hTri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by rw [show x - w = (x - y) + (y - w) by ring]; exact norm_add_le _ _
  linarith

/-! ### 3. Bulk Infinite-Volume Limit, Exhaustion Independence & Translation Invariance -/

/-- Tight bounding box around the loop `(v₀, R, T)` padded by radius `r` on all 8 faces. -/
def loopPadLo (v₀ : SiteZ4) (r : ℕ) : SiteZ4 := fun ρ => v₀ ρ - (r : ℤ)
def loopPadL (R T r : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => R + 2 * r
  | ⟨1, _⟩ => T + 2 * r
  | ⟨2, _⟩ => 2 * r
  | ⟨3, _⟩ => 2 * r

private lemma plaqLoHi_reach_bounds (ρ : Fin 4) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S → Relation.ReflTransGen (adjInZ4 S) p q →
      plaqLoZ4 p ρ - ((n - 1 : ℕ) : ℤ) ≤ plaqLoZ4 q ρ ∧ plaqHiZ4 q ρ ≤ plaqHiZ4 p ρ + ((n - 1 : ℕ) : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; (subst hqp; omega)
    have hLift : ∀ {b}, Relation.ReflTransGen (adjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesLinkZ4 p r ∧ Relation.ReflTransGen (adjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩; exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn2 : 2 ≤ n := by have := Finset.card_pos.mpr ⟨r, hr⟩; have := Finset.card_erase_lt_of_mem hp; omega
    have hIH := ih (n - 1) (by omega) (S.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have hS := plaqLoHi_step_of_sharesLink hpr ρ; omega

private lemma span_subset_loopPad_of_card_le {U : Finset PlaqZ4} {v₀ : SiteZ4} {R T M : ℕ} {γ₀ : Finset PlaqZ4}
    (hγ₀ : γ₀ ∈ boundaryConnectedSpansIn U (rectPlaqAtZ4 v₀ R T)) (hCard : γ₀.card ≤ M) :
    γ₀ ⊆ shiftedBoxPlaqs (loopPadLo v₀ M) (loopPadL R T M) := by
  classical
  have hConn := (mem_boundaryConnectedSpansIn_iff.mp hγ₀).2
  intro q hq; rw [mem_shiftedBoxPlaqs_iff]; intro ρ
  rcases hConn q hq with ⟨p, hp, ⟨e, heB, hep⟩, hPath⟩
  rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp heB).1 with ⟨pR, hpR, hepR⟩
  have hpR0 : v₀ ρ ≤ plaqLoZ4 pR ρ ∧ plaqHiZ4 pR ρ ≤ v₀ ρ + (loopPadL R T 0 ρ : ℤ) := by
    rcases Finset.mem_image.mp hpR with ⟨xy, _, rfl⟩
    fin_cases ρ <;> simp [plaqLoZ4, plaqHiZ4, rectSiteZ4, loopPadL]
  have h1 := plaqLoHi_step_of_sharesLink ⟨e, hepR, hep⟩ ρ
  have h2 := plaqLoHi_reach_bounds ρ γ₀.card γ₀ rfl hp hPath
  have hPos : 1 ≤ γ₀.card := Finset.card_pos.mpr ⟨q, hq⟩
  have hPad : loopPadLo v₀ M ρ + (loopPadL R T M ρ : ℤ) = v₀ ρ + (loopPadL R T 0 ρ : ℤ) + (M : ℤ) := by
    fin_cases ρ <;> simp [loopPadLo, loopPadL] <;> omega
  rw [hPad]; simp only [loopPadLo]; omega

private lemma small_spansIn_eq_of_boxLe {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T M : ℕ}
    (hLe : BoxLe (loopPadLo v₀ M) (loopPadL R T M) lo L) :
    (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)).filter (fun S => S.card ≤ M) =
      (boundaryConnectedSpansIn (shiftedBoxPlaqs (loopPadLo v₀ M) (loopPadL R T M)) (rectPlaqAtZ4 v₀ R T)).filter (fun S => S.card ≤ M) := by
  ext S; simp only [Finset.mem_filter, mem_boundaryConnectedSpansIn_iff]; constructor
  · rintro ⟨⟨⟨hSub, hB⟩, hConn⟩, hCard⟩
    exact ⟨⟨⟨span_subset_loopPad_of_card_le (mem_boundaryConnectedSpansIn_iff.mpr ⟨⟨hSub, hB⟩, hConn⟩) hCard, hB⟩, hConn⟩, hCard⟩
  · rintro ⟨⟨⟨hSub0, hB⟩, hConn⟩, hCard⟩
    exact ⟨⟨⟨hSub0.trans (shiftedBoxPlaqs_mono hLe), hB⟩, hConn⟩, hCard⟩

/-- **Uniform Comparison Between Any Two Large Boxes:** For any `ε > 0`, there is a padding radius `K`
such that ANY two boxes `(lo₁, L₁)` and `(lo₂, L₂)` containing the `K`-padded loop box have
Wilson-loop expectations within `ε`. -/
theorem wilsonRectBulkExpect_close_of_large_boxes (v₀ : SiteZ4) (R T : ℕ)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ (lo₁ lo₂ : SiteZ4) (L₁ L₂ : Fin 4 → ℕ),
      BoxLe (loopPadLo v₀ K) (loopPadL R T K) lo₁ L₁ → BoxLe (loopPadLo v₀ K) (loopPadL R T K) lo₂ L₂ →
      |wilsonRectBulkExpect lo₁ L₁ v₀ R T β - wilsonRectBulkExpect lo₂ L₂ v₀ R T β| < ε := by
  have ⟨h28, hq1, _⟩ := thermo_window_bounds hβ hHighT; set t := Real.tanh β; set q := (2 : ℝ) ^ 20 * Real.exp 1 * t
  have ht0 : 0 < t := tanh_pos_of_pos hβ; have hq0 : 0 ≤ q := by positivity
  set Ctail : ℝ := (2 : ℝ) ^ (12 * (R + T)) / (1 - q)
  have hTailLim : Tendsto (fun M : ℕ => Ctail * q ^ (M + 1)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)).const_mul Ctail
  obtain ⟨M, hM⟩ := ((tendsto_order.mp hTailLim).2 (ε / 6) (by linarith)).exists
  set lo₀ := loopPadLo v₀ M; set L₀ := loopPadL R T M
  set ℬsmall := (boundaryConnectedSpansIn (shiftedBoxPlaqs lo₀ L₀) (rectPlaqAtZ4 v₀ R T)).filter (fun S => S.card ≤ M)
  set Khead : ℝ := ∑ γ₀ ∈ ℬsmall, t ^ γ₀.card * (3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ))
  have hHeadLim : Tendsto (fun d : ℕ => Khead * Real.exp (-(d : ℝ))) atTop (nhds 0) := by
    have hExp0 : Tendsto (fun d : ℕ => Real.exp (-(d : ℝ))) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Real.exp_pos 1).le) (inv_lt_one_of_one_lt₀ (by linarith [Real.add_one_le_exp (1 : ℝ)]))).congr
        fun d => by rw [inv_pow, ← Real.exp_nat_mul, mul_one, ← Real.exp_neg]
    simpa only [mul_zero] using hExp0.const_mul Khead
  obtain ⟨D, hD⟩ := ((tendsto_order.mp hHeadLim).2 (ε / 6) (by linarith)).exists
  have hNested : ∀ (lo₁ lo₂ : SiteZ4) (L₁ L₂ : Fin 4 → ℕ),
      BoxLe (loopPadLo v₀ (M + D)) (loopPadL R T (M + D)) lo₁ L₁ → BoxLe lo₁ L₁ lo₂ L₂ →
      |wilsonRectBulkExpect lo₂ L₂ v₀ R T β - wilsonRectBulkExpect lo₁ L₁ v₀ R T β| < ε / 2 := by
    intro lo₁ lo₂ L₁ L₂ h1K h12
    have hMar : BoxMargin lo₀ L₀ lo₁ L₁ D := fun ρ => by
      have h := h1K ρ; fin_cases ρ <;> simp [lo₀, L₀, loopPadLo, loopPadL] at h ⊢ <;> omega
    have h01 : BoxLe lo₀ L₀ lo₁ L₁ := fun ρ => by have := hMar ρ; omega
    have h02 : BoxLe lo₀ L₀ lo₂ L₂ := fun ρ => by have := h01 ρ; have := h12 ρ; omega
    have hRectOf : ∀ {lo : SiteZ4} {L : Fin 4 → ℕ}, BoxLe lo₀ L₀ lo L → RectInBox lo L v₀ R T := fun hLe => by
      have h0 := hLe 0; have h1 := hLe 1; have h2 := hLe 2; have h3 := hLe 3
      simp [lo₀, L₀, loopPadLo, loopPadL] at h0 h1 h2 h3; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    let term (lo : SiteZ4) (L : Fin 4 → ℕ) (γ₀ : Finset PlaqZ4) : ℂ := ((t : ℂ) ^ γ₀.card) *
      (polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo L \ surfNbhd (shiftedBoxPolymers lo L) γ₀) / polymerZ incompat4D (z4D β) (shiftedBoxPolymers lo L))
    have hSplit : ∀ {lo : SiteZ4} {L : Fin 4 → ℕ}, BoxLe lo₀ L₀ lo L →
        (wilsonRectBulkExpect lo L v₀ R T β : ℂ) = (∑ γ₀ ∈ ℬsmall, term lo L γ₀) +
          ∑ γ₀ ∈ (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)).filter (fun S => M + 1 ≤ S.card), term lo L γ₀ := by
      intro lo L hLe; rw [wilsonRectBulkExpect_eq_polymer_sum lo L v₀ R T (hRectOf hLe) β]
      rw [← Finset.sum_filter_add_sum_filter_not (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)) (fun S => S.card ≤ M)]
      have hTailSet : (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)).filter (fun S => ¬ S.card ≤ M) =
          (boundaryConnectedSpansIn (shiftedBoxPlaqs lo L) (rectPlaqAtZ4 v₀ R T)).filter (fun S => M + 1 ≤ S.card) := by
        ext S; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
      rw [small_spansIn_eq_of_boxLe hLe, hTailSet]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hSplit h02, hSplit h01]
    set H2 := ∑ γ₀ ∈ ℬsmall, term lo₂ L₂ γ₀; set H1 := ∑ γ₀ ∈ ℬsmall, term lo₁ L₁ γ₀
    set T2 := ∑ γ₀ ∈ (boundaryConnectedSpansIn (shiftedBoxPlaqs lo₂ L₂) (rectPlaqAtZ4 v₀ R T)).filter (fun S => M + 1 ≤ S.card), term lo₂ L₂ γ₀
    set T1 := ∑ γ₀ ∈ (boundaryConnectedSpansIn (shiftedBoxPlaqs lo₁ L₁) (rectPlaqAtZ4 v₀ R T)).filter (fun S => M + 1 ≤ S.card), term lo₁ L₁ γ₀
    rw [show H2 + T2 - (H1 + T1) = (H2 - H1) + T2 - T1 by ring]
    have hT2 : ‖T2‖ < ε / 6 := lt_of_le_of_lt ((norm_sum_le _ _).trans (spansIn_tail_sum_le (shiftedBoxPlaqs lo₂ L₂) v₀ R T (M + 1) hβ hHighT)) hM
    have hT1 : ‖T1‖ < ε / 6 := lt_of_le_of_lt ((norm_sum_le _ _).trans (spansIn_tail_sum_le (shiftedBoxPlaqs lo₁ L₁) v₀ R T (M + 1) hβ hHighT)) hM
    have hH : ‖H2 - H1‖ < ε / 6 := by
      have h1 : ‖H2 - H1‖ ≤ Khead * Real.exp (-(D : ℝ)) := by
        rw [show H2 - H1 = ∑ γ₀ ∈ ℬsmall, (term lo₂ L₂ γ₀ - term lo₁ L₁ γ₀) by simp only [H2, H1, Finset.sum_sub_distrib]]
        calc _ ≤ ∑ γ₀ ∈ ℬsmall, ‖term lo₂ L₂ γ₀ - term lo₁ L₁ γ₀‖ := norm_sum_le _ _
          _ ≤ ∑ γ₀ ∈ ℬsmall, t ^ γ₀.card * (3 * (γ₀.card : ℝ) * Real.exp (γ₀.card : ℝ) * Real.exp (-(D : ℝ))) :=
              Finset.sum_le_sum fun γ₀ hγ₀ => by
                simp only [term, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
                have hBox0 : γ₀ ⊆ shiftedBoxPlaqs lo₀ L₀ := (mem_boundaryConnectedSpansIn_iff.mp (Finset.mem_filter.mp hγ₀).1).1.1
                exact mul_le_mul_of_nonneg_left (surfNbhd_ratio_diff_le_box h12 hMar hBox0 hβ.le h28) (pow_nonneg ht0.le _)
          _ = Khead * Real.exp (-(D : ℝ)) := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      exact lt_of_le_of_lt h1 hD
    calc ‖(H2 - H1) + T2 - T1‖ ≤ ‖(H2 - H1) + T2‖ + ‖T1‖ := norm_sub_le _ _
      _ ≤ ‖H2 - H1‖ + ‖T2‖ + ‖T1‖ := by linarith [norm_add_le (H2 - H1) T2]
      _ < ε / 2 := by linarith
  refine ⟨M + D, fun lo₁ lo₂ L₁ L₂ h1 h2 => ?_⟩
  let lo₃ : SiteZ4 := fun ρ => min (lo₁ ρ) (lo₂ ρ)
  let L₃ : Fin 4 → ℕ := fun ρ => (max (lo₁ ρ + (L₁ ρ : ℤ)) (lo₂ ρ + (L₂ ρ : ℤ)) - lo₃ ρ).toNat
  have h13 : BoxLe lo₁ L₁ lo₃ L₃ := fun ρ => ⟨min_le_left _ _, by simp only [L₃, lo₃]; omega⟩
  have h23 : BoxLe lo₂ L₂ lo₃ L₃ := fun ρ => ⟨min_le_right _ _, by simp only [L₃, lo₃]; omega⟩
  have ha := hNested lo₁ lo₃ L₁ L₃ h1 h13; have hb := hNested lo₂ lo₃ L₂ L₃ h2 h23
  calc |wilsonRectBulkExpect lo₁ L₁ v₀ R T β - wilsonRectBulkExpect lo₂ L₂ v₀ R T β|
      = |(wilsonRectBulkExpect lo₃ L₃ v₀ R T β - wilsonRectBulkExpect lo₂ L₂ v₀ R T β) -
         (wilsonRectBulkExpect lo₃ L₃ v₀ R T β - wilsonRectBulkExpect lo₁ L₁ v₀ R T β)| := by ring_nf
    _ ≤ |wilsonRectBulkExpect lo₃ L₃ v₀ R T β - wilsonRectBulkExpect lo₂ L₂ v₀ R T β| +
        |wilsonRectBulkExpect lo₃ L₃ v₀ R T β - wilsonRectBulkExpect lo₁ L₁ v₀ R T β| := abs_sub _ _
    _ < ε := by linarith

/-- A sequence of 4D boxes `(loSeq k, LSeq k)` exhausts `ℤ⁴` iff every lower face tends to `-∞`
and every upper face tends to `+∞`. -/
def IsExhaustionZ4 (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)) : Prop :=
  ∀ ρ : Fin 4, Tendsto (fun k => loSeq k ρ) atTop atBot ∧
    Tendsto (fun k => loSeq k ρ + (LSeq k ρ : ℤ)) atTop atTop

lemma IsExhaustionZ4.eventually_boxLe {loSeq : ℕ → SiteZ4} {LSeq : ℕ → (Fin 4 → ℕ)} (hEx : IsExhaustionZ4 loSeq LSeq)
    (lo₀ : SiteZ4) (L₀ : Fin 4 → ℕ) : ∀ᶠ k in atTop, BoxLe lo₀ L₀ (loSeq k) (LSeq k) := by
  rw [show (fun k => BoxLe lo₀ L₀ (loSeq k) (LSeq k)) = (fun k => ∀ ρ : Fin 4, loSeq k ρ ≤ lo₀ ρ ∧ lo₀ ρ + (L₀ ρ : ℤ) ≤ loSeq k ρ + (LSeq k ρ : ℤ)) from rfl,
    Filter.eventually_all]
  intro ρ; exact ((tendsto_atBot.mp (hEx ρ).1 (lo₀ ρ)).and (tendsto_atTop.mp (hEx ρ).2 (lo₀ ρ + (L₀ ρ : ℤ))))

lemma isExhaustionZ4_shiftedCenteredBox (w : SiteZ4) :
    IsExhaustionZ4 (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L) := fun ρ => by
  constructor
  · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(w ρ - b).toNat, fun n hn => ?_⟩
    simp only [shiftSiteZ4, centeredBox]; omega
  · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - w ρ).toNat, fun n hn => ?_⟩
    simp only [shiftSiteZ4, centeredBox]; omega

lemma isExhaustionZ4_centeredBox : IsExhaustionZ4 (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) := by
  convert isExhaustionZ4_shiftedCenteredBox (fun _ => 0) using 1
  ext n ρ; simp [shiftSiteZ4]

/-- The canonical bulk `ℤ⁴` infinite-volume Wilson-loop limit (along centered cubes `[-n, n]⁴`). -/
noncomputable def wilsonRectBulkLimit (v₀ : SiteZ4) (R T : ℕ) (β : ℝ) : ℝ :=
  limUnder atTop (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β)

/-- **Centered-Cube Bulk Convergence & Strict Two-Sided Area Law:** Along centered cubes `[-n, n]⁴`,
`wilsonRectBulkExpect` converges to `wilsonRectBulkLimit v₀ R T β`, obeying the strict two-sided
area-law sandwich. -/
theorem tendsto_wilsonRectBulk_centeredBox (v₀ : SiteZ4) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    Tendsto (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) atTop
      (nhds (wilsonRectBulkLimit v₀ R T β)) ∧
    0 < (Real.tanh β) ^ (R * T) ∧ (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkLimit v₀ R T β ∧
    wilsonRectBulkLimit v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) := by
  have hCauchy : CauchySeq (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := wilsonRectBulkExpect_close_of_large_boxes v₀ R T hβ hHighT hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ K) (loopPadL R T K))
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hK _ _ _ _ (hN m hm) (hN n hn)⟩
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hEq : wilsonRectBulkLimit v₀ R T β = Linf := hLim.limUnder_eq
  rw [hEq]
  have hEv : ∀ᶠ n in atTop, (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β ∧
      wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ)) := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ 0) (loopPadL R T 0)] with n hLe
    have hIn : RectInBox (centeredBox n).lo (centeredBox n).L v₀ R T := by
      have h0 := hLe 0; have h1 := hLe 1; have h2 := hLe 2; have h3 := hLe 3
      simp [loopPadLo, loopPadL] at h0 h1 h2 h3; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    exact wilsonRectBulkExpect_area_law _ _ v₀ R T hR1 hT1 hIn hβ hHighT
  exact ⟨hLim, pow_pos (tanh_pos_of_pos hβ) _, ge_of_tendsto hLim (hEv.mono fun _ h => h.1), le_of_tendsto hLim (hEv.mono fun _ h => h.2)⟩

/-- **Exhaustion Independence:** For ANY sequence of 4D boxes `(loSeq k, LSeq k)` exhausting `ℤ⁴`,
`wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β` converges to the exact same bulk limit
`wilsonRectBulkLimit v₀ R T β`. -/
theorem tendsto_wilsonRectBulk_arbitrary_exhaustion
    (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)) (hEx : IsExhaustionZ4 loSeq LSeq)
    (v₀ : SiteZ4) (R T : ℕ) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    Tendsto (fun k => wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β) atTop
      (nhds (wilsonRectBulkLimit v₀ R T β)) := by
  have hCauchy : CauchySeq (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := wilsonRectBulkExpect_close_of_large_boxes v₀ R T hβ hHighT hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ K) (loopPadL R T K))
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hK _ _ _ _ (hN m hm) (hN n hn)⟩
  obtain ⟨Linf, hLim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hEq : wilsonRectBulkLimit v₀ R T β = Linf := hLim.limUnder_eq
  rw [hEq, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := wilsonRectBulkExpect_close_of_large_boxes v₀ R T hβ hHighT (half_pos hε)
  have hEvC := (isExhaustionZ4_centeredBox.eventually_boxLe (loopPadLo v₀ K) (loopPadL R T K)).and
    (Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hLim) (ε / 2) (half_pos hε)))
  obtain ⟨n, hnBox, hnClose⟩ := hEvC.exists
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hEx.eventually_boxLe (loopPadLo v₀ K) (loopPadL R T K))
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq] at hnClose ⊢
  have hkC := hK (loSeq k) (centeredBox n).lo (LSeq k) (centeredBox n).L (hN k hk) hnBox
  calc |wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β - Linf|
      = |(wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β - wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) +
         (wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β - Linf)| := by ring_nf
    _ ≤ |wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β - wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β| +
        |wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β - Linf| := abs_add_le _ _
    _ < ε := by linarith

/-- **Full Bulk `ℤ⁴` Translation Invariance:** For every `v₀ w : SiteZ4`, the bulk limit for loop
`(v₀ + w, R, T)` equals the bulk limit for `(v₀, R, T)` (hence depends only on `R, T, β`). -/
theorem wilsonRectBulkLimit_translation_invariant (v₀ w : SiteZ4) (R T : ℕ)
    {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 46 * Real.tanh β < 1) :
    wilsonRectBulkLimit (shiftSiteZ4 w v₀) R T β = wilsonRectBulkLimit v₀ R T β := by
  have h1 := tendsto_wilsonRectBulk_arbitrary_exhaustion
    (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L)
    (isExhaustionZ4_shiftedCenteredBox w) (shiftSiteZ4 w v₀) R T hβ hHighT
  have h2 := tendsto_wilsonRectBulk_arbitrary_exhaustion
    (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L)
    isExhaustionZ4_centeredBox v₀ R T hβ hHighT
  have hEqFun : (fun n => wilsonRectBulkExpect (shiftSiteZ4 w (centeredBox n).lo) (centeredBox n).L (shiftSiteZ4 w v₀) R T β) =
      (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) :=
    funext fun n => wilsonRectBulkExpect_translate (centeredBox n).lo (centeredBox n).L v₀ w R T β
  rw [hEqFun] at h1
  exact tendsto_nhds_unique h1 h2

/-! ### 4. Sanity Checks & Master Summary Theorem -/

/-- Non-vacuity witness for the bulk strong-coupling window. -/
theorem bulk4D_window_inhabited : 0 < (1 : ℝ) / 2 ^ 48 ∧ (2 : ℝ) ^ 46 * Real.tanh ((1 : ℝ) / 2 ^ 48) < 1 :=
  thermo4D_window_inhabited

/-- Interior `1 × 1` loop sanity check in `[-1, 2]⁴`: strictly positive for all `β > 0`. -/
theorem wilsonRectBulkExpect_interior_pos {β : ℝ} (hβ : 0 < β) :
    0 < wilsonRectBulkExpect (fun _ => -1) (fun _ => 3) (fun _ => 0) 1 1 β := by
  have hIn : RectInBox (fun _ => -1) (fun _ => 3) (fun _ => 0) 1 1 := by simp [RectInBox]
  have hLow : Real.tanh β ≤ wilsonRectBulkExpect (fun _ => -1) (fun _ => 3) (fun _ => 0) 1 1 β := by
    rw [wilsonRectBulkExpect, dif_pos hIn]
    have h := wilsonSurfaceExpect4D_ge_tanh_pow (fun _ => 3)
      (shiftedRectPlaq4D (L := fun _ => 3) 1 1 1 1 (by decide) (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩) hβ.le
    simpa [shiftedRectPlaq4D] using h
  exact lt_of_lt_of_le (tanh_pos_of_pos hβ) hLow

/-- **Master Summary Theorem:** Coupled 4D `ℤ₂` lattice gauge theory bulk `ℤ⁴` infinite-volume
limit, strict area law, exhaustion independence, and full `ℤ⁴` translation invariance. -/
theorem coupled_4d_z2_bulk_thermodynamic_limit_master :
    (∃ β > 0, (2 : ℝ) ^ 46 * Real.tanh β < 1) ∧
    (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ w : SiteZ4) (R T : ℕ) (β : ℝ),
      wilsonRectBulkExpect (shiftSiteZ4 w lo) L (shiftSiteZ4 w v₀) R T β = wilsonRectBulkExpect lo L v₀ R T β) ∧
    (∀ {β : ℝ}, 0 < β → (2 : ℝ) ^ 46 * Real.tanh β < 1 →
      0 < thermoAreaPrefactor β ∧ 0 < thermoStringTension β ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T → RectInBox lo L v₀ R T →
        (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkExpect lo L v₀ R T β ∧
        wilsonRectBulkExpect lo L v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ))) ∧
      (∀ (v₀ : SiteZ4) (R T : ℕ), 1 ≤ R → 1 ≤ T →
        Tendsto (fun n => wilsonRectBulkExpect (centeredBox n).lo (centeredBox n).L v₀ R T β) atTop
          (nhds (wilsonRectBulkLimit v₀ R T β)) ∧
        0 < (Real.tanh β) ^ (R * T) ∧ (Real.tanh β) ^ (R * T) ≤ wilsonRectBulkLimit v₀ R T β ∧
        wilsonRectBulkLimit v₀ R T β ≤ thermoAreaPrefactor β * Real.exp (-thermoStringTension β * (R * T : ℝ))) ∧
      (∀ (loSeq : ℕ → SiteZ4) (LSeq : ℕ → (Fin 4 → ℕ)), IsExhaustionZ4 loSeq LSeq →
        ∀ (v₀ : SiteZ4) (R T : ℕ),
          Tendsto (fun k => wilsonRectBulkExpect (loSeq k) (LSeq k) v₀ R T β) atTop
            (nhds (wilsonRectBulkLimit v₀ R T β))) ∧
      (∀ (v₀ w : SiteZ4) (R T : ℕ),
        wilsonRectBulkLimit (shiftSiteZ4 w v₀) R T β = wilsonRectBulkLimit v₀ R T β)) := by
  refine ⟨⟨1 / 2 ^ 48, bulk4D_window_inhabited.1, bulk4D_window_inhabited.2⟩,
    wilsonRectBulkExpect_translate, fun hβ hHighT => ?_⟩
  exact ⟨thermoAreaPrefactor_pos hβ hHighT, thermoStringTension_pos hβ hHighT,
    fun lo L v₀ R T hR1 hT1 hIn => wilsonRectBulkExpect_area_law lo L v₀ R T hR1 hT1 hIn hβ hHighT,
    fun v₀ R T hR1 hT1 => tendsto_wilsonRectBulk_centeredBox v₀ R T hR1 hT1 hβ hHighT,
    fun loSeq LSeq hEx v₀ R T => tendsto_wilsonRectBulk_arbitrary_exhaustion loSeq LSeq hEx v₀ R T hβ hHighT,
    fun v₀ w R T => wilsonRectBulkLimit_translation_invariant v₀ w R T hβ hHighT⟩

end EverythingIsALie.LatticeGauge.Z2D4Bulk
