/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AdamsExtPinPlusBase
import EverythingIsALie.Topology.DiracEta.RP4PinPlusDiracEtaZ16
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# `Ext^{s,t}_{𝒜(1)}(M_{Pin⁺}, 𝔽₂)`, Forced `d₂ = 0`, and `ℝℙ⁴` Cyclic `ℤ₁₆` Completeness Pinch

Builds on `AdamsExtPinPlusBase` (`pinPlusMod` and `pinPlusRes : MinimalA1Resolution pinPlusMod 5 11`)
and `RP4PinPlusDiracEtaZ16` (`etaPinPlusRP4 = 1/8`, Dai–Freed phase order `16`) to prove:

1. **Exact `Ext^{s,t}_{𝒜(1)}(M_{Pin⁺}, 𝔽₂)` Chart (`d = 0..6`, `s < 5`):**
   Stem dot counts `(1, 0, 1, 1, 4, 0, 0)` corresponding to
   `Ω_d^{Pin⁺} = (ℤ₂, 0, ℤ₂, ℤ₂, ℤ₁₆, 0, 0)`.
2. **Adams Differential Bidegree Sparsity (`pinPlus_adams_diff_sparsity`):**
   Every `d_r : E₂^{s, s+d} → E₂^{s+r, s+d+r-1}` (`r ≥ 2`, `d ≤ 6`, `s + r < 5`) vanishes purely
   by bidegree sparsity EXCEPT the single candidate `d₂ : E₂^{0, 4} → E₂^{2, 5}` (stem `4 → 3`).
3. **Forced Differential Vanishing (`d₂ = 0`) & Cyclic `ℤ₁₆` Completeness Pinch:**
   - `stem4SurvivingDots d₂` equals `4` if `d₂ = 0` and `3` if `d₂ ≠ 0` (while stem 3 drops from
     `1` to `0`).
   - Any finite abelian group `G` admitting `[ℝℙ⁴]` and a Dai–Freed phase character realizing
     `rp4PinPlusDaiFreedPhase` satisfies `16 ∣ addOrderOf gRP4` and `16 ≤ Nat.card G`.
   - Combining `16 ≤ Nat.card G ≤ 2^(stem4SurvivingDots d₂) ≤ 16` simultaneously forces `d₂ = 0`,
     survival of stem 3 (`Ω₃^{Pin⁺} ≅ ℤ₂`), `Nat.card G = 16`, `addOrderOf gRP4 = 16`, and
     `G ≃+ ZMod 16` sending `gRP4 ↦ 1`.
-/

namespace EverythingIsALie.Topology.AdamsExtPinPlus

open scoped BigOperators
open EverythingIsALie.Topology.SteenrodA1Algebra
open EverythingIsALie.Topology.RP4PinPlusDiracEta

/-! ### Part 1: Exact `Ext^{s,t}_{𝒜(1)}(M_{Pin⁺}, 𝔽₂)` Chart (`d = 0..6`, `s < 5`) -/

/-- Total number of `E₂`-page dots in stem `d` across filtration `s < 5`. -/
noncomputable def pinPlusStemDots (d : ℕ) : ℕ :=
  ∑ s : Fin 5, Module.finrank (ZMod 2) (pinPlusRes.ext s.1 (s.1 + d))

/-- Exact `Ext^{s, s + d}_{𝒜(1)}(M_{Pin⁺}, 𝔽₂)` dimensions for all `s < 5` and stems `d = 0..6`. -/
theorem pinPlus_ext_stem_table (s : ℕ) (hs : s < 5) :
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 0)) = (if s = 0 then 1 else 0) ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 1)) = 0 ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 2)) = (if s = 1 then 1 else 0) ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 3)) = (if s = 2 then 1 else 0) ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 4)) = (if s < 4 then 1 else 0) ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 5)) = 0 ∧
    Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 6)) = 0 := by
  simp only [pinPlusRes.ext_finrank s hs]
  interval_cases s <;> decide

/-- Exact stem dot counts `(1, 0, 1, 1, 4, 0, 0)` for `d = 0..6`
(`Ω_d^{Pin⁺} = ℤ₂, 0, ℤ₂, ℤ₂, ℤ₁₆, 0, 0`). -/
theorem pinPlus_stem_dots_values :
    pinPlusStemDots 0 = 1 ∧ pinPlusStemDots 1 = 0 ∧ pinPlusStemDots 2 = 1 ∧
    pinPlusStemDots 3 = 1 ∧ pinPlusStemDots 4 = 4 ∧ pinPlusStemDots 5 = 0 ∧
    pinPlusStemDots 6 = 0 := by
  simp only [pinPlusStemDots, Fin.sum_univ_five]
  have h0 := pinPlus_ext_stem_table 0 (by omega)
  have h1 := pinPlus_ext_stem_table 1 (by omega)
  have h2 := pinPlus_ext_stem_table 2 (by omega)
  have h3 := pinPlus_ext_stem_table 3 (by omega)
  have h4 := pinPlus_ext_stem_table 4 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h1, h2, h3, h4]

/-! ### Part 2: Bidegree Sparsity, `E₃` Surviving Dots, and Filtration Cardinality -/

private instance instFinite_pinPlusExt (s t : ℕ) :
    Module.Finite (ZMod 2) (pinPlusRes.ext s t) := by
  have : ∀ i : Fin (pinPlusRes.gens s).length,
      Module.Finite (ZMod 2) ((suspend t trivialA1Module).carrier ((pinPlusRes.gens s).get i)) := by
    intro i
    by_cases heq : (pinPlusRes.gens s).get i = t
    · let e : ((suspend t trivialA1Module).carrier ((pinPlusRes.gens s).get i)) ≃ₗ[ZMod 2] ZMod 2 :=
        ⟨⟨⟨fun f => f ⟨by omega⟩ ⟨by omega⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
         fun c _ _ => c, fun _ => rfl, fun _ => rfl⟩
      exact Module.Finite.equiv e.symm
    · have : Subsingleton ((suspend t trivialA1Module).carrier ((pinPlusRes.gens s).get i)) :=
        ⟨fun _ _ => funext fun ⟨_⟩ => funext fun ⟨_⟩ => False.elim (heq (by omega))⟩
      infer_instance
  have : Module.Finite (ZMod 2)
      (A1Hom (freeA1Sum (pinPlusRes.gens s)) (suspend t trivialA1Module)) :=
    Module.Finite.equiv (freeA1SumHomEquiv (pinPlusRes.gens s) (suspend t trivialA1Module)).symm
  infer_instance

private lemma subsingleton_of_finrank_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (h : Module.finrank (ZMod 2) V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff (R := ZMod 2)).mp h

/-- **Adams Differential Bidegree Sparsity (`d = 0..6`):**
Every Adams differential `d_r : E₂^{s, s+d} → E₂^{s+r, s+d+r-1}` (`r ≥ 2`, `d ≤ 6`, `s + r < 5`)
vanishes purely by bidegree sparsity EXCEPT the single candidate `d₂ : E₂^{0, 4} → E₂^{2, 5}`. -/
theorem pinPlus_adams_diff_sparsity (r s d : ℕ) (hr : 2 ≤ r) (hd : d ≤ 6)
    (hsr : s + r < 5) (hne : ¬ (r = 2 ∧ s = 0 ∧ d = 4)) :
    (Module.finrank (ZMod 2) (pinPlusRes.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (pinPlusRes.ext (s + r) (s + d + r - 1)) = 0) ∧
    ∀ f : pinPlusRes.ext s (s + d) →ₗ[ZMod 2] pinPlusRes.ext (s + r) (s + d + r - 1), f = 0 := by
  have hvan : Module.finrank (ZMod 2) (pinPlusRes.ext s (s + d)) = 0 ∨
      Module.finrank (ZMod 2) (pinPlusRes.ext (s + r) (s + d + r - 1)) = 0 := by
    rw [pinPlusRes.ext_finrank s (by omega), pinPlusRes.ext_finrank (s + r) hsr]
    have hlt_s : s < 3 := by omega
    have hlt_r : r < 5 := by omega
    interval_cases d <;> interval_cases s <;> interval_cases r <;>
      first | omega | decide
  refine ⟨hvan, fun f => ?_⟩
  rcases hvan with hs0 | ht0
  · have hsub : Subsingleton (pinPlusRes.ext s (s + d)) := subsingleton_of_finrank_zero hs0
    refine LinearMap.ext fun x => ?_
    rw [hsub.elim x 0, map_zero, LinearMap.zero_apply]
  · have hsub : Subsingleton (pinPlusRes.ext (s + r) (s + d + r - 1)) :=
      subsingleton_of_finrank_zero ht0
    exact LinearMap.ext fun _ => hsub.elim _ _

/-- Surviving `E₃ = E_∞` dot count in stem 4 given `d₂ : E₂^{0, 4} → E₂^{2, 5}`. -/
noncomputable def stem4SurvivingDots
    (d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker d2) +
    ∑ s ∈ ({1, 2, 3, 4} : Finset ℕ), Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 4))

/-- Surviving `E₃ = E_∞` dot count in stem 3 given `d₂ : E₂^{0, 4} → E₂^{2, 5}`. -/
noncomputable def stem3SurvivingDots
    (d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5) : ℕ :=
  Module.finrank (ZMod 2) (pinPlusRes.ext 2 5 ⧸ LinearMap.range d2)

/-- Exact `E₃` surviving dot count in stem 4 (`4` if `d₂ = 0`, `3` if `d₂ ≠ 0`) and stem 3
(`1` if `d₂ = 0`, `0` if `d₂ ≠ 0`). -/
theorem stem4_and_stem3_surviving_dots
    (d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5) :
    (d2 = 0 → stem4SurvivingDots d2 = 4 ∧ stem3SurvivingDots d2 = 1) ∧
    (d2 ≠ 0 → stem4SurvivingDots d2 = 3 ∧ stem3SurvivingDots d2 = 0) := by
  have hdom : Module.finrank (ZMod 2) (pinPlusRes.ext 0 4) = 1 :=
    (pinPlus_ext_stem_table 0 (by omega)).2.2.2.2.1
  have hcod : Module.finrank (ZMod 2) (pinPlusRes.ext 2 5) = 1 :=
    (pinPlus_ext_stem_table 2 (by omega)).2.2.2.1
  have hrest : ∑ s ∈ ({1, 2, 3, 4} : Finset ℕ),
      Module.finrank (ZMod 2) (pinPlusRes.ext s (s + 4)) = 3 := by
    have h1 := (pinPlus_ext_stem_table 1 (by omega)).2.2.2.2.1
    have h2 := (pinPlus_ext_stem_table 2 (by omega)).2.2.2.2.1
    have h3 := (pinPlus_ext_stem_table 3 (by omega)).2.2.2.2.1
    have h4 := (pinPlus_ext_stem_table 4 (by omega)).2.2.2.2.1
    simp [h1, h2, h3, h4]
  have hrk := LinearMap.finrank_range_add_finrank_ker d2
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range d2)
  rw [hdom] at hrk; rw [hcod] at hq
  refine ⟨fun h0 => ?_, fun hne => ?_⟩
  · subst h0
    rw [LinearMap.range_zero, finrank_bot, add_zero] at hq
    rw [stem4SurvivingDots, stem3SurvivingDots, LinearMap.ker_zero, LinearMap.range_zero,
      finrank_top, hdom, hrest, hq]
    exact ⟨rfl, rfl⟩
  · have hr_ne : Module.finrank (ZMod 2) (LinearMap.range d2) ≠ 0 := by
      intro hrz
      have hsub := subsingleton_of_finrank_zero hrz
      apply hne; refine LinearMap.ext fun x => ?_
      exact congrArg Subtype.val
        (hsub.elim (⟨d2 x, LinearMap.mem_range_self d2 x⟩ : LinearMap.range d2) 0)
    rw [stem4SurvivingDots, stem3SurvivingDots, hrest]; omega

/-- Finite `𝔽₂`-filtration cardinality lemma: a descending filtration `⊤ = F_0 ≥ ⋯ ≥ F_k = ⊥`
of a finite abelian group `G` with quotient sizes `|F_i / F_{i+1}| = 2^{n_i}` gives
`|G| = 2^{∑ n_i}`. -/
theorem nat_card_eq_two_pow_of_filtration {G : Type*} [AddCommGroup G] [Finite G]
    (k : ℕ) (F : Fin (k + 1) → AddSubgroup G)
    (h0 : F 0 = ⊤) (hk : F (Fin.last k) = ⊥)
    (hmono : ∀ i : Fin k, F i.succ ≤ F i.castSucc)
    (n : Fin k → ℕ)
    (hquot : ∀ i : Fin k,
      Nat.card (F i.castSucc ⧸ (F i.succ).addSubgroupOf (F i.castSucc)) = 2 ^ n i) :
    Nat.card G = 2 ^ (∑ i : Fin k, n i) := by
  have hrev : ∀ d : ℕ, (hd : d ≤ k) →
      Nat.card (F ⟨k - d, by omega⟩) =
        2 ^ (∑ i : Fin k, if k - d ≤ i.1 then n i else 0) := by
    intro d hd; induction d with
    | zero =>
      have hlast : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
      rw [hlast, hk, Nat.card_eq_one_iff_unique.mpr ⟨⟨fun x y => Subtype.ext
        ((AddSubgroup.mem_bot.mp x.2).trans (AddSubgroup.mem_bot.mp y.2).symm)⟩,
        ⟨⟨0, AddSubgroup.zero_mem _⟩⟩⟩]
      rw [Finset.sum_eq_zero fun i _ => if_neg (by omega), pow_zero]
    | succ d ih =>
      let idx : Fin k := ⟨k - (d + 1), by omega⟩
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((F idx.succ).addSubgroupOf (F idx.castSucc))
      have heq_sub : Nat.card ((F idx.succ).addSubgroupOf (F idx.castSucc)) =
          Nat.card (F idx.succ) :=
        Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun y => ⟨⟨y.1, hmono idx y.2⟩, y.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      have hsucc : idx.succ = ⟨k - d, by omega⟩ := Fin.ext (by simp [idx]; omega)
      change Nat.card (F idx.castSucc) = _
      rw [hlag, hquot idx, heq_sub, hsucc, ih (by omega), ← pow_add]
      congr 1
      have hsplit : n idx + ∑ i : Fin k, (if k - d ≤ i.1 then n i else 0) =
          ∑ i : Fin k, if k - (d + 1) ≤ i.1 then n i else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), if_neg (by simp [idx]; omega),
          zero_add]
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), if_pos (by simp [idx])]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ k - (d + 1) := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        by_cases hle : k - d ≤ i.1
        · rw [if_pos (by omega), if_pos hle]
        · rw [if_neg (by omega), if_neg hle]
      exact hsplit
  have htop := hrev k le_rfl
  have hcard_top : Nat.card (F 0) = Nat.card G := by
    rw [h0]
    exact Nat.card_congr ⟨fun x => x.1, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← hcard_top]
  simpa [show (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 from Fin.ext (by simp)] using htop

/-! ### Part 3: `ℝℙ⁴` `η`-Invariant Lower Bound & Forced `d₂ = 0` / Cyclic `ℤ₁₆` Pinch -/

/-- Exact `ℤ₁₆` lower bound from the first-principles `ℝℙ⁴` Dirac `η`-invariant
(`η_{Pin⁺}(ℝℙ⁴) = 1/8`, Dai–Freed phase order `16`). -/
theorem rp4_pinPlus_order_16_of_character {G : Type*} [AddCommGroup G] [Finite G]
    (gRP4 : G) (φ : Multiplicative G →* ℂˣ)
    (hφ : (φ (Multiplicative.ofAdd gRP4) : ℂ) = rp4PinPlusDaiFreedPhase 1) :
    (∀ N : ℤ, (φ (Multiplicative.ofAdd (N • gRP4)) : ℂ) = rp4PinPlusDaiFreedPhase N) ∧
    16 ∣ addOrderOf gRP4 ∧ 16 ≤ addOrderOf gRP4 ∧ 16 ≤ Nat.card G := by
  have hpow : ∀ N : ℤ, (φ (Multiplicative.ofAdd (N • gRP4)) : ℂ) = rp4PinPlusDaiFreedPhase N := by
    intro N
    have hmul : φ (Multiplicative.ofAdd (N • gRP4)) = (φ (Multiplicative.ofAdd gRP4)) ^ N := by
      rw [ofAdd_zsmul, map_zpow]
    rw [hmul, Units.val_zpow_eq_zpow_val, hφ, rp4PinPlusDaiFreedPhase, rp4PinPlusDaiFreedPhase,
      ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  have hord_pos : 0 < addOrderOf gRP4 := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite gRP4)
  have h16_dvd_int : (16 : ℤ) ∣ (addOrderOf gRP4 : ℤ) := by
    rw [← rp4_pinPlus_z16_anomaly_iff, ← hpow (addOrderOf gRP4 : ℤ)]
    rw [natCast_zsmul, addOrderOf_nsmul_eq_zero, ofAdd_zero, map_one, Units.val_one]
  have h16_dvd : 16 ∣ addOrderOf gRP4 := Int.ofNat_dvd.mp h16_dvd_int
  have h16_le_ord : 16 ≤ addOrderOf gRP4 := Nat.le_of_dvd hord_pos h16_dvd
  have h16_le_card : 16 ≤ Nat.card G :=
    le_trans h16_le_ord (Nat.le_of_dvd Nat.card_pos (addOrderOf_dvd_natCard gRP4))
  exact ⟨hpow, h16_dvd, h16_le_ord, h16_le_card⟩

/-- **Forced Differential Vanishing (`d₂ = 0`) & Cyclic `ℤ₁₆` Completeness Pinch:**
Combining the `𝒜(1)`-Adams filtration upper bound `|G| ≤ 2^(stem4SurvivingDots d2)` with the
first-principles `ℝℙ⁴` Dirac `η`-invariant (`η_{Pin⁺}(ℝℙ⁴) = 1/8`, Dai–Freed order `16`)
simultaneously forces `d₂ = 0`, survival of stem 3 (`Ω₃^{Pin⁺} ≅ ℤ₂`), `|G| = 16`,
`addOrderOf gRP4 = 16`, and `G ≃+ ZMod 16` sending `gRP4 ↦ 1`. -/
theorem pinPlus_stem4_cyclic_z16_and_d2_vanishing {G : Type*} [AddCommGroup G] [Finite G]
    (gRP4 : G) (φ : Multiplicative G →* ℂˣ)
    (hφ : (φ (Multiplicative.ofAdd gRP4) : ℂ) = rp4PinPlusDaiFreedPhase 1)
    (d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5)
    (h_upper : Nat.card G ≤ 2 ^ stem4SurvivingDots d2) :
    stem4SurvivingDots d2 = 4 ∧ d2 = 0 ∧ stem3SurvivingDots d2 = 1 ∧
    Nat.card G = 16 ∧ addOrderOf gRP4 = 16 ∧
    Nonempty (G ≃+ ZMod 16) ∧ ∃ e : G ≃+ ZMod 16, e gRP4 = 1 := by
  obtain ⟨_, _, h16_le_ord, h16_le_card⟩ := rp4_pinPlus_order_16_of_character gRP4 φ hφ
  obtain ⟨hzero, hnonzero⟩ := stem4_and_stem3_surviving_dots d2
  have hd2 : d2 = 0 := by
    by_contra hne
    have h3 := (hnonzero hne).1
    rw [h3] at h_upper; norm_num at h_upper; omega
  obtain ⟨hdots4, hdots3⟩ := hzero hd2
  have hcard16 : Nat.card G = 16 := by rw [hdots4] at h_upper; norm_num at h_upper; omega
  have hord16 : addOrderOf gRP4 = 16 := by
    have hle : addOrderOf gRP4 ≤ 16 :=
      Nat.le_of_dvd (by norm_num) (hcard16 ▸ addOrderOf_dvd_natCard gRP4)
    omega
  let zhom : ℤ →+ G := ⟨⟨fun n : ℤ => n • gRP4, zero_zsmul gRP4⟩, fun a b => add_zsmul gRP4 a b⟩
  have hzhom16 : zhom (16 : ℤ) = 0 := by
    change (16 : ℤ) • gRP4 = 0
    rw [show (16 : ℤ) = (addOrderOf gRP4 : ℤ) by omega, natCast_zsmul, addOrderOf_nsmul_eq_zero]
  let f : ZMod 16 →+ G := ZMod.lift 16 ⟨zhom, hzhom16⟩
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hfx : f x = (x.val : ℤ) • gRP4 := by
      have h1 := ZMod.lift_coe 16 ⟨zhom, hzhom16⟩ (x.val : ℤ)
      simpa [f, zhom] using h1
    rw [hfx, natCast_zsmul] at hx
    have hdvd : addOrderOf gRP4 ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hx
    rw [hord16] at hdvd
    exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x))
  have hf_bij : Function.Bijective f := by
    have hfin := @Fintype.bijective_iff_injective_and_card (ZMod 16) G _ (Fintype.ofFinite G) f
    rw [hfin]
    exact ⟨hf_inj, by rw [ZMod.card, ← @Nat.card_eq_fintype_card G (Fintype.ofFinite G), hcard16]⟩
  let e : G ≃+ ZMod 16 := (AddEquiv.ofBijective f hf_bij).symm
  have he1 : e gRP4 = 1 := by
    apply hf_inj
    rw [AddEquiv.ofBijective_apply_symm_apply]
    have h1 := ZMod.lift_coe 16 ⟨zhom, hzhom16⟩ (1 : ℤ)
    simpa [f, zhom] using h1.symm
  exact ⟨hdots4, hd2, hdots3, hcard16, hord16, ⟨e⟩, ⟨e, he1⟩⟩

/-! ### Part 4: Master Theorem & Sanity Checks -/

/-- **Master Theorem (`adams_ext_pin_plus_master`):**
Unifies `pinPlusMod`, the exact minimal free `𝒜(1)`-resolution `pinPlusRes`, exact
`Ext^{s, t}_{𝒜(1)}(M_{Pin⁺}, 𝔽₂)` stem counts `(1, 0, 1, 1, 4, 0, 0)` (`d = 0..6`), bidegree
sparsity of all `d_r` (`r ≥ 2`) except `d₂ : E₂^{0, 4} → E₂^{2, 5}`, and the simultaneous
`ℝℙ⁴` Dirac `η`-invariant pinch forcing `d₂ = 0`, `|G| = 16`, and `G ≃+ ZMod 16`. -/
theorem adams_ext_pin_plus_master :
    (pinPlusMod.actSq1 0 (pinPlusGen 0) = pinPlusGen 1 ∧
      pinPlusMod.actSq2 0 (pinPlusGen 0) = pinPlusGen 2 ∧
      pinPlusMod.actSq1 2 (pinPlusGen 2) = pinPlusGen 3 ∧
      pinPlusMod.actSq2 3 (pinPlusGen 3) = pinPlusGen 5) ∧
    (∀ s < 5, IsMinimalDiff (pinPlusRes.d s)) ∧
    (pinPlusStemDots 0 = 1 ∧ pinPlusStemDots 1 = 0 ∧ pinPlusStemDots 2 = 1 ∧
      pinPlusStemDots 3 = 1 ∧ pinPlusStemDots 4 = 4 ∧ pinPlusStemDots 5 = 0 ∧
      pinPlusStemDots 6 = 0) ∧
    (∀ r s d, 2 ≤ r → d ≤ 6 → s + r < 5 → ¬ (r = 2 ∧ s = 0 ∧ d = 4) →
      ∀ f : pinPlusRes.ext s (s + d) →ₗ[ZMod 2] pinPlusRes.ext (s + r) (s + d + r - 1),
        f = 0) ∧
    (etaPinPlusRP4 = 1 / 8 ∧ ∀ N : ℤ, rp4PinPlusDaiFreedPhase N = 1 ↔ (16 : ℤ) ∣ N) ∧
    (∀ (G : Type) [AddCommGroup G] [Finite G] (gRP4 : G) (φ : Multiplicative G →* ℂˣ),
      (φ (Multiplicative.ofAdd gRP4) : ℂ) = rp4PinPlusDaiFreedPhase 1 →
      ∀ d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5,
        Nat.card G ≤ 2 ^ stem4SurvivingDots d2 →
        stem4SurvivingDots d2 = 4 ∧ d2 = 0 ∧ stem3SurvivingDots d2 = 1 ∧
          Nat.card G = 16 ∧ Nonempty (G ≃+ ZMod 16)) := by
  refine ⟨⟨pinPlusMod_low_actions.1.1, pinPlusMod_low_actions.1.2,
      pinPlusMod_low_actions.2.2.1.1, pinPlusMod_low_actions.2.2.2.1.2⟩,
    pinPlusRes.minimal, pinPlus_stem_dots_values,
    fun r s d hr hd hsr hne => (pinPlus_adams_diff_sparsity r s d hr hd hsr hne).2,
    ⟨etaPinPlusRP4_eq, rp4_pinPlus_z16_anomaly_iff⟩,
    fun G _ _ gRP4 φ hφ d2 hup => ?_⟩
  obtain ⟨h1, h2, h3, h4, _, h5, _⟩ := pinPlus_stem4_cyclic_z16_and_d2_vanishing gRP4 φ hφ d2 hup
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Sanity check 1 (hypothesis realization): `G = ZMod 16`, `gRP4 = 1`, `d₂ = 0`, and the
Dai–Freed `ℝℙ⁴` phase character satisfy all hypotheses of `pinPlus_stem4_cyclic_z16_and_d2_vanishing`. -/
theorem sanity_zmod16_realizes_pinch :
    ∃ (φ : Multiplicative (ZMod 16) →* ℂˣ),
      (φ (Multiplicative.ofAdd (1 : ZMod 16)) : ℂ) = rp4PinPlusDaiFreedPhase 1 ∧
      Nat.card (ZMod 16) ≤ 2 ^ stem4SurvivingDots 0 := by
  let u1 : ℂˣ := Units.mk0 (rp4PinPlusDaiFreedPhase 1) (Complex.exp_ne_zero _)
  have hu16 : u1 ^ (16 : ℤ) = 1 := by
    apply Units.ext; rw [Units.val_zpow_eq_zpow_val, Units.val_one]
    change (rp4PinPlusDaiFreedPhase 1) ^ (16 : ℤ) = 1
    rw [rp4PinPlusDaiFreedPhase, ← Complex.exp_int_mul,
      show (16 : ℤ) * (2 * Real.pi * Complex.I * ((1 : ℤ) * (etaPinPlusRP4 / 2))) =
        2 * Real.pi * Complex.I * ((16 : ℤ) * (etaPinPlusRP4 / 2)) by push_cast; ring]
    exact (rp4_pinPlus_z16_anomaly_iff 16).mpr (dvd_refl 16)
  let zhom : ℤ →+ Additive ℂˣ :=
    ⟨⟨fun n : ℤ => Additive.ofMul (u1 ^ n), by simp⟩, fun a b => by simp [zpow_add]⟩
  have hzhom16 : zhom (16 : ℤ) = 0 := by change Additive.ofMul (u1 ^ (16 : ℤ)) = 0; rw [hu16]; rfl
  let addHom : ZMod 16 →+ Additive ℂˣ := ZMod.lift 16 ⟨zhom, hzhom16⟩
  let φ : Multiplicative (ZMod 16) →* ℂˣ :=
    ⟨⟨fun x => Additive.toMul (addHom (Multiplicative.toAdd x)),
      by change Additive.toMul (addHom 0) = 1; rw [map_zero]; rfl⟩,
     fun x y => by
       change Additive.toMul (addHom (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
       rw [map_add]; rfl⟩
  refine ⟨φ, ?_, ?_⟩
  · have h1 := ZMod.lift_coe 16 ⟨zhom, hzhom16⟩ (1 : ℤ)
    have h1' : addHom (1 : ZMod 16) = Additive.ofMul u1 := by simpa [addHom, zhom] using h1
    change ((Additive.toMul (addHom (1 : ZMod 16)) : ℂˣ) : ℂ) = rp4PinPlusDaiFreedPhase 1
    rw [h1']; rfl
  · rw [Nat.card_zmod, ((stem4_and_stem3_surviving_dots 0).1 rfl).1]; norm_num

/-- Sanity check 2 (nonzero `d₂` witness): there exists a nonzero linear map
`d₂ : E₂^{0, 4} →ₗ E₂^{2, 5}`, and for it `stem4SurvivingDots d₂ = 3` (`2³ = 8 < 16`)
and `stem3SurvivingDots d₂ = 0`. -/
theorem sanity_nonzero_d2_drops_stem4_to_8 :
    ∃ d2 : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5,
      d2 ≠ 0 ∧ stem4SurvivingDots d2 = 3 ∧ 2 ^ stem4SurvivingDots d2 = 8 ∧
      stem3SurvivingDots d2 = 0 := by
  have h04 : Module.finrank (ZMod 2) (pinPlusRes.ext 0 4) = 1 :=
    (pinPlus_ext_stem_table 0 (by omega)).2.2.2.2.1
  have h25 : Module.finrank (ZMod 2) (pinPlusRes.ext 2 5) = 1 :=
    (pinPlus_ext_stem_table 2 (by omega)).2.2.2.1
  let e : pinPlusRes.ext 0 4 ≃ₗ[ZMod 2] pinPlusRes.ext 2 5 :=
    LinearEquiv.ofFinrankEq _ _ (h04.trans h25.symm)
  have hne : e.toLinearMap ≠ 0 := by
    intro h0
    have : Subsingleton (pinPlusRes.ext 0 4) :=
      ⟨fun x y => e.injective (by
        have hx := congrArg (fun f : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5 => f x) h0
        have hy := congrArg (fun f : pinPlusRes.ext 0 4 →ₗ[ZMod 2] pinPlusRes.ext 2 5 => f y) h0
        exact hx.trans hy.symm)⟩
    have hz : Module.finrank (ZMod 2) (pinPlusRes.ext 0 4) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨hs4, hs3⟩ := (stem4_and_stem3_surviving_dots e.toLinearMap).2 hne
  exact ⟨e.toLinearMap, hne, hs4, by rw [hs4]; norm_num, hs3⟩

end EverythingIsALie.Topology.AdamsExtPinPlus
