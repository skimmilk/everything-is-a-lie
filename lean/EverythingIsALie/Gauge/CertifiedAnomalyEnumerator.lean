/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Provably Complete Certified Chiral-Anomaly Enumerators

Executable, kernel-verified anomaly enumerators with soundness, completeness, and `Nodup` for all
charge bounds `B : ℕ`, plus exact unbounded classifications:
1. **1-Gen SM (`SU(3)_c × SU(2)_L × U(1)_Y`)** — minimal (`Fin 5 → ℤ`, `O(B²)`) and with `ν_R`
   (`Fin 6 → ℤ`, `O(B³)`), forcing SM hypercharge without `ν_R` and the `α·Y_SM + β·(B - L)`
   Yukawa-compatible plane with `ν_R`, plus certified `B = 5, 6` and `B = 3` summaries.
2. **Pure Single-`U(1)` (`∑ q_i = 0`, `∑ q_i³ = 0`)**: `O(B^{n-1})` enumerator, exact `n = 1..4`
   classifications, sharp chirality threshold at `n = 5` (`![1, 5, -7, -8, 9]`), and the AGTS
   cubic merger (anomaly-free for all `n`, complete for chiral `n = 5` via `√5 ∉ ℚ`).
-/

namespace EverythingIsALie.Gauge.CertifiedAnomalyEnumerator

/-! ### 1. Symmetric Integer Charge Boxes & Certified Box Enumeration -/

/-- A single integer charge `x` lies in `[-B, B]`. -/
abbrev inBox (B : ℕ) (x : ℤ) : Prop := -(B : ℤ) ≤ x ∧ x ≤ (B : ℤ)
/-- Every charge in `q : Fin n → ℤ` lies in `[-B, B]`. -/
def InChargeBox {n : ℕ} (B : ℕ) (q : Fin n → ℤ) : Prop := ∀ i : Fin n, inBox B (q i)
/-- Computable increasing enumeration of `[-B, B] ∩ ℤ`. -/
def intBox (B : ℕ) : List ℤ := (List.range (2 * B + 1)).map (fun k : ℕ => (k : ℤ) - (B : ℤ))

theorem mem_intBox_iff (B : ℕ) (x : ℤ) : x ∈ intBox B ↔ inBox B x := by
  simp only [intBox, List.mem_map, List.mem_range, inBox]
  exact ⟨fun ⟨k, hk, h⟩ => by omega, fun ⟨h1, h2⟩ => ⟨(x + B).toNat, by omega, by omega⟩⟩
theorem intBox_nodup (B : ℕ) : (intBox B).Nodup :=
  (List.nodup_range (n := 2 * B + 1)).map fun (a b : ℕ) h => by omega
/-- Computable lexicographic enumeration of `[-B, B]^m`. -/
def enumerateBox : (m B : ℕ) → List (Fin m → ℤ)
  | 0, _ => [Fin.elim0]
  | m + 1, B => (intBox B).flatMap fun a => (enumerateBox m B).map (fun r : Fin m → ℤ => Fin.cons a r)

theorem mem_enumerateBox_iff (m B : ℕ) (p : Fin m → ℤ) :
    p ∈ enumerateBox m B ↔ InChargeBox B p := by
  induction m with
  | zero =>
    simp only [enumerateBox, List.mem_singleton, InChargeBox]
    exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ m ih =>
    simp only [enumerateBox, List.mem_flatMap, List.mem_map, mem_intBox_iff, ih]
    exact ⟨fun ⟨a, ha, r, hr, h⟩ i => h ▸ Fin.cases ha hr i,
      fun hp => ⟨p 0, hp 0, fun j => p j.succ, fun j => hp j.succ, Fin.cons_self_tail p⟩⟩

theorem enumerateBox_nodup (m B : ℕ) : (enumerateBox m B).Nodup := by
  induction m with
  | zero => simp [enumerateBox]
  | succ m ih =>
    rw [enumerateBox, List.nodup_flatMap]
    refine ⟨fun a _ => ?_, (intBox_nodup B).imp fun {a b} hab => List.disjoint_left.mpr fun _ h₁ h₂ => ?_⟩
    · refine ih.map ?_; intro r₁ r₂ h; ext j; simpa using congrFun h j.succ
    · rcases List.mem_map.mp h₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp h₂ with ⟨_, _, hEq⟩
      exact hab (by simpa using (congrFun hEq 0).symm)

private theorem mem_filterMap_ite {α β : Type*} {l : List α} {P : α → Prop}
    [DecidablePred P] {f : α → β} {b : β} :
    b ∈ l.filterMap (fun a => if P a then some (f a) else none) ↔ ∃ a ∈ l, P a ∧ f a = b := by
  simp only [List.mem_filterMap]
  refine ⟨fun ⟨a, ha, h⟩ => ?_, fun ⟨a, ha, hp, h⟩ => ⟨a, ha, by rw [if_pos hp, h]⟩⟩
  split_ifs at h with hp; exact ⟨a, ha, hp, Option.some.inj h⟩

private theorem nodup_filterMap_ite {α β : Type*} {l : List α} {P : α → Prop}
    [DecidablePred P] {f : α → β} (hl : l.Nodup) (hf : Function.Injective f) :
    (l.filterMap fun a => if P a then some (f a) else none).Nodup := by
  refine hl.filterMap fun a₁ a₂ b h₁ h₂ => ?_
  split_ifs at h₁ h₂ <;> simp only [Option.mem_def, Option.some.injEq, reduceCtorEq] at h₁ h₂
  exact hf (h₁.trans h₂.symm)

/-! ### 2. Certified Enumerator 1A — Minimal 1-Generation SM Hypercharges (`Fin 5 → ℤ`) -/

/-- Perturbative anomaly cancellation for 1 generation of minimal SM Weyl fermions
`(Q, u^c, d^c, L, e^c)` under `SU(3)_c × SU(2)_L × U(1)_Y`. -/
def IsSMAnomalyFree (y : Fin 5 → ℤ) : Prop :=
  2 * y 0 + y 1 + y 2 = 0 ∧ 3 * y 0 + y 3 = 0 ∧
  6 * y 0 + 3 * y 1 + 3 * y 2 + 2 * y 3 + y 4 = 0 ∧
  6 * y 0 ^ 3 + 3 * y 1 ^ 3 + 3 * y 2 ^ 3 + 2 * y 3 ^ 3 + y 4 ^ 3 = 0

/-- Canonical `6 Y_SM` and `u^c ↔ d^c` swapped hypercharge vectors on `(Q, u^c, d^c, L, e^c)`. -/
def smHypercharge : Fin 5 → ℤ := ![1, -4, 2, -3, 6]
def smHyperchargeSwapped : Fin 5 → ℤ := ![1, 2, -4, -3, 6]
private def smLift (p : Fin 2 → ℤ) : Fin 5 → ℤ := ![p 0, p 1, -2 * p 0 - p 1, -3 * p 0, 6 * p 0]
/-- Computable `O(B²)` certified enumerator of all anomaly-free minimal SM hypercharges in `[-B, B]^5`. -/
def enumerateSMHypercharges (B : ℕ) : List (Fin 5 → ℤ) :=
  (enumerateBox 2 B).filterMap fun p =>
    if inBox B (-2 * p 0 - p 1) ∧ inBox B (-3 * p 0) ∧ inBox B (6 * p 0) ∧
       6 * p 0 ^ 3 + 3 * p 1 ^ 3 + 3 * (-2 * p 0 - p 1) ^ 3 +
         2 * (-3 * p 0) ^ 3 + (6 * p 0) ^ 3 = 0 then some (smLift p) else none

theorem mem_enumerateSMHypercharges_iff (B : ℕ) (y : Fin 5 → ℤ) :
    y ∈ enumerateSMHypercharges B ↔ InChargeBox B y ∧ IsSMAnomalyFree y := by
  rw [enumerateSMHypercharges, mem_filterMap_ite]; simp only [mem_enumerateBox_iff]
  constructor
  · rintro ⟨p, hp, ⟨hd, hL, he, hcub⟩, rfl⟩
    have h0 := hp 0; have h1 := hp 1
    exact ⟨fun i => by fin_cases i <;> simp [smLift, inBox] at h0 h1 hd hL he ⊢ <;> omega,
      by simp [smLift], by simp [smLift], by simp [smLift]; ring, by simpa [smLift] using hcub⟩
  · rintro ⟨hBox, hCol, hWeak, hGrav, hCub⟩
    refine ⟨![y 0, y 1], fun i => by fin_cases i; exact hBox 0; exact hBox 1, ?_,
      by ext i; fin_cases i <;> simp [smLift] <;> omega⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show -2 * y 0 - y 1 = y 2 by omega,
      show -3 * y 0 = y 3 by omega, show 6 * y 0 = y 4 by omega]
    exact ⟨hBox 2, hBox 3, hBox 4, hCub⟩

theorem enumerateSMHypercharges_nodup (B : ℕ) : (enumerateSMHypercharges B).Nodup :=
  nodup_filterMap_ite (enumerateBox_nodup 2 B) fun _ _ h => by
    ext i; fin_cases i <;> [simpa [smLift] using congrFun h 0; simpa [smLift] using congrFun h 1]

/-- **Exact Unbounded Minimal SM Classification:** every integer solution is vector-like (`q_Q = 0`)
or a multiple of `smHypercharge` (up to `u^c ↔ d^c`). -/
theorem isSMAnomalyFree_iff (y : Fin 5 → ℤ) :
    IsSMAnomalyFree y ↔ (∃ k : ℤ, y = ![0, k, -k, 0, 0]) ∨
      (∃ k : ℤ, y = k • smHypercharge) ∨ (∃ k : ℤ, y = k • smHyperchargeSwapped) := by
  constructor
  · rintro ⟨hCol, hWeak, hGrav, hCub⟩
    have hfac : -18 * y 0 * (y 1 + 4 * y 0) * (y 1 - 2 * y 0) = 0 := by
      rw [show y 2 = -2 * y 0 - y 1 by omega, show y 3 = -3 * y 0 by omega,
        show y 4 = 6 * y 0 by omega] at hCub; linarith
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl ⟨y 1, by ext i; fin_cases i <;> simp <;> omega⟩
      · exact Or.inr (Or.inl ⟨y 0, by ext i; fin_cases i <;> simp [smHypercharge] <;> omega⟩)
    · exact Or.inr (Or.inr ⟨y 0, by ext i; fin_cases i <;> simp [smHyperchargeSwapped] <;> omega⟩)
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [smHypercharge, smHyperchargeSwapped] <;> ring

/-- For any chiral assignment (`q_Q ≠ 0`), anomaly cancellation forces `smHypercharge` up to `u ↔ d`. -/
theorem isSMAnomalyFree_chiral_iff (y : Fin 5 → ℤ) (hQ : y 0 ≠ 0) :
    IsSMAnomalyFree y ↔ (∃ k : ℤ, k ≠ 0 ∧ y = k • smHypercharge) ∨
      (∃ k : ℤ, k ≠ 0 ∧ y = k • smHyperchargeSwapped) := by
  rw [isSMAnomalyFree_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact absurd rfl hQ
    · exact Or.inl ⟨k, fun hk => hQ (by simp [hk, smHypercharge]), rfl⟩
    · exact Or.inr ⟨k, fun hk => hQ (by simp [hk, smHyperchargeSwapped]), rfl⟩
  · rcases h with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩; exact Or.inr (Or.inl ⟨k, rfl⟩); exact Or.inr (Or.inr ⟨k, rfl⟩)
private def toTuple5 (y : Fin 5 → ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ := (y 0, y 1, y 2, y 3, y 4)
private theorem toTuple5_injective : Function.Injective toTuple5 := fun _ _ h => by
  simp only [toTuple5, Prod.mk.injEq] at h; ext i; fin_cases i <;> simp [h]
/-- Certified `B = 5` and `B = 6` enumerations: 11 vector-like solutions in `[-5, 5]^5`,
and 17 solutions in `[-6, 6]^5` whose chiral subset is `{±smHypercharge, ±smHyperchargeSwapped}`. -/
theorem enumerateSMHypercharges_five_summary :
    (enumerateSMHypercharges 5).length = 11 ∧
    ((enumerateSMHypercharges 5).filter fun y => decide (y 0 ≠ 0)) = [] :=
  ⟨by decide, List.map_eq_nil_iff.mp (by decide :
    (((enumerateSMHypercharges 5).filter fun y => decide (y 0 ≠ 0)).map toTuple5) = [])⟩
theorem enumerateSMHypercharges_six_summary :
    (enumerateSMHypercharges 6).length = 17 ∧
    ((enumerateSMHypercharges 6).filter fun y => decide (y 0 ≠ 0)) =
      [-smHyperchargeSwapped, -smHypercharge, smHypercharge, smHyperchargeSwapped] :=
  ⟨by decide, List.map_injective_iff.mpr toTuple5_injective (by decide)⟩

/-! ### 3. Certified Enumerator 1B — 1-Gen SM + `ν_R` (`Fin 6 → ℤ`) & Extra `U(1)` Plane -/

/-- Perturbative anomaly cancellation for 1 generation of SM + `ν_R^c` `(Q, u^c, d^c, L, e^c, ν^c)`. -/
def IsSMWithNuRAnomalyFree (y : Fin 6 → ℤ) : Prop :=
  2 * y 0 + y 1 + y 2 = 0 ∧ 3 * y 0 + y 3 = 0 ∧
  6 * y 0 + 3 * y 1 + 3 * y 2 + 2 * y 3 + y 4 + y 5 = 0 ∧
  6 * y 0 ^ 3 + 3 * y 1 ^ 3 + 3 * y 2 ^ 3 + 2 * y 3 ^ 3 + y 4 ^ 3 + y 5 ^ 3 = 0

/-- Single-Higgs Yukawa compatibility on `(Q, u^c, d^c, L, e^c, ν^c)`. -/
def IsSMWithNuRYukawa (y : Fin 6 → ℤ) : Prop :=
  y 0 + y 1 = -(y 0 + y 2) ∧ y 3 + y 4 = -(y 3 + y 5) ∧ y 0 + y 2 = y 3 + y 4
/-- `6 Y_SM`, `3(B - L)`, `2 T_{3R}`, and `u^c ↔ d^c` swapped `2 T_{3R}` on `Fin 6 → ℤ`. -/
def smHypercharge6 : Fin 6 → ℤ := ![1, -4, 2, -3, 6, 0]
def bMinusL6 : Fin 6 → ℤ := ![1, -1, -1, -3, 3, 3]
def t3R6 : Fin 6 → ℤ := ![0, -1, 1, 0, 1, -1]
def t3R6Swapped : Fin 6 → ℤ := ![0, 1, -1, 0, 1, -1]
private def smNuRLift (p : Fin 3 → ℤ) : Fin 6 → ℤ :=
  ![p 0, p 1, -2 * p 0 - p 1, -3 * p 0, p 2, 6 * p 0 - p 2]
/-- Computable `O(B³)` certified enumerator of all anomaly-free SM + `ν_R` charges in `[-B, B]^6`. -/
def enumerateSMWithNuR (B : ℕ) : List (Fin 6 → ℤ) :=
  (enumerateBox 3 B).filterMap fun p =>
    if inBox B (-2 * p 0 - p 1) ∧ inBox B (-3 * p 0) ∧ inBox B (6 * p 0 - p 2) ∧
       6 * p 0 ^ 3 + 3 * p 1 ^ 3 + 3 * (-2 * p 0 - p 1) ^ 3 +
         2 * (-3 * p 0) ^ 3 + p 2 ^ 3 + (6 * p 0 - p 2) ^ 3 = 0 then some (smNuRLift p) else none

theorem mem_enumerateSMWithNuR_iff (B : ℕ) (y : Fin 6 → ℤ) :
    y ∈ enumerateSMWithNuR B ↔ InChargeBox B y ∧ IsSMWithNuRAnomalyFree y := by
  rw [enumerateSMWithNuR, mem_filterMap_ite]; simp only [mem_enumerateBox_iff]
  constructor
  · rintro ⟨p, hp, ⟨hd, hL, hn, hcub⟩, rfl⟩
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
    exact ⟨fun i => by fin_cases i <;> simp [smNuRLift, inBox] at h0 h1 h2 hd hL hn ⊢ <;> omega,
      by simp [smNuRLift], by simp [smNuRLift], by simp [smNuRLift]; ring, by simpa [smNuRLift] using hcub⟩
  · rintro ⟨hBox, hCol, hWeak, hGrav, hCub⟩
    refine ⟨![y 0, y 1, y 4], fun i => by fin_cases i; exact hBox 0; exact hBox 1; exact hBox 4, ?_,
      by ext i; fin_cases i <;> simp [smNuRLift] <;> omega⟩
    have hv : (![y 0, y 1, y 4] : Fin 3 → ℤ) 0 = y 0 ∧ (![y 0, y 1, y 4] : Fin 3 → ℤ) 1 = y 1 ∧
        (![y 0, y 1, y 4] : Fin 3 → ℤ) 2 = y 4 := ⟨rfl, rfl, rfl⟩
    rw [hv.1, hv.2.1, hv.2.2, show -2 * y 0 - y 1 = y 2 by omega, show -3 * y 0 = y 3 by omega,
      show 6 * y 0 - y 4 = y 5 by omega]
    exact ⟨hBox 2, hBox 3, hBox 5, hCub⟩

theorem enumerateSMWithNuR_nodup (B : ℕ) : (enumerateSMWithNuR B).Nodup :=
  nodup_filterMap_ite (enumerateBox_nodup 3 B) fun _ _ h => by
    ext i; fin_cases i <;>
      [simpa [smNuRLift] using congrFun h 0; simpa [smNuRLift] using congrFun h 1;
       simpa [smNuRLift] using congrFun h 4]

/-- **Exact Unbounded SM + `ν_R` Classification:** the cubic factors as
`18 q_Q (q_e + q_u - 2 q_Q) (q_e - q_u - 4 q_Q) = 0`, yielding the vector-like branch and
the two `(B - L, T_{3R})` planes (related by `u^c ↔ d^c`). -/
theorem isSMWithNuRAnomalyFree_iff (y : Fin 6 → ℤ) :
    IsSMWithNuRAnomalyFree y ↔ (∃ k m : ℤ, y = ![0, k, -k, 0, m, -m]) ∨
      (∃ a b : ℤ, y = a • bMinusL6 + b • t3R6) ∨ (∃ a b : ℤ, y = a • bMinusL6 + b • t3R6Swapped) := by
  constructor
  · rintro ⟨hCol, hWeak, hGrav, hCub⟩
    have hfac : 18 * y 0 * (y 4 + y 1 - 2 * y 0) * (y 4 - y 1 - 4 * y 0) = 0 := by
      rw [show y 2 = -2 * y 0 - y 1 by omega, show y 3 = -3 * y 0 by omega,
        show y 5 = 6 * y 0 - y 4 by omega] at hCub; linarith
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl ⟨y 1, y 4, by ext i; fin_cases i <;> simp <;> omega⟩
      · exact Or.inr (Or.inl ⟨y 0, -(y 0 + y 1), by ext i; fin_cases i <;> simp [bMinusL6, t3R6] <;> omega⟩)
    · exact Or.inr (Or.inr ⟨y 0, y 0 + y 1, by ext i; fin_cases i <;> simp [bMinusL6, t3R6Swapped] <;> omega⟩)
  · rintro (⟨k, m, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩) <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [bMinusL6, t3R6, t3R6Swapped] <;> ring

/-- **Exact Extra-`U(1)` Classification with Yukawa Compatibility:** single-Higgs Yukawa
compatibility selects the exact 2-parameter `ℤ`-lattice `a • (B - L) + b • T_{3R}`. -/
theorem isSMWithNuRAnomalyFree_yukawa_iff (y : Fin 6 → ℤ) :
    (IsSMWithNuRAnomalyFree y ∧ IsSMWithNuRYukawa y) ↔ ∃ a b : ℤ, y = a • bMinusL6 + b • t3R6 := by
  refine ⟨fun ⟨⟨hCol, hWeak, hGrav, _⟩, ⟨_, _, hYuk⟩⟩ =>
      ⟨y 0, -(y 0 + y 1), by ext i; fin_cases i <;> simp [bMinusL6, t3R6] <;> omega⟩, ?_⟩
  rintro ⟨a, b, rfl⟩
  refine ⟨(isSMWithNuRAnomalyFree_iff _).mpr (Or.inr (Or.inl ⟨a, b, rfl⟩)), ?_, ?_, ?_⟩ <;>
    simp [bMinusL6, t3R6]

/-- Every Yukawa-compatible anomaly-free SM + `ν_R` `U(1)` charge lies in the exact 2-parameter
`α · Y_SM + β · (B - L)` plane (`3 • y = α • smHypercharge6 + β • bMinusL6`). -/
theorem isSMWithNuRAnomalyFree_yukawa_span_sm_bMinusL (y : Fin 6 → ℤ)
    (hAF : IsSMWithNuRAnomalyFree y) (hYuk : IsSMWithNuRYukawa y) :
    ∃ α β : ℤ, 3 • y = α • smHypercharge6 + β • bMinusL6 := by
  rcases (isSMWithNuRAnomalyFree_yukawa_iff y).mp ⟨hAF, hYuk⟩ with ⟨a, b, rfl⟩
  exact ⟨b, 3 * a - b, by ext i; fin_cases i <;> simp [smHypercharge6, bMinusL6, t3R6] <;> ring⟩

/-- Certified `B = 3` SM + `ν_R` enumeration: 51 solutions in `[-3, 3]^6`, with `bMinusL6` and `t3R6`. -/
theorem enumerateSMWithNuR_three_summary :
    (enumerateSMWithNuR 3).length = 51 ∧
    bMinusL6 ∈ enumerateSMWithNuR 3 ∧ t3R6 ∈ enumerateSMWithNuR 3 := by
  refine ⟨by decide, ?_, ?_⟩ <;> rw [mem_enumerateSMWithNuR_iff]
  · exact ⟨fun i => by fin_cases i <;> decide, (isSMWithNuRAnomalyFree_iff _).mpr
      (Or.inr (Or.inl ⟨1, 0, by ext i; fin_cases i <;> rfl⟩))⟩
  · exact ⟨fun i => by fin_cases i <;> decide, (isSMWithNuRAnomalyFree_iff _).mpr
      (Or.inr (Or.inl ⟨0, 1, by ext i; fin_cases i <;> rfl⟩))⟩

/-! ### 4. Certified Enumerator 2 — Pure Single-`U(1)` Anomaly-Free Spectra (`Fin n → ℤ`) -/

/-- Pure single-`U(1)` gauge–gravitational anomaly cancellation: `∑ q_i = 0` and `∑ q_i³ = 0`. -/
def IsU1AnomalyFree {n : ℕ} (q : Fin n → ℤ) : Prop :=
  (∑ i : Fin n, q i) = 0 ∧ (∑ i : Fin n, q i ^ 3) = 0
/-- A `U(1)` spectrum is *chiral* iff it is nonempty with no neutral fermion or opposite pair. -/
def IsChiralU1 {n : ℕ} (q : Fin n → ℤ) : Prop := 0 < n ∧ ∀ i j : Fin n, q i + q j ≠ 0

theorem isChiralU1_iff {n : ℕ} (q : Fin n → ℤ) :
    IsChiralU1 q ↔ 0 < n ∧ (∀ i, q i ≠ 0) ∧ (∀ i j, i ≠ j → q i + q j ≠ 0) :=
  ⟨fun ⟨hn, h⟩ => ⟨hn, fun i hi => h i i (by omega), fun i j _ => h i j⟩,
   fun ⟨hn, h0, hne⟩ => ⟨hn, fun i j => if hij : i = j then by subst hij; have := h0 i; omega
     else hne i j hij⟩⟩

/-- Computable `O(B^{n-1})` certified enumerator of anomaly-free `n`-fermion `U(1)` spectra in `[-B, B]^n`. -/
def enumerateU1Spectra : (n B : ℕ) → List (Fin n → ℤ)
  | 0, _ => [Fin.elim0]
  | m + 1, B => (enumerateBox m B).filterMap fun r =>
      if inBox B (-(∑ i : Fin m, r i)) ∧ (-(∑ i : Fin m, r i)) ^ 3 + ∑ i : Fin m, r i ^ 3 = 0 then
        some (Fin.cons (-(∑ i : Fin m, r i)) r) else none

theorem mem_enumerateU1Spectra_iff (n B : ℕ) (q : Fin n → ℤ) :
    q ∈ enumerateU1Spectra n B ↔ InChargeBox B q ∧ IsU1AnomalyFree q := by
  cases n with
  | zero =>
    simp only [enumerateU1Spectra, List.mem_singleton, InChargeBox, IsU1AnomalyFree,
      Finset.univ_eq_empty, Finset.sum_empty, and_self, and_true]
    exact ⟨fun _ i => i.elim0, fun _ => Subsingleton.elim _ _⟩
  | succ m =>
    rw [enumerateU1Spectra, mem_filterMap_ite]; simp only [mem_enumerateBox_iff]
    constructor
    · rintro ⟨r, hr, ⟨h0, hcub⟩, rfl⟩
      exact ⟨fun i => Fin.cases h0 hr i,
        by rw [Fin.sum_univ_succ]; simp, by rw [Fin.sum_univ_succ]; simpa using hcub⟩
    · rintro ⟨hBox, hLin, hCub⟩
      have hq0 : -(∑ j : Fin m, q j.succ) = q 0 := by rw [Fin.sum_univ_succ] at hLin; omega
      refine ⟨fun j => q j.succ, fun j => hBox j.succ, ?_, by rw [hq0]; exact Fin.cons_self_tail q⟩
      rw [hq0]; exact ⟨hBox 0, by rwa [Fin.sum_univ_succ] at hCub⟩

theorem enumerateU1Spectra_nodup (n B : ℕ) : (enumerateU1Spectra n B).Nodup := by
  cases n with
  | zero => simp [enumerateU1Spectra]
  | succ m =>
    refine nodup_filterMap_ite (enumerateBox_nodup m B) fun _ _ h => ?_
    ext j; simpa using congrFun h j.succ

theorem isU1AnomalyFree_fin1_iff (q : Fin 1 → ℤ) : IsU1AnomalyFree q ↔ q 0 = 0 := by
  simp only [IsU1AnomalyFree, Fin.sum_univ_one]; exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
theorem isU1AnomalyFree_fin2_iff (q : Fin 2 → ℤ) : IsU1AnomalyFree q ↔ q 0 + q 1 = 0 := by
  simp only [IsU1AnomalyFree, Fin.sum_univ_two]
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [show q 1 = -q 0 by omega]; ring⟩⟩
/-- `n = 3`: `a + b + c = 0` forces `a³ + b³ + c³ = 3 a b c` (vector-like pair + neutral). -/
theorem isU1AnomalyFree_fin3_iff (q : Fin 3 → ℤ) :
    IsU1AnomalyFree q ↔
      (q 0 + q 1 = 0 ∧ q 2 = 0) ∨ (q 0 + q 2 = 0 ∧ q 1 = 0) ∨ (q 1 + q 2 = 0 ∧ q 0 = 0) := by
  simp only [IsU1AnomalyFree, Fin.sum_univ_three]
  constructor
  · rintro ⟨hLin, hCub⟩
    have hprod : 3 * q 0 * q 1 * q 2 = 0 := by rw [show q 2 = -(q 0 + q 1) by omega] at hCub ⊢; linarith
    rcases mul_eq_zero.mp hprod with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨h, h0⟩ | ⟨h, h0⟩ | ⟨h, h0⟩)
    · exact ⟨by omega, by rw [show q 1 = -q 0 by omega, h0]; ring⟩
    · exact ⟨by omega, by rw [show q 2 = -q 0 by omega, h0]; ring⟩
    · exact ⟨by omega, by rw [show q 2 = -q 1 by omega, h0]; ring⟩
/-- `n = 4`: `a + b + c + d = 0` forces `a³ + b³ + c³ + d³ = 3(a+b)(a+c)(a+d)` (two vector-like pairs). -/
theorem isU1AnomalyFree_fin4_iff (q : Fin 4 → ℤ) :
    IsU1AnomalyFree q ↔ (q 0 + q 1 = 0 ∧ q 2 + q 3 = 0) ∨
      (q 0 + q 2 = 0 ∧ q 1 + q 3 = 0) ∨ (q 0 + q 3 = 0 ∧ q 1 + q 2 = 0) := by
  simp only [IsU1AnomalyFree, Fin.sum_univ_four]
  constructor
  · rintro ⟨hLin, hCub⟩
    have hprod : 3 * (q 0 + q 1) * (q 0 + q 2) * (q 0 + q 3) = 0 := by
      rw [show q 3 = -(q 0 + q 1 + q 2) by omega] at hCub ⊢; linarith
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨by omega, by rw [show q 1 = -q 0 by omega, show q 3 = -q 2 by omega]; ring⟩
    · exact ⟨by omega, by rw [show q 2 = -q 0 by omega, show q 3 = -q 1 by omega]; ring⟩
    · exact ⟨by omega, by rw [show q 3 = -q 0 by omega, show q 2 = -q 1 by omega]; ring⟩
theorem no_chiral_u1_of_lt_five {n : ℕ} (hn : n < 5) (q : Fin n → ℤ)
    (hAF : IsU1AnomalyFree q) : ¬ IsChiralU1 q := by
  intro ⟨hpos, hch⟩
  match n, hn, hpos, q, hAF, hch with
  | 1, _, _, q, hAF, hch => exact hch 0 0 (by have := (isU1AnomalyFree_fin1_iff q).mp hAF; omega)
  | 2, _, _, q, hAF, hch => exact hch 0 1 ((isU1AnomalyFree_fin2_iff q).mp hAF)
  | 3, _, _, q, hAF, hch =>
    rcases (isU1AnomalyFree_fin3_iff q).mp hAF with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact hch 0 1 h | exact hch 0 2 h | exact hch 1 2 h
  | 4, _, _, q, hAF, hch =>
    rcases (isU1AnomalyFree_fin4_iff q).mp hAF with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      first | exact hch 0 1 h | exact hch 0 2 h | exact hch 0 3 h
/-- Minimal chiral 5-fermion `U(1)` anomaly-free spectrum `![1, 5, -7, -8, 9]`. -/
def chiralU1Five : Fin 5 → ℤ := ![1, 5, -7, -8, 9]
theorem chiralU1Five_anomaly_free_and_chiral :
    IsU1AnomalyFree chiralU1Five ∧ IsChiralU1 chiralU1Five :=
  ⟨⟨by simp [chiralU1Five, Fin.sum_univ_five], by simp [chiralU1Five, Fin.sum_univ_five]⟩,
   by omega, fun i j => by fin_cases i <;> fin_cases j <;> decide⟩
theorem chiralU1Five_mem_enumerateU1Spectra : chiralU1Five ∈ enumerateU1Spectra 5 9 :=
  (mem_enumerateU1Spectra_iff 5 9 _).mpr
    ⟨fun i => by fin_cases i <;> decide, chiralU1Five_anomaly_free_and_chiral.1⟩
/-- **Sharp Chirality Threshold at `n = 5`:** impossible for `n < 5`, achieved at `n = 5`. -/
theorem minimal_chiral_u1_fermion_count :
    (∀ n < 5, ∀ q : Fin n → ℤ, IsU1AnomalyFree q → ¬ IsChiralU1 q) ∧
    (∃ q : Fin 5 → ℤ, IsU1AnomalyFree q ∧ IsChiralU1 q) :=
  ⟨fun _ hn q hAF => no_chiral_u1_of_lt_five hn q hAF, ⟨chiralU1Five, chiralU1Five_anomaly_free_and_chiral⟩⟩
theorem enumerateU1Spectra_three_two_length : (enumerateU1Spectra 3 2).length = 13 := by decide

/-! ### 5. Allanach–Gripaios–Tooby-Smith (AGTS) Cubic-Merger Parametrization -/

/-- Asymmetric cubic pairing `∑ i, x_i * y_i²` and AGTS cubic merger on `Fin n → ℤ`. -/
def cubicPair {n : ℕ} (x y : Fin n → ℤ) : ℤ := ∑ i : Fin n, x i * y i ^ 2
def agtsMerge {n : ℕ} (x y : Fin n → ℤ) : Fin n → ℤ := cubicPair x y • x - cubicPair y x • y

/-- **Universal AGTS Anomaly Cancellation:** for all `n` and any anomaly-free `x, y`,
`agtsMerge x y` is automatically anomaly-free. -/
theorem agtsMerge_isU1AnomalyFree {n : ℕ} {x y : Fin n → ℤ}
    (hx : IsU1AnomalyFree x) (hy : IsU1AnomalyFree y) : IsU1AnomalyFree (agtsMerge x y) := by
  set a := cubicPair x y; set b := cubicPair y x
  constructor
  · simp [agtsMerge, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1, hy.1]
  · have hterm : ∀ i : Fin n, (a * x i - b * y i) ^ 3 =
        a ^ 3 * x i ^ 3 - 3 * a ^ 2 * b * (y i * x i ^ 2) +
          3 * a * b ^ 2 * (x i * y i ^ 2) - b ^ 3 * y i ^ 3 := fun i => by ring
    have hcub : ∑ i : Fin n, (a * x i - b * y i) ^ 3 =
        a ^ 3 * (∑ i, x i ^ 3) - 3 * a ^ 2 * b * b + 3 * a * b ^ 2 * a - b ^ 3 * (∑ i, y i ^ 3) := by
      simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have h0 : ∑ i : Fin n, (a * x i - b * y i) ^ 3 = 0 := by rw [hcub, hx.2, hy.2]; ring
    simpa [agtsMerge, a, b] using h0

/-- Explicit AGTS construction of `![1, 5, -7, -8, 9]` from two vector-like 5-fermion vectors. -/
theorem agtsMerge_chiralU1Five :
    let x : Fin 5 → ℤ := ![1, -1, -1, 1, 0]; let y : Fin 5 → ℤ := ![0, 2, -2, -3, 3]
    IsU1AnomalyFree x ∧ IsU1AnomalyFree y ∧ agtsMerge x y = chiralU1Five :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by ext i; fin_cases i <;> decide⟩
private theorem sq_eq_five_mul_sq_zero {u v : ℤ} (h : u ^ 2 = 5 * v ^ 2) : v = 0 := by
  by_contra hv
  have hnat : u.natAbs ^ 2 = 5 * v.natAbs ^ 2 := by zify; simpa [sq_abs] using h
  have hfac := congrArg (fun k => k.factorization 5) hnat
  rw [Nat.factorization_pow, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hv)),
    Nat.factorization_pow] at hfac
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    (by norm_num : Nat.Prime 5).factorization_self] at hfac
  omega

/-- **AGTS Completeness on the 5-Fermion Clebsch Cubic:** every chiral anomaly-free `q : Fin 5 → ℤ`
arises (up to `c ≠ 0`) as `agtsMerge x y` of two explicit vector-like anomaly-free vectors `x, y`. -/
theorem agts_chiral_fin5_complete (q : Fin 5 → ℤ)
    (hAF : IsU1AnomalyFree q) (hCh : IsChiralU1 q) :
    ∃ (x y : Fin 5 → ℤ) (c : ℤ),
      IsU1AnomalyFree x ∧ IsU1AnomalyFree y ∧ c ≠ 0 ∧ agtsMerge x y = c • q := by
  set A := q 0; set B := q 3 + q 4; set C := q 1 + q 3 + q 4; set D := q 4
  let x : Fin 5 → ℤ := ![A, -B, -A, B, 0]; let y : Fin 5 → ℤ := ![0, C, -C, -D, D]
  have hsum : q 0 + q 1 + q 2 + q 3 + q 4 = 0 := by simpa [IsU1AnomalyFree, Fin.sum_univ_five] using hAF.1
  have hxy : x + y = q := by ext i; fin_cases i <;> simp [x, y, A, B, C, D] <;> omega
  have hxAF : IsU1AnomalyFree x := ⟨by simp [x, Fin.sum_univ_five], by simp [x, Fin.sum_univ_five]; ring⟩
  have hyAF : IsU1AnomalyFree y := ⟨by simp [y, Fin.sum_univ_five], by simp [y, Fin.sum_univ_five]; ring⟩
  have hpair : cubicPair x y + cubicPair y x = 0 := by
    have hq3 : ∑ i : Fin 5, (x i + y i) ^ 3 = 0 := by
      have hfn : ∀ i, x i + y i = q i := fun i => congrFun hxy i; simpa only [hfn] using hAF.2
    have hterm : ∀ i : Fin 5, (x i + y i) ^ 3 =
        x i ^ 3 + 3 * (y i * x i ^ 2) + 3 * (x i * y i ^ 2) + y i ^ 3 := fun i => by ring
    have hexp : ∑ i : Fin 5, (x i + y i) ^ 3 =
        (∑ i, x i ^ 3) + 3 * cubicPair y x + 3 * cubicPair x y + (∑ i, y i ^ 3) := by
      simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    rw [hexp, hxAF.2, hyAF.2] at hq3; linarith
  have hmerge : agtsMerge x y = cubicPair x y • q := by
    rw [agtsMerge, show cubicPair y x = -cubicPair x y by omega, neg_smul, sub_neg_eq_add, ← smul_add, hxy]
  refine ⟨x, y, cubicPair x y, hxAF, hyAF, fun hc0 => ?_, hmerge⟩
  have h1 : B * D ^ 2 - (A + B) * C ^ 2 = 0 := by
    have : cubicPair x y = B * D ^ 2 - (A + B) * C ^ 2 := by simp [cubicPair, x, y, Fin.sum_univ_five]; ring
    linarith
  have h2 : (B ^ 2 - A ^ 2) * C - B ^ 2 * D = 0 := by
    have : cubicPair y x = (B ^ 2 - A ^ 2) * C - B ^ 2 * D := by simp [cubicPair, x, y, Fin.sum_univ_five]; ring
    linarith
  have hpoly : C ^ 2 * A * (A + B) * (A ^ 2 - A * B - B ^ 2) = 0 := by
    have hsub : (B ^ 2 * D) ^ 2 - B ^ 3 * (A + B) * C ^ 2 = B ^ 3 * (B * D ^ 2 - (A + B) * C ^ 2) := by ring
    rw [h1, mul_zero, show B ^ 2 * D = (B ^ 2 - A ^ 2) * C by linarith] at hsub; linarith
  rcases mul_eq_zero.mp hpoly with h123 | hquad
  · rcases mul_eq_zero.mp h123 with h12 | hab
    · rcases mul_eq_zero.mp h12 with hc | ha
      · exact hCh.2 0 2 (by have := sq_eq_zero_iff.mp hc; omega)
      · exact hCh.2 0 0 (by omega)
    · rw [hab, zero_mul, sub_zero] at h1
      rcases mul_eq_zero.mp h1 with hb | hd
      · exact hCh.2 3 4 hb
      · exact hCh.2 4 4 (by have := sq_eq_zero_iff.mp hd; omega)
  · exact hCh.2 3 4 (sq_eq_five_mul_sq_zero (u := 2 * A - B) (v := B) (by linarith))

end EverythingIsALie.Gauge.CertifiedAnomalyEnumerator
