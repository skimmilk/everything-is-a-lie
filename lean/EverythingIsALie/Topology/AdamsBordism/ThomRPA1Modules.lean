/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.SteenrodA1Algebra

/-!
# Universal 4-Periodic Thom `𝒜(1)`-Modules, Algebraic Smith Sequences, and Margolis Homology

Formalizes the universal 4-periodic family `thomRPMod (k : ℤ)` modeling
`H*(M(k γ₁ - k ℝ); 𝔽₂)` over `ℝℙ^∞ = Bℤ₂`:

1. **Mod-2 Binomial Coefficients & Adem Identities:** `intChoose1Mod2`, `intChoose2Mod2`,
   4-periodicity, agreement with `Nat.choose`, Adem identities, and the `Q₁`-action formula.
2. **4-Periodic Thom `𝒜(1)`-Modules:** `thomRPMod k`, exact 4-periodicity
   `thomRPMod (k + 4) = thomRPMod k`, and `rpInfPlusMod`, `pinMinusMod`, `spinZ4Mod`, `pinPlusMod`.
3. **Universal Algebraic Smith SES:** `0 → Σ thomRPMod (k + 1) → thomRPMod k → 𝔽₂ → 0`,
   exactness in every degree, the split/non-split dichotomy (`k.emod 4 = 0`), the explicit
   biproduct splitting `H*(ℝℙ^∞_+) ≃ 𝔽₂ ⊕ Σ M_{Pin⁻}`, and the four physical Smith sequences.
4. **Margolis `Q₀` and `Q₁` Homology:** exact dimensions of `H_t(thomRPMod k; Q₀)` and
   `H_t(thomRPMod k; Q₁)` for all `k : ℤ` and `t : ℕ`.
-/

namespace EverythingIsALie.Topology.ThomRPA1Modules

open EverythingIsALie.Topology.SteenrodA1Algebra

/-! ### Part 1: Mod-2 Binomial Coefficients on `ℤ`, 4-Periodicity, and Adem Identities -/

/-- Mod-2 binomial coefficient `C(n, 1) mod 2` for an arbitrary integer `n : ℤ`. -/
def intChoose1Mod2 (n : ℤ) : ZMod 2 := (n : ZMod 2)

/-- Mod-2 binomial coefficient `C(n, 2) mod 2` for an arbitrary integer `n : ℤ`. -/
def intChoose2Mod2 (n : ℤ) : ZMod 2 := if n.emod 4 = 2 ∨ n.emod 4 = 3 then 1 else 0

private lemma emod_eq_mod (n m : ℤ) : n.emod m = n % m := rfl
private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private lemma mod_four_cases (n : ℤ) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

private lemma intChoose1Mod2_eq_mod_four (n : ℤ) :
    intChoose1Mod2 n = ((n % 4 : ℤ) : ZMod 2) := by
  have hdiv : n = 4 * (n / 4) + n % 4 := by omega
  unfold intChoose1Mod2; conv_lhs => rw [hdiv]
  push_cast; have h4 : (4 : ZMod 2) = 0 := by decide
  rw [h4, zero_mul, zero_add]

private lemma c1_of_mod {n r : ℤ} (hr : n % 4 = r) : intChoose1Mod2 n = (r : ZMod 2) := by
  rw [intChoose1Mod2_eq_mod_four, hr]
private lemma c2_of_mod {n r : ℤ} (hr : n % 4 = r) :
    intChoose2Mod2 n = if r = 2 ∨ r = 3 then 1 else 0 := by simp only [intChoose2Mod2, emod_eq_mod, hr]
private lemma c1_shift {n r : ℤ} (hr : n % 4 = r) (c : ℤ) :
    intChoose1Mod2 (n + c) = (((r + c) % 4 : ℤ) : ZMod 2) := by
  rw [intChoose1Mod2_eq_mod_four, show (n + c) % 4 = (r + c) % 4 by omega]
private lemma c2_shift {n r : ℤ} (hr : n % 4 = r) (c : ℤ) :
    intChoose2Mod2 (n + c) = if (r + c) % 4 = 2 ∨ (r + c) % 4 = 3 then 1 else 0 := by
  simp only [intChoose2Mod2, emod_eq_mod, show (n + c) % 4 = (r + c) % 4 by omega]

/-- `C(n, 1) mod 2` is 4-periodic in `n : ℤ`. -/
theorem intChoose1Mod2_add_four (n : ℤ) : intChoose1Mod2 (n + 4) = intChoose1Mod2 n := by
  rw [intChoose1Mod2_eq_mod_four, intChoose1Mod2_eq_mod_four, Int.add_emod_right]

/-- `C(n, 2) mod 2` is 4-periodic in `n : ℤ`. -/
theorem intChoose2Mod2_add_four (n : ℤ) : intChoose2Mod2 (n + 4) = intChoose2Mod2 n := by
  simp only [intChoose2Mod2, emod_eq_mod, Int.add_emod_right]

/-- Agreement of `intChoose1Mod2` with `Nat.choose n 1` on `ℕ`. -/
theorem intChoose1Mod2_nat (n : ℕ) : intChoose1Mod2 (n : ℤ) = (Nat.choose n 1 : ZMod 2) := by
  simp [intChoose1Mod2, Nat.choose_one_right]

/-- Agreement of `intChoose2Mod2` with `Nat.choose n 2` on `ℕ`. -/
theorem intChoose2Mod2_nat (n : ℕ) : intChoose2Mod2 (n : ℤ) = (Nat.choose n 2 : ZMod 2) := by
  have hmod : Nat.choose n 2 % 2 = if n % 4 = 2 ∨ n % 4 = 3 then 1 else 0 := by
    rw [Nat.choose_two_right]; set q := n / 4
    have hq : n = 4 * q + n % 4 := (Nat.div_add_mod n 4).symm
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with h | h | h | h
    · have hm : n * (n - 1) = 2 * (2 * (q * (n - 1))) := by rw [h] at hq; rw [hq]; ring
      rw [h, hm, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]; rfl
    · have hm : n * (n - 1) = 2 * (2 * (n * q)) := by rw [show n - 1 = 4 * q by omega]; ring
      rw [h, hm, Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]; rfl
    · have hm : n * (n - 1) = 2 * (2 * (4 * q * q + 3 * q) + 1) := by
        rw [h] at hq; rw [show n - 1 = 4 * q + 1 by omega, hq]; ring
      rw [h, hm, Nat.mul_div_cancel_left _ (by decide)]; simp
    · have hm : n * (n - 1) = 2 * (2 * (4 * q * q + 5 * q + 1) + 1) := by
        rw [h] at hq; rw [show n - 1 = 4 * q + 2 by omega, hq]; ring
      rw [h, hm, Nat.mul_div_cancel_left _ (by decide)]; simp
  have heq : ((n : ℤ).emod 4 = 2 ∨ (n : ℤ).emod 4 = 3) ↔ (n % 4 = 2 ∨ n % 4 = 3) := by
    have h4 : ((4 : ℕ) : ℤ) = 4 := rfl; rw [emod_eq_mod, ← h4, ← Int.natCast_emod]; omega
  rw [← ZMod.natCast_mod (Nat.choose n 2) 2, hmod]; unfold intChoose2Mod2
  by_cases h : (n : ℤ).emod 4 = 2 ∨ (n : ℤ).emod 4 = 3
  · rw [if_pos h, if_pos (heq.mp h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (heq.mpr h'))]; rfl

/-- Adem identity `Sq¹ Sq¹ = 0` on `ℤ`-indexed binomial coefficients. -/
theorem intChoose_adem_sq1_sq1 (n : ℤ) : intChoose1Mod2 (n + 1) * intChoose1Mod2 n = 0 := by
  rcases mod_four_cases n with h | h | h | h <;> simp only [c1_shift h, c1_of_mod h] <;> decide

/-- Adem identity `Sq² Sq² = Sq¹ Sq² Sq¹` on `ℤ`-indexed binomial coefficients. -/
theorem intChoose_adem_sq2_sq2 (n : ℤ) :
    intChoose2Mod2 (n + 2) * intChoose2Mod2 n =
      intChoose1Mod2 (n + 3) * intChoose2Mod2 (n + 1) * intChoose1Mod2 n := by
  rcases mod_four_cases n with h | h | h | h <;>
    simp only [c1_shift h, c2_shift h, c1_of_mod h, c2_of_mod h] <;> decide

/-- Top relation `Sq¹ Sq² Sq¹ Sq² = Sq² Sq¹ Sq² Sq¹` on `ℤ`-indexed binomial coefficients. -/
theorem intChoose_adem_top (n : ℤ) :
    intChoose1Mod2 (n + 5) * intChoose2Mod2 (n + 3) * intChoose1Mod2 (n + 2) * intChoose2Mod2 n =
    intChoose2Mod2 (n + 4) * intChoose1Mod2 (n + 3) * intChoose2Mod2 (n + 1) * intChoose1Mod2 n := by
  rcases mod_four_cases n with h | h | h | h <;>
    simp only [c1_shift h, c2_shift h, c1_of_mod h, c2_of_mod h] <;> decide

/-- Margolis `Q₁ = Sq¹ Sq² + Sq² Sq¹` acts on degree index `n` by `C(n, 1) mod 2`. -/
theorem intChoose_q1_coeff (n : ℤ) :
    intChoose1Mod2 (n + 2) * intChoose2Mod2 n + intChoose2Mod2 (n + 1) * intChoose1Mod2 n =
      intChoose1Mod2 n := by
  rcases mod_four_cases n with h | h | h | h <;>
    simp only [c1_shift h, c2_shift h, c1_of_mod h, c2_of_mod h] <;> decide

/-! ### Part 2: The Universal 4-Periodic Thom `𝒜(1)`-Module Family `thomRPMod k` -/

/-- The graded `𝒜(1)`-module `H*(M(k γ₁ - k ℝ); 𝔽₂)` with `𝔽₂`-basis `{U · x^t}` in degree
`t : ℕ` and Steenrod action `Sq^i(U · x^t) = C(t + k, i) · U · x^{t + i}` for `i = 1, 2`. -/
def thomRPMod (k : ℤ) : GradedA1Module where
  carrier _ := ZMod 2
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actSq1 t := intChoose1Mod2 ((t : ℤ) + k) • LinearMap.id
  actSq2 t := intChoose2Mod2 ((t : ℤ) + k) • LinearMap.id
  sq1_sq1 t x := by
    change intChoose1Mod2 (((t + 1 : ℕ) : ℤ) + k) * (intChoose1Mod2 ((t : ℤ) + k) * x) = 0
    rw [← mul_assoc, show ((t + 1 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 1 by push_cast; ring,
      intChoose_adem_sq1_sq1, zero_mul]
  sq2_sq2 t x := by
    change intChoose2Mod2 (((t + 2 : ℕ) : ℤ) + k) * (intChoose2Mod2 ((t : ℤ) + k) * x) =
      intChoose1Mod2 (((t + 3 : ℕ) : ℤ) + k) *
        (intChoose2Mod2 (((t + 1 : ℕ) : ℤ) + k) * (intChoose1Mod2 ((t : ℤ) + k) * x))
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
      show ((t + 2 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 2 by push_cast; ring,
      show ((t + 3 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 3 by push_cast; ring,
      show ((t + 1 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 1 by push_cast; ring, intChoose_adem_sq2_sq2]

/-- Canonical degree-`t` basis element `U · x^t` of `thomRPMod k`. -/
def thomGen (k : ℤ) (t : ℕ) : (thomRPMod k).carrier t := (1 : ZMod 2)

/-- `H*(ℝℙ^∞_+; 𝔽₂)`, the `𝒜(1)`-module controlling `Spin` bordism of `Bℤ₂`. -/
abbrev rpInfPlusMod : GradedA1Module := thomRPMod 0
/-- `H*(M(γ₁ - ℝ); 𝔽₂)`, the `𝒜(1)`-module controlling `Pin⁻` bordism. -/
abbrev pinMinusMod : GradedA1Module := thomRPMod 1
/-- `H*(M(2γ₁ - 2ℝ); 𝔽₂)`, the `𝒜(1)`-module controlling `Spin-ℤ₄` bordism. -/
abbrev spinZ4Mod : GradedA1Module := thomRPMod 2
/-- `H*(M(ℝ - γ₁); 𝔽₂)`, the `𝒜(1)`-module controlling `Pin⁺` bordism. -/
abbrev pinPlusMod : GradedA1Module := thomRPMod (-1)

private lemma thomRPMod_castDeg (k : ℤ) {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : (thomRPMod k).carrier t₁) :
    (thomRPMod k).castDeg h x = x := by subst h; rfl

/-- `thomRPMod k` depends only on `k mod 4`. -/
theorem thomRPMod_eq_of_emod_four_eq {k₁ k₂ : ℤ} (h : k₁.emod 4 = k₂.emod 4) :
    thomRPMod k₁ = thomRPMod k₂ := by
  have hm : ∀ t : ℕ, ((t : ℤ) + k₁) % 4 = ((t : ℤ) + k₂) % 4 := by
    intro t; rw [emod_eq_mod, emod_eq_mod] at h; omega
  have hf1 : (fun t : ℕ => intChoose1Mod2 ((t : ℤ) + k₁) • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) =
      (fun t : ℕ => intChoose1Mod2 ((t : ℤ) + k₂) • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) :=
    funext fun t => by rw [intChoose1Mod2_eq_mod_four, intChoose1Mod2_eq_mod_four, hm t]
  have hf2 : (fun t : ℕ => intChoose2Mod2 ((t : ℤ) + k₁) • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) =
      (fun t : ℕ => intChoose2Mod2 ((t : ℤ) + k₂) • (LinearMap.id : ZMod 2 →ₗ[ZMod 2] ZMod 2)) :=
    funext fun t => by simp only [intChoose2Mod2, emod_eq_mod, hm t]
  dsimp only [thomRPMod]; simp only [hf1, hf2]

/-- Exact 4-periodicity of the Thom `𝒜(1)`-module family: `thomRPMod (k + 4) = thomRPMod k`. -/
theorem thomRPMod_add_four (k : ℤ) : thomRPMod (k + 4) = thomRPMod k :=
  thomRPMod_eq_of_emod_four_eq (by rw [emod_eq_mod, emod_eq_mod, Int.add_emod_right])

/-- `Pin⁺` Thom module equals `thomRPMod 3`. -/
theorem pinPlusMod_eq_thomRPMod_three : pinPlusMod = thomRPMod 3 :=
  thomRPMod_eq_of_emod_four_eq (by decide)

/-- Tangential and normal `Spin-ℤ₄` Thom spectra have identical `𝒜(1)`-modules. -/
theorem thomRPMod_neg_two_eq_spinZ4Mod : thomRPMod (-2) = spinZ4Mod :=
  thomRPMod_eq_of_emod_four_eq (by decide)

/-! ### Part 3: Universal Algebraic Smith Short Exact Sequence & Split/Non-Split Dichotomy -/

private lemma suspend1_actSq1_zero (M : GradedA1Module) (f : (suspend 1 M).carrier 0)
    (h : PLift (1 ≤ 0 + 1)) : (suspend 1 M).actSq1 0 f h = 0 := by
  simp only [suspend, dif_neg (by omega : ¬ 1 ≤ 0)]; rfl
private lemma suspend1_actSq2_zero (M : GradedA1Module) (f : (suspend 1 M).carrier 0)
    (h : PLift (1 ≤ 0 + 2)) : (suspend 1 M).actSq2 0 f h = 0 := by
  simp only [suspend, dif_neg (by omega : ¬ 1 ≤ 0)]; rfl
private lemma suspend1_actSq1_succ (M : GradedA1Module) (t : ℕ)
    (f : (suspend 1 M).carrier (t + 1)) (h : PLift (1 ≤ t + 1 + 1)) :
    (suspend 1 M).actSq1 (t + 1) f h = M.castDeg (by omega) (M.actSq1 t (f ⟨Nat.succ_pos t⟩)) := rfl
private lemma suspend1_actSq2_succ (M : GradedA1Module) (t : ℕ)
    (f : (suspend 1 M).carrier (t + 1)) (h : PLift (1 ≤ t + 1 + 2)) :
    (suspend 1 M).actSq2 (t + 1) f h = M.castDeg (by omega) (M.actSq2 t (f ⟨Nat.succ_pos t⟩)) := rfl

/-- Generalized Smith inclusion `Σ thomRPMod k₁ → thomRPMod k₂` whenever `k₁ ≡ k₂ + 1 (mod 4)`. -/
def smithInclOfMod {k₁ k₂ : ℤ} (hk : k₁.emod 4 = (k₂ + 1).emod 4) :
    A1Hom (suspend 1 (thomRPMod k₁)) (thomRPMod k₂) where
  toFun
    | 0 => 0
    | t + 1 => { toFun := fun f => f ⟨Nat.succ_pos t⟩, map_add' := fun _ _ => rfl,
                 map_smul' := fun _ _ => rfl }
  map_sq1 t f := by
    cases t with
    | zero =>
      change (suspend 1 (thomRPMod k₁)).actSq1 0 f ⟨Nat.succ_pos 0⟩ = (thomRPMod k₂).actSq1 0 0
      rw [suspend1_actSq1_zero, map_zero]; rfl
    | succ t' =>
      have hmod : ((t' : ℤ) + k₁) % 4 = (((t' + 1 : ℕ) : ℤ) + k₂) % 4 := by
        rw [emod_eq_mod, emod_eq_mod] at hk; omega
      change (suspend 1 (thomRPMod k₁)).actSq1 (t' + 1) f ⟨Nat.succ_pos (t' + 1)⟩ =
        (thomRPMod k₂).actSq1 (t' + 1) (f ⟨Nat.succ_pos t'⟩)
      rw [suspend1_actSq1_succ, thomRPMod_castDeg]
      change intChoose1Mod2 ((t' : ℤ) + k₁) • f ⟨Nat.succ_pos t'⟩ =
        intChoose1Mod2 (((t' + 1 : ℕ) : ℤ) + k₂) • f ⟨Nat.succ_pos t'⟩
      rw [intChoose1Mod2_eq_mod_four, intChoose1Mod2_eq_mod_four, hmod]
  map_sq2 t f := by
    cases t with
    | zero =>
      change (suspend 1 (thomRPMod k₁)).actSq2 0 f ⟨Nat.succ_pos 1⟩ = (thomRPMod k₂).actSq2 0 0
      rw [suspend1_actSq2_zero, map_zero]; rfl
    | succ t' =>
      have hmod : ((t' : ℤ) + k₁) % 4 = (((t' + 1 : ℕ) : ℤ) + k₂) % 4 := by
        rw [emod_eq_mod, emod_eq_mod] at hk; omega
      change (suspend 1 (thomRPMod k₁)).actSq2 (t' + 1) f ⟨Nat.succ_pos (t' + 2)⟩ =
        (thomRPMod k₂).actSq2 (t' + 1) (f ⟨Nat.succ_pos t'⟩)
      rw [suspend1_actSq2_succ, thomRPMod_castDeg]
      change intChoose2Mod2 ((t' : ℤ) + k₁) • f ⟨Nat.succ_pos t'⟩ =
        intChoose2Mod2 (((t' + 1 : ℕ) : ℤ) + k₂) • f ⟨Nat.succ_pos t'⟩
      simp only [intChoose2Mod2, emod_eq_mod, hmod]

/-- Universal Smith inclusion `Σ M((k + 1) γ₁) → M(k γ₁)`. -/
def smithIncl (k : ℤ) : A1Hom (suspend 1 (thomRPMod (k + 1))) (thomRPMod k) := smithInclOfMod rfl

/-- Smith inclusion `Σ M_{Pin⁺} → M_{Spin-ℤ₄}` for the physical `k = 2` sequence. -/
def smithInclSpinZ4 : A1Hom (suspend 1 pinPlusMod) spinZ4Mod := smithInclOfMod (by decide)

/-- Universal Smith projection `M(k γ₁) → 𝔽₂` onto degree `0` (`0` in degrees `≥ 1`). -/
def smithProj (k : ℤ) : A1Hom (thomRPMod k) trivialA1Module where
  toFun _ := { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 _ _ := funext fun ⟨h⟩ => by omega
  map_sq2 _ _ := funext fun ⟨h⟩ => by omega

/-- `smithIncl k` is injective in every degree `t : ℕ`. -/
theorem smithIncl_injective (k : ℤ) (t : ℕ) : Function.Injective ((smithIncl k).toFun t) := by
  cases t with
  | zero => intro f g _; funext ⟨h⟩; omega
  | succ _ => intro f g hfg; funext ⟨_⟩; exact hfg

/-- `smithProj k` is surjective in every degree `t : ℕ`. -/
theorem smithProj_surjective (k : ℤ) (t : ℕ) : Function.Surjective ((smithProj k).toFun t) := by
  intro y; by_cases h : t = 0
  · exact ⟨y ⟨h⟩, funext fun ⟨_⟩ => rfl⟩
  · exact ⟨0, funext fun ⟨h'⟩ => absurd h' h⟩

/-- Exactness of `0 → Σ thomRPMod (k + 1) → thomRPMod k → 𝔽₂ → 0` in every degree `t : ℕ`. -/
theorem smithSES_exact (k : ℤ) (t : ℕ) :
    Function.Injective ((smithIncl k).toFun t) ∧ Function.Surjective ((smithProj k).toFun t) ∧
    LinearMap.range ((smithIncl k).toFun t) = LinearMap.ker ((smithProj k).toFun t) := by
  refine ⟨smithIncl_injective k t, smithProj_surjective k t, ?_⟩
  cases t with
  | zero =>
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩; rfl
    · intro x hx; have hx0 : x = 0 := congrFun hx ⟨rfl⟩; subst hx0; exact Submodule.zero_mem _
  | succ t' =>
    apply le_antisymm
    · intro x _; exact funext fun ⟨h⟩ => absurd h (Nat.succ_ne_zero t')
    · intro x _; exact ⟨fun _ => x, rfl⟩

/-- Explicit `𝒜(1)`-linear section of `smithProj k` whenever `k.emod 4 = 0`. -/
def smithSectionOfModFour (k : ℤ) (hk : k.emod 4 = 0) : A1Hom trivialA1Module (thomRPMod k) where
  toFun
    | 0 => { toFun := fun f => f ⟨rfl⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    | _ + 1 => 0
  map_sq1 t f := by
    cases t with
    | zero =>
      change (0 : ZMod 2) = intChoose1Mod2 ((0 : ℤ) + k) * f ⟨rfl⟩
      rw [zero_add, intChoose1Mod2_eq_mod_four, show k % 4 = 0 from hk]; simp
    | succ t' => exact (map_zero ((thomRPMod k).actSq1 (t' + 1))).symm
  map_sq2 t f := by
    cases t with
    | zero =>
      change (0 : ZMod 2) = intChoose2Mod2 ((0 : ℤ) + k) * f ⟨rfl⟩
      rw [zero_add, intChoose2Mod2, hk]; simp
    | succ t' => exact (map_zero ((thomRPMod k).actSq2 (t' + 1))).symm

/-- Explicit `𝒜(1)`-linear section `𝔽₂ → H*(ℝℙ^∞_+; 𝔽₂)` of `smithProj 0`. -/
def rpInfSection : A1Hom trivialA1Module rpInfPlusMod := smithSectionOfModFour 0 (by decide)

/-- Explicit `𝒜(1)`-linear retraction `H*(ℝℙ^∞_+; 𝔽₂) → Σ M_{Pin⁻}` of `smithIncl 0`. -/
def rpInfRetract : A1Hom rpInfPlusMod (suspend 1 pinMinusMod) where
  toFun _ := { toFun := fun x _ => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 t x := funext fun h => by
    cases t with
    | zero =>
      let fx : (suspend 1 pinMinusMod).carrier 0 := fun _ => x
      change rpInfPlusMod.actSq1 0 x = (suspend 1 pinMinusMod).actSq1 0 fx h
      rw [suspend1_actSq1_zero]; change (0 : ZMod 2) • x = 0; exact zero_smul _ _
    | succ t' =>
      let fx : (suspend 1 pinMinusMod).carrier (t' + 1) := fun _ => x
      change rpInfPlusMod.actSq1 (t' + 1) x = (suspend 1 pinMinusMod).actSq1 (t' + 1) fx h
      rw [suspend1_actSq1_succ, thomRPMod_castDeg]
      change intChoose1Mod2 (((t' + 1 : ℕ) : ℤ) + 0) • x = intChoose1Mod2 ((t' : ℤ) + 1) • x
      rw [show ((t' + 1 : ℕ) : ℤ) + 0 = (t' : ℤ) + 1 by push_cast; ring]
  map_sq2 t x := funext fun h => by
    cases t with
    | zero =>
      let fx : (suspend 1 pinMinusMod).carrier 0 := fun _ => x
      change rpInfPlusMod.actSq2 0 x = (suspend 1 pinMinusMod).actSq2 0 fx h
      rw [suspend1_actSq2_zero]; change intChoose2Mod2 0 • x = 0
      rw [show intChoose2Mod2 0 = 0 by decide, zero_smul]
    | succ t' =>
      let fx : (suspend 1 pinMinusMod).carrier (t' + 1) := fun _ => x
      change rpInfPlusMod.actSq2 (t' + 1) x = (suspend 1 pinMinusMod).actSq2 (t' + 1) fx h
      rw [suspend1_actSq2_succ, thomRPMod_castDeg]
      change intChoose2Mod2 (((t' + 1 : ℕ) : ℤ) + 0) • x = intChoose2Mod2 ((t' : ℤ) + 1) • x
      rw [show ((t' + 1 : ℕ) : ℤ) + 0 = (t' : ℤ) + 1 by push_cast; ring]

/-- Direct-sum splitting `H*(ℝℙ^∞_+; 𝔽₂) ≃ 𝔽₂ ⊕ Σ M_{Pin⁻}` as `𝒜(1)`-modules
(the algebraic Smith isomorphism `Ω̃_d^{Spin}(Bℤ₂) ≅ Ω_{d-1}^{Pin⁻}`). -/
theorem rpInf_smith_split :
    (smithProj 0).comp rpInfSection = A1Hom.id trivialA1Module ∧
    rpInfRetract.comp (smithIncl 0) = A1Hom.id (suspend 1 pinMinusMod) ∧
    rpInfSection.comp (smithProj 0) + (smithIncl 0).comp rpInfRetract = A1Hom.id rpInfPlusMod ∧
    (smithProj 0).comp (smithIncl 0) = 0 ∧ rpInfRetract.comp rpInfSection = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext t f; funext ⟨h⟩; subst h; rfl
  · ext t f; funext ⟨h⟩; cases t with | zero => omega | succ _ => rfl
  · refine A1Hom.ext (funext fun t => LinearMap.ext fun x => ?_)
    cases t with | zero => exact add_zero x | succ _ => exact zero_add x
  · ext t f; funext ⟨h⟩; subst h; rfl
  · ext t f; funext ⟨h⟩; cases t with | zero => omega | succ _ => rfl

/-- Split vs. non-split dichotomy: the universal Smith short exact sequence
`0 → Σ thomRPMod (k + 1) → thomRPMod k → 𝔽₂ → 0` splits iff `k.emod 4 = 0`. -/
theorem smithSES_split_iff (k : ℤ) :
    (∃ s : A1Hom trivialA1Module (thomRPMod k),
      (smithProj k).comp s = A1Hom.id trivialA1Module) ↔ k.emod 4 = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    let e0 : trivialA1Module.carrier 0 := fun _ => 1
    have h0 : s.toFun 0 e0 = thomGen k 0 :=
      congrFun (congrArg (fun φ : A1Hom trivialA1Module trivialA1Module => φ.toFun 0 e0) hs) ⟨rfl⟩
    have hsq1 : intChoose1Mod2 k = 0 := by
      have h := (s.map_sq1 0 e0).symm
      rw [show trivialA1Module.actSq1 0 e0 = 0 from rfl, map_zero, h0] at h
      change intChoose1Mod2 ((0 : ℤ) + k) * (1 : ZMod 2) = 0 at h; rwa [zero_add, mul_one] at h
    have hsq2 : intChoose2Mod2 k = 0 := by
      have h := (s.map_sq2 0 e0).symm
      rw [show trivialA1Module.actSq2 0 e0 = 0 from rfl, map_zero, h0] at h
      change intChoose2Mod2 ((0 : ℤ) + k) * (1 : ZMod 2) = 0 at h; rwa [zero_add, mul_one] at h
    rw [intChoose1Mod2_eq_mod_four] at hsq1; unfold intChoose2Mod2 at hsq2
    rw [emod_eq_mod] at hsq2 ⊢
    rcases mod_four_cases k with h | h | h | h
    · exact h
    · rw [h] at hsq1; exact absurd hsq1 (by decide)
    · rw [h] at hsq2; exact absurd hsq2 (by decide)
    · rw [h] at hsq1; exact absurd hsq1 (by decide)
  · intro hk; refine ⟨smithSectionOfModFour k hk, ?_⟩; ext t f; funext ⟨h⟩; subst h; rfl

/-- Non-splitting of the `Pin⁻`, `Spin-ℤ₄`, `k = 3`, and `Pin⁺` Smith sequences. -/
theorem smithSES_not_split_physical :
    (¬ ∃ s : A1Hom trivialA1Module pinMinusMod, (smithProj 1).comp s = A1Hom.id trivialA1Module) ∧
    (¬ ∃ s : A1Hom trivialA1Module spinZ4Mod, (smithProj 2).comp s = A1Hom.id trivialA1Module) ∧
    (¬ ∃ s : A1Hom trivialA1Module (thomRPMod 3), (smithProj 3).comp s = A1Hom.id trivialA1Module) ∧
    (¬ ∃ s : A1Hom trivialA1Module pinPlusMod, (smithProj (-1)).comp s = A1Hom.id trivialA1Module) := by
  simp only [smithSES_split_iff]; decide

/-- Exactness of the four physical Smith short exact sequences in every degree `t`:
`k = 0` (`H*(ℝℙ^∞_+)`), `k = 1` (`Pin⁻`), `k = 2` (`Spin-ℤ₄`), and `k = -1` (`Pin⁺`). -/
theorem four_physical_smith_sequences (t : ℕ) :
    (Function.Injective ((smithIncl 0).toFun t) ∧ Function.Surjective ((smithProj 0).toFun t) ∧
      LinearMap.range ((smithIncl 0).toFun t) = LinearMap.ker ((smithProj 0).toFun t)) ∧
    (Function.Injective ((smithIncl 1).toFun t) ∧ Function.Surjective ((smithProj 1).toFun t) ∧
      LinearMap.range ((smithIncl 1).toFun t) = LinearMap.ker ((smithProj 1).toFun t)) ∧
    (Function.Injective (smithInclSpinZ4.toFun t) ∧ Function.Surjective ((smithProj 2).toFun t) ∧
      LinearMap.range (smithInclSpinZ4.toFun t) = LinearMap.ker ((smithProj 2).toFun t)) ∧
    (Function.Injective ((smithIncl (-1)).toFun t) ∧ Function.Surjective ((smithProj (-1)).toFun t) ∧
      LinearMap.range ((smithIncl (-1)).toFun t) = LinearMap.ker ((smithProj (-1)).toFun t)) :=
  ⟨smithSES_exact 0 t, smithSES_exact 1 t, smithSES_exact 2 t, smithSES_exact (-1) t⟩

/-! ### Part 4: Exact Margolis `Q₀` and `Q₁` Homology of `thomRPMod k` -/

/-- On `thomRPMod k`, Margolis `Q₀ = Sq¹` acts in degree `t` by scalar `C(t + k, 1) mod 2`. -/
theorem thomRPMod_margolisQ0_apply (k : ℤ) (t : ℕ) (x : (thomRPMod k).carrier t) :
    margolisQ0 (thomRPMod k) t x = intChoose1Mod2 ((t : ℤ) + k) • x := rfl

/-- On `thomRPMod k`, Margolis `Q₁ = Sq¹ Sq² + Sq² Sq¹` acts in degree `t` by `C(t + k, 1) mod 2`. -/
theorem thomRPMod_margolisQ1_apply (k : ℤ) (t : ℕ) (x : (thomRPMod k).carrier t) :
    margolisQ1 (thomRPMod k) t x = intChoose1Mod2 ((t : ℤ) + k) • x := by
  let x' : ZMod 2 := x
  change intChoose1Mod2 (((t + 2 : ℕ) : ℤ) + k) * (intChoose2Mod2 ((t : ℤ) + k) * x') +
      intChoose2Mod2 (((t + 1 : ℕ) : ℤ) + k) * (intChoose1Mod2 ((t : ℤ) + k) * x') =
    intChoose1Mod2 ((t : ℤ) + k) * x'
  rw [← mul_assoc, ← mul_assoc, ← add_mul,
    show ((t + 2 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 2 by push_cast; ring,
    show ((t + 1 : ℕ) : ℤ) + k = ((t : ℤ) + k) + 1 by push_cast; ring, intChoose_q1_coeff]

private lemma thomRPMod_ker_eq {k : ℤ} {t₁ t₂ : ℕ}
    (f : (thomRPMod k).carrier t₁ →ₗ[ZMod 2] (thomRPMod k).carrier t₂) (c : ZMod 2)
    (hf : ∀ x : (thomRPMod k).carrier t₁, f x = c • x) :
    LinearMap.ker f = if c = 0 then ⊤ else ⊥ := by
  rcases zmod2_cases c with rfl | rfl
  · rw [if_pos rfl, Submodule.eq_top_iff']; intro x; exact (hf x).trans (zero_smul _ _)
  · rw [if_neg one_ne_zero, Submodule.eq_bot_iff]; intro x hx
    have h := (hf x).symm.trans hx; rwa [one_smul] at h

private lemma thomRPMod_range_eq {k : ℤ} {t₁ t₂ : ℕ}
    (f : (thomRPMod k).carrier t₁ →ₗ[ZMod 2] (thomRPMod k).carrier t₂) (c : ZMod 2)
    (hf : ∀ x : (thomRPMod k).carrier t₁, f x = c • x) :
    LinearMap.range f = if c = 0 then ⊥ else ⊤ := by
  rcases zmod2_cases c with rfl | rfl
  · rw [if_pos rfl, Submodule.eq_bot_iff]; rintro _ ⟨x, rfl⟩; exact (hf x).trans (zero_smul _ _)
  · rw [if_neg one_ne_zero, Submodule.eq_top_iff']; intro y; exact ⟨y, (hf y).trans (one_smul _ _)⟩

private lemma quot_subsingleton_of_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {K B : Submodule (ZMod 2) V} (h : K = B) : Subsingleton (K ⧸ B.comap K.subtype) := by
  rw [Submodule.Quotient.subsingleton_iff, h]; ext ⟨x, hx⟩; simp

private lemma thomRPMod_quot_eq_bot_finrank {k : ℤ} {t₁ t₂ : ℕ}
    (f : (thomRPMod k).carrier t₁ →ₗ[ZMod 2] (thomRPMod k).carrier t₂)
    (B : Submodule (ZMod 2) ((thomRPMod k).carrier t₁)) (hB : B = ⊥)
    (c : ZMod 2) (hf : ∀ x : (thomRPMod k).carrier t₁, f x = c • x) :
    Module.finrank (ZMod 2) (LinearMap.ker f ⧸ B.comap (LinearMap.ker f).subtype) =
      if c = 0 then 1 else 0 := by
  subst hB
  have hcomap : (⊥ : Submodule (ZMod 2) ((thomRPMod k).carrier t₁)).comap
      (LinearMap.ker f).subtype = ⊥ := by rw [Submodule.comap_bot, Submodule.ker_subtype]
  rw [hcomap, (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq]
  have hker := thomRPMod_ker_eq f c hf
  rcases zmod2_cases c with rfl | rfl
  · simp only [↓reduceIte] at hker ⊢
    rw [(LinearEquiv.ofEq _ _ hker).finrank_eq, Submodule.topEquiv.finrank_eq]
    exact Module.finrank_self (ZMod 2)
  · simp only [one_ne_zero, ↓reduceIte] at hker ⊢
    rw [(LinearEquiv.ofEq _ _ hker).finrank_eq]; exact Module.finrank_zero_of_subsingleton

private lemma intChoose1Mod2_shift_odd (n s : ℤ) (hs : (s : ZMod 2) = 1) :
    (intChoose1Mod2 (n + s) = 0) ↔ (intChoose1Mod2 n ≠ 0) := by
  unfold intChoose1Mod2; push_cast; rw [hs]
  rcases zmod2_cases (n : ZMod 2) with h | h <;> rw [h] <;> decide

private lemma thomRPMod_acyclic_step {k : ℤ} {t₁ t₂ t₃ : ℕ}
    (f : (thomRPMod k).carrier t₂ →ₗ[ZMod 2] (thomRPMod k).carrier t₃)
    (g : (thomRPMod k).carrier t₁ →ₗ[ZMod 2] (thomRPMod k).carrier t₂)
    (s : ℤ) (hs : (s : ZMod 2) = 1) (ht : (t₂ : ℤ) + k = ((t₁ : ℤ) + k) + s)
    (hf : ∀ x, f x = intChoose1Mod2 ((t₂ : ℤ) + k) • x)
    (hg : ∀ x, g x = intChoose1Mod2 ((t₁ : ℤ) + k) • x) :
    LinearMap.ker f = LinearMap.range g := by
  rw [thomRPMod_ker_eq f _ hf, thomRPMod_range_eq g _ hg, ht]
  have hopp := intChoose1Mod2_shift_odd ((t₁ : ℤ) + k) s hs
  by_cases h : intChoose1Mod2 ((t₁ : ℤ) + k) = 0
  · rw [if_pos h, if_neg (fun h' => (hopp.mp h') h)]
  · rw [if_neg h, if_pos (hopp.mpr h)]

/-- `Q₀`-acyclicity of `thomRPMod k` in all positive degrees `t ≥ 1`. -/
theorem thomRPMod_margolisQ0_acyclic_pos (k : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    LinearMap.ker (margolisQ0 (thomRPMod k) t) = margolisQ0Bdry (thomRPMod k) t := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact thomRPMod_acyclic_step _ _ 1 rfl (by push_cast; ring)
    (thomRPMod_margolisQ0_apply k (t' + 1)) (thomRPMod_margolisQ0_apply k t')

/-- `H_t(thomRPMod k; Q₀)` vanishes in all degrees `t ≥ 1` for every `k : ℤ`. -/
theorem thomRPMod_margolisQ0_subsingleton_pos (k : ℤ) (t : ℕ) (ht : 1 ≤ t) :
    Subsingleton (margolisQ0Homology (thomRPMod k) t) :=
  quot_subsingleton_of_eq (thomRPMod_margolisQ0_acyclic_pos k t ht)

/-- Exact dimension of `H_t(thomRPMod k; Q₀)`: `1` iff `t = 0` and `k` is even, `0` otherwise. -/
theorem thomRPMod_margolisQ0_finrank (k : ℤ) (t : ℕ) :
    Module.finrank (ZMod 2) (margolisQ0Homology (thomRPMod k) t) =
      if t = 0 ∧ intChoose1Mod2 k = 0 then 1 else 0 := by
  cases t with
  | zero => exact (thomRPMod_quot_eq_bot_finrank _ (margolisQ0Bdry (thomRPMod k) 0) rfl _
      (thomRPMod_margolisQ0_apply k 0)).trans (by simp)
  | succ t' =>
    have := thomRPMod_margolisQ0_subsingleton_pos k (t' + 1) (by omega)
    simp [Module.finrank_zero_of_subsingleton]

/-- `Q₁`-acyclicity of `thomRPMod k` in all degrees `t ≥ 3`. -/
theorem thomRPMod_margolisQ1_acyclic_ge_three (k : ℤ) (t : ℕ) (ht : 3 ≤ t) :
    LinearMap.ker (margolisQ1 (thomRPMod k) t) = margolisQ1Bdry (thomRPMod k) t := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
  exact thomRPMod_acyclic_step _ _ 3 (by decide) (by push_cast; ring)
    (thomRPMod_margolisQ1_apply k (t' + 3)) (thomRPMod_margolisQ1_apply k t')

/-- `H_t(thomRPMod k; Q₁)` vanishes in all degrees `t ≥ 3` for every `k : ℤ`. -/
theorem thomRPMod_margolisQ1_subsingleton_ge_three (k : ℤ) (t : ℕ) (ht : 3 ≤ t) :
    Subsingleton (margolisQ1Homology (thomRPMod k) t) :=
  quot_subsingleton_of_eq (thomRPMod_margolisQ1_acyclic_ge_three k t ht)

/-- Exact dimension of `H_t(thomRPMod k; Q₁)`: `1` iff `t < 3` and `t + k` is even, `0` otherwise. -/
theorem thomRPMod_margolisQ1_finrank (k : ℤ) (t : ℕ) :
    Module.finrank (ZMod 2) (margolisQ1Homology (thomRPMod k) t) =
      if t < 3 ∧ intChoose1Mod2 ((t : ℤ) + k) = 0 then 1 else 0 := by
  match t with
  | 0 | 1 | 2 =>
    exact (thomRPMod_quot_eq_bot_finrank _ (margolisQ1Bdry (thomRPMod k) _) rfl _
      (thomRPMod_margolisQ1_apply k _)).trans (by simp)
  | t' + 3 =>
    have := thomRPMod_margolisQ1_subsingleton_ge_three k (t' + 3) (by omega)
    simp [Module.finrank_zero_of_subsingleton]

/-- `Q₀`-homology vanishes identically for every odd `k` (in particular `Pin⁻` and `Pin⁺`). -/
theorem thomRPMod_margolisQ0_subsingleton_of_odd (k : ℤ) (hk : intChoose1Mod2 k ≠ 0) (t : ℕ) :
    Subsingleton (margolisQ0Homology (thomRPMod k) t) := by
  cases t with
  | zero =>
    apply quot_subsingleton_of_eq
    rw [margolisQ0Bdry, thomRPMod_ker_eq _ _ (thomRPMod_margolisQ0_apply k 0),
      Nat.cast_zero, zero_add, if_neg hk]
  | succ t' => exact thomRPMod_margolisQ0_subsingleton_pos k (t' + 1) (by omega)

/-- Exact Margolis `Q₀` and `Q₁` homology of all four physical Thom `𝒜(1)`-modules. -/
theorem physical_thomRPMod_margolis (t : ℕ) :
    (Module.finrank (ZMod 2) (margolisQ0Homology rpInfPlusMod t) = (if t = 0 then 1 else 0) ∧
      Module.finrank (ZMod 2) (margolisQ1Homology rpInfPlusMod t) =
        (if t = 0 ∨ t = 2 then 1 else 0)) ∧
    (Subsingleton (margolisQ0Homology pinMinusMod t) ∧
      Module.finrank (ZMod 2) (margolisQ1Homology pinMinusMod t) = (if t = 1 then 1 else 0)) ∧
    (Module.finrank (ZMod 2) (margolisQ0Homology spinZ4Mod t) = (if t = 0 then 1 else 0) ∧
      Module.finrank (ZMod 2) (margolisQ1Homology spinZ4Mod t) =
        (if t = 0 ∨ t = 2 then 1 else 0)) ∧
    (Subsingleton (margolisQ0Homology pinPlusMod t) ∧
      Module.finrank (ZMod 2) (margolisQ1Homology pinPlusMod t) = (if t = 1 then 1 else 0)) := by
  have h2 : intChoose1Mod2 2 = 0 := by decide
  refine ⟨⟨by rw [thomRPMod_margolisQ0_finrank]; simp [intChoose1Mod2], ?_⟩,
    ⟨thomRPMod_margolisQ0_subsingleton_of_odd 1 (by decide) t, ?_⟩,
    ⟨by rw [thomRPMod_margolisQ0_finrank]; simp [h2], ?_⟩,
    ⟨thomRPMod_margolisQ0_subsingleton_of_odd (-1) (by decide) t, ?_⟩⟩
  · rw [thomRPMod_margolisQ1_finrank]
    match t with | 0 | 1 => simp [intChoose1Mod2] | 2 => simp [intChoose1Mod2]; decide | _ + 3 => simp
  · rw [thomRPMod_margolisQ1_finrank]
    match t with | 0 => simp [intChoose1Mod2] | 1 | 2 => simp [intChoose1Mod2]; decide | _ + 3 => simp
  · rw [thomRPMod_margolisQ1_finrank]
    match t with | 0 => simp [h2] | 1 | 2 => simp [intChoose1Mod2]; decide | _ + 3 => simp
  · rw [thomRPMod_margolisQ1_finrank]
    match t with | 0 | 1 | 2 => simp [intChoose1Mod2] | _ + 3 => simp

/-! ### Part 5: Master Theorem and Sanity Checks -/

/-- Master summary theorem for the universal 4-periodic family `thomRPMod k`, its algebraic
Smith short exact sequences, split/non-split dichotomy, and Margolis `Q₀`/`Q₁` homology. -/
theorem thom_rp_a1_modules_master :
    (∀ k : ℤ, thomRPMod (k + 4) = thomRPMod k) ∧
    pinPlusMod = thomRPMod 3 ∧ thomRPMod (-2) = spinZ4Mod ∧
    (∀ (k : ℤ) (t : ℕ),
      Function.Injective ((smithIncl k).toFun t) ∧ Function.Surjective ((smithProj k).toFun t) ∧
      LinearMap.range ((smithIncl k).toFun t) = LinearMap.ker ((smithProj k).toFun t)) ∧
    (∀ k : ℤ,
      (∃ s : A1Hom trivialA1Module (thomRPMod k),
        (smithProj k).comp s = A1Hom.id trivialA1Module) ↔ k.emod 4 = 0) ∧
    ((smithProj 0).comp rpInfSection = A1Hom.id trivialA1Module ∧
      rpInfRetract.comp (smithIncl 0) = A1Hom.id (suspend 1 pinMinusMod) ∧
      rpInfSection.comp (smithProj 0) + (smithIncl 0).comp rpInfRetract = A1Hom.id rpInfPlusMod) ∧
    (∀ (k : ℤ) (t : ℕ),
      Module.finrank (ZMod 2) (margolisQ0Homology (thomRPMod k) t) =
        (if t = 0 ∧ intChoose1Mod2 k = 0 then 1 else 0) ∧
      Module.finrank (ZMod 2) (margolisQ1Homology (thomRPMod k) t) =
        (if t < 3 ∧ intChoose1Mod2 ((t : ℤ) + k) = 0 then 1 else 0)) ∧
    (∀ t : ℕ, Subsingleton (margolisQ0Homology pinMinusMod t) ∧
      Subsingleton (margolisQ0Homology pinPlusMod t)) :=
  ⟨thomRPMod_add_four, pinPlusMod_eq_thomRPMod_three, thomRPMod_neg_two_eq_spinZ4Mod,
   smithSES_exact, smithSES_split_iff,
   ⟨rpInf_smith_split.1, rpInf_smith_split.2.1, rpInf_smith_split.2.2.1⟩,
   fun k t => ⟨thomRPMod_margolisQ0_finrank k t, thomRPMod_margolisQ1_finrank k t⟩,
   fun t => ⟨(physical_thomRPMod_margolis t).2.1.1, (physical_thomRPMod_margolis t).2.2.2.1⟩⟩

/-- Sanity check: explicit Steenrod actions on the degree-0 Thom class `U` distinguish all
four modules (`Sq¹ U`, `Sq² U`) and witness the split vs. non-split obstructions. -/
theorem sanity_thomRPMod_deg0_actions :
    (rpInfPlusMod.actSq1 0 (thomGen 0 0) = 0 ∧ rpInfPlusMod.actSq2 0 (thomGen 0 0) = 0) ∧
    (pinMinusMod.actSq1 0 (thomGen 1 0) = thomGen 1 1 ∧ pinMinusMod.actSq2 0 (thomGen 1 0) = 0) ∧
    (spinZ4Mod.actSq1 0 (thomGen 2 0) = 0 ∧ spinZ4Mod.actSq2 0 (thomGen 2 0) = thomGen 2 2) ∧
    (pinPlusMod.actSq1 0 (thomGen (-1) 0) = thomGen (-1) 1 ∧
      pinPlusMod.actSq2 0 (thomGen (-1) 0) = thomGen (-1) 2) :=
  ⟨⟨by change intChoose1Mod2 ((0 : ℤ) + 0) * (1 : ZMod 2) = 0; decide,
    by change intChoose2Mod2 ((0 : ℤ) + 0) * (1 : ZMod 2) = 0; decide⟩,
   ⟨by change intChoose1Mod2 ((0 : ℤ) + 1) * (1 : ZMod 2) = 1; decide,
    by change intChoose2Mod2 ((0 : ℤ) + 1) * (1 : ZMod 2) = 0; decide⟩,
   ⟨by change intChoose1Mod2 ((0 : ℤ) + 2) * (1 : ZMod 2) = 0; decide,
    by change intChoose2Mod2 ((0 : ℤ) + 2) * (1 : ZMod 2) = 1; decide⟩,
   ⟨by change intChoose1Mod2 ((0 : ℤ) + (-1)) * (1 : ZMod 2) = 1; decide,
    by change intChoose2Mod2 ((0 : ℤ) + (-1)) * (1 : ZMod 2) = 1; decide⟩⟩

/-- Sanity check: `intChoose1Mod2` and `intChoose2Mod2` match explicit binomial values on
both non-negative and negative integers. -/
theorem sanity_intChoose_values :
    intChoose2Mod2 0 = 0 ∧ intChoose2Mod2 1 = 0 ∧ intChoose2Mod2 2 = 1 ∧ intChoose2Mod2 3 = 1 ∧
    intChoose2Mod2 (-1) = 1 ∧ intChoose2Mod2 (-2) = 1 ∧
    intChoose1Mod2 (-1) = 1 ∧ intChoose1Mod2 (-2) = 0 := by decide

end EverythingIsALie.Topology.ThomRPA1Modules
