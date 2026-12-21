/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Tactic
import EverythingIsALie.TQFT.MTC.SpinNLevelOneWZW
import EverythingIsALie.TQFT.MTC.KitaevSixteenfoldWay
import EverythingIsALie.TQFT.MTC.KitaevSixteenfoldStacking
import EverythingIsALie.CompactLie.E8.WeylGroup

/-!
# Kitaev 16-Fold Way Realization (`Spin(N)_1 ≃ ℳ_{N mod 16}`), `Spin(8)_1` `S₃` Triality, & `(E₈)_1`

Connects the root-system `Spin(N)_1` (`N ≥ 3`) Kac–Moody WZW / Chern–Simons MTCs from
`SpinNLevelOneWZW.lean` to Kitaev's 16-fold way (`KitaevSixteenfoldWay.lean`) and the concrete
`E₈` root system (`CompactE8WeylGroup.lean`):

1. **Exact All-`N ≥ 3` Realization of Kitaev's 16-Fold Way (`spinN_level1_equiv_kitaev16`):**
   Constructs `spinNLevel1Equiv N : SpinNLevel1Primary N ≃ KitaevObj (N : ZMod 16)` preserving
   topological spins `θ_a = exp(2πi h_a)`, quantum dimensions `d_a`, fusion rules `N_{ab}^c`,
   modular `S`- and `T`-matrices, and chiral central charge phase `exp(2πi N / 16)`.
2. **Exact All-`N ≥ 3` Bosonic Gapped-Boundary Classification (`spinN_level1_lagrangian_iff`):**
   `Spin(N)_1` admits a bosonic Lagrangian boundary iff `16 ∣ N`; first nontrivial case `Spin(16)_1`
   (`c_- = 8`, `h_s = h_c = 1`) has exactly two distinct boundaries `1 ⊕ s` and `1 ⊕ c`.
3. **Exact `Spin(8)_1` `S₃` Triality Braided Modular Autoequivalences (`spin8_level1_s3_triality`):**
   Constructs the exact group isomorphism `Equiv.Perm (Fin 3) ≃* spin8TrialityGroup` (order 6)
   of all braided modular autoequivalences of the 3-fermion `Spin(8)_1` theory.
4. **Exact `(E₈)_1` Invertible Bosonic Phase & `Spin(16)_1` Condensation (`e8_level1_invertible_phase`):**
   From `CompactE8.e8Cartan`, `e8Gram`, `e8Roots` (`dim = 248`), and highest root `θ_{E₈} = e8Omega7`
   (dual Kac labels `(2, 3, 4, 6, 5, 4, 3, 2)`, all `≥ 2`, `h∨ = 30`), proves `λ = 0` is the unique
   level-1 primary, `c((E₈)_1) = 8`, trivial `1 × 1` `(S, T)`, and exact spinor condensation of
   `Spin(16)_1` onto `(E₈)_1`.
-/

namespace EverythingIsALie.TQFT.SpinNLevelOne
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Topology

open scoped Matrix BigOperators
open EverythingIsALie.TQFT.SixteenfoldWay EverythingIsALie.Lie EverythingIsALie.CompactLie.E8

/-! ### 1. Exact All-`N ≥ 3` Realization of Kitaev's 16-Fold Way (`Spin(N)_1 ≃ ℳ_{N mod 16}`) -/

lemma isEven16_natCast (N : ℕ) : isEven16 (N : ZMod 16) = decide (N % 2 = 0) := by
  unfold isEven16; rw [ZMod.val_natCast]; congr 1; exact propext (by omega)

lemma isMod4Zero_natCast (N : ℕ) (he : N % 2 = 0) :
    isMod4Zero (N : ZMod 16) = decide ((N / 2) % 2 = 0) := by
  unfold isMod4Zero; rw [ZMod.val_natCast]; congr 1; exact propext (by omega)

lemma exp_two_pi_I_div_16_eq_zeta16Pow (N : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / 16) = zeta16Pow (N : ZMod 16) := by
  unfold zeta16Pow; rw [ZMod.val_natCast, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨((N / 16 : ℕ) : ℤ), ?_⟩
  have hN : ((N % 16 : ℕ) : ℂ) + 16 * ((N / 16 : ℕ) : ℂ) = (N : ℂ) := by
    exact_mod_cast Nat.mod_add_div N 16
  simp only [Int.cast_natCast]; linear_combination -(2 * Real.pi * Complex.I / 16) * hN

def dPrimaryToEvenAnyon : DPrimary ≃ EvenAnyon where
  toFun | .vac => .one | .vec => .psi | .spinorS => .v1 | .spinorC => .v2
  invFun | .one => .vac | .psi => .vec | .v1 => .spinorS | .v2 => .spinorC
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

def bPrimaryToOddAnyon : BPrimary ≃ OddAnyon where
  toFun | .vac => .one | .vec => .psi | .spinor => .sigma
  invFun | .one => .vac | .psi => .vec | .sigma => .spinor
  left_inv x := by cases x <;> rfl
  right_inv y := by cases y <;> rfl

def spinNParityEquiv : (p : Bool) → SpinNParityPrimary p ≃ KitaevParityObj p
  | true => dPrimaryToEvenAnyon | false => bPrimaryToOddAnyon

/-- Explicit bijection `Spin(N)_1 ≃ ℳ_{N mod 16}` on simple objects for every `N : ℕ`. -/
def spinNLevel1Equiv (N : ℕ) : SpinNLevel1Primary N ≃ KitaevObj (N : ZMod 16) :=
  (spinNParityEquiv (decide (N % 2 = 0))).trans (Equiv.cast (congrArg KitaevParityObj (isEven16_natCast N).symm))

private lemma kitaev16TAux_apply (q : Bool) (ν : ZMod 16) (x y : KitaevParityObj q) :
    kitaev16TAux q ν x y = if x = y then kitaev16TwistAux q ν x else 0 := by
  cases q <;> simp [kitaev16TAux, evenT, oddT, kitaev16TwistAux, Matrix.diagonal_apply]

private lemma spinN_equiv_data_aux (N : ℕ) (hN : 3 ≤ N) :
    let p := decide (N % 2 = 0)
    let e := spinNParityEquiv p
    (∀ a, spinNTwistAux p N hN a = kitaev16TwistAux p (N : ZMod 16) (e a)) ∧
    (∀ a, spinNDimAux p a = kitaev16DimAux p (e a)) ∧
    (∀ a b c, spinNFusionAux p N a b c = kitaev16NAux p (N : ZMod 16) (e a) (e b) (e c)) ∧
    (∀ a, e (spinNDualAux p N a) = kitaev16DualAux p (N : ZMod 16) (e a)) ∧
    (∀ a b, spinNSAux p N hN a b = kitaev16SAux p (N : ZMod 16) (e a) (e b)) ∧
    (e (spinNVacAux p) = kitaev16OneAux p) := by
  have hunif := spinN_level1_unified N hN
  have hzeta := exp_two_pi_I_div_16_eq_zeta16Pow N
  refine spinN_parity_cases (P := fun p M => (hM : 3 ≤ M) →
    (spinNTwistAux p M hM (spinNVacAux p) = 1 ∧ spinNTwistAux p M hM (spinNVecAux p) = -1 ∧
     ∀ a : SpinNParityPrimary p, a ≠ spinNVacAux p → a ≠ spinNVecAux p →
       spinNTwistAux p M hM a = zeta16Pow (M : ZMod 16)) →
    let e := spinNParityEquiv p
    (∀ a, spinNTwistAux p M hM a = kitaev16TwistAux p (M : ZMod 16) (e a)) ∧
    (∀ a, spinNDimAux p a = kitaev16DimAux p (e a)) ∧
    (∀ a b c, spinNFusionAux p M a b c = kitaev16NAux p (M : ZMod 16) (e a) (e b) (e c)) ∧
    (∀ a, e (spinNDualAux p M a) = kitaev16DualAux p (M : ZMod 16) (e a)) ∧
    (∀ a b, spinNSAux p M hM a b = kitaev16SAux p (M : ZMod 16) (e a) (e b)) ∧
    (e (spinNVacAux p) = kitaev16OneAux p))
    N (fun he hM ⟨ht0, htv, hts⟩ => ?_) (fun _ hM ⟨ht0, htv, hts⟩ => ?_) hN
    ⟨hunif.2.2.1, hunif.2.2.2.2.1, fun a h1 h2 => (hunif.2.2.2.2.2.1 a h1 h2).2.trans hzeta⟩
  · have hm4 := isMod4Zero_natCast N he
    have htw : ∀ a : DPrimary, spinNTwistAux true N hM a = evenTwist (N : ZMod 16) (dPrimaryToEvenAnyon a) := fun a => by
      cases a with
      | vac => exact ht0 | vec => exact htv
      | spinorS => exact hts .spinorS (by decide) (by decide)
      | spinorC => exact hts .spinorC (by decide) (by decide)
    have hfus : ∀ a b c : DPrimary,
        spinNFusionAux true N a b c = evenN (N : ZMod 16) (dPrimaryToEvenAnyon a) (dPrimaryToEvenAnyon b) (dPrimaryToEvenAnyon c) := by
      intro a b c; simp only [spinNFusionAux, evenN, hm4]
      cases decide ((N / 2) % 2 = 0) <;> cases a <;> cases b <;> cases c <;> decide
    have hdual : ∀ a : DPrimary,
        dPrimaryToEvenAnyon (spinNDualAux true N a) = evenDual (isMod4Zero (N : ZMod 16)) (dPrimaryToEvenAnyon a) := by
      intro a; dsimp only [spinNDualAux]; rw [hm4]; cases decide ((N / 2) % 2 = 0) <;> cases a <;> rfl
    refine ⟨htw, fun a => by cases a <;> rfl, hfus, hdual, fun a b => ?_, rfl⟩
    change (1 / 2 : ℂ) * ∑ c : DPrimary, _ = (1 / 2 : ℂ) * ∑ c : EvenAnyon, _
    congr 1; rw [← Equiv.sum_comp dPrimaryToEvenAnyon.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : dPrimaryToEvenAnyon (dPrimaryToEvenAnyon.symm c) = c := dPrimaryToEvenAnyon.apply_symm_apply c
    rw [hfus, hdual, htw, htw, htw, hc]; simp [spinNDimAux, evenDim, spinNParityEquiv]
  · have htw : ∀ a : BPrimary, spinNTwistAux false N hM a = oddTwist (N : ZMod 16) (bPrimaryToOddAnyon a) := fun a => by
      cases a with
      | vac => exact ht0 | vec => exact htv
      | spinor => exact hts .spinor (by decide) (by decide)
    have hfus : ∀ a b c : BPrimary,
        spinNFusionAux false N a b c = oddN (bPrimaryToOddAnyon a) (bPrimaryToOddAnyon b) (bPrimaryToOddAnyon c) := by
      intro a b c; dsimp only [spinNFusionAux]; cases a <;> cases b <;> cases c <;> rfl
    refine ⟨htw, fun a => by cases a <;> rfl, hfus, fun a => by cases a <;> rfl, fun a b => ?_, rfl⟩
    change (1 / 2 : ℂ) * ∑ c : BPrimary, _ = (1 / 2 : ℂ) * ∑ c : OddAnyon, _
    congr 1; rw [← Equiv.sum_comp bPrimaryToOddAnyon.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : bPrimaryToOddAnyon (bPrimaryToOddAnyon.symm c) = c := bPrimaryToOddAnyon.apply_symm_apply c
    rw [hfus, htw, htw, htw, hc]; cases c <;> rfl

/-- **Exact All-`N ≥ 3` Realization of Kitaev's 16-Fold Way (`Spin(N)_1 ≃ ℳ_{N mod 16}`):**
For every `N ≥ 3`, `spinNLevel1Equiv N` identifies the topological spins, quantum dimensions,
fusion rules, modular `S`- and `T`-matrices, and chiral central charge phase of `Spin(N)_1`
with Kitaev's minimal modular extension `ℳ_{N mod 16}`. -/
theorem spinN_level1_equiv_kitaev16 (N : ℕ) (hN : 3 ≤ N) :
    (∀ a : SpinNLevel1Primary N, spinNTwist N hN a = kitaev16Twist (N : ZMod 16) (spinNLevel1Equiv N a)) ∧
    (∀ a : SpinNLevel1Primary N, spinNDim N a = kitaev16Dim (N : ZMod 16) (spinNLevel1Equiv N a)) ∧
    (∀ a b c : SpinNLevel1Primary N,
      spinNFusion N a b c = kitaev16N (N : ZMod 16) (spinNLevel1Equiv N a) (spinNLevel1Equiv N b) (spinNLevel1Equiv N c)) ∧
    (∀ a b : SpinNLevel1Primary N,
      spinNS N hN a b = kitaev16S (N : ZMod 16) (spinNLevel1Equiv N a) (spinNLevel1Equiv N b)) ∧
    (∀ a b : SpinNLevel1Primary N,
      spinNT N hN a b = kitaev16T (N : ZMod 16) (spinNLevel1Equiv N a) (spinNLevel1Equiv N b)) ∧
    spinNChiralPhase N = kitaev16ChiralPhase (N : ZMod 16) := by
  have hcast : ∀ (p q : Bool) (h : q = p),
      let e : SpinNParityPrimary p ≃ KitaevParityObj q := (spinNParityEquiv p).trans (Equiv.cast (congrArg KitaevParityObj h.symm))
      ((∀ a, spinNTwistAux p N hN a = kitaev16TwistAux p (N : ZMod 16) (spinNParityEquiv p a)) ∧
       (∀ a, spinNDimAux p a = kitaev16DimAux p (spinNParityEquiv p a)) ∧
       (∀ a b c, spinNFusionAux p N a b c = kitaev16NAux p (N : ZMod 16) (spinNParityEquiv p a) (spinNParityEquiv p b) (spinNParityEquiv p c)) ∧
       (∀ a b, spinNSAux p N hN a b = kitaev16SAux p (N : ZMod 16) (spinNParityEquiv p a) (spinNParityEquiv p b))) →
      (∀ a, spinNTwistAux p N hN a = kitaev16TwistAux q (N : ZMod 16) (e a)) ∧
      (∀ a, spinNDimAux p a = kitaev16DimAux q (e a)) ∧
      (∀ a b c, spinNFusionAux p N a b c = kitaev16NAux q (N : ZMod 16) (e a) (e b) (e c)) ∧
      (∀ a b, spinNSAux p N hN a b = kitaev16SAux q (N : ZMod 16) (e a) (e b)) ∧
      (∀ a b, Matrix.diagonal (spinNTwistAux p N hN) a b = kitaev16TAux q (N : ZMod 16) (e a) (e b)) := by
    intro p q h; subst h; dsimp only; rintro ⟨htw, hdim, hfus, hS⟩
    refine ⟨htw, hdim, hfus, hS, fun a b => ?_⟩
    change Matrix.diagonal (spinNTwistAux q N hN) a b = kitaev16TAux q (N : ZMod 16) (spinNParityEquiv q a) (spinNParityEquiv q b)
    simp only [Matrix.diagonal_apply, kitaev16TAux_apply, (spinNParityEquiv q).apply_eq_iff_eq, htw]
  obtain ⟨htw, hdim, hfus, _, hS, _⟩ := spinN_equiv_data_aux N hN
  obtain ⟨htw', hdim', hfus', hS', hT'⟩ := hcast (decide (N % 2 = 0)) (isEven16 (N : ZMod 16)) (isEven16_natCast N) ⟨htw, hdim, hfus, hS⟩
  refine ⟨htw', hdim', hfus', hS', hT', ?_⟩
  rw [(spinN_level1_unified N hN).2.2.2.2.2.2, exp_two_pi_I_div_16_eq_zeta16Pow]; rfl

/-! ### 2. Exact All-`N ≥ 3` Bosonic Gapped-Boundary Classification (`16 ∣ N`) -/

/-- A bosonic modular-invariant Lagrangian boundary vector of `Spin(N)_1`. -/
def IsSpinNLagrangian (N : ℕ) (hN : 3 ≤ N) (v : SpinNLevel1Primary N → ℕ) : Prop :=
  v (spinNVac N) = 1 ∧
  (∀ a : SpinNLevel1Primary N, 0 < v a → spinNTwist N hN a = 1) ∧
  (∀ a : SpinNLevel1Primary N, ∑ b : SpinNLevel1Primary N, spinNS N hN a b * (v b : ℂ) = (v a : ℂ)) ∧
  ∑ a : SpinNLevel1Primary N, (v a : ℝ) * spinNDim N a = 2

theorem isSpinNLagrangian_iff_kitaev16 (N : ℕ) (hN : 3 ≤ N) (v : SpinNLevel1Primary N → ℕ) :
    IsSpinNLagrangian N hN v ↔ IsLagrangian16 (N : ZMod 16) (v ∘ (spinNLevel1Equiv N).symm) := by
  obtain ⟨htw, hdim, _, hS, _, _⟩ := spinN_level1_equiv_kitaev16 N hN
  have hone : spinNLevel1Equiv N (spinNVac N) = kitaev16One (N : ZMod 16) := by
    have h0 := (spinN_equiv_data_aux N hN).2.2.2.2.2
    have hcast : ∀ (p q : Bool) (h : q = p), spinNParityEquiv p (spinNVacAux p) = kitaev16OneAux p →
        ((spinNParityEquiv p).trans (Equiv.cast (congrArg KitaevParityObj h.symm))) (spinNVacAux p) = kitaev16OneAux q := by
      intro p q h; subst h; exact id
    exact hcast (decide (N % 2 = 0)) (isEven16 (N : ZMod 16)) (isEven16_natCast N) h0
  unfold IsSpinNLagrangian IsLagrangian16 IsLagrangian16Aux kitaev16TotalDim
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · simp [Function.comp_apply, ← hone]
  · constructor
    · intro h a ha
      change kitaev16Twist (N : ZMod 16) a = 1
      rw [← Equiv.apply_symm_apply (spinNLevel1Equiv N) a, ← htw]; exact h _ ha
    · intro h a ha; rw [htw a]; exact h (spinNLevel1Equiv N a) (by simpa using ha)
  · constructor
    · intro h a
      have ha' := h ((spinNLevel1Equiv N).symm a)
      change ∑ b : KitaevObj (N : ZMod 16), kitaev16S (N : ZMod 16) a b * ((v ((spinNLevel1Equiv N).symm b)) : ℂ) = _
      rw [← Equiv.sum_comp (spinNLevel1Equiv N)]
      have hterm : ∀ b : SpinNLevel1Primary N,
          kitaev16S (N : ZMod 16) a (spinNLevel1Equiv N b) * (v ((spinNLevel1Equiv N).symm (spinNLevel1Equiv N b)) : ℂ) =
            spinNS N hN ((spinNLevel1Equiv N).symm a) b * (v b : ℂ) := fun b => by
        rw [Equiv.symm_apply_apply, hS, Equiv.apply_symm_apply]
      simpa only [hterm, Function.comp_apply] using ha'
    · intro h a
      have ha' := h (spinNLevel1Equiv N a)
      change ∑ b : KitaevObj (N : ZMod 16), kitaev16S (N : ZMod 16) (spinNLevel1Equiv N a) b *
        ((v ((spinNLevel1Equiv N).symm b)) : ℂ) = (v ((spinNLevel1Equiv N).symm (spinNLevel1Equiv N a)) : ℂ) at ha'
      rw [← Equiv.sum_comp (spinNLevel1Equiv N), Equiv.symm_apply_apply] at ha'
      have hterm : ∀ b : SpinNLevel1Primary N,
          kitaev16S (N : ZMod 16) (spinNLevel1Equiv N a) (spinNLevel1Equiv N b) *
            (v ((spinNLevel1Equiv N).symm (spinNLevel1Equiv N b)) : ℂ) = spinNS N hN a b * (v b : ℂ) := fun b => by
        rw [Equiv.symm_apply_apply, hS]
      simpa only [hterm, Function.comp_apply] using ha'
  · have hsumD : (∑ a : KitaevObj (N : ZMod 16), ((v ∘ (spinNLevel1Equiv N).symm) a : ℝ) * kitaev16Dim (N : ZMod 16) a) =
        ∑ a : SpinNLevel1Primary N, (v a : ℝ) * spinNDim N a := by
      rw [← Equiv.sum_comp (spinNLevel1Equiv N)]
      exact Finset.sum_congr rfl fun a _ => by simp only [Function.comp_apply, Equiv.symm_apply_apply, hdim a]
    change (∑ a : SpinNLevel1Primary N, (v a : ℝ) * spinNDim N a = 2) ↔
      (∑ a : KitaevObj (N : ZMod 16), ((v ∘ (spinNLevel1Equiv N).symm) a : ℝ) * kitaev16Dim (N : ZMod 16) a = 2)
    rw [hsumD]

/-- **Exact All-`N ≥ 3` Bosonic Gapped-Boundary Classification:**
`Spin(N)_1` admits a bosonic Lagrangian boundary if and only if `16 ∣ N`. -/
theorem spinN_level1_lagrangian_iff (N : ℕ) (hN : 3 ≤ N) :
    (∃ v : SpinNLevel1Primary N → ℕ, IsSpinNLagrangian N hN v) ↔ 16 ∣ N := by
  have hiff : (∃ v : SpinNLevel1Primary N → ℕ, IsSpinNLagrangian N hN v) ↔
      (∃ w : KitaevObj (N : ZMod 16) → ℕ, IsLagrangian16 (N : ZMod 16) w) := by
    constructor
    · rintro ⟨v, hv⟩; exact ⟨v ∘ (spinNLevel1Equiv N).symm, (isSpinNLagrangian_iff_kitaev16 N hN v).mp hv⟩
    · rintro ⟨w, hw⟩; refine ⟨w ∘ spinNLevel1Equiv N, (isSpinNLagrangian_iff_kitaev16 N hN _).mpr ?_⟩
      convert hw using 1; ext a; simp
  rw [hiff, kitaev16_lagrangian_iff, ZMod.natCast_eq_zero_iff]

/-- The two bosonic Lagrangian boundaries `1 ⊕ s` and `1 ⊕ c` of `Spin(16)_1`. -/
def spin16SpinorSBoundary : DPrimary → ℕ | .vac => 1 | .spinorS => 1 | _ => 0
def spin16SpinorCBoundary : DPrimary → ℕ | .vac => 1 | .spinorC => 1 | _ => 0

/-- **First Nontrivial Gapped Boundary (`Spin(16)_1`):** `c = 8`, `h_s = h_c = 1` bosons,
exact classification into the two distinct boundaries `1 ⊕ s` and `1 ⊕ c`, and no boundary for `3 ≤ N < 16`. -/
theorem spin16_level1_two_boundaries :
    spinNCentralCharge 16 = 8 ∧
    spinNConformalWeight 16 (by omega) (.spinorS : DPrimary) = 1 ∧
    spinNConformalWeight 16 (by omega) (.spinorC : DPrimary) = 1 ∧
    (∀ v : SpinNLevel1Primary 16 → ℕ,
      IsSpinNLagrangian 16 (by omega) v ↔ v = spin16SpinorSBoundary ∨ v = spin16SpinorCBoundary) ∧
    spin16SpinorSBoundary ≠ spin16SpinorCBoundary ∧
    (∀ N : ℕ, (hN : 3 ≤ N) → N < 16 → ¬ ∃ v : SpinNLevel1Primary N → ℕ, IsSpinNLagrangian N hN v) := by
  have hu16 := spinN_level1_unified 16 (by omega)
  have hs1 : spinNConformalWeight 16 (by omega) (.spinorS : DPrimary) = 1 := by
    have h := (hu16.2.2.2.2.2.1 (.spinorS : DPrimary) (show (.spinorS : DPrimary) ≠ .vac by decide)
      (show (.spinorS : DPrimary) ≠ .vec by decide)).1
    norm_num [h]
  have hc1 : spinNConformalWeight 16 (by omega) (.spinorC : DPrimary) = 1 := by
    have h := (hu16.2.2.2.2.2.1 (.spinorC : DPrimary) (show (.spinorC : DPrimary) ≠ .vac by decide)
      (show (.spinorC : DPrimary) ≠ .vec by decide)).1
    norm_num [h]
  refine ⟨by norm_num [hu16.1], hs1, hc1, fun v => ?_,
    fun h => by have := congrFun h .spinorS; simp [spin16SpinorSBoundary, spin16SpinorCBoundary] at this,
    fun N hN hlt h => by have := (spinN_level1_lagrangian_iff N hN).mp h; omega⟩
  rw [isSpinNLagrangian_iff_kitaev16 16 (by omega) v]
  change IsLagrangian16 0 (v ∘ dPrimaryToEvenAnyon.symm) ↔ _
  rw [kitaev16_zero_lagrangian_classify]
  constructor
  · rintro (h | h)
    · left; ext a; have := congrFun h (dPrimaryToEvenAnyon a)
      change v (dPrimaryToEvenAnyon.symm (dPrimaryToEvenAnyon a)) = _ at this; rw [Equiv.symm_apply_apply] at this
      cases a <;> simpa [spin16SpinorSBoundary, toricElectricBoundary, dPrimaryToEvenAnyon] using this
    · right; ext a; have := congrFun h (dPrimaryToEvenAnyon a)
      change v (dPrimaryToEvenAnyon.symm (dPrimaryToEvenAnyon a)) = _ at this; rw [Equiv.symm_apply_apply] at this
      cases a <;> simpa [spin16SpinorCBoundary, toricMagneticBoundary, dPrimaryToEvenAnyon] using this
  · rintro (rfl | rfl)
    · left; ext a; cases a <;> rfl
    · right; ext a; cases a <;> rfl

/-! ### 3. Exact `Spin(8)_1` `S₃` Triality Braided Modular Autoequivalences -/

/-- Exact `S`-matrix and spins of `Spin(8)_1` (3-fermion `SO(8)_1`): `h_v = h_s = h_c = 1/2`, `θ = -1`. -/
theorem spin8_level1_three_fermion_data :
    spinNCentralCharge 8 = 4 ∧
    (∀ a : DPrimary, a ≠ .vac → spinNConformalWeight 8 (by omega) a = 1 / 2 ∧ spinNTwist 8 (by omega) a = -1) ∧
    (∀ a b : DPrimary, spinNS 8 (by omega) a b =
      (1 / 2 : ℂ) * if a = .vac ∨ b = .vac ∨ a = b then 1 else -1) := by
  have hu8 := spinN_level1_unified 8 (by omega)
  have he8 := spinN_level1_equiv_kitaev16 8 (by omega)
  have hz8 : zeta16Pow (8 : ZMod 16) = -1 := zeta16Pow_eight
  refine ⟨by norm_num [hu8.1], fun a ha => ?_, fun a b => ?_⟩
  · cases a with
    | vac => exact absurd rfl ha
    | vec => exact ⟨hu8.2.2.2.1, hu8.2.2.2.2.1⟩
    | spinorS =>
        have h := hu8.2.2.2.2.2.1 (.spinorS : DPrimary) (show (.spinorS : DPrimary) ≠ .vac by decide)
          (show (.spinorS : DPrimary) ≠ .vec by decide)
        exact ⟨by norm_num [h.1], by rw [h.2, exp_two_pi_I_div_16_eq_zeta16Pow]; exact hz8⟩
    | spinorC =>
        have h := hu8.2.2.2.2.2.1 (.spinorC : DPrimary) (show (.spinorC : DPrimary) ≠ .vac by decide)
          (show (.spinorC : DPrimary) ≠ .vec by decide)
        exact ⟨by norm_num [h.1], by rw [h.2, exp_two_pi_I_div_16_eq_zeta16Pow]; exact hz8⟩
  · have hS := he8.2.2.2.1 a b
    change spinNS 8 (by omega) a b = _
    rw [hS]; change evenS 8 (dPrimaryToEvenAnyon a) (dPrimaryToEvenAnyon b) = _
    rw [evenS_eval, hz8]
    cases a <;> cases b <;> simp [dPrimaryToEvenAnyon]

/-- Canonical bijection `DPrimary ≃ Option (Fin 3)` sending `.vac ↦ none` and `{vec, s, c} ↦ some {0, 1, 2}`. -/
def dPrimaryEquivOptionFin3 : DPrimary ≃ Option (Fin 3) where
  toFun | .vac => none | .vec => some 0 | .spinorS => some 1 | .spinorC => some 2
  invFun | none => .vac | some 0 => .vec | some 1 => .spinorS | some 2 => .spinorC
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | i; rfl; fin_cases i <;> rfl

/-- Lift `π : Equiv.Perm (Fin 3)` of `{v, s, c}` to a permutation of `DPrimary` fixing `.vac`. -/
def spin8LiftPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm DPrimary :=
  (dPrimaryEquivOptionFin3.trans (Equiv.optionCongr π)).trans dPrimaryEquivOptionFin3.symm

/-- Predicate for a braided modular autoequivalence of `Spin(8)_1`: preserves fusion, quantum
dimensions, topological spins `T`, and the modular `S`-matrix. -/
def IsSpin8BraidedAuto (σ : Equiv.Perm DPrimary) : Prop :=
  (∀ a b c : DPrimary, spinNFusion 8 (σ a) (σ b) (σ c) = spinNFusion 8 a b c) ∧
  (∀ a : DPrimary, spinNDim 8 (σ a) = spinNDim 8 a) ∧
  (∀ a : DPrimary, spinNTwist 8 (by omega) (σ a) = spinNTwist 8 (by omega) a) ∧
  (∀ a b : DPrimary, spinNS 8 (by omega) (σ a) (σ b) = spinNS 8 (by omega) a b)

/-- Concrete subgroup of all braided modular autoequivalences of `Spin(8)_1`. -/
def spin8TrialityGroup : Subgroup (Equiv.Perm DPrimary) where
  carrier := { σ | IsSpin8BraidedAuto σ }
  one_mem' := ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  mul_mem' := fun {σ τ} hσ hτ =>
    ⟨fun a b c => (hσ.1 (τ a) (τ b) (τ c)).trans (hτ.1 a b c),
     fun a => (hσ.2.1 (τ a)).trans (hτ.2.1 a),
     fun a => (hσ.2.2.1 (τ a)).trans (hτ.2.2.1 a),
     fun a b => (hσ.2.2.2 (τ a) (τ b)).trans (hτ.2.2.2 a b)⟩
  inv_mem' := fun {σ} hσ =>
    ⟨fun a b c => by simpa using (hσ.1 (σ.symm a) (σ.symm b) (σ.symm c)).symm,
     fun a => by simpa using (hσ.2.1 (σ.symm a)).symm,
     fun a => by simpa using (hσ.2.2.1 (σ.symm a)).symm,
     fun a b => by simpa using (hσ.2.2.2 (σ.symm a) (σ.symm b)).symm⟩

/-- Exact characterization: a permutation of `DPrimary` is a braided modular autoequivalence of
`Spin(8)_1` if and only if it fixes `.vac`. -/
theorem isSpin8BraidedAuto_iff_fix_vac (σ : Equiv.Perm DPrimary) :
    IsSpin8BraidedAuto σ ↔ σ .vac = .vac := by
  have hd8 := spin8_level1_three_fermion_data
  constructor
  · intro hσ
    have h1 := hσ.1 .vac .vac .vac
    change (if dFusionMul true (σ .vac) (σ .vac) = σ .vac then 1 else 0) = 1 at h1
    generalize hv : σ .vac = v at h1 ⊢
    cases v <;> simp [dFusionMul] at h1 ⊢
  · intro hvac
    have hfix_iff : ∀ x : DPrimary, σ x = .vac ↔ x = .vac := fun x =>
      ⟨fun h => σ.injective (h.trans hvac.symm), fun h => h ▸ hvac⟩
    have hmul : ∀ a b : DPrimary, dFusionMul true (σ a) (σ b) = σ (dFusionMul true a b) := by
      intro a b
      by_cases ha : a = .vac; · subst ha; simp [hvac, dFusionMul]
      by_cases hb : b = .vac
      · subst hb; have h1 : dFusionMul true a .vac = a := by cases a <;> rfl
        have h2 : dFusionMul true (σ a) .vac = σ a := by cases σ a <;> rfl
        rw [hvac, h1, h2]
      by_cases hab : a = b
      · subst hab; have hσa : σ a ≠ .vac := mt (hfix_iff a).mp ha
        have hda : dFusionMul true a a = .vac := by cases a <;> simp [dFusionMul] at ha ⊢
        rw [hda, hvac]; generalize hv : σ a = v at hσa ⊢
        cases v <;> simp [dFusionMul] at hσa ⊢
      · have hσa : σ a ≠ .vac := mt (hfix_iff a).mp ha
        have hσb : σ b ≠ .vac := mt (hfix_iff b).mp hb
        have hσab : σ a ≠ σ b := fun h => hab (σ.injective h)
        have hc : dFusionMul true a b ≠ .vac ∧ dFusionMul true a b ≠ a ∧ dFusionMul true a b ≠ b := by
          cases a <;> cases b <;> simp [dFusionMul] at ha hb hab ⊢
        have hσc1 : σ (dFusionMul true a b) ≠ .vac := mt (hfix_iff _).mp hc.1
        have hσc2 : σ (dFusionMul true a b) ≠ σ a := fun h => hc.2.1 (σ.injective h)
        have hσc3 : σ (dFusionMul true a b) ≠ σ b := fun h => hc.2.2 (σ.injective h)
        generalize hva : σ a = va at hσa hσab hσc2 ⊢
        generalize hvb : σ b = vb at hσb hσab hσc3 ⊢
        generalize hvc : σ (dFusionMul true a b) = vc at hσc1 hσc2 hσc3 ⊢
        cases va <;> cases vb <;> cases vc <;> simp [dFusionMul] at hσa hσb hσab hσc1 hσc2 hσc3 ⊢
    refine ⟨fun a b c => ?_, fun _ => rfl, fun a => ?_, fun a b => ?_⟩
    · change (if dFusionMul true (σ a) (σ b) = σ c then 1 else 0) = (if dFusionMul true a b = c then 1 else 0)
      simp only [hmul, σ.apply_eq_iff_eq]
    · by_cases ha : a = .vac
      · subst ha; rw [hvac]
      · have hσa : σ a ≠ .vac := mt (hfix_iff a).mp ha
        rw [(hd8.2.1 (σ a) hσa).2, (hd8.2.1 a ha).2]
    · rw [hd8.2.2 (σ a) (σ b), hd8.2.2 a b]
      simp [hfix_iff a, hfix_iff b, σ.apply_eq_iff_eq]

/-- **Exact `Spin(8)_1` `S₃` Triality Theorem:** Every permutation `π ∈ S₃ = Equiv.Perm (Fin 3)`
of `{v, s, c}` defines a braided modular autoequivalence of `Spin(8)_1`, giving a canonical
group isomorphism `Equiv.Perm (Fin 3) ≃* spin8TrialityGroup` of order `6`. -/
def spin8TrialityEquiv : Equiv.Perm (Fin 3) ≃* spin8TrialityGroup where
  toFun π := ⟨spin8LiftPerm π, (isSpin8BraidedAuto_iff_fix_vac _).mpr rfl⟩
  invFun σ :=
    let τ : Equiv.Perm (Option (Fin 3)) :=
      (dPrimaryEquivOptionFin3.symm.trans σ.1).trans dPrimaryEquivOptionFin3
    have hnone : τ none = none := by
      change dPrimaryEquivOptionFin3 (σ.1 .vac) = none
      rw [(isSpin8BraidedAuto_iff_fix_vac σ.1).mp σ.2]; rfl
    { toFun := fun i => (τ (some i)).getD 0
      invFun := fun i => (τ.symm (some i)).getD 0
      left_inv := fun i => by
        have hne : τ (some i) ≠ none := fun h => by have := τ.injective (h.trans hnone.symm); cases this
        cases hy : τ (some i) with
        | none => exact absurd hy hne
        | some j =>
            have hinv : τ.symm (some j) = some i := by rw [← hy, Equiv.symm_apply_apply]
            dsimp only; rw [hy, Option.getD_some, hinv]; rfl
      right_inv := fun i => by
        have hnone' : τ.symm none = none := by conv_lhs => rw [← hnone]; exact Equiv.symm_apply_apply τ none
        have hne : τ.symm (some i) ≠ none := fun h => by have := τ.symm.injective (h.trans hnone'.symm); cases this
        cases hy : τ.symm (some i) with
        | none => exact absurd hy hne
        | some j =>
            have hfwd : τ (some j) = some i := by rw [← hy, Equiv.apply_symm_apply]
            dsimp only; rw [hy, Option.getD_some, hfwd]; rfl }
  left_inv π := Equiv.ext fun i => by
    change (dPrimaryEquivOptionFin3 (spin8LiftPerm π (dPrimaryEquivOptionFin3.symm (some i)))).getD 0 = π i
    simp [spin8LiftPerm]
  right_inv σ := by
    apply Subtype.ext; ext x
    have hfix : σ.1 .vac = .vac := (isSpin8BraidedAuto_iff_fix_vac σ.1).mp σ.2
    apply dPrimaryEquivOptionFin3.injective
    simp only [spin8LiftPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.optionCongr_apply]
    cases hx : dPrimaryEquivOptionFin3 x with
    | none =>
        have : x = .vac := dPrimaryEquivOptionFin3.injective hx
        subst this; simp only [Option.map_none]; rw [hfix]; rfl
    | some i =>
        have hne : dPrimaryEquivOptionFin3 (σ.1 x) ≠ none := fun h => by
          have h1 : σ.1 x = .vac := dPrimaryEquivOptionFin3.injective h
          have h2 : x = .vac := σ.1.injective (h1.trans hfix.symm)
          rw [h2] at hx; cases hx
        have hxi : dPrimaryEquivOptionFin3.symm (some i) = x := by rw [← hx, Equiv.symm_apply_apply]
        simp only [Option.map_some, Equiv.coe_fn_mk, hxi]
        cases hy : dPrimaryEquivOptionFin3 (σ.1 x) with
        | none => exact absurd hy hne
        | some j => rfl
  map_mul' π₁ π₂ := by
    apply Subtype.ext; ext x
    simp [spin8LiftPerm, Equiv.Perm.mul_apply]

theorem spin8_level1_s3_triality :
    Function.Bijective spin8TrialityEquiv ∧
    Nat.card spin8TrialityGroup = 6 ∧
    (∀ π : Equiv.Perm (Fin 3), IsSpin8BraidedAuto (spin8TrialityEquiv π).1) :=
  ⟨spin8TrialityEquiv.bijective,
   by rw [← Nat.card_congr spin8TrialityEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide,
   fun π => (spin8TrialityEquiv π).2⟩

/-! ### 4. Exact `(E₈)_1` Invertible Bosonic Phase (`c_- = 8`) & `Spin(16)_1` Spinor Condensation -/

/-- Dual Kac labels (comarks) of `E₈` in Bourbaki numbering from `CompactE8.e8Gram *ᵥ e8Omega7`:
`a∨ = (2, 3, 4, 6, 5, 4, 3, 2)` (every `a_i∨ ≥ 2`). -/
def e8DualKacLabel : Fin 8 → ℕ := ![2, 3, 4, 6, 5, 4, 3, 2]
def e8Dim : ℕ := 8 + e8Roots.card
def e8DualCoxeter : ℕ := 1 + ∑ i : Fin 8, e8DualKacLabel i
def e8Level (lam : Fin 8 → ℕ) : ℕ := ∑ i : Fin 8, e8DualKacLabel i * lam i
def e8CentralCharge (k : ℕ) : ℚ := ((k : ℚ) * (e8Dim : ℚ)) / ((k : ℚ) + (e8DualCoxeter : ℚ))

abbrev E8Level1Primary : Type := { lam : Fin 8 → ℕ // e8Level lam ≤ 1 }

/-- Exact root-system invariants of `E₈` derived directly from `CompactE8`. -/
theorem e8_root_system_kac_data :
    (∀ i : Fin 8, (e8DualKacLabel i : ℤ) = (e8Gram *ᵥ e8Omega7) i) ∧
    (e8Omega7 = ∑ i : Fin 8, (e8DualKacLabel i : ℤ) • e8SimpleRoot i) ∧
    (∀ i : Fin 8, 2 ≤ e8DualKacLabel i) ∧
    (∀ lam : Fin 8 → ℕ, (e8Level lam : ℤ) = e8ChargeQ (fun i => (lam i : ℤ))) ∧
    e8Dim = 248 ∧ e8DualCoxeter = 30 ∧
    e8Dim = SimpleLieType.E8.dim ∧ e8DualCoxeter = SimpleLieType.E8.dualCoxeter := by
  refine ⟨fun i => by fin_cases i <;> decide,
    by ext j; fin_cases j <;> decide,
    fun i => by fin_cases i <;> decide,
    fun lam => by simp [e8Level, e8DualKacLabel, e8ChargeQ, Fin.sum_univ_eight],
    by unfold e8Dim; rw [card_e8Roots], by decide,
    by unfold e8Dim; rw [card_e8Roots]; rfl, by decide⟩

/-- **Unique Primary of `(E₈)_1`:** Because every dual Kac label satisfies `a_i∨ ≥ 2`, the unique
level-1 integrable dominant weight of `E₈` is the vacuum `λ = 0`. -/
theorem e8_level1_unique_primary (lam : Fin 8 → ℕ) : e8Level lam ≤ 1 ↔ lam = 0 := by
  unfold e8Level
  rw [level1_sum_le_one_iff e8DualKacLabel (fun i => le_trans (by omega) (e8_root_system_kac_data.2.2.1 i))]
  constructor
  · rintro (rfl | ⟨i, hi, _⟩)
    · rfl
    · have := e8_root_system_kac_data.2.2.1 i; omega
  · exact Or.inl

instance : Unique E8Level1Primary where
  default := ⟨0, (e8_level1_unique_primary 0).mpr rfl⟩
  uniq := fun ⟨lam, h⟩ => Subtype.ext ((e8_level1_unique_primary lam).mp h)

/-- Local (deconfined) objects of `Spin(16)_1` under condensing the bosonic spinor `s` (`h_s = 1`),
and their `s`-fusion orbit quotient. -/
abbrev Spin16LocalS : Type := { a : DPrimary // spinNS 16 (by omega) a .spinorS = spinNS 16 (by omega) .vac a }

def spin16CondSetoidS : Setoid Spin16LocalS where
  r x y := y.1 = x.1 ∨ y.1 = dFusionMul true x.1 .spinorS
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun {x y} h => by
        rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩; dsimp at h ⊢
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · right; cases x <;> rfl
      trans := fun {x y z} h1 h2 => by
        rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩; rcases z with ⟨z, _⟩; dsimp at h1 h2 ⊢
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; cases x <;> rfl }

abbrev Spin16CondensedS : Type := Quotient spin16CondSetoidS

/-- **Exact `(E₈)_1` Invertible Bosonic Phase & `Spin(16)_1` Spinor Condensation:**
1. `(E₈)_1` has a unique level-1 primary (`|E8Level1Primary| = 1`), trivial `1 × 1` modular
   matrices `(S, T) = ((1), (1))`, Sugawara central charge `c((E₈)_1) = 8`, and trivial chiral
   phase `exp(2πi · 8 / 8) = 1`.
2. `c(Spin(16)_1) = 8 = c((E₈)_1)`, and condensing the bosonic spinor `s` in `Spin(16)_1`
   confines `v, c` (monodromy `-1`) and identifies `1 ∼ s`, yielding a unique deconfined vacuum
   `Spin16CondensedS ≃ E8Level1Primary` (`1 ⊕ s`). -/
theorem e8_level1_invertible_phase :
    (∀ lam : Fin 8 → ℕ, e8Level lam ≤ 1 ↔ lam = 0) ∧
    Fintype.card E8Level1Primary = 1 ∧
    e8CentralCharge 1 = 8 ∧
    Complex.exp (2 * Real.pi * Complex.I * (e8CentralCharge 1 : ℂ) / 8) = 1 ∧
    ((1 : Matrix E8Level1Primary E8Level1Primary ℂ) * (1 : Matrix E8Level1Primary E8Level1Primary ℂ)) ^ 3 =
      Complex.exp (2 * Real.pi * Complex.I * (e8CentralCharge 1 : ℂ) / 8) • (1 * 1) ∧
    spinNCentralCharge 16 = e8CentralCharge 1 ∧
    (∀ a : DPrimary, spinNS 16 (by omega) a .spinorS / spinNS 16 (by omega) .vac a =
      if a = .vac ∨ a = .spinorS then 1 else -1) ∧
    Nonempty (Spin16CondensedS ≃ E8Level1Primary) := by
  have hc8 : e8CentralCharge 1 = 8 := by
    unfold e8CentralCharge; rw [e8_root_system_kac_data.2.2.2.2.1, e8_root_system_kac_data.2.2.2.2.2.1]; norm_num
  have hph : Complex.exp (2 * Real.pi * Complex.I * (e8CentralCharge 1 : ℂ) / 8) = 1 := by
    rw [hc8, show (2 : ℂ) * Real.pi * Complex.I * ((8 : ℚ) : ℂ) / 8 = 2 * Real.pi * Complex.I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  have hS16 : ∀ a b : DPrimary, spinNS 16 (by omega) a b = (1 / 2 : ℂ) *
      match a, b with
      | .vac, _ | _, .vac | .vec, .vec | .spinorS, .spinorS | .spinorC, .spinorC => 1
      | .vec, .spinorS | .vec, .spinorC | .spinorS, .vec | .spinorC, .vec | .spinorS, .spinorC | .spinorC, .spinorS => -1 := by
    intro a b
    have h := (spinN_level1_equiv_kitaev16 16 (by omega)).2.2.2.1 a b
    rw [h]; change evenS 0 (dPrimaryToEvenAnyon a) (dPrimaryToEvenAnyon b) = _
    rw [evenS_eval, zeta16Pow_zero]; cases a <;> cases b <;> simp [dPrimaryToEvenAnyon]
  have hmon : ∀ a : DPrimary, spinNS 16 (by omega) a .spinorS / spinNS 16 (by omega) .vac a =
      if a = .vac ∨ a = .spinorS then 1 else -1 := fun a => by cases a <;> simp [hS16]
  have hloc : ∀ x : Spin16LocalS, x.1 = .vac ∨ x.1 = .spinorS := fun ⟨a, ha⟩ => by
    cases a with
    | vac => exact Or.inl rfl | spinorS => exact Or.inr rfl
    | vec => simp [hS16] at ha; norm_num at ha
    | spinorC => simp [hS16] at ha; norm_num at ha
  have hcond_eq : ∀ q : Spin16CondensedS,
      q = Quotient.mk spin16CondSetoidS ⟨.vac, by simp [hS16]⟩ := fun q =>
    Quotient.inductionOn q fun x => by
      rcases hloc x with hx | hx
      · exact Quotient.sound (Or.inl hx.symm)
      · exact Quotient.sound (Or.inr (by simp [hx, dFusionMul]))
  have hequiv : Spin16CondensedS ≃ E8Level1Primary :=
    { toFun := fun _ => default
      invFun := fun _ => Quotient.mk spin16CondSetoidS ⟨.vac, by simp [hS16]⟩
      left_inv := fun q => (hcond_eq q).symm
      right_inv := fun x => (Unique.uniq _ x).symm }
  refine ⟨e8_level1_unique_primary, Fintype.card_unique, hc8, hph, by simp [hph],
    by rw [(spinN_level1_unified 16 (by omega)).1, hc8]; norm_num, hmon, ⟨hequiv⟩⟩

/-! ### 5. Master Summary Theorem -/

/-- **Master Theorem for All-Rank `Spin(N)_1` (`N ≥ 3`) & `(E₈)_1` WZW / Chern–Simons MTCs:**
Unites the root-system level-1 classifications and conformal weights for `B_r`, `D_r`, `A_1`, and
`E₈`, the exact Kitaev 16-fold way realization `Spin(N)_1 ≃ ℳ_{N mod 16}`, the `16 ∣ N` bosonic
gapped-boundary classification, `Spin(8)_1` `S₃` triality, and `(E₈)_1` (`c_- = 8`) via `Spin(16)_1`
spinor condensation. -/
theorem spinN_and_e8_level1_wzw_master :
    (∀ r : ℕ, (hr : 2 ≤ r) → bCentralCharge r 1 = (2 * (r : ℚ) + 1) / 2 ∧
      bConformalWeight r 1 0 = 0 ∧ bConformalWeight r 1 (Pi.single ⟨0, by omega⟩ 1) = 1 / 2 ∧
      bConformalWeight r 1 (Pi.single ⟨r - 1, by omega⟩ 1) = (2 * (r : ℚ) + 1) / 16) ∧
    (∀ r : ℕ, (hr : 2 ≤ r) → dCentralCharge r 1 = (2 * (r : ℚ)) / 2 ∧
      dConformalWeight r 1 0 = 0 ∧ dConformalWeight r 1 (dVecDynkin r hr) = 1 / 2 ∧
      dConformalWeight r 1 (Pi.single ⟨r - 2, by omega⟩ 1) = (2 * (r : ℚ)) / 16 ∧
      dConformalWeight r 1 (Pi.single ⟨r - 1, by omega⟩ 1) = (2 * (r : ℚ)) / 16) ∧
    (∀ N : ℕ, (hN : 3 ≤ N) →
      (∀ a, spinNTwist N hN a = kitaev16Twist (N : ZMod 16) (spinNLevel1Equiv N a)) ∧
      (∀ a b, spinNS N hN a b = kitaev16S (N : ZMod 16) (spinNLevel1Equiv N a) (spinNLevel1Equiv N b)) ∧
      ((∃ v : SpinNLevel1Primary N → ℕ, IsSpinNLagrangian N hN v) ↔ 16 ∣ N)) ∧
    (Nat.card spin8TrialityGroup = 6 ∧ ∀ π : Equiv.Perm (Fin 3), IsSpin8BraidedAuto (spin8TrialityEquiv π).1) ∧
    (Fintype.card E8Level1Primary = 1 ∧ e8CentralCharge 1 = 8 ∧
      spinNCentralCharge 16 = e8CentralCharge 1 ∧ Nonempty (Spin16CondensedS ≃ E8Level1Primary)) :=
  ⟨fun r hr => ⟨(bType_level1_central_charge r hr).1, (bType_level1_conformal_weights r hr).1,
      (bType_level1_conformal_weights r hr).2.1, (bType_level1_conformal_weights r hr).2.2⟩,
   fun r hr => ⟨(dType_level1_central_charge r hr).1, (dType_level1_conformal_weights r hr).1,
      (dType_level1_conformal_weights r hr).2.1, (dType_level1_conformal_weights r hr).2.2.1,
      (dType_level1_conformal_weights r hr).2.2.2⟩,
   fun N hN => ⟨(spinN_level1_equiv_kitaev16 N hN).1, (spinN_level1_equiv_kitaev16 N hN).2.2.2.1,
      spinN_level1_lagrangian_iff N hN⟩,
   ⟨spin8_level1_s3_triality.2.1, spin8_level1_s3_triality.2.2⟩,
   ⟨e8_level1_invertible_phase.2.1, e8_level1_invertible_phase.2.2.1,
    e8_level1_invertible_phase.2.2.2.2.2.1, e8_level1_invertible_phase.2.2.2.2.2.2.2⟩⟩

end EverythingIsALie.TQFT.SpinNLevelOne
