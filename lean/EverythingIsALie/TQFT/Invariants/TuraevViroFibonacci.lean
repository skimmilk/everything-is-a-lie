/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.Invariants.TuraevViroTriangulations
import EverythingIsALie.TQFT.Invariants.TuraevViroWRTBridge
import EverythingIsALie.TQFT.MTC.FibonacciMTCAndSymTFT

/-!
# Non-Abelian 3D Turaev–Viro TQFT for Fibonacci (`TV(Fib)`) & Equivalence with `Z_WRT(Z(Fib))`

Constructs the non-Abelian Fibonacci 3D Turaev–Viro state-sum TQFT from explicit tetrahedrally
symmetric `6j` symbols, evaluates it directly on seven concrete triangulations (`S³` [three],
`S¹ × S²`, `T³`, `ℝℙ³ = L(2; 1)`, `L(3; 1)`, and `L(5; 1)`) where it matches
`‖Z_WRT(Fib; M)‖² = Z_WRT(Fib ⊠ Fib̄; M)`, and proves the exact all-genus Verlinde formula for
`Z_WRT(Fib ⊠ Fib̄; Σ_g × S¹) = (Z_WRT(Fib; Σ_g × S¹))²`:

1. **Explicit Fibonacci `TVSixJData` (`fibTVSixJ`):**
   Derives the exact `S₄`-orbit `6j` table (`1`, `φ^{-1/2}`, `φ^{-1}`, `φ^{-1}`, `-φ^{-2}`),
   full 24-element tetrahedral `S₄` symmetry, exact orthogonality, Biedenharn–Elliott pentagon,
   and Pachner 1–4 move invariance directly from `FibonacciMTCAndSymTFT.lean`.
2. **Concrete 3-Manifold Triangulation Evaluations:**
   Proves `Z_TV(Fib; S³) = (2 + φ)⁻¹ = (5 - √5) / 10` across all three triangulations
   (`S3_twoTet`, `S3_fourTet`, `S3_fiveTet` = `∂Δ⁴`), `Z_TV(Fib; S¹ × S²) = 1`,
   `Z_TV(Fib; T³) = 4` (directly on the 6-tetrahedron Kuhn triangulation `T3_sixTet`),
   `Z_TV(Fib; ℝℙ³) = (3 + 4φ)/(2 + φ)²`, `Z_TV(Fib; L(3; 1)) = (3 + 4φ)/(2 + φ)²`, and
   `Z_TV(Fib; L(5; 1)) = 1`.
3. **All-Genus `Σ_g × S¹` Verlinde & Doubled-WRT Recurrence:**
   Proves `Z_WRT(Fib; Σ_g × S¹) = (2 + φ)^{g-1} + (3 - φ)^{g-1} = fibVerlindeNat g` for all
   `g ≥ 1` (`1, 2, 5, 15, 50, …`) and `Z_WRT(Fib ⊠ Fib̄; Σ_g × S¹) = (fibVerlindeNat g)²`
   (`1, 4, 25, 225, 2500, …`).
4. **Checked Triangulation Equivalence & Separation:**
   Bridges `fibModularData` and `fibModularData.drinfeldDouble` (`Fib ⊠ Fib̄`) to `fibS`, `fibT`,
   `dfibS`, `dfibT`, proves `Z_TV(Fib; M) = ‖Z_WRT(Fib; M)‖² = (Z_WRT(Fib ⊠ Fib̄; M)).re` on
   the seven checked triangulations (with exact `exp(±2π i (14/5) / 8)` framing cancellation), and
   proves strict separation `Z_TV(Fib; S³) < Z_TV(Fib; ℝℙ³) < Z_TV(Fib; S¹ × S²) < Z_TV(Fib; T³)`.
-/

namespace EverythingIsALie.TQFT.TuraevViro3D

open scoped Matrix BigOperators
open EverythingIsALie.TQFT.NonGroupMTC

/-! ### 1. Explicit Non-Abelian Fibonacci `TVSixJData` -/

/-- Decidable fusion admissibility of `Fib` (`τ × τ = 1 + τ`). -/
def fibAdm (a b c : FibObj) : Bool := decide (fibN a b c = 1)

private lemma fib_sqrt_phi_pos : 0 < Real.sqrt phi := Real.sqrt_pos.mpr phi_pos
private lemma fib_sqrt_phi_ne : Real.sqrt phi ≠ 0 := fib_sqrt_phi_pos.ne'
private lemma fib_sqrt_phi_mul : Real.sqrt phi * Real.sqrt phi = phi := Real.mul_self_sqrt phi_pos.le
private lemma fib_two_plus_phi_pos : 0 < 2 + phi := by linarith [phi_pos]
private lemma fib_two_plus_phi_ne : (2 : ℝ) + phi ≠ 0 := fib_two_plus_phi_pos.ne'

/-- Exact closed-form evaluation of the normalized Fibonacci tetrahedral `6j` symbol
`G_Fib(a,b,c,d,e,f) = fibF(a,b,c,d,e,f) / √(d_e d_f)` depending solely on tetrahedral
admissibility and the count of `τ`-edges (`0 ↦ 1`, `3 ↦ φ^{-1/2}`, `4,5 ↦ φ^{-1}`, `6 ↦ -φ^{-2}`). -/
theorem fibSixJ_eval (a b c d e f : FibObj) :
    fibF a b c d e f / Real.sqrt (fibDim e * fibDim f) =
      if fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d then
        match [a, b, c, d, e, f].count .tau with
        | 0 => 1
        | 3 => (Real.sqrt phi)⁻¹
        | 4 => phi⁻¹
        | 5 => phi⁻¹
        | _ => -(phi ^ 2)⁻¹
      else 0 := by
  have hp := phi_ne_zero; have hsp := fib_sqrt_phi_ne; have hsq := fib_sqrt_phi_mul
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp only [fibAdm, fibF, fibAdmissible, fibN, fibDim, List.count_cons, List.count_nil,
      beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_true, Bool.and_false,
      and_self, and_true, and_false, decide_true, decide_false,
      mul_one, one_mul, Real.sqrt_one, div_one, zero_div]
  all_goals try (rw [one_div]; done)
  all_goals try (rw [Real.sqrt_mul_self phi_pos.le]; field_simp [hp, hsp])
  all_goals try (rw [div_eq_mul_inv, ← mul_inv, hsq])

private lemma fibSixJ_swap_aux (a b c d e f a' b' c' d' e' f' : FibObj)
    (hadm : (fibAdm a' b' e' && fibAdm e' c' d' && fibAdm b' c' f' && fibAdm a' f' d') =
            (fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d))
    (hcnt : [a', b', c', d', e', f'].count .tau = [a, b, c, d, e, f].count .tau) :
    fibF a' b' c' d' e' f' / Real.sqrt (fibDim e' * fibDim f') =
      fibF a b c d e f / Real.sqrt (fibDim e * fibDim f) := by
  rw [fibSixJ_eval, fibSixJ_eval, hadm, hcnt]

/-- **Explicit Non-Abelian Fibonacci `TVSixJData` (`I = FibObj`, `d = (1, φ)`, `D² = 2 + φ`).** -/
noncomputable def fibTVSixJ : TVSixJData FibObj :=
  TVSixJData.ofUnitaryF
    (unit := .one)
    (adm := fibAdm)
    (adm_symm_12 := by intro a b c; revert a b c; decide)
    (adm_symm_23 := by intro a b c; revert a b c; decide)
    (adm_unit_left := by intro a b; revert a b; decide)
    (qdim := fibDim)
    (qdim_pos := fun a => by cases a; simp [fibDim]; exact phi_pos)
    (qdim_unit := rfl)
    (qdim_mul := fun a b => by
      rw [fibDim_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      cases a <;> cases b <;> cases c <;> simp [fibAdm, fibN])
    (F := fibF)
    (F_zero := fun a b c d e f h => by
      apply fibF_eq_zero_of_not_admissible; intro hadm
      simp [fibAdm, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2] at h)
    (F_orth := fun a b c d e₁ e₂ => by
      rw [fibF_orthogonal_left]; simp [fibAdm])
    (F_pent := fib_pentagon)
    (G_swap01 := fun a b c d e f => fibSixJ_swap_aux a b c d e f a e c f b d
      (by revert a b c d e f; decide) (by revert a b c d e f; decide))
    (G_swap12 := fun a b c d e f => fibSixJ_swap_aux a b c d e f e b f d a c
      (by revert a b c d e f; decide) (by revert a b c d e f; decide))
    (G_swap23 := fun a b c d e f => fibSixJ_swap_aux a b c d e f a f c e d b
      (by revert a b c d e f; decide) (by revert a b c d e f; decide))

theorem fibTVSixJ_D2 : fibTVSixJ.D2 = 2 + phi := by
  change ∑ a : FibObj, fibDim a ^ 2 = 2 + phi
  rw [sum_fibDim_sq, fibTotalDimSq_eq]

theorem fibTVSixJ_D2_inv_radical : fibTVSixJ.D2⁻¹ = (5 - Real.sqrt 5) / 10 := by
  rw [fibTVSixJ_D2]
  have hne := fib_two_plus_phi_ne
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  unfold phi; nlinarith [sqrt5_sq]

/-! ### 2. Concrete 3-Manifold State-Sum Evaluations for `TV(Fib)` -/

/-- **Fibonacci `S³` State-Sum Across Three Distinct Triangulations (Pachner 1–4 & 2–3):**
`Z_TV(Fib; S³) = (2 + φ)⁻¹ = (5 - √5) / 10` on `S3_twoTet`, `S3_fourTet`, and `∂Δ⁴` (`S3_fiveTet`). -/
theorem tvStateSum_fib_S3 :
    tvStateSum fibTVSixJ S3_twoTet = (2 + phi)⁻¹ ∧
    tvStateSum fibTVSixJ S3_fourTet = (2 + phi)⁻¹ ∧
    tvStateSum fibTVSixJ S3_fiveTet = (2 + phi)⁻¹ ∧
    tvStateSum fibTVSixJ S3_fiveTet = (5 - Real.sqrt 5) / 10 := by
  exact ⟨by rw [tvStateSum_S3_twoTet, fibTVSixJ_D2],
         by rw [tvStateSum_S3_fourTet, fibTVSixJ_D2],
         by rw [tvStateSum_S3_fiveTet, fibTVSixJ_D2],
         by rw [tvStateSum_S3_fiveTet, fibTVSixJ_D2_inv_radical]⟩

/-- **Fibonacci `S¹ × S²` State-Sum:** `Z_TV(Fib; S¹ × S²) = 1`. -/
theorem tvStateSum_fib_S1xS2 : tvStateSum fibTVSixJ S1xS2_twoTet = 1 :=
  tvStateSum_S1xS2_twoTet fibTVSixJ

/-- **Fibonacci `ℝℙ³ = L(2; 1)` State-Sum:** `Z_TV(Fib; ℝℙ³) = (3 + 4φ) / (2 + φ)²`. -/
theorem tvStateSum_fib_RP3 :
    tvStateSum fibTVSixJ RP3_twoTet = (3 + 4 * phi) / (2 + phi) ^ 2 := by
  rw [tvStateSum_RP3_twoTet, fibTVSixJ_D2]
  change (2 + phi)⁻¹ ^ 2 * ∑ a : FibObj, ∑ b : FibObj, ∑ d : FibObj,
      (if fibAdm a b d = true then fibDim a * fibDim b else 0) = (3 + 4 * phi) / (2 + phi) ^ 2
  simp only [sum_fibObj, fibAdm, fibN, fibDim, reduceCtorEq, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, add_zero, zero_add]
  have hne := fib_two_plus_phi_ne
  field_simp [hne]; nlinarith [phi_sq]

/-- **Fibonacci `L(5; 1)` State-Sum (2-Tetrahedron Triangulation):** `Z_TV(Fib; L(5; 1)) = 1`. -/
theorem tvStateSum_fib_L5_1 : tvStateSum fibTVSixJ L5_1_twoTet = 1 := by
  rw [tvStateSum_L5_1_twoTet, fibTVSixJ_D2]
  have hsix : ∀ a b c d e f : FibObj, fibTVSixJ.sixJ a b c d e f =
      if fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d then
        match [a, b, c, d, e, f].count .tau with
        | 0 => 1 | 3 => (Real.sqrt phi)⁻¹ | 4 => phi⁻¹ | 5 => phi⁻¹ | _ => -(phi ^ 2)⁻¹
      else 0 := fibSixJ_eval
  simp_rw [hsix]
  change (2 + phi)⁻¹ * ∑ x : FibObj, ∑ y : FibObj, ∑ z : FibObj,
      fibDim x * fibDim y * fibDim z * _ = 1
  simp only [sum_fibObj, fibAdm, fibN, fibDim, List.count_cons, List.count_nil,
    reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_true, Bool.and_false,
    decide_true, decide_false, mul_one, one_mul, mul_zero, add_zero, zero_add]
  have hp := phi_ne_zero; have h2p := fib_two_plus_phi_ne
  field_simp [hp, h2p]; nlinarith [phi_sq]

/-- **Fibonacci `L(3; 1)` State-Sum (3-Tetrahedron Triangulation):**
`Z_TV(Fib; L(3; 1)) = (3 + 4φ) / (2 + φ)²`. -/
theorem tvStateSum_fib_L3_1 :
    tvStateSum fibTVSixJ L3_1_threeTet = (3 + 4 * phi) / (2 + phi) ^ 2 := by
  rw [tvStateSum_L3_1_threeTet, fibTVSixJ_D2]
  have hsix : ∀ a b c d e f : FibObj, fibTVSixJ.sixJ a b c d e f =
      if fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d then
        match [a, b, c, d, e, f].count .tau with
        | 0 => 1 | 3 => (Real.sqrt phi)⁻¹ | 4 => phi⁻¹ | 5 => phi⁻¹ | _ => -(phi ^ 2)⁻¹
      else 0 := fibSixJ_eval
  have hinner : ∀ a b : FibObj,
      ∑ c0 : FibObj, ∑ c1 : FibObj, ∑ c2 : FibObj,
        fibTVSixJ.qdim a * fibTVSixJ.qdim b * fibTVSixJ.qdim c0 * fibTVSixJ.qdim c1 * fibTVSixJ.qdim c2 *
          (fibTVSixJ.sixJ a c2 b c1 c0 c0 * fibTVSixJ.sixJ a c0 b c2 c1 c1 *
           fibTVSixJ.sixJ a c1 b c0 c2 c2) =
        match a, b with
        | .one, .one => 2
        | .one, .tau => phi
        | .tau, .one => phi
        | .tau, .tau => 1 + 2 * phi := by
    intro a b; simp_rw [hsix]
    change ∑ c0 : FibObj, ∑ c1 : FibObj, ∑ c2 : FibObj,
        fibDim a * fibDim b * fibDim c0 * fibDim c1 * fibDim c2 * _ = _
    have hp := phi_ne_zero
    cases a <;> cases b <;>
      (simp only [sum_fibObj, fibAdm, fibN, fibDim, List.count_cons, List.count_nil,
         reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_true, Bool.and_false,
         decide_true, decide_false, mul_one, one_mul, mul_zero,
         zero_mul, add_zero, zero_add]
       field_simp [hp]; try nlinarith [phi_sq])
  simp_rw [hinner, sum_fibObj]
  have h2p := fib_two_plus_phi_ne
  field_simp [h2p]; ring

/-- **Fibonacci 3-Torus `T³` State-Sum (6-Tetrahedron Kuhn Triangulation):**
`Z_TV(Fib; T³) = 4 = |I_Fib|²`, evaluated directly from the 6-tetrahedron state sum. -/
theorem tvStateSum_fib_T3 : tvStateSum fibTVSixJ T3_sixTet = 4 := by
  rw [tvStateSum_T3_sixTet, fibTVSixJ_D2]
  have hsix : ∀ a b c d e f : FibObj, fibTVSixJ.sixJ a b c d e f =
      if fibAdm a b e && fibAdm e c d && fibAdm b c f && fibAdm a f d then
        match [a, b, c, d, e, f].count .tau with
        | 0 => 1 | 3 => (Real.sqrt phi)⁻¹ | 4 => phi⁻¹ | 5 => phi⁻¹ | _ => -(phi ^ 2)⁻¹
      else 0 := fibSixJ_eval
  have hxyz : ∀ x y z : FibObj,
      ∑ xy : FibObj, ∑ yz : FibObj, ∑ xz : FibObj, ∑ xyz : FibObj,
        fibTVSixJ.qdim x * fibTVSixJ.qdim y * fibTVSixJ.qdim z * fibTVSixJ.qdim xy *
          fibTVSixJ.qdim yz * fibTVSixJ.qdim xz * fibTVSixJ.qdim xyz *
          (fibTVSixJ.sixJ x y z xyz xy yz * fibTVSixJ.sixJ x z y xyz xz yz *
           fibTVSixJ.sixJ y x z xyz xy xz * fibTVSixJ.sixJ y z x xyz yz xz *
           fibTVSixJ.sixJ z x y xyz xz xy * fibTVSixJ.sixJ z y x xyz yz xy) =
        match x, y, z with
        | .one, .one, .one => 1
        | .one, .one, .tau | .one, .tau, .one | .tau, .one, .one => 1
        | .one, .tau, .tau | .tau, .one, .tau | .tau, .tau, .one => 2
        | .tau, .tau, .tau => 4 * phi - 2 := by
    intro x y z; simp_rw [hsix]
    change ∑ xy : FibObj, ∑ yz : FibObj, ∑ xz : FibObj, ∑ xyz : FibObj,
        fibDim x * fibDim y * fibDim z * fibDim xy * fibDim yz * fibDim xz * fibDim xyz * _ = _
    have hp := phi_ne_zero; have hsp := fib_sqrt_phi_ne
    have hsq : Real.sqrt phi ^ 2 = phi := Real.sq_sqrt phi_pos.le
    have hphi3 : phi ^ 3 = 2 * phi + 1 := by nlinarith [phi_sq]
    have hphi4 : phi ^ 4 = 3 * phi + 2 := by nlinarith [phi_sq, hphi3]
    have hphi5 : phi ^ 5 = 5 * phi + 3 := by nlinarith [phi_sq, hphi4]
    cases x <;> cases y <;> cases z <;>
      (simp only [sum_fibObj, fibAdm, fibN, fibDim, List.count_cons, List.count_nil,
         reduceCtorEq, beq_iff_eq, ↓reduceIte, Bool.and_true, Bool.and_false,
         decide_true, decide_false, mul_one, one_mul, mul_zero,
         zero_mul, add_zero, zero_add]
       try (field_simp [hp, hsp]; rw [show Real.sqrt phi ^ 4 = phi ^ 2 by nlinarith [hsq]]; ring)
       try (field_simp [hp]; nlinarith [phi_sq, hphi3, hphi4, hphi5]))
  simp_rw [hxyz, sum_fibObj]
  have h2p := fib_two_plus_phi_ne
  field_simp [h2p]; ring

/-! ### 3. All-Genus `Σ_g × S¹` Verlinde & Turaev–Viro Formula -/

/-- Exact integer Verlinde conformal-block dimension `dim V_Fib(Σ_g)` (`1, 2, 5, 15, 50, …`):
for `g ≥ 1`, satisfies `a_g = (2 + φ)^{g-1} + (3 - φ)^{g-1}` and `a_{g+2} = 5 a_{g+1} - 5 a_g`. -/
def fibVerlindeNat : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 5
  | g + 3 => 5 * fibVerlindeNat (g + 2) - 5 * fibVerlindeNat (g + 1)

private lemma fibVerlindeNat_growth (n : ℕ) :
    2 * fibVerlindeNat (n + 1) ≤ fibVerlindeNat (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : fibVerlindeNat (m + 1 + 2) = 5 * fibVerlindeNat (m + 1 + 1) - 5 * fibVerlindeNat (m + 1) := rfl
    have heq : m + 1 + 1 = m + 2 := by omega
    rw [h1, heq] at *; omega

/-- Exact Binet-type formula `(fibVerlindeNat (n + 1) : ℝ) = (2 + φ)^n + (3 - φ)^n` for all `n`. -/
theorem fibVerlindeNat_closed_form (n : ℕ) :
    (fibVerlindeNat (n + 1) : ℝ) = (2 + phi) ^ n + (3 - phi) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [fibVerlindeNat]
    | 1 => simp [fibVerlindeNat]; ring
    | m + 2 =>
      have hge : 5 * fibVerlindeNat (m + 1) ≤ 5 * fibVerlindeNat (m + 2) := by
        have hg := fibVerlindeNat_growth m; omega
      have hrec : fibVerlindeNat (m + 3) = 5 * fibVerlindeNat (m + 2) - 5 * fibVerlindeNat (m + 1) := rfl
      rw [hrec, Nat.cast_sub hge, Nat.cast_mul, Nat.cast_mul, ih (m + 1) (by omega), ih m (by omega)]
      have hquad1 : (2 + phi) ^ 2 = 5 * (2 + phi) - 5 := by nlinarith [phi_sq]
      have hquad2 : (3 - phi) ^ 2 = 5 * (3 - phi) - 5 := by nlinarith [phi_sq]
      calc (5 : ℝ) * ((2 + phi) ^ (m + 1) + (3 - phi) ^ (m + 1)) -
              5 * ((2 + phi) ^ m + (3 - phi) ^ m)
          = (2 + phi) ^ m * (5 * (2 + phi) - 5) + (3 - phi) ^ m * (5 * (3 - phi) - 5) := by ring
        _ = (2 + phi) ^ m * (2 + phi) ^ 2 + (3 - phi) ^ m * (3 - phi) ^ 2 := by rw [hquad1, hquad2]
        _ = (2 + phi) ^ (m + 2) + (3 - phi) ^ (m + 2) := by ring

/-! ### 4. Modular Bridge & Exact Turaev–Viro–WRT Equivalence for Fibonacci -/

/-- Fibonacci `MTCModularData` bridged directly from `FibonacciMTCAndSymTFT.lean`. -/
noncomputable def fibModularData : MTCModularData FibObj where
  unit := .one
  S := fibS
  twist := fibTwist
  chiralPhase := Complex.exp (2 * Real.pi * Complex.I * (14 / 5 : ℂ) / 8)
  S_symm := fibS_symm
  S_star := fibS_star_eq
  S_sq := fibS_sq
  twist_unit := rfl
  twist_unitary := fun a => by
    cases a
    · simp [fibTwist]
    · rw [fibTwist_tau, star_pow, ← mul_pow, zeta10_mul_star, one_pow]
  chiralPhase_unitary := by
    rw [fib_central_charge_phase, star_mul', Complex.star_def, Complex.conj_I]
    have hs : (starRingEnd ℂ) zeta10 = star zeta10 := rfl
    rw [hs]
    calc Complex.I * zeta10 * (-Complex.I * star zeta10)
        = -(Complex.I * Complex.I) * (zeta10 * star zeta10) := by ring
      _ = 1 := by rw [Complex.I_mul_I, zeta10_mul_star]; ring
  modular_ST3 := fib_modular_ST3

/-- Exact identification of `fibModularData.drinfeldDouble` with `Z(Fib)` (`dfibS`, `dfibTwist`). -/
theorem fibDrinfeldDouble_eq_dfib :
    fibModularData.drinfeldDouble.S = dfibS ∧
    fibModularData.drinfeldDouble.twist = dfibTwist := by
  refine ⟨?_, rfl⟩
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [MTCModularData.drinfeldDouble, MTCModularData.kron, fibModularData, dfibS, fibKron,
    Matrix.of_apply, Matrix.map_apply, Complex.star_def]
  have hs : (starRingEnd ℂ) (fibS a₂ b₂) = star (fibS a₂ b₂) := rfl
  rw [hs, fibS_star_eq]

/-- **Exact All-Genus Verlinde & Turaev–Viro Theorem for `Fib`:**
`Z_WRT(Fib; Σ_g × S¹) = fibVerlindeNat g` and
`Z_WRT(Z(Fib); Σ_g × S¹) = ‖Z_WRT(Fib; Σ_g × S¹)‖² = (fibVerlindeNat g)²` for all `g : ℕ`. -/
theorem fib_verlinde_all_genus (g : ℕ) :
    fibModularData.verlindeDim g = (fibVerlindeNat g : ℂ) ∧
    fibModularData.drinfeldDouble.verlindeDim g = ((fibVerlindeNat g ^ 2 : ℕ) : ℂ) := by
  have h1 : fibModularData.verlindeDim g = (fibVerlindeNat g : ℂ) := by
    unfold MTCModularData.verlindeDim
    simp only [fibModularData, sum_fibObj, fibS_eval, mul_one]
    cases g with
    | zero =>
      simp only [fibVerlindeNat, Nat.cast_zero, mul_zero, sub_zero, zpow_two, Nat.cast_one]
      have hDne := fibTotalDim_ne_zero_C
      have hD2 : (fibTotalDim : ℂ) ^ 2 = 1 + (phi : ℂ) ^ 2 := by
        rw [fibTotalDim_sq_C]; unfold fibTotalDimSq; push_cast; ring
      field_simp [hDne]; linear_combination -hD2
    | succ n =>
      have hexp : (2 - 2 * ((n + 1 : ℕ) : ℤ)) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hD2 : (fibTotalDim : ℂ) ^ 2 = 2 + (phi : ℂ) := by
        rw [fibTotalDim_sq_C, fibTotalDimSq_eq]; push_cast; ring
      have hphinv : ((phi : ℂ) ^ 2)⁻¹ * (2 + (phi : ℂ)) = 3 - (phi : ℂ) := by
        have hp := phi_ne_zero_C; field_simp [hp]; linear_combination ((phi : ℂ) - 2) * phi_sq_C
      have hterm1 : ((1 / (fibTotalDim : ℂ)) ^ (2 * n))⁻¹ = (2 + (phi : ℂ)) ^ n := by
        rw [pow_mul, one_div, inv_pow, ← inv_pow, inv_inv, hD2]
      have hterm2 : ((1 / (fibTotalDim : ℂ) * (phi : ℂ)) ^ (2 * n))⁻¹ = (3 - (phi : ℂ)) ^ n := by
        rw [mul_pow, mul_inv, hterm1, pow_mul, ← inv_pow, mul_comm, ← mul_pow, hphinv]
      rw [hterm1, hterm2]
      exact_mod_cast (fibVerlindeNat_closed_form n).symm
  refine ⟨h1, ?_⟩
  rw [MTCModularData.verlindeDim_drinfeldDouble, h1, Nat.cast_pow]

/-- Explicit low-genus `TV(Fib)` sanity checks: `1, 4, 25, 225, 2500` at `g = 0, 1, 2, 3, 4`. -/
theorem fib_verlinde_benchmarks :
    fibVerlindeNat 0 ^ 2 = 1 ∧ fibVerlindeNat 1 ^ 2 = 4 ∧ fibVerlindeNat 2 ^ 2 = 25 ∧
    fibVerlindeNat 3 ^ 2 = 225 ∧ fibVerlindeNat 4 ^ 2 = 2500 := by decide

/-- Exact WRT moduli squared for Fibonacci across `S³`, `L(±1; 1)`, `S¹ × S²`, `ℝℙ³`, `L(3; 1)`, `L(5; 1)`. -/
theorem fib_wrt_normSq_eval :
    ‖fibModularData.wrt []‖ ^ 2 = (2 + phi)⁻¹ ∧
    ‖fibModularData.wrt [1]‖ ^ 2 = (2 + phi)⁻¹ ∧
    ‖fibModularData.wrt [-1]‖ ^ 2 = (2 + phi)⁻¹ ∧
    ‖fibModularData.wrt [0]‖ ^ 2 = 1 ∧
    ‖fibModularData.wrt [2]‖ ^ 2 = (3 + 4 * phi) / (2 + phi) ^ 2 ∧
    ‖fibModularData.wrt [3]‖ ^ 2 = (3 + 4 * phi) / (2 + phi) ^ 2 ∧
    ‖fibModularData.wrt [5]‖ ^ 2 = 1 := by
  have hS3 : ‖fibModularData.wrt []‖ ^ 2 = (2 + phi)⁻¹ := by
    rw [MTCModularData.wrt_S3]
    simp only [fibModularData, fibS_eval, mul_one, one_div]
    rw [norm_inv, Complex.norm_of_nonneg fibTotalDim_pos.le, inv_pow, fibTotalDim_sq, fibTotalDimSq_eq]
  have hch_norm : ‖fibModularData.chiralPhase‖ = 1 := by
    have hsq : ‖fibModularData.chiralPhase‖ ^ 2 = 1 := by
      have h1 := fibModularData.chiralPhase_unitary
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      exact_mod_cast h1
    nlinarith [norm_nonneg fibModularData.chiralPhase]
  have h1 : ‖fibModularData.wrt [1]‖ ^ 2 = (2 + phi)⁻¹ := by
    rw [MTCModularData.wrt_kirby_one, norm_mul, hch_norm, one_mul, hS3]
  have hm1 : ‖fibModularData.wrt [-1]‖ ^ 2 = (2 + phi)⁻¹ := by
    rw [MTCModularData.wrt_kirby_neg_one, norm_mul, norm_star, hch_norm, one_mul, hS3]
  have h0 : ‖fibModularData.wrt [0]‖ ^ 2 = 1 := by rw [MTCModularData.wrt_S1xS2]; norm_num
  have hD2 : (fibTotalDim : ℂ) ^ 2 = 2 + (phi : ℂ) := by
    rw [fibTotalDim_sq_C, fibTotalDimSq_eq]; push_cast; ring
  have h2_val : fibModularData.wrt [2] = (1 + (phi : ℂ) ^ 2 * (-zeta10 ^ 3)) / (2 + (phi : ℂ)) := by
    rw [MTCModularData.wrt_lens_single, sum_fibObj]
    change fibS .one .one ^ 2 * fibTwist .one ^ (2 : ℤ) + fibS .one .tau ^ 2 * fibTwist .tau ^ (2 : ℤ) = _
    rw [fibTwist_tau, fibS_eval, fibS_eval]
    simp only [fibTwist, one_zpow, mul_one]
    have hz8 : (zeta10 ^ 4) ^ (2 : ℤ) = -zeta10 ^ 3 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      linear_combination zeta10 ^ 3 * zeta10_pow_five
    rw [hz8, one_div, inv_pow, mul_pow, inv_pow, hD2]; ring
  have h3_val : fibModularData.wrt [3] = star (fibModularData.wrt [2]) := by
    rw [MTCModularData.wrt_lens_single, sum_fibObj, h2_val]
    change fibS .one .one ^ 2 * fibTwist .one ^ (3 : ℤ) + fibS .one .tau ^ 2 * fibTwist .tau ^ (3 : ℤ) = _
    rw [fibTwist_tau, fibS_eval, fibS_eval]
    simp only [fibTwist, one_zpow, mul_one]
    have hz12 : (zeta10 ^ 4) ^ (3 : ℤ) = -star (zeta10 ^ 3) := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, star_pow, zeta10_star]
      have hz := zeta10_ne_zero
      apply mul_right_cancel₀ (pow_ne_zero 3 hz)
      have hinv : zeta10⁻¹ ^ 3 * zeta10 ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hz, one_pow]
      rw [neg_mul, hinv]
      calc (zeta10 ^ 4) ^ 3 * zeta10 ^ 3 = (zeta10 ^ 5) ^ 3 := by ring
        _ = -1 := by rw [zeta10_pow_five]; ring
    have hsc : star ((1 + (phi : ℂ) ^ 2 * (-zeta10 ^ 3)) / (2 + (phi : ℂ))) =
        (1 + (phi : ℂ) ^ 2 * (-star (zeta10 ^ 3))) / (2 + (phi : ℂ)) := by simp
    rw [hz12, hsc, one_div, inv_pow, mul_pow, inv_pow, hD2]; ring
  have h2 : ‖fibModularData.wrt [2]‖ ^ 2 = (3 + 4 * phi) / (2 + phi) ^ 2 := by
    have hnsq : ((‖fibModularData.wrt [2]‖ ^ 2 : ℝ) : ℂ) = fibModularData.wrt [2] * star (fibModularData.wrt [2]) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcalc : fibModularData.wrt [2] * star (fibModularData.wrt [2]) =
        (((3 + 4 * phi) / (2 + phi) ^ 2 : ℝ) : ℂ) := by
      rw [h2_val]
      have hsc : star ((1 + (phi : ℂ) ^ 2 * (-zeta10 ^ 3)) / (2 + (phi : ℂ))) =
          (1 + (phi : ℂ) ^ 2 * (-star (zeta10 ^ 3))) / (2 + (phi : ℂ)) := by simp
      rw [hsc]
      have hz3s : zeta10 ^ 3 * star (zeta10 ^ 3) = 1 := by
        rw [star_pow, ← mul_pow, zeta10_mul_star, one_pow]
      have hz3sum : zeta10 ^ 3 + star (zeta10 ^ 3) = -(phi : ℂ)⁻¹ := by
        rw [star_pow, zeta10_star]
        have hz2 : zeta10 ^ 2 + zeta10⁻¹ ^ 2 = (phi : ℂ) ^ 2 - 2 := by
          linear_combination (zeta10 + zeta10⁻¹ + (phi : ℂ)) * zeta10_add_inv -
            2 * (mul_inv_cancel₀ zeta10_ne_zero)
        have h3eq : zeta10 ^ 3 + zeta10⁻¹ ^ 3 = (phi : ℂ) * (zeta10 ^ 2 + zeta10⁻¹ ^ 2) - (zeta10 + zeta10⁻¹) := by
          linear_combination (zeta10 ^ 2 + zeta10⁻¹ ^ 2) * zeta10_add_inv -
            (zeta10 + zeta10⁻¹) * mul_inv_cancel₀ zeta10_ne_zero
        have hinv : (phi : ℂ)⁻¹ = (phi : ℂ) - 1 := by exact_mod_cast phi_inv
        rw [h3eq, hz2, zeta10_add_inv, hinv]; linear_combination ((phi : ℂ) + 1) * phi_sq_C
      have h2pC : (2 + (phi : ℂ)) ≠ 0 := by exact_mod_cast fib_two_plus_phi_ne
      push_cast; field_simp [h2pC]
      have hnum : (1 + -((phi : ℂ) ^ 2 * zeta10 ^ 3)) * (1 + -((phi : ℂ) ^ 2 * star (zeta10 ^ 3))) =
          1 + (phi : ℂ) ^ 4 * (zeta10 ^ 3 * star (zeta10 ^ 3)) - (phi : ℂ) ^ 2 * (zeta10 ^ 3 + star (zeta10 ^ 3)) := by ring
      rw [hnum, hz3s, hz3sum]
      have hinv : (phi : ℂ)⁻¹ = (phi : ℂ) - 1 := by exact_mod_cast phi_inv
      rw [hinv]; linear_combination ((phi : ℂ) ^ 2 + 2 * (phi : ℂ) + 2) * phi_sq_C
    exact_mod_cast hnsq.trans hcalc
  have h3 : ‖fibModularData.wrt [3]‖ ^ 2 = (3 + 4 * phi) / (2 + phi) ^ 2 := by
    rw [h3_val, norm_star, h2]
  have h5 : ‖fibModularData.wrt [5]‖ ^ 2 = 1 := by
    have hv : fibModularData.wrt [5] = 1 := by
      rw [MTCModularData.wrt_lens_single, sum_fibObj]
      change fibS .one .one ^ 2 * fibTwist .one ^ (5 : ℤ) + fibS .one .tau ^ 2 * fibTwist .tau ^ (5 : ℤ) = 1
      rw [fibTwist_tau, fibS_eval, fibS_eval]
      simp only [fibTwist, one_zpow, mul_one]
      have hz20 : (zeta10 ^ 4) ^ (5 : ℤ) = 1 := by
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast]
        calc (zeta10 ^ 4) ^ 5 = (zeta10 ^ 5) ^ 4 := by ring
          _ = 1 := by rw [zeta10_pow_five]; ring
      rw [hz20, mul_one, one_div, inv_pow, mul_pow, inv_pow, hD2]
      have h2pC : (2 + (phi : ℂ)) ≠ 0 := by exact_mod_cast fib_two_plus_phi_ne
      field_simp [h2pC]; linear_combination phi_sq_C
    rw [hv]; norm_num
  exact ⟨hS3, h1, hm1, h0, h2, h3, h5⟩

/-- **Turaev–Viro–WRT Equivalence & Topological Separation on Checked Triangulations (Fibonacci):**
`Z_TV(Fib; M) = ‖Z_WRT(Fib; M)‖² = (Z_WRT(Fib ⊠ Fib̄; M)).re` across the seven checked
triangulations (`S³` [three triangulations, with exact `±1` Kirby framing cancellation],
`S¹ × S²`, `T³`, `ℝℙ³ = L(2; 1)`, `L(3; 1)`, and `L(5; 1)`), with strict separation
`Z_TV(S³) < Z_TV(ℝℙ³) < Z_TV(S¹ × S²) < Z_TV(T³)`. -/
theorem fib_tv_wrt_equivalence :
    (tvStateSum fibTVSixJ S3_fiveTet = ‖fibModularData.wrt []‖ ^ 2 ∧
     tvStateSum fibTVSixJ S3_fiveTet = ‖fibModularData.wrt [1]‖ ^ 2 ∧
     tvStateSum fibTVSixJ S3_fiveTet = ‖fibModularData.wrt [-1]‖ ^ 2 ∧
     ((tvStateSum fibTVSixJ S3_fiveTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.wrt []) ∧
    (tvStateSum fibTVSixJ S1xS2_twoTet = ‖fibModularData.wrt [0]‖ ^ 2 ∧
     ((tvStateSum fibTVSixJ S1xS2_twoTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.wrt [0]) ∧
    (tvStateSum fibTVSixJ T3_sixTet = (fibVerlindeNat 1 ^ 2 : ℝ) ∧
     ((tvStateSum fibTVSixJ T3_sixTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.verlindeDim 1) ∧
    (tvStateSum fibTVSixJ RP3_twoTet = ‖fibModularData.wrt [2]‖ ^ 2 ∧
     ((tvStateSum fibTVSixJ RP3_twoTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.wrt [2]) ∧
    (tvStateSum fibTVSixJ L3_1_threeTet = ‖fibModularData.wrt [3]‖ ^ 2 ∧
     ((tvStateSum fibTVSixJ L3_1_threeTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.wrt [3]) ∧
    (tvStateSum fibTVSixJ L5_1_twoTet = ‖fibModularData.wrt [5]‖ ^ 2 ∧
     ((tvStateSum fibTVSixJ L5_1_twoTet : ℝ) : ℂ) = fibModularData.drinfeldDouble.wrt [5]) ∧
    (tvStateSum fibTVSixJ S3_fiveTet < tvStateSum fibTVSixJ RP3_twoTet ∧
     tvStateSum fibTVSixJ RP3_twoTet < tvStateSum fibTVSixJ S1xS2_twoTet ∧
     tvStateSum fibTVSixJ S1xS2_twoTet < tvStateSum fibTVSixJ T3_sixTet) := by
  have ⟨_, _, hS3, _⟩ := tvStateSum_fib_S3
  have ⟨wS3, w1, wm1, w0, w2, w3, w5⟩ := fib_wrt_normSq_eval
  have hT3 := tvStateSum_fib_T3
  have hRP3 := tvStateSum_fib_RP3
  have hS1 := tvStateSum_fib_S1xS2
  have hL3 := tvStateSum_fib_L3_1
  have hL5 := tvStateSum_fib_L5_1
  have hsep1 : (2 + phi)⁻¹ < (3 + 4 * phi) / (2 + phi) ^ 2 := by
    rw [inv_eq_one_div, div_lt_div_iff₀ fib_two_plus_phi_pos (sq_pos_of_pos fib_two_plus_phi_pos)]
    nlinarith [phi_gt_one]
  have hsep2 : (3 + 4 * phi) / (2 + phi) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos fib_two_plus_phi_pos)]
    nlinarith [phi_sq, phi_gt_one]
  refine ⟨⟨by rw [hS3, wS3], by rw [hS3, w1], by rw [hS3, wm1],
      by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hS3, wS3]⟩,
    ⟨by rw [hS1, w0], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hS1, w0]⟩,
    ⟨by rw [hT3]; norm_num [fibVerlindeNat],
      by rw [(fib_verlinde_all_genus 1).2, hT3]; norm_num [fibVerlindeNat]⟩,
    ⟨by rw [hRP3, w2], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hRP3, w2]⟩,
    ⟨by rw [hL3, w3], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hL3, w3]⟩,
    ⟨by rw [hL5, w5], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hL5, w5]⟩,
    ⟨by rw [hS3, hRP3]; exact hsep1, by rw [hRP3, hS1]; exact hsep2, by rw [hS1, hT3]; norm_num⟩⟩

end EverythingIsALie.TQFT.TuraevViro3D
