/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdHodgeDuality

/-!
# Exact Dual Integer Gaussian Expansion for Cold-BC 4D `ℤ_N` Villain Wilson Loops

Proves the exact Fourier dual `ZMod N` and lifted integer Gaussian representations of the cold-BC
4D `ℤ_N` Villain Wilson-loop expectation `znColdWilsonExpectRe L N β J` for every `N ≥ 1`, `β > 0`,
finite box `Λ_{L+1}`, and cold-interior 1-current `J : ColdIntCell L 1 → ZMod N`:

1. `znColdWilsonExpectRe_eq_dual_zmod`: exact dual `ZMod N` sum over `r : ColdIntCell L 2 → ZMod N`
   obeying `d₁* (extendColdZero r) = -J` on all interior links `ColdIntCell L 1`.
2. `znColdWilsonExpectRe_eq_dual_int`: exact lifted integer Gaussian ratio of
   `exp(-‖extendColdZero m‖₂² / (2β))` over `m : ColdIntCell L 2 → ℤ` obeying
   `d₁* (extendColdZero m) ≡ -J (mod N)` on `ColdIntCell L 1`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

private lemma prod_sum_pi_zmod {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N]
    (f : α → ZMod N → ℂ) :
    (∏ q : α, ∑ r : ZMod N, f q r) = ∑ r : α → ZMod N, ∏ q : α, f q (r q) :=
  Fintype.prod_sum f

private lemma sum_pi_znChar_eq_ite {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N]
    (c : α → ZMod N) :
    (∑ B : α → ZMod N, ∏ e : α, znChar N (c e) (B e)) =
      if ∀ e : α, c e = 0 then (N : ℂ) ^ Fintype.card α else 0 := by
  rw [← Fintype.prod_sum (fun e b => znChar N (c e) b)]
  simp_rw [sum_znChar]
  by_cases h : ∀ e : α, c e = 0
  · rw [if_pos h]
    calc ∏ e : α, (if c e = 0 then (N : ℂ) else 0) = ∏ _e : α, (N : ℂ) :=
          Finset.prod_congr rfl fun e _ => if_pos (h e)
      _ = (N : ℂ) ^ Fintype.card α := by simp
  · rw [if_neg h]; push Not at h; obtain ⟨e₀, he₀⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ e₀) (if_neg he₀)

private lemma sum_comm_mul_pull {α β : Type*} [Fintype α] [Fintype β]
    (c : ℂ) (u : α → ℂ) (v : β → ℂ) (K : α → β → ℂ) :
    (∑ a : α, u a * (c * ∑ b : β, v b * K a b)) =
      c * ∑ b : β, v b * ∑ a : α, u a * K a b := by
  have h1 : ∀ a : α, u a * (c * ∑ b : β, v b * K a b) = ∑ b : β, c * (v b * (u a * K a b)) := fun a => by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]

private lemma sum_extendColdZero_left {R : Type*} [CommRing R] (L : Fin 4 → ℕ) (k : ℕ)
    (u : ColdIntCell L k → R) (v : BCochain R (boxDualL L) k) :
    bDot R (extendColdZero R L u) v = ∑ c : ColdIntCell L k, u c * v c.1 := by
  unfold bDot
  have hFilt : (∑ p : BoxCell (boxDualL L) k, extendColdZero R L u p * v p) =
      ∑ p ∈ (Finset.univ : Finset (BoxCell (boxDualL L) k)).filter (IsColdIntCell L),
        extendColdZero R L u p * v p := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases hp : IsColdIntCell L p <;> simp [extendColdZero, hp]
  rw [hFilt, Finset.sum_subtype (p := IsColdIntCell L) (Finset.univ.filter (IsColdIntCell L)) (fun _ => by simp)]
  exact Finset.sum_congr rfl fun c _ => by simp [extendColdZero, c.2]

private lemma coldInt_bDot_bd_eq_bdAdj (L : Fin 4 → ℕ) (N : ℕ)
    (r : ColdIntCell L 2 → ZMod N) (B : ColdIntCell L 1 → ZMod N) :
    (∑ q : ColdIntCell L 2,
        r q * bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1) =
      ∑ e : ColdIntCell L 1,
        B e * bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 := by
  rw [← sum_extendColdZero_left L 2 r (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B)),
    ← sum_extendColdZero_left L 1 B (bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r))]
  have hComm : bDot (ZMod N) (extendColdZero (ZMod N) L r)
        (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B)) =
      bDot (ZMod N) (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B))
        (extendColdZero (ZMod N) L r) := by
    unfold bDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hComm, bDot_bd_eq_bdAdj (ZMod N)]

private lemma prod_znChar_eq_sum {α : Type*} [Fintype α] [DecidableEq α] (N : ℕ) [NeZero N]
    (u v : α → ZMod N) :
    (∏ i : α, znChar N (u i) (v i)) = znChar N 1 (∑ i : α, u i * v i) := by
  have hOne : ∀ i : α, znChar N (u i) (v i) = znChar N 1 (u i * v i) := fun i => by
    rw [← znChar_mul_left N 1 (u i) (v i), one_mul]
  simp_rw [hOne]
  have hS : ∀ s : Finset α, (∏ i ∈ s, znChar N 1 (u i * v i)) = znChar N 1 (∑ i ∈ s, u i * v i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [znChar_zero_right]
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, znChar_add_right]
  exact hS Finset.univ

private lemma sum_znColdWilson_mul_plaqChar (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (J : ColdIntCell L 1 → ZMod N) (r : ColdIntCell L 2 → ZMod N) :
    (∑ B : ColdIntCell L 1 → ZMod N,
        (∏ e : ColdIntCell L 1, znChar N (J e) (B e)) *
          ∏ q : ColdIntCell L 2,
            znChar N (r q) (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1)) =
      if ∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = -J e
      then (N : ℂ) ^ Fintype.card (ColdIntCell L 1) else 0 := by
  have hB : ∀ B : ColdIntCell L 1 → ZMod N,
      (∏ e : ColdIntCell L 1, znChar N (J e) (B e)) *
        (∏ q : ColdIntCell L 2,
          znChar N (r q) (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1)) =
      ∏ e : ColdIntCell L 1,
        znChar N (J e + bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1) (B e) := fun B => by
    rw [prod_znChar_eq_sum N J B,
      prod_znChar_eq_sum N r (fun q => bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1),
      prod_znChar_eq_sum N (fun e => J e + bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1) B,
      ← znChar_add_right, coldInt_bDot_bd_eq_bdAdj L N r B, ← Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun e _ => by ring
  simp_rw [hB]
  rw [sum_pi_znChar_eq_ite N
    (fun e : ColdIntCell L 1 => J e + bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1)]
  congr 1; exact propext ⟨fun h e => eq_neg_of_add_eq_zero_right (h e), fun h e => by rw [h e, add_neg_cancel]⟩

private lemma sum_mul_ite_const {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (c : ℂ) (f : α → ℝ) :
    (∑ r : α, (f r : ℂ) * if P r then c else 0) =
      c * ((∑ r ∈ Finset.univ.filter P, f r : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring

private lemma znColdWilsonNum_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (J : ColdIntCell L 1 → ZMod N) :
    (∑ B : ColdIntCell L 1 → ZMod N,
      (∏ e : ColdIntCell L 1, znChar N (J e) (B e)) * (znColdDualWeight L N β B : ℂ)) =
      (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (ColdIntCell L 2) : ℝ) : ℂ) *
        ((N : ℂ) ^ Fintype.card (ColdIntCell L 1)) *
        ((∑ r ∈ (Finset.univ : Finset (ColdIntCell L 2 → ZMod N)).filter (fun r =>
            ∀ e : ColdIntCell L 1,
              bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = -J e),
          ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q) : ℝ) : ℂ) := by
  have hExpand : ∀ B : ColdIntCell L 1 → ZMod N,
      (znColdDualWeight L N β B : ℂ) =
        (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (ColdIntCell L 2) : ℝ) : ℂ) *
          ∑ r : ColdIntCell L 2 → ZMod N,
            ((∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q) : ℝ) : ℂ) *
              ∏ q : ColdIntCell L 2,
                znChar N (r q) (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1) := fun B => by
    unfold znColdDualWeight; rw [Complex.ofReal_prod]
    simp_rw [znVillainWeight_fourier_self_duality (N := N) hβ, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, ← Complex.ofReal_pow]
    congr 1
    rw [prod_sum_pi_zmod N (fun (q : ColdIntCell L 2) (r : ZMod N) =>
      (znVillainWeight N (znDualBeta N β) r : ℂ) *
        znChar N r (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1))]
    exact Finset.sum_congr rfl fun r _ => by rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  simp_rw [hExpand]
  rw [sum_comm_mul_pull
    (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (ColdIntCell L 2) : ℝ) : ℂ)
    (fun B : ColdIntCell L 1 → ZMod N => ∏ e : ColdIntCell L 1, znChar N (J e) (B e))
    (fun r : ColdIntCell L 2 → ZMod N => ((∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q) : ℝ) : ℂ))
    (fun B r => ∏ q : ColdIntCell L 2,
      znChar N (r q) (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1))]
  simp_rw [sum_znColdWilson_mul_plaqChar L N J]
  rw [sum_mul_ite_const (fun r : ColdIntCell L 2 → ZMod N =>
      ∀ e : ColdIntCell L 1, bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = -J e)
    ((N : ℂ) ^ Fintype.card (ColdIntCell L 1))
    (fun r => ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)), ← mul_assoc]

/-- **Exact Cold-BC Dual `ZMod N` Ratio (`∀ N ≥ 1`, `∀ β > 0`):** -/
theorem znColdWilsonExpectRe_eq_dual_zmod (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (J : ColdIntCell L 1 → ZMod N) :
    znColdWilsonExpectRe L N β J =
      (∑ r ∈ (Finset.univ : Finset (ColdIntCell L 2 → ZMod N)).filter (fun r =>
          ∀ e : ColdIntCell L 1,
            bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = -J e),
        ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) /
      (∑ r ∈ (Finset.univ : Finset (ColdIntCell L 2 → ZMod N)).filter (fun r =>
          ∀ e : ColdIntCell L 1,
            bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = 0),
        ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) := by
  have hNum := znColdWilsonNum_eq_dual_zmod L N hβ J
  have hDen0 := znColdWilsonNum_eq_dual_zmod L N hβ 0
  have hW0 : ∀ B : ColdIntCell L 1 → ZMod N, (∏ e : ColdIntCell L 1, znChar N (0 : ZMod N) (B e)) = 1 :=
    fun B => Finset.prod_eq_one fun _ _ => znChar_zero_left N _
  simp only [Pi.zero_apply, hW0, one_mul, neg_zero] at hDen0
  have hDen : ((∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B : ℝ) : ℂ) =
      ∑ B : ColdIntCell L 1 → ZMod N, (znColdDualWeight L N β B : ℂ) := Complex.ofReal_sum _ _
  have hPre : (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (ColdIntCell L 2) : ℝ) : ℂ) *
      ((N : ℂ) ^ Fintype.card (ColdIntCell L 1)) ≠ 0 := by
    have h1 : Real.sqrt (1 / (2 * Real.pi * β)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ h1)) (pow_ne_zero _ h2)
  have hExp : znColdWilsonExpect L N β J =
      (((∑ r ∈ (Finset.univ : Finset (ColdIntCell L 2 → ZMod N)).filter (fun r =>
          ∀ e : ColdIntCell L 1,
            bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = -J e),
        ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) /
      (∑ r ∈ (Finset.univ : Finset (ColdIntCell L 2 → ZMod N)).filter (fun r =>
          ∀ e : ColdIntCell L 1,
            bdAdj (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L r) e.1 = 0),
        ∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) : ℝ) : ℂ) := by
    unfold znColdWilsonExpect; rw [hNum, hDen, hDen0, Complex.ofReal_div]
    exact mul_div_mul_left _ _ hPre
  unfold znColdWilsonExpectRe; rw [hExp, Complex.ofReal_re]

lemma extendColdZero_intToZMod (L : Fin 4 → ℕ) (N : ℕ) (m : ColdIntCell L 2 → ℤ) :
    intToZModCochain N (extendColdZero ℤ L m) = extendColdZero (ZMod N) L (fun q => (m q : ZMod N)) := by
  ext p; simp only [intToZModCochain, extendColdZero]
  by_cases hp : IsColdIntCell L p <;> simp [hp]

lemma extendColdZero_injective (R : Type*) [Zero R] (L : Fin 4 → ℕ) (k : ℕ) :
    Function.Injective (extendColdZero R L (k := k)) := fun f g h => funext fun c => by
  have hc := congrFun h c.1; simp only [extendColdZero, dif_pos c.2] at hc; exact hc

private lemma tsum_subtype_filter_finset_cold {α β : Type*} [DecidableEq β]
    (w : α → ℝ) (g : α → β) (S : Finset β) (hSum : Summable w) (hw0 : ∀ a, 0 ≤ w a) :
    (∑ b ∈ S, ∑' a : { a : α // g a = b }, w a.1) = ∑' a : { a : α // g a ∈ S }, w a.1 := by
  have hInd : ∀ (P : α → Prop) [DecidablePred P],
      (∑' a : { a : α // P a }, w a.1) = ∑' a : α, if P a then w a else 0 := fun P _ => by
    change ∑' a : ↑{ x : α | P x }, w a.1 = _
    rw [tsum_subtype { x : α | P x } w]; exact tsum_congr fun a => by simp [Set.indicator]
  rw [hInd (fun a => g a ∈ S)]
  have hF : ∀ b : β, (∑' a : { a : α // g a = b }, w a.1) = ∑' a : α, if g a = b then w a else 0 :=
    fun b => hInd (fun a => g a = b)
  simp_rw [hF]
  rw [← Summable.tsum_finsetSum (s := S) (f := fun b a => if g a = b then w a else 0) fun b _ =>
    hSum.of_norm_bounded (f := fun a => if g a = b then w a else 0) fun a => by
      split_ifs <;> simp [Real.norm_eq_abs, abs_of_nonneg (hw0 a), hw0 a]]
  refine tsum_congr fun a => ?_
  by_cases ha : g a ∈ S
  · rw [if_pos ha, Finset.sum_eq_single (g a) (fun b _ hne => if_neg hne.symm) (fun h => absurd ha h), if_pos rfl]
  · rw [if_neg ha]; exact Finset.sum_eq_zero fun b hb => if_neg fun h : g a = b => ha (by rwa [h])

private lemma tsum_subtype_congr_iff {α : Type*} {P Q : α → Prop}
    (hPQ : ∀ a, P a ↔ Q a) (f : α → ℝ) :
    (∑' a : { a : α // P a }, f a.1) = ∑' a : { a : α // Q a }, f a.1 :=
  (Equiv.subtypeEquivRight hPQ).tsum_eq (fun a : { a : α // Q a } => f a.1)

/-- **Exact Cold-BC Dual Integer Gaussian Expansion (`∀ N ≥ 1`, `∀ β > 0`):** -/
theorem znColdWilsonExpectRe_eq_dual_int (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (J : ColdIntCell L 1 → ZMod N) :
    znColdWilsonExpectRe L N β J =
      (∑' m : { m : ColdIntCell L 2 → ℤ // ∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) (boxDualL L) 1 (intToZModCochain N (extendColdZero ℤ L m)) e.1 = -J e },
        Real.exp (-((bDot ℤ (extendColdZero ℤ L m.1) (extendColdZero ℤ L m.1) : ℝ) / (2 * β)))) /
      (∑' m : { m : ColdIntCell L 2 → ℤ // ∀ e : ColdIntCell L 1,
          bdAdj (ZMod N) (boxDualL L) 1 (intToZModCochain N (extendColdZero ℤ L m)) e.1 = 0 },
        Real.exp (-((bDot ℤ (extendColdZero ℤ L m.1) (extendColdZero ℤ L m.1) : ℝ) / (2 * β)))) := by
  rw [znColdWilsonExpectRe_eq_dual_zmod L N hβ J]
  have hNpos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let wC : (ColdIntCell L 2 → ℤ) → ℝ := fun m =>
    Real.exp (-((bDot ℤ (extendColdZero ℤ L m) (extendColdZero ℤ L m) : ℝ) / (2 * β)))
  have hSumW : Summable wC :=
    (summable_dual_m_weight (boxDualL L) hβ).comp_injective (extendColdZero_injective ℤ L 2)
  let red : (ColdIntCell L 2 → ℤ) → (ColdIntCell L 2 → ZMod N) := fun m q => (m q : ZMod N)
  have hFiber : ∀ r : ColdIntCell L 2 → ZMod N,
      (∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) =
        ∑' m : { m : ColdIntCell L 2 → ℤ // red m = r }, wC m.1 := fun r => by
    have hDualExp : ∀ (a : ZMod N) (k : ℤ),
        Real.exp (-(znDualBeta N β / 2) * (znAngle N a - 2 * Real.pi * (k : ℝ)) ^ 2) =
          Real.exp (-(((((a.val : ℤ) - (N : ℤ) * k : ℤ) : ℝ) ^ 2) / (2 * β))) := fun a k => by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      congr 1; unfold znDualBeta znAngle; push_cast
      field_simp [hNne, Real.pi_ne_zero, hβ.ne']; ring
    have hSingle : ∀ q : ColdIntCell L 2,
        znVillainWeight N (znDualBeta N β) (r q) =
          ∑' k : ℤ, Real.exp (-(((((r q).val : ℤ) - (N : ℤ) * k : ℤ) : ℝ) ^ 2 / (2 * β))) := fun q => by
      unfold znVillainWeight
      rw [show villainWeightU1 (znDualBeta N β) (znToU1 N (r q)) =
          villainWeight (znDualBeta N β) (znAngle N (r q)) from villainWeightU1_coe _ _, villainWeight]
      exact tsum_congr fun k => hDualExp (r q) k
    have hSumSingle : ∀ q : ColdIntCell L 2,
        Summable (fun k : ℤ => ‖(Real.exp (-(((((r q).val : ℤ) - (N : ℤ) * k : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ)‖) := fun q => by
      refine (summable_villainWeight (znDualBeta_pos (N := N) hβ) (znAngle N (r q))).congr fun k => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← hDualExp (r q) k]
    have hProdC := (prod_tsum_eq_tsum_pi_int (fun (q : ColdIntCell L 2) (k : ℤ) =>
      (Real.exp (-(((((r q).val : ℤ) - (N : ℤ) * k : ℤ) : ℝ) ^ 2 / (2 * β))) : ℂ)) hSumSingle).2
    have hProdR : (∏ q : ColdIntCell L 2, znVillainWeight N (znDualBeta N β) (r q)) =
        ∑' k : ColdIntCell L 2 → ℤ,
          ∏ q : ColdIntCell L 2, Real.exp (-(((((r q).val : ℤ) - (N : ℤ) * k q : ℤ) : ℝ) ^ 2 / (2 * β))) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_prod, Complex.ofReal_tsum]
      simp_rw [hSingle, Complex.ofReal_tsum]
      rw [hProdC]; exact tsum_congr fun k => (Complex.ofReal_prod _ _).symm
    let eqv : (ColdIntCell L 2 → ℤ) ≃ { m : ColdIntCell L 2 → ℤ // red m = r } :=
      { toFun := fun k => ⟨fun q => ((r q).val : ℤ) - (N : ℤ) * k q, funext fun q => by simp [red]⟩
        invFun := fun m q => -(m.1 q / (N : ℤ))
        left_inv := fun k => funext fun q => by
          change -((((r q).val : ℤ) - (N : ℤ) * k q) / (N : ℤ)) = k q
          rw [show ((r q).val : ℤ) - (N : ℤ) * k q = ((r q).val : ℤ) + (-k q) * (N : ℤ) by ring,
            Int.add_mul_ediv_right _ _ (ne_of_gt hNpos),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (r q).val_lt)]; ring
        right_inv := fun ⟨m, hm⟩ => Subtype.ext (funext fun q => by
          change ((r q).val : ℤ) - (N : ℤ) * -(m q / (N : ℤ)) = m q
          have hq : (m q : ZMod N) = r q := congrFun hm q
          rw [← hq, ZMod.val_intCast]; linarith [Int.mul_ediv_add_emod (m q) (N : ℤ)]) }
    rw [hProdR, ← eqv.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [← Real.exp_sum]; dsimp only [wC, eqv, Equiv.coe_fn_mk]; congr 1
    let u : ColdIntCell L 2 → ℤ := fun q => ((r q).val : ℤ) - (N : ℤ) * k q
    have hDotEq : bDot ℤ (extendColdZero ℤ L u) (extendColdZero ℤ L u) =
        ∑ q : ColdIntCell L 2, u q * u q := by
      rw [sum_extendColdZero_left L 2 u (extendColdZero ℤ L u)]
      exact Finset.sum_congr rfl fun q _ => by simp [extendColdZero, q.2]
    change ∑ x : ColdIntCell L 2, -((u x : ℝ) ^ 2 / (2 * β)) =
      -((bDot ℤ (extendColdZero ℤ L u) (extendColdZero ℤ L u) : ℝ) / (2 * β))
    rw [hDotEq, Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by push_cast; ring
  simp_rw [hFiber]
  rw [tsum_subtype_filter_finset_cold wC red _ hSumW (fun _ => (Real.exp_pos _).le),
    tsum_subtype_filter_finset_cold wC red _ hSumW (fun _ => (Real.exp_pos _).le)]
  congr 1
  · exact tsum_subtype_congr_iff (fun m => by
      rw [Finset.mem_filter]; refine ⟨fun h e => ?_, fun h => ⟨Finset.mem_univ _, fun e => ?_⟩⟩
      · rw [extendColdZero_intToZMod L N m]; exact h.2 e
      · rw [← extendColdZero_intToZMod L N m]; exact h e) wC
  · exact tsum_subtype_congr_iff (fun m => by
      rw [Finset.mem_filter]; refine ⟨fun h e => ?_, fun h => ⟨Finset.mem_univ _, fun e => ?_⟩⟩
      · rw [extendColdZero_intToZMod L N m]; exact h.2 e
      · rw [← extendColdZero_intToZMod L N m]; exact h e) wC

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
