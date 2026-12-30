/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdHodgeDuality

/-!
# Box Cell Counts, Universal Fourier-Positivity Shift Bound & Free/Cold Box Sandwich

1. **Exact Box Cell Counts & Volume Asymptotics (`card_boxCell`, `tendsto_card_boxCell_div_vol`):**
   `Fintype.card (BoxCell L k) / ∏ μ, L μ → Nat.choose 4 k` (`1, 4, 6, 4, 1`) along any growing
   4D box sequence `LSeq k` (`∀ μ, LSeq k μ → ∞`).
2. **Universal Fourier-Positivity Shift Bound (`sum_linear_shifted_le`):**
   For ANY finite index sets `α, β`, any `ZMod N`-linear map `d : (α → ZMod N) →ₗ (β → ZMod N)`,
   any `β_coup > 0`, and any shift `D : β → ZMod N`:
   `∑ B, ∏ q, W_N(β_coup, d B q + D q) ≤ ∑ B, ∏ q, W_N(β_coup, d B q)`.
   Specializes immediately to `sum_coldDual_shifted_le` and `znColdThooftExpect_le_one` (and to
   periodic 4-torus twists in `ZN4DFreeEnergyDuality.lean`).
3. **Exact Free-BC vs Cold-BC Box Sandwich (`znFreeZ_coldDualZ_sandwich`):**
   Explicit boundary-surface prefactors relating `znFreeZ (boxDualL L) N β` and `znColdDualZ L N β`
   at the same coupling `β > 0`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real BigOperators
open Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Exact Box Cell Counts & Asymptotic Ratios -/

section CellCounts

/-- Exact cardinality formula `|BoxCell L k| = ∑_{I : Dir k} ∏_μ (if μ ∈ I then L μ - 1 else L μ)`. -/
lemma card_boxCell (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (k : ℕ) :
    Fintype.card (BoxCell L k) =
      ∑ I : Dir k, ∏ μ : Fin 4, if μ ∈ I.1 then L μ - 1 else L μ := by
  let eqv : BoxCell L k ≃ Σ I : Dir k, ∀ μ : Fin 4, Fin (if μ ∈ I.1 then L μ - 1 else L μ) :=
    { toFun := fun c => ⟨c.1.1, fun μ =>
        if h : μ ∈ c.1.1.1 then
          ⟨(c.1.2 μ).val, by rw [if_pos h]; have := c.2 μ h; omega⟩
        else
          ⟨(c.1.2 μ).val, by rw [if_neg h]; exact (c.1.2 μ).isLt⟩⟩
      invFun := fun ⟨I, x⟩ =>
        ⟨(I, fun μ => ⟨(x μ).val, by have hx := (x μ).isLt; split_ifs at hx <;> omega⟩),
          fun μ hμ => by
            dsimp only at hμ ⊢
            have hx := (x μ).isLt
            simp only [if_pos hμ] at hx
            have := Nat.pos_of_ne_zero (NeZero.ne (L μ)); omega⟩
      left_inv := fun c => boxCell_ext rfl fun μ => by by_cases h : μ ∈ c.1.1.1 <;> simp [h]
      right_inv := fun ⟨I, x⟩ => Sigma.ext rfl (heq_of_eq (funext fun μ => Fin.ext (by
        by_cases h : μ ∈ I.1 <;> simp [h]))) }
  rw [Fintype.card_congr eqv, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun I _ => by rw [Fintype.card_pi]; simp

lemma card_boxCell_le_choose_mul_vol (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (k : ℕ) :
    Fintype.card (BoxCell L k) ≤ Nat.choose 4 k * ∏ μ : Fin 4, L μ := by
  rw [card_boxCell L k]
  calc ∑ I : Dir k, ∏ μ : Fin 4, (if μ ∈ I.1 then L μ - 1 else L μ)
      ≤ ∑ _I : Dir k, ∏ μ : Fin 4, L μ := Finset.sum_le_sum fun I _ =>
        Finset.prod_le_prod' fun μ _ => by split_ifs <;> [exact Nat.sub_le _ _; exact le_rfl]
    _ = Fintype.card (Dir k) * ∏ μ : Fin 4, L μ := by simp
    _ = Nat.choose 4 k * ∏ μ : Fin 4, L μ := by rw [card_dir]

/-- Asymptotic cell-count ratio `|BoxCell (LSeq k) m| / ∏ μ, LSeq k μ → Nat.choose 4 m`. -/
lemma tendsto_card_boxCell_div_vol (m : ℕ) (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => (Fintype.card (BoxCell (LSeq k) m) : ℝ) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds (Nat.choose 4 m : ℝ)) := by
  have hEv1 : ∀ᶠ k in atTop, ∀ μ : Fin 4, 1 ≤ LSeq k μ := by
    filter_upwards [(hGrow 0).eventually_ge_atTop 1, (hGrow 1).eventually_ge_atTop 1,
      (hGrow 2).eventually_ge_atTop 1, (hGrow 3).eventually_ge_atTop 1] with k c0 c1 c2 c3 μ
    fin_cases μ <;> assumption
  have hTerm : ∀ I : Dir m, Tendsto (fun k =>
      (∏ μ : Fin 4, (if μ ∈ I.1 then ((LSeq k μ - 1 : ℕ) : ℝ) else (LSeq k μ : ℝ))) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds 1) := fun I => by
    have hCoord : ∀ μ : Fin 4, Tendsto (fun k =>
        (if μ ∈ I.1 then ((LSeq k μ - 1 : ℕ) : ℝ) else (LSeq k μ : ℝ)) / (LSeq k μ : ℝ))
        atTop (nhds 1) := fun μ => by
      by_cases hμ : μ ∈ I.1
      · simp only [if_pos hμ]
        have h1 : Tendsto (fun k => (1 : ℝ) - 1 / (LSeq k μ : ℝ)) atTop (nhds 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow μ)))
        refine h1.congr' ?_
        filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        have hpos : (LSeq k μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [hpos]
      · simp only [if_neg hμ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
        exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
    have hP : Tendsto (fun k => ∏ μ : Fin 4,
        ((if μ ∈ I.1 then ((LSeq k μ - 1 : ℕ) : ℝ) else (LSeq k μ : ℝ)) / (LSeq k μ : ℝ)))
        atTop (nhds 1) := by
      simpa only [Finset.prod_const_one] using tendsto_finsetProd Finset.univ fun μ _ => hCoord μ
    exact hP.congr fun k => by rw [Finset.prod_div_distrib]
  have hSum : Tendsto (fun k => ∑ I : Dir m,
      (∏ μ : Fin 4, (if μ ∈ I.1 then ((LSeq k μ - 1 : ℕ) : ℝ) else (LSeq k μ : ℝ))) /
        (∏ μ : Fin 4, (LSeq k μ : ℝ))) atTop (nhds (Nat.choose 4 m : ℝ)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Dir m)) fun I _ => hTerm I
    simpa only [Finset.sum_const, Finset.card_univ, card_dir, nsmul_eq_mul, mul_one] using h
  refine hSum.congr' ?_
  filter_upwards [hEv1] with k hk
  have : ∀ ν : Fin 4, NeZero (LSeq k ν) := fun ν => ⟨by have := hk ν; omega⟩
  rw [card_boxCell (LSeq k) m, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Nat.cast_prod]; congr 1; exact Finset.prod_congr rfl fun μ _ => by split_ifs <;> rfl

lemma tendsto_vol_ratio_succ (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ μ : Fin 4, Tendsto (fun k => LSeq k μ) atTop atTop) :
    Tendsto (fun k => (∏ μ : Fin 4, ((LSeq k μ + 1 : ℕ) : ℝ)) / (∏ μ : Fin 4, (LSeq k μ : ℝ)))
      atTop (nhds 1) := by
  have hCoord : ∀ μ : Fin 4, Tendsto (fun k => ((LSeq k μ + 1 : ℕ) : ℝ) / (LSeq k μ : ℝ)) atTop (nhds 1) := fun μ => by
    have h1 : Tendsto (fun k => (1 : ℝ) + 1 / (LSeq k μ : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow μ)))
    refine h1.congr' ?_
    filter_upwards [(hGrow μ).eventually_ge_atTop 1] with k hk
    have hpos : (LSeq k μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_add, Nat.cast_one]; field_simp [hpos]
  simpa only [Finset.prod_div_distrib, Finset.prod_const_one] using
    tendsto_finsetProd (Finset.univ : Finset (Fin 4)) fun μ _ => hCoord μ

end CellCounts

/-! ### 2. Universal Polymorphic Fourier-Positivity Shift Bound -/

section UniversalShiftBound

private lemma prod_znChar_dot {γ : Type*} [Fintype γ] {N : ℕ} [NeZero N] (u v : γ → ZMod N) :
    (∏ i : γ, znChar N (u i) (v i)) = znChar N 1 (∑ i : γ, u i * v i) := by
  classical
  simp_rw [show ∀ i, znChar N (u i) (v i) = znChar N 1 (u i * v i) from fun i => by rw [← znChar_mul_left, one_mul]]
  induction (Finset.univ : Finset γ) using Finset.induction_on with
  | empty => simp [znChar_zero_right]
  | @insert c s hc ih => rw [Finset.prod_insert hc, Finset.sum_insert hc, znChar_add_right, ih]

private lemma prod_znChar_linear_adjoint {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {N : ℕ} [NeZero N] (d : (α → ZMod N) →ₗ[ZMod N] (β → ZMod N))
    (r : β → ZMod N) (B : α → ZMod N) :
    (∏ q : β, znChar N (r q) (d B q)) =
      ∏ e : α, znChar N (∑ q : β, r q * d (Pi.single e 1) q) (B e) := by
  rw [prod_znChar_dot r (d B), prod_znChar_dot (fun e => ∑ q : β, r q * d (Pi.single e 1) q) B]; congr 1
  have hB : B = ∑ e : α, B e • Pi.single e (1 : ZMod N) := by ext e'; simp [Pi.single_apply]
  conv_lhs => rw [hB, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => by ring

/-- **Universal Fourier-Positivity Shift Bound (`∀ N ≥ 1`, `∀ β > 0`):**
for ANY finite index sets `α, β`, any `ZMod N`-linear map `d : (α → ZMod N) →ₗ (β → ZMod N)`,
and any shift `D : β → ZMod N`, shifting `d B ↦ d B + D` can only decrease the Villain sum. -/
theorem sum_linear_shifted_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {N : ℕ} [NeZero N] {β_c : ℝ} (hβ : 0 < β_c)
    (d : (α → ZMod N) →ₗ[ZMod N] (β → ZMod N)) (D : β → ZMod N) :
    (∑ B : α → ZMod N, ∏ q : β, znVillainWeight N β_c (d B q + D q)) ≤
      ∑ B : α → ZMod N, ∏ q : β, znVillainWeight N β_c (d B q) := by
  let dAdj : (β → ZMod N) → α → ZMod N := fun r e => ∑ q : β, r q * d (Pi.single e 1) q
  have hFour : ∀ F : β → ZMod N,
      ((∑ B : α → ZMod N, ∏ q : β, znVillainWeight N β_c (d B q + F q) : ℝ) : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β_c)) : ℝ) : ℂ) ^ Fintype.card β *
          ∑ r : β → ZMod N,
            ((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
              (∏ q : β, znChar N (r q) (F q)) *
              if dAdj r = 0 then (N : ℂ) ^ Fintype.card α else 0 := fun F => by
    rw [Complex.ofReal_sum]
    have hPt : ∀ B : α → ZMod N,
        ((∏ q : β, znVillainWeight N β_c (d B q + F q) : ℝ) : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β_c)) : ℝ) : ℂ) ^ Fintype.card β *
          ∑ r : β → ZMod N,
            ((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
              (∏ q : β, znChar N (r q) (F q)) *
              ∏ e : α, znChar N (dAdj r e) (B e) := fun B => by
      rw [Complex.ofReal_prod]
      simp_rw [znVillainWeight_fourier_self_duality hβ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      congr 1; rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [znChar_add_right, Finset.prod_mul_distrib, Complex.ofReal_prod, prod_znChar_linear_adjoint d r B]
      ring
    simp_rw [hPt, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum]; congr 1
    rw [← Fintype.prod_sum]; simp_rw [sum_znChar]
    by_cases hr : dAdj r = 0
    · rw [if_pos hr]; simp [hr]
    · rw [if_neg hr]
      obtain ⟨e, he⟩ : ∃ e : α, dAdj r e ≠ 0 := by by_contra h; push Not at h; exact hr (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)
  have h1 := congrArg Complex.re (hFour D)
  have h0 := congrArg Complex.re (hFour 0)
  simp only [Complex.ofReal_re, Pi.zero_apply, add_zero, znChar_zero_right, Finset.prod_const_one, mul_one] at h1 h0
  rw [h1, h0]
  have hPowC : (((Real.sqrt (1 / (2 * Real.pi * β_c)) : ℝ) : ℂ) ^ Fintype.card β) =
      (((Real.sqrt (1 / (2 * Real.pi * β_c))) ^ Fintype.card β : ℝ) : ℂ) := by push_cast; rfl
  rw [hPowC, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  by_cases hr : dAdj r = 0
  · rw [if_pos hr]
    set wR : ℝ := (∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q)) * (N : ℝ) ^ Fintype.card α
    have hL : (((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
        (∏ q : β, znChar N (r q) (D q)) * (N : ℂ) ^ Fintype.card α).re =
        wR * (∏ q : β, znChar N (r q) (D q)).re := by
      have hEq : ((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
          (∏ q : β, znChar N (r q) (D q)) * (N : ℂ) ^ Fintype.card α =
          (wR : ℂ) * (∏ q : β, znChar N (r q) (D q)) := by dsimp only [wR]; push_cast; ring
      rw [hEq, Complex.re_ofReal_mul]
    have hR : (((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
        (N : ℂ) ^ Fintype.card α).re = wR := by
      have hEq : ((∏ q : β, znVillainWeight N (znDualBeta N β_c) (r q) : ℝ) : ℂ) *
          (N : ℂ) ^ Fintype.card α = (wR : ℂ) := by dsimp only [wR]; push_cast; ring
      rw [hEq, Complex.ofReal_re]
    rw [hL, hR]
    have hReLe : (∏ q : β, znChar N (r q) (D q)).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq (by rw [norm_prod]; exact Finset.prod_eq_one fun _ _ => norm_znChar N _ _)
    have hwPos : 0 ≤ wR := mul_nonneg (Finset.prod_nonneg fun _ _ => (znVillainWeight_pos (znDualBeta_pos hβ) _).le) (by positivity)
    nlinarith
  · simp [if_neg hr]

end UniversalShiftBound

/-! ### 3. Cold-BC Shift Bound & Exact Free-BC vs Cold-BC Box Sandwich -/

section FreeColdSandwich

/-- Subtype of boundary (non-cold-interior) `k`-cells of the dual box `Λ_{L+1}`. -/
abbrev ColdBdryCell (L : Fin 4 → ℕ) (k : ℕ) := { c : BoxCell (boxDualL L) k // ¬ IsColdIntCell L c }

/-- Cold-interior coboundary linear map `d_cold : (ColdIntCell L 1 → ZMod N) →ₗ (ColdIntCell L 2 → ZMod N)`. -/
def coldDualBd (L : Fin 4 → ℕ) (N : ℕ) :
    (ColdIntCell L 1 → ZMod N) →ₗ[ZMod N] (ColdIntCell L 2 → ZMod N) where
  toFun B q := bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1
  map_add' B₁ B₂ := funext fun q => by
    have hExt : extendColdZero (ZMod N) L (B₁ + B₂) =
        extendColdZero (ZMod N) L B₁ + extendColdZero (ZMod N) L B₂ := by
      ext e; unfold extendColdZero; by_cases h : IsColdIntCell L e <;> simp [h]
    rw [hExt, map_add, Pi.add_apply]; rfl
  map_smul' c B := funext fun q => by
    have hExt : extendColdZero (ZMod N) L (c • B) = c • extendColdZero (ZMod N) L B := by
      ext e; unfold extendColdZero; by_cases h : IsColdIntCell L e <;> simp [h]
    rw [hExt, map_smul]; rfl

/-- **Fourier-Positivity Shift Bound for Cold-BC Dual Boxes (`∀ N ≥ 1`, `∀ β > 0`).** -/
theorem sum_coldDual_shifted_le (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (D : ColdIntCell L 2 → ZMod N) :
    (∑ B : ColdIntCell L 1 → ZMod N, ∏ q : ColdIntCell L 2,
        znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q)) ≤
      ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B :=
  sum_linear_shifted_le hβ (coldDualBd L N) D

/-- Every cold-BC 't Hooft disorder-loop expectation is bounded above by `1`. -/
theorem znColdThooftExpect_le_one (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β)
    (D : ColdIntCell L 2 → ZMod N) :
    znColdThooftExpect L N β D ≤ 1 := by
  unfold znColdThooftExpect
  rw [div_le_one (Finset.sum_pos (fun B _ => znColdDualWeight_pos L N hβ B) ⟨0, Finset.mem_univ _⟩)]
  exact sum_coldDual_shifted_le L N hβ D

/-- Boundary plaquettes of `Λ_{L+1}` have all edges on the boundary (none are cold-interior). -/
lemma not_coldInt_of_bdry_plaq_face (L : Fin 4 → ℕ) {p : BoxCell (boxDualL L) 2}
    (hp : ¬ IsColdIntCell L p) {μ : Fin 4} (hμ : μ ∈ p.1.1.1) :
    ¬ IsColdIntCell L (boxFacePlus p μ hμ) ∧ ¬ IsColdIntCell L (boxFaceMinus p μ hμ) := by
  unfold IsColdIntCell at hp; push Not at hp
  rcases hp with ⟨α, hαp, hOut⟩
  have hne : α ≠ μ := fun h => hαp (h ▸ hμ)
  have hαE : α ∉ p.1.1.1.erase μ := fun h => hαp (Finset.mem_of_mem_erase h)
  refine ⟨fun hP => ?_, fun hM => ?_⟩
  · have hB := hP α hαE; simp only [boxFacePlus, boxStep_ne _ _ hne] at hB
    rcases lt_or_ge (p.1.2 α).val 1 with h1 | h2
    · omega
    · exact absurd hB.2 (not_lt.mpr (hOut h2))
  · have hB := hM α hαE; simp only [boxFaceMinus] at hB
    rcases lt_or_ge (p.1.2 α).val 1 with h1 | h2
    · omega
    · exact absurd hB.2 (not_lt.mpr (hOut h2))

private lemma sum_pi_split_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) [DecidablePred p] {G : Type*} [Fintype G]
    (F : (ι → G) → ℝ) :
    (∑ A : ι → G, F A) =
      ∑ C : { i : ι // ¬ p i } → G, ∑ B : { i : ι // p i } → G,
        F (fun i => if h : p i then B ⟨i, h⟩ else C ⟨i, h⟩) := by
  let splitE : (ι → G) ≃ ({ i : ι // p i } → G) × ({ i : ι // ¬ p i } → G) :=
    { toFun := fun A => (fun e => A e.1, fun e => A e.1)
      invFun := fun q i => if h : p i then q.1 ⟨i, h⟩ else q.2 ⟨i, h⟩
      left_inv := fun A => funext fun i => by by_cases h : p i <;> simp [h]
      right_inv := fun ⟨B, C⟩ => Prod.ext (funext fun ⟨i, h⟩ => by simp [h]) (funext fun ⟨i, h⟩ => by simp [h]) }
  rw [← splitE.symm.sum_comp, Fintype.sum_prod_type_right]; rfl

/-- **Exact Free-BC vs Cold-BC Box Sandwich (Explicit Surface Terms):**
`N^{-(c_1(L+1) - c_3(L))} * W_N(β, 0)^{c_2(L+1) - c_2(L)} * znColdDualZ L N β ≤ znFreeZ (boxDualL L) N β ≤ W_N(β, 0)^{c_2(L+1) - c_2(L)} * znColdDualZ L N β`. -/
theorem znFreeZ_coldDualZ_sandwich (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) :
    let dE : ℕ := Fintype.card (BoxCell (boxDualL L) 1) - Fintype.card (ColdIntCell L 1)
    let dP : ℕ := Fintype.card (BoxCell (boxDualL L) 2) - Fintype.card (ColdIntCell L 2)
    ((N : ℝ)⁻¹) ^ dE * (znVillainWeight N β 0) ^ dP * znColdDualZ L N β ≤ znFreeZ (boxDualL L) N β ∧
    znFreeZ (boxDualL L) N β ≤ (znVillainWeight N β 0) ^ dP * znColdDualZ L N β := by
  intro dE dP
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hdE : Fintype.card (ColdBdryCell L 1) = dE := Fintype.card_subtype_compl (IsColdIntCell L)
  have hdP : Fintype.card (ColdBdryCell L 2) = dP := Fintype.card_subtype_compl (IsColdIntCell L)
  have hCardE : Fintype.card (ColdIntCell L 1) + dE = Fintype.card (BoxCell (boxDualL L) 1) := by
    have hLe : Fintype.card (ColdIntCell L 1) ≤ Fintype.card (BoxCell (boxDualL L) 1) := Fintype.card_subtype_le _
    dsimp only [dE]; omega
  let comb (B : ColdIntCell L 1 → ZMod N) (C : ColdBdryCell L 1 → ZMod N) : ZNBoxConfig (boxDualL L) N :=
    fun e => if h : IsColdIntCell L e then B ⟨e, h⟩ else C ⟨e, h⟩
  have hCombSum : ∀ B C, comb B C = extendColdZero (ZMod N) L B + (fun e => if h : IsColdIntCell L e then 0 else C ⟨e, h⟩) :=
    fun B C => funext fun e => by by_cases h : IsColdIntCell L e <;> simp [comb, extendColdZero, h]
  have hProdSplit : ∀ A : ZNBoxConfig (boxDualL L) N,
      znFreeWeight (boxDualL L) N β A =
        (∏ q : ColdIntCell L 2, znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 A q.1)) *
        (∏ q : ColdBdryCell L 2, znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 A q.1)) := fun A =>
    (Fintype.prod_subtype_mul_prod_subtype (IsColdIntCell L)
      (fun p => znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 A p))).symm
  have hBdryZero : ∀ B : ColdIntCell L 1 → ZMod N, ∀ q : ColdBdryCell L 2,
      bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 = 0 := fun B q => by
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_eq_zero fun μ _ => ?_
    by_cases hμ : μ ∈ q.1.1.1.1
    · rw [dif_pos hμ]; have hF := not_coldInt_of_bdry_plaq_face L q.2 hμ; simp [extendColdZero, hF.1, hF.2]
    · rw [dif_neg hμ]
  have hFreeSum : ∑ A : ZNBoxConfig (boxDualL L) N, znFreeWeight (boxDualL L) N β A =
      ∑ C : ColdBdryCell L 1 → ZMod N, ∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B C) :=
    sum_pi_split_subtype (IsColdIntCell L) (znFreeWeight (boxDualL L) N β)
  have hInvPow : ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell (boxDualL L) 1) =
      ((N : ℝ)⁻¹) ^ dE * ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1) := by
    rw [← pow_add, add_comm, hCardE]
  refine ⟨?_, ?_⟩
  · unfold znFreeZ znColdDualZ; rw [hFreeSum, hInvPow]
    have hSingle := Finset.single_le_sum (s := Finset.univ)
      (f := fun C : ColdBdryCell L 1 → ZMod N => ∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B C))
      (fun C _ => Finset.sum_nonneg fun B _ => (znFreeWeight_pos _ N hβ _).le) (Finset.mem_univ (0 : ColdBdryCell L 1 → ZMod N))
    have hC0 : (∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B 0)) =
        (znVillainWeight N β 0) ^ dP * ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
      have hEq : comb B 0 = extendColdZero (ZMod N) L B := by rw [hCombSum]; ext e; simp
      rw [hEq, hProdSplit]; simp_rw [hBdryZero B, Finset.prod_const, Finset.card_univ, hdP]
      unfold znColdDualWeight; ring
    rw [hC0] at hSingle
    calc ((N : ℝ)⁻¹) ^ dE * znVillainWeight N β 0 ^ dP *
          (((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1) * ∑ B, znColdDualWeight L N β B)
        = (((N : ℝ)⁻¹) ^ dE * ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1)) *
          (znVillainWeight N β 0 ^ dP * ∑ B, znColdDualWeight L N β B) := by ring
      _ ≤ (((N : ℝ)⁻¹) ^ dE * ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1)) * _ :=
          mul_le_mul_of_nonneg_left hSingle (by positivity)
  · unfold znFreeZ znColdDualZ; rw [hFreeSum, hInvPow]
    have hEachC : ∀ C : ColdBdryCell L 1 → ZMod N,
        (∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B C)) ≤
          (znVillainWeight N β 0) ^ dP * ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B := fun C => by
      let Cext : BCochain (ZMod N) (boxDualL L) 1 := fun e => if h : IsColdIntCell L e then 0 else C ⟨e, h⟩
      let D : ColdIntCell L 2 → ZMod N := fun q => bd (ZMod N) (boxDualL L) 1 Cext q.1
      calc ∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B C)
          ≤ ∑ B : ColdIntCell L 1 → ZMod N,
              (∏ q : ColdIntCell L 2, znVillainWeight N β
                (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q)) *
              (znVillainWeight N β 0) ^ dP := by
            refine Finset.sum_le_sum fun B _ => ?_
            rw [hProdSplit, hCombSum B C, map_add]
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => (znVillainWeight_pos hβ _).le)
            calc (∏ q : ColdBdryCell L 2, znVillainWeight N β _)
                ≤ ∏ _q : ColdBdryCell L 2, znVillainWeight N β 0 :=
                  Finset.prod_le_prod (fun _ _ => (znVillainWeight_pos hβ _).le) fun _ _ => znVillainWeight_le_zero hβ _
              _ = znVillainWeight N β 0 ^ dP := by rw [Finset.prod_const, Finset.card_univ, hdP]
        _ = znVillainWeight N β 0 ^ dP * ∑ B : ColdIntCell L 1 → ZMod N,
              ∏ q : ColdIntCell L 2, znVillainWeight N β
                (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1 + D q) := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ znVillainWeight N β 0 ^ dP * ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B :=
            mul_le_mul_of_nonneg_left (sum_coldDual_shifted_le L N hβ D) (pow_nonneg (znVillainWeight_pos hβ 0).le _)
    have hSumC : (∑ C : ColdBdryCell L 1 → ZMod N, ∑ B : ColdIntCell L 1 → ZMod N, znFreeWeight (boxDualL L) N β (comb B C)) ≤
        (N : ℝ) ^ dE * (znVillainWeight N β 0 ^ dP * ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B) := by
      calc _ ≤ ∑ _C : ColdBdryCell L 1 → ZMod N, (znVillainWeight N β 0 ^ dP * ∑ B, znColdDualWeight L N β B) :=
            Finset.sum_le_sum fun C _ => hEachC C
        _ = (N : ℝ) ^ dE * (znVillainWeight N β 0 ^ dP * ∑ B, znColdDualWeight L N β B) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, hdE, nsmul_eq_mul, Nat.cast_pow]
    have hCancel : ((N : ℝ)⁻¹) ^ dE * (N : ℝ) ^ dE = 1 := by rw [← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow]
    calc (((N : ℝ)⁻¹) ^ dE * ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1)) * _
        ≤ (((N : ℝ)⁻¹) ^ dE * ((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1)) *
          ((N : ℝ) ^ dE * (znVillainWeight N β 0 ^ dP * ∑ B, znColdDualWeight L N β B)) :=
            mul_le_mul_of_nonneg_left hSumC (by positivity)
      _ = (((N : ℝ)⁻¹) ^ dE * (N : ℝ) ^ dE) *
          (znVillainWeight N β 0 ^ dP * (((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1) * ∑ B, znColdDualWeight L N β B)) := by ring
      _ = znVillainWeight N β 0 ^ dP * (((N : ℝ)⁻¹) ^ Fintype.card (ColdIntCell L 1) * ∑ B, znColdDualWeight L N β B) := by
            rw [hCancel, one_mul]

end FreeColdSandwich

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
