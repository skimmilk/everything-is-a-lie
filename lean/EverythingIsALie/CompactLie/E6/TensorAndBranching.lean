/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.AllWeightChars
import EverythingIsALie.CompactLie.F4.AllWeightChars

/-!
# `E₆` Fundamental Tensor Ring, Concrete `CompactE6` Group Characters, and `F₄` / `Spin(10)×U(1)` Branching

Builds on `CompactE6AllWeightChars` and `CompactF4AllWeightChars` to prove:
1. Exact fundamental character matches (`1, 27, 27̄, 78`), exact Weyl dimensions (`1, 27, 27, 78,
   351, 351, 2925, 351', 650`), and exact tensor/exterior/symmetric ring identities:
   `27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650`, `27 ⊗ 27 = 27̄ ⊕ 351 ⊕ 351'`, `Λ²(27) = 351`, `Λ²(27̄) = 351̄`,
   `Sym²(27) = 27̄ ⊕ 351'`, and `Λ³(27) = 2925`.
2. Concrete continuous conjugation-invariant `CompactE6` group characters (`e6GroupChar27`,
   `e6GroupChar27Bar`, `e6PowerTrace k`, `e6GroupExt2Char` = `351`, `e6GroupExt2BarChar` = `351̄`,
   `e6GroupSym2Char` = `27̄ ⊕ 351'`, `e6GroupChar351'`, `e6GroupExt3Char` = `2925`, and
   `e6GroupAdj650Char` = `78 ⊕ 650`) matching `e6WeylChar` identically on `e6TorusAngle`.
3. Concrete branching theorems on `T⁶`:
   - `E₆ → F₄`: `27 = 1 ⊕ 26`, `27̄ = 1 ⊕ 26`, and `78 = 52 ⊕ 26`.
   - `E₆ → (Spin(10) × U(1))/ℤ₄`: `27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁` and `78 = 1₀ ⊕ 45₀ ⊕ 16₋₃ ⊕ 16̄₊₃`.
-/

namespace EverythingIsALie.CompactLie.E6Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.F4Chars EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Fundamental Matches, Exact Dimensions, and Tensor/Exterior/Symmetric Ring Identities -/

private lemma e6WeylAlt_zero_of_orth_root {s : Fin 6 → ℤ} (h0 : ∃ α ∈ e6PosRootsList, e6Inner α s = 0) (θ : Fin 6 → ℝ) :
    e6WeylAlt s θ = 0 := by
  obtain ⟨w, hw_dom⟩ := e6_exists_dom_in_orbit s
  have hnotst : ¬ e6CompactWeylData.IsStrictDom (w • s) := fun hst => by
    obtain ⟨α, hα, hdot⟩ := h0
    have hwα : w • α ∈ e6RootsList := List.mem_toFinset.mp (e6Weyl_mem_roots w (List.mem_toFinset.mpr ((show ∀ β ∈ e6PosRootsList, β ∈ e6RootsList by decide) α hα)))
    have hdot' : e6Inner (w • α) (w • s) = 0 := by rw [e6Inner_smul, hdot]
    have hsign : ∀ β ∈ e6RootsList, ((∀ i : Fin 6, 0 ≤ (e6Gram *ᵥ β) i) ∧ ∃ j : Fin 6, 0 < (e6Gram *ᵥ β) j) ∨
        ((∀ i : Fin 6, (e6Gram *ᵥ β) i ≤ 0) ∧ ∃ j : Fin 6, (e6Gram *ᵥ β) j < 0) := by decide
    have hws_pos (i : Fin 6) : 0 < (w • s) i := by simpa [e6CompactWeylData, e6SimpleCoroots] using hst i
    rw [e6Inner_comm] at hdot'
    rcases hsign (w • α) hwα with ⟨hnn, j, hj⟩ | ⟨hnp, j, hj⟩
    · exact absurd hdot' (ne_of_gt (Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (hnn i)) ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) hj⟩))
    · have hp : 0 < ∑ i : Fin 6, (w • s) i * (-(e6Gram *ᵥ (w • α)) i) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (by linarith [hnp i])) ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) (by linarith)⟩
      have hsum : ∑ i : Fin 6, (w • s) i * (-(e6Gram *ᵥ (w • α)) i) = -((w • s) ⬝ᵥ (e6Gram *ᵥ (w • α))) := by simp [dotProduct, Finset.sum_neg_distrib]
      unfold e6Inner at hdot'; exact absurd hdot' (ne_of_lt (by linarith))
  obtain ⟨i, hi⟩ : ∃ i : Fin 6, (w • s) i = 0 := by
    by_contra hall; push Not at hall
    exact hnotst fun i => by simpa [e6CompactWeylData, e6SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
  have h0' : e6AlgAlt (w • s) = 0 := e6AlgAlt_eq_zero_of_odd_fix (w := e6Refl i) (by rw [e6Refl_mulVec, hi, zero_smul, sub_zero]) (e6Refl_sign i)
  rw [e6AlgAlt_smul] at h0'; have h0s := congrArg ((e6WeylSign w : ℤ) • ·) h0'
  rw [smul_smul, e6_sign_sq, one_smul, smul_zero] at h0s; rw [← e6AlgEval_algAlt, h0s, map_zero]

private lemma e6WeylAlt_smul_eq (w : E6Weyl) {a b : Fin 6 → ℤ} (h : w • a = b) (θ : Fin 6 → ℝ) :
    e6WeylAlt b θ = ((e6WeylSign w : ℤ) : ℂ) * e6WeylAlt a θ := by
  rw [← h, ← e6AlgEval_algAlt, e6AlgAlt_smul, e6AlgEval_smul, e6AlgEval_algAlt]

/-- Concrete fundamental `E₆` Weyl character matches (`1, 27, 27̄, 78`), exact Weyl dimensions
(`1, 27, 27, 78, 351, 351, 2925, 351', 650`), and exact tensor/exterior/symmetric ring identities
(`27 ⊗ 27̄ = 1 ⊕ 78 ⊕ 650`, `27 ⊗ 27 = 27̄ ⊕ 351 ⊕ 351'`, `Λ²(27) = 351`, `Λ²(27̄) = 351̄`,
`Sym²(27) = 27̄ ⊕ 351'`, `Λ³(27) = 2925`). -/
theorem e6_fundamental_chars_and_tensor_ring (θ : Fin 6 → ℝ) :
    (e6WeylChar ![0, 0, 0, 0, 0, 0] θ = 1 ∧ e6WeylChar ![1, 0, 0, 0, 0, 0] θ = e6Char27 θ ∧
      e6WeylChar ![0, 0, 0, 0, 0, 1] θ = e6Char27Bar θ ∧ e6WeylChar ![0, 1, 0, 0, 0, 0] θ = e6Char78 θ) ∧
    (e6WeylChar ![0, 0, 0, 0, 0, 0] 0 = 1 ∧ e6WeylChar ![1, 0, 0, 0, 0, 0] 0 = 27 ∧
      e6WeylChar ![0, 0, 0, 0, 0, 1] 0 = 27 ∧ e6WeylChar ![0, 1, 0, 0, 0, 0] 0 = 78 ∧
      e6WeylChar ![0, 0, 1, 0, 0, 0] 0 = 351 ∧ e6WeylChar ![0, 0, 0, 0, 1, 0] 0 = 351 ∧
      e6WeylChar ![0, 0, 0, 1, 0, 0] 0 = 2925 ∧ e6WeylChar ![2, 0, 0, 0, 0, 0] 0 = 351 ∧
      e6WeylChar ![1, 0, 0, 0, 0, 1] 0 = 650) ∧
    (e6Char27 θ * e6Char27Bar θ = 1 + e6Char78 θ + e6WeylChar ![1, 0, 0, 0, 0, 1] θ) ∧
    (e6Char27 θ ^ 2 = e6Char27Bar θ + e6WeylChar ![0, 0, 1, 0, 0, 0] θ + e6WeylChar ![2, 0, 0, 0, 0, 0] θ) ∧
    ((e6Char27 θ ^ 2 - e6Char27 (2 • θ)) / 2 = e6WeylChar ![0, 0, 1, 0, 0, 0] θ) ∧
    ((e6Char27Bar θ ^ 2 - e6Char27Bar (2 • θ)) / 2 = e6WeylChar ![0, 0, 0, 0, 1, 0] θ) ∧
    ((e6Char27 θ ^ 2 + e6Char27 (2 • θ)) / 2 = e6Char27Bar θ + e6WeylChar ![2, 0, 0, 0, 0, 0] θ) ∧
    ((e6Char27 θ ^ 3 - 3 * e6Char27 θ * e6Char27 (2 • θ) + 2 * e6Char27 (3 • θ)) / 6 = e6WeylChar ![0, 0, 0, 1, 0, 0] θ) := by
  have hC27 : Continuous e6Char27 := continuous_finsetSum _ fun c _ => continuous_torusChar 6 c
  have hC27b : Continuous e6Char27Bar := continuous_finsetSum _ fun c _ => continuous_torusChar 6 c
  have hC78 : Continuous e6Char78 := continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 6 c)
  have h27 (φ : Fin 6 → ℝ) : e6WeylChar ![1, 0, 0, 0, 0, 0] φ = e6Char27 φ :=
    eq_of_e6WeylDenom_mul_eq (e6WeylChar_props _).1 hC27 (fun x => by
      rw [mul_comm, (e6WeylChar_props _).2.2.2.2.2, show e6Rho + e6DomWeight ![1, 0, 0, 0, 0, 0] = e6Shift27 by decide, (e6_weylAlt_identities x).2.1]; rfl) φ
  have h27b (φ : Fin 6 → ℝ) : e6WeylChar ![0, 0, 0, 0, 0, 1] φ = e6Char27Bar φ :=
    eq_of_e6WeylDenom_mul_eq (e6WeylChar_props _).1 hC27b (fun x => by
      rw [mul_comm, (e6WeylChar_props _).2.2.2.2.2, show e6Rho + e6DomWeight ![0, 0, 0, 0, 0, 1] = e6Shift27Bar by decide, (e6_weylAlt_identities x).2.2.1]; rfl) φ
  have h78 (φ : Fin 6 → ℝ) : e6WeylChar ![0, 1, 0, 0, 0, 0] φ = e6Char78 φ :=
    eq_of_e6WeylDenom_mul_eq (e6WeylChar_props _).1 hC78 (fun x => by
      rw [mul_comm, (e6WeylChar_props _).2.2.2.2.2, show e6Rho + e6DomWeight ![0, 1, 0, 0, 0, 0] = e6Shift78 by decide, (e6_weylAlt_identities x).2.2.2.1]; rfl) φ
  have h27_27b (φ : Fin 6 → ℝ) : e6Char27 φ * e6Char27Bar φ = 1 + e6Char78 φ + e6WeylChar ![1, 0, 0, 0, 0, 1] φ :=
    eq_of_e6WeylDenom_mul_eq (f := fun x => e6Char27 x * e6Char27Bar x)
      (g := fun x => 1 + e6Char78 x + e6WeylChar ![1, 0, 0, 0, 0, 1] x)
      (hC27.mul hC27b) ((continuous_const.add hC78).add (e6WeylChar_props _).1) (fun x => by
      rw [(e6_weylAlt_identities x).2.2.2.2.1, mul_add, mul_add, mul_one, (e6_weylAlt_identities x).2.2.2.1,
        mul_comm (e6WeylDenom x), (e6WeylChar_props ![1, 0, 0, 0, 0, 1]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![1, 0, 0, 0, 0, 1] = e6Shift650 by decide]; rfl) φ
  have h27_sq (φ : Fin 6 → ℝ) : e6Char27 φ ^ 2 = e6Char27Bar φ + e6WeylChar ![0, 0, 1, 0, 0, 0] φ + e6WeylChar ![2, 0, 0, 0, 0, 0] φ :=
    eq_of_e6WeylDenom_mul_eq (f := fun x => e6Char27 x ^ 2)
      (g := fun x => e6Char27Bar x + e6WeylChar ![0, 0, 1, 0, 0, 0] x + e6WeylChar ![2, 0, 0, 0, 0, 0] x)
      (hC27.pow 2) ((hC27b.add (e6WeylChar_props _).1).add (e6WeylChar_props _).1) (fun x => by
      rw [sq, (e6_weylAlt_identities x).2.2.2.2.2, mul_add, mul_add, (e6_weylAlt_identities x).2.2.1,
        mul_comm (e6WeylDenom x), (e6WeylChar_props ![0, 0, 1, 0, 0, 0]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![0, 0, 1, 0, 0, 0] = e6Shift351 by decide,
        mul_comm (e6WeylDenom x), (e6WeylChar_props ![2, 0, 0, 0, 0, 0]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![2, 0, 0, 0, 0, 0] = e6Shift351' by decide]; rfl) φ
  have hmul_k (k : ℕ) (hk : k ≠ 0) (s : Fin 6 → ℤ) (x : Fin 6 → ℝ) :
      e6WeylAlt s x * e6Char27 (k • x) = (e6Weights27List.map fun c => e6WeylAlt (s + k • c) x).sum := by
    let Sk : Finset (Fin 6 → ℤ) := e6Weights27.image (fun c => k • c)
    have hinj : Function.Injective (fun c : Fin 6 → ℤ => k • c) := fun a b h => funext fun i => by
      have hi := congrFun h i; simp only [Pi.smul_apply, nsmul_eq_mul] at hi; exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk) hi
    have hke (c : Fin 6 → ℤ) : torusChar 6 c (k • x) = torusChar 6 (k • c) x := by
      unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_; congr 1; simp [Pi.smul_apply]; ring
    have hck : e6Char27 (k • x) = ∑ d ∈ Sk, torusChar 6 d x := by
      rw [e6Char27, Finset.sum_image fun a _ b _ h => hinj h]; simp_rw [hke]
    have hSk_inv (w : E6Weyl) (d : Fin 6 → ℤ) (hd : d ∈ Sk) : w • d ∈ Sk := by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨w • c, e6Weyl_mem_weights27 w hc, by
        change k • (w.val *ᵥ c) = w.val *ᵥ (k • c); rw [← natCast_zsmul, ← natCast_zsmul, Matrix.mulVec_smul]⟩
    rw [hck, show e6WeylAlt s x * (∑ d ∈ Sk, torusChar 6 d x) = ∑ d ∈ Sk, e6WeylAlt (s + d) x by
      simpa [e6WeylAlt] using weylAlt_mul_invariant_char e6CompactWeylData s Sk (fun _ => 1) hSk_inv (fun _ _ _ => rfl) x,
      Finset.sum_image fun a _ b _ h => hinj h, e6Weights27, List.sum_toFinset _ e6Weights27List_nodup]
  have hfilt (L : List (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → (Fin 6 → ℤ)) (x : Fin 6 → ℝ) :
      (L.map fun c => e6WeylAlt (f c) x).sum =
        ((L.filter fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (f c) ≠ 0)).map fun c => e6WeylAlt (f c) x).sum := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      by_cases h : ∀ α ∈ e6PosRootsList, e6Inner α (f a) ≠ 0
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_false h]; push Not at h; simp [e6WeylAlt_zero_of_orth_root h x]
  have hadams2_alt (x : Fin 6 → ℝ) :
      e6WeylDenom x * e6Char27 (2 • x) = e6WeylAlt e6Shift351' x - e6WeylAlt e6Shift351 x + e6WeylAlt e6Shift27Bar x := by
    change e6WeylAlt e6Rho x * e6Char27 (2 • x) = _
    rw [hmul_k 2 (by decide), hfilt,
      show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Rho + 2 • c) ≠ 0)) =
        [![1, 0, 0, 0, 0, 0], ![-1, 0, 1, 0, 0, 0], ![0, -1, 0, 1, -1, 1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e6Rho + 2 • ![1, 0, 0, 0, 0, 0] = e6Shift351' by decide,
      e6WeylAlt_smul_eq (e6Refl 0) (by decide : e6Refl 0 • e6Shift351 = e6Rho + 2 • ![-1, 0, 1, 0, 0, 0]),
      e6WeylAlt_smul_eq (e6Refl 1 * e6Refl 4) (by decide : (e6Refl 1 * e6Refl 4) • e6Shift27Bar = e6Rho + 2 • ![0, -1, 0, 1, -1, 1]),
      map_mul, e6Refl_sign 0, e6Refl_sign 1, e6Refl_sign 4]; simp; ring
  have hadams2 (φ : Fin 6 → ℝ) : e6Char27 (2 • φ) = e6WeylChar ![2, 0, 0, 0, 0, 0] φ - e6WeylChar ![0, 0, 1, 0, 0, 0] φ + e6Char27Bar φ :=
    eq_of_e6WeylDenom_mul_eq (f := fun x => e6Char27 (2 • x))
      (g := fun x => e6WeylChar ![2, 0, 0, 0, 0, 0] x - e6WeylChar ![0, 0, 1, 0, 0, 0] x + e6Char27Bar x)
      (hC27.comp (continuous_const_smul (2 : ℕ)))
      (((e6WeylChar_props _).1.sub (e6WeylChar_props _).1).add hC27b) (fun x => by
      rw [hadams2_alt, mul_add, mul_sub, (e6_weylAlt_identities x).2.2.1,
        mul_comm (e6WeylDenom x), (e6WeylChar_props ![2, 0, 0, 0, 0, 0]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![2, 0, 0, 0, 0, 0] = e6Shift351' by decide,
        mul_comm (e6WeylDenom x), (e6WeylChar_props ![0, 0, 1, 0, 0, 0]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![0, 0, 1, 0, 0, 0] = e6Shift351 by decide]; rfl) φ
  have hext2 (φ : Fin 6 → ℝ) : (e6Char27 φ ^ 2 - e6Char27 (2 • φ)) / 2 = e6WeylChar ![0, 0, 1, 0, 0, 0] φ := by
    linear_combination (h27_sq φ - hadams2 φ) / 2
  have hext2_bar (φ : Fin 6 → ℝ) : (e6Char27Bar φ ^ 2 - e6Char27Bar (2 • φ)) / 2 = e6WeylChar ![0, 0, 0, 0, 1, 0] φ := by
    have hst := congrArg star (hext2 φ)
    rw [show star (e6WeylChar ![0, 0, 1, 0, 0, 0] φ) = e6WeylChar ![0, 0, 0, 0, 1, 0] φ by
      rw [← (e6WeylChar_props ![0, 0, 1, 0, 0, 0]).2.2.2.1 φ]; rfl] at hst
    simpa only [star_div₀, star_sub, star_pow, star_ofNat, (e6_chargeConj_outer_aut.2.2.2.2.2.2 _).2.1] using hst
  have hext3 (φ : Fin 6 → ℝ) :
      (e6Char27 φ ^ 3 - 3 * e6Char27 φ * e6Char27 (2 • φ) + 2 * e6Char27 (3 • φ)) / 6 = e6WeylChar ![0, 0, 0, 1, 0, 0] φ :=
    eq_of_e6WeylDenom_mul_eq
      (f := fun x => (e6Char27 x ^ 3 - 3 * e6Char27 x * e6Char27 (2 • x) + 2 * e6Char27 (3 • x)) / 6)
      (g := e6WeylChar ![0, 0, 0, 1, 0, 0])
      (((((hC27.pow 3).sub ((continuous_const.mul hC27).mul (hC27.comp (continuous_const_smul (2 : ℕ))))).add
        (continuous_const.mul (hC27.comp (continuous_const_smul (3 : ℕ))))).div_const 6))
      (e6WeylChar_props _).1 (fun x => by
      let s4 : Fin 6 → ℤ := ![4, 1, 1, 1, 1, 1]; let s21 : Fin 6 → ℤ := ![2, 1, 2, 1, 1, 1]; let s2925 : Fin 6 → ℤ := ![1, 1, 1, 2, 1, 1]
      have hcube : e6WeylDenom x * e6Char27 x ^ 3 =
          e6WeylAlt e6Rho x + 2 * e6WeylAlt e6Shift78 x + 3 * e6WeylAlt e6Shift650 x +
          e6WeylAlt s2925 x + 2 * e6WeylAlt s21 x + e6WeylAlt s4 x := by
        have hsq' : e6WeylDenom x * e6Char27 x ^ 3 =
            (e6WeylAlt e6Shift27Bar x + e6WeylAlt e6Shift351 x + e6WeylAlt e6Shift351' x) * e6Char27 (1 • x) := by
          rw [one_nsmul, show e6Char27 x ^ 3 = (e6Char27 x * e6Char27 x) * e6Char27 x by ring, ← mul_assoc, (e6_weylAlt_identities x).2.2.2.2.2]; rfl
        have hA : e6WeylAlt e6Shift27Bar x * e6Char27 (1 • x) = e6WeylAlt e6Shift650 x + e6WeylAlt e6Rho x + e6WeylAlt e6Shift78 x := by
          rw [hmul_k 1 (by decide), hfilt,
            show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Shift27Bar + 1 • c) ≠ 0)) =
              [![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 1, 0, 0, 0, -1]] by decide]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [show e6Shift27Bar + 1 • ![1, 0, 0, 0, 0, 0] = e6Shift650 by decide,
            show e6Shift27Bar + 1 • ![0, 0, 0, 0, 0, -1] = e6Rho by decide,
            show e6Shift27Bar + 1 • ![0, 1, 0, 0, 0, -1] = e6Shift78 by decide]; ring
        have hB : e6WeylAlt e6Shift351 x * e6Char27 (1 • x) = e6WeylAlt s21 x + e6WeylAlt e6Shift78 x + e6WeylAlt s2925 x + e6WeylAlt e6Shift650 x := by
          rw [hmul_k 1 (by decide), hfilt,
            show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Shift351 + 1 • c) ≠ 0)) =
              [![1, 0, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0], ![0, 0, -1, 1, 0, 0], ![1, 0, -1, 0, 0, 1]] by decide]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [show e6Shift351 + 1 • ![1, 0, 0, 0, 0, 0] = s21 by decide,
            show e6Shift351 + 1 • ![0, 1, -1, 0, 0, 0] = e6Shift78 by decide,
            show e6Shift351 + 1 • ![0, 0, -1, 1, 0, 0] = s2925 by decide,
            show e6Shift351 + 1 • ![1, 0, -1, 0, 0, 1] = e6Shift650 by decide]; ring
        have hC : e6WeylAlt e6Shift351' x * e6Char27 (1 • x) = e6WeylAlt s4 x + e6WeylAlt e6Shift650 x + e6WeylAlt s21 x := by
          rw [hmul_k 1 (by decide), hfilt,
            show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Shift351' + 1 • c) ≠ 0)) =
              [![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 1], ![-1, 0, 1, 0, 0, 0]] by decide]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          rw [show e6Shift351' + 1 • ![1, 0, 0, 0, 0, 0] = s4 by decide,
            show e6Shift351' + 1 • ![-1, 0, 0, 0, 0, 1] = e6Shift650 by decide,
            show e6Shift351' + 1 • ![-1, 0, 1, 0, 0, 0] = s21 by decide]; ring
        rw [hsq', add_mul, add_mul, hA, hB, hC]; ring
      have h12 : e6WeylDenom x * (e6Char27 x * e6Char27 (2 • x)) =
          e6WeylAlt s4 x + e6WeylAlt e6Rho x - e6WeylAlt s2925 x + e6WeylAlt e6Shift650 x := by
        rw [← mul_assoc, (e6_weylAlt_identities x).2.1]; change e6WeylAlt e6Shift27 x * e6Char27 (2 • x) = _
        rw [hmul_k 2 (by decide), hfilt,
          show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Shift27 + 2 • c) ≠ 0)) =
            [![1, 0, 0, 0, 0, 0], ![0, -1, -1, 1, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 0, 1, -1, 1]] by decide]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [show e6Shift27 + 2 • ![1, 0, 0, 0, 0, 0] = s4 by decide,
          e6WeylAlt_smul_eq (e6Refl 1 * e6Refl 2) (by decide : (e6Refl 1 * e6Refl 2) • e6Rho = e6Shift27 + 2 • ![0, -1, -1, 1, 0, 0]),
          e6WeylAlt_smul_eq (e6Refl 2) (by decide : e6Refl 2 • s2925 = e6Shift27 + 2 • ![0, 0, -1, 1, 0, 0]),
          e6WeylAlt_smul_eq (e6Refl 1 * e6Refl 4) (by decide : (e6Refl 1 * e6Refl 4) • e6Shift650 = e6Shift27 + 2 • ![0, -1, 0, 1, -1, 1]),
          map_mul, map_mul, e6Refl_sign, e6Refl_sign, e6Refl_sign]; simp; ring
      have h3 : e6WeylDenom x * e6Char27 (3 • x) =
          e6WeylAlt s4 x + e6WeylAlt e6Rho x - e6WeylAlt s21 x + e6WeylAlt s2925 x - e6WeylAlt e6Shift78 x := by
        change e6WeylAlt e6Rho x * e6Char27 (3 • x) = _
        rw [hmul_k 3 (by decide), hfilt,
          show e6Weights27List.filter (fun c => decide (∀ α ∈ e6PosRootsList, e6Inner α (e6Rho + 3 • c) ≠ 0)) =
            [![1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, -1, 0], ![-1, 0, 1, 0, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, -1, 0, 1, 0, -1]] by decide]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [show e6Rho + 3 • ![1, 0, 0, 0, 0, 0] = s4 by decide,
          e6WeylAlt_smul_eq (e6Refl 0 * e6Refl 2 * e6Refl 4 * e6Refl 5)
            (by decide : (e6Refl 0 * e6Refl 2 * e6Refl 4 * e6Refl 5) • e6Rho = e6Rho + 3 • ![-1, 0, 0, 1, -1, 0]),
          e6WeylAlt_smul_eq (e6Refl 0) (by decide : e6Refl 0 • s21 = e6Rho + 3 • ![-1, 0, 1, 0, 0, 0]),
          e6WeylAlt_smul_eq (e6Refl 2 * e6Refl 0) (by decide : (e6Refl 2 * e6Refl 0) • s2925 = e6Rho + 3 • ![0, 0, -1, 1, 0, 0]),
          e6WeylAlt_smul_eq (e6Refl 1 * e6Refl 5 * e6Refl 4)
            (by decide : (e6Refl 1 * e6Refl 5 * e6Refl 4) • e6Shift78 = e6Rho + 3 • ![0, -1, 0, 1, 0, -1]),
          map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, e6Refl_sign, e6Refl_sign, e6Refl_sign, e6Refl_sign, e6Refl_sign]; simp; ring
      rw [mul_comm (e6WeylDenom x) (e6WeylChar ![0, 0, 0, 1, 0, 0] x), (e6WeylChar_props ![0, 0, 0, 1, 0, 0]).2.2.2.2.2,
        show e6Rho + e6DomWeight ![0, 0, 0, 1, 0, 0] = s2925 by decide]
      have hcomb : e6WeylDenom x * (e6Char27 x ^ 3 - 3 * e6Char27 x * e6Char27 (2 • x) + 2 * e6Char27 (3 • x)) = 6 * e6WeylAlt s2925 x := by
        linear_combination hcube - 3 * h12 + 2 * h3
      rw [← mul_div_assoc, hcomb]; ring) φ
  refine ⟨⟨e6WeylChar_triv θ, h27 θ, h27b θ, h78 θ⟩,
    ⟨e6WeylChar_triv 0, by rw [h27, e6_char_dims_and_weylDims.1.2.1], by rw [h27b, e6_char_dims_and_weylDims.1.2.2.1],
      by rw [h78, e6_char_dims_and_weylDims.1.2.2.2],
      e6WeylChar_zero_eq_of_div ![0, 0, 1, 0, 0, 0] 351 (by decide),
      e6WeylChar_zero_eq_of_div ![0, 0, 0, 0, 1, 0] 351 (by decide),
      e6WeylChar_zero_eq_of_div ![0, 0, 0, 1, 0, 0] 2925 (by decide),
      e6WeylChar_zero_eq_of_div ![2, 0, 0, 0, 0, 0] 351 (by decide),
      e6WeylChar_zero_eq_of_div ![1, 0, 0, 0, 0, 1] 650 (by decide)⟩,
    h27_27b θ, h27_sq θ, hext2 θ, hext2_bar θ, by linear_combination (h27_sq θ + hadams2 θ) / 2, hext3 θ⟩

/-! ### 2. Concrete Continuous Conjugation-Invariant `CompactE6` Group Characters -/

def e6GroupChar27 (g : CompactE6) : ℂ := g.1.1.trace
def e6GroupChar27Bar (g : CompactE6) : ℂ := star g.1.1.trace
def e6PowerTrace (k : ℕ) (g : CompactE6) : ℂ := (g ^ k).1.1.trace
def e6GroupExt2Char (g : CompactE6) : ℂ := (e6PowerTrace 1 g ^ 2 - e6PowerTrace 2 g) / 2
def e6GroupExt2BarChar (g : CompactE6) : ℂ := star (e6GroupExt2Char g)
def e6GroupSym2Char (g : CompactE6) : ℂ := (e6PowerTrace 1 g ^ 2 + e6PowerTrace 2 g) / 2
def e6GroupChar351' (g : CompactE6) : ℂ := e6GroupSym2Char g - e6GroupChar27Bar g
def e6GroupExt3Char (g : CompactE6) : ℂ := (e6PowerTrace 1 g ^ 3 - 3 * e6PowerTrace 1 g * e6PowerTrace 2 g + 2 * e6PowerTrace 3 g) / 6
def e6GroupAdj650Char (g : CompactE6) : ℂ := e6GroupChar27 g * e6GroupChar27Bar g - 1

private lemma continuous_e6_trace : Continuous (fun g : CompactE6 => g.1.1.trace) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
    ((continuous_subtype_val : Continuous fun g : Matrix.unitaryGroup (Fin 27) ℂ => g.1).comp continuous_subtype_val))

private lemma compactE6_trace_conj (h g : CompactE6) : (h * g * h⁻¹).1.1.trace = g.1.1.trace := by
  change (h.1.1 * g.1.1 * (h.1⁻¹).1).trace = g.1.1.trace
  rw [unit_inv_val h.1, Matrix.trace_mul_cycle, unit_h_mul h.1, Matrix.one_mul]

/-- Continuity, conjugation-invariance, and identity dimensions (`27, 27, 351, 351, 378, 351, 2925, 728`)
of the concrete `CompactE6` group characters. -/
theorem e6GroupChars_continuous_and_conj (k : ℕ) :
    (Continuous e6GroupChar27 ∧ Continuous e6GroupChar27Bar ∧ Continuous (e6PowerTrace k) ∧
      Continuous e6GroupExt2Char ∧ Continuous e6GroupExt2BarChar ∧ Continuous e6GroupSym2Char ∧
      Continuous e6GroupChar351' ∧ Continuous e6GroupExt3Char ∧ Continuous e6GroupAdj650Char) ∧
    (∀ h g : CompactE6, e6GroupChar27 (h * g * h⁻¹) = e6GroupChar27 g ∧
      e6GroupChar27Bar (h * g * h⁻¹) = e6GroupChar27Bar g ∧ e6PowerTrace k (h * g * h⁻¹) = e6PowerTrace k g ∧
      e6GroupExt2Char (h * g * h⁻¹) = e6GroupExt2Char g ∧ e6GroupExt2BarChar (h * g * h⁻¹) = e6GroupExt2BarChar g ∧
      e6GroupSym2Char (h * g * h⁻¹) = e6GroupSym2Char g ∧ e6GroupChar351' (h * g * h⁻¹) = e6GroupChar351' g ∧
      e6GroupExt3Char (h * g * h⁻¹) = e6GroupExt3Char g ∧ e6GroupAdj650Char (h * g * h⁻¹) = e6GroupAdj650Char g) ∧
    (e6GroupChar27 1 = 27 ∧ e6GroupChar27Bar 1 = 27 ∧ e6GroupExt2Char 1 = 351 ∧ e6GroupExt2BarChar 1 = 351 ∧
      e6GroupSym2Char 1 = 378 ∧ e6GroupChar351' 1 = 351 ∧ e6GroupExt3Char 1 = 2925 ∧ e6GroupAdj650Char 1 = 728) := by
  have hcp (m : ℕ) : Continuous (e6PowerTrace m) := continuous_e6_trace.comp (continuous_pow m)
  have hconj (m : ℕ) (h g : CompactE6) : e6PowerTrace m (h * g * h⁻¹) = e6PowerTrace m g := by
    unfold e6PowerTrace; rw [conj_pow, compactE6_trace_conj]
  have h1tr : (1 : CompactE6).1.1.trace = 27 := by change (1 : Mat27C).trace = 27; simp [Matrix.trace_one]
  have h1p (m : ℕ) : e6PowerTrace m 1 = 27 := by unfold e6PowerTrace; rw [one_pow, h1tr]
  have hc27 : Continuous e6GroupChar27 := continuous_e6_trace
  have hc27b : Continuous e6GroupChar27Bar := continuous_star.comp hc27
  have hce2 : Continuous e6GroupExt2Char := (((hcp 1).pow 2).sub (hcp 2)).div_const 2
  have hcs2 : Continuous e6GroupSym2Char := (((hcp 1).pow 2).add (hcp 2)).div_const 2
  refine ⟨⟨hc27, hc27b, hcp k, hce2, continuous_star.comp hce2, hcs2, hcs2.sub hc27b,
    (((((hcp 1).pow 3).sub ((continuous_const.mul (hcp 1)).mul (hcp 2))).add (continuous_const.mul (hcp 3))).div_const 6),
    (hc27.mul hc27b).sub continuous_const⟩,
    fun h g => ⟨by simpa [e6GroupChar27, e6PowerTrace] using hconj 1 h g,
      by simp only [e6GroupChar27Bar, compactE6_trace_conj], hconj k h g,
      by simp only [e6GroupExt2Char, hconj], by simp only [e6GroupExt2BarChar, e6GroupExt2Char, hconj],
      by simp only [e6GroupSym2Char, hconj], by simp only [e6GroupChar351', e6GroupSym2Char, e6GroupChar27Bar, hconj, compactE6_trace_conj],
      by simp only [e6GroupExt3Char, hconj], by simp only [e6GroupAdj650Char, e6GroupChar27, e6GroupChar27Bar, compactE6_trace_conj]⟩,
    ⟨h1tr, by simp [e6GroupChar27Bar], by simp [e6GroupExt2Char, h1p]; norm_num,
      by simp [e6GroupExt2BarChar, e6GroupExt2Char, h1p]; norm_num, by simp [e6GroupSym2Char, h1p]; norm_num,
      by simp [e6GroupChar351', e6GroupSym2Char, e6GroupChar27Bar, h1p]; norm_num,
      by simp [e6GroupExt3Char, h1p]; norm_num, by simp [e6GroupAdj650Char, e6GroupChar27, e6GroupChar27Bar]; norm_num⟩⟩

lemma e6TorusAngle_zero : e6TorusAngle 0 = 1 := by
  have h0 : e6AngleToTorus 0 = (0, 0, 0) := by
    refine Prod.ext (by simp [e6AngleToTorus]) (Prod.ext (by simp [e6AngleToTorus]) (funext fun i => by fin_cases i <;> simp [e6AngleToTorus]))
  unfold e6TorusAngle; rw [h0]; exact e6TorusHom.map_one

lemma e6TorusAngle_add (φ₁ φ₂ : Fin 6 → ℝ) : e6TorusAngle (φ₁ + φ₂) = e6TorusAngle φ₁ * e6TorusAngle φ₂ := by
  have hlin : e6AngleToTorus (φ₁ + φ₂) = ((e6AngleToTorus φ₁).1 + (e6AngleToTorus φ₂).1,
      (e6AngleToTorus φ₁).2.1 + (e6AngleToTorus φ₂).2.1, (e6AngleToTorus φ₁).2.2 + (e6AngleToTorus φ₂).2.2) :=
    Prod.ext (by simp [e6AngleToTorus]; ring) (Prod.ext (by simp [e6AngleToTorus]; ring)
      (funext fun i => by fin_cases i <;> (simp [e6AngleToTorus]; ring)))
  unfold e6TorusAngle; rw [hlin]
  exact e6TorusHom.map_mul (Multiplicative.ofAdd (e6AngleToTorus φ₁)) (Multiplicative.ofAdd (e6AngleToTorus φ₂))

lemma e6TorusAngle_pow (k : ℕ) (φ : Fin 6 → ℝ) : (e6TorusAngle φ) ^ k = e6TorusAngle (k • φ) := by
  induction k with
  | zero => simp [e6TorusAngle_zero]
  | succ k ih => rw [pow_succ, ih, ← e6TorusAngle_add, succ_nsmul]

/-- Exact match between the concrete `CompactE6` group characters and `e6WeylChar` on `e6TorusAngle`. -/
theorem e6GroupChars_on_torus (k : ℕ) (φ : Fin 6 → ℝ) :
    e6PowerTrace k (e6TorusAngle φ) = e6Char27 (k • φ) ∧
    e6GroupChar27 (e6TorusAngle φ) = e6WeylChar ![1, 0, 0, 0, 0, 0] φ ∧
    e6GroupChar27Bar (e6TorusAngle φ) = e6WeylChar ![0, 0, 0, 0, 0, 1] φ ∧
    e6GroupExt2Char (e6TorusAngle φ) = e6WeylChar ![0, 0, 1, 0, 0, 0] φ ∧
    e6GroupExt2BarChar (e6TorusAngle φ) = e6WeylChar ![0, 0, 0, 0, 1, 0] φ ∧
    e6GroupSym2Char (e6TorusAngle φ) = e6WeylChar ![0, 0, 0, 0, 0, 1] φ + e6WeylChar ![2, 0, 0, 0, 0, 0] φ ∧
    e6GroupChar351' (e6TorusAngle φ) = e6WeylChar ![2, 0, 0, 0, 0, 0] φ ∧
    e6GroupExt3Char (e6TorusAngle φ) = e6WeylChar ![0, 0, 0, 1, 0, 0] φ ∧
    e6GroupAdj650Char (e6TorusAngle φ) = e6WeylChar ![0, 1, 0, 0, 0, 0] φ + e6WeylChar ![1, 0, 0, 0, 0, 1] φ := by
  have hpow (m : ℕ) : e6PowerTrace m (e6TorusAngle φ) = e6Char27 (m • φ) := by
    unfold e6PowerTrace; rw [e6TorusAngle_pow]; exact e6Torus_angle_trace_eq_e6Char27 (m • φ)
  have hring := e6_fundamental_chars_and_tensor_ring φ
  have h27 : e6GroupChar27 (e6TorusAngle φ) = e6Char27 φ := e6Torus_angle_trace_eq_e6Char27 φ
  have h27b : e6GroupChar27Bar (e6TorusAngle φ) = e6Char27Bar φ := by
    unfold e6GroupChar27Bar; rw [show (e6TorusAngle φ).1.1.trace = e6Char27 φ from h27, (e6_chargeConj_outer_aut.2.2.2.2.2.2 φ).2.1]
  have he2 : e6GroupExt2Char (e6TorusAngle φ) = e6WeylChar ![0, 0, 1, 0, 0, 0] φ := by
    unfold e6GroupExt2Char; rw [hpow 1, one_nsmul, hpow 2, hring.2.2.2.2.1]
  refine ⟨hpow k, by rw [h27, hring.1.2.1], by rw [h27b, hring.1.2.2.1], he2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold e6GroupExt2BarChar; rw [he2, ← (e6WeylChar_props ![0, 0, 1, 0, 0, 0]).2.2.2.1 φ]; rfl
  · unfold e6GroupSym2Char; rw [hpow 1, one_nsmul, hpow 2, hring.2.2.2.2.2.2.1, hring.1.2.2.1]
  · unfold e6GroupChar351' e6GroupSym2Char; rw [hpow 1, one_nsmul, hpow 2, h27b, hring.2.2.2.2.2.2.1]; ring
  · unfold e6GroupExt3Char; rw [hpow 1, one_nsmul, hpow 2, hpow 3, hring.2.2.2.2.2.2.2]
  · unfold e6GroupAdj650Char; rw [h27, h27b, hring.2.2.1, hring.1.2.2.2]; ring

/-! ### 3. Concrete Branching on `T⁶`: `E₆ → F₄` (`27 = 1⊕26`, `78 = 52⊕26`) and `E₆ → (Spin(10)×U(1))/ℤ₄` -/

/-- Exact `E₆ → F₄` torus character branching (`27 = 1 ⊕ 26`, `27̄ = 1 ⊕ 26`, `78 = 52 ⊕ 26`). -/
theorem e6_to_f4_char_branching (θ : Fin 4 → ℝ) :
    e6TorusAngle (e6TorusToAngle 0 0 θ) = f4ToE6 (f4Torus θ) ∧
    e6WeylChar ![1, 0, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = 1 + f4WeylChar ![0, 0, 0, 1] θ ∧
    e6WeylChar ![0, 0, 0, 0, 0, 1] (e6TorusToAngle 0 0 θ) = 1 + f4WeylChar ![0, 0, 0, 1] θ ∧
    e6WeylChar ![0, 1, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = f4WeylChar ![1, 0, 0, 0] θ + f4WeylChar ![0, 0, 0, 1] θ := by
  have htor : e6TorusAngle (e6TorusToAngle 0 0 θ) = f4ToE6 (f4Torus θ) := by
    have hinv : e6AngleToTorus (e6TorusToAngle 0 0 θ) = (0, 0, θ) :=
      Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]) (Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle])
        (funext fun i => by fin_cases i <;> (simp [e6AngleToTorus, e6TorusToAngle]; try ring)))
    unfold e6TorusAngle; rw [hinv]; simp [e6Torus, e6PhaseTorus_zero]
  have h27 : e6WeylChar ![1, 0, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = 1 + f4WeylChar ![0, 0, 0, 1] θ := by
    rw [(e6_fundamental_chars_and_tensor_ring _).1.2.1, ← e6Torus_trace_eq_e6Char27,
      show e6Torus 0 0 θ = f4ToE6 (f4Torus θ) by simp [e6Torus, e6PhaseTorus_zero]]
    have htr : (f4ToE6 (f4Torus θ)).1.1.trace = (((f4Torus θ).1.1.trace : ℝ) : ℂ) := by
      simp [f4ToE6, Matrix.trace, Matrix.diag_apply]
    rw [htr, show (f4Torus θ).1.1.trace = 1 + (f4ToO26 (f4Torus θ)).1.trace by linarith [f4ToO26_trace (f4Torus θ)],
      Complex.ofReal_add, Complex.ofReal_one, f4Torus_trace26_eq_f4Char26, (f4_fundamental_chars_and_tensor_ring θ).1.2.1]
  have h27b : e6WeylChar ![0, 0, 0, 0, 0, 1] (e6TorusToAngle 0 0 θ) = 1 + f4WeylChar ![0, 0, 0, 1] θ := by
    rw [show ![0, 0, 0, 0, 0, 1] = e6ConjWt ![1, 0, 0, 0, 0, 0] by decide, (e6WeylChar_props _).2.2.2.1,
      h27, star_add, star_one, (f4WeylChar_props _).2.2.1]
  have h78 : e6WeylChar ![0, 1, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = f4WeylChar ![1, 0, 0, 0] θ + f4WeylChar ![0, 0, 0, 1] θ := by
    rw [(e6_fundamental_chars_and_tensor_ring _).1.2.2.2, (f4_fundamental_chars_and_tensor_ring θ).1.2.2,
      (f4_fundamental_chars_and_tensor_ring θ).1.2.1]
    let proj : (Fin 6 → ℤ) → (Fin 4 → ℤ) := fun c => f4ToC ![e6ToU c 0, e6ToU c 1, e6ToU c 2, e6ToU c 3]
    have htc (c : Fin 6 → ℤ) : torusChar 6 c (e6TorusToAngle 0 0 θ) = torusChar 4 (proj c) θ := by
      have h1 : torusChar 6 c (e6TorusToAngle 0 0 θ) = Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * e6TorusToAngle 0 0 θ i : ℝ) : ℂ)) * Complex.I) := by
        simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : torusChar 4 (proj c) θ = Complex.exp ((((∑ i : Fin 4, (proj c i : ℝ) * θ i : ℝ) : ℂ)) * Complex.I) := by
        simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
      have hpr (i : Fin 4) : (proj c i : ℝ) = match i with
          | 0 => (e6ToU c 0 : ℝ) | 1 => ((e6ToU c 1 - e6ToU c 0 : ℤ) : ℝ) / 2
          | 2 => ((e6ToU c 2 - e6ToU c 0 : ℤ) : ℝ) / 2 | 3 => ((e6ToU c 3 - e6ToU c 0 : ℤ) : ℝ) / 2 := by
        have hdiv2 (x y : ℤ) (h : x % 2 = y % 2) : (((x - y) / 2 : ℤ) : ℝ) = ((x - y : ℤ) : ℝ) / 2 := by
          have hqr : (((x - y) / 2 : ℤ) : ℝ) * 2 = ((x - y : ℤ) : ℝ) := by exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by omega))
          linarith
        fin_cases i
        · simp [proj, f4ToC]
        · exact hdiv2 _ _ ((isE6U_e6ToU c).1 1)
        · exact hdiv2 _ _ ((isE6U_e6ToU c).1 2)
        · exact hdiv2 _ _ ((isE6U_e6ToU c).1 3)
      rw [h1, h2]; congr 2; congr 1
      simp only [Fin.sum_univ_six, Fin.sum_univ_four, e6TorusToAngle, hpr, e6ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    let f4ShortL : List (Fin 4 → ℤ) :=
      ([![2, 0, 0, 0], ![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, -2, 0, 0], ![0, 0, 2, 0], ![0, 0, -2, 0], ![0, 0, 0, 2], ![0, 0, 0, -2],
        ![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1],
        ![-1, 1, 1, 1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, -1], ![-1, -1, 1, 1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![-1, -1, -1, -1]] : List (Fin 4 → ℤ)).map f4ToC
    let f4LongL : List (Fin 4 → ℤ) :=
      ([![2, 2, 0, 0], ![2, -2, 0, 0], ![-2, 2, 0, 0], ![-2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![-2, 0, 2, 0], ![-2, 0, -2, 0],
        ![2, 0, 0, 2], ![2, 0, 0, -2], ![-2, 0, 0, 2], ![-2, 0, 0, -2], ![0, 2, 2, 0], ![0, 2, -2, 0], ![0, -2, 2, 0], ![0, -2, -2, 0],
        ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, -2, 0, 2], ![0, -2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2], ![0, 0, -2, 2], ![0, 0, -2, -2]] : List (Fin 4 → ℤ)).map f4ToC
    let L0 := e6RootsList.filter fun α => decide (e6ToU α 4 + e6ToU α 5 = 0)
    let Lp := e6RootsList.filter fun α => decide (0 < e6ToU α 4 + e6ToU α 5)
    let Lm := e6RootsList.filter fun α => decide (e6ToU α 4 + e6ToU α 5 < 0)
    have hbij_list (L T : List (Fin 4 → ℤ)) (Lsrc : List (Fin 6 → ℤ)) (hL : L = Lsrc.map proj)
        (hnd : L.Nodup) (hsub : ∀ x ∈ L, x ∈ T) (hcard : T.toFinset.card ≤ L.length) :
        ∑ α ∈ Lsrc.toFinset, torusChar 4 (proj α) θ = ∑ c ∈ T.toFinset, torusChar 4 c θ := by
      have hsrc_nd : Lsrc.Nodup := (hL ▸ hnd).of_map proj
      have hset : L.toFinset = T.toFinset := Finset.eq_of_subset_of_card_le
        (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
        (by rw [List.toFinset_card_of_nodup hnd]; exact hcard)
      rw [List.sum_toFinset _ hsrc_nd, ← hset, List.sum_toFinset _ hnd, hL, List.map_map]; rfl
    have hL0 : ∑ α ∈ L0.toFinset, torusChar 4 (proj α) θ = ∑ c ∈ f4LongRoots, torusChar 4 c θ :=
      hbij_list (L0.map proj) f4LongL L0 rfl (by decide) (by decide) (by rw [show f4LongL.toFinset = f4LongRoots from rfl, card_f4LongRoots]; decide)
    have hLp : ∑ α ∈ Lp.toFinset, torusChar 4 (proj α) θ = ∑ c ∈ f4ShortRoots, torusChar 4 c θ :=
      hbij_list (Lp.map proj) f4ShortL Lp rfl (by decide) (by decide) (by rw [show f4ShortL.toFinset = f4ShortRoots from rfl, card_f4ShortRoots]; decide)
    have hLm : ∑ α ∈ Lm.toFinset, torusChar 4 (proj α) θ = ∑ c ∈ f4ShortRoots, torusChar 4 c θ :=
      hbij_list (Lm.map proj) f4ShortL Lm rfl (by decide) (by decide) (by rw [show f4ShortL.toFinset = f4ShortRoots from rfl, card_f4ShortRoots]; decide)
    have hsum : ∑ α ∈ CompactE6.e6Roots, torusChar 6 α (e6TorusToAngle 0 0 θ) =
        (∑ c ∈ f4LongRoots, torusChar 4 c θ) + 2 * (∑ c ∈ f4ShortRoots, torusChar 4 c θ) := by
      rw [Finset.sum_congr rfl fun α _ => htc α]
      rw [← Finset.sum_filter_add_sum_filter_not CompactE6.e6Roots (fun α => e6ToU α 4 + e6ToU α 5 = 0),
        ← Finset.sum_filter_add_sum_filter_not (CompactE6.e6Roots.filter fun α => ¬ e6ToU α 4 + e6ToU α 5 = 0) (fun α => 0 < e6ToU α 4 + e6ToU α 5)]
      have hS0 : CompactE6.e6Roots.filter (fun α => e6ToU α 4 + e6ToU α 5 = 0) = L0.toFinset := by ext α; simp [CompactE6.e6Roots, L0]
      have hSp : (CompactE6.e6Roots.filter fun α => ¬ e6ToU α 4 + e6ToU α 5 = 0).filter (fun α => 0 < e6ToU α 4 + e6ToU α 5) = Lp.toFinset := by
        ext α; simp only [CompactE6.e6Roots, Lp, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨fun ⟨⟨h, _⟩, hp⟩ => ⟨h, hp⟩, fun ⟨h, hp⟩ => ⟨⟨h, by omega⟩, hp⟩⟩
      have hSm : (CompactE6.e6Roots.filter fun α => ¬ e6ToU α 4 + e6ToU α 5 = 0).filter (fun α => ¬ 0 < e6ToU α 4 + e6ToU α 5) = Lm.toFinset := by
        ext α; simp only [CompactE6.e6Roots, Lm, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨fun ⟨⟨h, hne⟩, hnp⟩ => ⟨h, by omega⟩, fun ⟨h, hn⟩ => ⟨⟨h, by omega⟩, by omega⟩⟩
      rw [hS0, hSp, hSm, hL0, hLp, hLm]; ring
    unfold e6Char78 f4Char52 f4Char26; rw [hsum]; ring
  exact ⟨htor, h27, h27b, h78⟩

/-- Rank-6 `E₆` fundamental-weight angle vector for `e6Spin10Torus θ * e6U1X φ`. -/
def e6Spin10U1Angle (θ : Fin 5 → ℝ) (φ : ℝ) : Fin 6 → ℝ := e6VToAngle ![θ 0, θ 1, θ 2, θ 3, -θ 4, 2 * φ]

/-- `Spin(10)` adjoint (`45`) and chiral spinor (`16`) torus characters. -/
def spin10AdjChar (θ : Fin 5 → ℝ) : ℂ :=
  5 + ∑ i : Fin 5, ∑ j : Fin 5, if i.1 < j.1 then (4 * (Real.cos (θ i) * Real.cos (θ j) : ℝ) : ℂ) else 0
def spin10SpinorChar (θ : Fin 5 → ℝ) : ℂ :=
  ∑ ε ∈ spin10EvenSigns, phaseC ((∑ j : Fin 5, (if ε j then (-1 : ℝ) else 1) * θ j) / 2)

/-- Exact `E₆ → (Spin(10) × U(1))/ℤ₄` torus character branching (`27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁`
and `78 = 1₀ ⊕ 45₀ ⊕ 16₋₃ ⊕ 16̄₊₃`). -/
theorem e6_to_spin10_u1_char_branching (θ : Fin 5 → ℝ) (φ : ℝ) :
    let t : E6Spin10Subgroup := ⟨e6Spin10Torus θ * e6U1X φ, mul_mem (e6Spin10Torus_mem_spin10 θ) (e6U1X_mem_e6Spin10 φ)⟩
    e6TorusAngle (e6Spin10U1Angle θ φ) = t.1 ∧
    e6WeylChar ![1, 0, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
      (e6Spin10ToU1 t).1.trace + (e6Spin10ToU10 t).1.trace + (e6Spin10ToU16 t).1.trace ∧
    e6WeylChar ![1, 0, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
      phaseC (4 * φ) + phaseC (-2 * φ) * (∑ j : Fin 5, 2 * (Real.cos (θ j) : ℂ)) + phaseC φ * spin10SpinorChar θ ∧
    e6WeylChar ![0, 1, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
      1 + spin10AdjChar θ + phaseC (-3 * φ) * spin10SpinorChar θ + phaseC (3 * φ) * star (spin10SpinorChar θ) := by
  dsimp only
  have htor : e6TorusAngle (e6Spin10U1Angle θ φ) = e6Spin10Torus θ * e6U1X φ := by
    rw [e6TorusAngle_eq_e6TorusV, e6Spin10U1Angle, e6AngleToV_e6VToAngle]
    simp only [e6TorusV, e6Spin10Torus, e6U1X, e6Torus, f4TorusSO8, mul_assoc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← e6PhaseTorus_comm_f4Torus, ← mul_assoc, ← e6PhaseTorus_add]; congr 2 <;> ring
  have h27_tr : e6WeylChar ![1, 0, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) = (e6Spin10Torus θ * e6U1X φ).1.1.trace := by
    rw [(e6_fundamental_chars_and_tensor_ring _).1.2.1, ← e6Torus_angle_trace_eq_e6Char27, ← e6TorusAngle, htor]
  have h78 : e6WeylChar ![0, 1, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
      1 + spin10AdjChar θ + phaseC (-3 * φ) * spin10SpinorChar θ + phaseC (3 * φ) * star (spin10SpinorChar θ) := by
    rw [(e6_fundamental_chars_and_tensor_ring _).1.2.2.2, e6Char78, CompactE6.e6Roots, List.sum_toFinset _ e6RootsList_nodup]
    have htc (c : Fin 6 → ℤ) : torusChar 6 c (e6Spin10U1Angle θ φ) =
        phaseC (((e6ToU c 0 : ℝ) * θ 0 + (e6ToU c 1 : ℝ) * θ 1 + (e6ToU c 2 : ℝ) * θ 2 +
          (e6ToU c 3 : ℝ) * θ 3 - (e6ToU c 4 : ℝ) * θ 4 + (e6ToU c 5 : ℝ) * (2 * φ)) / 2) := by
      have h1 : torusChar 6 c (e6Spin10U1Angle θ φ) = Complex.exp ((((∑ i : Fin 6, (c i : ℝ) * e6Spin10U1Angle θ φ i : ℝ) : ℂ)) * Complex.I) := by
        simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1]; unfold phaseC; congr 2; congr 1
      simp only [e6Spin10U1Angle, e6VToAngle, e6TorusToAngle, f4SO8ToTorus, e6ToU, Fin.sum_univ_six,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    let fU (u : Fin 6 → ℤ) : ℂ := phaseC (((u 0 : ℝ) * θ 0 + (u 1 : ℝ) * θ 1 + (u 2 : ℝ) * θ 2 +
      (u 3 : ℝ) * θ 3 - (u 4 : ℝ) * θ 4 + (u 5 : ℝ) * (2 * φ)) / 2)
    have hsumR : (e6RootsList.map fun c => torusChar 6 c (e6Spin10U1Angle θ φ)).sum =
        ((e6RootsList.map e6ToU).map fU).sum := by rw [List.map_map]; exact congrArg List.sum (List.map_congr_left fun c _ => htc c)
    let d5U : List (Fin 6 → ℤ) := (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun j =>
      if i.1 < j.1 then ([false, true] : List Bool).flatMap fun bi => ([false, true] : List Bool).map fun bj =>
        Fin.lastCases 0 (fun k => if k = i then (if bi then -2 else 2) else if k = j then (if bj then -2 else 2) else 0) else []
    let spU : List (Fin 6 → ℤ) := e6EvenBools5.flatMap fun ε =>
      [Fin.lastCases 3 (fun k => if ε k then -1 else 1), Fin.lastCases (-3) (fun k => if ε k then 1 else -1)]
    have hUeq : e6RootsList.map e6ToU = d5U ++ spU := by decide
    have hd5 : (d5U.map fU).sum = ∑ i : Fin 5, ∑ j : Fin 5, if i.1 < j.1 then (4 * (Real.cos (θ i) * Real.cos (θ j) : ℝ) : ℂ) else 0 := by
      let s5 : Fin 5 → ℝ := ![θ 0, θ 1, θ 2, θ 3, -θ 4]
      have hfU_sum (u : Fin 6 → ℤ) : fU u = phaseC (((∑ k : Fin 5, (u k.castSucc : ℝ) * s5 k) + (u 5 : ℝ) * (2 * φ)) / 2) := by
        unfold fU; congr 1; simp only [Fin.sum_univ_five, s5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change ((u 0 : ℝ) * θ 0 + (u 1 : ℝ) * θ 1 + (u 2 : ℝ) * θ 2 + (u 3 : ℝ) * θ 3 - (u 4 : ℝ) * θ 4 + (u 5 : ℝ) * (2 * φ)) / 2 =
          ((u 0 : ℝ) * θ 0 + (u 1 : ℝ) * θ 1 + (u 2 : ℝ) * θ 2 + (u 3 : ℝ) * θ 3 + (u 4 : ℝ) * -θ 4 + (u 5 : ℝ) * (2 * φ)) / 2
        ring
      have hquad (i j : Fin 5) (hij : i.1 < j.1) :
          let mk (bi bj : Bool) : Fin 6 → ℤ := Fin.lastCases 0 (fun k => if k = i then (if bi then -2 else 2) else if k = j then (if bj then -2 else 2) else 0)
          fU (mk false false) + fU (mk false true) + fU (mk true false) + fU (mk true true) =
            (4 * (Real.cos (θ i) * Real.cos (θ j) : ℝ) : ℂ) := by
        intro mk
        have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hij
        have hmk (bi bj : Bool) : fU (mk bi bj) = phaseC ((if bi then -s5 i else s5 i) + (if bj then -s5 j else s5 j)) := by
          rw [hfU_sum]
          have h5 : mk bi bj 5 = 0 := Fin.lastCases_last
          have hsum5 : ∑ k : Fin 5, ((mk bi bj k.castSucc : ℤ) : ℝ) * s5 k =
              (if bi then (-2 : ℝ) else 2) * s5 i + (if bj then (-2 : ℝ) else 2) * s5 j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)]
            have hz : ∑ k ∈ (Finset.univ.erase i).erase j, ((mk bi bj k.castSucc : ℤ) : ℝ) * s5 k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
                have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [mk, hki, hkj]
            rw [hz, add_zero]; simp only [mk, Fin.lastCases_castSucc, ↓reduceIte, hne]
            cases bi <;> cases bj <;> simp
          rw [h5, hsum5]; congr 1; cases bi <;> cases bj <;> (simp; ring)
        have hcos (k : Fin 5) : Real.cos (s5 k) = Real.cos (θ k) := by
          fin_cases k <;> simp [s5, Real.cos_neg]
        rw [hmk false false, hmk false true, hmk true false, hmk true true]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hq (a b : ℝ) : phaseC (a + b) + phaseC (a + -b) + phaseC (-a + b) + phaseC (-a + -b) = (4 * (Real.cos a * Real.cos b : ℝ) : ℂ) := by
          rw [show phaseC (a + b) + phaseC (a + -b) + phaseC (-a + b) + phaseC (-a + -b) =
            (phaseC (a + b) + phaseC (-(a + b))) + (phaseC (a - b) + phaseC (-(a - b))) by
              simp only [show -(a + b) = -a + -b by ring, show a - b = a + -b by ring, show -(a + -b) = -a + b by ring]; ring,
            phaseC_add_neg, phaseC_add_neg, Real.cos_add, Real.cos_sub]; push_cast; ring
        rw [hq (s5 i) (s5 j), hcos i, hcos j]
      have hsum_flatMap {α : Type} (L : List α) (g : α → List ℂ) : (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
        induction L with | nil => rfl | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
      have hsum_fin5 (g : Fin 5 → ℂ) : ((List.finRange 5).map g).sum = ∑ i : Fin 5, g i := by
        simp [List.finRange, Fin.sum_univ_five]; ring
      rw [List.map_flatMap, hsum_flatMap, hsum_fin5]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.map_flatMap, hsum_flatMap, hsum_fin5]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · simpa [List.map_flatMap, hsum_flatMap, add_assoc] using hquad i j hij
      · rfl
    have hsp : (spU.map fU).sum = phaseC (-3 * φ) * spin10SpinorChar θ + phaseC (3 * φ) * star (spin10SpinorChar θ) := by
      let flip4 : (Fin 5 → Bool) → (Fin 5 → Bool) := fun ε k => if k = 4 then ε k else !ε k
      have hflip (ε : Fin 5 → Bool) :
          fU (Fin.lastCases (-3) (fun k => if ε k then 1 else -1)) =
            phaseC (-3 * φ) * phaseC ((∑ j : Fin 5, (if flip4 ε j then (-1 : ℝ) else 1) * θ j) / 2) ∧
          fU (Fin.lastCases 3 (fun k => if ε k then -1 else 1)) =
            phaseC (3 * φ) * star (phaseC ((∑ j : Fin 5, (if flip4 ε j then (-1 : ℝ) else 1) * θ j) / 2)) := by
        have h1 (b : Bool) : (Int.cast (if b then (1 : ℤ) else -1) : ℝ) = if !b then -1 else 1 := by cases b <;> simp
        have h3 (b : Bool) : (Int.cast (if b then (-1 : ℤ) else 1) : ℝ) = -(if !b then -1 else 1) := by cases b <;> simp
        have hneg (b : Bool) : (if !b then (-1 : ℝ) else 1) = -(if b then -1 else 1) := by cases b <;> simp
        have hl (a : ℤ) (g : Fin 5 → ℤ) : Fin.lastCases a g 0 = g 0 ∧ Fin.lastCases a g 1 = g 1 ∧ Fin.lastCases a g 2 = g 2 ∧
            Fin.lastCases a g 3 = g 3 ∧ Fin.lastCases a g 4 = g 4 ∧ Fin.lastCases a g 5 = a := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        rw [← phaseC_neg, ← phaseC_add, ← phaseC_add]; constructor
        · unfold fU; congr 1; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hl (-3) (fun k => if ε k then 1 else -1)
          dsimp only; rw [e0, e1, e2, e3, e4, e5]
          simp only [Fin.sum_univ_five, flip4, show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte, h1, hneg (ε 4)]; push_cast; ring
        · unfold fU; congr 1; obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hl 3 (fun k => if ε k then -1 else 1)
          dsimp only; rw [e0, e1, e2, e3, e4, e5]
          simp only [Fin.sum_univ_five, flip4, show (0 : Fin 5) ≠ 4 by decide, show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide, ↓reduceIte, h3, hneg (ε 4)]; push_cast; ring
      have hmap_sp : (spU.map fU).sum =
          (e6EvenBools5.map ((fun ε => phaseC (-3 * φ) * phaseC ((∑ j : Fin 5, (if ε j then (-1 : ℝ) else 1) * θ j) / 2)) ∘ flip4)).sum +
          (e6EvenBools5.map ((fun ε => phaseC (3 * φ) * star (phaseC ((∑ j : Fin 5, (if ε j then (-1 : ℝ) else 1) * θ j) / 2))) ∘ flip4)).sum := by
        have hsum_flatMap {α : Type} (L : List α) (g : α → List ℂ) : (L.flatMap g).sum = (L.map fun a => (g a).sum).sum := by
          induction L with | nil => rfl | cons a t ih => simp [List.flatMap_cons, List.sum_append, ih]
        rw [List.map_flatMap, hsum_flatMap]
        have hsplit : ∀ L : List (Fin 5 → Bool),
            (L.map fun ε => ([fU (Fin.lastCases 3 (fun k => if ε k then -1 else 1)), fU (Fin.lastCases (-3) (fun k => if ε k then 1 else -1))]).sum).sum =
            (L.map fun ε => fU (Fin.lastCases (-3) (fun k => if ε k then 1 else -1))).sum +
            (L.map fun ε => fU (Fin.lastCases 3 (fun k => if ε k then -1 else 1))).sum := fun L => by
          induction L with
          | nil => simp
          | cons a t ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
            simp only [List.sum_cons, List.sum_nil, add_zero]; ring
        simp only [List.map_cons, List.map_nil]
        rw [hsplit]; congr 1
        · exact congrArg List.sum (List.map_congr_left fun ε _ => (hflip ε).1)
        · exact congrArg List.sum (List.map_congr_left fun ε _ => (hflip ε).2)
      have hflip_list : (e6EvenBools5.map flip4).toFinset = spin10EvenSigns ∧ (e6EvenBools5.map flip4).Nodup :=
        ⟨by decide, by decide⟩
      have hsum_ev (g : (Fin 5 → Bool) → ℂ) : (e6EvenBools5.map (g ∘ flip4)).sum = ∑ ε ∈ spin10EvenSigns, g ε := by
        rw [← List.map_map, ← List.sum_toFinset _ hflip_list.2, hflip_list.1]
      rw [hmap_sp, hsum_ev, hsum_ev, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum]; rfl
    rw [hsumR, hUeq, List.map_append, List.sum_append, hd5, hsp]; unfold spin10AdjChar; ring
  exact ⟨htor, by rw [h27_tr]; exact e6Spin10_trace_branching ⟨e6Spin10Torus θ * e6U1X φ, mul_mem (e6Spin10Torus_mem_spin10 θ) (e6U1X_mem_e6Spin10 φ)⟩,
    by rw [h27_tr, e6Spin10Torus_trace_branching]; rfl, h78⟩

end
end EverythingIsALie.CompactLie.E6Chars
