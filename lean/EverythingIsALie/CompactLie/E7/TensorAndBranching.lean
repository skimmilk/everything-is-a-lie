/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.AllWeightChars
import EverythingIsALie.CompactLie.E7.WeylAndSubgroups

/-!
# `E₇` Fundamental Tensor Ring, Concrete `CompactE7` Group Characters, and Subgroup Branching

Builds on `CompactE7AllWeightChars`, `CompactE7WeylAndSubgroups`, and `CompactE6TensorAndBranching`
to prove:
1. Exact fundamental character matches (`1, 56, 133`), exact Weyl dimensions for trivial, all 7
   fundamentals (`133, 912, 8645, 365750, 27664, 1539, 56`), and `1463`, plus exact tensor,
   exterior, and symmetric ring identities:
   `56 ⊗ 56 = 1 ⊕ 133 ⊕ 1463 ⊕ 1539`, `Λ²(56) = 1 ⊕ 1539`, and `Sym²(56) = 133 ⊕ 1463`.
2. Concrete continuous conjugation-invariant `CompactE7` group characters (`e7GroupChar56`,
   `e7PowerTrace k`, `e7GroupExt2Char` = `1 ⊕ 1539`, `e7GroupSym2Char` = `133 ⊕ 1463`, and
   `e7GroupChar1539` = `1539`) matching `e7WeylChar` identically on `e7TorusAngle`.
3. Concrete maximal-subgroup torus character branching on `T⁷`:
   - `E₇ → (E₆ × U(1)) / ℤ₃`: `56 = 1_{-3} ⊕ 1_{+3} ⊕ 27_{+1} ⊕ 27̄_{-1}` and
     `133 = 1_0 ⊕ 78_0 ⊕ 27_{-2} ⊕ 27̄_{+2}`.
   - `E₇ → (Spin(12) × SU(2)) / ℤ₂`: `56 = (12, 2) ⊕ (32, 1)`.
   - `E₇ → SU(8) / ℤ₂`: `56 = 28 ⊕ 28̄`.
-/

namespace EverythingIsALie.CompactLie.E7Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. Fundamental Matches, Exact Dimensions, and Tensor/Exterior/Symmetric Ring Identities -/

private lemma e7WeylAlt_zero_of_orth_root {s : Fin 7 → ℤ} (h0 : ∃ α ∈ e7PosRoots, e7Inner α s = 0) (θ : Fin 7 → ℝ) :
    e7WeylAlt s θ = 0 := by
  obtain ⟨w, hw_dom⟩ := e7_exists_dom_in_orbit s
  have hnotst : ¬ e7CompactWeylData.IsStrictDom (w • s) := fun hst => by
    obtain ⟨α, hα, hdot⟩ := h0
    have hwαR : w • α ∈ CompactE7.e7Roots :=
      e7Weyl_mem_roots w (e7_root_and_weight_cards.2.2.2.2.1 ▸ Finset.mem_union_left _ hα)
    have hdot' : e7Inner (w • α) (w • s) = 0 := by rw [e7Inner_smul, hdot]
    have hws_pos (i : Fin 7) : 0 < (w • s) i := by simpa [e7CompactWeylData, e7SimpleCoroots] using hst i
    have hne0 : e7Gram *ᵥ (w • α) ≠ 0 := fun hz => by
      have hn := (e7_root_and_weight_cards.2.2.2.2.2.2.1 (w • α) hwαR).1
      rw [hz, dotProduct_zero] at hn; norm_num at hn
    obtain ⟨j, hj⟩ : ∃ j : Fin 7, (e7Gram *ᵥ (w • α)) j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne0 (funext hall)
    rw [e7Inner_comm] at hdot'
    rw [← e7_root_and_weight_cards.2.2.2.2.1, Finset.mem_union] at hwαR
    rcases hwαR with hpos | hneg
    · have hnn := e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 (w • α) hpos
      have hjpos : 0 < (e7Gram *ᵥ (w • α)) j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
      exact absurd hdot' (ne_of_gt (Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (hnn i))
        ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) hjpos⟩))
    · have hnp := e7_root_and_weight_cards.2.2.2.2.2.2.2.2.2 (w • α) hneg
      have hjneg : (e7Gram *ᵥ (w • α)) j < 0 := lt_of_le_of_ne (hnp j) hj
      have hp : 0 < ∑ i : Fin 7, (w • s) i * (-(e7Gram *ᵥ (w • α)) i) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (by linarith [hnp i]))
          ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) (by linarith)⟩
      have hsum : ∑ i : Fin 7, (w • s) i * (-(e7Gram *ᵥ (w • α)) i) = -((w • s) ⬝ᵥ (e7Gram *ᵥ (w • α))) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      unfold e7Inner at hdot'; exact absurd hdot' (ne_of_lt (by linarith))
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, (w • s) i = 0 := by
    by_contra hall; push Not at hall
    exact hnotst fun i => by simpa [e7CompactWeylData, e7SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
  have h0' : e7AlgAlt (w • s) = 0 :=
    e7AlgAlt_eq_zero_of_odd_fix (w := e7Refl i) (by rw [e7Refl_mulVec, hi, zero_smul, sub_zero]) (e7Refl_sign i)
  rw [e7AlgAlt_smul] at h0'; have h0s := congrArg ((e7WeylSign w : ℤ) • ·) h0'
  rw [smul_smul, e7_sign_sq, one_smul, smul_zero] at h0s; rw [← e7AlgEval_algAlt, h0s, map_zero]

private lemma e7WeylAlt_smul_eq (w : E7Weyl) {a b : Fin 7 → ℤ} (h : w • a = b) (θ : Fin 7 → ℝ) :
    e7WeylAlt b θ = ((e7WeylSign w : ℤ) : ℂ) * e7WeylAlt a θ := by
  rw [← h, ← e7AlgEval_algAlt, e7AlgAlt_smul, e7AlgEval_smul, e7AlgEval_algAlt]

private lemma e7WeylChar_zero_eq_of_split (lam : Fin 7 → ℕ) (d : ℕ)
    (hd : ((e6PosRootsList.map fun a => e7Inner (e7FromE6Q a 0) (e7Rho + e7DomWeight lam) / 2).prod *
        (e6Weights27List.map fun x => e7Inner (e7FromE6Q x 2) (e7Rho + e7DomWeight lam) / 2).prod) =
      (d : ℤ) * ((e6PosRootsList.map fun a => e7Height (e7FromE6Q a 0) / 2).prod *
        (e6Weights27List.map fun x => e7Height (e7FromE6Q x 2) / 2).prod)) :
    e7WeylChar lam 0 = (d : ℂ) := by
  have hev (α : Fin 7 → ℤ) (hα : α ∈ e7PosRootsList) (v : Fin 7 → ℤ) : 2 * (e7Inner α v / 2) = e7Inner α v := by
    have h2 : (2 : ℤ) ∣ e7Inner α v := by
      have hm := congrFun (congrArg (· *ᵥ v) e7Gram_mul_e7Cartan)
      have hαr : α ∈ CompactE7.e7Roots := by
        rw [← e7_root_and_weight_cards.2.2.2.2.1]; exact Finset.mem_union_left _ (List.mem_toFinset.mpr hα)
      have hz0 : e7CenterCharge α = 0 := (e7_root_and_weight_cards.2.2.2.2.2.2.1 α hαr).2
      have hαq : α ∈ e7RootLattice := by rw [e7RootLattice_eq_ker]; exact hz0
      have hdvd_gen : ∀ g ∈ e7RootLattice, (2 : ℤ) ∣ e7Inner g v := fun g hg =>
        AddSubgroup.closure_induction (p := fun u _ => (2 : ℤ) ∣ e7Inner u v)
          (by rintro _ ⟨k, rfl⟩
              have hGsr : e7Gram *ᵥ e7SimpleRoot k = (2 : ℤ) • Pi.single k 1 := by fin_cases k <;> decide
              rw [e7Inner_comm]; change (2 : ℤ) ∣ v ⬝ᵥ (e7Gram *ᵥ e7SimpleRoot k)
              rw [hGsr, dotProduct_smul, dotProduct_single]; exact ⟨v k, by simp⟩)
          ⟨0, by simp [e7Inner]⟩
          (fun a b _ _ ⟨ka, ha⟩ ⟨kb, hb⟩ => ⟨ka + kb, by rw [e7Inner_add_left, ha, hb]; ring⟩)
          (fun a _ ⟨ka, ha⟩ => ⟨-ka, by rw [e7Inner_neg_left, ha]; ring⟩) hg
      exact hdvd_gen α hαq
    exact Int.mul_ediv_cancel' h2
  have hprod_mul (v : Fin 7 → ℤ) :
      (e7PosRootsList.map fun α => e7Inner α v).prod =
        (2 : ℤ) ^ 63 * ((e6PosRootsList.map fun a => e7Inner (e7FromE6Q a 0) v / 2).prod *
          (e6Weights27List.map fun x => e7Inner (e7FromE6Q x 2) v / 2).prod) := by
    have h1 : (e7PosRootsList.map fun α => e7Inner α v).prod =
        (e7PosRootsList.map fun α => 2 * (e7Inner α v / 2)).prod := by
      congr 1; exact List.map_congr_left fun α hα => (hev α hα v).symm
    have hmul2 (L : List ℤ) : (L.map (2 * ·)).prod = (2 : ℤ) ^ L.length * L.prod := by
      induction L with | nil => simp | cons a t ih => simp [ih, pow_succ]; ring
    have hlen : e7PosRootsList.length = 63 := by
      rw [← List.toFinset_card_of_nodup e7PosRootsList_nodup]; exact e7_root_and_weight_cards.2.1
    rw [h1, show (e7PosRootsList.map fun α => 2 * (e7Inner α v / 2)) = (e7PosRootsList.map fun α => e7Inner α v / 2).map (2 * ·) by rw [List.map_map]; rfl,
      hmul2, List.length_map, hlen, e7PosRootsList, e7RootsP2List, List.map_append, List.prod_append, List.map_map, List.map_map]
    rfl
  refine e7WeylChar_zero_eq_of_div lam d ?_
  unfold e7Height at hd
  rw [hprod_mul (e7Rho + e7DomWeight lam), show (e7PosRootsList.map fun α => e7Height α).prod =
      (e7PosRootsList.map fun α => e7Inner α e7Rho).prod from rfl, hprod_mul e7Rho, hd]; ring

/-- Concrete fundamental `E₇` Weyl character matches (`1, 56, 133`), exact Weyl dimensions for all
7 fundamentals (`133, 912, 8645, 365750, 27664, 1539, 56`) plus `1` and `1463`, and exact tensor,
exterior, and symmetric ring identities (`56² = 1 + 133 + 1463 + 1539`, `Λ²(56) = 1 + 1539`,
`Sym²(56) = 133 + 1463`). -/
theorem e7_fundamental_chars_and_tensor_ring (θ : Fin 7 → ℝ) :
    (e7WeylChar ![0, 0, 0, 0, 0, 0, 0] θ = 1 ∧ e7WeylChar ![0, 0, 0, 0, 0, 0, 1] θ = e7Char56 θ ∧
      e7WeylChar ![1, 0, 0, 0, 0, 0, 0] θ = e7Char133 θ) ∧
    (e7WeylChar ![0, 0, 0, 0, 0, 0, 0] 0 = 1 ∧ e7WeylChar ![0, 0, 0, 0, 0, 0, 1] 0 = 56 ∧
      e7WeylChar ![1, 0, 0, 0, 0, 0, 0] 0 = 133 ∧ e7WeylChar ![0, 1, 0, 0, 0, 0, 0] 0 = 912 ∧
      e7WeylChar ![0, 0, 0, 0, 0, 1, 0] 0 = 1539 ∧ e7WeylChar ![0, 0, 1, 0, 0, 0, 0] 0 = 8645 ∧
      e7WeylChar ![0, 0, 0, 0, 1, 0, 0] 0 = 27664 ∧ e7WeylChar ![0, 0, 0, 1, 0, 0, 0] 0 = 365750 ∧
      e7WeylChar ![0, 0, 0, 0, 0, 0, 2] 0 = 1463) ∧
    (e7Char56 θ ^ 2 = 1 + e7Char133 θ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] θ + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] θ) ∧
    ((e7Char56 θ ^ 2 - e7Char56 (2 • θ)) / 2 = 1 + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] θ) ∧
    ((e7Char56 θ ^ 2 + e7Char56 (2 • θ)) / 2 = e7Char133 θ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] θ) := by
  have hC56 : Continuous e7Char56 := continuous_finsetSum _ fun c _ => continuous_torusChar 7 c
  have hC133 : Continuous e7Char133 := continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 7 c)
  have h56 (φ : Fin 7 → ℝ) : e7WeylChar ![0, 0, 0, 0, 0, 0, 1] φ = e7Char56 φ :=
    eq_of_e7WeylDenom_mul_eq (e7WeylChar_props _).1 hC56 (fun x => by
      rw [mul_comm, (e7WeylChar_props _).2.2.2.2.2, show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 0, 1] = e7Shift56 by decide, (e7_weylAlt_identities x).2.1]; rfl) φ
  have h133 (φ : Fin 7 → ℝ) : e7WeylChar ![1, 0, 0, 0, 0, 0, 0] φ = e7Char133 φ :=
    eq_of_e7WeylDenom_mul_eq (e7WeylChar_props _).1 hC133 (fun x => by
      rw [mul_comm, (e7WeylChar_props _).2.2.2.2.2, show e7Rho + e7DomWeight ![1, 0, 0, 0, 0, 0, 0] = e7Shift133 by decide, (e7_weylAlt_identities x).2.2.1]; rfl) φ
  have h56_sq (φ : Fin 7 → ℝ) :
      e7Char56 φ ^ 2 = 1 + e7Char133 φ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] φ + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] φ :=
    eq_of_e7WeylDenom_mul_eq (f := fun x => e7Char56 x ^ 2)
      (g := fun x => 1 + e7Char133 x + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] x + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] x)
      (hC56.pow 2) (((continuous_const.add hC133).add (e7WeylChar_props _).1).add (e7WeylChar_props _).1) (fun x => by
      rw [sq, (e7_weylAlt_identities x).2.2.2, mul_add, mul_add, mul_add, mul_one, (e7_weylAlt_identities x).2.2.1,
        mul_comm (e7WeylDenom x), (e7WeylChar_props ![0, 0, 0, 0, 0, 0, 2]).2.2.2.2.2,
        show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 0, 2] = e7Shift1463 by decide,
        mul_comm (e7WeylDenom x), (e7WeylChar_props ![0, 0, 0, 0, 0, 1, 0]).2.2.2.2.2,
        show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 1, 0] = e7Shift1539 by decide]; rfl) φ
  have hmul_2 (x : Fin 7 → ℝ) :
      e7WeylDenom x * e7Char56 (2 • x) = (e7Weights56List.map fun c => e7WeylAlt (e7Rho + 2 • c) x).sum := by
    let S2 : Finset (Fin 7 → ℤ) := e7Weights56.image (fun c => 2 • c)
    have hinj : Function.Injective (fun c : Fin 7 → ℤ => (2 : ℕ) • c) := fun a b h => funext fun i => by
      have hi := congrFun h i; simp only [Pi.smul_apply, nsmul_eq_mul] at hi; omega
    have h2e (c : Fin 7 → ℤ) : torusChar 7 c (2 • x) = torusChar 7 ((2 : ℕ) • c) x := by
      unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_; congr 1; simp [Pi.smul_apply]; ring
    have hc2 : e7Char56 (2 • x) = ∑ d ∈ S2, torusChar 7 d x := by
      rw [e7Char56, Finset.sum_image fun a _ b _ h => hinj h]; simp_rw [h2e]
    have hS2_inv (w : E7Weyl) (d : Fin 7 → ℤ) (hd : d ∈ S2) : w • d ∈ S2 := by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_image.mpr ⟨w • c, e7Weyl_mem_weights56 w hc, by
        change (2 : ℕ) • (w.val *ᵥ c) = w.val *ᵥ ((2 : ℕ) • c); rw [← natCast_zsmul, ← natCast_zsmul, Matrix.mulVec_smul]⟩
    change e7WeylAlt e7Rho x * e7Char56 (2 • x) = _
    rw [hc2, show e7WeylAlt e7Rho x * (∑ d ∈ S2, torusChar 7 d x) = ∑ d ∈ S2, e7WeylAlt (e7Rho + d) x by
      simpa [e7WeylAlt] using weylAlt_mul_invariant_char e7CompactWeylData e7Rho S2 (fun _ => 1) hS2_inv (fun _ _ _ => rfl) x,
      Finset.sum_image fun a _ b _ h => hinj h, e7Weights56, List.sum_toFinset _ e7Weights56List_nodup]
  have hfilt (L : List (Fin 7 → ℤ)) (x : Fin 7 → ℝ) :
      (L.map fun c => e7WeylAlt (e7Rho + (2 : ℕ) • c) x).sum =
        ((L.filter fun c => !(e7PosRootsList.any fun α => decide (e7Inner α (e7Rho + (2 : ℕ) • c) = 0))).map
          fun c => e7WeylAlt (e7Rho + (2 : ℕ) • c) x).sum := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases h : e7PosRootsList.any fun α => decide (e7Inner α (e7Rho + (2 : ℕ) • a) = 0)
      · simp
      · obtain ⟨α, hα, h0⟩ := List.any_eq_true.mp h
        have hzero := e7WeylAlt_zero_of_orth_root ⟨α, List.mem_toFinset.mpr hα, of_decide_eq_true h0⟩ x
        rw [hzero]; simp
  have hadams2_alt (x : Fin 7 → ℝ) :
      e7WeylDenom x * e7Char56 (2 • x) =
        e7WeylAlt e7Shift1463 x + e7WeylAlt e7Shift133 x - e7WeylAlt e7Shift1539 x - e7WeylAlt e7Rho x := by
    rw [hmul_2, hfilt,
      show e7Weights56List.filter (fun c => !(e7PosRootsList.any fun α => decide (e7Inner α (e7Rho + (2 : ℕ) • c) = 0))) =
        [![0, 0, 0, 0, 0, 0, 1], ![1, -1, -1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, -1], ![0, -1, 0, 1, -1, 1, -1]] by decide]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [show e7Rho + (2 : ℕ) • ![0, 0, 0, 0, 0, 0, 1] = e7Shift1463 by decide,
      e7WeylAlt_smul_eq (e7Refl 1 * e7Refl 2) (by decide : (e7Refl 1 * e7Refl 2) • e7Shift133 = e7Rho + (2 : ℕ) • ![1, -1, -1, 1, 0, 0, 0]),
      e7WeylAlt_smul_eq (e7Refl 6) (by decide : e7Refl 6 • e7Shift1539 = e7Rho + (2 : ℕ) • ![0, 0, 0, 0, 0, 1, -1]),
      e7WeylAlt_smul_eq (e7Refl 1 * e7Refl 4 * e7Refl 6) (by decide : (e7Refl 1 * e7Refl 4 * e7Refl 6) • e7Rho = e7Rho + (2 : ℕ) • ![0, -1, 0, 1, -1, 1, -1]),
      map_mul, map_mul, map_mul, e7Refl_sign, e7Refl_sign, e7Refl_sign, e7Refl_sign]; simp; ring
  have hadams2 (φ : Fin 7 → ℝ) :
      e7Char56 (2 • φ) = e7WeylChar ![0, 0, 0, 0, 0, 0, 2] φ + e7Char133 φ - e7WeylChar ![0, 0, 0, 0, 0, 1, 0] φ - 1 :=
    eq_of_e7WeylDenom_mul_eq (f := fun x => e7Char56 (2 • x))
      (g := fun x => e7WeylChar ![0, 0, 0, 0, 0, 0, 2] x + e7Char133 x - e7WeylChar ![0, 0, 0, 0, 0, 1, 0] x - 1)
      (hC56.comp (continuous_const_smul (2 : ℕ)))
      ((((e7WeylChar_props _).1.add hC133).sub (e7WeylChar_props _).1).sub continuous_const) (fun x => by
      rw [hadams2_alt, mul_sub, mul_sub, mul_add, mul_one, (e7_weylAlt_identities x).2.2.1,
        mul_comm (e7WeylDenom x), (e7WeylChar_props ![0, 0, 0, 0, 0, 0, 2]).2.2.2.2.2,
        show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 0, 2] = e7Shift1463 by decide,
        mul_comm (e7WeylDenom x), (e7WeylChar_props ![0, 0, 0, 0, 0, 1, 0]).2.2.2.2.2,
        show e7Rho + e7DomWeight ![0, 0, 0, 0, 0, 1, 0] = e7Shift1539 by decide]; rfl) φ
  refine ⟨⟨e7WeylChar_triv θ, h56 θ, h133 θ⟩,
    ⟨e7WeylChar_triv 0, by rw [h56, e7_char_dims_and_weylDims.1.2.1], by rw [h133, e7_char_dims_and_weylDims.1.2.2],
      e7WeylChar_zero_eq_of_split ![0, 1, 0, 0, 0, 0, 0] 912 (by decide),
      e7WeylChar_zero_eq_of_split ![0, 0, 0, 0, 0, 1, 0] 1539 (by decide),
      e7WeylChar_zero_eq_of_split ![0, 0, 1, 0, 0, 0, 0] 8645 (by decide),
      e7WeylChar_zero_eq_of_split ![0, 0, 0, 0, 1, 0, 0] 27664 (by decide),
      e7WeylChar_zero_eq_of_split ![0, 0, 0, 1, 0, 0, 0] 365750 (by decide),
      e7WeylChar_zero_eq_of_split ![0, 0, 0, 0, 0, 0, 2] 1463 (by decide)⟩,
    h56_sq θ, by linear_combination (h56_sq θ - hadams2 θ) / 2, by linear_combination (h56_sq θ + hadams2 θ) / 2⟩

/-! ### 2. Concrete Continuous Conjugation-Invariant `CompactE7` Group Characters -/

def e7GroupChar56 (g : CompactE7) : ℂ := g.1.1.trace
def e7PowerTrace (k : ℕ) (g : CompactE7) : ℂ := (g ^ k).1.1.trace
def e7GroupExt2Char (g : CompactE7) : ℂ := (e7PowerTrace 1 g ^ 2 - e7PowerTrace 2 g) / 2
def e7GroupSym2Char (g : CompactE7) : ℂ := (e7PowerTrace 1 g ^ 2 + e7PowerTrace 2 g) / 2
def e7GroupChar1539 (g : CompactE7) : ℂ := e7GroupExt2Char g - 1

private lemma continuous_e7_trace : Continuous (fun g : CompactE7 => g.1.1.trace) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
    ((continuous_subtype_val : Continuous fun g : Matrix.unitaryGroup (Fin 56) ℂ => g.1).comp continuous_subtype_val))

private lemma compactE7_trace_conj (h g : CompactE7) : (h * g * h⁻¹).1.1.trace = g.1.1.trace := by
  change (h.1.1 * g.1.1 * (h.1⁻¹).1).trace = g.1.1.trace
  rw [unit56_inv_val h.1, Matrix.trace_mul_cycle, unit56_h_mul h.1, Matrix.one_mul]

/-- Continuity, conjugation-invariance, and identity dimensions (`56, 1540, 1596, 1539`) of the
concrete `CompactE7` group characters. -/
theorem e7GroupChars_continuous_and_conj (k : ℕ) :
    (Continuous e7GroupChar56 ∧ Continuous (e7PowerTrace k) ∧ Continuous e7GroupExt2Char ∧
      Continuous e7GroupSym2Char ∧ Continuous e7GroupChar1539) ∧
    (∀ h g : CompactE7, e7GroupChar56 (h * g * h⁻¹) = e7GroupChar56 g ∧
      e7PowerTrace k (h * g * h⁻¹) = e7PowerTrace k g ∧
      e7GroupExt2Char (h * g * h⁻¹) = e7GroupExt2Char g ∧
      e7GroupSym2Char (h * g * h⁻¹) = e7GroupSym2Char g ∧
      e7GroupChar1539 (h * g * h⁻¹) = e7GroupChar1539 g) ∧
    (e7GroupChar56 1 = 56 ∧ e7GroupExt2Char 1 = 1540 ∧ e7GroupSym2Char 1 = 1596 ∧ e7GroupChar1539 1 = 1539) := by
  have hcp (m : ℕ) : Continuous (e7PowerTrace m) := continuous_e7_trace.comp (continuous_pow m)
  have hconj (m : ℕ) (h g : CompactE7) : e7PowerTrace m (h * g * h⁻¹) = e7PowerTrace m g := by
    unfold e7PowerTrace; rw [conj_pow, compactE7_trace_conj]
  have h1tr : (1 : CompactE7).1.1.trace = 56 := by change (1 : Mat56C).trace = 56; simp [Matrix.trace_one]
  have h1p (m : ℕ) : e7PowerTrace m 1 = 56 := by unfold e7PowerTrace; rw [one_pow, h1tr]
  have hce2 : Continuous e7GroupExt2Char := (((hcp 1).pow 2).sub (hcp 2)).div_const 2
  have hcs2 : Continuous e7GroupSym2Char := (((hcp 1).pow 2).add (hcp 2)).div_const 2
  refine ⟨⟨continuous_e7_trace, hcp k, hce2, hcs2, hce2.sub continuous_const⟩,
    fun h g => ⟨by simpa [e7GroupChar56, e7PowerTrace] using hconj 1 h g, hconj k h g,
      by simp only [e7GroupExt2Char, hconj], by simp only [e7GroupSym2Char, hconj],
      by simp only [e7GroupChar1539, e7GroupExt2Char, hconj]⟩,
    ⟨h1tr, by simp [e7GroupExt2Char, h1p]; norm_num, by simp [e7GroupSym2Char, h1p]; norm_num,
      by simp [e7GroupChar1539, e7GroupExt2Char, h1p]; norm_num⟩⟩

def e6CenterAngle7 : Fin 6 → ℝ :=
  ![2 * Real.pi / 3, 0, -(2 * Real.pi / 3), 0, 2 * Real.pi / 3, -(2 * Real.pi / 3)]

lemma e6TorusAngle_zero' : e6TorusAngle 0 = 1 := by
  have h0 : e6AngleToTorus 0 = (0, 0, 0) :=
    Prod.ext (by simp [e6AngleToTorus]) (Prod.ext (by simp [e6AngleToTorus]) (funext fun i => by fin_cases i <;> simp [e6AngleToTorus]))
  unfold e6TorusAngle; rw [h0]; exact e6TorusHom.map_one

lemma e6TorusAngle_add' (φ₁ φ₂ : Fin 6 → ℝ) : e6TorusAngle (φ₁ + φ₂) = e6TorusAngle φ₁ * e6TorusAngle φ₂ := by
  have hlin : e6AngleToTorus (φ₁ + φ₂) = ((e6AngleToTorus φ₁).1 + (e6AngleToTorus φ₂).1,
      (e6AngleToTorus φ₁).2.1 + (e6AngleToTorus φ₂).2.1, (e6AngleToTorus φ₁).2.2 + (e6AngleToTorus φ₂).2.2) :=
    Prod.ext (by simp [e6AngleToTorus]; ring) (Prod.ext (by simp [e6AngleToTorus]; ring)
      (funext fun i => by fin_cases i <;> (simp [e6AngleToTorus]; ring)))
  unfold e6TorusAngle; rw [hlin]
  exact e6TorusHom.map_mul (Multiplicative.ofAdd (e6AngleToTorus φ₁)) (Multiplicative.ofAdd (e6AngleToTorus φ₂))

lemma e7TorusAngle_zero : e7TorusAngle 0 = 1 := by
  rw [e7TorusAngle_eq_u1_e6, show e7AngleToU1 0 = 0 by simp [e7AngleToU1], u1ToE7_zero, one_mul,
    show e7AngleToE6 0 = 0 by ext i; fin_cases i <;> simp [e7AngleToE6, e7AngleToU1], e6TorusAngle_zero', map_one]

lemma e7TorusAngle_add (ψ₁ ψ₂ : Fin 7 → ℝ) : e7TorusAngle (ψ₁ + ψ₂) = e7TorusAngle ψ₁ * e7TorusAngle ψ₂ := by
  rw [e7TorusAngle_eq_u1_e6, e7TorusAngle_eq_u1_e6, e7TorusAngle_eq_u1_e6,
    show e7AngleToU1 (ψ₁ + ψ₂) = e7AngleToU1 ψ₁ + e7AngleToU1 ψ₂ by simp [e7AngleToU1]; ring,
    show e7AngleToE6 (ψ₁ + ψ₂) = e7AngleToE6 ψ₁ + e7AngleToE6 ψ₂ by ext i; fin_cases i <;> (simp [e7AngleToE6, e7AngleToU1]; ring),
    u1ToE7_add, e6TorusAngle_add', map_mul, mul_assoc, ← mul_assoc (u1ToE7 (e7AngleToU1 ψ₂)), u1ToE7_comm_e6ToE7, mul_assoc, ← mul_assoc]

lemma e7TorusAngle_pow (k : ℕ) (ψ : Fin 7 → ℝ) : (e7TorusAngle ψ) ^ k = e7TorusAngle (k • ψ) := by
  induction k with
  | zero => simp [e7TorusAngle_zero]
  | succ k ih => rw [pow_succ, ih, ← e7TorusAngle_add, succ_nsmul]

/-- Exact match between the concrete `CompactE7` group characters and `e7WeylChar` on `e7TorusAngle`. -/
theorem e7GroupChars_on_torus (k : ℕ) (ψ : Fin 7 → ℝ) :
    e7PowerTrace k (e7TorusAngle ψ) = e7Char56 (k • ψ) ∧
    e7GroupChar56 (e7TorusAngle ψ) = e7WeylChar ![0, 0, 0, 0, 0, 0, 1] ψ ∧
    e7GroupExt2Char (e7TorusAngle ψ) = 1 + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] ψ ∧
    e7GroupSym2Char (e7TorusAngle ψ) = e7WeylChar ![1, 0, 0, 0, 0, 0, 0] ψ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] ψ ∧
    e7GroupChar1539 (e7TorusAngle ψ) = e7WeylChar ![0, 0, 0, 0, 0, 1, 0] ψ := by
  have hpow (m : ℕ) : e7PowerTrace m (e7TorusAngle ψ) = e7Char56 (m • ψ) := by
    unfold e7PowerTrace; rw [e7TorusAngle_pow]; exact e7Torus_angle_trace_eq_e7Char56 (m • ψ)
  have hring := e7_fundamental_chars_and_tensor_ring ψ
  have h56 : e7GroupChar56 (e7TorusAngle ψ) = e7Char56 ψ := e7Torus_angle_trace_eq_e7Char56 ψ
  have he2 : e7GroupExt2Char (e7TorusAngle ψ) = 1 + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] ψ := by
    unfold e7GroupExt2Char; rw [hpow 1, one_nsmul, hpow 2, hring.2.2.2.1]
  refine ⟨hpow k, by rw [h56, hring.1.2.1], he2, ?_, ?_⟩
  · unfold e7GroupSym2Char; rw [hpow 1, one_nsmul, hpow 2, hring.2.2.2.2, hring.1.2.2]
  · unfold e7GroupChar1539; rw [he2]; ring

/-! ### 3. Concrete Maximal-Subgroup Branching on `T⁷`: `(E₆×U(1))/ℤ₃`, `(Spin(12)×SU(2))/ℤ₂`, `SU(8)/ℤ₂` -/

/-- Fundamental-weight `T⁷` angle vector for `u1ToE7 s * e6ToE7 (e6TorusAngle φ)`. -/
def e7E6U1Angle (φ : Fin 6 → ℝ) (s : ℝ) : Fin 7 → ℝ :=
  ![φ 0 - 2 * s, φ 1 - 3 * s, φ 2 - 4 * s, φ 3 - 6 * s, φ 4 - 5 * s, φ 5 - 4 * s, -3 * s]

/-- **Exact `E₇ → (E₆ × U(1)) / ℤ₃` Torus Character Branching:**
`56 = 1_{-3} ⊕ 1_{+3} ⊕ 27_{+1} ⊕ 27̄_{-1}` and `133 = 1_0 ⊕ 78_0 ⊕ 27_{-2} ⊕ 27̄_{+2}`. -/
theorem e7_to_e6_u1_char_branching (φ : Fin 6 → ℝ) (s : ℝ) :
    e7TorusAngle (e7E6U1Angle φ s) = u1ToE7 s * e6ToE7 (e6TorusAngle φ) ∧
    e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7E6U1Angle φ s) =
      phaseC (-3 * s) + phaseC (3 * s) + phaseC s * e6Char27 φ + phaseC (-s) * e6Char27Bar φ ∧
    e7WeylChar ![1, 0, 0, 0, 0, 0, 0] (e7E6U1Angle φ s) =
      1 + e6Char78 φ + phaseC (-2 * s) * e6Char27 φ + phaseC (2 * s) * e6Char27Bar φ := by
  have hu1 : e7AngleToU1 (e7E6U1Angle φ s) = s := by simp [e7AngleToU1, e7E6U1Angle]; ring
  have he6 : e7AngleToE6 (e7E6U1Angle φ s) = φ := by ext i; fin_cases i <;> (simp [e7AngleToE6, e7E6U1Angle, e7AngleToU1]; ring)
  have htor : e7TorusAngle (e7E6U1Angle φ s) = u1ToE7 s * e6ToE7 (e6TorusAngle φ) := by
    rw [e7TorusAngle_eq_u1_e6, hu1, he6]
  have htc (w : Fin 7 → ℤ) : torusChar 7 w (e7E6U1Angle φ s) = phaseC (-(e7ChargeQ w : ℝ) * s) * torusChar 6 (e7Proj6 w) φ := by
    simp only [torusChar, Fin.prod_univ_seven, Fin.prod_univ_six, ← Complex.exp_add, phaseC]; congr 1
    simp only [e7E6U1Angle, e7ChargeQ, e7Proj6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have h56 : e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7E6U1Angle φ s) =
      phaseC (-3 * s) + phaseC (3 * s) + phaseC s * e6Char27 φ + phaseC (-s) * e6Char27Bar φ := by
    rw [← (e7GroupChars_on_torus 1 _).2.1, e7GroupChar56, htor]
    have htr : (u1ToE7 s * e6ToE7 (e6TorusAngle φ)).1.1.trace =
        phaseC (-3 * s) + phaseC s * (e6TorusAngle φ).1.1.trace +
        phaseC (-s) * (CompactE6Group.e6ChargeConj (e6TorusAngle φ)).1.1.trace + phaseC (3 * s) := by
      change (u1E7Mat s * blockFreud56 1 (e6TorusAngle φ).1.1 (CompactE6Group.e6ChargeConj (e6TorusAngle φ)).1.1 1).trace = _
      rw [u1E7Mat, blockFreud56_mul, blockFreud56_trace, mul_one, mul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    rw [htr, e6ChargeConj_trace, show (e6TorusAngle φ).1.1.trace = e6Char27 φ from e6Torus_angle_trace_eq_e6Char27 φ,
      (e6_chargeConj_outer_aut.2.2.2.2.2.2 φ).2.1]; ring
  have h133 : e7WeylChar ![1, 0, 0, 0, 0, 0, 0] (e7E6U1Angle φ s) =
      1 + e6Char78 φ + phaseC (-2 * s) * e6Char27 φ + phaseC (2 * s) * e6Char27Bar φ := by
    have hlmul (c : ℂ) (L : List ℂ) : c * L.sum = (L.map (c * ·)).sum := by
      induction L with | nil => simp | cons a t ih => simp [mul_add, ih]
    have hlstar (L : List ℂ) : star L.sum = (L.map star).sum := by
      induction L with | nil => simp | cons a t ih => simp [ih]
    rw [(e7_fundamental_chars_and_tensor_ring _).1.2.2, e7Char133, CompactE7.e7Roots, List.sum_toFinset _ e7RootsList_nodup, e7RootsList]
    simp only [List.map_append, List.sum_append]
    have h0 : (e7Roots0List.map fun α => torusChar 7 α (e7E6U1Angle φ s)).sum = ∑ a ∈ CompactE6.e6Roots, torusChar 6 a φ := by
      rw [CompactE6.e6Roots, List.sum_toFinset _ e6RootsList_nodup, e7Roots0List, List.map_map]
      congr 1; refine List.map_congr_left fun a ha => ?_
      simp only [Function.comp_apply]
      rw [htc, e7Proj6_e7FromE6Q,
        e7ChargeQ_e7FromE6Q (by rw [(e6_root_and_weight_cards.2.2.2.2.2.2.2.1 a (List.mem_toFinset.mpr ha)).2]; simp)]
      simp [phaseC_zero]
    have hp2 : (e7RootsP2List.map fun α => torusChar 7 α (e7E6U1Angle φ s)).sum = phaseC (-2 * s) * e6Char27 φ := by
      rw [e6Char27, e6Weights27, List.sum_toFinset _ e6Weights27List_nodup, hlmul, e7RootsP2List, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply]
      rw [htc, e7Proj6_e7FromE6Q,
        e7ChargeQ_e7FromE6Q (by rw [(e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide)]; push_cast; ring
    have hm2 : (e7RootsM2List.map fun α => torusChar 7 α (e7E6U1Angle φ s)).sum = phaseC (2 * s) * e6Char27Bar φ := by
      rw [show e6Char27Bar φ = star (e6Char27 φ) from ((e6_chargeConj_outer_aut.2.2.2.2.2.2 φ).2.1).symm,
        e6Char27, e6Weights27, List.sum_toFinset _ e6Weights27List_nodup, hlstar, hlmul, e7RootsM2List, List.map_map, List.map_map, List.map_map]
      congr 1; refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply]
      rw [htc, e7Proj6_e7FromE6Q,
        e7ChargeQ_e7FromE6Q (by rw [map_neg, (e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide), star_torusChar,
        show -((-2 : ℤ) : ℝ) * s = 2 * s by push_cast; ring]
    rw [h0, hp2, hm2, e6Char78]; ring
  exact ⟨htor, h56, h133⟩

/-- Fundamental-weight `T⁷` angle vector for `e7Spin12SU2Torus η τ`. -/
def e7Spin12SU2Angle (η : Fin 6 → ℝ) (τ : ℝ) : Fin 7 → ℝ :=
  e7TorusToAngle ((η 5 - τ) / 3) ((3 * η 4 - η 5 - 2 * τ) / 6) ((η 5 + 2 * τ) / 3)
    ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
      (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2]

/-- **Exact `E₇ → (Spin(12) × SU(2)) / ℤ₂` Torus Character Branching (`56 = (12, 2) ⊕ (32, 1)`).** -/
theorem e7_to_spin12_su2_char_branching (η : Fin 6 → ℝ) (τ : ℝ) :
    let t : E7Spin12SU2Subgroup := ⟨e7TorusAngle (e7Spin12SU2Angle η τ), e7TorusAngle_mem_e7Spin12SU2 _⟩
    e7TorusAngle (e7Spin12SU2Angle η τ) = e7Spin12SU2Torus η τ ∧
    e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7Spin12SU2Angle η τ) = (e7Spin12ToU24 t).1.trace + (e7Spin12ToU32 t).1.trace ∧
    e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7Spin12SU2Angle η τ) =
      2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) +
      ∑ ε ∈ spin12OddSigns, phaseC ((∑ j : Fin 6, (if ε j then (-1 : ℝ) else 1) * η j) / 2) := by
  dsimp only
  have htor : e7TorusAngle (e7Spin12SU2Angle η τ) = e7Spin12SU2Torus η τ := by
    have hinv : e7AngleToTorus (e7Spin12SU2Angle η τ) =
        ((η 5 - τ) / 3, (3 * η 4 - η 5 - 2 * τ) / 6, (η 5 + 2 * τ) / 3,
          ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
            (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2]) := by
      have h6 : e6AngleToTorus (e6TorusToAngle ((3 * η 4 - η 5 - 2 * τ) / 6) ((η 5 + 2 * τ) / 3)
          ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
            (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2]) =
          ((3 * η 4 - η 5 - 2 * τ) / 6, (η 5 + 2 * τ) / 3,
            ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
              (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2]) :=
        Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]; try ring)
          (Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]; try ring)
            (funext fun k => by fin_cases k <;> (simp [e6AngleToTorus, e6TorusToAngle]; try ring)))
      have heq6 : (![e7Spin12SU2Angle η τ 0 + 2 * -(e7Spin12SU2Angle η τ 6 / 3),
          e7Spin12SU2Angle η τ 1 + 3 * -(e7Spin12SU2Angle η τ 6 / 3),
          e7Spin12SU2Angle η τ 2 + 4 * -(e7Spin12SU2Angle η τ 6 / 3),
          e7Spin12SU2Angle η τ 3 + 6 * -(e7Spin12SU2Angle η τ 6 / 3),
          e7Spin12SU2Angle η τ 4 + 5 * -(e7Spin12SU2Angle η τ 6 / 3),
          e7Spin12SU2Angle η τ 5 + 4 * -(e7Spin12SU2Angle η τ 6 / 3)] : Fin 6 → ℝ) =
          e6TorusToAngle ((3 * η 4 - η 5 - 2 * τ) / 6) ((η 5 + 2 * τ) / 3)
            ![(η 0 - η 1 - η 2 - η 3) / 2, (η 0 + η 1 - η 2 - η 3) / 2,
              (η 0 - η 1 + η 2 - η 3) / 2, (η 0 - η 1 - η 2 + η 3) / 2] := by
        ext k; fin_cases k <;> (simp [e7Spin12SU2Angle, e7TorusToAngle]; ring)
      simp only [e7AngleToTorus, heq6, h6]
      refine Prod.ext (by simp [e7Spin12SU2Angle, e7TorusToAngle]; ring) rfl
    unfold e7TorusAngle; rw [hinv]; rfl
  have htr : e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7Spin12SU2Angle η τ) = (e7TorusAngle (e7Spin12SU2Angle η τ)).1.1.trace :=
    (e7GroupChars_on_torus 1 _).2.1.symm
  refine ⟨htor, htr.trans (e7Spin12SU2_trace_branching ⟨e7TorusAngle (e7Spin12SU2Angle η τ), e7TorusAngle_mem_e7Spin12SU2 _⟩), ?_⟩
  rw [htr, htor, e7Spin12SU2Torus_trace_branching]

/-- **Exact `E₇ → SU(8) / ℤ₂` Torus Character Branching (`56 = 28 ⊕ 28̄`):** `χ₅₆ = ∑_{i<j} 2 cos(λ_i + λ_j)`. -/
def e7SU8Angle (lam : Fin 8 → ℝ) : Fin 7 → ℝ :=
  let t := (lam 6 + lam 7) / 2
  e7Spin12SU2Angle ![-(lam 0 + t), lam 1 + t, lam 2 + t, lam 3 + t, lam 4 + t, lam 5 + t] ((lam 6 - lam 7) / 2)

theorem e7_to_su8_char_branching (lam : Fin 8 → ℝ) (hsum : ∑ i : Fin 8, lam i = 0) :
    e7TorusAngle (e7SU8Angle lam) = e7SU8Torus lam ∧
    e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7SU8Angle lam) = ∑ p ∈ su8Pairs28, 2 * (Real.cos (lam p.1 + lam p.2) : ℂ) := by
  have htor : e7TorusAngle (e7SU8Angle lam) = e7SU8Torus lam := (e7_to_spin12_su2_char_branching _ _).1
  refine ⟨htor, ?_⟩
  rw [← (e7GroupChars_on_torus 1 _).2.1, e7GroupChar56, htor, e7SU8Torus_trace_branching lam hsum]

/-! ### 4. Exact `E₆` Torus Period Lattice Helper (for `T⁷` Period Lattice & Orbit Separation) -/

lemma e6TorusAngle_zsmul' (k : ℤ) (φ : Fin 6 → ℝ) :
    e6TorusAngle ((k : ℝ) • φ) = (e6TorusAngle φ) ^ k := by
  let hom : Multiplicative (Fin 6 → ℝ) →* CompactE6 :=
    { toFun := fun x => e6TorusAngle (Multiplicative.toAdd x)
      map_one' := e6TorusAngle_zero'
      map_mul' := fun x y => e6TorusAngle_add' _ _ }
  have h := map_zpow hom (Multiplicative.ofAdd φ) k
  change e6TorusAngle (k • φ) = (e6TorusAngle φ) ^ k at h
  rwa [show k • φ = (k : ℝ) • φ by ext i; simp [zsmul_eq_mul]] at h

private lemma e6TorusAngle_tri_act' (φ : Fin 6 → ℝ) (M : TriC) :
    let v := e6AngleToV φ
    let A := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).1
    let B := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).2.1
    let C := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).2.2
    (∀ i j : Fin 3, A i j = phaseC (e6TriA v i - e6TriB v j) * M.1 i j) ∧
    (∀ i j : Fin 3, B i j = phaseC (e6TriB v i - e6TriC v j) * M.2.1 i j) ∧
    (∀ i j : Fin 3, C i j = phaseC (e6TriC v i - e6TriA v j) * M.2.2 i j) := by
  dsimp only
  have hact : albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M) =
      su3CubedTri (su3Diag (e6TriA (e6AngleToV φ)) (e6TriA_sum _))
        (su3Diag (e6TriB (e6AngleToV φ)) (e6TriB_sum _))
        (su3Diag (e6TriC (e6AngleToV φ)) (e6TriC_sum _)) M := by
    rw [e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed]
    change albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ triToAlbert M) = _
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert, albertToTri_triToAlbert]
  have hdiag (a b : Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
      (Matrix.diagonal (fun k => phaseC (a k)) * X * (Matrix.diagonal (fun k => phaseC (b k)))ᴴ) i j =
        phaseC (a i - b j) * X i j := by
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Pi.star_apply, ← phaseC_neg, sub_eq_add_neg, phaseC_add]; ring
  rw [hact]; exact ⟨fun i j => hdiag _ _ M.1 i j, fun i j => hdiag _ _ M.2.1 i j, fun i j => hdiag _ _ M.2.2 i j⟩

private lemma e6TorusAngle_periodic_int {φ₁ φ₂ : Fin 6 → ℝ} {k : Fin 6 → ℤ}
    (hk : ∀ i, φ₁ i = φ₂ i + 2 * Real.pi * (k i : ℝ)) : e6TorusAngle φ₁ = e6TorusAngle φ₂ := by
  have hsh {a b : ℝ} (n : ℤ) (hab : a = b + 2 * Real.pi * (n : ℝ)) : phaseC a = phaseC b := by
    rw [hab, phaseC_add, phaseC_two_pi_mul n, mul_one]
  have hA : ∀ i j : Fin 3, phaseC (e6TriA (e6AngleToV φ₁) i - e6TriB (e6AngleToV φ₁) j) =
      phaseC (e6TriA (e6AngleToV φ₂) i - e6TriB (e6AngleToV φ₂) j) := fun i j => by
    fin_cases i <;> fin_cases j
    · exact hsh (k 0) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 1 - k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 0 + k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 0 - k 1) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 0 - k 1 + k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 0 - k 2 + k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 1 - k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 0 + k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
  have hB : ∀ i j : Fin 3, phaseC (e6TriB (e6AngleToV φ₁) i - e6TriC (e6AngleToV φ₁) j) =
      phaseC (e6TriB (e6AngleToV φ₂) i - e6TriC (e6AngleToV φ₂) j) := fun i j => by
    fin_cases i <;> fin_cases j
    · exact hsh (-k 0 + k 1 + k 2 - k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 0 + k 3 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 0 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 2 - k 3 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 1 + k 3 - k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 1 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 0 + k 1 - k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 0 - k 2 + k 3 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 0 - k 2 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
  have hC : ∀ i j : Fin 3, phaseC (e6TriC (e6AngleToV φ₁) i - e6TriA (e6AngleToV φ₁) j) =
      phaseC (e6TriC (e6AngleToV φ₂) i - e6TriA (e6AngleToV φ₂) j) := fun i j => by
    fin_cases i <;> fin_cases j
    · exact hsh (-k 1 - k 2 + k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 2 + k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 1 + k 3 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 3 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 1 - k 3 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 2 - k 3 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (-k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 1 - k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
    · exact hsh (k 2 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring)
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  let M : TriC := albertToTri (Pi.single idx 1)
  have h1 := e6TorusAngle_tri_act' φ₁ M; have h2 := e6TorusAngle_tri_act' φ₂ M; dsimp only at h1 h2
  have hEq : albertToTri ((e6TorusAngle φ₁).1.1 *ᵥ triToAlbert M) = albertToTri ((e6TorusAngle φ₂).1.1 *ᵥ triToAlbert M) :=
    Prod.ext (by ext i j; rw [h1.1, h2.1, hA]) (Prod.ext (by ext i j; rw [h1.2.1, h2.2.1, hB]) (by ext i j; rw [h1.2.2, h2.2.2, hC]))
  have hR := congrArg triToAlbert hEq; rwa [triToAlbert_albertToTri, triToAlbert_albertToTri, triToAlbert_albertToTri] at hR

lemma e6TorusAngle_eq_iff_int_shift (φ₁ φ₂ : Fin 6 → ℝ) :
    e6TorusAngle φ₁ = e6TorusAngle φ₂ ↔ ∃ m : Fin 6 → ℤ, ∀ i, φ₁ i = φ₂ i + 2 * Real.pi * (m i : ℝ) := by
  have hph_iff (a b : ℝ) : phaseC a = phaseC b ↔ ∃ n : ℤ, a = b + 2 * Real.pi * (n : ℝ) := by
    constructor
    · intro h; obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      exact ⟨n, by linarith⟩
    · rintro ⟨n, rfl⟩; rw [phaseC_add, phaseC_two_pi_mul n, mul_one]
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => e6TorusAngle_periodic_int hk⟩
  have hA (i j : Fin 3) : phaseC (e6TriA (e6AngleToV φ₁) i - e6TriB (e6AngleToV φ₁) j) =
      phaseC (e6TriA (e6AngleToV φ₂) i - e6TriB (e6AngleToV φ₂) j) := by
    have hm := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ triToAlbert (Matrix.single i j 1, 0, 0))).1 i j) h
    simpa [(e6TorusAngle_tri_act' φ₁ _).1 i j, (e6TorusAngle_tri_act' φ₂ _).1 i j] using hm
  have hC (i j : Fin 3) : phaseC (e6TriC (e6AngleToV φ₁) i - e6TriA (e6AngleToV φ₁) j) =
      phaseC (e6TriC (e6AngleToV φ₂) i - e6TriA (e6AngleToV φ₂) j) := by
    have hm := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ triToAlbert (0, 0, Matrix.single i j 1))).2.2 i j) h
    simpa [(e6TorusAngle_tri_act' φ₁ _).2.2 i j, (e6TorusAngle_tri_act' φ₂ _).2.2 i j] using hm
  have he0 : phaseC (φ₁ 0) = phaseC (φ₂ 0) := by
    have h00 := hA 0 0
    rwa [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 0 = φ₁ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 0 = φ₂ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring] at h00
  have he5 : phaseC (φ₁ 5) = phaseC (φ₂ 5) := by
    have h11 := congrArg star (hA 1 1)
    rw [show e6TriA (e6AngleToV φ₁) 1 - e6TriB (e6AngleToV φ₁) 1 = -φ₁ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      show e6TriA (e6AngleToV φ₂) 1 - e6TriB (e6AngleToV φ₂) 1 = -φ₂ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring] at h11
    simpa only [← phaseC_neg, neg_neg] using h11
  have he1 : phaseC (φ₁ 1) = phaseC (φ₂ 1) := by
    have h01 := hA 0 1
    rw [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 1 = φ₁ 1 + -φ₁ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 1 = φ₂ 1 + -φ₂ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      phaseC_add, phaseC_add, phaseC_neg, phaseC_neg, he5] at h01
    exact mul_right_cancel₀ (star_ne_zero.mpr (Complex.exp_ne_zero _)) h01
  have he2 : phaseC (φ₁ 2) = phaseC (φ₂ 2) := by
    have h02 := hA 0 2
    rw [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 2 = φ₁ 2 + -φ₁ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 2 = φ₂ 2 + -φ₂ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
      phaseC_add, phaseC_add, phaseC_neg, phaseC_neg, he0] at h02
    exact mul_right_cancel₀ (star_ne_zero.mpr (Complex.exp_ne_zero _)) h02
  have he4 : phaseC (φ₁ 4) = phaseC (φ₂ 4) := by
    have h20 := hC 2 0
    rw [show e6TriC (e6AngleToV φ₁) 2 - e6TriA (e6AngleToV φ₁) 0 = -φ₁ 4 + φ₁ 5 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
      show e6TriC (e6AngleToV φ₂) 2 - e6TriA (e6AngleToV φ₂) 0 = -φ₂ 4 + φ₂ 5 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
      phaseC_add, phaseC_add, phaseC_neg, phaseC_neg, he5] at h20
    exact star_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h20)
  have he3 : phaseC (φ₁ 3) = phaseC (φ₂ 3) := by
    have h10 := hC 1 0
    rw [show e6TriC (e6AngleToV φ₁) 1 - e6TriA (e6AngleToV φ₁) 0 = -φ₁ 3 + φ₁ 4 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
      show e6TriC (e6AngleToV φ₂) 1 - e6TriA (e6AngleToV φ₂) 0 = -φ₂ 3 + φ₂ 4 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
      phaseC_add, phaseC_add, phaseC_neg, phaseC_neg, he4] at h10
    exact star_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h10)
  have hall (i : Fin 6) : ∃ n : ℤ, φ₁ i = φ₂ i + 2 * Real.pi * (n : ℝ) := by
    fin_cases i; exacts [(hph_iff _ _).mp he0, (hph_iff _ _).mp he1, (hph_iff _ _).mp he2,
      (hph_iff _ _).mp he3, (hph_iff _ _).mp he4, (hph_iff _ _).mp he5]
  exact ⟨fun i => (hall i).choose, fun i => (hall i).choose_spec⟩

lemma e6TorusAngle_centerAngle' : e6TorusAngle e6CenterAngle7 = e6CenterGen := by
  have h1 : e6TorusAngle (e6TorusToAngle (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0) = e6CenterGen := by
    have hinv : e6AngleToTorus (e6TorusToAngle (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0) = (-(2 * Real.pi / 3), -(2 * Real.pi / 3), 0) :=
      Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]; try ring) (Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]; try ring)
        (funext fun i => by fin_cases i <;> (simp [e6AngleToTorus, e6TorusToAngle]; try ring)))
    unfold e6TorusAngle; rw [hinv]; exact e6Torus_hits_center.2
  rw [← h1, e6TorusAngle_eq_iff_int_shift]
  exact ⟨![1, 0, 0, 0, 0, -1], fun i => by fin_cases i <;> (simp [e6CenterAngle7, e6TorusToAngle]; try ring)⟩

end
end EverythingIsALie.CompactLie.E7Chars
