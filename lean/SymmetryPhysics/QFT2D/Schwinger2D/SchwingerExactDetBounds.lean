/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerExactDetVanishing
import Mathlib.Analysis.MeanInequalities

/-!
# 2D Schwinger Model (`QED₂`): Uniform-in-Cutoff Schatten-3 & Hilbert–Schmidt Bounds

Establishes `K`-independent analytic bounds on the positive-chirality finite-mode operator
`chiralTMat K Ahat` for any finite-mode gauge field `Ahat` supported on `box2D R`:

1. **Lattice Summability (`summable_norm_pC_inv_pow`):**
   `∑'_{k : ℤ²} ‖pC k‖⁻¹ ^ p < ∞` for every integer `p ≥ 3`.
2. **Uniform-in-`K` Schatten-3 Trace Bound (`norm_trace_chiralTMat_pow_le`):**
   `‖Tr((chiralTMat K Ahat)^n)‖ ≤ (∑'_{k : ℤ²} ‖pC k‖⁻¹ ^ 3) * π³ * (C_A / π)^n` for all `n ≥ 3`
   and all `K : ℕ`, via cycle-sum AM-GM.
3. **Uniform-in-`K` Hilbert–Schmidt `T²` Bound (`hsNormSq_chiralTMat_sq_le`):**
   `∑_{k, l} ‖((chiralTMat K Ahat)^2)_{k, l}‖² ≤ (∑'_{k : ℤ²} ‖pC k‖⁻¹ ^ 4) * C_A⁴` for all `K : ℕ`,
   providing the uniform entire-function growth bound for the 4-regularized Carleman determinant.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open Filter Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- Absolute summability of `‖pC k‖⁻¹ ^ p` over `ℤ²` for every integer `p ≥ 3`. -/
theorem summable_norm_pC_inv_pow {p : ℕ} (hp : 3 ≤ p) :
    Summable (fun k : ℤ × ℤ => ‖pC k‖⁻¹ ^ p) := by
  have hpR : (1 : ℝ) < (p : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((summable_modeWeight_rpow hpR).mul_left ((2 / Real.pi ^ 2) ^ ((p : ℝ) / 2)))
  have hmw : modeWeight k ≤ (2 / Real.pi ^ 2) * ‖pC k‖ ^ 2 := by
    have h1 : ‖pC k‖ ^ 2 = normSq2D (diracMomentum antiperiodicTwist k) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pC, normSq2D]; ring
    have htight : Real.pi ^ 2 * modeWeight k ≤ 2 * ‖pC k‖ ^ 2 := by
      rw [h1]; unfold normSq2D diracMomentum antiperiodicTwist modeWeight
      have h2k : (1 : ℝ) + (k.1 : ℝ) ^ 2 ≤ 2 * (2 * (k.1 : ℝ) - 1) ^ 2 := by
        have hi : (1 : ℤ) + k.1 ^ 2 ≤ 2 * (2 * k.1 - 1) ^ 2 := by
          rcases le_or_gt k.1 0 with h | h <;> nlinarith
        exact_mod_cast hi
      have hcalc : (2 * Real.pi * (k.1 : ℝ) - Real.pi) ^ 2 + (2 * Real.pi * (k.2 : ℝ) - 0) ^ 2 =
          Real.pi ^ 2 * ((2 * (k.1 : ℝ) - 1) ^ 2 + 4 * (k.2 : ℝ) ^ 2) := by ring
      rw [hcalc]; nlinarith [sq_nonneg Real.pi, sq_nonneg (k.2 : ℝ)]
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi2]; linarith
  have hinv : (‖pC k‖ ^ 2)⁻¹ ≤ (2 / Real.pi ^ 2) * (modeWeight k)⁻¹ := by
    have h1 := inv_anti₀ (modeWeight_pos k) hmw
    rw [mul_inv, inv_div] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / Real.pi ^ 2)
    rw [← mul_assoc, show (2 / Real.pi ^ 2) * (Real.pi ^ 2 / 2) = 1 by field_simp [Real.pi_ne_zero],
      one_mul] at h2
    exact h2
  have hrpow := Real.rpow_le_rpow (inv_nonneg.mpr (sq_nonneg _)) hinv (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2)
  rw [Real.mul_rpow (by positivity) (inv_nonneg.mpr (modeWeight_pos k).le),
    ← Real.rpow_neg_one (modeWeight k), ← Real.rpow_mul (modeWeight_pos k).le, neg_one_mul] at hrpow
  have hpow : (‖pC k‖ ^ 2)⁻¹ ^ ((p : ℝ) / 2) = ‖pC k‖⁻¹ ^ p := by
    rw [← inv_pow, ← Real.rpow_natCast (‖pC k‖⁻¹) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by push_cast; ring, Real.rpow_natCast]
  rwa [hpow] at hrpow

private lemma matrix_pow_cycle_expand {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    ∀ (m : ℕ) (k l : α),
      (M ^ (m + 1)) k l =
        ∑ g : Fin m → α,
          M k (if hm : 0 < m then g ⟨0, hm⟩ else l) *
          ∏ i : Fin m, M (g i) (if h : i.1 + 1 < m then g ⟨i.1 + 1, h⟩ else l) := by
  intro m
  induction m with
  | zero => intro k l; simp
  | succ m ih =>
    intro k l
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    let eEquiv : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun f => Fin.cons_self_tail f }
    have hrhs : (∑ g : Fin (m + 1) → α,
        M k (if hm : 0 < m + 1 then g ⟨0, hm⟩ else l) *
          ∏ i : Fin (m + 1), M (g i) (if h : i.1 + 1 < m + 1 then g ⟨i.1 + 1, h⟩ else l)) =
        ∑ p : α × (Fin m → α),
          M k (Fin.cons (α := fun _ => α) p.1 p.2 0) *
            ∏ i : Fin (m + 1), M (Fin.cons (α := fun _ => α) p.1 p.2 i)
              (if h : i.1 + 1 < m + 1 then Fin.cons (α := fun _ => α) p.1 p.2 ⟨i.1 + 1, h⟩ else l) := by
      refine (Fintype.sum_equiv eEquiv _ _ fun p => ?_).symm
      simp [eEquiv]
    rw [hrhs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ]
    dsimp only
    rw [Fin.cons_zero]
    congr 1
    congr 1
    · by_cases hm : 0 < m
      · rw [dif_pos hm, dif_pos (by simp [hm])]; rfl
      · rw [dif_neg hm, dif_neg (by simp [hm])]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.cons_succ]
      by_cases hi : i.1 + 1 < m
      · rw [dif_pos hi, dif_pos (show i.succ.1 + 1 < m + 1 by simp; omega)]; rfl
      · rw [dif_neg hi, dif_neg (show ¬(i.succ.1 + 1 < m + 1) by simp; omega)]

private lemma trace_pow_eq_sum_cycles {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ)
    {n : ℕ} (hn : 2 ≤ n) :
    Matrix.trace (M ^ n) =
      ∑ f : Fin n → α, ∏ j : Fin n, M (f j) (f ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm0 : 0 < m := by omega
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, matrix_pow_cycle_expand M m]
  let eEquiv : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun f => (f 0, Fin.tail f)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => Fin.cons_self_tail f }
  have hlhs : (∑ k : α, ∑ g : Fin m → α,
      M k (if hm : 0 < m then g ⟨0, hm⟩ else k) *
        ∏ i : Fin m, M (g i) (if h : i.1 + 1 < m then g ⟨i.1 + 1, h⟩ else k)) =
      ∑ p : α × (Fin m → α),
        M p.1 (if hm : 0 < m then p.2 ⟨0, hm⟩ else p.1) *
          ∏ i : Fin m, M (p.2 i) (if h : i.1 + 1 < m then p.2 ⟨i.1 + 1, h⟩ else p.1) :=
    (Fintype.sum_prod_type (fun p : α × (Fin m → α) =>
      M p.1 (if hm : 0 < m then p.2 ⟨0, hm⟩ else p.1) *
        ∏ i : Fin m, M (p.2 i) (if h : i.1 + 1 < m then p.2 ⟨i.1 + 1, h⟩ else p.1))).symm
  rw [hlhs]
  refine Fintype.sum_equiv eEquiv _ _ fun ⟨k, g⟩ => ?_
  dsimp only [eEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_succ, Fin.cons_zero, dif_pos hm0]
  congr 1
  · have hidx0 : (⟨((0 : Fin (m + 1)).1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = (⟨0, hm0⟩ : Fin m).succ := by
      ext; simp [Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]
    rw [hidx0, Fin.cons_succ]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.cons_succ]
    by_cases hi : i.1 + 1 < m
    · have hidx : (⟨(i.succ.1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
          (⟨i.1 + 1, hi⟩ : Fin m).succ := by
        ext; simp [Nat.mod_eq_of_lt (show i.1 + 1 + 1 < m + 1 by omega)]
      rw [dif_pos hi, hidx, Fin.cons_succ]
    · have hi_eq : i.1 + 1 = m := by omega
      have hidx : (⟨(i.succ.1 + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
        ext; simp [hi_eq]
      rw [dif_neg hi, hidx, Fin.cons_zero]

/-- **Uniform-in-`K` Schatten-3 Trace Bound (`n ≥ 3`):**
`‖Tr((chiralTMat K Ahat)^n)‖ ≤ (∑'_{k : ℤ²} ‖pC k‖⁻¹ ^ 3) * π^3 * (C_A / π)^n`. -/
theorem norm_trace_chiralTMat_pow_le {n : ℕ} (hn : 3 ≤ n) (K R : ℕ)
    {Ahat : Fin 2 → (ℤ × ℤ) → ℂ} (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ‖Matrix.trace (chiralTMat K Ahat ^ n)‖ ≤
      (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 3) * Real.pi ^ 3 *
        ((∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖) / Real.pi) ^ n := by
  let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
  let S3 : ℝ := ∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 3
  let nextIdx (j : Fin n) : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have htr_eq : Matrix.trace (chiralTMat K Ahat ^ n) =
      ∑ f : Fin n → box2D K, ∏ j : Fin n, chiralTMat K Ahat (f j) (f (nextIdx j)) :=
    trace_pow_eq_sum_cycles (chiralTMat K Ahat) (by omega)
  have hnorm_sum : ‖Matrix.trace (chiralTMat K Ahat ^ n)‖ ≤
      ∑ f : Fin n → box2D K,
        (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) *
        (∏ i : Fin n, ‖pC (f i).1‖⁻¹) := by
    rw [htr_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [norm_prod, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun j _ => ?_)
    change ‖chiralAPlus Ahat ((f j).1 - (f (nextIdx j)).1) / pC (f j).1‖ = _
    rw [norm_div, div_eq_mul_inv]
  have hamgm : ∀ f : Fin n → box2D K,
      ∏ j : Fin n, ‖pC (f j).1‖⁻¹ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖pC (f j).1‖⁻¹ ^ n := fun f => by
    have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin n => (1 / (n : ℝ)))
      (fun j => ‖pC (f j).1‖⁻¹ ^ n) (fun _ _ => by positivity)
      (by simp [show (n : ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]) (fun _ _ => by positivity)
    have hlhs : ∏ j : Fin n, (‖pC (f j).1‖⁻¹ ^ n) ^ (1 / (n : ℝ)) = ∏ j : Fin n, ‖pC (f j).1‖⁻¹ := by
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel (by exact_mod_cast (by omega : n ≠ 0)), Real.rpow_one]
    rw [hlhs, ← Finset.mul_sum] at h1; exact h1
  have hsingle_j : ∀ j₀ : Fin n,
      ∑ f : Fin n → box2D K,
        (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j₀).1‖⁻¹ ^ n ≤
      (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n) * CA ^ n := by
    intro j₀
    let Φ : (Fin n → box2D K) → (ℤ × ℤ) × (Fin n → ℤ × ℤ) :=
      fun f => ((f j₀).1, fun i => (f i).1 - (f (nextIdx i)).1)
    have hΦ_inj : Function.Injective Φ := by
      intro f₁ f₂ hEq
      have h0 : (f₁ j₀).1 = (f₂ j₀).1 := congrArg Prod.fst hEq
      have hdiff : ∀ i : Fin n, (f₁ i).1 - (f₁ (nextIdx i)).1 = (f₂ i).1 - (f₂ (nextIdx i)).1 :=
        fun i => congrFun (congrArg Prod.snd hEq) i
      have hstep : ∀ d : ℕ, (f₁ ⟨(j₀.1 + d) % n, Nat.mod_lt _ (by omega)⟩).1 =
          (f₂ ⟨(j₀.1 + d) % n, Nat.mod_lt _ (by omega)⟩).1 := by
        intro d; induction d with
        | zero => simpa [Nat.mod_eq_of_lt j₀.2] using h0
        | succ d ih =>
          let cur : Fin n := ⟨(j₀.1 + d) % n, Nat.mod_lt _ (by omega)⟩
          have hnxt : nextIdx cur = ⟨(j₀.1 + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
            ext; dsimp only [nextIdx, cur]; rw [Nat.mod_add_mod, add_assoc]
          have hd := hdiff cur
          rw [hnxt, ih] at hd
          exact sub_right_injective hd
      funext i
      have hmod : (j₀.1 + (i.1 + n - j₀.1)) % n = i.1 := by
        rw [show j₀.1 + (i.1 + n - j₀.1) = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hfin : (⟨(j₀.1 + (i.1 + n - j₀.1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i :=
        Fin.ext hmod
      have hval := hstep (i.1 + n - j₀.1)
      rw [hfin] at hval; exact Subtype.ext hval
    let Sgood := Finset.univ.filter (fun f : Fin n → box2D K =>
      ∀ i : Fin n, (f i).1 - (f (nextIdx i)).1 ∈ box2D R)
    have hfilt : ∑ f : Fin n → box2D K,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j₀).1‖⁻¹ ^ n =
        ∑ f ∈ Sgood,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j₀).1‖⁻¹ ^ n := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
      simp only [Sgood, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hf
      rcases hf with ⟨i, hi⟩
      have hz : chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1) = 0 := by
        simp [chiralAPlus, hsupp 0 _ hi, hsupp 1 _ hi]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]), zero_mul]
    have hsub : Sgood.image Φ ⊆ (box2D K) ×ˢ (Fintype.piFinset fun _ : Fin n => box2D R) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
      rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨(f j₀).2, (Finset.mem_filter.mp hf).2⟩
    have himg : ∑ f ∈ Sgood,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j₀).1‖⁻¹ ^ n =
        ∑ p ∈ Sgood.image Φ, (∏ i : Fin n, ‖chiralAPlus Ahat (p.2 i)‖) * ‖pC p.1‖⁻¹ ^ n := by
      rw [Finset.sum_image fun a _ b _ h => hΦ_inj h]
    have hpi : ∑ m ∈ (Fintype.piFinset fun _ : Fin n => box2D R),
        ∏ i : Fin n, ‖chiralAPlus Ahat (m i)‖ = CA ^ n := by
      rw [← Finset.prod_univ_sum (t := fun _ : Fin n => box2D R)
        (f := fun (_ : Fin n) (r : ℤ × ℤ) => ‖chiralAPlus Ahat r‖)]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbox_le : ∑ k ∈ box2D K, ‖pC k‖⁻¹ ^ n ≤ ∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n :=
      (summable_norm_pC_inv_pow hn).sum_le_tsum (box2D K) fun _ _ => by positivity
    rw [hfilt, himg]
    calc ∑ p ∈ Sgood.image Φ, (∏ i : Fin n, ‖chiralAPlus Ahat (p.2 i)‖) * ‖pC p.1‖⁻¹ ^ n
        ≤ ∑ p ∈ (box2D K) ×ˢ (Fintype.piFinset fun _ : Fin n => box2D R),
            (∏ i : Fin n, ‖chiralAPlus Ahat (p.2 i)‖) * ‖pC p.1‖⁻¹ ^ n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ k ∈ box2D K, ‖pC k‖⁻¹ ^ n) *
            (∑ m ∈ (Fintype.piFinset fun _ : Fin n => box2D R), ∏ i : Fin n, ‖chiralAPlus Ahat (m i)‖) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = (∑ k ∈ box2D K, ‖pC k‖⁻¹ ^ n) * CA ^ n := by rw [hpi]
      _ ≤ (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n) * CA ^ n := mul_le_mul_of_nonneg_right hbox_le (by positivity)
  have htsum_n : (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n) ≤ S3 * Real.pi ^ 3 / Real.pi ^ n := by
    have hle : ∀ k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n ≤ (Real.pi ^ 3 / Real.pi ^ n) * ‖pC k‖⁻¹ ^ 3 := fun k => by
      have hinv : ‖pC k‖⁻¹ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos (pi_le_norm_pC k)
      have hpow : ‖pC k‖⁻¹ ^ (n - 3) ≤ Real.pi⁻¹ ^ (n - 3) := pow_le_pow_left₀ (by positivity) hinv _
      have hsplit : ‖pC k‖⁻¹ ^ n = ‖pC k‖⁻¹ ^ (n - 3) * ‖pC k‖⁻¹ ^ 3 := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      have hsplit2 : Real.pi ^ 3 / Real.pi ^ n = Real.pi⁻¹ ^ (n - 3) := by
        rw [inv_pow, div_eq_iff (pow_ne_zero n Real.pi_ne_zero)]
        have hadd : Real.pi ^ (n - 3) * Real.pi ^ 3 = Real.pi ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hn]
        calc Real.pi ^ 3 = (Real.pi ^ (n - 3))⁻¹ * (Real.pi ^ (n - 3) * Real.pi ^ 3) := by
              rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), one_mul]
          _ = (Real.pi ^ (n - 3))⁻¹ * Real.pi ^ n := by rw [hadd]
      rw [hsplit, hsplit2]
      exact mul_le_mul_of_nonneg_right hpow (by positivity)
    calc ∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n
        ≤ ∑' k : ℤ × ℤ, (Real.pi ^ 3 / Real.pi ^ n) * ‖pC k‖⁻¹ ^ 3 :=
          (summable_norm_pC_inv_pow hn).tsum_le_tsum hle
            ((summable_norm_pC_inv_pow le_rfl).mul_left _)
      _ = S3 * Real.pi ^ 3 / Real.pi ^ n := by rw [tsum_mul_left]; ring
  have hcomm_sum :
      ∑ f : Fin n → box2D K,
        (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, ‖pC (f j).1‖⁻¹ ^ n) =
      (1 / (n : ℝ)) * ∑ j : Fin n, ∑ f : Fin n → box2D K,
        (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j).1‖⁻¹ ^ n := by
    have h1 : ∀ f : Fin n → box2D K,
        (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, ‖pC (f j).1‖⁻¹ ^ n) =
        ∑ j : Fin n, (1 / (n : ℝ)) *
          ((∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j).1‖⁻¹ ^ n) := fun f => by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  calc ‖Matrix.trace (chiralTMat K Ahat ^ n)‖
      ≤ ∑ f : Fin n → box2D K,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) *
          (∏ i : Fin n, ‖pC (f i).1‖⁻¹) := hnorm_sum
    _ ≤ ∑ f : Fin n → box2D K,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) *
          ((1 / (n : ℝ)) * ∑ j : Fin n, ‖pC (f j).1‖⁻¹ ^ n) :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hamgm f) (by positivity)
    _ = (1 / (n : ℝ)) * ∑ j : Fin n, ∑ f : Fin n → box2D K,
          (∏ i : Fin n, ‖chiralAPlus Ahat ((f i).1 - (f (nextIdx i)).1)‖) * ‖pC (f j).1‖⁻¹ ^ n :=
        hcomm_sum
    _ ≤ (1 / (n : ℝ)) * ∑ _j : Fin n, ((∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n) * CA ^ n) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hsingle_j j) (by positivity)
    _ = (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ n) * CA ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel (by exact_mod_cast (by omega : n ≠ 0)), one_mul]
    _ ≤ (S3 * Real.pi ^ 3 / Real.pi ^ n) * CA ^ n :=
        mul_le_mul_of_nonneg_right htsum_n (by positivity)
    _ = S3 * Real.pi ^ 3 * (CA / Real.pi) ^ n := by rw [div_pow]; ring

private lemma norm_chiralTMat_sq_entry_le (K R : ℕ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) (k l : box2D K) :
    ‖(chiralTMat K Ahat ^ 2) k l‖ ^ 2 ≤
      (∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖) ^ 2 *
        ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ *
          (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) := by
  let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
  have hsq_eq : (chiralTMat K Ahat ^ 2) k l =
      ∑ r : box2D K, chiralTMat K Ahat k r * chiralTMat K Ahat r l := by
    rw [sq, Matrix.mul_apply]
  rw [hsq_eq]
  have h1 : ‖∑ r : box2D K, chiralTMat K Ahat k r * chiralTMat K Ahat r l‖ ≤
      ∑ r : box2D K, Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖) *
        (Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖) *
          (‖pC k.1‖⁻¹ * ‖pC r.1‖⁻¹)) := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ => ?_)
    have hnn : 0 ≤ ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ := by positivity
    rw [norm_mul, chiralTMat, Matrix.of_apply, Matrix.of_apply, norm_div, norm_div,
      div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc (Real.sqrt _), Real.mul_self_sqrt hnn]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (box2D K))
    (fun r => Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖))
    (fun r => Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖) *
      (‖pC k.1‖⁻¹ * ‖pC r.1‖⁻¹))
  have hsq1 : ∀ r : box2D K,
      (Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖)) ^ 2 =
      ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ := fun r =>
    Real.sq_sqrt (by positivity)
  have hsq2 : ∀ r : box2D K,
      (Real.sqrt (‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖) *
        (‖pC k.1‖⁻¹ * ‖pC r.1‖⁻¹)) ^ 2 =
      ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ *
        (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) := fun r => by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [hsq1, hsq2] at hcs
  have hCA2 : ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ ≤ CA ^ 2 := by
    calc ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖
        ≤ (∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖) *
            (∑ r : box2D K, ‖chiralAPlus Ahat (r.1 - l.1)‖) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_le_sum fun r _ => ?_
          exact Finset.single_le_sum (f := fun j : box2D K =>
            ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (j.1 - l.1)‖)
            (fun _ _ => by positivity) (Finset.mem_univ r)
      _ ≤ CA * CA := mul_le_mul (sum_chiralAPlus_row_le hsupp k.1)
          (sum_chiralAPlus_col_le hsupp l.1) (by positivity) (by positivity)
      _ = CA ^ 2 := (sq CA).symm
  exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs).trans
    (mul_le_mul_of_nonneg_right hCA2 (by positivity))

/-- **Uniform-in-`K` Hilbert–Schmidt Bound on `(chiralTMat K Ahat)^2`:**
`∑_{k, l} ‖((chiralTMat K Ahat)^2)_{k, l}‖² ≤ (∑'_{k : ℤ²} ‖pC k‖⁻¹ ^ 4) * C_A⁴`, independent of `K`. -/
theorem hsNormSq_chiralTMat_sq_le (K R : ℕ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ∑ k : box2D K, ∑ l : box2D K, ‖(chiralTMat K Ahat ^ 2) k l‖ ^ 2 ≤
      (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 4) * (∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖) ^ 4 := by
  let CA : ℝ := ∑ r ∈ box2D R, ‖chiralAPlus Ahat r‖
  have hS4_sum : ∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4 ≤ ∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 4 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (box2D K) (fun k => ‖pC k‖⁻¹ ^ 4)]
    exact (summable_norm_pC_inv_pow (by norm_num)).sum_le_tsum (box2D K) fun _ _ => by positivity
  have hstep1 : ∑ k : box2D K, ∑ l : box2D K, ‖(chiralTMat K Ahat ^ 2) k l‖ ^ 2 ≤
      CA ^ 2 * ∑ k : box2D K, ∑ r : box2D K,
        ‖chiralAPlus Ahat (k.1 - r.1)‖ * (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) *
          (∑ l : box2D K, ‖chiralAPlus Ahat (r.1 - l.1)‖) := by
    calc ∑ k : box2D K, ∑ l : box2D K, ‖(chiralTMat K Ahat ^ 2) k l‖ ^ 2
        ≤ ∑ k : box2D K, ∑ l : box2D K,
            CA ^ 2 * ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ * ‖chiralAPlus Ahat (r.1 - l.1)‖ *
              (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
            norm_chiralTMat_sq_entry_le K R hsupp k l
      _ = CA ^ 2 * ∑ k : box2D K, ∑ r : box2D K,
            ‖chiralAPlus Ahat (k.1 - r.1)‖ * (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) *
            (∑ l : box2D K, ‖chiralAPlus Ahat (r.1 - l.1)‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg (CA ^ 2 * ·) (Finset.sum_congr rfl fun r _ => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hstep2 : ∑ k : box2D K, ∑ r : box2D K,
        ‖chiralAPlus Ahat (k.1 - r.1)‖ * (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) *
          (∑ l : box2D K, ‖chiralAPlus Ahat (r.1 - l.1)‖) ≤
      (∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4) * CA ^ 2 := by
    have h1 : ∑ k : box2D K, ∑ r : box2D K,
          ‖chiralAPlus Ahat (k.1 - r.1)‖ * (‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2) *
            (∑ l : box2D K, ‖chiralAPlus Ahat (r.1 - l.1)‖) ≤
        CA * ((1 / 2) * (∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4 * ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖) +
              (1 / 2) * (∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4 * ∑ k : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖)) := by
      have hmid : ∑ k : box2D K, ∑ r : box2D K,
            ‖chiralAPlus Ahat (k.1 - r.1)‖ * ((1 / 2) * (‖pC k.1‖⁻¹ ^ 4 + ‖pC r.1‖⁻¹ ^ 4)) * CA =
          CA * ((1 / 2) * (∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4 * ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖) +
                (1 / 2) * (∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4 * ∑ k : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖)) := by
        have hswap : ∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4 * ∑ k : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ =
            ∑ k : box2D K, ∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4 * ‖chiralAPlus Ahat (k.1 - r.1)‖ := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        rw [hswap]
        have h1' : ∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4 * ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ =
            ∑ k : box2D K, ∑ r : box2D K, ‖pC k.1‖⁻¹ ^ 4 * ‖chiralAPlus Ahat (k.1 - r.1)‖ :=
          Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        rw [h1', ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [← hmid]
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun r _ => ?_
      have ham : ‖pC k.1‖⁻¹ ^ 2 * ‖pC r.1‖⁻¹ ^ 2 ≤ (1 / 2) * (‖pC k.1‖⁻¹ ^ 4 + ‖pC r.1‖⁻¹ ^ 4) := by
        nlinarith [sq_nonneg (‖pC k.1‖⁻¹ ^ 2 - ‖pC r.1‖⁻¹ ^ 2)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left ham (norm_nonneg _))
        (sum_chiralAPlus_row_le hsupp r.1) (by positivity) (by positivity)
    have h2 : ∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4 * ∑ r : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ ≤
        (∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4) * CA := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_chiralAPlus_row_le hsupp k.1) (by positivity)
    have h3 : ∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4 * ∑ k : box2D K, ‖chiralAPlus Ahat (k.1 - r.1)‖ ≤
        (∑ r : box2D K, ‖pC r.1‖⁻¹ ^ 4) * CA := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (sum_chiralAPlus_col_le hsupp r.1) (by positivity)
    refine h1.trans ?_
    have hCA_nn : 0 ≤ CA := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith
  calc ∑ k : box2D K, ∑ l : box2D K, ‖(chiralTMat K Ahat ^ 2) k l‖ ^ 2
      ≤ CA ^ 2 * ((∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4) * CA ^ 2) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ = (∑ k : box2D K, ‖pC k.1‖⁻¹ ^ 4) * CA ^ 4 := by ring
    _ ≤ (∑' k : ℤ × ℤ, ‖pC k‖⁻¹ ^ 4) * CA ^ 4 := mul_le_mul_of_nonneg_right hS4_sum (by positivity)

/-- Concrete non-vacuity sanity check: single-mode real Hodge gauge field `φ(x) = 2 cos(2π x₁)`
satisfies exact 1st-order trace vanishing and all-orders `n = 4` loop vanishing. -/
theorem schwinger_exactDetAlgebra_nonvacuity_check :
    let F : Finset (ℤ × ℤ) := {(1, 0), (-1, 0)}
    let φhat : (ℤ × ℤ) → ℂ := fun m => if m ∈ F then 1 else 0
    let Ahat := hodgeFourierGauge (fun _ => 0) φhat
    Matrix.trace (freeDiracPropMat (box2D 1) antiperiodicTwist * gaugePertMat 1 1 Ahat) = 0 ∧
    Tendsto (fun K : ℕ =>
      Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K 1 Ahat) ^ 4))
      atTop (nhds 0) := by
  intro F φhat Ahat
  have hF0 : (0, 0) ∉ F := by decide
  have hsupp : ∀ μ m, m ∉ F → Ahat μ m = 0 := fun μ m hm => by
    fin_cases μ <;> simp [Ahat, hodgeFourierGauge, φhat, hm]
  have hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m) := fun μ m => by
    have hφr : conj (φhat m) = φhat (-m) := by
      simp only [φhat, F, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = (1, 0)
      · subst h1; simp
      · by_cases h2 : m = (-1, 0)
        · subst h2; simp
        · have h3 : -m ≠ (1, 0) := fun h => h2 (by rw [← neg_neg m, h]; rfl)
          have h4 : -m ≠ (-1, 0) := fun h => h1 (by rw [← neg_neg m, h]; rfl)
          simp [h1, h2, h3, h4]
    fin_cases μ <;>
      simp only [Ahat, hodgeFourierGauge, map_add, map_sub, map_mul, map_zero, map_ofNat,
        Complex.conj_I, Complex.conj_ofReal, hφr, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
        Complex.ofReal_neg] <;> ring
  exact ⟨trace_diracPropPert_one 1 1 (fun μ => hsupp μ (0, 0) hF0) hreal,
    tendsto_diracPropPert_trace_pow_zero (by norm_num) 1 F hF0 hsupp hreal⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D
