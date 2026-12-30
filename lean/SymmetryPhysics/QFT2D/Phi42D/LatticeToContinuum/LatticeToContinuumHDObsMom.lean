/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDModeLaw

/-!
# Gaussian Product Moment and Telescoping `L²` Difference Bounds

Provides finite-dimensional Gaussian moment and telescoping product difference bounds for linear
functionals under `latDirGFFMeasure`:

1. `latDir_linear_pow_two_mul_le`: even moment bound `∫ (∑ u_i φ_i)^(2p) ≤ (2p)! (u ⬝ C u)^p`.
2. `latDir_prod_linear_pow_four_le`: `L⁴` bound for products of `n` centered linear functionals.
3. `latDir_prod_linear_sub_sq_le`: telescoping `L²` difference bound for products of `n` linear
   functionals controlled by pairwise difference variances.
4. `abs_integral_prod_exp_sub_le`: general `L⁴ × L⁴ × L²` comparison bound for
   `∫ X exp(-λ V) - ∫ X' exp(-λ V')` on any probability space.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private lemma integral_gaussianReal_pow_two_mul_le' (v : ℝ≥0) (p : ℕ) :
    ∫ x, x ^ (2 * p) ∂gaussianReal 0 v ≤ ((2 * p).factorial : ℝ) * (v : ℝ) ^ p := by
  induction p with
  | zero => simp
  | succ k ih =>
    by_cases hv : v = 0
    · subst hv; simp [gaussianReal_zero_var]
    · have hrec := integral_gaussianReal_pow_succ hv (2 * k + 1)
      have hpow : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [hpow, hrec, show 2 * k + 1 - 1 = 2 * k by omega]
      calc ((2 * k + 1 : ℕ) : ℝ) * (v : ℝ) * ∫ x, x ^ (2 * k) ∂gaussianReal 0 v
          ≤ ((2 * k + 1 : ℕ) : ℝ) * (v : ℝ) * (((2 * k).factorial : ℝ) * (v : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * (v : ℝ) ^ (k + 1)) * 1 := by
            rw [pow_succ]; ring
        _ ≤ (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * (v : ℝ) ^ (k + 1)) * ((2 * k + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
        _ = (((2 * k + 1 + 1).factorial : ℕ) : ℝ) * (v : ℝ) ^ (k + 1) := by
            rw [show 2 * k + 1 + 1 = (2 * k + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
            push_cast; ring

/-- Even moment bound for any linear functional under `latDirGFFMeasure`. -/
theorem latDir_linear_pow_two_mul_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) (u : ↥Ω → ℝ) (p : ℕ) :
    Integrable (fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, u i * φ i) ^ (2 * p)) (latDirGFFMeasure L hL m hm N hN Ω) ∧
    ∫ φ : ↥Ω → ℝ, (∑ i : ↥Ω, u i * φ i) ^ (2 * p) ∂latDirGFFMeasure L hL m hm N hN Ω ≤
      ((2 * p).factorial : ℝ) * (u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u)) ^ p := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have hlaw : μD.map (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, u i * φ i) =
      gaussianReal 0 (u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u)).toNNReal := latDir_linear_law_eq hL hm hN Ω u
  have hvar_nn : 0 ≤ u ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u) := by
    simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg u
  have hm_lin : Measurable (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, u i * φ i) := by fun_prop
  refine ⟨(integrable_map_measure (continuous_pow (2 * p)).aestronglyMeasurable hm_lin.aemeasurable).mp
    (hlaw.symm ▸ integrable_pow_gaussianReal_all _ (2 * p)), ?_⟩
  rw [← integral_map hm_lin.aemeasurable (continuous_pow (2 * p)).aestronglyMeasurable, hlaw]
  refine (integral_gaussianReal_pow_two_mul_le' _ p).trans_eq ?_
  rw [Real.coe_toNNReal _ hvar_nn]

/-- Uniform `L⁴` bound for a finite product of centered linear functionals under `latDirGFFMeasure`. -/
theorem latDir_prod_linear_pow_four_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) {n : ℕ} (u : Fin n → ↥Ω → ℝ)
    {V : ℝ} (hu : ∀ j : Fin n, u j ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u j) ≤ V) :
    Integrable (fun φ : ↥Ω → ℝ => (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4)
      (latDirGFFMeasure L hL m hm N hN Ω) ∧
    ∫ φ : ↥Ω → ℝ, (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4 ∂latDirGFFMeasure L hL m hm N hN Ω ≤
      (n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1 := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have hcont : Continuous (fun φ : ↥Ω → ℝ => (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4) := by fun_prop
  have hpt : ∀ φ : ↥Ω → ℝ, (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4 ≤
      (∑ j : Fin n, (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n))) + 1 := fun φ => by
    by_cases hn : n = 0
    · subst hn; simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let Y : Fin n → ℝ := fun j => ∑ i : ↥Ω, u j i * φ i
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => |Y j|) Finset.univ_nonempty
      have h1 : (∏ j : Fin n, Y j) ^ 4 ≤ |Y j₀| ^ (4 * n) := by
        rw [← Finset.prod_pow, show |Y j₀| ^ (4 * n) = ∏ _j : Fin n, |Y j₀| ^ 4 by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
        rw [show (Y j) ^ 4 = |Y j| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 4
      have h2 : |Y j₀| ^ (4 * n) = (Y j₀) ^ (2 * (2 * n)) := by
        rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, sq_abs, ← pow_mul]
      have h3 : (Y j₀) ^ (2 * (2 * n)) ≤ ∑ j : Fin n, (Y j) ^ (2 * (2 * n)) :=
        Finset.single_le_sum (f := fun j => (Y j) ^ (2 * (2 * n))) (fun j _ => by rw [pow_mul]; positivity)
          (Finset.mem_univ j₀)
      linarith
  have hmom : ∀ j : Fin n, Integrable (fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n))) μD ∧
      ∫ φ : ↥Ω → ℝ, (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n)) ∂μD ≤ ((4 * n).factorial : ℝ) * V ^ (2 * n) := fun j => by
    have h := latDir_linear_pow_two_mul_le hL hm hN Ω (u j) (2 * n)
    have hnn : 0 ≤ u j ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u j) := by
      simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg (u j)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [show 2 * (2 * n) = 4 * n by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (hu j) (2 * n)) (Nat.cast_nonneg _)
  have hint_sum : Integrable (fun φ : ↥Ω → ℝ => (∑ j : Fin n, (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n))) + 1) μD :=
    (integrable_finsetSum Finset.univ fun j _ => (hmom j).1).add (integrable_const 1)
  have hint_lhs : Integrable (fun φ : ↥Ω → ℝ => (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4) μD :=
    hint_sum.mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt φ)
  refine ⟨hint_lhs, ?_⟩
  calc ∫ φ, (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) ^ 4 ∂μD
      ≤ ∫ φ, ((∑ j : Fin n, (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n))) + 1) ∂μD :=
        integral_mono hint_lhs hint_sum hpt
    _ = (∑ j : Fin n, ∫ φ, (∑ i : ↥Ω, u j i * φ i) ^ (2 * (2 * n)) ∂μD) + 1 := by
        rw [integral_add (integrable_finsetSum Finset.univ fun j _ => (hmom j).1) (integrable_const 1),
          integral_finsetSum Finset.univ fun j _ => (hmom j).1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ (∑ _j : Fin n, ((4 * n).factorial : ℝ) * V ^ (2 * n)) + 1 :=
        add_le_add (Finset.sum_le_sum fun j _ => (hmom j).2) le_rfl
    _ = (n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Telescoping `L²` difference bound for products of `n` linear functionals under `latDirGFFMeasure`. -/
theorem latDir_prod_linear_sub_sq_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) {n : ℕ} (u v : Fin n → ↥Ω → ℝ)
    {V ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ j : Fin n, u j ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ u j) ≤ V)
    (hv : ∀ j : Fin n, v j ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ v j) ≤ V)
    (hd : ∀ j : Fin n, (u j - v j) ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ (u j - v j)) ≤ ε) :
    ∫ φ : ↥Ω → ℝ, ((∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) -
        (∏ j : Fin n, ∑ i : ↥Ω, v j i * φ i)) ^ 2 ∂latDirGFFMeasure L hL m hm N hN Ω ≤
      (n : ℝ) ^ 2 * (5 * ε * Real.sqrt ((n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1)) := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  -- Telescoping product identity on `Fin n`:
  have htele : ∀ a b : Fin n → ℝ,
      (∏ j : Fin n, a j) - (∏ j : Fin n, b j) =
        ∑ l : Fin n, (a l - b l) * ∏ j ∈ Finset.univ.erase l, if j < l then a j else b j := fun a b => by
    let P : ℕ → ℝ := fun k => ∏ j : Fin n, if j.1 < k then a j else b j
    have hP0 : P 0 = ∏ j : Fin n, b j := Finset.prod_congr rfl fun j _ => by simp
    have hPn : P n = ∏ j : Fin n, a j := Finset.prod_congr rfl fun j _ => by simp [j.2]
    have hstep : ∀ l : Fin n, P (l.1 + 1) - P l.1 =
        (a l - b l) * ∏ j ∈ Finset.univ.erase l, if j < l then a j else b j := fun l => by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
      simp only [Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false]
      have hrest : ∏ j ∈ Finset.univ.erase l, (if j.1 < l.1 + 1 then a j else b j) =
          ∏ j ∈ Finset.univ.erase l, (if j < l then a j else b j) :=
        Finset.prod_congr rfl fun j hj => by
          have hne : j.1 ≠ l.1 := fun h => (Finset.ne_of_mem_erase hj) (Fin.ext h)
          have hiff : j.1 < l.1 + 1 ↔ j < l := by rw [Fin.lt_def]; omega
          rw [if_congr hiff rfl rfl]
      have hrest2 : ∏ j ∈ Finset.univ.erase l, (if j.1 < l.1 then a j else b j) =
          ∏ j ∈ Finset.univ.erase l, (if j < l then a j else b j) :=
        Finset.prod_congr rfl fun j _ => if_congr Fin.lt_def.symm rfl rfl
      rw [hrest, hrest2]; ring
    have hsum : ∑ l : Fin n, (P (l.1 + 1) - P l.1) = P n - P 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => P (k + 1) - P k) n]
      exact Finset.sum_range_sub P n
    rw [← hPn, ← hP0, ← hsum]
    exact Finset.sum_congr rfl fun l _ => hstep l
  let T : Fin n → (↥Ω → ℝ) → ℝ := fun l φ =>
    (∑ i : ↥Ω, (u l i - v l i) * φ i) *
      ∏ j ∈ Finset.univ.erase l, ∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i
  have hdiff_eq : ∀ φ : ↥Ω → ℝ,
      (∏ j : Fin n, ∑ i : ↥Ω, u j i * φ i) - (∏ j : Fin n, ∑ i : ↥Ω, v j i * φ i) =
        ∑ l : Fin n, T l φ := fun φ => by
    rw [htele]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [T]
    have hsub : (∑ i : ↥Ω, u l i * φ i) - (∑ i : ↥Ω, v l i * φ i) = ∑ i : ↥Ω, (u l i - v l i) * φ i := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsub]; congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hT_sq : ∀ l : Fin n, Integrable (fun φ => (T l φ) ^ 2) μD ∧
      ∫ φ, (T l φ) ^ 2 ∂μD ≤ 5 * ε * Real.sqrt ((n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1) := fun l => by
    let D : (↥Ω → ℝ) → ℝ := fun φ => ∑ i : ↥Ω, (u l i - v l i) * φ i
    let Q : (↥Ω → ℝ) → ℝ := fun φ => ∏ j ∈ Finset.univ.erase l, ∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i
    have hD4 : Integrable (fun φ => (D φ) ^ 4) μD ∧ ∫ φ, (D φ) ^ 4 ∂μD ≤ 24 * ε ^ 2 := by
      have h := latDir_linear_pow_two_mul_le hL hm hN Ω (u l - v l) 2
      have hnn : 0 ≤ (u l - v l) ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ (u l - v l)) := by
        simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg (u l - v l)
      have hrew : (fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, (u l - v l) i * φ i) ^ (2 * 2)) = fun φ => (D φ) ^ 4 :=
        funext fun φ => by dsimp only [D, Pi.sub_apply]
      rw [hrew] at h
      refine ⟨h.1, h.2.trans ?_⟩
      have hfac : ((2 * 2).factorial : ℝ) = 24 := by
        exact_mod_cast (rfl : (2 * 2).factorial = 24)
      rw [hfac]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn (hd l) 2) (by norm_num)
    -- Bound `Q^4` by adding a dummy factor `1`:
    have hQ4 : Integrable (fun φ => (Q φ) ^ 4) μD ∧
        ∫ φ, (Q φ) ^ 4 ∂μD ≤ (n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1 := by
      have hQ_le : ∀ φ : ↥Ω → ℝ, (Q φ) ^ 4 ≤
          (∑ j : Fin n, (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n))) + 1 := fun φ => by
        by_cases hne : (Finset.univ.erase l).Nonempty
        · let Y : Fin n → ℝ := fun j => ∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i
          obtain ⟨j₀, hj₀m, hj₀⟩ := Finset.exists_max_image (Finset.univ.erase l) (fun j => |Y j|) hne
          have hcard : (Finset.univ.erase l).card ≤ n := by
            have := Finset.card_le_card (Finset.erase_subset l (Finset.univ : Finset (Fin n)))
            simp only [Finset.card_univ, Fintype.card_fin] at this; exact this
          have h1 : (Q φ) ^ 4 ≤ max (|Y j₀|) 1 ^ (4 * n) := by
            dsimp only [Q]
            rw [← Finset.prod_pow]
            calc ∏ j ∈ Finset.univ.erase l, (Y j) ^ 4
                ≤ ∏ _j ∈ Finset.univ.erase l, max (|Y j₀|) 1 ^ 4 :=
                  Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => by
                    rw [show (Y j) ^ 4 = |Y j| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
                    exact pow_le_pow_left₀ (abs_nonneg _) ((hj₀ j hj).trans (le_max_left _ _)) 4
              _ = max (|Y j₀|) 1 ^ (4 * (Finset.univ.erase l).card) := by
                  rw [Finset.prod_const, ← pow_mul]
              _ ≤ max (|Y j₀|) 1 ^ (4 * n) :=
                  pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left 4 hcard)
          have hmax : max (|Y j₀|) 1 ^ (4 * n) ≤ (Y j₀) ^ (2 * (2 * n)) + 1 := by
            rcases le_total (|Y j₀|) 1 with hm1 | hm1
            · rw [max_eq_right hm1, one_pow]
              have hnn : 0 ≤ (Y j₀) ^ (2 * (2 * n)) := by rw [pow_mul]; positivity
              linarith
            · rw [max_eq_left hm1, show 4 * n = 2 * (2 * n) by ring, pow_mul, sq_abs, ← pow_mul]; linarith
          have hsum_le : (Y j₀) ^ (2 * (2 * n)) ≤ ∑ j : Fin n, (Y j) ^ (2 * (2 * n)) :=
            Finset.single_le_sum (f := fun j => (Y j) ^ (2 * (2 * n))) (fun j _ => by rw [pow_mul]; positivity)
              (Finset.mem_univ j₀)
          linarith
        · dsimp only [Q]; rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp only [Finset.prod_empty, one_pow, le_add_iff_nonneg_left]
          exact Finset.sum_nonneg fun j _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hmom : ∀ j : Fin n,
          Integrable (fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n))) μD ∧
          ∫ φ : ↥Ω → ℝ, (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n)) ∂μD ≤
            ((4 * n).factorial : ℝ) * V ^ (2 * n) := fun j => by
        let wj : ↥Ω → ℝ := if j < l then u j else v j
        have h := latDir_linear_pow_two_mul_le hL hm hN Ω wj (2 * n)
        have hnn : 0 ≤ wj ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ wj) := by
          simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg wj
        have hle : wj ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ wj) ≤ V := by
          dsimp only [wj]; split_ifs; exact hu j; exact hv j
        have hrew : (fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n))) =
            fun φ => (∑ i : ↥Ω, wj i * φ i) ^ (2 * (2 * n)) := funext fun φ => by
          congr 1; exact Finset.sum_congr rfl fun i _ => by dsimp only [wj]; split_ifs <;> rfl
        rw [hrew]
        refine ⟨h.1, h.2.trans ?_⟩
        rw [show 2 * (2 * n) = 4 * n by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle (2 * n)) (Nat.cast_nonneg _)
      have hint_sum : Integrable (fun φ : ↥Ω → ℝ =>
          (∑ j : Fin n, (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n))) + 1) μD :=
        (integrable_finsetSum Finset.univ fun j _ => (hmom j).1).add (integrable_const 1)
      have hint_Q : Integrable (fun φ => (Q φ) ^ 4) μD :=
        hint_sum.mono' (by unfold Q; fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hQ_le φ)
      refine ⟨hint_Q, ?_⟩
      calc ∫ φ, (Q φ) ^ 4 ∂μD
          ≤ ∫ φ, ((∑ j : Fin n, (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n))) + 1) ∂μD :=
            integral_mono hint_Q hint_sum hQ_le
        _ = (∑ j : Fin n, ∫ φ, (∑ i : ↥Ω, (if j < l then u j i else v j i) * φ i) ^ (2 * (2 * n)) ∂μD) + 1 := by
            rw [integral_add (integrable_finsetSum Finset.univ fun j _ => (hmom j).1) (integrable_const 1),
              integral_finsetSum Finset.univ fun j _ => (hmom j).1, integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ (n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1 := by
            refine (add_le_add (Finset.sum_le_sum fun j _ => (hmom j).2) le_rfl).trans_eq ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hD2m : MemLp (fun φ => (D φ) ^ 2) 2 μD :=
      (memLp_two_iff_integrable_sq (by unfold D; fun_prop : Continuous _).aestronglyMeasurable).mpr
        (hD4.1.congr (Eventually.of_forall fun φ => by ring))
    have hQ2m : MemLp (fun φ => (Q φ) ^ 2) 2 μD :=
      (memLp_two_iff_integrable_sq (by unfold Q; fun_prop : Continuous _).aestronglyMeasurable).mpr
        (hQ4.1.congr (Eventually.of_forall fun φ => by ring))
    have hT2_eq : (fun φ => (T l φ) ^ 2) = fun φ => (D φ) ^ 2 * (Q φ) ^ 2 := funext fun φ => by
      dsimp only [T, D, Q]; ring
    rw [hT2_eq]
    refine ⟨hD2m.integrable_mul hQ2m, ?_⟩
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hD2m hQ2m
    have hnn : 0 ≤ ∫ φ, (D φ) ^ 2 * (Q φ) ^ 2 ∂μD := integral_nonneg fun _ => by positivity
    rw [abs_of_nonneg hnn] at hcs
    have hD_sq : Real.sqrt (∫ φ, ((D φ) ^ 2) ^ 2 ∂μD) ≤ 5 * ε := by
      have h1 : ∫ φ, ((D φ) ^ 2) ^ 2 ∂μD ≤ (5 * ε) ^ 2 := by
        rw [show (fun φ => ((D φ) ^ 2) ^ 2) = fun φ => (D φ) ^ 4 from funext fun _ => by ring]
        nlinarith [hD4.2, sq_nonneg ε]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hQ_sq : Real.sqrt (∫ φ, ((Q φ) ^ 2) ^ 2 ∂μD) ≤
        Real.sqrt ((n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1) := by
      rw [show (fun φ => ((Q φ) ^ 2) ^ 2) = fun φ => (Q φ) ^ 4 from funext fun _ => by ring]
      exact Real.sqrt_le_sqrt hQ4.2
    exact hcs.trans (mul_le_mul hD_sq hQ_sq (Real.sqrt_nonneg _) (by positivity))
  simp_rw [hdiff_eq]
  have hsq_sum : ∀ φ : ↥Ω → ℝ, (∑ l : Fin n, T l φ) ^ 2 ≤ (n : ℝ) * ∑ l : Fin n, (T l φ) ^ 2 := fun φ => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun l => T l φ)
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hint_rhs : Integrable (fun φ => (n : ℝ) * ∑ l : Fin n, (T l φ) ^ 2) μD :=
    (integrable_finsetSum Finset.univ fun l _ => (hT_sq l).1).const_mul (n : ℝ)
  have hint_lhs : Integrable (fun φ => (∑ l : Fin n, T l φ) ^ 2) μD :=
    hint_rhs.mono' (by unfold T; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_sum φ)
  calc ∫ φ, (∑ l : Fin n, T l φ) ^ 2 ∂μD
      ≤ ∫ φ, ((n : ℝ) * ∑ l : Fin n, (T l φ) ^ 2) ∂μD := integral_mono hint_lhs hint_rhs hsq_sum
    _ = (n : ℝ) * ∑ l : Fin n, ∫ φ, (T l φ) ^ 2 ∂μD := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ => (hT_sq l).1]
    _ ≤ (n : ℝ) * ∑ _l : Fin n, (5 * ε * Real.sqrt ((n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hT_sq l).2) (Nat.cast_nonneg _)
    _ = (n : ℝ) ^ 2 * (5 * ε * Real.sqrt ((n : ℝ) * ((4 * n).factorial : ℝ) * V ^ (2 * n) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- General `L⁴ × L⁴ × L²` comparison bound for `∫ X exp(-λ V) - ∫ X' exp(-λ V')` on a probability space. -/
theorem abs_integral_prod_exp_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {lam M_obs M_exp : ℝ} (hlam : 0 ≤ lam)
    {X X' V V' : α → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hX'm : AEStronglyMeasurable X' μ)
    (hVm : AEStronglyMeasurable V μ) (hV'm : AEStronglyMeasurable V' μ)
    (hX4_int : Integrable (fun x => (X x) ^ 4) μ) (hX'4_int : Integrable (fun x => (X' x) ^ 4) μ)
    (hX4_le : ∫ x, (X x) ^ 4 ∂μ ≤ M_obs)
    (hE4_int : Integrable (fun x => Real.exp (-(4 * lam) * V x)) μ)
    (hE'4_int : Integrable (fun x => Real.exp (-(4 * lam) * V' x)) μ)
    (hE4_le : ∫ x, Real.exp (-(4 * lam) * V x) ∂μ ≤ M_exp)
    (hE'4_le : ∫ x, Real.exp (-(4 * lam) * V' x) ∂μ ≤ M_exp)
    (hV2_int : Integrable (fun x => (V x) ^ 2) μ) (hV'2_int : Integrable (fun x => (V' x) ^ 2) μ) :
    |∫ x, X x * Real.exp (-lam * V x) ∂μ - ∫ x, X' x * Real.exp (-lam * V' x) ∂μ| ≤
      Real.sqrt (∫ x, (X x - X' x) ^ 2 ∂μ) * Real.sqrt (Real.sqrt M_exp) +
      lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (∫ x, (V x - V' x) ^ 2 ∂μ) := by
  let E : α → ℝ := fun x => Real.exp (-lam * V x)
  let E' : α → ℝ := fun x => Real.exp (-lam * V' x)
  have hEm : AEStronglyMeasurable E μ := Real.continuous_exp.comp_aestronglyMeasurable (hVm.const_mul (-lam))
  have hE'm : AEStronglyMeasurable E' μ := Real.continuous_exp.comp_aestronglyMeasurable (hV'm.const_mul (-lam))
  have hE4_eq : (fun x => ((E x) ^ 2) ^ 2) = fun x => Real.exp (-(4 * lam) * V x) := funext fun x => by
    dsimp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE'4_eq : (fun x => ((E' x) ^ 2) ^ 2) = fun x => Real.exp (-(4 * lam) * V' x) := funext fun x => by
    dsimp only [E']; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hE2_mem2 : MemLp (fun x => (E x) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hEm.pow 2)).mpr (hE4_eq ▸ hE4_int)
  have hE'2_mem2 : MemLp (fun x => (E' x) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hE'm.pow 2)).mpr (hE'4_eq ▸ hE'4_int)
  have hX2_mem2 : MemLp (fun x => (X x) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hXm.pow 2)).mpr (hX4_int.congr (Eventually.of_forall fun _ => by dsimp only [Pi.pow_apply]; ring))
  have hX'2_mem2 : MemLp (fun x => (X' x) ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hX'm.pow 2)).mpr (hX'4_int.congr (Eventually.of_forall fun _ => by dsimp only [Pi.pow_apply]; ring))
  have hE_mem2 : MemLp E 2 μ := (memLp_two_iff_integrable_sq hEm).mpr (hE2_mem2.integrable one_le_two)
  have hE'_mem2 : MemLp E' 2 μ := (memLp_two_iff_integrable_sq hE'm).mpr (hE'2_mem2.integrable one_le_two)
  have hX_mem2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXm).mpr (hX2_mem2.integrable one_le_two)
  have hX'_mem2 : MemLp X' 2 μ := (memLp_two_iff_integrable_sq hX'm).mpr (hX'2_mem2.integrable one_le_two)
  have hV_mem2 : MemLp V 2 μ := (memLp_two_iff_integrable_sq hVm).mpr hV2_int
  have hV'_mem2 : MemLp V' 2 μ := (memLp_two_iff_integrable_sq hV'm).mpr hV'2_int
  have h1 : Integrable (fun x => X x * E x) μ := hX_mem2.integrable_mul hE_mem2
  have h2 : Integrable (fun x => X' x * E' x) μ := hX'_mem2.integrable_mul hE'_mem2
  have h12 : Integrable (fun x => X x * E' x) μ := hX_mem2.integrable_mul hE'_mem2
  have ha1 : Integrable (fun x => (X x - X' x) * E' x) μ := (h12.sub h2).congr (Eventually.of_forall fun _ => by dsimp; ring)
  have ha2 : Integrable (fun x => X x * (E x - E' x)) μ := (h1.sub h12).congr (Eventually.of_forall fun _ => by dsimp; ring)
  have hsplit : (fun x => X x * E x - X' x * E' x) = fun x => (X x - X' x) * E' x + X x * (E x - E' x) :=
    funext fun _ => by ring
  change |∫ x, X x * E x ∂μ - ∫ x, X' x * E' x ∂μ| ≤ _
  rw [← integral_sub h1 h2, hsplit, integral_add ha1 ha2]
  have hE'2_le : ∫ x, (E' x) ^ 2 ∂μ ≤ Real.sqrt M_exp := by
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt (memLp_const (1 : ℝ)) hE'2_mem2
    have hlhs : ∫ x, (1 : ℝ) * (E' x) ^ 2 ∂μ = ∫ x, (E' x) ^ 2 ∂μ := by simp
    have h1_sq : ∫ _ : α, ((1 : ℝ)) ^ 2 ∂μ = 1 := by simp
    rw [hlhs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), h1_sq, Real.sqrt_one, one_mul, hE'4_eq] at hcs
    exact hcs.trans (Real.sqrt_le_sqrt hE'4_le)
  have hT1 : |∫ x, (X x - X' x) * E' x ∂μ| ≤ Real.sqrt (∫ x, (X x - X' x) ^ 2 ∂μ) * Real.sqrt (Real.sqrt M_exp) :=
    (abs_integral_mul_le_sqrt_mul_sqrt (hX_mem2.sub hX'_mem2) hE'_mem2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE'2_le) (Real.sqrt_nonneg _))
  have hEsum2 : MemLp (fun x => (E x + E' x) ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hEm.add hE'm).pow 2)).mpr ?_
    refine (((hE2_mem2.integrable_sq).add (hE'2_mem2.integrable_sq)).const_mul 8).mono'
      (((hEm.add hE'm).pow 2).pow 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        change ((E x + E' x) ^ 2) ^ 2 ≤ 8 * (((E x) ^ 2) ^ 2 + ((E' x) ^ 2) ^ 2)
        have hsq : (E x + E' x) ^ 2 ≤ 2 * ((E x) ^ 2 + (E' x) ^ 2) := by nlinarith [sq_nonneg (E x - E' x)]
        have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        nlinarith [sq_nonneg ((E x) ^ 2 - (E' x) ^ 2)])
  have hXE_mem : MemLp (fun x => |X x| * (E x + E' x)) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hXm.norm.mul (hEm.add hE'm))).mpr ?_
    exact (hX2_mem2.integrable_mul hEsum2).congr (Eventually.of_forall fun x => by
      change (X x) ^ 2 * (E x + E' x) ^ 2 = (|X x| * (E x + E' x)) ^ 2; rw [mul_pow, sq_abs])
  have hVdiff_mem : MemLp (fun x => |V x - V' x|) 2 μ := (hV_mem2.sub hV'_mem2).norm
  have hT2_1 : |∫ x, X x * (E x - E' x) ∂μ| ≤ lam * ∫ x, (|X x| * (E x + E' x)) * |V x - V' x| ∂μ := by
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono ha2.abs ((hXE_mem.integrable_mul hVdiff_mem).const_mul lam) fun x => ?_)
    rw [abs_mul]
    have hexp := abs_exp_neg_sub_exp_neg_le hlam (V x) (V' x)
    have := mul_le_mul_of_nonneg_left hexp (abs_nonneg (X x)); dsimp only [E, E']; linarith
  have hT2_2 := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hXE_mem hVdiff_mem)
  have hXE_sq : ∫ x, (|X x| * (E x + E' x)) ^ 2 ∂μ ≤ Real.sqrt M_obs * Real.sqrt (16 * M_exp) := by
    rw [show (fun x => (|X x| * (E x + E' x)) ^ 2) = fun x => (X x) ^ 2 * (E x + E' x) ^ 2 from
      funext fun _ => by rw [mul_pow, sq_abs]]
    have hcs := (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt hX2_mem2 hEsum2)
    have hx4 : ∫ x, ((X x) ^ 2) ^ 2 ∂μ = ∫ x, (X x) ^ 4 ∂μ := integral_congr_ae (Eventually.of_forall fun _ => by ring)
    have he4 : ∫ x, ((E x + E' x) ^ 2) ^ 2 ∂μ ≤ 16 * M_exp := by
      have hle := integral_mono hEsum2.integrable_sq (((hE2_mem2.integrable_sq).add (hE'2_mem2.integrable_sq)).const_mul 8) fun x => by
        change ((E x + E' x) ^ 2) ^ 2 ≤ 8 * (((E x) ^ 2) ^ 2 + ((E' x) ^ 2) ^ 2)
        have hsq : (E x + E' x) ^ 2 ≤ 2 * ((E x) ^ 2 + (E' x) ^ 2) := by nlinarith [sq_nonneg (E x - E' x)]
        have h4 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
        nlinarith [sq_nonneg ((E x) ^ 2 - (E' x) ^ 2)]
      rw [integral_const_mul] at hle
      have hadd : ∫ a, ((fun x => ((E x) ^ 2) ^ 2) + fun x => ((E' x) ^ 2) ^ 2) a ∂μ =
          (∫ x, ((E x) ^ 2) ^ 2 ∂μ) + ∫ x, ((E' x) ^ 2) ^ 2 ∂μ :=
        integral_add hE2_mem2.integrable_sq hE'2_mem2.integrable_sq
      rw [hadd, hE4_eq, hE'4_eq] at hle; linarith
    rw [hx4] at hcs
    exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hX4_le) (Real.sqrt_le_sqrt he4) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hVsq : ∫ x, |V x - V' x| ^ 2 ∂μ = ∫ x, (V x - V' x) ^ 2 ∂μ :=
    integral_congr_ae (Eventually.of_forall fun _ => sq_abs _)
  rw [hVsq] at hT2_2
  have hT2 : |∫ x, X x * (E x - E' x) ∂μ| ≤
      lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (∫ x, (V x - V' x) ^ 2 ∂μ) := by
    rw [mul_assoc]
    exact hT2_1.trans (mul_le_mul_of_nonneg_left
      (hT2_2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hXE_sq) (Real.sqrt_nonneg _))) hlam)
  exact (abs_add_le _ _).trans (add_le_add hT1 hT2)

end

end SymmetryPhysics.QFT2D.Phi42D
