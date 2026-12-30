/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDTorusCutoff

/-!
# Product Moment/Difference Bounds and Continuum Torus UV-Cutoff Numerator Convergence

Provides general probability-space product moment and telescoping `L²` difference bounds together
with the continuum periodic torus UV-cutoff numerator convergence:

1. **General product `L⁴` & telescoping `L²` difference bounds (`integral_prod_pow_four_le_of_L4n`,
   `integral_prod_sub_sq_le_of_L4`):** bounds `∫ (∏ A_j)⁴` and `∫ (∏ A_j - ∏ B_j)²` from
   factorwise `L^{4n}` and `L⁴`-difference estimates.
2. **Mode-polynomial `L^q` membership and linear `L²` bounds (`memLp_of_isModePoly_gff1`,
   `wickSmeared_one_L2_le`, `latWickSmeared_one_L2_le`):** packages `L^q` membership for finite
   GFF mode polynomials and uniform `L²` variance bounds for smeared linear fields.
3. **Continuum torus UV-cutoff numerator convergence (`tendsto_torus_cutoff_num`):** proves
   convergence of the UV-cutoff periodic torus numerators on `gffMeasure (torusMass (2^k) m)` as
   `K → ∞` for all `m > 0`, `lam ≥ 0`, and `f : Fin n → TestFnR2` supported in `(0, 2^k / 2)²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-! ### 1. General Probability-Space Product `L⁴` and Telescoping `L²` Difference Bounds -/

theorem integral_prod_pow_four_le_of_L4n {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ}
    (hAm : ∀ j, AEStronglyMeasurable (A j) μ) {M : ℝ}
    (hA4n : ∀ j, Integrable (fun ω => (A j ω) ^ (4 * n)) μ ∧ ∫ ω, (A j ω) ^ (4 * n) ∂μ ≤ M) :
    Integrable (fun ω => (∏ j : Fin n, A j ω) ^ 4) μ ∧
      ∫ ω, (∏ j : Fin n, A j ω) ^ 4 ∂μ ≤ (n : ℝ) * M + 1 := by
  have hpt : ∀ ω, (∏ j : Fin n, A j ω) ^ 4 ≤ (∑ j : Fin n, (A j ω) ^ (4 * n)) + 1 := fun ω => by
    by_cases hn : n = 0
    · subst hn; simp
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => |A j ω|) Finset.univ_nonempty
      have h1 : (∏ j : Fin n, A j ω) ^ 4 ≤ |A j₀ ω| ^ (4 * n) := by
        rw [← Finset.prod_pow, show |A j₀ ω| ^ (4 * n) = ∏ _j : Fin n, |A j₀ ω| ^ 4 by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
        rw [show (A j ω) ^ 4 = |A j ω| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) 4
      have h2 : |A j₀ ω| ^ (4 * n) = (A j₀ ω) ^ (4 * n) := by
        rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, sq_abs, ← pow_mul]
      have h3 : (A j₀ ω) ^ (4 * n) ≤ ∑ j : Fin n, (A j ω) ^ (4 * n) :=
        Finset.single_le_sum (f := fun j => (A j ω) ^ (4 * n))
          (fun j _ => by rw [show 4 * n = 2 * (2 * n) by ring, pow_mul]; positivity) (Finset.mem_univ j₀)
      linarith
  have hint_dom : Integrable (fun ω => (∑ j : Fin n, (A j ω) ^ (4 * n)) + 1) μ :=
    (integrable_finsetSum Finset.univ fun j _ => (hA4n j).1).add (integrable_const 1)
  have hprod_asm : AEStronglyMeasurable (fun ω => (∏ j : Fin n, A j ω) ^ 4) μ :=
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hAm j).pow 4
  have hint : Integrable (fun ω => (∏ j : Fin n, A j ω) ^ 4) μ :=
    hint_dom.mono' hprod_asm (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, (∏ j : Fin n, A j ω) ^ 4 ∂μ
      ≤ ∫ ω, ((∑ j : Fin n, (A j ω) ^ (4 * n)) + 1) ∂μ := integral_mono hint hint_dom hpt
    _ = (∑ j : Fin n, ∫ ω, (A j ω) ^ (4 * n) ∂μ) + 1 := by
        rw [integral_add (integrable_finsetSum Finset.univ fun j _ => (hA4n j).1) (integrable_const 1),
          integral_finsetSum Finset.univ fun j _ => (hA4n j).1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ (∑ _j : Fin n, M) + 1 := add_le_add (Finset.sum_le_sum fun j _ => (hA4n j).2) le_rfl
    _ = (n : ℝ) * M + 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem integral_prod_sub_sq_le_of_L4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {A B : Fin n → Ω → ℝ}
    (hAm : ∀ j, AEStronglyMeasurable (A j) μ) (hBm : ∀ j, AEStronglyMeasurable (B j) μ)
    {M δ : ℝ} (hM : 0 ≤ M)
    (hA4n : ∀ j, Integrable (fun ω => (A j ω) ^ (4 * n)) μ ∧ ∫ ω, (A j ω) ^ (4 * n) ∂μ ≤ M)
    (hB4n : ∀ j, Integrable (fun ω => (B j ω) ^ (4 * n)) μ ∧ ∫ ω, (B j ω) ^ (4 * n) ∂μ ≤ M)
    (hD4 : ∀ j, Integrable (fun ω => (A j ω - B j ω) ^ 4) μ ∧ ∫ ω, (A j ω - B j ω) ^ 4 ∂μ ≤ δ) :
    ∫ ω, ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2 ∂μ ≤
      (n : ℝ) ^ 2 * (Real.sqrt δ * Real.sqrt ((n : ℝ) * M + 1)) := by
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
  let R : Fin n → Ω → ℝ := fun l ω => ∏ j ∈ Finset.univ.erase l, if j < l then A j ω else B j ω
  have hR4 : ∀ l : Fin n, Integrable (fun ω => (R l ω) ^ 4) μ ∧ ∫ ω, (R l ω) ^ 4 ∂μ ≤ (n : ℝ) * M + 1 := fun l => by
    have hR_pt : ∀ ω, (R l ω) ^ 4 ≤ (∑ j ∈ Finset.univ.erase l, (if j < l then A j ω else B j ω) ^ (4 * n)) + 1 := fun ω => by
      by_cases hne : (Finset.univ.erase l : Finset (Fin n)).Nonempty
      · obtain ⟨j₀, hj₀m, hj₀⟩ := Finset.exists_max_image (Finset.univ.erase l)
          (fun j : Fin n => |if j < l then A j ω else B j ω|) hne
        set y₀ := |if j₀ < l then A j₀ ω else B j₀ ω|
        have hcard : (Finset.univ.erase l : Finset (Fin n)).card ≤ n := by
          simp
        have h1 : (R l ω) ^ 4 ≤ y₀ ^ (4 * (Finset.univ.erase l : Finset (Fin n)).card) := by
          dsimp only [R]
          rw [← Finset.prod_pow, show y₀ ^ (4 * (Finset.univ.erase l : Finset (Fin n)).card) =
              ∏ _j ∈ Finset.univ.erase l, y₀ ^ 4 by rw [Finset.prod_const, ← pow_mul, mul_comm]]
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
          rw [show (if j < l then A j ω else B j ω) ^ 4 = |if j < l then A j ω else B j ω| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact pow_le_pow_left₀ (abs_nonneg _) (hj₀ j hj) 4
        have h2 : y₀ ^ (4 * (Finset.univ.erase l : Finset (Fin n)).card) ≤ y₀ ^ (4 * n) + 1 := by
          rcases le_or_gt y₀ 1 with hy1 | hy1
          · linarith [pow_le_one₀ (abs_nonneg _) hy1 (n := 4 * (Finset.univ.erase l : Finset (Fin n)).card),
              pow_nonneg (abs_nonneg (if j₀ < l then A j₀ ω else B j₀ ω)) (4 * n)]
          · linarith [pow_le_pow_right₀ hy1.le (Nat.mul_le_mul_left 4 hcard)]
        have h3 : y₀ ^ (4 * n) = (if j₀ < l then A j₀ ω else B j₀ ω) ^ (4 * n) := by
          dsimp only [y₀]; rw [show 4 * n = 2 * (2 * n) by ring, pow_mul, sq_abs, ← pow_mul]
        have h4 : (if j₀ < l then A j₀ ω else B j₀ ω) ^ (4 * n) ≤
            ∑ j ∈ Finset.univ.erase l, (if j < l then A j ω else B j ω) ^ (4 * n) :=
          Finset.single_le_sum (f := fun j => (if j < l then A j ω else B j ω) ^ (4 * n))
            (fun j _ => by rw [show 4 * n = 2 * (2 * n) by ring, pow_mul]; positivity) hj₀m
        linarith
      · have hemp : (Finset.univ.erase l : Finset (Fin n)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        dsimp only [R]; rw [hemp]; simp
    have hR_asm : AEStronglyMeasurable (fun ω => (R l ω) ^ 4) μ :=
      (Finset.aestronglyMeasurable_fun_prod _ fun j _ => by
        by_cases hj : j < l <;> simp [hj, hAm, hBm]).pow 4
    have hdom_int : Integrable (fun ω => (∑ j ∈ Finset.univ.erase l, (if j < l then A j ω else B j ω) ^ (4 * n)) + 1) μ :=
      (integrable_finsetSum _ fun j _ => by
        by_cases hj : j < l
        · simpa [hj] using (hA4n j).1
        · simpa [hj] using (hB4n j).1).add (integrable_const 1)
    have hint : Integrable (fun ω => (R l ω) ^ 4) μ :=
      hdom_int.mono' hR_asm (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hR_pt ω)
    refine ⟨hint, ?_⟩
    calc ∫ ω, (R l ω) ^ 4 ∂μ
        ≤ ∫ ω, ((∑ j ∈ Finset.univ.erase l, (if j < l then A j ω else B j ω) ^ (4 * n)) + 1) ∂μ :=
          integral_mono hint hdom_int hR_pt
      _ = (∑ j ∈ Finset.univ.erase l, ∫ ω, (if j < l then A j ω else B j ω) ^ (4 * n) ∂μ) + 1 := by
          rw [integral_add (integrable_finsetSum _ fun j _ => by by_cases hj : j < l <;> simp [hj, (hA4n j).1, (hB4n j).1])
            (integrable_const 1), integral_finsetSum _ fun j _ => by by_cases hj : j < l <;> simp [hj, (hA4n j).1, (hB4n j).1],
            integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ (∑ _j ∈ Finset.univ.erase l, M) + 1 := by
          refine add_le_add (Finset.sum_le_sum fun j _ => ?_) le_rfl
          by_cases hj : j < l
          · simpa [hj] using (hA4n j).2
          · simpa [hj] using (hB4n j).2
      _ ≤ (n : ℝ) * M + 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase l : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by simp : (Finset.univ.erase l : Finset (Fin n)).card ≤ n)
          nlinarith
  have hterm_sq : ∀ l : Fin n,
      Integrable (fun ω => ((A l ω - B l ω) * R l ω) ^ 2) μ ∧
      ∫ ω, ((A l ω - B l ω) * R l ω) ^ 2 ∂μ ≤ Real.sqrt δ * Real.sqrt ((n : ℝ) * M + 1) := fun l => by
    have hD2_asm : AEStronglyMeasurable (fun ω => (A l ω - B l ω) ^ 2) μ := ((hAm l).sub (hBm l)).pow 2
    have hR2_asm : AEStronglyMeasurable (fun ω => (R l ω) ^ 2) μ :=
      (Finset.aestronglyMeasurable_fun_prod _ fun j _ => by by_cases hj : j < l <;> simp [hj, hAm, hBm]).pow 2
    have hD2_mem : MemLp (fun ω => (A l ω - B l ω) ^ 2) 2 μ :=
      (memLp_two_iff_integrable_sq hD2_asm).mpr ((hD4 l).1.congr (Eventually.of_forall fun ω => by ring))
    have hR2_mem : MemLp (fun ω => (R l ω) ^ 2) 2 μ :=
      (memLp_two_iff_integrable_sq hR2_asm).mpr ((hR4 l).1.congr (Eventually.of_forall fun ω => by ring))
    have heq : (fun ω => ((A l ω - B l ω) * R l ω) ^ 2) = fun ω => (A l ω - B l ω) ^ 2 * (R l ω) ^ 2 :=
      funext fun _ => mul_pow _ _ 2
    rw [heq]
    refine ⟨hD2_mem.integrable_mul hR2_mem, ?_⟩
    have hcs := abs_integral_mul_le_sqrt_mul_sqrt hD2_mem hR2_mem
    have hnn : 0 ≤ ∫ ω, (A l ω - B l ω) ^ 2 * (R l ω) ^ 2 ∂μ := integral_nonneg fun _ => by positivity
    rw [abs_of_nonneg hnn] at hcs
    calc ∫ ω, (A l ω - B l ω) ^ 2 * (R l ω) ^ 2 ∂μ
        ≤ Real.sqrt (∫ ω, ((A l ω - B l ω) ^ 2) ^ 2 ∂μ) * Real.sqrt (∫ ω, ((R l ω) ^ 2) ^ 2 ∂μ) := hcs
      _ = Real.sqrt (∫ ω, (A l ω - B l ω) ^ 4 ∂μ) * Real.sqrt (∫ ω, (R l ω) ^ 4 ∂μ) := by
          congr 2 <;> exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ ≤ Real.sqrt δ * Real.sqrt ((n : ℝ) * M + 1) :=
          mul_le_mul (Real.sqrt_le_sqrt (hD4 l).2) (Real.sqrt_le_sqrt (hR4 l).2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq_pt : ∀ ω, ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2 ≤
      (n : ℝ) * ∑ l : Fin n, ((A l ω - B l ω) * R l ω) ^ 2 := fun ω => by
    rw [htele (fun j => A j ω) (fun j => B j ω)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun l => (A l ω - B l ω) * R l ω)
    simpa [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcs
  have hdom : Integrable (fun ω => (n : ℝ) * ∑ l : Fin n, ((A l ω - B l ω) * R l ω) ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun l _ => (hterm_sq l).1).const_mul (n : ℝ)
  have hlhs_int : Integrable (fun ω => ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2) μ :=
    hdom.mono' (((Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hAm j).sub
      (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hBm j)).pow 2)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq_pt ω)
  calc ∫ ω, ((∏ j : Fin n, A j ω) - (∏ j : Fin n, B j ω)) ^ 2 ∂μ
      ≤ ∫ ω, ((n : ℝ) * ∑ l : Fin n, ((A l ω - B l ω) * R l ω) ^ 2) ∂μ := integral_mono hlhs_int hdom hsq_pt
    _ = (n : ℝ) * ∑ l : Fin n, ∫ ω, ((A l ω - B l ω) * R l ω) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ => (hterm_sq l).1]
    _ ≤ (n : ℝ) * ∑ _l : Fin n, (Real.sqrt δ * Real.sqrt ((n : ℝ) * M + 1)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => (hterm_sq l).2) (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 2 * (Real.sqrt δ * Real.sqrt ((n : ℝ) * M + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### 2. Mode-Polynomial `L^q` Membership and Linear `L²` Bounds -/

theorem memLp_of_isModePoly_gff1 {S : Finset (ℤ × ℤ)} {d : ℕ} {F : GFFSample → ℝ}
    (hF : IsModePoly S d F) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp F q (gffMeasure 1 zero_lt_one) := by
  obtain ⟨I, c, _, he⟩ := hF
  rw [show F = fun ω => ∑ α ∈ I, c α * ∏ p : S, (ω p.1) ^ (α p) from funext he]
  refine (memLp_finsetSum' (f := fun α (ω : GFFSample) => c α * ∏ p : S, (ω p.1) ^ (α p)) I
    fun α _ => ?_).ae_eq (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
  have hprod : ∀ s : Finset S, ∀ q' : ℝ≥0∞, q' ≠ ∞ →
      MemLp (fun ω => ∏ p ∈ s, (ω p.1) ^ (α p)) q' (gffMeasure 1 zero_lt_one) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro q' _; simpa using memLp_const (1 : ℝ)
    | insert a s ha ih =>
      intro q' hq'; simp_rw [Finset.prod_insert ha]
      exact memLp_mul_of_all (fun r' hr' => memLp_pow_of_memLp_all (memLp_gff_eval 1 zero_lt_one a.1) (α a) r' hr')
        (fun r' hr' => ih r' hr') q' hq'
  exact (hprod Finset.univ q hq).const_mul (c α)

theorem wickConvConst_nonneg' {m : ℝ} (hm : 0 < m) (n : ℕ) : 0 ≤ wickConvConst m n := by
  unfold wickConvConst
  split_ifs with h1
  · exact inv_nonneg.mpr (le_min (sq_nonneg m) (by positivity))
  · have hcm : 0 ≤ (min (m ^ 2) ((2 * Real.pi) ^ 2))⁻¹ := inv_nonneg.mpr (le_min (sq_nonneg m) (by positivity))
    have hts : 0 ≤ ∑' k : ℤ × ℤ, (modeWeight k) ^ (-(1 + 1 / (2 * ((n - 1 : ℕ) : ℝ)))) :=
      tsum_nonneg fun k => modeWeight_rpow_nonneg k _
    positivity

theorem wickSmeared_one_L2_le {m' : ℝ} (hm' : 0 < m') (K : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_meas : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M) :
    ∫ ω, (wickSmeared m' K 1 g ω) ^ 2 ∂gffMeasure m' hm' ≤ (M / m') ^ 2 := by
  have h1 := integral_wickSmeared_mul m' hm' (le_rfl : K ≤ K) 1 1 hg_meas hg_meas hM hM hg_bd hg_bd
  have h2 := integral_gffCov_pow_mul_eq_convSum m' K 1 hg_meas hM hg_bd
  simp only [↓reduceIte, Nat.factorial_one, Nat.cast_one, one_mul, pow_one] at h1 h2
  have hsq : ∫ ω, (wickSmeared m' K 1 g ω) ^ 2 ∂gffMeasure m' hm' =
      ∑ p ∈ box2D K, (gffEig m' p)⁻¹ * ‖fHat g p‖ ^ 2 := by
    rw [show (fun ω => (wickSmeared m' K 1 g ω) ^ 2) = fun ω => wickSmeared m' K 1 g ω * wickSmeared m' K 1 g ω from
      funext fun _ => sq _, h1, h2]
    exact Finset.sum_nbij (fun q => q 0) (fun q hq => Fintype.mem_piFinset.mp hq 0)
      (fun _ _ _ _ h => funext fun i => by fin_cases i; exact h)
      (fun p hp => ⟨fun _ => p, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun _ => hp), rfl⟩)
      fun _ _ => by simp
  rw [hsq]
  have hle : ∀ p ∈ box2D K, (gffEig m' p)⁻¹ ≤ (m' ^ 2)⁻¹ := fun p _ =>
    inv_anti₀ (sq_pos_of_pos hm') (by unfold gffEig; nlinarith [sq_nonneg (2 * Real.pi * (p.1 : ℝ)), sq_nonneg (2 * Real.pi * (p.2 : ℝ))])
  have hf_L2 : ∫ y in unitSquare, (g y) ^ 2 ≤ M ^ 2 :=
    (setIntegral_mono_on ((integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hg_meas.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd y hy) 2))
      (integrableOn_const (C := M ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
      measurableSet_unitSquare fun y hy => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd y hy) 2).trans_eq
      (by simp [Measure.real_def])
  calc ∑ p ∈ box2D K, (gffEig m' p)⁻¹ * ‖fHat g p‖ ^ 2
      ≤ ∑ p ∈ box2D K, (m' ^ 2)⁻¹ * ‖fHat g p‖ ^ 2 := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hle p hp) (sq_nonneg _)
    _ = (m' ^ 2)⁻¹ * ∑ p ∈ box2D K, ‖fHat g p‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (m' ^ 2)⁻¹ * ∫ y in unitSquare, (g y) ^ 2 := mul_le_mul_of_nonneg_left (bessel_unitSquare hg_meas hM hg_bd (box2D K)) (by positivity)
    _ ≤ (m' ^ 2)⁻¹ * M ^ 2 := mul_le_mul_of_nonneg_left hf_L2 (by positivity)
    _ = (M / m') ^ 2 := by field_simp [hm'.ne']

theorem latWickSmeared_one_L2_le {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (g : Fin N × Fin N → ℝ) {M : ℝ} (_hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M) :
    ∫ ω, (latWickSmeared L m N N 1 g ω) ^ 2 ∂gffMeasure 1 zero_lt_one ≤ (L * M / m) ^ 2 := by
  let Ω : Finset (Fin N × Fin N) := Finset.univ
  let a : ↥Ω → ℝ := fun i => (latSpacing L N) ^ 2 * g i.1
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have hrew : (fun ω : GFFSample => (latWickSmeared L m N N 1 g ω) ^ 2) =
      fun ω => (∑ i : ↥Ω, a i * (Finset.restrict Ω (latTorusField L m N ω)) i) ^ 2 := funext fun ω => by
    dsimp only [a, latWickSmeared, wickPoly, latTorusField, Ω, Finset.restrict_def]
    congr 1; rw [Finset.mul_sum, Finset.univ_eq_attach]
    exact (Finset.sum_attach Finset.univ fun x => (latSpacing L N) ^ 2 * (latFieldCutoff L m N N ω x * g x)).symm.trans
      (Finset.sum_congr rfl fun _ _ => by ring)
  have hmap_eq : ∫ ω, (latWickSmeared L m N N 1 g ω) ^ 2 ∂gffMeasure 1 zero_lt_one =
      ∫ φ, (∑ i : ↥Ω, a i * φ i) ^ 2 ∂μD := by
    rw [hrew]
    have h1 := integral_map ((Finset.measurable_restrict Ω).comp (measurable_latTorusField L m N)).aemeasurable
      (by fun_prop : Continuous fun φ : ↥Ω → ℝ => (∑ i : ↥Ω, a i * φ i) ^ 2).aestronglyMeasurable
      (μ := gffMeasure 1 zero_lt_one)
    rw [← Measure.map_map (Finset.measurable_restrict Ω) (measurable_latTorusField L m N)] at h1
    change ∫ φ, (∑ i : ↥Ω, a i * φ i) ^ 2 ∂((latTorusGFFMeasure L hL m hm N).map (Finset.restrict Ω)) = _ at h1
    rw [← latDirGFFMeasure_univ_eq_latTorusGFFMeasure hL hm hN] at h1
    exact h1.symm
  rw [hmap_eq]
  have hlaw := latDir_linear_law_eq hL hm hN Ω a
  have hvar_nn : 0 ≤ a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a) := by
    simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg a
  have hgauss : ∫ φ, (∑ i : ↥Ω, a i * φ i) ^ 2 ∂μD = a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a) := by
    rw [← integral_map (by fun_prop : Continuous fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i).measurable.aemeasurable
      (continuous_pow 2).aestronglyMeasurable, hlaw]
    set v : ℝ≥0 := (a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a)).toNNReal
    by_cases hv : v = 0
    · rw [hv, gaussianReal_zero_var]; simp [v, Real.toNNReal_eq_zero] at hv ⊢; linarith
    · have hrec := integral_gaussianReal_pow_succ hv 1
      simp only [Nat.cast_one, one_mul, Nat.sub_self, pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one] at hrec
      rw [hrec, Real.coe_toNNReal _ hvar_nn]
  rw [hgauss]
  have hq := latDirCov_quadForm_le_l2 hL hm hN Ω a
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hδpos : 0 < latSpacing L N := latSpacing_pos hL hN
  have ha_sq : ∑ i : ↥Ω, (a i) ^ 2 ≤ (latSpacing L N) ^ 4 * ((N : ℝ) ^ 2 * M ^ 2) := by
    have hsum : ∑ i : ↥Ω, (a i) ^ 2 = (latSpacing L N) ^ 4 * ∑ x : Fin N × Fin N, (g x) ^ 2 := by
      rw [Finset.mul_sum, Finset.univ_eq_attach]
      exact (Finset.sum_attach Finset.univ fun x => (latSpacing L N) ^ 4 * (g x) ^ 2).trans
        (Finset.sum_congr rfl fun _ _ => rfl) |>.symm.trans (Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring) |>.symm
    rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Finset.sum_le_sum (s := Finset.univ) (f := fun x : Fin N × Fin N => (g x) ^ 2) (g := fun _ => M ^ 2)
      fun x _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq])
  refine hq.trans ((mul_le_mul_of_nonneg_left ha_sq (by positivity)).trans_eq ?_)
  unfold latSpacing; field_simp [hNpos.ne', hm.ne']

/-! ### 3. Continuum Torus UV-Cutoff Numerator Convergence -/

/-- Continuum torus UV-cutoff numerator convergence as `K → ∞` on `gffMeasure (torusMass (2^k) m)`. -/
theorem tendsto_torus_cutoff_num (k : ℕ) {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (n : ℕ) (f : Fin n → TestFnR2)
    (hf : ∀ j x, x ∉ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) ×ˢ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) →
      (f j).toFun x = 0) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    let mL : ℝ := torusMass (2 ^ k) m
    let hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
    let G : Fin n → ℝ × ℝ → ℝ := fun j y => (f j).toFun (L_T * y.1, L_T * y.2)
    Tendsto (fun K : ℕ => ∫ ω, (∏ j : Fin n, L_T ^ 2 * wickSmeared mL K 1 (G j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickAction mL K 4 ω) ∂gffMeasure mL hmL)
      atTop (nhds (∫ ω, (∏ j : Fin n, phiTorusFn k hm (f j) ω) *
        Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep mL hmL ω) ∂gffMeasure mL hmL)) := by
  intro L_T mL hmL G
  have hLT : 0 < L_T := by positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := torusCoupling_nonneg (2 ^ k) hlam
  let μ := gffMeasure mL hmL
  let cL : ℝ := L_T ^ 2
  have hcL : 0 ≤ cL := sq_nonneg L_T
  let M_f : ℝ := (∑ j : Fin n, (f j).supNorm) + 1
  have hMf_pos : 0 < M_f := by
    dsimp only [M_f]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (f j).supNorm_nonneg]
  have hG_eq : ∀ j (y : ℝ × ℝ), y ∈ unitSquare → torusEmbed (2 ^ k) (f j).toFun y = G j y := fun j y hy =>
    torusEmbed_eq_scale_on_unitSquare k (f j) (hf j) hy
  have hG_meas : ∀ j, Measurable (G j) := fun j =>
    (f j).measurable.comp ((measurable_fst.const_mul L_T).prodMk (measurable_snd.const_mul L_T))
  have hG_bd : ∀ j y, |G j y| ≤ M_f := fun j y =>
    ((f j).abs_le_supNorm _).trans (by
      have := Finset.single_le_sum (f := fun l : Fin n => (f l).supNorm) (fun _ _ => TestFnR2.supNorm_nonneg _) (Finset.mem_univ j)
      dsimp only [M_f]; linarith)
  have hwick_eq : ∀ K j ω, cL * wickSmeared mL K 1 (G j) ω =
      wickSmeared mL K 1 (fun y => cL * torusEmbed (2 ^ k) (f j).toFun y) ω := fun K j ω => by
    unfold wickSmeared; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_unitSquare fun y hy => by
      dsimp only; rw [hG_eq j y hy]; ring
  set M_fac : ℝ := ((4 * n : ℝ) * ((L_T * M_f / m) ^ 2)) ^ (2 * n) + 1
  have hMfac0 : 0 ≤ M_fac := by positivity
  set M_obs : ℝ := (n : ℝ) * M_fac + 1
  set M_exp : ℝ := nelsonExpBound (nelsonLogConst mL) (max (wickConvConst mL 4) 1) (4 * torusCoupling (2 ^ k) lam) + 1
  have hA4n : ∀ K j, Integrable (fun ω => (cL * wickSmeared mL K 1 (G j) ω) ^ (4 * n)) μ ∧
      ∫ ω, (cL * wickSmeared mL K 1 (G j) ω) ^ (4 * n) ∂μ ≤ M_fac := fun K j => by
    cases n with
    | zero => exact ⟨integrable_const _, by simp [probReal_univ, M_fac]⟩
    | succ d =>
      have hp1 : 1 ≤ 2 * (d + 1) := by omega
      have hL2 : ∫ ω, (cL * wickSmeared mL K 1 (G j) ω) ^ 2 ∂μ ≤ (L_T * M_f / m) ^ 2 := by
        have hrew : (fun ω => (cL * wickSmeared mL K 1 (G j) ω) ^ 2) = fun ω => cL ^ 2 * (wickSmeared mL K 1 (G j) ω) ^ 2 :=
          funext fun _ => mul_pow _ _ 2
        rw [hrew, integral_const_mul]
        have h1 := wickSmeared_one_L2_le hmL K (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y)
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg cL)).trans_eq
          (by dsimp only [L_T, cL, mL, torusMass]; field_simp [hLT.ne', hm.ne'])
      have hpoly : IsModePoly (box2D K) 1 (fun ω => cL * wickSmeared mL K 1 (G j) ω) := by
        obtain ⟨I, c, hd, he⟩ := isModePoly_wickSmeared mL K 1 (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y)
        exact ⟨I, fun α => cL * c α, hd, fun ω => by dsimp only; rw [he ω, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩
      have hhc := gff_hypercontractivity_modePoly mL hmL (box2D K) 1 (2 * (d + 1)) hp1 hpoly
      have hint : Integrable (fun ω => (cL * wickSmeared mL K 1 (G j) ω) ^ (4 * (d + 1))) μ :=
        memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
          (fun r hr => (memLp_wickSmeared mL hmL K 1 (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y) r hr).const_mul cL)
          (4 * (d + 1)) 1 (by simp))
      refine ⟨hint, ?_⟩
      rw [show 2 * (2 * (d + 1)) = 4 * (d + 1) by ring, pow_one] at hhc
      have hpos1 : (0 : ℝ) ≤ 2 * ((2 * (d + 1) : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hmul : (2 * ((2 * (d + 1) : ℕ) : ℝ) - 1) * ∫ ω, (cL * wickSmeared mL K 1 (G j) ω) ^ 2 ∂μ ≤
          (4 * ((d + 1 : ℕ) : ℝ)) * (L_T * M_f / m) ^ 2 :=
        mul_le_mul (by push_cast; linarith) hL2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      exact hhc.trans ((pow_le_pow_left₀ (mul_nonneg hpos1 (integral_nonneg fun _ => sq_nonneg _)) hmul (2 * (d + 1))).trans
        (by dsimp only [M_fac]; linarith))
  have hB4n : ∀ j, Integrable (fun ω => (phiTorusFn k hm (f j) ω) ^ (4 * n)) μ ∧
      ∫ ω, (phiTorusFn k hm (f j) ω) ^ (4 * n) ∂μ ≤ M_fac := fun j => by
    cases n with
    | zero => exact ⟨integrable_const _, by simp [probReal_univ, M_fac]⟩
    | succ d =>
      have hp1 : 1 ≤ 2 * (d + 1) := by omega
      have hfg_m : Measurable (fun y => cL * torusEmbed (2 ^ k) (f j).toFun y) :=
        (measurable_torusEmbed (2 ^ k) (f j).measurable).const_mul cL
      have hfg_bd : ∀ y ∈ unitSquare, |cL * torusEmbed (2 ^ k) (f j).toFun y| ≤ cL * (f j).supNorm := fun y _ => by
        rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f j).abs_le_supNorm y) hcL
      have hae := phiSmeared_ae_eq mL hmL hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd
      have hL2_lim : Tendsto (fun K => ∫ ω, (cL * wickSmeared mL K 1 (G j) ω - phiTorusFn k hm (f j) ω) ^ 2 ∂μ) atTop (nhds 0) := by
        have heq : ∀ K, ∫ ω, (cL * wickSmeared mL K 1 (G j) ω - phiTorusFn k hm (f j) ω) ^ 2 ∂μ =
            ‖wickSmearedLp mL hmL K 1 hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd -
              wickSmearedLimit mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd‖ ^ 2 := fun K => by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (wickSmearedLp mL hmL K 1 hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd)
              (wickSmearedLimit mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd),
            MemLp.coeFn_toLp (memLp_wickSmeared mL hmL K 1 hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd 2 (by simp)), hae] with ω hsub h1 h2
          rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp, phiTorusFn, phiTorus] at h1 h2 ⊢
          rw [h1, h2, ← hwick_eq K j ω, RCLike.inner_apply, conj_trivial]; ring
        simp_rw [heq]
        have hsub := ((tendsto_wickSmearedLp mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd).sub
          (tendsto_const_nhds (x := wickSmearedLimit mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd))).norm.pow 2
        simpa [sub_self] using hsub
      have hphi_L2 : MemLp (phiTorusFn k hm (f j)) 2 μ := (Lp.memLp _).ae_eq hae.symm
      have hhc := gff_hypercontractivity_of_tendsto_L2 mL hmL 1 (2 * (d + 1)) hp1
        (F_seq := fun K ω => cL * wickSmeared mL K 1 (G j) ω) (F := phiTorusFn k hm (f j))
        (fun K => ⟨box2D K, by
          obtain ⟨I, c, hd, he⟩ := isModePoly_wickSmeared mL K 1 (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y)
          exact ⟨I, fun α => cL * c α, hd, fun ω => by dsimp only; rw [he ω, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring⟩⟩)
        (measurable_phiTorusFn k hm (f j)).aestronglyMeasurable hphi_L2
        (fun K => (memLp_wickSmeared mL hmL K 1 (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y) 2 (by simp)).const_mul cL) hL2_lim
      have hL2_bd : ∫ ω, (phiTorusFn k hm (f j) ω) ^ 2 ∂μ ≤ (L_T * M_f / m) ^ 2 := by
        have hnorm_lim := ((tendsto_wickSmearedLp mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd).norm).pow 2
        have hnorm_eq : ∀ K, ‖wickSmearedLp mL hmL K 1 hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd‖ ^ 2 =
            ∫ ω, (cL * wickSmeared mL K 1 (G j) ω) ^ 2 ∂μ := fun K => by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_wickSmeared mL hmL K 1 hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd 2 (by simp))] with ω h1
          rw [RCLike.inner_apply, conj_trivial, ← sq]; exact congrArg (· ^ 2) (h1.trans (hwick_eq K j ω).symm)
        have hlim_eq : ‖wickSmearedLimit mL hmL (by omega : 1 ≤ 1) hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd‖ ^ 2 =
            ∫ ω, (phiTorusFn k hm (f j) ω) ^ 2 ∂μ := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hae] with ω h1
          rw [RCLike.inner_apply, conj_trivial, ← sq]; exact congrArg (· ^ 2) h1.symm
        rw [hlim_eq] at hnorm_lim
        exact le_of_tendsto (hnorm_lim.congr hnorm_eq) (Eventually.of_forall fun K => by
          rw [show (fun ω => (cL * wickSmeared mL K 1 (G j) ω) ^ 2) = fun ω => cL ^ 2 * (wickSmeared mL K 1 (G j) ω) ^ 2 from
            funext fun _ => mul_pow _ _ 2, integral_const_mul]
          exact (mul_le_mul_of_nonneg_left (wickSmeared_one_L2_le hmL K (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y)) (sq_nonneg cL)).trans_eq
            (by dsimp only [L_T, cL, mL, torusMass]; field_simp [hLT.ne', hm.ne']))
      rw [show 2 * (2 * (d + 1)) = 4 * (d + 1) by ring, pow_one] at hhc
      refine ⟨hhc.1, hhc.2.trans ?_⟩
      have hpos1 : (0 : ℝ) ≤ 2 * ((2 * (d + 1) : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hmul : (2 * ((2 * (d + 1) : ℕ) : ℝ) - 1) * ∫ ω, (phiTorusFn k hm (f j) ω) ^ 2 ∂μ ≤
          (4 * ((d + 1 : ℕ) : ℝ)) * (L_T * M_f / m) ^ 2 :=
        mul_le_mul (by push_cast; linarith) hL2_bd (integral_nonneg fun _ => sq_nonneg _) (by positivity)
      exact (pow_le_pow_left₀ (mul_nonneg hpos1 (integral_nonneg fun _ => sq_nonneg _)) hmul (2 * (d + 1))).trans
        (by dsimp only [M_fac]; linarith)
  set C_f : ℝ := (3 * (wickConvConst mL 1 * (cL * M_f) ^ 2)) ^ 2
  have hD4_j : ∀ K j, Integrable (fun ω => (cL * wickSmeared mL K 1 (G j) ω - phiTorusFn k hm (f j) ω) ^ 4) μ ∧
      ∫ ω, (cL * wickSmeared mL K 1 (G j) ω - phiTorusFn k hm (f j) ω) ^ 4 ∂μ ≤ C_f * ((K : ℝ) + 1)⁻¹ ^ 2 := fun K j => by
    have hfg_m : Measurable (fun y => cL * torusEmbed (2 ^ k) (f j).toFun y) :=
      (measurable_torusEmbed (2 ^ k) (f j).measurable).const_mul cL
    have hfg_bd : ∀ y ∈ unitSquare, |cL * torusEmbed (2 ^ k) (f j).toFun y| ≤ cL * (f j).supNorm := fun y _ => by
      rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f j).abs_le_supNorm y) hcL
    have hhc := gff_hypercontractivity_wickSmeared_sub_limit mL hmL K (by omega : 1 ≤ 1) 2 (by omega)
      hfg_m (mul_nonneg hcL (f j).supNorm_nonneg) hfg_bd (phiSmeared_ae_eq mL hmL hfg_m _ hfg_bd)
    have hsym : (fun ω => (cL * wickSmeared mL K 1 (G j) ω - phiTorusFn k hm (f j) ω) ^ 4) =
        fun ω => (phiTorusFn k hm (f j) ω - wickSmeared mL K 1 (fun y => cL * torusEmbed (2 ^ k) (f j).toFun y) ω) ^ (2 * 2) :=
      funext fun ω => by rw [hwick_eq K j ω]; ring
    rw [hsym]
    refine ⟨hhc.1, hhc.2.trans ?_⟩
    have hf2_le : ∫ y in unitSquare, (cL * torusEmbed (2 ^ k) (f j).toFun y) ^ 2 ≤ (cL * M_f) ^ 2 :=
      (setIntegral_mono_on ((integrableOn_const (C := (cL * M_f) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
        (hfg_m.pow_const 2).aestronglyMeasurable ((ae_restrict_mem measurableSet_unitSquare).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_pow, hG_eq j y hy, abs_mul, abs_of_nonneg hcL]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hG_bd j y) hcL) 2))
        (integrableOn_const (C := (cL * M_f) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
        measurableSet_unitSquare fun y hy => by
          rw [← sq_abs, hG_eq j y hy, abs_mul, abs_of_nonneg hcL]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hG_bd j y) hcL) 2).trans_eq
        (by simp [Measure.real_def])
    have hw0 : 0 ≤ wickConvConst mL 1 := wickConvConst_nonneg' hmL 1
    have hnn_int : 0 ≤ ∫ y in unitSquare, (cL * torusEmbed (2 ^ k) (f j).toFun y) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hbase : (2 * (2 : ℝ) - 1) ^ 1 * (wickConvConst mL 1 * (∫ y in unitSquare, (cL * torusEmbed (2 ^ k) (f j).toFun y) ^ 2) * ((K : ℝ) + 1)⁻¹) ≤
        3 * (wickConvConst mL 1 * (cL * M_f) ^ 2) * ((K : ℝ) + 1)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf2_le hw0)
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1))
      norm_num; linarith
    exact (pow_le_pow_left₀ (by norm_num; exact mul_nonneg (mul_nonneg hw0 hnn_int) (by positivity)) hbase 2).trans_eq
      (by dsimp only [C_f]; ring)
  have hV_L2 : ∀ K, ∫ ω, (wickAction mL K 4 ω - wickActionLimitRep mL hmL ω) ^ 2 ∂μ ≤
      wickConvConst mL 4 * ((K : ℝ) + 1)⁻¹ := fun K => by
    have heq : ∫ ω, (wickAction mL K 4 ω - wickActionLimitRep mL hmL ω) ^ 2 ∂μ =
        ‖wickActionLp mL hmL K 4 - wickActionLimit mL hmL (n := 4) (by omega)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wickActionLp mL hmL K 4) (wickActionLimit mL hmL (n := 4) (by omega)),
        MemLp.coeFn_toLp (memLp_wickSmeared mL hmL K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)),
        wickActionLimitRep_ae_eq mL hmL] with ω hsub h1 h2
      rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp, wickAction] at h1 h2 ⊢
      rw [h1, h2, RCLike.inner_apply, conj_trivial, sq]
    rw [heq]
    have hbd := norm_sq_wickSmearedLp_sub_limit_le mL hmL K (by omega : 1 ≤ 4)
      (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num)
    simpa [wickActionLp, wickActionLimit, setIntegral_const, Measure.real_def, volume_unitSquare] using hbd
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K_const : ℝ := (n : ℝ) * Real.sqrt (Real.sqrt C_f * Real.sqrt M_obs) * Real.sqrt (Real.sqrt M_exp) +
    torusCoupling (2 ^ k) lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (wickConvConst mL 4) + 1
  have hKc_pos : 0 < K_const := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((K_const / ε) ^ 2)
  refine ⟨K₀, fun K hK => ?_⟩
  rw [Real.dist_eq]
  have hXm : ∀ j, AEStronglyMeasurable (fun ω => cL * wickSmeared mL K 1 (G j) ω) μ := fun j =>
    ((memLp_wickSmeared mL hmL K 1 (hG_meas j) hMf_pos.le (fun y _ => hG_bd j y) 2 (by simp)).const_mul cL).aestronglyMeasurable
  have hX'm : ∀ j, AEStronglyMeasurable (phiTorusFn k hm (f j)) μ := fun j =>
    (measurable_phiTorusFn k hm (f j)).aestronglyMeasurable
  have hX4 := integral_prod_pow_four_le_of_L4n hXm (hA4n K)
  have hX'4 := integral_prod_pow_four_le_of_L4n hX'm hB4n
  have hE4 := integrable_exp_neg_wickAction_uniform mL hmL K (by positivity : 0 ≤ 4 * torusCoupling (2 ^ k) lam)
  have hE'4 := integrable_exp_neg_wickActionLimit mL hmL (by positivity : 0 ≤ 4 * torusCoupling (2 ^ k) lam)
  have hstep := abs_integral_prod_exp_sub_le (lam := torusCoupling (2 ^ k) lam) (M_obs := M_obs) (M_exp := M_exp)
    hlamL (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hXm j)
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ => hX'm j)
    (memLp_wickSmeared mL hmL K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)).aestronglyMeasurable
    (measurable_wickActionLimitRep mL hmL).aestronglyMeasurable
    hX4.1 hX'4.1 hX4.2 hE4.1 hE'4.1 (hE4.2.trans (by dsimp only [M_exp]; linarith))
    (hE'4.2.trans (by dsimp only [M_exp]; linarith))
    (memLp_wickSmeared mL hmL K 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by norm_num) 2 (by simp)).integrable_sq
    ((Lp.memLp (wickActionLimit mL hmL (n := 4) (by omega))).ae_eq (wickActionLimitRep_ae_eq mL hmL).symm).integrable_sq
  have hXdiff := integral_prod_sub_sq_le_of_L4 hXm hX'm hMfac0 (hA4n K) hB4n (hD4_j K)
  have hinv_sqrt : Real.sqrt (((K : ℝ) + 1)⁻¹) < ε / K_const := by
    have hK_gt : (K_const / ε) ^ 2 < (K : ℝ) + 1 := by
      have : (K₀ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hinv_lt : ((K : ℝ) + 1)⁻¹ < (ε / K_const) ^ 2 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity), ← inv_pow, inv_div]; exact hK_gt
    exact (Real.sqrt_lt_sqrt (by positivity) hinv_lt).trans_eq (Real.sqrt_sq (by positivity))
  have h1 : Real.sqrt (∫ ω, ((∏ j : Fin n, cL * wickSmeared mL K 1 (G j) ω) - (∏ j : Fin n, phiTorusFn k hm (f j) ω)) ^ 2 ∂μ) ≤
      (n : ℝ) * Real.sqrt (Real.sqrt C_f * Real.sqrt M_obs) * Real.sqrt (((K : ℝ) + 1)⁻¹) := by
    refine (Real.sqrt_le_sqrt hXdiff).trans ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg n),
      Real.sqrt_mul (by positivity : 0 ≤ C_f), Real.sqrt_sq (inv_nonneg.mpr (by positivity)),
      Real.sqrt_mul (by positivity : 0 ≤ Real.sqrt C_f * ((K : ℝ) + 1)⁻¹),
      Real.sqrt_mul (Real.sqrt_nonneg C_f), Real.sqrt_mul (Real.sqrt_nonneg C_f)]
    have hlin : Real.sqrt (Real.sqrt C_f) * Real.sqrt (((K : ℝ) + 1)⁻¹) * Real.sqrt (Real.sqrt M_obs) =
        Real.sqrt (Real.sqrt C_f) * Real.sqrt (Real.sqrt M_obs) * Real.sqrt (((K : ℝ) + 1)⁻¹) := by ring
    nlinarith [Real.sqrt_nonneg (Real.sqrt C_f), Real.sqrt_nonneg (Real.sqrt M_obs), Real.sqrt_nonneg (((K : ℝ) + 1)⁻¹)]
  have h2 : Real.sqrt (∫ ω, (wickAction mL K 4 ω - wickActionLimitRep mL hmL ω) ^ 2 ∂μ) ≤
      Real.sqrt (wickConvConst mL 4) * Real.sqrt (((K : ℝ) + 1)⁻¹) := by
    refine (Real.sqrt_le_sqrt (hV_L2 K)).trans_eq (Real.sqrt_mul (wickConvConst_nonneg' hmL 4) _)
  have htot : |∫ ω, (∏ j : Fin n, cL * wickSmeared mL K 1 (G j) ω) * Real.exp (-torusCoupling (2 ^ k) lam * wickAction mL K 4 ω) ∂μ -
      ∫ ω, (∏ j : Fin n, phiTorusFn k hm (f j) ω) * Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep mL hmL ω) ∂μ| ≤
      K_const * Real.sqrt (((K : ℝ) + 1)⁻¹) := by
    have hA : Real.sqrt (∫ ω, ((∏ j : Fin n, cL * wickSmeared mL K 1 (G j) ω) - (∏ j : Fin n, phiTorusFn k hm (f j) ω)) ^ 2 ∂μ) *
        Real.sqrt (Real.sqrt M_exp) ≤
        ((n : ℝ) * Real.sqrt (Real.sqrt C_f * Real.sqrt M_obs) * Real.sqrt (Real.sqrt M_exp)) * Real.sqrt (((K : ℝ) + 1)⁻¹) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.sqrt M_exp))
      linarith
    have hB : torusCoupling (2 ^ k) lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) *
        Real.sqrt (∫ ω, (wickAction mL K 4 ω - wickActionLimitRep mL hmL ω) ^ 2 ∂μ) ≤
        (torusCoupling (2 ^ k) lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) * Real.sqrt (wickConvConst mL 4)) *
          Real.sqrt (((K : ℝ) + 1)⁻¹) := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ torusCoupling (2 ^ k) lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)))
      linarith
    have hnn_sq : 0 ≤ Real.sqrt (((K : ℝ) + 1)⁻¹) := Real.sqrt_nonneg _
    change |∫ ω, (∏ j : Fin n, cL * wickSmeared mL K 1 (G j) ω) * Real.exp (-torusCoupling (2 ^ k) lam * wickAction mL K 4 ω) ∂μ -
        ∫ ω, (∏ j : Fin n, phiTorusFn k hm (f j) ω) * Real.exp (-torusCoupling (2 ^ k) lam * wickActionLimitRep mL hmL ω) ∂μ| ≤
      Real.sqrt (∫ ω, ((∏ j : Fin n, cL * wickSmeared mL K 1 (G j) ω) - (∏ j : Fin n, phiTorusFn k hm (f j) ω)) ^ 2 ∂μ) *
          Real.sqrt (Real.sqrt M_exp) +
        torusCoupling (2 ^ k) lam * Real.sqrt (Real.sqrt M_obs * Real.sqrt (16 * M_exp)) *
          Real.sqrt (∫ ω, (wickAction mL K 4 ω - wickActionLimitRep mL hmL ω) ^ 2 ∂μ) at hstep
    dsimp only [K_const]; linarith
  calc _ ≤ K_const * Real.sqrt (((K : ℝ) + 1)⁻¹) := htot
    _ < K_const * (ε / K_const) := mul_lt_mul_of_pos_left hinv_sqrt hKc_pos
    _ = ε := mul_div_cancel₀ ε hKc_pos.ne'

end

end SymmetryPhysics.QFT2D.Phi42D
