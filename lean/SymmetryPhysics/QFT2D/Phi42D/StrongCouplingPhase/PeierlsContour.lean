/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsOrientBound
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsSeparation

/-!
# Continuum Peierls Contour Suppression and Opposite-Sign Probability Bound

Combines `PeierlsOrientBound` and `PeierlsSeparation` via exact 4-orientation symmetry transfer
(`gffTranslate`, `gffSwap`) to prove `doubleWell_peierls_bounds`: for `σ ≥ σ₁(m, lam)` and every
`k ≥ 3` (`N = 2^r * 2^k`):
1. Every dual-edge contour `Γ` on `T²_N` satisfies
   `ℙ(∀ e ∈ Γ, φ̄_{e.cellA} * φ̄_{e.cellB} ≤ 0) ≤ exp (-(1/200) σ² |Γ|)`.
2. Every pair of cells `p, q ∈ T²_N` satisfies
   `ℙ(0 < φ̄_p ∧ φ̄_q ≤ 0) ≤ 3 * exp (-(2/125) σ²)`.
3. Every cell `p ∈ T²_N` satisfies
   `ℙ(|φ̄_p| ≤ σ/2) ≤ exp (-(2/125) σ²)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma dualEdgeOrient_eq_zero {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 0) :
    e.isVert = false ∧ e.base.1.1 % 2 = 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert
  · simp only [hv, Bool.not_false, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩; by_contra hc; simp [hc] at h
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)

private lemma dualEdgeOrient_eq_one {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 1) :
    e.isVert = false ∧ e.base.1.1 % 2 = 1 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert
  · simp only [hv, Bool.not_false, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    by_cases hc : e.base.1.1 % 2 = 0
    · simp [hc] at h
    · omega
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)

private lemma dualEdgeOrient_eq_two {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 2) :
    e.isVert = true ∧ e.base.2.1 % 2 = 0 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert
  · simp only [hv, Bool.not_false, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩; by_contra hc; simp [hc] at h

private lemma dualEdgeOrient_eq_three {N : ℕ} {e : DualEdge N} (h : dualEdgeOrient e = 3) :
    e.isVert = true ∧ e.base.2.1 % 2 = 1 := by
  unfold dualEdgeOrient at h
  cases hv : e.isVert
  · simp only [hv, Bool.not_false, ↓reduceIte] at h
    split_ifs at h <;> exact absurd h (by decide)
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    refine ⟨rfl, ?_⟩
    by_cases hc : e.base.2.1 % 2 = 0
    · simp [hc] at h
    · omega

private lemma cellAvgRep_congr_N {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (heq : n₁ = n₂)
    (i j : ℕ) (ω : GFFSample) :
    cellAvgRep n₁ h1 dwRescaleMass dwRescaleMass_pos i j ω =
      cellAvgRep n₂ h2 dwRescaleMass dwRescaleMass_pos i j ω := by
  subst heq; rfl

private lemma dwMeasure_congr_N {n₁ n₂ : ℕ} (heq : n₁ = n₂)
    (h1 : 0 < torusMass n₁ dwRescaleMass) (h2 : 0 < torusMass n₂ dwRescaleMass)
    {l₁ l₂ : ℝ} (hl1 : 0 < l₁) (hl2 : 0 < l₂) (hl : l₁ = l₂) {b₁ b₂ c₁ c₂ : ℝ}
    (hb : b₁ = b₂) (hc : c₁ = c₂) :
    dwMeasure (torusMass n₁ dwRescaleMass) h1 l₁ hl1 b₁ c₁ =
      dwMeasure (torusMass n₂ dwRescaleMass) h2 l₂ hl2 b₂ c₂ := by
  subst heq; subst hl; subst hb; subst hc; rfl

open Classical in
/-- Connected dual-edge contours on `T²_N` of size `s` containing a fixed dual edge `e`. -/
private def connContours (N : ℕ) (e : DualEdge N) (s : ℕ) : Finset (Finset (DualEdge N)) :=
  Finset.univ.filter fun Γ : Finset (DualEdge N) => e ∈ Γ ∧ Γ.card = s ∧ IsConnectedDual Γ

open Classical in
private lemma card_connContours_le {N : ℕ} (e : DualEdge N) {s : ℕ} (hs : 1 ≤ s) :
    (connContours N e s).card ≤ 64 ^ s :=
  card_connected_dual_le e hs

private lemma geom_sum_ico_le {rbase : ℝ} (hr0 : 0 ≤ rbase) (hr2 : rbase ≤ 1 / 2) (n : ℕ) :
    ∑ s ∈ Finset.Ico 4 n, rbase ^ s ≤ 2 * rbase ^ 4 := by
  have hrew : ∑ s ∈ Finset.Ico 4 n, rbase ^ s = rbase ^ 4 * ∑ j ∈ Finset.range (n - 4), rbase ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun s => s - 4) (fun s hs => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
      (fun a ha b hb h => by dsimp only at h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
      (fun j hj => ⟨j + 4, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩), by dsimp only; omega⟩)
      fun s hs => by rw [← pow_add, show 4 + (s - 4) = s by have := Finset.mem_Ico.mp hs; omega]
  rw [hrew, geom_sum_eq (by linarith : rbase ≠ 1)]
  have h1 : (rbase ^ (n - 4) - 1) / (rbase - 1) ≤ 2 := by
    rw [show (rbase ^ (n - 4) - 1) / (rbase - 1) = (1 - rbase ^ (n - 4)) / (1 - rbase) by
      rw [← neg_sub 1, ← neg_sub 1 rbase, neg_div_neg_eq]]
    rw [div_le_iff₀ (by linarith : 0 < 1 - rbase)]
    nlinarith [pow_nonneg hr0 (n - 4)]
  nlinarith [pow_nonneg hr0 4]

open Classical in
private lemma peierls_opp_sign_of_contour_bound {N : ℕ} (hN8 : 8 ≤ N) (hN2 : N % 2 = 0)
    (μ : Measure GFFSample) [IsFiniteMeasure μ] (φbar : Fin N × Fin N → GFFSample → ℝ) {σ : ℝ}
    (h128_le : 128 * Real.exp (-(1 / 200 : ℝ) * σ ^ 2) ≤ Real.exp (-(1 / 250 : ℝ) * σ ^ 2))
    (hq_half : Real.exp (-(1 / 250 : ℝ) * σ ^ 2) ≤ 1 / 2)
    (hcontour : ∀ Γ : Finset (DualEdge N),
      μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
        Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (Γ.card : ℝ)))
    (p q : Fin N × Fin N) :
    μ.real {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0} ≤ 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
  let Fs : ℕ → Finset (Finset (DualEdge N)) := fun s =>
    (Finset.range s).biUnion fun t =>
      connContours N (horizRayEdge N (by omega) p t) s ∪ connContours N (horizRayEdge N (by omega) q t) s
  let smallC : Finset (Finset (DualEdge N)) := (Finset.Ico 4 (N / 2)).biUnion Fs
  let largeC : Finset (Finset (DualEdge N)) :=
    (canonBridgeEdges N (by omega) p q).biUnion fun e => connContours N e (N / 2)
  have hcov : {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0} ⊆
      ⋃ Γ ∈ (smallC ∪ largeC), {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} := fun ω ⟨hp, hq⟩ => by
    let Sω : Finset (Fin N × Fin N) := Finset.univ.filter fun c => 0 < φbar c ω
    have hpS : p ∈ Sω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    have hqS : q ∉ Sω := fun h => not_lt.mpr hq (Finset.mem_filter.mp h).2
    obtain ⟨Γ, hΓ_sub, hΓ_conn, hcase⟩ := torus_peierls_separation (by omega : 4 ≤ N) hN2 Sω hpS hqS
    simp only [Set.mem_iUnion, exists_prop]
    refine ⟨Γ, ?_, fun e he => ?_⟩
    · rcases hcase with ⟨h4, hlt, t, ht, hor⟩ | ⟨hcard, e, heB, heΓ⟩
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Γ.card, Finset.mem_Ico.mpr ⟨h4, hlt⟩,
          Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩⟩)
        rcases hor with hp' | hq'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp', rfl, hΓ_conn⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq', rfl, hΓ_conn⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, heB,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heΓ, hcard, hΓ_conn⟩⟩)
    · have hbd := (Finset.mem_filter.mp (hΓ_sub he)).2
      by_cases hA : e.cellA ∈ Sω <;> by_cases hB : e.cellB ∈ Sω
      · simp [hA, hB] at hbd
      · have h1 : 0 < φbar e.cellA ω := (Finset.mem_filter.mp hA).2
        have h2 : φbar e.cellB ω ≤ 0 := not_lt.mp fun h => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        nlinarith
      · have h1 : φbar e.cellA ω ≤ 0 := not_lt.mp fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h2 : 0 < φbar e.cellB ω := (Finset.mem_filter.mp hB).2
        nlinarith
      · simp [hA, hB] at hbd
  have h2m_pow : ∀ s : ℕ, 1 ≤ s → (2 * s : ℝ) ≤ (2 : ℝ) ^ s := fun s hs => by
    induction s with
    | zero => omega
    | succ n ih =>
      by_cases hn : n = 0
      · subst hn; norm_num
      · have := ih (by omega); have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        rw [pow_succ]; push_cast; linarith
  let rbase : ℝ := Real.exp (-(1 / 250 : ℝ) * σ ^ 2)
  have hr_nn : 0 ≤ rbase := (Real.exp_pos _).le
  have hsum_union : ∀ (A B : Finset (Finset (DualEdge N))),
      (∑ Γ ∈ A ∪ B, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
        (∑ Γ ∈ A, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) +
        (∑ Γ ∈ B, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
      (f := fun Γ => μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0})
    have hnn : 0 ≤ ∑ Γ ∈ A ∩ B, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} :=
      Finset.sum_nonneg fun _ _ => measureReal_nonneg
    linarith only [h, hnn]
  have hsmall_bd : (∑ Γ ∈ smallC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
      2 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
    have hterm : ∀ s ∈ Finset.Ico 4 (N / 2),
        (∑ Γ ∈ Fs s, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤ rbase ^ s := fun s hs => by
      have hs4 : 4 ≤ s := (Finset.mem_Ico.mp hs).1
      have hcard_Fs : ((Fs s).card : ℝ) ≤ (2 * s : ℝ) * (64 : ℝ) ^ s := by
        have hc : (Fs s).card ≤ 2 * s * 64 ^ s := by
          refine Finset.card_biUnion_le.trans ?_
          calc ∑ t ∈ Finset.range s, (connContours N (horizRayEdge N (by omega) p t) s ∪
                  connContours N (horizRayEdge N (by omega) q t) s).card
              ≤ ∑ _t ∈ Finset.range s, (64 ^ s + 64 ^ s) := Finset.sum_le_sum fun t _ =>
                (Finset.card_union_le _ _).trans (add_le_add (card_connContours_le _ (by omega)) (card_connContours_le _ (by omega)))
            _ = 2 * s * 64 ^ s := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        exact_mod_cast hc
      calc ∑ Γ ∈ Fs s, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}
          ≤ ∑ _Γ ∈ Fs s, Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (s : ℝ)) := Finset.sum_le_sum fun Γ hΓ => by
            have hcs : Γ.card = s := by
              rcases Finset.mem_biUnion.mp hΓ with ⟨t, _, ht⟩
              rcases Finset.mem_union.mp ht with h1 | h2
              · exact (Finset.mem_filter.mp h1).2.2.1
              · exact (Finset.mem_filter.mp h2).2.2.1
            rw [← hcs]; exact hcontour Γ
        _ = ((Fs s).card : ℝ) * Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ s * (64 : ℝ) ^ s) * (Real.exp (-(1 / 200 : ℝ) * σ ^ 2)) ^ s := by
            rw [← Real.exp_nat_mul, mul_comm (s : ℝ)]
            exact mul_le_mul_of_nonneg_right (hcard_Fs.trans (mul_le_mul_of_nonneg_right (h2m_pow s (by omega)) (by positivity))) (Real.exp_pos _).le
        _ = (128 * Real.exp (-(1 / 200 : ℝ) * σ ^ 2)) ^ s := by rw [← mul_pow, ← mul_pow]; congr 1; norm_num
        _ ≤ rbase ^ s := pow_le_pow_left₀ (by positivity) h128_le s
    have hsum_biU : ∀ (I : Finset ℕ),
        (∑ Γ ∈ I.biUnion Fs, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
          ∑ s ∈ I, ∑ Γ ∈ Fs s, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} := fun I => by
      induction I using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union (Fs a) (s.biUnion Fs)).trans (add_le_add le_rfl ih)
    have hsum_le : (∑ Γ ∈ smallC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
        ∑ s ∈ Finset.Ico 4 (N / 2), rbase ^ s :=
      (hsum_biU (Finset.Ico 4 (N / 2))).trans (Finset.sum_le_sum hterm)
    refine (hsum_le.trans (geom_sum_ico_le hr_nn hq_half (N / 2))).trans_eq ?_
    dsimp only [rbase]; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hlarge_bd : (∑ Γ ∈ largeC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
      Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
    have hcard_L : (largeC.card : ℝ) ≤ (2 * ((N / 2 : ℕ) : ℝ)) * (64 : ℝ) ^ (N / 2) := by
      have hc : largeC.card ≤ 2 * (N / 2) * 64 ^ (N / 2) := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ e ∈ canonBridgeEdges N (by omega) p q, (connContours N e (N / 2)).card
            ≤ ∑ _e ∈ canonBridgeEdges N (by omega) p q, 64 ^ (N / 2) :=
              Finset.sum_le_sum fun e _ => card_connContours_le e (by omega)
          _ = (canonBridgeEdges N (by omega) p q).card * 64 ^ (N / 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ N * 64 ^ (N / 2) := Nat.mul_le_mul_right _ (card_canonBridgeEdges_le N (by omega) hN2 p q)
          _ = 2 * (N / 2) * 64 ^ (N / 2) := by rw [show 2 * (N / 2) = N by omega]
      exact_mod_cast hc
    calc ∑ Γ ∈ largeC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}
        ≤ ∑ _Γ ∈ largeC, Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * ((N / 2 : ℕ) : ℝ)) := Finset.sum_le_sum fun Γ hΓ => by
          obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hΓ
          rw [← (Finset.mem_filter.mp hmem).2.2.1]; exact hcontour Γ
      _ = (largeC.card : ℝ) * Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * ((N / 2 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ (N / 2) * (64 : ℝ) ^ (N / 2)) * (Real.exp (-(1 / 200 : ℝ) * σ ^ 2)) ^ (N / 2) := by
          rw [← Real.exp_nat_mul, mul_comm ((N / 2 : ℕ) : ℝ)]
          exact mul_le_mul_of_nonneg_right (hcard_L.trans (mul_le_mul_of_nonneg_right (h2m_pow (N / 2) (by omega)) (by positivity))) (Real.exp_pos _).le
      _ = (128 * Real.exp (-(1 / 200 : ℝ) * σ ^ 2)) ^ (N / 2) := by rw [← mul_pow, ← mul_pow]; congr 1; norm_num
      _ ≤ rbase ^ (N / 2) := pow_le_pow_left₀ (by positivity) h128_le (N / 2)
      _ ≤ rbase ^ 4 := pow_le_pow_of_le_one hr_nn (hq_half.trans (by norm_num)) (by omega)
      _ = Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by dsimp only [rbase]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hbiU_meas : ∀ (C : Finset (Finset (DualEdge N))),
      μ.real (⋃ Γ ∈ C, {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) ≤
        ∑ Γ ∈ C, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} := fun C => by
    induction C using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
  calc μ.real {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0}
      ≤ μ.real (⋃ Γ ∈ (smallC ∪ largeC), {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) :=
        measureReal_mono hcov (measure_ne_top μ _)
    _ ≤ ∑ Γ ∈ (smallC ∪ largeC), μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} := hbiU_meas _
    _ ≤ (∑ Γ ∈ smallC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) +
          (∑ Γ ∈ largeC, μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0}) := hsum_union smallC largeC
    _ ≤ 2 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) + Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := add_le_add hsmall_bd hlarge_bd
    _ = 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by ring

private lemma peierls_small_cell_bound {h₁ N : ℕ} (hh₁ : 1 ≤ h₁) (hN : 1 ≤ N) (hN_4 : N = 2 * (2 * h₁))
    {m lam σ a bTilde : ℝ} (hm : 0 < m) (hlam : 0 < lam) (hσ_2 : 2 ≤ σ)
    (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2) (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024)
    (hZ' : Real.exp (-(((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    (h3q_le : 3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2) ≤ Real.exp (-(1 / 50 : ℝ) * σ ^ 2))
    (μ : Measure GFFSample)
    (hμ4_eq : μ = dwMeasure (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (by positivity)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)))
    (p : Fin N × Fin N) :
    μ.real {ω | |cellAvgRep N hN dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1 ω| ≤ σ / 2} ≤
      Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
  let φbar : Fin N × Fin N → GFFSample → ℝ :=
    fun c => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos c.1.1 c.2.1
  let Ep : Set GFFSample := {ω | |φbar p ω| ≤ σ / 2}
  have hEp_m : MeasurableSet Ep := measurableSet_le (measurable_cellAvgRep _ _ _ _ _ _).abs measurable_const
  have : IsProbabilityMeasure μ := by rw [hμ4_eq]; infer_instance
  have hind : ∀ ω, Ep.indicator (fun _ => (1 : ℝ)) ω ≤ peierlsBarrierFn a σ (φbar p ω) := fun ω => by
    by_cases hω : ω ∈ Ep
    · rw [Set.indicator_of_mem hω]; unfold peierlsBarrierFn; rw [min_eq_left]
      have hω' : |φbar p ω| ≤ σ / 2 := hω
      have hsq : (φbar p ω) ^ 2 ≤ σ ^ 2 / 4 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hω' 2; rw [sq_abs] at h1; linarith
      exact Real.one_le_exp (mul_nonneg (by linarith) (by linarith))
    · rw [Set.indicator_of_notMem hω]; exact peierlsBarrierFn_nonneg _ _ _
  have hint_b : Integrable (fun ω => peierlsBarrierFn a σ (φbar p ω)) μ :=
    (integrable_const (1 : ℝ)).mono' ((measurable_peierlsBarrierFn a σ).comp (measurable_cellAvgRep _ _ _ _ _ _)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (peierlsBarrierFn_nonneg _ _ _)]; exact peierlsBarrierFn_le_one _ _ _)
  have h1 : μ.real Ep ≤ ∫ ω, peierlsBarrierFn a σ (φbar p ω) ∂μ := by
    have hmeas : μ.real Ep = ∫ ω, Ep.indicator (fun _ => (1 : ℝ)) ω ∂μ := (integral_indicator_one hEp_m).symm
    rw [hmeas]; exact integral_mono ((integrable_const 1).indicator hEp_m) hint_b hind
  have h2 : ∫ ω, peierlsBarrierFn a σ (φbar p ω) ∂μ ≤ peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2) := by
    let p4 : Fin (2 * (2 * h₁)) × Fin (2 * (2 * h₁)) := (⟨p.1.1, by omega⟩, ⟨p.2.1, by omega⟩)
    have hb := dw_subset_barrier_le hh₁ hm hlam hσ_2 ha_lo ha_hi hb_lo hb_hi hZ' {p4}
    simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at hb
    have hcongr : (fun ω => peierlsBarrierFn a σ (φbar p ω)) =
        fun ω => peierlsBarrierFn a σ (cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos p4.1.1 p4.2.1 ω) :=
      funext fun ω => congrArg (peierlsBarrierFn a σ) (cellAvgRep_congr_N hN (by omega) hN_4 p.1.1 p.2.1 ω)
    rw [hμ4_eq, hcongr]; exact hb
  have h3 : peierlsBarrierConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2) ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
    have hC_pos : 0 < peierlsTileConst m lam := peierlsTileConst_pos m lam
    have hsq : (3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ 2 ≤
        (Real.exp (-(1 / 50 : ℝ) * σ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h3q_le 2
    have h9L : (3 * Real.sqrt (peierlsTileConst m lam) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ 2 =
        9 * (peierlsTileConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2)) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_pos.le, ← Real.exp_nat_mul,
        show (2 : ℕ) * (-(1 / 32 : ℝ) * σ ^ 2) = -(1 / 16 : ℝ) * σ ^ 2 by push_cast; ring]; ring
    have h9R : (Real.exp (-(1 / 50 : ℝ) * σ ^ 2)) ^ 2 = Real.exp (-(1 / 25 : ℝ) * σ ^ 2) := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (-(1 / 50 : ℝ) * σ ^ 2) = -(1 / 25 : ℝ) * σ ^ 2 by push_cast; ring]
    rw [h9L, h9R] at hsq
    have hC_bd : peierlsTileConst m lam * Real.exp (-(1 / 16 : ℝ) * σ ^ 2) ≤ Real.exp (-(1 / 25 : ℝ) * σ ^ 2) := by
      nlinarith [mul_nonneg hC_pos.le (Real.exp_pos (-(1 / 16 : ℝ) * σ ^ 2)).le]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans
      (hC_bd.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])))
  exact h1.trans (h2.trans h3)

open Classical in
/-- **Continuum Peierls Contour Suppression and Uniform Opposite-Sign Probability Bound on `T²_{2^k}`:**
for any `m > 0, lam > 0`, there exists `σ₁ ≥ 2` such that for every `σ ≥ σ₁`, there is a dyadic
refinement `M = 2^r` (with `2 lam σ² / M² ∈ (1/2, 2]`, `N = M * 2^k` on `T²_{2^k}`) such that for EVERY `k ≥ 3`:
1. Every dual-edge contour `Γ` on `T²_N` satisfies
   `ℙ(∀ e ∈ Γ, φ̄_{e.cellA} * φ̄_{e.cellB} ≤ 0) ≤ exp (-(1/200) σ² |Γ|)`.
2. Every pair of cells `p, q ∈ T²_N` satisfies
   `ℙ(0 < φ̄_p ∧ φ̄_q ≤ 0) ≤ 3 * exp (-(2/125) σ²)`.
3. Every cell `p ∈ T²_N` satisfies
   `ℙ(|φ̄_p| ≤ σ/2) ≤ exp (-(2/125) σ²)`. -/
theorem doubleWell_peierls_bounds {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ∃ σ₁ : ℝ, 2 ≤ σ₁ ∧ ∀ {σ : ℝ}, σ₁ ≤ σ →
      ∃ r : ℕ,
        (1 / 2 < 2 * lam * σ ^ 2 / ((2 ^ r : ℕ) : ℝ) ^ 2 ∧
          2 * lam * σ ^ 2 / ((2 ^ r : ℕ) : ℝ) ^ 2 ≤ 2) ∧
        ∀ {k : ℕ}, 3 ≤ k →
        let L : ℕ := 2 ^ k
        let hL : 1 ≤ L := Nat.one_le_two_pow
        let N : ℕ := 2 ^ r * L
        let hN : 1 ≤ N := Nat.mul_pos (Nat.two_pow_pos r) hL
        let μ := doubleWellMeasure L hL m hm lam hlam σ
        let φbar : Fin N × Fin N → GFFSample → ℝ :=
          fun p => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1
        (∀ Γ : Finset (DualEdge N),
          μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
            Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (Γ.card : ℝ))) ∧
        (∀ p q : Fin N × Fin N,
          μ.real {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0} ≤ 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2)) ∧
        (∀ p : Fin N × Fin N,
          μ.real {ω | |φbar p ω| ≤ σ / 2} ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2)) := by
  obtain ⟨σ₀, hσ₀_2, hres⟩ := doubleWellMeasure_rescaled hm hlam
  let C_pc := peierlsTileConst m lam
  have hC_pos : 0 < C_pc := peierlsTileConst_pos m lam
  let B_sq : ℝ := max (100 * max 0 (Real.log (3 * Real.sqrt C_pc))) (max (1000 * Real.log 128) (250 * Real.log 2))
  let σ₁ : ℝ := max σ₀ (Real.sqrt (max 0 B_sq) + 1)
  refine ⟨σ₁, hσ₀_2.trans (le_max_left _ _), fun {σ} hσ => ?_⟩
  have hσ_0 : σ₀ ≤ σ := (le_max_left _ _).trans hσ
  have hσ_2 : 2 ≤ σ := hσ₀_2.trans hσ_0
  have hσ_sq : B_sq ≤ σ ^ 2 := by
    have h1 : Real.sqrt (max 0 B_sq) ≤ σ := by linarith [(le_max_right _ _).trans hσ]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (le_max_left _ _)] at h2
    exact (le_max_right _ _).trans h2
  have h3q_le : 3 * Real.sqrt C_pc * Real.exp (-(1 / 32 : ℝ) * σ ^ 2) ≤ Real.exp (-(1 / 50 : ℝ) * σ ^ 2) := by
    have hlog : Real.log (3 * Real.sqrt C_pc) ≤ (1 / 100 : ℝ) * σ ^ 2 := by
      have : 100 * max 0 (Real.log (3 * Real.sqrt C_pc)) ≤ σ ^ 2 := (le_max_left _ _).trans hσ_sq
      linarith [le_max_right (0 : ℝ) (Real.log (3 * Real.sqrt C_pc))]
    have h3s : 3 * Real.sqrt C_pc ≤ Real.exp ((1 / 100 : ℝ) * σ ^ 2) := by
      rw [← Real.exp_log (by positivity : 0 < 3 * Real.sqrt C_pc)]; exact Real.exp_le_exp.mpr hlog
    calc 3 * Real.sqrt C_pc * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)
        ≤ Real.exp ((1 / 100 : ℝ) * σ ^ 2) * Real.exp (-(1 / 32 : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h3s (Real.exp_pos _).le
      _ = Real.exp ((1 / 100 : ℝ) * σ ^ 2 + -(1 / 32 : ℝ) * σ ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 50 : ℝ) * σ ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])
  have h128_le : 128 * Real.exp (-(1 / 200 : ℝ) * σ ^ 2) ≤ Real.exp (-(1 / 250 : ℝ) * σ ^ 2) := by
    have hlog : Real.log 128 ≤ (1 / 1000 : ℝ) * σ ^ 2 := by
      have : 1000 * Real.log 128 ≤ σ ^ 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hσ_sq
      linarith
    have h128 : (128 : ℝ) ≤ Real.exp ((1 / 1000 : ℝ) * σ ^ 2) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 128)]; exact Real.exp_le_exp.mpr hlog
    calc (128 : ℝ) * Real.exp (-(1 / 200 : ℝ) * σ ^ 2)
        ≤ Real.exp ((1 / 1000 : ℝ) * σ ^ 2) * Real.exp (-(1 / 200 : ℝ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h128 (Real.exp_pos _).le
      _ = Real.exp (-(1 / 250 : ℝ) * σ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hq_half : Real.exp (-(1 / 250 : ℝ) * σ ^ 2) ≤ 1 / 2 := by
    have hlog : Real.log 2 ≤ (1 / 250 : ℝ) * σ ^ 2 := by
      have : 250 * Real.log 2 ≤ σ ^ 2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hσ_sq
      linarith
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      show -(1 / 250 : ℝ) * σ ^ 2 = -((1 / 250 : ℝ) * σ ^ 2) by ring,
      Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((1 / 250 : ℝ) * σ ^ 2) := Real.exp_le_exp.mpr hlog
  obtain ⟨r, ⟨ha_lo, ha_hi⟩, ⟨hlamT_pos, _⟩, hforL⟩ := hres hσ_0
  refine ⟨r, ⟨ha_lo, ha_hi⟩, fun {k} hk => ?_⟩
  intro L hL N hN μ φbar
  obtain ⟨⟨hb_lo, hb_hi⟩, hmeas_eq, hZ⟩ := hforL hL
  set M : ℕ := 2 ^ r
  set a : ℝ := 2 * lam * σ ^ 2 / (M : ℝ) ^ 2
  set lamTilde : ℝ := lam / (M : ℝ) ^ 2
  set δ := gffVarDiff (torusMass L m) (torusMass N dwRescaleMass)
  set bTilde : ℝ := a + 1 / 2048 + (6 * lamTilde * δ - (m / (M : ℝ)) ^ 2 / 2)
  set cTilde : ℝ := a * σ ^ 2 / 2
  have hlamT_eq : lamTilde = a / (2 * σ ^ 2) := by dsimp [lamTilde, a]; field_simp [(by linarith : σ ≠ 0)]
  have hL8 : 8 ≤ L := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h4dvd : 4 ∣ L := ⟨2 ^ (k - 2), by dsimp [L]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]⟩
  obtain ⟨l4, hl4⟩ := h4dvd
  let h₁ : ℕ := M * l4
  have hh₁ : 1 ≤ h₁ := Nat.mul_pos (Nat.two_pow_pos r) (by omega : 1 ≤ l4)
  have hN_4 : N = 2 * (2 * h₁) := by dsimp [N, M, h₁]; rw [hl4]; ring
  have hN_ge8 : 8 ≤ N := calc 8 ≤ L := hL8
    _ = 1 * L := (one_mul _).symm
    _ ≤ 2 ^ r * L := Nat.mul_le_mul_right L (Nat.two_pow_pos r)
  have hNm0 : 0 < torusMass N dwRescaleMass := torusMass_pos hN dwRescaleMass_pos
  have hlamN : 0 < (N : ℝ) ^ 2 * lamTilde := by positivity
  have hμ_eq : μ = dwMeasure (torusMass N dwRescaleMass) hNm0 ((N : ℝ) ^ 2 * (a / (2 * σ ^ 2)))
      (by rwa [← hlamT_eq]) ((N : ℝ) ^ 2 * bTilde) ((N : ℝ) ^ 2 * cTilde) := by
    dsimp only [μ]; rw [hmeas_eq hNm0 hlamN]
    exact dwMeasure_congr_N rfl hNm0 hNm0 hlamN (by rwa [← hlamT_eq]) (by rw [hlamT_eq]) rfl rfl
  have hZ' : Real.exp (-(((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (m ^ 2 / (2 * lam)))) ≤
      dwPartition (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2)) := by
    simpa only [← hN_4, ← hlamT_eq] using hZ
  have hcontour : ∀ Γ : Finset (DualEdge N),
      μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
        Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (Γ.card : ℝ)) := fun Γ => by
    obtain ⟨o, ho⟩ := exists_orient_subset Γ
    let Γo := Γ.filter fun e => dualEdgeOrient e = o
    have hsub_ev : μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
        μ.real {ω | ∀ e ∈ Γo, φbar e.cellA ω * φbar e.cellB ω ≤ 0} :=
      measureReal_mono fun ω hω e he => hω e (Finset.mem_filter.mp he).1
    have hD_bd : ∃ D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁))), D.card = Γo.card ∧
        μ.real {ω | ∀ e ∈ Γo, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
          (3 * Real.sqrt C_pc * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ D.card := by
      let μ4 := dwMeasure (torusMass (2 * (2 * h₁)) dwRescaleMass) (torusMass_pos (by omega) dwRescaleMass_pos)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a / (2 * σ ^ 2))) (by positivity)
        (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * bTilde) (((2 * (2 * h₁) : ℕ) : ℝ) ^ 2 * (a * σ ^ 2 / 2))
      have hμ4_eq : μ = μ4 := hμ_eq.trans (dwMeasure_congr_N hN_4 hNm0 (torusMass_pos (by omega) dwRescaleMass_pos)
        (by rwa [← hlamT_eq]) (by positivity) (by rw [hN_4]) (by rw [hN_4]) (by rw [hN_4]))
      have htransfer : ∀ (T : GFFSample ≃ᵐ GFFSample), MeasurePreserving T μ μ →
          ∀ (D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁)))),
          (∀ᵐ ω ∂μ, (∀ e ∈ Γo, φbar e.cellA ω * φbar e.cellB ω ≤ 0) →
            ∀ d ∈ D, cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1) d.2.1 (T ω) *
              cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1 + 1) d.2.1 (T ω) ≤ 0) →
          μ.real {ω | ∀ e ∈ Γo, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
            (3 * Real.sqrt C_pc * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ D.card := fun T hT D hae => by
        let E₀ : Set GFFSample := {ω | ∀ d ∈ D,
          cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1) d.2.1 ω *
          cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1 + 1) d.2.1 ω ≤ 0}
        have hE₀_m : MeasurableSet E₀ := by
          have : E₀ = ⋂ d ∈ D, {ω | cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1) d.2.1 ω *
              cellAvgRep (2 * (2 * h₁)) (by omega) dwRescaleMass dwRescaleMass_pos (2 * d.1.1 + 1) d.2.1 ω ≤ 0} := by ext; simp [E₀]
          rw [this]; exact Finset.measurableSet_biInter D fun _ _ =>
            measurableSet_le ((measurable_cellAvgRep _ _ _ _ _ _).mul (measurable_cellAvgRep _ _ _ _ _ _)) measurable_const
        have hle_pre : μ.real {ω | ∀ e ∈ Γo, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤ μ.real (T ⁻¹' E₀) := by
          rw [Measure.real, Measure.real]
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hae.mono fun ω hω hΓ => hω hΓ))
        have hpre_eq : μ.real (T ⁻¹' E₀) = μ4.real E₀ := by
          rw [Measure.real, Measure.real, hT.measure_preimage hE₀_m.nullMeasurableSet, hμ4_eq]
        exact hle_pre.trans (hpre_eq.le.trans (dw_orient0_contour_le hh₁ hm hlam hσ_2 ha_lo ha_hi hb_lo hb_hi hZ' D))
      fin_cases o
      · let D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁))) := Γo.image fun e => (⟨e.base.1.1 / 2, by omega⟩, ⟨e.base.2.1, by omega⟩)
        refine ⟨D, Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_, htransfer (MeasurableEquiv.refl _) (MeasurePreserving.id μ) D ?_⟩
        · obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he₁).2
          obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he₂).2
          rcases Prod.mk.inj heq with ⟨hx, hy⟩; have hx' := congrArg Fin.val hx; have hy' := congrArg Fin.val hy; dsimp only at hx' hy'
          exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext (by omega)) (Fin.ext hy'))
        · refine Eventually.of_forall fun ω hω d hd => ?_
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨hv, hm0⟩ := dualEdgeOrient_eq_zero (Finset.mem_filter.mp he).2
          have hA : 2 * (e.base.1.1 / 2) = e.cellA.1.1 := by dsimp [DualEdge.cellA]; omega
          have hB : 2 * (e.base.1.1 / 2) + 1 = e.cellB.1.1 := by
            simp only [DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte, finSuccMod]
            rw [Nat.mod_eq_of_lt (by have := e.base.1.2; omega)]; omega
          have hB2 : e.base.2.1 = e.cellB.2.1 := by simp only [DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte]
          have h1 := hω e he
          rw [cellAvgRep_congr_N (by omega) hN hN_4.symm, cellAvgRep_congr_N (by omega) hN hN_4.symm]
          dsimp only [φbar, MeasurableEquiv.refl_apply] at h1 ⊢
          rw [hB, hA]; dsimp only [DualEdge.cellA] at h1 ⊢; rw [← hB2] at h1; exact h1
      · let D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁))) := Γo.image fun e => (⟨e.base.1.1 / 2, by omega⟩, ⟨e.base.2.1, by omega⟩)
        have hcard : D.card = Γo.card := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
          obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he₁).2
          obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he₂).2
          rcases Prod.mk.inj heq with ⟨hx, hy⟩; have hx' := congrArg Fin.val hx; have hy' := congrArg Fin.val hy; dsimp only at hx' hy'
          exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext (by omega)) (Fin.ext hy'))
        have hmp : MeasurePreserving (gffTranslateEquiv ((N : ℝ)⁻¹, 0)) μ μ := by
          rw [hμ_eq]; exact measurePreserving_gffTranslate_dw _ hNm0 _ _ _ _
        refine ⟨D, hcard, htransfer (gffTranslateEquiv ((N : ℝ)⁻¹, 0)) hmp D ?_⟩
        rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 (by rwa [← hlamT_eq]) ?_
        have hpt : ∀ e ∈ Γo, ∀ᵐ ω ∂gffMeasure (torusMass N dwRescaleMass) hNm0,
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.1.1 / 2)) e.base.2.1 (gffTranslate ((N : ℝ)⁻¹, 0) ω) = φbar e.cellA ω ∧
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.1.1 / 2) + 1) e.base.2.1 (gffTranslate ((N : ℝ)⁻¹, 0) ω) = φbar e.cellB ω := fun e he => by
          obtain ⟨hv, hm1⟩ := dualEdgeOrient_eq_one (Finset.mem_filter.mp he).2
          have h1 := cellAvgRep_comp_translate_cell1_ae hN dwRescaleMass_pos ⟨2 * (e.base.1.1 / 2), by omega⟩ e.base.2
          have h2 := cellAvgRep_comp_translate_cell1_ae hN dwRescaleMass_pos ⟨2 * (e.base.1.1 / 2) + 1, by omega⟩ e.base.2
          have hs1 : (finSuccMod (⟨2 * (e.base.1.1 / 2), by omega⟩ : Fin N)).1 = e.cellA.1.1 := by
            dsimp [finSuccMod, DualEdge.cellA]; rw [Nat.mod_eq_of_lt (by have := e.base.1.2; omega)]; omega
          have hs2 : (finSuccMod (⟨2 * (e.base.1.1 / 2) + 1, by omega⟩ : Fin N)).1 = e.cellB.1.1 := by
            simp only [DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte, finSuccMod]; congr 1; omega
          have hb2 : e.base.2.1 = e.cellB.2.1 := by simp only [DualEdge.cellB, hv, Bool.false_eq_true, ↓reduceIte]
          filter_upwards [h1, h2] with ω ha hb
          exact ⟨ha.trans (congrArg (fun i => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos i e.base.2.1 ω) hs1),
                 hb.trans (by dsimp only [φbar]; rw [hs2, ← hb2])⟩
        exact ((Filter.eventually_all_finset Γo).mpr hpt).mono fun ω hω hΓ d hd => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨ha, hb⟩ := hω e he
          have h1 := hΓ e he
          rw [cellAvgRep_congr_N (by omega) hN hN_4.symm, cellAvgRep_congr_N (by omega) hN hN_4.symm]
          change cellAvgRep N hN _ _ _ _ (gffTranslate ((N : ℝ)⁻¹, 0) ω) * cellAvgRep N hN _ _ _ _ (gffTranslate ((N : ℝ)⁻¹, 0) ω) ≤ 0
          rw [ha, hb]; exact h1
      · let D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁))) := Γo.image fun e => (⟨e.base.2.1 / 2, by omega⟩, ⟨e.base.1.1, by omega⟩)
        have hcard : D.card = Γo.card := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
          obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he₁).2
          obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he₂).2
          rcases Prod.mk.inj heq with ⟨hy, hx⟩; have hx' := congrArg Fin.val hx; have hy' := congrArg Fin.val hy; dsimp only at hx' hy'
          exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext hx') (Fin.ext (by omega)))
        have hmp : MeasurePreserving gffSwapEquiv μ μ := by rw [hμ_eq]; exact measurePreserving_gffSwap_dw _ hNm0 _ _ _
        refine ⟨D, hcard, htransfer gffSwapEquiv hmp D ?_⟩
        rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 (by rwa [← hlamT_eq]) ?_
        have hpt : ∀ e ∈ Γo, ∀ᵐ ω ∂gffMeasure (torusMass N dwRescaleMass) hNm0,
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.2.1 / 2)) e.base.1.1 (gffSwap ω) = φbar e.cellA ω ∧
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.2.1 / 2) + 1) e.base.1.1 (gffSwap ω) = φbar e.cellB ω := fun e he => by
          obtain ⟨hv, hm0⟩ := dualEdgeOrient_eq_two (Finset.mem_filter.mp he).2
          have h1 := cellAvgRep_comp_swap_ae hN dwRescaleMass_pos (2 * (e.base.2.1 / 2)) e.base.1.1
          have h2 := cellAvgRep_comp_swap_ae hN dwRescaleMass_pos (2 * (e.base.2.1 / 2) + 1) e.base.1.1
          have hs1 : 2 * (e.base.2.1 / 2) = e.cellA.2.1 := by dsimp [DualEdge.cellA]; omega
          have hs2 : 2 * (e.base.2.1 / 2) + 1 = e.cellB.2.1 := by
            simp only [DualEdge.cellB, hv, ↓reduceIte, finSuccMod]
            rw [Nat.mod_eq_of_lt (by have := e.base.2.2; omega)]; omega
          have hb1 : e.base.1.1 = e.cellB.1.1 := by simp only [DualEdge.cellB, hv, ↓reduceIte]
          filter_upwards [h1, h2] with ω ha hb
          exact ⟨ha.trans (congrArg (fun j => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos e.base.1.1 j ω) hs1),
                 hb.trans (by dsimp only [φbar]; rw [hs2, ← hb1])⟩
        exact ((Filter.eventually_all_finset Γo).mpr hpt).mono fun ω hω hΓ d hd => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨ha, hb⟩ := hω e he
          have h1 := hΓ e he
          rw [cellAvgRep_congr_N (by omega) hN hN_4.symm, cellAvgRep_congr_N (by omega) hN hN_4.symm]
          change cellAvgRep N hN _ _ _ _ (gffSwap ω) * cellAvgRep N hN _ _ _ _ (gffSwap ω) ≤ 0
          rw [ha, hb]; exact h1
      · let D : Finset (Fin (2 * h₁) × Fin (2 * (2 * h₁))) := Γo.image fun e => (⟨e.base.2.1 / 2, by omega⟩, ⟨e.base.1.1, by omega⟩)
        have hcard : D.card = Γo.card := Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => by
          obtain ⟨hv1, hm1⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he₁).2
          obtain ⟨hv2, hm2⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he₂).2
          rcases Prod.mk.inj heq with ⟨hy, hx⟩; have hx' := congrArg Fin.val hx; have hy' := congrArg Fin.val hy; dsimp only at hx' hy'
          exact DualEdge.ext (hv1.trans hv2.symm) (Prod.ext (Fin.ext hx') (Fin.ext (by omega)))
        let T3 : GFFSample ≃ᵐ GFFSample := gffSwapEquiv.trans (gffTranslateEquiv ((N : ℝ)⁻¹, 0))
        have hmp : MeasurePreserving T3 μ μ := by
          rw [hμ_eq]
          exact (measurePreserving_gffTranslate_dw _ hNm0 _ _ _ _).comp (measurePreserving_gffSwap_dw _ hNm0 _ _ _)
        refine ⟨D, hcard, htransfer T3 hmp D ?_⟩
        rw [hμ_eq]; refine ae_dw_of_ae_gff hNm0 (by rwa [← hlamT_eq]) ?_
        have hpt : ∀ e ∈ Γo, ∀ᵐ ω ∂gffMeasure (torusMass N dwRescaleMass) hNm0,
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.2.1 / 2)) e.base.1.1 (T3 ω) = φbar e.cellA ω ∧
            cellAvgRep N hN dwRescaleMass dwRescaleMass_pos (2 * (e.base.2.1 / 2) + 1) e.base.1.1 (T3 ω) = φbar e.cellB ω := fun e he => by
          obtain ⟨hv, hm1⟩ := dualEdgeOrient_eq_three (Finset.mem_filter.mp he).2
          have ht1 := (measurePreserving_gffSwap _ hNm0).quasiMeasurePreserving.ae
            (cellAvgRep_comp_translate_cell1_ae hN dwRescaleMass_pos ⟨2 * (e.base.2.1 / 2), by omega⟩ e.base.1)
          have ht2 := (measurePreserving_gffSwap _ hNm0).quasiMeasurePreserving.ae
            (cellAvgRep_comp_translate_cell1_ae hN dwRescaleMass_pos ⟨2 * (e.base.2.1 / 2) + 1, by omega⟩ e.base.1)
          have hs1 := cellAvgRep_comp_swap_ae hN dwRescaleMass_pos (finSuccMod (⟨2 * (e.base.2.1 / 2), by omega⟩ : Fin N)).1 e.base.1.1
          have hs2 := cellAvgRep_comp_swap_ae hN dwRescaleMass_pos (finSuccMod (⟨2 * (e.base.2.1 / 2) + 1, by omega⟩ : Fin N)).1 e.base.1.1
          have hi1 : (finSuccMod (⟨2 * (e.base.2.1 / 2), by omega⟩ : Fin N)).1 = e.cellA.2.1 := by
            dsimp [finSuccMod, DualEdge.cellA]; rw [Nat.mod_eq_of_lt (by have := e.base.2.2; omega)]; omega
          have hi2 : (finSuccMod (⟨2 * (e.base.2.1 / 2) + 1, by omega⟩ : Fin N)).1 = e.cellB.2.1 := by
            simp only [DualEdge.cellB, hv, ↓reduceIte, finSuccMod]; congr 1; omega
          have hb1 : e.base.1.1 = e.cellB.1.1 := by simp only [DualEdge.cellB, hv, ↓reduceIte]
          filter_upwards [ht1, ht2, hs1, hs2] with ω a1 a2 b1 b2
          have hT3 : T3 ω = gffTranslate ((N : ℝ)⁻¹, 0) (gffSwap ω) := rfl
          exact ⟨by rw [hT3]; exact (a1.trans b1).trans (congrArg (fun j => cellAvgRep N hN dwRescaleMass dwRescaleMass_pos e.base.1.1 j ω) hi1),
                 by rw [hT3]; exact (a2.trans b2).trans (by dsimp only [φbar]; rw [hi2, ← hb1])⟩
        exact ((Filter.eventually_all_finset Γo).mpr hpt).mono fun ω hω hΓ d hd => by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨ha, hb⟩ := hω e he
          have h1 := hΓ e he
          rw [cellAvgRep_congr_N (by omega) hN hN_4.symm, cellAvgRep_congr_N (by omega) hN hN_4.symm]
          change cellAvgRep N hN _ _ _ _ (T3 ω) * cellAvgRep N hN _ _ _ _ (T3 ω) ≤ 0
          rw [ha, hb]; exact h1
    obtain ⟨D, hD_card, hD_le⟩ := hD_bd
    refine hsub_ev.trans (hD_le.trans ?_)
    have hpow : (3 * Real.sqrt C_pc * Real.exp (-(1 / 32 : ℝ) * σ ^ 2)) ^ D.card ≤
        (Real.exp (-(1 / 50 : ℝ) * σ ^ 2)) ^ D.card :=
      pow_le_pow_left₀ (by positivity) h3q_le D.card
    refine hpow.trans ?_
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    have h4D : (Γ.card : ℝ) ≤ 4 * (D.card : ℝ) := by rw [hD_card]; exact_mod_cast ho
    nlinarith [sq_nonneg σ]
  have hopp : ∀ p q : Fin N × Fin N,
      μ.real {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0} ≤ 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) :=
    peierls_opp_sign_of_contour_bound hN_ge8 (by omega) μ φbar h128_le hq_half hcontour
  have hsmall : ∀ p : Fin N × Fin N,
      μ.real {ω | |φbar p ω| ≤ σ / 2} ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2) :=
    peierls_small_cell_bound hh₁ hN hN_4 hm hlam hσ_2 ha_lo ha_hi hb_lo hb_hi hZ' h3q_le μ
      (hμ_eq.trans (dwMeasure_congr_N hN_4 hNm0 (torusMass_pos (by omega) dwRescaleMass_pos)
        (by rwa [← hlamT_eq]) (by positivity) (by rw [hN_4]) (by rw [hN_4]) (by rw [hN_4])))
  exact ⟨hcontour, hopp, hsmall⟩

end

end SymmetryPhysics.QFT2D.Phi42D
