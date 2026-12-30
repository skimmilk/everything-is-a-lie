/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldAlgebra
import SymmetryPhysics.YangMills2D.LargeN.BianeMasterField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lévy's Master Field Functional on Words in Independent Face Variables

Constructs Lévy's deterministic large-`N` master field `levyMasterField w t` on free-group words
`w : FaceWord r` in `r` independent face-holonomy heat-kernel variables of areas `t : Fin r → ℝ`
via strictly length-decreasing Duhamel / Makeenko–Migdal area recursion. (For arbitrary finite
connected combinatorial planar maps `(D, α, σ)` with `V - E + F = 2`, constructing the spanning
tree, dual spanning tree, and triangular face-edge data and reducing edge-variable Yang–Mills to
independent face variables are proved in `PlanarMapTriangulation/PlanarMapTriangulationMaster.lean`
and `PlanarGraphReduction/PlanarGraphReductionMaster.lean`; arbitrary continuous or piecewise-`C¹`
curves in `ℝ²` remain open.)

1. **Recursive Duhamel Construction (`levyMasterRay`, `levyMasterField`, `levyMultiWord`):**
   defines `levyMasterRay w t s` by strong induction on `w.length`, proves exact ray scaling
   `levyMasterField w (s • t) = levyMasterRay w t s`, initial condition `levyMasterField w 0 = 1`,
   exact single-word and multi-word radial ODEs (`hasDerivAt_levyMasterRay`,
   `hasDerivAt_levyMultiWord_ray`), and explicit uniform compact-box bounds (`abs_levyMasterRay_le`).
2. **Exact Closed-Form Benchmarks & Biane Wound-Loop Match:**
   proves the single-face area law (`levyMasterField_single`), exact no-repeat exponential law
   (`levyMasterField_no_repeat`, covering adjacent two-face and disjoint figure-8 loops), and exact
   all-`k` agreement with Biane's wound-loop moments (`levyMasterField_replicate_eq_bianeMoment`).
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped BigOperators
open MeasureTheory
open SymmetryPhysics.YangMills2D.BianeMasterField

noncomputable section

/-! ### 1. Recursive Duhamel Construction of Lévy's Master Field -/

/-- Lévy's master field evaluated along the area ray `s • t` (`s : ℝ`), defined by strong
induction on word length `w.length` via the exact planar Makeenko–Migdal Duhamel integral. -/
def levyMasterRay {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (s : ℝ) : ℝ :=
  if hw : w = [] then 1
  else
    let lam := wordArea w t / 2
    Real.exp (-lam * s) * (1 + ∫ u in (0 : ℝ)..s, Real.exp (lam * u) *
      ∑ p : Fin w.length, ∑ q : Fin w.length,
        if h : p < q ∧ (w[p]).1 = (w[q]).1 then
          t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
            levyMasterRay (splitWordLeft w p q) t u *
            levyMasterRay (splitWordRight w p q) t u
        else 0)
termination_by w.length
decreasing_by
  · exact splitWordLeft_length_lt w h.1
  · exact splitWordRight_length_lt w h.1

/-- Lévy's deterministic planar master field functional `Φ(w; t)` for an arbitrary face word `w`
and face areas `t : Fin r → ℝ`. -/
def levyMasterField {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) : ℝ :=
  levyMasterRay w t 1

/-- Factorized multi-word master field `∏_{w ∈ W.words} Φ(w; t)` on `WordConfig r D`. -/
def levyMultiWord {r D : ℕ} (W : WordConfig r D) (t : Fin r → ℝ) : ℂ :=
  (W.words.map fun w => (levyMasterField w t : ℂ)).prod

/-- Planar splitting forcing term along the ray `s • t` for a word `w`. -/
def levyForcing {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (u : ℝ) : ℝ :=
  ∑ p : Fin w.length, ∑ q : Fin w.length,
    if h : p < q ∧ (w[p]).1 = (w[q]).1 then
      t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
        levyMasterRay (splitWordLeft w p q) t u *
        levyMasterRay (splitWordRight w p q) t u
    else 0

@[simp] lemma levyMasterRay_nil {r : ℕ} (t : Fin r → ℝ) (s : ℝ) :
    levyMasterRay ([] : FaceWord r) t s = 1 := by
  rw [levyMasterRay]; simp

@[simp] lemma levyMasterField_nil {r : ℕ} (t : Fin r → ℝ) :
    levyMasterField ([] : FaceWord r) t = 1 :=
  levyMasterRay_nil t 1

lemma levyMasterRay_eq_of_ne_nil {r : ℕ} {w : FaceWord r} (hw : w ≠ []) (t : Fin r → ℝ) (s : ℝ) :
    levyMasterRay w t s =
      Real.exp (-(wordArea w t / 2) * s) *
        (1 + ∫ u in (0 : ℝ)..s, Real.exp ((wordArea w t / 2) * u) * levyForcing w t u) := by
  conv_lhs => rw [levyMasterRay]
  rw [dif_neg hw]; rfl

@[simp] lemma levyMasterRay_zero {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) :
    levyMasterRay w t 0 = 1 := by
  by_cases hw : w = []
  · subst hw; exact levyMasterRay_nil t 0
  · rw [levyMasterRay_eq_of_ne_nil hw]; simp

/-! ### 2. Continuity, Exact Radial ODE, Ray Scaling, and Uniform Compact-Box Bounds -/

private lemma levyMasterRay_deriv_and_cont {r : ℕ} :
    ∀ (n : ℕ) (w : FaceWord r), w.length ≤ n → ∀ (t : Fin r → ℝ),
      Continuous (levyMasterRay w t) ∧
      ∀ s : ℝ, HasDerivAt (levyMasterRay w t) (-(wordArea w t / 2) * levyMasterRay w t s + levyForcing w t s) s
  | 0, w, hw, t => by
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    subst hnil
    have hfn : levyMasterRay ([] : FaceWord r) t = fun _ => 1 := funext (levyMasterRay_nil t)
    rw [hfn]
    exact ⟨continuous_const, fun s => by simpa [levyForcing, wordArea] using hasDerivAt_const s (1 : ℝ)⟩
  | n + 1, w, hw, t => by
    by_cases hnil : w = []
    · subst hnil
      have hfn : levyMasterRay ([] : FaceWord r) t = fun _ => 1 := funext (levyMasterRay_nil t)
      rw [hfn]
      exact ⟨continuous_const, fun s => by simpa [levyForcing, wordArea] using hasDerivAt_const s (1 : ℝ)⟩
    · have hfc : Continuous (levyForcing w t) := by
        unfold levyForcing
        refine continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => ?_
        by_cases h : p < q ∧ (w[p]).1 = (w[q]).1
        · simp only [dif_pos h]
          have hL := (levyMasterRay_deriv_and_cont n (splitWordLeft w p q)
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordLeft_length_lt w h.1) hw)) t).1
          have hR := (levyMasterRay_deriv_and_cont n (splitWordRight w p q)
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordRight_length_lt w h.1) hw)) t).1
          exact (continuous_const.mul hL).mul hR
        · simp only [dif_neg h]; exact continuous_const
      set lam := wordArea w t / 2
      have hig_cont : Continuous fun u : ℝ => Real.exp (lam * u) * levyForcing w t u :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hfc
      have hd (s : ℝ) : HasDerivAt (levyMasterRay w t) (-lam * levyMasterRay w t s + levyForcing w t s) s := by
        have he1 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x)) (Real.exp (-lam * s) * (-lam)) s := by
          have hlin : HasDerivAt (fun x : ℝ => -lam * x) (-lam) s := by
            simpa using (hasDerivAt_id s).const_mul (-lam)
          exact hlin.exp
        have hint : HasDerivAt (fun x : ℝ => 1 + ∫ u in (0 : ℝ)..x, Real.exp (lam * u) * levyForcing w t u)
            (Real.exp (lam * s) * levyForcing w t s) s := by
          simpa using (intervalIntegral.integral_hasDerivAt_right
            (hig_cont.intervalIntegrable 0 s) (hig_cont.stronglyMeasurableAtFilter volume (nhds s))
            hig_cont.continuousAt).const_add 1
        have hmul := (he1.fun_mul hint).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x => levyMasterRay_eq_of_ne_nil hnil t x)
        refine hmul.congr_deriv ?_
        rw [levyMasterRay_eq_of_ne_nil hnil t s]
        have hexp : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
          rw [← Real.exp_add, show -lam * s + lam * s = 0 by ring, Real.exp_zero]
        linear_combination (levyForcing w t s) * hexp
      exact ⟨continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt, hd⟩

/-- Continuity of `s ↦ levyMasterRay w t s`. -/
theorem continuous_levyMasterRay {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) :
    Continuous (levyMasterRay w t) :=
  (levyMasterRay_deriv_and_cont w.length w le_rfl t).1

/-- Exact radial ODE for a single word `w : FaceWord r`. -/
theorem hasDerivAt_levyMasterRay {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (s : ℝ) :
    HasDerivAt (levyMasterRay w t)
      (-(wordArea w t / 2) * levyMasterRay w t s + levyForcing w t s) s :=
  (levyMasterRay_deriv_and_cont w.length w le_rfl t).2 s

private lemma levyMasterRay_smul_aux {r : ℕ} :
    ∀ (n : ℕ) (w : FaceWord r), w.length ≤ n → ∀ (t : Fin r → ℝ) (a s : ℝ),
      levyMasterRay w (a • t) s = levyMasterRay w t (a * s)
  | 0, w, hw, t, a, s => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    simp
  | n + 1, w, hw, t, a, s => by
    by_cases hnil : w = []
    · subst hnil; simp
    · rw [levyMasterRay_eq_of_ne_nil hnil (a • t) s, levyMasterRay_eq_of_ne_nil hnil t (a * s)]
      have harea : wordArea w (a • t) / 2 = a * (wordArea w t / 2) := by rw [wordArea_smul]; ring
      have hforc (u : ℝ) : levyForcing w (a • t) u = a * levyForcing w t (a * u) := by
        unfold levyForcing; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with h
        · have hL := levyMasterRay_smul_aux n (splitWordLeft w p q)
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordLeft_length_lt w h.1) hw)) t a u
          have hR := levyMasterRay_smul_aux n (splitWordRight w p q)
            (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordRight_length_lt w h.1) hw)) t a u
          simp only [Pi.smul_apply, smul_eq_mul, hL, hR]; ring
        · simp
      rw [harea]
      have hmul_exp : -(a * (wordArea w t / 2)) * s = -(wordArea w t / 2) * (a * s) := by ring
      rw [hmul_exp]; congr 1; congr 1
      have hrew : (fun u : ℝ => Real.exp (a * (wordArea w t / 2) * u) * levyForcing w (a • t) u) =
          fun u => a * (Real.exp ((wordArea w t / 2) * (a * u)) * levyForcing w t (a * u)) := funext fun u => by
        rw [hforc u, show a * (wordArea w t / 2) * u = (wordArea w t / 2) * (a * u) by ring]; ring
      rw [hrew, intervalIntegral.integral_const_mul]
      by_cases ha : a = 0
      · subst ha; simp
      · have hcomp := intervalIntegral.integral_comp_mul_left
          (fun v : ℝ => Real.exp ((wordArea w t / 2) * v) * levyForcing w t v) ha (a := 0) (b := s)
        simp only [mul_zero, smul_eq_mul] at hcomp
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

/-- Exact ray scaling: `levyMasterRay w (a • t) s = levyMasterRay w t (a * s)`. -/
theorem levyMasterRay_smul {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (a s : ℝ) :
    levyMasterRay w (a • t) s = levyMasterRay w t (a * s) :=
  levyMasterRay_smul_aux w.length w le_rfl t a s

/-- Ray identification: `levyMasterField w (s • t) = levyMasterRay w t s`. -/
theorem levyMasterField_smul {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) (s : ℝ) :
    levyMasterField w (s • t) = levyMasterRay w t s := by
  unfold levyMasterField; rw [levyMasterRay_smul, mul_one]

@[simp] theorem levyMasterField_zero {r : ℕ} (w : FaceWord r) :
    levyMasterField w (0 : Fin r → ℝ) = 1 := by
  have h := levyMasterField_smul w (0 : Fin r → ℝ) 0
  simp only [zero_smul, levyMasterRay_zero] at h; exact h

@[simp] theorem levyMultiWord_zero {r D : ℕ} (W : WordConfig r D) :
    levyMultiWord W (0 : Fin r → ℝ) = 1 := by
  unfold levyMultiWord
  have h1 : ∀ ws : List (FaceWord r), (ws.map fun w => (levyMasterField w (0 : Fin r → ℝ) : ℂ)).prod = 1 := fun ws => by
    induction ws with
    | nil => simp
    | cons w ws ih => rw [List.map_cons, List.prod_cons, levyMasterField_zero, Complex.ofReal_one, one_mul, ih]
  exact h1 W.words

/-- **Exact Multi-Word Radial ODE for Lévy's Master Field:**
for every `W : WordConfig r D`, `t : Fin r → ℝ`, and `s : ℝ`,
`d/ds levyMultiWord W (s • t) = ∑ c : Fin r, t c * planarSplitGen c (levyMultiWord · (s • t)) W`. -/
theorem hasDerivAt_levyMultiWord_ray {r D : ℕ} (W : WordConfig r D) (t : Fin r → ℝ) (s : ℝ) :
    HasDerivAt (fun x => levyMultiWord W (x • t))
      (∑ c : Fin r, (t c : ℂ) * planarSplitGen c (fun W' => levyMultiWord W' (s • t)) W) s := by
  have hd_w (w : FaceWord r) : HasDerivAt (fun x => (levyMasterField w (x • t) : ℂ))
      ((-(wordArea w t / 2) * levyMasterField w (s • t) + levyForcing w t s : ℝ) : ℂ) s := by
    have h0 := (hasDerivAt_levyMasterRay w t s).ofReal_comp
    have heq : (fun x => (levyMasterRay w t x : ℂ)) = fun x => (levyMasterField w (x • t) : ℂ) :=
      funext fun x => congrArg Complex.ofReal (levyMasterField_smul w t x).symm
    rw [heq, ← levyMasterField_smul w t s] at h0; exact h0
  have hprod := hasDerivAt_list_map_prod W.words
    (fun w x => (levyMasterField w (x • t) : ℂ))
    (fun w x => ((-(wordArea w t / 2) * levyMasterField w (x • t) + levyForcing w t x : ℝ) : ℂ))
    (fun w _ => hd_w w)
  refine hprod.congr_deriv ?_
  unfold planarSplitGen
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  set w := W.words[idx]
  set rest : ℂ := ((W.words.eraseIdx idx.1).map fun u => (levyMasterField u (s • t) : ℂ)).prod
  have hW : (levyMasterField w (s • t) : ℂ) * rest = levyMultiWord W (s • t) :=
    list_prod_eraseIdx_mul W.words idx (fun u => (levyMasterField u (s • t) : ℂ))
  simp_rw [mul_add, Finset.sum_add_distrib]
  push_cast [add_mul]
  congr 1
  · rw [wordArea_eq_sum_count]; push_cast
    rw [mul_assoc _ (levyMasterField w (s • t) : ℂ) rest, hW, neg_mul, Finset.sum_div,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  · unfold levyForcing; push_cast
    simp_rw [Finset.mul_sum]; rw [Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p < q
    · by_cases hface : (w[p]).1 = (w[q]).1
      · rw [dif_pos ⟨hpq, hface⟩]
        rw [Finset.sum_eq_single (w[p]).1]
        · rw [dif_pos ⟨hpq, rfl, hface.symm⟩]
          have hsp : levyMultiWord (splitConfig W idx p q hpq) (s • t) =
              (levyMasterField (splitWordLeft w p q) (s • t) : ℂ) *
              (levyMasterField (splitWordRight w p q) (s • t) : ℂ) * rest := by
            unfold levyMultiWord splitConfig
            rw [list_prod_consNonempty (by simp [levyMasterField_nil]), list_prod_consNonempty (by simp [levyMasterField_nil])]; ring
          rw [hsp, ← levyMasterField_smul, ← levyMasterField_smul]; push_cast; ring
        · intro c _ hne; rw [dif_neg (fun h => hne h.2.1.symm), mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dif_neg (by tauto), Complex.ofReal_zero, zero_mul]
        symm; refine Finset.sum_eq_zero fun c _ => ?_
        rw [dif_neg (fun h => hface (h.2.1.trans h.2.2.symm)), mul_zero]
    · rw [dif_neg (by tauto), Complex.ofReal_zero, zero_mul]
      symm; refine Finset.sum_eq_zero fun c _ => ?_
      rw [dif_neg (fun h => hpq h.1), mul_zero]

/-- Explicit recursive upper bound for `|levyMasterRay w t s|` on `[0, B]^r × [0, 1]`. -/
def levyBound : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, B => levyBound n B + ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2

lemma one_le_levyBound (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : 1 ≤ levyBound n B := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hnn : 0 ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by positivity
    unfold levyBound; linarith

lemma levyBound_mono {m n : ℕ} (hmn : m ≤ n) {B : ℝ} (hB : 0 ≤ B) :
    levyBound m B ≤ levyBound n B := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hnn : 0 ≤ ((k + 1 : ℝ) ^ 2) * B * (levyBound k B) ^ 2 := by positivity
    have hstep : levyBound k B ≤ levyBound (k + 1) B := by simp only [levyBound]; linarith
    exact ih.trans hstep

/-- Uniform bound on `|levyMasterRay w t s|` over the compact box `0 ≤ t c ≤ B`, `0 ≤ s ≤ 1`. -/
theorem abs_levyMasterRay_le {r : ℕ} :
    ∀ (n : ℕ) (w : FaceWord r), w.length ≤ n → ∀ {t : Fin r → ℝ} {B : ℝ},
      0 ≤ B → (∀ c, 0 ≤ t c ∧ t c ≤ B) → ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        |levyMasterRay w t s| ≤ levyBound n B
  | 0, w, hw, _, _, _, _, _, _, _ => by
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
    simp [levyBound]
  | n + 1, w, hw, t, B, hB, ht, s, hs0, hs1 => by
    by_cases hnil : w = []
    · subst hnil; rw [levyMasterRay_nil, abs_one]; exact one_le_levyBound (n + 1) hB
    · rw [levyMasterRay_eq_of_ne_nil hnil]
      set lam := wordArea w t / 2
      have hlam_nn : 0 ≤ lam := by
        dsimp only [lam]; rw [wordArea_eq_sum_count]
        exact div_nonneg (Finset.sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (ht c).1) two_pos.le
      have hforc_le (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
          |levyForcing w t u| ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by
        unfold levyForcing
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm (p : Fin w.length) (q : Fin w.length) :
            |if h : p < q ∧ (w[p]).1 = (w[q]).1 then
              t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
                levyMasterRay (splitWordLeft w p q) t u * levyMasterRay (splitWordRight w p q) t u
            else 0| ≤ B * (levyBound n B) ^ 2 := by
          by_cases h : p < q ∧ (w[p]).1 = (w[q]).1
          · rw [dif_pos h, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ht _).1, abs_splitSign, mul_one]
            have hL := abs_levyMasterRay_le n (splitWordLeft w p q)
              (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordLeft_length_lt w h.1) hw)) hB ht hu0 hu1
            have hR := abs_levyMasterRay_le n (splitWordRight w p q)
              (Nat.lt_succ_iff.mp (lt_of_lt_of_le (splitWordRight_length_lt w h.1) hw)) hB ht hu0 hu1
            have hMnn : 0 ≤ levyBound n B := le_trans zero_le_one (one_le_levyBound n hB)
            calc t (w[p]).1 * |levyMasterRay (splitWordLeft w p q) t u| * |levyMasterRay (splitWordRight w p q) t u|
                ≤ B * levyBound n B * levyBound n B :=
                  mul_le_mul (mul_le_mul (ht _).2 hL (abs_nonneg _) hB) hR (abs_nonneg _) (mul_nonneg hB hMnn)
              _ = B * (levyBound n B) ^ 2 := by ring
          · rw [dif_neg h, abs_zero]; exact mul_nonneg hB (sq_nonneg _)
        calc ∑ p : Fin w.length, |∑ q : Fin w.length, _|
            ≤ ∑ p : Fin w.length, ∑ q : Fin w.length, (B * (levyBound n B) ^ 2) :=
              Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => hterm p q)
          _ = (w.length : ℝ) ^ 2 * (B * (levyBound n B) ^ 2) := by simp [sq, mul_assoc]
          _ ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by
              have hlen : (w.length : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hw
              have hsq : (w.length : ℝ) ^ 2 ≤ ((n + 1 : ℝ) ^ 2) := pow_le_pow_left₀ (Nat.cast_nonneg _) hlen 2
              calc (w.length : ℝ) ^ 2 * (B * (levyBound n B) ^ 2)
                  ≤ ((n + 1 : ℝ) ^ 2) * (B * (levyBound n B) ^ 2) :=
                    mul_le_mul_of_nonneg_right hsq (mul_nonneg hB (sq_nonneg _))
                _ = ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by ring
      have hrew : Real.exp (-lam * s) * (1 + ∫ u in (0 : ℝ)..s, Real.exp (lam * u) * levyForcing w t u) =
          Real.exp (-lam * s) + ∫ u in (0 : ℝ)..s, Real.exp (-lam * (s - u)) * levyForcing w t u := by
        rw [mul_add, mul_one, ← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hrew]
      have h1 : |Real.exp (-lam * s)| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : |∫ u in (0 : ℝ)..s, Real.exp (-lam * (s - u)) * levyForcing w t u| ≤
          ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 * s := by
        have hbnd : ∀ u ∈ Set.uIoc (0 : ℝ) s,
            ‖Real.exp (-lam * (s - u)) * levyForcing w t u‖ ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by
          intro u hu
          rw [Set.uIoc_of_le hs0] at hu
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp : Real.exp (-lam * (s - u)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hu.2])
          exact (mul_le_mul hexp (hforc_le u hu.1.le (hu.2.trans hs1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbnd
      have h3 : ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 * s ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by
        have hnn : 0 ≤ ((n + 1 : ℝ) ^ 2) * B * (levyBound n B) ^ 2 := by positivity
        nlinarith
      have h4 : 1 ≤ levyBound n B := one_le_levyBound n hB
      exact (abs_add_le _ _).trans (by unfold levyBound; linarith)

/-! ### 3. Exact Closed-Form Benchmarks and All-`k` Agreement with Biane's Wound Loops -/

/-- Exact exponential law for any face word visiting each face at most once (including single-face
loops, adjacent two-face loops, and disjoint figure-8 loops). -/
theorem levyMasterField_no_repeat {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ)
    (hno : ∀ p q : Fin w.length, p < q → (w[p]).1 ≠ (w[q]).1) :
    levyMasterField w t = Real.exp (-wordArea w t / 2) := by
  unfold levyMasterField
  by_cases hw : w = []
  · subst hw; simp
  · rw [levyMasterRay_eq_of_ne_nil hw]
    have hforc : ∀ u : ℝ, levyForcing w t u = 0 := fun u => by
      unfold levyForcing
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [dif_neg (fun h => hno p q h.1 h.2)]
    simp_rw [hforc, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
    congr 1; ring

/-- Exact single-face area law `Φ([(c, dir)]; t) = exp(-t c / 2)`. -/
theorem levyMasterField_single {r : ℕ} (c : Fin r) (dir : Bool) (t : Fin r → ℝ) :
    levyMasterField [(c, dir)] t = Real.exp (-t c / 2) := by
  rw [levyMasterField_no_repeat _ _ (fun p q hpq => by
    have hp : p.1 < 1 := p.2; have hq : q.1 < 1 := q.2; have : p.1 < q.1 := hpq; omega)]
  simp [wordArea]

private lemma linear_ode_unique {f g : ℝ → ℝ} {lam : ℝ} {F : ℝ → ℝ}
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hf : ∀ s, HasDerivAt f (-lam * f s + F s) s)
    (hg : ∀ s, HasDerivAt g (-lam * g s + F s) s) (s : ℝ) : f s = g s := by
  let h : ℝ → ℝ := fun x => Real.exp (lam * x) * (f x - g x)
  have hd (x : ℝ) : HasDerivAt h 0 x := by
    have hlin : HasDerivAt (fun y : ℝ => lam * y) lam x := by simpa using (hasDerivAt_id x).const_mul lam
    have he : HasDerivAt (fun y : ℝ => Real.exp (lam * y)) (Real.exp (lam * x) * lam) x := hlin.exp
    refine (he.fun_mul ((hf x).fun_sub (hg x))).congr_deriv ?_; ring
  have hconst : h s = h 0 := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) s 0
  dsimp only [h] at hconst; rw [hf0, hg0, sub_self, mul_zero] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne')

private lemma sum_upper_tri_diff_raw (n : ℕ) (f : ℕ → ℝ) :
    ∑ p : Fin n, ∑ q : Fin n, (if p.1 < q.1 then f (q.1 - p.1) else 0) =
      ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * f d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ q : Fin (n + 1), (if (Fin.last n).1 < q.1 then f (q.1 - (Fin.last n).1) else 0) = 0 :=
      Finset.sum_eq_zero fun q _ => if_neg (by have := q.2; simp; omega)
    rw [hlast, add_zero]
    simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [Finset.sum_add_distrib, ih]
    have hcol : ∑ p : Fin n, (if p.1 < n then f (n - p.1) else 0) = ∑ d ∈ Finset.Ico 1 (n + 1), f d := by
      refine Finset.sum_bij (fun p _ => n - p.1)
        (fun p _ => Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun p₁ _ p₂ _ h => Fin.ext (by have := p₁.2; have := p₂.2; omega))
        (fun d hd => ⟨⟨n - d, by have := Finset.mem_Ico.mp hd; omega⟩, Finset.mem_univ _,
          by dsimp only; have := Finset.mem_Ico.mp hd; omega⟩)
        (fun p _ => by rw [if_pos p.2])
    rw [hcol]
    cases n with
    | zero => simp
    | succ k =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1)]
      rw [← add_assoc, ← Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdlt : d < k + 1 := (Finset.mem_Ico.mp hd).2
        have hsub : k + 1 + 1 - d = (k + 1 - d) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]; ring
      · simp

private lemma sum_upper_tri_diff (n : ℕ) (f : ℕ → ℝ) (hsym : ∀ d ∈ Finset.Ico 1 n, f (n - d) = f d) :
    ∑ p : Fin n, ∑ q : Fin n, (if p.1 < q.1 then f (q.1 - p.1) else 0) =
      ((n : ℝ) / 2) * ∑ d ∈ Finset.Ico 1 n, f d := by
  rw [sum_upper_tri_diff_raw]
  have hrev : ∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * f d = ∑ d ∈ Finset.Ico 1 n, (d : ℝ) * f d :=
    Finset.sum_bij (fun d _ => n - d)
      (fun d hd => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hd; omega, by have := Finset.mem_Ico.mp hd; omega⟩)
      (fun d₁ hd₁ d₂ hd₂ h => by have := Finset.mem_Ico.mp hd₁; have := Finset.mem_Ico.mp hd₂; omega)
      (fun d hd => ⟨n - d, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hd; omega, by have := Finset.mem_Ico.mp hd; omega⟩,
        by have := Finset.mem_Ico.mp hd; omega⟩)
      (fun d hd => by rw [hsym d hd])
  have hadd : (∑ d ∈ Finset.Ico 1 n, ((n - d : ℕ) : ℝ) * f d) + (∑ d ∈ Finset.Ico 1 n, (d : ℝ) * f d) =
      (n : ℝ) * ∑ d ∈ Finset.Ico 1 n, f d := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdle : d ≤ n := (Finset.mem_Ico.mp hd).2.le
    rw [Nat.cast_sub hdle]; ring
  linarith

/-- **Exact All-`k` Match with Biane's Free Unitary Brownian Motion Wound-Loop Moments:**
for every `k : ℕ`, face `c : Fin r`, orientation `dir : Bool`, and face areas `t : Fin r → ℝ`,
`levyMasterField (List.replicate k (c, dir)) t = bianeMoment k (t c)`. -/
theorem levyMasterField_replicate_eq_bianeMoment {r : ℕ} (c : Fin r) (dir : Bool) (t : Fin r → ℝ) :
    ∀ k : ℕ, levyMasterField (List.replicate k (c, dir)) t = bianeMoment k (t c) := by
  have hray : ∀ (n k : ℕ), k ≤ n → ∀ s : ℝ,
      levyMasterRay (List.replicate k (c, dir)) t s = bianeMoment k (s * t c) := by
    intro n; induction n with
    | zero => intro k hk s; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp [bianeMoment_zero]
    | succ n ih =>
      intro k hk s
      cases k with
      | zero => simp [bianeMoment_zero]
      | succ m =>
        set w := List.replicate (m + 1) (c, dir)
        have harea : wordArea w t = ((m + 1 : ℕ) : ℝ) * t c := by
          have : ∀ j : ℕ, wordArea (List.replicate j (c, dir)) t = (j : ℝ) * t c := fun j => by
            induction j with | zero => simp | succ j ihj => rw [List.replicate_succ, wordArea_cons, ihj]; push_cast; ring
          exact this (m + 1)
        have hforc (u : ℝ) : levyForcing w t u =
            -(((m + 1 : ℕ) : ℝ) * t c / 2) * ∑ j ∈ Finset.Ico 1 (m + 1),
              bianeMoment j (u * t c) * bianeMoment (m + 1 - j) (u * t c) := by
          have hlen : w.length = m + 1 := List.length_replicate
          have hget (p : Fin w.length) : w[p] = (c, dir) := by simp [w]
          have hsplitL (p q : Fin w.length) (hpq : p < q) :
              splitWordLeft w p q = List.replicate (q.1 - p.1) (c, dir) := by
            have hqlt : q.1 < m + 1 := hlen ▸ q.2
            unfold splitWordLeft; simp only [hget, ↓reduceIte, w, List.drop_replicate, List.take_replicate]
            have hmin : min (q.1 - p.1 - 1) (m + 1 - (p.1 + 1)) = q.1 - p.1 - 1 := Nat.min_eq_left (by omega)
            rw [hmin, ← List.replicate_succ, show q.1 - p.1 - 1 + 1 = q.1 - p.1 by have : p.1 < q.1 := hpq; omega]
          have hsplitR (p q : Fin w.length) (hpq : p < q) :
              splitWordRight w p q = List.replicate (m + 1 - (q.1 - p.1)) (c, dir) := by
            have hplt : p.1 < m + 1 := hlen ▸ p.2
            have hqlt : q.1 < m + 1 := hlen ▸ q.2
            unfold splitWordRight; simp only [hget, ↓reduceIte, w, List.drop_replicate, List.take_replicate,
              ← List.replicate_add, ← List.replicate_succ]
            have hmin : min p.1 (m + 1) = p.1 := Nat.min_eq_left (by omega)
            rw [hmin]; congr 1; have : p.1 < q.1 := hpq; omega
          unfold levyForcing
          have hrew : ∑ p : Fin w.length, ∑ q : Fin w.length,
                (if h : p < q ∧ (w[p]).1 = (w[q]).1 then
                  t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
                    levyMasterRay (splitWordLeft w p q) t u * levyMasterRay (splitWordRight w p q) t u
                else 0) =
              -t c * ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
                if p.1 < q.1 then
                  bianeMoment (q.1 - p.1) (u * t c) * bianeMoment (m + 1 - (q.1 - p.1)) (u * t c)
                else 0 := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (finCongr hlen) _ _ fun p => ?_
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (finCongr hlen) _ _ fun q => ?_
            by_cases hpq : p < q
            · have hpq' : (finCongr hlen p).1 < (finCongr hlen q).1 := hpq
              have hqlt : q.1 < m + 1 := hlen ▸ q.2
              rw [dif_pos ⟨hpq, by simp [hget]⟩, if_pos hpq', hsplitL p q hpq, hsplitR p q hpq]
              have hq1 : q.1 - p.1 ≤ n := by omega
              have hq2 : m + 1 - (q.1 - p.1) ≤ n := by have : p.1 < q.1 := hpq; omega
              rw [ih _ hq1 u, ih _ hq2 u, hget p, hget q]
              have hpv : (finCongr hlen p).1 = p.1 := rfl
              have hqv : (finCongr hlen q).1 = q.1 := rfl
              rw [hpv, hqv]
              simp only [splitSign, ↓reduceIte, Int.cast_neg, Int.cast_one]; ring
            · have hpq' : ¬(finCongr hlen p).1 < (finCongr hlen q).1 := hpq
              rw [dif_neg (fun h => hpq h.1), if_neg hpq', mul_zero]
          rw [hrew, sum_upper_tri_diff (m + 1) (fun d => bianeMoment d (u * t c) * bianeMoment (m + 1 - d) (u * t c))
            (fun d hd => by
              have h1 := (Finset.mem_Ico.mp hd).1; have h2 := (Finset.mem_Ico.mp hd).2
              rw [Nat.sub_sub_self h2.le, mul_comm])]
          ring
        have hode_w : ∀ x, HasDerivAt (levyMasterRay w t)
            (-(((m + 1 : ℕ) : ℝ) * t c / 2) * levyMasterRay w t x +
              -(((m + 1 : ℕ) : ℝ) * t c / 2) * ∑ j ∈ Finset.Ico 1 (m + 1),
                bianeMoment j (x * t c) * bianeMoment (m + 1 - j) (x * t c)) x := fun x => by
          have hd := hasDerivAt_levyMasterRay w t x
          rwa [harea, hforc x] at hd
        have hode_b : ∀ x, HasDerivAt (fun y => bianeMoment (m + 1) (y * t c))
            (-(((m + 1 : ℕ) : ℝ) * t c / 2) * bianeMoment (m + 1) (x * t c) +
              -(((m + 1 : ℕ) : ℝ) * t c / 2) * ∑ j ∈ Finset.Ico 1 (m + 1),
                bianeMoment j (x * t c) * bianeMoment (m + 1 - j) (x * t c)) x := fun x => by
          have hlin : HasDerivAt (fun y : ℝ => y * t c) (t c) x := by simpa using (hasDerivAt_id x).mul_const (t c)
          have hbm := (hasDerivAt_bianeMoment (k := m + 1) (Nat.succ_pos m) (x * t c)).comp x hlin
          refine hbm.congr_deriv ?_; ring
        exact linear_ode_unique (levyMasterRay_zero w t) (by rw [zero_mul, bianeMoment_at_zero]) hode_w hode_b s
  intro k; rw [levyMasterField, hray k k le_rfl 1, one_mul]

end
end SymmetryPhysics.YangMills2D.LevyMasterField
