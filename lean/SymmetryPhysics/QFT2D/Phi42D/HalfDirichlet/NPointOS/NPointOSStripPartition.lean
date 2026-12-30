/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.NPointOSNonGaussBridge

/-!
# Connected 4-Point Schwinger Functional and Smooth Time-Strip Partition of Unity

Helper definitions and structural lemmas for lifting Euclidean connected 4-point negativity
(`u₄ < 0`) to Minkowski connected 4-point non-Gaussianity (`W₄^c ≠ 0`):

1. `euclidU4`: the connected 4-point Euclidean Schwinger functional, with full multilinearity
   over `testFnSum`, permutation symmetry, and vanishing on 4-tuples with pairwise time-index
   gap `≥ 5` whenever `phi4R2HDWightman4Conn` vanishes identically.
2. `stripPartition`: smooth Gevrey partition of unity on `[-rad, rad]²` decomposing any
   compactly supported nonnegative test function `h` into `M + 1` thin horizontal strips of
   width `O(rad / M)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointOSStripPartition

variable {m : ℝ} (hm : 0 < m)

/-! ### 1. Connected 4-Point Schwinger Functional: Multilinearity, Symmetry, and Gap Vanishing -/

/-- Connected 4-point Euclidean Schwinger functional `u₄(a, b, c, d)` for `phi4R2HDSchwinger`. -/
def euclidU4 {lam : ℝ} (hlam : 0 ≤ lam) (a b c d : TestFnR2) : ℝ :=
  phi4R2HDSchwinger m hm lam hlam 4 ![a, b, c, d] -
    phi4R2HDSchwinger m hm lam hlam 2 ![a, b] * phi4R2HDSchwinger m hm lam hlam 2 ![c, d] -
    phi4R2HDSchwinger m hm lam hlam 2 ![a, c] * phi4R2HDSchwinger m hm lam hlam 2 ![b, d] -
    phi4R2HDSchwinger m hm lam hlam 2 ![a, d] * phi4R2HDSchwinger m hm lam hlam 2 ![b, c]

lemma euclidU4_swap01 {lam : ℝ} (hlam : 0 ≤ lam) (a b c d : TestFnR2) :
    euclidU4 hm hlam a b c d = euclidU4 hm hlam b a c d := by
  unfold euclidU4
  have h4 : phi4R2HDSchwinger m hm lam hlam 4 ![a, b, c, d] = phi4R2HDSchwinger m hm lam hlam 4 ![b, a, c, d] := by
    rw [← phi4R2HDSchwinger_perm hm hlam (Equiv.swap (0 : Fin 4) 1) ![a, b, c, d]]
    congr 1; funext i; fin_cases i <;> rfl
  rw [h4, phi4R2HDSchwinger2_symm hm hlam a b]; ring

lemma euclidU4_swap12 {lam : ℝ} (hlam : 0 ≤ lam) (a b c d : TestFnR2) :
    euclidU4 hm hlam a b c d = euclidU4 hm hlam a c b d := by
  unfold euclidU4
  have h4 : phi4R2HDSchwinger m hm lam hlam 4 ![a, b, c, d] = phi4R2HDSchwinger m hm lam hlam 4 ![a, c, b, d] := by
    rw [← phi4R2HDSchwinger_perm hm hlam (Equiv.swap (1 : Fin 4) 2) ![a, b, c, d]]
    congr 1; funext i; fin_cases i <;> rfl
  rw [h4, phi4R2HDSchwinger2_symm hm hlam b c]; ring

lemma euclidU4_swap23 {lam : ℝ} (hlam : 0 ≤ lam) (a b c d : TestFnR2) :
    euclidU4 hm hlam a b c d = euclidU4 hm hlam a b d c := by
  unfold euclidU4
  have h4 : phi4R2HDSchwinger m hm lam hlam 4 ![a, b, c, d] = phi4R2HDSchwinger m hm lam hlam 4 ![a, b, d, c] := by
    rw [← phi4R2HDSchwinger_perm hm hlam (Equiv.swap (2 : Fin 4) 3) ![a, b, c, d]]
    congr 1; funext i; fin_cases i <;> rfl
  rw [h4, phi4R2HDSchwinger2_symm hm hlam c d]; ring

lemma euclidU4_add1 {lam : ℝ} (hlam : 0 ≤ lam) (a₁ a₂ b c d : TestFnR2) :
    euclidU4 hm hlam (a₁ + a₂) b c d = euclidU4 hm hlam a₁ b c d + euclidU4 hm hlam a₂ b c d := by
  unfold euclidU4
  have ha4 : phi4R2HDSchwinger m hm lam hlam 4 ![a₁ + a₂, b, c, d] =
      phi4R2HDSchwinger m hm lam hlam 4 ![a₁, b, c, d] + phi4R2HDSchwinger m hm lam hlam 4 ![a₂, b, c, d] := by
    have huv : a₁ + a₂ - a₂ = a₁ := by ext x; simp
    have h1 := phi4R2HDSchwinger_update_sub hm hlam ![a₁, b, c, d] 0 (a₁ + a₂) a₂
    have hu4 : ∀ x, Function.update ![a₁, b, c, d] 0 x = ![x, b, c, d] := fun x =>
      funext fun i => by fin_cases i <;> rfl
    rw [huv, hu4, hu4, hu4] at h1; linarith
  rw [ha4, phi4R2HDSchwinger2_add_left hm hlam a₁ a₂ b,
      phi4R2HDSchwinger2_add_left hm hlam a₁ a₂ c,
      phi4R2HDSchwinger2_add_left hm hlam a₁ a₂ d]; ring

lemma euclidU4_zero1 {lam : ℝ} (hlam : 0 ≤ lam) (b c d : TestFnR2) :
    euclidU4 hm hlam 0 b c d = 0 := by
  have h := euclidU4_add1 hm hlam 0 0 b c d
  have h0 : (0 : TestFnR2) + 0 = 0 := by ext x; change (0 : ℝ) + 0 = 0; ring
  rw [h0] at h; linarith

lemma euclidU4_sum1 {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type*} (s : Finset ι)
    (a : ι → TestFnR2) (b c d : TestFnR2) :
    euclidU4 hm hlam (testFnSum s a) b c d = ∑ i ∈ s, euclidU4 hm hlam (a i) b c d := by
  induction s using Finset.induction_on with
  | empty => rw [testFnSum_empty, Finset.sum_empty]; exact euclidU4_zero1 hm hlam b c d
  | @insert x s hx ih => rw [testFnSum_insert hx, Finset.sum_insert hx, euclidU4_add1 hm hlam, ih]

lemma euclidU4_sum_all {lam : ℝ} (hlam : 0 ≤ lam) {ι : Type*} [Fintype ι] (f : ι → TestFnR2) :
    euclidU4 hm hlam (testFnSum Finset.univ f) (testFnSum Finset.univ f)
        (testFnSum Finset.univ f) (testFnSum Finset.univ f) =
      ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, euclidU4 hm hlam (f i₁) (f i₂) (f i₃) (f i₄) := by
  rw [euclidU4_sum1 hm hlam]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [euclidU4_swap01 hm hlam, euclidU4_sum1 hm hlam]
  refine Finset.sum_congr rfl fun i₂ _ => ?_
  rw [euclidU4_swap01 hm hlam, euclidU4_swap12 hm hlam, euclidU4_swap01 hm hlam, euclidU4_sum1 hm hlam]
  refine Finset.sum_congr rfl fun i₃ _ => ?_
  rw [euclidU4_swap01 hm hlam, euclidU4_swap12 hm hlam, euclidU4_swap23 hm hlam,
      euclidU4_swap12 hm hlam, euclidU4_swap01 hm hlam, euclidU4_sum1 hm hlam]
  refine Finset.sum_congr rfl fun i₄ _ => ?_
  rw [euclidU4_swap01 hm hlam, euclidU4_swap12 hm hlam, euclidU4_swap23 hm hlam]

/-- Sort any 4-tuple of indices `i₁, i₂, i₃, i₄ : Fin N` with pairwise gap `≥ 5` using only adjacent
swaps to conclude `euclidU4 = 0` whenever `phi4R2HDWightman4Conn` vanishes identically. -/
lemma euclidU4_eq_zero_of_gap {lam : ℝ} (hlam : 0 ≤ lam)
    (hzero : ∀ f : Fin 4 → TestFnR2, phi4R2HDWightman4Conn hm hlam f = 0)
    {N : ℕ} (g : Fin N → TestFnR2)
    (hord_idx : ∀ a b : Fin N, a.1 + 5 ≤ b.1 →
      ∀ u ∈ tsupport (g a).toFun, ∀ v ∈ tsupport (g b).toFun, u.1 < v.1)
    {i₁ i₂ i₃ i₄ : Fin N}
    (h12 : 5 ≤ Int.natAbs ((i₁.1 : ℤ) - (i₂.1 : ℤ))) (h13 : 5 ≤ Int.natAbs ((i₁.1 : ℤ) - (i₃.1 : ℤ)))
    (h14 : 5 ≤ Int.natAbs ((i₁.1 : ℤ) - (i₄.1 : ℤ))) (h23 : 5 ≤ Int.natAbs ((i₂.1 : ℤ) - (i₃.1 : ℤ)))
    (h24 : 5 ≤ Int.natAbs ((i₂.1 : ℤ) - (i₄.1 : ℤ))) (h34 : 5 ≤ Int.natAbs ((i₃.1 : ℤ) - (i₄.1 : ℤ))) :
    euclidU4 hm hlam (g i₁) (g i₂) (g i₃) (g i₄) = 0 := by
  have hsorted : ∀ a b c d : Fin N, a.1 + 5 ≤ b.1 → b.1 + 5 ≤ c.1 → c.1 + 5 ≤ d.1 →
      euclidU4 hm hlam (g a) (g b) (g c) (g d) = 0 := fun a b c d hab hbc hcd => by
    refine phi4R2HD_u4_eq_zero_of_timeOrdered_of_conn4_zero hm hlam hzero ![g a, g b, g c, g d] ?_
    intro p q hpq u v hu hv
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢
    · exact hord_idx a b hab u hu v hv
    · exact hord_idx a c (by omega) u hu v hv
    · exact hord_idx a d (by omega) u hu v hv
    · exact hord_idx b c hbc u hu v hv
    · exact hord_idx b d (by omega) u hu v hv
    · exact hord_idx c d hcd u hu v hv
  have hstep3 : ∀ a b c d : Fin N,
      5 ≤ Int.natAbs ((a.1 : ℤ) - (b.1 : ℤ)) → 5 ≤ Int.natAbs ((a.1 : ℤ) - (c.1 : ℤ)) →
      5 ≤ Int.natAbs ((a.1 : ℤ) - (d.1 : ℤ)) → 5 ≤ Int.natAbs ((b.1 : ℤ) - (c.1 : ℤ)) →
      5 ≤ Int.natAbs ((b.1 : ℤ) - (d.1 : ℤ)) → 5 ≤ Int.natAbs ((c.1 : ℤ) - (d.1 : ℤ)) →
      a.1 + 5 ≤ b.1 → a.1 + 5 ≤ c.1 → a.1 + 5 ≤ d.1 →
      euclidU4 hm hlam (g a) (g b) (g c) (g d) = 0 := fun a b c d _ _ _ hbc hbd hcd hab hac had => by
    have hsort2 : ∀ p q r : Fin N, a.1 + 5 ≤ p.1 → p.1 + 5 ≤ q.1 → p.1 + 5 ≤ r.1 →
        5 ≤ Int.natAbs ((q.1 : ℤ) - (r.1 : ℤ)) → euclidU4 hm hlam (g a) (g p) (g q) (g r) = 0 :=
      fun p q r hap hpq hpr hqr => by
        rcases le_or_gt q.1 r.1 with hle | hgt
        · exact hsorted a p q r hap hpq (by omega)
        · rw [euclidU4_swap23 hm hlam]; exact hsorted a p r q hap hpr (by omega)
    by_cases h1 : b.1 ≤ c.1 ∧ b.1 ≤ d.1
    · exact hsort2 b c d hab (by omega) (by omega) hcd
    · by_cases h2 : c.1 ≤ b.1 ∧ c.1 ≤ d.1
      · rw [euclidU4_swap12 hm hlam]; exact hsort2 c b d hac (by omega) (by omega) hbd
      · rw [euclidU4_swap23 hm hlam, euclidU4_swap12 hm hlam]
        exact hsort2 d b c had (by omega) (by omega) hbc
  by_cases h1 : i₁.1 ≤ i₂.1 ∧ i₁.1 ≤ i₃.1 ∧ i₁.1 ≤ i₄.1
  · exact hstep3 i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34 (by omega) (by omega) (by omega)
  · by_cases h2 : i₂.1 ≤ i₁.1 ∧ i₂.1 ≤ i₃.1 ∧ i₂.1 ≤ i₄.1
    · rw [euclidU4_swap01 hm hlam]
      exact hstep3 i₂ i₁ i₃ i₄ (by omega) h23 h24 h13 h14 h34 (by omega) (by omega) (by omega)
    · by_cases h3 : i₃.1 ≤ i₁.1 ∧ i₃.1 ≤ i₂.1 ∧ i₃.1 ≤ i₄.1
      · rw [euclidU4_swap12 hm hlam, euclidU4_swap01 hm hlam]
        exact hstep3 i₃ i₁ i₂ i₄ (by omega) (by omega) h34 h12 h14 h24 (by omega) (by omega) (by omega)
      · rw [euclidU4_swap23 hm hlam, euclidU4_swap12 hm hlam, euclidU4_swap01 hm hlam]
        exact hstep3 i₄ i₁ i₂ i₃ (by omega) (by omega) (by omega) h12 h13 h23 (by omega) (by omega) (by omega)

/-! ### 2. Smooth Time-Strip Partition of Unity on `[-rad, rad]²` -/

private lemma gevrey_strip_sum_pos {rad M : ℕ} (hM : 1 ≤ M) {s : ℝ} (hs : |s| ≤ (rad : ℝ) + 2) :
    let δ : ℝ := 2 * ((rad : ℝ) + 2) / (M : ℝ)
    0 < ∑ j : Fin (M + 1), gevreyRaw1D ((s - (-((rad : ℝ) + 2) + (j : ℝ) * δ)) / (3 * δ)) := by
  intro δ
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let idx : ℕ := min M (Nat.floor ((s + ((rad : ℝ) + 2)) / δ))
  let j₀ : Fin (M + 1) := ⟨idx, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  have hfl_nn : 0 ≤ (s + ((rad : ℝ) + 2)) / δ := div_nonneg (by linarith [(abs_le.mp hs).1]) hδ.le
  have hdist : |s - (-((rad : ℝ) + 2) + (j₀ : ℝ) * δ)| ≤ δ := by
    by_cases hcap : Nat.floor ((s + ((rad : ℝ) + 2)) / δ) ≤ M
    · have hidx_eq : idx = Nat.floor ((s + ((rad : ℝ) + 2)) / δ) := min_eq_right hcap
      have hlo : (idx : ℝ) * δ ≤ s + ((rad : ℝ) + 2) := by
        rw [hidx_eq]; exact (le_div_iff₀ hδ).mp (Nat.floor_le hfl_nn)
      have hhi : s + ((rad : ℝ) + 2) < ((idx : ℝ) + 1) * δ := by
        rw [hidx_eq]; exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      dsimp only [j₀]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · push Not at hcap
      have hidx_eq : idx = M := min_eq_left hcap.le
      have hMδ : (M : ℝ) * δ = 2 * ((rad : ℝ) + 2) := by
        dsimp only [δ]; field_simp [show (M : ℝ) ≠ 0 by positivity]
      have hgt : (M : ℝ) * δ ≤ s + ((rad : ℝ) + 2) := by
        have hM_le : (M : ℝ) ≤ (Nat.floor ((s + ((rad : ℝ) + 2)) / δ) : ℝ) := by exact_mod_cast hcap.le
        exact (le_div_iff₀ hδ).mp (hM_le.trans (Nat.floor_le hfl_nn))
      dsimp only [j₀]; rw [hidx_eq, hMδ]; exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).2], by linarith [(abs_le.mp hs).2]⟩
  have hdiv : |(s - (-((rad : ℝ) + 2) + (j₀ : ℝ) * δ)) / (3 * δ)| ≤ 1 / 3 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 3 * δ), div_le_iff₀ (by positivity)]; linarith
  have hsq : ((s - (-((rad : ℝ) + 2) + (j₀ : ℝ) * δ)) / (3 * δ)) ^ 2 ≤ (1 / 3) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiv 2
  have hpos_j₀ : 0 < gevreyRaw1D ((s - (-((rad : ℝ) + 2) + (j₀ : ℝ) * δ)) / (3 * δ)) :=
    expNegInvGlue.pos_of_pos (by nlinarith)
  exact lt_of_lt_of_le hpos_j₀ (Finset.single_le_sum
    (f := fun j : Fin (M + 1) => gevreyRaw1D ((s - (-((rad : ℝ) + 2) + (j : ℝ) * δ)) / (3 * δ)))
    (fun _ _ => gevreyRaw1D_nonneg _) (Finset.mem_univ j₀))

/-- Smooth partition of a test function `h` supported in `[-rad, rad]²` into `M + 1` horizontal
time strips of half-width `2 δ`, where `δ = 2 (rad + 2) / M`. -/
def stripPartition (h : TestFnR2) {rad : ℕ} (M : ℕ) (hM : 1 ≤ M) : Fin (M + 1) → TestFnR2 := fun r =>
  let δ : ℝ := 2 * ((rad : ℝ) + 2) / (M : ℝ)
  let t (j : Fin (M + 1)) : ℝ := -((rad : ℝ) + 2) + (j : ℝ) * δ
  let w (j : Fin (M + 1)) (s : ℝ) : ℝ := gevreyRaw1D ((s - t j) / (3 * δ))
  let W (s : ℝ) : ℝ := (∑ j : Fin (M + 1), w j s) + (1 - (TestFnR2.smoothBumpR2 rad).toFun (s, 0))
  have hW_pos : ∀ s : ℝ, 0 < W s := fun s => by
    have hsum_nn : 0 ≤ ∑ j : Fin (M + 1), w j s := Finset.sum_nonneg fun _ _ => gevreyRaw1D_nonneg _
    have hpad_nn : 0 ≤ 1 - (TestFnR2.smoothBumpR2 rad).toFun (s, 0) :=
      sub_nonneg.mpr (TestFnR2.smoothBumpR2_le_one rad (s, 0))
    by_cases hs : |s| ≤ (rad : ℝ) + 2
    · have hsum_pos := gevrey_strip_sum_pos (rad := rad) hM hs
      dsimp only [W, w, t, δ]; linarith
    · push Not at hs
      have h0 : (TestFnR2.smoothBumpR2 rad).toFun (s, 0) = 0 := by
        refine TestFnR2.smoothBumpR2_supportedIn rad (s, 0) ?_
        by_cases hs0 : 0 ≤ s
        · rw [abs_of_nonneg hs0] at hs; right; left; push_cast; linarith
        · push Not at hs0; rw [abs_of_neg hs0] at hs; left; push_cast; linarith
      dsimp only [W]; rw [h0]; linarith
  have hW_cd : ContDiff ℝ (⊤ : ℕ∞) W :=
    (ContDiff.sum fun j _ => gevreyRaw1D_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).add
      (contDiff_const.sub ((TestFnR2.smoothBumpR2 rad).contDiff.comp (contDiff_id.prodMk contDiff_const)))
  { toFun := fun x => h.toFun x * (w r x.1 / W x.1)
    contDiff := h.contDiff.mul (((gevreyRaw1D_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const _)).div
      (hW_cd.comp contDiff_fst) fun x => (hW_pos x.1).ne'))
    hasCompactSupport := HasCompactSupport.of_support_subset_isCompact h.hasCompactSupport fun x hx =>
      subset_tsupport _ fun h0 => hx (by simp [h0]) }

lemma stripPartition_nonneg {h : TestFnR2} (hh_nn : ∀ x, 0 ≤ h.toFun x) {rad M : ℕ} (hM : 1 ≤ M)
    (r : Fin (M + 1)) (x : ℝ × ℝ) : 0 ≤ (stripPartition h (rad := rad) M hM r).toFun x := by
  dsimp only [stripPartition]
  refine mul_nonneg (hh_nn x) (div_nonneg (gevreyRaw1D_nonneg _) ?_)
  have hsum_nn : 0 ≤ ∑ j : Fin (M + 1), gevreyRaw1D ((x.1 - (-((rad : ℝ) + 2) + (j : ℝ) * (2 * ((rad : ℝ) + 2) / (M : ℝ)))) / (3 * (2 * ((rad : ℝ) + 2) / (M : ℝ)))) :=
    Finset.sum_nonneg fun _ _ => gevreyRaw1D_nonneg _
  have hpad_nn : 0 ≤ 1 - (TestFnR2.smoothBumpR2 rad).toFun (x.1, 0) :=
    sub_nonneg.mpr (TestFnR2.smoothBumpR2_le_one rad (x.1, 0))
  linarith

lemma stripPartition_sum {h : TestFnR2} {rad : ℕ}
    (hsupp : ∀ x, ((rad : ℝ) ≤ |x.1| ∨ (rad : ℝ) ≤ |x.2|) → h.toFun x = 0) {M : ℕ} (hM : 1 ≤ M) :
    testFnSum Finset.univ (stripPartition h (rad := rad) M hM) = h := by
  ext x
  rw [testFnSum_toFun]
  by_cases hx : h.toFun x = 0
  · simp [stripPartition, hx]
  · have hx_in : |x.1| < (rad : ℝ) := by
      by_contra hge; push Not at hge; exact hx (hsupp x (Or.inl hge))
    have hbm1 : (TestFnR2.smoothBumpR2 rad).toFun (x.1, 0) = 1 :=
      TestFnR2.smoothBumpR2_eq_one rad hx_in.le (by rw [abs_zero]; positivity)
    have hsum_pos := gevrey_strip_sum_pos (rad := rad) hM (by linarith : |x.1| ≤ (rad : ℝ) + 2)
    dsimp only [stripPartition]; simp_rw [hbm1, sub_self, add_zero, ← Finset.mul_sum, ← Finset.sum_div]
    rw [div_self hsum_pos.ne', mul_one]

lemma stripPartition_le {h : TestFnR2} (hh_nn : ∀ x, 0 ≤ h.toFun x) {rad : ℕ}
    (hsupp : ∀ x, ((rad : ℝ) ≤ |x.1| ∨ (rad : ℝ) ≤ |x.2|) → h.toFun x = 0)
    {M : ℕ} (hM : 1 ≤ M) (r : Fin (M + 1)) (x : ℝ × ℝ) :
    (stripPartition h (rad := rad) M hM r).toFun x ≤ h.toFun x := by
  have hsum_eq : ∑ j : Fin (M + 1), (stripPartition h (rad := rad) M hM j).toFun x = h.toFun x := by
    simpa [testFnSum_toFun] using congr_arg (fun g : TestFnR2 => g.toFun x) (stripPartition_sum hsupp hM)
  rw [← hsum_eq]
  exact Finset.single_le_sum (fun j _ => stripPartition_nonneg hh_nn hM j x) (Finset.mem_univ r)

lemma stripPartition_supp {h : TestFnR2} {rad : ℕ}
    (hsupp : ∀ x, ((rad : ℝ) ≤ |x.1| ∨ (rad : ℝ) ≤ |x.2|) → h.toFun x = 0) {M : ℕ} (hM : 1 ≤ M)
    (r : Fin (M + 1)) (x : ℝ × ℝ)
    (hx : 2 * (2 * ((rad : ℝ) + 2) / (M : ℝ)) ≤
        |x.1 - (-((rad : ℝ) + 2) + (r : ℝ) * (2 * ((rad : ℝ) + 2) / (M : ℝ)))| ∨ (rad : ℝ) ≤ |x.2|) :
    (stripPartition h (rad := rad) M hM r).toFun x = 0 := by
  let δ : ℝ := 2 * ((rad : ℝ) + 2) / (M : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  rcases hx with h1 | h2
  · dsimp only [stripPartition]
    have hge : 1 / 2 ≤ |(x.1 - (-((rad : ℝ) + 2) + (r : ℝ) * δ)) / (3 * δ)| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 3 * δ), le_div_iff₀ (by positivity)]; linarith
    rw [gevreyRaw1D_eq_zero_of_abs_ge hge, zero_div, mul_zero]
  · have h0 : h.toFun x = 0 := hsupp x (Or.inr h2)
    dsimp only [stripPartition]; rw [h0, zero_mul]

lemma stripPartition_ordered {h : TestFnR2} {rad : ℕ}
    (hsupp : ∀ x, ((rad : ℝ) ≤ |x.1| ∨ (rad : ℝ) ≤ |x.2|) → h.toFun x = 0) {M : ℕ} (hM : 1 ≤ M)
    (a b : Fin (M + 1)) (hab : a.1 + 5 ≤ b.1)
    {u v : ℝ × ℝ} (hu : u ∈ tsupport (stripPartition h (rad := rad) M hM a).toFun)
    (hv : v ∈ tsupport (stripPartition h (rad := rad) M hM b).toFun) : u.1 < v.1 := by
  let δ : ℝ := 2 * ((rad : ℝ) + 2) / (M : ℝ)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have ha : |u.1 - (-((rad : ℝ) + 2) + (a : ℝ) * δ)| ≤ 2 * δ :=
    (closure_minimal (fun w hw => by
      by_contra hgt; exact hw (stripPartition_supp hsupp hM a w (Or.inl (le_of_not_ge hgt))))
      (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) hu
  have hb : |v.1 - (-((rad : ℝ) + 2) + (b : ℝ) * δ)| ≤ 2 * δ :=
    (closure_minimal (fun w hw => by
      by_contra hgt; exact hw (stripPartition_supp hsupp hM b w (Or.inl (le_of_not_ge hgt))))
      (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) hv
  have hgap : (a : ℝ) + 5 ≤ (b : ℝ) := by exact_mod_cast hab
  have hmul : ((a : ℝ) + 5) * δ ≤ (b : ℝ) * δ := mul_le_mul_of_nonneg_right hgap hδ.le
  linarith [(abs_le.mp ha).2, (abs_le.mp hb).1]

end NPointOSStripPartition

end

end SymmetryPhysics.QFT2D.Phi42D
