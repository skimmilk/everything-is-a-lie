/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DSchwingerDyson
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Countable Dense Test Family and Diagonal Subsequential Infinite-Volume Limit

Constructs the infinite-volume `ℝ²` interacting `φ⁴₂` Schwinger-function family as a diagonal
subsequential limit along growing dyadic tori `T²_{2^k}` for every `m > 0` and `lam > 0`:

1. **Countable dense test family (`denseTestFnR2`, `exists_denseTestFnR2_near`):** enumerates
   rational-coefficient 2D polynomials cut off by `TestFnR2.smoothBumpR2 R` and proves uniform
   `supNorm` approximation on `[-R, R]²` via Stone–Weierstrass on `[-(R+1), R+1]²`.
2. **Diagonal Bolzano–Weierstrass extraction (`exists_strictMono_diagonal_tendsto`):** extracts a
   single strictly increasing subsequence along which a countable family of eventually bounded
   real sequences converges simultaneously.
3. **Infinite-volume `ℝ²` Schwinger correlations (`phi4R2Subseq`, `phi4R2Schwinger`,
   `phi4R2Cubic1`, `phi4R2Cubic3`, `phi4R2CubicSq`):** extends convergence from `denseTestFnR2`
   to ALL `TestFnR2` via volume-uniform `L^∞`-equicontinuity.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators ContDiff
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Countable Dense Family of Smooth Compactly Supported Test Functions on `ℝ²` -/

/-- Evaluates a finite list of rational-coefficient 2D monomials `(a, b, q) ↦ q * x₁^a * x₂^b`. -/
def evalRatPoly (l : List (ℕ × ℕ × ℚ)) (x : ℝ × ℝ) : ℝ :=
  (l.map fun t => (t.2.2 : ℝ) * x.1 ^ t.1 * x.2 ^ t.2.1).sum

private lemma supportedIn_mono' {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {f : TestFnR2} (hf : f.SupportedIn R₁) :
    f.SupportedIn R₂ := fun x hx => hf x (by
  have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast h
  rcases hx with h1 | h2 | h3 | h4
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith))))

private lemma supNorm_of_sub_le {f g : TestFnR2} {δ : ℝ} (h : (f - g).supNorm ≤ δ) :
    g.supNorm ≤ f.supNorm + δ := by
  have hsub : g = f - (f - g) := by ext x; simp
  rw [hsub]
  have htri := TestFnR2.supNorm_le (f - (f - g)) fun x => by
    simp only [TestFnR2.sub_toFun]; exact (abs_sub _ _).trans (add_le_add (f.abs_le_supNorm x) ((f - g).abs_le_supNorm x))
  linarith

private lemma contDiff_evalRatPoly (l : List (ℕ × ℕ × ℚ)) :
    ContDiff ℝ ∞ (evalRatPoly l) := by
  induction l with
  | nil =>
    have : evalRatPoly [] = fun _ => (0 : ℝ) := funext fun _ => rfl
    rw [this]; exact contDiff_const
  | cons t ts ih =>
    have hrew : evalRatPoly (t :: ts) =
        fun x => ((t.2.2 : ℝ) * x.1 ^ t.1 * x.2 ^ t.2.1) + evalRatPoly ts x := funext fun _ => by
      simp [evalRatPoly]
    rw [hrew]
    exact ((contDiff_const.mul (contDiff_fst.pow t.1)).mul (contDiff_snd.pow t.2.1)).add ih

/-- Smooth compactly supported test function `x ↦ evalRatPoly l x * smoothBumpR2 R x`. -/
def ratPolyTestFn (R : ℕ) (l : List (ℕ × ℕ × ℚ)) : TestFnR2 where
  toFun x := evalRatPoly l x * (TestFnR2.smoothBumpR2 R).toFun x
  contDiff := (contDiff_evalRatPoly l).mul (TestFnR2.smoothBumpR2 R).contDiff
  hasCompactSupport := (TestFnR2.smoothBumpR2 R).hasCompactSupport.mul_left

theorem ratPolyTestFn_supportedIn (R : ℕ) (l : List (ℕ × ℕ × ℚ)) :
    (ratPolyTestFn R l).SupportedIn (R + 1) := fun x hx => by
  dsimp [ratPolyTestFn]
  rw [TestFnR2.smoothBumpR2_supportedIn R x hx, mul_zero]

private abbrev BoxK (R : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1) ×ˢ Set.Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1)

private instance instCompactSpace_BoxK (R : ℕ) : CompactSpace (BoxK R) :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)

private def polySubalg (R : ℕ) : Subalgebra ℝ C(BoxK R, ℝ) :=
  Algebra.adjoin ℝ ({⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩,
                     ⟨fun p => p.1.2, continuous_snd.comp continuous_subtype_val⟩} : Set C(BoxK R, ℝ))

private lemma polySubalg_separatesPoints (R : ℕ) : (polySubalg R).SeparatesPoints := by
  intro p q hpq
  have hne : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  let c1 : C(BoxK R, ℝ) := ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩
  let c2 : C(BoxK R, ℝ) := ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩
  by_cases h1 : p.1.1 ≠ q.1.1
  · exact ⟨c1, ⟨c1, Algebra.subset_adjoin (by simp [c1]), rfl⟩, h1⟩
  · push Not at h1
    exact ⟨c2, ⟨c2, Algebra.subset_adjoin (by simp [c2]), rfl⟩, fun h => hne (Prod.ext h1 h)⟩

private lemma exists_realPoly_of_mem_polySubalg (R : ℕ) (p : C(BoxK R, ℝ)) (hp : p ∈ polySubalg R) :
    ∃ l : List (ℕ × ℕ × ℝ), ∀ x : BoxK R, p x = (l.map fun t => t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1).sum := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
  · intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ⟨[(1, 0, 1)], fun x => by simp⟩
    · exact ⟨[(0, 1, 1)], fun x => by simp⟩
  · intro r; exact ⟨[(0, 0, r)], fun x => by simp⟩
  · rintro _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    exact ⟨l₁ ++ l₂, fun x => by simp [hl₁ x, hl₂ x]⟩
  · rintro _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩
    refine ⟨l₁.flatMap fun t₁ => l₂.map fun t₂ => (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, t₁.2.2 * t₂.2.2), fun x => ?_⟩
    simp only [ContinuousMap.mul_apply, hl₁ x, hl₂ x]
    clear hl₁ hl₂
    induction l₁ with
    | nil => simp
    | cons t₁ ts₁ ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, add_mul, ih]
      congr 1; clear ih
      induction l₂ with
      | nil => simp
      | cons t₂ ts₂ ih₂ =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        rw [ih₂]; congr 1; rw [pow_add, pow_add]; ring

private lemma exists_ratPoly_near_realPoly (R : ℕ) (l : List (ℕ × ℕ × ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ lq : List (ℕ × ℕ × ℚ), ∀ x : BoxK R,
      |(l.map fun t => t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1).sum - evalRatPoly lq x.1| < ε := by
  induction l generalizing ε with
  | nil => exact ⟨[], fun _ => by simpa [evalRatPoly] using hε⟩
  | cons t ts ih =>
    obtain ⟨lqs, hlqs⟩ := ih (half_pos hε)
    let B : ℝ := ((R : ℝ) + 1) ^ (t.1 + t.2.1) + 1
    have hB : 0 < B := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t.2.2 - ε / (2 * B) < t.2.2 + ε / (2 * B) by
      have : 0 < ε / (2 * B) := by positivity
      linarith)
    refine ⟨(t.1, t.2.1, q) :: lqs, fun x => ?_⟩
    have hq_abs : |t.2.2 - (q : ℝ)| < ε / (2 * B) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x.1.1| ≤ (R : ℝ) + 1 := abs_le.mpr x.2.1
    have hx2 : |x.1.2| ≤ (R : ℝ) + 1 := abs_le.mpr x.2.2
    have hmon : |x.1.1 ^ t.1 * x.1.2 ^ t.2.1| < B := by
      rw [abs_mul, abs_pow, abs_pow]
      calc |x.1.1| ^ t.1 * |x.1.2| ^ t.2.1
          ≤ ((R : ℝ) + 1) ^ t.1 * ((R : ℝ) + 1) ^ t.2.1 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1 _) (pow_le_pow_left₀ (abs_nonneg _) hx2 _)
              (by positivity) (by positivity)
        _ = ((R : ℝ) + 1) ^ (t.1 + t.2.1) := (pow_add _ _ _).symm
        _ < B := by simp only [B]; linarith
    have hterm' : |t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 - (q : ℝ) * x.1.1 ^ t.1 * x.1.2 ^ t.2.1| ≤ ε / 2 := by
      rw [show t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 - (q : ℝ) * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 =
          (t.2.2 - (q : ℝ)) * (x.1.1 ^ t.1 * x.1.2 ^ t.2.1) by ring, abs_mul]
      calc |t.2.2 - (q : ℝ)| * |x.1.1 ^ t.1 * x.1.2 ^ t.2.1|
          ≤ (ε / (2 * B)) * B := mul_le_mul hq_abs.le hmon.le (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [hB.ne']
    simp only [evalRatPoly, List.map_cons, List.sum_cons]
    have hsplit : (t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 + (ts.map fun s => s.2.2 * x.1.1 ^ s.1 * x.1.2 ^ s.2.1).sum) -
        ((q : ℝ) * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 + (lqs.map fun s => (s.2.2 : ℝ) * x.1.1 ^ s.1 * x.1.2 ^ s.2.1).sum) =
        (t.2.2 * x.1.1 ^ t.1 * x.1.2 ^ t.2.1 - (q : ℝ) * x.1.1 ^ t.1 * x.1.2 ^ t.2.1) +
        ((ts.map fun s => s.2.2 * x.1.1 ^ s.1 * x.1.2 ^ s.2.1).sum - evalRatPoly lqs x.1) := by
      dsimp only [evalRatPoly]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans_lt (by linarith [hlqs x])

/-- Enumeration of the countable dense family `{ratPolyTestFn R l | R : ℕ, l : List (ℕ × ℕ × ℚ)}`. -/
def denseTestFnR2 : ℕ → TestFnR2 :=
  let enum : ℕ → ℕ × List (ℕ × ℕ × ℚ) :=
    Classical.choose (exists_surjective_nat (ℕ × List (ℕ × ℕ × ℚ)))
  fun n => ratPolyTestFn (enum n).1 (enum n).2

/-- **Uniform `supNorm`-Density of `denseTestFnR2`:** for every `f : TestFnR2` supported in `R`
and every `ε > 0`, there exists `idx : ℕ` with `(denseTestFnR2 idx).SupportedIn (R + 1)` and
`(f - denseTestFnR2 idx).supNorm ≤ ε`. -/
theorem exists_denseTestFnR2_near {R : ℕ} {f : TestFnR2} (hf : f.SupportedIn R) {ε : ℝ} (hε : 0 < ε) :
    ∃ idx : ℕ, (denseTestFnR2 idx).SupportedIn (R + 1) ∧ (f - denseTestFnR2 idx).supNorm ≤ ε := by
  let fK : BoxK R → ℝ := fun p => f.toFun p.1
  have hfK : Continuous fK := f.continuous.comp continuous_subtype_val
  obtain ⟨⟨p, hp_mem⟩, hp_dist⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (polySubalg R) (polySubalg_separatesPoints R) fK hfK (ε / 2) (half_pos hε)
  obtain ⟨lr, hlr⟩ := exists_realPoly_of_mem_polySubalg R p hp_mem
  obtain ⟨lq, hlq⟩ := exists_ratPoly_near_realPoly R lr (half_pos hε)
  have hsurj : Function.Surjective (Classical.choose (exists_surjective_nat (ℕ × List (ℕ × ℕ × ℚ)))) :=
    Classical.choose_spec (exists_surjective_nat (ℕ × List (ℕ × ℕ × ℚ)))
  obtain ⟨idx, hidx⟩ := hsurj (R, lq)
  have hden : denseTestFnR2 idx = ratPolyTestFn R lq := by
    unfold denseTestFnR2; rw [hidx]
  refine ⟨idx, by rw [hden]; exact ratPolyTestFn_supportedIn R lq, ?_⟩
  rw [hden]; refine (f - ratPolyTestFn R lq).supNorm_le fun x => ?_
  simp only [TestFnR2.sub_toFun, ratPolyTestFn]
  by_cases hxK : x ∈ BoxK R
  · have hpoly_near : |f.toFun x - evalRatPoly lq x| < ε := by
      have h1 : |p ⟨x, hxK⟩ - f.toFun x| < ε / 2 := by simpa [Real.norm_eq_abs, fK] using hp_dist ⟨x, hxK⟩
      have h2 : |p ⟨x, hxK⟩ - evalRatPoly lq x| < ε / 2 := by simpa [← hlr ⟨x, hxK⟩] using hlq ⟨x, hxK⟩
      have htri := abs_add_le (f.toFun x - p ⟨x, hxK⟩) (p ⟨x, hxK⟩ - evalRatPoly lq x)
      rw [show f.toFun x - p ⟨x, hxK⟩ + (p ⟨x, hxK⟩ - evalRatPoly lq x) = f.toFun x - evalRatPoly lq x by ring,
        abs_sub_comm (f.toFun x) (p ⟨x, hxK⟩)] at htri
      linarith
    by_cases hxR : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)
    · rw [TestFnR2.smoothBumpR2_eq_one R hxR.1 hxR.2, mul_one]; exact hpoly_near.le
    · push Not at hxR
      have hf0 : f.toFun x = 0 := hf x (by
        by_cases h1 : |x.1| ≤ (R : ℝ)
        · have h2 : (R : ℝ) < |x.2| := hxR h1
          rcases lt_or_ge x.2 0 with hn | hp
          · rw [abs_of_neg hn] at h2; exact Or.inr (Or.inr (Or.inl (by linarith)))
          · rw [abs_of_nonneg hp] at h2; exact Or.inr (Or.inr (Or.inr (by linarith)))
        · push Not at h1
          rcases lt_or_ge x.1 0 with hn | hp
          · rw [abs_of_neg hn] at h1; exact Or.inl (by linarith)
          · rw [abs_of_nonneg hp] at h1; exact Or.inr (Or.inl (by linarith)))
      rw [hf0, zero_sub, abs_neg, abs_mul, abs_of_nonneg (TestFnR2.smoothBumpR2_nonneg R x)]
      rw [hf0, zero_sub, abs_neg] at hpoly_near
      exact (mul_le_of_le_one_right (abs_nonneg _) (TestFnR2.smoothBumpR2_le_one R x)).trans hpoly_near.le
  · have hout : x.1 < -((R + 1 : ℕ) : ℝ) ∨ ((R + 1 : ℕ) : ℝ) ≤ x.1 ∨
        x.2 < -((R + 1 : ℕ) : ℝ) ∨ ((R + 1 : ℕ) : ℝ) ≤ x.2 := by
      simp only [BoxK, Set.mem_prod, Set.mem_Icc] at hxK; push Not at hxK
      have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      by_cases h1 : -((R : ℝ) + 1) ≤ x.1 ∧ x.1 ≤ (R : ℝ) + 1
      · by_cases h2 : -((R : ℝ) + 1) ≤ x.2
        · exact Or.inr (Or.inr (Or.inr (hxK h1 h2).le))
        · push Not at h2; exact Or.inr (Or.inr (Or.inl h2))
      · by_cases h1a : -((R : ℝ) + 1) ≤ x.1
        · exact Or.inr (Or.inl (by push Not at h1; exact (h1 h1a).le))
        · push Not at h1a; exact Or.inl h1a
    have hf0 : f.toFun x = 0 := supportedIn_mono' (by omega : R ≤ R + 1) hf x hout
    rw [hf0, TestFnR2.smoothBumpR2_supportedIn R x hout, mul_zero, sub_zero, abs_zero]
    exact hε.le

/-! ### 2. Abstract Diagonal Bolzano–Weierstrass Subsequence Extraction -/

private lemma exists_subseq_tendsto_of_eventually_bounded {b : ℕ → ℝ}
    (hb : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, |b k| ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : ℝ, Tendsto (b ∘ ψ) atTop (nhds L) := by
  obtain ⟨C, k₀, hC⟩ := hb
  have hmem : ∀ n : ℕ, b (n + k₀) ∈ Set.Icc (-C) C := fun n =>
    abs_le.mp (hC (n + k₀) (Nat.le_add_left k₀ n))
  obtain ⟨L, _, σ, hσ_mono, hσ_lim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨fun n => σ n + k₀, fun a b hab => Nat.add_lt_add_right (hσ_mono hab) k₀, L, hσ_lim⟩

/-- **Diagonal Bolzano–Weierstrass Theorem:** for any countable family `a : ℕ → ℕ → ℝ` of
eventually bounded sequences, there exists a single strictly increasing subsequence `φ : ℕ → ℕ`
along which `a i (φ j)` converges for EVERY `i : ℕ`. -/
theorem exists_strictMono_diagonal_tendsto (a : ℕ → ℕ → ℝ)
    (hbd : ∀ i : ℕ, ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, |a i k| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : ℕ, ∃ L : ℝ, Tendsto (fun j => a i (φ j)) atTop (nhds L) := by
  let step : (i : ℕ) → (σ : ℕ → ℕ) → StrictMono σ → {ψ : ℕ → ℕ // StrictMono ψ ∧ ∃ L : ℝ, Tendsto (fun j => a i (σ (ψ j))) atTop (nhds L)} :=
    fun i σ hσ =>
      have hbd' : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, |a i (σ k)| ≤ C := by
        obtain ⟨C, k₀, hC⟩ := hbd i
        exact ⟨C, k₀, fun k hk => hC (σ k) (hk.trans (hσ.id_le k))⟩
      ⟨Classical.choose (exists_subseq_tendsto_of_eventually_bounded hbd'),
       Classical.choose_spec (exists_subseq_tendsto_of_eventually_bounded hbd')⟩
  let tower : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun i prev =>
      let s := step i prev.1 prev.2
      ⟨prev.1 ∘ s.1, prev.2.comp s.2.1⟩
  have htower_step : ∀ i : ℕ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (tower (i + 1)).1 = (tower i).1 ∘ ψ ∧
      ∃ L : ℝ, Tendsto (fun j => a i ((tower (i + 1)).1 j)) atTop (nhds L) := fun i =>
    ⟨(step i (tower i).1 (tower i).2).1, (step i (tower i).1 (tower i).2).2.1, rfl,
     (step i (tower i).1 (tower i).2).2.2⟩
  have htower_comp : ∀ i d : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (tower (i + d)).1 = (tower i).1 ∘ τ := by
    intro i d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ_m, hτ_eq⟩ := ih
      obtain ⟨ψ, hψ_m, hψ_eq, _⟩ := htower_step (i + d)
      refine ⟨τ ∘ ψ, hτ_m.comp hψ_m, ?_⟩
      rw [show i + (d + 1) = (i + d) + 1 by omega, hψ_eq, hτ_eq]; rfl
  let φ : ℕ → ℕ := fun j => (tower j).1 j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j => by
    obtain ⟨ψ, hψ_m, hψ_eq, _⟩ := htower_step j
    dsimp only [φ]; rw [hψ_eq, Function.comp_apply]
    exact (tower j).2 (lt_of_lt_of_le (Nat.lt_succ_self j) (hψ_m.id_le (j + 1)))
  refine ⟨φ, hφ_mono, fun i => ?_⟩
  obtain ⟨_, _, _, L, hL⟩ := htower_step i
  refine ⟨L, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL ε hε
  refine ⟨max N₀ (i + 1), fun j hj => ?_⟩
  have hji : i + 1 ≤ j := le_trans (le_max_right _ _) hj
  have hjN : N₀ ≤ j := le_trans (le_max_left _ _) hj
  obtain ⟨τ, hτ_m, hτ_eq⟩ := htower_comp (i + 1) (j - (i + 1))
  have hidx : i + 1 + (j - (i + 1)) = j := by omega
  have hφj : φ j = (tower (i + 1)).1 (τ j) := by
    dsimp only [φ]; rw [← hidx, hτ_eq, Function.comp_apply, hidx]
  rw [hφj]
  exact hN₀ (τ j) (hjN.trans (hτ_m.id_le j))

/-! ### 3. Diagonal Infinite-Volume Subsequence and Unique Equicontinuous Extension -/

/-- Countable index type covering all `n`-point Schwinger functions and cubic correlations on
`denseTestFnR2`. -/
private abbrev CorrIndex := (List ℕ) ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ ℕ

private def corrSeq {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    (idx : CorrIndex) (k : ℕ) : ℝ :=
  match idx with
  | Sum.inl l => torusSchwinger k hm hlam l.length (fun i => denseTestFnR2 (l.get i))
  | Sum.inr (Sum.inl (i, j)) => torusCubic1 k hm hlam (denseTestFnR2 i) (denseTestFnR2 j)
  | Sum.inr (Sum.inr (Sum.inl (i, j))) => torusCubic3 k hm hlam (denseTestFnR2 i) (denseTestFnR2 j)
  | Sum.inr (Sum.inr (Sum.inr i)) => torusCubicSq k hm hlam (denseTestFnR2 i)

private lemma exists_common_supp {n : ℕ} (f : Fin n → TestFnR2) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ i : Fin n, (f i).SupportedIn R := by
  let R : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (f i).suppRadius)
  refine ⟨R, le_max_left _ _, fun i => supportedIn_mono' ?_ (f i).supportedIn_suppRadius⟩
  exact le_trans (Finset.le_sup (f := fun i : Fin n => (f i).suppRadius) (Finset.mem_univ i)) (le_max_right _ _)

private lemma exists_k_ge (N : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, N ≤ 2 ^ k :=
  ⟨N, fun _ hk => hk.trans (Nat.lt_two_pow_self.le)⟩

private lemma exists_phi4R2Subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ (n : ℕ) (idx : Fin n → ℕ), ∃ L : ℝ,
        Tendsto (fun j => torusSchwinger (φ j) hm hlam n (fun i => denseTestFnR2 (idx i))) atTop (nhds L)) ∧
      (∀ i₁ i₂ : ℕ, ∃ L : ℝ,
        Tendsto (fun j => torusCubic1 (φ j) hm hlam (denseTestFnR2 i₁) (denseTestFnR2 i₂)) atTop (nhds L)) ∧
      (∀ i₁ i₂ : ℕ, ∃ L : ℝ,
        Tendsto (fun j => torusCubic3 (φ j) hm hlam (denseTestFnR2 i₁) (denseTestFnR2 i₂)) atTop (nhds L)) ∧
      (∀ i₁ : ℕ, ∃ L : ℝ,
        Tendsto (fun j => torusCubicSq (φ j) hm hlam (denseTestFnR2 i₁)) atTop (nhds L)) := by
  have : Nonempty CorrIndex := ⟨Sum.inl []⟩
  let enum : ℕ → CorrIndex := Classical.choose (exists_surjective_nat CorrIndex)
  have hsurj : Function.Surjective enum := Classical.choose_spec (exists_surjective_nat CorrIndex)
  have hbd : ∀ q : ℕ, ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, |corrSeq hm hlam (enum q) k| ≤ C := fun q => by
    cases hq : enum q with
    | inl l =>
      obtain ⟨R, hR, hf⟩ := exists_common_supp (fun i : Fin l.length => denseTestFnR2 (l.get i))
      obtain ⟨k₀, hk₀⟩ := exists_k_ge (2 * R + 2)
      exact ⟨_, k₀, fun k hk => torusSchwinger_abs_le hR (hk₀ k hk) hm hlam _ hf⟩
    | inr r =>
      rcases r with ⟨i₁, i₂⟩ | ⟨i₁, i₂⟩ | i₁
      · let R := max 1 (max (denseTestFnR2 i₁).suppRadius (denseTestFnR2 i₂).suppRadius)
        have hR : 1 ≤ R := le_max_left _ _
        have h1 : (denseTestFnR2 i₁).SupportedIn R := supportedIn_mono' (le_trans (le_max_left _ _) (le_max_right _ _)) (denseTestFnR2 i₁).supportedIn_suppRadius
        have h2 : (denseTestFnR2 i₂).SupportedIn R := supportedIn_mono' (le_trans (le_max_right _ _) (le_max_right _ _)) (denseTestFnR2 i₂).supportedIn_suppRadius
        obtain ⟨k₀, hk₀⟩ := exists_k_ge (2 * R + 2)
        exact ⟨_, k₀, fun k hk => torusCubic1_abs_le hR (hk₀ k hk) hm hlam _ _ h1 h2⟩
      · let R := max 1 (max (denseTestFnR2 i₁).suppRadius (denseTestFnR2 i₂).suppRadius)
        have hR : 1 ≤ R := le_max_left _ _
        have h1 : (denseTestFnR2 i₁).SupportedIn R := supportedIn_mono' (le_trans (le_max_left _ _) (le_max_right _ _)) (denseTestFnR2 i₁).supportedIn_suppRadius
        have h2 : (denseTestFnR2 i₂).SupportedIn R := supportedIn_mono' (le_trans (le_max_right _ _) (le_max_right _ _)) (denseTestFnR2 i₂).supportedIn_suppRadius
        obtain ⟨k₀, hk₀⟩ := exists_k_ge (2 * R + 2)
        exact ⟨_, k₀, fun k hk => torusCubic3_abs_le hR (hk₀ k hk) hm hlam _ _ h1 h2⟩
      · let R := max 1 (denseTestFnR2 i₁).suppRadius
        have hR : 1 ≤ R := le_max_left _ _
        have h1 : (denseTestFnR2 i₁).SupportedIn R := supportedIn_mono' (le_max_right _ _) (denseTestFnR2 i₁).supportedIn_suppRadius
        obtain ⟨k₀, hk₀⟩ := exists_k_ge (2 * R + 2)
        exact ⟨_, k₀, fun k hk => by
          dsimp only [corrSeq]; rw [abs_of_nonneg (torusCubicSq_nonneg k hm hlam _)]
          exact torusCubicSq_le hR (hk₀ k hk) hm hlam _ h1⟩
  obtain ⟨φ, hφ_m, hφ_lim⟩ := exists_strictMono_diagonal_tendsto (fun q k => corrSeq hm hlam (enum q) k) hbd
  refine ⟨φ, hφ_m, ?_, ?_, ?_, ?_⟩
  · intro n idx
    let l : List ℕ := List.ofFn idx
    obtain ⟨q, hq⟩ := hsurj (Sum.inl l)
    obtain ⟨L, hL⟩ := hφ_lim q
    refine ⟨L, hL.congr fun j => ?_⟩
    rw [hq]; dsimp only [corrSeq]; unfold torusSchwinger
    congr 1; funext s
    exact Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i => by simp [l]; rfl
  · intro i₁ i₂
    obtain ⟨q, hq⟩ := hsurj (Sum.inr (Sum.inl (i₁, i₂)))
    obtain ⟨L, hL⟩ := hφ_lim q
    exact ⟨L, hL.congr fun j => by rw [hq]; rfl⟩
  · intro i₁ i₂
    obtain ⟨q, hq⟩ := hsurj (Sum.inr (Sum.inr (Sum.inl (i₁, i₂))))
    obtain ⟨L, hL⟩ := hφ_lim q
    exact ⟨L, hL.congr fun j => by rw [hq]; rfl⟩
  · intro i₁
    obtain ⟨q, hq⟩ := hsurj (Sum.inr (Sum.inr (Sum.inr i₁)))
    obtain ⟨L, hL⟩ := hφ_lim q
    exact ⟨L, hL.congr fun j => by rw [hq]; rfl⟩

/-- Canonical strictly increasing dyadic volume subsequence `φ : ℕ → ℕ` along which all torus
`φ⁴₂` Schwinger and cubic correlations converge. -/
def phi4R2Subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) : ℕ → ℕ :=
  Classical.choose (exists_phi4R2Subseq m hm lam hlam)

theorem phi4R2Subseq_strictMono (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    StrictMono (phi4R2Subseq m hm lam hlam) :=
  (Classical.choose_spec (exists_phi4R2Subseq m hm lam hlam)).1

private lemma cauchySeq_of_dense_approx {u : ℕ → ℝ}
    (happrox : ∀ ε > 0, ∃ v : ℕ → ℝ, (∃ L, Tendsto v atTop (nhds L)) ∧ ∃ J₀, ∀ j ≥ J₀, |u j - v j| ≤ ε) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨v, ⟨L, hv⟩, J₀, hJ₀⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hv (ε / 6) (by positivity)
  refine ⟨max J₀ J₁, fun a ha b hb => ?_⟩
  rw [Real.dist_eq]
  have h1 := hJ₀ a (le_trans (le_max_left _ _) ha)
  have h2 := hJ₀ b (le_trans (le_max_left _ _) hb)
  have h3 := hJ₁ a (le_trans (le_max_right _ _) ha)
  have h4 := hJ₁ b (le_trans (le_max_right _ _) hb)
  rw [Real.dist_eq] at h3 h4
  have htri : |u a - u b| ≤ |u a - v a| + |v a - L| + |L - v b| + |v b - u b| := by
    have : u a - u b = (u a - v a) + (v a - L) + (L - v b) + (v b - u b) := by ring
    rw [this]; linarith [abs_add_le ((u a - v a) + (v a - L) + (L - v b)) (v b - u b),
      abs_add_le ((u a - v a) + (v a - L)) (L - v b), abs_add_le (u a - v a) (v a - L)]
  rw [abs_sub_comm L (v b), abs_sub_comm (v b) (u b)] at htri
  linarith

/-- **Infinite-Volume `ℝ²` `φ⁴₂` `n`-Point Schwinger Function:**
defined for EVERY `m > 0`, `lam > 0`, `n : ℕ`, and `f : Fin n → TestFnR2`. -/
def phi4R2Schwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  limUnder atTop (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n f)

/-- **Infinite-Volume `ℝ²` `φ⁴₂` Cubic-Linear Correlation `⟨:φ³:(f) φ(g)⟩_{ℝ²}`.** -/
def phi4R2Cubic1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) : ℝ :=
  limUnder atTop (fun j => torusCubic1 (phi4R2Subseq m hm lam hlam j) hm hlam f g)

/-- **Infinite-Volume `ℝ²` `φ⁴₂` Cubic-Triple-Linear Correlation `⟨:φ³:(f) φ(g)³⟩_{ℝ²}`.** -/
def phi4R2Cubic3 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) : ℝ :=
  limUnder atTop (fun j => torusCubic3 (phi4R2Subseq m hm lam hlam j) hm hlam f g)

/-- **Infinite-Volume `ℝ²` `φ⁴₂` Cubic-Squared Correlation `⟨:φ³:(f)²⟩_{ℝ²}`.** -/
def phi4R2CubicSq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f : TestFnR2) : ℝ :=
  limUnder atTop (fun j => torusCubicSq (phi4R2Subseq m hm lam hlam j) hm hlam f)

/-- Every `n`-point torus Schwinger function converges along `phi4R2Subseq` to `phi4R2Schwinger`. -/
theorem tendsto_torusSchwinger_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n f) atTop
      (nhds (phi4R2Schwinger m hm lam hlam n f)) := by
  have hspec := Classical.choose_spec (exists_phi4R2Subseq m hm lam hlam)
  have hcauchy : CauchySeq (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n f) := by
    refine cauchySeq_of_dense_approx fun ε hε => ?_
    obtain ⟨R, _, hf⟩ := exists_common_supp f
    let M' : ℝ := (∑ i : Fin n, (f i).supNorm) + 1
    have hM' : 0 ≤ M' := by
      have : 0 ≤ ∑ i : Fin n, (f i).supNorm := Finset.sum_nonneg fun i _ => (f i).supNorm_nonneg
      linarith
    let C : ℝ := (n : ℝ) * Real.sqrt (phiMomentConst m lam (R + 1) 2) *
      Real.sqrt (phiMomentConst m lam (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ (n : ℝ) * Real.sqrt (phiMomentConst m lam (R + 1) 2) *
          Real.sqrt (phiMomentConst m lam (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) := by positivity
      linarith
    let δ : ℝ := min 1 (ε / ((n + 1 : ℝ) * C))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hnear : ∀ i : Fin n, ∃ idx : ℕ, (denseTestFnR2 idx).SupportedIn (R + 1) ∧ (f i - denseTestFnR2 idx).supNorm ≤ δ :=
      fun i => exists_denseTestFnR2_near (hf i) hδ
    let idx : Fin n → ℕ := fun i => Classical.choose (hnear i)
    have hidx_supp : ∀ i, (denseTestFnR2 (idx i)).SupportedIn (R + 1) := fun i => (Classical.choose_spec (hnear i)).1
    have hidx_near : ∀ i, (f i - denseTestFnR2 (idx i)).supNorm ≤ δ := fun i => (Classical.choose_spec (hnear i)).2
    refine ⟨fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n (fun i => denseTestFnR2 (idx i)),
      hspec.2.1 n idx, 2 * (R + 1) + 2, fun j hj => ?_⟩
    have hk : 2 * (R + 1) + 2 ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
      hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)
    have hfM : ∀ i : Fin n, (f i).supNorm ≤ M' := fun i => by
      dsimp only [M']
      have := Finset.single_le_sum (f := fun i : Fin n => (f i).supNorm) (fun j _ => (f j).supNorm_nonneg) (Finset.mem_univ i)
      linarith
    have hgM : ∀ i : Fin n, (denseTestFnR2 (idx i)).supNorm ≤ M' := fun i => by
      have htri := supNorm_of_sub_le (hidx_near i)
      have hfi := Finset.single_le_sum (f := fun j : Fin n => (f j).supNorm) (fun j _ => (f j).supNorm_nonneg) (Finset.mem_univ i)
      dsimp only [M']; linarith [min_le_left (1 : ℝ) (ε / ((n + 1 : ℝ) * C))]
    have hlip := torusSchwinger_sub_abs_le (by omega : 1 ≤ R + 1) hk hm hlam f (fun i => denseTestFnR2 (idx i))
      (fun i => supportedIn_mono' (by omega) (hf i)) hidx_supp hM' hfM hgM
    refine hlip.trans ?_
    split_ifs with hn0
    · exact hε.le
    · have hsum_le : ∑ i : Fin n, (f i - denseTestFnR2 (idx i)).supNorm ≤ (n : ℝ) * δ := by
        calc ∑ i : Fin n, (f i - denseTestFnR2 (idx i)).supNorm
            ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => hidx_near i
          _ = (n : ℝ) * δ := by simp
      have hδ_le : δ ≤ ε / ((n + 1 : ℝ) * C) := min_le_right _ _
      have hC_ge : (n : ℝ) * Real.sqrt (phiMomentConst m lam (R + 1) 2) *
          Real.sqrt (phiMomentConst m lam (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) ≤ C := by
        dsimp only [C]; linarith
      calc _ ≤ C * ((n : ℝ) * δ) := mul_le_mul hC_ge hsum_le (Finset.sum_nonneg fun i _ => (f i - denseTestFnR2 (idx i)).supNorm_nonneg) hC_pos.le
        _ ≤ C * ((n + 1 : ℝ) * (ε / ((n + 1 : ℝ) * C))) := by
            gcongr; linarith
        _ = ε := by field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne', hC_pos.ne']
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [phi4R2Schwinger, hL.limUnder_eq]

/-- `torusCubic1` converges along `phi4R2Subseq` to `phi4R2Cubic1` for ALL `f, g : TestFnR2`. -/
theorem tendsto_torusCubic1_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    Tendsto (fun j => torusCubic1 (phi4R2Subseq m hm lam hlam j) hm hlam f g) atTop
      (nhds (phi4R2Cubic1 m hm lam hlam f g)) := by
  have hspec := Classical.choose_spec (exists_phi4R2Subseq m hm lam hlam)
  have hcauchy : CauchySeq (fun j => torusCubic1 (phi4R2Subseq m hm lam hlam j) hm hlam f g) := by
    refine cauchySeq_of_dense_approx fun ε hε => ?_
    let R := max 1 (max f.suppRadius g.suppRadius)
    have hf : f.SupportedIn R := supportedIn_mono' (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
    have hg : g.SupportedIn R := supportedIn_mono' (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
    let C : ℝ := Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 2) *
      (g.supNorm + f.supNorm + 2) + 1
    have hC : 0 < C := by
      have : 0 ≤ Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 2) *
          (g.supNorm + f.supNorm + 2) := mul_nonneg (by positivity) (by linarith [f.supNorm_nonneg, g.supNorm_nonneg])
      linarith
    let δ : ℝ := min 1 (ε / C)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨i₁, hi₁_s, hi₁_n⟩ := exists_denseTestFnR2_near hf hδ
    obtain ⟨i₂, hi₂_s, hi₂_n⟩ := exists_denseTestFnR2_near hg hδ
    refine ⟨fun j => torusCubic1 (phi4R2Subseq m hm lam hlam j) hm hlam (denseTestFnR2 i₁) (denseTestFnR2 i₂),
      hspec.2.2.1 i₁ i₂, 2 * (R + 1) + 2, fun j hj => ?_⟩
    have hk : 2 * (R + 1) + 2 ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
      hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)
    have hlip := torusCubic1_sub_abs_le (by omega : 1 ≤ R + 1) hk hm hlam f g (denseTestFnR2 i₁) (denseTestFnR2 i₂)
      (supportedIn_mono' (by omega) hf) (supportedIn_mono' (by omega) hg) hi₁_s hi₂_s
    have hsn1 : (denseTestFnR2 i₁).supNorm ≤ f.supNorm + 1 := by
      have := supNorm_of_sub_le hi₁_n; linarith [min_le_left (1 : ℝ) (ε / C)]
    have hpart : (f - denseTestFnR2 i₁).supNorm * g.supNorm + (denseTestFnR2 i₁).supNorm * (g - denseTestFnR2 i₂).supNorm ≤
        (g.supNorm + f.supNorm + 2) * δ := by
      have := mul_le_mul_of_nonneg_right hi₁_n g.supNorm_nonneg
      have := mul_le_mul hsn1 hi₂_n (g - denseTestFnR2 i₂).supNorm_nonneg (by linarith [f.supNorm_nonneg])
      linarith
    have hprod := mul_le_mul_of_nonneg_left hpart (by positivity : 0 ≤ Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 2))
    exact hlip.trans ((by dsimp only [C]; nlinarith [hδ] : _ ≤ C * δ).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [phi4R2Cubic1, hL.limUnder_eq]

/-- `torusCubic3` converges along `phi4R2Subseq` to `phi4R2Cubic3` for ALL `f, g : TestFnR2`. -/
theorem tendsto_torusCubic3_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    Tendsto (fun j => torusCubic3 (phi4R2Subseq m hm lam hlam j) hm hlam f g) atTop
      (nhds (phi4R2Cubic3 m hm lam hlam f g)) := by
  have hspec := Classical.choose_spec (exists_phi4R2Subseq m hm lam hlam)
  have hcauchy : CauchySeq (fun j => torusCubic3 (phi4R2Subseq m hm lam hlam j) hm hlam f g) := by
    refine cauchySeq_of_dense_approx fun ε hε => ?_
    let R := max 1 (max f.suppRadius g.suppRadius)
    have hf : f.SupportedIn R := supportedIn_mono' (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
    have hg : g.SupportedIn R := supportedIn_mono' (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
    let M : ℝ := g.supNorm + 1
    let C : ℝ := Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 6) * g.supNorm ^ 3 +
      3 * Real.sqrt (cubicMomentConst m lam (R + 1) 4) * Real.sqrt (phiMomentConst m lam (R + 1) 4) *
        Real.sqrt (phiMomentConst m lam (R + 1) 4 * M ^ 4 + 1) * (f.supNorm + 1) + 1
    have hC : 0 < C := by
      have h1 : 0 ≤ Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 6) * g.supNorm ^ 3 :=
        mul_nonneg (by positivity) (pow_nonneg g.supNorm_nonneg 3)
      have h2 : 0 ≤ 3 * Real.sqrt (cubicMomentConst m lam (R + 1) 4) * Real.sqrt (phiMomentConst m lam (R + 1) 4) *
          Real.sqrt (phiMomentConst m lam (R + 1) 4 * M ^ 4 + 1) * (f.supNorm + 1) :=
        mul_nonneg (by positivity) (by linarith [f.supNorm_nonneg])
      linarith
    let δ : ℝ := min 1 (ε / C)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨i₁, hi₁_s, hi₁_n⟩ := exists_denseTestFnR2_near hf hδ
    obtain ⟨i₂, hi₂_s, hi₂_n⟩ := exists_denseTestFnR2_near hg hδ
    refine ⟨fun j => torusCubic3 (phi4R2Subseq m hm lam hlam j) hm hlam (denseTestFnR2 i₁) (denseTestFnR2 i₂),
      hspec.2.2.2.1 i₁ i₂, 2 * (R + 1) + 2, fun j hj => ?_⟩
    have hk : 2 * (R + 1) + 2 ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
      hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)
    have hsn1 : (denseTestFnR2 i₁).supNorm ≤ f.supNorm + 1 := by
      have := supNorm_of_sub_le hi₁_n; linarith [min_le_left (1 : ℝ) (ε / C)]
    have hsn2 : (denseTestFnR2 i₂).supNorm ≤ M := by
      have := supNorm_of_sub_le hi₂_n; dsimp only [M]; linarith [min_le_left (1 : ℝ) (ε / C)]
    have hlip := torusCubic3_sub_abs_le (by omega : 1 ≤ R + 1) hk hm hlam f g (denseTestFnR2 i₁) (denseTestFnR2 i₂)
      (supportedIn_mono' (by omega) hf) (supportedIn_mono' (by omega) hg) hi₁_s hi₂_s
      (by show g.supNorm ≤ g.supNorm + 1; linarith) hsn2
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi₁_n (by positivity : 0 ≤ Real.sqrt (cubicMomentConst m lam (R + 1) 2) * Real.sqrt (phiMomentConst m lam (R + 1) 6))) (pow_nonneg g.supNorm_nonneg 3)
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul hsn1 hi₂_n (g - denseTestFnR2 i₂).supNorm_nonneg (by linarith [f.supNorm_nonneg]))
      (by positivity : 0 ≤ 3 * Real.sqrt (cubicMomentConst m lam (R + 1) 4) * Real.sqrt (phiMomentConst m lam (R + 1) 4) * Real.sqrt (phiMomentConst m lam (R + 1) 4 * M ^ 4 + 1))
    exact hlip.trans ((by dsimp only [C]; linarith [hδ] : _ ≤ C * δ).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [phi4R2Cubic3, hL.limUnder_eq]

/-- `torusCubicSq` converges along `phi4R2Subseq` to `phi4R2CubicSq` for ALL `f : TestFnR2`. -/
theorem tendsto_torusCubicSq_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f : TestFnR2) :
    Tendsto (fun j => torusCubicSq (phi4R2Subseq m hm lam hlam j) hm hlam f) atTop
      (nhds (phi4R2CubicSq m hm lam hlam f)) := by
  have hspec := Classical.choose_spec (exists_phi4R2Subseq m hm lam hlam)
  have hcauchy : CauchySeq (fun j => torusCubicSq (phi4R2Subseq m hm lam hlam j) hm hlam f) := by
    refine cauchySeq_of_dense_approx fun ε hε => ?_
    let R := max 1 f.suppRadius
    have hf : f.SupportedIn R := supportedIn_mono' (le_max_right _ _) f.supportedIn_suppRadius
    let C : ℝ := cubicMomentConst m lam (R + 1) 2 * (2 * f.supNorm + 1) + 1
    have hC : 0 < C := by
      have : 0 ≤ cubicMomentConst m lam (R + 1) 2 * (2 * f.supNorm + 1) :=
        mul_nonneg (cubicMomentConst_nonneg _ _ _ _) (by linarith [f.supNorm_nonneg])
      linarith
    let δ : ℝ := min 1 (ε / C)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    obtain ⟨i₁, hi₁_s, hi₁_n⟩ := exists_denseTestFnR2_near hf hδ
    refine ⟨fun j => torusCubicSq (phi4R2Subseq m hm lam hlam j) hm hlam (denseTestFnR2 i₁),
      hspec.2.2.2.2 i₁, 2 * (R + 1) + 2, fun j hj => ?_⟩
    have hk : 2 * (R + 1) + 2 ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
      hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)
    have hsn1 : (denseTestFnR2 i₁).supNorm ≤ f.supNorm + 1 := by
      have := supNorm_of_sub_le hi₁_n; linarith [min_le_left (1 : ℝ) (ε / C)]
    have hlip := torusCubicSq_sub_abs_le (by omega : 1 ≤ R + 1) hk hm hlam f (denseTestFnR2 i₁)
      (supportedIn_mono' (by omega) hf) hi₁_s
    have hb := mul_le_mul_of_nonneg_left (mul_le_mul hi₁_n (by linarith : f.supNorm + (denseTestFnR2 i₁).supNorm ≤ 2 * f.supNorm + 1)
      (by linarith [f.supNorm_nonneg, (denseTestFnR2 i₁).supNorm_nonneg]) hδ.le) (cubicMomentConst_nonneg m lam (R + 1) 2)
    exact hlip.trans ((by dsimp only [C]; nlinarith [hδ] : _ ≤ C * δ).trans
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_eq (mul_div_cancel₀ ε hC.ne')))
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [phi4R2CubicSq, hL.limUnder_eq]

end

end EverythingIsALie.Bridge.Phi42D
