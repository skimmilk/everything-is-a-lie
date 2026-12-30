/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Regular `C¹` Periodic Closed Curves, Inscribed Polygons, and Shoelace Convergence

Provides the analytic foundations for inscribed-polygon approximation of closed regular `C¹`
curves in `ℝ²`:

1. **Regular `C¹` Periodic Curves (`RegularC1ClosedCurve`):**
   `1`-periodic `C¹` curves `γ : ℝ → ℝ²` with continuous everywhere-nonvanishing velocity `γ'`.
   Proves `1`-periodicity of `γ'`, uniform positive speed bounds `0 < v_min ≤ ‖γ'‖ ≤ v_max`,
   uniform continuity of `γ'` on `ℝ`, and Mean Value Theorem chord-linearization bounds.
2. **Circular Parameter Distance (`circDist`):**
   `1`-Lipschitz distance on `ℝ / ℤ` with exact integer-shift attainment.
3. **Inscribed Polygons and Quantitative `O(1/n)` Area Convergence:**
   defines `inscribedPolygonShift γ α n`, `inscribedPolygon γ n`, `polyShoelaceArea`, and
   `curvedSignedArea γ := (1/2) ∫₀¹ cross2 (γ t) (γ' t) dt`, and proves the explicit `O(1/n)`
   error bound `|polyShoelaceArea (inscribedPolygonShift γ α n) - curvedSignedArea γ| ≤ C / n`
   together with its sub-arc generalization.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Elementary 2D Squared Norm and Circular Parameter Distance -/

/-- Squared Euclidean norm `v₁² + v₂²` in `ℝ²`. -/
def normSq2 (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

lemma normSq2_nonneg (v : ℝ × ℝ) : 0 ≤ normSq2 v := by unfold normSq2; positivity

lemma normSq2_pos_iff (v : ℝ × ℝ) : 0 < normSq2 v ↔ v ≠ (0, 0) := by
  unfold normSq2
  constructor
  · rintro h rfl; norm_num at h
  · intro hne
    have hge : 0 ≤ v.1 ^ 2 + v.2 ^ 2 := by positivity
    rcases eq_or_lt_of_le hge with h0 | hpos
    · exfalso; apply hne
      exact Prod.ext
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
    · exact hpos

lemma abs_fst_le_of_normSq2_le {v : ℝ × ℝ} {M : ℝ} (hM : 0 ≤ M) (h : normSq2 v ≤ M ^ 2) :
    |v.1| ≤ M := by
  unfold normSq2 at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.2]) hM)

lemma abs_snd_le_of_normSq2_le {v : ℝ × ℝ} {M : ℝ} (hM : 0 ≤ M) (h : normSq2 v ≤ M ^ 2) :
    |v.2| ≤ M := by
  unfold normSq2 at h
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg v.1]) hM)

/-- Circular parameter distance on `ℝ / ℤ`, equal to `min (fract (s - t)) (1 - fract (s - t))`. -/
def circDist (s t : ℝ) : ℝ :=
  min (Int.fract (s - t)) (1 - Int.fract (s - t))

lemma circDist_nonneg (s t : ℝ) : 0 ≤ circDist s t := by
  unfold circDist
  exact le_min (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (s - t)])

lemma circDist_le_half (s t : ℝ) : circDist s t ≤ 1 / 2 := by
  unfold circDist
  rcases le_total (Int.fract (s - t)) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

lemma exists_int_abs_eq_circDist (s t : ℝ) :
    ∃ k : ℤ, |s - t - (k : ℝ)| = circDist s t := by
  unfold circDist
  set u := Int.fract (s - t)
  have hu0 : 0 ≤ u := Int.fract_nonneg (s - t)
  have hu1 : u < 1 := Int.fract_lt_one (s - t)
  have hdef : s - t - (⌊s - t⌋ : ℝ) = u := rfl
  rcases le_total u (1 - u) with h | h
  · refine ⟨⌊s - t⌋, ?_⟩
    rw [min_eq_left h, hdef, abs_of_nonneg hu0]
  · refine ⟨⌊s - t⌋ + 1, ?_⟩
    rw [min_eq_right h]
    have hsub : s - t - ((⌊s - t⌋ + 1 : ℤ) : ℝ) = -(1 - u) := by
      push_cast; linarith [hdef]
    rw [hsub, abs_neg, abs_of_nonneg (by linarith)]

lemma circDist_le_abs_sub_int (s t : ℝ) (k : ℤ) :
    circDist s t ≤ |s - t - (k : ℝ)| := by
  unfold circDist
  set m : ℤ := ⌊s - t⌋
  set u := Int.fract (s - t)
  have hu0 : 0 ≤ u := Int.fract_nonneg (s - t)
  have hu1 : u < 1 := Int.fract_lt_one (s - t)
  have hdef : s - t = (m : ℝ) + u := by
    have : u = s - t - (m : ℝ) := rfl; linarith
  by_cases hkm : k ≤ m
  · have hdiff : (0 : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
      have : (k : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr hkm; linarith
    have hge : u ≤ |s - t - (k : ℝ)| := by
      rw [hdef, abs_of_nonneg (by linarith)]; linarith
    exact (min_le_left _ _).trans hge
  · have hkm1 : m + 1 ≤ k := by omega
    have hdiff : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkm1
    have hge : 1 - u ≤ |s - t - (k : ℝ)| := by
      rw [hdef, abs_of_nonpos (by linarith)]; linarith
    exact (min_le_right _ _).trans hge

lemma circDist_symm (s t : ℝ) : circDist s t = circDist t s := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist t s
    calc circDist s t ≤ |s - t - ((-k : ℤ) : ℝ)| := circDist_le_abs_sub_int s t (-k)
      _ = |t - s - (k : ℝ)| := by push_cast; rw [← abs_neg]; congr 1; ring
      _ = circDist t s := hk
  · obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist s t
    calc circDist t s ≤ |t - s - ((-k : ℤ) : ℝ)| := circDist_le_abs_sub_int t s (-k)
      _ = |s - t - (k : ℝ)| := by push_cast; rw [← abs_neg]; congr 1; ring
      _ = circDist s t := hk

lemma circDist_self (s : ℝ) : circDist s s = 0 :=
  le_antisymm (by simpa using circDist_le_abs_sub_int s s 0) (circDist_nonneg s s)

lemma circDist_add_int_left (s t : ℝ) (k : ℤ) : circDist (s + k) t = circDist s t := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist s t
    calc circDist (s + k) t ≤ |(s + k) - t - ((m + k : ℤ) : ℝ)| :=
          circDist_le_abs_sub_int (s + k) t (m + k)
      _ = |s - t - (m : ℝ)| := by push_cast; congr 1; ring
      _ = circDist s t := hm
  · obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist (s + k) t
    calc circDist s t ≤ |s - t - ((m - k : ℤ) : ℝ)| :=
          circDist_le_abs_sub_int s t (m - k)
      _ = |(s + k) - t - (m : ℝ)| := by push_cast; congr 1; ring
      _ = circDist (s + k) t := hm

lemma circDist_add_int_right (s t : ℝ) (k : ℤ) : circDist s (t + k) = circDist s t := by
  rw [circDist_symm, circDist_add_int_left, circDist_symm]

lemma abs_circDist_sub_le (s₁ t₁ s₂ t₂ : ℝ) :
    |circDist s₁ t₁ - circDist s₂ t₂| ≤ |s₁ - s₂| + |t₁ - t₂| := by
  have h1 : ∀ a₁ b₁ a₂ b₂ : ℝ, circDist a₁ b₁ - circDist a₂ b₂ ≤ |a₁ - a₂| + |b₁ - b₂| := by
    intro a₁ b₁ a₂ b₂
    obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist a₂ b₂
    have hle := circDist_le_abs_sub_int a₁ b₁ k
    have htri : |a₁ - b₁ - (k : ℝ)| ≤ |a₂ - b₂ - (k : ℝ)| + |a₁ - a₂| + |b₁ - b₂| := by
      have hrew : a₁ - b₁ - (k : ℝ) = (a₂ - b₂ - (k : ℝ)) + (a₁ - a₂) + (b₂ - b₁) := by ring
      rw [hrew]
      calc |(a₂ - b₂ - (k : ℝ)) + (a₁ - a₂) + (b₂ - b₁)|
          ≤ |(a₂ - b₂ - (k : ℝ)) + (a₁ - a₂)| + |b₂ - b₁| := abs_add_le _ _
        _ ≤ |a₂ - b₂ - (k : ℝ)| + |a₁ - a₂| + |b₁ - b₂| := by
            rw [abs_sub_comm b₂ b₁]; linarith [abs_add_le (a₂ - b₂ - (k : ℝ)) (a₁ - a₂)]
    linarith
  exact abs_le.mpr ⟨by linarith [h1 s₂ t₂ s₁ t₁, abs_sub_comm s₂ s₁, abs_sub_comm t₂ t₁],
    h1 s₁ t₁ s₂ t₂⟩

lemma continuous_circDist : Continuous (fun p : ℝ × ℝ => circDist p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by positivity, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have h1 : |q.1 - p.1| < ε / 2 :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  have h2 : |q.2 - p.2| < ε / 2 :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hq)
  linarith [abs_circDist_sub_le q.1 q.2 p.1 p.2]

lemma circDist_eq_zero_iff (s t : ℝ) : circDist s t = 0 ↔ ∃ k : ℤ, s = t + k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_int_abs_eq_circDist s t
    rw [h, abs_eq_zero] at hk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    rw [circDist_add_int_left, circDist_self]

/-! ### 2. Regular `C¹` Periodic Closed Curves and Uniform Estimates -/

/-- A `1`-periodic regular `C¹` closed curve in `ℝ²` with continuous everywhere-nonvanishing
velocity. -/
structure RegularC1ClosedCurve where
  pos : ℝ → ℝ × ℝ
  vel : ℝ → ℝ × ℝ
  periodic : ∀ t : ℝ, pos (t + 1) = pos t
  hasDeriv : ∀ t : ℝ,
    HasDerivAt (fun s => (pos s).1) (vel t).1 t ∧
    HasDerivAt (fun s => (pos s).2) (vel t).2 t
  cont_vel : Continuous vel
  vel_ne_zero : ∀ t : ℝ, vel t ≠ (0, 0)

namespace RegularC1ClosedCurve

variable (γ : RegularC1ClosedCurve)

lemma vel_periodic (t : ℝ) : γ.vel (t + 1) = γ.vel t := by
  have h1 : HasDerivAt (fun s => (γ.pos (s + 1)).1) (γ.vel (t + 1)).1 t := by
    have hs : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    exact ((γ.hasDeriv (t + 1)).1.comp t hs).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun s => (γ.pos (s + 1)).2) (γ.vel (t + 1)).2 t := by
    have hs : HasDerivAt (fun s : ℝ => s + 1) 1 t := (hasDerivAt_id t).add_const 1
    exact ((γ.hasDeriv (t + 1)).2.comp t hs).congr_deriv (mul_one _)
  have h1' : HasDerivAt (fun s => (γ.pos (s + 1)).1) (γ.vel t).1 t := by
    simpa only [γ.periodic] using (γ.hasDeriv t).1
  have h2' : HasDerivAt (fun s => (γ.pos (s + 1)).2) (γ.vel t).2 t := by
    simpa only [γ.periodic] using (γ.hasDeriv t).2
  exact Prod.ext (h1.unique h1') (h2.unique h2')

lemma pos_add_int (t : ℝ) (k : ℤ) : γ.pos (t + (k : ℝ)) = γ.pos t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
      γ.periodic, ih]
  | pred n ih =>
    have hstep := γ.periodic (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring] at hstep
    exact hstep.symm.trans ih

lemma vel_add_int (t : ℝ) (k : ℤ) : γ.vel (t + (k : ℝ)) = γ.vel t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + (((n : ℤ) + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
      γ.vel_periodic, ih]
  | pred n ih =>
    have hstep := γ.vel_periodic (t + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring] at hstep
    exact hstep.symm.trans ih

lemma cont_pos : Continuous γ.pos := by
  have h1 : Continuous (fun s => (γ.pos s).1) :=
    continuous_iff_continuousAt.mpr fun t => (γ.hasDeriv t).1.continuousAt
  have h2 : Continuous (fun s => (γ.pos s).2) :=
    continuous_iff_continuousAt.mpr fun t => (γ.hasDeriv t).2.continuousAt
  exact h1.prodMk h2

/-- Compactness bounds on speed: `0 < v_min ≤ v_max` with `v_min² ≤ normSq2 (vel t) ≤ v_max²`
for all `t ∈ ℝ`. -/
lemma exists_vel_bounds :
    ∃ v_min v_max : ℝ, 0 < v_min ∧ v_min ≤ v_max ∧
      ∀ t : ℝ, v_min ^ 2 ≤ normSq2 (γ.vel t) ∧ normSq2 (γ.vel t) ≤ v_max ^ 2 := by
  have hcont : Continuous (fun t => normSq2 (γ.vel t)) := by
    unfold normSq2
    exact ((continuous_fst.comp γ.cont_vel).pow 2).add ((continuous_snd.comp γ.cont_vel).pow 2)
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  obtain ⟨t_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn
  have hmin_pos : 0 < normSq2 (γ.vel t_min) := (normSq2_pos_iff _).mpr (γ.vel_ne_zero t_min)
  have hle_mm : normSq2 (γ.vel t_min) ≤ normSq2 (γ.vel t_max) := hmin ht_max
  refine ⟨Real.sqrt (normSq2 (γ.vel t_min)), Real.sqrt (normSq2 (γ.vel t_max)),
    Real.sqrt_pos.mpr hmin_pos, Real.sqrt_le_sqrt hle_mm, fun t => ?_⟩
  have hfr_mem : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hvel_eq : γ.vel t = γ.vel (Int.fract t) := by
    have : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
    conv_lhs => rw [this, γ.vel_add_int]
  rw [hvel_eq, Real.sq_sqrt hmin_pos.le, Real.sq_sqrt (hmin_pos.le.trans hle_mm)]
  exact ⟨hmin hfr_mem, hmax hfr_mem⟩

/-- Uniform continuity of `γ.vel` on all of `ℝ` (by `1`-periodicity + compactness of `[-1, 2]`). -/
lemma uniformContinuous_vel :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s t : ℝ, |s - t| < δ →
        |(γ.vel s).1 - (γ.vel t).1| < ε ∧ |(γ.vel s).2 - (γ.vel t).2| < ε := by
  intro ε hε
  have huc : UniformContinuousOn γ.vel (Set.Icc (-1 : ℝ) 2) :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous γ.cont_vel.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₀, hδ₀, hdist⟩ := huc ε hε
  refine ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), min_le_right _ _, fun s t hst => ?_⟩
  let m : ℤ := ⌊t⌋
  let t' := t - (m : ℝ)
  let s' := s - (m : ℝ)
  have ht'_mem : t' ∈ Set.Icc (-1 : ℝ) 2 := by
    have h1 : 0 ≤ t' := Int.fract_nonneg t
    have h2 : t' < 1 := Int.fract_lt_one t
    exact ⟨by linarith, by linarith⟩
  have hst_half : |s - t| < 1 / 2 := lt_of_lt_of_le hst (min_le_right _ _)
  have hs'_mem : s' ∈ Set.Icc (-1 : ℝ) 2 := by
    have h1 : 0 ≤ t' := Int.fract_nonneg t
    have h2 : t' < 1 := Int.fract_lt_one t
    have hdiff : |s' - t'| < 1 / 2 := by
      have : s' - t' = s - t := by dsimp only [s', t']; ring
      rwa [this]
    exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp hdiff).2]⟩
  have hlt_δ₀ : dist s' t' < δ₀ := by
    rw [Real.dist_eq, show s' - t' = s - t by dsimp only [s', t']; ring]
    exact lt_of_lt_of_le hst (min_le_left _ _)
  have hvel_s : γ.vel s = γ.vel s' := by
    have : s = s' + (m : ℝ) := by dsimp only [s']; ring
    conv_lhs => rw [this, γ.vel_add_int]
  have hvel_t : γ.vel t = γ.vel t' := by
    have : t = t' + (m : ℝ) := by dsimp only [t']; ring
    conv_lhs => rw [this, γ.vel_add_int]
  rw [hvel_s, hvel_t]
  have hd := hdist s' hs'_mem t' ht'_mem hlt_δ₀
  rw [Prod.dist_eq, max_lt_iff] at hd
  simpa [Real.dist_eq] using hd

/-- Coordinatewise Mean Value Theorem along any parameter interval `[a, b]`. -/
lemma chord_eq_mvt {a b : ℝ} (hab : a < b) :
    (∃ ξ₁ ∈ Set.Ioo a b, (γ.pos b).1 - (γ.pos a).1 = (b - a) * (γ.vel ξ₁).1) ∧
    (∃ ξ₂ ∈ Set.Ioo a b, (γ.pos b).2 - (γ.pos a).2 = (b - a) * (γ.vel ξ₂).2) := by
  have h1 : ContinuousOn (fun s => (γ.pos s).1) (Set.Icc a b) :=
    (continuous_fst.comp γ.cont_pos).continuousOn
  have h2 : ContinuousOn (fun s => (γ.pos s).2) (Set.Icc a b) :=
    (continuous_snd.comp γ.cont_pos).continuousOn
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_hasDerivAt_eq_slope (fun s => (γ.pos s).1)
    (fun s => (γ.vel s).1) hab h1 (fun x _ => (γ.hasDeriv x).1)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_hasDerivAt_eq_slope (fun s => (γ.pos s).2)
    (fun s => (γ.vel s).2) hab h2 (fun x _ => (γ.hasDeriv x).2)
  have hne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  refine ⟨⟨ξ₁, hξ₁, ?_⟩, ⟨ξ₂, hξ₂, ?_⟩⟩
  · have := (eq_div_iff hne).mp heq₁; linarith
  · have := (eq_div_iff hne).mp heq₂; linarith

/-- Componentwise chord-linearization estimate: if `vel` varies by at most `ε` from `vel t₀`
on `[a, b]`, then `pos b - pos a` equals `(b - a) • vel t₀` up to `(b - a) * ε` in each coordinate. -/
lemma chord_approx {a b t₀ ε : ℝ} (hab : a ≤ b)
    (hvar : ∀ s ∈ Set.Icc a b, |(γ.vel s).1 - (γ.vel t₀).1| ≤ ε ∧ |(γ.vel s).2 - (γ.vel t₀).2| ≤ ε) :
    |((γ.pos b).1 - (γ.pos a).1) - (b - a) * (γ.vel t₀).1| ≤ (b - a) * ε ∧
    |((γ.pos b).2 - (γ.pos a).2) - (b - a) * (γ.vel t₀).2| ≤ (b - a) * ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨⟨ξ₁, hξ₁, heq₁⟩, ⟨ξ₂, hξ₂, heq₂⟩⟩ := γ.chord_eq_mvt hlt
    have h1 := (hvar ξ₁ (Set.Ioo_subset_Icc_self hξ₁)).1
    have h2 := (hvar ξ₂ (Set.Ioo_subset_Icc_self hξ₂)).2
    have hpos : 0 < b - a := sub_pos.mpr hlt
    constructor
    · rw [heq₁, ← mul_sub, abs_mul, abs_of_pos hpos]; exact mul_le_mul_of_nonneg_left h1 hpos.le
    · rw [heq₂, ← mul_sub, abs_mul, abs_of_pos hpos]; exact mul_le_mul_of_nonneg_left h2 hpos.le

/-- Global Lipschitz bound on `γ.pos` from any upper speed bound `v_max`. -/
lemma pos_lip {v_max : ℝ} (hv : 0 ≤ v_max)
    (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2) (a b : ℝ) :
    |(γ.pos b).1 - (γ.pos a).1| ≤ v_max * |b - a| ∧
    |(γ.pos b).2 - (γ.pos a).2| ≤ v_max * |b - a| := by
  have hle : ∀ x y : ℝ, x ≤ y →
      |(γ.pos y).1 - (γ.pos x).1| ≤ v_max * (y - x) ∧
      |(γ.pos y).2 - (γ.pos x).2| ≤ v_max * (y - x) := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨⟨ξ₁, _, heq₁⟩, ⟨ξ₂, _, heq₂⟩⟩ := γ.chord_eq_mvt hlt
      have hpos : 0 < y - x := sub_pos.mpr hlt
      constructor
      · rw [heq₁, abs_mul, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_fst_le_of_normSq2_le hv (hbnd ξ₁)) hpos.le
      · rw [heq₂, abs_mul, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_snd_le_of_normSq2_le hv (hbnd ξ₂)) hpos.le
  rcases le_total a b with hab | hba
  · simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using hle a b hab
  · have h := hle b a hba
    rw [abs_sub_comm (γ.pos b).1, abs_sub_comm (γ.pos b).2, abs_sub_comm b a,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact h

/-! ### 3. Inscribed Polygons and Quantitative `O(1/n)` Shoelace Convergence -/

/-- Uniform inscribed `n`-gon of `γ` with phase shift `α ∈ ℝ`: `P_k = γ(α + k / n)`. -/
def inscribedPolygonShift (α : ℝ) (n : ℕ) : Fin n → ℝ × ℝ :=
  fun k => γ.pos (α + (k.1 : ℝ) / (n : ℝ))

/-- Standard uniform inscribed `n`-gon of `γ` (`α = 0`): `P_k = γ(k / n)`. -/
def inscribedPolygon (n : ℕ) : Fin n → ℝ × ℝ :=
  γ.inscribedPolygonShift 0 n

/-- Signed polygonal shoelace area `(1 / 2) ∑_k cross2 P_k P_{k+1}` of an `n`-gon (`n ≥ 1`). -/
def polyShoelaceArea {n : ℕ} (hn : 0 < n) (P : Fin n → ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin n, cross2 (P k) (P (finNext hn k))

/-- Green's-theorem signed area integral `(1 / 2) ∫_a^b cross2 (γ t) (γ' t) dt` on `[a, b]`. -/
def curvedArcSignedArea (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in a..b, cross2 (γ.pos t) (γ.vel t)

/-- Total Green's-theorem signed area `(1 / 2) ∫_0^1 cross2 (γ t) (γ' t) dt` of `γ`. -/
def curvedSignedArea : ℝ :=
  γ.curvedArcSignedArea 0 1

/-- Exact FTC identity for a single chord:
`cross2 (γ a) (γ b) = ∫_a^b cross2 (γ a) (γ' t) dt`. -/
lemma cross2_chord_eq_integral (a b : ℝ) :
    cross2 (γ.pos a) (γ.pos b) = ∫ t in a..b, cross2 (γ.pos a) (γ.vel t) := by
  have hint1 : IntervalIntegrable (fun t => (γ.vel t).1) volume a b :=
    (continuous_fst.comp γ.cont_vel).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t => (γ.vel t).2) volume a b :=
    (continuous_snd.comp γ.cont_vel).intervalIntegrable a b
  have hftc1 : ∫ t in a..b, (γ.vel t).1 = (γ.pos b).1 - (γ.pos a).1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (γ.hasDeriv x).1) hint1
  have hftc2 : ∫ t in a..b, (γ.vel t).2 = (γ.pos b).2 - (γ.pos a).2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (γ.hasDeriv x).2) hint2
  have hlin : ∫ t in a..b, cross2 (γ.pos a) (γ.vel t) =
      (γ.pos a).1 * (∫ t in a..b, (γ.vel t).2) - (γ.pos a).2 * (∫ t in a..b, (γ.vel t).1) := by
    unfold cross2
    rw [intervalIntegral.integral_sub (hint2.const_mul _) (hint1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hlin, hftc1, hftc2]
  unfold cross2; ring

/-- Single-chord shoelace error bound:
`|cross2 (γ a) (γ b) - ∫_a^b cross2 (γ t) (γ' t) dt| ≤ 2 * v_max² * (b - a)²` for `a ≤ b`. -/
lemma abs_cross2_chord_sub_integral_le {v_max : ℝ} (hv : 0 ≤ v_max)
    (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2) {a b : ℝ} (hab : a ≤ b) :
    |cross2 (γ.pos a) (γ.pos b) - ∫ t in a..b, cross2 (γ.pos t) (γ.vel t)| ≤
      2 * v_max ^ 2 * (b - a) ^ 2 := by
  rw [γ.cross2_chord_eq_integral a b]
  have hintA : IntervalIntegrable (fun t => cross2 (γ.pos a) (γ.vel t)) volume a b := by
    unfold cross2
    exact ((continuous_const.mul (continuous_snd.comp γ.cont_vel)).sub
      (continuous_const.mul (continuous_fst.comp γ.cont_vel))).intervalIntegrable a b
  have hintB : IntervalIntegrable (fun t => cross2 (γ.pos t) (γ.vel t)) volume a b := by
    unfold cross2
    exact (((continuous_fst.comp γ.cont_pos).mul (continuous_snd.comp γ.cont_vel)).sub
      ((continuous_snd.comp γ.cont_pos).mul (continuous_fst.comp γ.cont_vel))).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub hintA hintB]
  have hpt : ∀ t ∈ Set.Icc a b,
      |cross2 (γ.pos a) (γ.vel t) - cross2 (γ.pos t) (γ.vel t)| ≤ 2 * v_max ^ 2 * (b - a) := by
    intro t ht
    have hrew : cross2 (γ.pos a) (γ.vel t) - cross2 (γ.pos t) (γ.vel t) =
        ((γ.pos a).1 - (γ.pos t).1) * (γ.vel t).2 - ((γ.pos a).2 - (γ.pos t).2) * (γ.vel t).1 := by
      unfold cross2; ring
    rw [hrew]
    have hlip := γ.pos_lip hv hbnd t a
    have hta : |a - t| ≤ b - a := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have hv1 : |(γ.vel t).1| ≤ v_max := abs_fst_le_of_normSq2_le hv (hbnd t)
    have hv2 : |(γ.vel t).2| ≤ v_max := abs_snd_le_of_normSq2_le hv (hbnd t)
    have hvsq : 0 ≤ v_max ^ 2 := sq_nonneg v_max
    have hmul_le : v_max * |a - t| * v_max ≤ v_max ^ 2 * (b - a) := by
      have : v_max * |a - t| * v_max = v_max ^ 2 * |a - t| := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hta hvsq
    have h1 : |((γ.pos a).1 - (γ.pos t).1) * (γ.vel t).2| ≤ v_max ^ 2 * (b - a) := by
      rw [abs_mul]
      exact (mul_le_mul hlip.1 hv2 (abs_nonneg _) (mul_nonneg hv (abs_nonneg _))).trans hmul_le
    have h2 : |((γ.pos a).2 - (γ.pos t).2) * (γ.vel t).1| ≤ v_max ^ 2 * (b - a) := by
      rw [abs_mul]
      exact (mul_le_mul hlip.2 hv1 (abs_nonneg _) (mul_nonneg hv (abs_nonneg _))).trans hmul_le
    calc |((γ.pos a).1 - (γ.pos t).1) * (γ.vel t).2 - ((γ.pos a).2 - (γ.pos t).2) * (γ.vel t).1|
        ≤ |((γ.pos a).1 - (γ.pos t).1) * (γ.vel t).2| +
            |((γ.pos a).2 - (γ.pos t).2) * (γ.vel t).1| := abs_sub _ _
      _ ≤ 2 * v_max ^ 2 * (b - a) := by linarith
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (f := fun t => cross2 (γ.pos a) (γ.vel t) - cross2 (γ.pos t) (γ.vel t))
    (C := 2 * v_max ^ 2 * (b - a))
    (fun t ht => by
      have ht' : t ∈ Set.Icc a b := ⟨(Set.uIoc_of_le hab ▸ ht).1.le, (Set.uIoc_of_le hab ▸ ht).2⟩
      simpa [Real.norm_eq_abs] using hpt t ht')
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hnorm
  linarith [show 2 * v_max ^ 2 * (b - a) * (b - a) = 2 * v_max ^ 2 * (b - a) ^ 2 by ring]

/-- Shift invariance of the full-period integral `∫_α^{α+1} cross2 (γ t) (γ' t) dt`. -/
lemma curvedArcSignedArea_shift_unit (α : ℝ) :
    γ.curvedArcSignedArea α (α + 1) = γ.curvedSignedArea := by
  unfold curvedArcSignedArea curvedSignedArea
  congr 1
  have hper : Function.Periodic (fun t => cross2 (γ.pos t) (γ.vel t)) 1 := fun t => by
    simp [γ.periodic t, γ.vel_periodic t]
  have hint : IntervalIntegrable (fun t => cross2 (γ.pos t) (γ.vel t)) volume 0 1 := by
    unfold cross2
    exact (((continuous_fst.comp γ.cont_pos).mul (continuous_snd.comp γ.cont_vel)).sub
      ((continuous_snd.comp γ.cont_pos).mul (continuous_fst.comp γ.cont_vel))).intervalIntegrable 0 1
  simpa using hper.intervalIntegral_add_eq α 0

/-- **Quantitative `O(1/n)` Polygonal Shoelace Area Convergence:**
for EVERY regular `C¹` closed curve `γ`, every phase shift `α ∈ ℝ`, and every `n ≥ 1`,
`|polyShoelaceArea (inscribedPolygonShift γ α n) - curvedSignedArea γ| ≤ v_max² / n`. -/
theorem abs_polyShoelaceArea_sub_curvedSignedArea_le {v_max : ℝ} (hv : 0 ≤ v_max)
    (hbnd : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2) (α : ℝ) {n : ℕ} (hn : 0 < n) :
    |polyShoelaceArea hn (γ.inscribedPolygonShift α n) - γ.curvedSignedArea| ≤
      v_max ^ 2 / (n : ℝ) := by
  rw [← γ.curvedArcSignedArea_shift_unit α]
  unfold polyShoelaceArea curvedArcSignedArea
  let f : ℝ → ℝ := fun t => cross2 (γ.pos t) (γ.vel t)
  let t : ℕ → ℝ := fun k => α + (k : ℝ) / (n : ℝ)
  have hf_cont : Continuous f := by
    unfold f cross2
    exact ((continuous_fst.comp γ.cont_pos).mul (continuous_snd.comp γ.cont_vel)).sub
      ((continuous_snd.comp γ.cont_pos).mul (continuous_fst.comp γ.cont_vel))
  have hsum_int : ∑ k ∈ Finset.range n, ∫ x in t k..t (k + 1), f x = ∫ x in α..(α + 1), f x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := t) (f := f) (μ := volume)
      (fun k _ => hf_cont.intervalIntegrable _ _)
    have ht0 : t 0 = α := by simp [t]
    have htn : t n = α + 1 := by
      dsimp only [t]; rw [div_self (Nat.cast_ne_zero.mpr hn.ne')]
    rwa [ht0, htn] at h
  have hsum_fin : ∑ k : Fin n, cross2 (γ.inscribedPolygonShift α n k)
      (γ.inscribedPolygonShift α n (finNext hn k)) =
      ∑ k ∈ Finset.range n, cross2 (γ.pos (t k)) (γ.pos (t (k + 1))) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => cross2 (γ.pos (t k)) (γ.pos (t (k + 1)))) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [inscribedPolygonShift, t, finNext]
    congr 1
    by_cases hlt : k.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : k.1 + 1 = n := by omega
      rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero,
        div_self (Nat.cast_ne_zero.mpr hn.ne'), γ.periodic]
  rw [hsum_fin, ← hsum_int, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hterm : ∀ k ∈ Finset.range n,
      |cross2 (γ.pos (t k)) (γ.pos (t (k + 1))) - ∫ x in t k..t (k + 1), f x| ≤
        2 * v_max ^ 2 * (1 / (n : ℝ)) ^ 2 := by
    intro k _
    have hdiff : t (k + 1) - t k = 1 / (n : ℝ) := by
      dsimp only [t]; push_cast; ring
    have hle : t k ≤ t (k + 1) := by linarith [hdiff, (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    simpa only [hdiff] using γ.abs_cross2_chord_sub_integral_le hv hbnd hle
  have hsum_le : |∑ k ∈ Finset.range n,
      (cross2 (γ.pos (t k)) (γ.pos (t (k + 1))) - ∫ x in t k..t (k + 1), f x)| ≤
      (n : ℝ) * (2 * v_max ^ 2 * (1 / (n : ℝ)) ^ 2) := by
    calc |∑ k ∈ Finset.range n, _|
        ≤ ∑ k ∈ Finset.range n,
            |cross2 (γ.pos (t k)) (γ.pos (t (k + 1))) - ∫ x in t k..t (k + 1), f x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (2 * v_max ^ 2 * (1 / (n : ℝ)) ^ 2) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * (2 * v_max ^ 2 * (1 / (n : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsimp : (1 / 2 : ℝ) * ((n : ℝ) * (2 * v_max ^ 2 * (1 / (n : ℝ)) ^ 2)) =
      v_max ^ 2 / (n : ℝ) := by
    field_simp [hn_ne]
  nlinarith

/-- Convergence of inscribed polygonal shoelace areas to `curvedSignedArea γ` for any sequence of
phase shifts `α : ℕ → ℝ`. -/
theorem tendsto_inscribedPolygonShift_shoelaceArea (α : ℕ → ℝ) :
    Tendsto (fun n : ℕ => if h : 0 < n then polyShoelaceArea h (γ.inscribedPolygonShift (α n) n) else 0)
      atTop (nhds γ.curvedSignedArea) := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hv_max : 0 ≤ v_max := hv_min.le.trans hv_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (v_max ^ 2 / ε)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn)
  rw [dif_pos hpos, Real.dist_eq]
  have herr := γ.abs_polyShoelaceArea_sub_curvedSignedArea_le hv_max (fun t => (hbnd t).2) (α n) hpos
  have hn_gt : v_max ^ 2 / ε < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
  have hlt : v_max ^ 2 / (n : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hpos)]
    have := (div_lt_iff₀ hε).mp hn_gt
    linarith
  exact herr.trans_lt hlt

/-- Convergence of standard inscribed polygonal shoelace areas (`α = 0`) to `curvedSignedArea γ`. -/
theorem tendsto_inscribedPolygon_shoelaceArea :
    Tendsto (fun n : ℕ => if h : 0 < n then polyShoelaceArea h (γ.inscribedPolygon n) else 0)
      atTop (nhds γ.curvedSignedArea) :=
  γ.tendsto_inscribedPolygonShift_shoelaceArea (fun _ => 0)

end RegularC1ClosedCurve

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
