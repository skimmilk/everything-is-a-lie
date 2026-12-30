/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.LocalLinearization

/-!
# Generic Transversely Self-Intersecting `C¹` Loops and Admissible Phase Shifts

Defines `GenericImmersedC1Loop` — a `1`-periodic regular `C¹` closed loop in `ℝ²` with continuous
everywhere-nonvanishing velocity (including at closure `γ'(0) = γ'(1) ≠ 0`), finitely many
pairwise transverse self-crossings (`cross2 (vel t₁) (vel t₂) ≠ 0`), and no triple points — and
proves Pigeonhole existence of admissible uniform-grid phase shifts (`exists_admissible_shift`)
whose vertices stay separated by `≥ c_gap / n` from every crossing parameter.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-- A generic transversely self-intersecting `1`-periodic regular `C¹` closed loop in `ℝ²`
with continuous everywhere-nonvanishing velocity (including at closure `vel 0 = vel 1 ≠ 0`),
finitely many pairwise transverse crossings, and no triple points. -/
structure GenericImmersedC1Loop extends RegularC1ClosedCurve where
  /-- Finite list of transverse self-crossing parameter pairs `(t₁, t₂)` with `0 ≤ t₁ < t₂ < 1`. -/
  crossings : List (ℝ × ℝ)
  /-- Every listed crossing satisfies `0 ≤ t₁ < t₂ < 1`, `pos t₁ = pos t₂`, and transverse
  velocities `cross2 (vel t₁) (vel t₂) ≠ 0`. -/
  crossings_spec : ∀ c ∈ crossings,
    0 ≤ c.1 ∧ c.1 < c.2 ∧ c.2 < 1 ∧
    pos c.1 = pos c.2 ∧
    cross2 (vel c.1) (vel c.2) ≠ 0
  /-- All `2 * crossings.length` crossing parameters are pairwise distinct (ruling out triple
  points and duplicate crossings). -/
  crossingParams_nodup : (crossings.flatMap fun c => [c.1, c.2]).Nodup
  /-- Completeness: every self-intersection `pos s = pos t` with `0 ≤ s < t < 1` is listed. -/
  selfIntersections_complete : ∀ {s t : ℝ},
    0 ≤ s → s < t → t < 1 → pos s = pos t → (s, t) ∈ crossings

namespace GenericImmersedC1Loop

variable (γ : GenericImmersedC1Loop)

/-- List of all `2 * crossings.length` crossing parameters in `[0, 1)`. -/
def crossingParams : List ℝ :=
  γ.crossings.flatMap fun c => [c.1, c.2]

lemma mem_crossingParams_iff (t : ℝ) :
    t ∈ γ.crossingParams ↔ ∃ c ∈ γ.crossings, t = c.1 ∨ t = c.2 := by
  simp [crossingParams]

lemma crossingParams_mem_Ico {t : ℝ} (ht : t ∈ γ.crossingParams) : 0 ≤ t ∧ t < 1 := by
  rcases (γ.mem_crossingParams_iff t).mp ht with ⟨c, hc, rfl | rfl⟩
  · have h := γ.crossings_spec c hc; exact ⟨h.1, h.2.1.trans h.2.2.1⟩
  · have h := γ.crossings_spec c hc; exact ⟨h.1.trans h.2.1.le, h.2.2.1⟩

lemma crossings_fst_nodup : (γ.crossings.map Prod.fst).Nodup := by
  have hsub : ∀ l : List (ℝ × ℝ), List.Sublist (l.map Prod.fst) (l.flatMap fun d => [d.1, d.2]) := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons d.1 (List.Sublist.cons d.2 ih)
  exact γ.crossingParams_nodup.sublist (hsub γ.crossings)

lemma crossings_snd_nodup : (γ.crossings.map Prod.snd).Nodup := by
  have hsub : ∀ l : List (ℝ × ℝ), List.Sublist (l.map Prod.snd) (l.flatMap fun d => [d.1, d.2]) := by
    intro l; induction l with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Sublist.cons d.1 (List.Sublist.cons_cons d.2 ih)
  exact γ.crossingParams_nodup.sublist (hsub γ.crossings)

lemma crossings_nodup : γ.crossings.Nodup := γ.crossings_fst_nodup.of_map Prod.fst

lemma crossings_fst_inj {a b : ℝ × ℝ} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings)
    (h : a.1 = b.1) : a = b :=
  (List.nodup_map_iff_inj_on γ.crossings_nodup).mp γ.crossings_fst_nodup a ha b hb h

lemma crossings_snd_inj {a b : ℝ × ℝ} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings)
    (h : a.2 = b.2) : a = b :=
  (List.nodup_map_iff_inj_on γ.crossings_nodup).mp γ.crossings_snd_nodup a ha b hb h

lemma crossings_fst_ne_snd {a b : ℝ × ℝ} (ha : a ∈ γ.crossings) (hb : b ∈ γ.crossings) :
    a.1 ≠ b.2 := by
  have hgen : ∀ l : List (ℝ × ℝ), (l.flatMap fun d => [d.1, d.2]).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.2 := by
    intro l; induction l with
    | nil => intro _ x hx; cases hx
    | cons d ds ih =>
      intro hnd x hx y hy heq
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.mem_flatMap, not_or, not_exists, not_and] at hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · exact hnd.1.1 heq
      · exact (hnd.1.2 y hy').2.1 heq
      · exact (hnd.2.1 x hx').1 heq.symm
      · exact ih hnd.2.2 x hx' y hy' heq
  exact hgen γ.crossings γ.crossingParams_nodup a ha b hb

lemma crossingParams_length : γ.crossingParams.length = 2 * γ.crossings.length := by
  have hgen : ∀ l : List (ℝ × ℝ), (l.flatMap fun c => [c.1, c.2]).length = 2 * l.length := by
    intro l; induction l with
    | nil => simp
    | cons c cs ih => simp [List.flatMap_cons, ih]; omega
  exact hgen γ.crossings

lemma exists_list_pos_lower_bound {α : Type*} (l : List α) (f : α → ℝ)
    (hpos : ∀ a ∈ l, 0 < f a) : ∃ m : ℝ, 0 < m ∧ ∀ a ∈ l, m ≤ f a := by
  induction l with
  | nil => exact ⟨1, zero_lt_one, fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨m, hm, hle⟩ := ih fun a ha => hpos a (List.mem_cons_of_mem x ha)
    refine ⟨min (f x) m, lt_min (hpos x (List.mem_cons_self ..)) hm, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle a hxs)

/-- **Global Separation Outside Crossing Windows:**
for every `δ > 0`, there exists `η > 0` such that any two parameters `x, y : ℝ` with
`circDist x y ≥ δ` that do not simultaneously lie in a matching `δ`-window around some
crossing pair `c ∈ γ.crossings` satisfy `dist (γ.pos x) (γ.pos y) ≥ η`. -/
theorem exists_global_sep_outside_crossings {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℝ,
      δ ≤ circDist x y →
      (∀ c ∈ γ.crossings,
        (δ ≤ circDist x c.1 ∨ δ ≤ circDist y c.2) ∧
        (δ ≤ circDist x c.2 ∨ δ ≤ circDist y c.1)) →
      η ≤ dist (γ.pos x) (γ.pos y) := by
  let S : Set (ℝ × ℝ) :=
    { p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      δ ≤ circDist p.1 p.2 ∧
      ∀ c ∈ γ.crossings,
        (δ ≤ circDist p.1 c.1 ∨ δ ≤ circDist p.2 c.2) ∧
        (δ ≤ circDist p.1 c.2 ∨ δ ≤ circDist p.2 c.1) }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 } :=
      isClosed_Icc.preimage continuous_fst
    have h2 : IsClosed { p : ℝ × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1 } :=
      isClosed_Icc.preimage continuous_snd
    have h3 : IsClosed { p : ℝ × ℝ | δ ≤ circDist p.1 p.2 } :=
      isClosed_le continuous_const (continuous_circDist.comp (continuous_fst.prodMk continuous_snd))
    have h4 : IsClosed { p : ℝ × ℝ | ∀ c ∈ γ.crossings,
        (δ ≤ circDist p.1 c.1 ∨ δ ≤ circDist p.2 c.2) ∧
        (δ ≤ circDist p.1 c.2 ∨ δ ≤ circDist p.2 c.1) } := by
      have heq : { p : ℝ × ℝ | ∀ c ∈ γ.crossings,
          (δ ≤ circDist p.1 c.1 ∨ δ ≤ circDist p.2 c.2) ∧
          (δ ≤ circDist p.1 c.2 ∨ δ ≤ circDist p.2 c.1) } =
          ⋂ c ∈ γ.crossings,
            (({ p : ℝ × ℝ | δ ≤ circDist p.1 c.1 } ∪ { p : ℝ × ℝ | δ ≤ circDist p.2 c.2 }) ∩
             ({ p : ℝ × ℝ | δ ≤ circDist p.1 c.2 } ∪ { p : ℝ × ℝ | δ ≤ circDist p.2 c.1 })) := by
        ext p; simp
      rw [heq]
      refine isClosed_biInter fun c _ => IsClosed.inter ?_ ?_
      · exact (isClosed_le continuous_const
          (continuous_circDist.comp (continuous_fst.prodMk continuous_const))).union
          (isClosed_le continuous_const
            (continuous_circDist.comp (continuous_snd.prodMk continuous_const)))
      · exact (isClosed_le continuous_const
          (continuous_circDist.comp (continuous_fst.prodMk continuous_const))).union
          (isClosed_le continuous_const
            (continuous_circDist.comp (continuous_snd.prodMk continuous_const)))
    exact h1.inter (h2.inter (h3.inter h4))
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed fun p hp => ⟨hp.1, hp.2.1⟩
  have hS_ne : ∀ p ∈ S, γ.pos p.1 ≠ γ.pos p.2 := by
    intro p hp hpeq
    set s := Int.fract p.1; set t := Int.fract p.2
    have hxs : p.1 = s + (⌊p.1⌋ : ℤ) := by dsimp only [s]; linarith [Int.fract_add_floor p.1]
    have hyt : p.2 = t + (⌊p.2⌋ : ℤ) := by dsimp only [t]; linarith [Int.fract_add_floor p.2]
    have hst_eq : γ.pos s = γ.pos t := by
      have h1 : γ.pos p.1 = γ.pos s := by rw [hxs, γ.pos_add_int]
      have h2 : γ.pos p.2 = γ.pos t := by rw [hyt, γ.pos_add_int]
      rw [← h1, ← h2, hpeq]
    have hcd_st : circDist s t = circDist p.1 p.2 := by
      rw [hxs, hyt, circDist_add_int_left, circDist_add_int_right]
    have hst_ne : s ≠ t := by
      intro h; rw [h, circDist_self] at hcd_st; linarith only [hδ, hp.2.2.1, hcd_st]
    have hcd_p1s : circDist p.1 s = 0 := by rw [hxs, circDist_add_int_left, circDist_self]
    have hcd_p2t : circDist p.2 t = 0 := by rw [hyt, circDist_add_int_left, circDist_self]
    rcases lt_or_gt_of_ne hst_ne with hlt | hgt
    · have hmem : (s, t) ∈ γ.crossings :=
        γ.selfIntersections_complete (Int.fract_nonneg _) hlt (Int.fract_lt_one _) hst_eq
      have hbad := (hp.2.2.2 (s, t) hmem).1
      rw [hcd_p1s, hcd_p2t] at hbad; rcases hbad with h | h <;> linarith only [h, hδ]
    · have hmem : (t, s) ∈ γ.crossings :=
        γ.selfIntersections_complete (Int.fract_nonneg _) hgt (Int.fract_lt_one _) hst_eq.symm
      have hbad := (hp.2.2.2 (t, s) hmem).2
      rw [hcd_p1s, hcd_p2t] at hbad; rcases hbad with h | h <;> linarith only [h, hδ]
  by_cases hne : S.Nonempty
  · have hcont : Continuous (fun p : ℝ × ℝ => dist (γ.pos p.1) (γ.pos p.2)) :=
      (γ.cont_pos.comp continuous_fst).dist (γ.cont_pos.comp continuous_snd)
    obtain ⟨p₀, hp₀, hmin⟩ := hS_compact.exists_isMinOn hne hcont.continuousOn
    refine ⟨dist (γ.pos p₀.1) (γ.pos p₀.2), dist_pos.mpr (hS_ne p₀ hp₀), fun x y hxy hmiss => ?_⟩
    set s := Int.fract x; set t := Int.fract y
    have hxs : x = s + (⌊x⌋ : ℤ) := by dsimp only [s]; linarith [Int.fract_add_floor x]
    have hyt : y = t + (⌊y⌋ : ℤ) := by dsimp only [t]; linarith [Int.fract_add_floor y]
    have hst_S : (s, t) ∈ S := by
      refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, fun c hc => ?_⟩
      · rwa [hxs, hyt, circDist_add_int_left, circDist_add_int_right] at hxy
      · have hm := hmiss c hc
        rw [hxs, hyt] at hm; simp only [circDist_add_int_left] at hm; exact hm
    rw [hxs, hyt, γ.pos_add_int, γ.pos_add_int]
    exact hmin hst_S
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun x y hxy hmiss => ?_⟩
    exfalso
    set s := Int.fract x; set t := Int.fract y
    have hxs : x = s + (⌊x⌋ : ℤ) := by dsimp only [s]; linarith [Int.fract_add_floor x]
    have hyt : y = t + (⌊y⌋ : ℤ) := by dsimp only [t]; linarith [Int.fract_add_floor y]
    have hst_S : (s, t) ∈ S := by
      refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, fun c hc => ?_⟩
      · rwa [hxs, hyt, circDist_add_int_left, circDist_add_int_right] at hxy
      · have hm := hmiss c hc
        rw [hxs, hyt] at hm; simp only [circDist_add_int_left] at hm; exact hm
    rw [hne] at hst_S; exact hst_S

/-- A phase shift `α : ℝ` is `c_gap`-admissible at mesh size `n` if every uniform grid point
`α + k / n` (`k : ℤ`) stays at distance `≥ c_gap / n` from every crossing parameter. -/
def IsAdmissibleShift (c_gap : ℝ) (n : ℕ) (α : ℝ) : Prop :=
  ∀ t ∈ γ.crossingParams, ∀ k : ℤ, c_gap / (n : ℝ) ≤ |α + (k : ℝ) / (n : ℝ) - t|

lemma isAdmissibleShift_iff_circDist {c_gap : ℝ} {n : ℕ} (hn : 0 < n) (α : ℝ) :
    γ.IsAdmissibleShift c_gap n α ↔
      ∀ t ∈ γ.crossingParams, c_gap ≤ circDist ((n : ℝ) * α) ((n : ℝ) * t) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro h t ht
    obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist ((n : ℝ) * α) ((n : ℝ) * t)
    rw [← hm]
    have h1 := h t ht (-m)
    have hrew : |α + ((-m : ℤ) : ℝ) / (n : ℝ) - t| = |(n : ℝ) * α - (n : ℝ) * t - (m : ℝ)| / (n : ℝ) := by
      push_cast
      have hdiv : |(n : ℝ) * α - (n : ℝ) * t - (m : ℝ)| / (n : ℝ) =
          |((n : ℝ) * α - (n : ℝ) * t - (m : ℝ)) / (n : ℝ)| := by
        rw [abs_div, abs_of_pos hn_rpos]
      rw [hdiv]; congr 1; field_simp [hn_rpos.ne']; ring
    rw [hrew] at h1
    exact (div_le_div_iff_of_pos_right hn_rpos).mp h1
  · intro h t ht k
    have h1 := h t ht
    have h2 : circDist ((n : ℝ) * α) ((n : ℝ) * t) ≤ |(n : ℝ) * α - (n : ℝ) * t - ((-k : ℤ) : ℝ)| :=
      circDist_le_abs_sub_int _ _ (-k)
    have hrew : |α + (k : ℝ) / (n : ℝ) - t| = |(n : ℝ) * α - (n : ℝ) * t - ((-k : ℤ) : ℝ)| / (n : ℝ) := by
      push_cast
      have hdiv : |(n : ℝ) * α - (n : ℝ) * t - (-(k : ℝ))| / (n : ℝ) =
          |((n : ℝ) * α - (n : ℝ) * t - (-(k : ℝ))) / (n : ℝ)| := by
        rw [abs_div, abs_of_pos hn_rpos]
      rw [hdiv]; congr 1; field_simp [hn_rpos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (h1.trans h2) hn_rpos.le

/-- **Pigeonhole Existence of Admissible Phase Shifts:**
for EVERY `n ≥ 1`, there exists `α ∈ [0, 1 / n)` satisfying `IsAdmissibleShift c_gap n α`
with the mesh-independent margin `c_gap = 1 / (2 * (2 * K + 1))`. -/
theorem exists_admissible_shift (n : ℕ) (hn : 0 < n) :
    let c_gap : ℝ := 1 / (2 * ((γ.crossingParams.length + 1 : ℕ) : ℝ))
    0 < c_gap ∧ c_gap ≤ 1 / 2 ∧
    ∃ α : ℝ, 0 ≤ α ∧ α < 1 / (n : ℝ) ∧ γ.IsAdmissibleShift c_gap n α := by
  set M : ℕ := γ.crossingParams.length + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set c_gap : ℝ := 1 / (2 * (M : ℝ))
  have hc_pos : 0 < c_gap := by positivity
  have hc_le : c_gap ≤ 1 / 2 := by
    dsimp only [c_gap]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith only [hM1])
  refine ⟨hc_pos, hc_le, ?_⟩
  let u : Fin M → ℝ := fun j => ((j.1 : ℝ) + 1 / 2) / (M : ℝ)
  have hu_sep : ∀ j₁ j₂ : Fin M, j₁ ≠ j₂ → 1 / (M : ℝ) ≤ circDist (u j₁) (u j₂) := by
    intro j₁ j₂ hne
    obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist (u j₁) (u j₂)
    rw [← hm]
    set d : ℤ := (j₁.1 : ℤ) - (j₂.1 : ℤ) - m * (M : ℤ)
    have hrew : u j₁ - u j₂ - (m : ℝ) = (d : ℝ) / (M : ℝ) := by
      dsimp only [u, d]; push_cast; field_simp [hM_rpos.ne']; ring
    rw [hrew, abs_div, abs_of_pos hM_rpos]
    have hd_ne : d ≠ 0 := by
      intro h0
      have hmod : (j₁.1 : ℤ) ≡ (j₂.1 : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-m, by dsimp only [d] at h0; linarith⟩
      have hnat : j₁.1 % M = j₂.1 % M := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
      rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hnat
      exact hne (Fin.ext hnat)
    have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd_ne
    exact div_le_div_of_nonneg_right h1 hM_rpos.le
  let bad : Finset (Fin M) :=
    Finset.univ.filter fun j => ∃ t ∈ γ.crossingParams, circDist (u j) ((n : ℝ) * t) < c_gap
  have hbad_lt : bad.card < Fintype.card (Fin M) := by
    let f : { j // j ∈ bad } → ℝ := fun j => Classical.choose (Finset.mem_filter.mp j.2).2
    have hf_mem : ∀ j : { j // j ∈ bad }, f j ∈ γ.crossingParams.toFinset := fun j =>
      List.mem_toFinset.mpr (Classical.choose_spec (Finset.mem_filter.mp j.2).2).1
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      by_contra hne
      have hj_ne : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
      have h1 := (Classical.choose_spec (Finset.mem_filter.mp j₁.2).2).2
      have h2 := (Classical.choose_spec (Finset.mem_filter.mp j₂.2).2).2
      change circDist (u j₁.1) ((n : ℝ) * f j₁) < c_gap at h1
      change circDist (u j₂.1) ((n : ℝ) * f j₂) < c_gap at h2
      rw [heq] at h1
      obtain ⟨k₁, hk₁⟩ := exists_int_abs_eq_circDist (u j₁.1) ((n : ℝ) * f j₂)
      obtain ⟨k₂, hk₂⟩ := exists_int_abs_eq_circDist (u j₂.1) ((n : ℝ) * f j₂)
      have htri : circDist (u j₁.1) (u j₂.1) ≤ circDist (u j₁.1) ((n : ℝ) * f j₂) +
          circDist (u j₂.1) ((n : ℝ) * f j₂) := by
        have hle := circDist_le_abs_sub_int (u j₁.1) (u j₂.1) (k₁ - k₂)
        have hrew : u j₁.1 - u j₂.1 - ((k₁ - k₂ : ℤ) : ℝ) =
            (u j₁.1 - (n : ℝ) * f j₂ - (k₁ : ℝ)) - (u j₂.1 - (n : ℝ) * f j₂ - (k₂ : ℝ)) := by
          push_cast; ring
        rw [hrew] at hle
        calc circDist (u j₁.1) (u j₂.1)
            ≤ |(u j₁.1 - (n : ℝ) * f j₂ - (k₁ : ℝ)) - (u j₂.1 - (n : ℝ) * f j₂ - (k₂ : ℝ))| := hle
          _ ≤ |u j₁.1 - (n : ℝ) * f j₂ - (k₁ : ℝ)| + |u j₂.1 - (n : ℝ) * f j₂ - (k₂ : ℝ)| := abs_sub _ _
          _ = _ := by rw [hk₁, hk₂]
      have hsep := hu_sep j₁.1 j₂.1 hj_ne
      have h2c : 2 * c_gap = 1 / (M : ℝ) := by dsimp only [c_gap]; field_simp [hM_rpos.ne']
      linarith only [hsep, htri, h1, h2, h2c]
    have hcard_le : bad.card ≤ γ.crossingParams.toFinset.card := by
      have h1 : (Finset.univ : Finset { j // j ∈ bad }).card ≤ γ.crossingParams.toFinset.card :=
        Finset.card_le_card_of_injOn f (fun j _ => hf_mem j) (fun a _ b _ h => hf_inj h)
      simpa using h1
    have hto_le : γ.crossingParams.toFinset.card ≤ γ.crossingParams.length := List.toFinset_card_le _
    rw [Fintype.card_fin]; omega
  have hne_compl : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle; omega
  obtain ⟨j₀, hj₀⟩ := hne_compl
  have hj₀_not : j₀ ∉ bad := (Finset.mem_sdiff.mp hj₀).2
  have hgood : ∀ t ∈ γ.crossingParams, c_gap ≤ circDist (u j₀) ((n : ℝ) * t) := by
    intro t ht
    by_contra hlt; push Not at hlt
    exact hj₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, t, ht, hlt⟩)
  refine ⟨u j₀ / (n : ℝ), ?_, ?_, ?_⟩
  · have hu_nn : 0 ≤ u j₀ := by dsimp only [u]; positivity
    exact div_nonneg hu_nn hn_rpos.le
  · have hu_lt1 : u j₀ < 1 := by
      dsimp only [u]; rw [div_lt_one hM_rpos]
      have hj_le : (j₀.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j₀.2
      linarith only [hj_le]
    exact div_lt_div_of_pos_right hu_lt1 hn_rpos
  · rw [γ.isAdmissibleShift_iff_circDist hn]
    intro t ht
    have hmul : (n : ℝ) * (u j₀ / (n : ℝ)) = u j₀ := mul_div_cancel₀ _ hn_rpos.ne'
    rw [hmul]; exact hgood t ht

/-- Unique segment index `k : Fin n` whose parameter interval `[α + k/n, α + (k+1)/n)` contains
`t` modulo `1`. -/
def segIdx (α : ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) : Fin n :=
  ⟨Int.toNat (⌊(n : ℝ) * Int.fract (t - α)⌋), by
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h0 : 0 ≤ (n : ℝ) * Int.fract (t - α) := mul_nonneg hn_rpos.le (Int.fract_nonneg _)
    have hlt : (n : ℝ) * Int.fract (t - α) < (n : ℝ) := by
      simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one (t - α)) hn_rpos
    have hfl_nn : 0 ≤ ⌊(n : ℝ) * Int.fract (t - α)⌋ := Int.floor_nonneg.mpr h0
    have hfl_lt : ⌊(n : ℝ) * Int.fract (t - α)⌋ < (n : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt)
    omega⟩

/-- Exact characterization of `segIdx α hn t`: there is an integer `m` such that the lifted
parameter `a = α + (segIdx α hn t)/n + m` satisfies `a ≤ t < a + 1/n`. -/
lemma segIdx_spec (α : ℝ) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ∃ m : ℤ,
      let k := segIdx α hn t
      let a := α + (k.1 : ℝ) / (n : ℝ) + (m : ℝ)
      a ≤ t ∧ t < a + 1 / (n : ℝ) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let k := segIdx α hn t
  have h0 : 0 ≤ (n : ℝ) * Int.fract (t - α) := mul_nonneg hn_rpos.le (Int.fract_nonneg _)
  have hk_cast : (k.1 : ℝ) = (⌊(n : ℝ) * Int.fract (t - α)⌋ : ℝ) := by
    dsimp only [k, segIdx]
    exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr h0)
  refine ⟨⌊t - α⌋, ?_, ?_⟩
  · have hle : (k.1 : ℝ) ≤ (n : ℝ) * Int.fract (t - α) := by
      rw [hk_cast]; exact Int.floor_le _
    have hdiv : (k.1 : ℝ) / (n : ℝ) ≤ Int.fract (t - α) := (div_le_iff₀ hn_rpos).mpr (by linarith only [hle])
    have hfr : Int.fract (t - α) = t - α - (⌊t - α⌋ : ℝ) := rfl
    linarith only [hdiv, hfr]
  · have hlt : (n : ℝ) * Int.fract (t - α) < (k.1 : ℝ) + 1 := by
      rw [hk_cast]; exact Int.lt_floor_add_one _
    have hdiv : Int.fract (t - α) < ((k.1 : ℝ) + 1) / (n : ℝ) := (lt_div_iff₀ hn_rpos).mpr (by linarith only [hlt])
    have hfr : Int.fract (t - α) = t - α - (⌊t - α⌋ : ℝ) := rfl
    linarith only [hdiv, hfr, show ((k.1 : ℝ) + 1) / (n : ℝ) = (k.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) by ring]

/-- Uniqueness of `segIdx`: if `a = α + i/n + m` satisfies `a ≤ t < a + 1/n`, then `i = segIdx α hn t`. -/
lemma eq_segIdx_of_mem {α t : ℝ} {n : ℕ} (hn : 0 < n) {i : Fin n} {m : ℤ}
    (hlo : α + (i.1 : ℝ) / (n : ℝ) + (m : ℝ) ≤ t)
    (hhi : t < α + (i.1 : ℝ) / (n : ℝ) + (m : ℝ) + 1 / (n : ℝ)) :
    i = segIdx α hn t := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨m', hlo', hhi'⟩ := segIdx_spec α hn t
  set j := segIdx α hn t
  set d : ℤ := (i.1 : ℤ) - (j.1 : ℤ) + (m - m') * (n : ℤ)
  have hdiff : (d : ℝ) / (n : ℝ) =
      (α + (i.1 : ℝ) / (n : ℝ) + (m : ℝ)) - (α + (j.1 : ℝ) / (n : ℝ) + (m' : ℝ)) := by
    dsimp only [d]; push_cast; field_simp [hn_rpos.ne']; ring
  have hlt1 : |(d : ℝ) / (n : ℝ)| < 1 / (n : ℝ) := by
    rw [hdiff, abs_lt]; exact ⟨by linarith only [hhi, hlo'], by linarith only [hlo, hhi']⟩
  rw [abs_div, abs_of_pos hn_rpos] at hlt1
  have hd_abs : |(d : ℝ)| < 1 := (div_lt_div_iff_of_pos_right hn_rpos).mp hlt1
  have hd0 : d = 0 := by
    have h1 : |d| < 1 := by exact_mod_cast hd_abs
    exact abs_lt.mp h1 |> fun ⟨ha, hb⟩ => by omega
  have hmod : (i.1 : ℤ) ≡ (j.1 : ℤ) [ZMOD (n : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨m - m', by dsimp only [d] at hd0; linarith⟩
  have hnat : i.1 % n = j.1 % n := Int.ofNat.inj (by simpa [Int.ModEq] using hmod)
  rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hnat
  exact Fin.ext hnat

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
