/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPartition

/-!
# Corner Separating-Hyperplane Geometry, Local Monotonicity, and Global Separation

Establishes the three local-to-global geometric estimates for any `γ : GenericPiecewiseC1Loop`:

1. **Corner Separating Hyperplane (`corner_linear_separation`, `corner_no_foldback`,
   `corner_chords_disjoint`):**
   at every corner `v_k = γ_k(0) = γ_{k-1}(1)`, the non-cusp hypothesis `unitTangent v_out ≠
   unitTangent v_in` implies that the separating normal `n_k := unitTangent v_out - unitTangent v_in`
   satisfies `dot2 n_k v_out > 0` and `dot2 n_k v_in < 0`. Consequently, on a uniform corner
   neighborhood `[0, δ_c]` of piece `k` and `[1 - δ_c, 1]` of piece `k - 1`, chords on piece `k`
   lie strictly in the positive half-space `{p | dot2 (p - v_k) n_k > 0}` (except at `v_k`),
   chords on piece `k - 1` lie strictly in the negative half-space `{p | dot2 (p - v_k) n_k < 0}`
   (except at `v_k`), adjacent corner chords never fold back, and non-incident corner chords are
   completely disjoint.
2. **Within-Piece Local Monotonicity & No-Foldback (`piece_dot2_chord_vel_ge`,
   `piece_adj_chords_dot_neg`, `piece_local_chords_disjoint`):**
   on short sub-intervals of any single `C¹` piece `k`, chords advance strictly in the direction of
   `γ_k'(t₀)`, adjacent chords meet at an obtuse angle (`dot2 < 0`), and non-adjacent local chords
   are disjoint.
3. **Global Separation Outside Corners and Crossings (`exists_global_sep`):**
   for every `δ > 0`, there exists `η > 0` bounding `dist (piecePos k₁ t₁) (piecePos k₂ t₂) ≥ η`
   away from same-piece `δ`-pairs, adjacent-corner `δ`-pairs, and crossing `δ`-windows.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
open SymmetryPhysics.YangMills2D.CurvedC1Approximation

noncomputable section

open Classical

namespace GenericPiecewiseC1Loop

variable (γ : GenericPiecewiseC1Loop)

/-! ### 1. Corner Separating-Hyperplane Geometry -/

/-- Separating normal vector `n_k = unitTangent(v_out) - unitTangent(v_in)` at corner `k`. -/
def cornerSepNormal (k : Fin γ.numPieces) : ℝ × ℝ :=
  sub2 (unitTangent (γ.cornerOutVel k)) (unitTangent (γ.cornerInVel k))

private lemma normSq2_unitTangent {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    normSq2 (unitTangent v) = 1 := by
  have hnv : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr fun h0 =>
    hv (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
      (by simpa [vecToComplex] using congrArg Complex.im h0))
  have hsq : ‖vecToComplex v‖ ^ 2 = normSq2 v := by
    rw [Complex.sq_norm]; simp [Complex.normSq_apply, vecToComplex, normSq2, sq]
  unfold unitTangent normSq2
  have h1 : (v.1 / ‖vecToComplex v‖) ^ 2 + (v.2 / ‖vecToComplex v‖) ^ 2 =
      normSq2 v / ‖vecToComplex v‖ ^ 2 := by unfold normSq2; field_simp [hnv.ne']
  rw [h1, ← hsq, div_self (pow_ne_zero 2 hnv.ne')]

private lemma cornerSep_one_sub_dot_pos (k : Fin γ.numPieces) :
    0 < 1 - dot2 (unitTangent (γ.cornerOutVel k)) (unitTangent (γ.cornerInVel k)) := by
  set u := unitTangent (γ.cornerOutVel k); set w := unitTangent (γ.cornerInVel k)
  have hu1 : normSq2 u = 1 := normSq2_unitTangent (γ.cornerOutVel_ne_zero k)
  have hw1 : normSq2 w = 1 := normSq2_unitTangent (γ.cornerInVel_ne_zero k)
  have hne : sub2 u w ≠ (0, 0) := fun h0 =>
    γ.corner_unitTangent_ne k (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0))
      (sub_eq_zero.mp (congrArg Prod.snd h0)))
  have hdiff_pos : 0 < normSq2 (sub2 u w) := (normSq2_pos_iff _).mpr hne
  have hident : normSq2 (sub2 u w) = normSq2 u + normSq2 w - 2 * dot2 u w := by
    unfold normSq2 sub2 dot2; ring
  linarith only [hdiff_pos, hident, hu1, hw1]

lemma cornerSepNormal_pos_out (k : Fin γ.numPieces) :
    0 < dot2 (γ.cornerSepNormal k) (γ.cornerOutVel k) := by
  set u := unitTangent (γ.cornerOutVel k); set w := unitTangent (γ.cornerInVel k)
  have hu1 : normSq2 u = 1 := normSq2_unitTangent (γ.cornerOutVel_ne_zero k)
  have hnv : 0 < ‖vecToComplex (γ.cornerOutVel k)‖ := norm_pos_iff.mpr fun h0 =>
    γ.cornerOutVel_ne_zero k (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
      (by simpa [vecToComplex] using congrArg Complex.im h0))
  have hv_eq : γ.cornerOutVel k = smul2 ‖vecToComplex (γ.cornerOutVel k)‖ u := by
    ext <;> simp [smul2, u, unitTangent, mul_div_cancel₀ _ hnv.ne']
  have hrew : dot2 (γ.cornerSepNormal k) (γ.cornerOutVel k) =
      (1 - dot2 u w) * ‖vecToComplex (γ.cornerOutVel k)‖ := by
    conv_lhs => rw [hv_eq]
    unfold cornerSepNormal dot2 sub2 smul2
    have h1 : (u.1 - w.1) * (‖vecToComplex (γ.cornerOutVel k)‖ * u.1) +
        (u.2 - w.2) * (‖vecToComplex (γ.cornerOutVel k)‖ * u.2) =
        (normSq2 u - (u.1 * w.1 + u.2 * w.2)) * ‖vecToComplex (γ.cornerOutVel k)‖ := by
      unfold normSq2; ring
    rw [h1, hu1]
  rw [hrew]; exact mul_pos (γ.cornerSep_one_sub_dot_pos k) hnv

lemma cornerSepNormal_neg_in (k : Fin γ.numPieces) :
    dot2 (γ.cornerSepNormal k) (γ.cornerInVel k) < 0 := by
  set u := unitTangent (γ.cornerOutVel k); set w := unitTangent (γ.cornerInVel k)
  have hw1 : normSq2 w = 1 := normSq2_unitTangent (γ.cornerInVel_ne_zero k)
  have hnv : 0 < ‖vecToComplex (γ.cornerInVel k)‖ := norm_pos_iff.mpr fun h0 =>
    γ.cornerInVel_ne_zero k (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
      (by simpa [vecToComplex] using congrArg Complex.im h0))
  have hv_eq : γ.cornerInVel k = smul2 ‖vecToComplex (γ.cornerInVel k)‖ w := by
    ext <;> simp [smul2, w, unitTangent, mul_div_cancel₀ _ hnv.ne']
  have hrew : dot2 (γ.cornerSepNormal k) (γ.cornerInVel k) =
      -(1 - dot2 u w) * ‖vecToComplex (γ.cornerInVel k)‖ := by
    conv_lhs => rw [hv_eq]
    unfold cornerSepNormal dot2 sub2 smul2
    have h1 : (u.1 - w.1) * (‖vecToComplex (γ.cornerInVel k)‖ * w.1) +
        (u.2 - w.2) * (‖vecToComplex (γ.cornerInVel k)‖ * w.2) =
        -((normSq2 w - (u.1 * w.1 + u.2 * w.2)) * ‖vecToComplex (γ.cornerInVel k)‖) := by
      unfold normSq2; ring
    rw [h1, hw1]; ring
  rw [hrew]; nlinarith only [γ.cornerSep_one_sub_dot_pos k, hnv]

lemma cornerSepNormal_coords_le (k : Fin γ.numPieces) :
    |(γ.cornerSepNormal k).1| ≤ 2 ∧ |(γ.cornerSepNormal k).2| ≤ 2 := by
  have hu1 := normSq2_unitTangent (γ.cornerOutVel_ne_zero k)
  have hw1 := normSq2_unitTangent (γ.cornerInVel_ne_zero k)
  have hu_c1 := abs_fst_le_of_normSq2_le zero_le_one (by simpa using hu1.le)
  have hu_c2 := abs_snd_le_of_normSq2_le zero_le_one (by simpa using hu1.le)
  have hw_c1 := abs_fst_le_of_normSq2_le zero_le_one (by simpa using hw1.le)
  have hw_c2 := abs_snd_le_of_normSq2_le zero_le_one (by simpa using hw1.le)
  unfold cornerSepNormal sub2
  exact ⟨(abs_sub _ _).trans (by linarith only [hu_c1, hw_c1]),
    (abs_sub _ _).trans (by linarith only [hu_c2, hw_c2])⟩

/-- **Uniform Corner Linear Separation Theorem:**
there exist `δ_c > 0` (`δ_c ≤ 1/4`) and `c_sep > 0` such that at EVERY corner `k : Fin γ.numPieces`:
- along piece `k` for `0 ≤ t ≤ δ_c`: `c_sep * t ≤ dot2 (cornerSepNormal k) (piecePos k t - corner k)`,
- along piece `k - 1` for `1 - δ_c ≤ s ≤ 1`: `dot2 (cornerSepNormal k) (piecePos (k - 1) s - corner k) ≤ -c_sep * (1 - s)`. -/
theorem exists_corner_linear_separation :
    ∃ δ_c c_sep : ℝ, 0 < δ_c ∧ δ_c ≤ 1 / 4 ∧ 0 < c_sep ∧
      ∀ k : Fin γ.numPieces,
        (∀ t : ℝ, 0 ≤ t → t ≤ δ_c →
          c_sep * t ≤ dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k t) (γ.corner k))) ∧
        (∀ s : ℝ, 1 - δ_c ≤ s → s ≤ 1 →
          dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos (finPrev γ.numPieces_pos k) s) (γ.corner k)) ≤
            -c_sep * (1 - s)) := by
  let k₀ : Fin γ.numPieces := ⟨0, γ.numPieces_pos⟩
  let m_out : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩
    (fun k => dot2 (γ.cornerSepNormal k) (γ.cornerOutVel k))
  let m_in : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩
    (fun k => -dot2 (γ.cornerSepNormal k) (γ.cornerInVel k))
  have hm_out : 0 < m_out := (Finset.lt_inf'_iff _).mpr fun k _ => γ.cornerSepNormal_pos_out k
  have hm_in : 0 < m_in := (Finset.lt_inf'_iff _).mpr fun k _ => neg_pos.mpr (γ.cornerSepNormal_neg_in k)
  let c_sep : ℝ := min m_out m_in / 2
  have hc_pos : 0 < c_sep := by positivity
  obtain ⟨δ_uc, hδ_uc, huc⟩ := γ.uniformContinuous_pieceVel (ε := c_sep / 4) (by positivity)
  let δ_c : ℝ := min δ_uc (1 / 4)
  have hδ_pos : 0 < δ_c := lt_min hδ_uc (by norm_num)
  refine ⟨δ_c, c_sep, hδ_pos, min_le_right _ _, hc_pos, fun k => ⟨?_, ?_⟩⟩
  · intro t ht0 htδ
    have ht1 : t ≤ 1 := htδ.trans ((min_le_right _ _).trans (by norm_num))
    have hch := γ.piece_chord_approx k ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0 (v := γ.cornerOutVel k)
      (ε := c_sep / 4) fun τ hτ => by
        have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans ht1⟩
        have hdiff : |τ - 0| ≤ δ_uc := by
          rw [sub_zero, abs_of_nonneg hτ.1]
          exact hτ.2.trans (htδ.trans (min_le_left _ _))
        have hu := huc k τ 0 hτ01 ⟨le_rfl, zero_le_one⟩ hdiff
        exact ⟨hu.1.le, hu.2.le⟩
    have hn := γ.cornerSepNormal_coords_le k
    set n := γ.cornerSepNormal k
    set e₁ := ((γ.piecePos k t).1 - (γ.corner k).1) - t * (γ.cornerOutVel k).1
    set e₂ := ((γ.piecePos k t).2 - (γ.corner k).2) - t * (γ.cornerOutVel k).2
    have hdecomp : dot2 n (sub2 (γ.piecePos k t) (γ.corner k)) =
        t * dot2 n (γ.cornerOutVel k) + n.1 * e₁ + n.2 * e₂ := by
      unfold dot2 sub2; dsimp only [e₁, e₂, corner]; ring
    have he1 : |n.1 * e₁| ≤ 2 * (t * (c_sep / 4)) := by
      rw [abs_mul]; exact mul_le_mul hn.1 (by simpa [e₁, corner, sub_zero] using hch.1) (abs_nonneg _) zero_le_two
    have he2 : |n.2 * e₂| ≤ 2 * (t * (c_sep / 4)) := by
      rw [abs_mul]; exact mul_le_mul hn.2 (by simpa [e₂, corner, sub_zero] using hch.2) (abs_nonneg _) zero_le_two
    have hmain : 2 * c_sep ≤ dot2 n (γ.cornerOutVel k) := by
      have h1 : m_out ≤ dot2 n (γ.cornerOutVel k) :=
        Finset.inf'_le (fun j => dot2 (γ.cornerSepNormal j) (γ.cornerOutVel j)) (Finset.mem_univ k)
      have h2 : min m_out m_in ≤ m_out := min_le_left _ _
      dsimp only [c_sep]; linarith only [h1, h2]
    have hmul : 2 * c_sep * t ≤ t * dot2 n (γ.cornerOutVel k) := by nlinarith only [hmain, ht0]
    linarith only [hdecomp, (abs_le.mp he1).1, (abs_le.mp he2).1, hmul]
  · intro s hsδ hs1
    set kp := finPrev γ.numPieces_pos k
    have hs0 : 0 ≤ s := by have : δ_c ≤ 1 / 4 := min_le_right _ _; linarith only [hsδ, this]
    have hjoin : γ.piecePos kp 1 = γ.corner k := by
      dsimp only [kp, corner]; rw [γ.piece_join, finNext_finPrev]
    have hch := γ.piece_chord_approx kp ⟨hs0, hs1⟩ ⟨zero_le_one, le_rfl⟩ hs1 (v := γ.pieceVel kp 1)
      (ε := c_sep / 4) fun τ hτ => by
        have hτ01 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.trans hτ.1, hτ.2⟩
        have hdiff : |τ - 1| ≤ δ_uc := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
          have : 1 - τ ≤ δ_c := by linarith only [hτ.1, hsδ]
          exact this.trans (min_le_left _ _)
        have hu := huc kp τ 1 hτ01 ⟨zero_le_one, le_rfl⟩ hdiff
        exact ⟨hu.1.le, hu.2.le⟩
    have hn := γ.cornerSepNormal_coords_le k
    set n := γ.cornerSepNormal k
    set e₁ := ((γ.piecePos kp 1).1 - (γ.piecePos kp s).1) - (1 - s) * (γ.pieceVel kp 1).1
    set e₂ := ((γ.piecePos kp 1).2 - (γ.piecePos kp s).2) - (1 - s) * (γ.pieceVel kp 1).2
    have hdecomp : dot2 n (sub2 (γ.piecePos kp s) (γ.corner k)) =
        (1 - s) * dot2 n (γ.cornerInVel k) - n.1 * e₁ - n.2 * e₂ := by
      rw [← hjoin]; unfold dot2 sub2 cornerInVel; dsimp only [e₁, e₂, kp]; ring
    have he1 : |n.1 * e₁| ≤ 2 * ((1 - s) * (c_sep / 4)) := by
      rw [abs_mul]; exact mul_le_mul hn.1 hch.1 (abs_nonneg _) zero_le_two
    have he2 : |n.2 * e₂| ≤ 2 * ((1 - s) * (c_sep / 4)) := by
      rw [abs_mul]; exact mul_le_mul hn.2 hch.2 (abs_nonneg _) zero_le_two
    have hmain : dot2 n (γ.cornerInVel k) ≤ -(2 * c_sep) := by
      have h1 : m_in ≤ -dot2 n (γ.cornerInVel k) :=
        Finset.inf'_le (fun j => -dot2 (γ.cornerSepNormal j) (γ.cornerInVel j)) (Finset.mem_univ k)
      have h2 : min m_out m_in ≤ m_in := min_le_right _ _
      dsimp only [c_sep]; linarith only [h1, h2]
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    have hmul : (1 - s) * dot2 n (γ.cornerInVel k) ≤ -(2 * c_sep) * (1 - s) := by
      nlinarith only [hmain, h1s]
    linarith only [hdecomp, (abs_le.mp he1).1, (abs_le.mp he2).1, hmul]

/-- **Corner No-Foldback:**
if `dot2 n u > 0` and `dot2 n v < 0`, then `u` and `v` cannot be positively collinear
(`cross2 u v = 0 → dot2 u v < 0`). -/
lemma no_foldback_of_sepNormal {n u v : ℝ × ℝ}
    (hu : 0 < dot2 n u) (hv : dot2 n v < 0) (hcr : cross2 u v = 0) : dot2 u v < 0 := by
  have hu0 : 0 < normSq2 u := by
    by_contra h; push Not at h
    have h0 : u = (0, 0) := by
      by_contra hne; exact absurd ((normSq2_pos_iff u).mpr hne) (not_lt.mpr h)
    rw [h0] at hu; unfold dot2 at hu; linarith
  have hv0 : 0 < normSq2 v := by
    by_contra h; push Not at h
    have h0 : v = (0, 0) := by
      by_contra hne; exact absurd ((normSq2_pos_iff v).mpr hne) (not_lt.mpr h)
    rw [h0] at hv; unfold dot2 at hv; linarith
  have hident : dot2 u v * dot2 n u = normSq2 u * dot2 n v := by
    unfold dot2 normSq2; unfold cross2 at hcr
    linear_combination (n.1 * u.2 - n.2 * u.1) * hcr
  have hneg : dot2 u v * dot2 n u < 0 := by rw [hident]; exact mul_neg_of_pos_of_neg hu0 hv
  nlinarith only [hneg, hu]

/-- **Corner Chords Disjointness:**
under the corner linear separation of `exists_corner_linear_separation`, any point `p` shared by
a chord `[γ_k(a₁), γ_k(b₁)]` (`0 ≤ a₁ < b₁ ≤ δ_c`) and a chord `[γ_{k-1}(a₂), γ_{k-1}(b₂)]`
(`1 - δ_c ≤ a₂ < b₂ ≤ 1`) MUST be the corner vertex `v_k` with `a₁ = 0` and `b₂ = 1`! -/
lemma corner_chords_meet_only_at_corner {δ_c c_sep : ℝ} (hc_pos : 0 < c_sep) (k : Fin γ.numPieces)
    (hout : ∀ t : ℝ, 0 ≤ t → t ≤ δ_c →
      c_sep * t ≤ dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos k t) (γ.corner k)))
    (hin : ∀ s : ℝ, 1 - δ_c ≤ s → s ≤ 1 →
      dot2 (γ.cornerSepNormal k) (sub2 (γ.piecePos (finPrev γ.numPieces_pos k) s) (γ.corner k)) ≤
        -c_sep * (1 - s))
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ δ_c)
    (ha₂ : 1 - δ_c ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1)
    {p : ℝ × ℝ} (hp1 : p ∈ closedSeg (γ.piecePos k a₁) (γ.piecePos k b₁))
    (hp2 : p ∈ closedSeg (γ.piecePos (finPrev γ.numPieces_pos k) a₂)
      (γ.piecePos (finPrev γ.numPieces_pos k) b₂)) :
    a₁ = 0 ∧ b₂ = 1 ∧ p = γ.corner k := by
  set n := γ.cornerSepNormal k
  rcases hp1 with ⟨u, hu, hpu⟩
  rcases hp2 with ⟨v, hv, hpv⟩
  have hlin : ∀ (q₁ q₂ : ℝ × ℝ) (s : ℝ),
      dot2 n (sub2 (segPos q₁ q₂ s) (γ.corner k)) =
        (1 - s) * dot2 n (sub2 q₁ (γ.corner k)) + s * dot2 n (sub2 q₂ (γ.corner k)) := by
    intro q₁ q₂ s; unfold dot2 sub2 segPos; ring
  have hge0 : c_sep * ((1 - u) * a₁ + u * b₁) ≤ dot2 n (sub2 p (γ.corner k)) := by
    rw [← hpu, hlin]
    have h1 := hout a₁ ha₁ (hab₁.le.trans hb₁)
    have h2 := hout b₁ (ha₁.trans hab₁.le) hb₁
    have h1u : 0 ≤ 1 - u := by linarith only [hu.2]
    nlinarith only [h1, h2, h1u, hu.1]
  have hle0 : dot2 n (sub2 p (γ.corner k)) ≤ -c_sep * ((1 - v) * (1 - a₂) + v * (1 - b₂)) := by
    rw [← hpv, hlin]
    have h1 := hin a₂ ha₂ (hab₂.le.trans hb₂)
    have h2 := hin b₂ (ha₂.trans hab₂.le) hb₂
    have h1v : 0 ≤ 1 - v := by linarith only [hv.2]
    nlinarith only [h1, h2, h1v, hv.1]
  have h1u : 0 ≤ 1 - u := by linarith only [hu.2]
  have h1v : 0 ≤ 1 - v := by linarith only [hv.2]
  have hnn1 : 0 ≤ (1 - u) * a₁ + u * b₁ := by nlinarith only [h1u, hu.1, ha₁, hab₁]
  have hnn2 : 0 ≤ (1 - v) * (1 - a₂) + v * (1 - b₂) := by nlinarith only [h1v, hv.1, hb₂, hab₂]
  have hz1 : (1 - u) * a₁ + u * b₁ = 0 := by nlinarith only [hge0, hle0, hc_pos, hnn1, hnn2]
  have hz2 : (1 - v) * (1 - a₂) + v * (1 - b₂) = 0 := by nlinarith only [hge0, hle0, hc_pos, hnn1, hnn2]
  have hu0 : u = 0 := by
    have hb1_pos : 0 < b₁ := by linarith only [ha₁, hab₁]
    nlinarith only [hz1, h1u, hu.1, ha₁, hb1_pos]
  have ha1_0 : a₁ = 0 := by rw [hu0] at hz1; linarith only [hz1]
  have hv1 : v = 1 := by
    have ha2_pos : 0 < 1 - a₂ := by linarith only [hb₂, hab₂]
    nlinarith only [hz2, h1v, hv.1, hb₂, ha2_pos]
  have hb2_1 : b₂ = 1 := by rw [hv1] at hz2; linarith only [hz2]
  refine ⟨ha1_0, hb2_1, ?_⟩
  rw [← hpu, hu0, segPos_zero, ha1_0]; rfl

/-! ### 2. Within-Piece Local Monotonicity and No-Foldback -/

/-- Along any short interval `[a, b] ⊆ [0, 1]` on piece `k` where `pieceVel k` stays within
`v_min² / (16 * v_max)` of `pieceVel k t₀`, the projection onto `pieceVel k t₀` grows with slope
`≥ (3/4) v_min²`. -/
lemma piece_dot2_chord_vel_ge (k : Fin γ.numPieces) {v_min v_max t₀ a b ε : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b)
    (hmin : v_min ^ 2 ≤ normSq2 (γ.pieceVel k t₀)) (hmax : normSq2 (γ.pieceVel k t₀) ≤ v_max ^ 2)
    (hε : ε ≤ v_min ^ 2 / (16 * v_max))
    (hvar : ∀ s ∈ Set.Icc a b,
      |(γ.pieceVel k s).1 - (γ.pieceVel k t₀).1| ≤ ε ∧
      |(γ.pieceVel k s).2 - (γ.pieceVel k t₀).2| ≤ ε) :
    (3 / 4 : ℝ) * v_min ^ 2 * (b - a) ≤ dot2 (sub2 (γ.piecePos k b) (γ.piecePos k a)) (γ.pieceVel k t₀) := by
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have hca := γ.piece_chord_approx k ha hb hab hvar
  have hv1 : |(γ.pieceVel k t₀).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hmax
  have hv2 : |(γ.pieceVel k t₀).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hmax
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hvar a ⟨le_rfl, hab⟩).1
  have herr1 : |(((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * (γ.pieceVel k t₀).1) *
      (γ.pieceVel k t₀).1| ≤ (b - a) * ε * v_max := by
    rw [abs_mul]; exact mul_le_mul hca.1 hv1 (abs_nonneg _) (mul_nonneg hba hε_nn)
  have herr2 : |(((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * (γ.pieceVel k t₀).2) *
      (γ.pieceVel k t₀).2| ≤ (b - a) * ε * v_max := by
    rw [abs_mul]; exact mul_le_mul hca.2 hv2 (abs_nonneg _) (mul_nonneg hba hε_nn)
  have hε_bnd : ε * v_max ≤ v_min ^ 2 / 16 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp hε
    linarith only [h1]
  have hdecomp : dot2 (sub2 (γ.piecePos k b) (γ.piecePos k a)) (γ.pieceVel k t₀) =
      (b - a) * normSq2 (γ.pieceVel k t₀) +
      (((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * (γ.pieceVel k t₀).1) * (γ.pieceVel k t₀).1 +
      (((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * (γ.pieceVel k t₀).2) * (γ.pieceVel k t₀).2 := by
    unfold dot2 sub2 normSq2; ring
  have hmain : (b - a) * v_min ^ 2 ≤ (b - a) * normSq2 (γ.pieceVel k t₀) :=
    mul_le_mul_of_nonneg_left hmin hba
  have herr_sum : (b - a) * (ε * v_max) ≤ (b - a) * (v_min ^ 2 / 16) :=
    mul_le_mul_of_nonneg_left hε_bnd hba
  have hnn : 0 ≤ (b - a) * v_min ^ 2 := mul_nonneg hba (sq_nonneg v_min)
  linarith only [hdecomp, (abs_le.mp herr1).1, (abs_le.mp herr2).1, hmain, herr_sum, hnn,
    show (b - a) * ε * v_max = (b - a) * (ε * v_max) by ring]

/-- Adjacent short chords on a single `C¹` piece `k` (`a < b < c`) meet at an obtuse angle
(`dot2 < 0`), ruling out collinear fold-back automatically. -/
lemma piece_adj_chords_dot_neg (k : Fin γ.numPieces) {v_min v_max a b c ε : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hab : a < b) (hbc : b < c)
    (hmin : v_min ^ 2 ≤ normSq2 (γ.pieceVel k b)) (hmax : normSq2 (γ.pieceVel k b) ≤ v_max ^ 2)
    (hε : ε ≤ v_min ^ 2 / (16 * v_max))
    (hvar : ∀ s ∈ Set.Icc a c,
      |(γ.pieceVel k s).1 - (γ.pieceVel k b).1| ≤ ε ∧
      |(γ.pieceVel k s).2 - (γ.pieceVel k b).2| ≤ ε) :
    dot2 (sub2 (γ.piecePos k c) (γ.piecePos k b)) (sub2 (γ.piecePos k a) (γ.piecePos k b)) < 0 := by
  have hca_cb := γ.piece_chord_approx k hb hc hbc.le (v := γ.pieceVel k b) (ε := ε)
    (fun s hs => hvar s ⟨hab.le.trans hs.1, hs.2⟩)
  have hca_ba := γ.piece_chord_approx k ha hb hab.le (v := γ.pieceVel k b) (ε := ε)
    (fun s hs => hvar s ⟨hs.1, hs.2.trans hbc.le⟩)
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  have hv1 : |(γ.pieceVel k b).1| ≤ v_max := abs_fst_le_of_normSq2_le hv_max.le hmax
  have hv2 : |(γ.pieceVel k b).2| ≤ v_max := abs_snd_le_of_normSq2_le hv_max.le hmax
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hvar b ⟨hab.le, hbc.le⟩).1
  have hε_bnd : ε * v_max ≤ v_min ^ 2 / 16 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * v_max)).mp hε; linarith only [h1]
  have hε_sq : ε ^ 2 ≤ v_min ^ 2 / 16 := by
    have h1 : ε ≤ v_min / 16 := by
      have : v_min ^ 2 / (16 * v_max) ≤ v_min / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hv_min, hv_le]
      exact hε.trans this
    have h2 : ε ≤ v_min := by linarith only [h1, hv_min]
    nlinarith only [h1, h2, hε_nn, hv_min]
  set e1 := ((γ.piecePos k c).1 - (γ.piecePos k b).1) - (c - b) * (γ.pieceVel k b).1
  set e2 := ((γ.piecePos k c).2 - (γ.piecePos k b).2) - (c - b) * (γ.pieceVel k b).2
  set f1 := ((γ.piecePos k b).1 - (γ.piecePos k a).1) - (b - a) * (γ.pieceVel k b).1
  set f2 := ((γ.piecePos k b).2 - (γ.piecePos k a).2) - (b - a) * (γ.pieceVel k b).2
  have hdecomp : dot2 (sub2 (γ.piecePos k c) (γ.piecePos k b)) (sub2 (γ.piecePos k a) (γ.piecePos k b)) =
      -((c - b) * (b - a) * normSq2 (γ.pieceVel k b) +
        (b - a) * (e1 * (γ.pieceVel k b).1 + e2 * (γ.pieceVel k b).2) +
        (c - b) * (f1 * (γ.pieceVel k b).1 + f2 * (γ.pieceVel k b).2) +
        (e1 * f1 + e2 * f2)) := by
    unfold dot2 sub2 normSq2; dsimp only [e1, e2, f1, f2]; ring
  have hcb_p : 0 < c - b := sub_pos.mpr hbc
  have hba_p : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < (c - b) * (b - a) := mul_pos hcb_p hba_p
  have hev1 : |e1 * (γ.pieceVel k b).1| ≤ (c - b) * (ε * v_max) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul hca_cb.1 hv1 (abs_nonneg _) (by positivity)
  have hev2 : |e2 * (γ.pieceVel k b).2| ≤ (c - b) * (ε * v_max) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul hca_cb.2 hv2 (abs_nonneg _) (by positivity)
  have hfv1 : |f1 * (γ.pieceVel k b).1| ≤ (b - a) * (ε * v_max) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul hca_ba.1 hv1 (abs_nonneg _) (by positivity)
  have hfv2 : |f2 * (γ.pieceVel k b).2| ≤ (b - a) * (ε * v_max) := by
    rw [abs_mul, ← mul_assoc]; exact mul_le_mul hca_ba.2 hv2 (abs_nonneg _) (by positivity)
  have hef1 : |e1 * f1| ≤ (c - b) * (b - a) * ε ^ 2 := by
    rw [abs_mul]
    calc |e1| * |f1| ≤ ((c - b) * ε) * ((b - a) * ε) :=
          mul_le_mul hca_cb.1 hca_ba.1 (abs_nonneg _) (by positivity)
      _ = (c - b) * (b - a) * ε ^ 2 := by ring
  have hef2 : |e2 * f2| ≤ (c - b) * (b - a) * ε ^ 2 := by
    rw [abs_mul]
    calc |e2| * |f2| ≤ ((c - b) * ε) * ((b - a) * ε) :=
          mul_le_mul hca_cb.2 hca_ba.2 (abs_nonneg _) (by positivity)
      _ = (c - b) * (b - a) * ε ^ 2 := by ring
  have hmain : (c - b) * (b - a) * v_min ^ 2 ≤ (c - b) * (b - a) * normSq2 (γ.pieceVel k b) :=
    mul_le_mul_of_nonneg_left hmin hp.le
  have h1 : (b - a) * (e1 * (γ.pieceVel k b).1 + e2 * (γ.pieceVel k b).2) ≥
      -(c - b) * (b - a) * (2 * (v_min ^ 2 / 16)) := by
    have hsum : -(2 * ((c - b) * (ε * v_max))) ≤ e1 * (γ.pieceVel k b).1 + e2 * (γ.pieceVel k b).2 := by
      linarith only [(abs_le.mp hev1).1, (abs_le.mp hev2).1]
    have hmul : (c - b) * (b - a) * (ε * v_max) ≤ (c - b) * (b - a) * (v_min ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hε_bnd hp.le
    nlinarith only [hsum, hba_p, hmul]
  have h2 : (c - b) * (f1 * (γ.pieceVel k b).1 + f2 * (γ.pieceVel k b).2) ≥
      -(c - b) * (b - a) * (2 * (v_min ^ 2 / 16)) := by
    have hsum : -(2 * ((b - a) * (ε * v_max))) ≤ f1 * (γ.pieceVel k b).1 + f2 * (γ.pieceVel k b).2 := by
      linarith only [(abs_le.mp hfv1).1, (abs_le.mp hfv2).1]
    have hmul : (c - b) * (b - a) * (ε * v_max) ≤ (c - b) * (b - a) * (v_min ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hε_bnd hp.le
    nlinarith only [hsum, hcb_p, hmul]
  have h3 : e1 * f1 + e2 * f2 ≥ -(c - b) * (b - a) * (2 * (v_min ^ 2 / 16)) := by
    have hsum : -(2 * ((c - b) * (b - a) * ε ^ 2)) ≤ e1 * f1 + e2 * f2 := by
      linarith only [(abs_le.mp hef1).1, (abs_le.mp hef2).1]
    have hmul : (c - b) * (b - a) * ε ^ 2 ≤ (c - b) * (b - a) * (v_min ^ 2 / 16) :=
      mul_le_mul_of_nonneg_left hε_sq hp.le
    nlinarith only [hsum, hmul]
  have hpos_v : 0 < (c - b) * (b - a) * v_min ^ 2 := mul_pos hp (sq_pos_of_pos hv_min)
  rw [hdecomp]; linarith only [hmain, h1, h2, h3, hpos_v]

/-- Two ordered chords `[γ_k(a₁), γ_k(b₁)]` and `[γ_k(a₂), γ_k(b₂)]` (`a₁ < b₁ ≤ a₂ < b₂`) inside
a short monotonicity window of piece `k` can ONLY meet at `b₁ = a₂` (`p = γ_k(b₁)`). -/
lemma piece_local_chords_disjoint (k : Fin γ.numPieces) {v_min v_max a₁ b₁ a₂ b₂ ε : ℝ}
    (hv_min : 0 < v_min) (hv_le : v_min ≤ v_max)
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (hb₂ : b₂ ∈ Set.Icc (0 : ℝ) 1)
    (h1 : a₁ < b₁) (h12 : b₁ ≤ a₂) (h2 : a₂ < b₂)
    (hmin : v_min ^ 2 ≤ normSq2 (γ.pieceVel k a₁)) (hmax : normSq2 (γ.pieceVel k a₁) ≤ v_max ^ 2)
    (hε : ε ≤ v_min ^ 2 / (16 * v_max))
    (hvar : ∀ s ∈ Set.Icc a₁ b₂,
      |(γ.pieceVel k s).1 - (γ.pieceVel k a₁).1| ≤ ε ∧
      |(γ.pieceVel k s).2 - (γ.pieceVel k a₁).2| ≤ ε)
    {p : ℝ × ℝ} (hp1 : p ∈ closedSeg (γ.piecePos k a₁) (γ.piecePos k b₁))
    (hp2 : p ∈ closedSeg (γ.piecePos k a₂) (γ.piecePos k b₂)) :
    b₁ = a₂ ∧ p = γ.piecePos k b₁ := by
  have hb₁ : b₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁.1.trans h1.le, (h12.trans h2.le).trans hb₂.2⟩
  have ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha₁.1.trans h1.le).trans h12, h2.le.trans hb₂.2⟩
  set v₀ := γ.pieceVel k a₁
  have hge_a1b1 := γ.piece_dot2_chord_vel_ge k hv_min hv_le ha₁ hb₁ h1.le hmin hmax hε
    (fun s hs => hvar s ⟨hs.1, hs.2.trans (h12.trans h2.le)⟩)
  have hge_b1a2 := γ.piece_dot2_chord_vel_ge k hv_min hv_le hb₁ ha₂ h12 hmin hmax hε
    (fun s hs => hvar s ⟨h1.le.trans hs.1, hs.2.trans h2.le⟩)
  have hge_a2b2 := γ.piece_dot2_chord_vel_ge k hv_min hv_le ha₂ hb₂ h2.le hmin hmax hε
    (fun s hs => hvar s ⟨(h1.le.trans h12).trans hs.1, hs.2⟩)
  have hdot_le : ∀ {x y : ℝ × ℝ}, (0 : ℝ) ≤ dot2 (sub2 y x) v₀ → dot2 x v₀ ≤ dot2 y v₀ := by
    intro x y h; unfold dot2 at h ⊢; unfold sub2 at h; linarith only [h]
  have hd1 : dot2 (γ.piecePos k a₁) v₀ < dot2 (γ.piecePos k b₁) v₀ := by
    have : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (b₁ - a₁) := mul_pos (by positivity) (sub_pos.mpr h1)
    unfold dot2 at hge_a1b1 ⊢; unfold sub2 at hge_a1b1; linarith only [hge_a1b1, this]
  have hd12 : dot2 (γ.piecePos k b₁) v₀ ≤ dot2 (γ.piecePos k a₂) v₀ :=
    hdot_le ((by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * v_min ^ 2 * (a₂ - b₁)).trans hge_b1a2)
  have hd2 : dot2 (γ.piecePos k a₂) v₀ < dot2 (γ.piecePos k b₂) v₀ := by
    have : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (b₂ - a₂) := mul_pos (by positivity) (sub_pos.mpr h2)
    unfold dot2 at hge_a2b2 ⊢; unfold sub2 at hge_a2b2; linarith only [hge_a2b2, this]
  rcases hp1 with ⟨u, hu, hpu⟩
  rcases hp2 with ⟨w, hw, hpw⟩
  have hlin : ∀ (x y : ℝ × ℝ) (s : ℝ), dot2 (segPos x y s) v₀ = (1 - s) * dot2 x v₀ + s * dot2 y v₀ := by
    intro x y s; unfold dot2 segPos; ring
  have hpu_le : dot2 p v₀ ≤ dot2 (γ.piecePos k b₁) v₀ := by
    rw [← hpu, hlin]; nlinarith only [hu.1, hu.2, hd1]
  have hpw_ge : dot2 (γ.piecePos k a₂) v₀ ≤ dot2 p v₀ := by
    rw [← hpw, hlin]; nlinarith only [hw.1, hw.2, hd2]
  have hba_eq : b₁ = a₂ := by
    by_contra hne
    have hlt : b₁ < a₂ := lt_of_le_of_ne h12 hne
    have : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (a₂ - b₁) := mul_pos (by positivity) (sub_pos.mpr hlt)
    have hlt' : dot2 (γ.piecePos k b₁) v₀ < dot2 (γ.piecePos k a₂) v₀ := by
      unfold dot2 at hge_b1a2 ⊢; unfold sub2 at hge_b1a2; linarith only [hge_b1a2, this]
    linarith only [hpu_le, hpw_ge, hlt']
  have hu1 : u = 1 := by
    have hpeq : dot2 p v₀ = dot2 (γ.piecePos k b₁) v₀ := by
      rw [hba_eq] at hpu_le ⊢; linarith only [hpu_le, hpw_ge]
    rw [← hpu, hlin] at hpeq
    nlinarith only [hpeq, hd1]
  exact ⟨hba_eq, by rw [← hpu, hu1, segPos_one]⟩

/-! ### 3. Global Compactness Separation Outside Corners and Crossings -/

/-- **Global Separation Outside Same-Piece, Adjacent-Corner, and Crossing `δ`-Windows:**
for every `δ > 0`, there exists `η > 0` such that any two points `(k₁, t₁), (k₂, t₂) ∈ Fin m × [0, 1]`
outside same-piece `δ`-neighborhoods, adjacent-corner `δ`-neighborhoods, and crossing `δ`-windows
satisfy `η ≤ dist (piecePos k₁ t₁) (piecePos k₂ t₂)`. -/
theorem exists_global_sep {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (k₁ k₂ : Fin γ.numPieces) (t₁ t₂ : ℝ),
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      (k₁ = k₂ → δ ≤ |t₁ - t₂|) →
      (k₂ = finNext γ.numPieces_pos k₁ → t₁ ≤ 1 - δ ∨ δ ≤ t₂) →
      (k₁ = finNext γ.numPieces_pos k₂ → t₂ ≤ 1 - δ ∨ δ ≤ t₁) →
      (∀ c ∈ γ.crossings,
        ((k₁ = c.1.1 → δ ≤ |t₁ - c.1.2|) ∨ (k₂ = c.2.1 → δ ≤ |t₂ - c.2.2|)) ∧
        ((k₁ = c.2.1 → δ ≤ |t₁ - c.2.2|) ∨ (k₂ = c.1.1 → δ ≤ |t₂ - c.1.2|))) →
      η ≤ dist (γ.piecePos k₁ t₁) (γ.piecePos k₂ t₂) := by
  have hpair : ∀ k₁ k₂ : Fin γ.numPieces, ∃ η : ℝ, 0 < η ∧ ∀ (t₁ t₂ : ℝ),
      t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
      (k₁ = k₂ → δ ≤ |t₁ - t₂|) →
      (k₂ = finNext γ.numPieces_pos k₁ → t₁ ≤ 1 - δ ∨ δ ≤ t₂) →
      (k₁ = finNext γ.numPieces_pos k₂ → t₂ ≤ 1 - δ ∨ δ ≤ t₁) →
      (∀ c ∈ γ.crossings,
        ((k₁ = c.1.1 → δ ≤ |t₁ - c.1.2|) ∨ (k₂ = c.2.1 → δ ≤ |t₂ - c.2.2|)) ∧
        ((k₁ = c.2.1 → δ ≤ |t₁ - c.2.2|) ∨ (k₂ = c.1.1 → δ ≤ |t₂ - c.1.2|))) →
      η ≤ dist (γ.piecePos k₁ t₁) (γ.piecePos k₂ t₂) := by
    intro k₁ k₂
    let S : Set (ℝ × ℝ) :=
      { p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 } ∩
      ({ p | k₁ = k₂ → δ ≤ |p.1 - p.2| } ∩
        ({ p | k₂ = finNext γ.numPieces_pos k₁ → p.1 ≤ 1 - δ ∨ δ ≤ p.2 } ∩
          ({ p | k₁ = finNext γ.numPieces_pos k₂ → p.2 ≤ 1 - δ ∨ δ ≤ p.1 } ∩
            ⋂ c ∈ γ.crossings,
              (({ p | k₁ = c.1.1 → δ ≤ |p.1 - c.1.2| } ∪ { p | k₂ = c.2.1 → δ ≤ |p.2 - c.2.2| }) ∩
               ({ p | k₁ = c.2.1 → δ ≤ |p.1 - c.2.2| } ∪ { p | k₂ = c.1.1 → δ ≤ |p.2 - c.1.2| })))))
    have hcl_imp : ∀ (P : Prop) {A : Set (ℝ × ℝ)}, IsClosed A → IsClosed { p : ℝ × ℝ | P → p ∈ A } :=
      fun P A hA => by by_cases hP : P <;> simp [hP, hA]
    have hS_closed : IsClosed S := by
      have hcl1 : ∀ t₀ : ℝ, IsClosed { p : ℝ × ℝ | δ ≤ |p.1 - t₀| } := fun t₀ =>
        isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_const))
      have hcl2 : ∀ t₀ : ℝ, IsClosed { p : ℝ × ℝ | δ ≤ |p.2 - t₀| } := fun t₀ =>
        isClosed_le continuous_const (continuous_abs.comp (continuous_snd.sub continuous_const))
      exact ((isClosed_Icc.preimage continuous_fst).inter (isClosed_Icc.preimage continuous_snd)).inter
        ((hcl_imp _ (isClosed_le continuous_const (continuous_abs.comp (continuous_fst.sub continuous_snd)))).inter
          ((hcl_imp _ ((isClosed_le continuous_fst continuous_const).union (isClosed_le continuous_const continuous_snd))).inter
            ((hcl_imp _ ((isClosed_le continuous_snd continuous_const).union (isClosed_le continuous_const continuous_fst))).inter
              (isClosed_biInter fun c _ =>
                ((hcl_imp _ (hcl1 c.1.2)).union (hcl_imp _ (hcl2 c.2.2))).inter
                  ((hcl_imp _ (hcl1 c.2.2)).union (hcl_imp _ (hcl2 c.1.2)))))))
    have hS_compact : IsCompact S :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed fun p hp => hp.1
    have hS_ne : ∀ p ∈ S, γ.piecePos k₁ p.1 ≠ γ.piecePos k₂ p.2 := by
      rintro p ⟨⟨hp1, hp2⟩, hsame, hcor1, hcor2, hcr⟩ heq
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq] at hcr
      rcases eq_or_lt_of_le hp1.2 with h1 | h1 <;> rcases eq_or_lt_of_le hp2.2 with h2 | h2
      · rw [h1, h2, γ.piece_join k₁, γ.piece_join k₂] at heq
        have hfn : finNext γ.numPieces_pos k₁ = finNext γ.numPieces_pos k₂ := γ.corner_injective heq
        have hk : k₁ = k₂ := by
          have := congrArg (finPrev γ.numPieces_pos) hfn; simpa [finPrev_finNext] using this
        have hbad := hsame hk; rw [h1, h2, sub_self, abs_zero] at hbad; linarith only [hbad, hδ]
      · rw [h1, γ.piece_join k₁] at heq
        rcases eq_or_lt_of_le hp2.1 with h20 | h20
        · have hk2 : k₂ = finNext γ.numPieces_pos k₁ :=
            (γ.corner_injective (by simpa [corner, ← h20] using heq)).symm
          rcases hcor1 hk2 with hle | hge
          · linarith only [h1, hle, hδ]
          · linarith only [h20, hge, hδ]
        · exact γ.corner_ne_interior (finNext γ.numPieces_pos k₁) k₂ ⟨h20, h2⟩ heq
      · rw [h2, γ.piece_join k₂] at heq
        rcases eq_or_lt_of_le hp1.1 with h10 | h10
        · have hk1 : k₁ = finNext γ.numPieces_pos k₂ :=
            γ.corner_injective (by simpa [corner, ← h10] using heq)
          rcases hcor2 hk1 with hle | hge
          · linarith only [h2, hle, hδ]
          · linarith only [h10, hge, hδ]
        · exact γ.corner_ne_interior (finNext γ.numPieces_pos k₂) k₁ ⟨h10, h1⟩ heq.symm
      · by_cases hgp : γ.globalParam (k₁, p.1) = γ.globalParam (k₂, p.2)
        · have hpair_eq := γ.globalParam_injOn_Ico ⟨hp1.1, h1⟩ ⟨hp2.1, h2⟩ hgp
          have hbad := hsame (congrArg Prod.fst hpair_eq)
          have ht : p.1 = p.2 := congrArg Prod.snd hpair_eq
          rw [ht, sub_self, abs_zero] at hbad; linarith only [hbad, hδ]
        · rcases lt_or_gt_of_ne hgp with hlt | hgt
          · have hc := γ.selfIntersections_complete hp1.1 h1 hp2.1 h2 hlt heq
            rcases (hcr _ hc).1 with h | h <;>
              (have := h rfl; rw [sub_self, abs_zero] at this; linarith only [this, hδ])
          · have hc := γ.selfIntersections_complete hp2.1 h2 hp1.1 h1 hgt heq.symm
            rcases (hcr _ hc).2 with h | h <;>
              (have := h rfl; rw [sub_self, abs_zero] at this; linarith only [this, hδ])
    have hmem_S : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc (0 : ℝ) 1 → t₂ ∈ Set.Icc (0 : ℝ) 1 →
        (k₁ = k₂ → δ ≤ |t₁ - t₂|) →
        (k₂ = finNext γ.numPieces_pos k₁ → t₁ ≤ 1 - δ ∨ δ ≤ t₂) →
        (k₁ = finNext γ.numPieces_pos k₂ → t₂ ≤ 1 - δ ∨ δ ≤ t₁) →
        (∀ c ∈ γ.crossings,
          ((k₁ = c.1.1 → δ ≤ |t₁ - c.1.2|) ∨ (k₂ = c.2.1 → δ ≤ |t₂ - c.2.2|)) ∧
          ((k₁ = c.2.1 → δ ≤ |t₁ - c.2.2|) ∨ (k₂ = c.1.1 → δ ≤ |t₂ - c.1.2|))) →
        (t₁, t₂) ∈ S := fun h1 h2 h3 h4 h5 h6 =>
      ⟨⟨h1, h2⟩, h3, h4, h5, by
        simpa only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq] using h6⟩
    by_cases hne : S.Nonempty
    · have hc1 : ContinuousOn (fun p : ℝ × ℝ => γ.piecePos k₁ p.1) S :=
        (γ.piece_contPos k₁).comp continuous_fst.continuousOn fun _ hp => hp.1.1
      have hc2 : ContinuousOn (fun p : ℝ × ℝ => γ.piecePos k₂ p.2) S :=
        (γ.piece_contPos k₂).comp continuous_snd.continuousOn fun _ hp => hp.1.2
      have hcd : ContinuousOn (fun p : ℝ × ℝ => dist (γ.piecePos k₁ p.1) (γ.piecePos k₂ p.2)) S :=
        continuous_dist.comp_continuousOn (hc1.prodMk hc2)
      obtain ⟨p₀, hp₀, hmin⟩ := hS_compact.exists_isMinOn hne hcd
      exact ⟨dist (γ.piecePos k₁ p₀.1) (γ.piecePos k₂ p₀.2), dist_pos.mpr (hS_ne p₀ hp₀),
        fun t₁ t₂ h1 h2 h3 h4 h5 h6 => hmin (hmem_S h1 h2 h3 h4 h5 h6)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun t₁ t₂ h1 h2 h3 h4 h5 h6 =>
        False.elim (by have := hmem_S h1 h2 h3 h4 h5 h6; rw [hne] at this; exact this)⟩
  choose η hη_pos hη_spec using hpair
  let k₀ : Fin γ.numPieces := ⟨0, γ.numPieces_pos⟩
  let η_min : ℝ := Finset.univ.inf' ⟨(k₀, k₀), Finset.mem_univ _⟩ (fun p : Fin γ.numPieces × Fin γ.numPieces => η p.1 p.2)
  refine ⟨η_min, (Finset.lt_inf'_iff _).mpr fun p _ => hη_pos p.1 p.2, fun k₁ k₂ t₁ t₂ h1 h2 h3 h4 h5 h6 =>
    (Finset.inf'_le (fun p : Fin γ.numPieces × Fin γ.numPieces => η p.1 p.2) (Finset.mem_univ (k₁, k₂))).trans
      (hη_spec k₁ k₂ t₁ t₂ h1 h2 h3 h4 h5 h6)⟩

end GenericPiecewiseC1Loop

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
