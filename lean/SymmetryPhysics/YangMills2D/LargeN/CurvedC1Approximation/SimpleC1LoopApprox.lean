/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SimpleC1NormalBox

/-!
# Inscribed-Polygon Approximation Limit for All Simple `C¹` Closed Loops in `ℝ²`

Proves the complete inscribed-polygon approximation limit for **every** simple `1`-periodic `C¹`
closed curve `γ : ℝ → ℝ²` with continuous everywhere-nonvanishing velocity (`γ'(t) ≠ 0` for all
`t`, including at closure `γ'(0) = γ'(1) ≠ 0`) and injectivity on `[0, 1)` — with **no**
convexity, star-shapedness, or radial-parametrization assumptions:

1. **Global Compactness Separation (`exists_global_sep`):**
   points separated by circular parameter distance `≥ δ > 0` remain uniformly separated in `ℝ²`.
2. **Automatic General Position & Zero Crossings (`exists_inscribedPolygon_generic`):**
   there exists `N₀ ≥ 4` such that for ALL `n ≥ N₀` and ALL phase shifts `α : ℝ`,
   `inscribedPolygonShift γ α n` is a zero-crossing `GenericPolygonalLoop` (`|V| = |E| = n`,
   `|F| = 2`).
3. **Automatic Positivity of Curved Green's-Theorem Area (`curvedSignedArea_ne_zero`):**
   for EVERY `SimpleC1ClosedLoop γ`, `0 < |γ.curvedSignedArea|` is **proved** (not assumed) by
   passing the tubular normal-box lower bound `volume(faceRegion f_bnd) ≥ (2 r)² > 0` to `n → ∞`.
4. **Master-Field Approximation Limit (`tendsto_simpleC1_inscribed_masterField`):**
   explicitly preserving the order of limits (`N → ∞` first for each fixed polygon `P_n`, then
   `n → ∞`):
   - for every `n ≥ N₀`, both `U(N)` and `SU(N)` loop expectations on `P_n` converge as `N → ∞`
     to `exp(-|A_n| / 2)`, where `|A_n| > 0` is the unique bounded-face Lebesgue area of `P_n`;
   - as `n → ∞`, every individual face area converges (`|A_n| → |curvedSignedArea γ| > 0`,
     outer face `-|A_n| → -|curvedSignedArea γ|`), and `exp(-|A_n| / 2) → exp(-|curvedSignedArea γ| / 2)`,
     manifestly independent of the choice of phase-shift sequence `α : ℕ → ℝ`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-- A simple (non-self-intersecting) `1`-periodic regular `C¹` closed loop in `ℝ²`, with
continuous everywhere-nonvanishing velocity including at closure (`vel 0 = vel 1 ≠ 0`). -/
structure SimpleC1ClosedLoop extends RegularC1ClosedCurve where
  injOn_Ico : Set.InjOn pos (Set.Ico (0 : ℝ) 1)

namespace SimpleC1ClosedLoop

variable (γ : SimpleC1ClosedLoop)

lemma pos_ne_of_circDist_pos {s t : ℝ} (h : 0 < circDist s t) : γ.pos s ≠ γ.pos t := by
  intro heq
  have hfs : γ.pos s = γ.pos (Int.fract s) := by
    have : s = Int.fract s + (⌊s⌋ : ℝ) := by unfold Int.fract; ring
    conv_lhs => rw [this, γ.pos_add_int]
  have hft : γ.pos t = γ.pos (Int.fract t) := by
    have : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
    conv_lhs => rw [this, γ.pos_add_int]
  have hfr_eq : Int.fract s = Int.fract t :=
    γ.injOn_Ico ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
      ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (hfs.symm.trans (heq.trans hft))
  have hzero : circDist s t = 0 := (circDist_eq_zero_iff s t).mpr
    ⟨⌊s⌋ - ⌊t⌋, by
      have hs : Int.fract s = s - (⌊s⌋ : ℝ) := rfl
      have ht : Int.fract t = t - (⌊t⌋ : ℝ) := rfl
      push_cast; linarith only [hfr_eq, hs, ht]⟩
  linarith only [h, hzero]

/-- Compactness separation: points at circular parameter distance `≥ δ > 0` are uniformly
separated in `ℝ²` by some `η > 0`. -/
lemma exists_global_sep {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ s t : ℝ, δ ≤ circDist s t → η ≤ dist (γ.pos s) (γ.pos t) := by
  let S : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ { p | δ ≤ circDist p.1 p.2 }
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const continuous_circDist)
  by_cases hne : S.Nonempty
  · have hcont : Continuous (fun p : ℝ × ℝ => dist (γ.pos p.1) (γ.pos p.2)) :=
      (γ.cont_pos.comp continuous_fst).dist (γ.cont_pos.comp continuous_snd)
    obtain ⟨p₀, hp₀, hmin⟩ := hS_compact.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < dist (γ.pos p₀.1) (γ.pos p₀.2) :=
      dist_pos.mpr (γ.pos_ne_of_circDist_pos (lt_of_lt_of_le hδ hp₀.2))
    refine ⟨dist (γ.pos p₀.1) (γ.pos p₀.2), hpos, fun s t hst => ?_⟩
    have hfr_mem : (Int.fract s, Int.fract t) ∈ S := by
      refine ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
               ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩, ?_⟩
      have hcd : circDist (Int.fract s) (Int.fract t) = circDist s t := by
        have hs : s = Int.fract s + (⌊s⌋ : ℝ) := by unfold Int.fract; ring
        have ht : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
        conv_rhs => rw [hs, ht, circDist_add_int_left, circDist_add_int_right]
      change δ ≤ circDist (Int.fract s) (Int.fract t); rwa [hcd]
    have hps : γ.pos s = γ.pos (Int.fract s) := by
      have : s = Int.fract s + (⌊s⌋ : ℝ) := by unfold Int.fract; ring
      conv_lhs => rw [this, γ.pos_add_int]
    have hpt : γ.pos t = γ.pos (Int.fract t) := by
      have : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
      conv_lhs => rw [this, γ.pos_add_int]
    rw [hps, hpt]
    exact hmin hfr_mem
  · refine ⟨1, zero_lt_one, fun s t hst => ?_⟩
    exfalso; apply hne
    refine ⟨(Int.fract s, Int.fract t), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩, ?_⟩
    have hs : s = Int.fract s + (⌊s⌋ : ℝ) := by unfold Int.fract; ring
    have ht : t = Int.fract t + (⌊t⌋ : ℝ) := by unfold Int.fract; ring
    have hcd : circDist (Int.fract s) (Int.fract t) = circDist s t := by
      conv_rhs => rw [hs, ht, circDist_add_int_left, circDist_add_int_right]
    change δ ≤ circDist (Int.fract s) (Int.fract t); rwa [hcd]

/-- **Automatic General Position and Zero Crossings for Fine Inscribed Polygons:**
for EVERY `SimpleC1ClosedLoop γ`, there exists `N₀ ≥ 4` such that for ALL `n ≥ N₀` and ALL phase
shifts `α : ℝ`, `inscribedPolygonShift γ α n` forms a zero-crossing `GenericPolygonalLoop`. -/
theorem exists_inscribedPolygon_generic :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ (α : ℝ),
      ∃ P : GenericPolygonalLoop,
        P.numVertices = n ∧
        P.vertex = γ.inscribedPolygonShift α P.numVertices ∧
        ∀ i j : Fin P.numVertices, ¬ P.Crosses i j := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  let ε : ℝ := v_min ^ 2 / (16 * v_max)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, huc⟩ := γ.toRegularC1ClosedCurve.uniformContinuous_vel ε hε_pos
  let δ : ℝ := min δ₁ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le4 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨η, hη_pos, hsep⟩ := γ.exists_global_sep (δ := δ / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (16 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * v_max / η)
  let N₀ : ℕ := max 4 (max N₁ N₂)
  refine ⟨N₀, le_max_left _ _, fun n hn α => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1n_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have h1n_δ : (1 : ℝ) / (n : ℝ) < δ / 16 := by
    have hgt : 16 / δ < (n : ℝ) := lt_of_lt_of_le hN₁
      (Nat.cast_le.mpr (((le_max_left N₁ N₂).trans (le_max_right 4 _)).trans hn))
    have h1 := (div_lt_iff₀ hδ_pos).mp hgt
    rw [div_lt_iff₀ hn_rpos]
    have : δ / 16 * (n : ℝ) = (n : ℝ) * δ / 16 := by ring
    linarith only [h1, this]
  have hvn_η : v_max / (n : ℝ) < η / 4 := by
    have hgt : 4 * v_max / η < (n : ℝ) := lt_of_lt_of_le hN₂
      (Nat.cast_le.mpr (((le_max_right N₁ N₂).trans (le_max_right 4 _)).trans hn))
    have h1 := (div_lt_iff₀ hη_pos).mp hgt
    rw [div_lt_iff₀ hn_rpos]
    linarith only [h1]
  let vert : Fin n → ℝ × ℝ := γ.inscribedPolygonShift α n
  have hvar_local : ∀ t₀ a b : ℝ, a ≤ b → |a - t₀| < δ₁ → |b - t₀| < δ₁ →
      ∀ s ∈ Set.Icc a b, |(γ.vel s).1 - (γ.vel t₀).1| ≤ ε ∧ |(γ.vel s).2 - (γ.vel t₀).2| ≤ ε := by
    intro t₀ a b _ ha hb s hs
    have hst : |s - t₀| < δ₁ := by
      rw [abs_lt] at ha hb ⊢; exact ⟨by linarith only [ha.1, hs.1], by linarith only [hb.2, hs.2]⟩
    exact ⟨(huc s t₀ hst).1.le, (huc s t₀ hst).2.le⟩
  have hdisj_nonadj : ∀ (i j : Fin n),
      i ≠ j → j ≠ finNext hn_pos i → i ≠ finNext hn_pos j →
      Disjoint (closedSeg (vert i) (vert (finNext hn_pos i)))
        (closedSeg (vert j) (vert (finNext hn_pos j))) := by
    intro i j hij hji1 hij1
    by_cases hfar : δ / 4 ≤ circDist (α + (j.1 : ℝ) / (n : ℝ)) (α + (i.1 : ℝ) / (n : ℝ))
    · rw [Set.disjoint_left]; intro p hpi hpj
      have hsep_ij : η ≤ dist (vert j) (vert i) := hsep _ _ hfar
      have hdi : dist (vert i) p ≤ v_max / (n : ℝ) :=
        γ.inscribedShift_seg_dist hv_max (fun t => (hbnd t).2) α hn_pos i hpi
      have hdj : dist (vert j) p ≤ v_max / (n : ℝ) :=
        γ.inscribedShift_seg_dist hv_max (fun t => (hbnd t).2) α hn_pos j hpj
      have htri := dist_triangle (vert j) p (vert i)
      rw [dist_comm p (vert i)] at htri
      linarith only [hsep_ij, hdi, hdj, htri, hvn_η, hη_pos]
    · push Not at hfar
      exact γ.inscribedShift_disjoint_local hv_min hv_le hbnd hδ₁_pos hδ_pos hδ_le1 huc α hn_pos
        h1n_δ hij hji1 hij1 hfar
  -- Construct `GenericPolygonalLoop`!
  let P : GenericPolygonalLoop :=
    { numVertices := n
      numVertices_ge := by omega
      vertex := vert
      seg_nondegenerate := fun k h => by
        set s_k := α + (k.1 : ℝ) / (n : ℝ)
        have hle_k : s_k ≤ s_k + 1 / (n : ℝ) := by linarith only [h1n_pos]
        have hge := γ.dot2_chord_vel_ge (t₀ := s_k) (a := s_k) (b := s_k + 1 / (n : ℝ))
          hv_min hv_le hle_k (hbnd s_k).1 (hbnd s_k).2 le_rfl
          (hvar_local s_k s_k (s_k + 1 / (n : ℝ)) hle_k (by simp [hδ₁_pos])
            (by rw [show s_k + 1 / (n : ℝ) - s_k = 1 / (n : ℝ) by ring, abs_of_pos h1n_pos]; linarith only [h1n_δ, hδ_le1, hδ_pos]))
        have h0 : sub2 (γ.pos (s_k + 1 / (n : ℝ))) (γ.pos s_k) = (0, 0) := by
          rw [← γ.inscribedShift_next α hn_pos k]; change sub2 (vert (finNext hn_pos k)) (vert k) = (0, 0)
          rw [h]; unfold sub2; simp
        rw [h0] at hge
        have hdot0 : dot2 (0, 0) (γ.vel s_k) = 0 := by unfold dot2; ring
        have hpos : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (1 / (n : ℝ)) := by positivity
        linarith only [hge, hdot0, hpos, show s_k + 1 / (n : ℝ) - s_k = 1 / (n : ℝ) by ring]
      no_foldback := fun k _ => by
        set s_k := α + (k.1 : ℝ) / (n : ℝ)
        change dot2 (sub2 (γ.inscribedPolygonShift α n (finNext hn_pos k)) (γ.pos s_k))
          (sub2 (γ.inscribedPolygonShift α n (finPrev hn_pos k)) (γ.pos s_k)) < 0
        rw [γ.inscribedShift_next α hn_pos k, γ.inscribedShift_prev α hn_pos k]
        exact γ.dot2_adj_chords_neg hv_min hv_le (by linarith only [h1n_pos]) (by linarith only [h1n_pos])
          (hbnd s_k).1 (hbnd s_k).2 hε_pos.le le_rfl
          (hvar_local s_k (s_k - 1 / (n : ℝ)) (s_k + 1 / (n : ℝ)) (by linarith only [h1n_pos])
            (by rw [show s_k - 1 / (n : ℝ) - s_k = -(1 / (n : ℝ)) by ring, abs_neg, abs_of_pos h1n_pos]; linarith only [h1n_δ, hδ_le1, hδ_pos])
            (by rw [show s_k + 1 / (n : ℝ) - s_k = 1 / (n : ℝ) by ring, abs_of_pos h1n_pos]; linarith only [h1n_δ, hδ_le1, hδ_pos]))
      vertex_not_on_other_seg := fun v k hvk hvnext hvmem => by
        by_cases hkn : k = finNext hn_pos v
        · set s_v := α + (v.1 : ℝ) / (n : ℝ)
          have hkv : vert k = γ.pos (s_v + 1 / (n : ℝ)) := by rw [hkn]; exact γ.inscribedShift_next α hn_pos v
          have hkv2 : vert (finNext hn_pos k) = γ.pos (s_v + 2 / (n : ℝ)) := by
            dsimp only [vert]; rw [hkn, γ.inscribedShift_next α hn_pos (finNext hn_pos v)]
            dsimp only [finNext]
            by_cases hlt : v.1 + 1 < n
            · rw [Nat.mod_eq_of_lt hlt]; congr 1; push_cast; ring
            · have heq : v.1 + 1 = n := by omega
              rw [heq, Nat.mod_self, Nat.cast_zero, zero_div, add_zero]
              have h1 : α + 1 / (n : ℝ) + 1 = s_v + 2 / (n : ℝ) := by
                have hv1 : ((v.1 : ℝ) + 1) / (n : ℝ) = 1 := by
                  rw [show (v.1 : ℝ) + 1 = (n : ℝ) by exact_mod_cast heq, div_self hn_rpos.ne']
                dsimp only [s_v]; linarith only [hv1,
                  show ((v.1 : ℝ) + 1) / (n : ℝ) = (v.1 : ℝ) / (n : ℝ) + 1 / (n : ℝ) by ring,
                  show (2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) by ring]
              rw [← h1, γ.periodic]
          have hle1 : s_v ≤ s_v + 1 / (n : ℝ) := by linarith only [h1n_pos]
          have hle2 : s_v ≤ s_v + 2 / (n : ℝ) := by linarith only [h1n_pos, show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
          have hge1 := γ.dot2_chord_vel_ge (t₀ := s_v) (a := s_v) (b := s_v + 1 / (n : ℝ))
            hv_min hv_le hle1 (hbnd s_v).1 (hbnd s_v).2 le_rfl
            (hvar_local s_v _ _ hle1 (by simp [hδ₁_pos])
              (by rw [show s_v + 1 / (n : ℝ) - s_v = 1 / (n : ℝ) by ring, abs_of_pos h1n_pos]; linarith only [h1n_δ, hδ_le1, hδ_pos]))
          have hge2 := γ.dot2_chord_vel_ge (t₀ := s_v) (a := s_v) (b := s_v + 2 / (n : ℝ))
            hv_min hv_le hle2 (hbnd s_v).1 (hbnd s_v).2 le_rfl
            (hvar_local s_v _ _ hle2 (by simp [hδ₁_pos])
              (by rw [show s_v + 2 / (n : ℝ) - s_v = 2 / (n : ℝ) by ring, abs_of_pos (by positivity)];
                  linarith only [h1n_δ, hδ_le1, hδ_pos, show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]))
          rcases hvmem with ⟨w, hw, hwv⟩
          have hdot0 : dot2 (sub2 (segPos (vert k) (vert (finNext hn_pos k)) w) (vert v)) (γ.vel s_v) = 0 := by
            rw [hwv]; unfold dot2 sub2; ring
          have hlin : dot2 (sub2 (segPos (vert k) (vert (finNext hn_pos k)) w) (vert v)) (γ.vel s_v) =
              (1 - w) * dot2 (sub2 (vert k) (vert v)) (γ.vel s_v) +
              w * dot2 (sub2 (vert (finNext hn_pos k)) (vert v)) (γ.vel s_v) := by unfold dot2 sub2 segPos; ring
          have hvv : vert v = γ.pos s_v := rfl
          rw [hlin, hkv, hkv2, hvv] at hdot0
          have hp1 : 0 < dot2 (sub2 (γ.pos (s_v + 1 / (n : ℝ))) (γ.pos s_v)) (γ.vel s_v) := by
            have : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (1 / (n : ℝ)) := by positivity
            linarith only [hge1, this, show s_v + 1 / (n : ℝ) - s_v = 1 / (n : ℝ) by ring]
          have hp2 : 0 < dot2 (sub2 (γ.pos (s_v + 2 / (n : ℝ))) (γ.pos s_v)) (γ.vel s_v) := by
            have : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (2 / (n : ℝ)) := by positivity
            linarith only [hge2, this, show s_v + 2 / (n : ℝ) - s_v = 2 / (n : ℝ) by ring]
          rcases eq_or_lt_of_le hw.1 with rfl | hw0
          · linarith only [hdot0, hp1]
          · nlinarith only [hdot0, hp1, hp2, hw0, hw.2]
        · exact Set.disjoint_left.mp (hdisj_nonadj v k hvk hkn hvnext)
            (left_mem_closedSeg _ _) hvmem
      transverse_intersections := fun i j h1 h2 h3 ⟨p, hp1, hp2⟩ =>
        (Set.disjoint_left.mp (hdisj_nonadj i j h1 h2 h3) hp1 hp2).elim
      simple_crossings := fun i j k hij hjk hik p hpi hpj hpk => by
        have hstep3 : ∀ x : Fin n, finNext hn_pos (finNext hn_pos (finNext hn_pos x)) ≠ x := by
          intro x heq
          have hval := congrArg Fin.val heq
          dsimp only [finNext] at hval
          have hmod : (((x.1 + 1) % n + 1) % n + 1) % n = (x.1 + 3) % n := by
            rw [Nat.mod_add_mod, add_assoc, Nat.mod_add_mod, show x.1 + 1 + (1 + 1) = x.1 + 3 by omega]
          rw [hmod] at hval
          by_cases hlt : x.1 + 3 < n
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · rw [show x.1 + 3 = (x.1 + 3 - n) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hval; omega
        by_cases h1 : j = finNext hn_pos i
        · by_cases h2 : k = finNext hn_pos j
          · have hki1 : k ≠ finNext hn_pos i := fun heq => hjk (h1.trans heq.symm)
            have hik1 : i ≠ finNext hn_pos k := fun heq => hstep3 i (by rw [← h1, ← h2, ← heq])
            exact Set.disjoint_left.mp (hdisj_nonadj i k hik hki1 hik1)
              (openSeg_subset_closedSeg _ _ hpi) (openSeg_subset_closedSeg _ _ hpk)
          · by_cases h3 : j = finNext hn_pos k
            · have heq_ik : i = k := by
                have := congrArg (finPrev hn_pos) (h1.symm.trans h3)
                simpa only [finPrev_finNext] using this
              exact hik heq_ik
            · exact Set.disjoint_left.mp (hdisj_nonadj j k hjk h2 h3)
                (openSeg_subset_closedSeg _ _ hpj) (openSeg_subset_closedSeg _ _ hpk)
        · by_cases h2 : i = finNext hn_pos j
          · by_cases h3 : k = finNext hn_pos i
            · have hjk1 : k ≠ finNext hn_pos j := fun heq => hik (h2.trans heq.symm)
              have hkj1 : j ≠ finNext hn_pos k := fun heq => hstep3 j (by rw [← h2, ← h3, ← heq])
              exact Set.disjoint_left.mp (hdisj_nonadj j k hjk hjk1 hkj1)
                (openSeg_subset_closedSeg _ _ hpj) (openSeg_subset_closedSeg _ _ hpk)
            · by_cases h4 : i = finNext hn_pos k
              · have heq_jk : j = k := by
                  have := congrArg (finPrev hn_pos) (h2.symm.trans h4)
                  simpa only [finPrev_finNext] using this
                exact hjk heq_jk
              · exact Set.disjoint_left.mp (hdisj_nonadj i k hik h3 h4)
                  (openSeg_subset_closedSeg _ _ hpi) (openSeg_subset_closedSeg _ _ hpk)
          · exact Set.disjoint_left.mp (hdisj_nonadj i j hij h1 h2)
              (openSeg_subset_closedSeg _ _ hpi) (openSeg_subset_closedSeg _ _ hpj) }
  exact ⟨P, rfl, rfl, fun i j ⟨⟨h1, h2, h3⟩, p, hp1, hp2⟩ =>
    Set.disjoint_left.mp (hdisj_nonadj i j h1 h2 h3) hp1 hp2⟩

/-- **Automatic Strict Positivity of Curved Area for Every Simple `C¹` Closed Loop:**
proved directly from the tubular normal-box lower bound on `volume (faceRegion f_bnd)` of
inscribed polygons `P_n` as `n → ∞` (zero assumption that `curvedSignedArea γ ≠ 0`). -/
theorem curvedSignedArea_ne_zero : 0 < |γ.curvedSignedArea| := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.toRegularC1ClosedCurve.exists_vel_bounds
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  obtain ⟨δ₁, hδ₁_pos, _, huc⟩ := γ.toRegularC1ClosedCurve.uniformContinuous_vel (v_min ^ 2 / (32 * v_max)) (by positivity)
  obtain ⟨η₁, hη₁_pos, hsep⟩ := γ.exists_global_sep (δ := δ₁ / 4) (by positivity)
  obtain ⟨ρ, r, hρ_pos, hr_pos, hbox⟩ := γ.toRegularC1ClosedCurve.normalBox_subset_faceRegion (t_star := 0)
    hv_min hv_le hbnd (δ₁ := δ₁ / 2) (by positivity)
    (fun s hs => ⟨(huc s 0 (by linarith only [hs, hδ₁_pos])).1.le,
                  (huc s 0 (by linarith only [hs, hδ₁_pos])).2.le⟩)
    hη₁_pos (fun t ht => hsep t 0 (by linarith only [ht]))
  obtain ⟨N₀, hN₀_ge, hgen⟩ := γ.exists_inscribedPolygon_generic
  let B : ℝ := min (min ((δ₁ / 2) / 8) (η₁ / (16 * v_max)))
    (min (r / (4 * v_max)) (ρ * v_min ^ 2 / (32 * v_max ^ 2)))
  have hB_pos : 0 < B := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / B)
  -- For every `n ≥ max N₀ N₁`, `|polyShoelaceArea (inscribedPolygon γ n)| ≥ (2 * r)²`!
  have hlb : ∀ n : ℕ, max N₀ N₁ ≤ n →
      (2 * r) ^ 2 ≤ |if h : 0 < n then RegularC1ClosedCurve.polyShoelaceArea h (γ.inscribedPolygon n) else 0| := by
    intro n hn
    have hn_ge0 : N₀ ≤ n := (le_max_left _ _).trans hn
    have hn_pos : 0 < n := by omega
    rw [dif_pos hn_pos]
    obtain ⟨P, hPn, hPvert, hPsimple⟩ := hgen n hn_ge0 0
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h1n_B : (1 : ℝ) / (P.numVertices : ℝ) < B := by
      rw [hPn]
      have hgt : 1 / B < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      rw [div_lt_iff₀ hn_rpos]; linarith only [(div_lt_iff₀ hB_pos).mp hgt]
    let k₀ : Fin P.numVertices := ⟨0, P.numVertices_pos⟩
    have hk₀_sub : P.numSub k₀ = 1 := by
      unfold GenericPolygonalLoop.numSub; rw [P.crossingParamsList_eq_nil k₀ (hPsimple k₀)]; rfl
    have hk₀_cd : circDist (0 + (k₀.1 : ℝ) / (P.numVertices : ℝ)) 0 ≤ 1 / (P.numVertices : ℝ) := by
      simp [k₀, circDist_self]
    have ⟨hQP, hQM⟩ := hbox P 0 k₀ hPvert hk₀_sub h1n_B hk₀_cd
    have hsm := simplePolygon_masterField P hPsimple
    obtain ⟨f_bnd, _, _, hf_vol⟩ := hsm.2.2.2.2.1
    let e₀ : P.Edge := ⟨k₀, ⟨0, Nat.succ_pos _⟩⟩
    have hf_or : f_bnd = permOrbitMk P.toStraightLineGraph.φ (e₀, true) ∨
        f_bnd = permOrbitMk P.toStraightLineGraph.φ (e₀, false) := by
      have hcard2 : Nat.card P.toStraightLineGraph.Face = 2 := hsm.2.2.1
      have hne_tf : permOrbitMk P.toStraightLineGraph.φ (e₀, true) ≠
          permOrbitMk P.toStraightLineGraph.φ (e₀, false) := by
        intro heq
        have hreach := (permOrbitMk_eq_iff P.toStraightLineGraph.φ).mp heq
        have hφ_snd : ∀ d : P.Edge × Bool, (P.toStraightLineGraph.φ d).2 = d.2 := fun ⟨⟨i, j⟩, dir⟩ => by
          have hsub_i : P.numSub i = 1 := by
            unfold GenericPolygonalLoop.numSub; rw [P.crossingParamsList_eq_nil i (hPsimple i)]; rfl
          have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext (by have := j.2; omega)
          subst hj0
          cases dir
          · exact (congrArg Prod.snd (P.φ_original_vertex i).2).trans rfl
          · have hprev : P.prevIdx (P.nextIdx i) = i := finPrev_finNext P.numVertices_pos i
            have hd : ((⟨i, ⟨0, Nat.succ_pos _⟩⟩ : P.Edge), true) =
                ((⟨P.prevIdx (P.nextIdx i), ⟨P.numSub (P.prevIdx (P.nextIdx i)) - 1,
                  Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩ : P.Edge), true) :=
              Prod.ext (Sigma.ext hprev.symm
                ((Fin.heq_ext_iff (by rw [hprev])).mpr (by rw [hprev]; change 0 = P.numSub i - 1; rw [hsub_i]))) rfl
            rw [hd]; exact (congrArg Prod.snd (P.φ_original_vertex (P.nextIdx i)).1).trans rfl
        have hpow_snd : ∀ m : ℕ, ∀ d : P.Edge × Bool, ((P.toStraightLineGraph.φ ^ m) d).2 = d.2 := fun m => by
          induction m with
          | zero => intro d; rfl
          | succ m ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hφ_snd, ih]
        rcases hreach with ⟨m, hm⟩
        have hb := congrArg Prod.snd hm
        rw [hpow_snd m (e₀, true)] at hb
        exact Bool.noConfusion hb
      have : Fintype P.toStraightLineGraph.Face := Fintype.ofFinite _
      have hfc : Fintype.card P.toStraightLineGraph.Face = 2 := by rwa [Nat.card_eq_fintype_card] at hcard2
      have hsub_eq : ({permOrbitMk P.toStraightLineGraph.φ (e₀, true),
          permOrbitMk P.toStraightLineGraph.φ (e₀, false)} : Finset P.toStraightLineGraph.Face) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne_tf, hfc])
      have hmem : f_bnd ∈ ({permOrbitMk P.toStraightLineGraph.φ (e₀, true),
          permOrbitMk P.toStraightLineGraph.φ (e₀, false)} : Finset P.toStraightLineGraph.Face) := by
        rw [hsub_eq]; exact Finset.mem_univ _
      simpa using hmem
    have hvol_box : ∀ q : ℝ × ℝ,
        MeasureTheory.volume (Set.Ioo (q.1 - r) (q.1 + r) ×ˢ Set.Ioo (q.2 - r) (q.2 + r)) =
          ENNReal.ofReal ((2 * r) ^ 2) := fun q => by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show q.1 + r - (q.1 - r) = 2 * r by ring, show q.2 + r - (q.2 - r) = 2 * r by ring,
        ← ENNReal.ofReal_mul (by positivity), sq]
    have hvol_ge : ENNReal.ofReal ((2 * r) ^ 2) ≤ ENNReal.ofReal |RegularC1ClosedCurve.polyShoelaceArea P.numVertices_pos P.vertex| := by
      rw [← hf_vol]
      rcases hf_or with h1 | h2
      · rw [h1]; exact (hvol_box _).symm.le.trans (measure_mono hQP)
      · rw [h2]; exact (hvol_box _).symm.le.trans (measure_mono hQM)
    have hA_eq : RegularC1ClosedCurve.polyShoelaceArea P.numVertices_pos P.vertex =
        RegularC1ClosedCurve.polyShoelaceArea hn_pos (γ.inscribedPolygon n) := by
      unfold RegularC1ClosedCurve.polyShoelaceArea
      congr 1
      refine Finset.sum_equiv (finCongr hPn) (fun _ => by simp) fun k _ => ?_
      have h1 : P.vertex k = γ.inscribedPolygon n (finCongr hPn k) := by
        rw [hPvert]; simp [RegularC1ClosedCurve.inscribedPolygon, RegularC1ClosedCurve.inscribedPolygonShift, hPn]
      have h2 : P.vertex (finNext P.numVertices_pos k) = γ.inscribedPolygon n (finNext hn_pos (finCongr hPn k)) := by
        rw [hPvert]; dsimp only [RegularC1ClosedCurve.inscribedPolygon, RegularC1ClosedCurve.inscribedPolygonShift, finNext, finCongr]
        congr 1; simp [hPn]
      rw [h1, h2]
    rw [hA_eq] at hvol_ge
    exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hvol_ge
  have hlim_abs : Tendsto (fun n : ℕ =>
      |if h : 0 < n then RegularC1ClosedCurve.polyShoelaceArea h (γ.inscribedPolygon n) else 0|)
      atTop (nhds |γ.curvedSignedArea|) :=
    continuous_abs.continuousAt.tendsto.comp γ.tendsto_inscribedPolygon_shoelaceArea
  have hge : (2 * r) ^ 2 ≤ |γ.curvedSignedArea| :=
    ge_of_tendsto hlim_abs (Filter.eventually_atTop.mpr ⟨max N₀ N₁, hlb⟩)
  exact lt_of_lt_of_le (by positivity) hge

/-- **Complete Inscribed-Polygon Master-Field Limit Theorem for ALL Simple `C¹` Closed Loops:**
explicitly preserves the order of limits (`N → ∞` first for each fixed polygon `P_n`, then
`n → ∞`) and proves independence of the phase-shift sequence `α : ℕ → ℝ`. -/
theorem tendsto_simpleC1_inscribed_masterField (α : ℕ → ℝ) :
    0 < |γ.curvedSignedArea| ∧
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧
      ∃ P : ∀ n : ℕ, N₀ ≤ n → GenericPolygonalLoop,
        (∀ (n : ℕ) (hn : N₀ ≤ n),
          let Pn := P n hn
          let A_n := RegularC1ClosedCurve.polyShoelaceArea Pn.numVertices_pos Pn.vertex
          Pn.numVertices = n ∧
          Pn.vertex = γ.inscribedPolygonShift (α n) Pn.numVertices ∧
          (∀ i j : Fin Pn.numVertices, ¬ Pn.Crosses i j) ∧
          Fintype.card Pn.Vertex = n ∧ Fintype.card Pn.Edge = n ∧
          Nat.card Pn.toStraightLineGraph.Face = 2 ∧
          0 < |A_n| ∧
          Pn.toPlanarMap.masterField Pn.canonicalWalk = Real.exp (-|A_n| / 2) ∧
          Tendsto (fun N : ℕ => Pn.toPlanarMap.uNLoopExpect N [Pn.canonicalWalk]) atTop
            (nhds (Real.exp (-|A_n| / 2) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then Pn.toPlanarMap.suNLoopExpect N h2 [Pn.canonicalWalk] else 0)
            atTop (nhds (Real.exp (-|A_n| / 2) : ℂ))) ∧
        Tendsto (fun n : ℕ =>
          if hn : N₀ ≤ n then
            |RegularC1ClosedCurve.polyShoelaceArea (P n hn).numVertices_pos (P n hn).vertex|
          else 0) atTop (nhds |γ.curvedSignedArea|) ∧
        Tendsto (fun n : ℕ =>
          if hn : N₀ ≤ n then
            (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk
          else 0) atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2))) := by
  obtain ⟨N₀, hN₀_ge, hgen⟩ := γ.exists_inscribedPolygon_generic
  let P : ∀ n : ℕ, N₀ ≤ n → GenericPolygonalLoop := fun n hn =>
    Classical.choose (hgen n hn (α n))
  have hP_spec : ∀ (n : ℕ) (hn : N₀ ≤ n),
      (P n hn).numVertices = n ∧
      (P n hn).vertex = γ.inscribedPolygonShift (α n) (P n hn).numVertices ∧
      ∀ i j : Fin (P n hn).numVertices, ¬ (P n hn).Crosses i j :=
    fun n hn => Classical.choose_spec (hgen n hn (α n))
  have hA_eq : ∀ (n : ℕ) (hn : N₀ ≤ n),
      RegularC1ClosedCurve.polyShoelaceArea (P n hn).numVertices_pos (P n hn).vertex =
        RegularC1ClosedCurve.polyShoelaceArea (by omega : 0 < n) (γ.inscribedPolygonShift (α n) n) := by
    intro n hn
    obtain ⟨hPn, hPvert, _⟩ := hP_spec n hn
    unfold RegularC1ClosedCurve.polyShoelaceArea
    congr 1
    refine Finset.sum_equiv (finCongr hPn) (fun _ => by simp) fun k _ => ?_
    have h1 : (P n hn).vertex k = γ.inscribedPolygonShift (α n) n (finCongr hPn k) := by
      rw [hPvert]; simp [RegularC1ClosedCurve.inscribedPolygonShift, hPn]
    have h2 : (P n hn).vertex (finNext (P n hn).numVertices_pos k) =
        γ.inscribedPolygonShift (α n) n (finNext (by omega : 0 < n) (finCongr hPn k)) := by
      rw [hPvert]; dsimp only [RegularC1ClosedCurve.inscribedPolygonShift, finNext, finCongr]
      congr 1; simp [hPn]
    rw [h1, h2]
  have hlim_A : Tendsto (fun n : ℕ =>
      if hn : N₀ ≤ n then
        |RegularC1ClosedCurve.polyShoelaceArea (P n hn).numVertices_pos (P n hn).vertex|
      else 0) atTop (nhds |γ.curvedSignedArea|) := by
    have hbase := continuous_abs.continuousAt.tendsto.comp
      (γ.tendsto_inscribedPolygonShift_shoelaceArea α)
    refine hbase.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩)
    have hpos : 0 < n := by omega
    simp only [Function.comp_def, dif_pos hpos, dif_pos hn, hA_eq n hn]
  have hlim_MF : Tendsto (fun n : ℕ =>
      if hn : N₀ ≤ n then (P n hn).toPlanarMap.masterField (P n hn).canonicalWalk else 0)
      atTop (nhds (Real.exp (-|γ.curvedSignedArea| / 2))) := by
    have hcont : Continuous (fun a : ℝ => Real.exp (-a / 2)) :=
      Real.continuous_exp.comp (continuous_neg.div_const 2)
    have hbase := hcont.continuousAt.tendsto.comp hlim_A
    refine hbase.congr' (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩)
    simp only [Function.comp_def, dif_pos hn]
    exact ((simplePolygon_masterField (P n hn) (hP_spec n hn).2.2).2.2.2.2.2).symm
  refine ⟨γ.curvedSignedArea_ne_zero, N₀, hN₀_ge, P, fun n hn => ?_, hlim_A, hlim_MF⟩
  obtain ⟨hPn, hPvert, hPsimple⟩ := hP_spec n hn
  have hsm := simplePolygon_masterField (P n hn) hPsimple
  have hthm := (P n hn).genericPolygonalLoop_masterField_theorem
  have hMF := hsm.2.2.2.2.2
  refine ⟨hPn, hPvert, hPsimple, hsm.1.trans hPn, hsm.2.1.trans hPn, hsm.2.2.1, hsm.2.2.2.1, hMF, ?_, ?_⟩
  · simpa [hMF] using hthm.2.2.1.1
  · simpa [hMF] using hthm.2.2.1.2

end SimpleC1ClosedLoop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
