/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.CrossingWindow
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPSLG

/-!
# Automatic General Position and Crossing Stabilization for Inscribed Polygons of Immersed `C¹` Loops

For EVERY `γ : GenericImmersedC1Loop` (regular `1`-periodic `C¹` curve with continuous
everywhere-nonvanishing velocity including at closure, finitely many pairwise transverse crossings,
and no triple points) and EVERY admissibility margin `c_gap > 0`, proves
`exists_inscribedPolygon_generic`: there exists `N₀ ≥ 4` such that for ALL `n ≥ N₀` and EVERY
`c_gap`-admissible phase shift `α`, the inscribed `n`-gon `γ.inscribedPolygonShift α n` is
automatically a `GenericPolygonalLoop` with:
- injective segment assignment `segIdx α hn` on all `2 K` crossing parameters (at most one
  crossing per polygonal edge),
- exact bijection between curved crossings `c ∈ γ.crossings` and polygonal crossings of `P`,
- exact sign preservation of `cross2` at every crossing,
- `O(1 / n)` convergence `dist (P.crossingPoint (segIdx c.1) (segIdx c.2)) (γ.pos c.1) ≤ 2 * v_max / n`,
- exact stabilized PSLG counts `|V| = n + K`, `|E| = n + 2 K`, `|F| = K + 2`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

variable (γ : GenericImmersedC1Loop)

/-- Exact PSLG vertex/edge/face counts when every crossing of `γ` maps to a unique polygonal
crossing of `P` and `segIdx` is injective on `γ.crossingParams`. -/
lemma card_pslg_of_crossing_bijection {n : ℕ} {α : ℝ} (P : GenericPolygonalLoop)
    (hn : P.numVertices = n)
    (hseg_inj : ∀ t₁ ∈ γ.crossingParams, ∀ t₂ ∈ γ.crossingParams,
      segIdx α P.numVertices_pos t₁ = segIdx α P.numVertices_pos t₂ → t₁ = t₂)
    (hcr_iff : ∀ i j : Fin P.numVertices, P.Crosses i j ↔
      ∃ c ∈ γ.crossings,
        (i = segIdx α P.numVertices_pos c.1 ∧ j = segIdx α P.numVertices_pos c.2) ∨
        (i = segIdx α P.numVertices_pos c.2 ∧ j = segIdx α P.numVertices_pos c.1)) :
    Fintype.card P.Vertex = n + γ.crossings.length ∧
    Fintype.card P.Edge = n + 2 * γ.crossings.length ∧
    Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2 := by
  -- 1. Crossing points finset has cardinality `γ.crossings.length`.
  have hcard_cr : P.crossingPointsFinset.card = γ.crossings.length := by
    let g : ℝ × ℝ → ℝ × ℝ := fun c =>
      P.crossingPoint (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2)
    have hImg : P.crossingPointsFinset = γ.crossings.toFinset.image g := by
      ext p
      simp only [GenericPolygonalLoop.crossingPointsFinset, GenericPolygonalLoop.crossingSegs,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨i, j, hcr, rfl⟩
        rcases (hcr_iff i j).mp hcr with ⟨c, hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨c, hc, rfl⟩
        · exact ⟨c, hc, (P.crossing_spec hcr).2.2.1.symm⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨segIdx α P.numVertices_pos c.1, segIdx α P.numVertices_pos c.2,
          (hcr_iff _ _).mpr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
    have hg_inj : Set.InjOn g (γ.crossings.toFinset : Set (ℝ × ℝ)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      rw [Finset.mem_coe, List.mem_toFinset] at hc₁ hc₂
      have hcr1 : P.Crosses (segIdx α P.numVertices_pos c₁.1) (segIdx α P.numVertices_pos c₁.2) :=
        (hcr_iff _ _).mpr ⟨c₁, hc₁, Or.inl ⟨rfl, rfl⟩⟩
      have hcr2 : P.Crosses (segIdx α P.numVertices_pos c₂.1) (segIdx α P.numVertices_pos c₂.2) :=
        (hcr_iff _ _).mpr ⟨c₂, hc₂, Or.inl ⟨rfl, rfl⟩⟩
      have hsp1 := P.crossing_spec hcr1
      have hsp2 := P.crossing_spec hcr2
      have h_eq1 : segIdx α P.numVertices_pos c₂.1 = segIdx α P.numVertices_pos c₁.1 ∨
          segIdx α P.numVertices_pos c₂.1 = segIdx α P.numVertices_pos c₁.2 := by
        by_contra hno; push Not at hno
        exact P.simple_crossings _ _ _ hno.1 hcr1.1.1 hno.2 (g c₁)
          (heq ▸ hsp2.2.2.2.1) hsp1.2.2.2.1 hsp1.2.2.2.2.1
      have hc1_1 : c₁.1 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩
      have hc1_2 : c₁.2 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩
      have hc2_1 : c₂.1 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩
      rcases h_eq1 with h1 | h1
      · exact (γ.crossings_fst_inj hc₂ hc₁ (hseg_inj _ hc2_1 _ hc1_1 h1)).symm
      · exact absurd (hseg_inj _ hc2_1 _ hc1_2 h1) (γ.crossings_fst_ne_snd hc₂ hc₁)
    rw [hImg, Finset.card_image_of_injOn hg_inj, List.toFinset_card_of_nodup γ.crossings_nodup]
  have hcard_V : Fintype.card P.Vertex = n + γ.crossings.length := by
    rw [Fintype.card_coe]
    have hdisj : Disjoint (Finset.univ.image P.vertex) P.crossingPointsFinset := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨v, _, rfl⟩
      rcases Finset.mem_biUnion.mp hp2 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp hi with ⟨j, hj, hp⟩
      rcases (hp ▸ (P.crossing_spec (Finset.mem_filter.mp hj).2).2.2.2.1) with ⟨s, hs, hse⟩
      exact P.vertex_not_on_other_seg v i
        (fun h => by subst h; have := P.segPos_inj_on_seg v (hse.trans (segPos_zero _ _).symm); linarith only [hs.1, this])
        (fun h => by subst h; have := P.segPos_inj_on_seg i (hse.trans (segPos_one _ _).symm); linarith only [hs.2, this])
        ⟨s, ⟨hs.1.le, hs.2.le⟩, hse⟩
    unfold GenericPolygonalLoop.allVerticesFinset
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ P.vertex_injective,
      Finset.card_fin, hcard_cr, hn]
  -- 3. Edge cardinality `= n + 2 * K`.
  have hcard_E : Fintype.card P.Edge = n + 2 * γ.crossings.length := by
    rw [Fintype.card_sigma]
    have hsub : ∀ i : Fin P.numVertices, Fintype.card (Fin (P.numSub i)) = (P.crossingSegs i).card + 1 := fun i => by
      rw [Fintype.card_fin]; unfold GenericPolygonalLoop.numSub GenericPolygonalLoop.crossingParamsList
      rw [Finset.length_sort]; unfold GenericPolygonalLoop.crossingParamsFinset
      exact congrArg (· + 1) (Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq =>
        P.crossingParam_inj_on_seg i (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 heq)
    simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    let crIdxSet : Finset (Fin P.numVertices) := γ.crossingParams.toFinset.image (segIdx α P.numVertices_pos)
    have hseg_card : ∀ i : Fin P.numVertices, (P.crossingSegs i).card = if i ∈ crIdxSet then 1 else 0 := by
      intro i
      have hseg_single : ∀ {t s : ℝ}, t ∈ γ.crossingParams →
          (∀ j, P.Crosses (segIdx α P.numVertices_pos t) j ↔ j = segIdx α P.numVertices_pos s) →
          (P.crossingSegs (segIdx α P.numVertices_pos t)).card = 1 := fun {t s} _ hiff => by
        rw [show P.crossingSegs (segIdx α P.numVertices_pos t) = {segIdx α P.numVertices_pos s} by
          ext j; simp only [GenericPolygonalLoop.crossingSegs, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_singleton, hiff], Finset.card_singleton]
      by_cases hi : i ∈ crIdxSet
      · rw [if_pos hi]; rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
        rcases (γ.mem_crossingParams_iff t).mp (List.mem_toFinset.mp ht) with ⟨c, hc, rfl | rfl⟩
        · exact hseg_single (s := c.2) (List.mem_toFinset.mp ht) fun j => by
            rw [hcr_iff]; refine ⟨?_, fun h => h ▸ ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩⟩
            rintro ⟨c', hc', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · rw [γ.crossings_fst_inj hc hc' (hseg_inj _ (List.mem_toFinset.mp ht) _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) h1)]
            · exact absurd (hseg_inj _ (List.mem_toFinset.mp ht) _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1) (γ.crossings_fst_ne_snd hc hc')
        · exact hseg_single (s := c.1) (List.mem_toFinset.mp ht) fun j => by
            rw [hcr_iff]; refine ⟨?_, fun h => h ▸ ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩⟩
            rintro ⟨c', hc', ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
            · exact absurd (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) _ (List.mem_toFinset.mp ht) h1.symm) (γ.crossings_fst_ne_snd hc' hc)
            · rw [γ.crossings_snd_inj hc hc' (hseg_inj _ (List.mem_toFinset.mp ht) _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1)]
      · rw [if_neg hi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro j hj; rcases (hcr_iff i j).mp (Finset.mem_filter.mp hj).2 with ⟨c, hc, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
        · exact hi (Finset.mem_image.mpr ⟨c.1, List.mem_toFinset.mpr ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩), rfl⟩)
        · exact hi (Finset.mem_image.mpr ⟨c.2, List.mem_toFinset.mpr ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩), rfl⟩)
    simp_rw [hseg_card, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
    have hcrIdx_card : crIdxSet.card = 2 * γ.crossings.length := by
      dsimp only [crIdxSet]
      rw [Finset.card_image_of_injOn (fun t₁ ht₁ t₂ ht₂ h => hseg_inj t₁ (List.mem_toFinset.mp ht₁) t₂ (List.mem_toFinset.mp ht₂) h),
        List.toFinset_card_of_nodup (show γ.crossingParams.Nodup from γ.crossingParams_nodup), γ.crossingParams_length]
    rw [hcrIdx_card, hn]; omega
  have heuler := P.toStraightLineGraph.euler_formula P.toStraightLineGraph_isConnected P.toStraightLineGraph_nonempty
  rw [hcard_V, hcard_E] at heuler; exact ⟨hcard_V, hcard_E, by omega⟩

/-- **Automatic General Position, Crossing Bijection, and Stabilized PSLG Counts for
Inscribed Polygons of Generic Immersed `C¹` Loops:**
for EVERY `γ : GenericImmersedC1Loop` and EVERY admissibility margin `c_gap > 0`, there exist
`v_max > 0` and `N₀ ≥ 4` such that for ALL `n ≥ N₀` and EVERY `c_gap`-admissible phase shift `α`,
the inscribed `n`-gon `γ.inscribedPolygonShift α n` is automatically a `GenericPolygonalLoop`
whose crossings are in exact sign-preserving, `O(1 / n)`-convergent bijection with `γ.crossings`
and whose subdivided PSLG has `|V| = n + K`, `|E| = n + 2 K`, `|F| = K + 2`. -/
theorem exists_inscribedPolygon_generic {c_gap : ℝ} (hc_pos : 0 < c_gap) :
    ∃ (v_max : ℝ) (N₀ : ℕ), 0 < v_max ∧ 4 ≤ N₀ ∧
      ∀ (n : ℕ), N₀ ≤ n → ∀ (α : ℝ), γ.IsAdmissibleShift c_gap n α →
        ∃ P : GenericPolygonalLoop,
          P.numVertices = n ∧
          P.vertex = γ.inscribedPolygonShift α P.numVertices ∧
          (∀ t₁ ∈ γ.crossingParams, ∀ t₂ ∈ γ.crossingParams,
            segIdx α P.numVertices_pos t₁ = segIdx α P.numVertices_pos t₂ → t₁ = t₂) ∧
          (∀ i j : Fin P.numVertices, P.Crosses i j ↔
            ∃ c ∈ γ.crossings,
              (i = segIdx α P.numVertices_pos c.1 ∧ j = segIdx α P.numVertices_pos c.2) ∨
              (i = segIdx α P.numVertices_pos c.2 ∧ j = segIdx α P.numVertices_pos c.1)) ∧
          (∀ c ∈ γ.crossings,
            0 < cross2 (γ.vel c.1) (γ.vel c.2) *
              cross2 (sub2 (P.vertex (P.nextIdx (segIdx α P.numVertices_pos c.1)))
                           (P.vertex (segIdx α P.numVertices_pos c.1)))
                     (sub2 (P.vertex (P.nextIdx (segIdx α P.numVertices_pos c.2)))
                           (P.vertex (segIdx α P.numVertices_pos c.2)))) ∧
          (∀ c ∈ γ.crossings,
            dist (P.crossingPoint (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2))
              (γ.pos c.1) ≤ 2 * v_max / (n : ℝ)) ∧
          Fintype.card P.Vertex = n + γ.crossings.length ∧
          Fintype.card P.Edge = n + 2 * γ.crossings.length ∧
          Nat.card P.toStraightLineGraph.Face = γ.crossings.length + 2 := by
  obtain ⟨v_min, v_max, hv_min, hv_le, hbnd⟩ := γ.exists_vel_bounds
  have hbnd_lo : ∀ t : ℝ, v_min ^ 2 ≤ normSq2 (γ.vel t) := fun t => (hbnd t).1
  have hbnd_hi : ∀ t : ℝ, normSq2 (γ.vel t) ≤ v_max ^ 2 := fun t => (hbnd t).2
  have hv_max : 0 < v_max := lt_of_lt_of_le hv_min hv_le
  obtain ⟨D_min, hD_min, hD_le⟩ := exists_list_pos_lower_bound γ.crossings
    (fun c => |cross2 (γ.vel c.1) (γ.vel c.2)|)
    (fun c hc => abs_pos.mpr (γ.crossings_spec c hc).2.2.2.2)
  let pairs := (γ.crossingParams.flatMap fun a => γ.crossingParams.map fun b => (a, b)).filter fun p => p.1 ≠ p.2
  have hmem_pairs : ∀ a b : ℝ, (a, b) ∈ pairs ↔ a ∈ γ.crossingParams ∧ b ∈ γ.crossingParams ∧ a ≠ b := by
    intro a b; simp [pairs, and_assoc]
  obtain ⟨d_param, hd_param, hd_le⟩ := exists_list_pos_lower_bound pairs (fun p => circDist p.1 p.2)
    (fun ⟨p1, p2⟩ hp => by
      obtain ⟨hp1, hp2, hne⟩ := (hmem_pairs p1 p2).mp hp
      have h1 := γ.crossingParams_mem_Ico hp1; have h2 := γ.crossingParams_mem_Ico hp2
      obtain ⟨m, hm⟩ := exists_int_abs_eq_circDist p1 p2
      rw [← hm]; apply abs_pos.mpr; intro h0
      have hsub : p1 - p2 = (m : ℝ) := by linarith only [h0]
      have hlt1 : |(m : ℝ)| < 1 := by
        rw [← hsub, abs_lt]; exact ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
      have hm0 : m = 0 := abs_lt.mp (by exact_mod_cast hlt1 : |m| < 1) |> fun ⟨a, b⟩ => by omega
      rw [hm0, Int.cast_zero] at hsub; exact hne (by linarith only [hsub]))
  set ε_loc := v_min ^ 2 / (16 * v_max)
  have hε_loc : 0 < ε_loc := by positivity
  set ε_cross := D_min * min (1 / 16) (c_gap / 32) / (2 * v_max)
  have hε_cross : 0 < ε_cross := by positivity
  set ε := min ε_loc ε_cross
  have hε_pos : 0 < ε := lt_min hε_loc hε_cross
  obtain ⟨δ_vel, hδ_vel, _, hvel_uc⟩ := γ.uniformContinuous_vel ε hε_pos
  set δ := min (min (δ_vel / 4) (d_param / 8)) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have h4δ_vel : 4 * δ ≤ δ_vel := by
    have h1 : δ ≤ δ_vel / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith only [h1, hδ_vel]
  have h2δ_lt_vel : 2 * δ < δ_vel := by linarith only [h4δ_vel, hδ_pos]
  have h4δ_dp : 4 * δ ≤ d_param := by
    have h1 : δ ≤ d_param / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith only [h1, hd_param]
  obtain ⟨η, hη_pos, hsep⟩ := γ.exists_global_sep_outside_crossings hδ_pos
  set mesh := min (δ / 16) (η / (8 * v_max))
  have hmesh_pos : 0 < mesh := lt_min (by positivity) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / mesh)
  refine ⟨v_max, max 4 N₁, hv_max, le_max_left _ _, fun n hn α hadm => ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 N₁).trans hn
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set h : ℝ := 1 / (n : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt_mesh : h < mesh := by
    have hN1_le : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 4 N₁).trans hn
    dsimp only [h]; rw [div_lt_iff₀ hn_rpos]
    exact (div_lt_iff₀ hmesh_pos).mp (hN₁.trans_le hN1_le) |> fun h' => by linarith only [h']
  have hh_δ16 : h < δ / 16 := hh_lt_mesh.trans_le (min_le_left _ _)
  have hh_δ4 : h < δ / 4 := by linarith only [hh_δ16, hδ_pos]
  have hh_η : 4 * v_max * h < η := by
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * v_max)).mp (hh_lt_mesh.trans_le (min_le_right _ _))
    linarith only [h2, hη_pos]
  have huc_loc : ∀ s t : ℝ, |s - t| < δ_vel →
      |(γ.vel s).1 - (γ.vel t).1| < ε_loc ∧ |(γ.vel s).2 - (γ.vel t).2| < ε_loc := by
    intro s t hst; have hv := hvel_uc s t hst
    exact ⟨hv.1.trans_le (min_le_left _ _), hv.2.trans_le (min_le_left _ _)⟩
  have hvar_cross : ∀ c ∈ γ.crossings, ∀ t₀ τ : ℝ, |τ - t₀| ≤ 2 * δ →
      |(γ.vel τ).1 - (γ.vel t₀).1| ≤ |cross2 (γ.vel c.1) (γ.vel c.2)| * min (1 / 16) (c_gap / 32) / (2 * v_max) ∧
      |(γ.vel τ).2 - (γ.vel t₀).2| ≤ |cross2 (γ.vel c.1) (γ.vel c.2)| * min (1 / 16) (c_gap / 32) / (2 * v_max) := by
    intro c hc t₀ τ hτ
    have hv := hvel_uc τ t₀ (hτ.trans_lt h2δ_lt_vel)
    have hle : ε ≤ |cross2 (γ.vel c.1) (γ.vel c.2)| * min (1 / 16) (c_gap / 32) / (2 * v_max) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hD_le c hc) (le_min (by norm_num) (by positivity))) (by positivity))
    exact ⟨hv.1.le.trans hle, hv.2.le.trans hle⟩
  have hseg_inj : ∀ t₁ ∈ γ.crossingParams, ∀ t₂ ∈ γ.crossingParams,
      segIdx α hn_pos t₁ = segIdx α hn_pos t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hseq
    by_contra hne
    have hdp : d_param ≤ circDist t₁ t₂ := hd_le (t₁, t₂) ((hmem_pairs t₁ t₂).mpr ⟨ht₁, ht₂, hne⟩)
    obtain ⟨m₁, hlo₁, hhi₁⟩ := segIdx_spec α hn_pos t₁
    obtain ⟨m₂, hlo₂, hhi₂⟩ := segIdx_spec α hn_pos t₂
    rw [hseq] at hlo₁ hhi₁
    have hcd_le : circDist t₁ t₂ ≤ h := (circDist_le_abs_sub_int t₁ t₂ (m₁ - m₂)).trans
      (by rw [abs_lt]; push_cast; exact ⟨by linarith only [hlo₁, hhi₂], by linarith only [hhi₁, hlo₂]⟩ : |t₁ - t₂ - ((m₁ - m₂ : ℤ) : ℝ)| < h).le
    linarith only [hdp, hcd_le, hh_δ4, h4δ_dp, hδ_pos]
  let poly := γ.inscribedPolygonShift α n
  have hpoly_next : ∀ k : Fin n, poly (finNext hn_pos k) = γ.pos (α + (k.1 : ℝ) / (n : ℝ) + h) :=
    fun k => γ.inscribedShift_next α hn_pos k
  have hgap_grid : ∀ {t : ℝ} (_ : t ∈ γ.crossingParams) {u : Fin n} (m : ℤ),
      c_gap * h ≤ |(α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ)) - t| ∧
      c_gap * h ≤ |(α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ)) + h - t| := by
    intro t ht u m
    have hg1 := hadm t ht ((u.1 : ℤ) + m * (n : ℤ))
    have hg2 := hadm t ht ((u.1 : ℤ) + 1 + m * (n : ℤ))
    have hrew1 : α + (((u.1 : ℤ) + m * (n : ℤ) : ℤ) : ℝ) / (n : ℝ) - t =
        (α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ)) - t := by push_cast; field_simp [hn_rpos.ne']; ring
    have hrew2 : α + (((u.1 : ℤ) + 1 + m * (n : ℤ) : ℤ) : ℝ) / (n : ℝ) - t =
        (α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ)) + h - t := by dsimp only [h]; push_cast; field_simp [hn_rpos.ne']; ring
    rw [hrew1] at hg1; rw [hrew2] at hg2
    exact ⟨by rwa [show c_gap / (n : ℝ) = c_gap * h by dsimp only [h]; ring] at hg1,
           by rwa [show c_gap / (n : ℝ) = c_gap * h by dsimp only [h]; ring] at hg2⟩
  -- Symmetrized local window application for any ordered pair `(t₁, t₂)` of a crossing.
  have hwin_apply : ∀ {i j : Fin n} {t₁ t₂ s s' : ℝ},
      t₁ ∈ γ.crossingParams → t₂ ∈ γ.crossingParams →
      γ.pos t₁ = γ.pos t₂ → cross2 (γ.vel t₁) (γ.vel t₂) ≠ 0 →
      (∀ t₀ τ : ℝ, |τ - t₀| ≤ 2 * δ →
        |(γ.vel τ).1 - (γ.vel t₀).1| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
        |(γ.vel τ).2 - (γ.vel t₀).2| ≤ |cross2 (γ.vel t₁) (γ.vel t₂)| * min (1 / 8) (c_gap / 16) / (2 * v_max)) →
      circDist (α + (i.1 : ℝ) / (n : ℝ)) t₁ < δ →
      circDist (α + (j.1 : ℝ) / (n : ℝ)) t₂ < δ →
      s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      segPos (poly i) (poly (finNext hn_pos i)) s = segPos (poly j) (poly (finNext hn_pos j)) s' →
      i = segIdx α hn_pos t₁ ∧ j = segIdx α hn_pos t₂ ∧
      0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
      dist (segPos (poly i) (poly (finNext hn_pos i)) s) (γ.pos t₁) ≤ 2 * v_max * h := by
    intro i j t₁ t₂ s s' ht₁ ht₂ hpeq hD hvar h1 h2 hs hs' hmeet
    obtain ⟨m₁, hm₁⟩ := exists_int_abs_eq_circDist (α + (i.1 : ℝ) / (n : ℝ)) t₁
    obtain ⟨m₂, hm₂⟩ := exists_int_abs_eq_circDist (α + (j.1 : ℝ) / (n : ℝ)) t₂
    set a := α + (i.1 : ℝ) / (n : ℝ) + ((-m₁ : ℤ) : ℝ)
    set a' := α + (j.1 : ℝ) / (n : ℝ) + ((-m₂ : ℤ) : ℝ)
    have ha_lt : |a - t₁| < δ := by rw [show a - t₁ = α + (i.1 : ℝ) / (n : ℝ) - t₁ - (m₁ : ℝ) by dsimp only [a]; push_cast; ring, hm₁]; exact h1
    have ha'_lt : |a' - t₂| < δ := by rw [show a' - t₂ = α + (j.1 : ℝ) / (n : ℝ) - t₂ - (m₂ : ℝ) by dsimp only [a']; push_cast; ring, hm₂]; exact h2
    have ha2 : |a + h - t₁| ≤ 2 * δ := by
      have htri := abs_add_le (a - t₁) h; rw [show (a - t₁) + h = a + h - t₁ by ring, abs_of_pos hh_pos] at htri
      linarith only [htri, ha_lt, hh_δ4, hδ_pos]
    have ha'2 : |a' + h - t₂| ≤ 2 * δ := by
      have htri := abs_add_le (a' - t₂) h; rw [show (a' - t₂) + h = a' + h - t₂ by ring, abs_of_pos hh_pos] at htri
      linarith only [htri, ha'_lt, hh_δ4, hδ_pos]
    have hpa : ∀ {u : Fin n} (m : ℤ),
        γ.pos (α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ)) = poly u ∧
        γ.pos (α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) + h) = poly (finNext hn_pos u) := fun {u} m =>
      ⟨γ.pos_add_int _ m, by rw [hpoly_next, show α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) + h = (α + (u.1 : ℝ) / (n : ℝ) + h) + (m : ℝ) by ring, γ.pos_add_int]⟩
    have huniq := γ.toRegularC1ClosedCurve.crossing_window_unique hv_max hbnd_hi
      hpeq hD hc_pos hh_pos (hvar t₁) (hvar t₂)
      ⟨by linarith only [ha_lt, hδ_pos], ha2⟩ ⟨by linarith only [ha'_lt, hδ_pos], ha'2⟩
      (hgap_grid ht₁ (-m₁)) (hgap_grid ht₂ (-m₂)) hs hs'
      (by rw [(hpa (-m₁)).1, (hpa (-m₁)).2, (hpa (-m₂)).1, (hpa (-m₂)).2]; exact hmeet)
    rw [(hpa (-m₁)).1, (hpa (-m₁)).2] at huniq
    exact ⟨eq_segIdx_of_mem hn_pos (m := -m₁) huniq.1.le huniq.2.1,
           eq_segIdx_of_mem hn_pos (m := -m₂) huniq.2.2.1.le huniq.2.2.2.1,
           huniq.2.2.2.2.1, huniq.2.2.2.2.2.1, huniq.2.2.2.2.2.2.1, huniq.2.2.2.2.2.2.2.1,
           huniq.2.2.2.2.2.2.2.2⟩
  -- Core intersection classification for ANY two non-adjacent segments `i, j : Fin n`:
  have hcross_classify : ∀ (i j : Fin n),
      i ≠ j → j ≠ finNext hn_pos i → i ≠ finNext hn_pos j →
      ∀ s s' : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → s' ∈ Set.Icc (0 : ℝ) 1 →
      segPos (poly i) (poly (finNext hn_pos i)) s = segPos (poly j) (poly (finNext hn_pos j)) s' →
      ∃ c ∈ γ.crossings,
        ((i = segIdx α hn_pos c.1 ∧ j = segIdx α hn_pos c.2) ∨
         (i = segIdx α hn_pos c.2 ∧ j = segIdx α hn_pos c.1)) ∧
        0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
        dist (segPos (poly i) (poly (finNext hn_pos i)) s) (γ.pos c.1) ≤ 2 * v_max * h := by
    intro i j hij hji_n hij_n s s' hs hs' hmeet
    set x := α + (i.1 : ℝ) / (n : ℝ)
    set y := α + (j.1 : ℝ) / (n : ℝ)
    by_cases hloc : circDist x y < δ
    · exfalso
      have hdisj := γ.inscribedShift_disjoint_local hv_min hv_le hbnd hδ_vel (show 0 < 4 * δ by linarith only [hδ_pos])
        h4δ_vel huc_loc α hn_pos (show 1 / (n : ℝ) < (4 * δ) / 16 by linarith only [hh_δ4])
        hij hji_n hij_n (by rw [circDist_symm]; linarith only [hloc])
      exact Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨s', hs', hmeet.symm⟩
    · push Not at hloc
      by_cases hout : ∀ c ∈ γ.crossings,
          (δ ≤ circDist x c.1 ∨ δ ≤ circDist y c.2) ∧
          (δ ≤ circDist x c.2 ∨ δ ≤ circDist y c.1)
      · exfalso
        have hdist_xy := hsep x y hloc hout
        have hdx := γ.inscribedShift_seg_dist hv_max hbnd_hi α hn_pos i ⟨s, hs, rfl⟩
        have hdy := γ.inscribedShift_seg_dist hv_max hbnd_hi α hn_pos j ⟨s', hs', rfl⟩
        rw [← hmeet] at hdy
        have htri := dist_triangle_right (γ.pos x) (γ.pos y) (segPos (poly i) (poly (finNext hn_pos i)) s)
        have hv_rew : v_max / (n : ℝ) = v_max * h := by dsimp only [h]; ring
        have hvh_pos : 0 < v_max * h := mul_pos hv_max hh_pos
        change dist (γ.pos x) _ ≤ v_max / (n : ℝ) at hdx
        change dist (γ.pos y) _ ≤ v_max / (n : ℝ) at hdy
        linarith only [hdist_xy, hdx, hdy, htri, hv_rew, hh_η, hvh_pos]
      · push Not at hout
        rcases hout with ⟨c, hc, hwin⟩
        have hc_sp := γ.crossings_spec c hc
        have hvar_c : ∀ t₀ τ : ℝ, |τ - t₀| ≤ 2 * δ →
            |(γ.vel τ).1 - (γ.vel t₀).1| ≤ |cross2 (γ.vel c.1) (γ.vel c.2)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
            |(γ.vel τ).2 - (γ.vel t₀).2| ≤ |cross2 (γ.vel c.1) (γ.vel c.2)| * min (1 / 8) (c_gap / 16) / (2 * v_max) := by
          intro t₀ τ hτ
          have hvc := hvar_cross c hc t₀ τ hτ
          have hmin_le : min (1 / 16 : ℝ) (c_gap / 32) ≤ min (1 / 8) (c_gap / 16) :=
            le_min ((min_le_left _ _).trans (by norm_num)) ((min_le_right _ _).trans (by linarith only [hc_pos]))
          have hmul := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin_le (abs_nonneg (cross2 (γ.vel c.1) (γ.vel c.2)))) (by positivity : (0 : ℝ) ≤ 2 * v_max)
          exact ⟨hvc.1.trans hmul, hvc.2.trans hmul⟩
        have hc1_mem : c.1 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩
        have hc2_mem : c.2 ∈ γ.crossingParams := (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩
        by_cases h12 : circDist x c.1 < δ ∧ circDist y c.2 < δ
        · have hw := hwin_apply hc1_mem hc2_mem hc_sp.2.2.2.1 hc_sp.2.2.2.2 hvar_c h12.1 h12.2 hs hs' hmeet
          exact ⟨c, hc, Or.inl ⟨hw.1, hw.2.1⟩, hw.2.2⟩
        · have h21 : circDist x c.2 < δ ∧ circDist y c.1 < δ := by
            have h12' : δ ≤ circDist x c.1 ∨ δ ≤ circDist y c.2 := by
              rw [not_and_or, not_lt, not_lt] at h12; exact h12
            exact hwin h12'
          have hD_sw : cross2 (γ.vel c.2) (γ.vel c.1) ≠ 0 := by rw [cross2_anticomm]; exact neg_ne_zero.mpr hc_sp.2.2.2.2
          have hvar_sw : ∀ t₀ τ : ℝ, |τ - t₀| ≤ 2 * δ →
              |(γ.vel τ).1 - (γ.vel t₀).1| ≤ |cross2 (γ.vel c.2) (γ.vel c.1)| * min (1 / 8) (c_gap / 16) / (2 * v_max) ∧
              |(γ.vel τ).2 - (γ.vel t₀).2| ≤ |cross2 (γ.vel c.2) (γ.vel c.1)| * min (1 / 8) (c_gap / 16) / (2 * v_max) := by
            intro t₀ τ hτ; rw [cross2_anticomm, abs_neg]; exact hvar_c t₀ τ hτ
          have hw := hwin_apply hc2_mem hc1_mem hc_sp.2.2.2.1.symm hD_sw hvar_sw h21.1 h21.2 hs hs' hmeet
          rw [← hc_sp.2.2.2.1] at hw
          exact ⟨c, hc, Or.inr ⟨hw.1, hw.2.1⟩, hw.2.2⟩
  -- Existence + sign preservation for every `c ∈ γ.crossings`:
  have hcross_exist : ∀ c ∈ γ.crossings,
      let i := segIdx α hn_pos c.1; let j := segIdx α hn_pos c.2
      (i ≠ j ∧ j ≠ finNext hn_pos i ∧ i ≠ finNext hn_pos j) ∧
      0 < cross2 (γ.vel c.1) (γ.vel c.2) *
        cross2 (sub2 (poly (finNext hn_pos i)) (poly i)) (sub2 (poly (finNext hn_pos j)) (poly j)) ∧
      ∃ s s' : ℝ, 0 < s ∧ s < 1 ∧ 0 < s' ∧ s' < 1 ∧
        segPos (poly i) (poly (finNext hn_pos i)) s = segPos (poly j) (poly (finNext hn_pos j)) s' := by
    intro c hc
    have hc_sp := γ.crossings_spec c hc
    obtain ⟨m₁, hlo₁, hhi₁⟩ := segIdx_spec α hn_pos c.1
    obtain ⟨m₂, hlo₂, hhi₂⟩ := segIdx_spec α hn_pos c.2
    set i := segIdx α hn_pos c.1; set j := segIdx α hn_pos c.2
    set a := α + (i.1 : ℝ) / (n : ℝ) + (m₁ : ℝ); set a' := α + (j.1 : ℝ) / (n : ℝ) + (m₂ : ℝ)
    have hdp_c : d_param ≤ circDist c.1 c.2 := hd_le (c.1, c.2) ((hmem_pairs c.1 c.2).mpr
      ⟨(γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩,
       (γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩, hc_sp.2.1.ne⟩)
    have hnonadj : i ≠ j ∧ j ≠ finNext hn_pos i ∧ i ≠ finNext hn_pos j := by
      have hcd_ij : ∀ (d : ℤ), (j.1 : ℤ) ≡ (i.1 : ℤ) + d [ZMOD (n : ℤ)] → |d| ≤ 1 → False := by
        intro d hmod hd
        obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
        have hdiff : (j.1 : ℝ) / (n : ℝ) - (i.1 : ℝ) / (n : ℝ) = (d : ℝ) / (n : ℝ) - (q : ℝ) := by
          have hz : ((j.1 : ℤ) - (i.1 : ℤ) - d : ℝ) = -(q : ℝ) * (n : ℝ) := by
            exact_mod_cast (by linarith only [hq] : (j.1 : ℤ) - (i.1 : ℤ) - d = -q * (n : ℤ))
          push_cast at hz; field_simp [hn_rpos.ne']; ring_nf at hz ⊢; linarith only [hz]
        have hle_cd := circDist_le_abs_sub_int c.1 c.2 (m₁ - m₂ + q)
        have hrew : c.1 - c.2 - ((m₁ - m₂ + q : ℤ) : ℝ) = (c.1 - a) - (c.2 - a') - (d : ℝ) * h := by
          have hd_rew : (d : ℝ) * h = (d : ℝ) / (n : ℝ) := by dsimp only [h]; ring
          dsimp only [a, a']; push_cast; linarith only [hdiff, hd_rew]
        rw [hrew] at hle_cd
        have h1 : |c.1 - a| ≤ h := by rw [abs_of_nonneg (sub_nonneg.mpr hlo₁)]; linarith only [hhi₁]
        have h2 : |c.2 - a'| ≤ h := by rw [abs_of_nonneg (sub_nonneg.mpr hlo₂)]; linarith only [hhi₂]
        have h3 : |(d : ℝ) * h| ≤ h := by
          rw [abs_mul, abs_of_pos hh_pos]; have hd1 : |(d : ℝ)| ≤ 1 := by exact_mod_cast hd
          nlinarith only [hd1, hh_pos]
        linarith only [hdp_c, hle_cd, abs_sub ((c.1 - a) - (c.2 - a')) ((d : ℝ) * h),
          abs_sub (c.1 - a) (c.2 - a'), h1, h2, h3, hh_δ4, h4δ_dp, hδ_pos]
      refine ⟨fun h => hcd_ij 0 (by rw [h]; simp) (by norm_num),
              fun h => hcd_ij 1 (by
                rw [h]; dsimp only [finNext]; rw [Int.modEq_iff_dvd]
                refine ⟨(((i.1 + 1) / n : ℕ) : ℤ), ?_⟩
                have hd : (n : ℤ) * (((i.1 + 1) / n : ℕ) : ℤ) + (((i.1 + 1) % n : ℕ) : ℤ) = (i.1 : ℤ) + 1 := by
                  exact_mod_cast Nat.div_add_mod (i.1 + 1) n
                linarith only [hd]) (by norm_num),
              fun h => hcd_ij (-1) (by
                rw [h]; dsimp only [finNext]; rw [Int.modEq_iff_dvd]
                refine ⟨-(((j.1 + 1) / n : ℕ) : ℤ), ?_⟩
                have hd : (n : ℤ) * (((j.1 + 1) / n : ℕ) : ℤ) + (((j.1 + 1) % n : ℕ) : ℤ) = (j.1 : ℤ) + 1 := by
                  exact_mod_cast Nat.div_add_mod (j.1 + 1) n
                linarith only [hd]) (by norm_num)⟩
    have hstrad : ∀ {t : ℝ} (_ : t ∈ γ.crossingParams) {u : Fin n} {m : ℤ},
        α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) ≤ t → t < α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) + h →
        α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) + c_gap * h ≤ t ∧
        t ≤ α + (u.1 : ℝ) / (n : ℝ) + (m : ℝ) + h - c_gap * h := by
      intro t ht u m hlo hhi
      obtain ⟨hg1, hg2⟩ := hgap_grid ht m
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)] at hg1
      rw [abs_of_pos (sub_pos.mpr hhi)] at hg2
      exact ⟨by linarith only [hg1], by linarith only [hg2]⟩
    have hex := γ.toRegularC1ClosedCurve.crossing_window_exists hv_max hbnd_hi
      hc_sp.2.2.2.1 hc_sp.2.2.2.2 hc_pos hh_pos (hvar_cross c hc c.1) (hvar_cross c hc c.2)
      ⟨by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo₁)]; linarith only [hhi₁, hh_δ4, hδ_pos],
       by rw [abs_of_pos (sub_pos.mpr hhi₁)]; linarith only [hlo₁, hh_δ4, hδ_pos]⟩
      ⟨by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo₂)]; linarith only [hhi₂, hh_δ4, hδ_pos],
       by rw [abs_of_pos (sub_pos.mpr hhi₂)]; linarith only [hlo₂, hh_δ4, hδ_pos]⟩
      (hstrad ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩) hlo₁ hhi₁)
      (hstrad ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inr rfl⟩) hlo₂ hhi₂)
    have hpa : γ.pos a = poly i := γ.pos_add_int _ m₁
    have hpah : γ.pos (a + h) = poly (finNext hn_pos i) := by
      rw [hpoly_next, show a + h = (α + (i.1 : ℝ) / (n : ℝ) + h) + (m₁ : ℝ) by dsimp only [a]; ring, γ.pos_add_int]
    have hpa' : γ.pos a' = poly j := γ.pos_add_int _ m₂
    have hpa'h : γ.pos (a' + h) = poly (finNext hn_pos j) := by
      rw [hpoly_next, show a' + h = (α + (j.1 : ℝ) / (n : ℝ) + h) + (m₂ : ℝ) by dsimp only [a']; ring, γ.pos_add_int]
    rw [hpa, hpah, hpa', hpa'h] at hex
    exact ⟨hnonadj, hex.1, hex.2⟩
  have hadj_neg : ∀ k : Fin n,
      dot2 (sub2 (poly (finNext hn_pos k)) (poly k)) (sub2 (poly (finPrev hn_pos k)) (poly k)) < 0 := by
    intro k
    set t₀ := α + (k.1 : ℝ) / (n : ℝ)
    have hdot := γ.dot2_adj_chords_neg hv_min hv_le (a := t₀ - h) (b := t₀) (c := t₀ + h)
      (by linarith only [hh_pos]) (by linarith only [hh_pos]) (hbnd t₀).1 (hbnd t₀).2 hε_loc.le le_rfl
      fun s hs => by
        have hlt : |s - t₀| < δ_vel := by
          rw [abs_lt]; exact ⟨by linarith only [hs.1, hh_δ4, h2δ_lt_vel, hδ_pos],
                              by linarith only [hs.2, hh_δ4, h2δ_lt_vel, hδ_pos]⟩
        exact ⟨(huc_loc s t₀ hlt).1.le, (huc_loc s t₀ hlt).2.le⟩
    rwa [← hpoly_next k, ← γ.inscribedShift_prev α hn_pos k] at hdot
  -- Construct `P : GenericPolygonalLoop`!
  let P : GenericPolygonalLoop :=
    { numVertices := n
      numVertices_ge := by omega
      vertex := poly
      seg_nondegenerate := fun k heq => by
        set t₀ := α + (k.1 : ℝ) / (n : ℝ)
        have hdot := γ.dot2_chord_vel_ge hv_min hv_le (t₀ := t₀) (a := t₀) (b := t₀ + h)
          (by linarith only [hh_pos]) (hbnd t₀).1 (hbnd t₀).2 le_rfl
          fun s hs => by
            have hlt : |s - t₀| < δ_vel := by
              rw [abs_lt]; exact ⟨by linarith only [hs.1, hh_δ4, h2δ_lt_vel, hδ_pos],
                                  by linarith only [hs.2, hh_δ4, h2δ_lt_vel, hδ_pos]⟩
            exact ⟨(huc_loc s t₀ hlt).1.le, (huc_loc s t₀ hlt).2.le⟩
        rw [← hpoly_next k] at hdot
        change _ ≤ dot2 (sub2 (poly (finNext hn_pos k)) (poly k)) _ at hdot
        rw [heq] at hdot; unfold sub2 dot2 at hdot
        have hpos : 0 < (3 / 4 : ℝ) * v_min ^ 2 * (t₀ + h - t₀) := by rw [show t₀ + h - t₀ = h by ring]; positivity
        linarith only [hdot, hpos]
      no_foldback := fun k _ => hadj_neg k
      vertex_not_on_other_seg := fun v k hvk hvk_n ⟨s, hs, hse⟩ => by
        by_cases hkn : v = finPrev hn_pos k
        · have hdot := hadj_neg k; rw [← hkn] at hdot
          have hrew : sub2 (poly v) (poly k) = smul2 s (sub2 (poly (finNext hn_pos k)) (poly k)) := by
            rw [← hse]; ext <;> (unfold sub2 smul2 segPos; ring)
          rw [hrew] at hdot; unfold dot2 smul2 at hdot
          have hnn : 0 ≤ s * ((sub2 (poly (finNext hn_pos k)) (poly k)).1 ^ 2 +
              (sub2 (poly (finNext hn_pos k)) (poly k)).2 ^ 2) := by have := hs.1; positivity
          linarith only [hdot, hnn]
        · obtain ⟨_, _, _, _, _, h0, _⟩ := hcross_classify k v hvk.symm hvk_n (fun h => hkn (by rw [h, finPrev_finNext]))
            s 0 hs ⟨le_refl 0, zero_le_one⟩ (by rw [segPos_zero]; exact hse)
          exact lt_irrefl (0 : ℝ) h0
      transverse_intersections := fun i j hij hji_n hij_n ⟨p, ⟨s, hs, hps⟩, ⟨s', hs', hps'⟩⟩ => by
        obtain ⟨c, hc, hor, _⟩ := hcross_classify i j hij hji_n hij_n s s' hs hs' (hps.trans hps'.symm)
        have hpos_cr := (hcross_exist c hc).2.1
        have hne_cr : cross2 (sub2 (poly (finNext hn_pos (segIdx α hn_pos c.1))) (poly (segIdx α hn_pos c.1)))
            (sub2 (poly (finNext hn_pos (segIdx α hn_pos c.2))) (poly (segIdx α hn_pos c.2))) ≠ 0 :=
          fun h0 => lt_irrefl (0 : ℝ) (by rw [h0, mul_zero] at hpos_cr; exact hpos_cr)
        rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_cr
        · rw [cross2_anticomm]; exact neg_ne_zero.mpr hne_cr
      simple_crossings := fun i j k hij hjk hik p hpi hpj hpk => by
        have hadj_disj : ∀ u : Fin n, p ∈ openSeg (poly u) (poly (finNext hn_pos u)) →
            p ∈ openSeg (poly (finNext hn_pos u)) (poly (finNext hn_pos (finNext hn_pos u))) → False := by
          intro u ⟨s₁, hs₁, hp₁⟩ ⟨s₂, hs₂, hp₂⟩
          have hdot := hadj_neg (finNext hn_pos u); rw [finPrev_finNext] at hdot
          have hrel : smul2 (1 - s₁) (sub2 (poly u) (poly (finNext hn_pos u))) =
              smul2 s₂ (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))) := by
            have h1 : sub2 p (poly (finNext hn_pos u)) = smul2 (1 - s₁) (sub2 (poly u) (poly (finNext hn_pos u))) := by
              rw [← hp₁]; ext <;> (unfold sub2 smul2 segPos; ring)
            have h2 : sub2 p (poly (finNext hn_pos u)) = smul2 s₂ (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))) := by
              rw [← hp₂]; ext <;> (unfold sub2 smul2 segPos; ring)
            exact h1.symm.trans h2
          have heq_dot : (1 - s₁) * dot2 (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u)))
              (sub2 (poly u) (poly (finNext hn_pos u))) =
              s₂ * normSq2 (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))) := by
            have h1 := congrArg Prod.fst hrel; have h2 := congrArg Prod.snd hrel
            unfold smul2 at h1 h2; unfold dot2 normSq2
            linear_combination (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))).1 * h1 +
              (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))).2 * h2
          have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hs₁.2) hdot
          have hnn2 : 0 ≤ s₂ * normSq2 (sub2 (poly (finNext hn_pos (finNext hn_pos u))) (poly (finNext hn_pos u))) := by
            have := hs₂.1; unfold normSq2; positivity
          linarith only [heq_dot, hneg, hnn2]
        rcases hpi with ⟨si, hsi, hpi_eq⟩; rcases hpj with ⟨sj, hsj, hpj_eq⟩; rcases hpk with ⟨sk, hsk, hpk_eq⟩
        obtain ⟨c₁, hc₁, hor₁, _⟩ := hcross_classify i j hij
          (fun h => hadj_disj i ⟨si, hsi, hpi_eq⟩ (h ▸ ⟨sj, hsj, hpj_eq⟩))
          (fun h => hadj_disj j ⟨sj, hsj, hpj_eq⟩ (h ▸ ⟨si, hsi, hpi_eq⟩))
          si sj ⟨hsi.1.le, hsi.2.le⟩ ⟨hsj.1.le, hsj.2.le⟩ (hpi_eq.trans hpj_eq.symm)
        obtain ⟨c₂, hc₂, hor₂, _⟩ := hcross_classify i k hik
          (fun h => hadj_disj i ⟨si, hsi, hpi_eq⟩ (h ▸ ⟨sk, hsk, hpk_eq⟩))
          (fun h => hadj_disj k ⟨sk, hsk, hpk_eq⟩ (h ▸ ⟨si, hsi, hpi_eq⟩))
          si sk ⟨hsi.1.le, hsi.2.le⟩ ⟨hsk.1.le, hsk.2.le⟩ (hpi_eq.trans hpk_eq.symm)
        rcases hor₁ with ⟨hi1, hj1⟩ | ⟨hi1, hj1⟩ <;> rcases hor₂ with ⟨hi2, hk2⟩ | ⟨hi2, hk2⟩
        · have hc_eq := γ.crossings_fst_inj hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩) (hi1.symm.trans hi2))
          exact hjk (hj1.trans (by rw [hc_eq]; exact hk2.symm))
        · exact γ.crossings_fst_ne_snd hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inl rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inr rfl⟩) (hi1.symm.trans hi2))
        · exact γ.crossings_fst_ne_snd hc₂ hc₁ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inl rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩) (hi2.symm.trans hi1))
        · have hc_eq := γ.crossings_snd_inj hc₁ hc₂ (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c₁, hc₁, Or.inr rfl⟩)
            _ ((γ.mem_crossingParams_iff _).mpr ⟨c₂, hc₂, Or.inr rfl⟩) (hi1.symm.trans hi2))
          exact hjk (hj1.trans (by rw [hc_eq]; exact hk2.symm)) }
  have hcr_iff : ∀ i j : Fin P.numVertices, P.Crosses i j ↔
      ∃ c ∈ γ.crossings,
        (i = segIdx α P.numVertices_pos c.1 ∧ j = segIdx α P.numVertices_pos c.2) ∨
        (i = segIdx α P.numVertices_pos c.2 ∧ j = segIdx α P.numVertices_pos c.1) := fun i j =>
    ⟨fun ⟨⟨hij, hji_n, hij_n⟩, _, ⟨s, hs, hps⟩, ⟨s', hs', hps'⟩⟩ =>
      let ⟨c, hc, hor, _⟩ := hcross_classify i j hij hji_n hij_n s s' hs hs' (hps.trans hps'.symm); ⟨c, hc, hor⟩,
     fun ⟨c, hc, hor⟩ => by
      obtain ⟨hna, _, s, s', hs0, hs1, hs'0, hs'1, hmeet⟩ := hcross_exist c hc
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hna, _, ⟨s, ⟨hs0.le, hs1.le⟩, rfl⟩, ⟨s', ⟨hs'0.le, hs'1.le⟩, hmeet.symm⟩⟩
      · exact ⟨⟨hna.1.symm, hna.2.2, hna.2.1⟩, _, ⟨s', ⟨hs'0.le, hs'1.le⟩, rfl⟩, ⟨s, ⟨hs0.le, hs1.le⟩, hmeet⟩⟩⟩
  have hcards := γ.card_pslg_of_crossing_bijection P rfl hseg_inj hcr_iff
  refine ⟨P, rfl, rfl, hseg_inj, hcr_iff, fun c hc => (hcross_exist c hc).2.1, fun c hc => ?_,
    hcards.1, hcards.2.1, hcards.2.2⟩
  have hcr : P.Crosses (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2) :=
    (hcr_iff _ _).mpr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
  have hsp := P.crossing_spec hcr
  obtain ⟨c', hc', hor, _, _, _, _, hdist⟩ := hcross_classify _ _ hcr.1.1 hcr.1.2.1 hcr.1.2.2
    (P.crossingParam (segIdx α P.numVertices_pos c.1) (segIdx α P.numVertices_pos c.2))
    (P.crossingParam (segIdx α P.numVertices_pos c.2) (segIdx α P.numVertices_pos c.1))
    ⟨hsp.1.le, hsp.2.1.le⟩ ⟨(P.crossing_spec (P.crosses_symm hcr)).1.le, (P.crossing_spec (P.crosses_symm hcr)).2.1.le⟩ hsp.2.2.1
  have hc_eq : c' = c := by
    rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (γ.crossings_fst_inj hc hc' (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
        _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inl rfl⟩) h1)).symm
    · exact absurd (hseg_inj _ ((γ.mem_crossingParams_iff _).mpr ⟨c, hc, Or.inl rfl⟩)
        _ ((γ.mem_crossingParams_iff _).mpr ⟨c', hc', Or.inr rfl⟩) h1) (γ.crossings_fst_ne_snd hc hc')
  rw [hc_eq, show 2 * v_max * h = 2 * v_max / (n : ℝ) by dsimp only [h]; ring] at hdist
  exact hdist

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
