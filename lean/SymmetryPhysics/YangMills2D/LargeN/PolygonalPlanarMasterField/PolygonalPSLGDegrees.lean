/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPSLG

/-!
# Vertex Degrees and Alternating Crossing Strands of `GenericPolygonalLoop`

For every `γ : GenericPolygonalLoop`, proves:
1. `degree_original_vertex`: every original vertex `P_u` has degree exactly `2` in
   `γ.toStraightLineGraph`.
2. `degree_crossing_vertex`: every pairwise crossing vertex `C_{i, j}` has degree exactly `4` in
   `γ.toStraightLineGraph`, and the geometric cyclic rotation `σ` at `C_{i, j}` strictly alternates
   between strand `i` and strand `j`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

namespace GenericPolygonalLoop

variable (γ : GenericPolygonalLoop)

/-- Tangent angle of `-v` differs from `tangentAngle v` by `±π`. -/
private lemma tangentAngle_neg_eq {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    let v' : ℝ × ℝ := (-v.1, -v.2)
    tangentAngle v' = tangentAngle v + Real.pi ∨
    tangentAngle v' = tangentAngle v - Real.pi := by
  intro v'
  have hv_c : vecToComplex v ≠ 0 := fun h => hv (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hv'_c : vecToComplex v' = -vecToComplex v := by
    apply Complex.ext <;> simp [vecToComplex, v']
  change Complex.arg (vecToComplex v') = Complex.arg (vecToComplex v) + Real.pi ∨
    Complex.arg (vecToComplex v') = Complex.arg (vecToComplex v) - Real.pi
  rw [hv'_c]
  by_cases h : (vecToComplex v).im < 0 ∨ ((vecToComplex v).im = 0 ∧ 0 < (vecToComplex v).re)
  · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_iff.mpr h)
  · right; rw [Complex.arg_neg_eq_arg_sub_pi_iff]
    push Not at h
    rcases lt_or_eq_of_le h.1 with hpos | him0
    · exact Or.inl hpos
    · right; refine ⟨him0.symm, lt_of_le_of_ne (h.2 him0.symm) ?_⟩
      intro hre0; exact hv_c (Complex.ext hre0 him0.symm)

/-- Every original vertex `γ.origVertex u` has degree `2` in `γ.toStraightLineGraph`: its
incident darts are precisely the forward start of segment `u` and the backward end of
segment `prevIdx u`. -/
theorem degree_original_vertex (u : Fin γ.numVertices) :
    let G := γ.toStraightLineGraph
    let d₁ : γ.Edge × Bool := (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true)
    let d₂ : γ.Edge × Bool :=
      (⟨γ.prevIdx u, ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, false)
    d₁ ≠ d₂ ∧
    (∀ d : γ.Edge × Bool, G.dartVertex d = γ.origVertex u ↔ d = d₁ ∨ d = d₂) ∧
    (G.fiberList (γ.origVertex u)).length = 2 := by
  intro G d₁ d₂
  have hu_prev : γ.prevIdx u ≠ u := by
    intro h
    have h1 := congrArg γ.nextIdx h
    rw [show γ.nextIdx (γ.prevIdx u) = u from finNext_finPrev γ.numVertices_pos u] at h1
    exact finNext_ne_self (by have := γ.numVertices_ge; omega) u h1.symm
  have hd_ne : d₁ ≠ d₂ := fun h => hu_prev (congrArg (fun x => x.1.1) h).symm
  have hmem_iff : ∀ d : γ.Edge × Bool, G.dartVertex d = γ.origVertex u ↔ d = d₁ ∨ d = d₂ := by
    intro d
    constructor
    · rcases d with ⟨⟨i, k⟩, dir⟩
      intro hv
      have hpos := congrArg Subtype.val hv
      cases dir
      · -- `dir = false`: `tgt ⟨i, k⟩ = origVertex u`, so `segPos i (knot[k+1]) = vertex u`.
        have ht_mem := γ.knotList_mem_Icc i (k := k.1 + 1) (by rw [γ.knotList_length]; omega)
        have hpos' : segPos (γ.vertex i) (γ.vertex (γ.nextIdx i))
            ((γ.knotList i)[k.1 + 1]'(by rw [γ.knotList_length]; omega)) = γ.vertex u := hpos
        have hpos_gt0 : 0 < (γ.knotList i)[k.1 + 1]'(by rw [γ.knotList_length]; omega) := by
          rw [← γ.knotList_zero i]
          exact γ.knotList_strictMono i (Nat.succ_pos k.1) (by rw [γ.knotList_length]; omega)
        have hu_next : u = γ.nextIdx i := by
          by_contra hne_n
          have hne_i : u ≠ i := by
            rintro rfl
            have := γ.segPos_inj_on_seg u (hpos'.trans (segPos_zero _ _).symm); linarith
          exact γ.vertex_not_on_other_seg u i hne_i hne_n ⟨_, ht_mem, hpos'⟩
        have hi_eq : i = γ.prevIdx u := by
          rw [hu_next]; exact (finPrev_finNext γ.numVertices_pos i).symm
        have ht1 : (γ.knotList i)[k.1 + 1]'(by rw [γ.knotList_length]; omega) = 1 :=
          γ.segPos_inj_on_seg i (hpos'.trans (by rw [hu_next]; exact (segPos_one _ _).symm))
        have hk_last : k.1 + 1 = γ.numSub i := by
          by_contra hne_l
          have hlt : k.1 + 1 < γ.numSub i := by omega
          have := γ.knotList_strictMono i hlt (by rw [γ.knotList_length]; omega)
          rw [γ.knotList_last, ht1] at this; linarith
        right; dsimp only [d₂]; subst hi_eq
        have hkeq : k = ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hkeq]
      · -- `dir = true`: `src ⟨i, k⟩ = origVertex u`, so `segPos i (knot[k]) = vertex u`.
        have ht_mem := γ.knotList_mem_Icc i (k := k.1) (by rw [γ.knotList_length]; omega)
        have hpos' : segPos (γ.vertex i) (γ.vertex (γ.nextIdx i))
            ((γ.knotList i)[k.1]'(by rw [γ.knotList_length]; omega)) = γ.vertex u := hpos
        have hpos_lt1 : (γ.knotList i)[k.1]'(by rw [γ.knotList_length]; omega) < 1 := by
          rw [← γ.knotList_last i]
          exact γ.knotList_strictMono i k.2 (by rw [γ.knotList_length]; omega)
        have hu_i : u = i := by
          by_contra hne_i
          have hne_n : u ≠ γ.nextIdx i := by
            rintro rfl
            have := γ.segPos_inj_on_seg i (hpos'.trans (segPos_one _ _).symm); linarith
          exact γ.vertex_not_on_other_seg u i hne_i hne_n ⟨_, ht_mem, hpos'⟩
        subst hu_i
        have ht0 : (γ.knotList u)[k.1]'(by rw [γ.knotList_length]; omega) = 0 :=
          γ.segPos_inj_on_seg u (hpos'.trans (segPos_zero _ _).symm)
        have hk0 : k.1 = 0 := by
          by_contra hne0
          have := γ.knotList_strictMono u (show 0 < k.1 by omega) (by rw [γ.knotList_length]; omega)
          rw [γ.knotList_zero, ht0] at this; linarith
        left; exact Prod.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hk0))) rfl
    · rintro (rfl | rfl)
      · exact γ.knotVertex_zero u
      · have hsub : γ.numSub (γ.prevIdx u) - 1 + 1 = γ.numSub (γ.prevIdx u) :=
          Nat.sub_add_cancel (Nat.succ_pos _)
        have hlast := γ.knotVertex_last (γ.prevIdx u)
        rw [show γ.nextIdx (γ.prevIdx u) = u from finNext_finPrev γ.numVertices_pos u] at hlast
        exact Subtype.ext (by
          change segPos _ _ ((γ.knotList (γ.prevIdx u))[γ.numSub (γ.prevIdx u) - 1 + 1]'_) = γ.vertex u
          have : (γ.knotList (γ.prevIdx u))[γ.numSub (γ.prevIdx u) - 1 + 1]'(by rw [γ.knotList_length]; omega) = 1 := by
            simpa [hsub] using γ.knotList_last (γ.prevIdx u)
          rw [this, segPos_one, show γ.nextIdx (γ.prevIdx u) = u from finNext_finPrev γ.numVertices_pos u])
  refine ⟨hd_ne, hmem_iff, ?_⟩
  have hfin : (G.fiberList (γ.origVertex u)).toFinset = {d₁, d₂} := by
    ext d; simp [G.mem_fiberList_iff, hmem_iff d]
  rw [← List.toFinset_card_of_nodup (G.fiberList_nodup _), hfin, Finset.card_pair hd_ne]

/-- Every pairwise crossing vertex `C_{i, j}` has degree `4` in `γ.toStraightLineGraph`, and the
geometric cyclic rotation `σ` strictly alternates between strand `i` and strand `j`. -/
theorem degree_crossing_vertex {i j : Fin γ.numVertices} (h : γ.Crosses i j) :
    let G := γ.toStraightLineGraph
    let vc : γ.Vertex := ⟨γ.crossingPoint i j, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, rfl⟩⟩)⟩
    (G.fiberList vc).length = 4 ∧
    (∀ d : γ.Edge × Bool, G.dartVertex d = vc →
      (d.1.1 = i ∨ d.1.1 = j) ∧
      (d.1.1 = i → (G.σ d).1.1 = j) ∧
      (d.1.1 = j → (G.σ d).1.1 = i)) := by
  intro G vc
  have hsp := γ.crossing_spec h
  have hij : i ≠ j := h.1.1
  -- Locate the unique knot index `ki ∈ (0, numSub i)` on segment `i` and `kj ∈ (0, numSub j)` on segment `j`.
  have hmem_i : γ.crossingParam i j ∈ γ.knotList i := by
    unfold knotList; rw [List.cons_append]
    exact List.mem_cons_of_mem 0 (List.mem_append_left [1]
      ((γ.crossingParamsList_mem_iff i _).mpr ⟨j, h, rfl⟩))
  obtain ⟨ki, hki_lt, hki_eq⟩ := List.getElem_of_mem hmem_i
  have hki_pos : 0 < ki := by
    by_contra h0; have hki0 : ki = 0 := by omega
    subst hki0; rw [γ.knotList_zero] at hki_eq; linarith [hsp.1]
  have hki_sub : ki < γ.numSub i := by
    by_contra hge
    have hkl : ki = γ.numSub i := by rw [γ.knotList_length] at hki_lt; omega
    subst hkl; rw [γ.knotList_last] at hki_eq; linarith [hsp.2.1]
  have hji : γ.Crosses j i := γ.crosses_symm h
  have hsp_ji := γ.crossing_spec hji
  have hmem_j : γ.crossingParam j i ∈ γ.knotList j := by
    unfold knotList; rw [List.cons_append]
    exact List.mem_cons_of_mem 0 (List.mem_append_left [1]
      ((γ.crossingParamsList_mem_iff j _).mpr ⟨i, hji, rfl⟩))
  obtain ⟨kj, hkj_lt, hkj_eq⟩ := List.getElem_of_mem hmem_j
  have hkj_pos : 0 < kj := by
    by_contra h0; have hkj0 : kj = 0 := by omega
    subst hkj0; rw [γ.knotList_zero] at hkj_eq; linarith [hsp_ji.1]
  have hkj_sub : kj < γ.numSub j := by
    by_contra hge
    have hkl : kj = γ.numSub j := by rw [γ.knotList_length] at hkj_lt; omega
    subst hkl; rw [γ.knotList_last] at hkj_eq; linarith [hsp_ji.2.1]
  -- Define the 4 incident darts at `vc`: `di_pos, di_neg` on strand `i`, `dj_pos, dj_neg` on strand `j`.
  let di_pos : γ.Edge × Bool := (⟨i, ⟨ki, hki_sub⟩⟩, true)
  let di_neg : γ.Edge × Bool := (⟨i, ⟨ki - 1, by omega⟩⟩, false)
  let dj_pos : γ.Edge × Bool := (⟨j, ⟨kj, hkj_sub⟩⟩, true)
  let dj_neg : γ.Edge × Bool := (⟨j, ⟨kj - 1, by omega⟩⟩, false)
  have hv_di_pos : G.dartVertex di_pos = vc := Subtype.ext (by
    change segPos _ _ ((γ.knotList i)[ki]'hki_lt) = γ.crossingPoint i j; rw [hki_eq]; rfl)
  have hv_di_neg : G.dartVertex di_neg = vc := Subtype.ext (by
    change segPos _ _ ((γ.knotList i)[ki - 1 + 1]'_) = γ.crossingPoint i j
    have : (γ.knotList i)[ki - 1 + 1]'(by rw [γ.knotList_length]; omega) = γ.crossingParam i j := by
      simpa [Nat.sub_add_cancel hki_pos] using hki_eq
    rw [this]; rfl)
  have hv_dj_pos : G.dartVertex dj_pos = vc := Subtype.ext (by
    change segPos _ _ ((γ.knotList j)[kj]'hkj_lt) = γ.crossingPoint i j
    rw [hkj_eq]; exact hsp.2.2.1.symm)
  have hv_dj_neg : G.dartVertex dj_neg = vc := Subtype.ext (by
    change segPos _ _ ((γ.knotList j)[kj - 1 + 1]'_) = γ.crossingPoint i j
    have : (γ.knotList j)[kj - 1 + 1]'(by rw [γ.knotList_length]; omega) = γ.crossingParam j i := by
      simpa [Nat.sub_add_cancel hkj_pos] using hkj_eq
    rw [this]; exact hsp.2.2.1.symm)
  have hmem_iff : ∀ d : γ.Edge × Bool,
      G.dartVertex d = vc ↔ d = di_pos ∨ d = di_neg ∨ d = dj_pos ∨ d = dj_neg := by
    intro d
    constructor
    · rcases d with ⟨⟨m, km⟩, dir⟩
      intro hv
      have hpos := congrArg Subtype.val hv
      -- Show `m = i ∨ m = j` via `simple_crossings` + `vertex_not_on_other_seg`
      have hm_eq : m = i ∨ m = j := by
        let idx : ℕ := if dir then km.1 else km.1 + 1
        have hidx_lt : idx < (γ.knotList m).length := by
          dsimp only [idx]; split_ifs <;> (rw [γ.knotList_length]; omega)
        have hpt_m : segPos (γ.vertex m) (γ.vertex (γ.nextIdx m)) ((γ.knotList m)[idx]'hidx_lt) =
            γ.crossingPoint i j := by
          cases dir <;> exact hpos
        have ht_Icc := γ.knotList_mem_Icc m hidx_lt
        have ht_pos : 0 < (γ.knotList m)[idx]'hidx_lt := by
          rcases eq_or_lt_of_le ht_Icc.1 with h0 | hgt
          · exfalso; rw [← h0, segPos_zero] at hpt_m
            have hne1 : m ≠ i := fun heq => by
              subst heq; have := γ.segPos_inj_on_seg m (hpt_m.symm.trans (segPos_zero _ _).symm)
              linarith [hsp.1]
            have hne2 : m ≠ γ.nextIdx i := fun heq => by
              subst heq; have := γ.segPos_inj_on_seg i (hpt_m.symm.trans (segPos_one _ _).symm)
              linarith [hsp.2.1]
            exact γ.vertex_not_on_other_seg m i hne1 hne2
              (hpt_m ▸ ⟨γ.crossingParam i j, ⟨hsp.1.le, hsp.2.1.le⟩, rfl⟩)
          · exact hgt
        have ht_lt : (γ.knotList m)[idx]'hidx_lt < 1 := by
          rcases eq_or_lt_of_le ht_Icc.2 with h1 | hlt
          · exfalso; rw [h1, segPos_one] at hpt_m
            have hne1 : γ.nextIdx m ≠ i := fun heq => by
              rw [heq] at hpt_m
              have := γ.segPos_inj_on_seg i (hpt_m.symm.trans (segPos_zero _ _).symm); linarith [hsp.1]
            have hne2 : γ.nextIdx m ≠ γ.nextIdx i := fun heq => by
              rw [heq] at hpt_m
              have := γ.segPos_inj_on_seg i (hpt_m.symm.trans (segPos_one _ _).symm); linarith [hsp.2.1]
            exact γ.vertex_not_on_other_seg (γ.nextIdx m) i hne1 hne2
              (hpt_m ▸ ⟨γ.crossingParam i j, ⟨hsp.1.le, hsp.2.1.le⟩, rfl⟩)
          · exact hlt
        by_contra hneither; push Not at hneither
        exact γ.simple_crossings m i j hneither.1 hij hneither.2 (γ.crossingPoint i j)
          ⟨_, ⟨ht_pos, ht_lt⟩, hpt_m⟩ hsp.2.2.2.1 hsp.2.2.2.2.1
      rcases hm_eq with hm_i | hm_j
      · subst m
        cases dir
        · have ht_eq : (γ.knotList i)[km.1 + 1]'(by rw [γ.knotList_length]; omega) =
              (γ.knotList i)[ki]'hki_lt := by
            rw [hki_eq]; exact γ.segPos_inj_on_seg i hpos
          have hk_eq : km.1 + 1 = ki := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · linarith [γ.knotList_strictMono i h1 hki_lt]
            · linarith [γ.knotList_strictMono i h2 (by rw [γ.knotList_length]; omega)]
          have hkm : km = ⟨ki - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          right; left; dsimp only [di_neg]; rw [hkm]
        · have ht_eq : (γ.knotList i)[km.1]'(by rw [γ.knotList_length]; omega) =
              (γ.knotList i)[ki]'hki_lt := by
            rw [hki_eq]; exact γ.segPos_inj_on_seg i hpos
          have hk_eq : km.1 = ki := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · linarith [γ.knotList_strictMono i h1 hki_lt]
            · linarith [γ.knotList_strictMono i h2 (by rw [γ.knotList_length]; omega)]
          have hkm : km = ⟨ki, hki_sub⟩ := Fin.ext hk_eq
          left; dsimp only [di_pos]; rw [hkm]
      · subst m
        cases dir
        · have ht_eq : (γ.knotList j)[km.1 + 1]'(by rw [γ.knotList_length]; omega) =
              (γ.knotList j)[kj]'hkj_lt := by
            rw [hkj_eq]; exact γ.segPos_inj_on_seg j (hpos.trans hsp.2.2.1)
          have hk_eq : km.1 + 1 = kj := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · linarith [γ.knotList_strictMono j h1 hkj_lt]
            · linarith [γ.knotList_strictMono j h2 (by rw [γ.knotList_length]; omega)]
          have hkm : km = ⟨kj - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          right; right; right; dsimp only [dj_neg]; rw [hkm]
        · have ht_eq : (γ.knotList j)[km.1]'(by rw [γ.knotList_length]; omega) =
              (γ.knotList j)[kj]'hkj_lt := by
            rw [hkj_eq]; exact γ.segPos_inj_on_seg j (hpos.trans hsp.2.2.1)
          have hk_eq : km.1 = kj := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h1 | h2
            · linarith [γ.knotList_strictMono j h1 hkj_lt]
            · linarith [γ.knotList_strictMono j h2 (by rw [γ.knotList_length]; omega)]
          have hkm : km = ⟨kj, hkj_sub⟩ := Fin.ext hk_eq
          right; right; left; dsimp only [dj_pos]; rw [hkm]
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hne_i : di_pos ≠ di_neg := by simp [di_pos, di_neg]
  have hne_j : dj_pos ≠ dj_neg := by simp [dj_pos, dj_neg]
  have hne_ij1 : di_pos ≠ dj_pos := fun heq => hij (congrArg (fun x => x.1.1) heq)
  have hne_ij2 : di_pos ≠ dj_neg := fun heq => hij (congrArg (fun x => x.1.1) heq)
  have hne_ij3 : di_neg ≠ dj_pos := fun heq => hij (congrArg (fun x => x.1.1) heq)
  have hne_ij4 : di_neg ≠ dj_neg := fun heq => hij (congrArg (fun x => x.1.1) heq)
  have hlen4 : (G.fiberList vc).length = 4 := by
    have hfin : (G.fiberList vc).toFinset = {di_pos, di_neg, dj_pos, dj_neg} := by
      ext d; simp [G.mem_fiberList_iff, hmem_iff d]
    rw [← List.toFinset_card_of_nodup (G.fiberList_nodup _), hfin]
    simp [Finset.card_insert_of_notMem, hne_i, hne_j, hne_ij1, hne_ij2, hne_ij3, hne_ij4]
  -- Compute exact angles of the 4 darts: positive multiples of `±segVec i` and `±segVec j`!
  have hang_di_pos : G.dartAngle di_pos = tangentAngle (γ.segVec i) := by
    have hdt : 0 < (γ.knotList i)[ki + 1]'(by rw [γ.knotList_length]; omega) -
        (γ.knotList i)[ki]'hki_lt :=
      sub_pos.mpr (γ.knotList_strictMono i (Nat.lt_succ_self ki) (by rw [γ.knotList_length]; omega))
    have hvel : G.dartVel di_pos =
        smul2 ((γ.knotList i)[ki + 1]'(by rw [γ.knotList_length]; omega) - (γ.knotList i)[ki]'hki_lt)
          (γ.segVec i) := by
      ext <;> (simp only [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
        StraightLineGraph.dartTarget, ↓reduceIte, G, toStraightLineGraph, knotVertex, segPos,
        segVec, sub2, smul2, di_pos]; ring)
    change tangentAngle (G.dartVel di_pos) = _; rw [hvel]; exact tangentAngle_scale_pos hdt _
  have hang_di_neg : G.dartAngle di_neg = tangentAngle (-(γ.segVec i).1, -(γ.segVec i).2) := by
    have hdt : 0 < (γ.knotList i)[ki - 1 + 1]'(by rw [γ.knotList_length]; omega) -
        (γ.knotList i)[ki - 1]'(by rw [γ.knotList_length]; omega) :=
      sub_pos.mpr (γ.knotList_strictMono i (Nat.lt_succ_self (ki - 1)) (by rw [γ.knotList_length]; omega))
    have hvel : G.dartVel di_neg =
        smul2 ((γ.knotList i)[ki - 1 + 1]'(by rw [γ.knotList_length]; omega) -
          (γ.knotList i)[ki - 1]'(by rw [γ.knotList_length]; omega))
          (-(γ.segVec i).1, -(γ.segVec i).2) := by
      ext <;> (simp only [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
        StraightLineGraph.dartTarget, Bool.false_eq_true, ↓reduceIte, G, toStraightLineGraph,
        knotVertex, segPos, segVec, sub2, smul2, di_neg]; ring)
    change tangentAngle (G.dartVel di_neg) = _; rw [hvel]; exact tangentAngle_scale_pos hdt _
  have hang_dj_pos : G.dartAngle dj_pos = tangentAngle (γ.segVec j) := by
    have hdt : 0 < (γ.knotList j)[kj + 1]'(by rw [γ.knotList_length]; omega) -
        (γ.knotList j)[kj]'hkj_lt :=
      sub_pos.mpr (γ.knotList_strictMono j (Nat.lt_succ_self kj) (by rw [γ.knotList_length]; omega))
    have hvel : G.dartVel dj_pos =
        smul2 ((γ.knotList j)[kj + 1]'(by rw [γ.knotList_length]; omega) - (γ.knotList j)[kj]'hkj_lt)
          (γ.segVec j) := by
      ext <;> (simp only [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
        StraightLineGraph.dartTarget, ↓reduceIte, G, toStraightLineGraph, knotVertex, segPos,
        segVec, sub2, smul2, dj_pos]; ring)
    change tangentAngle (G.dartVel dj_pos) = _; rw [hvel]; exact tangentAngle_scale_pos hdt _
  have hang_dj_neg : G.dartAngle dj_neg = tangentAngle (-(γ.segVec j).1, -(γ.segVec j).2) := by
    have hdt : 0 < (γ.knotList j)[kj - 1 + 1]'(by rw [γ.knotList_length]; omega) -
        (γ.knotList j)[kj - 1]'(by rw [γ.knotList_length]; omega) :=
      sub_pos.mpr (γ.knotList_strictMono j (Nat.lt_succ_self (kj - 1)) (by rw [γ.knotList_length]; omega))
    have hvel : G.dartVel dj_neg =
        smul2 ((γ.knotList j)[kj - 1 + 1]'(by rw [γ.knotList_length]; omega) -
          (γ.knotList j)[kj - 1]'(by rw [γ.knotList_length]; omega))
          (-(γ.segVec j).1, -(γ.segVec j).2) := by
      ext <;> (simp only [StraightLineGraph.dartVel, StraightLineGraph.dartVertex,
        StraightLineGraph.dartTarget, Bool.false_eq_true, ↓reduceIte, G, toStraightLineGraph,
        knotVertex, segPos, segVec, sub2, smul2, dj_neg]; ring)
    change tangentAngle (G.dartVel dj_neg) = _; rw [hvel]; exact tangentAngle_scale_pos hdt _
  -- Order the two darts of strand `i` as `(i₁, i₂)` with `dartAngle i₂ = dartAngle i₁ + π`,
  -- and similarly `(j₁, j₂)` for strand `j`!
  obtain ⟨i₁, i₂, hi_pair, hi_ang⟩ : ∃ i₁ i₂ : γ.Edge × Bool,
      ({i₁, i₂} : Finset (γ.Edge × Bool)) = {di_pos, di_neg} ∧
      G.dartAngle i₂ = G.dartAngle i₁ + Real.pi := by
    rcases tangentAngle_neg_eq (γ.segVec_ne_zero i) with heq | heq
    · exact ⟨di_pos, di_neg, rfl, by rw [hang_di_pos, hang_di_neg, heq]⟩
    · exact ⟨di_neg, di_pos, by rw [Finset.pair_comm], by rw [hang_di_pos, hang_di_neg, heq]; ring⟩
  obtain ⟨j₁, j₂, hj_pair, hj_ang⟩ : ∃ j₁ j₂ : γ.Edge × Bool,
      ({j₁, j₂} : Finset (γ.Edge × Bool)) = {dj_pos, dj_neg} ∧
      G.dartAngle j₂ = G.dartAngle j₁ + Real.pi := by
    rcases tangentAngle_neg_eq (γ.segVec_ne_zero j) with heq | heq
    · exact ⟨dj_pos, dj_neg, rfl, by rw [hang_dj_pos, hang_dj_neg, heq]⟩
    · exact ⟨dj_neg, dj_pos, by rw [Finset.pair_comm], by rw [hang_dj_pos, hang_dj_neg, heq]; ring⟩
  have hi_seg : i₁.1.1 = i ∧ i₂.1.1 = i := by
    have h1 : i₁ ∈ ({di_pos, di_neg} : Finset _) := hi_pair ▸ Finset.mem_insert_self i₁ {i₂}
    have h2 : i₂ ∈ ({di_pos, di_neg} : Finset _) := hi_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨by rcases h1 with rfl | rfl <;> rfl, by rcases h2 with rfl | rfl <;> rfl⟩
  have hj_seg : j₁.1.1 = j ∧ j₂.1.1 = j := by
    have h1 : j₁ ∈ ({dj_pos, dj_neg} : Finset _) := hj_pair ▸ Finset.mem_insert_self j₁ {j₂}
    have h2 : j₂ ∈ ({dj_pos, dj_neg} : Finset _) := hj_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨by rcases h1 with rfl | rfl <;> rfl, by rcases h2 with rfl | rfl <;> rfl⟩
  have hi_v : G.dartVertex i₁ = vc ∧ G.dartVertex i₂ = vc := by
    have h1 : i₁ ∈ ({di_pos, di_neg} : Finset _) := hi_pair ▸ Finset.mem_insert_self i₁ {i₂}
    have h2 : i₂ ∈ ({di_pos, di_neg} : Finset _) := hi_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨by rcases h1 with rfl | rfl <;> assumption, by rcases h2 with rfl | rfl <;> assumption⟩
  have hj_v : G.dartVertex j₁ = vc ∧ G.dartVertex j₂ = vc := by
    have h1 : j₁ ∈ ({dj_pos, dj_neg} : Finset _) := hj_pair ▸ Finset.mem_insert_self j₁ {j₂}
    have h2 : j₂ ∈ ({dj_pos, dj_neg} : Finset _) := hj_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    exact ⟨by rcases h1 with rfl | rfl <;> assumption, by rcases h2 with rfl | rfl <;> assumption⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hi1_le0 : G.dartAngle i₁ ≤ 0 := by
    have hle := Complex.arg_le_pi (vecToComplex (G.dartVel i₂))
    change G.dartAngle i₂ ≤ Real.pi at hle; linarith
  have hj1_le0 : G.dartAngle j₁ ≤ 0 := by
    have hle := Complex.arg_le_pi (vecToComplex (G.dartVel j₂))
    change G.dartAngle j₂ ≤ Real.pi at hle; linarith
  have hi1_gt : -Real.pi < G.dartAngle i₁ := Complex.neg_pi_lt_arg _
  have hj1_gt : -Real.pi < G.dartAngle j₁ := Complex.neg_pi_lt_arg _
  have hang_ne : G.dartAngle i₁ ≠ G.dartAngle j₁ := fun heq => by
    have := G.dartAngle_inj_on_fiber (hi_v.1.trans hj_v.1.symm) heq
    exact hij (hi_seg.1.symm.trans ((congrArg (fun x => x.1.1) this).trans hj_seg.1))
  have hmem_4 : ∀ d : γ.Edge × Bool, d ∈ G.fiberList vc ↔ d = i₁ ∨ d = i₂ ∨ d = j₁ ∨ d = j₂ := by
    intro d; rw [G.mem_fiberList_iff, hmem_iff d]
    have h1 := Finset.ext_iff.mp hi_pair d
    have h2 := Finset.ext_iff.mp hj_pair d
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    constructor
    · rintro (h | h | h | h)
      · rcases h1.mpr (Or.inl h) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases h1.mpr (Or.inr h) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases h2.mpr (Or.inl h) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases h2.mpr (Or.inr h) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    · rintro (h | h | h | h)
      · rcases h1.mp (Or.inl h) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases h1.mp (Or.inr h) with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases h2.mp (Or.inl h) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases h2.mp (Or.inr h) with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
  -- Identify `G.fiberList vc` as `[i₁, j₁, i₂, j₂]` or `[j₁, i₁, j₂, i₂]`!
  have hσ_alt : G.σ i₁ = j₂ ∧ G.σ j₁ = i₁ ∧ G.σ i₂ = j₁ ∧ G.σ j₂ = i₂ ∨
      G.σ j₁ = i₂ ∧ G.σ i₁ = j₁ ∧ G.σ j₂ = i₁ ∧ G.σ i₂ = j₂ := by
    rcases lt_or_gt_of_ne hang_ne with hlt | hgt
    · left
      have hlist : G.fiberList vc = [i₁, j₁, i₂, j₂] := by
        refine list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt vc) ?_ ?_
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          exact ⟨⟨hlt, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
            ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
        · intro d; rw [hmem_4 d]; simp [or_comm, or_left_comm]
      have hnd : ([i₁, j₁, i₂, j₂] : List (γ.Edge × Bool)).Nodup := hlist ▸ G.fiberList_nodup vc
      have hσ_at : ∀ d, G.dartVertex d = vc → G.σ d = cycleOfListInv [i₁, j₁, i₂, j₂] d := by
        intro d hd; change cycleOfListInv (G.fiberList (G.dartVertex d)) d = _; rw [hd, hlist]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσ_at i₁ hi_v.1]; simpa using cycleOfListInv_getElem hnd 0 (by simp)
      · rw [hσ_at j₁ hj_v.1]; simpa using cycleOfListInv_getElem hnd 1 (by simp)
      · rw [hσ_at i₂ hi_v.2]; simpa using cycleOfListInv_getElem hnd 2 (by simp)
      · rw [hσ_at j₂ hj_v.2]; simpa using cycleOfListInv_getElem hnd 3 (by simp)
    · right
      have hlist : G.fiberList vc = [j₁, i₁, j₂, i₂] := by
        refine list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt vc) ?_ ?_
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq]
          exact ⟨⟨hgt, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith,
            ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
        · intro d; rw [hmem_4 d]; simp [or_comm, or_left_comm]
      have hnd : ([j₁, i₁, j₂, i₂] : List (γ.Edge × Bool)).Nodup := hlist ▸ G.fiberList_nodup vc
      have hσ_at : ∀ d, G.dartVertex d = vc → G.σ d = cycleOfListInv [j₁, i₁, j₂, i₂] d := by
        intro d hd; change cycleOfListInv (G.fiberList (G.dartVertex d)) d = _; rw [hd, hlist]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσ_at j₁ hj_v.1]; simpa using cycleOfListInv_getElem hnd 0 (by simp)
      · rw [hσ_at i₁ hi_v.1]; simpa using cycleOfListInv_getElem hnd 1 (by simp)
      · rw [hσ_at j₂ hj_v.2]; simpa using cycleOfListInv_getElem hnd 2 (by simp)
      · rw [hσ_at i₂ hi_v.2]; simpa using cycleOfListInv_getElem hnd 3 (by simp)
  refine ⟨hlen4, fun d hd => ?_⟩
  have hd_mem := (hmem_4 d).mp ((G.mem_fiberList_iff vc d).mpr hd)
  rcases hσ_alt with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    rcases hd_mem with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact Or.inl hi_seg.1 | exact Or.inl hi_seg.2
    | exact Or.inr hj_seg.1 | exact Or.inr hj_seg.2
    | (intro _; first | rw [h1]; exact hj_seg.2 | rw [h3]; exact hj_seg.1 | rw [h2]; exact hj_seg.1 | rw [h4]; exact hj_seg.2 | rw [h2]; exact hi_seg.1 | rw [h4]; exact hi_seg.2 | rw [h1]; exact hi_seg.2 | rw [h3]; exact hi_seg.1)
    | (intro hc; exfalso; first | exact hij (hi_seg.1.symm.trans hc) | exact hij (hi_seg.2.symm.trans hc) | exact hij (hc.symm.trans hj_seg.1) | exact hij (hc.symm.trans hj_seg.2))

end GenericPolygonalLoop

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
