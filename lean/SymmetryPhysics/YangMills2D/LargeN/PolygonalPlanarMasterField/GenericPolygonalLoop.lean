/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWinding

/-!
# Generic Transversely Self-Intersecting Closed Polygonal Curves in `ℝ²`

Defines `GenericPolygonalLoop`, a closed polygonal curve in `ℝ²` given by a finite cyclic sequence
of `m ≥ 3` vertices `P₀, …, P_{m-1} ∈ ℝ²` under explicit general-position hypotheses:
- finitely many nondegenerate straight segments `e_k = [P_k, P_{k+1}]` (`P_{k+1} ≠ P_k`),
- no adjacent collinear fold-back (`P_{k-1}, P_k, P_{k+1}` do not reverse along the same ray;
  arbitrary non-`π` corners at original vertices are allowed),
- no vertex lying on any non-incident segment,
- every intersection between two non-adjacent segments is transverse (`cross2 ≠ 0`),
- no triple crossing points (no three distinct segments meet at a single point).

From these hypotheses we **prove** (not assume):
- vertex injectivity (`vertex_injective`),
- disjointness of open adjacent segments (`openSeg_disjoint_next`),
- uniqueness and strict interiority of every pairwise crossing via Cramer's rule
  (`crossingParam`, `crossingParam_mem_Ioo`, `crossing_unique`),
- finiteness of crossings on every segment and globally (`crossingSet`, `crossingPointsFinset`),
- pairwise distinctness of crossing parameters along each segment (`crossingParam_inj_on_seg`).

**Comparison with `ImmersedPiecewiseC1Loop`:** a curve with a corner at a self-crossing is not of
type `ImmersedPiecewiseC1Loop`. Because `GenericPolygonalLoop` forbids vertices on non-incident
segments, every self-crossing occurs strictly in the interior of two segments (never at a corner),
while non-crossing vertices may have arbitrary corners. General curved non-polygonal `C¹` or
arbitrary finite-length rectifiable curves require a further approximation limit and remain open.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators

noncomputable section

open Classical

/-- Cyclic successor index in `Fin m` (`m ≥ 1`). -/
def finNext {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩

/-- Cyclic predecessor index in `Fin m` (`m ≥ 1`). -/
def finPrev {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩

lemma finNext_finPrev {m : ℕ} (hm : 0 < m) (k : Fin m) :
    finNext hm (finPrev hm k) = k := by
  apply Fin.ext; dsimp only [finNext, finPrev]
  by_cases hk : k.1 = 0
  · simp [hk, Nat.mod_eq_of_lt (show m - 1 < m by omega), Nat.sub_add_cancel hm]
  · rw [show k.1 + m - 1 = (k.1 - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : k.1 - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ k.1),
      Nat.mod_eq_of_lt k.2]

lemma finPrev_finNext {m : ℕ} (hm : 0 < m) (k : Fin m) :
    finPrev hm (finNext hm k) = k := by
  apply Fin.ext; dsimp only [finNext, finPrev]
  by_cases hk : k.1 + 1 = m
  · simp [hk, Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m),
      show k.1 + 1 + m - 1 = k.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

lemma finNext_ne_self {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    finNext (by omega) k ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [finNext] at hv
  by_cases hk : k.1 + 1 = m
  · rw [hk, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m)] at hv; omega

/-- A generic transversely self-intersecting closed polygonal curve in `ℝ²` with `m ≥ 3`
vertices. -/
structure GenericPolygonalLoop where
  numVertices : ℕ
  numVertices_ge : 3 ≤ numVertices
  vertex : Fin numVertices → ℝ × ℝ
  seg_nondegenerate : ∀ k : Fin numVertices,
    vertex (finNext (by omega) k) ≠ vertex k
  /-- Adjacent segments at `P_k` do not fold back along the same ray (so open adjacent segments
  are disjoint and outgoing tangent directions at `P_k` are distinct). -/
  no_foldback : ∀ k : Fin numVertices,
    let u := sub2 (vertex (finNext (by omega) k)) (vertex k)
    let v := sub2 (vertex (finPrev (by omega) k)) (vertex k)
    cross2 u v = 0 → dot2 u v < 0
  /-- No vertex lies on any non-incident closed segment. -/
  vertex_not_on_other_seg : ∀ (v k : Fin numVertices),
    v ≠ k → v ≠ finNext (by omega) k →
    vertex v ∉ closedSeg (vertex k) (vertex (finNext (by omega) k))
  /-- Any two non-adjacent segments that intersect meet transversely (`cross2 ≠ 0`). -/
  transverse_intersections : ∀ (i j : Fin numVertices),
    i ≠ j → j ≠ finNext (by omega) i → i ≠ finNext (by omega) j →
    (∃ p, p ∈ closedSeg (vertex i) (vertex (finNext (by omega) i)) ∧
          p ∈ closedSeg (vertex j) (vertex (finNext (by omega) j))) →
    cross2 (sub2 (vertex (finNext (by omega) i)) (vertex i))
           (sub2 (vertex (finNext (by omega) j)) (vertex j)) ≠ 0
  /-- Simple pairwise crossings: no three distinct segments share an interior point. -/
  simple_crossings : ∀ (i j k : Fin numVertices),
    i ≠ j → j ≠ k → i ≠ k →
    ∀ p : ℝ × ℝ,
      p ∈ openSeg (vertex i) (vertex (finNext (by omega) i)) →
      p ∈ openSeg (vertex j) (vertex (finNext (by omega) j)) →
      p ∈ openSeg (vertex k) (vertex (finNext (by omega) k)) → False

namespace GenericPolygonalLoop

variable (γ : GenericPolygonalLoop)

lemma numVertices_pos : 0 < γ.numVertices := by have := γ.numVertices_ge; omega

/-- Cyclic next vertex index. -/
def nextIdx (k : Fin γ.numVertices) : Fin γ.numVertices := finNext γ.numVertices_pos k

/-- Cyclic previous vertex index. -/
def prevIdx (k : Fin γ.numVertices) : Fin γ.numVertices := finPrev γ.numVertices_pos k

/-- Closed segment `e_k = [P_k, P_{k+1}]`. -/
def segClosed (k : Fin γ.numVertices) : Set (ℝ × ℝ) :=
  closedSeg (γ.vertex k) (γ.vertex (γ.nextIdx k))

/-- Open segment `e_k° = (P_k, P_{k+1})`. -/
def segOpen (k : Fin γ.numVertices) : Set (ℝ × ℝ) :=
  openSeg (γ.vertex k) (γ.vertex (γ.nextIdx k))

/-- Direction vector `P_{k+1} - P_k` of segment `k`. -/
def segVec (k : Fin γ.numVertices) : ℝ × ℝ :=
  sub2 (γ.vertex (γ.nextIdx k)) (γ.vertex k)

/-- Point-set image `im(γ) = ⋃_k [P_k, P_{k+1}] ⊆ ℝ²` of the closed polygonal loop. -/
def loopImage : Set (ℝ × ℝ) :=
  ⋃ k : Fin γ.numVertices, γ.segClosed k

lemma segVec_ne_zero (k : Fin γ.numVertices) : γ.segVec k ≠ (0, 0) := by
  intro h
  apply γ.seg_nondegenerate k
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  unfold segVec sub2 nextIdx at h1 h2
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- **Proved consequence:** all vertices `P_k` of a `GenericPolygonalLoop` are pairwise distinct. -/
theorem vertex_injective : Function.Injective γ.vertex := by
  intro u v huv
  by_contra hne
  by_cases h1 : v = γ.nextIdx u
  · rw [h1] at huv; exact γ.seg_nondegenerate u huv.symm
  · by_cases h2 : u = γ.nextIdx v
    · rw [h2] at huv; exact γ.seg_nondegenerate v huv
    · exact γ.vertex_not_on_other_seg u v hne h2 (huv ▸ left_mem_closedSeg _ _)

/-- **Proved consequence:** adjacent open segments `e_k°` and `e_{k+1}°` are disjoint. -/
theorem openSeg_disjoint_next (k : Fin γ.numVertices) :
    Disjoint (γ.segOpen k) (γ.segOpen (γ.nextIdx k)) := by
  rw [Set.disjoint_left]
  rintro p ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩
  let v := γ.nextIdx k
  have hv_prev : γ.prevIdx v = k := finPrev_finNext γ.numVertices_pos k
  let d_next := sub2 (γ.vertex (γ.nextIdx v)) (γ.vertex v)
  let d_prev := sub2 (γ.vertex k) (γ.vertex v)
  have hp1 : sub2 p (γ.vertex v) = smul2 (1 - t₁) d_prev := by
    rw [← h1]; ext <;> (dsimp only [sub2, segPos, smul2, d_prev, v]; ring)
  have hp2 : sub2 p (γ.vertex v) = smul2 t₂ d_next := by
    rw [← h2]; ext <;> (dsimp only [sub2, segPos, smul2, d_next, v]; ring)
  have hcr : cross2 d_next d_prev = 0 := by
    have hmul : t₂ * (1 - t₁) * cross2 d_next d_prev =
        cross2 (smul2 t₂ d_next) (smul2 (1 - t₁) d_prev) := by unfold cross2 smul2; ring
    rw [← hp2, ← hp1] at hmul
    have hself : cross2 (sub2 p (γ.vertex v)) (sub2 p (γ.vertex v)) = 0 := by unfold cross2; ring
    rw [hself] at hmul
    have hpos : 0 < t₂ * (1 - t₁) := mul_pos ht₂.1 (by linarith [ht₁.2])
    nlinarith
  have hdot_neg : dot2 d_next d_prev < 0 := by
    have hfb := γ.no_foldback v
    have hprev_eq : finPrev (by have := γ.numVertices_ge; omega) v = k := hv_prev
    have hnext_eq : finNext (by have := γ.numVertices_ge; omega) v = γ.nextIdx v := rfl
    rw [hprev_eq, hnext_eq] at hfb
    exact hfb hcr
  have hdot_pos : 0 < t₂ * (1 - t₁) * dot2 d_next d_prev := by
    have hmul : t₂ * (1 - t₁) * dot2 d_next d_prev =
        dot2 (smul2 t₂ d_next) (smul2 (1 - t₁) d_prev) := by unfold dot2 smul2; ring
    rw [hmul, ← hp2, ← hp1]
    unfold dot2
    have hne0 : sub2 p (γ.vertex v) ≠ (0, 0) := by
      rw [hp2]; intro h0
      have h1' := congrArg Prod.fst h0; have h2' := congrArg Prod.snd h0
      unfold smul2 at h1' h2'
      apply γ.segVec_ne_zero v
      exact Prod.ext ((mul_eq_zero.mp h1').resolve_left ht₂.1.ne')
        ((mul_eq_zero.mp h2').resolve_left ht₂.1.ne')
    have hsq : 0 ≤ (sub2 p (γ.vertex v)).1 ^ 2 + (sub2 p (γ.vertex v)).2 ^ 2 := by positivity
    rcases eq_or_lt_of_le hsq with h0 | hpos
    · exfalso; apply hne0
      exact Prod.ext (by nlinarith [sq_nonneg (sub2 p (γ.vertex v)).1, sq_nonneg (sub2 p (γ.vertex v)).2])
        (by nlinarith [sq_nonneg (sub2 p (γ.vertex v)).1, sq_nonneg (sub2 p (γ.vertex v)).2])
    · nlinarith
  have hpos_coeff : 0 < t₂ * (1 - t₁) := mul_pos ht₂.1 (by linarith [ht₁.2])
  nlinarith

/-- Non-adjacency predicate on segment indices. -/
def NonAdjacent (i j : Fin γ.numVertices) : Prop :=
  i ≠ j ∧ j ≠ γ.nextIdx i ∧ i ≠ γ.nextIdx j

lemma nonAdjacent_symm {i j : Fin γ.numVertices} (h : γ.NonAdjacent i j) : γ.NonAdjacent j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Crossing predicate: segments `i` and `j` are non-adjacent and intersect. -/
def Crosses (i j : Fin γ.numVertices) : Prop :=
  γ.NonAdjacent i j ∧ ∃ p, p ∈ γ.segClosed i ∧ p ∈ γ.segClosed j

lemma crosses_symm {i j : Fin γ.numVertices} (h : γ.Crosses i j) : γ.Crosses j i :=
  ⟨γ.nonAdjacent_symm h.1, let ⟨p, h1, h2⟩ := h.2; ⟨p, h2, h1⟩⟩

/-- Explicit Cramer's-rule crossing parameter `t ∈ ℝ` along segment `i` where segment `j` meets it. -/
def crossingParam (i j : Fin γ.numVertices) : ℝ :=
  cross2 (sub2 (γ.vertex j) (γ.vertex i)) (γ.segVec j) / cross2 (γ.segVec i) (γ.segVec j)

/-- Explicit crossing point along segment `i`. -/
def crossingPoint (i j : Fin γ.numVertices) : ℝ × ℝ :=
  segPos (γ.vertex i) (γ.vertex (γ.nextIdx i)) (γ.crossingParam i j)

/-- **Uniqueness and strict interiority of every pairwise crossing:**
if segments `i` and `j` cross, then `crossingParam i j ∈ (0, 1)`, `crossingPoint i j = crossingPoint j i`,
and EVERY intersection point `p ∈ segClosed i ∩ segClosed j` equals `crossingPoint i j`. -/
theorem crossing_spec {i j : Fin γ.numVertices} (h : γ.Crosses i j) :
    0 < γ.crossingParam i j ∧ γ.crossingParam i j < 1 ∧
    γ.crossingPoint i j = γ.crossingPoint j i ∧
    γ.crossingPoint i j ∈ γ.segOpen i ∧
    γ.crossingPoint i j ∈ γ.segOpen j ∧
    ∀ p, p ∈ γ.segClosed i → p ∈ γ.segClosed j → p = γ.crossingPoint i j := by
  have hcr_ne : cross2 (γ.segVec i) (γ.segVec j) ≠ 0 :=
    γ.transverse_intersections i j h.1.1 h.1.2.1 h.1.2.2 h.2
  -- Show any intersection point `(s, t)` solves Cramer's rule uniquely and lies in `(0, 1)`.
  have hsolve : ∀ p, p ∈ γ.segClosed i → p ∈ γ.segClosed j →
      ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
        s = γ.crossingParam i j ∧ t = γ.crossingParam j i ∧
        segPos (γ.vertex i) (γ.vertex (γ.nextIdx i)) s = p ∧
        segPos (γ.vertex j) (γ.vertex (γ.nextIdx j)) t = p := by
    intro p ⟨s, hs, hsp⟩ ⟨t, ht, htp⟩
    have hs0 : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exfalso; rw [segPos_zero] at hsp
        exact γ.vertex_not_on_other_seg i j h.1.1 h.1.2.2 (hsp ▸ ⟨t, ht, htp⟩)
      · exact h0
    have hs1 : s < 1 := by
      rcases eq_or_lt_of_le hs.2 with rfl | h1
      · exfalso; rw [segPos_one] at hsp
        have hne1 : γ.nextIdx i ≠ j := h.1.2.1.symm
        have hne2 : γ.nextIdx i ≠ γ.nextIdx j := fun heq =>
          h.1.1 (by have := congrArg γ.prevIdx heq; simpa [nextIdx, prevIdx, finPrev_finNext] using this)
        exact γ.vertex_not_on_other_seg (γ.nextIdx i) j hne1 hne2 (hsp ▸ ⟨t, ht, htp⟩)
      · exact h1
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exfalso; rw [segPos_zero] at htp
        exact γ.vertex_not_on_other_seg j i h.1.1.symm h.1.2.1 (htp ▸ ⟨s, hs, hsp⟩)
      · exact h0
    have ht1 : t < 1 := by
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exfalso; rw [segPos_one] at htp
        have hne1 : γ.nextIdx j ≠ i := h.1.2.2.symm
        have hne2 : γ.nextIdx j ≠ γ.nextIdx i := fun heq =>
          h.1.1.symm (by have := congrArg γ.prevIdx heq; simpa [nextIdx, prevIdx, finPrev_finNext] using this)
        exact γ.vertex_not_on_other_seg (γ.nextIdx j) i hne1 hne2 (htp ▸ ⟨s, hs, hsp⟩)
      · exact h1
    -- Linear equation: `vertex i + s • segVec i = vertex j + t • segVec j`
    have heq1 : (γ.vertex i).1 + s * (γ.segVec i).1 = (γ.vertex j).1 + t * (γ.segVec j).1 := by
      have h1 := congrArg Prod.fst (hsp.trans htp.symm)
      unfold segPos at h1; unfold segVec sub2; dsimp only; linarith
    have heq2 : (γ.vertex i).2 + s * (γ.segVec i).2 = (γ.vertex j).2 + t * (γ.segVec j).2 := by
      have h2 := congrArg Prod.snd (hsp.trans htp.symm)
      unfold segPos at h2; unfold segVec sub2; dsimp only; linarith
    have hs_eq : s = γ.crossingParam i j := by
      unfold crossingParam; rw [eq_div_iff hcr_ne]
      unfold cross2 sub2; dsimp only
      have h1 := congrArg (· * (γ.segVec j).2) heq1
      have h2 := congrArg (· * (γ.segVec j).1) heq2
      linarith
    have hcr_ji : cross2 (γ.segVec j) (γ.segVec i) ≠ 0 := by
      intro h0; apply hcr_ne
      have : cross2 (γ.segVec i) (γ.segVec j) = -cross2 (γ.segVec j) (γ.segVec i) := by unfold cross2; ring
      linarith
    have ht_eq : t = γ.crossingParam j i := by
      unfold crossingParam; rw [eq_div_iff hcr_ji]
      unfold cross2 sub2; dsimp only
      have h1 := congrArg (· * (γ.segVec i).2) heq1
      have h2 := congrArg (· * (γ.segVec i).1) heq2
      linarith
    exact ⟨s, t, hs0, hs1, ht0, ht1, hs_eq, ht_eq, hsp, htp⟩
  obtain ⟨p₀, hp₀i, hp₀j⟩ := h.2
  obtain ⟨s₀, t₀, hs0, hs1, ht0, ht1, hs_eq, ht_eq, hsp0, htp0⟩ := hsolve p₀ hp₀i hp₀j
  refine ⟨hs_eq ▸ hs0, hs_eq ▸ hs1, ?_, ?_, ?_, ?_⟩
  · unfold crossingPoint; rw [← hs_eq, ← ht_eq, hsp0, htp0]
  · exact ⟨γ.crossingParam i j, ⟨hs_eq ▸ hs0, hs_eq ▸ hs1⟩, rfl⟩
  · refine ⟨γ.crossingParam j i, ⟨ht_eq ▸ ht0, ht_eq ▸ ht1⟩, ?_⟩
    unfold crossingPoint; rw [← hs_eq, ← ht_eq, hsp0, htp0]
  · intro p hpi hpj
    obtain ⟨s, _, _, _, _, _, hs_eq', _, hsp, _⟩ := hsolve p hpi hpj
    unfold crossingPoint; rw [← hs_eq', hsp]

/-- **Proved consequence (finiteness & distinctness of crossings along each segment):**
distinct segments `j₁ ≠ j₂` crossing segment `i` meet `i` at strictly distinct parameters. -/
theorem crossingParam_inj_on_seg (i : Fin γ.numVertices) {j₁ j₂ : Fin γ.numVertices}
    (h₁ : γ.Crosses i j₁) (h₂ : γ.Crosses i j₂)
    (heq : γ.crossingParam i j₁ = γ.crossingParam i j₂) : j₁ = j₂ := by
  by_contra hne
  have hp_eq : γ.crossingPoint i j₁ = γ.crossingPoint i j₂ := by unfold crossingPoint; rw [heq]
  have h1 := (γ.crossing_spec h₁).2.2.2
  have h2 := (γ.crossing_spec h₂).2.2.2
  exact γ.simple_crossings i j₁ j₂ h₁.1.1 hne h₂.1.1 (γ.crossingPoint i j₁)
    h1.1 h1.2.1 (hp_eq ▸ h2.2.1)

/-- Finite set of all segments crossing segment `i`. -/
def crossingSegs (i : Fin γ.numVertices) : Finset (Fin γ.numVertices) :=
  Finset.univ.filter (γ.Crosses i)

/-- Finite set of all crossing points of `γ` (proved finite directly from `Fin γ.numVertices`). -/
def crossingPointsFinset : Finset (ℝ × ℝ) :=
  (Finset.univ : Finset (Fin γ.numVertices)).biUnion fun i =>
    (γ.crossingSegs i).image (γ.crossingPoint i)

/-- Finite set of all vertices of the subdivided PSLG: original vertices `∪` crossing points. -/
def allVerticesFinset : Finset (ℝ × ℝ) :=
  (Finset.univ.image γ.vertex) ∪ γ.crossingPointsFinset

end GenericPolygonalLoop

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
