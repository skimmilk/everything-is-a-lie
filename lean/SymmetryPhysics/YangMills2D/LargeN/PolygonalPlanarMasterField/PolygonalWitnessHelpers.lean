/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalPSLGDegrees
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalTrefoilEval

/-!
# Algebraic Rotation, Face-Cycle, and Subdivision Helpers for Concrete Polygonal Witnesses

Provides trigonometry-free computation helpers for concrete instances of `GenericPolygonalLoop`:

1. **Rotation-System Computation (`σ_of_two_darts`, `σ_of_four_cross_pos`):**
   computes `G.σ` at every degree-2 original vertex without any angle computation, and at every
   degree-4 crossing vertex from a single cross-product sign check `0 < cross2 u v`.
2. **Explicit Face-Cycle Characterization (`permOrbitList_of_cycle`, `faceShoelaceArea_of_cycle`):**
   turns a finite closed `φ`-cycle `L` with `L.Nodup` directly into `permOrbitList φ d`,
   `(permOrbitList φ d).tail`, orbit membership, and the exact shoelace area.
3. **Automatic Bounded / Outer Face Classification (`face_ne_outerFace_of_area_pos`,
   `face_eq_outerFace_of_area_le_zero`):**
   identifies bounded faces by positive shoelace area and `outerFace` by non-positive area.
4. **Crossing-List Helpers (`crossingParamsList_eq_nil`, `_eq_singleton`, `_eq_pair`):**
   identifies `γ.crossingParamsList i`, `γ.numSub i`, and `γ.knotList i` for segments with
   `0`, `1`, or `2` crossings.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

/-! ### 1. Rotation-System Computation at Degree-2 and Degree-4 Vertices -/

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

/-- At any degree-2 vertex `v` with exact incident darts `d₁ ≠ d₂`, `G.σ` swaps `d₁` and `d₂`. -/
lemma σ_of_two_darts {v : V} {d₁ d₂ : E × Bool} (hne : d₁ ≠ d₂)
    (hmem : ∀ d : E × Bool, G.dartVertex d = v ↔ d = d₁ ∨ d = d₂) :
    G.σ d₁ = d₂ ∧ G.σ d₂ = d₁ := by
  have hv₁ : G.dartVertex d₁ = v := (hmem d₁).mpr (Or.inl rfl)
  have hv₂ : G.dartVertex d₂ = v := (hmem d₂).mpr (Or.inr rfl)
  have hang_ne : G.dartAngle d₁ ≠ G.dartAngle d₂ := fun heq =>
    hne (G.dartAngle_inj_on_fiber (hv₁.trans hv₂.symm) heq)
  rcases lt_or_gt_of_ne hang_ne with hlt | hgt
  · have hlist : G.fiberList v = [d₁, d₂] :=
      list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt v)
        (by simp [hlt]) (fun d => by rw [G.mem_fiberList_iff, hmem]; simp)
    have hnd : ([d₁, d₂] : List (E × Bool)).Nodup := hlist ▸ G.fiberList_nodup v
    have hσ₁ : G.σ d₁ = cycleOfListInv [d₁, d₂] d₁ := by
      change cycleOfListInv (G.fiberList (G.dartVertex d₁)) d₁ = _; rw [hv₁, hlist]
    have hσ₂ : G.σ d₂ = cycleOfListInv [d₁, d₂] d₂ := by
      change cycleOfListInv (G.fiberList (G.dartVertex d₂)) d₂ = _; rw [hv₂, hlist]
    exact ⟨by rw [hσ₁]; simpa using cycleOfListInv_getElem hnd 0 (by simp),
           by rw [hσ₂]; simpa using cycleOfListInv_getElem hnd 1 (by simp)⟩
  · have hlist : G.fiberList v = [d₂, d₁] :=
      list_eq_of_pairwise_lt (f := G.dartAngle) (G.fiberList_pairwise_lt v)
        (by simp [hgt]) (fun d => by rw [G.mem_fiberList_iff, hmem]; simp [or_comm])
    have hnd : ([d₂, d₁] : List (E × Bool)).Nodup := hlist ▸ G.fiberList_nodup v
    have hσ₁ : G.σ d₁ = cycleOfListInv [d₂, d₁] d₁ := by
      change cycleOfListInv (G.fiberList (G.dartVertex d₁)) d₁ = _; rw [hv₁, hlist]
    have hσ₂ : G.σ d₂ = cycleOfListInv [d₂, d₁] d₂ := by
      change cycleOfListInv (G.fiberList (G.dartVertex d₂)) d₂ = _; rw [hv₂, hlist]
    exact ⟨by rw [hσ₁]; simpa using cycleOfListInv_getElem hnd 1 (by simp),
           by rw [hσ₂]; simpa using cycleOfListInv_getElem hnd 0 (by simp)⟩

/-- Helper: `0 < cross2 u v` implies `0 < Real.sin (tangentAngle v - tangentAngle u)`. -/
private lemma sin_tangentAngle_sub_pos {u v : ℝ × ℝ} (h : 0 < cross2 u v) :
    0 < Real.sin (tangentAngle v - tangentAngle u) := by
  have hu_ne : vecToComplex u ≠ 0 := fun h0 => by
    have h1 : u.1 = 0 := by simpa [vecToComplex] using congrArg Complex.re h0
    have h2 : u.2 = 0 := by simpa [vecToComplex] using congrArg Complex.im h0
    unfold cross2 at h; rw [h1, h2] at h; norm_num at h
  have hv_ne : vecToComplex v ≠ 0 := fun h0 => by
    have h1 : v.1 = 0 := by simpa [vecToComplex] using congrArg Complex.re h0
    have h2 : v.2 = 0 := by simpa [vecToComplex] using congrArg Complex.im h0
    unfold cross2 at h; rw [h1, h2] at h; norm_num at h
  have hnu : 0 < ‖vecToComplex u‖ := norm_pos_iff.mpr hu_ne
  have hnv : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr hv_ne
  unfold tangentAngle
  rw [Real.sin_sub, Complex.sin_arg, Complex.cos_arg hu_ne, Complex.cos_arg hv_ne, Complex.sin_arg]
  have hre_u : (vecToComplex u).re = u.1 := rfl
  have him_u : (vecToComplex u).im = u.2 := rfl
  have hre_v : (vecToComplex v).re = v.1 := rfl
  have him_v : (vecToComplex v).im = v.2 := rfl
  rw [hre_u, him_u, hre_v, him_v]
  have hdiv : v.2 / ‖vecToComplex v‖ * (u.1 / ‖vecToComplex u‖) -
      v.1 / ‖vecToComplex v‖ * (u.2 / ‖vecToComplex u‖) =
      cross2 u v / (‖vecToComplex u‖ * ‖vecToComplex v‖) := by
    unfold cross2; field_simp [hnu.ne', hnv.ne']
  rw [hdiv]
  exact div_pos h (mul_pos hnu hnv)

/-- Helper: `0 < Real.sin (θ₂ - θ₁)` with `θ₁, θ₂ ∈ (-π, π]` implies either
`θ₁ < θ₂ < θ₁ + π` or `θ₂ < θ₁ - π`. -/
private lemma angle_order_of_sin_sub_pos {θ₁ θ₂ : ℝ}
    (h1 : -Real.pi < θ₁ ∧ θ₁ ≤ Real.pi) (h2 : -Real.pi < θ₂ ∧ θ₂ ≤ Real.pi)
    (hsin : 0 < Real.sin (θ₂ - θ₁)) :
    (θ₁ < θ₂ ∧ θ₂ < θ₁ + Real.pi) ∨ θ₂ < θ₁ - Real.pi := by
  by_cases hle : θ₂ ≤ θ₁
  · right
    by_contra hnot; push Not at hnot
    have hnonpos : Real.sin (θ₂ - θ₁) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    linarith
  · left; push Not at hle
    refine ⟨hle, ?_⟩
    by_contra hnot; push Not at hnot
    have hnonneg : 0 ≤ Real.sin ((θ₂ - θ₁) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hneg : Real.sin ((θ₂ - θ₁) - Real.pi) = -Real.sin (θ₂ - θ₁) := by
      rw [Real.sin_sub_pi]
    linarith

/-- At any degree-4 crossing vertex `v` with opposite pairs `(d₁, d₃)` along `±u` and `(d₂, d₄)`
along `±v'` satisfying `0 < cross2 u v'`, the clockwise rotation `G.σ` maps
`d₂ ↦ d₁ ↦ d₄ ↦ d₃ ↦ d₂`. -/
lemma σ_of_four_cross_pos {v : V} {d₁ d₂ d₃ d₄ : E × Bool} {u w : ℝ × ℝ}
    (hcross : 0 < cross2 u w)
    (hmem : ∀ d : E × Bool, G.dartVertex d = v ↔ d = d₁ ∨ d = d₂ ∨ d = d₃ ∨ d = d₄)
    (hv1 : ∃ c > 0, G.dartVel d₁ = smul2 c u)
    (hv2 : ∃ c > 0, G.dartVel d₂ = smul2 c w)
    (hv3 : ∃ c > 0, G.dartVel d₃ = smul2 c (-u.1, -u.2))
    (hv4 : ∃ c > 0, G.dartVel d₄ = smul2 c (-w.1, -w.2)) :
    G.σ d₂ = d₁ ∧ G.σ d₃ = d₂ ∧ G.σ d₄ = d₃ ∧ G.σ d₁ = d₄ := by
  have hdv : G.dartVertex d₁ = v ∧ G.dartVertex d₂ = v ∧ G.dartVertex d₃ = v ∧ G.dartVertex d₄ = v :=
    ⟨(hmem d₁).mpr (Or.inl rfl), (hmem d₂).mpr (Or.inr (Or.inl rfl)),
     (hmem d₃).mpr (Or.inr (Or.inr (Or.inl rfl))), (hmem d₄).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  rcases hv1 with ⟨c₁, hc₁, hvel1⟩
  rcases hv2 with ⟨c₂, hc₂, hvel2⟩
  rcases hv3 with ⟨c₃, hc₃, hvel3⟩
  rcases hv4 with ⟨c₄, hc₄, hvel4⟩
  have hθ1 : G.dartAngle d₁ = tangentAngle u := by
    change tangentAngle (G.dartVel d₁) = _; rw [hvel1]; exact tangentAngle_scale_pos hc₁ u
  have hθ2 : G.dartAngle d₂ = tangentAngle w := by
    change tangentAngle (G.dartVel d₂) = _; rw [hvel2]; exact tangentAngle_scale_pos hc₂ w
  have hθ3 : G.dartAngle d₃ = tangentAngle (-u.1, -u.2) := by
    change tangentAngle (G.dartVel d₃) = _; rw [hvel3]; exact tangentAngle_scale_pos hc₃ _
  have hθ4 : G.dartAngle d₄ = tangentAngle (-w.1, -w.2) := by
    change tangentAngle (G.dartVel d₄) = _; rw [hvel4]; exact tangentAngle_scale_pos hc₄ _
  have hu_ne : u ≠ (0, 0) := fun h0 => by rw [h0] at hcross; unfold cross2 at hcross; norm_num at hcross
  have hw_ne : w ≠ (0, 0) := fun h0 => by rw [h0] at hcross; unfold cross2 at hcross; norm_num at hcross
  have hneg_eq : ∀ v₀ : ℝ × ℝ, v₀ ≠ (0, 0) →
      tangentAngle (-v₀.1, -v₀.2) = tangentAngle v₀ + Real.pi ∨
      tangentAngle (-v₀.1, -v₀.2) = tangentAngle v₀ - Real.pi := by
    intro v₀ hv₀
    have hv_c : vecToComplex v₀ ≠ 0 := fun h =>
      hv₀ (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    have hv'_c : vecToComplex (-v₀.1, -v₀.2) = -vecToComplex v₀ := by
      apply Complex.ext <;> simp [vecToComplex]
    change Complex.arg (vecToComplex (-v₀.1, -v₀.2)) = _ ∨
      Complex.arg (vecToComplex (-v₀.1, -v₀.2)) = _
    rw [hv'_c]
    by_cases h : (vecToComplex v₀).im < 0 ∨ ((vecToComplex v₀).im = 0 ∧ 0 < (vecToComplex v₀).re)
    · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_iff.mpr h)
    · right
      change Complex.arg (-vecToComplex v₀) = Complex.arg (vecToComplex v₀) - Real.pi
      rw [Complex.arg_neg_eq_arg_sub_pi_iff]
      push Not at h
      rcases lt_or_eq_of_le h.1 with hpos | him0
      · exact Or.inl hpos
      · right; refine ⟨him0.symm, lt_of_le_of_ne (h.2 him0.symm) ?_⟩
        intro hre0; exact hv_c (Complex.ext hre0 him0.symm)
  have hneg_u := hneg_eq u hu_ne
  have hneg_w := hneg_eq w hw_ne
  have h1_bnd : -Real.pi < G.dartAngle d₁ ∧ G.dartAngle d₁ ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h2_bnd : -Real.pi < G.dartAngle d₂ ∧ G.dartAngle d₂ ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h3_bnd : -Real.pi < G.dartAngle d₃ ∧ G.dartAngle d₃ ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h4_bnd : -Real.pi < G.dartAngle d₄ ∧ G.dartAngle d₄ ≤ Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hord := angle_order_of_sin_sub_pos h1_bnd h2_bnd
    (by rw [hθ1, hθ2]; exact sin_tangentAngle_sub_pos hcross)
  have h3_eq : G.dartAngle d₃ = G.dartAngle d₁ + Real.pi ∨ G.dartAngle d₃ = G.dartAngle d₁ - Real.pi := by
    rw [hθ3, hθ1]; exact hneg_u
  have h4_eq : G.dartAngle d₄ = G.dartAngle d₂ + Real.pi ∨ G.dartAngle d₄ = G.dartAngle d₂ - Real.pi := by
    rw [hθ4, hθ2]; exact hneg_w
  -- Helper: from any of the 4 cyclic permutations of `[d₁, d₂, d₃, d₄]`, deduce the same `G.σ`!
  have hfrom_list : ∀ L : List (E × Bool), G.fiberList v = L →
      (L = [d₁, d₂, d₃, d₄] ∨ L = [d₄, d₁, d₂, d₃] ∨ L = [d₃, d₄, d₁, d₂] ∨ L = [d₂, d₃, d₄, d₁]) →
      G.σ d₂ = d₁ ∧ G.σ d₃ = d₂ ∧ G.σ d₄ = d₃ ∧ G.σ d₁ = d₄ := by
    intro L hL hcase
    have hnd : L.Nodup := hL ▸ G.fiberList_nodup v
    have hσ_at : ∀ d, G.dartVertex d = v → G.σ d = cycleOfListInv L d := fun d hd => by
      change cycleOfListInv (G.fiberList (G.dartVertex d)) d = _; rw [hd, hL]
    rcases hcase with rfl | rfl | rfl | rfl
    · exact ⟨by rw [hσ_at d₂ hdv.2.1]; simpa using cycleOfListInv_getElem hnd 1 (by simp),
             by rw [hσ_at d₃ hdv.2.2.1]; simpa using cycleOfListInv_getElem hnd 2 (by simp),
             by rw [hσ_at d₄ hdv.2.2.2]; simpa using cycleOfListInv_getElem hnd 3 (by simp),
             by rw [hσ_at d₁ hdv.1]; simpa using cycleOfListInv_getElem hnd 0 (by simp)⟩
    · exact ⟨by rw [hσ_at d₂ hdv.2.1]; simpa using cycleOfListInv_getElem hnd 2 (by simp),
             by rw [hσ_at d₃ hdv.2.2.1]; simpa using cycleOfListInv_getElem hnd 3 (by simp),
             by rw [hσ_at d₄ hdv.2.2.2]; simpa using cycleOfListInv_getElem hnd 0 (by simp),
             by rw [hσ_at d₁ hdv.1]; simpa using cycleOfListInv_getElem hnd 1 (by simp)⟩
    · exact ⟨by rw [hσ_at d₂ hdv.2.1]; simpa using cycleOfListInv_getElem hnd 3 (by simp),
             by rw [hσ_at d₃ hdv.2.2.1]; simpa using cycleOfListInv_getElem hnd 0 (by simp),
             by rw [hσ_at d₄ hdv.2.2.2]; simpa using cycleOfListInv_getElem hnd 1 (by simp),
             by rw [hσ_at d₁ hdv.1]; simpa using cycleOfListInv_getElem hnd 2 (by simp)⟩
    · exact ⟨by rw [hσ_at d₂ hdv.2.1]; simpa using cycleOfListInv_getElem hnd 0 (by simp),
             by rw [hσ_at d₃ hdv.2.2.1]; simpa using cycleOfListInv_getElem hnd 1 (by simp),
             by rw [hσ_at d₄ hdv.2.2.2]; simpa using cycleOfListInv_getElem hnd 2 (by simp),
             by rw [hσ_at d₁ hdv.1]; simpa using cycleOfListInv_getElem hnd 3 (by simp)⟩
  have hpi := Real.pi_pos
  rcases h3_eq with h3p | h3m <;> rcases h4_eq with h4p | h4m
  · -- `θ₃ = θ₁ + π`, `θ₄ = θ₂ + π` → `θ₁ ≤ 0, θ₂ ≤ 0`, so `θ₁ < θ₂ < θ₃ < θ₄`
    have hlt12 : G.dartAngle d₁ < G.dartAngle d₂ := by
      rcases hord with ⟨h, _⟩ | h
      · exact h
      · linarith only [h, h3p, h3_bnd.2, h2_bnd.1, hpi]
    refine hfrom_list [d₁, d₂, d₃, d₄] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by rw [G.mem_fiberList_iff, hmem]; simp)) (Or.inl rfl)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨⟨hlt12, by linarith only [h3p, hpi], by linarith only [hlt12, h4p, hpi]⟩,
      ⟨by linarith only [h3p, h4p, h4_bnd.2, h1_bnd.1], by linarith only [h4p, hpi]⟩,
      by linarith only [hlt12, h3p, h4p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · -- `θ₃ = θ₁ + π`, `θ₄ = θ₂ - π` → `θ₄ < θ₁ < θ₂ < θ₃`
    have h12 : G.dartAngle d₁ < G.dartAngle d₂ ∧ G.dartAngle d₂ < G.dartAngle d₁ + Real.pi := by
      rcases hord with h | h
      · exact h
      · linarith only [h, h3p, h3_bnd.2, h4m, h4_bnd.1, hpi]
    refine hfrom_list [d₄, d₁, d₂, d₃] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by
        rw [G.mem_fiberList_iff, hmem]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        simp only [or_comm, or_left_comm]))
      (Or.inr (Or.inl rfl))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [h12.2, h4m], by linarith only [h4m, hpi],
        by linarith only [h12.2, h3p, h4m, hpi]⟩,
      ⟨h12.1, by linarith only [h3p, hpi]⟩,
      by linarith only [h12.2, h3p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · -- `θ₃ = θ₁ - π`, `θ₄ = θ₂ + π` → `θ₂ < θ₃ < θ₄ < θ₁`
    have h21 : G.dartAngle d₂ < G.dartAngle d₁ - Real.pi := by
      rcases hord with ⟨h, _⟩ | h
      · linarith only [h, h3m, h3_bnd.1, h4p, h4_bnd.2, hpi]
      · exact h
    refine hfrom_list [d₂, d₃, d₄, d₁] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by
        rw [G.mem_fiberList_iff, hmem]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        simp only [or_comm, or_left_comm]))
      (Or.inr (Or.inr (Or.inr rfl)))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [h21, h3m], by linarith only [h4p, hpi],
        by linarith only [h21, hpi]⟩,
      ⟨by linarith only [h3m, h4p, h1_bnd.2, h2_bnd.1], by linarith only [h3m, hpi]⟩,
      by linarith only [h21, h4p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · -- `θ₃ = θ₁ - π`, `θ₄ = θ₂ - π` → `θ₃ < θ₄ < θ₁ < θ₂`
    have hlt12 : G.dartAngle d₁ < G.dartAngle d₂ := by
      rcases hord with ⟨h, _⟩ | h
      · exact h
      · linarith only [h, h4m, h4_bnd.1, h1_bnd.2, hpi]
    refine hfrom_list [d₃, d₄, d₁, d₂] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by
        rw [G.mem_fiberList_iff, hmem]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        simp only [or_comm, or_left_comm]))
      (Or.inr (Or.inr (Or.inl rfl)))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [hlt12, h3m, h4m], by linarith only [h3m, hpi],
        by linarith only [hlt12, h3m, hpi]⟩,
      ⟨by linarith only [h3m, h4m, h3_bnd.1, h2_bnd.2], by linarith only [h4m, hpi]⟩,
      hlt12, ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩

/-! ### 2. Explicit Face-Cycle Characterization & Automatic Outer/Bounded Identification -/

/-- The sum of `G.faceShoelaceArea f` over all faces `f` vanishes identically. -/
lemma sum_faceShoelaceArea_eq_zero [Fintype G.Face] :
    ∑ f : G.Face, G.faceShoelaceArea f = 0 := by
  have h1 : ∀ f : G.Face, G.faceShoelaceArea f =
      ∑ d ∈ (Finset.univ.filter fun d : E × Bool => permOrbitMk G.φ d = f),
        (1 / 2 : ℝ) * cross2 (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) := by
    intro f
    obtain ⟨d₀, rfl⟩ := permOrbitMk_surjective G.φ f
    rw [G.faceShoelaceArea_eq_shoelaceArea_orbitList d₀]
    unfold shoelaceArea
    have hfin : (permOrbitList G.φ d₀).toFinset =
        Finset.univ.filter (fun d : E × Bool => permOrbitMk G.φ d = permOrbitMk G.φ d₀) := by
      ext d; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases List.mem_map.mp h with ⟨k, _, rfl⟩
        exact ((permOrbitMk_eq_iff G.φ).mpr ⟨k, rfl⟩).symm
      · intro h
        rcases (permOrbitMk_eq_iff G.φ).mp h.symm with ⟨k, hk⟩
        have hpow_mul : ∀ q : ℕ, (G.φ ^ (permPeriod G.φ d₀ * q)) d₀ = d₀ := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_permPeriod, ih]
        refine List.mem_map.mpr ⟨k % permPeriod G.φ d₀,
          List.mem_range.mpr (Nat.mod_lt _ (permPeriod_pos G.φ d₀)), ?_⟩
        rw [← hk]; conv_rhs => rw [← Nat.div_add_mod k (permPeriod G.φ d₀), add_comm, pow_add,
          Equiv.Perm.mul_apply, hpow_mul]
    rw [← hfin, List.sum_toFinset _ (permOrbitList_nodup G.φ d₀)]
    rw [← List.sum_map_mul_left, List.map_map]; rfl
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset G.Face))
    (fun _ _ => Finset.mem_univ _)]
  have hpair : ∑ d : E × Bool,
      (1 / 2 : ℝ) * cross2 (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) =
      ∑ e : E, ((1 / 2 : ℝ) * cross2 (G.pos (G.src e)) (G.pos (G.tgt e)) +
        (1 / 2 : ℝ) * cross2 (G.pos (G.tgt e)) (G.pos (G.src e))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [dartVertex, dartTarget]
  rw [hpair]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [cross2_anticomm]; ring

/-- On every connected `StraightLineGraph`, the outer face has non-positive shoelace area. -/
lemma faceShoelaceArea_outerFace_le_zero (hconn : G.IsConnected) (hne : Nonempty E) :
    G.faceShoelaceArea (G.outerFace hconn hne) ≤ 0 := by
  have hsum := @sum_faceShoelaceArea_eq_zero V E _ _ _ _ G (Fintype.ofFinite G.Face)
  rw [← Finset.add_sum_erase _ _ (@Finset.mem_univ G.Face (Fintype.ofFinite G.Face)
    (G.outerFace hconn hne))] at hsum
  have hnonneg : 0 ≤ ∑ f ∈ (@Finset.univ G.Face (Fintype.ofFinite G.Face)).erase
      (G.outerFace hconn hne), G.faceShoelaceArea f :=
    Finset.sum_nonneg fun f hf =>
      (G.volume_faceRegion_and_area_pos hconn hne (Finset.ne_of_mem_erase hf)).1.le
  linarith

/-- Any face with strictly positive shoelace area is automatically bounded (`≠ outerFace`). -/
lemma face_ne_outerFace_of_area_pos (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} (hpos : 0 < G.faceShoelaceArea f) :
    f ≠ G.outerFace hconn hne := fun heq =>
  not_le.mpr hpos (heq ▸ G.faceShoelaceArea_outerFace_le_zero hconn hne)

/-- Any face with non-positive shoelace area is automatically `outerFace`. -/
lemma face_eq_outerFace_of_area_le_zero (hconn : G.IsConnected) (hne : Nonempty E)
    {f : G.Face} (hle : G.faceShoelaceArea f ≤ 0) :
    f = G.outerFace hconn hne := by
  by_contra hne_f
  exact not_lt.mpr hle (G.volume_faceRegion_and_area_pos hconn hne hne_f).1

end StraightLineGraph

/-! ### 3. Explicit Cycle-to-Orbit Characterization -/

section CycleHelper

variable {D : Type} [Fintype D]

/-- If `L : List D` is nonempty, `L.Nodup`, and closed under `φ` cyclically
(`φ L[k] = L[(k+1) % L.length]`), then:
1. for every `d ∈ L`, `permOrbitMk φ d = permOrbitMk φ L[0]` (and conversely every element in that
   orbit lies in `L`),
2. `permOrbitList φ L[0] = L`,
3. for every splitting `L = U ++ [d] ++ V`, `(permOrbitList φ d).tail = V ++ U`. -/
lemma permOrbitList_of_cycle (φ : Equiv.Perm D) {L : List D} (hne : L ≠ []) (hnd : L.Nodup)
    (hstep : ∀ (k : ℕ) (hk : k < L.length),
      φ L[k] = L[(k + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) :
    let d₀ := L[0]'(List.length_pos_iff.mpr hne)
    (∀ d : D, permOrbitMk φ d = permOrbitMk φ d₀ ↔ d ∈ L) ∧
    permOrbitList φ d₀ = L ∧
    (∀ U V : List D, ∀ d : D, L = U ++ [d] ++ V → (permOrbitList φ d).tail = V ++ U) := by
  intro d₀
  have hlen_pos : 0 < L.length := List.length_pos_iff.mpr hne
  have hpow : ∀ (k : ℕ), (φ ^ k) d₀ = L[k % L.length]'(Nat.mod_lt _ hlen_pos) := fun k => by
    induction k with
    | zero => simp [d₀, Nat.zero_mod]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep (k % L.length) (Nat.mod_lt _ hlen_pos)]
      congr 1; simp [Nat.add_mod]
  have hper : permPeriod φ d₀ = L.length := by
    apply le_antisymm
    · exact @Nat.find_min' (fun k => 0 < k ∧ (φ ^ k) d₀ = d₀) (Classical.decPred _) _ L.length
        ⟨hlen_pos, by rw [hpow]; simp only [Nat.mod_self]; rfl⟩
    · by_contra hlt; push Not at hlt
      have hpos := permPeriod_pos φ d₀
      have h1 : (φ ^ permPeriod φ d₀) d₀ = d₀ := pow_permPeriod φ d₀
      rw [hpow] at h1
      simp only [Nat.mod_eq_of_lt hlt] at h1
      have h0 : permPeriod φ d₀ = 0 := (List.Nodup.getElem_inj_iff hnd).mp h1
      omega
  have horb0 : permOrbitList φ d₀ = L := by
    apply List.ext_getElem
    · simp [permOrbitList, hper]
    · intro k hk1 hk2
      simp only [permOrbitList, List.getElem_map, List.getElem_range]
      rw [hpow]; simp only [Nat.mod_eq_of_lt hk2]
  have hmem_iff : ∀ d : D, permOrbitMk φ d = permOrbitMk φ d₀ ↔ d ∈ L := by
    intro d; constructor
    · intro h
      rcases (permOrbitMk_eq_iff φ).mp h.symm with ⟨k, rfl⟩
      rw [hpow]; exact List.getElem_mem _
    · intro h
      rcases List.getElem_of_mem h with ⟨k, hk, rfl⟩
      have : (φ ^ k) d₀ = L[k] := by rw [hpow]; simp only [Nat.mod_eq_of_lt hk]
      exact ((permOrbitMk_eq_iff φ).mpr ⟨k, this⟩).symm
  refine ⟨hmem_iff, horb0, ?_⟩
  intro U V d hL
  have hlen_UV : L.length = U.length + 1 + V.length := by rw [hL]; simp; omega
  have hU_lt : U.length < L.length := by omega
  have hd_eq : d = L[U.length]'hU_lt := by
    have := congrArg (fun M : List D => M[U.length]?) hL
    simp only [List.getElem?_eq_getElem hU_lt, List.getElem?_append_right le_rfl,
      List.append_assoc, Nat.sub_self] at this
    exact (Option.some.inj this).symm
  have hpow_d : ∀ k : ℕ, (φ ^ k) d = L[(U.length + k) % L.length]'(Nat.mod_lt _ hlen_pos) := fun k => by
    have hU : (φ ^ U.length) d₀ = d := by rw [hpow]; simp only [Nat.mod_eq_of_lt hU_lt]; exact hd_eq.symm
    rw [← hU, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, hpow]
  have hper_d : permPeriod φ d = L.length := by
    apply le_antisymm
    · exact @Nat.find_min' (fun k => 0 < k ∧ (φ ^ k) d = d) (Classical.decPred _) _ L.length
        ⟨hlen_pos, by rw [hpow_d]; simp only [Nat.add_mod_right, Nat.mod_eq_of_lt hU_lt]; exact hd_eq.symm⟩
    · by_contra hlt; push Not at hlt
      have hpos := permPeriod_pos φ d
      have h1 : L[(U.length + permPeriod φ d) % L.length]'(Nat.mod_lt _ hlen_pos) = L[U.length]'hU_lt :=
        (hpow_d (permPeriod φ d)).symm.trans ((pow_permPeriod φ d).trans hd_eq)
      have h2 : (U.length + permPeriod φ d) % L.length = U.length :=
        (List.Nodup.getElem_inj_iff hnd).mp h1
      by_cases hwrap : U.length + permPeriod φ d < L.length
      · rw [Nat.mod_eq_of_lt hwrap] at h2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  have hcons := permOrbitList_cons_eq φ d
  rw [hcons, List.tail_cons, hper_d]
  apply List.ext_getElem
  · simp [hlen_UV]; omega
  · intro k hk1 hk2
    simp only [List.length_append] at hk2
    simp only [List.getElem_map, List.getElem_range] at hk1 ⊢
    rw [hpow_d (k + 1)]
    by_cases hkV : k < V.length
    · rw [List.getElem_append_left hkV]
      have hlt : U.length + (k + 1) < L.length := by omega
      simp only [Nat.mod_eq_of_lt hlt]
      have hget := congrArg (fun M : List D => M[U.length + (k + 1)]?) hL
      rw [List.getElem?_eq_getElem hlt, List.append_assoc,
        List.getElem?_append_right (by omega),
        show U.length + (k + 1) - U.length = k + 1 by omega, List.singleton_append,
        List.getElem?_cons_succ, List.getElem?_eq_getElem hkV] at hget
      exact Option.some.inj hget
    · push Not at hkV
      rw [List.getElem_append_right hkV]
      have hge : L.length ≤ U.length + (k + 1) := by omega
      have hltU : k - V.length < U.length := by omega
      have hmod : (U.length + (k + 1)) % L.length = k - V.length := by
        rw [Nat.mod_eq_sub_mod hge, show U.length + (k + 1) - L.length = k - V.length by omega,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      have hget := congrArg (fun M : List D => M[k - V.length]?) hL
      rw [List.getElem?_eq_getElem (by omega), List.append_assoc,
        List.getElem?_append_left hltU, List.getElem?_eq_getElem hltU] at hget
      exact Option.some.inj hget

end CycleHelper

/-! ### 4. Crossing-List Helpers for Segments with 0, 1, or 2 Crossings -/

namespace GenericPolygonalLoop

variable (γ : GenericPolygonalLoop)

/-- If segment `i` has no crossings, `γ.crossingParamsList i = []` and `γ.numSub i = 1`. -/
lemma crossingParamsList_eq_nil (i : Fin γ.numVertices)
    (hnone : ∀ j : Fin γ.numVertices, ¬ γ.Crosses i j) :
    γ.crossingParamsList i = [] := by
  have hfin : γ.crossingParamsFinset i = ∅ := by
    ext t; simp [crossingParamsFinset, crossingSegs, hnone]
  simp [crossingParamsList, hfin]

/-- If segment `i` crosses only segment `j` at parameter `t`, then `γ.crossingParamsList i = [t]`. -/
lemma crossingParamsList_eq_singleton (i j : Fin γ.numVertices) {t : ℝ}
    (hcr : γ.Crosses i j) (ht : γ.crossingParam i j = t)
    (honly : ∀ k : Fin γ.numVertices, γ.Crosses i k → k = j) :
    γ.crossingParamsList i = [t] := by
  have hfin : γ.crossingParamsFinset i = {t} := by
    ext x
    simp only [crossingParamsFinset, Finset.mem_image, crossingSegs, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk, rfl⟩; rw [honly k hk, ht]
    · rintro rfl; exact ⟨j, hcr, ht⟩
  simp [crossingParamsList, hfin]

/-- If segment `i` crosses exactly segments `j₁` and `j₂` at parameters `t₁ < t₂`, then
`γ.crossingParamsList i = [t₁, t₂]`. -/
lemma crossingParamsList_eq_pair (i j₁ j₂ : Fin γ.numVertices) {t₁ t₂ : ℝ}
    (hcr₁ : γ.Crosses i j₁) (ht₁ : γ.crossingParam i j₁ = t₁)
    (hcr₂ : γ.Crosses i j₂) (ht₂ : γ.crossingParam i j₂ = t₂) (hlt : t₁ < t₂)
    (honly : ∀ k : Fin γ.numVertices, γ.Crosses i k → k = j₁ ∨ k = j₂) :
    γ.crossingParamsList i = [t₁, t₂] := by
  refine list_eq_of_pairwise_lt (f := id) (γ.crossingParamsList_pairwise_lt i)
    (by simp [hlt]) fun x => ?_
  rw [γ.crossingParamsList_mem_iff i x]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases honly k hk with rfl | rfl
    · exact Or.inl ht₁
    · exact Or.inr ht₂
  · rintro (rfl | rfl)
    · exact ⟨j₁, hcr₁, ht₁⟩
    · exact ⟨j₂, hcr₂, ht₂⟩

/-- Direct identification of `γ.crossingParam i j` from an explicit crossing solution. -/
lemma crossingParam_eq_of_segPos (i j : Fin γ.numVertices) (hcr : γ.Crosses i j)
    {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (heq : segPos (γ.vertex i) (γ.vertex (γ.nextIdx i)) s =
           segPos (γ.vertex j) (γ.vertex (γ.nextIdx j)) t) :
    γ.crossingParam i j = s := by
  have huniq := (γ.crossing_spec hcr).2.2.2.2.2 (segPos (γ.vertex i) (γ.vertex (γ.nextIdx i)) s)
    ⟨s, hs, rfl⟩ ⟨t, ht, heq.symm⟩
  exact γ.segPos_inj_on_seg i huniq.symm

/-- Universal face-boundary step at every original vertex `u`: entering `origVertex u` along the
last subsegment of `prevIdx u` continues forward along the first subsegment of `u`, and entering
backward along the first subsegment of `u` continues backward along the last subsegment of
`prevIdx u`. -/
lemma φ_original_vertex (u : Fin γ.numVertices) :
    let G := γ.toStraightLineGraph
    let d_fwd : γ.Edge × Bool := (⟨u, ⟨0, Nat.succ_pos _⟩⟩, true)
    let d_prev : γ.Edge × Bool :=
      (⟨γ.prevIdx u, ⟨γ.numSub (γ.prevIdx u) - 1, Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one⟩⟩, true)
    G.φ d_prev = d_fwd ∧ G.φ (G.α d_fwd) = G.α d_prev := by
  intro G d_fwd d_prev
  obtain ⟨hne, hmem, _⟩ := γ.degree_original_vertex u
  have hσ := G.σ_of_two_darts hne hmem
  exact ⟨by change G.σ (G.α d_prev) = d_fwd; exact hσ.2,
         by change G.σ (G.α (G.α d_fwd)) = G.α d_prev; exact hσ.1⟩

end GenericPolygonalLoop

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
