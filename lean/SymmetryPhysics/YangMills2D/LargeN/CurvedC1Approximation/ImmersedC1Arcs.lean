/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1Loop
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Bridge
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalWitnessHelpers

/-!
# Crossing-Parameter Decomposition, Curved Sub-Arcs, and Four-Dart Rotation Rule

Provides the geometric building blocks for the intrinsic plane graph of a `GenericImmersedC1Loop`:
1. `embedded_σ_of_four_cross_pos`: exact 4-cycle rotation `σ` at any degree-4 transverse crossing
   of an `EmbeddedPiecewiseC1Graph`.
2. Strictly sorted crossing parameters `τ : Fin (2 K) → ℝ` (`sortedParams`, `tau`, `tauNext`),
   crossing vertex lookup (`crossingIdx`, `paramIdx`), and the `2 K` regular curved `C¹` sub-arcs
   `arcOfIdx` whose Green's-theorem line integrals match `curvedArcSignedArea (τ r) (τ_next r)`.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Four-Dart Rotation Rule for General `EmbeddedPiecewiseC1Graph` -/

private lemma sin_tangentAngle_sub_pos' {u v : ℝ × ℝ} (h : 0 < cross2 u v) :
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
  have hdiv : (vecToComplex v).im / ‖vecToComplex v‖ * ((vecToComplex u).re / ‖vecToComplex u‖) -
      (vecToComplex v).re / ‖vecToComplex v‖ * ((vecToComplex u).im / ‖vecToComplex u‖) =
      cross2 u v / (‖vecToComplex u‖ * ‖vecToComplex v‖) := by
    change v.2 / ‖vecToComplex v‖ * (u.1 / ‖vecToComplex u‖) -
      v.1 / ‖vecToComplex v‖ * (u.2 / ‖vecToComplex u‖) = _
    unfold cross2; field_simp [hnu.ne', hnv.ne']
  rw [hdiv]; exact div_pos h (mul_pos hnu hnv)

private lemma angle_order_of_sin_sub_pos' {θ₁ θ₂ : ℝ}
    (h1 : -Real.pi < θ₁ ∧ θ₁ ≤ Real.pi) (h2 : -Real.pi < θ₂ ∧ θ₂ ≤ Real.pi)
    (hsin : 0 < Real.sin (θ₂ - θ₁)) :
    (θ₁ < θ₂ ∧ θ₂ < θ₁ + Real.pi) ∨ θ₂ < θ₁ - Real.pi := by
  by_cases hle : θ₂ ≤ θ₁
  · right; by_contra hnot; push Not at hnot
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith : θ₂ - θ₁ ≤ 0) (by linarith)]
  · left; push Not at hle; refine ⟨hle, ?_⟩
    by_contra hnot; push Not at hnot
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ (θ₂ - θ₁) - Real.pi) (by linarith)
    rw [Real.sin_sub_pi] at hnn; linarith

/-- At any degree-4 crossing vertex `v` of an `EmbeddedPiecewiseC1Graph` with opposite dart pairs
`(d₁, d₃)` along `±u` and `(d₂, d₄)` along `±w` satisfying `0 < cross2 u w`, the clockwise
rotation `G.σ` maps `d₂ ↦ d₁ ↦ d₄ ↦ d₃ ↦ d₂`. -/
lemma embedded_σ_of_four_cross_pos {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : EmbeddedPiecewiseC1Graph V E)
    {v : V} {d₁ d₂ d₃ d₄ : E × Bool} {u w : ℝ × ℝ}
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
  rcases hv1 with ⟨c₁, hc₁, hvel1⟩; rcases hv2 with ⟨c₂, hc₂, hvel2⟩
  rcases hv3 with ⟨c₃, hc₃, hvel3⟩; rcases hv4 with ⟨c₄, hc₄, hvel4⟩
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
    have hv_c : vecToComplex v₀ ≠ 0 := fun h => hv₀ (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    have hv'_c : vecToComplex (-v₀.1, -v₀.2) = -vecToComplex v₀ := by apply Complex.ext <;> simp [vecToComplex]
    change Complex.arg (vecToComplex (-v₀.1, -v₀.2)) = _ ∨ Complex.arg (vecToComplex (-v₀.1, -v₀.2)) = _
    rw [hv'_c]
    by_cases h : (vecToComplex v₀).im < 0 ∨ ((vecToComplex v₀).im = 0 ∧ 0 < (vecToComplex v₀).re)
    · exact Or.inl (Complex.arg_neg_eq_arg_add_pi_iff.mpr h)
    · right; change Complex.arg (-vecToComplex v₀) = Complex.arg (vecToComplex v₀) - Real.pi
      rw [Complex.arg_neg_eq_arg_sub_pi_iff]; push Not at h
      rcases lt_or_eq_of_le h.1 with hpos | him0
      · exact Or.inl hpos
      · right; refine ⟨him0.symm, lt_of_le_of_ne (h.2 him0.symm) fun hre0 => hv_c (Complex.ext hre0 him0.symm)⟩
  have h1_bnd : -Real.pi < G.dartAngle d₁ ∧ G.dartAngle d₁ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h2_bnd : -Real.pi < G.dartAngle d₂ ∧ G.dartAngle d₂ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h3_bnd : -Real.pi < G.dartAngle d₃ ∧ G.dartAngle d₃ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have h4_bnd : -Real.pi < G.dartAngle d₄ ∧ G.dartAngle d₄ ≤ Real.pi := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hord := angle_order_of_sin_sub_pos' h1_bnd h2_bnd (by rw [hθ1, hθ2]; exact sin_tangentAngle_sub_pos' hcross)
  have h3_eq : G.dartAngle d₃ = G.dartAngle d₁ + Real.pi ∨ G.dartAngle d₃ = G.dartAngle d₁ - Real.pi := by
    rw [hθ3, hθ1]; exact hneg_eq u hu_ne
  have h4_eq : G.dartAngle d₄ = G.dartAngle d₂ + Real.pi ∨ G.dartAngle d₄ = G.dartAngle d₂ - Real.pi := by
    rw [hθ4, hθ2]; exact hneg_eq w hw_ne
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
  · have hlt12 : G.dartAngle d₁ < G.dartAngle d₂ := by
      rcases hord with ⟨h, _⟩ | h
      · exact h
      · linarith only [h, h3p, h3_bnd.2, h2_bnd.1, hpi]
    refine hfrom_list [d₁, d₂, d₃, d₄] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by rw [G.mem_fiberList_iff, hmem]; simp)) (Or.inl rfl)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨hlt12, by linarith only [h3p, hpi], by linarith only [hlt12, h4p, hpi]⟩,
      ⟨by linarith only [h3p, h4p, h4_bnd.2, h1_bnd.1], by linarith only [h4p, hpi]⟩,
      by linarith only [hlt12, h3p, h4p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · have h12 : G.dartAngle d₁ < G.dartAngle d₂ ∧ G.dartAngle d₂ < G.dartAngle d₁ + Real.pi := by
      rcases hord with h | h
      · exact h
      · linarith only [h, h3p, h3_bnd.2, h4m, h4_bnd.1, hpi]
    refine hfrom_list [d₄, d₁, d₂, d₃] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by rw [G.mem_fiberList_iff, hmem]; simp; tauto)) (Or.inr (Or.inl rfl))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [h12.2, h4m], by linarith only [h4m, hpi], by linarith only [h12.2, h3p, h4m, hpi]⟩,
      ⟨h12.1, by linarith only [h3p, hpi]⟩, by linarith only [h12.2, h3p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · have h21 : G.dartAngle d₂ < G.dartAngle d₁ - Real.pi := by
      rcases hord with ⟨h1, _⟩ | h
      · linarith only [h1, h3m, h4p, h4_bnd.2, h3_bnd.1, hpi]
      · exact h
    refine hfrom_list [d₂, d₃, d₄, d₁] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by rw [G.mem_fiberList_iff, hmem]; simp; tauto)) (Or.inr (Or.inr (Or.inr rfl)))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [h21, h3m], by linarith only [h4p, hpi], by linarith only [h21, hpi]⟩,
      ⟨by linarith only [h3m, h4p, h1_bnd.2, h2_bnd.1], by linarith only [h3m, hpi]⟩,
      by linarith only [h21, h4p], ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩
  · have hlt12 : G.dartAngle d₁ < G.dartAngle d₂ := by
      rcases hord with ⟨h, _⟩ | h
      · exact h
      · linarith only [h, h4m, h4_bnd.1, h1_bnd.2, hpi]
    refine hfrom_list [d₃, d₄, d₁, d₂] (list_eq_of_pairwise_lt (f := G.dartAngle)
      (G.fiberList_pairwise_lt v) ?_ (fun d => by rw [G.mem_fiberList_iff, hmem]; simp; tauto)) (Or.inr (Or.inr (Or.inl rfl)))
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by linarith only [hlt12, h3m, h4m], by linarith only [h3m, hpi], by linarith only [hlt12, h3m, hpi]⟩,
      ⟨by linarith only [h3m, h4m, h3_bnd.1, h2_bnd.2, hpi], by linarith only [h4m, hpi]⟩,
      hlt12, ⟨fun _ h => h.elim, List.Pairwise.nil⟩⟩

/-! ### 2. Sorted Crossing Parameters and Curved Sub-Arcs of `GenericImmersedC1Loop` -/

namespace GenericImmersedC1Loop

variable (γ : GenericImmersedC1Loop)

/-- Strictly increasing list of all `2 * γ.crossings.length` crossing parameters in `[0, 1)`. -/
def sortedParams : List ℝ :=
  γ.crossingParams.toFinset.sort (· ≤ ·)

lemma sortedParams_length : γ.sortedParams.length = 2 * γ.crossings.length := by
  unfold sortedParams
  rw [Finset.length_sort,
    List.toFinset_card_of_nodup (show γ.crossingParams.Nodup from γ.crossingParams_nodup),
    γ.crossingParams_length]

lemma sortedParams_mem_iff (t : ℝ) : t ∈ γ.sortedParams ↔ t ∈ γ.crossingParams := by
  simp [sortedParams]

lemma sortedParams_pairwise_lt : γ.sortedParams.Pairwise (· < ·) :=
  ((γ.crossingParams.toFinset.pairwise_sort (· ≤ ·)).and
    (γ.crossingParams.toFinset.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

lemma sortedParams_strictMono {i j : ℕ} (hij : i < j) (hj : j < γ.sortedParams.length) :
    γ.sortedParams[i]'(hij.trans hj) < γ.sortedParams[j]'hj :=
  List.pairwise_iff_getElem.mp γ.sortedParams_pairwise_lt i j (hij.trans hj) hj hij

/-- The `r`-th sorted crossing parameter `τ r ∈ [0, 1)` (`r : Fin (2 * K)`). -/
def tau (r : Fin (2 * γ.crossings.length)) : ℝ :=
  γ.sortedParams[r.1]'(by rw [γ.sortedParams_length]; exact r.2)

lemma tau_mem_crossingParams (r : Fin (2 * γ.crossings.length)) :
    γ.tau r ∈ γ.crossingParams :=
  (γ.sortedParams_mem_iff _).mp (List.getElem_mem _)

lemma tau_mem_Ico (r : Fin (2 * γ.crossings.length)) : 0 ≤ γ.tau r ∧ γ.tau r < 1 :=
  γ.crossingParams_mem_Ico (γ.tau_mem_crossingParams r)

lemma tau_strictMono : StrictMono γ.tau := fun i j hij =>
  γ.sortedParams_strictMono hij (by rw [γ.sortedParams_length]; exact j.2)

lemma tau_injective : Function.Injective γ.tau := γ.tau_strictMono.injective

/-- Right endpoint `τ_next r` of the `r`-th curved arc (`τ (r + 1)` if `r + 1 < 2K`, else `τ 0 + 1`). -/
def tauNext (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) : ℝ :=
  if h : r.1 + 1 < 2 * γ.crossings.length then
    γ.tau ⟨r.1 + 1, h⟩
  else
    γ.tau ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩ + 1

lemma tau_lt_tauNext (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) :
    γ.tau r < γ.tauNext hne r := by
  unfold tauNext
  split_ifs with h
  · exact γ.tau_strictMono (show r < ⟨r.1 + 1, h⟩ from Nat.lt_succ_self r.1)
  · have h1 := (γ.tau_mem_Ico r).2
    have h0 := (γ.tau_mem_Ico ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩).1
    linarith only [h0, h1]

lemma tauNext_pos (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) :
    γ.pos (γ.tauNext hne r) =
      γ.pos (γ.tau (finNext (by have := List.length_pos_of_ne_nil hne; omega) r)) := by
  unfold tauNext finNext
  split_ifs with h
  · congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt h]
  · have hr : r.1 + 1 = 2 * γ.crossings.length := by omega
    rw [γ.periodic]
    congr 2; apply Fin.ext; simp [hr]

lemma tauNext_vel (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) :
    γ.vel (γ.tauNext hne r) =
      γ.vel (γ.tau (finNext (by have := List.length_pos_of_ne_nil hne; omega) r)) := by
  unfold tauNext finNext
  split_ifs with h
  · congr 2; apply Fin.ext; simp [Nat.mod_eq_of_lt h]
  · have hr : r.1 + 1 = 2 * γ.crossings.length := by omega
    rw [γ.vel_periodic]
    congr 2; apply Fin.ext; simp [hr]

/-- No crossing parameter lies strictly inside the `r`-th arc `(τ r, τ_next r)` modulo `1`. -/
lemma no_crossing_in_open_arc (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length))
    {u : ℝ} (hu : u ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r)) :
    Int.fract u ∉ γ.crossingParams := by
  intro hmem
  have hmem_s : Int.fract u ∈ γ.sortedParams := (γ.sortedParams_mem_iff _).mpr hmem
  obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hmem_s
  set q : Fin (2 * γ.crossings.length) := ⟨m, by rw [γ.sortedParams_length] at hm; exact hm⟩
  have hq : γ.tau q = Int.fract u := hget
  unfold tauNext at hu
  split_ifs at hu with h
  · have hu_Ico : 0 ≤ u ∧ u < 1 := ⟨(γ.tau_mem_Ico r).1.trans hu.1.le,
      hu.2.trans (γ.tau_mem_Ico ⟨r.1 + 1, h⟩).2⟩
    have hfr : Int.fract u = u := Int.fract_eq_self.mpr hu_Ico
    rw [hfr] at hq
    have hlt1 : r.1 < q.1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hEq | hgt
      · exact lt_irrefl (γ.tau r) (by rw [show q = r from Fin.ext hEq] at hq; linarith only [hq, hu.1])
      · exact absurd hu.1 (not_lt_of_gt (hq ▸ γ.tau_strictMono hgt))
    have hlt2 : q.1 < r.1 + 1 := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hEq | hgt
      · exact lt_irrefl (γ.tau ⟨r.1 + 1, h⟩) (by rw [show q = ⟨r.1 + 1, h⟩ from Fin.ext hEq.symm] at hq; linarith only [hq, hu.2])
      · exact absurd hu.2 (not_lt_of_gt (hq ▸ γ.tau_strictMono (show (⟨r.1 + 1, h⟩ : Fin _) < q from hgt)))
    omega
  · have hr_last : r.1 = 2 * γ.crossings.length - 1 := by omega
    by_cases hu1 : u < 1
    · have hfr : Int.fract u = u := Int.fract_eq_self.mpr ⟨(γ.tau_mem_Ico r).1.trans hu.1.le, hu1⟩
      rw [hfr] at hq
      have hle : q ≤ r := Fin.le_def.mpr (by omega)
      have hτ_le : γ.tau q ≤ γ.tau r := γ.tau_strictMono.monotone hle
      linarith only [hq, hu.1, hτ_le]
    · push Not at hu1
      have hu2 : u < 2 := by
        have := (γ.tau_mem_Ico ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩).2
        linarith only [hu.2, this]
      have hfr : Int.fract u = u - 1 := by
        have hfl : ⌊u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hu1, by exact_mod_cast hu2⟩
        simp [Int.fract, hfl]
      rw [hfr] at hq
      have hge : (⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩ : Fin _) ≤ q := Fin.le_def.mpr (Nat.zero_le _)
      have hτ_ge := γ.tau_strictMono.monotone hge
      linarith only [hq, hu.2, hτ_ge]

/-- Crossing vertex index `v : Fin K` corresponding to sorted parameter `τ r`. -/
def crossingIdx (r : Fin (2 * γ.crossings.length)) : Fin γ.crossings.length :=
  let h := (γ.mem_crossingParams_iff (γ.tau r)).mp (γ.tau_mem_crossingParams r)
  let c := Classical.choose h
  let hc := (Classical.choose_spec h).1
  ⟨γ.crossings.idxOf c, List.idxOf_lt_length_iff.mpr hc⟩

lemma crossingIdx_spec (r : Fin (2 * γ.crossings.length)) :
    let v := γ.crossingIdx r
    let c := γ.crossings[v.1]'v.2
    γ.tau r = c.1 ∨ γ.tau r = c.2 := by
  dsimp only [crossingIdx]
  set h := (γ.mem_crossingParams_iff (γ.tau r)).mp (γ.tau_mem_crossingParams r)
  set c := Classical.choose h
  have hsp := Classical.choose_spec h
  have hget : γ.crossings[γ.crossings.idxOf c]'(List.idxOf_lt_length_iff.mpr hsp.1) = c :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hsp.1)
  rw [hget]; exact hsp.2

lemma pos_tau_eq_crossing (r : Fin (2 * γ.crossings.length)) :
    γ.pos (γ.tau r) = γ.pos (γ.crossings[(γ.crossingIdx r).1]'(γ.crossingIdx r).2).1 := by
  rcases γ.crossingIdx_spec r with h1 | h2
  · rw [h1]
  · rw [h2]; exact (γ.crossings_spec _ (List.getElem_mem _)).2.2.2.1.symm

lemma eq_crossingIdx_of_tau_eq {r : Fin (2 * γ.crossings.length)} {v : Fin γ.crossings.length}
    (h : γ.tau r = (γ.crossings[v.1]'v.2).1 ∨ γ.tau r = (γ.crossings[v.1]'v.2).2) :
    γ.crossingIdx r = v := by
  set u := γ.crossingIdx r
  have hu := List.getElem_mem u.2
  have hv := List.getElem_mem v.2
  have hc_eq : γ.crossings[u.1]'u.2 = γ.crossings[v.1]'v.2 := by
    rcases γ.crossingIdx_spec r with hu1 | hu2 <;> rcases h with hv1 | hv2
    · exact γ.crossings_fst_inj hu hv (hu1.symm.trans hv1)
    · exact absurd (hu1.symm.trans hv2) (γ.crossings_fst_ne_snd hu hv)
    · exact absurd (hv1.symm.trans hu2) (γ.crossings_fst_ne_snd hv hu)
    · exact γ.crossings_snd_inj hu hv (hu2.symm.trans hv2)
  exact List.nodup_iff_injective_getElem.mp γ.crossings_nodup hc_eq

/-- Unique sorted parameter index `r : Fin (2 K)` with `τ r = t` for any `t ∈ γ.crossingParams`. -/
def paramIdx {t : ℝ} (ht : t ∈ γ.crossingParams) : Fin (2 * γ.crossings.length) :=
  ⟨γ.sortedParams.idxOf t, by
    rw [← γ.sortedParams_length]; exact List.idxOf_lt_length_iff.mpr ((γ.sortedParams_mem_iff t).mpr ht)⟩

lemma tau_paramIdx {t : ℝ} (ht : t ∈ γ.crossingParams) : γ.tau (γ.paramIdx ht) = t :=
  List.getElem_idxOf _

/-- The `r`-th curved regular `C¹` arc `[0, 1] → ℝ²` linearly reparametrizing `[τ r, τ_next r]`. -/
def arcOfIdx (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) : PiecewiseC1Arc where
  pos s := γ.pos (γ.tau r + s * (γ.tauNext hne r - γ.tau r))
  vel s := ((γ.tauNext hne r - γ.tau r) * (γ.vel (γ.tau r + s * (γ.tauNext hne r - γ.tau r))).1,
            (γ.tauNext hne r - γ.tau r) * (γ.vel (γ.tau r + s * (γ.tauNext hne r - γ.tau r))).2)
  hasDeriv s _ := by
    set L := γ.tauNext hne r - γ.tau r
    have hd : HasDerivAt (fun x : ℝ => γ.tau r + x * L) L s := by
      simpa using ((hasDerivAt_id s).mul_const L).const_add (γ.tau r)
    have hg := γ.hasDeriv (γ.tau r + s * L)
    exact ⟨by simpa [Function.comp_def, mul_comm] using hg.1.comp s hd,
           by simpa [Function.comp_def, mul_comm] using hg.2.comp s hd⟩
  cont_vel := by
    set L := γ.tauNext hne r - γ.tau r
    have hlin : Continuous (fun s : ℝ => γ.tau r + s * L) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact ((continuous_const.mul ((continuous_fst.comp γ.cont_vel).comp hlin)).prodMk
      (continuous_const.mul ((continuous_snd.comp γ.cont_vel).comp hlin))).continuousOn
  vel_ne_zero s _ h0 := by
    have hL : γ.tauNext hne r - γ.tau r ≠ 0 := sub_ne_zero.mpr (γ.tau_lt_tauNext hne r).ne'
    have h1 : (γ.vel (γ.tau r + s * (γ.tauNext hne r - γ.tau r))).1 = 0 :=
      (mul_eq_zero.mp (congrArg Prod.fst h0)).resolve_left hL
    have h2 : (γ.vel (γ.tau r + s * (γ.tauNext hne r - γ.tau r))).2 = 0 :=
      (mul_eq_zero.mp (congrArg Prod.snd h0)).resolve_left hL
    exact γ.vel_ne_zero _ (Prod.ext h1 h2)
  injOn_Ioo s₁ hs₁ s₂ hs₂ hpeq := by
    have hL : 0 < γ.tauNext hne r - γ.tau r := sub_pos.mpr (γ.tau_lt_tauNext hne r)
    set u₁ := γ.tau r + s₁ * (γ.tauNext hne r - γ.tau r)
    set u₂ := γ.tau r + s₂ * (γ.tauNext hne r - γ.tau r)
    have hu₁ : u₁ ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) :=
      ⟨by dsimp only [u₁]; nlinarith only [hs₁.1, hL], by dsimp only [u₁]; nlinarith only [hs₁.2, hL]⟩
    have hu₂ : u₂ ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) :=
      ⟨by dsimp only [u₂]; nlinarith only [hs₂.1, hL], by dsimp only [u₂]; nlinarith only [hs₂.2, hL]⟩
    by_contra hne_s
    have hu_ne : u₁ ≠ u₂ := fun h => hne_s (by dsimp only [u₁, u₂] at h; nlinarith only [h, hL])
    have hfr_ne : Int.fract u₁ ≠ Int.fract u₂ := by
      intro hf
      have hdiff_lt : |u₁ - u₂| < 1 := by
        have hlen : γ.tauNext hne r - γ.tau r < 1 := by
          unfold tauNext; split_ifs with h
          · linarith only [(γ.tau_mem_Ico r).1, (γ.tau_mem_Ico ⟨r.1 + 1, h⟩).2]
          · have hlt0 : γ.tau ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩ < γ.tau r :=
              γ.tau_strictMono (Fin.mk_lt_mk.mpr (by have := List.length_pos_of_ne_nil hne; omega))
            linarith only [hlt0]
        rw [abs_lt]; exact ⟨by linarith only [hu₁.1, hu₂.2, hlen], by linarith only [hu₁.2, hu₂.1, hlen]⟩
      have hint : u₁ - u₂ = ((⌊u₁⌋ - ⌊u₂⌋ : ℤ) : ℝ) := by
        have h1 := Int.fract_add_floor u₁; have h2 := Int.fract_add_floor u₂
        push_cast; linarith only [h1, h2, hf]
      have hz0 : ⌊u₁⌋ - ⌊u₂⌋ = 0 := abs_lt.mp (by exact_mod_cast (hint ▸ hdiff_lt) : |⌊u₁⌋ - ⌊u₂⌋| < 1) |> fun ⟨a, b⟩ => by omega
      rw [hz0, Int.cast_zero] at hint; exact hu_ne (sub_eq_zero.mp hint)
    have hpos_fr : γ.pos (Int.fract u₁) = γ.pos (Int.fract u₂) := by
      have h1 : γ.pos u₁ = γ.pos (Int.fract u₁) := by
        conv_lhs => rw [show u₁ = Int.fract u₁ + (⌊u₁⌋ : ℤ) by linarith [Int.fract_add_floor u₁]]
        exact γ.pos_add_int _ _
      have h2 : γ.pos u₂ = γ.pos (Int.fract u₂) := by
        conv_lhs => rw [show u₂ = Int.fract u₂ + (⌊u₂⌋ : ℤ) by linarith [Int.fract_add_floor u₂]]
        exact γ.pos_add_int _ _
      rw [← h1, ← h2]; exact hpeq
    rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
    · have hc := γ.selfIntersections_complete (Int.fract_nonneg _) hlt (Int.fract_lt_one _) hpos_fr
      exact γ.no_crossing_in_open_arc hne r hu₁ ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inl rfl⟩)
    · have hc := γ.selfIntersections_complete (Int.fract_nonneg _) hgt (Int.fract_lt_one _) hpos_fr.symm
      exact γ.no_crossing_in_open_arc hne r hu₁ ((γ.mem_crossingParams_iff _).mpr ⟨_, hc, Or.inr rfl⟩)

/-- Exact equality between `arcGreenIntegral (arcOfIdx hne r)` and `curvedArcSignedArea (τ r) (τ_next r)`. -/
lemma arcGreenIntegral_arcOfIdx (hne : γ.crossings ≠ []) (r : Fin (2 * γ.crossings.length)) :
    arcGreenIntegral (γ.arcOfIdx hne r) = γ.curvedArcSignedArea (γ.tau r) (γ.tauNext hne r) := by
  unfold arcGreenIntegral RegularC1ClosedCurve.curvedArcSignedArea
  congr 1
  set a := γ.tau r; set L := γ.tauNext hne r - γ.tau r
  let g : ℝ → ℝ := fun u => cross2 (γ.pos u) (γ.vel u)
  have hrew : (fun t : ℝ => ((γ.arcOfIdx hne r).pos t).1 * ((γ.arcOfIdx hne r).vel t).2 -
      ((γ.arcOfIdx hne r).pos t).2 * ((γ.arcOfIdx hne r).vel t).1) = fun t => g (a + t * L) * L :=
    funext fun t => by dsimp only [arcOfIdx, g, a, L]; unfold cross2; ring
  rw [hrew]
  have hg_cont : Continuous g :=
    ((continuous_fst.comp γ.cont_pos).mul (continuous_snd.comp γ.cont_vel)).sub
      ((continuous_snd.comp γ.cont_pos).mul (continuous_fst.comp γ.cont_vel))
  have hchg := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := 1)
    (f := fun t => a + t * L) (f' := fun _ => L) (g := g)
    (fun t _ => by simpa using ((hasDerivAt_id t).mul_const L).const_add a)
    continuousOn_const hg_cont.continuousOn
  simpa [a, L] using hchg

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
