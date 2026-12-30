/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalSectorMatrix

/-!
# Canonical Outer Face, Exact Face-Winding Matrix, and Non-Bridge Separation

Builds directly on `polyPath_dartLeftPt_φ` (`PolygonalSectorMatrix`) and `faceWind_dartLeftPt_sub_α`
(`PolygonalSidePaths`) to prove for EVERY connected `StraightLineGraph V E` with `Nonempty E`:

1. **`polyPath_dartLeftPt_of_permReach`:** darts in the same `φ`-orbit have their left-offset
   points joined by a polygonal path in `ℝ² \ G.graphImage`.
2. **Canonical Outer Face (`outerDart`, `outerFace`, `eastPt`, `polyPath_outerDart_east`):**
   constructed at the lexicographically rightmost vertex `v_max`, connecting `G.dartLeftPt outerDart`
   to `eastPt` strictly right of all vertices of `G`, yielding
   `∀ g : G.Face, G.faceWind g (G.dartLeftPt outerDart) = 0`.
3. **Exact Face-Winding Matrix (`faceWind_dartLeftPt_eq`):**
   `G.faceWind g (G.dartLeftPt d) = δ_{g, permOrbitMk G.φ d} - δ_{g, G.outerFace hconn hne}` for all
   faces `g` and darts `d`.
4. **Non-Bridge Face Separation (`face_ne_of_nonBridge`):**
   whenever `G.tgt e₀` can reach `G.src e₀` in `G \ {e₀}`, `(e₀, true)` and `(e₀, false)` belong to
   strictly distinct `φ`-orbits.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

namespace StraightLineGraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : StraightLineGraph V E)

lemma polyPath_dartLeftPt_of_permReach {d₁ d₂ : E × Bool} (h : permReach G.φ d₁ d₂) :
    G.PolyPathDisjoint (G.dartLeftPt d₁) (G.dartLeftPt d₂) := by
  rcases h with ⟨n, rfl⟩
  induction n with
  | zero =>
    exact PolyPathDisjoint.refl _ (G.polyPathDisjoint_left_notMem (G.polyPath_dartLeftPt_φ d₁))
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (G.polyPath_dartLeftPt_φ ((G.φ ^ n) d₁))

lemma faceWind_dartLeftPt_φ (g : G.Face) (d : E × Bool) :
    G.faceWind g (G.dartLeftPt (G.φ d)) = G.faceWind g (G.dartLeftPt d) :=
  (G.faceWind_eq_of_polyPathDisjoint g (G.polyPath_dartLeftPt_φ d)).symm

/-! ### 1. Lexicographically Rightmost Vertex and Canonical Outer Face -/

/-- Lexicographical order check `(x₁, y₁) ≤_lex (x₂, y₂)`. -/
private def lexLe (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

/-- Existence of a lexicographically rightmost vertex in any nonempty finite vertex set. -/
lemma exists_rightmost_vertex (hne : Nonempty V) :
    ∃ v : V, ∀ u : V, (G.pos u).1 < (G.pos v).1 ∨
      ((G.pos u).1 = (G.pos v).1 ∧ (G.pos u).2 ≤ (G.pos v).2) := by
  have hne_s : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨v₁, _, hv₁⟩ := Finset.exists_max_image Finset.univ (fun u : V => (G.pos u).1) hne_s
  let S := Finset.univ.filter fun u : V => (G.pos u).1 = (G.pos v₁).1
  have hS_ne : S.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ v₁, rfl⟩⟩
  obtain ⟨v, hvS, hv₂⟩ := Finset.exists_max_image S (fun u : V => (G.pos u).2) hS_ne
  have hv_x : (G.pos v).1 = (G.pos v₁).1 := (Finset.mem_filter.mp hvS).2
  refine ⟨v, fun u => ?_⟩
  have hle : (G.pos u).1 ≤ (G.pos v).1 := hv_x ▸ hv₁ u (Finset.mem_univ u)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hv₂ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, heq.trans hv_x⟩)⟩

/-- Lexicographically rightmost vertex of `G` (given `Nonempty E`). -/
def rightmostVertex (hne : Nonempty E) : V :=
  Classical.choose (G.exists_rightmost_vertex ⟨G.src (Classical.choice hne)⟩)

lemma rightmostVertex_spec (hne : Nonempty E) (u : V) :
    (G.pos u).1 < (G.pos (G.rightmostVertex hne)).1 ∨
    ((G.pos u).1 = (G.pos (G.rightmostVertex hne)).1 ∧
      (G.pos u).2 ≤ (G.pos (G.rightmostVertex hne)).2) :=
  Classical.choose_spec (G.exists_rightmost_vertex ⟨G.src (Classical.choice hne)⟩) u

/-- At the rightmost vertex, every outgoing dart has `dartAngle d ∉ (-π/2, π/2]` (in particular
never equals `0`). -/
lemma rightmost_dartAngle_bounds (hne : Nonempty E) {d : E × Bool}
    (hd : G.dartVertex d = G.rightmostVertex hne) :
    G.dartAngle d ≤ -Real.pi / 2 ∨ Real.pi / 2 < G.dartAngle d := by
  have hspec := G.rightmostVertex_spec hne (G.dartTarget d)
  rw [← hd] at hspec
  have hne_v : G.dartTarget d ≠ G.dartVertex d := (G.dartVertex_ne_dartTarget d).symm
  have hvel_cond : (G.dartVel d).1 < 0 ∨ ((G.dartVel d).1 = 0 ∧ (G.dartVel d).2 < 0) := by
    unfold dartVel sub2
    rcases hspec with hlt | ⟨heq, hle⟩
    · exact Or.inl (by linarith)
    · right; refine ⟨by linarith, ?_⟩
      rcases lt_or_eq_of_le hle with hlt2 | heq2
      · linarith
      · exfalso; exact hne_v (G.pos_inj (Prod.ext heq heq2))
  have hu := unitTangent_eq_unitVec_tangentAngle (G.dartVel_ne_zero d)
  have hnorm : 0 < ‖vecToComplex (G.dartVel d)‖ :=
    norm_pos_iff.mpr (vecToComplex_ne_zero (G.dartVel_ne_zero d))
  have hcos : Real.cos (G.dartAngle d) = (G.dartVel d).1 / ‖vecToComplex (G.dartVel d)‖ := by
    have := congrArg Prod.fst hu; simpa [unitTangent, unitVec, dartAngle] using this.symm
  have hsin : Real.sin (G.dartAngle d) = (G.dartVel d).2 / ‖vecToComplex (G.dartVel d)‖ := by
    have := congrArg Prod.snd hu; simpa [unitTangent, unitVec, dartAngle] using this.symm
  have hmem : G.dartAngle d ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc _
  by_contra hnot; push Not at hnot
  rcases hvel_cond with hlt | ⟨hx0, hy0⟩
  · have hcos_neg : Real.cos (G.dartAngle d) < 0 := by rw [hcos]; exact div_neg_of_neg_of_pos hlt hnorm
    have hcos_nn : 0 ≤ Real.cos (G.dartAngle d) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, hnot.2⟩
    linarith
  · have hcos0 : Real.cos (G.dartAngle d) = 0 := by rw [hcos, hx0, zero_div]
    have hsin_neg : Real.sin (G.dartAngle d) < 0 := by rw [hsin]; exact div_neg_of_neg_of_pos hy0 hnorm
    have hsin_nn : 0 < Real.sin (G.dartAngle d) := by
      have hpos : Real.cos (G.dartAngle d) ≠ 0 ∨ G.dartAngle d = Real.pi / 2 := by
        rcases eq_or_lt_of_le hnot.2 with heq | hlt
        · exact Or.inr heq
        · left; exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
      rcases hpos with hc | heq
      · exact absurd hcos0 hc
      · rw [heq, Real.sin_pi_div_two]; norm_num
    linarith

/-- Existence of a dart at `rightmostVertex` whose empty CCW sector `(φ d, α d)` contains the
due-East ray (`0` or `2π`). -/
lemma exists_outerDart (hconn : G.IsConnected) (hne : Nonempty E) :
    ∃ d : E × Bool, G.dartTarget d = G.rightmostVertex hne ∧
      let θ₁ := G.dartAngle (G.α d)
      let θ₂ := G.dartAngle (G.φ d)
      let Δθ := if θ₂ < θ₁ then θ₁ - θ₂ else θ₁ - θ₂ + 2 * Real.pi
      (0 : ℝ) ∈ Set.Ioo θ₂ (θ₂ + Δθ) ∨ (2 * Real.pi : ℝ) ∈ Set.Ioo θ₂ (θ₂ + Δθ) := by
  set v := G.rightmostVertex hne
  have hfib_ne : G.fiberList v ≠ [] := by
    obtain ⟨d₀, hd₀⟩ := (G.toEmbeddedGraph hconn hne).dartVertex_surjective v
    exact List.ne_nil_of_mem ((G.mem_fiberList_iff v d₀).mpr hd₀)
  have hnd := G.fiberList_nodup v
  have hpw := G.fiberList_pairwise_lt v
  -- Case 1: there exists a dart at `v` with positive angle (`> π/2`)
  by_cases hpos_ex : ∃ d₀ ∈ G.fiberList v, 0 < G.dartAngle d₀
  · -- Pick the FIRST element of `fiberList v` with `0 < G.dartAngle`
    have hidx_ex : ∃ i : ℕ, ∃ hi : i < (G.fiberList v).length, 0 < G.dartAngle ((G.fiberList v)[i]'hi) := by
      obtain ⟨d₀, hd₀, hgt⟩ := hpos_ex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd₀
      exact ⟨i, hi, hgt⟩
    classical
    let i := Nat.find hidx_ex
    have hi_spec := Nat.find_spec hidx_ex
    have hi : i < (G.fiberList v).length := hi_spec.1
    have hi_pos : 0 < G.dartAngle ((G.fiberList v)[i]'hi) := hi_spec.2
    let d₀ := (G.fiberList v)[i]'hi
    have hd₀_v : G.dartVertex d₀ = v := (G.mem_fiberList_iff v d₀).mp (List.getElem_mem hi)
    have hθ1_gt : Real.pi / 2 < G.dartAngle d₀ := by
      rcases G.rightmost_dartAngle_bounds hne hd₀_v with hle | hgt
      · linarith [Real.pi_pos]
      · exact hgt
    refine ⟨G.α d₀, by rw [G.dartTarget_α]; exact hd₀_v, ?_⟩
    have hαα : G.α (G.α d₀) = d₀ := by rcases d₀ with ⟨e, b⟩; cases b <;> rfl
    have hφ_eq : G.φ (G.α d₀) = G.σ d₀ := by change G.σ (G.α (G.α d₀)) = G.σ d₀; rw [hαα]
    dsimp only; rw [hαα, hφ_eq]
    by_cases hi0 : i = 0
    · -- All darts at `v` have angle `> π/2`, so `σ d₀` is the last element (`≥ d₀`), wrap-around contains `2π`!
      have hlast : G.σ d₀ = (G.fiberList v)[(G.fiberList v).length - 1]'(by omega) := by
        change cycleOfListInv (G.fiberList (G.dartVertex d₀)) d₀ = _
        rw [hd₀_v]; dsimp only [d₀]; rw [cycleOfListInv_getElem hnd i hi]
        simp [hi0]
      have hle : G.dartAngle d₀ ≤ G.dartAngle (G.σ d₀) := by
        rw [hlast]; dsimp only [d₀]
        by_cases hlen1 : (G.fiberList v).length = 1
        · have : (G.fiberList v).length - 1 = 0 := by omega
          simp [hi0, this]
        · exact (List.pairwise_iff_getElem.mp hpw i ((G.fiberList v).length - 1) hi (by omega)
            (by omega)).le
      have hnot_lt : ¬ (G.dartAngle (G.σ d₀) < G.dartAngle d₀) := not_lt.mpr hle
      rw [if_neg hnot_lt]
      have hmem2 : G.dartAngle (G.σ d₀) ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc _
      right; exact ⟨by linarith [hmem2.2, Real.pi_pos], by linarith [Real.pi_pos]⟩
    · -- `i > 0`: `σ d₀` is index `i - 1`, which by minimality of `i` has `angle ≤ 0` (hence `≤ -π/2`)!
      have hprev : G.σ d₀ = (G.fiberList v)[i - 1]'(by omega) := by
        change cycleOfListInv (G.fiberList (G.dartVertex d₀)) d₀ = _
        rw [hd₀_v]; dsimp only [d₀]; rw [cycleOfListInv_getElem hnd i hi]
        have hmod : (i + (G.fiberList v).length - 1) % (G.fiberList v).length = i - 1 := by
          rw [show i + (G.fiberList v).length - 1 = (i - 1) + (G.fiberList v).length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp [hmod]
      have hprev_le0 : G.dartAngle (G.σ d₀) ≤ 0 := by
        by_contra hgt; push Not at hgt
        have hmin := Nat.find_min hidx_ex (show i - 1 < i by omega)
        exact hmin ⟨by omega, hprev ▸ hgt⟩
      have hprev_v : G.dartVertex (G.σ d₀) = v := by rw [G.dartVertex_σ]; exact hd₀_v
      have hθ2_lt : G.dartAngle (G.σ d₀) ≤ -Real.pi / 2 := by
        rcases G.rightmost_dartAngle_bounds hne hprev_v with hle | hgt
        · exact hle
        · linarith [Real.pi_pos]
      rw [if_pos (by linarith [Real.pi_pos])]
      left; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · -- Case 2: NO dart at `v` has positive angle (all have `angle ≤ -π/2`), pick index `0`!
    push Not at hpos_ex
    have hlen_pos : 0 < (G.fiberList v).length := List.length_pos_of_ne_nil hfib_ne
    let d₀ := (G.fiberList v)[0]'hlen_pos
    have hd₀_v : G.dartVertex d₀ = v := (G.mem_fiberList_iff v d₀).mp (List.getElem_mem hlen_pos)
    refine ⟨G.α d₀, by rw [G.dartTarget_α]; exact hd₀_v, ?_⟩
    have hαα : G.α (G.α d₀) = d₀ := by rcases d₀ with ⟨e, b⟩; cases b <;> rfl
    have hφ_eq : G.φ (G.α d₀) = G.σ d₀ := by change G.σ (G.α (G.α d₀)) = G.σ d₀; rw [hαα]
    dsimp only; rw [hαα, hφ_eq]
    have hlast : G.σ d₀ = (G.fiberList v)[(G.fiberList v).length - 1]'(by omega) := by
      change cycleOfListInv (G.fiberList (G.dartVertex d₀)) d₀ = _
      rw [hd₀_v]; dsimp only [d₀]; rw [cycleOfListInv_getElem hnd 0 hlen_pos]; simp
    have hle : G.dartAngle d₀ ≤ G.dartAngle (G.σ d₀) := by
      rw [hlast]; dsimp only [d₀]
      by_cases hlen1 : (G.fiberList v).length = 1
      · have : (G.fiberList v).length - 1 = 0 := by omega
        simp [this]
      · exact (List.pairwise_iff_getElem.mp hpw 0 ((G.fiberList v).length - 1) hlen_pos (by omega)
          (by omega)).le
    rw [if_neg (not_lt.mpr hle)]
    have hprev_v : G.dartVertex (G.σ d₀) = v := by rw [G.dartVertex_σ]; exact hd₀_v
    have hθ2_le : G.dartAngle (G.σ d₀) ≤ -Real.pi / 2 := by
      rcases G.rightmost_dartAngle_bounds hne hprev_v with hle2 | hgt2
      · exact hle2
      · linarith [hpos_ex (G.σ d₀) ((G.mem_fiberList_iff v _).mpr hprev_v), Real.pi_pos]
    have hθ1_gt : -Real.pi < G.dartAngle d₀ := (tangentAngle_mem_Ioc _).1
    left; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Canonical outer dart at `rightmostVertex`. -/
def outerDart (hconn : G.IsConnected) (hne : Nonempty E) : E × Bool :=
  Classical.choose (G.exists_outerDart hconn hne)

/-- Canonical outer (unbounded) face of a connected `StraightLineGraph`. -/
def outerFace (hconn : G.IsConnected) (hne : Nonempty E) : G.Face :=
  permOrbitMk G.φ (G.outerDart hconn hne)

/-- Canonical point strictly to the right of every vertex of `G`. -/
def eastPt (hne : Nonempty E) : ℝ × ℝ :=
  add2 (G.pos (G.rightmostVertex hne)) (1, 0)

lemma eastPt_gt_all_x (hne : Nonempty E) (v : V) : (G.pos v).1 < (G.eastPt hne).1 := by
  unfold eastPt add2
  rcases G.rightmostVertex_spec hne v with hlt | ⟨heq, _⟩ <;> linarith

lemma faceWind_eastPt_eq_zero (hne : Nonempty E) (g : G.Face) :
    G.faceWind g (G.eastPt hne) = 0 := by
  obtain ⟨d, rfl⟩ := permOrbitMk_surjective G.φ g
  rw [G.faceWind_eq_walkWind_orbitList]
  refine walkWind_eq_zero_of_lt_x fun s hs => ?_
  rcases List.mem_map.mp hs with ⟨d', _, rfl⟩
  exact ⟨G.eastPt_gt_all_x hne _, G.eastPt_gt_all_x hne _⟩

/-- Every point strictly in the open right half-plane `{ q | q.1 > (pos v_max).1 }` misses
`G.graphImage`. -/
lemma notMem_graphImage_of_gt_rightmost (hne : Nonempty E) {q : ℝ × ℝ}
    (hq : (G.pos (G.rightmostVertex hne)).1 < q.1) : q ∉ G.graphImage := by
  intro hm
  rcases Set.mem_iUnion.mp hm with ⟨e, ⟨t, ht, hteq⟩⟩
  have hx1 : (G.pos (G.src e)).1 ≤ (G.pos (G.rightmostVertex hne)).1 := by
    rcases G.rightmostVertex_spec hne (G.src e) with h | ⟨h, _⟩ <;> linarith
  have hx2 : (G.pos (G.tgt e)).1 ≤ (G.pos (G.rightmostVertex hne)).1 := by
    rcases G.rightmostVertex_spec hne (G.tgt e) with h | ⟨h, _⟩ <;> linarith
  have hq1 : q.1 = (1 - t) * (G.pos (G.src e)).1 + t * (G.pos (G.tgt e)).1 :=
    (congrArg Prod.fst hteq).symm
  nlinarith [ht.1, ht.2]

/-- The outer dart's left-offset point is connected to `G.eastPt hne` in `ℝ² \ G.graphImage`. -/
theorem polyPath_outerDart_east (hconn : G.IsConnected) (hne : Nonempty E) :
    G.PolyPathDisjoint (G.dartLeftPt (G.outerDart hconn hne)) (G.eastPt hne) := by
  set d := G.outerDart hconn hne
  set v := G.rightmostVertex hne
  obtain ⟨hv_eq, heast_in⟩ := Classical.choose_spec (G.exists_outerDart hconn hne)
  change G.dartTarget d = v at hv_eq
  obtain ⟨r, hr, hsep, hlen⟩ := G.exists_vertex_ball v
  obtain ⟨hΔ_pos, hΔ_le, hu_eq, hempty⟩ := G.empty_sector_of_φ d
  set θ₁ := G.dartAngle (G.α d)
  set θ₂ := G.dartAngle (G.φ d)
  set Δθ := if θ₂ < θ₁ then θ₁ - θ₂ else θ₁ - θ₂ + 2 * Real.pi
  -- Choose `γ_east ∈ {0, 2π}` lying strictly in `(θ₂, θ₂ + Δθ)`
  have hex_γ : ∃ γ : ℝ, unitVec γ = (1, 0) ∧ γ ∈ Set.Ioo θ₂ (θ₂ + Δθ) := by
    rcases heast_in with h0 | h2pi
    · exact ⟨0, by simp [unitVec], h0⟩
    · exact ⟨2 * Real.pi, by simp [unitVec, Real.cos_two_pi, Real.sin_two_pi], h2pi⟩
  obtain ⟨γ, hγ_u, hγ_in⟩ := hex_γ
  let α₀ := min (min ((θ₂ + Δθ - γ) / 4) (Δθ / 8)) (Real.pi / 8)
  have hα0_pos : 0 < α₀ := lt_min (lt_min (by linarith [hγ_in.2]) (by positivity)) (by positivity)
  have hα0_lt : α₀ < Real.pi / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hα0_le_gap : α₀ ≤ (θ₂ + Δθ - γ) / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hα0_le_Δ : α₀ ≤ Δθ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hlen_d : r < G.dartLen d / 4 := by
    have h := hlen (G.α d) (by rw [G.dartVertex_α, hv_eq])
    have heq : G.dartLen (G.α d) = G.dartLen d := by
      have hvel : G.dartVel (G.α d) = (-(G.dartVel d).1, -(G.dartVel d).2) := by
        unfold dartVel; rw [G.dartVertex_α, G.dartTarget_α]; unfold sub2; ext <;> ring
      have hvc : vecToComplex (G.dartVel (G.α d)) = -vecToComplex (G.dartVel d) := by
        rw [hvel]; apply Complex.ext <;> simp [vecToComplex]
      unfold dartLen; rw [hvc, norm_neg]
    rwa [heq] at h
  -- Path 1: `dartLeftPt d` → `pos v + r unitVec (θ₁ - α₀)`
  have p1 := G.polyPath_dartLeftPt_to_end_sector d hr hlen_d (hv_eq.symm ▸ hsep) hα0_pos hα0_lt
    fun d' hd' k => by
      by_cases heq : G.dartAngle d' + 2 * Real.pi * k = θ₁
      · exact Or.inr heq
      · left; intro hm
        by_cases hlt : θ₂ < θ₁
        · have hΔ : Δθ = θ₁ - θ₂ := if_pos hlt
          exact hempty d' hd' k ⟨by linarith [hm.1, hα0_le_Δ, hΔ],
            lt_of_le_of_ne (by linarith [hm.2, hΔ]) (fun h => heq (by linarith [hΔ]))⟩
        · have hΔ : Δθ = θ₁ - θ₂ + 2 * Real.pi := if_neg hlt
          have hk' := hempty d' hd' (k + 1)
          apply hk'; push_cast
          exact ⟨by linarith [hm.1, hα0_le_Δ, hΔ],
            lt_of_le_of_ne (by linarith [hm.2, hΔ]) (fun h => heq (by linarith [hΔ]))⟩
  rw [hv_eq] at p1
  -- Path 2: `pos v + r unitVec γ` → `pos v + r unitVec (θ₂ + Δθ - α₀)` (= `pos v + r unitVec (θ₁ - α₀)`)
  have p2 := G.polyPath_sector_arc hr hsep (α := γ) (β := θ₂ + Δθ - α₀)
    (by linarith [hγ_in.2, hα0_le_gap]) (by linarith [hγ_in.1, hΔ_le])
    fun d' hd' k hm => hempty d' (hv_eq.symm ▸ hd') k ⟨by linarith [hγ_in.1, hm.1], by linarith [hm.2]⟩
  have hQ_eq : unitVec (θ₂ + Δθ - α₀) = unitVec (θ₁ - α₀) := by
    by_cases hlt : θ₂ < θ₁
    · have hΔ : Δθ = θ₁ - θ₂ := if_pos hlt; rw [hΔ]; congr 1; ring
    · have hΔ : Δθ = θ₁ - θ₂ + 2 * Real.pi := if_neg hlt
      have : θ₂ + Δθ - α₀ = (θ₁ - α₀) + 2 * Real.pi * (1 : ℤ) := by rw [hΔ]; push_cast; ring
      rw [this, unitVec_add_two_pi_mul_int]
  rw [hQ_eq, hγ_u] at p2
  -- Path 3: horizontal segment from `pos v + (r, 0)` to `eastPt = pos v + (1, 0)`
  have p3 : G.PolyPathDisjoint (add2 (G.pos v) (smul2 r (1, 0))) (G.eastPt hne) := by
    refine PolyPathDisjoint.seg ?_
    rw [Set.disjoint_left]; rintro q hq ⟨t, ht, rfl⟩
    refine G.notMem_graphImage_of_gt_rightmost hne ?_ hq
    unfold segPos eastPt add2 smul2; simp only [mul_one]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · nlinarith [ht.2]
  exact (p1.trans (G.polyPathDisjoint_symm p2)).trans p3

lemma faceWind_outerDart_eq_zero (hconn : G.IsConnected) (hne : Nonempty E) (g : G.Face) :
    G.faceWind g (G.dartLeftPt (G.outerDart hconn hne)) = 0 := by
  rw [G.faceWind_eq_of_polyPathDisjoint g (G.polyPath_outerDart_east hconn hne)]
  exact G.faceWind_eastPt_eq_zero hne g

/-! ### 2. Exact Face-Winding Matrix and Non-Bridge Face Separation -/

open Classical in
/-- **Exact Face-Winding Matrix Theorem:**
for EVERY connected `StraightLineGraph V E` with `Nonempty E`, EVERY face `g : G.Face`, and EVERY
dart `d : E × Bool`:
`G.faceWind g (G.dartLeftPt d) = δ_{g, permOrbitMk G.φ d} - δ_{g, G.outerFace hconn hne}`. -/
theorem faceWind_dartLeftPt_eq (hconn : G.IsConnected) (hne : Nonempty E)
    (g : G.Face) (d : E × Bool) :
    G.faceWind g (G.dartLeftPt d) =
      (if g = permOrbitMk G.φ d then (1 : ℤ) else 0) -
      (if g = G.outerFace hconn hne then (1 : ℤ) else 0) := by
  let c : E × Bool → ℤ := fun x =>
    G.faceWind g (G.dartLeftPt x) - (if g = permOrbitMk G.φ x then (1 : ℤ) else 0)
  have hc_α : ∀ x : E × Bool, c (G.α x) = c x := by
    intro x; dsimp only [c]
    have h := G.faceWind_dartLeftPt_sub_α g x; linarith
  have hc_φ : ∀ x : E × Bool, c (G.φ x) = c x := by
    intro x; dsimp only [c]
    rw [G.faceWind_dartLeftPt_φ g x, permOrbitMk_apply]
  have hc_σ : ∀ x : E × Bool, c (G.σ x) = c x := by
    intro x
    have hσα : G.σ x = G.φ (G.α x) := by
      change G.σ x = G.σ (G.α (G.α x))
      have hαα : G.α (G.α x) = x := by rcases x with ⟨e, b⟩; cases b <;> rfl
      rw [hαα]
    rw [hσα, hc_φ, hc_α]
  have hreach := (G.toEmbeddedGraph hconn hne).dartConnected (G.outerDart hconn hne) d
  rw [G.toEmbeddedGraph_α hconn hne, G.toEmbeddedGraph_σ hconn hne] at hreach
  have hc_eq : c d = c (G.outerDart hconn hne) := by
    induction hreach with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with rfl | rfl
      · exact (hc_α _).trans ih
      · exact (hc_σ _).trans ih
  dsimp only [c] at hc_eq
  rw [G.faceWind_outerDart_eq_zero hconn hne g] at hc_eq
  change G.faceWind g (G.dartLeftPt d) - (if g = permOrbitMk G.φ d then 1 else 0) =
    0 - (if g = G.outerFace hconn hne then 1 else 0) at hc_eq
  linarith

/-- **Non-Bridge Face Separation Theorem:**
if `G.tgt e₀` can reach `G.src e₀` using only edges `e ≠ e₀`, then the two sides `(e₀, true)` and
`(e₀, false)` of `e₀` lie in strictly distinct `φ`-orbits. -/
theorem face_ne_of_nonBridge (e₀ : E)
    (hreach : Relation.ReflTransGen
      (fun x y : V => ∃ e : E, e ≠ e₀ ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y)))
      (G.tgt e₀) (G.src e₀)) :
    permOrbitMk G.φ (e₀, true) ≠ permOrbitMk G.φ (e₀, false) := by
  -- Extract a dart walk `W_rest` from `G.tgt e₀` to `G.src e₀` avoiding `e₀`
  have hex_walk : ∀ v : V,
      Relation.ReflTransGen
        (fun x y : V => ∃ e : E, e ≠ e₀ ∧ ((G.src e = x ∧ G.tgt e = y) ∨ (G.tgt e = x ∧ G.src e = y)))
        (G.tgt e₀) v →
      ∃ L : List (E × Bool), (∀ d ∈ L, d.1 ≠ e₀) ∧
        (L = [] → G.tgt e₀ = v) ∧
        (∀ h : L ≠ [], G.dartVertex (L.head h) = G.tgt e₀ ∧ G.dartTarget (L.getLast h) = v) ∧
        (∀ i : ℕ, (hi : i + 1 < L.length) → G.dartTarget (L[i]'(by omega)) = G.dartVertex (L[i + 1]'hi)) := by
    intro v hr
    induction hr with
    | refl => exact ⟨[], fun _ h => absurd h List.not_mem_nil, fun _ => rfl,
        fun h => absurd rfl h, fun _ hi => by simp at hi⟩
    | @tail b c _ hstep ih =>
      obtain ⟨L, hne, hnil, hhead, hchain⟩ := ih
      rcases hstep with ⟨e, he_ne, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩
      · let d : E × Bool := (e, true)
        refine ⟨L ++ [d], ?_, by simp, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hxL | hx1
          · exact hne x hxL
          · rw [List.mem_singleton.mp hx1]; exact he_ne
        · intro _
          refine ⟨?_, by simp [d, dartTarget, ht]⟩
          cases L with
          | nil => simp [d, dartVertex, hs, hnil rfl]
          | cons y ys => simpa using (hhead (List.cons_ne_nil y ys)).1
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hchain i hlt
          · have hi_eq : i + 1 = L.length := by omega
            have hL_ne : L ≠ [] := by intro h0; subst h0; simp at hi_eq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hlast : L[i]'(by omega) = L.getLast hL_ne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [hlast, (hhead hL_ne).2]
            simp [hi_eq, d, dartVertex, hs]
      · let d : E × Bool := (e, false)
        refine ⟨L ++ [d], ?_, by simp, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with hxL | hx1
          · exact hne x hxL
          · rw [List.mem_singleton.mp hx1]; exact he_ne
        · intro _
          refine ⟨?_, by simp [d, dartTarget, hs]⟩
          cases L with
          | nil => simp [d, dartVertex, ht, hnil rfl]
          | cons y ys => simpa using (hhead (List.cons_ne_nil y ys)).1
        · intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < L.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hchain i hlt
          · have hi_eq : i + 1 = L.length := by omega
            have hL_ne : L ≠ [] := by intro h0; subst h0; simp at hi_eq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have hlast : L[i]'(by omega) = L.getLast hL_ne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [hlast, (hhead hL_ne).2]
            simp [hi_eq, d, dartVertex, ht]
  obtain ⟨L, hL_ne_e0, hL_nil, hL_ends, hL_chain⟩ := hex_walk (G.src e₀) hreach
  have hL_nonempty : L ≠ [] := fun h0 => (G.src_ne_tgt e₀).symm (hL_nil h0)
  let C : List (E × Bool) := (e₀, true) :: L
  let W := C.map G.dartSeg
  have hW_closed : IsClosedSegWalk W := by
    intro i hi
    have hi' : i < L.length + 1 := by simpa [W, C] using hi
    simp only [W, C, List.getElem_map, List.length_map, List.length_cons, dartSeg]
    by_cases hi0 : i = 0
    · subst hi0
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hL_nonempty
      have hmod : 1 % (L.length + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      simp only [zero_add, hmod, List.getElem_cons_zero, List.getElem_cons_succ]
      have hhd := (hL_ends hL_nonempty).1
      rw [List.head_eq_getElem_zero] at hhd
      change G.pos (G.tgt e₀) = G.pos (G.dartVertex (L[0]'hpos)); rw [hhd]
    · by_cases hlast : i = L.length
      · subst hlast
        have hpos : 0 < L.length := List.length_pos_of_ne_nil hL_nonempty
        have hmod : (L.length + 1) % (L.length + 1) = 0 := Nat.mod_self _
        simp only [hmod, List.getElem_cons_zero]
        have hget : ((e₀, true) :: L)[L.length]'(by simp) = L[L.length - 1]'(by omega) := by
          cases L with | nil => exact absurd rfl hL_nonempty | cons y ys => simp
        rw [hget]
        have hgl := (hL_ends hL_nonempty).2
        rw [List.getLast_eq_getElem] at hgl
        change G.pos (G.dartTarget (L[L.length - 1]'(by omega))) = G.pos (G.src e₀); rw [hgl]
      · have hmod : (i + 1) % (L.length + 1) = i + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
        have hget1 : ((e₀, true) :: L)[i]'(by simp; omega) = L[i - 1]'(by omega) := by
          cases i with | zero => omega | succ k => simp
        have hget2 : ((e₀, true) :: L)[i + 1]'(by simp; omega) = L[i]'(by omega) := by simp
        rw [hget1, hget2]
        have hc := hL_chain (i - 1) (by omega)
        simp only [show i - 1 + 1 = i by omega] at hc
        rw [hc]
  -- Evaluate `walkWind W` at `p = dartLeftPt (e₀, true)` and `p₀ = dartLeftPt (e₀, false)`
  set d := (e₀, true)
  set p := G.dartLeftPt d
  set p₀ := G.dartLeftPt (G.α d)
  set ε := G.dartEps d
  have hε : 0 < ε := G.dartEps_pos d
  have hp0_eq : p₀ = G.leftOffset d (-ε) := by
    unfold p₀ dartLeftPt leftOffset; rw [G.dartEps_α, G.dartMid_α, G.leftNormal_α]
    unfold add2 smul2; ext <;> ring
  have hdisj_L : ∀ x ∈ L, Disjoint (closedSeg (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x))) (closedSeg p₀ p) := by
    intro x hx
    rw [G.closedSeg_dartSeg x, hp0_eq]
    exact G.closedSeg_leftOffset_disjoint_other (by rw [abs_neg, abs_of_pos hε])
      (by rw [abs_of_pos hε]) (hL_ne_e0 x hx)
  have hjump_d : segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p -
      segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p₀ =
      stripPot p₀ p (G.pos (G.dartVertex d)) - stripPot p₀ p (G.pos (G.dartTarget d)) + 1 := by
    have hlen := G.dartLen_pos d
    have hcl := G.cross2_dartVel_leftNormal d
    unfold dartVel sub2 cross2 at hcl
    have h1 : cross2 (G.dartVel d) (sub2 p₀ (G.pos (G.dartVertex d))) = -ε * G.dartLen d := by
      rw [hp0_eq]; unfold leftOffset dartMid segPos add2 smul2 dartVel sub2 cross2; nlinarith
    have h2 : cross2 (G.dartVel d) (sub2 p (G.pos (G.dartVertex d))) = ε * G.dartLen d := by
      change cross2 (G.dartVel d) (sub2 (G.leftOffset d ε) (G.pos (G.dartVertex d))) = _
      unfold leftOffset dartMid segPos add2 smul2 dartVel sub2 cross2; nlinarith
    have h3 : cross2 (sub2 p p₀) (sub2 (G.pos (G.dartVertex d)) p₀) = ε * G.dartLen d := by
      rw [hp0_eq]; change cross2 (sub2 (G.leftOffset d ε) (G.leftOffset d (-ε))) _ = _
      unfold leftOffset dartMid segPos add2 smul2 sub2 cross2; nlinarith
    have h4 : cross2 (sub2 p p₀) (sub2 (G.pos (G.dartTarget d)) p₀) = -ε * G.dartLen d := by
      rw [hp0_eq]; change cross2 (sub2 (G.leftOffset d ε) (G.leftOffset d (-ε))) _ = _
      unfold leftOffset dartMid segPos add2 smul2 sub2 cross2; nlinarith
    exact segWind_sub_of_cross_rtl (by change cross2 (G.dartVel d) _ < 0; rw [h1]; nlinarith)
      (by change 0 < cross2 (G.dartVel d) _; rw [h2]; nlinarith)
      (by rw [h3]; nlinarith) (by rw [h4]; nlinarith)
  have hL_diff : walkWind (L.map G.dartSeg) p - walkWind (L.map G.dartSeg) p₀ =
      (L.map fun x => stripPot p₀ p (G.pos (G.dartVertex x)) -
        stripPot p₀ p (G.pos (G.dartTarget x))).sum := by
    clear hW_closed hL_ne_e0 hL_nil hL_ends hL_chain hL_nonempty hjump_d
    induction L with
    | nil => simp [walkWind]
    | cons x xs ih =>
      simp only [List.map_cons, walkWind, List.sum_cons, dartSeg] at ih ⊢
      have h1 := segWind_sub_of_disjoint (hdisj_L x List.mem_cons_self)
      have h2 := ih (fun y hy => hdisj_L y (List.mem_cons_of_mem x hy))
      linarith
  have htel : (W.map fun s => stripPot p₀ p s.1 - stripPot p₀ p s.2).sum = 0 := by
    have h0 := sum_sub_eq_zero_of_isClosedSegWalk hW_closed (fun v => -stripPot p₀ p v)
    have hrew : (W.map fun s => stripPot p₀ p s.1 - stripPot p₀ p s.2) =
        W.map (fun s => -stripPot p₀ p s.2 - -stripPot p₀ p s.1) :=
      List.map_congr_left fun s _ => by ring
    rw [hrew, h0]
  have hdiff1 : walkWind W p - walkWind W p₀ = 1 := by
    have hW_cons : walkWind W p - walkWind W p₀ =
        (segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p -
         segWind (G.pos (G.dartVertex d)) (G.pos (G.dartTarget d)) p₀) +
        (walkWind (L.map G.dartSeg) p - walkWind (L.map G.dartSeg) p₀) := by
      simp only [W, C, List.map_cons, walkWind, List.sum_cons, dartSeg]; ring
    have htel' : (stripPot p₀ p (G.pos (G.dartVertex d)) - stripPot p₀ p (G.pos (G.dartTarget d))) +
        (L.map fun x => stripPot p₀ p (G.pos (G.dartVertex x)) -
          stripPot p₀ p (G.pos (G.dartTarget x))).sum = 0 := by
      simpa only [W, C, List.map_cons, List.map_map, List.sum_cons, Function.comp_def, dartSeg] using htel
    linarith
  -- Now assume for contradiction `(e₀, true)` and `(e₀, false)` are in the same `φ`-orbit
  intro hsame
  have hpr : permReach G.φ d (G.α d) := (permOrbitMk_eq_iff G.φ).mp hsame
  have hpath : G.PolyPathDisjoint p p₀ := G.polyPath_dartLeftPt_of_permReach hpr
  have hsub : ∀ s ∈ W, closedSeg s.1 s.2 ⊆ G.graphImage := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨x, _, rfl⟩
    change closedSeg (G.pos (G.dartVertex x)) (G.pos (G.dartTarget x)) ⊆ G.graphImage
    rw [G.closedSeg_dartSeg x]
    exact Set.subset_iUnion (fun e => closedSeg (G.pos (G.src e)) (G.pos (G.tgt e))) x.1
  have heq := G.walkWind_eq_of_polyPathDisjoint hW_closed hsub hpath
  linarith

end StraightLineGraph

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
