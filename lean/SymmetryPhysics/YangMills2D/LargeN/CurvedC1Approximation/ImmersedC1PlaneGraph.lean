/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1Arcs

/-!
# Intrinsic Embedded Plane Graph and Rotation System of a Generic Immersed `C¹` Loop

For EVERY `γ : GenericImmersedC1Loop` with `K = γ.crossings.length ≥ 1` transverse self-crossings,
constructs directly from `γ` (with zero hand-supplied graph or rotation-system data):
1. The intrinsic `EmbeddedPiecewiseC1Graph (Fin K) (Fin (2 K))` (`γ.toPlaneGraph hne`) with
   vertices at the `K` crossing points and edges along the `2 K` curved regular `C¹` arcs.
2. The exact 4-cycle rotation `σ` at every crossing vertex (`toPlaneGraph_σ_at_crossing`),
   determined purely by the sign of `cross2 (vel c.1) (vel c.2)`.
3. The canonical closed loop walk `γ.canonicalWalk hne` traversing all `2 K` curved arcs in order.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

namespace GenericImmersedC1Loop

variable (γ : GenericImmersedC1Loop)

/-- Intrinsic embedded piecewise-`C¹` plane graph of `γ` with `K` crossing vertices and `2 K`
curved `C¹` arcs. -/
def toPlaneGraph (hne : γ.crossings ≠ []) :
    EmbeddedPiecewiseC1Graph (Fin γ.crossings.length) (Fin (2 * γ.crossings.length)) where
  nonempty_edges := ⟨⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩⟩
  vertexPos v := γ.pos (γ.crossings[v.1]'v.2).1
  vertexPos_inj u v hpeq := by
    by_contra hne_uv
    have hu := γ.crossings_spec _ (List.getElem_mem u.2)
    have hv := γ.crossings_spec _ (List.getElem_mem v.2)
    have ht_ne : (γ.crossings[u.1]'u.2).1 ≠ (γ.crossings[v.1]'v.2).1 := fun h =>
      hne_uv (List.nodup_iff_injective_getElem.mp γ.crossings_nodup
        (γ.crossings_fst_inj (List.getElem_mem u.2) (List.getElem_mem v.2) h))
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · have hc := γ.selfIntersections_complete hu.1 hlt (hv.2.1.trans hv.2.2.1) hpeq
      exact γ.crossings_fst_ne_snd (List.getElem_mem v.2) hc rfl
    · have hc := γ.selfIntersections_complete hv.1 hgt (hu.2.1.trans hu.2.2.1) hpeq.symm
      exact γ.crossings_fst_ne_snd (List.getElem_mem u.2) hc rfl
  src r := γ.crossingIdx r
  tgt r := γ.crossingIdx (finNext (by have := List.length_pos_of_ne_nil hne; omega) r)
  arc r := γ.arcOfIdx hne r
  arc_src r := by
    change γ.pos (γ.tau r + 0 * _) = _; rw [zero_mul, add_zero]; exact γ.pos_tau_eq_crossing r
  arc_tgt r := by
    change γ.pos (γ.tau r + 1 * (γ.tauNext hne r - γ.tau r)) = _
    rw [one_mul, add_sub_cancel, γ.tauNext_pos hne r]; exact γ.pos_tau_eq_crossing _
  arc_interiors_disjoint {r₁ r₂} hne_r s₁ hs₁ s₂ hs₂ hpeq := by
    have hL₁ : 0 < γ.tauNext hne r₁ - γ.tau r₁ := sub_pos.mpr (γ.tau_lt_tauNext hne r₁)
    have hL₂ : 0 < γ.tauNext hne r₂ - γ.tau r₂ := sub_pos.mpr (γ.tau_lt_tauNext hne r₂)
    set u₁ := γ.tau r₁ + s₁ * (γ.tauNext hne r₁ - γ.tau r₁)
    set u₂ := γ.tau r₂ + s₂ * (γ.tauNext hne r₂ - γ.tau r₂)
    have hu₁ : u₁ ∈ Set.Ioo (γ.tau r₁) (γ.tauNext hne r₁) :=
      ⟨by dsimp only [u₁]; nlinarith only [hs₁.1, hL₁], by dsimp only [u₁]; nlinarith only [hs₁.2, hL₁]⟩
    have hu₂ : u₂ ∈ Set.Ioo (γ.tau r₂) (γ.tauNext hne r₂) :=
      ⟨by dsimp only [u₂]; nlinarith only [hs₂.1, hL₂], by dsimp only [u₂]; nlinarith only [hs₂.2, hL₂]⟩
    have hfr_ne : Int.fract u₁ ≠ Int.fract u₂ := by
      intro hfeq
      -- Both `u₁` and `u₂` lie in disjoint open arcs modulo `1` since `r₁ ≠ r₂`!
      have hmem_int : ∀ (r : Fin (2 * γ.crossings.length)) (u : ℝ),
          u ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) →
          (if h : r.1 + 1 < 2 * γ.crossings.length then
            Int.fract u ∈ Set.Ioo (γ.tau r) (γ.tau ⟨r.1 + 1, h⟩)
          else
            γ.tau r < Int.fract u ∨ Int.fract u < γ.tau ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩) := by
        intro r u hu
        unfold tauNext at hu
        split_ifs with h
        · rw [dif_pos h] at hu
          rw [Int.fract_eq_self.mpr ⟨(γ.tau_mem_Ico r).1.trans hu.1.le, hu.2.trans (γ.tau_mem_Ico ⟨r.1 + 1, h⟩).2⟩]
          exact hu
        · rw [dif_neg h] at hu
          by_cases hu1 : u < 1
          · left; rw [Int.fract_eq_self.mpr ⟨(γ.tau_mem_Ico r).1.trans hu.1.le, hu1⟩]; exact hu.1
          · push Not at hu1; right
            have hu2 : u < 2 := by linarith only [hu.2, (γ.tau_mem_Ico ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩).2]
            have hfl : ⌊u⌋ = 1 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hu1, by exact_mod_cast hu2⟩
            simp only [Int.fract, hfl, Int.cast_one]; linarith only [hu.2]
      have h1 := hmem_int r₁ u₁ hu₁; have h2 := hmem_int r₂ u₂ hu₂
      rw [hfeq] at h1
      have hr1_lt := r₁.2; have hr2_lt := r₂.2
      split_ifs at h1 h2 with hc1 hc2 hc2
      · rcases lt_or_gt_of_ne (fun h => hne_r (Fin.ext h)) with hlt | hgt
        · have hle : γ.tau ⟨r₁.1 + 1, hc1⟩ ≤ γ.tau r₂ := γ.tau_strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
          linarith only [h1.2, h2.1, hle]
        · have hle : γ.tau ⟨r₂.1 + 1, hc2⟩ ≤ γ.tau r₁ := γ.tau_strictMono.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
          linarith only [h2.2, h1.1, hle]
      · rcases h2 with h2a | h2b
        · have hle : γ.tau ⟨r₁.1 + 1, hc1⟩ ≤ γ.tau r₂ := γ.tau_strictMono.monotone (Fin.le_def.mpr (by omega))
          linarith only [h1.2, h2a, hle]
        · have hle : γ.tau ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩ ≤ γ.tau r₁ :=
            γ.tau_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _))
          linarith only [h1.1, h2b, hle]
      · rcases h1 with h1a | h1b
        · have hle : γ.tau ⟨r₂.1 + 1, hc2⟩ ≤ γ.tau r₁ := γ.tau_strictMono.monotone (Fin.le_def.mpr (by omega))
          linarith only [h2.2, h1a, hle]
        · have hle : γ.tau ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩ ≤ γ.tau r₂ :=
            γ.tau_strictMono.monotone (Fin.le_def.mpr (Nat.zero_le _))
          linarith only [h2.1, h1b, hle]
      · exact hne_r (Fin.ext (by omega))
    have hpos_fr : γ.pos (Int.fract u₁) = γ.pos (Int.fract u₂) := by
      have h1 : γ.pos u₁ = γ.pos (Int.fract u₁) := by
        conv_lhs => rw [show u₁ = Int.fract u₁ + (⌊u₁⌋ : ℤ) by linarith [Int.fract_add_floor u₁]]
        exact γ.pos_add_int _ _
      have h2 : γ.pos u₂ = γ.pos (Int.fract u₂) := by
        conv_lhs => rw [show u₂ = Int.fract u₂ + (⌊u₂⌋ : ℤ) by linarith [Int.fract_add_floor u₂]]
        exact γ.pos_add_int _ _
      rw [← h1, ← h2]; exact hpeq
    rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
    · exact γ.no_crossing_in_open_arc hne r₁ hu₁ ((γ.mem_crossingParams_iff _).mpr
        ⟨_, γ.selfIntersections_complete (Int.fract_nonneg _) hlt (Int.fract_lt_one _) hpos_fr, Or.inl rfl⟩)
    · exact γ.no_crossing_in_open_arc hne r₁ hu₁ ((γ.mem_crossingParams_iff _).mpr
        ⟨_, γ.selfIntersections_complete (Int.fract_nonneg _) hgt (Int.fract_lt_one _) hpos_fr.symm, Or.inr rfl⟩)
  arc_interior_disjoint_vertices r s hs v hpeq := by
    have hL : 0 < γ.tauNext hne r - γ.tau r := sub_pos.mpr (γ.tau_lt_tauNext hne r)
    set u := γ.tau r + s * (γ.tauNext hne r - γ.tau r)
    have hu : u ∈ Set.Ioo (γ.tau r) (γ.tauNext hne r) :=
      ⟨by dsimp only [u]; nlinarith only [hs.1, hL], by dsimp only [u]; nlinarith only [hs.2, hL]⟩
    have hv := γ.crossings_spec _ (List.getElem_mem v.2)
    have hfr_ne : Int.fract u ≠ (γ.crossings[v.1]'v.2).1 := fun h =>
      γ.no_crossing_in_open_arc hne r hu (h ▸ (γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem v.2, Or.inl rfl⟩)
    have hpos_fr : γ.pos (Int.fract u) = γ.pos (γ.crossings[v.1]'v.2).1 := by
      have h1 : γ.pos u = γ.pos (Int.fract u) := by
        conv_lhs => rw [show u = Int.fract u + (⌊u⌋ : ℤ) by linarith [Int.fract_add_floor u]]
        exact γ.pos_add_int _ _
      rw [← h1]; exact hpeq
    rcases lt_or_gt_of_ne hfr_ne with hlt | hgt
    · exact γ.no_crossing_in_open_arc hne r hu ((γ.mem_crossingParams_iff _).mpr
        ⟨_, γ.selfIntersections_complete (Int.fract_nonneg _) hlt (hv.2.1.trans hv.2.2.1) hpos_fr, Or.inl rfl⟩)
    · exact γ.no_crossing_in_open_arc hne r hu ((γ.mem_crossingParams_iff _).mpr
        ⟨_, γ.selfIntersections_complete hv.1 hgt (Int.fract_lt_one _) hpos_fr.symm, Or.inr rfl⟩)
  connected u v := by
    have hK : 0 < 2 * γ.crossings.length := by have := List.length_pos_of_ne_nil hne; omega
    let adj := fun x y : Fin γ.crossings.length =>
      ∃ e : Fin (2 * γ.crossings.length),
        (γ.crossingIdx e = x ∧ γ.crossingIdx (finNext hK e) = y) ∨
        (γ.crossingIdx (finNext hK e) = x ∧ γ.crossingIdx e = y)
    have hreach0 : ∀ k : ℕ, (hk : k < 2 * γ.crossings.length) →
        Relation.ReflTransGen adj (γ.crossingIdx ⟨0, hK⟩) (γ.crossingIdx ⟨k, hk⟩) := by
      intro k; induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro hk
        refine (ih (by omega)).tail ⟨⟨k, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
        congr 1; apply Fin.ext; simp [finNext, Nat.mod_eq_of_lt hk]
    have hsurj : ∀ w : Fin γ.crossings.length, ∃ r : Fin (2 * γ.crossings.length), γ.crossingIdx r = w := fun w =>
      ⟨γ.paramIdx ((γ.mem_crossingParams_iff _).mpr ⟨_, List.getElem_mem w.2, Or.inl rfl⟩),
        γ.eq_crossingIdx_of_tau_eq (Or.inl (γ.tau_paramIdx _))⟩
    obtain ⟨ru, hru⟩ := hsurj u; obtain ⟨rv, hrv⟩ := hsurj v
    have hsymm : ∀ a b, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := fun a b h => by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨e, h1 | h2⟩
        · exact Relation.ReflTransGen.head ⟨e, Or.inr ⟨h1.2, h1.1⟩⟩ ih
        · exact Relation.ReflTransGen.head ⟨e, Or.inl ⟨h2.2, h2.1⟩⟩ ih
    exact (hsymm _ _ (hru ▸ hreach0 ru.1 ru.2)).trans (hrv ▸ hreach0 rv.1 rv.2)
  transverse_crossings d₁ d₂ hv hne_d hut := by
    have hK : 0 < 2 * γ.crossings.length := by have := List.length_pos_of_ne_nil hne; omega
    -- Compute each dart's outgoing unit tangent in terms of `vel (τ r)` and `±1`.
    have hdart_ut : ∀ d : Fin (2 * γ.crossings.length) × Bool,
        let r := if d.2 then d.1 else finNext hK d.1
        unitTangent (if d.2 then (γ.arcOfIdx hne d.1).vel 0
          else (-((γ.arcOfIdx hne d.1).vel 1).1, -((γ.arcOfIdx hne d.1).vel 1).2)) =
        unitTangent (if d.2 then γ.vel (γ.tau r) else (-(γ.vel (γ.tau r)).1, -(γ.vel (γ.tau r)).2)) := by
      intro ⟨r, b⟩
      have hL : 0 < γ.tauNext hne r - γ.tau r := sub_pos.mpr (γ.tau_lt_tauNext hne r)
      cases b
      · dsimp only [arcOfIdx]; rw [one_mul, add_sub_cancel, γ.tauNext_vel hne r]
        have hrew : (-((γ.tauNext hne r - γ.tau r) * (γ.vel (γ.tau (finNext hK r))).1),
            -((γ.tauNext hne r - γ.tau r) * (γ.vel (γ.tau (finNext hK r))).2)) =
            smul2 (γ.tauNext hne r - γ.tau r) (-(γ.vel (γ.tau (finNext hK r))).1, -(γ.vel (γ.tau (finNext hK r))).2) := by
          unfold smul2; ext <;> ring
        rw [hrew]; exact unitTangent_scale_pos hL _
      · dsimp only [arcOfIdx]; rw [zero_mul, add_zero]
        exact unitTangent_scale_pos hL (γ.vel (γ.tau r))
    rw [hdart_ut d₁, hdart_ut d₂] at hut
    set r₁ := if d₁.2 then d₁.1 else finNext hK d₁.1
    set r₂ := if d₂.2 then d₂.1 else finNext hK d₂.1
    have hv_eq : γ.crossingIdx r₁ = γ.crossingIdx r₂ := by
      rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; cases b₁ <;> cases b₂ <;> exact hv
    have hr_ne_or_b : r₁ = r₂ → d₁.2 ≠ d₂.2 := fun hreq hbeq => by
      rcases d₁ with ⟨e₁, b₁⟩; rcases d₂ with ⟨e₂, b₂⟩; dsimp only [r₁, r₂] at hreq hbeq; subst hbeq
      cases b₁
      · exact hne_d (Prod.ext (by have := congrArg (finPrev hK) hreq; simpa [finPrev_finNext] using this) rfl)
      · exact hne_d (Prod.ext hreq rfl)
    by_cases hreq : r₁ = r₂
    · have hbn : d₁.2 ≠ d₂.2 := hr_ne_or_b hreq
      rw [hreq] at hut
      have hne0 : γ.vel (γ.tau r₂) ≠ (0, 0) := γ.vel_ne_zero _
      have hneg_ne : unitTangent (γ.vel (γ.tau r₂)) ≠ unitTangent (-(γ.vel (γ.tau r₂)).1, -(γ.vel (γ.tau r₂)).2) := by
        intro h
        have hvc : vecToComplex (-(γ.vel (γ.tau r₂)).1, -(γ.vel (γ.tau r₂)).2) = -vecToComplex (γ.vel (γ.tau r₂)) := by
          apply Complex.ext <;> simp [vecToComplex]
        have hneg_ut : unitTangent (-(γ.vel (γ.tau r₂)).1, -(γ.vel (γ.tau r₂)).2) =
            (-(unitTangent (γ.vel (γ.tau r₂))).1, -(unitTangent (γ.vel (γ.tau r₂))).2) := by
          unfold unitTangent; rw [hvc, norm_neg]; ext <;> ring
        rw [hneg_ut] at h
        have h1 : (unitTangent (γ.vel (γ.tau r₂))).1 = 0 := by linarith only [congrArg Prod.fst h]
        have h2 : (unitTangent (γ.vel (γ.tau r₂))).2 = 0 := by linarith only [congrArg Prod.snd h]
        have hzn : ‖vecToComplex (γ.vel (γ.tau r₂))‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 =>
          hne0 (Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
            (by simpa [vecToComplex] using congrArg Complex.im h0))
        unfold unitTangent at h1 h2
        exact hne0 (Prod.ext ((div_eq_zero_iff.mp h1).resolve_right hzn) ((div_eq_zero_iff.mp h2).resolve_right hzn))
      rcases d₁ with ⟨_, b₁⟩; rcases d₂ with ⟨_, b₂⟩; cases b₁ <;> cases b₂
      · exact hbn rfl
      · exact hneg_ne hut.symm
      · exact hneg_ne hut
      · exact hbn rfl
    · -- Distinct `r₁ ≠ r₂` at the same crossing `v = crossingIdx r₁`: one is `c.1`, the other is `c.2`, so `cross2 ≠ 0`!
      set v := γ.crossingIdx r₁
      set c := γ.crossings[v.1]'v.2
      have hcr_sp := γ.crossings_spec c (List.getElem_mem v.2)
      have hτ_ne : γ.tau r₁ ≠ γ.tau r₂ := fun h => hreq (γ.tau_injective h)
      have hcr_ne : cross2 (γ.vel (γ.tau r₁)) (γ.vel (γ.tau r₂)) ≠ 0 := by
        have h1 := γ.crossingIdx_spec r₁
        have h2 : γ.tau r₂ = c.1 ∨ γ.tau r₂ = c.2 := by
          have := γ.crossingIdx_spec r₂; rwa [← hv_eq] at this
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hτ_ne
        · rw [h1, h2]; exact hcr_sp.2.2.2.2
        · rw [h1, h2, cross2_anticomm]; exact neg_ne_zero.mpr hcr_sp.2.2.2.2
        · exact absurd (h1.trans h2.symm) hτ_ne
      have hcr_ut : cross2 (unitTangent (if d₁.2 then γ.vel (γ.tau r₁) else (-(γ.vel (γ.tau r₁)).1, -(γ.vel (γ.tau r₁)).2)))
          (unitTangent (if d₂.2 then γ.vel (γ.tau r₂) else (-(γ.vel (γ.tau r₂)).1, -(γ.vel (γ.tau r₂)).2))) = 0 := by
        rw [hut]; unfold cross2; ring
      -- Scaling nonzero vectors by positive `1 / ‖·‖` and `±1` preserves `cross2 ≠ 0`!
      have hsc_ne : ∀ {w₁ w₂ : ℝ × ℝ}, cross2 w₁ w₂ ≠ 0 → cross2 (unitTangent w₁) (unitTangent w₂) ≠ 0 := by
        intro w₁ w₂ hw
        have h1 : vecToComplex w₁ ≠ 0 := fun h0 => hw (by
          have : w₁ = (0, 0) := Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
            (by simpa [vecToComplex] using congrArg Complex.im h0)
          rw [this]; unfold cross2; ring)
        have h2 : vecToComplex w₂ ≠ 0 := fun h0 => hw (by
          have : w₂ = (0, 0) := Prod.ext (by simpa [vecToComplex] using congrArg Complex.re h0)
            (by simpa [vecToComplex] using congrArg Complex.im h0)
          rw [this]; unfold cross2; ring)
        have hn1 : ‖vecToComplex w₁‖ ≠ 0 := norm_ne_zero_iff.mpr h1
        have hn2 : ‖vecToComplex w₂‖ ≠ 0 := norm_ne_zero_iff.mpr h2
        have hrew : cross2 (unitTangent w₁) (unitTangent w₂) =
            cross2 w₁ w₂ / (‖vecToComplex w₁‖ * ‖vecToComplex w₂‖) := by
          unfold cross2 unitTangent; field_simp [hn1, hn2]
        rw [hrew]; exact div_ne_zero hw (mul_ne_zero hn1 hn2)
      apply hsc_ne _ hcr_ut
      rcases d₁ with ⟨_, b₁⟩; rcases d₂ with ⟨_, b₂⟩; cases b₁ <;> cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte]; simpa only [cross2, neg_mul, mul_neg, neg_neg] using hcr_ne
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : cross2 (-(γ.vel (γ.tau r₁)).1, -(γ.vel (γ.tau r₁)).2) (γ.vel (γ.tau r₂)) = -cross2 (γ.vel (γ.tau r₁)) (γ.vel (γ.tau r₂)) := by unfold cross2; ring
        rw [this]; exact neg_ne_zero.mpr hcr_ne
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : cross2 (γ.vel (γ.tau r₁)) (-(γ.vel (γ.tau r₂)).1, -(γ.vel (γ.tau r₂)).2) = -cross2 (γ.vel (γ.tau r₁)) (γ.vel (γ.tau r₂)) := by unfold cross2; ring
        rw [this]; exact neg_ne_zero.mpr hcr_ne
      · simp only [↓reduceIte]; exact hcr_ne

/-- Exact 4-cycle rotation `σ` at every crossing vertex `v : Fin K` of `γ.toPlaneGraph hne`. -/
theorem toPlaneGraph_σ_at_crossing (hne : γ.crossings ≠ []) (v : Fin γ.crossings.length) :
    let hK : 0 < 2 * γ.crossings.length := by have := List.length_pos_of_ne_nil hne; omega
    let c := γ.crossings[v.1]'v.2
    let r₁ := γ.paramIdx ((γ.mem_crossingParams_iff c.1).mpr ⟨c, List.getElem_mem v.2, Or.inl rfl⟩)
    let r₂ := γ.paramIdx ((γ.mem_crossingParams_iff c.2).mpr ⟨c, List.getElem_mem v.2, Or.inr rfl⟩)
    let d1p : Fin (2 * γ.crossings.length) × Bool := (r₁, true)
    let d1m : Fin (2 * γ.crossings.length) × Bool := (finPrev hK r₁, false)
    let d2p : Fin (2 * γ.crossings.length) × Bool := (r₂, true)
    let d2m : Fin (2 * γ.crossings.length) × Bool := (finPrev hK r₂, false)
    let G := γ.toPlaneGraph hne
    (0 < cross2 (γ.vel c.1) (γ.vel c.2) →
      G.σ d2p = d1p ∧ G.σ d1m = d2p ∧ G.σ d2m = d1m ∧ G.σ d1p = d2m) ∧
    (cross2 (γ.vel c.1) (γ.vel c.2) < 0 →
      G.σ d2m = d1p ∧ G.σ d1m = d2m ∧ G.σ d2p = d1m ∧ G.σ d1p = d2p) := by
  intro hK c r₁ r₂ d1p d1m d2p d2m G
  have hr₁ : γ.tau r₁ = c.1 := γ.tau_paramIdx _
  have hr₂ : γ.tau r₂ = c.2 := γ.tau_paramIdx _
  have hmem : ∀ d : Fin (2 * γ.crossings.length) × Bool,
      G.dartVertex d = v ↔ d = d1p ∨ d = d2p ∨ d = d1m ∨ d = d2m := by
    intro ⟨e, b⟩
    cases b
    · dsimp only [G, EmbeddedPiecewiseC1Graph.dartVertex, toPlaneGraph]
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hv
        have hsp := γ.crossingIdx_spec (finNext hK e); rw [hv] at hsp
        rcases hsp with h1 | h2
        · right; right; left; dsimp only [d1m]; refine Prod.ext ?_ rfl
          have heq : finNext hK e = r₁ := γ.tau_injective (h1.trans hr₁.symm)
          rw [← finPrev_finNext hK e, heq]
        · right; right; right; dsimp only [d2m]; refine Prod.ext ?_ rfl
          have heq : finNext hK e = r₂ := γ.tau_injective (h2.trans hr₂.symm)
          rw [← finPrev_finNext hK e, heq]
      · dsimp only [d1p, d2p, d1m, d2m]
        rintro (h | h | h | h)
        · cases h
        · cases h
        · rcases h with ⟨rfl, _⟩; rw [finNext_finPrev]; exact γ.eq_crossingIdx_of_tau_eq (Or.inl hr₁)
        · rcases h with ⟨rfl, _⟩; rw [finNext_finPrev]; exact γ.eq_crossingIdx_of_tau_eq (Or.inr hr₂)
    · dsimp only [G, EmbeddedPiecewiseC1Graph.dartVertex, toPlaneGraph]
      simp only [↓reduceIte]
      constructor
      · intro hv
        have hsp := γ.crossingIdx_spec e; rw [hv] at hsp
        rcases hsp with h1 | h2
        · left; exact Prod.ext (γ.tau_injective (h1.trans hr₁.symm)) rfl
        · right; left; exact Prod.ext (γ.tau_injective (h2.trans hr₂.symm)) rfl
      · dsimp only [d1p, d2p, d1m, d2m]
        rintro (h | h | h | h)
        · rcases h with ⟨rfl, _⟩; exact γ.eq_crossingIdx_of_tau_eq (Or.inl hr₁)
        · rcases h with ⟨rfl, _⟩; exact γ.eq_crossingIdx_of_tau_eq (Or.inr hr₂)
        · cases h
        · cases h
  have hv1p : ∃ s > 0, G.dartVel d1p = smul2 s (γ.vel c.1) :=
    ⟨γ.tauNext hne r₁ - γ.tau r₁, sub_pos.mpr (γ.tau_lt_tauNext hne r₁), by
      dsimp only [G, d1p, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [↓reduceIte, zero_mul, add_zero, hr₁]; rfl⟩
  have hv2p : ∃ s > 0, G.dartVel d2p = smul2 s (γ.vel c.2) :=
    ⟨γ.tauNext hne r₂ - γ.tau r₂, sub_pos.mpr (γ.tau_lt_tauNext hne r₂), by
      dsimp only [G, d2p, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [↓reduceIte, zero_mul, add_zero, hr₂]; rfl⟩
  have hv1m : ∃ s > 0, G.dartVel d1m = smul2 s (-(γ.vel c.1).1, -(γ.vel c.1).2) :=
    ⟨γ.tauNext hne (finPrev hK r₁) - γ.tau (finPrev hK r₁), sub_pos.mpr (γ.tau_lt_tauNext hne _), by
      dsimp only [G, d1m, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_sub_cancel, γ.tauNext_vel hne (finPrev hK r₁),
        finNext_finPrev, hr₁]
      unfold smul2; ext <;> ring⟩
  have hv2m : ∃ s > 0, G.dartVel d2m = smul2 s (-(γ.vel c.2).1, -(γ.vel c.2).2) :=
    ⟨γ.tauNext hne (finPrev hK r₂) - γ.tau (finPrev hK r₂), sub_pos.mpr (γ.tau_lt_tauNext hne _), by
      dsimp only [G, d2m, EmbeddedPiecewiseC1Graph.dartVel, toPlaneGraph, arcOfIdx]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_sub_cancel, γ.tauNext_vel hne (finPrev hK r₂),
        finNext_finPrev, hr₂]
      unfold smul2; ext <;> ring⟩
  refine ⟨fun hpos => embedded_σ_of_four_cross_pos G hpos hmem hv1p hv2p hv1m hv2m, fun hneg => ?_⟩
  have hpos' : 0 < cross2 (γ.vel c.1) (-(γ.vel c.2).1, -(γ.vel c.2).2) := by
    have : cross2 (γ.vel c.1) (-(γ.vel c.2).1, -(γ.vel c.2).2) = -cross2 (γ.vel c.1) (γ.vel c.2) := by unfold cross2; ring
    linarith only [this, hneg]
  have hmem' : ∀ d : Fin (2 * γ.crossings.length) × Bool,
      G.dartVertex d = v ↔ d = d1p ∨ d = d2m ∨ d = d1m ∨ d = d2p := fun d => by rw [hmem]; tauto
  have hv2p' : ∃ s > 0, G.dartVel d2p = smul2 s (-(-(γ.vel c.2).1), -(-(γ.vel c.2).2)) := by
    simpa only [neg_neg] using hv2p
  exact embedded_σ_of_four_cross_pos G hpos' hmem' hv1p hv2m hv1m hv2p'

/-- Canonical closed dart walk traversing all `2 K` curved arcs of `γ` in positive parameter order. -/
def canonicalWalk : List (Fin (2 * γ.crossings.length) × Bool) :=
  (List.finRange (2 * γ.crossings.length)).map fun r => (r, true)

lemma isClosedCycle_canonicalWalk (hne : γ.crossings ≠ []) :
    (γ.toPlaneGraph hne).IsClosedCycle
      (γ.crossingIdx ⟨0, by have := List.length_pos_of_ne_nil hne; omega⟩)
      γ.canonicalWalk := by
  have hK : 0 < 2 * γ.crossings.length := by have := List.length_pos_of_ne_nil hne; omega
  have hwalk : ∀ (k : ℕ) (hk : k ≤ 2 * γ.crossings.length),
      (γ.toPlaneGraph hne).IsDartWalk
        (γ.crossingIdx ⟨k % (2 * γ.crossings.length), Nat.mod_lt _ hK⟩)
        (γ.crossingIdx ⟨0, hK⟩)
        (((List.finRange (2 * γ.crossings.length)).drop k).map fun r => (r, true)) := by
    intro k hk
    have hd : ∀ m : ℕ, (hm : m ≤ 2 * γ.crossings.length) →
        (γ.toPlaneGraph hne).IsDartWalk
          (γ.crossingIdx ⟨(2 * γ.crossings.length - m) % (2 * γ.crossings.length), Nat.mod_lt _ hK⟩)
          (γ.crossingIdx ⟨0, hK⟩)
          (((List.finRange (2 * γ.crossings.length)).drop (2 * γ.crossings.length - m)).map fun r => (r, true)) := by
      intro m; induction m with
      | zero =>
        intro _; simp only [Nat.sub_zero, Nat.mod_self]
        rw [List.drop_eq_nil_of_le (by simp)]; rfl
      | succ m ih =>
        intro hm
        set i := 2 * γ.crossings.length - (m + 1)
        have hi : i < 2 * γ.crossings.length := by omega
        have hdrop : (List.finRange (2 * γ.crossings.length)).drop i =
            ⟨i, hi⟩ :: (List.finRange (2 * γ.crossings.length)).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
        rw [hdrop, List.map_cons]
        refine ⟨?_, ?_⟩
        · dsimp only [EmbeddedPiecewiseC1Graph.dartVertex, toPlaneGraph]
          simp only [↓reduceIte, Nat.mod_eq_of_lt hi]
        · have hnext : 2 * γ.crossings.length - m = i + 1 := by omega
          have hih := ih (by omega)
          rw [hnext] at hih
          have hα : (γ.toPlaneGraph hne).dartVertex ((γ.toPlaneGraph hne).α (⟨i, hi⟩, true)) =
              γ.crossingIdx ⟨(i + 1) % (2 * γ.crossings.length), Nat.mod_lt _ hK⟩ := rfl
          rw [hα]; exact hih
    simpa [Nat.sub_sub_self hk] using hd (2 * γ.crossings.length - k) (by omega)
  simpa [canonicalWalk] using hwalk 0 (Nat.zero_le _)

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
