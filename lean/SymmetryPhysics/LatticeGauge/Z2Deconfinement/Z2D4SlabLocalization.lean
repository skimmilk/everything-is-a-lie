/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4CocyclePolymer

/-!
# 4D `ℤ₂` Lattice Gauge Theory: Mod-2 Slab Telescoping & Topological Perimeter Localization

Establishes the topological localization of odd-parity cocycle polymers around a rectangular
Wilson loop `rectPlaqAtZ4 v₀ R T` inside any finite 4D box `[lo, lo + L]`:

1. **Mod-2 Slab Telescoping (`parity_rectAt_step_z`, `parity_rectAt_step_t`):** Summing the
   3-cube Bianchi identity across an `R × T × 1` slab in the `z` or `t` direction shifts the
   intersection parity `∑_{p ∈ S ∩ rect(z, t)} 1` whenever `S` avoids the perimeter walls
   `wallZ` / `wallT`.
2. **Topological Perimeter-vs-Transverse Dichotomy (`odd_cocycle_perimeter_or_transverse`):**
   Every odd-parity cocycle polymer `γ ∈ cocyclePolymers lo L` either intersects a perimeter wall
   within `|z - v₀ 2| ≤ |γ|, |t - v₀ 3| ≤ |γ|` (anchored on the `2(R + T)` perimeter), or pierces
   every transverse `(z, t)` slice (`(L 2 + 1) * (L 3 + 1) ≤ |γ|`).
-/

namespace SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open scoped BigOperators

/-! ### 1. Translated Rectangles, Perimeter Walls & Mod-2 Slab Telescoping -/

/-- Anchor site with `(x, y)` from `v₀` and transverse coordinates `(z, t)`. -/
def rectAtSite (v₀ : SiteZ4) (z t : ℤ) : SiteZ4
  | ⟨0, _⟩ => v₀ 0
  | ⟨1, _⟩ => v₀ 1
  | ⟨2, _⟩ => z
  | ⟨3, _⟩ => t

lemma rectAtSite_self (v₀ : SiteZ4) : rectAtSite v₀ (v₀ 2) (v₀ 3) = v₀ := by
  funext ρ; fin_cases ρ <;> rfl

/-- The `R × T` rectangle of `(0, 1)`-plaquettes at transverse slice `(z, t)`. -/
def rectAt (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) : Finset PlaqZ4 :=
  rectPlaqAtZ4 (rectAtSite v₀ z t) R T

lemma rectAt_self (v₀ : SiteZ4) (R T : ℕ) : rectAt v₀ R T (v₀ 2) (v₀ 3) = rectPlaqAtZ4 v₀ R T := by
  rw [rectAt, rectAtSite_self]

/-- The `≤ 2 * (R + T)` vertical `(0, 2)` and `(1, 2)` perimeter-wall plaquettes between `z` and `z + 1`. -/
def wallZ (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) : Finset PlaqZ4 :=
  ((Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0)) ∪
  ((Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T)) ∪
  ((Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1)) ∪
  ((Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1))

/-- The `≤ 2 * (R + T)` vertical `(0, 3)` and `(1, 3)` perimeter-wall plaquettes between `t` and `t + 1`. -/
def wallT (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) : Finset PlaqZ4 :=
  ((Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0)) ∪
  ((Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T)) ∪
  ((Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1)) ∪
  ((Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1))

lemma card_wallZ_le (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) : (wallZ v₀ R T z t).card ≤ 2 * (R + T) := by
  let A : Finset PlaqZ4 := (Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0)
  let B : Finset PlaqZ4 := (Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T)
  let C : Finset PlaqZ4 := (Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1)
  let D : Finset PlaqZ4 := (Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1)
  change (A ∪ B ∪ C ∪ D).card ≤ 2 * (R + T)
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  have ha : A.card ≤ R := Finset.card_image_le.trans (by simp)
  have hb : B.card ≤ R := Finset.card_image_le.trans (by simp)
  have hc : C.card ≤ T := Finset.card_image_le.trans (by simp)
  have hd : D.card ≤ T := Finset.card_image_le.trans (by simp)
  omega

lemma card_wallT_le (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) : (wallT v₀ R T z t).card ≤ 2 * (R + T) := by
  let A : Finset PlaqZ4 := (Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0)
  let B : Finset PlaqZ4 := (Finset.univ : Finset (Fin R)).image fun a => (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T)
  let C : Finset PlaqZ4 := (Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1)
  let D : Finset PlaqZ4 := (Finset.univ : Finset (Fin T)).image fun b => (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1)
  change (A ∪ B ∪ C ∪ D).card ≤ 2 * (R + T)
  have h1 := Finset.card_union_le (A ∪ B ∪ C) D
  have h2 := Finset.card_union_le (A ∪ B) C
  have h3 := Finset.card_union_le A B
  have ha : A.card ≤ R := Finset.card_image_le.trans (by simp)
  have hb : B.card ≤ R := Finset.card_image_le.trans (by simp)
  have hc : C.card ≤ T := Finset.card_image_le.trans (by simp)
  have hd : D.card ≤ T := Finset.card_image_le.trans (by simp)
  omega

private lemma rectSiteZ4_step0 (v : SiteZ4) (a b : ℕ) :
    stepZ4 (rectSiteZ4 v a b) 0 = rectSiteZ4 v (a + 1) b := by
  funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4]; omega
private lemma rectSiteZ4_step1 (v : SiteZ4) (a b : ℕ) :
    stepZ4 (rectSiteZ4 v a b) 1 = rectSiteZ4 v a (b + 1) := by
  funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4]; omega
private lemma rectSiteZ4_step2 (v₀ : SiteZ4) (z t : ℤ) (a b : ℕ) :
    stepZ4 (rectSiteZ4 (rectAtSite v₀ z t) a b) 2 = rectSiteZ4 (rectAtSite v₀ (z + 1) t) a b := by
  funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4, rectAtSite]
private lemma rectSiteZ4_step3 (v₀ : SiteZ4) (z t : ℤ) (a b : ℕ) :
    stepZ4 (rectSiteZ4 (rectAtSite v₀ z t) a b) 3 = rectSiteZ4 (rectAtSite v₀ z (t + 1)) a b := by
  funext ρ; fin_cases ρ <;> simp [stepZ4, rectSiteZ4, rectAtSite]

private lemma sum_inter_rectAt_eq (S : Finset PlaqZ4) (v₀ : SiteZ4) (R T : ℕ) (z t : ℤ) :
    (∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) =
      ∑ a : Fin R, ∑ b : Fin T, if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0 := by
  have hInj : Set.InjOn (fun xy : Fin R × Fin T => ((⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) xy.1.1 xy.2.1) : PlaqZ4))
      (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
    have hs := congrArg Prod.snd hEq
    have h0 := congrFun hs 0; have h1 := congrFun hs 1
    simp [rectSiteZ4] at h0 h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [Finset.inter_comm, ← Finset.sum_ite_mem, rectAt, rectPlaqAtZ4,
    Finset.sum_image (fun x hx y hy h => hInj hx hy h), Fintype.sum_prod_type]

/-- **Mod-2 Slab Telescoping in `z`:** If `S` is closed on `[lo, lo + L]` and disjoint from
`wallZ v₀ R T z t`, then `S` has the same parity of intersections with `rectAt z t` and `rectAt (z+1) t`. -/
lemma parity_rectAt_step_z {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hIn : RectInBox lo L v₀ R T) {S : Finset PlaqZ4}
    (hCl : ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S c = 0)
    {z t : ℤ} (hzLo : lo 2 ≤ z) (hzHi : z + 1 ≤ lo 2 + (L 2 : ℤ))
    (htLo : lo 3 ≤ t) (htHi : t ≤ lo 3 + (L 3 : ℤ))
    (hDisj : Disjoint S (wallZ v₀ R T z t)) :
    (∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) = ∑ _p ∈ S ∩ rectAt v₀ R T (z + 1) t, (1 : ZMod 2) := by
  have hZero : (∑ a : Fin R, ∑ b : Fin T, coboundaryZ4 S (3, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hCl _ <| by
      rw [cube3InBox_iff]
      refine ⟨fun α => by fin_cases α <;> simp [rectSiteZ4, rectAtSite] <;> have := hIn.1 <;> have := hIn.2.2.1 <;> omega,
        by simp [rectSiteZ4, rectAtSite]; exact htHi,
        fun α hne => by
          fin_cases α <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
            try (exfalso; exact hne rfl)
          · simp [rectSiteZ4, rectAtSite]; have := hIn.2.1; omega
          · simp [rectSiteZ4, rectAtSite]; have := hIn.2.2.2.1; omega
          · simp [rectSiteZ4, rectAtSite]; exact hzHi⟩
  have hFace : ∀ (a : Fin R) (b : Fin T),
      coboundaryZ4 S (3, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) =
        ((if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ (z + 1) t) a.1 b.1) ∈ S then 1 else 0)) +
        ((if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
         (if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0)) +
        ((if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
         (if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0)) := fun a b => by
    rw [coboundaryZ4_eq_six_sum]; simp only [cube3Dirs, rectSiteZ4_step0, rectSiteZ4_step1, rectSiteZ4_step2]
    convert (show ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2, x₁ + x₂ + x₃ + x₄ + x₅ + x₆ = (x₁ + x₂) + (x₃ + x₄) + (x₅ + x₆) from fun _ _ _ _ _ _ => by ring) _ _ _ _ _ _ <;>
      exact if_congr Iff.rfl rfl rfl
  simp_rw [hFace] at hZero
  have hWall02 : (∑ a : Fin R, ∑ b : Fin T,
      ((if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
       (if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hT := z2_sum_telescope T (fun k : Fin (T + 1) =>
      if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 k.1) ∈ S then (1 : ZMod 2) else 0)
    have hNot0 : (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
    have hNotT : (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
    simpa [hNot0, hNotT] using hT
  have hWall12 : (∑ a : Fin R, ∑ b : Fin T,
      ((if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
       (if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0))) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
    have hT := z2_sum_telescope R (fun k : Fin (R + 1) =>
      if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) k.1 b.1) ∈ S then (1 : ZMod 2) else 0)
    have hNot0 : (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)))
    have hNotR : (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
    simpa [hNot0, hNotR] using hT
  have hDist : (∑ a : Fin R, ∑ b : Fin T,
      (((if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
        (if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ (z + 1) t) a.1 b.1) ∈ S then 1 else 0)) +
       ((if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
        (if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0)) +
       ((if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
        (if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0)))) =
      ((∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) + (∑ _p ∈ S ∩ rectAt v₀ R T (z + 1) t, (1 : ZMod 2))) +
      (∑ a : Fin R, ∑ b : Fin T,
        ((if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(0, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0))) +
      (∑ a : Fin R, ∑ b : Fin T,
        ((if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(1, 2), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0))) := by
    simp only [sum_inter_rectAt_eq, ← Finset.sum_add_distrib]
  rw [hDist, hWall02, hWall12, add_zero, add_zero] at hZero
  calc (∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2))
      = ((∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) + (∑ _p ∈ S ∩ rectAt v₀ R T (z + 1) t, (1 : ZMod 2))) +
        (∑ _p ∈ S ∩ rectAt v₀ R T (z + 1) t, (1 : ZMod 2)) := by rw [add_assoc, z2_add_self, add_zero]
    _ = ∑ _p ∈ S ∩ rectAt v₀ R T (z + 1) t, (1 : ZMod 2) := by rw [hZero, zero_add]

/-- **Mod-2 Slab Telescoping in `t`:** If `S` is closed on `[lo, lo + L]` and disjoint from
`wallT v₀ R T z t`, then `S` has the same parity of intersections with `rectAt z t` and `rectAt z (t+1)`. -/
lemma parity_rectAt_step_t {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hIn : RectInBox lo L v₀ R T) {S : Finset PlaqZ4}
    (hCl : ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 S c = 0)
    {z t : ℤ} (hzLo : lo 2 ≤ z) (hzHi : z ≤ lo 2 + (L 2 : ℤ))
    (htLo : lo 3 ≤ t) (htHi : t + 1 ≤ lo 3 + (L 3 : ℤ))
    (hDisj : Disjoint S (wallT v₀ R T z t)) :
    (∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) = ∑ _p ∈ S ∩ rectAt v₀ R T z (t + 1), (1 : ZMod 2) := by
  have hZero : (∑ a : Fin R, ∑ b : Fin T, coboundaryZ4 S (2, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1)) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => hCl _ <| by
      rw [cube3InBox_iff]
      refine ⟨fun α => by fin_cases α <;> simp [rectSiteZ4, rectAtSite] <;> have := hIn.1 <;> have := hIn.2.2.1 <;> omega,
        by simp [rectSiteZ4, rectAtSite]; exact hzHi,
        fun α hne => by
          fin_cases α <;> dsimp only at * <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
            try (exfalso; exact hne rfl)
          · simp [rectSiteZ4, rectAtSite]; have := hIn.2.1; omega
          · simp [rectSiteZ4, rectAtSite]; have := hIn.2.2.2.1; omega
          · simp [rectSiteZ4, rectAtSite]; exact htHi⟩
  have hFace : ∀ (a : Fin R) (b : Fin T),
      coboundaryZ4 S (2, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) =
        ((if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z (t + 1)) a.1 b.1) ∈ S then 1 else 0)) +
        ((if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
         (if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0)) +
        ((if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
         (if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0)) := fun a b => by
    rw [coboundaryZ4_eq_six_sum]; simp only [cube3Dirs, rectSiteZ4_step0, rectSiteZ4_step1, rectSiteZ4_step3]
    convert (show ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ZMod 2, x₁ + x₂ + x₃ + x₄ + x₅ + x₆ = (x₁ + x₂) + (x₃ + x₄) + (x₅ + x₆) from fun _ _ _ _ _ _ => by ring) _ _ _ _ _ _ <;>
      exact if_congr Iff.rfl rfl rfl
  simp_rw [hFace] at hZero
  have hWall03 : (∑ a : Fin R, ∑ b : Fin T,
      ((if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
       (if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0))) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have hT := z2_sum_telescope T (fun k : Fin (T + 1) =>
      if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 k.1) ∈ S then (1 : ZMod 2) else 0)
    have hNot0 : (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 0) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
    have hNotT : (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 T) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))))
    simpa [hNot0, hNotT] using hT
  have hWall13 : (∑ a : Fin R, ∑ b : Fin T,
      ((if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
       (if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0))) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ => ?_
    have hT := z2_sum_telescope R (fun k : Fin (R + 1) =>
      if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) k.1 b.1) ∈ S then (1 : ZMod 2) else 0)
    have hNot0 : (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) 0 b.1) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)))
    have hNotR : (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) R b.1) ∉ S :=
      fun hm => Finset.disjoint_left.mp hDisj hm (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))
    simpa [hNot0, hNotR] using hT
  have hDist : (∑ a : Fin R, ∑ b : Fin T,
      (((if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
        (if (⟨(0, 1), by decide⟩, rectSiteZ4 (rectAtSite v₀ z (t + 1)) a.1 b.1) ∈ S then 1 else 0)) +
       ((if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
        (if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0)) +
       ((if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then 1 else 0) +
        (if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0)))) =
      ((∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) + (∑ _p ∈ S ∩ rectAt v₀ R T z (t + 1), (1 : ZMod 2))) +
      (∑ a : Fin R, ∑ b : Fin T,
        ((if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(0, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 (b.1 + 1)) ∈ S then 1 else 0))) +
      (∑ a : Fin R, ∑ b : Fin T,
        ((if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) a.1 b.1) ∈ S then (1 : ZMod 2) else 0) +
         (if (⟨(1, 3), by decide⟩, rectSiteZ4 (rectAtSite v₀ z t) (a.1 + 1) b.1) ∈ S then 1 else 0))) := by
    simp only [sum_inter_rectAt_eq, ← Finset.sum_add_distrib]
  rw [hDist, hWall03, hWall13, add_zero, add_zero] at hZero
  calc (∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2))
      = ((∑ _p ∈ S ∩ rectAt v₀ R T z t, (1 : ZMod 2)) + (∑ _p ∈ S ∩ rectAt v₀ R T z (t + 1), (1 : ZMod 2))) +
        (∑ _p ∈ S ∩ rectAt v₀ R T z (t + 1), (1 : ZMod 2)) := by rw [add_assoc, z2_add_self, add_zero]
    _ = ∑ _p ∈ S ∩ rectAt v₀ R T z (t + 1), (1 : ZMod 2) := by rw [hZero, zero_add]

/-! ### 2. Topological Perimeter-vs-Transverse Dichotomy -/

private lemma plaqSite_reach_bound (α : Fin 4) :
    ∀ (n : ℕ) (S : Finset PlaqZ4) {p q : PlaqZ4}, S.card = n → p ∈ S →
      Relation.ReflTransGen (cubeAdjInZ4 S) p q →
      p.2 α - (n : ℤ) ≤ q.2 α ∧ q.2 α ≤ p.2 α + (n : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S p q hCard hp hPath; by_cases hqp : q = p; · subst hqp; omega
    have hLift : ∀ {b}, Relation.ReflTransGen (cubeAdjInZ4 S) p b → b ≠ p →
        ∃ r ∈ S.erase p, sharesCubeZ4 p r ∧ Relation.ReflTransGen (cubeAdjInZ4 (S.erase p)) r b := by
      intro b hP; induction hP with
      | refl => intro hne; exact absurd rfl hne
      | @tail a c _ hac ihP =>
        intro hcp; by_cases hap : a = p
        · subst hap; exact ⟨c, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2, .refl⟩
        · rcases ihP hap with ⟨r, hr, hpr, hra⟩
          exact ⟨r, hr, hpr, hra.tail ⟨Finset.mem_erase.mpr ⟨hap, hac.1⟩, Finset.mem_erase.mpr ⟨hcp, hac.2.1⟩, hac.2.2⟩⟩
    rcases hLift hPath hqp with ⟨r, hr, hpr, hrq⟩
    have hn1 : 1 ≤ n := by have := Finset.card_pos.mpr ⟨p, hp⟩; omega
    have hIH := ih (n - 1) (by omega) (S.erase p) (by rw [Finset.card_erase_of_mem hp, hCard]) hr hrq
    have hStep := plaqSite_step_of_sharesCube hpr α; omega

private lemma mem_wallZ_coords {v₀ : SiteZ4} {R T : ℕ} {z t : ℤ} {p : PlaqZ4}
    (h : p ∈ wallZ v₀ R T z t) : p.2 2 = z ∧ p.2 3 = t := by
  simp only [wallZ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [rectSiteZ4, rectAtSite]

private lemma mem_wallT_coords {v₀ : SiteZ4} {R T : ℕ} {z t : ℤ} {p : PlaqZ4}
    (h : p ∈ wallT v₀ R T z t) : p.2 2 = z ∧ p.2 3 = t := by
  simp only [wallT, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at h
  rcases h with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [rectSiteZ4, rectAtSite]

/-- **Topological Perimeter-vs-Transverse Dichotomy:** Every odd-parity cocycle polymer `γ` in
`[lo, lo + L]` either hits a perimeter wall `wallZ z t ∪ wallT z t` within distance `|γ|` of
`(v₀ 2, v₀ 3)`, or pierces every transverse `(z, t)` slice and satisfies `(L 2 + 1) * (L 3 + 1) ≤ |γ|`. -/
theorem odd_cocycle_perimeter_or_transverse {lo : SiteZ4} {L : Fin 4 → ℕ} {v₀ : SiteZ4} {R T : ℕ}
    (hIn : RectInBox lo L v₀ R T) {γ : CubeClusterZ4} (hγ : γ ∈ cocyclePolymers lo L)
    (hOdd : (∑ _p ∈ γ.plaqs ∩ rectPlaqAtZ4 v₀ R T, (1 : ZMod 2)) = 1) :
    (∃ z ∈ Finset.Icc (v₀ 2 - (γ.plaqs.card : ℤ)) (v₀ 2 + (γ.plaqs.card : ℤ)),
     ∃ t ∈ Finset.Icc (v₀ 3 - (γ.plaqs.card : ℤ)) (v₀ 3 + (γ.plaqs.card : ℤ)),
     ∃ p ∈ γ.plaqs, p ∈ wallZ v₀ R T z t ∪ wallT v₀ R T z t) ∨
    (L 2 + 1) * (L 3 + 1) ≤ γ.plaqs.card := by
  have hCl := (mem_cocyclePolymers_iff.mp hγ).2
  have hNe0 : (γ.plaqs ∩ rectPlaqAtZ4 v₀ R T).Nonempty := by
    by_contra hEmp; rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
  rcases hNe0 with ⟨p₁, hp₁⟩
  rcases Finset.mem_inter.mp hp₁ with ⟨hp₁γ, hp₁R⟩
  have hp₁23 : p₁.2 2 = v₀ 2 ∧ p₁.2 3 = v₀ 3 := by
    rcases Finset.mem_image.mp hp₁R with ⟨_, _, rfl⟩; simp [rectSiteZ4]
  by_cases hHit : ∃ z t : ℤ, ∃ p ∈ γ.plaqs, p ∈ wallZ v₀ R T z t ∪ wallT v₀ R T z t
  · left; rcases hHit with ⟨z, t, p, hpγ, hpW⟩
    have hzt : p.2 2 = z ∧ p.2 3 = t := by
      rcases Finset.mem_union.mp hpW with h | h; exact mem_wallZ_coords h; exact mem_wallT_coords h
    have h2 := plaqSite_reach_bound 2 γ.plaqs.card γ.plaqs rfl hp₁γ (γ.connected p₁ hp₁γ p hpγ)
    have h3 := plaqSite_reach_bound 3 γ.plaqs.card γ.plaqs rfl hp₁γ (γ.connected p₁ hp₁γ p hpγ)
    exact ⟨z, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p, hpγ, hpW⟩
  · right
    have hNoZ : ∀ z t : ℤ, Disjoint γ.plaqs (wallZ v₀ R T z t) := fun z t =>
      Finset.disjoint_left.mpr fun p hpγ hpW => hHit ⟨z, t, p, hpγ, Finset.mem_union_left _ hpW⟩
    have hNoT : ∀ z t : ℤ, Disjoint γ.plaqs (wallT v₀ R T z t) := fun z t =>
      Finset.disjoint_left.mpr fun p hpγ hpW => hHit ⟨z, t, p, hpγ, Finset.mem_union_right _ hpW⟩
    have hOdd0 : (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T (v₀ 2) (v₀ 3), (1 : ZMod 2)) = 1 := by rwa [rectAt_self]
    have hAllZ : ∀ z : ℤ, lo 2 ≤ z → z ≤ lo 2 + (L 2 : ℤ) →
        (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T z (v₀ 3), (1 : ZMod 2)) = 1 := fun z hzLo hzHi => by
      by_cases hge : v₀ 2 ≤ z
      · have hInd : ∀ k : ℕ, v₀ 2 + (k : ℤ) ≤ lo 2 + (L 2 : ℤ) →
            (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T (v₀ 2 + (k : ℤ)) (v₀ 3), (1 : ZMod 2)) = 1 := by
          intro k; induction k with
          | zero => intro _; simpa using hOdd0
          | succ k ih =>
            intro hk
            have hStep := parity_rectAt_step_z hIn hCl (z := v₀ 2 + (k : ℤ)) (t := v₀ 3)
              (by have := hIn.2.2.2.2.1; omega) (by omega) hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2 (hNoZ _ _)
            rw [show v₀ 2 + ((k + 1 : ℕ) : ℤ) = v₀ 2 + (k : ℤ) + 1 by omega, ← hStep]
            exact ih (by omega)
        have h := hInd (z - v₀ 2).toNat (by omega)
        rwa [show v₀ 2 + ((z - v₀ 2).toNat : ℤ) = z by omega] at h
      · have hInd : ∀ k : ℕ, lo 2 ≤ v₀ 2 - (k : ℤ) →
            (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T (v₀ 2 - (k : ℤ)) (v₀ 3), (1 : ZMod 2)) = 1 := by
          intro k; induction k with
          | zero => intro _; simpa using hOdd0
          | succ k ih =>
            intro hk
            have hStep := parity_rectAt_step_z hIn hCl (z := v₀ 2 - ((k + 1 : ℕ) : ℤ)) (t := v₀ 3)
              hk (by have := hIn.2.2.2.2.2.1; omega) hIn.2.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2 (hNoZ _ _)
            rw [hStep, show v₀ 2 - ((k + 1 : ℕ) : ℤ) + 1 = v₀ 2 - (k : ℤ) by omega]
            exact ih (by omega)
        have h := hInd (v₀ 2 - z).toNat (by omega)
        rwa [show v₀ 2 - ((v₀ 2 - z).toNat : ℤ) = z by omega] at h
    have hAllZT : ∀ z t : ℤ, lo 2 ≤ z → z ≤ lo 2 + (L 2 : ℤ) → lo 3 ≤ t → t ≤ lo 3 + (L 3 : ℤ) →
        (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T z t, (1 : ZMod 2)) = 1 := fun z t hzLo hzHi htLo htHi => by
      have hBase := hAllZ z hzLo hzHi
      by_cases hge : v₀ 3 ≤ t
      · have hInd : ∀ k : ℕ, v₀ 3 + (k : ℤ) ≤ lo 3 + (L 3 : ℤ) →
            (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T z (v₀ 3 + (k : ℤ)), (1 : ZMod 2)) = 1 := by
          intro k; induction k with
          | zero => intro _; simpa using hBase
          | succ k ih =>
            intro hk
            have hStep := parity_rectAt_step_t hIn hCl (z := z) (t := v₀ 3 + (k : ℤ))
              hzLo hzHi (by have := hIn.2.2.2.2.2.2.1; omega) (by omega) (hNoT _ _)
            rw [show v₀ 3 + ((k + 1 : ℕ) : ℤ) = v₀ 3 + (k : ℤ) + 1 by omega, ← hStep]
            exact ih (by omega)
        have h := hInd (t - v₀ 3).toNat (by omega)
        rwa [show v₀ 3 + ((t - v₀ 3).toNat : ℤ) = t by omega] at h
      · have hInd : ∀ k : ℕ, lo 3 ≤ v₀ 3 - (k : ℤ) →
            (∑ _p ∈ γ.plaqs ∩ rectAt v₀ R T z (v₀ 3 - (k : ℤ)), (1 : ZMod 2)) = 1 := by
          intro k; induction k with
          | zero => intro _; simpa using hBase
          | succ k ih =>
            intro hk
            have hStep := parity_rectAt_step_t hIn hCl (z := z) (t := v₀ 3 - ((k + 1 : ℕ) : ℤ))
              hzLo hzHi hk (by have := hIn.2.2.2.2.2.2.2; omega) (hNoT _ _)
            rw [hStep, show v₀ 3 - ((k + 1 : ℕ) : ℤ) + 1 = v₀ 3 - (k : ℤ) by omega]
            exact ih (by omega)
        have h := hInd (v₀ 3 - t).toNat (by omega)
        rwa [show v₀ 3 - ((v₀ 3 - t).toNat : ℤ) = t by omega] at h
    have hEx : ∀ ij : Fin (L 2 + 1) × Fin (L 3 + 1),
        ∃ p ∈ γ.plaqs, p.2 2 = lo 2 + (ij.1.1 : ℤ) ∧ p.2 3 = lo 3 + (ij.2.1 : ℤ) := fun ⟨i, j⟩ => by
      have h1 := hAllZT (lo 2 + (i.1 : ℤ)) (lo 3 + (j.1 : ℤ)) (by omega) (by omega) (by omega) (by omega)
      have hNe : (γ.plaqs ∩ rectAt v₀ R T (lo 2 + (i.1 : ℤ)) (lo 3 + (j.1 : ℤ))).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at h1; exact zero_ne_one h1
      rcases hNe with ⟨p, hp⟩; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpR⟩
      rcases Finset.mem_image.mp hpR with ⟨_, _, rfl⟩
      exact ⟨_, hpγ, by simp [rectSiteZ4, rectAtSite], by simp [rectSiteZ4, rectAtSite]⟩
    classical
    let f : Fin (L 2 + 1) × Fin (L 3 + 1) → PlaqZ4 := fun ij => Classical.choose (hEx ij)
    have hInj : Set.InjOn f (Finset.univ : Finset (Fin (L 2 + 1) × Fin (L 3 + 1))) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
      have h1 := (Classical.choose_spec (hEx (i₁, j₁))).2; have h2 := (Classical.choose_spec (hEx (i₂, j₂))).2
      have hEq' : Classical.choose (hEx (i₁, j₁)) = Classical.choose (hEx (i₂, j₂)) := hEq
      rw [hEq'] at h1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simpa using Finset.card_le_card_of_injOn f (fun ij _ => (Classical.choose_spec (hEx ij)).1) hInj

end SymmetryPhysics.LatticeGauge.Z2Deconfinement
