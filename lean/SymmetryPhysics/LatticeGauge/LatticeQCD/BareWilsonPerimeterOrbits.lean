/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterRefl

/-!
# General `(0, 3)` Rectangles, `G_refl`-Orbit Atoms & Crossing Locality

Builds on `BareWilsonPerimeterRefl` to define:
1. **General `(0, 3)` Rectangles (`RectParams`, `rectVertAt`, `rectDirAt`, `rectOrientedLinkAt`,
   `rectLinkAt`, `rectLoopListAt`, `rectWilsonLoopAt`):**
   Arbitrary `R × T` rectangles (`1 ≤ R, 1 ≤ T`) anchored at `(x₀, y₀, z₀, t₀)` with
   `IsSymmYZ L y₀ z₀`, pointwise fixed by `G_refl`, matching `wilsonLoop4D` when `x₀ = t₀ = 0`.
2. **`G_refl`-Orbit Atoms & Combinatorial Bounds (`plaqOrbit`, `linkOrbit`, `OrbitAtom`,
   `atomSites`, `atomLinks`, `card_atomsTouchingSite_le`, `card_atomNeighbors_le`,
   `d1_03_le_of_atom_connected`):**
   Partitions `Plaq4DZ L` and `Link4D L` into `G_refl`-invariant orbits of size `≤ 4`, with
   uniform vertex-incidence bound `≤ 32`, neighbor bound `≤ 128`, and `(0, 3)` diameter
   bound `d1_03 ≤ 2 * |γ|`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.FradkinShenkerSUN
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. General `(0, 3)` Rectangle at `(x₀, y₀, z₀, t₀)` -/

section GeneralRect
variable {L : Fin 4 → ℕ}

/-- Geometric parameters for an `R × T` rectangle in the `(0, 3)` plane inside box `L`. -/
structure RectParams (L : Fin 4 → ℕ) where
  x₀ : ℕ
  t₀ : ℕ
  R : ℕ
  T : ℕ
  hR1 : 1 ≤ R
  hT1 : 1 ≤ T
  hxR : x₀ + R ≤ L 0
  htT : t₀ + T ≤ L 3
  y₀ : Fin (L 1 + 1)
  z₀ : Fin (L 2 + 1)
  hsym : IsSymmYZ L y₀ z₀

def RectParams.perim (rp : RectParams L) : ℕ := 2 * (rp.R + rp.T)

lemma RectParams.perim_pos (rp : RectParams L) : 0 < rp.perim := by
  have := rp.hR1; have := rp.hT1; unfold RectParams.perim; omega

/-- Ordered vertices `v_k` (`k : Fin (2 * (R + T))`) around the rectangle boundary. -/
def rectVertAt (rp : RectParams L) (k : Fin rp.perim) : Site4D L
  | 0 =>
    if h1 : k.1 < rp.R then ⟨rp.x₀ + k.1, by have := rp.hxR; omega⟩
    else if h2 : k.1 < rp.R + rp.T then ⟨rp.x₀ + rp.R, by have := rp.hxR; omega⟩
    else if h3 : k.1 < 2 * rp.R + rp.T then ⟨rp.x₀ + (2 * rp.R + rp.T - k.1), by have := rp.hxR; omega⟩
    else ⟨rp.x₀, by have := rp.hxR; omega⟩
  | 1 => rp.y₀
  | 2 => rp.z₀
  | 3 =>
    if h1 : k.1 < rp.R then ⟨rp.t₀, by have := rp.htT; omega⟩
    else if h2 : k.1 < rp.R + rp.T then ⟨rp.t₀ + (k.1 - rp.R), by have := rp.htT; omega⟩
    else if h3 : k.1 < 2 * rp.R + rp.T then ⟨rp.t₀ + rp.T, by have := rp.htT; omega⟩
    else ⟨rp.t₀ + (2 * (rp.R + rp.T) - k.1), by have := rp.htT; have := k.2; unfold RectParams.perim at this; omega⟩

/-- Forward step direction `d_k` along step `k` (`(0, false)`, `(3, false)`, `(0, true)`, `(3, true)`). -/
def rectDirAt (rp : RectParams L) (k : Fin rp.perim) : DirStep :=
  if k.1 < rp.R then (0, false)
  else if k.1 < rp.R + rp.T then (3, false)
  else if k.1 < 2 * rp.R + rp.T then (0, true)
  else (3, true)

/-- Next vertex index `(k + 1) mod P` around the rectangle boundary. -/
def rectNextIdx (rp : RectParams L) (k : Fin rp.perim) : Fin rp.perim :=
  ⟨(k.1 + 1) % rp.perim, Nat.mod_lt _ rp.perim_pos⟩

/-- Oriented boundary link `(e_k, b_k)` at step `k` (`b_k = true` along `+μ`, `false` along `-μ`). -/
def rectOrientedLinkAt (rp : RectParams L) (k : Fin rp.perim) : Link4D L × Bool :=
  if h1 : k.1 < rp.R then
    (⟨0, ⟨rectVertAt rp k, by simp [rectVertAt, h1]; have := rp.hxR; omega⟩⟩, true)
  else if h2 : k.1 < rp.R + rp.T then
    (⟨3, ⟨rectVertAt rp k, by simp [rectVertAt, h1, h2]; have := rp.htT; omega⟩⟩, true)
  else if h3 : k.1 < 2 * rp.R + rp.T then
    (⟨0, ⟨rectVertAt rp (rectNextIdx rp k), by
      have hk := k.2; have hR := rp.hR1; have hT := rp.hT1; have hxR := rp.hxR; unfold RectParams.perim at hk
      have hmod : (rectNextIdx rp k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by unfold RectParams.perim; omega)
      simp only [rectVertAt, hmod]; split_ifs <;> (try dsimp; omega)⟩⟩, false)
  else
    (⟨3, ⟨rectVertAt rp (rectNextIdx rp k), by
      have hk := k.2; have hR := rp.hR1; have hT := rp.hT1; have htT := rp.htT; unfold RectParams.perim at hk
      by_cases hlast : k.1 + 1 < rp.perim
      · have hmod : (rectNextIdx rp k).1 = k.1 + 1 := Nat.mod_eq_of_lt hlast
        simp only [rectVertAt, hmod]; split_ifs <;> (try dsimp; unfold RectParams.perim at hlast; omega)
      · have hmod : (rectNextIdx rp k).1 = 0 := by
          change (k.1 + 1) % rp.perim = 0; rw [show k.1 + 1 = rp.perim by unfold RectParams.perim at *; omega, Nat.mod_self]
        simp only [rectVertAt, hmod, show 0 < rp.R from hR, ↓reduceDIte]; omega⟩⟩, false)

def rectLinkAt (rp : RectParams L) (k : Fin rp.perim) : Link4D L := (rectOrientedLinkAt rp k).1

def rectLoopListAt (rp : RectParams L) : List (Link4D L × Bool) :=
  (List.finRange rp.perim).map (rectOrientedLinkAt rp)

def rectWilsonLoopAt (N : ℕ) (rp : RectParams L) (U : Config4D N L) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (rectLoopListAt rp)).trace

lemma rectVertAt_injective (rp : RectParams L) : Function.Injective (rectVertAt rp) := by
  intro i j hij
  have h0 := congrArg Fin.val (congrFun hij 0); have h3 := congrArg Fin.val (congrFun hij 3)
  have hi := i.2; have hj := j.2; unfold RectParams.perim at hi hj
  have hR := rp.hR1; have hT := rp.hT1
  simp only [rectVertAt] at h0 h3
  split_ifs at h0 h3 <;> (apply Fin.ext; try dsimp at h0 h3 ⊢; omega)

lemma rectLinkAt_injective (rp : RectParams L) : Function.Injective (rectLinkAt rp) := by
  intro i j hij
  have h1 : ∀ k : Fin rp.perim,
      ((rectLinkAt rp k).1, ((rectLinkAt rp k).2.1 0).1, ((rectLinkAt rp k).2.1 3).1) =
        if k.1 < rp.R then (0, rp.x₀ + k.1, rp.t₀)
        else if k.1 < rp.R + rp.T then (3, rp.x₀ + rp.R, rp.t₀ + (k.1 - rp.R))
        else if k.1 < 2 * rp.R + rp.T then (0, rp.x₀ + (2 * rp.R + rp.T - (k.1 + 1)), rp.t₀ + rp.T)
        else (3, rp.x₀, rp.t₀ + (2 * (rp.R + rp.T) - (k.1 + 1))) := fun k => by
    have hk := k.2; have hR := rp.hR1; have hT := rp.hT1; unfold RectParams.perim at hk
    unfold rectLinkAt rectOrientedLinkAt
    by_cases c1 : k.1 < rp.R
    · rw [dif_pos c1, if_pos c1]; dsimp; simp [rectVertAt, c1]
    · by_cases c2 : k.1 < rp.R + rp.T
      · rw [dif_neg c1, dif_pos c2, if_neg c1, if_pos c2]; dsimp; simp [rectVertAt, c1, c2]
      · by_cases c3 : k.1 < 2 * rp.R + rp.T
        · rw [dif_neg c1, dif_neg c2, dif_pos c3, if_neg c1, if_neg c2, if_pos c3]; dsimp
          have hmod : (rectNextIdx rp k).1 = k.1 + 1 := Nat.mod_eq_of_lt (by unfold RectParams.perim; omega)
          simp only [rectVertAt, hmod]; split_ifs <;> (ext <;> simp <;> omega)
        · rw [dif_neg c1, dif_neg c2, dif_neg c3, if_neg c1, if_neg c2, if_neg c3]; dsimp
          have hper : rp.perim = 2 * (rp.R + rp.T) := rfl
          by_cases hlast : k.1 + 1 < rp.perim
          · have hmod : (rectNextIdx rp k).1 = k.1 + 1 := Nat.mod_eq_of_lt hlast
            simp only [rectVertAt, hmod]; split_ifs <;> (ext <;> simp <;> omega)
          · have hmod : (rectNextIdx rp k).1 = 0 := by
              change (k.1 + 1) % rp.perim = 0; rw [show k.1 + 1 = rp.perim by omega, Nat.mod_self]
            simp only [rectVertAt, hmod, show 0 < rp.R from hR, ↓reduceDIte]; ext <;> (simp; try omega)
  have heq := (h1 i).symm.trans ((congrArg (fun e : Link4D L => (e.1, (e.2.1 0).1, (e.2.1 3).1)) hij).trans (h1 j))
  have hi := i.2; have hj := j.2; have hR := rp.hR1; have hT := rp.hT1; unfold RectParams.perim at hi hj
  split_ifs at heq <;> (simp only [Prod.mk.injEq] at heq; first | exact absurd heq.1 (by decide) | (apply Fin.ext; omega))

lemma rectLoopListAt_links_nodup (rp : RectParams L) :
    ((rectLoopListAt rp).map Prod.fst).Nodup := by
  rw [rectLoopListAt, List.map_map]; exact (List.nodup_finRange rp.perim).map (rectLinkAt_injective rp)

lemma gActSite_rectVertAt (rp : RectParams L) (g : Bool × Bool) (k : Fin rp.perim) :
    gActSite g (rectVertAt rp k) = rectVertAt rp k := gActSite_fix_of_yz rp.hsym rfl rfl g

lemma gActLink_rectLinkAt (rp : RectParams L) (g : Bool × Bool) (k : Fin rp.perim) :
    gActLink g (rectLinkAt rp k) = rectLinkAt rp k := by
  have hinfo : ((rectLinkAt rp k).1 = 0 ∨ (rectLinkAt rp k).1 = 3) ∧
      (rectLinkAt rp k).2.1 1 = rp.y₀ ∧ (rectLinkAt rp k).2.1 2 = rp.z₀ := by
    unfold rectLinkAt rectOrientedLinkAt
    by_cases h1 : k.1 < rp.R
    · rw [dif_pos h1]; exact ⟨Or.inl rfl, rfl, rfl⟩
    · rw [dif_neg h1]; by_cases h2 : k.1 < rp.R + rp.T
      · rw [dif_pos h2]; exact ⟨Or.inr rfl, rfl, rfl⟩
      · rw [dif_neg h2]; by_cases h3 : k.1 < 2 * rp.R + rp.T
        · rw [dif_pos h3]; exact ⟨Or.inl rfl, rfl, rfl⟩
        · rw [dif_neg h3]; exact ⟨Or.inr rfl, rfl, rfl⟩
  have hne1 : (rectLinkAt rp k).1 ≠ 1 := by rcases hinfo.1 with h | h <;> rw [h] <;> decide
  have hne2 : (rectLinkAt rp k).1 ≠ 2 := by rcases hinfo.1 with h | h <;> rw [h] <;> decide
  have hfix : ∀ (j : Fin 4), (rectLinkAt rp k).1 ≠ j → reflAxisSite j (rectLinkAt rp k).2.1 = (rectLinkAt rp k).2.1 →
      reflAxisLink j (rectLinkAt rp k) = rectLinkAt rp k := fun j hne hvs => by
    rcases he : rectLinkAt rp k with ⟨μ, ⟨v, hμ⟩⟩; rw [he] at hne hvs; dsimp at hne hvs
    rw [reflAxisLink_eq_ne hne]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hvs))
  have hr1 := hfix 1 hne1 (by simpa [gActSite] using gActSite_fix_of_yz rp.hsym hinfo.2.1 hinfo.2.2 (true, false))
  have hr2 := hfix 2 hne2 (by simpa [gActSite] using gActSite_fix_of_yz rp.hsym hinfo.2.1 hinfo.2.2 (false, true))
  rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;> simp [gActLink, hr1, hr2]

/-- `rectLoopListAt` at `x₀ = 0, t₀ = 0` equals `rectLoopList4D`, matching `wilsonLoop4D`. -/
theorem rectWilsonLoopAt_zero_eq_wilsonLoop4D (N : ℕ) (rp : RectParams L)
    (hx0 : rp.x₀ = 0) (ht0 : rp.t₀ = 0) (U : Config4D N L) :
    rectWilsonLoopAt N rp U =
      wilsonLoop4D N (by simpa [hx0] using rp.hxR) (by simpa [ht0] using rp.htT) rp.y₀ rp.z₀ U := by
  have hR : rp.R ≤ L 0 := by have := rp.hxR; omega
  have hT : rp.T ≤ L 3 := by have := rp.htT; omega
  unfold rectWilsonLoopAt wilsonLoop4D; rw [rectLoopHol4D_eq_orientedListProd]; congr 2
  have hlist : rectLoopListAt rp = rectLoopList4D hR hT rp.y₀ rp.z₀ := by
    unfold rectLoopListAt rectLoopList4D
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_append, List.length_reverse]; unfold RectParams.perim; omega
    · intro i h1 h2
      have hi : i < rp.perim := by simpa using h1
      have hper : rp.perim = 2 * (rp.R + rp.T) := rfl
      have hlink : ∀ {α : Fin 4} {u w : Site4D L} {hu hw}, u = w → (⟨α, ⟨u, hu⟩⟩ : Link4D L) = ⟨α, ⟨w, hw⟩⟩ := fun h => by subst h; rfl
      rw [List.getElem_map, List.getElem_finRange]
      have hcast : (Fin.cast (List.length_finRange (n := rp.perim)) ⟨i, by simpa using h1⟩ : Fin rp.perim) = ⟨i, hi⟩ := rfl
      rw [hcast]
      by_cases c1 : i < rp.R
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_finRange]
        unfold rectOrientedLinkAt; rw [dif_pos c1]
        refine Prod.ext (hlink (funext fun ρ => by fin_cases ρ <;> simp [rectVertAt, c1, SU2D4Coupled.site03, hx0, ht0])) rfl
      · by_cases c2 : i < rp.R + rp.T
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
          unfold rectOrientedLinkAt; rw [dif_neg c1, dif_pos c2]
          refine Prod.ext (hlink (funext fun ρ => by fin_cases ρ <;> simp [rectVertAt, c1, c2, SU2D4Coupled.site03, hx0, ht0])) rfl
        · by_cases c3 : i < 2 * rp.R + rp.T
          · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
              List.getElem_map, List.getElem_reverse, List.getElem_finRange]
            unfold rectOrientedLinkAt; rw [dif_neg c1, dif_neg c2, dif_pos c3]
            have hT1 := rp.hT1
            have hmod : (rectNextIdx rp ⟨i, hi⟩).1 = i + 1 := Nat.mod_eq_of_lt (by dsimp; unfold RectParams.perim; omega)
            refine Prod.ext (hlink (funext fun ρ => ?_)) rfl
            fin_cases ρ <;> simp only [rectVertAt, hmod, SU2D4Coupled.site03, hx0, ht0, List.length_append, List.length_map, List.length_finRange] <;>
              (split_ifs <;> (apply Fin.ext; simp; try omega))
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_reverse, List.getElem_finRange]
            unfold rectOrientedLinkAt; rw [dif_neg c1, dif_neg c2, dif_neg c3]
            refine Prod.ext (hlink (funext fun ρ => ?_)) rfl
            by_cases hlast : i + 1 < rp.perim
            · have hmod : (rectNextIdx rp ⟨i, hi⟩).1 = i + 1 := Nat.mod_eq_of_lt hlast
              fin_cases ρ <;> simp only [rectVertAt, hmod, SU2D4Coupled.site03, hx0, ht0, List.length_append, List.length_map, List.length_reverse, List.length_finRange] <;>
                (split_ifs <;> (apply Fin.ext; simp; try omega))
            · have hmod : (rectNextIdx rp ⟨i, hi⟩).1 = 0 := by
                change (i + 1) % rp.perim = 0; rw [show i + 1 = rp.perim by omega, Nat.mod_self]
              fin_cases ρ <;> simp only [rectVertAt, hmod, show 0 < rp.R from rp.hR1, ↓reduceDIte, SU2D4Coupled.site03, hx0, ht0, List.length_append, List.length_map, List.length_reverse, List.length_finRange] <;>
                (apply Fin.ext; simp; try omega)
  rw [hlist]

end GeneralRect

/-! ### 2. `G_refl`-Orbit Atoms, Vertex Adjacency & Combinatorial Bounds -/

section OrbitAtoms
variable {L : Fin 4 → ℕ}

/-- `G_refl`-orbit of a plaquette `p` or link `e` (size `≤ 4`). -/
def plaqOrbit (p : Plaq4DZ L) : Finset (Plaq4DZ L) := (Finset.univ : Finset (Bool × Bool)).image (fun g => gActPlaq g p)
def linkOrbit (e : Link4D L) : Finset (Link4D L) := (Finset.univ : Finset (Bool × Bool)).image (fun g => gActLink g e)
lemma mem_plaqOrbit_self (p : Plaq4DZ L) : p ∈ plaqOrbit p := Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _, by simp [gActPlaq]⟩
lemma mem_linkOrbit_self (e : Link4D L) : e ∈ linkOrbit e := Finset.mem_image.mpr ⟨(false, false), Finset.mem_univ _, by simp [gActLink]⟩
lemma card_plaqOrbit_le_four (p : Plaq4DZ L) : (plaqOrbit p).card ≤ 4 := Finset.card_image_le.trans_eq (by decide)
lemma card_linkOrbit_le_four (e : Link4D L) : (linkOrbit e).card ≤ 4 := Finset.card_image_le.trans_eq (by decide)

lemma plaqOrbit_eq_of_mem {p q : Plaq4DZ L} (h : q ∈ plaqOrbit p) : plaqOrbit q = plaqOrbit p := by
  rcases Finset.mem_image.mp h with ⟨g₀, _, rfl⟩
  ext r; simp only [plaqOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨g, hr⟩ => ⟨(Bool.xor g.1 g₀.1, Bool.xor g.2 g₀.2), hr ▸ gActPlaq_mul g g₀ p⟩,
    fun ⟨g, hr⟩ => ⟨(Bool.xor g.1 g₀.1, Bool.xor g.2 g₀.2), by
      rw [← gActPlaq_mul]; convert hr using 2; ext <;> simp⟩⟩

lemma linkOrbit_eq_of_mem {e f : Link4D L} (h : f ∈ linkOrbit e) : linkOrbit f = linkOrbit e := by
  rcases Finset.mem_image.mp h with ⟨g₀, _, rfl⟩
  ext r; simp only [linkOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨g, hr⟩ => ⟨(Bool.xor g.1 g₀.1, Bool.xor g.2 g₀.2), hr ▸ gActLink_mul g g₀ e⟩,
    fun ⟨g, hr⟩ => ⟨(Bool.xor g.1 g₀.1, Bool.xor g.2 g₀.2), by
      rw [← gActLink_mul]; convert hr using 2; ext <;> simp⟩⟩

lemma disjoint_plaqOrbit_of_ne {p q : Plaq4DZ L} (h : plaqOrbit p ≠ plaqOrbit q) :
    Disjoint (plaqOrbit p) (plaqOrbit q) :=
  Finset.disjoint_left.mpr fun _ hrp hrq => h ((plaqOrbit_eq_of_mem hrp).symm.trans (plaqOrbit_eq_of_mem hrq))

lemma disjoint_linkOrbit_of_ne {e f : Link4D L} (h : linkOrbit e ≠ linkOrbit f) :
    Disjoint (linkOrbit e) (linkOrbit f) :=
  Finset.disjoint_left.mpr fun _ hre hrf => h ((linkOrbit_eq_of_mem hre).symm.trans (linkOrbit_eq_of_mem hrf))

/-- Finite set of all `G_refl`-orbits of plaquettes and links in box `L`. -/
def allPlaqOrbits (L : Fin 4 → ℕ) : Finset (Finset (Plaq4DZ L)) := (Finset.univ : Finset (Plaq4DZ L)).image plaqOrbit
def allLinkOrbits (L : Fin 4 → ℕ) : Finset (Finset (Link4D L)) := (Finset.univ : Finset (Link4D L)).image linkOrbit
lemma biUnion_allPlaqOrbits (L : Fin 4 → ℕ) : (allPlaqOrbits L).biUnion id = Finset.univ := by
  ext p; simp only [allPlaqOrbits, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
  exact ⟨plaqOrbit p, ⟨p, rfl⟩, mem_plaqOrbit_self p⟩
lemma biUnion_allLinkOrbits (L : Fin 4 → ℕ) : (allLinkOrbits L).biUnion id = Finset.univ := by
  ext e; simp only [allLinkOrbits, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
  exact ⟨linkOrbit e, ⟨e, rfl⟩, mem_linkOrbit_self e⟩

/-- `G_refl`-orbit atoms: either a plaquette orbit (`inl`) or a link orbit (`inr`). -/
abbrev OrbitAtom (L : Fin 4 → ℕ) := Finset (Plaq4DZ L) ⊕ Finset (Link4D L)

instance instDecidableEqOrbitAtom (L : Fin 4 → ℕ) : DecidableEq (OrbitAtom L) := Classical.decEq _

def allOrbitAtoms (L : Fin 4 → ℕ) : Finset (OrbitAtom L) :=
  (allPlaqOrbits L).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
  (allLinkOrbits L).map ⟨Sum.inr, Sum.inr_injective⟩

/-- Underlying links and sites of a `G_refl`-orbit atom. -/
def atomLinks : OrbitAtom L → Finset (Link4D L)
  | Sum.inl o => o.biUnion plaq4DEdges
  | Sum.inr o => o

def atomSites (a : OrbitAtom L) : Finset (Site4D L) := (atomLinks a).biUnion linkSites4D
def polymerSites (S : Finset (OrbitAtom L)) : Finset (Site4D L) := S.biUnion atomSites
def polymerLinks (S : Finset (OrbitAtom L)) : Finset (Link4D L) := S.biUnion atomLinks

/-- Vertex-overlap adjacency on `OrbitAtom L` and on atom sets. -/
def atomAdj (a b : OrbitAtom L) : Prop := ¬ Disjoint (atomSites a) (atomSites b)
instance instDecidableAtomAdj : DecidableRel (@atomAdj L) := fun _ _ => by unfold atomAdj; infer_instance
lemma atomAdj_symm {a b : OrbitAtom L} (h : atomAdj a b) : atomAdj b a := fun hd => h hd.symm
def atomAdjIn (S : Finset (OrbitAtom L)) (a b : OrbitAtom L) : Prop := a ∈ S ∧ b ∈ S ∧ atomAdj a b
def IsAtomConnected (S : Finset (OrbitAtom L)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (atomAdjIn S) a b

/-- Bound on links incident to a site `v : Site4D L` (`≤ 8`). -/
lemma card_linksTouchingSite_le (v : Site4D L) :
    ((Finset.univ : Finset (Link4D L)).filter fun e => v ∈ linkSites4D e).card ≤ 8 := by
  let f : Fin 4 × Bool → Option (Link4D L) := fun ⟨μ, b⟩ =>
    if b then if h : (v μ).1 < L μ then some ⟨μ, ⟨v, h⟩⟩ else none
    else if h : 0 < (v μ).1 then
      some ⟨μ, ⟨Function.update v μ ⟨(v μ).1 - 1, by have := (v μ).2; omega⟩, by simp; have := (v μ).2; omega⟩⟩
    else none
  have hsub : ((Finset.univ : Finset (Link4D L)).filter fun e => v ∈ linkSites4D e) ⊆
      (Finset.univ : Finset (Fin 4 × Bool)).biUnion fun p => (f p).toFinset := by
    intro ⟨μ, ⟨u, hu⟩⟩ he
    have hv := (Finset.mem_filter.mp he).2
    simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_biUnion.mpr ?_
    rcases hv with rfl | rfl
    · exact ⟨(μ, true), Finset.mem_univ _, by simp [f, hu]⟩
    · refine ⟨(μ, false), Finset.mem_univ _, ?_⟩
      have hpos : 0 < (stepSite u μ hu μ).1 := by simp [stepSite]
      simp only [f, Bool.false_eq_true, ↓reduceIte, hpos, ↓reduceDIte, Option.toFinset_some, Finset.mem_singleton]
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun ρ => by
        by_cases hρ : ρ = μ
        · subst hρ; apply Fin.ext; simp [stepSite]
        · simp [stepSite, hρ])))
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ p : Fin 4 × Bool, (f p).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _p : Fin 4 × Bool, 1 := Finset.sum_le_sum fun p _ => by cases f p <;> simp
    _ = 8 := by simp [Fintype.card_prod]

/-- Bound on plaquettes touching a site `v : Site4D L` (`≤ 24`). -/
lemma card_plaqsTouchingSite_le (v : Site4D L) :
    ((Finset.univ : Finset (Plaq4DZ L)).filter fun p => v ∈ (plaq4DEdges p).biUnion linkSites4D).card ≤ 24 := by
  let mkP2 : (Σ μ ν : Fin 4, PLift (μ < ν)) × Bool × Bool → Option (Plaq4DZ L) := fun ⟨⟨μ, ν, ⟨hlt⟩⟩, b1, b2⟩ =>
    let x1 : Option (Fin (L μ + 1)) := if b1 then if (v μ).1 < L μ then some (v μ) else none
      else if 0 < (v μ).1 then some ⟨(v μ).1 - 1, by have := (v μ).2; omega⟩ else none
    let x2 : Option (Fin (L ν + 1)) := if b2 then if (v ν).1 < L ν then some (v ν) else none
      else if 0 < (v ν).1 then some ⟨(v ν).1 - 1, by have := (v ν).2; omega⟩ else none
    match x1, x2 with
    | some c1, some c2 =>
      if h1 : c1.1 < L μ then if h2 : c2.1 < L ν then
        some ⟨μ, ν, ⟨Function.update (Function.update v μ c1) ν c2, hlt,
          by simpa [Function.update_of_ne (ne_of_lt hlt)] using h1, by simp [h2]⟩⟩
      else none else none
    | _, _ => none
  let Q : Finset ((Fin 4 × Fin 4) × Bool × Bool) := Finset.univ.filter fun q => q.1.1 < q.1.2
  let T : Finset (Plaq4DZ L) := Q.biUnion fun q =>
    if hlt : q.1.1 < q.1.2 then (mkP2 ⟨⟨q.1.1, q.1.2, ⟨hlt⟩⟩, q.2⟩).toFinset else ∅
  have hsub2 : ((Finset.univ : Finset (Plaq4DZ L)).filter fun p => v ∈ (plaq4DEdges p).biUnion linkSites4D) ⊆ T := by
    intro ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ hp
    rcases Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).2 with ⟨e, hep, hve⟩
    have hcases : (v = w) ∨ (v = stepSite w μ hμ) ∨ (v = stepSite w ν hν) ∨
        (v = stepSite (stepSite w μ hμ) ν (by simpa [stepSite, ne_of_gt hlt] using hν)) := by
      simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at hep
      rcases hep with rfl | rfl | rfl | rfl <;>
        (simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hve; rcases hve with rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · right; right; right; funext ρ
        by_cases h1 : ρ = ν
        · subst h1; apply Fin.ext; simp [stepSite, ne_of_gt hlt]
        · by_cases h2 : ρ = μ
          · subst h2; apply Fin.ext; simp [stepSite, ne_of_lt hlt]
          · simp [stepSite, h1, h2]
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hmem : ∀ b1 b2, (Function.update (Function.update v μ (w μ)) ν (w ν)) = w →
        (b1 = true → (v μ).1 = (w μ).1) → (b1 = false → (v μ).1 = (w μ).1 + 1) →
        (b2 = true → (v ν).1 = (w ν).1) → (b2 = false → (v ν).1 = (w ν).1 + 1) →
        (⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩ : Plaq4DZ L) ∈ T := fun b1 b2 hupd hb1t hb1f hb2t hb2f => by
      refine Finset.mem_biUnion.mpr ⟨((μ, ν), (b1, b2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      rw [dif_pos hlt]; dsimp only [mkP2]
      have hx1 : (if b1 = true then if (v μ).1 < L μ then some (v μ) else none
          else if 0 < (v μ).1 then some ⟨(v μ).1 - 1, by have := (v μ).2; omega⟩ else none) = some (w μ) := by
        cases b1
        · have := hb1f rfl; rw [if_neg (by decide), if_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        · have := hb1t rfl; rw [if_pos rfl, if_pos (by omega)]; congr 1; exact Fin.ext this
      have hx2 : (if b2 = true then if (v ν).1 < L ν then some (v ν) else none
          else if 0 < (v ν).1 then some ⟨(v ν).1 - 1, by have := (v ν).2; omega⟩ else none) = some (w ν) := by
        cases b2
        · have := hb2f rfl; rw [if_neg (by decide), if_pos (by omega)]; congr 1; exact Fin.ext (by dsimp; omega)
        · have := hb2t rfl; rw [if_pos rfl, if_pos (by omega)]; congr 1; exact Fin.ext this
      rw [hx1, hx2]; simp only [hμ, hν, ↓reduceDIte, Option.toFinset_some, Finset.mem_singleton]
      exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hupd.symm))))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hmem true true (funext fun ρ => by by_cases h1 : ρ = ν; (subst h1; simp); by_cases h2 : ρ = μ; (subst h2; simp [h1]); simp [h1])
        (fun _ => rfl) (by simp) (fun _ => rfl) (by simp)
    · exact hmem false true (funext fun ρ => by by_cases h1 : ρ = ν; (subst h1; simp [stepSite]); by_cases h2 : ρ = μ; (subst h2; simp [stepSite, h1]); simp [stepSite, h1])
        (by simp) (fun _ => by simp [stepSite]) (fun _ => by simp [stepSite, ne_of_gt hlt]) (by simp)
    · exact hmem true false (funext fun ρ => by by_cases h1 : ρ = ν; (subst h1; simp [stepSite]); by_cases h2 : ρ = μ; (subst h2; simp [stepSite, h1]); simp [stepSite, h1, h2])
        (fun _ => by simp [stepSite, ne_of_lt hlt]) (by simp) (by simp) (fun _ => by simp [stepSite])
    · exact hmem false false (funext fun ρ => by by_cases h1 : ρ = ν; (subst h1; simp [stepSite]); by_cases h2 : ρ = μ; (subst h2; simp [stepSite, h1]); simp [stepSite, h1, h2])
        (by simp) (fun _ => by simp [stepSite, ne_of_lt hlt]) (by simp) (fun _ => by simp [stepSite, ne_of_gt hlt])
  calc _ ≤ T.card := Finset.card_le_card hsub2
    _ ≤ ∑ q ∈ Q, (if hlt : q.1.1 < q.1.2 then (mkP2 ⟨⟨q.1.1, q.1.2, ⟨hlt⟩⟩, q.2⟩).toFinset else ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, 1 := Finset.sum_le_sum fun q _ => by
        by_cases hlt : q.1.1 < q.1.2
        · rw [dif_pos hlt]; cases mkP2 ⟨⟨q.1.1, q.1.2, ⟨hlt⟩⟩, q.2⟩ <;> simp
        · rw [dif_neg hlt]; simp
    _ = 24 := by decide

/-- At most `32` `G_refl`-orbit atoms touch any site `v : Site4D L`. -/
theorem card_atomsTouchingSite_le (v : Site4D L) :
    ((allOrbitAtoms L).filter fun a => v ∈ atomSites a).card ≤ 32 := by
  have hsub : ((allOrbitAtoms L).filter fun a => v ∈ atomSites a) ⊆
      (((Finset.univ : Finset (Plaq4DZ L)).filter fun p => v ∈ (plaq4DEdges p).biUnion linkSites4D).image (fun p => Sum.inl (plaqOrbit p))) ∪
      (((Finset.univ : Finset (Link4D L)).filter fun e => v ∈ linkSites4D e).image (fun e => Sum.inr (linkOrbit e))) := by
    intro a ha; rcases Finset.mem_filter.mp ha with ⟨haAll, hva⟩
    rcases Finset.mem_union.mp haAll with hP | hL
    · rcases Finset.mem_map.mp hP with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨p₀, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hva
      rcases hva with ⟨e, ⟨p, hp, hep⟩, hve⟩
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨e, hep, hve⟩⟩, congrArg Sum.inl (plaqOrbit_eq_of_mem hp)⟩)
    · rcases Finset.mem_map.mp hL with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hva
      rcases hva with ⟨e, he, hve⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩,
        congrArg Sum.inr (linkOrbit_eq_of_mem he)⟩)
  calc _ ≤ _ := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    _ ≤ _ := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ ≤ 24 + 8 := Nat.add_le_add (card_plaqsTouchingSite_le v) (card_linksTouchingSite_le v)
    _ = 32 := by norm_num

/-- Every `a ∈ allOrbitAtoms L` is adjacent to at most `128` atoms in `allOrbitAtoms L`. -/
theorem card_atomNeighbors_le {a : OrbitAtom L} (ha : a ∈ allOrbitAtoms L) :
    ((allOrbitAtoms L).filter fun b => atomAdj a b).card ≤ 128 := by
  have hrep : ∃ R : Finset (Site4D L), R.card ≤ 4 ∧ ∀ v ∈ atomSites a, ∃ g : Bool × Bool, gActSite g v ∈ R := by
    rcases Finset.mem_union.mp ha with hP | hL
    · rcases Finset.mem_map.mp hP with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨p₀, _, rfl⟩
      refine ⟨(plaq4DEdges p₀).biUnion linkSites4D, ?_, ?_⟩
      · rcases p₀ with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
        have h4 : (plaq4DEdges ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩).biUnion linkSites4D ⊆
            {w, stepSite w μ hμ, stepSite w ν hν, stepSite (stepSite w μ hμ) ν (by simpa [stepSite, ne_of_gt hlt] using hν)} := by
          intro v hv; rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
          simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;>
            (simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hve; rcases hve with rfl | rfl)
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self ..)))
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (funext fun ρ => ?_))))
            by_cases h1 : ρ = ν
            · subst h1; apply Fin.ext; simp [stepSite, ne_of_gt hlt]
            · by_cases h2 : ρ = μ
              · subst h2; apply Fin.ext; simp [stepSite, ne_of_lt hlt]
              · simp [stepSite, h1, h2]
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        exact (Finset.card_le_card h4).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))))
      · intro v hv; simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hv
        rcases hv with ⟨e, ⟨p, hp, hep⟩, hve⟩; rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
        rw [gActPlaq_edges, Finset.mem_image] at hep; rcases hep with ⟨e₀, he₀, rfl⟩
        rw [gActLink_linkSites4D, Finset.mem_image] at hve; rcases hve with ⟨v₀, hv₀, rfl⟩
        refine ⟨g, ?_⟩; rw [← gActSite_mul]; simp only [Bool.xor_self]
        have hid : gActSite (false, false) v₀ = v₀ := by simp [gActSite]
        rw [hid]; exact Finset.mem_biUnion.mpr ⟨e₀, he₀, hv₀⟩
    · rcases Finset.mem_map.mp hL with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
      refine ⟨linkSites4D e₀, Finset.card_le_two.trans (by norm_num), ?_⟩
      intro v hv; simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hv
      rcases hv with ⟨e, he, hve⟩; rcases Finset.mem_image.mp he with ⟨g, _, rfl⟩
      rw [gActLink_linkSites4D, Finset.mem_image] at hve; rcases hve with ⟨v₀, hv₀, rfl⟩
      refine ⟨g, ?_⟩; rw [← gActSite_mul]; simp only [Bool.xor_self]
      have hid : gActSite (false, false) v₀ = v₀ := by simp [gActSite]
      rwa [hid]
  have hinv_b : ∀ b ∈ allOrbitAtoms L, ∀ v ∈ atomSites b, ∀ g : Bool × Bool, gActSite g v ∈ atomSites b := fun b hb v hv g => by
    rcases Finset.mem_union.mp hb with hP | hL
    · rcases Finset.mem_map.mp hP with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨p₀, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hv ⊢
      rcases hv with ⟨e, ⟨p, hp, hep⟩, hve⟩
      refine ⟨gActLink g e, ⟨gActPlaq g p, ?_, gActPlaq_edges g p ▸ Finset.mem_image_of_mem _ hep⟩,
        gActLink_linkSites4D g e ▸ Finset.mem_image_of_mem _ hve⟩
      rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩; rw [← gActPlaq_mul]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · rcases Finset.mem_map.mp hL with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, atomSites, atomLinks, Finset.mem_biUnion] at hv ⊢
      rcases hv with ⟨e, he, hve⟩
      refine ⟨gActLink g e, ?_, gActLink_linkSites4D g e ▸ Finset.mem_image_of_mem _ hve⟩
      rcases Finset.mem_image.mp he with ⟨h, _, rfl⟩; rw [← gActLink_mul]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rcases hrep with ⟨R, hRcard, hR⟩
  have hsub : ((allOrbitAtoms L).filter fun b => atomAdj a b) ⊆
      R.biUnion fun v => (allOrbitAtoms L).filter fun b => v ∈ atomSites b := by
    intro b hb; rcases Finset.mem_filter.mp hb with ⟨hbAll, hadj⟩
    rcases Finset.not_disjoint_iff.mp hadj with ⟨v, hva, hvb⟩; rcases hR v hva with ⟨g, hgR⟩
    exact Finset.mem_biUnion.mpr ⟨gActSite g v, hgR, Finset.mem_filter.mpr ⟨hbAll, hinv_b b hbAll v hvb g⟩⟩
  calc _ ≤ _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ R, 32 := Finset.sum_le_sum fun v _ => card_atomsTouchingSite_le v
    _ = R.card * 32 := by simp
    _ ≤ 4 * 32 := Nat.mul_le_mul_right 32 hRcard
    _ = 128 := by norm_num

/-- `(x_0, x_3)` diameter of a single `G_refl`-orbit atom is `≤ 2`. -/
lemma d1_03_atomSites_le {a : OrbitAtom L} (ha : a ∈ allOrbitAtoms L)
    {v₁ v₂ : Site4D L} (h1 : v₁ ∈ atomSites a) (h2 : v₂ ∈ atomSites a) :
    d1_03 ((v₁ 0).1, (v₁ 3).1) ((v₂ 0).1, (v₂ 3).1) ≤ 2 := by
  have hstep : ∀ (u : Site4D L) (μ : Fin 4) (hμ : (u μ).1 < L μ),
      d1_03 ((u 0).1, (u 3).1) (((stepSite u μ hμ) 0).1, ((stepSite u μ hμ) 3).1) ≤ 1 := fun u μ hμ => by
    fin_cases μ <;> simp [stepSite, d1_03]
  have hlink : ∀ (e : Link4D L) {u w : Site4D L}, u ∈ linkSites4D e → w ∈ linkSites4D e →
      d1_03 ((u 0).1, (u 3).1) ((w 0).1, (w 3).1) ≤ 1 := fun e u w hu hw => by
    rcases e with ⟨μ, ⟨x, hx⟩⟩; simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · simp [d1_03]
    · exact hstep _ μ hx
    · rw [d1_03_symm]; exact hstep _ μ hx
    · simp [d1_03]
  have hg03 : ∀ (g : Bool × Bool) (u : Site4D L), ((gActSite g u 0).1, (gActSite g u 3).1) = ((u 0).1, (u 3).1) := fun g u => by
    have ⟨h0, h3⟩ := gActSite_preserves_03 g u; rw [h0, h3]
  rcases Finset.mem_union.mp ha with hP | hL
  · rcases Finset.mem_map.mp hP with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨p₀, _, rfl⟩
    have hin : ∀ v ∈ atomSites (Sum.inl (plaqOrbit p₀)), ∃ v₀ ∈ (plaq4DEdges p₀).biUnion linkSites4D,
        ((v 0).1, (v 3).1) = ((v₀ 0).1, (v₀ 3).1) := fun v hv => by
      simp only [atomSites, atomLinks, Finset.mem_biUnion] at hv
      rcases hv with ⟨e, ⟨p, hp, hep⟩, hve⟩; rcases Finset.mem_image.mp hp with ⟨g, _, rfl⟩
      rw [gActPlaq_edges, Finset.mem_image] at hep; rcases hep with ⟨e₀, he₀, rfl⟩
      rw [gActLink_linkSites4D, Finset.mem_image] at hve; rcases hve with ⟨v₀, hv₀, rfl⟩
      exact ⟨v₀, Finset.mem_biUnion.mpr ⟨e₀, he₀, hv₀⟩, hg03 g v₀⟩
    rcases hin v₁ h1 with ⟨u₁, hu₁, heq₁⟩; rcases hin v₂ h2 with ⟨u₂, hu₂, heq₂⟩; rw [heq₁, heq₂]
    rcases p₀ with ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩
    have hbox : ∀ u ∈ (plaq4DEdges ⟨μ, ν, ⟨w, hlt, hμ, hν⟩⟩).biUnion linkSites4D,
        (w 0).1 ≤ (u 0).1 ∧ (u 0).1 ≤ (w 0).1 + 1 ∧ (w 3).1 ≤ (u 3).1 ∧ (u 3).1 ≤ (w 3).1 + 1 := fun u hu => by
      rcases Finset.mem_biUnion.mp hu with ⟨e, he, hue⟩
      simp only [plaq4DEdges, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        (simp only [linkSites4D, Finset.mem_insert, Finset.mem_singleton] at hue; rcases hue with rfl | rfl)
      all_goals (fin_cases μ <;> fin_cases ν <;> simp [stepSite] at hlt ⊢)
    have b1 := hbox u₁ hu₁; have b2 := hbox u₂ hu₂; unfold d1_03; omega
  · rcases Finset.mem_map.mp hL with ⟨o, ho, rfl⟩; rcases Finset.mem_image.mp ho with ⟨e₀, _, rfl⟩
    have hin : ∀ v ∈ atomSites (Sum.inr (linkOrbit e₀)), ∃ v₀ ∈ linkSites4D e₀,
        ((v 0).1, (v 3).1) = ((v₀ 0).1, (v₀ 3).1) := fun v hv => by
      simp only [atomSites, atomLinks, Finset.mem_biUnion] at hv
      rcases hv with ⟨e, he, hve⟩; rcases Finset.mem_image.mp he with ⟨g, _, rfl⟩
      rw [gActLink_linkSites4D, Finset.mem_image] at hve; rcases hve with ⟨v₀, hv₀, rfl⟩
      exact ⟨v₀, hv₀, hg03 g v₀⟩
    rcases hin v₁ h1 with ⟨u₁, hu₁, heq₁⟩; rcases hin v₂ h2 with ⟨u₂, hu₂, heq₂⟩
    rw [heq₁, heq₂]; exact (hlink e₀ hu₁ hu₂).trans (by norm_num)

/-- `(x_0, x_3)` diameter of any connected `G_refl`-orbit atom cluster `γ` is `≤ 2 * γ.card`. -/
theorem d1_03_le_of_atom_connected {γ : Finset (OrbitAtom L)} (hSub : γ ⊆ allOrbitAtoms L)
    (hConn : IsAtomConnected γ) {v₁ v₂ : Site4D L} (h1 : v₁ ∈ polymerSites γ) (h2 : v₂ ∈ polymerSites γ) :
    d1_03 ((v₁ 0).1, (v₁ 3).1) ((v₂ 0).1, (v₂ 3).1) ≤ 2 * γ.card := by
  classical
  rcases Finset.mem_biUnion.mp h1 with ⟨a₁, ha₁, hv₁⟩
  rcases Finset.mem_biUnion.mp h2 with ⟨a₂, ha₂, hv₂⟩
  let ball : ℕ → Finset (OrbitAtom L) := fun k =>
    Nat.rec {a₁} (fun _ S => S ∪ γ.filter fun b => ∃ a ∈ S, atomAdj a b) k
  have hSubB : ∀ k, ball k ⊆ γ := fun k => by
    induction k with | zero => simp [ball, ha₁] | succ k ih => exact Finset.union_subset ih (Finset.filter_subset _ _)
  have hMono : ∀ k, ball k ⊆ ball (k + 1) := fun _ => Finset.subset_union_left
  have hDist : ∀ k, ∀ b ∈ ball k, ∀ v ∈ atomSites b,
      d1_03 ((v₁ 0).1, (v₁ 3).1) ((v 0).1, (v 3).1) ≤ 2 * (k + 1) := fun k => by
    induction k with
    | zero => intro b hb v hv; rw [Finset.mem_singleton.mp hb] at hv; exact d1_03_atomSites_le (hSub ha₁) hv₁ hv
    | succ k ih =>
      intro b hb v hv; rcases Finset.mem_union.mp hb with hbk | hbNew
      · exact (ih b hbk v hv).trans (by omega)
      · rcases (Finset.mem_filter.mp hbNew).2 with ⟨a, ha, hadj⟩
        rcases Finset.not_disjoint_iff.mp hadj with ⟨w, hwa, hwb⟩
        have t := d1_03_triangle ((v₁ 0).1, (v₁ 3).1) ((w 0).1, (w 3).1) ((v 0).1, (v 3).1)
        have h1' := ih a ha w hwa; have h2' := d1_03_atomSites_le (hSub (Finset.mem_filter.mp hbNew).1) hwb hv; omega
  have hStab : ∃ k < γ.card, ball (k + 1) = ball k := Classical.byContradiction fun hNo => by
    push Not at hNo
    have hGrow : ∀ k ≤ γ.card, k + 1 ≤ (ball k).card := fun k => by
      induction k with
      | zero => intro _; simp [ball]
      | succ k ih =>
        intro hk
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hMono k, (hNo k (by omega)).symm⟩)
        have := ih (by omega); omega
    have h1' := hGrow γ.card le_rfl; have h2' := Finset.card_le_card (hSubB γ.card); omega
  obtain ⟨k, hkLt, hkEq⟩ := hStab
  have ha₁In : ∀ m, a₁ ∈ ball m := fun m => by induction m with | zero => simp [ball] | succ m ih => exact hMono m ih
  have hReach : ∀ {b}, Relation.ReflTransGen (atomAdjIn γ) a₁ b → b ∈ ball k := fun hr => by
    induction hr with
    | refl => exact ha₁In k
    | @tail x y _ hxy ih => rw [← hkEq]; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxy.2.1, x, ih, hxy.2.2⟩)
  exact (hDist k a₂ (hReach (hConn a₁ ha₁ a₂ ha₂)) v₂ hv₂).trans (by omega)

end OrbitAtoms

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
