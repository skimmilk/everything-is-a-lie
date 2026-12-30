/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PlanarRayParity

/-!
# Torus Peierls Separation via Planar Lift and Mod-2 Ray Parity

Proves `torus_peierls_separation`: for any even `N ≥ 4`, any cell set `S ⊆ T²_N`, and any
`p ∈ S`, `q ∉ S`, `torusBoundary S` contains a connected dual-edge subset `Γ` which is either:
- a small contour (`4 ≤ Γ.card < N / 2`) crossing the rightward horizontal ray from `p` or `q`
  at distance `t < Γ.card`, or
- a large contour (`Γ.card = N / 2`) intersecting the fixed canonical bridge `canonBridgeEdges N p q`
  of size `≤ N`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped BigOperators

/-- Project a `ℤ²` dual edge modulo `N` to `T²_N`. -/
def projDual {N : ℕ} (hN : 0 < N) (e : ZDualEdge) : DualEdge N :=
  ⟨e.isVert,
   (⟨(e.base.1 % (N : ℤ)).toNat, by
      have h1 := Int.emod_nonneg e.base.1 (by positivity : (N : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos e.base.1 (by positivity : (0 : ℤ) < (N : ℤ))
      omega⟩,
    ⟨(e.base.2 % (N : ℤ)).toNat, by
      have h1 := Int.emod_nonneg e.base.2 (by positivity : (N : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos e.base.2 (by positivity : (0 : ℤ) < (N : ℤ))
      omega⟩)⟩

private lemma projDual_adj {N : ℕ} (hN : 0 < N) {e₁ e₂ : ZDualEdge} (h : ZDualEdgeAdj e₁ e₂) :
    DualEdgeAdj (projDual hN e₁) (projDual hN e₂) := by
  have hmod1 : ∀ z : ℤ, ((z % (N : ℤ)).toNat + 1) % N = ((z + 1) % (N : ℤ)).toNat := fun z => by
    have h0 := Int.emod_nonneg z (by positivity : (N : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos z (by positivity : (0 : ℤ) < (N : ℤ))
    have h5 : (z + 1) % (N : ℤ) = (z % (N : ℤ) + 1) % (N : ℤ) := by
      conv_rhs => rw [Int.add_emod, Int.emod_emod]
      rw [Int.add_emod]
    rw [h5]
    by_cases hlt : z % (N : ℤ) + 1 < (N : ℤ)
    · rw [Int.emod_eq_of_lt (by omega) hlt, Nat.mod_eq_of_lt (by omega)]; omega
    · have heq : z % (N : ℤ) + 1 = (N : ℤ) := by omega
      rw [heq, Int.emod_self, show (z % (N : ℤ)).toNat + 1 = N by omega, Nat.mod_self]; rfl
  rcases h with ⟨b₁, b₂, heq⟩
  refine ⟨b₁, b₂, ?_⟩
  have hv : ∀ (e : ZDualEdge) (b : Bool),
      ((dualVert (projDual hN e) b).1.1, (dualVert (projDual hN e) b).2.1) =
      (((zDualVert e b).1 % (N : ℤ)).toNat, ((zDualVert e b).2 % (N : ℤ)).toNat) := fun e b => by
    rcases e with ⟨iv, ⟨x, y⟩⟩
    cases iv <;> cases b <;> simp [dualVert, zDualVert, projDual, finSuccMod, hmod1]
  have h1 := hv e₁ b₁; have h2 := hv e₂ b₂; rw [heq] at h1
  rcases Prod.mk.inj (h1.trans h2.symm) with ⟨ha, hb⟩
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

/-- Connected `ℤ²` dual-edge set of size `≤ N` projects injectively to `T²_N`. -/
private lemma projDual_injOn_of_connected {N : ℕ} (hN : 0 < N) {Γ : Finset ZDualEdge}
    (hconn : ∀ e₁ ∈ Γ, ∀ e₂ ∈ Γ, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ ZDualEdgeAdj a b) e₁ e₂)
    (hcard : Γ.card ≤ N) : Set.InjOn (projDual hN) (Γ : Set ZDualEdge) := by
  intro e₁ he₁ e₂ he₂ hproj
  have ⟨hd1, hd2⟩ := zConnected_base_dist_lt hconn he₁ he₂
  have h1 := congrArg DualEdge.isVert hproj
  have h2 := congrArg (fun e => e.base.1.1) hproj
  have h3 := congrArg (fun e => e.base.2.1) hproj
  dsimp only [projDual] at h1 h2 h3
  have hx : e₁.base.1 = e₂.base.1 := by
    have ha1 := Int.emod_nonneg e₁.base.1 (by positivity : (N : ℤ) ≠ 0)
    have ha2 := Int.emod_nonneg e₂.base.1 (by positivity : (N : ℤ) ≠ 0)
    have hmod : e₁.base.1 % (N : ℤ) = e₂.base.1 % (N : ℤ) := by omega
    rcases Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod) with ⟨q, hq⟩
    have := abs_le.mp (show |e₁.base.1 - e₂.base.1| ≤ (N : ℤ) - 1 by omega)
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  have hy : e₁.base.2 = e₂.base.2 := by
    have ha1 := Int.emod_nonneg e₁.base.2 (by positivity : (N : ℤ) ≠ 0)
    have ha2 := Int.emod_nonneg e₂.base.2 (by positivity : (N : ℤ) ≠ 0)
    have hmod : e₁.base.2 % (N : ℤ) = e₂.base.2 % (N : ℤ) := by omega
    rcases Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod) with ⟨q, hq⟩
    have := abs_le.mp (show |e₁.base.2 - e₂.base.2| ≤ (N : ℤ) - 1 by omega)
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq; omega
  exact ZDualEdge.ext h1 (Prod.ext hx hy)

/-- Extract a connected subset of exact size `m` containing `e₀` from any connected `ℤ²` dual-edge
set `Γ` of size `≥ m ≥ 1`. -/
private lemma exists_connected_subset_card {Γ : Finset ZDualEdge} {e₀ : ZDualEdge}
    (he₀ : e₀ ∈ Γ)
    (hconn : ∀ e₁ ∈ Γ, ∀ e₂ ∈ Γ, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ ZDualEdgeAdj a b) e₁ e₂) :
    ∀ m : ℕ, 1 ≤ m → m ≤ Γ.card →
      ∃ Γ' ⊆ Γ, e₀ ∈ Γ' ∧ Γ'.card = m ∧
        (∀ e₁ ∈ Γ', ∀ e₂ ∈ Γ', Relation.ReflTransGen (fun a b => a ∈ Γ' ∧ b ∈ Γ' ∧ ZDualEdgeAdj a b) e₁ e₂) := by
  intro m hm hle
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hm' : m' = 0
    · subst hm'
      exact ⟨{e₀}, Finset.singleton_subset_iff.mpr he₀, Finset.mem_singleton_self _, Finset.card_singleton _,
        fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
    · obtain ⟨Γ', hsub', he₀', hcard', hconn'⟩ := ih (by omega) (by omega)
      have hne : (Γ \ Γ').Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub']; omega
      obtain ⟨w, hw⟩ := hne
      have hwΓ : w ∈ Γ := (Finset.mem_sdiff.mp hw).1
      have hw' : w ∉ Γ' := (Finset.mem_sdiff.mp hw).2
      have hex_step : ∀ y, Relation.ReflTransGen (fun a b => a ∈ Γ ∧ b ∈ Γ ∧ ZDualEdgeAdj a b) e₀ y →
          y ∉ Γ' → ∃ a ∈ Γ', ∃ b ∈ Γ, b ∉ Γ' ∧ ZDualEdgeAdj a b := fun y hpath => by
        induction hpath with
        | refl => intro h; exact absurd he₀' h
        | @tail x z _ hxz ihp =>
          intro hz'
          by_cases hx : x ∈ Γ'
          · exact ⟨x, hx, z, hxz.2.1, hz', hxz.2.2⟩
          · exact ihp hx
      obtain ⟨a, ha', b, hbΓ, hb', hab⟩ := hex_step w (hconn e₀ he₀ w hwΓ) hw'
      let Γ'' := insert b Γ'
      refine ⟨Γ'', Finset.insert_subset hbΓ hsub', Finset.mem_insert_of_mem he₀',
        by rw [Finset.card_insert_of_notMem hb', hcard'], ?_⟩
      intro e₁ he₁ e₂ he₂
      have hlift : ∀ x y, Relation.ReflTransGen (fun u v => u ∈ Γ' ∧ v ∈ Γ' ∧ ZDualEdgeAdj u v) x y →
          Relation.ReflTransGen (fun u v => u ∈ Γ'' ∧ v ∈ Γ'' ∧ ZDualEdgeAdj u v) x y := fun x y h => by
        induction h with
        | refl => exact .refl
        | tail _ hxy ih => exact ih.tail ⟨Finset.mem_insert_of_mem hxy.1, Finset.mem_insert_of_mem hxy.2.1, hxy.2.2⟩
      have hab'' : Relation.ReflTransGen (fun u v => u ∈ Γ'' ∧ v ∈ Γ'' ∧ ZDualEdgeAdj u v) a b :=
        .single ⟨Finset.mem_insert_of_mem ha', Finset.mem_insert_self _ _, hab⟩
      have hba'' : Relation.ReflTransGen (fun u v => u ∈ Γ'' ∧ v ∈ Γ'' ∧ ZDualEdgeAdj u v) b a :=
        .single ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha', zDualEdgeAdj_symm hab⟩
      rcases Finset.mem_insert.mp he₁ with rfl | h1 <;> rcases Finset.mem_insert.mp he₂ with rfl | h2
      · exact .refl
      · exact hba''.trans (hlift a e₂ (hconn' a ha' e₂ h2))
      · exact (hlift e₁ a (hconn' e₁ h1 a ha')).trans hab''
      · exact hlift e₁ e₂ (hconn' e₁ h1 e₂ h2)

/-- Fixed canonical bridge of `≤ N` dual edges connecting `p` and `q` on `T²_N`. -/
def canonBridgeEdges (N : ℕ) (hN : 0 < N) (p q : Fin N × Fin N) : Finset (DualEdge N) :=
  let dx : ℤ := if (q.1.1 : ℤ) - (p.1.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.1.1 : ℤ) - (p.1.1 : ℤ) then (q.1.1 : ℤ) - (p.1.1 : ℤ)
      else (q.1.1 : ℤ) - (p.1.1 : ℤ) + (N : ℤ)
    else (q.1.1 : ℤ) - (p.1.1 : ℤ) - (N : ℤ)
  let dy : ℤ := if (q.2.1 : ℤ) - (p.2.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.2.1 : ℤ) - (p.2.1 : ℤ) then (q.2.1 : ℤ) - (p.2.1 : ℤ)
      else (q.2.1 : ℤ) - (p.2.1 : ℤ) + (N : ℤ)
    else (q.2.1 : ℤ) - (p.2.1 : ℤ) - (N : ℤ)
  let hx := (Finset.range dx.natAbs).image fun (t : ℕ) =>
    projDual hN ⟨false, (if 0 ≤ dx then (p.1.1 : ℤ) + (t : ℤ) else (p.1.1 : ℤ) - (t : ℤ) - 1, (p.2.1 : ℤ))⟩
  let hy := (Finset.range dy.natAbs).image fun (t : ℕ) =>
    projDual hN ⟨true, ((p.1.1 : ℤ) + dx, if 0 ≤ dy then (p.2.1 : ℤ) + (t : ℤ) else (p.2.1 : ℤ) - (t : ℤ) - 1)⟩
  hx ∪ hy

theorem card_canonBridgeEdges_le (N : ℕ) (hN : 4 ≤ N) (hNeven : N % 2 = 0) (p q : Fin N × Fin N) :
    (canonBridgeEdges N (by omega) p q).card ≤ N := by
  dsimp only [canonBridgeEdges]
  set dx : ℤ := if (q.1.1 : ℤ) - (p.1.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.1.1 : ℤ) - (p.1.1 : ℤ) then (q.1.1 : ℤ) - (p.1.1 : ℤ)
      else (q.1.1 : ℤ) - (p.1.1 : ℤ) + (N : ℤ)
    else (q.1.1 : ℤ) - (p.1.1 : ℤ) - (N : ℤ)
  set dy : ℤ := if (q.2.1 : ℤ) - (p.2.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.2.1 : ℤ) - (p.2.1 : ℤ) then (q.2.1 : ℤ) - (p.2.1 : ℤ)
      else (q.2.1 : ℤ) - (p.2.1 : ℤ) + (N : ℤ)
    else (q.2.1 : ℤ) - (p.2.1 : ℤ) - (N : ℤ)
  have hdx : dx.natAbs ≤ N / 2 := by dsimp [dx]; split_ifs <;> omega
  have hdy : dy.natAbs ≤ N / 2 := by dsimp [dy]; split_ifs <;> omega
  calc _ ≤ ((Finset.range dx.natAbs).image _).card + ((Finset.range dy.natAbs).image _).card := Finset.card_union_le _ _
    _ ≤ (Finset.range dx.natAbs).card + (Finset.range dy.natAbs).card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = dx.natAbs + dy.natAbs := by rw [Finset.card_range, Finset.card_range]
    _ ≤ N := by omega

/-- Horizontal-ray edge starting at cell `z` at distance `t` to the right on `T²_N`. -/
def horizRayEdge (N : ℕ) (hN : 0 < N) (z : Fin N × Fin N) (t : ℕ) : DualEdge N :=
  ⟨false, (⟨(z.1.1 + t) % N, Nat.mod_lt _ hN⟩, z.2)⟩

/-- **Torus Peierls Separation Theorem:**
any cell set `S ⊆ T²_N` (`N ≥ 4` even) with `p ∈ S` and `q ∉ S` has a connected boundary contour
`Γ ⊆ torusBoundary S` that is either a small loop (`4 ≤ Γ.card < N / 2`) crossing the rightward
ray from `p` or `q` within distance `< Γ.card`, or a large contour (`Γ.card = N / 2`) hitting
`canonBridgeEdges N p q`. -/
theorem torus_peierls_separation {N : ℕ} (hN : 4 ≤ N) (hNeven : N % 2 = 0)
    (S : Finset (Fin N × Fin N)) {p q : Fin N × Fin N} (hp : p ∈ S) (hq : q ∉ S) :
    ∃ Γ ⊆ torusBoundary S, IsConnectedDual Γ ∧
      ((4 ≤ Γ.card ∧ Γ.card < N / 2 ∧
          ∃ t < Γ.card, horizRayEdge N (by omega) p t ∈ Γ ∨ horizRayEdge N (by omega) q t ∈ Γ) ∨
       (Γ.card = N / 2 ∧ ∃ e ∈ canonBridgeEdges N (by omega) p q, e ∈ Γ)) := by
  have hN0 : 0 < N := by omega
  let pZ : ℤ × ℤ := ((p.1.1 : ℤ), (p.2.1 : ℤ))
  let dx : ℤ := if (q.1.1 : ℤ) - (p.1.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.1.1 : ℤ) - (p.1.1 : ℤ) then (q.1.1 : ℤ) - (p.1.1 : ℤ)
      else (q.1.1 : ℤ) - (p.1.1 : ℤ) + (N : ℤ)
    else (q.1.1 : ℤ) - (p.1.1 : ℤ) - (N : ℤ)
  let dy : ℤ := if (q.2.1 : ℤ) - (p.2.1 : ℤ) ≤ (N : ℤ) / 2 then
      if -((N : ℤ) / 2) ≤ (q.2.1 : ℤ) - (p.2.1 : ℤ) then (q.2.1 : ℤ) - (p.2.1 : ℤ)
      else (q.2.1 : ℤ) - (p.2.1 : ℤ) + (N : ℤ)
    else (q.2.1 : ℤ) - (p.2.1 : ℤ) - (N : ℤ)
  let qZ : ℤ × ℤ := (pZ.1 + dx, pZ.2 + dy)
  have hdx_bd : |dx| ≤ (N : ℤ) / 2 := by dsimp [dx]; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hdy_bd : |dy| ≤ (N : ℤ) / 2 := by dsimp [dy]; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  let projCell : ℤ × ℤ → Fin N × Fin N := fun c =>
    (⟨(c.1 % (N : ℤ)).toNat, by
        have := Int.emod_nonneg c.1 (by positivity : (N : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos c.1 (by positivity : (0 : ℤ) < (N : ℤ)); omega⟩,
     ⟨(c.2 % (N : ℤ)).toNat, by
        have := Int.emod_nonneg c.2 (by positivity : (N : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos c.2 (by positivity : (0 : ℤ) < (N : ℤ)); omega⟩)
  have hproj_p : projCell pZ = p := by
    ext <;> simp [projCell, pZ, Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr p.1.2),
      Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr p.2.2)]
  have hproj_q : projCell qZ = q := by
    have h1 : (pZ.1 + dx) % (N : ℤ) = (q.1.1 : ℤ) := by
      dsimp [pZ, dx]; split_ifs
      · rw [show (p.1.1 : ℤ) + ((q.1.1 : ℤ) - (p.1.1 : ℤ)) = (q.1.1 : ℤ) by ring]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.1.2)
      · rw [show (p.1.1 : ℤ) + ((q.1.1 : ℤ) - (p.1.1 : ℤ) + (N : ℤ)) = (q.1.1 : ℤ) + (N : ℤ) by ring, Int.add_emod_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.1.2)
      · rw [show (p.1.1 : ℤ) + ((q.1.1 : ℤ) - (p.1.1 : ℤ) - (N : ℤ)) = (q.1.1 : ℤ) - (N : ℤ) by ring, Int.sub_emod_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.1.2)
    have h2 : (pZ.2 + dy) % (N : ℤ) = (q.2.1 : ℤ) := by
      dsimp [pZ, dy]; split_ifs
      · rw [show (p.2.1 : ℤ) + ((q.2.1 : ℤ) - (p.2.1 : ℤ)) = (q.2.1 : ℤ) by ring]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.2.2)
      · rw [show (p.2.1 : ℤ) + ((q.2.1 : ℤ) - (p.2.1 : ℤ) + (N : ℤ)) = (q.2.1 : ℤ) + (N : ℤ) by ring, Int.add_emod_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.2.2)
      · rw [show (p.2.1 : ℤ) + ((q.2.1 : ℤ) - (p.2.1 : ℤ) - (N : ℤ)) = (q.2.1 : ℤ) - (N : ℤ) by ring, Int.sub_emod_right]
        exact Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr q.2.2)
    ext <;> simp [projCell, qZ, h1, h2]
  let boxRad : ℤ := (N : ℤ) + 2
  let box : Finset (ℤ × ℤ) := Finset.Icc (pZ.1 - boxRad) (pZ.1 + boxRad) ×ˢ Finset.Icc (pZ.2 - boxRad) (pZ.2 + boxRad)
  let A : Finset (ℤ × ℤ) := box.filter fun c => projCell c ∈ S
  have hpA : pZ ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      by rwa [hproj_p]⟩
  have hqA : qZ ∉ A := fun h => hq (hproj_q ▸ (Finset.mem_filter.mp h).2)
  let E := zBoundary A
  have hsep_all : rayParity E pZ ≠ rayParity E qZ := by
    rw [rayParity_zBoundary, rayParity_zBoundary]; simp [hpA, hqA]
  have hex_comp : ∃ e_rep ∈ E, rayParity (zComp E e_rep) pZ ≠ rayParity (zComp E e_rep) qZ := by
    suffices ∀ F : Finset ZDualEdge, (∀ e ∈ F, zComp E e ⊆ F) → F ⊆ E →
        rayParity F pZ ≠ rayParity F qZ →
        ∃ e_rep ∈ F, rayParity (zComp E e_rep) pZ ≠ rayParity (zComp E e_rep) qZ by
      exact this E (fun e _ x hx => (mem_zComp_iff.mp hx).1) Finset.Subset.rfl hsep_all
    intro F
    induction hcard : F.card using Nat.strong_induction_on generalizing F with
    | h n ih =>
      intro hclosed hFsub hsep
      have hFne : F.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp [rayParity] at hsep
      obtain ⟨e₁, he₁⟩ := hFne
      let C₁ := zComp E e₁
      have hC₁_sub : C₁ ⊆ F := hclosed e₁ he₁
      have he₁_C₁ : e₁ ∈ C₁ := mem_zComp_iff.mpr ⟨hFsub he₁, .refl⟩
      by_cases hC₁_sep : rayParity C₁ pZ ≠ rayParity C₁ qZ
      · exact ⟨e₁, he₁, hC₁_sep⟩
      · push Not at hC₁_sep
        let F' := F \ C₁
        have hdisj : Disjoint C₁ F' := disjoint_sdiff_self_right
        have hunion : C₁ ∪ F' = F := Finset.union_sdiff_of_subset hC₁_sub
        have hsep' : rayParity F' pZ ≠ rayParity F' qZ := by
          rw [← hunion, rayParity_union_disjoint hdisj, rayParity_union_disjoint hdisj, hC₁_sep] at hsep
          intro heq; exact hsep (by rw [heq])
        have hclosed' : ∀ e ∈ F', zComp E e ⊆ F' := fun e he x hx => by
          refine Finset.mem_sdiff.mpr ⟨hclosed e (Finset.mem_sdiff.mp he).1 hx, fun hxC₁ => ?_⟩
          have hsym : ∀ a b, Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ ZDualEdgeAdj u v) a b →
              Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ ZDualEdgeAdj u v) b a := fun a b h => by
            induction h with
            | refl => exact .refl
            | tail _ hxy ihs => exact .head ⟨hxy.2.1, hxy.1, zDualEdgeAdj_symm hxy.2.2⟩ ihs
          have heC₁ : e ∈ C₁ := mem_zComp_iff.mpr
            ⟨hFsub (Finset.mem_sdiff.mp he).1, (mem_zComp_iff.mp hxC₁).2.trans (hsym e x (mem_zComp_iff.mp hx).2)⟩
          exact (Finset.mem_sdiff.mp he).2 heC₁
        have hlt : F'.card < n := by
          rw [← hcard]; exact Finset.card_lt_card (Finset.sdiff_ssubset hC₁_sub ⟨e₁, he₁_C₁⟩)
        obtain ⟨er, her, hsep_r⟩ := ih F'.card hlt F' rfl hclosed' (Finset.sdiff_subset.trans hFsub) hsep'
        exact ⟨er, (Finset.mem_sdiff.mp her).1, hsep_r⟩
  obtain ⟨e_rep, _, hΓ_sep⟩ := hex_comp
  let ΓZ := zComp E e_rep
  have hΓZ_even : ∀ v, zDegOdd ΓZ v = false := zComp_deg_even (zBoundary_deg_even A) e_rep
  have hΓZ_conn : ∀ e₁ ∈ ΓZ, ∀ e₂ ∈ ΓZ,
      Relation.ReflTransGen (fun a b => a ∈ ΓZ ∧ b ∈ ΓZ ∧ ZDualEdgeAdj a b) e₁ e₂ := by
    have hsym : ∀ a b, Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ ZDualEdgeAdj u v) a b →
        Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ ZDualEdgeAdj u v) b a := fun a b h => by
      induction h with
      | refl => exact .refl
      | tail _ hxy ihs => exact .head ⟨hxy.2.1, hxy.1, zDualEdgeAdj_symm hxy.2.2⟩ ihs
    intro e₁ he₁ e₂ he₂
    have hpath := (hsym e_rep e₁ (mem_zComp_iff.mp he₁).2).trans (mem_zComp_iff.mp he₂).2
    have hlift : ∀ x, Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ ZDualEdgeAdj u v) e₁ x →
        Relation.ReflTransGen (fun u v => u ∈ ΓZ ∧ v ∈ ΓZ ∧ ZDualEdgeAdj u v) e₁ x := fun x hx => by
      induction hx with
      | refl => exact .refl
      | @tail a b hra hab ih =>
        exact ih.tail ⟨mem_zComp_iff.mpr ⟨hab.1, (mem_zComp_iff.mp he₁).2.trans hra⟩,
          mem_zComp_iff.mpr ⟨hab.2.1, (mem_zComp_iff.mp he₁).2.trans (hra.tail hab)⟩, hab.2.2⟩
    exact hlift e₂ hpath
  have hproj_bdry : ∀ e ∈ E, e.cellA ∈ box → e.cellB ∈ box → projDual hN0 e ∈ torusBoundary S := fun e he hA hB => by
    have hne := (mem_zBoundary_iff A e).mp he
    simp only [A, Finset.mem_filter, hA, hB, true_and] at hne
    have hAeq : (projDual hN0 e).cellA = projCell e.cellA := rfl
    have hBeq : (projDual hN0 e).cellB = projCell e.cellB := by
      have hmod1 : ∀ z : ℤ, ((z % (N : ℤ)).toNat + 1) % N = ((z + 1) % (N : ℤ)).toNat := fun z => by
        have h0 := Int.emod_nonneg z (by positivity : (N : ℤ) ≠ 0)
        have h1 := Int.emod_lt_of_pos z (by positivity : (0 : ℤ) < (N : ℤ))
        have h5 : (z + 1) % (N : ℤ) = (z % (N : ℤ) + 1) % (N : ℤ) := by
          conv_rhs => rw [Int.add_emod, Int.emod_emod]
          rw [Int.add_emod]
        rw [h5]
        by_cases hlt : z % (N : ℤ) + 1 < (N : ℤ)
        · rw [Int.emod_eq_of_lt (by omega) hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have heq : z % (N : ℤ) + 1 = (N : ℤ) := by omega
          rw [heq, Int.emod_self, show (z % (N : ℤ)).toNat + 1 = N by omega, Nat.mod_self]; rfl
      rcases e with ⟨iv, ⟨x, y⟩⟩; cases iv <;> ext <;> simp [DualEdge.cellB, ZDualEdge.cellB, projDual, projCell, finSuccMod, hmod1]
    simp only [torusBoundary, Finset.mem_filter, Finset.mem_univ, true_and, hAeq, hBeq]; exact hne
  let bridgeZ : Finset ZDualEdge :=
    ((Finset.range dx.natAbs).image fun (t : ℕ) =>
      ⟨false, (if 0 ≤ dx then pZ.1 + (t : ℤ) else pZ.1 - (t : ℤ) - 1, pZ.2)⟩) ∪
    ((Finset.range dy.natAbs).image fun (t : ℕ) =>
      ⟨true, (pZ.1 + dx, if 0 ≤ dy then pZ.2 + (t : ℤ) else pZ.2 - (t : ℤ) - 1)⟩)
  have hex_bridge : ∃ e₀ ∈ ΓZ, e₀ ∈ bridgeZ := by
    have hxor : ∀ a b : Bool, xor a b = false → a = b := by decide
    by_contra hnone; push Not at hnone
    have hstepX : ∀ k ≤ dx.natAbs, rayParity ΓZ (pZ.1 + if 0 ≤ dx then (k : ℤ) else -(k : ℤ), pZ.2) = rayParity ΓZ pZ := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; have hprev := ih (by omega)
        by_cases hdx : 0 ≤ dx
        · simp only [hdx, ↓reduceIte] at hprev ⊢
          have he : ⟨false, (pZ.1 + (k : ℤ), pZ.2)⟩ ∉ ΓZ := fun h => hnone _ h (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp [hdx]⟩))
          have hs := rayParity_step_x ΓZ (pZ.1 + (k : ℤ)) pZ.2
          simp only [he, decide_false] at hs
          rw [show pZ.1 + ((k + 1 : ℕ) : ℤ) = pZ.1 + (k : ℤ) + 1 by push_cast; ring, ← hxor _ _ hs, hprev]
        · simp only [hdx, ↓reduceIte] at hprev ⊢
          have he : ⟨false, (pZ.1 - (k : ℤ) - 1, pZ.2)⟩ ∉ ΓZ := fun h => hnone _ h (Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp [hdx]⟩))
          have hs := rayParity_step_x ΓZ (pZ.1 - (k : ℤ) - 1) pZ.2
          simp only [he, decide_false] at hs
          rw [show pZ.1 - (k : ℤ) - 1 + 1 = pZ.1 + -(k : ℤ) by ring] at hs
          rw [show pZ.1 + -((k + 1 : ℕ) : ℤ) = pZ.1 - (k : ℤ) - 1 by push_cast; ring, hxor _ _ hs, hprev]
    have hmid : rayParity ΓZ (pZ.1 + dx, pZ.2) = rayParity ΓZ pZ := by
      have h := hstepX dx.natAbs le_rfl
      have hdx_eq : (if 0 ≤ dx then (dx.natAbs : ℤ) else -(dx.natAbs : ℤ)) = dx := by split_ifs <;> omega
      rwa [hdx_eq] at h
    have hstepY : ∀ k ≤ dy.natAbs, rayParity ΓZ (pZ.1 + dx, pZ.2 + if 0 ≤ dy then (k : ℤ) else -(k : ℤ)) = rayParity ΓZ (pZ.1 + dx, pZ.2) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; have hprev := ih (by omega)
        by_cases hdy : 0 ≤ dy
        · simp only [hdy, ↓reduceIte] at hprev ⊢
          have he : ⟨true, (pZ.1 + dx, pZ.2 + (k : ℤ))⟩ ∉ ΓZ := fun h => hnone _ h (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp [hdy]⟩))
          have hs := rayParity_step_y hΓZ_even (pZ.1 + dx) (pZ.2 + (k : ℤ))
          simp only [he, decide_false] at hs
          rw [show pZ.2 + ((k + 1 : ℕ) : ℤ) = pZ.2 + (k : ℤ) + 1 by push_cast; ring, ← hxor _ _ hs, hprev]
        · simp only [hdy, ↓reduceIte] at hprev ⊢
          have he : ⟨true, (pZ.1 + dx, pZ.2 - (k : ℤ) - 1)⟩ ∉ ΓZ := fun h => hnone _ h (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by simp [hdy]⟩))
          have hs := rayParity_step_y hΓZ_even (pZ.1 + dx) (pZ.2 - (k : ℤ) - 1)
          simp only [he, decide_false] at hs
          rw [show pZ.2 - (k : ℤ) - 1 + 1 = pZ.2 + -(k : ℤ) by ring] at hs
          rw [show pZ.2 + -((k + 1 : ℕ) : ℤ) = pZ.2 - (k : ℤ) - 1 by push_cast; ring, hxor _ _ hs, hprev]
    have hq_eq : rayParity ΓZ qZ = rayParity ΓZ (pZ.1 + dx, pZ.2) := by
      have h := hstepY dy.natAbs le_rfl
      have hdy_eq : (if 0 ≤ dy then (dy.natAbs : ℤ) else -(dy.natAbs : ℤ)) = dy := by split_ifs <;> omega
      rwa [hdy_eq] at h
    exact hΓ_sep (hq_eq.trans hmid).symm
  obtain ⟨e₀, he₀Γ, he₀B⟩ := hex_bridge
  have he₀_dist : |e₀.base.1 - pZ.1| ≤ (N : ℤ) / 2 + 1 ∧ |e₀.base.2 - pZ.2| ≤ (N : ℤ) / 2 + 1 := by
    have hdx' := abs_le.mp hdx_bd; have hdy' := abs_le.mp hdy_bd
    simp only [bridgeZ, Finset.mem_union, Finset.mem_image, Finset.mem_range] at he₀B
    rcases he₀B with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> dsimp only <;> split_ifs <;>
      exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  have he₀_proj : projDual hN0 e₀ ∈ canonBridgeEdges N hN0 p q := by
    simp only [bridgeZ, Finset.mem_union, Finset.mem_image, Finset.mem_range] at he₀B
    simp only [canonBridgeEdges, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rcases he₀B with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · left; exact ⟨t, ht, rfl⟩
    · right; exact ⟨t, ht, rfl⟩
  let Γint := ΓZ.filter fun e => e.cellA ∈ box ∧ e.cellB ∈ box
  have he₀_int : e₀ ∈ Γint := Finset.mem_filter.mpr ⟨he₀Γ, by
    have hd1 := abs_le.mp he₀_dist.1; have hd2 := abs_le.mp he₀_dist.2
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellA, boxRad]; omega, by dsimp [ZDualEdge.cellA, boxRad]; omega⟩,
      Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellA, boxRad]; omega, by dsimp [ZDualEdge.cellA, boxRad]; omega⟩⟩, ?_⟩
    rcases e₀ with ⟨iv, ⟨x, y⟩⟩; dsimp only at hd1 hd2; cases iv <;>
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellB, boxRad]; omega, by dsimp [ZDualEdge.cellB, boxRad]; omega⟩,
        Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellB, boxRad]; omega, by dsimp [ZDualEdge.cellB, boxRad]; omega⟩⟩⟩
  let Γ₀ := zComp Γint e₀
  have he₀_0 : e₀ ∈ Γ₀ := mem_zComp_iff.mpr ⟨he₀_int, .refl⟩
  have hΓ₀_sub_E : ∀ e ∈ Γ₀, projDual hN0 e ∈ torusBoundary S := fun e he => by
    have hint := (mem_zComp_iff.mp he).1
    exact hproj_bdry e (mem_zComp_iff.mp (Finset.mem_filter.mp hint).1).1
      (Finset.mem_filter.mp hint).2.1 (Finset.mem_filter.mp hint).2.2
  have hΓ₀_conn : ∀ e₁ ∈ Γ₀, ∀ e₂ ∈ Γ₀,
      Relation.ReflTransGen (fun a b => a ∈ Γ₀ ∧ b ∈ Γ₀ ∧ ZDualEdgeAdj a b) e₁ e₂ := by
    have hsym : ∀ a b, Relation.ReflTransGen (fun u v => u ∈ Γint ∧ v ∈ Γint ∧ ZDualEdgeAdj u v) a b →
        Relation.ReflTransGen (fun u v => u ∈ Γint ∧ v ∈ Γint ∧ ZDualEdgeAdj u v) b a := fun a b h => by
      induction h with
      | refl => exact .refl
      | tail _ hxy ihs => exact .head ⟨hxy.2.1, hxy.1, zDualEdgeAdj_symm hxy.2.2⟩ ihs
    intro e₁ he₁ e₂ he₂
    have hpath := (hsym e₀ e₁ (mem_zComp_iff.mp he₁).2).trans (mem_zComp_iff.mp he₂).2
    have hlift : ∀ x, Relation.ReflTransGen (fun u v => u ∈ Γint ∧ v ∈ Γint ∧ ZDualEdgeAdj u v) e₁ x →
        Relation.ReflTransGen (fun u v => u ∈ Γ₀ ∧ v ∈ Γ₀ ∧ ZDualEdgeAdj u v) e₁ x := fun x hx => by
      induction hx with
      | refl => exact .refl
      | @tail a b hra hab ih =>
        exact ih.tail ⟨mem_zComp_iff.mpr ⟨hab.1, (mem_zComp_iff.mp he₁).2.trans hra⟩,
          mem_zComp_iff.mpr ⟨hab.2.1, (mem_zComp_iff.mp he₁).2.trans (hra.tail hab)⟩, hab.2.2⟩
    exact hlift e₂ hpath
  by_cases hbig : N / 2 ≤ Γ₀.card
  · obtain ⟨Γ', hsub', he₀', hcard', hconn'⟩ := exists_connected_subset_card he₀_0 hΓ₀_conn (N / 2) (by omega) hbig
    have hinj := projDual_injOn_of_connected hN0 hconn' (by omega)
    refine ⟨Γ'.image (projDual hN0), Finset.image_subset_iff.mpr fun e he => hΓ₀_sub_E e (hsub' he), ?_, Or.inr ⟨?_, ?_⟩⟩
    · intro a ha b hb
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hb
      have hwalk : ∀ x, Relation.ReflTransGen (fun a b => a ∈ Γ' ∧ b ∈ Γ' ∧ ZDualEdgeAdj a b) e₁ x →
          Relation.ReflTransGen (fun a b => a ∈ Γ'.image (projDual hN0) ∧ b ∈ Γ'.image (projDual hN0) ∧ DualEdgeAdj a b)
            (projDual hN0 e₁) (projDual hN0 x) := fun x h => by
        induction h with
        | refl => exact .refl
        | @tail u v _ huv ih =>
          exact ih.tail ⟨Finset.mem_image_of_mem _ huv.1, Finset.mem_image_of_mem _ huv.2.1, projDual_adj hN0 huv.2.2⟩
      exact hwalk e₂ (hconn' e₁ he₁ e₂ he₂)
    · rw [Finset.card_image_of_injOn hinj, hcard']
    · exact ⟨projDual hN0 e₀, he₀_proj, Finset.mem_image_of_mem _ he₀'⟩
  · push Not at hbig
    have hΓ₀_eq : Γ₀ = ΓZ := by
      refine Finset.Subset.antisymm (fun e he => (Finset.mem_filter.mp (mem_zComp_iff.mp he).1).1) ?_
      intro e he
      have hrt := hΓZ_conn e₀ he₀Γ e he
      clear he
      induction hrt with
      | refl => exact he₀_0
      | @tail a b _ hab ih =>
        have ha0 : a ∈ Γ₀ := ih
        have ⟨hba1, hba2⟩ := zConnected_base_dist_lt hΓ₀_conn he₀_0 ha0
        have ⟨hadj1, hadj2⟩ := zDualEdgeAdj_base_le hab.2.2
        have hd1 := abs_le.mp he₀_dist.1; have hd2 := abs_le.mp he₀_dist.2
        have hba1' := abs_lt.mp hba1; have hba2' := abs_lt.mp hba2
        have hadj1' := abs_le.mp hadj1; have hadj2' := abs_le.mp hadj2
        have hb_int : b ∈ Γint := Finset.mem_filter.mpr ⟨hab.2.1, by
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellA, boxRad]; omega, by dsimp [ZDualEdge.cellA, boxRad]; omega⟩,
            Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellA, boxRad]; omega, by dsimp [ZDualEdge.cellA, boxRad]; omega⟩⟩, ?_⟩
          rcases b with ⟨iv, ⟨x, y⟩⟩; dsimp only at hadj1' hadj2'; cases iv <;>
            exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellB, boxRad]; omega, by dsimp [ZDualEdge.cellB, boxRad]; omega⟩,
              Finset.mem_Icc.mpr ⟨by dsimp [ZDualEdge.cellB, boxRad]; omega, by dsimp [ZDualEdge.cellB, boxRad]; omega⟩⟩⟩
        exact mem_zComp_iff.mpr ⟨hb_int, (mem_zComp_iff.mp ha0).2.tail ⟨(mem_zComp_iff.mp ha0).1, hb_int, hab.2.2⟩⟩
    have h4 : 4 ≤ Γ₀.card := four_le_card_of_deg_even ⟨e₀, he₀_0⟩ (by rw [hΓ₀_eq]; exact hΓZ_even)
    have hray_true : rayParity Γ₀ pZ = true ∨ rayParity Γ₀ qZ = true := by
      rw [hΓ₀_eq]
      change rayParity ΓZ pZ ≠ rayParity ΓZ qZ at hΓ_sep
      cases hp1 : rayParity ΓZ pZ <;> cases hq1 : rayParity ΓZ qZ
      · exact absurd (hp1.trans hq1.symm) hΓ_sep
      · exact Or.inr rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
    have hex_ray : ∀ z : ℤ × ℤ, rayParity Γ₀ z = true →
        ∃ t < Γ₀.card, ⟨false, (z.1 + (t : ℤ), z.2)⟩ ∈ Γ₀ := fun _ hrz =>
      exists_ray_crossing_lt_card (by rw [hΓ₀_eq]; exact hΓZ_even) hΓ₀_conn hrz
    have hinj := projDual_injOn_of_connected hN0 hΓ₀_conn (by omega)
    refine ⟨Γ₀.image (projDual hN0), Finset.image_subset_iff.mpr hΓ₀_sub_E, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · intro a ha b hb
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hb
      have hwalk : ∀ x, Relation.ReflTransGen (fun a b => a ∈ Γ₀ ∧ b ∈ Γ₀ ∧ ZDualEdgeAdj a b) e₁ x →
          Relation.ReflTransGen (fun a b => a ∈ Γ₀.image (projDual hN0) ∧ b ∈ Γ₀.image (projDual hN0) ∧ DualEdgeAdj a b)
            (projDual hN0 e₁) (projDual hN0 x) := fun x h => by
        induction h with
        | refl => exact .refl
        | @tail u v _ huv ih =>
          exact ih.tail ⟨Finset.mem_image_of_mem _ huv.1, Finset.mem_image_of_mem _ huv.2.1, projDual_adj hN0 huv.2.2⟩
      exact hwalk e₂ (hΓ₀_conn e₁ he₁ e₂ he₂)
    · rw [Finset.card_image_of_injOn hinj]; exact h4
    · rw [Finset.card_image_of_injOn hinj]; exact hbig
    · rw [Finset.card_image_of_injOn hinj]
      have hproj_ray : ∀ (z : ℤ × ℤ) (w : Fin N × Fin N) (t : ℕ), projCell z = w →
          projDual hN0 ⟨false, (z.1 + (t : ℤ), z.2)⟩ = horizRayEdge N hN0 w t := fun z w t hz => by
        subst hz; ext
        · rfl
        · dsimp only [projDual, horizRayEdge, projCell]
          have hnn1 := Int.emod_nonneg z.1 (by positivity : (N : ℤ) ≠ 0)
          have hnn2 := Int.emod_nonneg (z.1 + (t : ℤ)) (by positivity : (N : ℤ) ≠ 0)
          have h3 : (z.1 + (t : ℤ)) % (N : ℤ) = ((z.1 % (N : ℤ)) + (t : ℤ)) % (N : ℤ) := by
            conv_rhs => rw [Int.add_emod, Int.emod_emod]
            rw [Int.add_emod]
          have h4 : ((((z.1 % (N : ℤ)).toNat + t) % N : ℕ) : ℤ) = (z.1 + (t : ℤ)) % (N : ℤ) := by
            rw [h3, Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hnn1]
          omega
        · rfl
      rcases hray_true with hrp | hrq
      · obtain ⟨t, ht, hmem⟩ := hex_ray pZ hrp
        exact ⟨t, ht, Or.inl (by rw [← hproj_ray pZ p t hproj_p]; exact Finset.mem_image_of_mem _ hmem)⟩
      · obtain ⟨t, ht, hmem⟩ := hex_ray qZ hrq
        exact ⟨t, ht, Or.inr (by rw [← hproj_ray qZ q t hproj_q]; exact Finset.mem_image_of_mem _ hmem)⟩

end SymmetryPhysics.QFT2D.Phi42D
