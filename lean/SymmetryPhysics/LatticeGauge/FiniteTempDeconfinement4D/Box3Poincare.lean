/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.TemporalGaugeEffective3D

/-!
# Discrete 3D Poincaré Lemma on `[0, M)^3`

Establishes the exact discrete cohomology on the 3D box `[0, M)^3`:
1. `box3Grad` (discrete coboundary `dσ`), `Box3Plaq M` (elementary 2D plaquettes), `box3Curl`,
   and `IsBox3Cocycle` (`dc = 0`).
2. `box3Grad_box3Integrate`: every `ℤ_N`-valued 1-cocycle `c` on `[0, M)^3` is exact,
   `c = box3Grad (box3Integrate c)`, with `box3Integrate c (box3Origin M) = 0`.
3. `box3_const_of_grad_zero`, `box3Integrate_box3Grad`, and `box3_boundary_const_of_grad_zero`:
   if `M ≥ 2` and `box3Grad σ` vanishes on all boundary edges, then `σ` is constant on `∂[0, M)^3`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators

section Box3Cohomology

/-- Helper constructor for a site in `[0, M)^3` from its three coordinates. -/
def mkBox3Site {M : ℕ} (a b d : Fin M) : Box3Site M
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => d

@[simp] lemma mkBox3Site_0 {M : ℕ} (a b d : Fin M) : mkBox3Site a b d 0 = a := rfl
@[simp] lemma mkBox3Site_1 {M : ℕ} (a b d : Fin M) : mkBox3Site a b d 1 = b := rfl
@[simp] lemma mkBox3Site_2 {M : ℕ} (a b d : Fin M) : mkBox3Site a b d 2 = d := rfl

lemma mkBox3Site_eta {M : ℕ} (s : Box3Site M) : mkBox3Site (s 0) (s 1) (s 2) = s := by
  funext i; fin_cases i <;> rfl

/-- Directed edge constructors along the three coordinate axes. -/
def mkEdge0 {M : ℕ} (a b d : Fin M) (ha : a.val + 1 < M) : Box3Edge M :=
  ⟨(mkBox3Site a b d, 0), ha⟩

def mkEdge1 {M : ℕ} (a b d : Fin M) (hb : b.val + 1 < M) : Box3Edge M :=
  ⟨(mkBox3Site a b d, 1), hb⟩

def mkEdge2 {M : ℕ} (a b d : Fin M) (hd : d.val + 1 < M) : Box3Edge M :=
  ⟨(mkBox3Site a b d, 2), hd⟩

/-- Discrete coboundary `(dσ)(e) = σ(e.dst) - σ(e.src)` on `[0, M)^3`. -/
def box3Grad {M N : ℕ} (σ : Box3Site M → ZMod N) (e : Box3Edge M) : ZMod N :=
  σ e.dst - σ e.src

lemma box3Grad_sub {M N : ℕ} (σ₁ σ₂ : Box3Site M → ZMod N) (e : Box3Edge M) :
    box3Grad (fun s => σ₁ s - σ₂ s) e = box3Grad σ₁ e - box3Grad σ₂ e := by
  simp only [box3Grad]; ring

/-- Elementary 2D plaquette in `[0, M)^3`: base site `s` and ordered directions `i < j`. -/
abbrev Box3Plaq (M : ℕ) :=
  { q : Box3Site M × Fin 3 × Fin 3 //
      q.2.1 < q.2.2 ∧ (q.1 q.2.1).val + 1 < M ∧ (q.1 q.2.2).val + 1 < M }

/-- Step a site of `[0, M)^3` by `+1` in direction `i`. -/
def box3Step {M : ℕ} (s : Box3Site M) (i : Fin 3) (h : (s i).val + 1 < M) : Box3Site M :=
  Function.update s i ⟨(s i).val + 1, h⟩

lemma box3Step_apply_self {M : ℕ} (s : Box3Site M) (i : Fin 3) (h : (s i).val + 1 < M) :
    box3Step s i h i = ⟨(s i).val + 1, h⟩ := by
  simp [box3Step]

lemma box3Step_apply_ne {M : ℕ} (s : Box3Site M) {i j : Fin 3} (h : (s i).val + 1 < M) (hne : j ≠ i) :
    box3Step s i h j = s j := by
  simp [box3Step, hne]

lemma box3Step_comm {M : ℕ} (s : Box3Site M) {i j : Fin 3} (hne : i ≠ j)
    (hi : (s i).val + 1 < M) (hj : (s j).val + 1 < M) :
    box3Step (box3Step s i hi) j (by rwa [box3Step_apply_ne s hi hne.symm]) =
    box3Step (box3Step s j hj) i (by rwa [box3Step_apply_ne s hj hne]) := by
  funext k; by_cases hki : k = i
  · subst hki; simp [box3Step, hne]
  · by_cases hkj : k = j
    · subst hkj; simp [box3Step, hne.symm]
    · simp [box3Step, hki, hkj]

/-- The four edges of a `Box3Plaq M`. -/
def Box3Plaq.e1 {M : ℕ} (p : Box3Plaq M) : Box3Edge M :=
  ⟨(p.1.1, p.1.2.1), p.2.2.1⟩

def Box3Plaq.e2 {M : ℕ} (p : Box3Plaq M) : Box3Edge M :=
  ⟨(box3Step p.1.1 p.1.2.1 p.2.2.1, p.1.2.2), by
    dsimp only; rw [box3Step_apply_ne p.1.1 p.2.2.1 p.2.1.ne']; exact p.2.2.2⟩

def Box3Plaq.e3 {M : ℕ} (p : Box3Plaq M) : Box3Edge M :=
  ⟨(box3Step p.1.1 p.1.2.2 p.2.2.2, p.1.2.1), by
    dsimp only; rw [box3Step_apply_ne p.1.1 p.2.2.2 p.2.1.ne]; exact p.2.2.1⟩

def Box3Plaq.e4 {M : ℕ} (p : Box3Plaq M) : Box3Edge M :=
  ⟨(p.1.1, p.1.2.2), p.2.2.2⟩

/-- The `Finset` of (up to 4) boundary edges of a `Box3Plaq M`. -/
def Box3Plaq.edges {M : ℕ} (p : Box3Plaq M) : Finset (Box3Edge M) :=
  {p.e1, p.e2, p.e3, p.e4}

/-- Plaquette circulation `(dc)(p) = c(e1) + c(e2) - c(e3) - c(e4)`. -/
def box3Curl {M N : ℕ} (c : Box3Edge M → ZMod N) (p : Box3Plaq M) : ZMod N :=
  c p.e1 + c p.e2 - c p.e3 - c p.e4

/-- A 1-cochain `c` on `[0, M)^3` is a 1-cocycle if its circulation vanishes on every plaquette. -/
def IsBox3Cocycle {M N : ℕ} (c : Box3Edge M → ZMod N) : Prop :=
  ∀ p : Box3Plaq M, box3Curl c p = 0

lemma box3Curl_box3Grad {M N : ℕ} (σ : Box3Site M → ZMod N) (p : Box3Plaq M) :
    box3Curl (box3Grad σ) p = 0 := by
  have h1 : p.e1.dst = p.e2.src := rfl
  have h4 : p.e4.dst = p.e3.src := rfl
  have h23 : p.e2.dst = p.e3.dst := box3Step_comm p.1.1 p.2.1.ne p.2.2.1 p.2.2.2
  have h14 : p.e1.src = p.e4.src := rfl
  simp only [box3Curl, box3Grad, h1, h4, h23, h14]; ring

lemma isBox3Cocycle_box3Grad {M N : ℕ} (σ : Box3Site M → ZMod N) :
    IsBox3Cocycle (box3Grad σ) :=
  box3Curl_box3Grad σ

/-- Canonical origin `(0, 0, 0)` of `[0, M)^3` (`M ≥ 1`). -/
def box3Origin (M : ℕ) [NeZero M] : Box3Site M :=
  fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩

lemma isBox3Boundary_origin (M : ℕ) [NeZero M] : isBox3Boundary M (box3Origin M) :=
  ⟨0, Or.inl rfl⟩

/-- Coordinate form of the canonical 3-leg line integral of `c` from `(0, 0, 0)` to `(a, b, d)`. -/
def box3IntegrateCoords {M N : ℕ} [NeZero M] (c : Box3Edge M → ZMod N) (a b d : Fin M) : ZMod N :=
  let z : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  (∑ i : Fin a.val, c (mkEdge0 ⟨i.val, lt_trans i.isLt a.isLt⟩ z z (lt_of_le_of_lt i.isLt a.isLt))) +
  (∑ j : Fin b.val, c (mkEdge1 a ⟨j.val, lt_trans j.isLt b.isLt⟩ z (lt_of_le_of_lt j.isLt b.isLt))) +
  (∑ k : Fin d.val, c (mkEdge2 a b ⟨k.val, lt_trans k.isLt d.isLt⟩ (lt_of_le_of_lt k.isLt d.isLt)))

/-- Canonical 3-leg line integral of a 1-cochain `c` from `(0, 0, 0)` to `s` in `[0, M)^3`. -/
def box3Integrate {M N : ℕ} [NeZero M] (c : Box3Edge M → ZMod N) (s : Box3Site M) : ZMod N :=
  box3IntegrateCoords c (s 0) (s 1) (s 2)

lemma box3Integrate_origin {M N : ℕ} [NeZero M] (c : Box3Edge M → ZMod N) :
    box3Integrate c (box3Origin M) = 0 := by
  unfold box3Integrate box3IntegrateCoords box3Origin
  simp

/-- Transport of a cocycle along direction 2 for a direction-1 edge. -/
private lemma cocycle_transport_1_2 {M N : ℕ} {c : Box3Edge M → ZMod N} (hc : IsBox3Cocycle c)
    (a b : Fin M) (hb : b.val + 1 < M) (k : ℕ) (hk : k < M) :
    c (mkEdge1 a b ⟨0, by omega⟩ hb) +
      ∑ d : Fin k,
        (c (mkEdge2 a ⟨b.val + 1, hb⟩ ⟨d.val, by omega⟩ (by dsimp only; omega)) -
         c (mkEdge2 a b ⟨d.val, by omega⟩ (by dsimp only; omega))) =
    c (mkEdge1 a b ⟨k, hk⟩ hb) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    let p : Box3Plaq M := ⟨(mkBox3Site a b ⟨k, by omega⟩, 1, 2), (by dsimp only; decide), hb, hk⟩
    have hp := hc p
    have he1 : p.e1 = mkEdge1 a b ⟨k, by omega⟩ hb := rfl
    have he2 : p.e2 = mkEdge2 a ⟨b.val + 1, hb⟩ ⟨k, by omega⟩ hk :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he3 : p.e3 = mkEdge1 a b ⟨k + 1, hk⟩ hb :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he4 : p.e4 = mkEdge2 a b ⟨k, by omega⟩ hk := rfl
    simp only [box3Curl, he1, he2, he3, he4] at hp
    change _ + (c (mkEdge2 a ⟨b.val + 1, hb⟩ ⟨k, by omega⟩ hk) -
      c (mkEdge2 a b ⟨k, by omega⟩ hk)) = _
    calc _ = (c (mkEdge1 a b ⟨k, by omega⟩ hb) +
          c (mkEdge2 a ⟨b.val + 1, hb⟩ ⟨k, by omega⟩ hk) -
          c (mkEdge1 a b ⟨k + 1, hk⟩ hb) -
          c (mkEdge2 a b ⟨k, by omega⟩ hk)) +
          c (mkEdge1 a b ⟨k + 1, hk⟩ hb) := by ring
      _ = 0 + c (mkEdge1 a b ⟨k + 1, hk⟩ hb) := by rw [hp]
      _ = c (mkEdge1 a b ⟨k + 1, hk⟩ hb) := zero_add _

/-- Transport of a cocycle along direction 1 for a direction-0 edge at `z = 0`. -/
private lemma cocycle_transport_0_1 {M N : ℕ} [NeZero M] {c : Box3Edge M → ZMod N}
    (hc : IsBox3Cocycle c) (a : Fin M) (ha : a.val + 1 < M) (k : ℕ) (hk : k < M) :
    let z : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
    c (mkEdge0 a z z ha) +
      ∑ b : Fin k,
        (c (mkEdge1 ⟨a.val + 1, ha⟩ ⟨b.val, by omega⟩ z (by dsimp only; omega)) -
         c (mkEdge1 a ⟨b.val, by omega⟩ z (by dsimp only; omega))) =
    c (mkEdge0 a ⟨k, hk⟩ z ha) := by
  intro z; induction k with
  | zero => simp [z]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    let p : Box3Plaq M := ⟨(mkBox3Site a ⟨k, by omega⟩ z, 0, 1), (by dsimp only; decide), ha, hk⟩
    have hp := hc p
    have he1 : p.e1 = mkEdge0 a ⟨k, by omega⟩ z ha := rfl
    have he2 : p.e2 = mkEdge1 ⟨a.val + 1, ha⟩ ⟨k, by omega⟩ z hk :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he3 : p.e3 = mkEdge0 a ⟨k + 1, hk⟩ z ha :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he4 : p.e4 = mkEdge1 a ⟨k, by omega⟩ z hk := rfl
    simp only [box3Curl, he1, he2, he3, he4] at hp
    change _ + (c (mkEdge1 ⟨a.val + 1, ha⟩ ⟨k, by omega⟩ z hk) -
      c (mkEdge1 a ⟨k, by omega⟩ z hk)) = _
    calc _ = (c (mkEdge0 a ⟨k, by omega⟩ z ha) +
          c (mkEdge1 ⟨a.val + 1, ha⟩ ⟨k, by omega⟩ z hk) -
          c (mkEdge0 a ⟨k + 1, hk⟩ z ha) -
          c (mkEdge1 a ⟨k, by omega⟩ z hk)) +
          c (mkEdge0 a ⟨k + 1, hk⟩ z ha) := by ring
      _ = 0 + c (mkEdge0 a ⟨k + 1, hk⟩ z ha) := by rw [hp]
      _ = c (mkEdge0 a ⟨k + 1, hk⟩ z ha) := zero_add _

/-- Transport of a cocycle along direction 2 for a direction-0 edge. -/
private lemma cocycle_transport_0_2 {M N : ℕ} {c : Box3Edge M → ZMod N} (hc : IsBox3Cocycle c)
    (a b : Fin M) (ha : a.val + 1 < M) (k : ℕ) (hk : k < M) :
    c (mkEdge0 a b ⟨0, by omega⟩ ha) +
      ∑ d : Fin k,
        (c (mkEdge2 ⟨a.val + 1, ha⟩ b ⟨d.val, by omega⟩ (by dsimp only; omega)) -
         c (mkEdge2 a b ⟨d.val, by omega⟩ (by dsimp only; omega))) =
    c (mkEdge0 a b ⟨k, hk⟩ ha) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← add_assoc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    let p : Box3Plaq M := ⟨(mkBox3Site a b ⟨k, by omega⟩, 0, 2), (by dsimp only; decide), ha, hk⟩
    have hp := hc p
    have he1 : p.e1 = mkEdge0 a b ⟨k, by omega⟩ ha := rfl
    have he2 : p.e2 = mkEdge2 ⟨a.val + 1, ha⟩ b ⟨k, by omega⟩ hk :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he3 : p.e3 = mkEdge0 a b ⟨k + 1, hk⟩ ha :=
      Subtype.ext (Prod.ext (by funext i; fin_cases i <;> rfl) rfl)
    have he4 : p.e4 = mkEdge2 a b ⟨k, by omega⟩ hk := rfl
    simp only [box3Curl, he1, he2, he3, he4] at hp
    change _ + (c (mkEdge2 ⟨a.val + 1, ha⟩ b ⟨k, by omega⟩ hk) -
      c (mkEdge2 a b ⟨k, by omega⟩ hk)) = _
    calc _ = (c (mkEdge0 a b ⟨k, by omega⟩ ha) +
          c (mkEdge2 ⟨a.val + 1, ha⟩ b ⟨k, by omega⟩ hk) -
          c (mkEdge0 a b ⟨k + 1, hk⟩ ha) -
          c (mkEdge2 a b ⟨k, by omega⟩ hk)) +
          c (mkEdge0 a b ⟨k + 1, hk⟩ ha) := by ring
      _ = 0 + c (mkEdge0 a b ⟨k + 1, hk⟩ ha) := by rw [hp]
      _ = c (mkEdge0 a b ⟨k + 1, hk⟩ ha) := zero_add _

/-- **Discrete 3D Poincaré Lemma on `[0, M)^3`:**
every 1-cocycle `c` on `[0, M)^3` is the coboundary of `box3Integrate c`. -/
theorem box3Grad_box3Integrate {M N : ℕ} [NeZero M] {c : Box3Edge M → ZMod N}
    (hc : IsBox3Cocycle c) (e : Box3Edge M) :
    box3Grad (box3Integrate c) e = c e := by
  rcases e with ⟨⟨s, dir⟩, hlt⟩
  fin_cases dir
  · -- Direction 0
    change box3Grad (box3Integrate c) ⟨(s, 0), hlt⟩ = c ⟨(s, 0), hlt⟩
    have hGoal : box3Grad (box3Integrate c) ⟨(s, 0), hlt⟩ =
        box3IntegrateCoords c ⟨(s 0).val + 1, hlt⟩ (s 1) (s 2) -
        box3IntegrateCoords c (s 0) (s 1) (s 2) := by
      unfold box3Grad box3Integrate
      have h0 : Box3Edge.dst ⟨(s, 0), hlt⟩ 0 = ⟨(s 0).val + 1, hlt⟩ := by simp [Box3Edge.dst]
      have h1 : Box3Edge.dst ⟨(s, 0), hlt⟩ 1 = s 1 := by simp [Box3Edge.dst]
      have h2 : Box3Edge.dst ⟨(s, 0), hlt⟩ 2 = s 2 := by simp [Box3Edge.dst]
      rw [h0, h1, h2]; rfl
    rw [hGoal]
    unfold box3IntegrateCoords; dsimp only
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hAlg : ∀ (A T B1 B2 C1 C2 : ZMod N),
        (A + T) + B1 + C1 - (A + B2 + C2) = (T + (B1 - B2)) + (C1 - C2) := fun _ _ _ _ _ _ => by ring
    have hLastEdge : mkEdge0 ⟨(s 0).val, (s 0).isLt⟩
        ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ hlt =
        mkEdge0 (s 0) ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩ hlt :=
      rfl
    rw [hAlg, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, hLastEdge,
      cocycle_transport_0_1 hc (s 0) hlt (s 1).val (s 1).isLt,
      show (⟨(s 1).val, (s 1).isLt⟩ : Fin M) = s 1 from rfl,
      cocycle_transport_0_2 hc (s 0) (s 1) hlt (s 2).val (s 2).isLt]
    exact congrArg c (Subtype.ext (Prod.ext (mkBox3Site_eta s) rfl))
  · -- Direction 1
    change box3Grad (box3Integrate c) ⟨(s, 1), hlt⟩ = c ⟨(s, 1), hlt⟩
    have hGoal : box3Grad (box3Integrate c) ⟨(s, 1), hlt⟩ =
        box3IntegrateCoords c (s 0) ⟨(s 1).val + 1, hlt⟩ (s 2) -
        box3IntegrateCoords c (s 0) (s 1) (s 2) := by
      unfold box3Grad box3Integrate
      have h0 : Box3Edge.dst ⟨(s, 1), hlt⟩ 0 = s 0 := by simp [Box3Edge.dst]
      have h1 : Box3Edge.dst ⟨(s, 1), hlt⟩ 1 = ⟨(s 1).val + 1, hlt⟩ := by simp [Box3Edge.dst]
      have h2 : Box3Edge.dst ⟨(s, 1), hlt⟩ 2 = s 2 := by simp [Box3Edge.dst]
      rw [h0, h1, h2]; rfl
    rw [hGoal]
    unfold box3IntegrateCoords; dsimp only
    rw [Fin.sum_univ_castSucc (n := (s 1).val)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hAlg : ∀ (A B T C1 C2 : ZMod N),
        A + (B + T) + C1 - (A + B + C2) = T + (C1 - C2) := fun _ _ _ _ _ => by ring
    rw [hAlg, ← Finset.sum_sub_distrib, cocycle_transport_1_2 hc (s 0) (s 1) hlt (s 2).val (s 2).isLt]
    exact congrArg c (Subtype.ext (Prod.ext (mkBox3Site_eta s) rfl))
  · -- Direction 2
    change box3Grad (box3Integrate c) ⟨(s, 2), hlt⟩ = c ⟨(s, 2), hlt⟩
    have hGoal : box3Grad (box3Integrate c) ⟨(s, 2), hlt⟩ =
        box3IntegrateCoords c (s 0) (s 1) ⟨(s 2).val + 1, hlt⟩ -
        box3IntegrateCoords c (s 0) (s 1) (s 2) := by
      unfold box3Grad box3Integrate
      have h0 : Box3Edge.dst ⟨(s, 2), hlt⟩ 0 = s 0 := by simp [Box3Edge.dst]
      have h1 : Box3Edge.dst ⟨(s, 2), hlt⟩ 1 = s 1 := by simp [Box3Edge.dst]
      have h2 : Box3Edge.dst ⟨(s, 2), hlt⟩ 2 = ⟨(s 2).val + 1, hlt⟩ := by simp [Box3Edge.dst]
      rw [h0, h1, h2]; rfl
    rw [hGoal]
    unfold box3IntegrateCoords; dsimp only
    rw [Fin.sum_univ_castSucc (n := (s 2).val)]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hAlg : ∀ (A B C T : ZMod N), A + B + (C + T) - (A + B + C) = T := fun _ _ _ _ => by ring
    rw [hAlg]
    exact congrArg c (Subtype.ext (Prod.ext (mkBox3Site_eta s) rfl))

/-- Telescoping along a single coordinate `i` from `a` to `b` (`a ≤ b`). -/
lemma box3_eq_of_grad_zero_seg {M N : ℕ} (σ : Box3Site M → ZMod N) (s : Box3Site M)
    (i : Fin 3) {a b : ℕ} (hab : a ≤ b) (hb : b < M)
    (hZero : ∀ t : ℕ, a ≤ t → (ht : t < b) →
      box3Grad σ ⟨(Function.update s i ⟨t, lt_trans ht hb⟩, i), by
        dsimp only; rw [Function.update_self]; exact Nat.lt_of_le_of_lt ht hb⟩ = 0) :
    σ (Function.update s i ⟨b, hb⟩) = σ (Function.update s i ⟨a, lt_of_le_of_lt hab hb⟩) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; rfl
    · have hStep := hZero b (by omega) (Nat.lt_succ_self b)
      simp only [box3Grad, Box3Edge.src, Box3Edge.dst, Function.update_self, Function.update_idem] at hStep
      have hSub : σ (Function.update s i ⟨b + 1, hb⟩) = σ (Function.update s i ⟨b, by omega⟩) :=
        sub_eq_zero.mp hStep
      rw [hSub, ih (by omega) (by omega) (fun t ht1 ht2 => hZero t ht1 (Nat.lt_succ_of_lt ht2))]

/-- Uniqueness up to additive constant: `box3Grad σ = 0` implies `σ` is constant on `[0, M)^3`. -/
lemma box3_const_of_grad_zero {M N : ℕ} [NeZero M] {σ : Box3Site M → ZMod N}
    (hZero : ∀ e : Box3Edge M, box3Grad σ e = 0) (s : Box3Site M) :
    σ s = σ (box3Origin M) := by
  let z : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  have h2 := box3_eq_of_grad_zero_seg σ s 2 (Nat.zero_le (s 2).val) (s 2).isLt (fun _ _ _ => hZero _)
  have h1 := box3_eq_of_grad_zero_seg σ (Function.update s 2 z) 1 (Nat.zero_le (s 1).val) (s 1).isLt (fun _ _ _ => hZero _)
  have h0 := box3_eq_of_grad_zero_seg σ (Function.update (Function.update s 2 z) 1 z) 0
    (Nat.zero_le (s 0).val) (s 0).isLt (fun _ _ _ => hZero _)
  have hs2 : Function.update s 2 (s 2) = s := Function.update_eq_self 2 s
  have hs1 : Function.update (Function.update s 2 z) 1 (s 1) = Function.update s 2 z := by
    funext j; fin_cases j <;> simp
  have hs0 : Function.update (Function.update (Function.update s 2 z) 1 z) 0 (s 0) =
      Function.update (Function.update s 2 z) 1 z := by
    funext j; fin_cases j <;> simp
  have hOrg : Function.update (Function.update (Function.update s 2 z) 1 z) 0 z = box3Origin M := by
    funext j; fin_cases j <;> rfl
  rw [← hs2, h2, ← hs1, h1, ← hs0, h0, hOrg]

/-- Exact linearity of `box3Integrate` on `box3Grad σ`: `box3Integrate (box3Grad σ) s = σ s - σ 0`. -/
lemma box3Integrate_box3Grad {M N : ℕ} [NeZero M] (σ : Box3Site M → ZMod N) (s : Box3Site M) :
    box3Integrate (box3Grad σ) s = σ s - σ (box3Origin M) := by
  have hZero : ∀ e, box3Grad (fun x => box3Integrate (box3Grad σ) x - σ x) e = 0 := fun e => by
    rw [box3Grad_sub, box3Grad_box3Integrate (isBox3Cocycle_box3Grad σ), sub_self]
  have hC := box3_const_of_grad_zero hZero s
  rw [box3Integrate_origin, zero_sub] at hC
  calc box3Integrate (box3Grad σ) s
      = (box3Integrate (box3Grad σ) s - σ s) + σ s := by ring
    _ = -σ (box3Origin M) + σ s := by rw [hC]
    _ = σ s - σ (box3Origin M) := by ring

/-- If `M ≥ 2` and `box3Grad σ` vanishes on all boundary edges of `[0, M)^3`, then `σ` is constant
on `∂[0, M)^3` (equal to `σ(0)`). -/
lemma box3_boundary_const_of_grad_zero {M N : ℕ} [NeZero M]
    {σ : Box3Site M → ZMod N}
    (hBdry : ∀ e : Box3Edge M, isBox3Boundary M e.src → isBox3Boundary M e.dst → box3Grad σ e = 0)
    {s : Box3Site M} (hs : isBox3Boundary M s) :
    σ s = σ (box3Origin M) := by
  let z : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩
  have hZeroCoord : ∀ (x : Box3Site M) (i : Fin 3), (x i).val = 0 → σ x = σ (box3Origin M) := by
    intro x i hxi
    have hFace : ∀ (y : Box3Site M) (j : Fin 3), (y i).val = 0 →
        σ y = σ (Function.update y j z) := fun y j hyi => by
      by_cases hji : j = i
      · subst hji
        have : Function.update y j z = y := by
          funext k; by_cases hk : k = j
          · subst hk; simp [z, Fin.ext_iff, hyi]
          · simp [hk]
        rw [this]
      · have hij : i ≠ j := Ne.symm hji
        have hSeg := box3_eq_of_grad_zero_seg σ y j (Nat.zero_le (y j).val) (y j).isLt fun t _ _ =>
          hBdry _
            ⟨i, Or.inl (by dsimp only [Box3Edge.src]; rw [Function.update_of_ne hij]; exact hyi)⟩
            ⟨i, Or.inl (by dsimp only [Box3Edge.dst]; rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact hyi)⟩
        simpa only [Function.update_eq_self] using hSeg
    have h0 := hFace x 0 hxi
    have h1 := hFace (Function.update x 0 z) 1 (by
      by_cases h : i = 0
      · subst h; simp [z]
      · rw [Function.update_of_ne h]; exact hxi)
    have h2 := hFace (Function.update (Function.update x 0 z) 1 z) 2 (by
      by_cases h1i : i = 1
      · subst h1i; simp [z]
      · rw [Function.update_of_ne h1i]
        by_cases h0i : i = 0
        · subst h0i; simp [z]
        · rw [Function.update_of_ne h0i]; exact hxi)
    have hOrg : Function.update (Function.update (Function.update x 0 z) 1 z) 2 z = box3Origin M := by
      funext k; fin_cases k <;> rfl
    rw [h0, h1, h2, hOrg]
  rcases hs with ⟨i, h0 | hTop⟩
  · exact hZeroCoord s i h0
  · let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> decide
    have hSeg := box3_eq_of_grad_zero_seg σ s j (Nat.zero_le (s j).val) (s j).isLt fun t _ _ =>
      hBdry _
        ⟨i, Or.inr (by dsimp only [Box3Edge.src]; rw [Function.update_of_ne hij]; exact hTop)⟩
        ⟨i, Or.inr (by dsimp only [Box3Edge.dst]; rw [Function.update_of_ne hij, Function.update_of_ne hij]; exact hTop)⟩
    have hEq : σ s = σ (Function.update s j z) := by simpa only [Function.update_eq_self] using hSeg
    rw [hEq]
    exact hZeroCoord (Function.update s j z) j (by simp [z])

end Box3Cohomology

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
