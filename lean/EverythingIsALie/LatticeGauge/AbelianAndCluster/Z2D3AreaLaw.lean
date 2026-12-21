/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D3Plaquette

/-!
# 3D `ℤ₂` Wegner Lattice Gauge Theory: Minimal-Surface Lower Bound & Uniform Peierls Area Law

Extends 2D decoupled `ℤ₂` lattice gauge theory to arbitrary finite open-boundary cubic lattices
`Lx × Ly × Lz`.

## Scope
Proves **finite-volume and uniform-in-volume high-temperature area-law theorems for 3D Abelian
`ℤ₂` Wegner lattice gauge theory (Wegner 1971)**:
1. Planar `R × T` Wilson loop `wilsonRect3D`, Stokes identity (`wilsonRect3D_eq_boundary_prod`),
   gauge invariance, and exact spanning-surface expansion (`wilsonRectExpectation3D_eq_ratio`).
2. Minimal-surface lower bound (`minimal_surface_area_ge_rect_area`): `R * T ≤ S.card` for every
   spanning surface `S`, via vertical-column gauge cochains `columnFluxConfig`.
3. Universal 3D lower bound (`wilsonRectExpectation3D_ge_tanh_pow_area`): `(tanh β)^(R*T) ≤ ⟨W⟩ ≤ 1`.
4. Volume-cancelling Peierls inequality (`wilsonRectExpectation3D_le_peierls_sum`), uniform degree
   `≤ 12` (`card_plaqNeighbors_le_twelve`), Klarner–Peierls frontier counting
   (`card_boundaryConnectedSpans3D_of_card_le`), and a **uniform-in-`(Lx, Ly, Lz)` high-temperature
   3D exponential area law & sandwich theorem** (`wilsonRectExpectation3D_uniform_peierls_area_law`,
   `wilsonRectExpectation3D_sandwich_3d_area_law`).

**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators

/-! ### 1. Planar `R × T` Rectangular Wilson Loop & Exact 3D Character Expansion -/

def rectPlaqEmb {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) :
    Fin R × Fin T ↪ Plaq3D Lx Ly Lz :=
  ⟨fun xy => Plaq3D.xy (Fin.castLE hR xy.1, Fin.castLE hT xy.2, z₀), fun ⟨_, _⟩ ⟨_, _⟩ h => by
    injection h with h₁; simp only [Prod.mk.injEq] at h₁
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h₁.1)) (Fin.ext (by simpa using congrArg Fin.val h₁.2.1))⟩

def rectPlaq3D {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) : Finset (Plaq3D Lx Ly Lz) :=
  (Finset.univ : Finset (Fin R × Fin T)).map (rectPlaqEmb R T hR hT z₀)
theorem card_rectPlaq3D {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) :
    (rectPlaq3D R T hR hT z₀).card = R * T := by simp [rectPlaq3D]
lemma mem_rectPlaq3D_xy {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1))
    (x : Fin Lx) (y : Fin Ly) (z : Fin (Lz + 1)) :
    Plaq3D.xy (x, y, z) ∈ rectPlaq3D R T hR hT z₀ ↔ x.1 < R ∧ y.1 < T ∧ z = z₀ := by
  simp only [rectPlaq3D, rectPlaqEmb, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨⟨a, b⟩, h⟩; injection h with h₁; simp only [Prod.mk.injEq] at h₁
            exact ⟨by rw [← h₁.1]; exact a.2, by rw [← h₁.2.1]; exact b.2, h₁.2.2.symm⟩,
         by rintro ⟨hx, hy, rfl⟩
            exact ⟨(⟨x.1, hx⟩, ⟨y.1, hy⟩), congrArg Plaq3D.xy (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl))⟩⟩
def boundaryLinks3D {Lx Ly Lz : ℕ} (S : Finset (Plaq3D Lx Ly Lz)) : Finset (Link3D Lx Ly Lz) :=
  Finset.univ.filter (fun e => boundary3D S e = 1)
def wilsonRect3D {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (U : Z2Config3D Lx Ly Lz) : ℝ :=
  ∏ p ∈ rectPlaq3D R T hR hT z₀, z2Spin (plaq3D U p)
def spanningSurfaces3D {Lx Ly Lz : ℕ} (rect : Finset (Plaq3D Lx Ly Lz)) : Finset (Finset (Plaq3D Lx Ly Lz)) :=
  Finset.univ.filter (fun S => ∀ e : Link3D Lx Ly Lz, boundary3D S e = boundary3D rect e)

/-- Discrete 3D Stokes identity: the plaquette product equals the boundary link product. -/
theorem wilsonRect3D_eq_boundary_prod {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) (U : Z2Config3D Lx Ly Lz) :
    wilsonRect3D R T hR hT z₀ U = ∏ e ∈ boundaryLinks3D (rectPlaq3D R T hR hT z₀), z2Spin (U.eval e) := by
  rw [wilsonRect3D, ← z2Spin_sum, sum_plaq3D_eq_sum_boundary3D, ← z2Spin_sum]; congr 1
  rw [boundaryLinks3D, Finset.sum_filter]
  exact Finset.sum_congr rfl fun e _ => by rcases z2_cases (boundary3D (rectPlaq3D R T hR hT z₀) e) with h | h <;> simp [h]

theorem wilsonRect3D_gauge_invariant {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) (g : Z2GaugeTransform3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) :
    wilsonRect3D R T hR hT z₀ (z2GaugeAct3D g U) = wilsonRect3D R T hR hT z₀ U := by
  simp only [wilsonRect3D, plaq3D_gauge_invariant]
theorem boundary3D_symmDiff {Lx Ly Lz : ℕ} (A B : Finset (Plaq3D Lx Ly Lz)) (e : Link3D Lx Ly Lz) :
    boundary3D (symmDiff A B) e = boundary3D A e + boundary3D B e := by
  have hrew : ∀ S : Finset (Plaq3D Lx Ly Lz), boundary3D S e =
      ∑ p : Plaq3D Lx Ly Lz, if p ∈ S then (if e ∈ plaqBoundary p then (1 : ZMod 2) else 0) else 0 :=
    fun S => by rw [boundary3D, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew (symmDiff A B), hrew A, hrew B, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, z2_add_self]
lemma boundary3D_disjoint_union {Lx Ly Lz : ℕ} {A B : Finset (Plaq3D Lx Ly Lz)} (hDisj : Disjoint A B) (e : Link3D Lx Ly Lz) :
    boundary3D (A ∪ B) e = boundary3D A e + boundary3D B e := by rw [boundary3D, boundary3D, boundary3D, Finset.sum_union hDisj]
private lemma z2Spin_prod_mul_symmDiff {α : Type*} [DecidableEq α] [Fintype α] (f : α → ZMod 2) (A B : Finset α) :
    (∏ p ∈ A, z2Spin (f p)) * (∏ p ∈ B, z2Spin (f p)) = ∏ p ∈ symmDiff A B, z2Spin (f p) := by
  rw [← z2Spin_sum, ← z2Spin_sum, ← z2Spin_sum, ← z2Spin_add]; congr 1
  have hrew : ∀ S : Finset α, (∑ p ∈ S, f p) = ∑ p : α, if p ∈ S then f p else 0 := fun S => by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hrew A, hrew B, hrew (symmDiff A B), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by by_cases hA : p ∈ A <;> by_cases hB : p ∈ B <;> simp [Finset.mem_symmDiff, hA, hB, z2_add_self]
private lemma boltzmannWeight3D_expand' {Lx Ly Lz : ℕ} (β : ℝ) (U : Z2Config3D Lx Ly Lz) :
    boltzmannWeight3D β U = (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
      ∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaq3D U p) := by
  have hE : ∀ a : ZMod 2, Real.exp (β * z2Spin a) = Real.cosh β * (1 + Real.tanh β * z2Spin a) := fun a => by
    rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]; have hC := ne_of_gt (Real.cosh_pos β); field_simp [hC]
  rw [boltzmannWeight3D, plaquetteAction3D, Finset.mul_sum, Real.exp_sum]
  simp_rw [hE, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; congr 1
  simp_rw [show ∀ p : Plaq3D Lx Ly Lz, 1 + Real.tanh β * z2Spin (plaq3D U p) = Real.tanh β * z2Spin (plaq3D U p) + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq3D Lx Ly Lz)).powerset = Finset.univ by ext S; simp]
  exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]
noncomputable def wilsonRectExpectation3D (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (β : ℝ) : ℝ :=
  (∑ U : Z2Config3D Lx Ly Lz, wilsonRect3D R T hR hT z₀ U * boltzmannWeight3D β U) / partitionFn3D Lx Ly Lz β
theorem partitionFn3D_pos (Lx Ly Lz : ℕ) (β : ℝ) : 0 < partitionFn3D Lx Ly Lz β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0⟩, Finset.mem_univ _⟩
theorem closedSurfaces3D_sum_pos (Lx Ly Lz : ℕ) (β : ℝ) : 0 < ∑ C ∈ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ C.card := by
  have hZ := partitionFn3D_pos Lx Ly Lz β; rw [partitionFn3D_character_expansion] at hZ
  exact pos_of_mul_pos_right hZ (le_of_lt (by rw [card_Z2Config3D]; have := Real.cosh_pos β; positivity))

/-- **Exact 3D Spanning-Surface Character Expansion:**
`⟨W(R × T)⟩ = (∑_{S ∈ spanningSurfaces3D rect} (tanh β)^|S|) / (∑_{C ∈ closedSurfaces3D} (tanh β)^|C|)`. -/
theorem wilsonRectExpectation3D_eq_ratio (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (β : ℝ) :
    wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β =
    (∑ S ∈ spanningSurfaces3D (rectPlaq3D R T hR hT z₀), (Real.tanh β) ^ S.card) /
      (∑ C ∈ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ C.card) := by
  set rect := rectPlaq3D R T hR hT z₀
  have hNum : (∑ U : Z2Config3D Lx Ly Lz, wilsonRect3D R T hR hT z₀ U * boltzmannWeight3D β U) =
      (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
        ∑ S ∈ spanningSurfaces3D rect, (Real.tanh β) ^ S.card := by
    have hTerm : ∀ U : Z2Config3D Lx Ly Lz, wilsonRect3D R T hR hT z₀ U * boltzmannWeight3D β U =
        (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
          ∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card * ∏ p ∈ symmDiff rect S, z2Spin (plaq3D U p) := fun U => by
      rw [boltzmannWeight3D_expand', mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun S _ => by rw [mul_left_comm, wilsonRect3D, z2Spin_prod_mul_symmDiff]
    simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    have hSel : (∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card *
          ∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ symmDiff rect S, z2Spin (plaq3D U p)) =
        (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) * ∑ S ∈ spanningSurfaces3D rect, (Real.tanh β) ^ S.card := by
      rw [Finset.mul_sum, spanningSurfaces3D, Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hSpan : ∀ e : Link3D Lx Ly Lz, boundary3D S e = boundary3D rect e
      · rw [if_pos hSpan, sum_z2Spin_plaqSubset_eq_card_of_closed_surface _ (fun e => by rw [boundary3D_symmDiff, hSpan e, z2_add_self]), mul_comm]
      · have hOp : ∃ e : Link3D Lx Ly Lz, boundary3D (symmDiff rect S) e ≠ 0 := by
          rcases not_forall.mp hSpan with ⟨e, he⟩; refine ⟨e, fun h0 => he ?_⟩; rw [boundary3D_symmDiff] at h0
          calc boundary3D S e = boundary3D rect e + (boundary3D rect e + boundary3D S e) := by rw [← add_assoc, z2_add_self, zero_add]
            _ = boundary3D rect e := by rw [h0, add_zero]
        rw [if_neg hSpan, sum_z2Spin_plaqSubset_eq_zero_of_open_boundary _ hOp, mul_zero]
    rw [hSel]; ring
  rw [wilsonRectExpectation3D, hNum, partitionFn3D_character_expansion]
  exact mul_div_mul_left _ _ (by rw [card_Z2Config3D]; have := Real.cosh_pos β; positivity)

/-! ### 2. Vertical-Column Gauge Cochain & Exact 3D Minimal-Surface Area Lower Bound -/

def columnFluxConfig {Lx Ly Lz : ℕ} (x : Fin Lx) (y : Fin Ly) : Z2Config3D Lx Ly Lz where
  ux _ := 0; uy e := if x.1 < e.1.1 ∧ e.2.1 = y then 1 else 0; uz _ := 0
theorem plaq3D_columnFluxConfig {Lx Ly Lz : ℕ} (x : Fin Lx) (y : Fin Ly) (p : Plaq3D Lx Ly Lz) :
    plaq3D (columnFluxConfig x y) p = match p with
      | .xy (x', y', _) => if x' = x ∧ y' = y then 1 else 0 | .yz _ => 0 | .zx _ => 0 := by
  rcases p with ⟨x', y', z'⟩ | ⟨x', y', z'⟩ | ⟨x', y', z'⟩
  · simp only [plaq3D, plaqXY, columnFluxConfig, zero_add, add_zero, Fin.val_succ, Fin.val_castSucc]
    by_cases hy : y' = y
    · subst hy; rcases lt_trichotomy x'.1 x.1 with hlt | heq | hgt
      · simp [show ¬ x.1 < x'.1 + 1 by omega, show ¬ x.1 < x'.1 by omega, show x' ≠ x from fun h => by subst h; omega]
      · have hx : x' = x := Fin.ext heq; subst hx; simp
      · simp [show x.1 < x'.1 + 1 by omega, hgt, show x' ≠ x from fun h => by subst h; omega, z2_add_self]
    · simp [hy]
  · simp [plaq3D, plaqYZ, columnFluxConfig, z2_add_self]
  · simp [plaq3D, plaqZX, columnFluxConfig]
/-- **3D Minimal-Surface Area Lower Bound:** Every spanning surface `S` of `rectPlaq3D R T` satisfies `R * T ≤ S.card`. -/
theorem minimal_surface_area_ge_rect_area {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) {S : Finset (Plaq3D Lx Ly Lz)} (hS : S ∈ spanningSurfaces3D (rectPlaq3D R T hR hT z₀)) :
    R * T ≤ S.card := by
  have hBdry := (Finset.mem_filter.mp hS).2
  have hCol : ∀ ab : Fin R × Fin T, ∃ z : Fin (Lz + 1), Plaq3D.xy (Fin.castLE hR ab.1, Fin.castLE hT ab.2, z) ∈ S := by
    rintro ⟨a, b⟩; set x : Fin Lx := Fin.castLE hR a; set y : Fin Ly := Fin.castLE hT b; set U := columnFluxConfig (Lz := Lz) x y
    have hRectSum : (∑ p ∈ rectPlaq3D R T hR hT z₀, plaq3D U p) = 1 := by
      rw [Finset.sum_eq_single (Plaq3D.xy (x, y, z₀))]
      · simp [U, plaq3D_columnFluxConfig]
      · intro p hp hne; simp only [rectPlaq3D, rectPlaqEmb, Finset.mem_map, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨⟨a', b'⟩, rfl⟩
        change plaq3D (columnFluxConfig x y) (Plaq3D.xy (Fin.castLE hR a', Fin.castLE hT b', z₀)) = 0
        rw [plaq3D_columnFluxConfig]; dsimp only; split_ifs with hxy
        · rcases hxy with ⟨hx', hy'⟩
          exact absurd (show rectPlaqEmb R T hR hT z₀ (a', b') = Plaq3D.xy (x, y, z₀) from
            congrArg Plaq3D.xy (Prod.ext hx' (Prod.ext hy' rfl))) hne
        · rfl
      · intro hAbs; exact absurd ((mem_rectPlaq3D_xy R T hR hT z₀ x y z₀).mpr ⟨a.2, b.2, rfl⟩) hAbs
    have hSSum : (∑ p ∈ S, plaq3D U p) = 1 := by
      rw [sum_plaq3D_eq_sum_boundary3D, Finset.sum_congr rfl (fun e _ => by rw [hBdry e]), ← sum_plaq3D_eq_sum_boundary3D, hRectSum]
    have hEx : ∃ p ∈ S, plaq3D U p ≠ 0 := by
      by_contra hAll; rw [Finset.sum_eq_zero fun p hp => Classical.byContradiction fun hne => hAll ⟨p, hp, hne⟩] at hSSum; exact zero_ne_one hSSum
    rcases hEx with ⟨⟨x', y', z'⟩ | ⟨x', y', z'⟩ | ⟨x', y', z'⟩, hpS, hpNe⟩
    · dsimp only [U] at hpNe; rw [plaq3D_columnFluxConfig] at hpNe; dsimp only at hpNe
      split_ifs at hpNe with hxy
      · rcases hxy with ⟨rfl, rfl⟩; exact ⟨z', hpS⟩
      · exact absurd rfl hpNe
    · simp [U, plaq3D_columnFluxConfig] at hpNe
    · simp [U, plaq3D_columnFluxConfig] at hpNe
  classical
  let f : Fin R × Fin T → Plaq3D Lx Ly Lz := fun ab => Plaq3D.xy (Fin.castLE hR ab.1, Fin.castLE hT ab.2, Classical.choose (hCol ab))
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun _ _ _ _ hEq => by
    injection hEq with h₁; simp only [Prod.mk.injEq] at h₁
    exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val h₁.1)) (Fin.ext (by simpa using congrArg Fin.val h₁.2.1))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => Classical.choose_spec (hCol ab)) hInj

/-! ### 3. Universal 3D Lower Bound & Elementary Bounds (`tanh(β)^{RT} ≤ ⟨W(R × T)⟩ ≤ 1`) -/

private lemma tanh_nonneg_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β :=
  Or.elim (eq_or_lt_of_le hβ) (fun h => by rw [← h]; simp) (fun h => le_of_lt (tanh_pos_of_pos h))
/-- **Universal 3D Lower Bound:** `(Real.tanh β) ^ (R * T) ≤ ⟨W(R × T)⟩` for all `Lx, Ly, Lz, β ≥ 0`. -/
theorem wilsonRectExpectation3D_ge_tanh_pow_area (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1))
    {β : ℝ} (hβ : 0 ≤ β) : (Real.tanh β) ^ (R * T) ≤ wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β := by
  set rect := rectPlaq3D R T hR hT z₀
  rw [wilsonRectExpectation3D_eq_ratio, le_div_iff₀ (closedSurfaces3D_sum_pos Lx Ly Lz β), Finset.mul_sum]
  have hBij : (∑ S ∈ spanningSurfaces3D rect, (Real.tanh β) ^ S.card) =
      ∑ C ∈ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ (symmDiff rect C).card := by
    refine (Finset.sum_bij (fun C _ => symmDiff rect C) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro C hC; rw [spanningSurfaces3D, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun e => by rw [boundary3D_symmDiff, (Finset.mem_filter.mp hC).2 e, add_zero]⟩
    · intro _ _ _ _ hEq; simpa [symmDiff_symmDiff_cancel_left] using congrArg (symmDiff rect) hEq
    · intro S hS; refine ⟨symmDiff rect S, ?_, symmDiff_symmDiff_cancel_left rect S⟩
      rw [closedSurfaces3D, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, fun e => by rw [boundary3D_symmDiff, (Finset.mem_filter.mp hS).2 e, z2_add_self]⟩
  rw [hBij]; refine Finset.sum_le_sum fun C _ => ?_; rw [← pow_add]
  have hCard : (symmDiff rect C).card ≤ R * T + C.card := by
    calc (symmDiff rect C).card ≤ (rect ∪ C).card := Finset.card_le_card fun x hx => by rcases Finset.mem_symmDiff.mp hx with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      _ ≤ rect.card + C.card := Finset.card_union_le rect C
      _ = R * T + C.card := by rw [card_rectPlaq3D]
  exact pow_le_pow_of_le_one (tanh_nonneg_of_nonneg hβ) (le_of_lt (tanh_lt_one β)) hCard
theorem wilsonRectExpectation3D_le_one (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (β : ℝ) :
    wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ≤ 1 := by
  rw [wilsonRectExpectation3D, div_le_one (partitionFn3D_pos Lx Ly Lz β), partitionFn3D]
  refine Finset.sum_le_sum fun U _ => ?_
  have hW : wilsonRect3D R T hR hT z₀ U ≤ 1 := by
    rw [wilsonRect3D, ← z2Spin_sum]
    rcases z2_cases (∑ p ∈ rectPlaq3D R T hR hT z₀, plaq3D U p) with h | h <;> rw [h]
    · simp [z2Spin_zero]
    · norm_num [z2Spin_one]
  have hPos : 0 < boltzmannWeight3D β U := Real.exp_pos _; nlinarith
theorem wilsonRectExpectation3D_pos (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) {β : ℝ} (hβ : 0 < β) :
    0 < wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β :=
  lt_of_lt_of_le (pow_pos (tanh_pos_of_pos hβ) _) (wilsonRectExpectation3D_ge_tanh_pow_area Lx Ly Lz R T hR hT z₀ (le_of_lt hβ))

/-! ### 4. Volume-Cancelling 3D Peierls Decomposition -/

def plaqSharesEdge {Lx Ly Lz : ℕ} (p q : Plaq3D Lx Ly Lz) : Prop := ∃ e ∈ plaqBoundary p, e ∈ plaqBoundary q
instance instDecidablePlaqSharesEdge {Lx Ly Lz : ℕ} (p q : Plaq3D Lx Ly Lz) : Decidable (plaqSharesEdge p q) := by
  unfold plaqSharesEdge; infer_instance
def adjIn {Lx Ly Lz : ℕ} (S : Finset (Plaq3D Lx Ly Lz)) (p q : Plaq3D Lx Ly Lz) : Prop := p ∈ S ∧ q ∈ S ∧ plaqSharesEdge p q
def reachIn {Lx Ly Lz : ℕ} (B : Finset (Link3D Lx Ly Lz)) (S : Finset (Plaq3D Lx Ly Lz)) (q : Plaq3D Lx Ly Lz) : Prop :=
  ∃ p ∈ S, (∃ e ∈ B, e ∈ plaqBoundary p) ∧ Relation.ReflTransGen (adjIn S) p q
noncomputable def bdryComponent {Lx Ly Lz : ℕ} (B : Finset (Link3D Lx Ly Lz)) (S : Finset (Plaq3D Lx Ly Lz)) :
    Finset (Plaq3D Lx Ly Lz) := by classical exact S.filter (fun q => reachIn B S q)
noncomputable def boundaryConnectedSpans3D {Lx Ly Lz : ℕ} (rect : Finset (Plaq3D Lx Ly Lz)) : Finset (Finset (Plaq3D Lx Ly Lz)) := by
  classical exact (spanningSurfaces3D rect).filter (fun S₀ => ∀ q ∈ S₀, reachIn (boundaryLinks3D rect) S₀ q)
private lemma bdryComponent_split {Lx Ly Lz : ℕ} (rect : Finset (Plaq3D Lx Ly Lz)) {S : Finset (Plaq3D Lx Ly Lz)}
    (hS : S ∈ spanningSurfaces3D rect) :
    let S₀ := bdryComponent (boundaryLinks3D rect) S
    S₀ ∈ boundaryConnectedSpans3D rect ∧ (S \ S₀) ∈ closedSurfaces3D Lx Ly Lz ∧ S₀ ∪ (S \ S₀) = S ∧ S.card = S₀.card + (S \ S₀).card := by
  classical
  set B := boundaryLinks3D rect; set S₀ := bdryComponent B S; set C₁ := S \ S₀
  have hUnion : S₀ ∪ C₁ = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hDisj : Disjoint S₀ C₁ := disjoint_sdiff_self_right
  have hCard : S.card = S₀.card + C₁.card := by rw [← hUnion, Finset.card_union_of_disjoint hDisj]
  have hNoShare : ∀ p ∈ S₀, ∀ q ∈ C₁, ¬ plaqSharesEdge p q := fun p hp q hq hSh => by
    rcases (Finset.mem_filter.mp hp).2 with ⟨r, hrS, hrB, hrp⟩
    exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hq).1, r, hrS, hrB, hrp.tail ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_sdiff.mp hq).1, hSh⟩⟩)
  have hC1Closed : C₁ ∈ closedSurfaces3D Lx Ly Lz := by
    rw [closedSurfaces3D, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun e => ?_⟩
    by_cases hHit : ∃ q ∈ C₁, e ∈ plaqBoundary q
    · rcases hHit with ⟨q, hqC, heq⟩
      have heNotB : e ∉ B := fun heB => (Finset.mem_sdiff.mp hqC).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqC).1, q, (Finset.mem_sdiff.mp hqC).1, ⟨e, heB, heq⟩, .refl⟩)
      have hRectZero : boundary3D rect e = 0 := Or.elim (z2_cases (boundary3D rect e)) id
        (fun h1 => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩ : e ∈ B) heNotB)
      have hSZero : boundary3D S e = 0 := by rw [(Finset.mem_filter.mp hS).2 e, hRectZero]
      have hS0Zero : boundary3D S₀ e = 0 := Finset.sum_eq_zero fun p hp => by
        have hne : e ∉ plaqBoundary p := fun hep => hNoShare p hp q hqC ⟨e, hep, heq⟩; simp [hne]
      rw [← hUnion, boundary3D_disjoint_union hDisj, hS0Zero, zero_add] at hSZero; exact hSZero
    · exact Finset.sum_eq_zero fun q hq => by have hne : e ∉ plaqBoundary q := fun heq => hHit ⟨q, hq, heq⟩; simp [hne]
  have hS0Span : S₀ ∈ spanningSurfaces3D rect := by
    rw [spanningSurfaces3D, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun e => ?_⟩
    have hEq := (Finset.mem_filter.mp hS).2 e
    rw [← hUnion, boundary3D_disjoint_union hDisj, (Finset.mem_filter.mp hC1Closed).2 e, add_zero] at hEq; exact hEq
  have hS0Conn : ∀ q ∈ S₀, reachIn B S₀ q := fun q hq => by
    rcases (Finset.mem_filter.mp hq).2 with ⟨r, hrS, hrB, hrq⟩; clear hq
    refine ⟨r, Finset.mem_filter.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨hab.1, r, hrS, hrB, hra⟩, Finset.mem_filter.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
  exact ⟨Finset.mem_filter.mpr ⟨hS0Span, hS0Conn⟩, hC1Closed, hUnion, hCard⟩
/-- **Volume-Cancelling 3D Peierls Inequality:** Bulk closed surfaces cancel identically. -/
theorem wilsonRectExpectation3D_le_peierls_sum (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1))
    {β : ℝ} (hβ : 0 ≤ β) :
    wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ≤ ∑ S₀ ∈ boundaryConnectedSpans3D (rectPlaq3D R T hR hT z₀), (Real.tanh β) ^ S₀.card := by
  classical
  set rect := rectPlaq3D R T hR hT z₀; set B := boundaryLinks3D rect
  rw [wilsonRectExpectation3D_eq_ratio, div_le_iff₀ (closedSurfaces3D_sum_pos Lx Ly Lz β), Finset.sum_mul_sum, ← Finset.sum_product']
  let g : Finset (Plaq3D Lx Ly Lz) → Finset (Plaq3D Lx Ly Lz) × Finset (Plaq3D Lx Ly Lz) := fun S => (bdryComponent B S, S \ bdryComponent B S)
  have hMaps : ∀ S ∈ spanningSurfaces3D rect, g S ∈ boundaryConnectedSpans3D rect ×ˢ closedSurfaces3D Lx Ly Lz :=
    fun S hS => let ⟨h1, h2, _, _⟩ := bdryComponent_split rect hS; Finset.mem_product.mpr ⟨h1, h2⟩
  have hInj : Set.InjOn g (spanningSurfaces3D rect) := fun S₁ hS₁ S₂ hS₂ hEq => by
    have h1 : bdryComponent (boundaryLinks3D rect) S₁ = bdryComponent (boundaryLinks3D rect) S₂ := congrArg Prod.fst hEq
    have h2 : S₁ \ bdryComponent (boundaryLinks3D rect) S₁ = S₂ \ bdryComponent (boundaryLinks3D rect) S₂ := congrArg Prod.snd hEq
    rcases bdryComponent_split rect hS₁ with ⟨_, _, hU₁, _⟩; rcases bdryComponent_split rect hS₂ with ⟨_, _, hU₂, _⟩
    rw [← hU₁, ← hU₂, h2, h1]
  calc ∑ S ∈ spanningSurfaces3D rect, (Real.tanh β) ^ S.card
      = ∑ S ∈ spanningSurfaces3D rect, (Real.tanh β) ^ (g S).1.card * (Real.tanh β) ^ (g S).2.card :=
        Finset.sum_congr rfl fun S hS => by rcases bdryComponent_split rect hS with ⟨_, _, _, hCard⟩; rw [← pow_add, ← hCard]
    _ = ∑ x ∈ (spanningSurfaces3D rect).image g, (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card :=
        (Finset.sum_image (f := fun x : Finset (Plaq3D Lx Ly Lz) × Finset (Plaq3D Lx Ly Lz) =>
          (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card) (fun x hx y hy h => hInj hx hy h)).symm
    _ ≤ ∑ x ∈ boundaryConnectedSpans3D rect ×ˢ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ x.1.card * (Real.tanh β) ^ x.2.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hMaps)
          fun _ _ _ => mul_nonneg (pow_nonneg (tanh_nonneg_of_nonneg hβ) _) (pow_nonneg (tanh_nonneg_of_nonneg hβ) _)

/-! ### 5. Uniform Plaquette Incidence (`≤ 4`), Degree (`≤ 12`), & Telescoping Perimeter Bound -/

private def predCastSucc {n : ℕ} (a : Fin (n + 1)) : Option (Fin n) := if h : a.1 < n then some ⟨a.1, h⟩ else none
private def predSucc {n : ℕ} (a : Fin (n + 1)) : Option (Fin n) := if h : 0 < a.1 then some ⟨a.1 - 1, by omega⟩ else none
private def fourOpts {α : Type*} [DecidableEq α] (a b c d : Option α) : Finset α := a.toFinset ∪ b.toFinset ∪ c.toFinset ∪ d.toFinset
private lemma card_fourOpts_le {α : Type*} [DecidableEq α] (a b c d : Option α) : (fourOpts a b c d).card ≤ 4 := by
  have h1 : ∀ o : Option α, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
  have := Finset.card_union_le (a.toFinset ∪ b.toFinset ∪ c.toFinset) d.toFinset
  have := Finset.card_union_le (a.toFinset ∪ b.toFinset) c.toFinset; have := Finset.card_union_le a.toFinset b.toFinset
  have := h1 a; have := h1 b; have := h1 c; have := h1 d; dsimp only [fourOpts]; omega
def incidentPlaqs {Lx Ly Lz : ℕ} : Link3D Lx Ly Lz → Finset (Plaq3D Lx Ly Lz)
  | .x (x, y, z) => fourOpts ((predCastSucc y).map (fun y' => .xy (x, y', z))) ((predSucc y).map (fun y' => .xy (x, y', z)))
      ((predCastSucc z).map (fun z' => .zx (x, y, z'))) ((predSucc z).map (fun z' => .zx (x, y, z')))
  | .y (x, y, z) => fourOpts ((predCastSucc x).map (fun x' => .xy (x', y, z))) ((predSucc x).map (fun x' => .xy (x', y, z)))
      ((predCastSucc z).map (fun z' => .yz (x, y, z'))) ((predSucc z).map (fun z' => .yz (x, y, z')))
  | .z (x, y, z) => fourOpts ((predCastSucc y).map (fun y' => .yz (x, y', z))) ((predSucc y).map (fun y' => .yz (x, y', z)))
      ((predCastSucc x).map (fun x' => .zx (x', y, z))) ((predSucc x).map (fun x' => .zx (x', y, z)))
theorem card_incidentPlaqs_le_four {Lx Ly Lz : ℕ} (e : Link3D Lx Ly Lz) : (incidentPlaqs e).card ≤ 4 := by
  rcases e with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> exact card_fourOpts_le _ _ _ _
theorem mem_incidentPlaqs_of_mem_boundary {Lx Ly Lz : ℕ} {e : Link3D Lx Ly Lz} {p : Plaq3D Lx Ly Lz}
    (h : e ∈ plaqBoundary p) : p ∈ incidentPlaqs e := by
  have hCS : ∀ {n} (i : Fin n), predCastSucc i.castSucc = some i := fun i => by simp [predCastSucc, i.2]
  have hS : ∀ {n} (i : Fin n), predSucc i.succ = some i := fun i => by simp [predSucc]
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    simp only [plaqBoundary, Finset.mem_insert, Finset.mem_singleton] at h <;>
    rcases h with rfl | rfl | rfl | rfl <;> simp [incidentPlaqs, fourOpts, hCS, hS]
def plaqNeighbors {Lx Ly Lz : ℕ} (p : Plaq3D Lx Ly Lz) : Finset (Plaq3D Lx Ly Lz) := (Finset.univ.filter (fun q => plaqSharesEdge p q)).erase p
/-- **Uniform 3D Plaquette Degree Bound:** Every 3D plaquette has at most `12` edge-adjacent neighbors. -/
theorem card_plaqNeighbors_le_twelve {Lx Ly Lz : ℕ} (p : Plaq3D Lx Ly Lz) : (plaqNeighbors p).card ≤ 12 := by
  have hSub : plaqNeighbors p ⊆ (plaqBoundary p).biUnion (fun e => (incidentPlaqs e).erase p) := fun q hq => by
    rcases Finset.mem_erase.mp hq with ⟨hne, hFilt⟩; rcases (Finset.mem_filter.mp hFilt).2 with ⟨e, hep, heq⟩
    exact Finset.mem_biUnion.mpr ⟨e, hep, Finset.mem_erase.mpr ⟨hne, mem_incidentPlaqs_of_mem_boundary heq⟩⟩
  have hEdge3 : ∀ e ∈ plaqBoundary p, ((incidentPlaqs e).erase p).card ≤ 3 := fun e he => by
    rw [Finset.card_erase_of_mem (mem_incidentPlaqs_of_mem_boundary he)]; have := card_incidentPlaqs_le_four e; omega
  have hB4 : (plaqBoundary p).card ≤ 4 := by
    rcases p with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))))
  calc (plaqNeighbors p).card ≤ ((plaqBoundary p).biUnion (fun e => (incidentPlaqs e).erase p)).card := Finset.card_le_card hSub
    _ ≤ ∑ e ∈ plaqBoundary p, ((incidentPlaqs e).erase p).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ plaqBoundary p, 3 := Finset.sum_le_sum hEdge3
    _ = (plaqBoundary p).card * 3 := by simp
    _ ≤ 12 := by omega

/-- Perimeter link count bound via discrete `ZMod 2` telescoping: `|∂(rectPlaq3D R T)| ≤ 2 * (R + T)`. -/
theorem card_boundaryLinks3D_rect_le {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) :
    (boundaryLinks3D (rectPlaq3D R T hR hT z₀)).card ≤ 2 * (R + T) := by
  set rect := rectPlaq3D R T hR hT z₀
  let perimX : Finset (Link3D Lx Ly Lz) := (Finset.univ : Finset (Fin R × Bool)).image
    (fun xb => Link3D.x (Fin.castLE hR xb.1, if xb.2 then ⟨T, by omega⟩ else 0, z₀))
  let perimY : Finset (Link3D Lx Ly Lz) := (Finset.univ : Finset (Fin T × Bool)).image
    (fun yb => Link3D.y (if yb.2 then ⟨R, by omega⟩ else 0, Fin.castLE hT yb.1, z₀))
  have hTele : ∀ U : Z2Config3D Lx Ly Lz, (∑ p ∈ rect, plaq3D U p) =
      (∑ x : Fin R, (U.ux (Fin.castLE hR x, 0, z₀) + U.ux (Fin.castLE hR x, ⟨T, by omega⟩, z₀))) +
      (∑ y : Fin T, (U.uy (0, Fin.castLE hT y, z₀) + U.uy (⟨R, by omega⟩, Fin.castLE hT y, z₀))) := fun U => by
    dsimp only [rect]; rw [rectPlaq3D, Finset.sum_map, Fintype.sum_prod_type]
    have hSplit : ∀ (x : Fin R) (y : Fin T), plaq3D U (rectPlaqEmb R T hR hT z₀ (x, y)) =
        (U.ux (Fin.castLE hR x, Fin.castLE (by omega : T + 1 ≤ Ly + 1) y.castSucc, z₀) +
         U.ux (Fin.castLE hR x, Fin.castLE (by omega : T + 1 ≤ Ly + 1) y.succ, z₀)) +
        (U.uy (Fin.castLE (by omega : R + 1 ≤ Lx + 1) x.castSucc, Fin.castLE hT y, z₀) +
         U.uy (Fin.castLE (by omega : R + 1 ≤ Lx + 1) x.succ, Fin.castLE hT y, z₀)) := fun x y => by
      change plaqXY U (Fin.castLE hR x, Fin.castLE hT y, z₀) = _; unfold plaqXY
      rw [show (Fin.castLE hT y).castSucc = Fin.castLE (by omega : T + 1 ≤ Ly + 1) y.castSucc from Fin.ext rfl,
          show (Fin.castLE hT y).succ = Fin.castLE (by omega : T + 1 ≤ Ly + 1) y.succ from Fin.ext rfl,
          show (Fin.castLE hR x).castSucc = Fin.castLE (by omega : R + 1 ≤ Lx + 1) x.castSucc from Fin.ext rfl,
          show (Fin.castLE hR x).succ = Fin.castLE (by omega : R + 1 ≤ Lx + 1) x.succ from Fin.ext rfl]; ring
    rw [Finset.sum_congr rfl fun x _ => (Finset.sum_congr rfl fun y _ => hSplit x y).trans Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      have hT' := z2_sum_telescope T (fun j => U.ux (Fin.castLE hR x, Fin.castLE (by omega : T + 1 ≤ Ly + 1) j, z₀))
      rw [show Fin.castLE (by omega : T + 1 ≤ Ly + 1) (0 : Fin (T + 1)) = (0 : Fin (Ly + 1)) from Fin.ext rfl,
          show Fin.castLE (by omega : T + 1 ≤ Ly + 1) (Fin.last T) = ⟨T, by omega⟩ from Fin.ext rfl] at hT'; exact hT'
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      have hR' := z2_sum_telescope R (fun i => U.uy (Fin.castLE (by omega : R + 1 ≤ Lx + 1) i, Fin.castLE hT y, z₀))
      rw [show Fin.castLE (by omega : R + 1 ≤ Lx + 1) (0 : Fin (R + 1)) = (0 : Fin (Lx + 1)) from Fin.ext rfl,
          show Fin.castLE (by omega : R + 1 ≤ Lx + 1) (Fin.last R) = ⟨R, by omega⟩ from Fin.ext rfl] at hR'; exact hR'
  have hSub : boundaryLinks3D rect ⊆ perimX ∪ perimY := fun e he => by
    by_contra hNot; let U0 : Z2Config3D Lx Ly Lz := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩; let U := flipLink e U0
    have hEval : ∀ e' : Link3D Lx Ly Lz, U.eval e' = if e' = e then 1 else 0 := fun e' => by
      have h0 : U0.eval e' = 0 := by cases e' <;> rfl
      simp [U, flipLink_eval, h0]
    have hZ : ∀ e' ∈ perimX ∪ perimY, U.eval e' = 0 := fun e' he' => by simp [hEval, show e' ≠ e from fun h => hNot (h ▸ he')]
    have hLhs : (∑ p ∈ rect, plaq3D U p) = 1 := by rw [sum_plaq3D_eq_sum_boundary3D]; simp [hEval, mul_ite, (Finset.mem_filter.mp he).2]
    have hRhs : (∑ p ∈ rect, plaq3D U p) = 0 := by
      rw [hTele U]
      have hx0 : ∀ x : Fin R, U.ux (Fin.castLE hR x, 0, z₀) = 0 := fun x => hZ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, false), Finset.mem_univ _, rfl⟩))
      have hxT : ∀ x : Fin R, U.ux (Fin.castLE hR x, ⟨T, by omega⟩, z₀) = 0 := fun x => hZ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x, true), Finset.mem_univ _, rfl⟩))
      have hy0 : ∀ y : Fin T, U.uy (0, Fin.castLE hT y, z₀) = 0 := fun y => hZ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, false), Finset.mem_univ _, rfl⟩))
      have hyR : ∀ y : Fin T, U.uy (⟨R, by omega⟩, Fin.castLE hT y, z₀) = 0 := fun y => hZ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(y, true), Finset.mem_univ _, rfl⟩))
      simp [hx0, hxT, hy0, hyR]
    exact one_ne_zero (hLhs.symm.trans hRhs)
  have hX : perimX.card ≤ 2 * R := le_trans Finset.card_image_le (by simp; omega)
  have hY : perimY.card ≤ 2 * T := le_trans Finset.card_image_le (by simp; omega)
  have := Finset.card_le_card hSub; have := Finset.card_union_le perimX perimY; omega
def rootPlaqs3D {Lx Ly Lz : ℕ} (rect : Finset (Plaq3D Lx Ly Lz)) : Finset (Plaq3D Lx Ly Lz) := (boundaryLinks3D rect).biUnion incidentPlaqs
theorem card_rootPlaqs3D_le {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) :
    (rootPlaqs3D (rectPlaq3D R T hR hT z₀)).card ≤ 8 * (R + T) := by
  calc (rootPlaqs3D (rectPlaq3D R T hR hT z₀)).card ≤ ∑ e ∈ boundaryLinks3D (rectPlaq3D R T hR hT z₀), (incidentPlaqs e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ boundaryLinks3D (rectPlaq3D R T hR hT z₀), 4 := Finset.sum_le_sum fun e _ => card_incidentPlaqs_le_four e
    _ = (boundaryLinks3D (rectPlaq3D R T hR hT z₀)).card * 4 := by simp
    _ ≤ 8 * (R + T) := by linarith [card_boundaryLinks3D_rect_le R T hR hT z₀]
/-! ### 6. Klarner–Peierls Frontier Induction & Uniform Cluster Counting Bound -/
private noncomputable def frontierClusters {Lx Ly Lz : ℕ} (F : Finset (Plaq3D Lx Ly Lz)) (m : ℕ) : Finset (Finset (Plaq3D Lx Ly Lz)) := by
  classical exact Finset.univ.filter fun S => S.card = m ∧ ∀ q ∈ S, ∃ p ∈ S, p ∈ F ∧ Relation.ReflTransGen (adjIn S) p q
private lemma card_frontierClusters_le {Lx Ly Lz : ℕ} :
    ∀ (m : ℕ) (F : Finset (Plaq3D Lx Ly Lz)), (frontierClusters F m).card ≤ 2 ^ F.card * 4096 ^ m
  | 0, F => by
    classical
    have hSub : frontierClusters F 0 ⊆ {∅} := fun S hS => Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2.1)
    calc (frontierClusters F 0).card ≤ ({∅} : Finset (Finset (Plaq3D Lx Ly Lz))).card := Finset.card_le_card hSub
      _ = 1 := Finset.card_singleton _
      _ ≤ 2 ^ F.card * 4096 ^ 0 := by simp; exact Nat.one_le_pow _ _ (by omega)
  | m + 1, F => by
    classical
    suffices hRec : ∀ (k : ℕ) (G : Finset (Plaq3D Lx Ly Lz)), G.card = k → (frontierClusters G (m + 1)).card ≤ 2 ^ k * 4096 ^ (m + 1) from hRec F.card F rfl
    intro k; induction k with
    | zero =>
      intro G hG
      have hEmp : frontierClusters G (m + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS => by
        have hCardS : S.card = m + 1 := (Finset.mem_filter.mp hS).2.1
        rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨q, hq⟩
        rcases (Finset.mem_filter.mp hS).2.2 q hq with ⟨p, _, hpG, _⟩
        rw [Finset.card_eq_zero.mp hG] at hpG; exact Finset.notMem_empty p hpG
      rw [hEmp]; simp
    | succ k ihK =>
      intro G hG; rcases Finset.card_pos.mp (by omega : 0 < G.card) with ⟨r, hrG⟩
      set G' := G.erase r; have hG'Card : G'.card = k := by rw [Finset.card_erase_of_mem hrG, hG]; omega
      set C0 := (frontierClusters G (m + 1)).filter (fun S => r ∉ S); set C1 := (frontierClusters G (m + 1)).filter (fun S => r ∈ S)
      have hSplit : (frontierClusters G (m + 1)).card = C0.card + C1.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
        congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hC0 : C0.card ≤ 2 ^ k * 4096 ^ (m + 1) := le_trans (Finset.card_le_card fun S hS => by
        rcases Finset.mem_filter.mp hS with ⟨hFC, hrNot⟩; rcases (Finset.mem_filter.mp hFC).2 with ⟨hCard, hReach⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard, fun q hq => ?_⟩
        rcases hReach q hq with ⟨p, hpS, hpG, hpq⟩; exact ⟨p, hpS, Finset.mem_erase.mpr ⟨fun hEq => hrNot (hEq ▸ hpS), hpG⟩, hpq⟩) (ihK G' hG'Card)
      have hC1 : C1.card ≤ 2 ^ k * 4096 ^ (m + 1) := by
        have hMaps : ∀ S ∈ C1, S.erase r ∈ frontierClusters (G' ∪ plaqNeighbors r) m := fun S hS => by
          rcases Finset.mem_filter.mp hS with ⟨hFC, hrS⟩; rcases (Finset.mem_filter.mp hFC).2 with ⟨hCard, hReach⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.card_erase_of_mem hrS, hCard]; omega, fun q hq => ?_⟩
          rcases Finset.mem_erase.mp hq with ⟨hqr, hqS⟩; rcases hReach q hqS with ⟨p₀, hp₀S, hp₀G, hPath⟩
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn S) p₀ b → b ≠ r →
              ∃ p ∈ S.erase r, p ∈ G' ∪ plaqNeighbors r ∧ Relation.ReflTransGen (adjIn (S.erase r)) p b := by
            intro b hP; induction hP with
            | refl => intro hne; exact ⟨p₀, Finset.mem_erase.mpr ⟨hne, hp₀S⟩, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hp₀G⟩), .refl⟩
            | @tail a c _ hac ih =>
              intro hcr; by_cases har : a = r
              · subst har; exact ⟨c, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩,
                  Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hcr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac.2.2⟩⟩), .refl⟩
              · rcases ih har with ⟨p, hp, hpF, hpa⟩
                exact ⟨p, hp, hpF, hpa.tail ⟨Finset.mem_erase.mpr ⟨har, hac.1⟩, Finset.mem_erase.mpr ⟨hcr, hac.2.1⟩, hac.2.2⟩⟩
          exact hLift hPath hqr
        have hInj : Set.InjOn (fun S : Finset (Plaq3D Lx Ly Lz) => S.erase r) C1 := fun S₁ hS₁ S₂ hS₂ hEq => by
          dsimp only at hEq; rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2, ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, hEq]
        have hCardU : (G' ∪ plaqNeighbors r).card ≤ k + 12 := by
          have := Finset.card_union_le G' (plaqNeighbors r); have := card_plaqNeighbors_le_twelve r; omega
        calc C1.card ≤ (frontierClusters (G' ∪ plaqNeighbors r) m).card := Finset.card_le_card_of_injOn _ hMaps hInj
          _ ≤ 2 ^ (G' ∪ plaqNeighbors r).card * 4096 ^ m := card_frontierClusters_le m _
          _ ≤ 2 ^ (k + 12) * 4096 ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hCardU)
          _ = 2 ^ k * 4096 ^ (m + 1) := by rw [pow_add, pow_succ]; ring
      rw [hSplit, pow_succ]; linarith
/-- **Uniform-in-`(Lx, Ly, Lz)` Peierls Cluster Count Bound:** At most `2^(8*(R+T)) * 4096^m` spans of size `m`. -/
theorem card_boundaryConnectedSpans3D_of_card_le {Lx Ly Lz : ℕ} (R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) (m : ℕ) :
    ((boundaryConnectedSpans3D (rectPlaq3D R T hR hT z₀)).filter (fun S => S.card = m)).card ≤ 2 ^ (8 * (R + T)) * 4096 ^ m := by
  classical
  set rect := rectPlaq3D R T hR hT z₀
  have hSub : (boundaryConnectedSpans3D rect).filter (fun S => S.card = m) ⊆ frontierClusters (rootPlaqs3D rect) m := fun S hS => by
    rcases Finset.mem_filter.mp hS with ⟨hConn, hCard⟩; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard, fun q hq => ?_⟩
    rcases (Finset.mem_filter.mp hConn).2 q hq with ⟨p, hpS, ⟨e, heB, hep⟩, hpq⟩
    exact ⟨p, hpS, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs_of_mem_boundary hep⟩, hpq⟩
  calc ((boundaryConnectedSpans3D rect).filter (fun S => S.card = m)).card ≤ (frontierClusters (rootPlaqs3D rect) m).card := Finset.card_le_card hSub
    _ ≤ 2 ^ (rootPlaqs3D rect).card * 4096 ^ m := card_frontierClusters_le m _
    _ ≤ 2 ^ (8 * (R + T)) * 4096 ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (card_rootPlaqs3D_le R T hR hT z₀))
/-! ### 7. Uniform-in-Volume 3D High-Temperature Exponential Area Law & Sandwich Theorem -/
private lemma geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) : (∑ k ∈ Finset.range n, q ^ k) ≤ 1 / (1 - q) := by
  have hId : (1 - q) * (∑ k ∈ Finset.range n, q ^ k) = 1 - q ^ n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀' (by linarith : 0 < 1 - q), hId]; linarith [pow_nonneg hq0 n]
/-- **Uniform-in-`(Lx, Ly, Lz)` 3D High-Temperature Peierls Area Law:** Holds for ALL `Lx, Ly, Lz`, `4096 * tanh β < 1`. -/
theorem wilsonRectExpectation3D_uniform_peierls_area_law (Lx Ly Lz R T : ℕ) (hR : R ≤ Lx) (hT : T ≤ Ly)
    (z₀ : Fin (Lz + 1)) {β : ℝ} (hβ : 0 ≤ β) (hHighT : 4096 * Real.tanh β < 1) :
    wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ≤ (2 : ℝ) ^ (8 * (R + T)) / (1 - 4096 * Real.tanh β) * (4096 * Real.tanh β) ^ (R * T) := by
  classical
  set rect := rectPlaq3D R T hR hT z₀; set t := Real.tanh β; set q := 4096 * t; set N := Fintype.card (Plaq3D Lx Ly Lz)
  have ht0 : 0 ≤ t := tanh_nonneg_of_nonneg hβ; have hq0 : 0 ≤ q := by positivity
  have hGroup : (∑ S₀ ∈ boundaryConnectedSpans3D rect, t ^ S₀.card) =
      ∑ m ∈ Finset.Icc (R * T) N, (((boundaryConnectedSpans3D rect).filter (fun S => S.card = m)).card : ℝ) * t ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc (R * T) N)]
    · exact Finset.sum_congr rfl fun m _ => by
        rw [Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const, nsmul_eq_mul]
    · exact fun S hS => Finset.mem_Icc.mpr ⟨minimal_surface_area_ge_rect_area R T hR hT z₀ (Finset.mem_filter.mp hS).1, Finset.card_le_univ S⟩
  have hBound : (∑ m ∈ Finset.Icc (R * T) N, (((boundaryConnectedSpans3D rect).filter (fun S => S.card = m)).card : ℝ) * t ^ m) ≤
      (2 : ℝ) ^ (8 * (R + T)) * ∑ m ∈ Finset.Icc (R * T) N, q ^ m := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ => ?_
    have hNat : (((boundaryConnectedSpans3D rect).filter (fun S => S.card = m)).card : ℝ) ≤ (2 : ℝ) ^ (8 * (R + T)) * (4096 : ℝ) ^ m := by
      exact_mod_cast card_boundaryConnectedSpans3D_of_card_le R T hR hT z₀ m
    calc _ ≤ (2 : ℝ) ^ (8 * (R + T)) * (4096 : ℝ) ^ m * t ^ m := mul_le_mul_of_nonneg_right hNat (pow_nonneg ht0 m)
      _ = (2 : ℝ) ^ (8 * (R + T)) * q ^ m := by rw [mul_assoc, ← mul_pow]
  have hGeom : (∑ m ∈ Finset.Icc (R * T) N, q ^ m) ≤ q ^ (R * T) / (1 - q) := by
    by_cases hLe : R * T ≤ N
    · have hReidx : (∑ m ∈ Finset.Icc (R * T) N, q ^ m) = q ^ (R * T) * ∑ k ∈ Finset.range (N + 1 - R * T), q ^ k := by
        rw [Finset.mul_sum]
        refine (Finset.sum_bij (fun k _ => R * T + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - R * T, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      rw [hReidx, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le hq0 hHighT _) (pow_nonneg hq0 _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg (pow_nonneg hq0 _) (by linarith)
  calc wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β
      ≤ (2 : ℝ) ^ (8 * (R + T)) * ∑ m ∈ Finset.Icc (R * T) N, q ^ m := le_trans (wilsonRectExpectation3D_le_peierls_sum Lx Ly Lz R T hR hT z₀ hβ) (hGroup ▸ hBound)
    _ ≤ (2 : ℝ) ^ (8 * (R + T)) * (q ^ (R * T) / (1 - q)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
    _ = (2 : ℝ) ^ (8 * (R + T)) / (1 - q) * q ^ (R * T) := by ring
noncomputable def wegner3dStringTensionLower (β : ℝ) : ℝ := -Real.log ((2 : ℝ) ^ 28 * Real.tanh β)
theorem wegner3dStringTensionLower_pos {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) : 0 < wegner3dStringTensionLower β := by
  unfold wegner3dStringTensionLower; linarith [Real.log_neg (mul_pos (by positivity) (tanh_pos_of_pos hβ)) hHighT]
/-- **Pure Exponential Area-Law Sandwich Theorem (Uniform in `(Lx, Ly, Lz)`):**
`exp (-σ₂(β) * R * T) ≤ ⟨W(R × T)⟩_{Lx,Ly,Lz,β} ≤ (1 / (1 - 4096 * tanh β)) * exp (-σ₃(β) * R * T)`. -/
theorem wilsonRectExpectation3D_sandwich_3d_area_law (Lx Ly Lz R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T)
    (hR : R ≤ Lx) (hT : T ≤ Ly) (z₀ : Fin (Lz + 1)) {β : ℝ} (hβ : 0 < β) (hHighT : (2 : ℝ) ^ 28 * Real.tanh β < 1) :
    Real.exp (-wegner2dStringTension β * (R * T : ℝ)) ≤ wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ∧
    wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β ≤ (1 / (1 - 4096 * Real.tanh β)) * Real.exp (-wegner3dStringTensionLower β * (R * T : ℝ)) := by
  have hTpos := tanh_pos_of_pos hβ
  have h4096 : 4096 * Real.tanh β < 1 := by nlinarith [show (4096 : ℝ) ≤ (2 : ℝ) ^ 28 by norm_num]
  have hLowerExp : Real.exp (-wegner2dStringTension β * (R * T : ℝ)) = (Real.tanh β) ^ (R * T) := by
    rw [show -wegner2dStringTension β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log (Real.tanh β) by unfold wegner2dStringTension; push_cast; ring,
      ← Real.log_pow, Real.exp_log (pow_pos hTpos _)]
  have hUpperExp : Real.exp (-wegner3dStringTensionLower β * (R * T : ℝ)) = ((2 : ℝ) ^ 28 * Real.tanh β) ^ (R * T) := by
    rw [show -wegner3dStringTensionLower β * (R * T : ℝ) = ((R * T : ℕ) : ℝ) * Real.log ((2 : ℝ) ^ 28 * Real.tanh β) by
      unfold wegner3dStringTensionLower; push_cast; ring, ← Real.log_pow, Real.exp_log (pow_pos (mul_pos (by positivity) hTpos) _)]
  have hPowPerim : (2 : ℝ) ^ (8 * (R + T)) ≤ ((2 : ℝ) ^ 16) ^ (R * T) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by nlinarith : 8 * (R + T) ≤ 16 * (R * T))
  refine ⟨hLowerExp ▸ wilsonRectExpectation3D_ge_tanh_pow_area Lx Ly Lz R T hR hT z₀ (le_of_lt hβ), ?_⟩
  rw [hUpperExp]
  calc wilsonRectExpectation3D Lx Ly Lz R T hR hT z₀ β
      ≤ (2 : ℝ) ^ (8 * (R + T)) / (1 - 4096 * Real.tanh β) * (4096 * Real.tanh β) ^ (R * T) :=
        wilsonRectExpectation3D_uniform_peierls_area_law Lx Ly Lz R T hR hT z₀ (le_of_lt hβ) h4096
    _ ≤ ((2 : ℝ) ^ 16) ^ (R * T) / (1 - 4096 * Real.tanh β) * (4096 * Real.tanh β) ^ (R * T) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hPowPerim (by linarith)) (pow_nonneg (by positivity) _)
    _ = (1 / (1 - 4096 * Real.tanh β)) * ((2 : ℝ) ^ 28 * Real.tanh β) ^ (R * T) := by
        rw [div_eq_mul_one_div, mul_right_comm, ← mul_pow]; norm_num; ring
/-- Unit-cube sanity check: `wilsonRectExpectation3D 1 1 1 1 1` matches `unitCube3D_single_plaquette_expectation_exact`. -/
theorem wilsonRectExpectation3D_unitCube_sanity (β : ℝ) :
    wilsonRectExpectation3D 1 1 1 1 1 le_rfl le_rfl 0 β = (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) := by
  have hRect : rectPlaq3D (Lx := 1) (Ly := 1) (Lz := 1) 1 1 le_rfl le_rfl 0 = {.xy (0, 0, 0)} := by
    ext p; simp only [rectPlaq3D, rectPlaqEmb, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨by rintro ⟨⟨a, b⟩, rfl⟩; fin_cases a; fin_cases b; rfl, by rintro rfl; exact ⟨(0, 0), rfl⟩⟩
  rw [wilsonRectExpectation3D, ← unitCube3D_single_plaquette_expectation_exact β (.xy (0, 0, 0)), wilsonExpectation3D]
  congr 1; exact Finset.sum_congr rfl fun U _ => by simp [wilsonRect3D, hRect]
end EverythingIsALie.LatticeGauge
