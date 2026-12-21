/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.FiniteLatticeGaugeMeasure

/-!
# 3D `ℤ₂` Wegner Lattice Gauge Theory: Non-Decoupling Bianchi Identity & Exact `1×1×1` Cube Path Integral

Moves beyond 2D decoupled plaquettes to **3D Abelian `ℤ₂`
Wegner lattice gauge theory (Wegner 1971)** on arbitrary finite open-boundary cubic lattices
`Lx × Ly × Lz`.

## Scope

This module formalizes **3D Abelian `ℤ₂` lattice gauge theory** on finite open-boundary
cubic lattices `Lx × Ly × Lz` (`Lx, Ly, Lz : ℕ`), demonstrating genuine **non-decoupling
plaquette dynamics** beyond 2D:
1. Local 3D `ℤ₂` gauge invariance of `XY`, `YZ`, and `ZX` plaquettes (`plaq3D_gauge_invariant`).
2. Exact **3D lattice Bianchi identity** on every elementary cube (`cube_bianchi_identity`,
   `cube_bianchi_spin_product`), proving `U ↦ plaq3D U` is **not surjective** whenever
   `0 < Lx ∧ 0 < Ly ∧ 0 < Lz` (`plaqMap3D_not_surjective`), contrasting with 2D axial gauge.
3. Exact 3D **high-temperature / character expansion closed-surface selection rule**
   (`sum_z2Spin_plaqSubset_eq_zero_of_open_boundary`,
   `sum_z2Spin_plaqSubset_eq_card_of_closed_surface`, `z2_3d_closed_surface_selection`).
4. Exact real Boltzmann evaluation of the **`1 × 1 × 1` unit cube** (`12` links, `4,096`
   configurations, `6` coupled plaquettes):
   `partitionFn3D 1 1 1 β = 4096 * (cosh β)^6 * (1 + (tanh β)^6)` (`unitCube3D_partitionFn_exact`)
   and `wilsonExpectation3D 1 1 1 β p₀ = (tanh β + (tanh β)^5) / (1 + (tanh β)^6) > tanh β` for
   `β > 0` (`unitCube3D_single_plaquette_expectation_exact`, `unitCube3D_strictly_exceeds_2d_area_law`).

**Scope boundary:** This is not a proof of the 4D non-Abelian continuum Yang–Mills mass gap;
4D non-Abelian `SU(N)` continuum reconstruction and mass-gap bounds remain open.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators

/-! ### 1. Concrete 3D Finite Open-Boundary Cubic Lattice `Lx × Ly × Lz` -/

abbrev Vertex3D (Lx Ly Lz : ℕ) := Fin (Lx + 1) × Fin (Ly + 1) × Fin (Lz + 1)
abbrev XLink (Lx Ly Lz : ℕ) := Fin Lx × Fin (Ly + 1) × Fin (Lz + 1)
abbrev YLink (Lx Ly Lz : ℕ) := Fin (Lx + 1) × Fin Ly × Fin (Lz + 1)
abbrev ZLink (Lx Ly Lz : ℕ) := Fin (Lx + 1) × Fin (Ly + 1) × Fin Lz
abbrev XYPlaq (Lx Ly Lz : ℕ) := Fin Lx × Fin Ly × Fin (Lz + 1)
abbrev YZPlaq (Lx Ly Lz : ℕ) := Fin (Lx + 1) × Fin Ly × Fin Lz
abbrev ZXPlaq (Lx Ly Lz : ℕ) := Fin Lx × Fin (Ly + 1) × Fin Lz
abbrev Cube3D (Lx Ly Lz : ℕ) := Fin Lx × Fin Ly × Fin Lz

/-- `Link3D` and `Plaq3D`: oriented links and elementary plaquettes on `Lx × Ly × Lz`. -/
inductive Link3D (Lx Ly Lz : ℕ)
  | x : XLink Lx Ly Lz → Link3D Lx Ly Lz
  | y : YLink Lx Ly Lz → Link3D Lx Ly Lz
  | z : ZLink Lx Ly Lz → Link3D Lx Ly Lz
  deriving DecidableEq
inductive Plaq3D (Lx Ly Lz : ℕ)
  | xy : XYPlaq Lx Ly Lz → Plaq3D Lx Ly Lz
  | yz : YZPlaq Lx Ly Lz → Plaq3D Lx Ly Lz
  | zx : ZXPlaq Lx Ly Lz → Plaq3D Lx Ly Lz
  deriving DecidableEq
def Link3D.toSumEquiv (Lx Ly Lz : ℕ) :
    Link3D Lx Ly Lz ≃ XLink Lx Ly Lz ⊕ (YLink Lx Ly Lz ⊕ ZLink Lx Ly Lz) where
  toFun | .x e => .inl e | .y e => .inr (.inl e) | .z e => .inr (.inr e)
  invFun | .inl e => .x e | .inr (.inl e) => .y e | .inr (.inr e) => .z e
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with e | (e | e) <;> rfl
def Plaq3D.toSumEquiv (Lx Ly Lz : ℕ) :
    Plaq3D Lx Ly Lz ≃ XYPlaq Lx Ly Lz ⊕ (YZPlaq Lx Ly Lz ⊕ ZXPlaq Lx Ly Lz) where
  toFun | .xy p => .inl p | .yz p => .inr (.inl p) | .zx p => .inr (.inr p)
  invFun | .inl p => .xy p | .inr (.inl p) => .yz p | .inr (.inr p) => .zx p
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with p | (p | p) <;> rfl
instance instFintypeLink3D (Lx Ly Lz : ℕ) : Fintype (Link3D Lx Ly Lz) :=
  Fintype.ofEquiv _ (Link3D.toSumEquiv Lx Ly Lz).symm
instance instFintypePlaq3D (Lx Ly Lz : ℕ) : Fintype (Plaq3D Lx Ly Lz) :=
  Fintype.ofEquiv _ (Plaq3D.toSumEquiv Lx Ly Lz).symm

theorem card_Link3D (Lx Ly Lz : ℕ) :
    Fintype.card (Link3D Lx Ly Lz) =
    Lx * (Ly + 1) * (Lz + 1) + (Lx + 1) * Ly * (Lz + 1) + (Lx + 1) * (Ly + 1) * Lz := by
  rw [Fintype.card_congr (Link3D.toSumEquiv Lx Ly Lz)]; simp [Fintype.card_sum, Fintype.card_prod]; ring
theorem card_Plaq3D (Lx Ly Lz : ℕ) :
    Fintype.card (Plaq3D Lx Ly Lz) =
    Lx * Ly * (Lz + 1) + (Lx + 1) * Ly * Lz + Lx * (Ly + 1) * Lz := by
  rw [Fintype.card_congr (Plaq3D.toSumEquiv Lx Ly Lz)]; simp [Fintype.card_sum, Fintype.card_prod]; ring

/-- A `ℤ₂` gauge link configuration on the finite 3D lattice `Lx × Ly × Lz`. -/
@[ext]
structure Z2Config3D (Lx Ly Lz : ℕ) where
  ux : XLink Lx Ly Lz → ZMod 2
  uy : YLink Lx Ly Lz → ZMod 2
  uz : ZLink Lx Ly Lz → ZMod 2
def Z2Config3D.eval {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) : Link3D Lx Ly Lz → ZMod 2
  | .x e => U.ux e | .y e => U.uy e | .z e => U.uz e
def Z2Config3D.toLinkFunEquiv (Lx Ly Lz : ℕ) :
    Z2Config3D Lx Ly Lz ≃ (Link3D Lx Ly Lz → ZMod 2) where
  toFun U := U.eval
  invFun f := ⟨fun e => f (.x e), fun e => f (.y e), fun e => f (.z e)⟩
  left_inv U := by cases U; rfl
  right_inv f := by funext e; cases e <;> rfl
noncomputable instance instFintypeZ2Config3D (Lx Ly Lz : ℕ) : Fintype (Z2Config3D Lx Ly Lz) :=
  Fintype.ofEquiv _ (Z2Config3D.toLinkFunEquiv Lx Ly Lz).symm
theorem card_Z2Config3D (Lx Ly Lz : ℕ) :
    Fintype.card (Z2Config3D Lx Ly Lz) = 2 ^ (Fintype.card (Link3D Lx Ly Lz)) := by
  rw [Fintype.card_congr (Z2Config3D.toLinkFunEquiv Lx Ly Lz)]; simp [ZMod.card]

abbrev Z2GaugeTransform3D (Lx Ly Lz : ℕ) := Vertex3D Lx Ly Lz → ZMod 2

/-- Local 3D `ℤ₂` gauge transformation acting on `X`, `Y`, and `Z` links. -/
def z2GaugeAct3D {Lx Ly Lz : ℕ} (g : Z2GaugeTransform3D Lx Ly Lz)
    (U : Z2Config3D Lx Ly Lz) : Z2Config3D Lx Ly Lz where
  ux e := g (e.1.castSucc, e.2.1, e.2.2) + U.ux e + g (e.1.succ, e.2.1, e.2.2)
  uy e := g (e.1, e.2.1.castSucc, e.2.2) + U.uy e + g (e.1, e.2.1.succ, e.2.2)
  uz e := g (e.1, e.2.1, e.2.2.castSucc) + U.uz e + g (e.1, e.2.1, e.2.2.succ)

theorem z2GaugeAct3D_zero {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) : z2GaugeAct3D 0 U = U := by
  ext e <;> simp [z2GaugeAct3D]
theorem z2GaugeAct3D_add {Lx Ly Lz : ℕ} (g₁ g₂ : Z2GaugeTransform3D Lx Ly Lz)
    (U : Z2Config3D Lx Ly Lz) : z2GaugeAct3D (g₁ + g₂) U = z2GaugeAct3D g₁ (z2GaugeAct3D g₂ U) := by
  ext e <;> (simp only [z2GaugeAct3D, Pi.add_apply]; ring)

/-- `XY`-, `YZ`-, and `ZX`-plane plaquette holonomies in `ZMod 2`. -/
def plaqXY {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (p : XYPlaq Lx Ly Lz) : ZMod 2 :=
  U.ux (p.1, p.2.1.castSucc, p.2.2) + U.uy (p.1.succ, p.2.1, p.2.2) +
  U.ux (p.1, p.2.1.succ, p.2.2) + U.uy (p.1.castSucc, p.2.1, p.2.2)
def plaqYZ {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (p : YZPlaq Lx Ly Lz) : ZMod 2 :=
  U.uy (p.1, p.2.1, p.2.2.castSucc) + U.uz (p.1, p.2.1.succ, p.2.2) +
  U.uy (p.1, p.2.1, p.2.2.succ) + U.uz (p.1, p.2.1.castSucc, p.2.2)
def plaqZX {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (p : ZXPlaq Lx Ly Lz) : ZMod 2 :=
  U.uz (p.1.castSucc, p.2.1, p.2.2) + U.ux (p.1, p.2.1, p.2.2.succ) +
  U.uz (p.1.succ, p.2.1, p.2.2) + U.ux (p.1, p.2.1, p.2.2.castSucc)
def plaq3D {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) : Plaq3D Lx Ly Lz → ZMod 2
  | .xy p => plaqXY U p | .yz p => plaqYZ U p | .zx p => plaqZX U p

private lemma z2_four_vertex_cancel (a b c d u : ZMod 2) :
    (a + b) + (b + c) + (c + d) + (d + a) + u = u := by
  calc (a + b) + (b + c) + (c + d) + (d + a) + u = (a + a) + (b + b) + (c + c) + (d + d) + u := by ring
    _ = u := by simp [z2_add_self]

/-- Exact local 3D `ℤ₂` gauge invariance of every `XY`, `YZ`, and `ZX` plaquette. -/
theorem plaq3D_gauge_invariant {Lx Ly Lz : ℕ}
    (g : Z2GaugeTransform3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) (p : Plaq3D Lx Ly Lz) :
    plaq3D (z2GaugeAct3D g U) p = plaq3D U p := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · simp only [plaq3D]
    rw [← z2_four_vertex_cancel (g (x.castSucc, y.castSucc, z)) (g (x.succ, y.castSucc, z))
      (g (x.succ, y.succ, z)) (g (x.castSucc, y.succ, z)) (plaqXY U (x, y, z))]
    simp only [plaqXY, z2GaugeAct3D]; ring
  · simp only [plaq3D]
    rw [← z2_four_vertex_cancel (g (x, y.castSucc, z.castSucc)) (g (x, y.succ, z.castSucc))
      (g (x, y.succ, z.succ)) (g (x, y.castSucc, z.succ)) (plaqYZ U (x, y, z))]
    simp only [plaqYZ, z2GaugeAct3D]; ring
  · simp only [plaq3D]
    rw [← z2_four_vertex_cancel (g (x.castSucc, y, z.castSucc)) (g (x.castSucc, y, z.succ))
      (g (x.succ, y, z.succ)) (g (x.succ, y, z.castSucc)) (plaqZX U (x, y, z))]
    simp only [plaqZX, z2GaugeAct3D]; ring

/-! ### 2. Exact 3D Lattice Bianchi Identity & Non-Surjectivity of the Plaquette Map -/

private lemma fin_castSucc_ne_succ {n : ℕ} (a : Fin n) : a.castSucc ≠ a.succ := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- **3D Lattice Bianchi Identity (`ZMod 2` form):** For every elementary 3D cube `c = (x, y, z)`
and every link configuration `U`, the `ZMod 2` sum of its 6 faces vanishes identically. -/
theorem cube_bianchi_identity {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (c : Cube3D Lx Ly Lz) :
    plaqXY U (c.1, c.2.1, c.2.2.castSucc) + plaqXY U (c.1, c.2.1, c.2.2.succ) +
    plaqYZ U (c.1.castSucc, c.2.1, c.2.2) + plaqYZ U (c.1.succ, c.2.1, c.2.2) +
    plaqZX U (c.1, c.2.1.castSucc, c.2.2) + plaqZX U (c.1, c.2.1.succ, c.2.2) = 0 := by
  rcases c with ⟨x, y, z⟩
  calc
    plaqXY U (x, y, z.castSucc) + plaqXY U (x, y, z.succ) + plaqYZ U (x.castSucc, y, z) +
      plaqYZ U (x.succ, y, z) + plaqZX U (x, y.castSucc, z) + plaqZX U (x, y.succ, z)
      = (U.ux (x, y.castSucc, z.castSucc) + U.ux (x, y.castSucc, z.castSucc)) + (U.ux (x, y.succ, z.castSucc) + U.ux (x, y.succ, z.castSucc)) +
        (U.ux (x, y.castSucc, z.succ) + U.ux (x, y.castSucc, z.succ)) + (U.ux (x, y.succ, z.succ) + U.ux (x, y.succ, z.succ)) +
        (U.uy (x.castSucc, y, z.castSucc) + U.uy (x.castSucc, y, z.castSucc)) + (U.uy (x.succ, y, z.castSucc) + U.uy (x.succ, y, z.castSucc)) +
        (U.uy (x.castSucc, y, z.succ) + U.uy (x.castSucc, y, z.succ)) + (U.uy (x.succ, y, z.succ) + U.uy (x.succ, y, z.succ)) +
        (U.uz (x.castSucc, y.castSucc, z) + U.uz (x.castSucc, y.castSucc, z)) + (U.uz (x.castSucc, y.succ, z) + U.uz (x.castSucc, y.succ, z)) +
        (U.uz (x.succ, y.castSucc, z) + U.uz (x.succ, y.castSucc, z)) + (U.uz (x.succ, y.succ, z) + U.uz (x.succ, y.succ, z)) := by simp only [plaqXY, plaqYZ, plaqZX]; ring
    _ = 0 := by simp [z2_add_self]

/-- **3D Lattice Bianchi Identity (multiplicative spin form):** Product of the 6 face spins is `+1`. -/
theorem cube_bianchi_spin_product {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (c : Cube3D Lx Ly Lz) :
    z2Spin (plaqXY U (c.1, c.2.1, c.2.2.castSucc)) * z2Spin (plaqXY U (c.1, c.2.1, c.2.2.succ)) *
    z2Spin (plaqYZ U (c.1.castSucc, c.2.1, c.2.2)) * z2Spin (plaqYZ U (c.1.succ, c.2.1, c.2.2)) *
    z2Spin (plaqZX U (c.1, c.2.1.castSucc, c.2.2)) * z2Spin (plaqZX U (c.1, c.2.1.succ, c.2.2)) = 1 := by
  rw [← z2Spin_add, ← z2Spin_add, ← z2Spin_add, ← z2Spin_add, ← z2Spin_add,
    cube_bianchi_identity U c, z2Spin_zero]

/-- **Non-Decoupling Obstruction (`plaqMap3D_not_surjective`):** Whenever `0 < Lx ∧ 0 < Ly ∧ 0 < Lz`,
`U ↦ plaq3D U` is **not surjective** onto `(Plaq3D Lx Ly Lz → ZMod 2)`, contrasting with 2D. -/
theorem plaqMap3D_not_surjective {Lx Ly Lz : ℕ} (hx : 0 < Lx) (hy : 0 < Ly) (hz : 0 < Lz) :
    ¬ Function.Surjective (plaq3D (Lx := Lx) (Ly := Ly) (Lz := Lz)) := by
  intro hSurj
  let x0 : Fin Lx := ⟨0, hx⟩; let y0 : Fin Ly := ⟨0, hy⟩; let z0 : Fin Lz := ⟨0, hz⟩
  let P : Plaq3D Lx Ly Lz → ZMod 2 := fun p => if p = .xy (x0, y0, z0.castSucc) then 1 else 0
  rcases hSurj P with ⟨U, hU⟩
  have hB := cube_bianchi_identity U (x0, y0, z0)
  have hne : z0.succ ≠ z0.castSucc := (fin_castSucc_ne_succ z0).symm
  have h1 : plaqXY U (x0, y0, z0.castSucc) = 1 := by simpa [plaq3D, P] using congrFun hU (.xy (x0, y0, z0.castSucc))
  have h2 : plaqXY U (x0, y0, z0.succ) = 0 := by simpa [plaq3D, P, hne] using congrFun hU (.xy (x0, y0, z0.succ))
  have h3 : plaqYZ U (x0.castSucc, y0, z0) = 0 := by simpa [plaq3D, P] using congrFun hU (.yz (x0.castSucc, y0, z0))
  have h4 : plaqYZ U (x0.succ, y0, z0) = 0 := by simpa [plaq3D, P] using congrFun hU (.yz (x0.succ, y0, z0))
  have h5 : plaqZX U (x0, y0.castSucc, z0) = 0 := by simpa [plaq3D, P] using congrFun hU (.zx (x0, y0.castSucc, z0))
  have h6 : plaqZX U (x0, y0.succ, z0) = 0 := by simpa [plaq3D, P] using congrFun hU (.zx (x0, y0.succ, z0))
  simp [h1, h2, h3, h4, h5, h6] at hB

/-! ### 3. 3D `ZMod 2` Boundary Operator & Closed-Surface Character Selection Rule -/

/-- The 4 boundary links of an elementary 3D plaquette. -/
def plaqBoundary {Lx Ly Lz : ℕ} : Plaq3D Lx Ly Lz → Finset (Link3D Lx Ly Lz)
  | .xy (x, y, z) => {.x (x, y.castSucc, z), .y (x.succ, y, z), .x (x, y.succ, z), .y (x.castSucc, y, z)}
  | .yz (x, y, z) => {.y (x, y, z.castSucc), .z (x, y.succ, z), .y (x, y, z.succ), .z (x, y.castSucc, z)}
  | .zx (x, y, z) => {.z (x.castSucc, y, z), .x (x, y, z.succ), .z (x.succ, y, z), .x (x, y, z.castSucc)}

/-- The `ZMod 2` boundary `∂S` of a plaquette set `S` on link `e` (`1` iff odd incidence). -/
def boundary3D {Lx Ly Lz : ℕ} (S : Finset (Plaq3D Lx Ly Lz)) (e : Link3D Lx Ly Lz) : ZMod 2 :=
  ∑ p ∈ S, if e ∈ plaqBoundary p then (1 : ZMod 2) else 0

/-- Closed surfaces (2-cycles mod 2): plaquette sets `S` with vanishing link boundary `∂S = 0`. -/
def closedSurfaces3D (Lx Ly Lz : ℕ) : Finset (Finset (Plaq3D Lx Ly Lz)) :=
  Finset.univ.filter (fun S => ∀ e : Link3D Lx Ly Lz, boundary3D S e = 0)

lemma plaq3D_eq_sum_boundary {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) (p : Plaq3D Lx Ly Lz) :
    plaq3D U p = ∑ e ∈ plaqBoundary p, U.eval e := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩
  · have hx := fin_castSucc_ne_succ x; have hy := fin_castSucc_ne_succ y
    simp [plaqBoundary, hy, hx.symm, plaq3D, plaqXY, Z2Config3D.eval]; ring
  · have hy := fin_castSucc_ne_succ y; have hz := fin_castSucc_ne_succ z
    simp [plaqBoundary, hz, hy.symm, plaq3D, plaqYZ, Z2Config3D.eval]; ring
  · have hx := fin_castSucc_ne_succ x; have hz := fin_castSucc_ne_succ z
    simp [plaqBoundary, hx, hz.symm, plaq3D, plaqZX, Z2Config3D.eval]; ring

/-- Discrete 3D Stokes pairing: summing plaquette holonomies over `S` pairs `U` with `∂S`. -/
theorem sum_plaq3D_eq_sum_boundary3D {Lx Ly Lz : ℕ}
    (S : Finset (Plaq3D Lx Ly Lz)) (U : Z2Config3D Lx Ly Lz) :
    (∑ p ∈ S, plaq3D U p) = ∑ e : Link3D Lx Ly Lz, boundary3D S e * U.eval e := by
  have hstep : ∀ p : Plaq3D Lx Ly Lz, (∑ e ∈ plaqBoundary p, U.eval e) =
      ∑ e : Link3D Lx Ly Lz, (if e ∈ plaqBoundary p then (1 : ZMod 2) else 0) * U.eval e := fun p => by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  calc ∑ p ∈ S, plaq3D U p
      = ∑ p ∈ S, ∑ e : Link3D Lx Ly Lz, (if e ∈ plaqBoundary p then (1 : ZMod 2) else 0) * U.eval e :=
        Finset.sum_congr rfl fun p _ => by rw [plaq3D_eq_sum_boundary, hstep]
    _ = ∑ e : Link3D Lx Ly Lz, ∑ p ∈ S, (if e ∈ plaqBoundary p then (1 : ZMod 2) else 0) * U.eval e :=
        Finset.sum_comm
    _ = ∑ e : Link3D Lx Ly Lz, boundary3D S e * U.eval e :=
        Finset.sum_congr rfl fun e _ => by rw [boundary3D, Finset.sum_mul]

/-- Single-link flip involution on 3D `ℤ₂` link configurations. -/
def flipLink {Lx Ly Lz : ℕ} (e₀ : Link3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) : Z2Config3D Lx Ly Lz :=
  (Z2Config3D.toLinkFunEquiv Lx Ly Lz).symm (fun e => U.eval e + if e = e₀ then 1 else 0)
lemma flipLink_eval {Lx Ly Lz : ℕ} (e₀ e : Link3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) :
    (flipLink e₀ U).eval e = U.eval e + if e = e₀ then 1 else 0 :=
  congrFun ((Z2Config3D.toLinkFunEquiv Lx Ly Lz).apply_symm_apply _) e
lemma flipLink_involutive {Lx Ly Lz : ℕ} (e₀ : Link3D Lx Ly Lz) :
    Function.Involutive (flipLink e₀ : Z2Config3D Lx Ly Lz → Z2Config3D Lx Ly Lz) := fun U => by
  apply (Z2Config3D.toLinkFunEquiv Lx Ly Lz).injective; funext e
  change (flipLink e₀ (flipLink e₀ U)).eval e = U.eval e
  rw [flipLink_eval, flipLink_eval, add_assoc]; split_ifs <;> simp [z2_add_self]
lemma sum_plaq3D_flipLink {Lx Ly Lz : ℕ} (S : Finset (Plaq3D Lx Ly Lz))
    (e₀ : Link3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) :
    (∑ p ∈ S, plaq3D (flipLink e₀ U) p) = (∑ p ∈ S, plaq3D U p) + boundary3D S e₀ := by
  rw [sum_plaq3D_eq_sum_boundary3D, sum_plaq3D_eq_sum_boundary3D]
  simp_rw [flipLink_eval, mul_add, Finset.sum_add_distrib]; congr 1; simp [mul_ite]

/-- **Open-Boundary Vanishing Rule:** If any link `e₀` has `∂S(e₀) ≠ 0`, flipping `e₀` is a
sign-reversing involution on `Z2Config3D`, forcing the character sum to vanish. -/
theorem sum_z2Spin_plaqSubset_eq_zero_of_open_boundary {Lx Ly Lz : ℕ}
    (S : Finset (Plaq3D Lx Ly Lz)) (hOpen : ∃ e₀ : Link3D Lx Ly Lz, boundary3D S e₀ ≠ 0) :
    (∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p)) = 0 := by
  rcases hOpen with ⟨e₀, he₀⟩
  have hOne : boundary3D S e₀ = 1 := (z2_cases (boundary3D S e₀)).resolve_left he₀
  have hNeg : ∀ U : Z2Config3D Lx Ly Lz,
      (∏ p ∈ S, z2Spin (plaq3D (flipLink e₀ U) p)) = -(∏ p ∈ S, z2Spin (plaq3D U p)) := fun U => by
    rw [← z2Spin_sum, ← z2Spin_sum, sum_plaq3D_flipLink, hOne, z2Spin_add, z2Spin_one]; ring
  have hSwap : (∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D (flipLink e₀ U) p)) =
      ∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p) :=
    Fintype.sum_equiv (flipLink_involutive e₀).toPerm _ _ (fun _ => rfl)
  have hEqNeg : (∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p)) =
      -(∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p)) :=
    hSwap.symm.trans ((Finset.sum_congr rfl fun U _ => hNeg U).trans (Finset.sum_neg_distrib _))
  linarith

/-- **Closed-Surface Integration Rule:** If `∂S = 0`, then `∏_{p ∈ S} σ(U_p) = 1` for every `U`. -/
theorem sum_z2Spin_plaqSubset_eq_card_of_closed_surface {Lx Ly Lz : ℕ}
    (S : Finset (Plaq3D Lx Ly Lz)) (hClosed : ∀ e : Link3D Lx Ly Lz, boundary3D S e = 0) :
    (∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p)) =
    (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) := by
  have hOne : ∀ U : Z2Config3D Lx Ly Lz, (∏ p ∈ S, z2Spin (plaq3D U p)) = 1 := fun U => by
    rw [← z2Spin_sum, sum_plaq3D_eq_sum_boundary3D]; simp [hClosed, z2Spin_zero]
  simp [hOne]

/-- Combined 3D closed-surface selection rule for arbitrary weighted character sums. -/
theorem z2_3d_closed_surface_selection {Lx Ly Lz : ℕ} (w : Finset (Plaq3D Lx Ly Lz) → ℝ) :
    (∑ S : Finset (Plaq3D Lx Ly Lz),
      w S * (∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ S, z2Spin (plaq3D U p))) =
    (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) * ∑ S ∈ closedSurfaces3D Lx Ly Lz, w S := by
  rw [Finset.mul_sum, closedSurfaces3D, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hClosed : ∀ e : Link3D Lx Ly Lz, boundary3D S e = 0
  · rw [if_pos hClosed, sum_z2Spin_plaqSubset_eq_card_of_closed_surface S hClosed, mul_comm]
  · rw [if_neg hClosed, sum_z2Spin_plaqSubset_eq_zero_of_open_boundary S (not_forall.mp hClosed), mul_zero]

/-! ### 4. 3D Boltzmann Measure & General High-Temperature Character Expansion -/

noncomputable def plaquetteAction3D {Lx Ly Lz : ℕ} (U : Z2Config3D Lx Ly Lz) : ℝ :=
  ∑ p : Plaq3D Lx Ly Lz, z2Spin (plaq3D U p)
noncomputable def boltzmannWeight3D {Lx Ly Lz : ℕ} (β : ℝ) (U : Z2Config3D Lx Ly Lz) : ℝ :=
  Real.exp (β * plaquetteAction3D U)
noncomputable def partitionFn3D (Lx Ly Lz : ℕ) (β : ℝ) : ℝ :=
  ∑ U : Z2Config3D Lx Ly Lz, boltzmannWeight3D β U
noncomputable def wilsonExpectation3D (Lx Ly Lz : ℕ) (β : ℝ) (p₀ : Plaq3D Lx Ly Lz) : ℝ :=
  (∑ U : Z2Config3D Lx Ly Lz, z2Spin (plaq3D U p₀) * boltzmannWeight3D β U) / partitionFn3D Lx Ly Lz β

theorem boltzmannWeight3D_gauge_invariant {Lx Ly Lz : ℕ} (β : ℝ)
    (g : Z2GaugeTransform3D Lx Ly Lz) (U : Z2Config3D Lx Ly Lz) :
    boltzmannWeight3D β (z2GaugeAct3D g U) = boltzmannWeight3D β U := by
  simp only [boltzmannWeight3D, plaquetteAction3D, plaq3D_gauge_invariant]

private lemma exp_mul_z2Spin_cosh_tanh (β : ℝ) (a : ZMod 2) :
    Real.exp (β * z2Spin a) = Real.cosh β * (1 + Real.tanh β * z2Spin a) := by
  rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]
  have hC : Real.cosh β ≠ 0 := ne_of_gt (Real.cosh_pos β); field_simp [hC]

private lemma boltzmannWeight3D_expand {Lx Ly Lz : ℕ} (β : ℝ) (U : Z2Config3D Lx Ly Lz) :
    boltzmannWeight3D β U = (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
      ∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card * ∏ p ∈ S, z2Spin (plaq3D U p) := by
  rw [boltzmannWeight3D, plaquetteAction3D, Finset.mul_sum, Real.exp_sum]
  simp_rw [exp_mul_z2Spin_cosh_tanh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  simp_rw [show ∀ p : Plaq3D Lx Ly Lz,
    1 + Real.tanh β * z2Spin (plaq3D U p) = Real.tanh β * z2Spin (plaq3D U p) + 1 from fun _ => add_comm _ _]
  rw [Finset.prod_add, show (Finset.univ : Finset (Plaq3D Lx Ly Lz)).powerset = Finset.univ by ext S; simp]
  exact Finset.sum_congr rfl fun S _ => by simp [Finset.prod_mul_distrib, Finset.prod_const]

/-- **General 3D High-Temperature Partition Function Expansion:**
`Z(β) = 2^|E| * (cosh β)^|P| * ∑_{S : ∂S = 0} (tanh β)^|S|`. -/
theorem partitionFn3D_character_expansion (Lx Ly Lz : ℕ) (β : ℝ) :
    partitionFn3D Lx Ly Lz β =
    (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
      ∑ S ∈ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ S.card := by
  rw [partitionFn3D]; simp_rw [boltzmannWeight3D_expand]
  rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  rw [z2_3d_closed_surface_selection (fun S => (Real.tanh β) ^ S.card)]; ring

private lemma z2Spin_sq (a : ZMod 2) : z2Spin a * z2Spin a = 1 := by
  rcases z2_cases a with rfl | rfl <;> simp [z2Spin_zero, z2Spin_one]

private lemma z2Spin_mul_prod_symmDiff {α : Type*} [DecidableEq α]
    (f : α → ZMod 2) (S : Finset α) (p₀ : α) :
    z2Spin (f p₀) * (∏ p ∈ S, z2Spin (f p)) = ∏ p ∈ symmDiff S {p₀}, z2Spin (f p) := by
  by_cases hp : p₀ ∈ S
  · have hsd : symmDiff S {p₀} = S.erase p₀ := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = p₀ <;> simp [hx, hp]
    rw [hsd, ← Finset.mul_prod_erase S _ hp, ← mul_assoc, z2Spin_sq, one_mul]
  · have hsd : symmDiff S {p₀} = insert p₀ S := by
      ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = p₀ <;> simp [hx, hp]
    rw [hsd, Finset.prod_insert hp]

private lemma symmDiff_singleton_involutive {α : Type*} [DecidableEq α] (p₀ : α) :
    Function.Involutive (fun S : Finset α => symmDiff S {p₀}) := fun S => by
  ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hx : x = p₀ <;> by_cases hS : x ∈ S <;> simp [hx, hS]

/-- **General 3D Single-Plaquette Numerator Expansion:** Summing `σ(U_{p₀}) * exp(β S(U))`
selects closed surfaces `T ∈ closedSurfaces3D` weighted by `(tanh β)^|T Δ {p₀}|`. -/
theorem single_plaquette_numerator_expansion (Lx Ly Lz : ℕ) (β : ℝ) (p₀ : Plaq3D Lx Ly Lz) :
    (∑ U : Z2Config3D Lx Ly Lz, z2Spin (plaq3D U p₀) * boltzmannWeight3D β U) =
    (Fintype.card (Z2Config3D Lx Ly Lz) : ℝ) * (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
      ∑ T ∈ closedSurfaces3D Lx Ly Lz, (Real.tanh β) ^ (symmDiff T {p₀}).card := by
  have hTerm : ∀ U : Z2Config3D Lx Ly Lz, z2Spin (plaq3D U p₀) * boltzmannWeight3D β U =
      (Real.cosh β) ^ (Fintype.card (Plaq3D Lx Ly Lz)) *
        ∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card * ∏ p ∈ symmDiff S {p₀}, z2Spin (plaq3D U p) :=
    fun U => by
      rw [boltzmannWeight3D_expand, mul_left_comm, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun S _ => by rw [mul_left_comm, z2Spin_mul_prod_symmDiff]
  simp_rw [hTerm]; rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
  have hReindex :
      (∑ S : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ S.card *
        ∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ symmDiff S {p₀}, z2Spin (plaq3D U p)) =
      ∑ T : Finset (Plaq3D Lx Ly Lz), (Real.tanh β) ^ (symmDiff T {p₀}).card *
        ∑ U : Z2Config3D Lx Ly Lz, ∏ p ∈ T, z2Spin (plaq3D U p) :=
    Fintype.sum_equiv (symmDiff_singleton_involutive p₀).toPerm _ _ fun S => by
      simp [symmDiff_singleton_involutive p₀ S]
  rw [hReindex, z2_3d_closed_surface_selection (fun T => (Real.tanh β) ^ (symmDiff T {p₀}).card)]; ring

/-! ### 5. Exact Real Boltzmann Evaluation of the `1 × 1 × 1` 3D Unit Cube (`4,096` Configs) -/

/-- The 6 boundary faces of an elementary cube `c : Cube3D Lx Ly Lz`. -/
def cubeFaces {Lx Ly Lz : ℕ} (c : Cube3D Lx Ly Lz) : Finset (Plaq3D Lx Ly Lz) :=
  {.xy (c.1, c.2.1, c.2.2.castSucc), .xy (c.1, c.2.1, c.2.2.succ),
   .yz (c.1.castSucc, c.2.1, c.2.2), .yz (c.1.succ, c.2.1, c.2.2),
   .zx (c.1, c.2.1.castSucc, c.2.2), .zx (c.1, c.2.1.succ, c.2.2)}

/-- Every elementary cube boundary `cubeFaces c` is closed (`∂(cubeFaces c) = 0`), by Bianchi. -/
theorem cubeFaces_closed {Lx Ly Lz : ℕ} (c : Cube3D Lx Ly Lz) :
    cubeFaces c ∈ closedSurfaces3D Lx Ly Lz := by
  rw [closedSurfaces3D, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun e₀ => ?_⟩
  rcases c with ⟨x, y, z⟩
  let U0 : Z2Config3D Lx Ly Lz := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
  let U : Z2Config3D Lx Ly Lz := flipLink e₀ U0
  have hEval : ∀ e : Link3D Lx Ly Lz, U.eval e = if e = e₀ then 1 else 0 := fun e => by
    have h0 : U0.eval e = 0 := by cases e <;> rfl
    simp [U, flipLink_eval, h0]
  have hSumZero : (∑ p ∈ cubeFaces (x, y, z), plaq3D U p) = 0 := by
    have hx := fin_castSucc_ne_succ x; have hy := fin_castSucc_ne_succ y; have hz := fin_castSucc_ne_succ z
    simp [cubeFaces, hx, hy, hz, plaq3D]
    simpa [add_assoc] using cube_bianchi_identity U (x, y, z)
  rw [sum_plaq3D_eq_sum_boundary3D] at hSumZero; simpa [hEval, mul_ite] using hSumZero

private lemma mem_iff_of_two_incident {Lx Ly Lz : ℕ} {S : Finset (Plaq3D Lx Ly Lz)}
    {e : Link3D Lx Ly Lz} {p q : Plaq3D Lx Ly Lz} (hpq : p ≠ q)
    (hInc : ∀ r : Plaq3D Lx Ly Lz, e ∈ plaqBoundary r ↔ r = p ∨ r = q)
    (hB : boundary3D S e = 0) : p ∈ S ↔ q ∈ S := by
  have hSum : boundary3D S e = (if p ∈ S then (1 : ZMod 2) else 0) + (if q ∈ S then (1 : ZMod 2) else 0) := by
    rw [boundary3D, ← Finset.sum_filter]
    have hEq : S.filter (fun r => e ∈ plaqBoundary r) =
        ({p, q} : Finset (Plaq3D Lx Ly Lz)).filter (fun r => r ∈ S) := by ext r; simp [hInc, and_comm]
    rw [hEq, Finset.sum_filter, Finset.sum_pair hpq]
  rw [hSum] at hB; by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hp, hq] at hB ⊢

/-- **Exact Closed-Surface Classification of the `1 × 1 × 1` Unit Cube:** Exactly two of the
`2⁶ = 64` face subsets satisfy `∂S = 0`: `∅` (area `0`) and `Finset.univ` (area `6`). -/
theorem closedSurfaces3D_unitCube : closedSurfaces3D 1 1 1 = {∅, Finset.univ} := by
  have hUnivEq : cubeFaces (Lx := 1) (Ly := 1) (Lz := 1) (0, 0, 0) = Finset.univ := by
    ext p; simp only [Finset.mem_univ, iff_true]
    rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  ext S; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    have hB : ∀ e : Link3D 1 1 1, boundary3D S e = 0 := (Finset.mem_filter.mp hS).2
    have hAdj : ∀ (e : Link3D 1 1 1) (p q : Plaq3D 1 1 1), p ≠ q →
        (∀ r : Plaq3D 1 1 1, e ∈ plaqBoundary r ↔ r = p ∨ r = q) → (p ∈ S ↔ q ∈ S) :=
      fun e _ _ hpq hInc => mem_iff_of_two_incident hpq hInc (hB e)
    have h1 := hAdj (.y (0, 0, 0)) (.xy (0, 0, 0)) (.yz (0, 0, 0)) (by decide)
      (by rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    have h2 := hAdj (.y (1, 0, 0)) (.xy (0, 0, 0)) (.yz (1, 0, 0)) (by decide)
      (by rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    have h3 := hAdj (.x (0, 0, 0)) (.xy (0, 0, 0)) (.zx (0, 0, 0)) (by decide)
      (by rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    have h4 := hAdj (.x (0, 1, 0)) (.xy (0, 0, 0)) (.zx (0, 1, 0)) (by decide)
      (by rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    have h5 := hAdj (.y (0, 0, 1)) (.xy (0, 0, 1)) (.yz (0, 0, 0)) (by decide)
      (by rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
    have hAll : ∀ r : Plaq3D 1 1 1, r ∈ S ↔ Plaq3D.xy (0, 0, 0) ∈ S := by
      rintro (⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩) <;> fin_cases x <;> fin_cases y <;> fin_cases z
      · exact Iff.rfl
      · exact h5.trans h1.symm
      · exact h1.symm
      · exact h2.symm
      · exact h3.symm
      · exact h4.symm
    by_cases h0 : Plaq3D.xy (0, 0, 0) ∈ S
    · right; ext r; simp [(hAll r).mpr h0]
    · left; ext r; simp [(hAll r).not.mpr h0]
  · rintro (rfl | rfl)
    · simp [closedSurfaces3D, boundary3D]
    · rw [← hUnivEq]; exact cubeFaces_closed (0, 0, 0)

theorem card_unitCube3D_counts :
    Fintype.card (Link3D 1 1 1) = 12 ∧ Fintype.card (Plaq3D 1 1 1) = 6 ∧
    Fintype.card (Z2Config3D 1 1 1) = 4096 :=
  ⟨by rw [card_Link3D], by rw [card_Plaq3D], by rw [card_Z2Config3D, card_Link3D]; norm_num⟩

private lemma unitCube3D_empty_ne_univ : (∅ : Finset (Plaq3D 1 1 1)) ≠ Finset.univ := by
  intro h; have hP := card_unitCube3D_counts.2.1; have := congrArg Finset.card h; simp [hP] at this

/-- **Exact `1 × 1 × 1` 3D Cube Partition Function (`4,096` Link Configurations):**
`Z_{1,1,1}(β) = 4096 * (cosh β)^6 * (1 + (tanh β)^6)`. -/
theorem unitCube3D_partitionFn_exact (β : ℝ) :
    partitionFn3D 1 1 1 β = (4096 : ℝ) * (Real.cosh β) ^ 6 * (1 + (Real.tanh β) ^ 6) := by
  rcases card_unitCube3D_counts with ⟨_, hP, hCfg⟩
  rw [partitionFn3D_character_expansion, hCfg, hP, closedSurfaces3D_unitCube,
    Finset.sum_pair unitCube3D_empty_ne_univ, Finset.card_empty, Finset.card_univ, hP]; norm_num

/-- For every `β ≠ 0`, `Z_{1,1,1}(β) > 4096 * (cosh β)^6` (strictly exceeding decoupled plaquettes). -/
theorem unitCube3D_partitionFn_strictly_exceeds_decoupled {β : ℝ} (hβ : β ≠ 0) :
    partitionFn3D 1 1 1 β > (4096 : ℝ) * (Real.cosh β) ^ 6 := by
  rw [unitCube3D_partitionFn_exact]
  have hTanhNe : Real.tanh β ≠ 0 := by
    rw [Real.tanh_eq]; refine div_ne_zero ?_ (by positivity)
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · exact ne_of_lt (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
    · exact ne_of_gt (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hPowPos : 0 < (Real.tanh β) ^ 6 := by
    rw [show (Real.tanh β) ^ 6 = ((Real.tanh β) ^ 3) ^ 2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 3 hTanhNe)
  have hPrePos : 0 < (4096 : ℝ) * (Real.cosh β) ^ 6 := by have := Real.cosh_pos β; positivity
  nlinarith

/-- **Exact `1 × 1 × 1` 3D Single-Plaquette Expectation (`4,096` Link Configurations):**
For every face `p₀`, `⟨σ(U_{p₀})⟩_{1,1,1,β} = (tanh β + (tanh β)^5) / (1 + (tanh β)^6)`. -/
theorem unitCube3D_single_plaquette_expectation_exact (β : ℝ) (p₀ : Plaq3D 1 1 1) :
    wilsonExpectation3D 1 1 1 β p₀ = (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) := by
  rcases card_unitCube3D_counts with ⟨_, hP, hCfg⟩
  have hCardEmpty : (symmDiff (∅ : Finset (Plaq3D 1 1 1)) {p₀}).card = 1 := by
    have hsd : symmDiff (∅ : Finset (Plaq3D 1 1 1)) {p₀} = {p₀} := by ext x; simp [Finset.mem_symmDiff]
    rw [hsd, Finset.card_singleton]
  have hCardUniv : (symmDiff (Finset.univ : Finset (Plaq3D 1 1 1)) {p₀}).card = 5 := by
    have hsd : symmDiff (Finset.univ : Finset (Plaq3D 1 1 1)) {p₀} = Finset.univ.erase p₀ := by
      ext x; simp [Finset.mem_symmDiff]
    rw [hsd, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, hP]
  rw [wilsonExpectation3D, single_plaquette_numerator_expansion, unitCube3D_partitionFn_exact,
    hCfg, hP, closedSurfaces3D_unitCube, Finset.sum_pair unitCube3D_empty_ne_univ, hCardEmpty, hCardUniv]
  have hPreNe : (4096 : ℝ) * (Real.cosh β) ^ 6 ≠ 0 := by have := Real.cosh_pos β; positivity
  have hDenNe : (1 : ℝ) + (Real.tanh β) ^ 6 ≠ 0 := by
    have : 0 ≤ (Real.tanh β) ^ 6 := by rw [show (Real.tanh β) ^ 6 = ((Real.tanh β) ^ 3) ^ 2 by ring]; exact sq_nonneg _
    linarith
  norm_num; field_simp [hPreNe, hDenNe]

/-- **3D Non-Decoupling Enhancement Strictly Exceeds the 2D Area-Law Value:**
For every `β > 0` and every face `p₀`, the 5-face cube fluctuation strictly raises the
plaquette expectation above the decoupled 2D value `tanh β`. -/
theorem unitCube3D_strictly_exceeds_2d_area_law {β : ℝ} (hβ : 0 < β) (p₀ : Plaq3D 1 1 1) :
    wilsonExpectation3D 1 1 1 β p₀ > Real.tanh β ∧
    (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) > Real.tanh β := by
  have hPos := tanh_pos_of_pos hβ; have hLt := tanh_lt_one β
  have hDen : 0 < 1 + (Real.tanh β) ^ 6 := by positivity
  have hDiff : (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) - Real.tanh β =
      (Real.tanh β) ^ 5 * (1 - Real.tanh β) * (1 + Real.tanh β) / (1 + (Real.tanh β) ^ 6) := by
    field_simp [ne_of_gt hDen]; ring
  have hDiffPos : 0 < (Real.tanh β) ^ 5 * (1 - Real.tanh β) * (1 + Real.tanh β) / (1 + (Real.tanh β) ^ 6) := by
    have : 0 < 1 - Real.tanh β := by linarith
    have : 0 < 1 + Real.tanh β := by linarith
    positivity
  have hIneq : (Real.tanh β + (Real.tanh β) ^ 5) / (1 + (Real.tanh β) ^ 6) > Real.tanh β := by linarith
  exact ⟨by rw [unitCube3D_single_plaquette_expectation_exact]; exact hIneq, hIneq⟩

/-- Infinite-temperature (`β = 0`) disorder sanity check on the `1 × 1 × 1` cube. -/
theorem unitCube3D_zero_beta_sanity (p₀ : Plaq3D 1 1 1) :
    partitionFn3D 1 1 1 0 = 4096 ∧ wilsonExpectation3D 1 1 1 0 p₀ = 0 := by
  rw [unitCube3D_partitionFn_exact, unitCube3D_single_plaquette_expectation_exact,
    Real.cosh_zero, Real.tanh_zero]; norm_num

end EverythingIsALie.LatticeGauge
