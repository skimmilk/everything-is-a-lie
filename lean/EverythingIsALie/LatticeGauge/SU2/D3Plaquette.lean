/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Quaternion
import EverythingIsALie.LatticeGauge.SU2.CompactSU2LatticeMeasure
import EverythingIsALie.LatticeGauge.AbelianAndCluster.Z2D3Plaquette

/-!
# 3D Non-Abelian `SU(2)` Lattice Gauge Theory: Exact Non-Abelian Bianchi Identity & Unit-Cube Tree-Gauge Non-Decoupling

Moves beyond both decoupled 2D `SU(2)` (`CompactSU2LatticeMeasure`)
and Abelian 3D `ℤ₂` (`LatticeZ2D3Plaquette`) to **3D finite-volume non-Abelian compact `SU(2)`
lattice gauge theory** on arbitrary open-boundary cubic lattices `Lx × Ly × Lz`.

## Scope

This module formalizes **3D finite-volume non-Abelian compact `SU(2)` lattice gauge theory** via
unit quaternions `SU2Q ≅ SU(2)` on finite open-boundary cubic lattices `Lx × Ly × Lz`:
1. **Concrete non-Abelian group `SU2Q`** (unit quaternions in Mathlib's `Quaternion ℝ`): `Group`
   instance, class-function trace `su2Trace g = 2 * g.val.re`, cyclic/conjugation invariance,
   explicit non-Abelian witness `i * j = k ≠ -k = j * i`, and Cartan `U(1) ⊂ SU(2)` bridge to
   `su2WeylHaar`, `su2Char 1`, `su2PlaqZ`, and `su2PlaqW` from `CompactSU2LatticeMeasure`.
2. **3D non-Abelian plaquette holonomies & exact local gauge covariance**: oriented `XY`, `YZ`,
   `ZX` holonomies `plaqSU2_3D`, exact covariance `plaqSU2_3D_gauge_covariant`, and exact Wilson
   action / Boltzmann weight invariance (`wilsonActionSU2_3D_gauge_invariant`).
3. **Exact 3D non-Abelian lattice Bianchi identity**: transporting the 3 opposite faces of any
   elementary cube `c` to its base corner yields the exact non-Abelian telescoping identity
   `P_left⁻¹ * P_front * P_bot⁻¹ * P_right * P_back⁻¹ * P_top = 1`
   (`cube_su2_nonabelian_bianchi_identity`), proving `plaqSU2Map3D_not_surjective`.
4. **Exact `1 × 1 × 1` unit-cube maximal-tree gauge reduction & non-Abelian contrast**: a 7-link
   maximal spanning tree fixes every configuration `U` (uniquely up to global `g₀`) to 5 free
   non-tree `SU(2)` links (`unitCubeSU2_exists_tree_gauge`, `unitCubeSU2_maximal_tree_gauge_reduction`),
   forcing the 6th face holonomy to a non-Abelian 5-factor product; two configurations with
   identical traces `(0, 0, 0, 0, 2)` on all 5 independent faces yield opposite 6th-face holonomies
   `+1` vs. `-1` and Wilson actions `4` vs. `0` (`unitCubeSU2_nonabelian_wilson_action_order_matters`).

**Scope boundary:** This is not a proof of the 4D continuum Yang–Mills mass gap; continuum
reconstruction, 4D infinite-volume limits, and mass-gap bounds remain open.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators
noncomputable section

/-! ### 1. Concrete Non-Abelian Group `SU2Q` (Unit Quaternions ≅ `SU(2)`) -/

/-- Elements of `SU(2)` realized concretely as unit quaternions in Mathlib's `Quaternion ℝ`. -/
structure SU2Q where
  val : Quaternion ℝ
  norm_sq : Quaternion.normSq val = 1

namespace SU2Q

@[ext]
theorem ext {g h : SU2Q} (hval : g.val = h.val) : g = h := by
  cases g; cases h; simp only [mk.injEq]; exact hval

theorem norm_sq_coords (g : SU2Q) :
    g.val.re ^ 2 + g.val.imI ^ 2 + g.val.imJ ^ 2 + g.val.imK ^ 2 = 1 := by
  have h := g.norm_sq; rw [Quaternion.normSq_def'] at h; exact h

instance : One SU2Q := ⟨⟨1, map_one Quaternion.normSq⟩⟩
instance : Mul SU2Q := ⟨fun g h => ⟨g.val * h.val, by rw [map_mul, g.norm_sq, h.norm_sq, one_mul]⟩⟩
instance : Inv SU2Q := ⟨fun g => ⟨star g.val, by rw [Quaternion.normSq_star, g.norm_sq]⟩⟩
instance : Neg SU2Q := ⟨fun g => ⟨-g.val, by rw [Quaternion.normSq_neg, g.norm_sq]⟩⟩

@[simp] theorem one_val : (1 : SU2Q).val = 1 := rfl
@[simp] theorem mul_val (g h : SU2Q) : (g * h).val = g.val * h.val := rfl
@[simp] theorem inv_val (g : SU2Q) : (g⁻¹).val = star g.val := rfl
@[simp] theorem neg_val (g : SU2Q) : (-g).val = -g.val := rfl

instance : Group SU2Q where
  mul_assoc a b c := SU2Q.ext (mul_assoc a.val b.val c.val)
  one_mul a := SU2Q.ext (one_mul a.val)
  mul_one a := SU2Q.ext (mul_one a.val)
  inv_mul_cancel a :=
    SU2Q.ext (by rw [mul_val, inv_val, one_val, Quaternion.star_mul_self, a.norm_sq, Quaternion.coe_one])

end SU2Q

private def mkQ (a b c d : ℝ) : Quaternion ℝ := ⟨a, b, c, d⟩
@[simp] private lemma mkQ_re (a b c d : ℝ) : (mkQ a b c d).re = a := rfl
@[simp] private lemma mkQ_imI (a b c d : ℝ) : (mkQ a b c d).imI = b := rfl
@[simp] private lemma mkQ_imJ (a b c d : ℝ) : (mkQ a b c d).imJ = c := rfl
@[simp] private lemma mkQ_imK (a b c d : ℝ) : (mkQ a b c d).imK = d := rfl
private lemma normSq_mkQ (a b c d : ℝ) :
    Quaternion.normSq (mkQ a b c d) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  rw [Quaternion.normSq_def']; rfl

/-- Fundamental `SU(2)` trace `Tr(U) = 2 * Re(q)` matching `2 cos θ` in the fundamental rep. -/
def su2Trace (g : SU2Q) : ℝ := 2 * g.val.re

/-- Imaginary quaternion generators `i, j, k ∈ SU(2)` (corresponding to `-i σ₁, -i σ₂, -i σ₃`). -/
def su2I : SU2Q := ⟨mkQ 0 1 0 0, by rw [normSq_mkQ]; norm_num⟩
def su2J : SU2Q := ⟨mkQ 0 0 1 0, by rw [normSq_mkQ]; norm_num⟩
def su2K : SU2Q := ⟨mkQ 0 0 0 1, by rw [normSq_mkQ]; norm_num⟩

theorem su2Trace_one : su2Trace 1 = 2 := by simp [su2Trace, Quaternion.re_one]
theorem su2Trace_neg (g : SU2Q) : su2Trace (-g) = -su2Trace g := by simp [su2Trace, Quaternion.re_neg]
theorem su2Trace_neg_one : su2Trace (-1) = -2 := by rw [su2Trace_neg, su2Trace_one]
theorem su2Trace_inv (g : SU2Q) : su2Trace g⁻¹ = su2Trace g := by simp [su2Trace, Quaternion.re_star]

theorem su2Trace_mul_comm (g h : SU2Q) : su2Trace (g * h) = su2Trace (h * g) := by
  simp only [su2Trace, SU2Q.mul_val, Quaternion.re_mul]; ring

theorem su2Trace_conj (h g : SU2Q) : su2Trace (h * g * h⁻¹) = su2Trace g := by
  rw [su2Trace_mul_comm (h * g) h⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]

theorem su2Trace_bounds (g : SU2Q) : -2 ≤ su2Trace g ∧ su2Trace g ≤ 2 := by
  have hsq : g.val.re ^ 2 ≤ 1 := by
    have h := g.norm_sq_coords
    nlinarith [sq_nonneg g.val.imI, sq_nonneg g.val.imJ, sq_nonneg g.val.imK]
  unfold su2Trace; constructor <;> nlinarith

theorem su2_neg_one_ne_one : (-1 : SU2Q) ≠ 1 := by
  intro h; have htr := congrArg su2Trace h
  rw [su2Trace_neg_one, su2Trace_one] at htr; norm_num at htr

theorem su2_neg_one_inv : (-1 : SU2Q)⁻¹ = -1 := by
  apply SU2Q.ext; apply Quaternion.ext <;>
    simp [Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

theorem su2_i_mul_j : su2I * su2J = su2K := by
  apply SU2Q.ext; apply Quaternion.ext <;> simp [su2I, su2J, su2K]

theorem su2_j_mul_i : su2J * su2I = -su2K := by
  apply SU2Q.ext; apply Quaternion.ext <;> simp [su2I, su2J, su2K]

theorem su2_k_ne_neg_k : su2K ≠ -su2K := by
  intro h; have hk := congrArg (fun q : SU2Q => q.val.imK) h; simp [su2K] at hk; norm_num at hk

/-- Explicit non-Abelian witness in `SU2Q`: `i * j = k ≠ -k = j * i`. -/
theorem su2q_nonabelian_witness : ∃ g h : SU2Q, g * h ≠ h * g :=
  ⟨su2I, su2J, by rw [su2_i_mul_j, su2_j_mul_i]; exact su2_k_ne_neg_k⟩

/-- Maximal-torus embedding `θ ↦ cos θ + i sin θ ∈ SU(2)`, bridging `SU2Q` to `CompactSU2LatticeMeasure`. -/
def su2AxisI (θ : ℝ) : SU2Q :=
  ⟨mkQ (Real.cos θ) (Real.sin θ) 0 0, by
    rw [normSq_mkQ]; have h := Real.cos_sq_add_sin_sq θ; nlinarith⟩

theorem su2Trace_su2AxisI (θ : ℝ) : su2Trace (su2AxisI θ) = su2Char 1 θ := by
  simp [su2Trace, su2AxisI, su2Char]

theorem su2PlaqZ_eq_weylHaar_su2Trace (β : ℝ) :
    su2WeylHaar (fun θ => Real.exp (β * (su2Trace (su2AxisI θ) / 2))) = su2PlaqZ β := by
  unfold su2PlaqZ; congr 1; funext θ; simp [su2Trace, su2AxisI]

theorem su2PlaqW_eq_weylHaar_su2Trace (β : ℝ) :
    su2WeylHaar (fun θ => (su2Trace (su2AxisI θ) / 2) * Real.exp (β * (su2Trace (su2AxisI θ) / 2))) =
      su2PlaqW β := by
  unfold su2PlaqW; congr 1; funext θ; simp [su2Trace, su2AxisI]

/-! ### 2. 3D Non-Abelian `SU(2)` Plaquette Holonomies & Exact Local Gauge Covariance -/

abbrev Site3D (Lx Ly Lz : ℕ) := Vertex3D Lx Ly Lz
abbrev SU2Config3D (Lx Ly Lz : ℕ) := Link3D Lx Ly Lz → SU2Q
abbrev SU2GaugeTransform3D (Lx Ly Lz : ℕ) := Site3D Lx Ly Lz → SU2Q

def linkSrc3D {Lx Ly Lz : ℕ} : Link3D Lx Ly Lz → Site3D Lx Ly Lz
  | .x (x, y, z) => (x.castSucc, y, z)
  | .y (x, y, z) => (x, y.castSucc, z)
  | .z (x, y, z) => (x, y, z.castSucc)

def linkDst3D {Lx Ly Lz : ℕ} : Link3D Lx Ly Lz → Site3D Lx Ly Lz
  | .x (x, y, z) => (x.succ, y, z)
  | .y (x, y, z) => (x, y.succ, z)
  | .z (x, y, z) => (x, y, z.succ)

def plaqBase3D {Lx Ly Lz : ℕ} : Plaq3D Lx Ly Lz → Site3D Lx Ly Lz
  | .xy (x, y, z) => (x.castSucc, y.castSucc, z)
  | .yz (x, y, z) => (x, y.castSucc, z.castSucc)
  | .zx (x, y, z) => (x.castSucc, y, z.castSucc)

/-- Local non-Abelian `SU(2)` gauge action `U_e ↦ g(src e) * U_e * g(dst e)⁻¹`. -/
def su2GaugeAct3D {Lx Ly Lz : ℕ} (g : Site3D Lx Ly Lz → SU2Q)
    (U : Link3D Lx Ly Lz → SU2Q) : Link3D Lx Ly Lz → SU2Q :=
  fun e => g (linkSrc3D e) * U e * (g (linkDst3D e))⁻¹

theorem su2GaugeAct3D_one {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) :
    su2GaugeAct3D (fun _ => 1) U = U := by
  funext e; simp [su2GaugeAct3D]

theorem su2GaugeAct3D_mul {Lx Ly Lz : ℕ} (g₁ g₂ : Site3D Lx Ly Lz → SU2Q)
    (U : Link3D Lx Ly Lz → SU2Q) :
    su2GaugeAct3D (fun v => g₁ v * g₂ v) U = su2GaugeAct3D g₁ (su2GaugeAct3D g₂ U) := by
  funext e; simp only [su2GaugeAct3D]; group

/-- Oriented 3D non-Abelian `SU(2)` plaquette holonomies starting at `plaqBase3D p`. -/
def plaqSU2_3D {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) : Plaq3D Lx Ly Lz → SU2Q
  | .xy (x, y, z) =>
      U (.x (x, y.castSucc, z)) * U (.y (x.succ, y, z)) *
      (U (.x (x, y.succ, z)))⁻¹ * (U (.y (x.castSucc, y, z)))⁻¹
  | .yz (x, y, z) =>
      U (.y (x, y, z.castSucc)) * U (.z (x, y.succ, z)) *
      (U (.y (x, y, z.succ)))⁻¹ * (U (.z (x, y.castSucc, z)))⁻¹
  | .zx (x, y, z) =>
      U (.z (x.castSucc, y, z)) * U (.x (x, y, z.succ)) *
      (U (.z (x.succ, y, z)))⁻¹ * (U (.x (x, y, z.castSucc)))⁻¹

/-- **Exact Non-Abelian Local Gauge Covariance** of every 3D `XY`, `YZ`, and `ZX` plaquette:
`P_p(g · U) = g(base p) * P_p(U) * g(base p)⁻¹`. -/
theorem plaqSU2_3D_gauge_covariant {Lx Ly Lz : ℕ}
    (g : Site3D Lx Ly Lz → SU2Q) (U : Link3D Lx Ly Lz → SU2Q) (p : Plaq3D Lx Ly Lz) :
    plaqSU2_3D (su2GaugeAct3D g U) p = g (plaqBase3D p) * plaqSU2_3D U p * (g (plaqBase3D p))⁻¹ := by
  rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;>
    simp only [plaqSU2_3D, plaqBase3D, su2GaugeAct3D, linkSrc3D, linkDst3D] <;> group

theorem su2Trace_plaqSU2_3D_gauge_invariant {Lx Ly Lz : ℕ}
    (g : Site3D Lx Ly Lz → SU2Q) (U : Link3D Lx Ly Lz → SU2Q) (p : Plaq3D Lx Ly Lz) :
    su2Trace (plaqSU2_3D (su2GaugeAct3D g U) p) = su2Trace (plaqSU2_3D U p) := by
  rw [plaqSU2_3D_gauge_covariant, su2Trace_conj]

/-- 3D `SU(2)` Wilson plaquette action `S_W(U) = ∑_p Tr(U_p)`. -/
def wilsonActionSU2_3D {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) : ℝ :=
  ∑ p : Plaq3D Lx Ly Lz, su2Trace (plaqSU2_3D U p)

/-- **Exact Local Gauge Invariance** of the 3D `SU(2)` Wilson plaquette action. -/
theorem wilsonActionSU2_3D_gauge_invariant {Lx Ly Lz : ℕ}
    (g : Site3D Lx Ly Lz → SU2Q) (U : Link3D Lx Ly Lz → SU2Q) :
    wilsonActionSU2_3D (su2GaugeAct3D g U) = wilsonActionSU2_3D U :=
  Finset.sum_congr rfl fun p _ => su2Trace_plaqSU2_3D_gauge_invariant g U p

/-- Unnormalized 3D `SU(2)` Wilson Boltzmann weight `exp((β / 2) * ∑_p Tr(U_p))`. -/
def wilsonBoltzmannSU2_3D {Lx Ly Lz : ℕ} (β : ℝ) (U : Link3D Lx Ly Lz → SU2Q) : ℝ :=
  Real.exp ((β / 2) * wilsonActionSU2_3D U)

theorem wilsonBoltzmannSU2_3D_gauge_invariant {Lx Ly Lz : ℕ} (β : ℝ)
    (g : Site3D Lx Ly Lz → SU2Q) (U : Link3D Lx Ly Lz → SU2Q) :
    wilsonBoltzmannSU2_3D β (su2GaugeAct3D g U) = wilsonBoltzmannSU2_3D β U := by
  simp only [wilsonBoltzmannSU2_3D, wilsonActionSU2_3D_gauge_invariant]

/-! ### 3. Exact 3D Non-Abelian Lattice Bianchi Identity & Non-Surjectivity -/

/-- The 6 face holonomies of an elementary cube `c = (x, y, z)`, with the 3 opposite faces
parallel-transported back to the base corner `(x, y, z)` along the 3 base links `uX, uY, uZ`. -/
def cubeBotSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  plaqSU2_3D U (.xy (c.1, c.2.1, c.2.2.castSucc))
def cubeLeftSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  plaqSU2_3D U (.yz (c.1.castSucc, c.2.1, c.2.2))
def cubeBackSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  plaqSU2_3D U (.zx (c.1, c.2.1.castSucc, c.2.2))
def cubeTopSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  U (.z (c.1.castSucc, c.2.1.castSucc, c.2.2)) * plaqSU2_3D U (.xy (c.1, c.2.1, c.2.2.succ)) *
  (U (.z (c.1.castSucc, c.2.1.castSucc, c.2.2)))⁻¹
def cubeRightSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  U (.x (c.1, c.2.1.castSucc, c.2.2.castSucc)) * plaqSU2_3D U (.yz (c.1.succ, c.2.1, c.2.2)) *
  (U (.x (c.1, c.2.1.castSucc, c.2.2.castSucc)))⁻¹
def cubeFrontSU2 {Lx Ly Lz : ℕ} (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) : SU2Q :=
  U (.y (c.1.castSucc, c.2.1, c.2.2.castSucc)) * plaqSU2_3D U (.zx (c.1, c.2.1.succ, c.2.2)) *
  (U (.y (c.1.castSucc, c.2.1, c.2.2.castSucc)))⁻¹

/-- **Exact 3D Non-Abelian Lattice Bianchi Identity:** For every elementary cube `c` and every
`SU(2)` link configuration `U`, the ordered non-Abelian product of the 6 base-transported cube
face holonomies telescopes identically to `1 : SU2Q` (canceling all 12 cube links). -/
theorem cube_su2_nonabelian_bianchi_identity {Lx Ly Lz : ℕ}
    (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) :
    (cubeLeftSU2 U c)⁻¹ * cubeFrontSU2 U c * (cubeBotSU2 U c)⁻¹ *
    cubeRightSU2 U c * (cubeBackSU2 U c)⁻¹ * cubeTopSU2 U c = 1 := by
  rcases c with ⟨x, y, z⟩
  simp only [cubeLeftSU2, cubeFrontSU2, cubeBotSU2, cubeRightSU2, cubeBackSU2, cubeTopSU2, plaqSU2_3D]
  group

/-- The transported top-face holonomy of any cube is uniquely determined by the other 5 faces. -/
theorem cube_su2_top_determined_by_five_faces {Lx Ly Lz : ℕ}
    (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) :
    cubeTopSU2 U c =
      cubeBackSU2 U c * (cubeRightSU2 U c)⁻¹ * cubeBotSU2 U c *
      (cubeFrontSU2 U c)⁻¹ * cubeLeftSU2 U c := by
  have hB := cube_su2_nonabelian_bianchi_identity U c
  calc cubeTopSU2 U c
      = (cubeBackSU2 U c * (cubeRightSU2 U c)⁻¹ * cubeBotSU2 U c *
          (cubeFrontSU2 U c)⁻¹ * cubeLeftSU2 U c) *
        ((cubeLeftSU2 U c)⁻¹ * cubeFrontSU2 U c * (cubeBotSU2 U c)⁻¹ *
          cubeRightSU2 U c * (cubeBackSU2 U c)⁻¹ * cubeTopSU2 U c) := by group
    _ = cubeBackSU2 U c * (cubeRightSU2 U c)⁻¹ * cubeBotSU2 U c *
          (cubeFrontSU2 U c)⁻¹ * cubeLeftSU2 U c := by rw [hB, mul_one]

theorem cube_su2_top_trace_determined {Lx Ly Lz : ℕ}
    (U : Link3D Lx Ly Lz → SU2Q) (c : Cube3D Lx Ly Lz) :
    su2Trace (plaqSU2_3D U (.xy (c.1, c.2.1, c.2.2.succ))) =
      su2Trace (cubeBackSU2 U c * (cubeRightSU2 U c)⁻¹ * cubeBotSU2 U c *
        (cubeFrontSU2 U c)⁻¹ * cubeLeftSU2 U c) := by
  rw [← cube_su2_top_determined_by_five_faces, cubeTopSU2, su2Trace_conj]

/-- **3D Non-Abelian Non-Decoupling Obstruction (`plaqSU2Map3D_not_surjective`):** Whenever
`0 < Lx ∧ 0 < Ly ∧ 0 < Lz`, no link configuration can assign `-1 ∈ SU(2)` to the bottom face of
a cube while assigning `+1` to its other 5 faces. -/
theorem plaqSU2Map3D_not_surjective {Lx Ly Lz : ℕ} (hx : 0 < Lx) (hy : 0 < Ly) (hz : 0 < Lz) :
    ¬ Function.Surjective (plaqSU2_3D (Lx := Lx) (Ly := Ly) (Lz := Lz)) := by
  intro hSurj
  let x0 : Fin Lx := ⟨0, hx⟩; let y0 : Fin Ly := ⟨0, hy⟩; let z0 : Fin Lz := ⟨0, hz⟩
  let P : Plaq3D Lx Ly Lz → SU2Q := fun p => if p = .xy (x0, y0, z0.castSucc) then (-1 : SU2Q) else 1
  rcases hSurj P with ⟨U, hU⟩
  have hB := cube_su2_nonabelian_bianchi_identity U (x0, y0, z0)
  have hne : z0.succ ≠ z0.castSucc := fun h => by have hv := congrArg Fin.val h; simp at hv
  have hbot : cubeBotSU2 U (x0, y0, z0) = -1 := by
    simpa [cubeBotSU2, P] using congrFun hU (.xy (x0, y0, z0.castSucc))
  have htop : cubeTopSU2 U (x0, y0, z0) = 1 := by
    have h1 : plaqSU2_3D U (.xy (x0, y0, z0.succ)) = 1 := by simpa [P, hne] using congrFun hU (.xy (x0, y0, z0.succ))
    simp [cubeTopSU2, h1]
  have hleft : cubeLeftSU2 U (x0, y0, z0) = 1 := by
    simpa [cubeLeftSU2, P] using congrFun hU (.yz (x0.castSucc, y0, z0))
  have hright : cubeRightSU2 U (x0, y0, z0) = 1 := by
    have h1 : plaqSU2_3D U (.yz (x0.succ, y0, z0)) = 1 := by simpa [P] using congrFun hU (.yz (x0.succ, y0, z0))
    simp [cubeRightSU2, h1]
  have hback : cubeBackSU2 U (x0, y0, z0) = 1 := by
    simpa [cubeBackSU2, P] using congrFun hU (.zx (x0, y0.castSucc, z0))
  have hfront : cubeFrontSU2 U (x0, y0, z0) = 1 := by
    have h1 : plaqSU2_3D U (.zx (x0, y0.succ, z0)) = 1 := by simpa [P] using congrFun hU (.zx (x0, y0.succ, z0))
    simp [cubeFrontSU2, h1]
  rw [hleft, hfront, hbot, hright, hback, htop] at hB
  simp [su2_neg_one_inv] at hB; exact su2_neg_one_ne_one hB

/-! ### 4. Exact `1 × 1 × 1` Unit-Cube Maximal-Tree Gauge Fixing & Non-Abelian Coupling -/

/-- Canonical 7-edge maximal spanning tree of the 8 vertices of the `1 × 1 × 1` unit cube:
all 4 vertical `Z`-links (axial-`Z` gauge) plus 3 bottom-face links `(x00, y00, y10)`. -/
def unitCubeTreeLinks : Finset (Link3D 1 1 1) :=
  {.x (0, 0, 0), .y (0, 0, 0), .y (1, 0, 0), .z (0, 0, 0), .z (1, 0, 0), .z (0, 1, 0), .z (1, 1, 0)}

def IsUnitCubeTreeGauge (U : Link3D 1 1 1 → SU2Q) : Prop :=
  ∀ e ∈ unitCubeTreeLinks, U e = 1

theorem card_unitCubeTreeLinks : unitCubeTreeLinks.card = 7 := by decide

/-- Explicit tree-gauge fixing map on the 8 sites of the `1 × 1 × 1` cube, pinned by `g0` at `(0,0,0)`. -/
def unitCubeTreeGaugeOf (U : Link3D 1 1 1 → SU2Q) (g0 : SU2Q) : Site3D 1 1 1 → SU2Q
  | (0, 0, 0) => g0
  | (1, 0, 0) => g0 * U (.x (0, 0, 0))
  | (0, 1, 0) => g0 * U (.y (0, 0, 0))
  | (1, 1, 0) => g0 * U (.x (0, 0, 0)) * U (.y (1, 0, 0))
  | (0, 0, 1) => g0 * U (.z (0, 0, 0))
  | (1, 0, 1) => g0 * U (.x (0, 0, 0)) * U (.z (1, 0, 0))
  | (0, 1, 1) => g0 * U (.y (0, 0, 0)) * U (.z (0, 1, 0))
  | (1, 1, 1) => g0 * U (.x (0, 0, 0)) * U (.y (1, 0, 0)) * U (.z (1, 1, 0))

/-- **Maximal-Tree Gauge Fixing Existence & Uniqueness (up to global `g₀`)** on the `1 × 1 × 1` cube. -/
theorem unitCubeSU2_exists_tree_gauge (U : Link3D 1 1 1 → SU2Q) (g0 : SU2Q) :
    IsUnitCubeTreeGauge (su2GaugeAct3D (unitCubeTreeGaugeOf U g0) U) ∧
    ∀ g : Site3D 1 1 1 → SU2Q,
      IsUnitCubeTreeGauge (su2GaugeAct3D g U) → g = unitCubeTreeGaugeOf U (g (0, 0, 0)) := by
  constructor
  · intro e he
    simp only [unitCubeTreeLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [su2GaugeAct3D, linkSrc3D, linkDst3D, Fin.castSucc_zero, Fin.succ_zero_eq_one,
        unitCubeTreeGaugeOf] <;> group
  · intro g hg
    have hstep : ∀ e ∈ unitCubeTreeLinks, g (linkDst3D e) = g (linkSrc3D e) * U e := fun e he => by
      have h1 : g (linkSrc3D e) * U e * (g (linkDst3D e))⁻¹ = 1 := hg e he
      calc g (linkDst3D e)
          = (g (linkSrc3D e) * U e * (g (linkDst3D e))⁻¹)⁻¹ * (g (linkSrc3D e) * U e) := by group
        _ = g (linkSrc3D e) * U e := by rw [h1, inv_one, one_mul]
    have hx00 : g (1, 0, 0) = g (0, 0, 0) * U (.x (0, 0, 0)) := hstep (.x (0, 0, 0)) (by decide)
    have hy00 : g (0, 1, 0) = g (0, 0, 0) * U (.y (0, 0, 0)) := hstep (.y (0, 0, 0)) (by decide)
    have hy10 : g (1, 1, 0) = g (1, 0, 0) * U (.y (1, 0, 0)) := hstep (.y (1, 0, 0)) (by decide)
    have hz00 : g (0, 0, 1) = g (0, 0, 0) * U (.z (0, 0, 0)) := hstep (.z (0, 0, 0)) (by decide)
    have hz10 : g (1, 0, 1) = g (1, 0, 0) * U (.z (1, 0, 0)) := hstep (.z (1, 0, 0)) (by decide)
    have hz01 : g (0, 1, 1) = g (0, 1, 0) * U (.z (0, 1, 0)) := hstep (.z (0, 1, 0)) (by decide)
    have hz11 : g (1, 1, 1) = g (1, 1, 0) * U (.z (1, 1, 0)) := hstep (.z (1, 1, 0)) (by decide)
    funext v; rcases v with ⟨a, b, c⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [unitCubeTreeGaugeOf, hx00, hy00, hy10, hz00, hz10, hz01, hz11]

/-- Extract the 5 remaining free non-tree links `(x10, x01, y11, x11, y01)` of a `1 × 1 × 1` config. -/
def unitCubeFiveLinks (U : Link3D 1 1 1 → SU2Q) : Fin 5 → SU2Q
  | 0 => U (.x (0, 1, 0)) | 1 => U (.x (0, 0, 1)) | 2 => U (.y (1, 0, 1))
  | 3 => U (.x (0, 1, 1)) | 4 => U (.y (0, 0, 1))

/-- Reconstruct a tree-gauge `1 × 1 × 1` `SU(2)` link configuration from 5 free non-tree links. -/
def unitCubeFromFiveLinks (v : Fin 5 → SU2Q) : Link3D 1 1 1 → SU2Q
  | .x (0, 1, 0) => v 0 | .x (0, 0, 1) => v 1 | .y (1, 0, 1) => v 2
  | .x (0, 1, 1) => v 3 | .y (0, 0, 1) => v 4 | _ => 1

theorem unitCubeFromFiveLinks_isTreeGauge (v : Fin 5 → SU2Q) :
    IsUnitCubeTreeGauge (unitCubeFromFiveLinks v) := by
  intro e he; simp only [unitCubeTreeLinks, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem unitCubeFromFiveLinks_of_isTreeGauge {U : Link3D 1 1 1 → SU2Q}
    (hT : IsUnitCubeTreeGauge U) :
    unitCubeFromFiveLinks (unitCubeFiveLinks U) = U := by
  funext e
  rcases e with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> fin_cases x <;> fin_cases y <;> fin_cases z
  · exact (hT (.x (0, 0, 0)) (by decide)).symm
  · rfl
  · rfl
  · rfl
  · exact (hT (.y (0, 0, 0)) (by decide)).symm
  · rfl
  · exact (hT (.y (1, 0, 0)) (by decide)).symm
  · rfl
  · exact (hT (.z (0, 0, 0)) (by decide)).symm
  · exact (hT (.z (0, 1, 0)) (by decide)).symm
  · exact (hT (.z (1, 0, 0)) (by decide)).symm
  · exact (hT (.z (1, 1, 0)) (by decide)).symm

/-- **Exact 6-Plaquette Holonomy Formula in Maximal-Tree Gauge** on the `1 × 1 × 1` unit cube. -/
theorem unitCubeSU2_tree_gauge_plaquettes (v : Fin 5 → SU2Q) :
    plaqSU2_3D (unitCubeFromFiveLinks v) (.xy (0, 0, 0)) = (v 0)⁻¹ ∧
    plaqSU2_3D (unitCubeFromFiveLinks v) (.zx (0, 0, 0)) = v 1 ∧
    plaqSU2_3D (unitCubeFromFiveLinks v) (.yz (1, 0, 0)) = (v 2)⁻¹ ∧
    plaqSU2_3D (unitCubeFromFiveLinks v) (.zx (0, 1, 0)) = v 3 * (v 0)⁻¹ ∧
    plaqSU2_3D (unitCubeFromFiveLinks v) (.yz (0, 0, 0)) = (v 4)⁻¹ ∧
    plaqSU2_3D (unitCubeFromFiveLinks v) (.xy (0, 0, 1)) = v 1 * v 2 * (v 3)⁻¹ * (v 4)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [plaqSU2_3D, unitCubeFromFiveLinks]

/-- Explicit 5-link Wilson action on the `1 × 1 × 1` unit cube after maximal-tree gauge fixing. -/
def unitCubeFiveLinkAction (v : Fin 5 → SU2Q) : ℝ :=
  su2Trace (v 0) + su2Trace (v 1) + su2Trace (v 2) +
  su2Trace (v 3 * (v 0)⁻¹) + su2Trace (v 4) + su2Trace (v 1 * v 2 * (v 3)⁻¹ * (v 4)⁻¹)

private lemma sum_plaq3D_unitCube (f : Plaq3D 1 1 1 → ℝ) :
    (∑ p : Plaq3D 1 1 1, f p) =
      f (.xy (0, 0, 0)) + f (.xy (0, 0, 1)) + f (.yz (0, 0, 0)) +
      f (.yz (1, 0, 0)) + f (.zx (0, 0, 0)) + f (.zx (0, 1, 0)) := by
  have hUniv : (Finset.univ : Finset (Plaq3D 1 1 1)) =
      {.xy (0, 0, 0), .xy (0, 0, 1), .yz (0, 0, 0), .yz (1, 0, 0), .zx (0, 0, 0), .zx (0, 1, 0)} := by
    ext p; simp only [Finset.mem_univ, true_iff]
    rcases p with ⟨x, y, z⟩ | ⟨x, y, z⟩ | ⟨x, y, z⟩ <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  rw [hUniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

theorem unitCubeSU2_wilson_action_fromFiveLinks (v : Fin 5 → SU2Q) :
    wilsonActionSU2_3D (unitCubeFromFiveLinks v) = unitCubeFiveLinkAction v := by
  unfold wilsonActionSU2_3D unitCubeFiveLinkAction
  rw [sum_plaq3D_unitCube]
  rcases unitCubeSU2_tree_gauge_plaquettes v with ⟨h0, h1, h2, h3, h4, h5⟩
  rw [h0, h1, h2, h3, h4, h5, su2Trace_inv, su2Trace_inv, su2Trace_inv]; ring

/-- **Exact `1 × 1 × 1` Unit-Cube Maximal-Tree Gauge Reduction:** Every 12-link `SU(2)`
configuration `U` reduces gauge-invariantly to a 5-link tree-gauge configuration with identical
Wilson action `wilsonActionSU2_3D U = unitCubeFiveLinkAction (unitCubeFiveLinks U')`. -/
theorem unitCubeSU2_wilson_action_tree_gauge_eq (U : Link3D 1 1 1 → SU2Q) :
    let U' := su2GaugeAct3D (unitCubeTreeGaugeOf U 1) U
    IsUnitCubeTreeGauge U' ∧
    U' = unitCubeFromFiveLinks (unitCubeFiveLinks U') ∧
    wilsonActionSU2_3D U = unitCubeFiveLinkAction (unitCubeFiveLinks U') := by
  dsimp only
  set U' := su2GaugeAct3D (unitCubeTreeGaugeOf U 1) U
  have hT : IsUnitCubeTreeGauge U' := (unitCubeSU2_exists_tree_gauge U 1).1
  have hRec : unitCubeFromFiveLinks (unitCubeFiveLinks U') = U' :=
    unitCubeFromFiveLinks_of_isTreeGauge hT
  refine ⟨hT, hRec.symm, ?_⟩
  calc wilsonActionSU2_3D U = wilsonActionSU2_3D U' := (wilsonActionSU2_3D_gauge_invariant _ U).symm
    _ = wilsonActionSU2_3D (unitCubeFromFiveLinks (unitCubeFiveLinks U')) := by rw [hRec]
    _ = unitCubeFiveLinkAction (unitCubeFiveLinks U') := unitCubeSU2_wilson_action_fromFiveLinks _

/-- Tree-gauge configuration realizing ANY 5 prescribed independent face holonomies
`(p_bot, p_back, p_right, p_front, p_left) : Fin 5 → SU2Q`, forcing `P_top` via Bianchi. -/
def unitCubeFromFivePlaqs (p : Fin 5 → SU2Q) : Link3D 1 1 1 → SU2Q :=
  unitCubeFromFiveLinks ![(p 0)⁻¹, p 1, (p 2)⁻¹, p 3 * (p 0)⁻¹, (p 4)⁻¹]

/-- **Exact 5-Plaquette Realization & Non-Abelian 6th-Face Bianchi Coupling:** Any 5 independent
faces `(p 0..p 4)` are realized simultaneously, forcing the 6th (`top`) face to the exact
non-Abelian product `p 1 * (p 2)⁻¹ * p 0 * (p 3)⁻¹ * p 4`. -/
theorem unitCubeSU2_maximal_tree_gauge_reduction (p : Fin 5 → SU2Q) :
    IsUnitCubeTreeGauge (unitCubeFromFivePlaqs p) ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.xy (0, 0, 0)) = p 0 ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.zx (0, 0, 0)) = p 1 ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.yz (1, 0, 0)) = p 2 ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.zx (0, 1, 0)) = p 3 ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.yz (0, 0, 0)) = p 4 ∧
    plaqSU2_3D (unitCubeFromFivePlaqs p) (.xy (0, 0, 1)) =
      p 1 * (p 2)⁻¹ * p 0 * (p 3)⁻¹ * p 4 ∧
    wilsonActionSU2_3D (unitCubeFromFivePlaqs p) =
      su2Trace (p 0) + su2Trace (p 1) + su2Trace (p 2) + su2Trace (p 3) + su2Trace (p 4) +
      su2Trace (p 1 * (p 2)⁻¹ * p 0 * (p 3)⁻¹ * p 4) := by
  unfold unitCubeFromFivePlaqs
  rcases unitCubeSU2_tree_gauge_plaquettes ![(p 0)⁻¹, p 1, (p 2)⁻¹, p 3 * (p 0)⁻¹, (p 4)⁻¹] with
    ⟨h0, h1, h2, h3, h4, h5⟩
  have hfront : p 3 * (p 0)⁻¹ * ((p 0)⁻¹)⁻¹ = p 3 := by group
  have htop : p 1 * (p 2)⁻¹ * (p 3 * (p 0)⁻¹)⁻¹ * ((p 4)⁻¹)⁻¹ =
      p 1 * (p 2)⁻¹ * p 0 * (p 3)⁻¹ * p 4 := by group
  refine ⟨unitCubeFromFiveLinks_isTreeGauge _, by simpa using h0, by simpa using h1,
    by simpa using h2, by rw [h3]; simp only [Matrix.cons_val_zero, Matrix.cons_val, hfront],
    by simpa using h4, by rw [h5]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, htop], ?_⟩
  rw [unitCubeSU2_wilson_action_fromFiveLinks]
  simp only [unitCubeFiveLinkAction, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    su2Trace_inv, hfront, htop]

private lemma su2I_inv : su2I⁻¹ = -su2I := by
  apply SU2Q.ext; apply Quaternion.ext <;> simp [su2I]

private lemma su2J_inv : su2J⁻¹ = -su2J := by
  apply SU2Q.ext; apply Quaternion.ext <;> simp [su2J]

private lemma su2I_comm_top : su2I * su2I⁻¹ * su2I⁻¹ * (su2I⁻¹)⁻¹ * 1 = 1 := by group

private lemma su2IJ_noncomm_top : su2I * su2J⁻¹ * su2I⁻¹ * (su2J⁻¹)⁻¹ * 1 = -1 := by
  rw [inv_inv, mul_one, su2I_inv, su2J_inv]
  apply SU2Q.ext; apply Quaternion.ext <;>
    simp [su2I, su2J, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

/-- **Genuine Non-Abelian 3D Bianchi Contrast Witness:** Commuting (`U(1) ⊂ SU(2)`) vs.
non-commuting (`su2I, su2J ∈ SU(2)`) 5-plaquette tuples have **identical traces `(0, 0, 0, 0, 2)`**
on all 5 independent cube faces, yet produce opposite 6th-face holonomies (`+1` vs. `-1`),
opposite 6th-face traces (`+2` vs. `-2`), and distinct total 3D Wilson actions (`4` vs. `0`). -/
theorem unitCubeSU2_nonabelian_wilson_action_order_matters :
    let pComm : Fin 5 → SU2Q := ![su2I⁻¹, su2I, su2I, su2I⁻¹, 1]
    let pNonComm : Fin 5 → SU2Q := ![su2I⁻¹, su2I, su2J, su2J⁻¹, 1]
    let UComm := unitCubeFromFivePlaqs pComm
    let UNonComm := unitCubeFromFivePlaqs pNonComm
    (∀ i : Fin 5, su2Trace (pComm i) = su2Trace (pNonComm i)) ∧
    plaqSU2_3D UComm (.xy (0, 0, 1)) = 1 ∧
    plaqSU2_3D UNonComm (.xy (0, 0, 1)) = -1 ∧
    su2Trace (plaqSU2_3D UComm (.xy (0, 0, 1))) = 2 ∧
    su2Trace (plaqSU2_3D UNonComm (.xy (0, 0, 1))) = -2 ∧
    wilsonActionSU2_3D UComm = 4 ∧
    wilsonActionSU2_3D UNonComm = 0 ∧
    wilsonActionSU2_3D UComm ≠ wilsonActionSU2_3D UNonComm := by
  dsimp only
  have htrI : su2Trace su2I = 0 := by simp [su2Trace, su2I]
  have htrJ : su2Trace su2J = 0 := by simp [su2Trace, su2J]
  have hC := unitCubeSU2_maximal_tree_gauge_reduction ![su2I⁻¹, su2I, su2I, su2I⁻¹, 1]
  have hN := unitCubeSU2_maximal_tree_gauge_reduction ![su2I⁻¹, su2I, su2J, su2J⁻¹, 1]
  have hTopC : plaqSU2_3D (unitCubeFromFivePlaqs ![su2I⁻¹, su2I, su2I, su2I⁻¹, 1]) (.xy (0, 0, 1)) = 1 := by
    rw [hC.2.2.2.2.2.2.1]; exact su2I_comm_top
  have hTopN : plaqSU2_3D (unitCubeFromFivePlaqs ![su2I⁻¹, su2I, su2J, su2J⁻¹, 1]) (.xy (0, 0, 1)) = -1 := by
    rw [hN.2.2.2.2.2.2.1]; exact su2IJ_noncomm_top
  have hActC : wilsonActionSU2_3D (unitCubeFromFivePlaqs ![su2I⁻¹, su2I, su2I, su2I⁻¹, 1]) = 4 := by
    have h := hC.2.2.2.2.2.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, su2I_comm_top,
      su2Trace_inv, htrI, su2Trace_one] at h; linarith
  have hActN : wilsonActionSU2_3D (unitCubeFromFivePlaqs ![su2I⁻¹, su2I, su2J, su2J⁻¹, 1]) = 0 := by
    have h := hN.2.2.2.2.2.2.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, su2IJ_noncomm_top,
      su2Trace_inv, htrI, htrJ, su2Trace_one, su2Trace_neg_one] at h; linarith
  refine ⟨fun i => by fin_cases i <;> simp [su2Trace_inv, htrI, htrJ],
    hTopC, hTopN, by rw [hTopC, su2Trace_one], by rw [hTopN, su2Trace_neg_one],
    hActC, hActN, by rw [hActC, hActN]; norm_num⟩

end
end EverythingIsALie.LatticeGauge
