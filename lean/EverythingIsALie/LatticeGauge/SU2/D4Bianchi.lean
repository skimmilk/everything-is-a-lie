/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D3Plaquette

/-!
# 4D Euclidean Non-Abelian `SU(2)` Wilson Lattice Gauge Theory: Gauge Covariance, Cube Bianchi Identities & Unit-Hypercube Maximal-Tree Reduction

Advances from decoupled 2D (`CompactSU2LatticeMeasure`) and 3D
(`LatticeSU2D3Plaquette`) to **4D finite-volume Euclidean non-Abelian `SU(2)` Wilson lattice
gauge geometry** on arbitrary open-boundary hypercubic lattices `L 0 × L 1 × L 2 × L 3`.

## Scope

This module formalizes **4D finite-volume Euclidean non-Abelian `SU(2)` Wilson lattice gauge
geometry, exact local gauge invariance, all four 3-cube non-Abelian Bianchi identities, and exact
`1 × 1 × 1 × 1` unit-hypercube maximal-tree gauge fixing**:
1. Unified 4D lattice geometry over `μ : Fin 4` (`Site4D`, `SU2Link4D`, `Plane4D`, `Plaq4D`,
   `CubeDir4D`, `Cube4D`) with exact `1 × 1 × 1 × 1` counts (`16` sites, `32` links, `24`
   plaquettes, `8` boundary cubes, `15` tree links, `17` non-tree links, Euler
   `16 - 32 + 24 - 8 + 1 = 1`, `24 - 17 = 7` Bianchi constraints).
2. Unified 4D `SU(2)` plaquette holonomy, local gauge covariance (`plaqSU2_4D_gauge_covariant`),
   and Wilson action / Boltzmann invariance across all `C(4,2) = 6` oriented 2-planes.
3. Unified 4D non-Abelian 3-cube Bianchi identity across all `C(4,3) = 4` cube orientations
   (`XYZ`, `XYT`, `XZT`, `YZT`), per-orientation obstruction (`plaqSU2_4D_cube_obstructed`), and
   `plaqSU2Map4D_not_surjective`.
4. Exact `1 × 1 × 1 × 1` unit-hypercube maximal-tree gauge fixing (`hypercubeTreeGaugeOf`,
   `unitHypercube4D_exists_tree_gauge`, `unitHypercube4D_wilson_action_tree_gauge_eq`) reducing
   the `32`-link Wilson action to `17` coupled `SU(2)` variables, plus a 4D non-Abelian contrast
   witness (`unitHypercube4D_nonabelian_contrast`).

**Scope boundary:** This is not a proof of the 4D continuum limit or Yang–Mills mass gap;
continuum reconstruction, infinite-volume 4D Haar integration, and mass-gap bounds remain open.
-/

namespace EverythingIsALie.LatticeGauge

open scoped BigOperators
noncomputable section

/-! ### 1. 4D Finite Open-Boundary Hypercubic Lattice (`μ : Fin 4`) -/

abbrev Site4D (L : Fin 4 → ℕ) := ∀ μ : Fin 4, Fin (L μ + 1)
abbrev Plane4D := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev CubeDir4D := {t : Fin 4 × Fin 4 × Fin 4 // t.1 < t.2.1 ∧ t.2.1 < t.2.2}
abbrev SU2Link4D (L : Fin 4 → ℕ) := Σ μ : Fin 4, {v : Site4D L // (v μ).1 < L μ}
abbrev Plaq4D (L : Fin 4 → ℕ) :=
  Σ pl : Plane4D, {v : Site4D L // (v pl.1.1).1 < L pl.1.1 ∧ (v pl.1.2).1 < L pl.1.2}
abbrev Cube4D (L : Fin 4 → ℕ) :=
  Σ cd : CubeDir4D,
    {v : Site4D L //
      (v cd.1.1).1 < L cd.1.1 ∧ (v cd.1.2.1).1 < L cd.1.2.1 ∧ (v cd.1.2.2).1 < L cd.1.2.2}

/-- Advance coordinate `μ` of a 4D lattice site `v` by `+1`. -/
def step4D {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : Site4D L :=
  Function.update v μ ⟨(v μ).1 + 1, Nat.succ_lt_succ h⟩

theorem step4D_apply_self {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) :
    step4D v μ h μ = ⟨(v μ).1 + 1, Nat.succ_lt_succ h⟩ := Function.update_self μ _ v
theorem step4D_apply_ne {L : Fin 4 → ℕ} (v : Site4D L) {μ ν : Fin 4} (h : (v μ).1 < L μ)
    (hne : ν ≠ μ) : step4D v μ h ν = v ν := Function.update_of_ne hne _ v

/-- Stepping in two distinct coordinate directions `μ ≠ ν` commutes on `Site4D L`. -/
theorem step4D_comm {L : Fin 4 → ℕ} (v : Site4D L) {μ ν : Fin 4} (hne : μ ≠ ν)
    (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) :
    step4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ hne.symm]; exact hν) =
    step4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν hne]; exact hμ) := by
  funext σ; apply Fin.ext
  by_cases hσν : σ = ν
  · subst hσν; simp [step4D_apply_self, step4D_apply_ne _ _ hne.symm]
  · by_cases hσμ : σ = μ
    · subst hσμ; simp [step4D_apply_self, step4D_apply_ne _ _ hne]
    · simp [step4D_apply_ne _ _ hσν, step4D_apply_ne _ _ hσμ]

def mkLink4D {L : Fin 4 → ℕ} (v : Site4D L) (μ : Fin 4) (h : (v μ).1 < L μ) : SU2Link4D L := ⟨μ, ⟨v, h⟩⟩
theorem mkLink4D_congr {L : Fin 4 → ℕ} {v w : Site4D L} (hv : v = w)
    (μ : Fin 4) (h₁ : (v μ).1 < L μ) (h₂ : (w μ).1 < L μ) :
    mkLink4D v μ h₁ = mkLink4D w μ h₂ := by subst hv; rfl

def linkSrc4D {L : Fin 4 → ℕ} (e : SU2Link4D L) : Site4D L := e.2.1
def linkDst4D {L : Fin 4 → ℕ} (e : SU2Link4D L) : Site4D L := step4D e.2.1 e.1 e.2.2
def plaqBase4D {L : Fin 4 → ℕ} (p : Plaq4D L) : Site4D L := p.2.1

/-! ### 2. Unified 4D `SU(2)` Plaquette Holonomy, Gauge Covariance & Wilson Invariance -/

/-- Local 4D non-Abelian `SU(2)` gauge action `U(v, μ) ↦ g(v) * U(v, μ) * g(v + e_μ)⁻¹`. -/
def su2GaugeAct4D {L : Fin 4 → ℕ} (g : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) : SU2Link4D L → SU2Q :=
  fun e => g (linkSrc4D e) * U e * (g (linkDst4D e))⁻¹

theorem su2GaugeAct4D_one {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) :
    su2GaugeAct4D (fun _ => 1) U = U := by funext e; simp [su2GaugeAct4D]
theorem su2GaugeAct4D_mul {L : Fin 4 → ℕ} (g₁ g₂ : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) :
    su2GaugeAct4D (fun v => g₁ v * g₂ v) U = su2GaugeAct4D g₁ (su2GaugeAct4D g₂ U) := by
  funext e; simp only [su2GaugeAct4D]; group

/-- Unified oriented 4D non-Abelian `SU(2)` plaquette holonomy in plane `μ < ν` at base `v`:
`U(v, μ) * U(v + e_μ, ν) * U(v + e_ν, μ)⁻¹ * U(v, ν)⁻¹`. -/
def plaqSU2_4D {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (p : Plaq4D L) : SU2Q :=
  let μ := p.1.1.1; let ν := p.1.1.2; let hμν : μ < ν := p.1.2
  let v := p.2.1; let hμ : (v μ).1 < L μ := p.2.2.1; let hν : (v ν).1 < L ν := p.2.2.2
  U (mkLink4D v μ hμ) *
  U (mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)) *
  (U (mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ)))⁻¹ *
  (U (mkLink4D v ν hν))⁻¹

/-- **Exact 4D Non-Abelian Local Gauge Covariance** uniformly across all `C(4,2) = 6` planes. -/
theorem plaqSU2_4D_gauge_covariant {L : Fin 4 → ℕ}
    (g : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) (p : Plaq4D L) :
    plaqSU2_4D (su2GaugeAct4D g U) p =
      g (plaqBase4D p) * plaqSU2_4D U p * (g (plaqBase4D p))⁻¹ := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  simp only [plaqSU2_4D, plaqBase4D, su2GaugeAct4D, linkSrc4D, linkDst4D, mkLink4D]
  rw [step4D_comm v (ne_of_lt hμν) hμ hν]; group

theorem su2Trace_plaqSU2_4D_gauge_invariant {L : Fin 4 → ℕ}
    (g : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) (p : Plaq4D L) :
    su2Trace (plaqSU2_4D (su2GaugeAct4D g U) p) = su2Trace (plaqSU2_4D U p) := by
  rw [plaqSU2_4D_gauge_covariant, su2Trace_conj]

/-- 4D Euclidean `SU(2)` Wilson plaquette action `S_W(U) = ∑_p Tr(U_p)`. -/
def wilsonActionSU2_4D {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) : ℝ := ∑ p : Plaq4D L, su2Trace (plaqSU2_4D U p)

/-- **Exact 4D Local Gauge Invariance** of the 4D `SU(2)` Wilson plaquette action. -/
theorem wilsonActionSU2_4D_gauge_invariant {L : Fin 4 → ℕ} (g : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) :
    wilsonActionSU2_4D (su2GaugeAct4D g U) = wilsonActionSU2_4D U :=
  Finset.sum_congr rfl fun p _ => su2Trace_plaqSU2_4D_gauge_invariant g U p

/-- 4D Euclidean `SU(2)` Wilson Boltzmann weight `∏_p exp((β / 2) * Tr(U_p))`. -/
def wilsonBoltzmannSU2_4D {L : Fin 4 → ℕ} (β : ℝ) (U : SU2Link4D L → SU2Q) : ℝ :=
  ∏ p : Plaq4D L, Real.exp ((β / 2) * su2Trace (plaqSU2_4D U p))
theorem wilsonBoltzmannSU2_4D_eq_exp_action {L : Fin 4 → ℕ} (β : ℝ) (U : SU2Link4D L → SU2Q) :
    wilsonBoltzmannSU2_4D β U = Real.exp ((β / 2) * wilsonActionSU2_4D U) := by
  unfold wilsonBoltzmannSU2_4D wilsonActionSU2_4D; rw [← Real.exp_sum, Finset.mul_sum]

/-- **Exact 4D Local Gauge Invariance** of the 4D `SU(2)` Wilson Boltzmann weight. -/
theorem wilsonBoltzmannSU2_4D_gauge_invariant {L : Fin 4 → ℕ} (β : ℝ) (g : Site4D L → SU2Q) (U : SU2Link4D L → SU2Q) :
    wilsonBoltzmannSU2_4D β (su2GaugeAct4D g U) = wilsonBoltzmannSU2_4D β U := by
  rw [wilsonBoltzmannSU2_4D_eq_exp_action, wilsonBoltzmannSU2_4D_eq_exp_action, wilsonActionSU2_4D_gauge_invariant]

/-! ### 3. Unified 4D Non-Abelian 3-Cube Bianchi Identity Across All 4 Cube Orientations -/

def cube4DBotPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.1, c.1.1.2.1), c.1.2.1⟩, ⟨c.2.1, c.2.2.1, c.2.2.2.1⟩⟩
def cube4DLeftPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.2.1, c.1.1.2.2), c.1.2.2⟩, ⟨c.2.1, c.2.2.2.1, c.2.2.2.2⟩⟩
def cube4DBackPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.1, c.1.1.2.2), lt_trans c.1.2.1 c.1.2.2⟩, ⟨c.2.1, c.2.2.1, c.2.2.2.2⟩⟩
def cube4DTopPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.1, c.1.1.2.1), c.1.2.1⟩, ⟨step4D c.2.1 c.1.1.2.2 c.2.2.2.2,
    by rw [step4D_apply_ne _ _ (ne_of_lt (lt_trans c.1.2.1 c.1.2.2))]; exact c.2.2.1,
    by rw [step4D_apply_ne _ _ (ne_of_lt c.1.2.2)]; exact c.2.2.2.1⟩⟩
def cube4DRightPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.2.1, c.1.1.2.2), c.1.2.2⟩, ⟨step4D c.2.1 c.1.1.1 c.2.2.1,
    by rw [step4D_apply_ne _ _ (ne_of_gt c.1.2.1)]; exact c.2.2.2.1,
    by rw [step4D_apply_ne _ _ (ne_of_gt (lt_trans c.1.2.1 c.1.2.2))]; exact c.2.2.2.2⟩⟩
def cube4DFrontPlaq {L : Fin 4 → ℕ} (c : Cube4D L) : Plaq4D L :=
  ⟨⟨(c.1.1.1, c.1.1.2.2), lt_trans c.1.2.1 c.1.2.2⟩, ⟨step4D c.2.1 c.1.1.2.1 c.2.2.2.1,
    by rw [step4D_apply_ne _ _ (ne_of_lt c.1.2.1)]; exact c.2.2.1,
    by rw [step4D_apply_ne _ _ (ne_of_gt c.1.2.2)]; exact c.2.2.2.2⟩⟩

def cube4DBot {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q := plaqSU2_4D U (cube4DBotPlaq c)
def cube4DLeft {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q := plaqSU2_4D U (cube4DLeftPlaq c)
def cube4DBack {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q := plaqSU2_4D U (cube4DBackPlaq c)
def cube4DTop {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q :=
  U (mkLink4D c.2.1 c.1.1.2.2 c.2.2.2.2) * plaqSU2_4D U (cube4DTopPlaq c) * (U (mkLink4D c.2.1 c.1.1.2.2 c.2.2.2.2))⁻¹
def cube4DRight {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q :=
  U (mkLink4D c.2.1 c.1.1.1 c.2.2.1) * plaqSU2_4D U (cube4DRightPlaq c) * (U (mkLink4D c.2.1 c.1.1.1 c.2.2.1))⁻¹
def cube4DFront {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) : SU2Q :=
  U (mkLink4D c.2.1 c.1.1.2.1 c.2.2.2.1) * plaqSU2_4D U (cube4DFrontPlaq c) * (U (mkLink4D c.2.1 c.1.1.2.1 c.2.2.2.1))⁻¹

private lemma bianchi_group_cancel (x00 x01 x10 x11 y00 y01 y10 y11 z00 z01 z10 z11 : SU2Q) :
    (y00 * z01 * y01⁻¹ * z00⁻¹)⁻¹ * (y00 * (x10 * z11 * x11⁻¹ * z01⁻¹) * y00⁻¹)⁻¹ *
    (x00 * y10 * x10⁻¹ * y00⁻¹)⁻¹ * (x00 * (y10 * z11 * y11⁻¹ * z10⁻¹) * x00⁻¹) *
    (x00 * z10 * x01⁻¹ * z00⁻¹) * (z00 * (x01 * y11 * x11⁻¹ * y01⁻¹) * z00⁻¹) = 1 := by group

/-- **Unified 4D Non-Abelian 3-Cube Bianchi Identity** across ALL `C(4,3) = 4` cube orientations
(`XYZ`, `XYT`, `XZT`, `YZT`): `(P_left)⁻¹ * (P_front)⁻¹ * (P_bot)⁻¹ * P_right * P_back * P_top = 1`. -/
theorem cube4D_su2_nonabelian_bianchi_identity {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) :
    (cube4DLeft U c)⁻¹ * (cube4DFront U c)⁻¹ * (cube4DBot U c)⁻¹ *
    cube4DRight U c * cube4DBack U c * cube4DTop U c = 1 := by
  rcases c with ⟨⟨⟨μ, ν, ρ⟩, hμν, hνρ⟩, ⟨v, hμ, hν, hρ⟩⟩
  have hμρ : μ < ρ := lt_trans hμν hνρ
  dsimp only [cube4DLeft, cube4DFront, cube4DBot, cube4DRight, cube4DBack, cube4DTop,
    cube4DLeftPlaq, cube4DFrontPlaq, cube4DBotPlaq, cube4DRightPlaq, cube4DBackPlaq, cube4DTopPlaq, plaqSU2_4D]
  have hz11 : ∀ hp1 hp2 hp3 hp4, mkLink4D (step4D (step4D v ν hν) μ hp1) ρ hp2 =
      mkLink4D (step4D (step4D v μ hμ) ν hp3) ρ hp4 := fun _ _ _ _ => mkLink4D_congr (step4D_comm v (ne_of_gt hμν) hν hμ) ρ _ _
  have hx11 : ∀ hp1 hp2 hp3 hp4, mkLink4D (step4D (step4D v ρ hρ) ν hp1) μ hp2 =
      mkLink4D (step4D (step4D v ν hν) ρ hp3) μ hp4 := fun _ _ _ _ => mkLink4D_congr (step4D_comm v (ne_of_gt hνρ) hρ hν) μ _ _
  have hy11 : ∀ hp1 hp2 hp3 hp4, mkLink4D (step4D (step4D v ρ hρ) μ hp1) ν hp2 =
      mkLink4D (step4D (step4D v μ hμ) ρ hp3) ν hp4 := fun _ _ _ _ => mkLink4D_congr (step4D_comm v (ne_of_gt hμρ) hρ hμ) ν _ _
  rw [hz11 _ _ (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)
        (by rw [step4D_apply_ne _ _ (ne_of_gt hνρ), step4D_apply_ne _ _ (ne_of_gt hμρ)]; exact hρ),
      hx11 _ _ (by rw [step4D_apply_ne v hν (ne_of_gt hνρ)]; exact hρ)
        (by rw [step4D_apply_ne _ _ (ne_of_lt hμρ), step4D_apply_ne _ _ (ne_of_lt hμν)]; exact hμ),
      hy11 _ _ (by rw [step4D_apply_ne v hμ (ne_of_gt hμρ)]; exact hρ)
        (by rw [step4D_apply_ne _ _ (ne_of_lt hνρ), step4D_apply_ne _ _ (ne_of_gt hμν)]; exact hν)]
  exact bianchi_group_cancel _ _ _ _ _ _ _ _ _ _ _ _

/-- In every 4D elementary 3-cube, the transported top face is uniquely determined by the other 5. -/
theorem cube4D_su2_top_determined_by_five_faces {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) :
    cube4DTop U c =
      (cube4DBack U c)⁻¹ * (cube4DRight U c)⁻¹ * cube4DBot U c * cube4DFront U c * cube4DLeft U c := by
  have hB := cube4D_su2_nonabelian_bianchi_identity U c
  calc cube4DTop U c
      = ((cube4DBack U c)⁻¹ * (cube4DRight U c)⁻¹ * cube4DBot U c * cube4DFront U c * cube4DLeft U c) *
        ((cube4DLeft U c)⁻¹ * (cube4DFront U c)⁻¹ * (cube4DBot U c)⁻¹ * cube4DRight U c * cube4DBack U c * cube4DTop U c) := by group
    _ = _ := by rw [hB, mul_one]

theorem cube4D_su2_top_trace_determined {L : Fin 4 → ℕ} (U : SU2Link4D L → SU2Q) (c : Cube4D L) :
    su2Trace (plaqSU2_4D U (cube4DTopPlaq c)) =
      su2Trace ((cube4DBack U c)⁻¹ * (cube4DRight U c)⁻¹ * cube4DBot U c * cube4DFront U c * cube4DLeft U c) := by
  rw [← cube4D_su2_top_determined_by_five_faces, cube4DTop, su2Trace_conj]

/-- **Per-Orientation 4D Non-Decoupling Obstruction:** For EVERY 3-cube orientation (`XYZ`, `XYT`,
`XZT`, `YZT`), assigning `-1` to the bottom face and `+1` to all other plaquettes is impossible. -/
theorem plaqSU2_4D_cube_obstructed {L : Fin 4 → ℕ} (c : Cube4D L) :
    ¬ ∃ U : SU2Link4D L → SU2Q, plaqSU2_4D U = fun p => if p = cube4DBotPlaq c then (-1 : SU2Q) else 1 := by
  rintro ⟨U, hU⟩
  have hB := cube4D_su2_nonabelian_bianchi_identity U c
  have hTopNe : cube4DTopPlaq c ≠ cube4DBotPlaq c := fun heq => by
    have hv : (cube4DTopPlaq c).2.1 = (cube4DBotPlaq c).2.1 := by
      simpa [cube4DTopPlaq, cube4DBotPlaq] using congrArg (fun p : Plaq4D L => p.2.1) heq
    have hρ := congrArg (fun s : Site4D L => (s c.1.1.2.2).1) hv
    simp [cube4DTopPlaq, cube4DBotPlaq, step4D_apply_self] at hρ
  have hLNe : cube4DLeftPlaq c ≠ cube4DBotPlaq c := fun h => ne_of_gt c.1.2.1 (congrArg (fun p : Plaq4D L => p.1.1.1) h)
  have hRNe : cube4DRightPlaq c ≠ cube4DBotPlaq c := fun h => ne_of_gt c.1.2.1 (congrArg (fun p : Plaq4D L => p.1.1.1) h)
  have hBNe : cube4DBackPlaq c ≠ cube4DBotPlaq c := fun h => ne_of_gt c.1.2.2 (congrArg (fun p : Plaq4D L => p.1.1.2) h)
  have hFNe : cube4DFrontPlaq c ≠ cube4DBotPlaq c := fun h => ne_of_gt c.1.2.2 (congrArg (fun p : Plaq4D L => p.1.1.2) h)
  have hfaces : cube4DBot U c = -1 ∧ cube4DTop U c = 1 ∧ cube4DLeft U c = 1 ∧
      cube4DRight U c = 1 ∧ cube4DBack U c = 1 ∧ cube4DFront U c = 1 :=
    ⟨by simpa [cube4DBot] using congrFun hU (cube4DBotPlaq c),
     by simp [cube4DTop, congrFun hU (cube4DTopPlaq c), hTopNe],
     by simpa [cube4DLeft, hLNe] using congrFun hU (cube4DLeftPlaq c),
     by simp [cube4DRight, congrFun hU (cube4DRightPlaq c), hRNe],
     by simpa [cube4DBack, hBNe] using congrFun hU (cube4DBackPlaq c),
     by simp [cube4DFront, congrFun hU (cube4DFrontPlaq c), hFNe]⟩
  rw [hfaces.2.2.1, hfaces.2.2.2.2.2, hfaces.1, hfaces.2.2.2.1, hfaces.2.2.2.2.1, hfaces.2.1] at hB
  simp [su2_neg_one_inv] at hB; exact su2_neg_one_ne_one hB

/-- **4D Non-Abelian Non-Decoupling Theorem (`plaqSU2Map4D_not_surjective`):** On every non-degenerate
4D lattice (`∀ μ, 0 < L μ`), the 4D `SU(2)` plaquette map is not surjective onto `Plaq4D L → SU2Q`. -/
theorem plaqSU2Map4D_not_surjective {L : Fin 4 → ℕ} (hL : ∀ μ : Fin 4, 0 < L μ) :
    ¬ Function.Surjective (plaqSU2_4D (L := L)) := by
  intro hSurj
  let c0 : Cube4D L := ⟨⟨(0, 1, 2), by decide⟩, ⟨fun _ => 0, hL 0, hL 1, hL 2⟩⟩
  exact plaqSU2_4D_cube_obstructed c0 (hSurj fun p => if p = cube4DBotPlaq c0 then (-1 : SU2Q) else 1)

/-! ### 4. Exact 4D `1 × 1 × 1 × 1` Unit-Hypercube Maximal-Tree Gauge Fixing -/

abbrev unitL4 : Fin 4 → ℕ := fun _ => 1
theorem unitL4_eq_vec : unitL4 = ![1, 1, 1, 1] := by funext μ; fin_cases μ <;> rfl

/-- Canonical lexicographic maximal spanning tree of the `1 × 1 × 1 × 1` unit hypercube:
link `(μ, v)` is in the tree iff `∀ σ < μ, v σ = 0` (`8 + 4 + 2 + 1 = 15` tree links). -/
def isHypercubeTreeLink (e : SU2Link4D unitL4) : Bool := decide (∀ σ : Fin 4, σ < e.1 → e.2.1 σ = 0)
def hypercubeTreeLinks : Finset (SU2Link4D unitL4) := Finset.univ.filter fun e => isHypercubeTreeLink e = true
def hypercubeNonTreeLinks : Finset (SU2Link4D unitL4) := Finset.univ.filter fun e => isHypercubeTreeLink e = false
abbrev NonTreeLink4D := {e : SU2Link4D unitL4 // isHypercubeTreeLink e = false}
def IsHypercubeTreeGauge (U : SU2Link4D unitL4 → SU2Q) : Prop := ∀ e ∈ hypercubeTreeLinks, U e = 1

/-- **Exact `1 × 1 × 1 × 1` 4D Unit-Hypercube Combinatorics, Euler Characteristic & Bianchi Count:**
`16` sites, `32` links, `24` plaquettes, `8` boundary 3-cubes, `15` tree links, `17` non-tree
`SU(2)` links, Euler `16 - 32 + 24 - 8 + 1 = 1`, and `24 - 17 = 7` Bianchi constraints. -/
theorem unitHypercube4D_counts :
    Fintype.card Plane4D = 6 ∧ Fintype.card CubeDir4D = 4 ∧
    Fintype.card (Site4D unitL4) = 16 ∧ Fintype.card (SU2Link4D unitL4) = 32 ∧
    Fintype.card (Plaq4D unitL4) = 24 ∧ Fintype.card (Cube4D unitL4) = 8 ∧
    hypercubeTreeLinks.card = 15 ∧ hypercubeNonTreeLinks.card = 17 ∧
    Fintype.card NonTreeLink4D = 17 ∧
    ((Fintype.card (Site4D unitL4) : ℤ) - Fintype.card (SU2Link4D unitL4) +
      Fintype.card (Plaq4D unitL4) - Fintype.card (Cube4D unitL4) + 1 = 1) ∧
    (Fintype.card (Plaq4D unitL4) - Fintype.card NonTreeLink4D = 7) := by
  have hS : Fintype.card (Site4D unitL4) = 16 := by decide
  have hL : Fintype.card (SU2Link4D unitL4) = 32 := by decide
  have hP : Fintype.card (Plaq4D unitL4) = 24 := by decide
  have hC : Fintype.card (Cube4D unitL4) = 8 := by decide
  have hNT : hypercubeNonTreeLinks.card = 17 := by decide
  have hSub : Fintype.card NonTreeLink4D = 17 := by rw [Fintype.card_subtype]; exact hNT
  refine ⟨by decide, by decide, hS, hL, hP, hC, by decide, hNT, hSub, ?_, ?_⟩ <;> omega

def zeroLe (v : Site4D unitL4) (μ : Fin 4) : Site4D unitL4 := fun σ => if σ ≤ μ then 0 else v σ
def treeLinkAt (v : Site4D unitL4) (μ : Fin 4) : SU2Link4D unitL4 := ⟨μ, ⟨zeroLe v μ, by simp [zeroLe]⟩⟩
def treeStepFactor (U : SU2Link4D unitL4 → SU2Q) (v : Site4D unitL4) (μ : Fin 4) : SU2Q :=
  if v μ = 1 then U (treeLinkAt v μ) else 1

/-- **Closed-Form 4-Factor Maximal-Tree Gauge Transformation** on the `1 × 1 × 1 × 1` hypercube:
`g(x,y,z,t) = g₀ * U_3(0,0,0,0)^t * U_2(0,0,0,t)^z * U_1(0,0,z,t)^y * U_0(0,y,z,t)^x`. -/
def hypercubeTreeGaugeOf (U : SU2Link4D unitL4 → SU2Q) (g0 : SU2Q) (v : Site4D unitL4) : SU2Q :=
  g0 * treeStepFactor U v 3 * treeStepFactor U v 2 * treeStepFactor U v 1 * treeStepFactor U v 0

private lemma treeLinkAt_mem (v : Site4D unitL4) (μ : Fin 4) : treeLinkAt v μ ∈ hypercubeTreeLinks := by
  simp only [hypercubeTreeLinks, Finset.mem_filter, Finset.mem_univ, true_and, isHypercubeTreeLink, decide_eq_true_eq, treeLinkAt]
  intro σ hσ; simp [zeroLe, le_of_lt hσ]
private lemma treeLinkAt_step4D_gt (U : SU2Link4D unitL4 → SU2Q) (v : Site4D unitL4)
    {μ σ : Fin 4} (h : (v μ).1 < 1) (hμσ : μ < σ) :
    treeStepFactor U (step4D v μ h) σ = treeStepFactor U v σ := by
  have hz : zeroLe (step4D v μ h) σ = zeroLe v σ := by
    funext τ; unfold zeroLe; split_ifs with hτσ
    · rfl
    · exact step4D_apply_ne v h (fun hτμ => hτσ (hτμ ▸ le_of_lt hμσ))
  simp only [treeStepFactor, step4D_apply_ne v h (ne_of_gt hμσ), treeLinkAt, hz]
private lemma treeLinkAt_eq_of_tree {e : SU2Link4D unitL4} (he : e ∈ hypercubeTreeLinks) :
    treeLinkAt (linkDst4D e) e.1 = e := by
  rcases e with ⟨μ, ⟨v, hv⟩⟩
  have hpre : ∀ σ : Fin 4, σ < μ → v σ = 0 := by simpa [hypercubeTreeLinks, isHypercubeTreeLink] using he
  have hz : zeroLe (step4D v μ hv) μ = v := by
    funext τ; unfold zeroLe; split_ifs with hτμ
    · rcases eq_or_lt_of_le hτμ with rfl | hlt
      · exact (Fin.ext (Nat.lt_one_iff.mp hv)).symm
      · exact (hpre τ hlt).symm
    · exact step4D_apply_ne v hv (fun h => hτμ (le_of_eq h))
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hz))

private lemma hypercubeTreeGaugeOf_step (U : SU2Link4D unitL4 → SU2Q) (g0 : SU2Q)
    {e : SU2Link4D unitL4} (he : e ∈ hypercubeTreeLinks) :
    hypercubeTreeGaugeOf U g0 (linkDst4D e) = hypercubeTreeGaugeOf U g0 (linkSrc4D e) * U e := by
  rcases e with ⟨μ, ⟨v, hv⟩⟩
  have hpre : ∀ σ : Fin 4, σ < μ → v σ = 0 := by simpa [hypercubeTreeLinks, isHypercubeTreeLink] using he
  have hv0 : v μ = 0 := Fin.ext (Nat.lt_one_iff.mp hv)
  have hw1 : step4D v μ hv μ = 1 := by simp only [step4D_apply_self]; ext; simp [Nat.lt_one_iff.mp hv]
  have hfe : treeStepFactor U (step4D v μ hv) μ = U ⟨μ, ⟨v, hv⟩⟩ := by
    simp only [treeStepFactor, hw1, ↓reduceIte]
    exact congrArg U (treeLinkAt_eq_of_tree (e := ⟨μ, ⟨v, hv⟩⟩) he)
  have hfv : treeStepFactor U v μ = 1 := by simp [treeStepFactor, hv0]
  have hgt : ∀ σ : Fin 4, μ < σ → treeStepFactor U (step4D v μ hv) σ = treeStepFactor U v σ :=
    fun σ hσ => treeLinkAt_step4D_gt U v hv hσ
  have hlt : ∀ σ : Fin 4, σ < μ →
      treeStepFactor U (step4D v μ hv) σ = 1 ∧ treeStepFactor U v σ = 1 := fun σ hσ => by
    have hsrc : v σ = 0 := hpre σ hσ
    have hdst : step4D v μ hv σ = 0 := by rw [step4D_apply_ne v hv (ne_of_lt hσ)]; exact hsrc
    exact ⟨by simp [treeStepFactor, hdst], by simp [treeStepFactor, hsrc]⟩
  simp only [hypercubeTreeGaugeOf, linkDst4D, linkSrc4D]
  have hfin : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hfin with rfl | rfl | rfl | rfl
  · rw [hgt 3 (by decide), hgt 2 (by decide), hgt 1 (by decide), hfe, hfv]; group
  · rw [hgt 3 (by decide), hgt 2 (by decide), (hlt 0 (by decide)).1, (hlt 0 (by decide)).2, hfe, hfv]; group
  · rw [hgt 3 (by decide), (hlt 1 (by decide)).1, (hlt 1 (by decide)).2,
        (hlt 0 (by decide)).1, (hlt 0 (by decide)).2, hfe, hfv]; group
  · rw [(hlt 2 (by decide)).1, (hlt 2 (by decide)).2, (hlt 1 (by decide)).1,
        (hlt 1 (by decide)).2, (hlt 0 (by decide)).1, (hlt 0 (by decide)).2, hfe, hfv]; group

/-- **4D Unit-Hypercube Maximal-Tree Gauge Fixing (Existence & Uniqueness up to Global `g₀`):**
For every 32-link `SU(2)` configuration `U` and origin value `g₀`, `hypercubeTreeGaugeOf U g₀`
sets all `15` spanning-tree links to `1`, and is the UNIQUE gauge transformation with that
origin value doing so. -/
theorem unitHypercube4D_exists_tree_gauge (U : SU2Link4D unitL4 → SU2Q) (g0 : SU2Q) :
    IsHypercubeTreeGauge (su2GaugeAct4D (hypercubeTreeGaugeOf U g0) U) ∧
    ∀ g : Site4D unitL4 → SU2Q,
      IsHypercubeTreeGauge (su2GaugeAct4D g U) → g = hypercubeTreeGaugeOf U (g 0) := by
  constructor
  · intro e he; simp only [su2GaugeAct4D, hypercubeTreeGaugeOf_step U g0 he]; group
  · intro g hg
    have hstep : ∀ e ∈ hypercubeTreeLinks, g (linkDst4D e) = g (linkSrc4D e) * U e := fun e he => by
      have h1 : g (linkSrc4D e) * U e * (g (linkDst4D e))⁻¹ = 1 := hg e he
      calc g (linkDst4D e)
          = (g (linkSrc4D e) * U e * (g (linkDst4D e))⁻¹)⁻¹ * (g (linkSrc4D e) * U e) := by group
        _ = g (linkSrc4D e) * U e := by rw [h1, inv_one, one_mul]
    have hlayer : ∀ (v : Site4D unitL4) (μ : Fin 4) (nxt : Site4D unitL4),
        (∀ σ : Fin 4, nxt σ = if σ < μ then 0 else v σ) →
        g nxt = g (zeroLe v μ) * treeStepFactor U v μ := by
      intro v μ nxt hnxt; by_cases h1 : v μ = 1
      · have hdst : linkDst4D (treeLinkAt v μ) = nxt := by
          funext σ; rw [hnxt σ]; by_cases hσμ : σ = μ
          · subst hσμ; simp only [linkDst4D, treeLinkAt, step4D_apply_self, lt_irrefl, ↓reduceIte, h1]
            ext; simp [zeroLe]
          · simp only [linkDst4D, treeLinkAt, step4D_apply_ne _ _ hσμ, zeroLe]
            by_cases hle : σ ≤ μ
            · simp [hle, lt_of_le_of_ne hle hσμ]
            · simp [hle, show ¬ σ < μ from fun h => hle (le_of_lt h)]
        have hs := hstep (treeLinkAt v μ) (treeLinkAt_mem v μ)
        rw [hdst] at hs; simpa [treeStepFactor, h1, linkSrc4D, treeLinkAt] using hs
      · have h0 : v μ = 0 := by generalize hx : v μ = x at h1 ⊢; fin_cases x <;> simp_all
        have heq : nxt = zeroLe v μ := by
          funext σ; rw [hnxt σ]; unfold zeroLe
          by_cases hlt : σ < μ
          · simp [hlt, le_of_lt hlt]
          · by_cases hle : σ ≤ μ
            · have hEq : σ = μ := le_antisymm hle (not_lt.mp hlt); subst hEq; simp [h0]
            · simp [hlt, hle]
        simp [heq, treeStepFactor, h1]
    funext v
    have hz3 : zeroLe v 3 = (0 : Site4D unitL4) := by funext σ; simp [zeroLe]; intro h; omega
    rw [hlayer v 0 v (fun σ => by fin_cases σ <;> simp),
        hlayer v 1 (zeroLe v 0) (fun σ => by fin_cases σ <;> simp [zeroLe]),
        hlayer v 2 (zeroLe v 1) (fun σ => by fin_cases σ <;> simp [zeroLe]),
        hlayer v 3 (zeroLe v 2) (fun σ => by fin_cases σ <;> simp [zeroLe]), hz3]; rfl

def hypercubeNonTreeRestrict (U : SU2Link4D unitL4 → SU2Q) : NonTreeLink4D → SU2Q := fun e => U e.1
def hypercubeFromNonTree (V : NonTreeLink4D → SU2Q) (e : SU2Link4D unitL4) : SU2Q :=
  if h : isHypercubeTreeLink e = false then V ⟨e, h⟩ else 1

theorem hypercubeFromNonTree_isTreeGauge (V : NonTreeLink4D → SU2Q) :
    IsHypercubeTreeGauge (hypercubeFromNonTree V) := fun e he => by
  simp [hypercubeFromNonTree, (Finset.mem_filter.mp he).2]
theorem hypercubeFromNonTree_restrict {U : SU2Link4D unitL4 → SU2Q} (hT : IsHypercubeTreeGauge U) :
    hypercubeFromNonTree (hypercubeNonTreeRestrict U) = U := by
  funext e; by_cases h : isHypercubeTreeLink e = false
  · simp [hypercubeFromNonTree, hypercubeNonTreeRestrict, h]
  · simp only [hypercubeFromNonTree, h]
    exact (hT e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Bool.eq_true_of_not_eq_false h⟩)).symm
theorem hypercubeNonTreeRestrict_fromNonTree (V : NonTreeLink4D → SU2Q) :
    hypercubeNonTreeRestrict (hypercubeFromNonTree V) = V := by
  funext ⟨e, he⟩; simp [hypercubeNonTreeRestrict, hypercubeFromNonTree, he]

/-- **Exact 4D `1 × 1 × 1 × 1` Unit-Hypercube Maximal-Tree Gauge Reduction:** Every 32-link
`SU(2)` configuration `U` reduces gauge-invariantly to its unique 17-link tree-gauge
representative with identical 4D Wilson action and Boltzmann weight across all 24 plaquettes. -/
theorem unitHypercube4D_wilson_action_tree_gauge_eq (β : ℝ) (U : SU2Link4D unitL4 → SU2Q) :
    let U' := su2GaugeAct4D (hypercubeTreeGaugeOf U 1) U
    IsHypercubeTreeGauge U' ∧
    U' = hypercubeFromNonTree (hypercubeNonTreeRestrict U') ∧
    wilsonActionSU2_4D U = wilsonActionSU2_4D (hypercubeFromNonTree (hypercubeNonTreeRestrict U')) ∧
    wilsonBoltzmannSU2_4D β U =
      wilsonBoltzmannSU2_4D β (hypercubeFromNonTree (hypercubeNonTreeRestrict U')) := by
  dsimp only; set U' := su2GaugeAct4D (hypercubeTreeGaugeOf U 1) U
  have hT : IsHypercubeTreeGauge U' := (unitHypercube4D_exists_tree_gauge U 1).1
  have hRec : hypercubeFromNonTree (hypercubeNonTreeRestrict U') = U' := hypercubeFromNonTree_restrict hT
  have hAct : wilsonActionSU2_4D U = wilsonActionSU2_4D (hypercubeFromNonTree (hypercubeNonTreeRestrict U')) := by
    rw [hRec, wilsonActionSU2_4D_gauge_invariant]
  refine ⟨hT, hRec.symm, hAct, ?_⟩
  rw [wilsonBoltzmannSU2_4D_eq_exp_action, wilsonBoltzmannSU2_4D_eq_exp_action, hAct]

/-! ### 5. Genuine 4D Non-Abelian Contrast Witness on the `1 × 1 × 1 × 1` Unit Hypercube -/

private abbrev site1000 : Site4D unitL4 := fun μ => if μ = 0 then 1 else 0
private abbrev site1001 : Site4D unitL4 := fun μ => if μ = 0 ∨ μ = 3 then 1 else 0
private abbrev linkY1000 : SU2Link4D unitL4 := ⟨1, ⟨site1000, by decide⟩⟩
private abbrev linkY1001 : SU2Link4D unitL4 := ⟨1, ⟨site1001, by decide⟩⟩
private abbrev plaqYT1000 : Plaq4D unitL4 := ⟨⟨(1, 3), by decide⟩, ⟨site1000, by decide⟩⟩
private def hypercube4DTwoLink (a b : SU2Q) (e : SU2Link4D unitL4) : SU2Q :=
  if e = linkY1000 then a else if e = linkY1001 then b else 1

private lemma hypercube4DTwoLink_isTreeGauge (a b : SU2Q) :
    IsHypercubeTreeGauge (hypercube4DTwoLink a b) := fun e he => by
  have h1 : e ≠ linkY1000 := fun h => by subst h; simp [hypercubeTreeLinks, isHypercubeTreeLink] at he
  have h2 : e ≠ linkY1001 := fun h => by subst h; simp [hypercubeTreeLinks, isHypercubeTreeLink] at he
  simp [hypercube4DTwoLink, h1, h2]

private lemma plaqYT1000_eval (a b : SU2Q) : plaqSU2_4D (hypercube4DTwoLink a b) plaqYT1000 = a * b⁻¹ := by
  dsimp only [plaqSU2_4D, hypercube4DTwoLink, plaqYT1000, mkLink4D]
  have h31 : (3 : Fin 4) ≠ 1 := by decide
  have h1001 : step4D site1000 3 (by decide) = site1001 := by
    funext σ; fin_cases σ <;> simp [step4D, Function.update, site1000, site1001]
  have hne : linkY1001 ≠ linkY1000 := fun h => absurd (congrArg (fun e : SU2Link4D unitL4 => e.2.1 3) h) (by decide)
  have h3eq : (⟨1, ⟨step4D site1000 3 (by decide), by decide⟩⟩ : SU2Link4D unitL4) = linkY1001 :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext h1001))
  rw [if_pos rfl, if_neg (fun h => h31 (congrArg Sigma.fst h)), if_neg (fun h => h31 (congrArg Sigma.fst h)),
      h3eq, if_neg hne, if_pos rfl, if_neg (fun h => h31 (congrArg Sigma.fst h)),
      if_neg (fun h => h31 (congrArg Sigma.fst h))]; group

private lemma step4D_unit_eq_site1001 {α : Fin 4} {v : Site4D unitL4} (hv : v = site1000)
    (hα : (v α).1 < 1) (hs : step4D v α hα = site1001) : α = 3 := by
  by_contra hne; have h3 := congrFun hs 3; rw [step4D_apply_ne v hα (Ne.symm hne), hv] at h3; exact absurd h3 (by decide)
private lemma site1001_step_ne_site1000 {α : Fin 4} {v : Site4D unitL4} (hv : v = site1001)
    (hα : (v α).1 < 1) : step4D v α hα ≠ site1000 := fun hs => by
  have h3 := congrFun hs 3; by_cases hα3 : α = 3
  · subst hα3; rw [hv] at hα; exact absurd hα (by decide)
  · rw [step4D_apply_ne v hα (Ne.symm hα3), hv] at h3; exact absurd h3 (by decide)

private lemma plaq4D_other_trace_eq (p : Plaq4D unitL4) (hp : p ≠ plaqYT1000) :
    su2Trace (plaqSU2_4D (hypercube4DTwoLink su2I su2I) p) =
    su2Trace (plaqSU2_4D (hypercube4DTwoLink su2I su2J) p) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  set e1 := mkLink4D v μ hμ
  set e2 := mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)
  set e3 := mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ)
  set e4 := mkLink4D v ν hν
  have hne_dirs : μ ≠ ν := ne_of_lt hμν
  have h12 : e1 ≠ e2 := fun h => hne_dirs (congrArg Sigma.fst h); have h14 : e1 ≠ e4 := fun h => hne_dirs (congrArg Sigma.fst h)
  have h32 : e3 ≠ e2 := fun h => hne_dirs (congrArg Sigma.fst h); have h34 : e3 ≠ e4 := fun h => hne_dirs (congrArg Sigma.fst h)
  have h13 : e1 ≠ e3 := fun h => by have hv := congrArg (fun e : SU2Link4D unitL4 => (e.2.1 ν).1) h; simp [e1, e3, mkLink4D, step4D_apply_self] at hv
  have h24 : e2 ≠ e4 := fun h => by have hv := congrArg (fun e : SU2Link4D unitL4 => (e.2.1 μ).1) h; simp [e2, e4, mkLink4D, step4D_apply_self] at hv
  have hne01 : linkY1001 ≠ linkY1000 := fun h => absurd (congrArg (fun e : SU2Link4D unitL4 => e.2.1 3) h) (by decide)
  have hnb : ¬ ((e1 = linkY1000 ∨ e2 = linkY1000 ∨ e3 = linkY1000 ∨ e4 = linkY1000) ∧
                (e1 = linkY1001 ∨ e2 = linkY1001 ∨ e3 = linkY1001 ∨ e4 = linkY1001)) := by
    rintro ⟨h0, h1⟩
    have hv_eq : ∀ {w : Site4D unitL4} {β : Fin 4} {hw : (w β).1 < 1} {s : Site4D unitL4} {hs : (s 1).1 < 1},
        mkLink4D w β hw = ⟨1, ⟨s, hs⟩⟩ → β = 1 ∧ w = s := by
      intro w β hw s hs h; have hβ : β = 1 := congrArg Sigma.fst h
      subst hβ; exact ⟨rfl, congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)⟩
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1
    all_goals try (rw [h0] at h1; exact hne01 h1.symm)
    all_goals rcases hv_eq h0 with ⟨hα0, hw0⟩; rcases hv_eq h1 with ⟨hα1, hw1⟩
    all_goals try (subst hα0; subst hα1; exact absurd rfl hne_dirs)
    all_goals try (exact site1001_step_ne_site1000 hw1 _ hw0)
    · subst hα0; have hν3 : ν = 3 := step4D_unit_eq_site1001 hw0 hν hw1
      subst hν3; subst hw0; exact hp rfl
    · subst hα0; have hμ3 : μ = 3 := step4D_unit_eq_site1001 hw0 hμ hw1
      subst hμ3; exact absurd hμν (by decide)
  have htrI : su2Trace su2I = 0 := by simp [su2Trace, su2I]
  have htrJ : su2Trace su2J = 0 := by simp [su2Trace, su2J]
  have hv0 : ∀ {a b : SU2Q} {e : SU2Link4D unitL4}, e ≠ linkY1000 → e ≠ linkY1001 →
      hypercube4DTwoLink a b e = 1 := fun h0 h1 => by simp [hypercube4DTwoLink, h0, h1]
  have hv1 : ∀ {a b : SU2Q}, hypercube4DTwoLink a b linkY1001 = b := fun {a b} => by simp [hypercube4DTwoLink, hne01]
  show su2Trace (hypercube4DTwoLink su2I su2I e1 * hypercube4DTwoLink su2I su2I e2 *
      (hypercube4DTwoLink su2I su2I e3)⁻¹ * (hypercube4DTwoLink su2I su2I e4)⁻¹) =
    su2Trace (hypercube4DTwoLink su2I su2J e1 * hypercube4DTwoLink su2I su2J e2 *
      (hypercube4DTwoLink su2I su2J e3)⁻¹ * (hypercube4DTwoLink su2I su2J e4)⁻¹)
  by_cases c1 : e1 = linkY1001
  · rw [c1, hv1, hv1, hv0 (fun h => hnb ⟨.inr (.inl h), .inl c1⟩) (c1 ▸ h12.symm), hv0 (fun h => hnb ⟨.inr (.inl h), .inl c1⟩) (c1 ▸ h12.symm),
        hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inl c1⟩) (c1 ▸ h13.symm), hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inl c1⟩) (c1 ▸ h13.symm),
        hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inl c1⟩) (c1 ▸ h14.symm), hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inl c1⟩) (c1 ▸ h14.symm)]; simp [htrI, htrJ]
  · by_cases c2 : e2 = linkY1001
    · rw [c2, hv1, hv1, hv0 (fun h => hnb ⟨.inl h, .inr (.inl c2)⟩) c1, hv0 (fun h => hnb ⟨.inl h, .inr (.inl c2)⟩) c1,
          hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inr (.inl c2)⟩) (c2 ▸ h32), hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inr (.inl c2)⟩) (c2 ▸ h32),
          hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inr (.inl c2)⟩) (c2 ▸ h24.symm), hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inr (.inl c2)⟩) (c2 ▸ h24.symm)]; simp [htrI, htrJ]
    · by_cases c3 : e3 = linkY1001
      · rw [c3, hv1, hv1, hv0 (fun h => hnb ⟨.inl h, .inr (.inr (.inl c3))⟩) c1, hv0 (fun h => hnb ⟨.inl h, .inr (.inr (.inl c3))⟩) c1,
            hv0 (fun h => hnb ⟨.inr (.inl h), .inr (.inr (.inl c3))⟩) c2, hv0 (fun h => hnb ⟨.inr (.inl h), .inr (.inr (.inl c3))⟩) c2,
            hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inr (.inr (.inl c3))⟩) (c3 ▸ h34.symm), hv0 (fun h => hnb ⟨.inr (.inr (.inr h)), .inr (.inr (.inl c3))⟩) (c3 ▸ h34.symm)]; simp [su2Trace_inv, htrI, htrJ]
      · by_cases c4 : e4 = linkY1001
        · rw [c4, hv1, hv1, hv0 (fun h => hnb ⟨.inl h, .inr (.inr (.inr c4))⟩) c1, hv0 (fun h => hnb ⟨.inl h, .inr (.inr (.inr c4))⟩) c1,
              hv0 (fun h => hnb ⟨.inr (.inl h), .inr (.inr (.inr c4))⟩) c2, hv0 (fun h => hnb ⟨.inr (.inl h), .inr (.inr (.inr c4))⟩) c2,
              hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inr (.inr (.inr c4))⟩) c3, hv0 (fun h => hnb ⟨.inr (.inr (.inl h)), .inr (.inr (.inr c4))⟩) c3]; simp [su2Trace_inv, htrI, htrJ]
        · simp [hypercube4DTwoLink, c1, c2, c3, c4]

/-- **4D Non-Abelian Wilson-Action Contrast Witness:** Two 4D tree-gauge `SU(2)` configurations with
identical link traces on ALL `32` links (`Tr = 0` on two non-tree `Y`-links, `Tr = 2` on the other
`30` links) have distinct `YT`-plaquette traces (`+2` vs. `0`) and distinct Wilson actions (`ΔS_W = 2`). -/
theorem unitHypercube4D_nonabelian_contrast :
    let UComm := hypercube4DTwoLink su2I su2I
    let UNonComm := hypercube4DTwoLink su2I su2J
    IsHypercubeTreeGauge UComm ∧ IsHypercubeTreeGauge UNonComm ∧
    (∀ e : SU2Link4D unitL4, su2Trace (UComm e) = su2Trace (UNonComm e)) ∧
    su2Trace (plaqSU2_4D UComm plaqYT1000) = 2 ∧ su2Trace (plaqSU2_4D UNonComm plaqYT1000) = 0 ∧
    wilsonActionSU2_4D UComm - wilsonActionSU2_4D UNonComm = 2 ∧
    wilsonActionSU2_4D UComm ≠ wilsonActionSU2_4D UNonComm := by
  dsimp only
  have htrI : su2Trace su2I = 0 := by simp [su2Trace, su2I]
  have htrJ : su2Trace su2J = 0 := by simp [su2Trace, su2J]
  have hTrC : su2Trace (plaqSU2_4D (hypercube4DTwoLink su2I su2I) plaqYT1000) = 2 := by rw [plaqYT1000_eval, mul_inv_cancel, su2Trace_one]
  have hTrN : su2Trace (plaqSU2_4D (hypercube4DTwoLink su2I su2J) plaqYT1000) = 0 := by rw [plaqYT1000_eval]; simp [su2Trace, su2I, su2J]
  have hDiff : wilsonActionSU2_4D (hypercube4DTwoLink su2I su2I) - wilsonActionSU2_4D (hypercube4DTwoLink su2I su2J) = 2 := by
    unfold wilsonActionSU2_4D; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single plaqYT1000]
    · rw [hTrC, hTrN]; norm_num
    · intro p _ hp; rw [plaq4D_other_trace_eq p hp, sub_self]
    · intro h; exact absurd (Finset.mem_univ plaqYT1000) h
  refine ⟨hypercube4DTwoLink_isTreeGauge _ _, hypercube4DTwoLink_isTreeGauge _ _,
    fun e => by unfold hypercube4DTwoLink; split_ifs <;> simp [htrI, htrJ], hTrC, hTrN, hDiff, by intro h; linarith⟩

end
end EverythingIsALie.LatticeGauge
