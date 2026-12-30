/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenTaylor

/-!
# Discrete-to-Continuum Dirichlet Green Function Convergence on Rotated Squares

Proves discrete-to-continuum convergence as lattice spacing `δ → 0⁺` for 2D massive lattice
Dirichlet Green functions and Wick shifts on arbitrary rotated squares `Ω = rotSquare θ a L`:

1. **`tendsto_latticeHarmonicCorr_rotSquare_uniform` & Pointwise Limits:**
   combining `discMaxPrinciple_abs`, `abs_discMassLap_rotSquareHarmonicCorr_le`,
   `rotSquareHarmonicCorr_boundary`, `lipschitz_freeGreenR2`, `lipschitz_rotSquareHarmonicCorr`,
   and `tendsto_freeLatticeGreen_uniform_annulus`, proves uniform-in-`x ∈ Λ_δ(Ω)` convergence of
   `H_{δ,Ω}(x, ⌊y/δ⌋)` to `H_Ω(δ x, y)` for every `y ∈ Ω`, yielding pointwise convergence of
   `H_{δ,Ω}`, `δG_{δ,Ω}`, and `G_{δ,Ω}` as well as continuum comparison bounds
   `0 ≤ C_Ω(x, y) ≤ C_{ℝ²}(x - y)` and `0 ≤ δC_Ω(x)`.
2. **Headline `L⁴` and `L²` Convergence Theorems + Non-Vacuous Witness:**
   - `tendsto_latticeDirichletGreen_rotSquare_L4`: `G_{δ_n,Ω}(⌊x/δ_n⌋, ⌊y/δ_n⌋) → C_Ω(x, y)` in `L⁴(Ω × Ω)`;
   - `tendsto_latticeWickShift_rotSquare_L2`: `δG_{δ_n,Ω}(⌊x/δ_n⌋) → δC_Ω(x)` in `L²(Ω)`;
   - `rotSquare_dirichletGreen_convergence_witness`: concrete tilted-square witness (`θ = π/4`, `L = 2`, `m = 1`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory Filter Set Topology

noncomputable section

/-! ### 1. Uniform-in-`x` and Pointwise Convergence on Rotated Squares -/

/-- For any `y ∈ Ω = rotSquare θ a L`, the discrete harmonic correction `H_{δ_n,Ω}(x, ⌊y/δ_n⌋)`
converges uniformly over `x ∈ Λ_{δ_n}(Ω)` to `rotSquareHarmonicCorr m θ a L (δ_n • x) y`. -/
theorem tendsto_latticeHarmonicCorr_rotSquare_uniform {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {y : ℝ × ℝ} (hy : y ∈ rotSquare θ a L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ latticeSites (δ n) (rotSquare θ a L),
      |latticeHarmonicCorr (δ n) m (latticeSites (δ n) (rotSquare θ a L)) x (latticeFloor (δ n) y) -
        rotSquareHarmonicCorr m θ a L (latticeScale (δ n) x) y| < ε := by
  intro ε hε
  let Ω := rotSquare θ a L
  have hΩb : Bornology.IsBounded Ω := isBounded_rotSquare θ a L
  let r := rotSquareBoundaryDist θ a L y
  have hr : 0 < r := rotSquareBoundaryDist_pos_of_mem hy
  obtain ⟨C_lap, hC_lap, hlap_bd⟩ := abs_discMassLap_rotSquareHarmonicCorr_le hm hL hy
  obtain ⟨K_H, hK_H, hH_lip⟩ := lipschitz_rotSquareHarmonicCorr hm hL hy
  let K_free : ℝ := (64 / (Real.pi * m ^ 2 * (r / 4) ^ 3)) * Real.exp (-m * (r / 4) / 4)
  have hK_free : 0 ≤ K_free := by positivity
  obtain ⟨N_ann, hN_ann⟩ := tendsto_freeLatticeGreen_uniform_annulus hm (show 0 < r / 4 by positivity)
    (R := 2 * L + r + 1) hδ_pos hδ0 (ε / 3) (by positivity)
  let δ₀ : ℝ := min (min (r / 8) 1) (min (Real.sqrt (ε * m ^ 2 / (2 * (C_lap + 1))))
    (min (ε / (10 * (K_free + 1))) (ε / (10 * (K_H + 1)))))
  have hδ₀ : 0 < δ₀ := by
    refine lt_min (lt_min (by positivity) zero_lt_one)
      (lt_min (Real.sqrt_pos.mpr (by positivity)) (lt_min (by positivity) (by positivity)))
  obtain ⟨N_sm, hN_sm⟩ := (Metric.tendsto_atTop.mp hδ0) δ₀ hδ₀
  refine ⟨max N_ann N_sm, fun n hn x hx => ?_⟩
  have hδn : 0 < δ n := hδ_pos n
  have hδ_lt : δ n < δ₀ := by
    have h := hN_sm n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδn] at h
  have hδ_r8 : δ n ≤ r / 8 := (hδ_lt.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_1 : δ n ≤ 1 := (hδ_lt.le).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_lap : C_lap * (δ n) ^ 2 / m ^ 2 < ε := by
    have hsq_le : (δ n) ^ 2 ≤ ε * m ^ 2 / (2 * (C_lap + 1)) := by
      have h1 : δ n ≤ Real.sqrt (ε * m ^ 2 / (2 * (C_lap + 1))) :=
        (hδ_lt.le).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (sq_le_sq' (by linarith) h1).trans_eq (Real.sq_sqrt (by positivity))
    have h1 : C_lap * (δ n) ^ 2 ≤ (C_lap + 1) * (ε * m ^ 2 / (2 * (C_lap + 1))) :=
      mul_le_mul (by linarith) hsq_le (sq_nonneg _) (by linarith)
    have h2 : (C_lap + 1) * (ε * m ^ 2 / (2 * (C_lap + 1))) / m ^ 2 = ε / 2 := by
      field_simp [hm.ne', (show C_lap + 1 ≠ 0 by linarith)]
    exact ((div_le_div_of_nonneg_right h1 (sq_nonneg m)).trans_eq h2).trans_lt (by linarith)
  have hδ_free : K_free * ((1 + Real.sqrt 2) * δ n) ≤ 3 / 10 * ε := by
    have h1 : δ n ≤ ε / (10 * (K_free + 1)) :=
      (hδ_lt.le).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hsq2 : 1 + Real.sqrt 2 ≤ 3 := by
      have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩; linarith
    calc K_free * ((1 + Real.sqrt 2) * δ n) ≤ (K_free + 1) * (3 * (ε / (10 * (K_free + 1)))) :=
          mul_le_mul (by linarith) (mul_le_mul hsq2 h1 hδn.le (by norm_num)) (by positivity) (by linarith)
      _ = 3 / 10 * ε := by field_simp [(show K_free + 1 ≠ 0 by linarith)]
  have hδ_H : K_H * δ n ≤ 1 / 10 * ε := by
    have h1 : δ n ≤ ε / (10 * (K_H + 1)) :=
      (hδ_lt.le).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    calc K_H * δ n ≤ (K_H + 1) * (ε / (10 * (K_H + 1))) :=
          mul_le_mul (by linarith) h1 hδn.le (by linarith)
      _ = 1 / 10 * ε := by field_simp [(show K_H + 1 ≠ 0 by linarith)]
  let Λ := latticeSites (δ n) Ω
  let yn := latticeFloor (δ n) y
  let E : ℤ × ℤ → ℝ := fun w => latticeHarmonicCorr (δ n) m Λ w yn - rotSquareHarmonicCorr m θ a L (latticeScale (δ n) w) y
  have hF_bd : ∀ w ∈ Λ, |discMassLap (δ n) m E w| ≤ C_lap * (δ n) ^ 2 := fun w hw => by
    have hsub : discMassLap (δ n) m E w = -discMassLap (δ n) m (fun z => rotSquareHarmonicCorr m θ a L (latticeScale (δ n) z) y) w := by
      dsimp only [E]; rw [discMassLap_sub, discMassLap_latticeHarmonicCorr hδn hm Λ hw yn, zero_sub]
    rw [hsub, abs_neg]; exact hlap_bd hδn hδ_r8 w hw
  have hB_bd : ∀ z ∈ latticeBoundary Λ, |E z| ≤ 5 / 6 * ε := fun z hz => by
    obtain ⟨hz_not, x₀, hx₀_in, hnn⟩ := mem_latticeBoundary_iff.mp hz
    have hzx₀ : euclidNorm2D ((latticeScale (δ n) z).1 - (latticeScale (δ n) x₀).1,
        (latticeScale (δ n) z).2 - (latticeScale (δ n) x₀).2) = δ n := by
      obtain ⟨e, he, hze⟩ := hnn
      have hsc : ((latticeScale (δ n) z).1 - (latticeScale (δ n) x₀).1,
          (latticeScale (δ n) z).2 - (latticeScale (δ n) x₀).2) = (δ n * (e.1 : ℝ), δ n * (e.2 : ℝ)) := by
        rw [← hze]; ext <;> simp [latticeScale, mul_add]
      rw [hsc]; rcases e with ⟨e1, e2⟩
      simp only [nnDirs, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [euclidNorm2D, Real.sqrt_sq hδn.le]
    let uz := euclidIsomInv θ a (latticeScale (δ n) z)
    let ux₀ := euclidIsomInv θ a (latticeScale (δ n) x₀)
    have hux₀ : ux₀ ∈ openSquare L := (mem_rotSquare_iff θ a L _).mp ((mem_latticeSites hδn hΩb).mp hx₀_in)
    have huz_out : uz ∉ openSquare L := fun h => hz_not ((mem_latticeSites hδn hΩb).mpr ((mem_rotSquare_iff θ a L _).mpr h))
    have huz_ux₀ : euclidNorm2D (uz.1 - ux₀.1, uz.2 - ux₀.2) = δ n := by
      dsimp only [uz, ux₀]; rw [euclidNorm2D_euclidIsomInv_sub]; exact hzx₀
    let pu := projClosedSquare L uz
    let p := euclidIsom θ a pu
    have hpu_bdy : pu ∈ squareBoundarySet L := projClosedSquare_mem_boundary hL huz_out
    have hpu_in_box : -(r / 2) ≤ pu.1 ∧ pu.1 ≤ L + r / 2 ∧ -(r / 2) ≤ pu.2 ∧ pu.2 ≤ L + r / 2 :=
      ⟨by linarith [hpu_bdy.1.1], by linarith [hpu_bdy.1.2.1], by linarith [hpu_bdy.1.2.2.1], by linarith [hpu_bdy.1.2.2.2]⟩
    have huz_in_box : -(r / 2) ≤ uz.1 ∧ uz.1 ≤ L + r / 2 ∧ -(r / 2) ≤ uz.2 ∧ uz.2 ≤ L + r / 2 := by
      have h1 : |uz.1 - ux₀.1| ≤ δ n := by
        rw [← huz_ux₀]; unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (uz.2 - ux₀.2)])
      have h2 : |uz.2 - ux₀.2| ≤ δ n := by
        rw [← huz_ux₀]; unfold euclidNorm2D; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (uz.1 - ux₀.1)])
      have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
      exact ⟨by linarith [hux₀.1], by linarith [hux₀.2.1], by linarith [hux₀.2.2.1], by linarith [hux₀.2.2.2]⟩
    have hzp_le : euclidNorm2D ((latticeScale (δ n) z).1 - p.1, (latticeScale (δ n) z).2 - p.2) ≤ δ n := by
      have heq : euclidNorm2D ((latticeScale (δ n) z).1 - p.1, (latticeScale (δ n) z).2 - p.2) =
          euclidNorm2D (uz.1 - pu.1, uz.2 - pu.2) := by
        rw [← euclidNorm2D_euclidIsomInv_sub θ a]; simp [uz, p, euclidIsomInv_euclidIsom]
      rw [heq]; exact (euclidNorm2D_projClosedSquare_le hL hux₀).trans_eq huz_ux₀
    have hp_out : p ∉ Ω := fun hp => by
      have hpu_in : pu ∈ openSquare L := by simpa [p, euclidIsomInv_euclidIsom] using (mem_rotSquare_iff θ a L p).mp hp
      rcases hpu_bdy.2 with h | h | h | h <;> linarith [hpu_in.1, hpu_in.2.1, hpu_in.2.2.1, hpu_in.2.2.2]
    have hpy_ge : r ≤ euclidNorm2D (p.1 - y.1, p.2 - y.2) := rotSquareBoundaryDist_le_dist_notMem hp_out
    have hyyn_le : euclidNorm2D (y.1 - (latticeScale (δ n) yn).1, y.2 - (latticeScale (δ n) yn).2) ≤ Real.sqrt 2 * δ n :=
      euclidNorm2D_sub_latticeScale_floor_le hδn y
    have hdiff_le : euclidNorm2D (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1),
        ((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)) ≤ (1 + Real.sqrt 2) * δ n := by
      have hdec : (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1),
          ((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)) =
          (((latticeScale (δ n) z).1 - p.1) + (y.1 - (latticeScale (δ n) yn).1),
            ((latticeScale (δ n) z).2 - p.2) + (y.2 - (latticeScale (δ n) yn).2)) := by ext <;> ring
      rw [hdec]
      exact (euclidNorm2D_add_le ((latticeScale (δ n) z).1 - p.1, (latticeScale (δ n) z).2 - p.2)
        (y.1 - (latticeScale (δ n) yn).1, y.2 - (latticeScale (δ n) yn).2)).trans (by linarith)
    have hsq2_le2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, r / 4 ≤ euclidNorm2D
        ((p.1 - y.1) + s * (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1)),
          (p.2 - y.2) + s * (((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2))) := fun s hs => by
      let w₁ : ℝ × ℝ := ((p.1 - y.1) + s * (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1)),
          (p.2 - y.2) + s * (((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)))
      let w₂ : ℝ × ℝ := (-s * (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1)),
          -s * (((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)))
      have htri := euclidNorm2D_add_le w₁ w₂
      have hw12 : (w₁.1 + w₂.1, w₁.2 + w₂.2) = (p.1 - y.1, p.2 - y.2) := by ext <;> dsimp [w₁, w₂] <;> ring
      have hw2 : euclidNorm2D w₂ = s * euclidNorm2D (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1),
          ((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)) := by
        dsimp [w₂, euclidNorm2D]
        rw [show (-s * (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1))) ^ 2 +
            (-s * (((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2))) ^ 2 =
            s ^ 2 * ((((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1)) ^ 2 +
              (((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)) ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.1]
      rw [hw12, hw2] at htri
      have hs_le : s * euclidNorm2D (((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1) - (p.1 - y.1),
          ((latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) - (p.2 - y.2)) ≤ 3 * δ n := by
        calc _ ≤ 1 * ((1 + Real.sqrt 2) * δ n) := mul_le_mul hs.2 hdiff_le (euclidNorm2D_nonneg _) zero_le_one
          _ ≤ 3 * δ n := by nlinarith
      linarith
    have hsc_zyn : latticeScale (δ n) (z - yn) = ((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1,
        (latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) := by ext <;> simp [latticeScale, mul_sub]
    have hzyn_lo : r / 4 ≤ euclidNorm2D (latticeScale (δ n) (z - yn)) := by
      have h1 := hseg 1 ⟨zero_le_one, le_rfl⟩; rw [hsc_zyn]; convert h1 using 2; ext <;> ring
    have hzyn_hi : euclidNorm2D (latticeScale (δ n) (z - yn)) ≤ 2 * L + r + 1 := by
      rw [hsc_zyn]
      have hdec : ((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1, (latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2) =
          (((latticeScale (δ n) z).1 - (latticeScale (δ n) x₀).1) +
            (((latticeScale (δ n) x₀).1 - y.1) + (y.1 - (latticeScale (δ n) yn).1)),
          ((latticeScale (δ n) z).2 - (latticeScale (δ n) x₀).2) +
            (((latticeScale (δ n) x₀).2 - y.2) + (y.2 - (latticeScale (δ n) yn).2))) := by ext <;> ring
      have hx₀y : euclidNorm2D ((latticeScale (δ n) x₀).1 - y.1, (latticeScale (δ n) x₀).2 - y.2) ≤ 2 * L := by
        rw [← euclidNorm2D_euclidIsomInv_sub θ a]
        have huy := (mem_rotSquare_iff θ a L y).mp hy
        unfold euclidNorm2D; refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h1 : |(euclidIsomInv θ a (latticeScale (δ n) x₀)).1 - (euclidIsomInv θ a y).1| ≤ L :=
          abs_le.mpr ⟨by linarith [hux₀.1, huy.2.1], by linarith [hux₀.2.1, huy.1]⟩
        have h2 : |(euclidIsomInv θ a (latticeScale (δ n) x₀)).2 - (euclidIsomInv θ a y).2| ≤ L :=
          abs_le.mpr ⟨by linarith [hux₀.2.2.1, huy.2.2.2], by linarith [hux₀.2.2.2, huy.2.2.1]⟩
        nlinarith [sq_abs ((euclidIsomInv θ a (latticeScale (δ n) x₀)).1 - (euclidIsomInv θ a y).1),
          sq_abs ((euclidIsomInv θ a (latticeScale (δ n) x₀)).2 - (euclidIsomInv θ a y).2),
          sq_le_sq' (by linarith [abs_nonneg ((euclidIsomInv θ a (latticeScale (δ n) x₀)).1 - (euclidIsomInv θ a y).1)]) h1,
          sq_le_sq' (by linarith [abs_nonneg ((euclidIsomInv θ a (latticeScale (δ n) x₀)).2 - (euclidIsomInv θ a y).2)]) h2]
      rw [hdec]
      have h1 := euclidNorm2D_add_le ((latticeScale (δ n) z).1 - (latticeScale (δ n) x₀).1, (latticeScale (δ n) z).2 - (latticeScale (δ n) x₀).2)
        (((latticeScale (δ n) x₀).1 - y.1) + (y.1 - (latticeScale (δ n) yn).1), ((latticeScale (δ n) x₀).2 - y.2) + (y.2 - (latticeScale (δ n) yn).2))
      have h2 := euclidNorm2D_add_le ((latticeScale (δ n) x₀).1 - y.1, (latticeScale (δ n) x₀).2 - y.2)
        (y.1 - (latticeScale (δ n) yn).1, y.2 - (latticeScale (δ n) yn).2)
      nlinarith
    have hterm1 : |freeLatticeGreen (δ n) m (z - yn) - freeGreenR2 m (latticeScale (δ n) (z - yn))| < ε / 3 :=
      hN_ann n (le_of_max_le_left hn) (z - yn) hzyn_lo hzyn_hi
    have hterm2 : |freeGreenR2 m (latticeScale (δ n) (z - yn)) - freeGreenR2 m (p.1 - y.1, p.2 - y.2)| ≤ 3 / 10 * ε := by
      rw [hsc_zyn]
      have hlip := lipschitz_freeGreenR2 hm (show 0 < r / 4 by positivity)
        (x₁ := (p.1 - y.1, p.2 - y.2)) (x₂ := ((latticeScale (δ n) z).1 - (latticeScale (δ n) yn).1, (latticeScale (δ n) z).2 - (latticeScale (δ n) yn).2)) hseg
      exact (hlip.trans (mul_le_mul_of_nonneg_left hdiff_le hK_free)).trans hδ_free
    have hterm3 : |rotSquareHarmonicCorr m θ a L p y - rotSquareHarmonicCorr m θ a L (latticeScale (δ n) z) y| ≤ 1 / 10 * ε := by
      rw [abs_sub_comm]
      have hp_box : let u := euclidIsomInv θ a p; -(r / 2) ≤ u.1 ∧ u.1 ≤ L + r / 2 ∧ -(r / 2) ≤ u.2 ∧ u.2 ≤ L + r / 2 := by
        simpa [p, euclidIsomInv_euclidIsom] using hpu_in_box
      exact ((hH_lip p (latticeScale (δ n) z) hp_box huz_in_box).trans (mul_le_mul_of_nonneg_left hzp_le hK_H)).trans hδ_H
    have hbdy_eq : rotSquareHarmonicCorr m θ a L p y = freeGreenR2 m (p.1 - y.1, p.2 - y.2) :=
      rotSquareHarmonicCorr_boundary hm hL hpu_bdy hy
    have hEz : E z = (freeLatticeGreen (δ n) m (z - yn) - freeGreenR2 m (latticeScale (δ n) (z - yn))) +
        (freeGreenR2 m (latticeScale (δ n) (z - yn)) - freeGreenR2 m (p.1 - y.1, p.2 - y.2)) +
        (rotSquareHarmonicCorr m θ a L p y - rotSquareHarmonicCorr m θ a L (latticeScale (δ n) z) y) := by
      dsimp only [E]; rw [latticeHarmonicCorr_of_notMem (δ n) m hz_not yn, hbdy_eq]; ring
    rw [hEz]
    have htri1 := abs_add_le ((freeLatticeGreen (δ n) m (z - yn) - freeGreenR2 m (latticeScale (δ n) (z - yn))) +
      (freeGreenR2 m (latticeScale (δ n) (z - yn)) - freeGreenR2 m (p.1 - y.1, p.2 - y.2)))
      (rotSquareHarmonicCorr m θ a L p y - rotSquareHarmonicCorr m θ a L (latticeScale (δ n) z) y)
    have htri2 := abs_add_le (freeLatticeGreen (δ n) m (z - yn) - freeGreenR2 m (latticeScale (δ n) (z - yn)))
      (freeGreenR2 m (latticeScale (δ n) (z - yn)) - freeGreenR2 m (p.1 - y.1, p.2 - y.2))
    linarith
  have hmax := discMaxPrinciple_abs hδn hm Λ E hB_bd hF_bd x hx
  exact hmax.trans_lt (max_lt (by linarith) hδ_lap)

/-- Pointwise convergence of the discrete harmonic correction `H_{δ_n,Ω}(⌊x/δ_n⌋, ⌊y/δ_n⌋) → H_Ω(x, y)`
for every `x, y ∈ rotSquare θ a L`. -/
theorem tendsto_latticeHarmonicCorr_rotSquare {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x y : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) (hy : y ∈ rotSquare θ a L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => latticeHarmonicCorr (δ n) m (latticeSites (δ n) (rotSquare θ a L))
        (latticeFloor (δ n) x) (latticeFloor (δ n) y)) atTop
      (nhds (rotSquareHarmonicCorr m θ a L x y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := tendsto_latticeHarmonicCorr_rotSquare_uniform hm hL hy hδ_pos hδ0 (ε / 2) (by positivity)
  obtain ⟨K_H, hK_H, hH_lip⟩ := lipschitz_rotSquareHarmonicCorr hm hL hy
  let rx := rotSquareBoundaryDist θ a L x; have hrx : 0 < rx := rotSquareBoundaryDist_pos_of_mem hx
  let ry := rotSquareBoundaryDist θ a L y; have hry : 0 < ry := rotSquareBoundaryDist_pos_of_mem hy
  let δ₀ : ℝ := min (min (rx / 4) (ry / 4)) (ε / (4 * (K_H + 1)))
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hδ0) δ₀ hδ₀
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hδn : 0 < δ n := hδ_pos n
  have hδ_lt : δ n < δ₀ := by have h := hN₂ n (le_of_max_le_right hn); rwa [Real.dist_eq, sub_zero, abs_of_pos hδn] at h
  have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hxf_dist : euclidNorm2D (x.1 - (latticeScale (δ n) (latticeFloor (δ n) x)).1,
      x.2 - (latticeScale (δ n) (latticeFloor (δ n) x)).2) ≤ Real.sqrt 2 * δ n :=
    euclidNorm2D_sub_latticeScale_floor_le hδn x
  have hfx_in : latticeFloor (δ n) x ∈ latticeSites (δ n) (rotSquare θ a L) := by
    refine (mem_latticeSites hδn (isBounded_rotSquare θ a L)).mpr ?_
    by_contra hout
    have hge := rotSquareBoundaryDist_le_dist_notMem (x := x) hout
    have hsym : euclidNorm2D ((latticeScale (δ n) (latticeFloor (δ n) x)).1 - x.1,
        (latticeScale (δ n) (latticeFloor (δ n) x)).2 - x.2) =
        euclidNorm2D (x.1 - (latticeScale (δ n) (latticeFloor (δ n) x)).1,
          x.2 - (latticeScale (δ n) (latticeFloor (δ n) x)).2) := by unfold euclidNorm2D; congr 1; ring
    have hδrx : δ n < rx / 4 := lt_of_lt_of_le hδ_lt ((min_le_left _ _).trans (min_le_left _ _))
    nlinarith
  have ht1 := hN₁ n (le_of_max_le_left hn) (latticeFloor (δ n) x) hfx_in
  have hux := (mem_rotSquare_iff θ a L x).mp hx
  have hufx := (mem_rotSquare_iff θ a L _).mp ((mem_latticeSites hδn (isBounded_rotSquare θ a L)).mp hfx_in)
  have hbox_x : -(ry / 2) ≤ (euclidIsomInv θ a x).1 ∧ (euclidIsomInv θ a x).1 ≤ L + ry / 2 ∧
      -(ry / 2) ≤ (euclidIsomInv θ a x).2 ∧ (euclidIsomInv θ a x).2 ≤ L + ry / 2 :=
    ⟨by linarith [hux.1], by linarith [hux.2.1], by linarith [hux.2.2.1], by linarith [hux.2.2.2]⟩
  have hbox_fx : -(ry / 2) ≤ (euclidIsomInv θ a (latticeScale (δ n) (latticeFloor (δ n) x))).1 ∧
      (euclidIsomInv θ a (latticeScale (δ n) (latticeFloor (δ n) x))).1 ≤ L + ry / 2 ∧
      -(ry / 2) ≤ (euclidIsomInv θ a (latticeScale (δ n) (latticeFloor (δ n) x))).2 ∧
      (euclidIsomInv θ a (latticeScale (δ n) (latticeFloor (δ n) x))).2 ≤ L + ry / 2 :=
    ⟨by linarith [hufx.1], by linarith [hufx.2.1], by linarith [hufx.2.2.1], by linarith [hufx.2.2.2]⟩
  have ht2 : |rotSquareHarmonicCorr m θ a L (latticeScale (δ n) (latticeFloor (δ n) x)) y -
      rotSquareHarmonicCorr m θ a L x y| < ε / 2 := by
    rw [abs_sub_comm]
    have hlip := hH_lip (latticeScale (δ n) (latticeFloor (δ n) x)) x hbox_fx hbox_x
    have hδ_ε : δ n < ε / (4 * (K_H + 1)) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    calc |rotSquareHarmonicCorr m θ a L x y - rotSquareHarmonicCorr m θ a L (latticeScale (δ n) (latticeFloor (δ n) x)) y|
        ≤ K_H * (Real.sqrt 2 * δ n) := hlip.trans (mul_le_mul_of_nonneg_left hxf_dist hK_H)
      _ ≤ (K_H + 1) * (2 * δ n) := mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
      _ < (K_H + 1) * (2 * (ε / (4 * (K_H + 1)))) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      _ = ε / 2 := by field_simp [(show K_H + 1 ≠ 0 by linarith)]; ring
  rw [Real.dist_eq, show latticeHarmonicCorr (δ n) m (latticeSites (δ n) (rotSquare θ a L)) (latticeFloor (δ n) x) (latticeFloor (δ n) y) -
      rotSquareHarmonicCorr m θ a L x y =
      (latticeHarmonicCorr (δ n) m (latticeSites (δ n) (rotSquare θ a L)) (latticeFloor (δ n) x) (latticeFloor (δ n) y) -
        rotSquareHarmonicCorr m θ a L (latticeScale (δ n) (latticeFloor (δ n) x)) y) +
      (rotSquareHarmonicCorr m θ a L (latticeScale (δ n) (latticeFloor (δ n) x)) y -
        rotSquareHarmonicCorr m θ a L x y) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Pointwise convergence of the discrete Wick shift `δG_{δ_n,Ω}(⌊x/δ_n⌋) → δC_Ω(x)` for every `x ∈ Ω`. -/
theorem tendsto_latticeWickShift_rotSquare {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x : ℝ × ℝ} (hx : x ∈ rotSquare θ a L)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => latticeWickShift (δ n) m (latticeSites (δ n) (rotSquare θ a L)) (latticeFloor (δ n) x))
      atTop (nhds (rotSquareWickShift m θ a L x)) := by
  simp_rw [latticeWickShift_eq_harmonicCorr]; exact tendsto_latticeHarmonicCorr_rotSquare hm hL hx hx hδ_pos hδ0

/-- Pointwise convergence of the discrete Dirichlet Green function `G_{δ_n,Ω}(⌊x/δ_n⌋, ⌊y/δ_n⌋) → C_Ω(x, y)`
for every `x, y ∈ Ω` with `x ≠ y`. -/
theorem tendsto_latticeDirichletGreen_rotSquare {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x y : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) (hy : y ∈ rotSquare θ a L) (hxy : x ≠ y)
    {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => latticeDirichletGreenRegion (δ n) m (rotSquare θ a L)
        (latticeFloor (δ n) x) (latticeFloor (δ n) y)) atTop
      (nhds (rotSquareDirichletGreen m θ a L x y)) := by
  have hu : (x.1 - y.1, x.2 - y.2) ≠ (0, 0) := fun h0 =>
    hxy (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h0)) (sub_eq_zero.mp (congrArg Prod.snd h0)))
  have h1 := tendsto_latticeScale_floor hδ_pos hδ0 x; have h2 := tendsto_latticeScale_floor hδ_pos hδ0 y
  have hz : Tendsto (fun n => latticeScale (δ n) (latticeFloor (δ n) x - latticeFloor (δ n) y))
      atTop (nhds (x.1 - y.1, x.2 - y.2)) :=
    (((continuous_fst.continuousAt.tendsto.comp h1).sub (continuous_fst.continuousAt.tendsto.comp h2)).prodMk_nhds
      ((continuous_snd.continuousAt.tendsto.comp h1).sub (continuous_snd.continuousAt.tendsto.comp h2))).congr
      fun n => by ext <;> simp [latticeScale, mul_sub]
  have hfree := tendsto_freeLatticeGreen_of_tendsto hm hu hδ_pos hδ0 hz
  have hharm := tendsto_latticeHarmonicCorr_rotSquare hm hL hx hy hδ_pos hδ0
  exact (hfree.sub hharm).congr fun n => by
    unfold latticeDirichletGreenRegion latticeHarmonicCorr; ring

theorem rotSquareDirichletGreen_nonneg {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x y : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) (hy : y ∈ rotSquare θ a L) (hxy : x ≠ y) :
    0 ≤ rotSquareDirichletGreen m θ a L x y := by
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ge_of_tendsto (tendsto_latticeDirichletGreen_rotSquare hm hL hx hy hxy hδp hδ0)
    (Eventually.of_forall fun n => latticeDirichletGreen_nonneg (hδp n) hm _ _ _)

theorem rotSquareDirichletGreen_le_free {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x y : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) (hy : y ∈ rotSquare θ a L) :
    rotSquareDirichletGreen m θ a L x y ≤ freeGreenR2 m (x.1 - y.1, x.2 - y.2) := by
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hharm_nn : 0 ≤ rotSquareHarmonicCorr m θ a L x y :=
    ge_of_tendsto (tendsto_latticeHarmonicCorr_rotSquare hm hL hx hy hδp hδ0)
      (Eventually.of_forall fun n => latticeHarmonicCorr_nonneg (hδp n) hm _ _ _)
  unfold rotSquareDirichletGreen; linarith

theorem rotSquareWickShift_nonneg {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) :
    0 ≤ rotSquareWickShift m θ a L x := by
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ge_of_tendsto (tendsto_latticeWickShift_rotSquare hm hL hx hδp hδ0)
    (Eventually.of_forall fun n => latticeWickShift_nonneg (hδp n) hm _ _)

theorem rotSquareWickShift_le_rpow {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {x : ℝ × ℝ} (hx : x ∈ rotSquare θ a L) :
    rotSquareWickShift m θ a L x ≤ (16 * freeGreenLogConst m) * (1 + (rotSquareBoundaryDist θ a L x) ^ (-(1 : ℝ) / 8)) := by
  let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact le_of_tendsto (tendsto_latticeWickShift_rotSquare hm hL hx hδp hδ0)
    (Eventually.of_forall fun n => latticeWickShift_floor_rotSquare_le_rpow (hδp n) hm hx)

/-! ### 2. Headline `L⁴(Ω × Ω)` and `L²(Ω)` Convergence Theorems and Concrete Witness -/

/-- **Headline Theorem 1 (`L⁴(Ω × Ω)` Convergence of Lattice Dirichlet Green Functions on Rotated Squares):**
for any mass `m > 0`, side length `L > 0`, rotation angle `θ`, translation `a`, and lattice spacing
`δ_n → 0⁺`, `G_{δ_n, Ω}(⌊x/δ_n⌋, ⌊y/δ_n⌋) → C_Ω(x, y)` in `L⁴(Ω × Ω)`. -/
theorem tendsto_latticeDirichletGreen_rotSquare_L4 {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => ∫ xy in rotSquare θ a L ×ˢ rotSquare θ a L,
        |latticeDirichletGreenRegion (δ n) m (rotSquare θ a L)
            (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
          rotSquareDirichletGreen m θ a L xy.1 xy.2| ^ 4) atTop (nhds 0) := by
  let Ω := rotSquare θ a L
  have hΩb : Bornology.IsBounded Ω := isBounded_rotSquare θ a L
  have hΩopen : IsOpen Ω := isOpen_rotSquare θ a L
  let C : ℝ := 32 * freeGreenLogConst m
  have hC : 0 < C := by have := freeGreenLogConst_pos m; positivity
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun xy => (2 * C) ^ 4 * (2 + |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2))
  have hΩfin : volume (Ω ×ˢ Ω) ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : ℝ × ℝ)
    refine ne_of_lt (lt_of_le_of_lt (measure_mono (Set.prod_mono hR hR)) ?_)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top
  have hG_int : IntegrableOn G (Ω ×ˢ Ω) volume :=
    ((integrableOn_const hΩfin).add (integrableOn_fst_sub_rpow_neg_half hΩb)).const_mul ((2 * C) ^ 4)
  have hae_ne : ∀ᵐ xy ∂(volume.restrict (Ω ×ˢ Ω)), xy.1.1 ≠ xy.2.1 := by
    have hzero : volume {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = 0 := by
      have hmeas : MeasurableSet {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} :=
        measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)
      have hsec : ∀ x : ℝ × ℝ, Prod.mk x ⁻¹' {xy : (ℝ × ℝ) × (ℝ × ℝ) | xy.1.1 = xy.2.1} = {x.1} ×ˢ Set.univ :=
        fun x => by ext y; simp [eq_comm]
      rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
      simp_rw [hsec, Measure.volume_eq_prod, Measure.prod_prod]; simp
    exact ae_restrict_of_ae (by rw [ae_iff]; simpa using hzero)
  have hmeas_disc : ∀ n, Measurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) =>
      latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2)) := fun n => by
    have hf : Measurable (latticeFloor (δ n)) :=
      (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
    exact (measurable_of_countable (fun p : (ℤ × ℤ) × (ℤ × ℤ) => latticeDirichletGreenRegion (δ n) m Ω p.1 p.2)).comp
      ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))
  have hlim_ae : ∀ᵐ xy ∂(volume.restrict (Ω ×ˢ Ω)), Tendsto (fun n =>
      latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2))
      atTop (nhds (rotSquareDirichletGreen m θ a L xy.1 xy.2)) := by
    filter_upwards [ae_restrict_mem (hΩopen.measurableSet.prod hΩopen.measurableSet), hae_ne] with xy hmem hne
    exact tendsto_latticeDirichletGreen_rotSquare hm hL hmem.1 hmem.2 (fun h => hne (congrArg Prod.fst h)) hδ_pos hδ0
  have hmeas_cont : AEStronglyMeasurable (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => rotSquareDirichletGreen m θ a L xy.1 xy.2)
      (volume.restrict (Ω ×ˢ Ω)) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmeas_disc n).aestronglyMeasurable) hlim_ae
  have hpt : ∀ᵐ xy ∂(volume.restrict (Ω ×ˢ Ω)), Tendsto (fun n =>
      |latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
        rotSquareDirichletGreen m θ a L xy.1 xy.2| ^ 4) atTop (nhds 0) :=
    hlim_ae.mono fun xy hlim => by
      simpa [sub_self, abs_zero] using (hlim.sub_const (rotSquareDirichletGreen m θ a L xy.1 xy.2)).abs.pow 4
  have hdom : ∀ n, ∀ᵐ xy ∂(volume.restrict (Ω ×ˢ Ω)),
      ‖|latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
        rotSquareDirichletGreen m θ a L xy.1 xy.2| ^ 4‖ ≤ G xy := fun n => by
    filter_upwards [ae_restrict_mem (hΩopen.measurableSet.prod hΩopen.measurableSet), hae_ne] with xy hmem hne
    have hxy : xy.1 ≠ xy.2 := fun h => hne (congrArg Prod.fst h)
    have hu : (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2) ≠ (0, 0) := fun h0 => hne (sub_eq_zero.mp (congrArg Prod.fst h0))
    set d := euclidNorm2D (xy.1.1 - xy.2.1, xy.1.2 - xy.2.2)
    have hd_pos : 0 < d := (euclidNorm2D_pos_iff _).mpr hu
    have h1 : latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) ≤
        (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) :=
      (latticeDirichletGreen_le_free (hδ_pos n) hm _ _ _).trans (freeLatticeGreen_floor_le_rpow (hδ_pos n) hm hxy)
    have h2 : rotSquareDirichletGreen m θ a L xy.1 xy.2 ≤ (16 * freeGreenLogConst m) * (1 + d ^ (-(1 : ℝ) / 8)) :=
      (rotSquareDirichletGreen_le_free hm hL hmem.1 hmem.2).trans (freeGreenR2_le_rpow hm hu)
    have habs : |latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
        rotSquareDirichletGreen m θ a L xy.1 xy.2| ≤ C * (1 + d ^ (-(1 : ℝ) / 8)) := by
      have hnn1 : 0 ≤ latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) :=
        latticeDirichletGreen_nonneg (hδ_pos n) hm (latticeSites (δ n) Ω) (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2)
      have hnn2 := rotSquareDirichletGreen_nonneg hm hL hmem.1 hmem.2 hxy
      rw [abs_le]; dsimp only [C]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 4)]
    have hpow4 : (1 + d ^ (-(1 : ℝ) / 8)) ^ 4 ≤ 16 * (1 + d ^ (-(1 : ℝ) / 2)) := by
      have hr4 : (d ^ (-(1 : ℝ) / 8)) ^ 4 = d ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      have hsq : ∀ u : ℝ, 0 ≤ u → (1 + u) ^ 4 ≤ 16 * (1 + u ^ 4) := fun u hu0 => by
        rcases le_total u 1 with h | h
        · have : u ^ 4 ≥ 0 := by positivity
          have : (1 + u) ^ 4 ≤ 16 := (pow_le_pow_left₀ (by linarith) (by linarith : 1 + u ≤ 2) 4).trans_eq (by norm_num)
          linarith
        · have : (1 + u) ^ 4 ≤ (2 * u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          linarith
      exact (hsq _ (Real.rpow_nonneg hd_pos.le _)).trans_eq (by rw [hr4])
    have ha_pos : 0 < |xy.1.1 - xy.2.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have ha_le : |xy.1.1 - xy.2.1| ≤ d := by
      dsimp [d, euclidNorm2D]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (xy.1.2 - xy.2.2)])
    have hd_le_a : d ^ (-(1 : ℝ) / 2) ≤ |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hd_pos.le, Real.rpow_neg ha_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_le_rpow ha_pos.le ha_le (by norm_num))
    calc |latticeDirichletGreenRegion (δ n) m Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
            rotSquareDirichletGreen m θ a L xy.1 xy.2| ^ 4
        ≤ (C * (1 + d ^ (-(1 : ℝ) / 8))) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
      _ = C ^ 4 * (1 + d ^ (-(1 : ℝ) / 8)) ^ 4 := mul_pow _ _ 4
      _ ≤ C ^ 4 * (16 * (1 + d ^ (-(1 : ℝ) / 2))) := mul_le_mul_of_nonneg_left hpow4 (by positivity)
      _ ≤ (2 * C) ^ 4 * (2 + |xy.1.1 - xy.2.1| ^ (-(1 : ℝ) / 2)) := by
          have : C ^ 4 * 16 = (2 * C) ^ 4 := by ring
          nlinarith [pow_pos hC 4]
  simpa using tendsto_integral_of_dominated_convergence G
    (fun n => ((hmeas_disc n).aestronglyMeasurable.sub hmeas_cont).norm.pow 4) hG_int hdom hpt

/-- **Headline Theorem 2 (`L²(Ω)` Convergence of Discrete Wick Shifts on Rotated Squares):**
for any mass `m > 0`, side length `L > 0`, rotation angle `θ`, translation `a`, and lattice spacing
`δ_n → 0⁺`, `δG_{δ_n, Ω}(⌊x/δ_n⌋) → δC_Ω(x)` in `L²(Ω)`. -/
theorem tendsto_latticeWickShift_rotSquare_L2 {m θ : ℝ} {a : ℝ × ℝ} {L : ℝ}
    (hm : 0 < m) (hL : 0 < L) {δ : ℕ → ℝ} (hδ_pos : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun n => ∫ x in rotSquare θ a L,
        |latticeWickShift (δ n) m (latticeSites (δ n) (rotSquare θ a L)) (latticeFloor (δ n) x) -
          rotSquareWickShift m θ a L x| ^ 2) atTop (nhds 0) := by
  let Ω := rotSquare θ a L
  have hΩb : Bornology.IsBounded Ω := isBounded_rotSquare θ a L
  have hΩopen : IsOpen Ω := isOpen_rotSquare θ a L
  let C : ℝ := 32 * freeGreenLogConst m
  have hC : 0 < C := by have := freeGreenLogConst_pos m; positivity
  let G : ℝ × ℝ → ℝ := fun x => (2 * C) ^ 2 * (1 + (rotSquareBoundaryDist θ a L x) ^ (-(1 : ℝ) / 4))
  have hΩfin : volume Ω ≠ ⊤ := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : ℝ × ℝ)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top)
  have hG_int : IntegrableOn G Ω volume :=
    ((integrableOn_const hΩfin).add (integrableOn_rotSquareBoundaryDist_rpow L θ a)).const_mul ((2 * C) ^ 2)
  have hmeas_disc : ∀ n, Measurable (fun x : ℝ × ℝ =>
      latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x)) := fun n => by
    have hf : Measurable (latticeFloor (δ n)) :=
      (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
    exact (measurable_of_countable (latticeWickShift (δ n) m (latticeSites (δ n) Ω))).comp hf
  have hlim_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n =>
      latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x))
      atTop (nhds (rotSquareWickShift m θ a L x)) := by
    filter_upwards [ae_restrict_mem hΩopen.measurableSet] with x hx
    exact tendsto_latticeWickShift_rotSquare hm hL hx hδ_pos hδ0
  have hmeas_cont : AEStronglyMeasurable (fun x : ℝ × ℝ => rotSquareWickShift m θ a L x) (volume.restrict Ω) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hmeas_disc n).aestronglyMeasurable) hlim_ae
  have hpt : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n =>
      |latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x) -
        rotSquareWickShift m θ a L x| ^ 2) atTop (nhds 0) :=
    hlim_ae.mono fun x hlim => by
      simpa [sub_self, abs_zero] using (hlim.sub_const (rotSquareWickShift m θ a L x)).abs.pow 2
  have hdom : ∀ n, ∀ᵐ x ∂(volume.restrict Ω),
      ‖|latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x) -
        rotSquareWickShift m θ a L x| ^ 2‖ ≤ G x := fun n => by
    filter_upwards [ae_restrict_mem hΩopen.measurableSet] with x hx
    set d := rotSquareBoundaryDist θ a L x
    have hd_pos : 0 < d := rotSquareBoundaryDist_pos_of_mem hx
    have h1 := latticeWickShift_floor_rotSquare_le_rpow (hδ_pos n) hm hx
    have h2 := rotSquareWickShift_le_rpow hm hL hx
    have hnn1 := latticeWickShift_nonneg (hδ_pos n) hm (latticeSites (δ n) Ω) (latticeFloor (δ n) x)
    have hnn2 := rotSquareWickShift_nonneg hm hL hx
    have habs : |latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x) -
        rotSquareWickShift m θ a L x| ≤ C * (1 + d ^ (-(1 : ℝ) / 8)) := by
      rw [abs_le]; dsimp only [C]; constructor <;> linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsq : (1 + d ^ (-(1 : ℝ) / 8)) ^ 2 ≤ 2 * (1 + d ^ (-(1 : ℝ) / 4)) := by
      have hr2 : (d ^ (-(1 : ℝ) / 8)) ^ 2 = d ^ (-(1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      nlinarith [sq_nonneg (1 - d ^ (-(1 : ℝ) / 8))]
    calc |latticeWickShift (δ n) m (latticeSites (δ n) Ω) (latticeFloor (δ n) x) -
            rotSquareWickShift m θ a L x| ^ 2
        ≤ (C * (1 + d ^ (-(1 : ℝ) / 8))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = C ^ 2 * (1 + d ^ (-(1 : ℝ) / 8)) ^ 2 := mul_pow _ _ 2
      _ ≤ C ^ 2 * (2 * (1 + d ^ (-(1 : ℝ) / 4))) := mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
      _ ≤ (2 * C) ^ 2 * (1 + d ^ (-(1 : ℝ) / 4)) := by
          have : 0 ≤ 1 + d ^ (-(1 : ℝ) / 4) := by linarith [Real.rpow_nonneg hd_pos.le (-(1 : ℝ) / 4)]
          nlinarith [sq_pos_of_pos hC]
  simpa using tendsto_integral_of_dominated_convergence G
    (fun n => ((hmeas_disc n).aestronglyMeasurable.sub hmeas_cont).norm.pow 2) hG_int hdom hpt

/-- **Non-Vacuous Concrete Witness:** on the tilted rotated square `Ω = rotSquare (π / 4) (0, 0) 2`
with mass `m = 1` and dyadic/harmonic lattice spacings `δ_n = (n + 1)⁻¹`, both `L⁴(Ω × Ω)`
Dirichlet Green function convergence and `L²(Ω)` Wick-shift convergence hold, while the discrete
Dirichlet Green function at an interior site of `rotSquare 0 (0, 0) 2` is strictly positive. -/
theorem rotSquare_dirichletGreen_convergence_witness :
    let δ : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let Ω := rotSquare (Real.pi / 4) (0, 0) 2
    0 < latticeDirichletGreenRegion 1 1 (rotSquare 0 (0, 0) 2) (1, 1) (1, 1) ∧
    Tendsto (fun n => ∫ xy in Ω ×ˢ Ω,
        |latticeDirichletGreenRegion (δ n) 1 Ω (latticeFloor (δ n) xy.1) (latticeFloor (δ n) xy.2) -
          rotSquareDirichletGreen 1 (Real.pi / 4) (0, 0) 2 xy.1 xy.2| ^ 4) atTop (nhds 0) ∧
    Tendsto (fun n => ∫ x in Ω,
        |latticeWickShift (δ n) 1 (latticeSites (δ n) Ω) (latticeFloor (δ n) x) -
          rotSquareWickShift 1 (Real.pi / 4) (0, 0) 2 x| ^ 2) atTop (nhds 0) := by
  intro δ Ω
  have hδp : ∀ n, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ0 : Tendsto δ atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine ⟨?_, tendsto_latticeDirichletGreen_rotSquare_L4 zero_lt_one zero_lt_two hδp hδ0,
    tendsto_latticeWickShift_rotSquare_L2 zero_lt_one zero_lt_two hδp hδ0⟩
  have hmem : (1, 1) ∈ latticeSites 1 (rotSquare 0 (0, 0) 2) := by
    rw [mem_latticeSites zero_lt_one (isBounded_rotSquare 0 (0, 0) 2), mem_rotSquare_iff]
    simp [latticeScale, euclidIsomInv, rot2D, openSquare]
  have hsub : ({(1, 1)} : Finset (ℤ × ℤ)) ⊆ latticeSites 1 (rotSquare 0 (0, 0) 2) :=
    Finset.singleton_subset_iff.mpr hmem
  have hmono := latticeDirichletGreen_mono zero_lt_one zero_lt_one hsub (1, 1) (1, 1)
  have hpos : 0 < latticeDirichletGreen 1 1 {(1, 1)} (1, 1) (1, 1) := by
    unfold latticeDirichletGreen
    have h0 : (4 + (1 : ℝ) ^ 2 * 1 ^ 2)⁻¹ ^ (0 + 1) * walkCount {(1, 1)} 0 (1, 1) (1, 1) ≤
        ∑' n, (4 + (1 : ℝ) ^ 2 * 1 ^ 2)⁻¹ ^ (n + 1) * walkCount {(1, 1)} n (1, 1) (1, 1) :=
      (summable_walkCount_term zero_lt_one zero_lt_one {(1, 1)} (1, 1) (1, 1)).le_tsum 0
        fun n _ => mul_nonneg (by positivity) (walkCount_nonneg _ _ _ _)
    refine lt_of_lt_of_le ?_ h0
    simp [walkCount]; positivity
  exact lt_of_lt_of_le hpos hmono

end

end SymmetryPhysics.QFT2D.Phi42D
