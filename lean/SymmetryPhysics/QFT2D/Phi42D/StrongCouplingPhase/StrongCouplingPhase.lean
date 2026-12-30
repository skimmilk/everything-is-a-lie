/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.InfiniteVolumeSSB

/-!
# Continuum 2D `φ⁴₂` Strong-Coupling `ℤ₂` Spontaneous Symmetry Breaking (Deep-Well Broken Phase)

Master entry point assembling the Glimm–Jaffe–Spencer / Fröhlich–Simon Peierls contour argument
for the continuum 2D Euclidean double-well `φ⁴₂` quantum field theory
`V_σ(φ) = λ ∫ :(φ² - σ²)²: dx` on growing periodic tori `T²_{2^k}` and its subsequential
infinite-volume `ℝ²` continuum limit.

**Scope:** This module proves only the deep-well broken-phase (two-state / long-range-order) side
in the periodic double-well theory along a subsequence of volumes; weak-coupling vacuum uniqueness
is proved separately for the Half-Dirichlet theory (`UnconditionalWeakCouplingNonGaussian.lean`),
and neither `SO(2)` rotation invariance nor infinite-volume Gibbs-state extremality (purity) is
proved here.

1. **Continuum Peierls Contour Suppression (`doubleWell_peierls_bounds`):**
   for `σ ≥ dwSSBThreshold hm hlam`, there is a dyadic cell refinement `M = 2^r` (strictly
   independent of volume `2^k` and with UV cutoff already removed in the continuum) such that
   every dual phase-boundary contour `Γ` has probability `≤ exp (-(1/200) σ² |Γ|)`.
2. **Spontaneous `ℤ₂` Symmetry Breaking and Non-Uniqueness of the Infinite-Volume Vacuum
   (`dwR2SchwingerPlus`, `dwR2SchwingerMinus`, `dwR2SchwingerPlus_ne_minus`):**
   the two subsequential infinite-volume continuum `ℝ²` Schwinger-function families `S_+`, `S_-`
   obtained from the finite-volume measures conditioned on positive/negative spatial-average
   (zero-mode) field (`{0 < ω (0, 0)}` and `{ω (0, 0) < 0}`) are normalized (`S_±^{(0)} = 1`),
   invariant under permutations, `ℝ²` translations, coordinate reflections, and coordinate swap,
   satisfy exact `ℤ₂` flip duality `S_-^{(n)} = (-1)^n S_+^{(n)}`, and satisfy
   `S_+^{(1)}(unitBumpR2) ≥ σ / 4 > 0 > -(σ / 4) ≥ S_-^{(1)}(unitBumpR2)`.
   (Extremality / purity of `S_+` and `S_-` as infinite-volume Gibbs states is not claimed.)
3. **Exact Convex Mixture and Uniform Long-Range Order on the `ℤ₂`-Symmetric Periodic Limit
   (`dwR2SchwingerSym`, `dwR2SchwingerSym_uniform_lro`):**
   `S_{sym}^{(n)} = ½ S_+^{(n)} + ½ S_-^{(n)}` (`S_{sym}^{(1)} = 0`), and there exists a smooth,
   compactly supported, nonnegative unit-integral test function `f₀ : TestFnR2` (`SupportedIn 2`)
   such that `∀ a : ℝ × ℝ, σ² / 8 ≤ S_{sym}^{(2)}(![f₀, f₀.translate a])`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- **Master Theorem — Continuum 2D `φ⁴₂` Deep-Well Broken Phase (`ℤ₂` Spontaneous Symmetry Breaking):**
for every mass `m > 0`, quartic coupling `lam > 0`, and deep-well parameter
`σ ≥ dwSSBThreshold hm hlam` (in particular `2 ≤ σ`), the periodic continuum 2D double-well `φ⁴₂`
theory (along a subsequence of dyadic tori `T²_{2^k}`) exhibits the two-state broken phase (note:
only the deep-well two-state side is proved here; weak-coupling uniqueness is proved separately in
the Half-Dirichlet theory, and neither rotation symmetry nor infinite-volume purity is claimed):
1. Volume-uniform continuum Peierls contour suppression `ℙ(Γ) ≤ exp (-(1/200) σ² |Γ|)` on `T²_{2^k}` (`∀ k ≥ 3`);
2. Two distinct, normalized, permutation-, `ℝ²`-translation-, reflection-, and swap-invariant
   infinite-volume continuum `ℝ²` states `S_+`, `S_-` related by exact `ℤ₂` flip duality
   `S_-^{(n)} = (-1)^n S_+^{(n)}`, with spontaneous magnetization
   `σ / 4 ≤ S_+^{(1)}(unitBumpR2)` and `S_-^{(1)}(unitBumpR2) ≤ -(σ / 4)` (`S_+^{(1)} ≠ S_-^{(1)}`);
3. An exact convex decomposition `S_{sym}^{(n)} = ½ S_+^{(n)} + ½ S_-^{(n)}` (`S_{sym}^{(1)} = 0`)
   of the `ℤ₂`-symmetric periodic continuum limit, carrying uniform long-range order
   `∀ a : ℝ × ℝ, σ² / 8 ≤ S_{sym}^{(2)}(![f₀, f₀.translate a])` for a smooth nonnegative
   unit-integral test function `f₀ : TestFnR2` supported in `[-2, 2]²`. -/
theorem phi4_2d_strong_coupling_phase_transition_master {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    let hσ_res : dwRescaleThreshold hm hlam ≤ σ := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
    let Splus := dwR2SchwingerPlus m hm lam hlam σ hσ_res
    let Sminus := dwR2SchwingerMinus m hm lam hlam σ hσ_res
    let Ssym := dwR2SchwingerSym m hm lam hlam σ hσ_res
    -- (1) Volume-uniform continuum Peierls contour suppression on `T²_{2^k}`
    (∃ r : ℕ, ∀ {k : ℕ}, 3 ≤ k →
      let L : ℕ := 2 ^ k
      let N : ℕ := 2 ^ r * L
      let μ := doubleWellMeasure L (pow2_ge_one k) m hm lam hlam σ
      let φbar : Fin N × Fin N → GFFSample → ℝ :=
        fun p => cellAvgRep N (Nat.mul_pos (Nat.two_pow_pos r) (pow2_ge_one k))
          dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1
      ∀ Γ : Finset (DualEdge N),
        μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
          Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (Γ.card : ℝ))) ∧
    -- (2) Normalization, Euclidean symmetries, and exact `ℤ₂` flip duality of `S_+`, `S_-`, `S_{sym}`
    ((∀ f : Fin 0 → TestFnR2, Splus 0 f = 1 ∧ Sminus 0 f = 1 ∧ Ssym 0 f = 1) ∧
     (∀ (n : ℕ) (p : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2), Splus n (f ∘ p) = Splus n f) ∧
     (∀ (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
       Splus n (fun i => (f i).translate a) = Splus n f ∧
       Sminus n (fun i => (f i).translate a) = Sminus n f ∧
       Ssym n (fun i => (f i).translate a) = Ssym n f) ∧
     (∀ (n : ℕ) (f : Fin n → TestFnR2),
       Splus n (fun i => (f i).reflect1) = Splus n f ∧
       Splus n (fun i => (f i).reflect2) = Splus n f ∧
       Splus n (fun i => (f i).swap) = Splus n f) ∧
     (∀ (n : ℕ) (f : Fin n → TestFnR2), Sminus n f = (-1 : ℝ) ^ n * Splus n f) ∧
     (∀ (n : ℕ) (f : Fin n → TestFnR2), Ssym n f = (1 / 2 : ℝ) * Splus n f + (1 / 2 : ℝ) * Sminus n f) ∧
     (∀ f : Fin 1 → TestFnR2, Ssym 1 f = 0)) ∧
    -- (3) Spontaneous magnetization and non-uniqueness of the infinite-volume vacuum
    (σ / 4 ≤ Splus 1 (fun _ => unitBumpR2) ∧
     Sminus 1 (fun _ => unitBumpR2) ≤ -(σ / 4) ∧
     Splus 1 ≠ Sminus 1) ∧
    -- (4) Uniform long-range order / failure of clustering on the `ℤ₂`-symmetric periodic continuum limit
    (∃ f₀ : TestFnR2, (∀ x : ℝ × ℝ, 0 ≤ f₀.toFun x) ∧ (∫ x : ℝ × ℝ, f₀.toFun x = 1) ∧
      f₀.SupportedIn 2 ∧ ∀ a : ℝ × ℝ, σ ^ 2 / 8 ≤ Ssym 2 ![f₀, f₀.translate a]) := by
  intro hσ_res Splus Sminus Ssym
  have hpeierls : ∃ r : ℕ, ∀ {k : ℕ}, 3 ≤ k →
      let L : ℕ := 2 ^ k
      let N : ℕ := 2 ^ r * L
      let μ := doubleWellMeasure L (pow2_ge_one k) m hm lam hlam σ
      let φbar : Fin N × Fin N → GFFSample → ℝ :=
        fun p => cellAvgRep N (Nat.mul_pos (Nat.two_pow_pos r) (pow2_ge_one k))
          dwRescaleMass dwRescaleMass_pos p.1.1 p.2.1
      ∀ Γ : Finset (DualEdge N),
        μ.real {ω | ∀ e ∈ Γ, φbar e.cellA ω * φbar e.cellB ω ≤ 0} ≤
          Real.exp (-(1 / 200 : ℝ) * σ ^ 2 * (Γ.card : ℝ)) := by
    have hσ_p : Classical.choose (doubleWell_peierls_bounds hm hlam) ≤ σ :=
      ((le_max_right (dwRescaleThreshold hm hlam) _).trans (le_max_left _ _)).trans hσ
    obtain ⟨r, _, hspec⟩ := (Classical.choose_spec (doubleWell_peierls_bounds hm hlam)).2 hσ_p
    exact ⟨r, fun hk => (hspec hk).1⟩
  refine ⟨hpeierls, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f
    exact ⟨dwR2SchwingerPlus_zero m hm lam hlam σ hσ_res f,
           dwR2SchwingerMinus_zero m hm lam hlam σ hσ_res f,
           dwR2SchwingerSym_zero m hm lam hlam σ hσ_res f⟩
  · intro n p f; exact dwR2SchwingerPlus_perm m hm lam hlam σ hσ_res p f
  · intro a n f
    exact ⟨dwR2SchwingerPlus_translate m hm lam hlam σ hσ_res a f,
           dwR2SchwingerMinus_translate m hm lam hlam σ hσ_res a f,
           dwR2SchwingerSym_translate m hm lam hlam σ hσ_res a f⟩
  · intro n f
    exact ⟨dwR2SchwingerPlus_reflect1 m hm lam hlam σ hσ_res f,
           dwR2SchwingerPlus_reflect2 m hm lam hlam σ hσ_res f,
           dwR2SchwingerPlus_swap m hm lam hlam σ hσ_res f⟩
  · intro n f; exact dwR2SchwingerMinus_eq_neg_pow_plus m hm lam hlam σ hσ_res n f
  · intro n f; exact dwR2SchwingerSym_eq_half_plus_minus m hm lam hlam σ hσ_res n f
  · intro f; exact dwR2SchwingerSym_one_eq_zero m hm lam hlam σ hσ_res f
  · exact ⟨dwR2SchwingerPlus_unitBump_ge hm hlam hσ,
           dwR2SchwingerMinus_unitBump_le hm hlam hσ,
           dwR2SchwingerPlus_ne_minus hm hlam hσ⟩
  · exact dwR2SchwingerSym_uniform_lro hm hlam hσ

/-- **Non-Vacuous Sanity Check (`m = 1, lam = 1`):** instantiates the master theorem at unit mass
and coupling, exhibiting explicit strictly positive spontaneous magnetization (`≥ 1/2`),
distinct infinite-volume states (`S_+^{(1)} ≠ S_-^{(1)}`), and strictly positive uniform
long-range order (`≥ 1/2`) at all separations `a ∈ ℝ²`. -/
theorem phi4_2d_strong_coupling_phase_transition_witness :
    ∃ (σ : ℝ) (hσ : dwRescaleThreshold zero_lt_one zero_lt_one ≤ σ),
      2 ≤ σ ∧
      (1 / 2 : ℝ) ≤ dwR2SchwingerPlus 1 zero_lt_one 1 zero_lt_one σ hσ 1 (fun _ => unitBumpR2) ∧
      dwR2SchwingerMinus 1 zero_lt_one 1 zero_lt_one σ hσ 1 (fun _ => unitBumpR2) ≤ -(1 / 2 : ℝ) ∧
      dwR2SchwingerPlus 1 zero_lt_one 1 zero_lt_one σ hσ 1 ≠
        dwR2SchwingerMinus 1 zero_lt_one 1 zero_lt_one σ hσ 1 ∧
      ∃ f₀ : TestFnR2, (∀ x : ℝ × ℝ, 0 ≤ f₀.toFun x) ∧ (∫ x : ℝ × ℝ, f₀.toFun x = 1) ∧
        f₀.SupportedIn 2 ∧
        ∀ a : ℝ × ℝ, (1 / 2 : ℝ) ≤
          dwR2SchwingerSym 1 zero_lt_one 1 zero_lt_one σ hσ 2 ![f₀, f₀.translate a] := by
  let σ : ℝ := dwSSBThreshold zero_lt_one zero_lt_one
  have hσ2 : 2 ≤ σ := dwSSBThreshold_ge_two zero_lt_one zero_lt_one
  have hσ_res : dwRescaleThreshold zero_lt_one zero_lt_one ≤ σ := dwSSBThreshold_ge_rescale zero_lt_one zero_lt_one
  obtain ⟨_, _, ⟨hmag_p, hmag_m, hne⟩, ⟨f₀, hf0_nn, hf0_int, hf0_supp, hlro⟩⟩ :=
    phi4_2d_strong_coupling_phase_transition_master zero_lt_one zero_lt_one (le_refl σ)
  refine ⟨σ, hσ_res, hσ2, by linarith, by linarith, hne, f₀, hf0_nn, hf0_int, hf0_supp, fun a => ?_⟩
  have hsq : (4 : ℝ) ≤ σ ^ 2 := by nlinarith
  linarith [hlro a]

end
