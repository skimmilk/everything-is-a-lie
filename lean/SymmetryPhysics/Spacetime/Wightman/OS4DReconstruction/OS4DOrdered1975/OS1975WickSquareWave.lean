/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareLaplace
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareSymm
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareComb

/-!
# Fock-Space Wave Functions and Rapid Momentum Decay for the 4D Wick Square `:φ²:`

For each strictly time-ordered positive-time word `w : OrderedOSWord` (length `n`) and each
cross-line multiplicity `r : ℕ`, defines the `r`-particle on-shell wave function
`wickSquareWave m w r : (Fin r → Fin 3 → ℝ) → ℂ` as the sum over all partial loop-free diagrams
`D : PartialLFDiagram n r` of the internal-propagator-weighted Laplace–Fourier integral.

Proves a simultaneous short-distance / `t = 0⁺` Taylor vanishing bound of order `2 n + 6 r`
yielding uniform domination by `C · (∏_{k, μ} (1 + |x k μ|)⁻²) · (∏_j ω_m(p_j)⁻⁶)`, which
immediately gives both joint `L¹` integrability (for Fubini) and `L²((onShellMeasure m)^{\otimes r})`
integrability of `wickSquareWave m w r`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-! ### Section 1: Internal Propagator Kernel and `r`-Particle Wave Functions -/

/-- Internal propagator product for a partial loop-free diagram `D : PartialLFDiagram n r`. -/
def intWickKernel (m : ℝ) {n r : ℕ} (D : PartialLFDiagram n r) (x : Fin n → Momentum) : ℝ :=
  ∏ e ∈ intPairsOf D, heatKernelProp4D m (x e.1 - x (D.inv e).1)

lemma intWickKernel_nonneg (m : ℝ) {n r : ℕ} (D : PartialLFDiagram n r) (x : Fin n → Momentum) :
    0 ≤ intWickKernel m D x :=
  Finset.prod_nonneg fun _ _ => heatKernelProp4D_nonneg m _

/-- Laplace–Fourier phase factor for the `r` external legs of `D : PartialLFDiagram n r`. -/
def crossPhase (m : ℝ) {n r : ℕ} (D : PartialLFDiagram n r) (x : Fin n → Momentum)
    (p : Fin r → Fin 3 → ℝ) : ℂ :=
  ∏ j : Fin r,
    ((Real.exp (-omegaMass m (p j) * x (D.emb j).1 0) : ℝ) : ℂ) *
      Complex.exp (-I * ((p j 0 * x (D.emb j).1 1 + p j 1 * x (D.emb j).1 2 +
        p j 2 * x (D.emb j).1 3 : ℝ) : ℂ))

/-- Single-diagram `r`-particle wave function `Ψ_D(w)(p)` on `(ℝ³)^r`. -/
def wickSquareWavePart (m : ℝ) (w : OrderedOSWord) {r : ℕ} (D : PartialLFDiagram w.1.length r)
    (p : Fin r → Fin 3 → ℝ) : ℂ :=
  ∫ x : Fin w.1.length → Momentum,
    prodSchwartz (fun k : Fin w.1.length => (w.1[k.1]).1) x *
      (intWickKernel m D x : ℂ) * crossPhase m D x p

/-- Full `r`-particle Fock-space wave function `Ψ_r(w)(p) = ∑_D Ψ_D(w)(p)`. -/
def wickSquareWave (m : ℝ) (w : OrderedOSWord) (r : ℕ) (p : Fin r → Fin 3 → ℝ) : ℂ :=
  ∑ D : PartialLFDiagram w.1.length r, wickSquareWavePart m w D p

lemma card_intPairsOf_le {n r : ℕ} (D : PartialLFDiagram n r) : (intPairsOf D).card ≤ n := by
  let sL : Finset (Fin n × Fin 2) := intPairsOf D
  let sR : Finset (Fin n × Fin 2) := sL.image D.inv
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun e heL heR => by
    obtain ⟨a, haL, rfl⟩ := Finset.mem_image.mp heR
    have h1 : (D.inv a).1 < (D.inv (D.inv a)).1 := (Finset.mem_filter.mp heL).2
    rw [D.inv_invol a] at h1
    exact lt_asymm (Finset.mem_filter.mp haL).2 h1
  have hcard : (sL ∪ sR).card ≤ (Finset.univ : Finset (Fin n × Fin 2)).card := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ D.inv.injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  dsimp only [sL] at hcard; omega

/-! ### Section 2: Elementary Exponential Decay and `t = 0⁺` Boundary Vanishing -/

lemma exp_neg_le_720_div_pow_six {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ 720 * u⁻¹ ^ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg hu.le 7
  have hterm : u ^ 6 / (Nat.factorial 6 : ℝ) ≤ ∑ k ∈ Finset.range 7, u ^ k / (Nat.factorial k : ℝ) :=
    Finset.single_le_sum (f := fun k => u ^ k / (Nat.factorial k : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  have hge : u ^ 6 / 720 ≤ Real.exp u := by
    have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [hfac] at hterm; exact hterm.trans hsum
  rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  have hge2 : u ^ 6 ≤ 720 * Real.exp u := by
    have h1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 720)).mp hge
    linarith
  calc (1 : ℝ) = u ^ 6 / u ^ 6 := (div_self (by positivity)).symm
    _ ≤ (720 * Real.exp u) / u ^ 6 := div_le_div_of_nonneg_right hge2 (by positivity)
    _ = 720 / u ^ 6 * Real.exp u := by ring

/-- Every iterated Fréchet derivative of `prodSchwartz w` vanishes at any configuration `x₀`
whose first time coordinate satisfies `x₀ 0 0 = 0`. -/
lemma iteratedFDeriv_orderedWord_zero_at_t0 (w : OrderedOSWord) (hn : 0 < w.1.length)
    (x₀ : Fin w.1.length → Momentum) (ht0 : x₀ ⟨0, hn⟩ 0 = 0) (k : ℕ) :
    iteratedFDeriv ℝ k (⇑(prodSchwartz fun i : Fin w.1.length => (w.1[i.1]).1)) x₀ = 0 := by
  set Φ : SchwartzConfig w.1.length := prodSchwartz fun i : Fin w.1.length => (w.1[i.1]).1
  let U : Set (Fin w.1.length → Momentum) := {y : Fin w.1.length → Momentum | y ⟨0, hn⟩ 0 < 0}
  have hU_open : IsOpen U := isOpen_lt ((continuous_apply 0).comp (continuous_apply (⟨0, hn⟩ : Fin w.1.length))) continuous_const
  have hzero_on_U : ∀ y ∈ U, Φ y = 0 := fun y hy => by
    have hnot : ¬ IsStrictlyOrderedPos y := fun hc => not_lt.mpr (hc.1 ⟨0, hn⟩).le hy
    exact w.2 y hnot
  let γ : ℝ → (Fin w.1.length → Momentum) := fun ε =>
    Function.update x₀ ⟨0, hn⟩ (Function.update (x₀ ⟨0, hn⟩) 0 (-ε))
  have hγ_mem (ε : ℝ) (hε : 0 < ε) : γ ε ∈ U := by
    change (Function.update x₀ ⟨0, hn⟩ (Function.update (x₀ ⟨0, hn⟩) 0 (-ε))) ⟨0, hn⟩ 0 < 0
    simp; linarith
  have hγ_zero (ε : ℝ) (hε : 0 < ε) : iteratedFDeriv ℝ k (⇑Φ) (γ ε) = 0 := by
    have hev : (⇑Φ) =ᶠ[𝓝 (γ ε)] (fun _ => (0 : ℂ)) :=
      Filter.eventually_of_mem (hU_open.mem_nhds (hγ_mem ε hε)) fun y hy => hzero_on_U y hy
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
  have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
    have hcont : Continuous γ := by
      refine continuous_pi fun i => ?_
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        have heq : (fun ε => γ ε ⟨0, hn⟩) = fun ε => Function.update (x₀ ⟨0, hn⟩) 0 (-ε) :=
          funext fun ε => Function.update_self _ _ _
        rw [heq]
        refine continuous_pi fun μ => ?_
        by_cases hμ : μ = 0
        · subst hμ
          have heq2 : (fun ε : ℝ => Function.update (x₀ ⟨0, hn⟩) 0 (-ε) 0) = fun ε => -ε :=
            funext fun ε => Function.update_self _ _ _
          rw [heq2]; exact continuous_neg
        · have heq2 : (fun ε : ℝ => Function.update (x₀ ⟨0, hn⟩) 0 (-ε) μ) = fun _ => x₀ ⟨0, hn⟩ μ :=
            funext fun ε => Function.update_of_ne hμ _ _
          rw [heq2]; exact continuous_const
      · have heq : (fun ε => γ ε i) = fun _ => x₀ i := funext fun ε => Function.update_of_ne hi _ _
        rw [heq]; exact continuous_const
    have hγ0 : γ 0 = x₀ := by
      ext i μ; by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp only [γ, Function.update_self]
        by_cases hμ : μ = 0
        · subst hμ; simp [ht0]
        · simp [Function.update_of_ne hμ]
      · simp [γ, Function.update_of_ne hi]
    rw [← hγ0]; exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcont_d : Continuous (iteratedFDeriv ℝ k (⇑Φ)) :=
    (Φ.smooth ⊤).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  have ht1 : Tendsto (fun ε => iteratedFDeriv ℝ k (⇑Φ) (γ ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (iteratedFDeriv ℝ k (⇑Φ) x₀)) := (hcont_d.tendsto x₀).comp hγ_tend
  have ht2 : Tendsto (fun ε => iteratedFDeriv ℝ k (⇑Φ) (γ ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => (hγ_zero ε hε).symm)
  exact tendsto_nhds_unique ht1 ht2

/-! ### Section 3: Simultaneous Coincidence & `t = 0⁺` Decay Bound and `L²` Integrability -/

private lemma seminorm_le_sum_Iic_wave {n : ℕ} (Φ : SchwartzConfig n) (N k l : ℕ) (hk : k ≤ N) (hl : l ≤ N) :
    SchwartzMap.seminorm ℂ k l Φ ≤
      ∑ p ∈ Finset.Iic N ×ˢ Finset.Iic N, SchwartzMap.seminorm ℂ p.1 p.2 Φ := by
  let sn : ℕ × ℕ → ℝ := fun p => SchwartzMap.seminorm ℂ p.1 p.2 Φ
  change sn (k, l) ≤ ∑ p ∈ Finset.Iic N ×ˢ Finset.Iic N, sn p
  exact Finset.single_le_sum (f := sn) (fun _ _ => apply_nonneg _ _)
    (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hk, Finset.mem_Iic.mpr hl⟩)

/-- **Uniform Domination Bound for `wickSquareWavePart`:**
Simultaneously cancels all internal `|x_i - x_j|⁻²` singularities AND extracts `∏_j ω_m(p_j)⁻⁶`
momentum decay via order-`(2 n + 6 r)` 1D Taylor vanishing on `OrderedOSWord`. -/
theorem norm_wickSquareWavePart_integrand_le {m : ℝ} (hm : 0 < m) (w : OrderedOSWord) {r : ℕ}
    (D : PartialLFDiagram w.1.length r) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Fin w.1.length → Momentum) (p : Fin r → Fin 3 → ℝ),
        ‖prodSchwartz (fun k : Fin w.1.length => (w.1[k.1]).1) x *
            (intWickKernel m D x : ℂ) * crossPhase m D x p‖ ≤
          C * (∏ k : Fin w.1.length, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) *
            ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by
  let n : ℕ := w.1.length
  let Φ : SchwartzConfig n := prodSchwartz (fun k : Fin n => (w.1[k.1]).1)
  have hΦ_s0 : Φ ∈ ZeroAtCoincidences n := orderedPositiveSupport_le_zeroAtCoincidences n w.2
  let K : ℕ := 2 * n + 6 * r
  let N_ord : ℕ := max (8 * n) K
  let S : ℝ := ∑ p ∈ Finset.Iic N_ord ×ˢ Finset.Iic N_ord, SchwartzMap.seminorm ℂ p.1 p.2 Φ
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hS_ge (k l : ℕ) (hk : k ≤ N_ord) (hl : l ≤ N_ord) : SchwartzMap.seminorm ℂ k l Φ ≤ S :=
    seminorm_le_sum_Iic_wave Φ N_ord k l hk hl
  refine ⟨2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ r * S, by positivity, fun x p => ?_⟩
  change ‖Φ x * (intWickKernel m D x : ℂ) * crossPhase m D x p‖ ≤
    (2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ r * S) *
      (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) *
      ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6
  by_cases hcone : IsStrictlyOrderedPos x
  · have hdecay_prod (y : Fin n → Momentum) :
        (∏ k : Fin n, ∏ μ : Fin 4, (1 + |y k μ|) ^ 2) ≤ (1 + ‖y‖) ^ (8 * n) := by
      calc ∏ k : Fin n, ∏ μ : Fin 4, (1 + |y k μ|) ^ 2
          ≤ ∏ _k : Fin n, ∏ _μ : Fin 4, (1 + ‖y‖) ^ 2 :=
            Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun k _ =>
              Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
                pow_le_pow_left₀ (by positivity) (by
                  have h1 : |y k μ| ≤ ‖y‖ :=
                    le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y k) μ) (norm_le_pi_norm y k)
                  linarith) 2
        _ = (1 + ‖y‖) ^ (8 * n) := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have hpow8 (u : ℝ) (hu : 0 ≤ u) : (1 + u) ^ (8 * n) ≤ (2 : ℝ) ^ (8 * n) * (1 + u ^ (8 * n)) := by
      by_cases h1 : u ≤ 1
      · have hle : (1 + u) ^ (8 * n) ≤ (2 : ℝ) ^ (8 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
        have hnn : 0 ≤ (2 : ℝ) ^ (8 * n) * u ^ (8 * n) := by positivity
        linarith
      · push Not at h1
        have hle : (1 + u) ^ (8 * n) ≤ (2 * u) ^ (8 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
        rw [mul_pow] at hle
        have hnn : 0 ≤ (2 : ℝ) ^ (8 * n) := by positivity
        linarith
    have hinv_pos : 0 < ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2 :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
    have hinv_eq : (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) =
        (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2)⁻¹ := by
      simp only [inv_pow, Finset.prod_inv_distrib]
    by_cases hn0 : n = 0
    · have hr0 : r = 0 := by
        by_contra hne
        have hlt := (D.emb ⟨0, Nat.pos_of_ne_zero hne⟩).1.isLt
        omega
      subst hr0
      have hK1 : intWickKernel m D x = 1 := by
        unfold intWickKernel
        have hempty : intPairsOf D = ∅ := by ext e; exact absurd e.1.isLt (by omega)
        rw [hempty, Finset.prod_empty]
      have hP1 : crossPhase m D x p = 1 := by unfold crossPhase; simp
      rw [hK1, hP1, Complex.ofReal_one, mul_one, mul_one]
      have hs0 : ‖Φ x‖ ≤ S :=
        le_trans (by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Φ x)
          (hS_ge 0 0 (Nat.zero_le _) (Nat.zero_le _))
      have hprod1 : (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) = 1 :=
        Finset.prod_eq_one fun k _ => absurd k.isLt (by omega)
      rw [hprod1, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_one]
      have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ 0 := by
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (16 * n) := one_le_pow₀ (by norm_num)
        simp only [pow_zero, mul_one]; linarith
      nlinarith [hs0, hS_nn]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    -- Every vertex time satisfies `x 0 0 ≤ x k 0` and all pairs are distinct!
    have hx_time_ge (k : Fin n) : x ⟨0, hn_pos⟩ 0 ≤ x k 0 := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · have : k = ⟨0, hn_pos⟩ := Fin.ext hk0; rw [this]
      · exact (hcone.2 ⟨0, hn_pos⟩ k (Fin.mk_lt_mk.mpr hk_pos)).le
    have hcoinc : ∀ i j : Fin n, i ≠ j → x i ≠ x j := fun i j hij heq => by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (hcone.2 i j hlt).ne (congrFun heq 0)
      · exact (hcone.2 j i hlt).ne (congrFun heq.symm 0)
    -- Define `δ = min (x 0 0) (min_{i ≠ j} ‖x i - x j‖_E)` (or `x 0 0` when `n = 1`) and witness `x₀`!
    have hex_x0 : ∃ δ : ℝ, 0 < δ ∧
        (δ ≤ x ⟨0, hn_pos⟩ 0) ∧
        (∀ i j : Fin n, i ≠ j → δ ^ 2 ≤ eucNormSq (x i - x j)) ∧
        (∃ x₀ : Fin n → Momentum, ‖x - x₀‖ ≤ δ ∧ ∀ q : ℕ, iteratedFDeriv ℝ q (⇑Φ) x₀ = 0) := by
      let δ_t : ℝ := x ⟨0, hn_pos⟩ 0
      have hδt_pos : 0 < δ_t := hcone.1 ⟨0, hn_pos⟩
      let x0_t : Fin n → Momentum := Function.update x ⟨0, hn_pos⟩ (Function.update (x ⟨0, hn_pos⟩) 0 0)
      have hx0t_norm : ‖x - x0_t‖ ≤ δ_t := by
        refine (pi_norm_le_iff_of_nonneg hδt_pos.le).mpr fun k => ?_
        by_cases hk : k = ⟨0, hn_pos⟩
        · subst hk
          refine (pi_norm_le_iff_of_nonneg hδt_pos.le).mpr fun μ => ?_
          by_cases hμ : μ = 0
          · subst hμ
            simp only [Pi.sub_apply, x0_t, Function.update_self, sub_zero, Real.norm_eq_abs]
            exact (abs_of_pos hδt_pos).le
          · simp [x0_t, Function.update_self, Function.update_of_ne hμ, hδt_pos.le]
        · simp [x0_t, Function.update_of_ne hk, hδt_pos.le]
      have hx0t_van (q : ℕ) : iteratedFDeriv ℝ q (⇑Φ) x0_t = 0 :=
        iteratedFDeriv_orderedWord_zero_at_t0 w hn_pos x0_t (by simp [x0_t]) q
      let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
      by_cases hoff : offDiag.Nonempty
      · obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hmin⟩ := offDiag.exists_min_image (fun p => eucNormSq (x p.1 - x p.2)) hoff
        have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hij₀_mem).2
        let δ_c : ℝ := Real.sqrt (eucNormSq (x i₀ - x j₀))
        have hδc_pos : 0 < δ_c := Real.sqrt_pos.mpr (eucNormSq_pos_of_ne_zero (sub_ne_zero.mpr (hcoinc i₀ j₀ hij₀)))
        have hδc_sq : δ_c ^ 2 = eucNormSq (x i₀ - x j₀) := Real.sq_sqrt (eucNormSq_pos_of_ne_zero (sub_ne_zero.mpr (hcoinc i₀ j₀ hij₀))).le
        by_cases hle : δ_t ≤ δ_c
        · refine ⟨δ_t, hδt_pos, le_rfl, fun i j hij => ?_, x0_t, hx0t_norm, hx0t_van⟩
          calc δ_t ^ 2 ≤ δ_c ^ 2 := pow_le_pow_left₀ hδt_pos.le hle 2
            _ = eucNormSq (x i₀ - x j₀) := hδc_sq
            _ ≤ eucNormSq (x i - x j) := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
        · push Not at hle
          let x0_c : Fin n → Momentum := Function.update x j₀ (x i₀)
          have hx0c_norm : ‖x - x0_c‖ ≤ δ_c := by
            refine (pi_norm_le_iff_of_nonneg hδc_pos.le).mpr fun k => ?_
            by_cases hkj : k = j₀
            · subst hkj; simp only [Pi.sub_apply, x0_c, Function.update_self]
              rw [norm_sub_rev]; exact Real.le_sqrt_of_sq_le (norm_sq_le_eucNormSq (x i₀ - x k))
            · simp [x0_c, Function.update_of_ne hkj, hδc_pos.le]
          refine ⟨δ_c, hδc_pos, hle.le, fun i j hij => ?_, x0_c, hx0c_norm, fun q =>
            hΦ_s0 i₀ j₀ hij₀ x0_c (by simp [x0_c, Function.update_self, Function.update_of_ne hij₀]) q⟩
          rw [hδc_sq]; exact hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
      · refine ⟨δ_t, hδt_pos, le_rfl, fun i j hij => False.elim (hoff ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩),
          x0_t, hx0t_norm, hx0t_van⟩
    obtain ⟨δ, hδ_pos, hδ_t, hδ_c, x₀, hx0_norm, hx0_van⟩ := hex_x0
    let δ1 : ℝ := min δ 1
    have hδ1_pos : 0 < δ1 := lt_min hδ_pos zero_lt_one
    have hδ1_le1 : δ1 ≤ 1 := min_le_right _ _
    have hδ1_inv_ge1 : 1 ≤ δ1⁻¹ := one_le_inv₀ hδ1_pos |>.mpr hδ1_le1
    -- Internal kernel bound: `intWickKernel m D x ≤ δ1⁻¹ ^ (2 * n)`
    have hker_le : intWickKernel m D x ≤ δ1⁻¹ ^ (2 * n) := by
      have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have h1 : intWickKernel m D x ≤ (δ1 ^ 2)⁻¹ ^ (intPairsOf D).card := by
        unfold intWickKernel
        conv_rhs => rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => heatKernelProp4D_nonneg m _) fun e he => ?_
        have hne_idx : e.1 ≠ (D.inv e).1 := (D.inv_loopfree e (not_mem_range_of_mem_intPairsOf D he)).symm
        have hne : x e.1 - x (D.inv e).1 ≠ 0 := sub_ne_zero.mpr (hcoinc e.1 (D.inv e).1 hne_idx)
        have hsq : δ1 ^ 2 ≤ 4 * Real.pi ^ 2 * eucNormSq (x e.1 - x (D.inv e).1) := by
          have h1' : δ1 ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hδ1_pos.le (min_le_left _ _) 2
          have h2' : δ ^ 2 ≤ eucNormSq (x e.1 - x (D.inv e).1) := hδ_c e.1 (D.inv e).1 hne_idx
          nlinarith [sq_pos_of_pos hδ1_pos]
        exact (heatKernelProp4D_le_inv_sq m hne).trans (inv_anti₀ (sq_pos_of_pos hδ1_pos) hsq)
      refine h1.trans ?_
      rw [inv_pow, ← pow_mul, ← inv_pow]
      exact pow_le_pow_right₀ hδ1_inv_ge1 (by have := card_intPairsOf_le D; omega)
    -- Cross phase bound: `‖crossPhase m D x p‖ ≤ 720^r * δ1⁻¹ ^ (6 * r) * ∏ j, (omegaMass m (p j))⁻¹ ^ 6`
    have hphase_le : ‖crossPhase m D x p‖ ≤
        (720 : ℝ) ^ r * δ1⁻¹ ^ (6 * r) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by
      unfold crossPhase; rw [norm_prod]
      have hfac (j : Fin r) :
          ‖((Real.exp (-omegaMass m (p j) * x (D.emb j).1 0) : ℝ) : ℂ) *
              Complex.exp (-I * ((p j 0 * x (D.emb j).1 1 + p j 1 * x (D.emb j).1 2 +
                p j 2 * x (D.emb j).1 3 : ℝ) : ℂ))‖ ≤
            720 * δ1⁻¹ ^ 6 * (omegaMass m (p j))⁻¹ ^ 6 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show -I * ((p j 0 * x (D.emb j).1 1 + p j 1 * x (D.emb j).1 2 + p j 2 * x (D.emb j).1 3 : ℝ) : ℂ) =
            ((-(p j 0 * x (D.emb j).1 1 + p j 1 * x (D.emb j).1 2 + p j 2 * x (D.emb j).1 3) : ℝ) : ℂ) * I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        have hω : 0 < omegaMass m (p j) := massShellEnergy_pos hm (p j)
        have ht_ge : δ1 ≤ x (D.emb j).1 0 := (min_le_left _ _).trans (hδ_t.trans (hx_time_ge (D.emb j).1))
        have ht_pos : 0 < x (D.emb j).1 0 := lt_of_lt_of_le hδ1_pos ht_ge
        have h1 := exp_neg_le_720_div_pow_six (mul_pos hω ht_pos)
        rw [← neg_mul] at h1
        refine h1.trans ?_
        rw [mul_inv, mul_pow]
        have hinv_t : (x (D.emb j).1 0)⁻¹ ^ 6 ≤ δ1⁻¹ ^ 6 :=
          pow_le_pow_left₀ (by positivity) (inv_anti₀ hδ1_pos ht_ge) 6
        have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_t (by positivity : 0 ≤ (omegaMass m (p j))⁻¹ ^ 6))
          (by norm_num : (0 : ℝ) ≤ 720)
        linarith
      refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hfac j).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, ← pow_mul]
    -- Combine `‖Φ x‖` (with Taylor when `δ ≤ 1` and directly when `1 < δ`) with `hker_le` and `hphase_le`!
    have hΦ_bd : ‖Φ x‖ * δ1⁻¹ ^ K * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2 ≤
        2 * (2 : ℝ) ^ (16 * n) * S := by
      by_cases hδ_le : δ ≤ 1
      · have hδ1_eq : δ1 = δ := min_eq_left hδ_le
        have hxt_norm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
            1 + ‖x‖ ≤ 2 * (1 + ‖x₀ + t • (x - x₀)‖) := by
          have h1 : ‖x - x₀‖ ≤ 1 := hx0_norm.trans hδ_le
          have hdecomp : x = (x₀ + t • (x - x₀)) + (1 - t) • (x - x₀) := by ext k μ; simp; ring
          have h2 : ‖x‖ ≤ ‖x₀ + t • (x - x₀)‖ + 1 :=
            calc ‖x‖ = ‖(x₀ + t • (x - x₀)) + (1 - t) • (x - x₀)‖ := congrArg norm hdecomp
              _ ≤ ‖x₀ + t • (x - x₀)‖ + ‖(1 - t) • (x - x₀)‖ := norm_add_le _ _
              _ = ‖x₀ + t • (x - x₀)‖ + |1 - t| * ‖x - x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
              _ ≤ ‖x₀ + t • (x - x₀)‖ + 1 * 1 :=
                  add_le_add le_rfl (mul_le_mul (by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]) h1
                    (norm_nonneg _) zero_le_one)
              _ = ‖x₀ + t • (x - x₀)‖ + 1 := by rw [mul_one]
          linarith [norm_nonneg (x₀ + t • (x - x₀))]
        let M_tay : ℝ := 2 * (2 : ℝ) ^ (16 * n) * S / (1 + ‖x‖) ^ (8 * n)
        have hM_nn : 0 ≤ M_tay := by dsimp [M_tay]; positivity
        have hbd_tay (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
            ‖iteratedFDeriv ℝ K (⇑Φ) (x₀ + t • (x - x₀))‖ ≤ M_tay := by
          set xt := x₀ + t • (x - x₀)
          have hden_pos : 0 < (1 + ‖x‖) ^ (8 * n) := by positivity
          dsimp only [M_tay]; rw [le_div_iff₀ hden_pos]
          have hscale : (1 + ‖x‖) ^ (8 * n) ≤ (2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n)) := by
            calc (1 + ‖x‖) ^ (8 * n) ≤ (2 * (1 + ‖xt‖)) ^ (8 * n) :=
                  pow_le_pow_left₀ (by positivity) (hxt_norm t ht) _
              _ = (2 : ℝ) ^ (8 * n) * (1 + ‖xt‖) ^ (8 * n) := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ (8 * n) * ((2 : ℝ) ^ (8 * n) * (1 + ‖xt‖ ^ (8 * n))) :=
                  mul_le_mul_of_nonneg_left (hpow8 ‖xt‖ (norm_nonneg _)) (by positivity)
              _ = (2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n)) := by
                  rw [← mul_assoc, ← pow_add]; congr 2; omega
          have hs0 : ‖iteratedFDeriv ℝ K (⇑Φ) xt‖ ≤ S :=
            le_trans (by simpa [pow_zero, one_mul] using SchwartzMap.le_seminorm ℂ 0 K Φ xt)
              (hS_ge 0 K (Nat.zero_le _) (le_max_right _ _))
          have hs8 : ‖xt‖ ^ (8 * n) * ‖iteratedFDeriv ℝ K (⇑Φ) xt‖ ≤ S :=
            (SchwartzMap.le_seminorm ℂ (8 * n) K Φ xt).trans (hS_ge (8 * n) K (le_max_left _ _) (le_max_right _ _))
          calc ‖iteratedFDeriv ℝ K (⇑Φ) xt‖ * (1 + ‖x‖) ^ (8 * n)
              ≤ ‖iteratedFDeriv ℝ K (⇑Φ) xt‖ * ((2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n))) :=
                mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
            _ = (2 : ℝ) ^ (16 * n) * (‖iteratedFDeriv ℝ K (⇑Φ) xt‖ +
                  ‖xt‖ ^ (8 * n) * ‖iteratedFDeriv ℝ K (⇑Φ) xt‖) := by ring
            _ ≤ (2 : ℝ) ^ (16 * n) * (S + S) := mul_le_mul_of_nonneg_left (add_le_add hs0 hs8) (by positivity)
            _ = 2 * (2 : ℝ) ^ (16 * n) * S := by ring
        have htay := norm_schwartz_le_taylor Φ x₀ x K M_tay hM_nn (fun q _ => hx0_van q) hbd_tay
        have hfac1 : (1 : ℝ) ≤ (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
        have hΦ_le : ‖Φ x‖ ≤ M_tay * δ ^ K :=
          htay.trans ((div_le_self (mul_nonneg hM_nn (pow_nonneg (norm_nonneg _) _)) hfac1).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx0_norm K) hM_nn))
        rw [hδ1_eq]
        have hcancel : δ ^ K * δ⁻¹ ^ K = 1 := by rw [← mul_pow, mul_inv_cancel₀ hδ_pos.ne', one_pow]
        calc ‖Φ x‖ * δ⁻¹ ^ K * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2
            ≤ (M_tay * δ ^ K) * δ⁻¹ ^ K * (1 + ‖x‖) ^ (8 * n) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hΦ_le (by positivity)) (hdecay_prod x) hinv_pos.le (by positivity)
          _ = M_tay * (1 + ‖x‖) ^ (8 * n) * (δ ^ K * δ⁻¹ ^ K) := by ring
          _ = 2 * (2 : ℝ) ^ (16 * n) * S := by
              rw [hcancel, mul_one]; dsimp only [M_tay]; exact div_mul_cancel₀ _ (by positivity)
      · push Not at hδ_le
        have hδ1_eq : δ1 = 1 := min_eq_right hδ_le.le
        rw [hδ1_eq, inv_one, one_pow, mul_one]
        have hs0 : ‖Φ x‖ ≤ S :=
          le_trans (by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Φ x)
            (hS_ge 0 0 (Nat.zero_le _) (Nat.zero_le _))
        have hs8 : ‖x‖ ^ (8 * n) * ‖Φ x‖ ≤ S :=
          le_trans (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (8 * n) 0 Φ x)
            (hS_ge (8 * n) 0 (le_max_left _ _) (Nat.zero_le _))
        have hpow_le : (2 : ℝ) ^ (8 * n) ≤ (2 : ℝ) ^ (16 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc ‖Φ x‖ * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2
            ≤ ‖Φ x‖ * ((2 : ℝ) ^ (8 * n) * (1 + ‖x‖ ^ (8 * n))) :=
              mul_le_mul_of_nonneg_left ((hdecay_prod x).trans (hpow8 ‖x‖ (norm_nonneg _))) (norm_nonneg _)
          _ = (2 : ℝ) ^ (8 * n) * (‖Φ x‖ + ‖x‖ ^ (8 * n) * ‖Φ x‖) := by ring
          _ ≤ (2 : ℝ) ^ (16 * n) * (S + S) := mul_le_mul hpow_le (add_le_add hs0 hs8) (by positivity) (by positivity)
          _ = 2 * (2 : ℝ) ^ (16 * n) * S := by ring
    -- Final assembly!
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (intWickKernel_nonneg m D x), hinv_eq]
    rw [show 2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ r * S *
          (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2)⁻¹ * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 =
        (2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ r * S * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) /
          ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2 by ring, le_div_iff₀ hinv_pos]
    have hK_split : δ1⁻¹ ^ K = δ1⁻¹ ^ (2 * n) * δ1⁻¹ ^ (6 * r) := pow_add _ (2 * n) (6 * r)
    have hprod_nn : 0 ≤ ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 :=
      Finset.prod_nonneg fun j _ => by have := massShellEnergy_pos hm (p j); positivity
    calc ‖Φ x‖ * intWickKernel m D x * ‖crossPhase m D x p‖ * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2
        ≤ ‖Φ x‖ * δ1⁻¹ ^ (2 * n) * ((720 : ℝ) ^ r * δ1⁻¹ ^ (6 * r) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6) *
            ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hker_le (norm_nonneg _))
            hphase_le (norm_nonneg _) (by positivity)) hinv_pos.le
      _ = (720 : ℝ) ^ r * (‖Φ x‖ * (δ1⁻¹ ^ (2 * n) * δ1⁻¹ ^ (6 * r)) * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2) *
            ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by ring
      _ = (720 : ℝ) ^ r * (‖Φ x‖ * δ1⁻¹ ^ K * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2) *
            ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by rw [← hK_split]
      _ ≤ (720 : ℝ) ^ r * (2 * (2 : ℝ) ^ (16 * n) * S) * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΦ_bd (by positivity)) hprod_nn
      _ = 2 * (2 : ℝ) ^ (16 * n) * (720 : ℝ) ^ r * S * ∏ j : Fin r, (omegaMass m (p j))⁻¹ ^ 6 := by ring
  · have h0 : Φ x = 0 := w.2 x hcone
    rw [h0, zero_mul, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity))
      (Finset.prod_nonneg fun j _ => by have := massShellEnergy_pos hm (p j); positivity)

/-- `ω_m(p)⁻⁶` is integrable with respect to `onShellMeasure m` on `ℝ³`. -/
lemma integrable_inv_omegaMass_pow_six {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : Fin 3 → ℝ => (omegaMass m p)⁻¹ ^ 6) (onShellMeasure m) := by
  rw [onShellMeasure, lorentzInvMeasure,
    integrable_withDensity_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hdom : Integrable (fun p : Fin 3 → ℝ => ∏ b : Fin 3, (1 + |p b|)⁻¹ ^ 2) volume := by
    rw [volume_pi]; exact Integrable.fintype_prod (f := fun (_ : Fin 3) (t : ℝ) => (1 + |t|)⁻¹ ^ 2)
      fun _ => integrable_inv_one_add_1d
  let C_m : ℝ := (2 * m)⁻¹ * (max 1 m⁻¹ * 2) ^ 6
  refine (hdom.const_mul C_m).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hmeas_w : Continuous (fun p : Fin 3 → ℝ => omegaMass m p) := by
      unfold omegaMass massShellEnergy; fun_prop
    have hcont : Continuous (fun p : Fin 3 → ℝ =>
        (omegaMass m p)⁻¹ ^ 6 * (ENNReal.ofReal (invEnergyDensity m p)).toReal) := by
      have heq : (fun p : Fin 3 → ℝ => (omegaMass m p)⁻¹ ^ 6 * (ENNReal.ofReal (invEnergyDensity m p)).toReal) =
          fun p => (omegaMass m p)⁻¹ ^ 6 * invEnergyDensity m p :=
        funext fun p => by rw [ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le]
      rw [heq]
      exact ((hmeas_w.inv₀ fun p => (massShellEnergy_pos hm p).ne').pow 6).mul (continuous_invEnergyDensity hm)
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le]
    have hω_pos : 0 < omegaMass m p := massShellEnergy_pos hm p
    have hω_ge_m : m ≤ omegaMass m p := by
      unfold omegaMass massShellEnergy
      exact Real.le_sqrt_of_sq_le (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i)])
    have hinv_e : invEnergyDensity m p ≤ (2 * m)⁻¹ := by
      unfold invEnergyDensity; rw [one_div]
      exact inv_anti₀ (by positivity) (by change 2 * m ≤ 2 * omegaMass m p; linarith)
    have hω_ge_norm (b : Fin 3) : |p b| ≤ omegaMass m p := by
      unfold omegaMass massShellEnergy
      have hsq : |p b| ^ 2 ≤ m ^ 2 + ∑ i : Fin 3, (p i) ^ 2 := by
        rw [sq_abs]
        have hle : (p b) ^ 2 ≤ ∑ i : Fin 3, (p i) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin 3 => (p i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
        linarith [sq_nonneg m]
      exact Real.le_sqrt_of_sq_le hsq
    have h1_le (b : Fin 3) : 1 + |p b| ≤ max 1 m⁻¹ * 2 * omegaMass m p := by
      have h1 : (1 : ℝ) ≤ max 1 m⁻¹ * omegaMass m p := by
        calc (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
          _ ≤ max 1 m⁻¹ * omegaMass m p := mul_le_mul (le_max_right _ _) hω_ge_m hm.le (by positivity)
      have h2 : |p b| ≤ max 1 m⁻¹ * omegaMass m p := by
        calc |p b| ≤ 1 * omegaMass m p := by rw [one_mul]; exact hω_ge_norm b
          _ ≤ max 1 m⁻¹ * omegaMass m p := mul_le_mul_of_nonneg_right (le_max_left _ _) hω_pos.le
      linarith
    have hprod_le : (∏ b : Fin 3, (1 + |p b|) ^ 2) ≤ (max 1 m⁻¹ * 2) ^ 6 * (omegaMass m p) ^ 6 := by
      calc ∏ b : Fin 3, (1 + |p b|) ^ 2
          ≤ ∏ _b : Fin 3, (max 1 m⁻¹ * 2 * omegaMass m p) ^ 2 :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun b _ => pow_le_pow_left₀ (by positivity) (h1_le b) 2
        _ = (max 1 m⁻¹ * 2) ^ 6 * (omegaMass m p) ^ 6 := by
            simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_pow]
    have hpos : 0 < ∏ b : Fin 3, (1 + |p b|) ^ 2 := Finset.prod_pos fun _ _ => by positivity
    have hinv : (∏ b : Fin 3, (1 + |p b|)⁻¹ ^ 2) = (∏ b : Fin 3, (1 + |p b|) ^ 2)⁻¹ := by
      simp only [inv_pow, Finset.prod_inv_distrib]
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
    have hω6 : (omegaMass m p)⁻¹ ^ 6 * (∏ b : Fin 3, (1 + |p b|) ^ 2) ≤ (max 1 m⁻¹ * 2) ^ 6 := by
      calc (omegaMass m p)⁻¹ ^ 6 * (∏ b : Fin 3, (1 + |p b|) ^ 2)
          ≤ (omegaMass m p)⁻¹ ^ 6 * ((max 1 m⁻¹ * 2) ^ 6 * (omegaMass m p) ^ 6) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = (max 1 m⁻¹ * 2) ^ 6 * ((omegaMass m p)⁻¹ * omegaMass m p) ^ 6 := by rw [mul_pow]; ring
        _ = (max 1 m⁻¹ * 2) ^ 6 := by rw [inv_mul_cancel₀ hω_pos.ne', one_pow, mul_one]
    calc (omegaMass m p)⁻¹ ^ 6 * invEnergyDensity m p * ∏ b : Fin 3, (1 + |p b|) ^ 2
        = invEnergyDensity m p * ((omegaMass m p)⁻¹ ^ 6 * ∏ b : Fin 3, (1 + |p b|) ^ 2) := by ring
      _ ≤ (2 * m)⁻¹ * (max 1 m⁻¹ * 2) ^ 6 :=
          mul_le_mul hinv_e hω6 (by positivity) (by positivity)

/-- `ω_m(p)⁻¹²` is integrable with respect to `onShellMeasure m` on `ℝ³`. -/
lemma integrable_inv_omegaMass_pow_twelve {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : Fin 3 → ℝ => (omegaMass m p)⁻¹ ^ 12) (onShellMeasure m) := by
  refine ((integrable_inv_omegaMass_pow_six hm).const_mul (m⁻¹ ^ 6)).mono' ?_ (ae_of_all _ fun p => ?_)
  · have hmeas_w : Continuous (fun p : Fin 3 → ℝ => omegaMass m p) := by
      unfold omegaMass massShellEnergy; fun_prop
    exact ((hmeas_w.inv₀ fun p => (massShellEnergy_pos hm p).ne').pow 12).aestronglyMeasurable
  · have hω_pos : 0 < omegaMass m p := massShellEnergy_pos hm p
    have hω_ge_m : m ≤ omegaMass m p := by
      unfold omegaMass massShellEnergy
      exact Real.le_sqrt_of_sq_le (by linarith [Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => sq_nonneg (p i)])
    rw [Real.norm_of_nonneg (by positivity), show (12 : ℕ) = 6 + 6 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (inv_anti₀ hm hω_ge_m) 6) (by positivity)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
