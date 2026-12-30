/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarNPointReehSchliederBase4D

/-!
# Non-Vacuous All-`n` and Even-`n` Non-Triviality Witnesses for 4D Free Massive Scalar Field

Provides explicit non-vanishing and shift non-constancy witnesses for the full local 4D free
massive scalar field `freeScalarWightmanField hm` (`m > 0`):

1. **Top-Sector Power Norm (`freeScalarField_pow_top_sector`, `createSectorProd_const_norm_sq`):**
   Computes the `k`-particle component of `φ(f)^k Ω` and proves `‖(a†(u))^k Ω‖² = k! ‖u‖^{2k}`.
2. **All-`n` Non-Triviality (`freeScalar_nPoint_fockDom_nontrivial`):** For every `n : ℕ` (both
   even and odd), exhibits `Ψ : bosonicFockDomain m` and `f` with `⟪Ψ, φ(f)^n Ω⟫_ℂ ≠ 0`.
3. **All-Even-`n` Vacuum Shift Non-Constancy (`freeScalar_evenPoint_vac_nonconstant`):** For
   every `k ≥ 1` (in particular `n = 4`), exhibits `f : Fin (2 * k) → TestFn4D` and a shift `a`
   where `⟪Ω, φ(f_0^{a_0}) ⋯ φ(f_{2k-1}^{a_{2k-1}}) Ω⟫_ℂ` is nonzero at `0` and strictly non-constant.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

private lemma freeScalarField_pow_top_sector {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ∀ k : ℕ,
      let Φ := (List.replicate k f).foldr
        (fun g ψ => freeScalarField hm (schwartzToFreeTestFn hm g) ψ) (bosonVac m)
      Φ k = createSectorProd (onShellMeasure m) (fun _ : Fin k => posShellLp hm (schwartzToFreeTestFn hm f)) ∧
      ∀ j : ℕ, k < j → Φ j = 0
  | 0 => ⟨rfl, fun j hj => DFinsupp.single_eq_of_ne hj.ne'⟩
  | k + 1 => by
    obtain ⟨htop, hhi⟩ := freeScalarField_pow_top_sector hm f k
    set Φk := (List.replicate k f).foldr
      (fun g ψ => freeScalarField hm (schwartzToFreeTestFn hm g) ψ) (bosonVac m)
    have hann_apply (v : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockDom m) (j : ℕ) :
        bosonAnnihil m v Ψ j = annihilSector (onShellMeasure m) true v (Ψ (j + 1)) := by
      induction Ψ using DFinsupp.induction with
      | h0 => simp
      | ha n g Ψ _ _ ih =>
        cases n with
        | zero => simp [annihilOp_single_zero, ih]
        | succ n =>
          simp only [map_add, DFinsupp.add_apply, annihilOp_single_succ, ih]
          by_cases hnj : n = j
          · subst hnj; simp
          · simp [DFinsupp.single_eq_of_ne (Ne.symm hnj), DFinsupp.single_eq_of_ne (show j + 1 ≠ n + 1 by omega)]
    have hcre_apply (u : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockDom m) (j : ℕ) :
        bosonCreate m u Ψ (j + 1) = createSector (onShellMeasure m) true u (Ψ j) := by
      induction Ψ using DFinsupp.induction with
      | h0 => simp
      | ha n g Ψ _ _ ih =>
        simp only [map_add, DFinsupp.add_apply, createOp_single, ih]
        by_cases hnj : n = j
        · subst hnj; simp
        · simp [DFinsupp.single_eq_of_ne (show j + 1 ≠ n + 1 by omega), DFinsupp.single_eq_of_ne (Ne.symm hnj)]
    refine ⟨?_, fun j hj => ?_⟩
    · change (freeScalarField hm (schwartzToFreeTestFn hm f) Φk) (k + 1) = _
      rw [freeScalarField, LinearMap.add_apply, DFinsupp.add_apply, hann_apply, hcre_apply,
        hhi (k + 2) (by omega), map_zero, zero_add, htop]; rfl
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      change (freeScalarField hm (schwartzToFreeTestFn hm f) Φk) (j' + 1) = 0
      rw [freeScalarField, LinearMap.add_apply, DFinsupp.add_apply, hann_apply, hcre_apply,
        hhi (j' + 2) (by omega), hhi j' (by omega), map_zero, map_zero, add_zero]

private lemma createSectorProd_const_norm_sq {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (u : Lp ℂ 2 μ) :
    ∀ k : ℕ, ‖createSectorProd μ (fun _ : Fin k => u)‖ ^ 2 = (Nat.factorial k : ℝ) * ‖u‖ ^ (2 * k)
  | 0 => by
    classical
    have h := congr_arg Complex.re (fockInner_vac_vac μ true)
    rw [fockVac, fockInner_eq_sum μ _ _ (s := {0}) DFinsupp.support_single_subset, Finset.sum_singleton,
      DFinsupp.single_eq_same, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
    simpa [createSectorProd] using h
  | k + 1 => by
    have hann : annihilSector μ true u (createSectorProd μ (fun _ : Fin (k + 1) => u)) =
        (((k + 1 : ℕ) : ℂ) * ⟪u, u⟫_ℂ) • createSectorProd μ (fun _ : Fin k => u) := by
      induction k with
      | zero => simpa [createSectorProd] using annihilSector_createSector_zero μ true u u (vacSector μ true)
      | succ k ih =>
        have hccr := annihilSector_createSector_succ μ true u u (createSectorProd μ (fun _ : Fin (k + 1) => u))
        simp only [statSign, ↓reduceIte, one_smul] at hccr
        have h1 : annihilSector μ true u (createSectorProd μ (fun _ : Fin (k + 2) => u)) =
            createSector μ true u (annihilSector μ true u (createSectorProd μ (fun _ : Fin (k + 1) => u))) +
              ⟪u, u⟫_ℂ • createSectorProd μ (fun _ : Fin (k + 1) => u) := eq_add_of_sub_eq' hccr
        rw [h1, ih, map_smul]
        change (((k + 1 : ℕ) : ℂ) * ⟪u, u⟫_ℂ) • createSectorProd μ (fun _ : Fin (k + 1) => u) +
          ⟪u, u⟫_ℂ • createSectorProd μ (fun _ : Fin (k + 1) => u) = _
        rw [← add_smul]; congr 1; push_cast; ring
    have hinner : ⟪(createSectorProd μ (fun _ : Fin (k + 1) => u)).1,
        (createSectorProd μ (fun _ : Fin (k + 1) => u)).1⟫_ℂ =
        (((k + 1 : ℕ) : ℂ) * ⟪u, u⟫_ℂ) *
          ⟪(createSectorProd μ (fun _ : Fin k => u)).1, (createSectorProd μ (fun _ : Fin k => u)).1⟫_ℂ := by
      rw [createSectorProd, inner_createSector_left, show createSector μ true u (createSectorProd μ fun _ : Fin k => u) =
        createSectorProd μ (fun _ : Fin (k + 1) => u) from rfl, hann, Submodule.coe_smul_of_tower, inner_smul_right]
    have hre : ‖(createSectorProd μ (fun _ : Fin (k + 1) => u)).1‖ ^ 2 =
        ((k + 1 : ℕ) : ℝ) * ‖u‖ ^ 2 * ‖(createSectorProd μ (fun _ : Fin k => u)).1‖ ^ 2 := by
      have h := hinner
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul] at h
      exact Complex.ofReal_injective h
    change ‖(createSectorProd μ (fun _ : Fin (k + 1) => u)).1‖ ^ 2 = _
    rw [hre, show ‖(createSectorProd μ (fun _ : Fin k => u)).1‖ ^ 2 = (Nat.factorial k : ℝ) * ‖u‖ ^ (2 * k) from
      createSectorProd_const_norm_sq μ u k, Nat.factorial_succ]
    push_cast; rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring

private lemma freeScalar_pow_state_sector_pos {m : ℝ} (hm : 0 < m) (k : ℕ) :
    ∃ f₀ : TestFn4D,
      0 < ‖(((List.replicate k f₀).foldr (fun g u => freeScalarDomainOp hm g u)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m) k‖ :=
  Exists.elim (freeScalarWightmanField_nontrivial hm) fun f₀ hf₀ => ⟨f₀, by
    have hcoe_rep (r : ℕ) :
        (((List.replicate r f₀).foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m) =
        fockDomEmbed m ((List.replicate r f₀).foldr
          (fun g ψ => freeScalarField hm (schwartzToFreeTestFn hm g) ψ) (bosonVac m)) := by
      rw [domain_coe_eq m, fockDomEquiv_symm_foldr hm]
    have hu_pos : 0 < ‖posShellLp hm (schwartzToFreeTestFn hm f₀)‖ := by
      have hf₀' : 0 < ‖((freeScalarDomainOp hm f₀
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m)‖ := hf₀
      have h1 : ((freeScalarDomainOp hm f₀
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m) =
          fockDomEmbed m (DFinsupp.single 1 (createSector (onShellMeasure m) true
            (posShellLp hm (schwartzToFreeTestFn hm f₀)) (vacSector (onShellMeasure m) true))) := by
        simpa [List.replicate_succ, List.foldr_cons, List.foldr_nil, freeScalarField, annihilOp_vac,
          bosonVac, fockVac, createOp_single] using hcoe_rep 1
      rw [h1] at hf₀'
      have hsq : ‖fockDomEmbed m (DFinsupp.single 1 (createSector (onShellMeasure m) true
          (posShellLp hm (schwartzToFreeTestFn hm f₀)) (vacSector (onShellMeasure m) true)))‖ ^ 2 =
          ‖posShellLp hm (schwartzToFreeTestFn hm f₀)‖ ^ 2 := by
        rw [bosonicFockHilbert_norm_sq_eq_tsum, tsum_eq_single 1]
        · simp only [fockDomEmbed_apply, DFinsupp.single_eq_same]
          simpa [createSectorProd] using createSectorProd_const_norm_sq (onShellMeasure m)
            (posShellLp hm (schwartzToFreeTestFn hm f₀)) 1
        · intro j hj; simp [fockDomEmbed_apply, DFinsupp.single_eq_of_ne hj]
      nlinarith [norm_nonneg (posShellLp hm (schwartzToFreeTestFn hm f₀))]
    rw [hcoe_rep k, fockDomEmbed_apply, (freeScalarField_pow_top_sector hm f₀ k).1]
    have hsq : 0 < ‖createSectorProd (onShellMeasure m) (fun _ : Fin k => posShellLp hm (schwartzToFreeTestFn hm f₀))‖ ^ 2 := by
      rw [createSectorProd_const_norm_sq]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos hu_pos _)
    nlinarith [norm_nonneg (createSectorProd (onShellMeasure m) (fun _ : Fin k => posShellLp hm (schwartzToFreeTestFn hm f₀)))]⟩

private lemma foldr_domainOp_trans_cov {m : ℝ} (hm : 0 < m) (b : Momentum) :
    ∀ (l : List TestFn4D),
      bosonicFockPoincareRep hm (poincareTrans b)
        ((l.foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m) =
      (((l.map (poincareTestAct (poincareTrans b))).foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m)
  | [] => bosonicFockVac_inv hm (poincareTrans b)
  | g :: gs => by
    simp only [List.foldr_cons, List.map_cons]
    let ugs : bosonicFockDomain m :=
      gs.foldr (fun g u => freeScalarDomainOp hm g u) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
    have hcov := freeScalarDomainOp_poincare_covariant hm (poincareTrans b) g ugs
    have hsub : (⟨bosonicFockPoincareRep hm (poincareTrans b) ugs.1,
        bosonicFockDomain_poincare_inv hm (poincareTrans b) ugs.2⟩ : bosonicFockDomain m) =
        (gs.map (poincareTestAct (poincareTrans b))).foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :=
      Subtype.ext (foldr_domainOp_trans_cov hm b gs)
    simpa only [hsub] using hcov

private lemma sector_fixed_of_fock_trans_eq {m : ℝ} (hm : 0 < m) (χ : BosonicFockHilbert m)
    (b : Momentum) (h : ⟪χ, bosonicFockPoincareRep hm (poincareTrans b) χ⟫_ℂ = ⟪χ, χ⟫_ℂ) (k : ℕ) :
    ⟪χ k, fockSectorUnitary hm k (poincareTrans b) (χ k)⟫_ℂ = ⟪χ k, χ k⟫_ℂ := by
  have hre_all := congr_arg Complex.re h
  have hbound (n : ℕ) : ‖⟪χ n, fockSectorUnitary hm n (poincareTrans b) (χ n)⟫_ℂ‖ ≤ ‖χ n‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (χ n) (fockSectorUnitary hm n (poincareTrans b) (χ n))
    rw [(fockSectorUnitary hm n _).norm_map, ← sq] at hcs; exact hcs
  have hdiff_nn (n : ℕ) : 0 ≤ ‖χ n‖ ^ 2 - (⟪χ n, fockSectorUnitary hm n (poincareTrans b) (χ n)⟫_ℂ).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hbound n))
  have hsum_u : Summable fun n : ℕ => (⟪χ n, fockSectorUnitary hm n (poincareTrans b) (χ n)⟫_ℂ).re :=
    Summable.of_norm_bounded (bosonicFockHilbert_summable_norm_sq m χ) fun n =>
      (Complex.abs_re_le_norm _).trans (hbound n)
  have htsum_eq : ∑' n : ℕ, (‖χ n‖ ^ 2 - (⟪χ n, fockSectorUnitary hm n (poincareTrans b) (χ n)⟫_ℂ).re) = 0 := by
    rw [(bosonicFockHilbert_summable_norm_sq m χ).tsum_sub hsum_u]
    have hl : ∑' n : ℕ, (⟪χ n, fockSectorUnitary hm n (poincareTrans b) (χ n)⟫_ℂ).re =
        (⟪χ, bosonicFockPoincareRep hm (poincareTrans b) χ⟫_ℂ).re := by
      rw [lp.inner_eq_tsum]; simp only [bosonicFockPoincareRep_apply]
      exact (Complex.re_tsum (Summable.of_norm_bounded (bosonicFockHilbert_summable_norm_sq m χ) hbound)).symm
    rw [hl, hre_all, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, ← bosonicFockHilbert_norm_sq_eq_tsum, sub_self]
  have hle_k := ((bosonicFockHilbert_summable_norm_sq m χ).sub hsum_u).le_tsum k fun n _ => hdiff_nn n
  have hre_k : (⟪χ k, fockSectorUnitary hm k (poincareTrans b) (χ k)⟫_ℂ).re = ‖χ k‖ ^ 2 := by linarith [hdiff_nn k]
  have hnorm_sub : ‖fockSectorUnitary hm k (poincareTrans b) (χ k) - χ k‖ ^ 2 = 0 := by
    have hexp := norm_sub_sq (𝕜 := ℂ) (fockSectorUnitary hm k (poincareTrans b) (χ k)) (χ k)
    rw [(fockSectorUnitary hm k _).norm_map, RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re, hre_k] at hexp
    linarith
  rw [sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))]

private lemma inner_trans_nonconstant_of_pos_sector {m : ℝ} (hm : 0 < m) (χ : BosonicFockHilbert m)
    {k : ℕ} (hk : 0 < k) (hχk : 0 < ‖χ k‖) :
    ∃ b : Momentum, ⟪χ, bosonicFockPoincareRep hm (poincareTrans b) χ⟫_ℂ ≠ ⟪χ, χ⟫_ℂ := by
  by_contra hall; push Not at hall
  set μk := prodMeasure (onShellMeasure m) k; set g : Lp ℂ 2 μk := (χ k).1
  have hae_q : ∀ q : ℚ, ∀ᵐ p ∂μk, (‖g p‖ ^ 2 : ℝ) * (1 - Real.cos ((q : ℝ) * totalFourMom hm p 0)) = 0 := fun q => by
    have hre_q := congr_arg Complex.re (sector_fixed_of_fock_trans_eq hm χ ![(q : ℝ), 0, 0, 0] (hall _) k)
    change (⟪g, fockLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) g⟫_ℂ).re = (⟪g, g⟫_ℂ).re at hre_q
    have hint_sq : Integrable (fun p => ‖g p‖ ^ 2) μk := (Lp.memLp g).norm.integrable_sq
    have hcos_eq : (⟪g, fockLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) g⟫_ℂ).re =
        ∫ p, ‖g p‖ ^ 2 * Real.cos ((q : ℝ) * totalFourMom hm p 0) ∂μk := by
      rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
      refine integral_congr_ae ((fockLpUnitary_coeFn hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) g).mono fun p hp => ?_)
      change (inner ℂ (g p) (fockLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) g p)).re = _
      rw [RCLike.inner_apply, hp]; dsimp only
      rw [show boostSpatialPi hm (poincareTrans ![(q : ℝ), 0, 0, 0]).rot⁻¹ p = p from
        funext fun j => by change boostSpatial hm (1 : SL2C)⁻¹ (p j) = p j; rw [inv_one, boostSpatial_one]; rfl,
        mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
      unfold fockPhase
      rw [show minkDot (poincareTrans ![(q : ℝ), 0, 0, 0]).trans (totalFourMom hm p) = (q : ℝ) * totalFourMom hm p 0 by
          simp [minkDot, poincareTrans],
        mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    have hsq_eq : (⟪g, g⟫_ℂ).re = ∫ p, ‖g p‖ ^ 2 ∂μk := by
      rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
      exact integral_congr_ae (ae_of_all _ fun p => inner_self_eq_norm_sq (𝕜 := ℂ) (g p))
    rw [hcos_eq, hsq_eq] at hre_q
    have hint_diff : Integrable (fun p => ‖g p‖ ^ 2 * (1 - Real.cos ((q : ℝ) * totalFourMom hm p 0))) μk :=
      (hint_sq.const_mul 2).mono'
        (hint_sq.aestronglyMeasurable.mul (continuous_const.sub (Real.continuous_cos.comp
          (continuous_const.mul ((continuous_apply 0).comp (continuous_totalFourMom hm k))))).aestronglyMeasurable)
        (ae_of_all _ fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one ((q : ℝ) * totalFourMom hm p 0)]))]
          nlinarith [Real.neg_one_le_cos ((q : ℝ) * totalFourMom hm p 0), sq_nonneg ‖g p‖])
    have hint_cos : Integrable (fun p => ‖g p‖ ^ 2 * Real.cos ((q : ℝ) * totalFourMom hm p 0)) μk :=
      hint_sq.mono' (hint_sq.aestronglyMeasurable.mul (Real.continuous_cos.comp
        (continuous_const.mul ((continuous_apply 0).comp (continuous_totalFourMom hm k)))).aestronglyMeasurable)
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun p =>
      mul_nonneg (sq_nonneg _) (by linarith [Real.cos_le_one ((q : ℝ) * totalFourMom hm p 0)])) hint_diff).mp
      (by rw [show (fun p => ‖g p‖ ^ 2 * (1 - Real.cos ((q : ℝ) * totalFourMom hm p 0))) =
            fun p => ‖g p‖ ^ 2 - ‖g p‖ ^ 2 * Real.cos ((q : ℝ) * totalFourMom hm p 0) from funext fun _ => by ring,
          integral_sub hint_sq hint_cos, hre_q, sub_self])
  have hae_zero : ∀ᵐ p ∂μk, ‖g p‖ ^ 2 = 0 := by
    filter_upwards [ae_all_iff.mpr hae_q] with p hp
    have hE_pos : 0 < totalFourMom hm p 0 := by
      unfold totalFourMom; rw [Finset.sum_apply]; have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact Finset.sum_pos (fun j _ => by rw [onShellFourMom_zero]; exact omegaMass_pos_cpt hm (p j)) Finset.univ_nonempty
    by_contra hne
    have hcos1 (q : ℚ) : Real.cos ((q : ℝ) * totalFourMom hm p 0) = 1 := by
      rcases mul_eq_zero.mp (hp q) with h0 | h1; exact absurd h0 hne; linarith
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show Real.pi / (2 * totalFourMom hm p 0) < 3 * Real.pi / (2 * totalFourMom hm p 0) from
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) (by positivity))
    have hlo : Real.pi / 2 < (q : ℝ) * totalFourMom hm p 0 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * totalFourMom hm p 0)).mp hq1; linarith
    have hhi : (q : ℝ) * totalFourMom hm p 0 < Real.pi + Real.pi / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * totalFourMom hm p 0)).mp hq2; linarith
    linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hlo hhi, hcos1 q]
  have hnorm_zero : ‖χ k‖ ^ 2 = 0 := by
    change ‖g‖ ^ 2 = 0
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) g g)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)] at hi
    rw [show ‖g‖ ^ 2 = ∫ p, ‖g p‖ ^ 2 ∂μk by simpa only [inner_self_eq_norm_sq] using hi]
    exact integral_eq_zero_of_ae hae_zero
  nlinarith

private lemma wightman_foldr_coe {m : ℝ} (hm : 0 < m) (l : List (Fin 1 × TestFn4D)) :
    ((l.foldr (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
      (freeScalarWightmanField hm).domain) : BosonicFockHilbert m) =
    (((l.map Prod.snd).foldr (fun g u => freeScalarDomainOp hm g u)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : bosonicFockDomain m) : BosonicFockHilbert m) :=
  congr_arg Subtype.val (wightman_foldr_eq_domainOp hm l)

/-- **Non-Vacuous All-`n` Fock-Domain Non-Triviality Witness:**
For **every** `n : ℕ` (both even and odd), there exist `Ψ : bosonicFockDomain m` and
`f : Fin n → TestFn4D` with `⟪Ψ, φ(f_0) ⋯ φ(f_{n-1}) Ω⟫_ℂ ≠ 0`. -/
theorem freeScalar_nPoint_fockDom_nontrivial {m : ℝ} (hm : 0 < m) (n : ℕ) :
    ∃ (Ψ : bosonicFockDomain m) (f : Fin n → TestFn4D),
      ⟪(Ψ : BosonicFockHilbert m),
        ((List.ofFn fun k : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠ 0 :=
  Exists.elim (freeScalar_pow_state_sector_pos hm n) fun f₀ hχn => by
    let χ : bosonicFockDomain m :=
      (List.replicate n f₀).foldr (fun g u => freeScalarDomainOp hm g u)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
    have hact0 : poincareTestAct (poincareTrans (0 : Momentum)) f₀ = f₀ := by
      ext x; rw [poincareTestAct_apply]; simp [poincareTrans, sl2Act_one]
    have hlist : (List.ofFn fun _ : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) f₀)).map Prod.snd =
        List.replicate n f₀ := by
      rw [List.map_ofFn]; exact List.ext_getElem (by simp) fun i _ _ => by simp [hact0]
    have hpos : 0 < ‖(χ : BosonicFockHilbert m)‖ ^ 2 := by
      rw [bosonicFockHilbert_norm_sq_eq_tsum]
      exact lt_of_lt_of_le (sq_pos_of_pos hχn)
        ((bosonicFockHilbert_summable_norm_sq m χ.1).le_tsum n fun _ _ => sq_nonneg _)
    refine ⟨χ, fun _ => f₀, fun h0 => hpos.ne' ?_⟩
    rw [wightman_foldr_coe hm, hlist] at h0
    have hre := congr_arg (RCLike.re (K := ℂ)) h0
    rwa [inner_self_eq_norm_sq, map_zero] at hre

private lemma domainOp_foldr_append {m : ℝ} (hm : 0 < m) (l₁ l₂ : List TestFn4D) (u : bosonicFockDomain m) :
    (l₁ ++ l₂).foldr (fun g v => freeScalarDomainOp hm g v) u =
      l₁.foldr (fun g v => freeScalarDomainOp hm g v) (l₂.foldr (fun g v => freeScalarDomainOp hm g v) u) := by
  induction l₁ with
  | nil => rfl
  | cons g gs ih => exact congr_arg (freeScalarDomainOp hm g) ih

private lemma domainOp_foldr_replicate_comm {m : ℝ} (hm : 0 < m) (f₀ : TestFn4D) :
    ∀ (r : ℕ) (w : bosonicFockDomain m),
      (List.replicate r f₀).foldr (fun g v => freeScalarDomainOp hm g v) (freeScalarDomainOp hm f₀ w) =
        freeScalarDomainOp hm f₀ ((List.replicate r f₀).foldr (fun g v => freeScalarDomainOp hm g v) w)
  | 0, _ => rfl
  | r + 1, w => congr_arg (freeScalarDomainOp hm f₀) (domainOp_foldr_replicate_comm hm f₀ r w)

private lemma domainOp_adj_right {m : ℝ} (hm : 0 < m) (g : TestFn4D) (w u : bosonicFockDomain m) :
    ⟪w.1, (freeScalarDomainOp hm (conjTestFn g) u).1⟫_ℂ = ⟪(freeScalarDomainOp hm g w).1, u.1⟫_ℂ :=
  (freeScalarDomainOp_adj hm g w u).symm

private lemma domainOp_foldr_move_adj {m : ℝ} (hm : 0 < m) (f₀ : TestFn4D) :
    ∀ (r : ℕ) (w u : bosonicFockDomain m),
      ⟪w.1, ((List.replicate r (conjTestFn f₀)).foldr (fun g v => freeScalarDomainOp hm g v) u).1⟫_ℂ =
      ⟪((List.replicate r f₀).foldr (fun g v => freeScalarDomainOp hm g v) w).1, u.1⟫_ℂ
  | 0, _, _ => rfl
  | r + 1, w, u =>
    (domainOp_adj_right hm f₀ w _).trans
      ((domainOp_foldr_move_adj hm f₀ r (freeScalarDomainOp hm f₀ w) u).trans
        (congr_arg (fun v : bosonicFockDomain m => ⟪v.1, u.1⟫_ℂ) (domainOp_foldr_replicate_comm hm f₀ r w)))

private lemma evenPoint_vac_split {m : ℝ} (hm : 0 < m) (k : ℕ) (f₀ : TestFn4D) (c : Momentum)
    (f : Fin (2 * k) → TestFn4D) (hf : ∀ i, f i = if i.1 < k then conjTestFn f₀ else f₀)
    (a : Fin (2 * k) → Momentum) (ha : ∀ i, a i = if i.1 < k then 0 else c) :
    ⟪(freeScalarWightmanField hm).Ω,
      ((List.ofFn fun i : Fin (2 * k) => ((0 : Fin 1), poincareTestAct (poincareTrans (a i)) (f i))).foldr
        (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain).1⟫_ℂ =
    ⟪((List.replicate k f₀).foldr (fun g u => freeScalarDomainOp hm g u)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).1,
      bosonicFockPoincareRep hm (poincareTrans c)
        ((List.replicate k f₀).foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).1⟫_ℂ := by
  have hact0 (g : TestFn4D) : poincareTestAct (poincareTrans (0 : Momentum)) g = g := by
    ext x; rw [poincareTestAct_apply]; simp [poincareTrans, sl2Act_one]
  have hmap : (List.ofFn fun i : Fin (2 * k) =>
      ((0 : Fin 1), poincareTestAct (poincareTrans (a i)) (f i))).map Prod.snd =
      List.replicate k (conjTestFn f₀) ++ (List.replicate k f₀).map (poincareTestAct (poincareTrans c)) := by
    rw [List.map_ofFn, List.map_replicate]
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]; dsimp only [Function.comp_apply]
    have hi : i < 2 * k := by simp at h1; exact h1
    rw [ha ⟨i, hi⟩, hf ⟨i, hi⟩]; by_cases hik : i < k
    · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]; simp [hik, hact0]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]; simp [hik]
  have hvec : ((List.ofFn fun i : Fin (2 * k) =>
      ((0 : Fin 1), poincareTestAct (poincareTrans (a i)) (f i))).foldr
        (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain).1 =
      ((List.replicate k (conjTestFn f₀)).foldr (fun g u => freeScalarDomainOp hm g u)
        (((List.replicate k f₀).map (poincareTestAct (poincareTrans c))).foldr
          (fun g u => freeScalarDomainOp hm g u) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)).1 :=
    (wightman_foldr_coe hm _).trans
      ((congr_arg (fun l : List TestFn4D => (l.foldr (fun g u => freeScalarDomainOp hm g u)
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).1) hmap).trans
        (congr_arg Subtype.val (domainOp_foldr_append hm _ _ _)))
  refine (congr_arg (fun v : BosonicFockHilbert m => ⟪bosonicFockVac m, v⟫_ℂ) hvec).trans ?_
  exact (domainOp_foldr_move_adj hm f₀ k ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ _).trans
    (congr_arg (fun v : BosonicFockHilbert m =>
      ⟪((List.replicate k f₀).foldr (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).1, v⟫_ℂ)
      (foldr_domainOp_trans_cov hm c (List.replicate k f₀)).symm)

private lemma bosonicFockPoincareRep_trans_zero {m : ℝ} (hm : 0 < m) (ψ : BosonicFockHilbert m) :
    bosonicFockPoincareRep hm (poincareTrans 0) ψ = ψ := by
  rw [poincareTrans_zero, map_one]; rfl

/-- **Non-Vacuous All-Even-`n` (Including `n = 4`) Vacuum Non-Constancy Witness:**
For every `k ≥ 1`, there exist `f : Fin (2 * k) → TestFn4D` and a shift `a` where the shifted
`(2 * k)`-point vacuum correlation is nonzero at `0` and strictly differs at `a`. -/
theorem freeScalar_evenPoint_vac_nonconstant {m : ℝ} (hm : 0 < m) {k : ℕ} (hk : 0 < k) :
    ∃ (f : Fin (2 * k) → TestFn4D) (a : Fin (2 * k) → Momentum),
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun i : Fin (2 * k) => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) (f i))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠ 0 ∧
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun i : Fin (2 * k) => ((0 : Fin 1), poincareTestAct (poincareTrans (a i)) (f i))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun i : Fin (2 * k) => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) (f i))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ :=
  Exists.elim (freeScalar_pow_state_sector_pos hm k) fun f₀ hχk =>
  let χ_dom : bosonicFockDomain m :=
    (List.replicate k f₀).foldr (fun g u => freeScalarDomainOp hm g u)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
  Exists.elim (inner_trans_nonconstant_of_pos_sector hm χ_dom.1 hk hχk) fun b hb =>
  let f : Fin (2 * k) → TestFn4D := fun i => if i.1 < k then conjTestFn f₀ else f₀
  let a : Fin (2 * k) → Momentum := fun i => if i.1 < k then 0 else b
  have h0_eq := (evenPoint_vac_split hm k f₀ 0 f (fun _ => rfl) (fun _ => 0) (fun _ => by simp)).trans
    (congr_arg (fun v : BosonicFockHilbert m => ⟪χ_dom.1, v⟫_ℂ) (bosonicFockPoincareRep_trans_zero hm χ_dom.1))
  have hb_eq := evenPoint_vac_split hm k f₀ b f (fun _ => rfl) a (fun _ => rfl)
  have hχ_pos : 0 < ‖χ_dom.1‖ ^ 2 := by
    rw [bosonicFockHilbert_norm_sq_eq_tsum]
    exact lt_of_lt_of_le (sq_pos_of_pos hχk)
      ((bosonicFockHilbert_summable_norm_sq m χ_dom.1).le_tsum k fun _ _ => sq_nonneg _)
  ⟨f, a, fun h0 => hχ_pos.ne' (by
      have h0' : ⟪χ_dom.1, χ_dom.1⟫_ℂ = 0 := h0_eq.symm.trans h0
      have hre := congr_arg (RCLike.re (K := ℂ)) h0'
      rwa [inner_self_eq_norm_sq, map_zero] at hre),
    fun heq => hb (hb_eq.symm.trans (heq.trans h0_eq))⟩

end
end SymmetryPhysics.Spacetime.Wightman
