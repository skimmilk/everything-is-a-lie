/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.GrassmannOS
import EverythingIsALie.LatticeGauge.LatticeQCD.VafaWitten
import EverythingIsALie.LatticeGauge.LatticeQCD.RectCycle

/-!
# Full Coupled 4D Dynamical-Quark Lattice QCD: Perimeter Law, String Breaking & Master Theorem

Completes the coupled 4D `SU(N)` + `N_f` dynamical Wilson-quark Lattice QCD cluster expansion
(`N ≥ 2, N_f ≥ 1`), uniting all three pillars of 4D Grassmann Lattice QCD:
1. Volume-uniform exponential **perimeter-law upper bound** throughout `InCoupledQCDWindow`
   (`qcd_4d_wilsonLoop_perimeter_upper`).
2. **Dynamical quark-loop screening lower bound** and **exact string breaking** contrasting
   dynamical QCD (`κ > 0`) with pure-gauge `SU(N)` area law (`qcd_4d_dynamical_quarks_break_area_law`).
3. Concrete `SU(3)` (`N = 3, N_f = 2`) QCD benchmark (`su3_nf2_full_qcd_benchmark`) and unified
   4D Grassmann Lattice QCD master theorem (`lattice_qcd_4d_grassmann_master`).
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.Z2D4Thermo EverythingIsALie.LatticeGauge.SU2D4Bulk
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.LatticeFreeEnergy
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory
open EverythingIsALie.LatticeGauge.SU2D4Coupled (site03 rectLink0 rectLink3 rectLoopEdges4D)
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Complex QCD Wilson Loop & Volume-Uniform Perimeter-Law Upper Bound -/

/-- Normalized complex coupled 4D dynamical-quark QCD expectation of the `R × T` Wilson loop. -/
def qcdWilsonExpect (N Nf : ℕ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ : ℝ) : ℂ :=
  (∫ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U *
      (((∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) ∂(μConfig4D N L)) /
    (qcdPartitionFnCoupled N L β κ Nf : ℂ)

private lemma qcdWilsonExpect_re_im (N Nf : ℕ) (L : Fin 4 → ℕ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β κ : ℝ) :
    (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re = qcdExpectReal N Nf L β κ (fun U => (wilsonLoop4D N hR hT y₀ z₀ U).re) ∧
    (qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im = qcdExpectReal N Nf L β κ (fun U => (wilsonLoop4D N hR hT y₀ z₀ U).im) := by
  have hcont : Continuous (fun U : Config4D N L => wilsonLoop4D N hR hT y₀ z₀ U *
      (((∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p)) * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)) :=
    (continuous_wilsonLoop4D N hR hT y₀ z₀).mul (Complex.continuous_ofReal.comp
      ((continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul
        ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow Nf)))
  have hInt := integrable_of_continuous_config4D hcont
  unfold qcdWilsonExpect qcdExpectReal; rw [Complex.div_ofReal_re, Complex.div_ofReal_im]
  constructor
  · congr 1
    exact (Complex.reCLM.integral_comp_comm hInt).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]))
  · congr 1
    exact (Complex.imCLM.integral_comp_comm hInt).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]))

private lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma qcdRatio_sharp_bounds {N Nf : ℕ} {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (U : Finset LinkZ4) (S : Finset LinkZ4) (Γ : Finset LinkClusterZ4) :
    let Λ := linkPolymersIn U
    let T := touchVerts Λ (linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1))
    0 < polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ∧
    polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ≤
      Real.exp ((1 / 4 : ℝ) * (S.card : ℝ) + ∑ F ∈ Γ, (1 / 4 : ℝ) * (F.1.card : ℝ)) := by
  intro Λ T; have hKP := (koteckyPreissDecayCond_qcd_4d hW U).toKoteckyPreissCond
  have hB := polymerZR_sdiff_ratio_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKP (T := T) (touchVerts_subset Λ _)
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) hB.1, hB.2.trans (Real.exp_le_exp.mpr ?_)⟩
  have he3 : (Real.exp 3)⁻¹ ≤ (1 / 8 : ℝ) := by
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; exact (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) exp_one_ge_two 3)
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hterm : ∀ G : LinkClusterZ4, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤ (1 / 8 : ℝ) * (Real.exp 5 / (2 : ℝ) ^ 32) ^ G.1.card := fun G => by
    have h1 : |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤ (Real.exp 2 / (2 : ℝ) ^ 32) ^ G.1.card := by
      rw [aQCD, show (G.1.card : ℝ) = (G.1.card : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact (mul_le_mul_of_nonneg_right (abs_qcdPolymerActivity_le hW G) (by positivity)).trans_eq (by rw [← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num)
    have h2 : (Real.exp 2 / (2 : ℝ) ^ 32) ^ G.1.card = ((Real.exp 3)⁻¹) ^ G.1.card * (Real.exp 5 / (2 : ℝ) ^ 32) ^ G.1.card := by
      rw [← mul_pow]; congr 1; rw [inv_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ 32), ← div_div, show Real.exp 5 / Real.exp 3 = Real.exp 2 by rw [← Real.exp_sub]; norm_num]
    have h3 : ((Real.exp 3)⁻¹) ^ G.1.card ≤ (1 / 8 : ℝ) := by
      have hG1 : 1 ≤ G.1.card := Finset.one_le_card.mpr G.2.1
      calc ((Real.exp 3)⁻¹) ^ G.1.card ≤ ((Real.exp 3)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) hG1
        _ ≤ 1 / 8 := by simpa using he3
    exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_right h3 (by positivity))
  calc ∑ G ∈ T, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G)
      ≤ (1 / 8 : ℝ) * ∑ G ∈ T, (Real.exp 5 / (2 : ℝ) ^ 32) ^ G.1.card := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun G _ => hterm G
    _ ≤ (1 / 8 : ℝ) * ((linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)).card : ℝ) := mul_le_mul_of_nonneg_left (sum_touchVerts_le U _ le_rfl) (by norm_num)
    _ ≤ (1 / 8 : ℝ) * (2 * (S.card : ℝ) + ∑ F ∈ Γ, 2 * (F.1.card : ℝ)) := mul_le_mul_of_nonneg_left
          (((by exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _) : ((linkVertsZ4 S ∪ Γ.biUnion (fun F => linkVertsZ4 F.1)).card : ℝ) ≤ ((linkVertsZ4 S).card : ℝ) + ∑ F ∈ Γ, ((linkVertsZ4 F.1).card : ℝ))).trans
            (add_le_add (by exact_mod_cast card_linkVertsZ4_le S) (Finset.sum_le_sum fun F _ => by exact_mod_cast card_linkVertsZ4_le F.1))) (by norm_num)
    _ = (1 / 4 : ℝ) * (S.card : ℝ) + ∑ F ∈ Γ, (1 / 4 : ℝ) * (F.1.card : ℝ) := by rw [mul_add, Finset.mul_sum]; congr 1; ring; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma sum_powerset_touchVerts_exp4_le (U S : Finset LinkZ4) :
    ∑ Γ ∈ (touchVerts (linkPolymersIn U) (linkVertsZ4 S)).powerset, ∏ F ∈ Γ, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card ≤ Real.exp (S.card : ℝ) := by
  rw [← Finset.prod_one_add]
  have hterm : ∀ F : LinkClusterZ4, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card ≤ (1 / 2 : ℝ) * (Real.exp 5 / (2 : ℝ) ^ 32) ^ F.1.card := fun F => by
    have h1 : (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card = ((Real.exp 1)⁻¹) ^ F.1.card * (Real.exp 5 / (2 : ℝ) ^ 32) ^ F.1.card := by
      rw [← mul_pow]; congr 1; rw [inv_mul_eq_div, div_div, mul_comm ((2 : ℝ) ^ 32), ← div_div, show Real.exp 5 / Real.exp 1 = Real.exp 4 by rw [← Real.exp_sub]; norm_num]
    have h2 : ((Real.exp 1)⁻¹) ^ F.1.card ≤ 1 / 2 := (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith [exp_one_ge_two])) (Finset.one_le_card.mpr F.2.1)).trans (by rw [pow_one, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [exp_one_ge_two])
    exact h1 ▸ mul_le_mul_of_nonneg_right h2 (by positivity)
  have hSc : ((linkVertsZ4 S).card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast card_linkVertsZ4_le S
  calc ∏ F ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S), (1 + (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card)
      ≤ Real.exp (∑ F ∈ touchVerts (linkPolymersIn U) (linkVertsZ4 S), (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) := by
        rw [Real.exp_sum]; exact Finset.prod_le_prod (fun _ _ => by positivity) fun F _ => by linarith [Real.add_one_le_exp ((Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card)]
    _ ≤ Real.exp ((1 / 2 : ℝ) * ((linkVertsZ4 S).card : ℝ)) := Real.exp_le_exp.mpr ((Finset.sum_le_sum fun F _ => hterm F).trans ((by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_touchVerts_le U (linkVertsZ4 S) le_rfl) (by norm_num))))
    _ ≤ Real.exp (S.card : ℝ) := Real.exp_le_exp.mpr (by linarith)

/-- **Volume-Uniform Perimeter-Law Upper Bound in Full 4D Dynamical-Quark Lattice QCD:**
For ALL `N ≥ 2, N_f ≥ 1`, any `(β, κ)` in `InCoupledQCDWindow N Nf β κ`, any 4D box `L`, and any
`1 ≤ R ≤ L 0`, `1 ≤ T ≤ L 3`: `‖⟨W_{R×T}⟩_{QCD}‖ ≤ 2 exp(-(3/4) · 2(R + T))`. -/
theorem qcd_4d_wilsonLoop_perimeter_upper {N Nf : ℕ} (hN : 2 ≤ N) {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (L : Fin 4 → ℕ) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ‖qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ‖ ≤ 2 * Real.exp (-(3 / 4 : ℝ) * ((2 * (R + T) : ℕ) : ℝ)) := by
  set S : Finset LinkZ4 := (rectLoopEdges4D hR hT y₀ z₀).image (embedLinkZ4 0)
  have hScard : S.card = 2 * (R + T) := card_rectLoopEdges4D_eq hR1 hT1 hR hT y₀ z₀
  have hPart : ∀ (proj : ℂ → ℝ), (∀ z : ℂ, |proj z| ≤ ‖z‖) → Continuous proj → (∀ z : ℂ, z = 0 → proj z = 0) →
      (∀ (z : ℂ) (r : ℝ), proj (z * (r : ℂ)) = proj z * r) →
      (∀ (f : Config4D N L → ℂ), Continuous f → ∫ U, proj (f U) ∂(μConfig4D N L) = proj (∫ U, f U ∂(μConfig4D N L))) →
      |qcdExpectReal N Nf L β κ (fun U => proj (wilsonLoop4D N hR hT y₀ z₀ U))| ≤ Real.exp (-(3 / 4 : ℝ) * (S.card : ℝ)) := fun proj hpb hpc hp0 hpmul hpint => by
    rw [qcdExpectReal_eq_sum_touch hW S (fun U => proj (wilsonLoop4D N hR hT y₀ z₀ U)) (hpc.comp (continuous_wilsonLoop4D N hR hT y₀ z₀)) fun U V hUV =>
      congrArg proj (wilsonLoop4D_eq_of_eq_on_edges N hR hT y₀ z₀ fun l hl => hUV l (Finset.mem_image_of_mem _ hl))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun ΓS => Real.exp (-(7 / 4 : ℝ) * (S.card : ℝ)) * ∏ F ∈ ΓS, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card) fun ΓS _ => ?_).trans ?_)
    · by_cases hcov : S ⊆ ΓS.biUnion Subtype.val
      · have hcard_le : S.card ≤ ∑ F ∈ ΓS, F.1.card := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        have hRat := qcdRatio_sharp_bounds hW (boxLinksZ4 0 L) S ΓS; dsimp only at hRat ⊢
        rw [show boxLinkPolymers 0 L = linkPolymersIn (boxLinksZ4 0 L) from rfl, abs_mul, abs_of_pos hRat.1]
        have hI : |∫ U : Config4D N L, proj (wilsonLoop4D N hR hT y₀ z₀ U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)| ≤ ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by
          have hc := (hpc.comp (continuous_wilsonLoop4D N hR hT y₀ z₀)).mul (continuous_finsetProd ΓS fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F)
          calc _ = ‖∫ U, proj (wilsonLoop4D N hR hT y₀ z₀ U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ U, ‖proj (wilsonLoop4D N hR hT y₀ z₀ U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
            _ ≤ ∫ _U, ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card ∂(μConfig4D N L) := integral_mono (integrable_of_continuous_config4D hc).norm (integrable_const _) fun U => by
                rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
                exact (mul_le_mul ((hpb _).trans (norm_wilsonLoop4D_le_one N hR hT y₀ z₀ U)) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun F _ => abs_qcdClusterIntegrand_le hW F _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ = _ := by rw [integral_const, probReal_univ, one_smul]
        have hnn : 0 ≤ ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := Finset.prod_nonneg fun _ _ => by positivity
        have hexp2 : (1 : ℝ) ≤ Real.exp (-2 * (S.card : ℝ)) * Real.exp (∑ F ∈ ΓS, (2 : ℝ) * (F.1.card : ℝ)) := by
          rw [← Real.exp_add]; refine Real.one_le_exp ?_; have hle : (S.card : ℝ) ≤ ∑ F ∈ ΓS, (F.1.card : ℝ) := by exact_mod_cast hcard_le
          rw [← Finset.mul_sum]; linarith
        refine ((mul_le_mul hI hRat.2 hRat.1.le hnn).trans (le_mul_of_one_le_right (mul_nonneg hnn (Real.exp_nonneg _)) hexp2)).trans ?_
        rw [Real.exp_add, Real.exp_sum, Real.exp_sum]
        calc _ = (Real.exp ((1 / 4 : ℝ) * (S.card : ℝ)) * Real.exp (-2 * (S.card : ℝ))) * ∏ F ∈ ΓS, ((Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card * (Real.exp ((1 / 4 : ℝ) * (F.1.card : ℝ)) * Real.exp ((2 : ℝ) * (F.1.card : ℝ)))) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]; ring
          _ ≤ Real.exp (-(7 / 4 : ℝ) * (S.card : ℝ)) * ∏ F ∈ ΓS, (Real.exp 4 / (2 : ℝ) ^ 32) ^ F.1.card := by
              rw [← Real.exp_add, show (1 / 4 : ℝ) * (S.card : ℝ) + -2 * (S.card : ℝ) = -(7 / 4 : ℝ) * (S.card : ℝ) by ring]
              refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => by positivity) fun F _ => ?_) (Real.exp_nonneg _)
              rw [← Real.exp_add, show (1 / 4 : ℝ) * (F.1.card : ℝ) + (2 : ℝ) * (F.1.card : ℝ) = (F.1.card : ℝ) * (9 / 4 : ℝ) by ring, Real.exp_nat_mul, ← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]
              exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (by positivity)) _
      · obtain ⟨e, heS, heN⟩ := Finset.not_subset.mp hcov; rcases Finset.mem_image.mp heS with ⟨l₀, hl₀, rfl⟩
        have hmiss : ∀ F ∈ ΓS, embedLinkZ4 0 l₀ ∉ F.1 := fun F hF hmem => heN (Finset.mem_biUnion.mpr ⟨F, hF, hmem⟩)
        have hz := integral_wilsonLoop_prod_eq_zero_of_missing_edge (Nf := Nf) hN hR1 hT1 hR hT y₀ z₀ β κ ΓS hl₀ hmiss
        have h0 : ∫ U : Config4D N L, proj (wilsonLoop4D N hR hT y₀ z₀ U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L) = 0 := by
          have hC : Continuous (fun U : Config4D N L => wilsonLoop4D N hR hT y₀ z₀ U * ((∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ)) :=
            (continuous_wilsonLoop4D N hR hT y₀ z₀).mul (Complex.continuous_ofReal.comp (continuous_finsetProd ΓS fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F))
          have hEq : (fun U : Config4D N L => proj (wilsonLoop4D N hR hT y₀ z₀ U) * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)) =
              fun U => proj (wilsonLoop4D N hR hT y₀ z₀ U * ((∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ)) :=
            funext fun U => (hpmul _ _).symm
          rw [hEq, hpint _ hC, hz]; exact hp0 0 rfl
        rw [h0, zero_mul, abs_zero]; positivity
    · rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans (sum_powerset_touchVerts_exp4_le (boxLinksZ4 0 L) S)) (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
  have hReIm := qcdWilsonExpect_re_im N Nf L hR hT y₀ z₀ β κ
  have hRe : |(qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).re| ≤ Real.exp (-(3 / 4 : ℝ) * (S.card : ℝ)) := by
    rw [hReIm.1]; exact hPart Complex.re Complex.abs_re_le_norm Complex.continuous_re (fun _ h => by simp [h])
      (fun z r => by simp [Complex.mul_re]) fun f hf => Complex.reCLM.integral_comp_comm (integrable_of_continuous_config4D hf)
  have hIm : |(qcdWilsonExpect N Nf L R T hR hT y₀ z₀ β κ).im| ≤ Real.exp (-(3 / 4 : ℝ) * (S.card : ℝ)) := by
    rw [hReIm.2]; exact hPart Complex.im Complex.abs_im_le_norm Complex.continuous_im (fun _ h => by simp [h])
      (fun z r => by simp [Complex.mul_im]) fun f hf => Complex.imCLM.integral_comp_comm (integrable_of_continuous_config4D hf)
  rw [← hScard]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-! ### 2. Dynamical Quark-Loop Screening Lower Bound & Exact String Breaking -/

private lemma abs_exp_sub_one_sub_le {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - 1 - x| ≤ 4 * x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, pow_one, zero_add, Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_ofNat, sq_abs] at hb
  norm_num at hb
  have h1 : |Real.exp x - 1 - x| ≤ x ^ 2 * (3 / 4) := by simpa [sub_sub] using hb
  nlinarith [sq_nonneg x]

private lemma rat_forb_sing_bounds {N Nf : ℕ} {β κ C_R Rκ : ℝ} (hW : InCoupledQCDWindow N Nf β κ)
    (hκ_pos : 0 < κ) (hCR_pos : 0 < C_R) (hRκ_eq : Rκ = 1 / (C_R * κ))
    (hActRκ : ∀ F, |qcdPolymerActivity N Nf β κ F| ≤ (Real.exp 1 / Rκ) ^ F.1.card)
    (U : Finset LinkZ4) (S : Finset LinkZ4) (F₀ : LinkClusterZ4) (hF0 : F₀.1 = S)
    (h3 : (2 : ℝ) ^ 32 * C_R * κ ≤ 1)
    (hSmall : (2 : ℝ) ^ 32 * C_R * κ * (2 * (S.card : ℝ)) ≤ 1 / 2) :
    let Λ := linkPolymersIn U
    let T := touchVerts Λ (linkVertsZ4 S ∪ ({F₀} : Finset LinkClusterZ4).biUnion (fun F => linkVertsZ4 F.1))
    (1 / 2 : ℝ) ≤ polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ∧
    polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T) / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ ≤ 2 := by
  intro Λ T
  have hKP := (koteckyPreissDecayCond_qcd_4d hW U).toKoteckyPreissCond
  have hB := polymerZR_sdiff_ratio_bounds vertIncompat_refl (fun _ _ => vertIncompat_symm) hKP (T := T) (touchVerts_subset Λ _)
  have hSum : ∑ G ∈ T, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤ 1 / 2 := by
    have hterm : ∀ G : LinkClusterZ4, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤ ((2 : ℝ) ^ 32 * C_R * κ) * (Real.exp 5 / (2 : ℝ) ^ 32) ^ G.1.card := fun G => by
      have h1 : |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G) ≤ (Real.exp 2 / Rκ) ^ G.1.card := by
        rw [aQCD, show (G.1.card : ℝ) = (G.1.card : ℝ) * 1 by ring, Real.exp_nat_mul]
        exact (mul_le_mul_of_nonneg_right (hActRκ G) (by positivity)).trans_eq (by rw [← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num)
      have h2 : Real.exp 2 / Rκ = ((2 : ℝ) ^ 32 * C_R * κ) * (Real.exp 2 / (2 : ℝ) ^ 32) := by rw [hRκ_eq]; field_simp [hκ_pos.ne', hCR_pos.ne']
      have h4 : ((2 : ℝ) ^ 32 * C_R * κ) ^ G.1.card ≤ (2 : ℝ) ^ 32 * C_R * κ := (pow_le_pow_of_le_one (by positivity) h3 (Finset.one_le_card.mpr G.2.1)).trans_eq (pow_one _)
      exact h1.trans (by rw [h2, mul_pow]; exact mul_le_mul h4 (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) (by positivity)) _) (by positivity) (by positivity))
    have hVcard : ((linkVertsZ4 S ∪ ({F₀} : Finset LinkClusterZ4).biUnion (fun F => linkVertsZ4 F.1)).card : ℝ) ≤ 2 * (S.card : ℝ) := by
      rw [Finset.singleton_biUnion, hF0, Finset.union_idempotent]; exact_mod_cast card_linkVertsZ4_le S
    calc ∑ G ∈ T, |qcdPolymerActivity N Nf β κ G| * Real.exp (aQCD G)
        ≤ ((2 : ℝ) ^ 32 * C_R * κ) * ∑ G ∈ T, (Real.exp 5 / (2 : ℝ) ^ 32) ^ G.1.card := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun G _ => hterm G
      _ ≤ ((2 : ℝ) ^ 32 * C_R * κ) * (2 * (S.card : ℝ)) := mul_le_mul_of_nonneg_left ((sum_touchVerts_le U _ le_rfl).trans hVcard) (by positivity)
      _ ≤ 1 / 2 := hSmall
  have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ 2 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num; exact exp_one_le_four
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  refine ⟨?_, hB.2.trans ((Real.exp_le_exp.mpr hSum).trans he_half)⟩
  have hinv : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by rw [Real.exp_neg, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]; exact inv_anti₀ (Real.exp_pos _) (by simpa [one_div] using he_half)
  exact hinv.trans ((Real.exp_le_exp.mpr (by linarith)).trans hB.1)

private lemma tail_sum_erased_le_aux {N Nf : ℕ} {β κ C_R Rκ : ℝ} (hN : 2 ≤ N)
    (hW : InCoupledQCDWindow N Nf β κ) (hκ_pos : 0 < κ) (hCR_pos : 0 < C_R) (hRκ_eq : Rκ = 1 / (C_R * κ))
    (hClustRκ : ∀ F U, |qcdClusterIntegrand N Nf β κ F U| ≤ (Real.exp 1 / Rκ) ^ F.1.card)
    (hle1 : (2 : ℝ) ^ 32 * C_R * κ ≤ 1)
    {L : Fin 4 → ℕ} {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (hR' : R ≤ L 0) (hT' : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (Ubox : Finset LinkZ4) :
    let C := rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
    let F₀ : LinkClusterZ4 := rectClusterZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
    let Λ := linkPolymersIn Ubox
    let forb := fun ΓS : Finset LinkClusterZ4 => touchVerts Λ (linkVertsZ4 C.edges ∪ ΓS.biUnion (fun F => linkVertsZ4 F.1))
    let rat := fun T' : Finset LinkClusterZ4 => polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) (Λ \ T') / polymerZR vertIncompat (qcdPolymerActivity N Nf β κ) Λ
    |∑ ΓS ∈ ((touchVerts Λ (linkVertsZ4 C.edges)).powerset.filter (IsCompatible vertIncompat)).erase {F₀},
      (∫ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re * (∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U)) ∂(μConfig4D N L)) * rat (forb ΓS)| ≤
      ((2 : ℝ) ^ 32 * C_R) ^ (2 * (R + T) + 1) * Real.exp (4 * ((2 * (R + T) : ℕ) : ℝ)) * κ ^ (2 * (R + T) + 1) := by
  intro C F₀ Λ forb rat
  have hS_eq : C.edges = (rectLoopEdges4D hR' hT' y₀ z₀).image (embedLinkZ4 0) := rectCycleZ4_edges_eq_image hR hT hR' hT' y₀ z₀
  have hP_card : C.edges.card = 2 * (R + T) := card_rectCycleZ4_edges hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have hF0_val : F₀.1 = C.edges := rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun ΓS => ((2 : ℝ) ^ 32 * C_R * κ) ^ (2 * (R + T) + 1) * Real.exp (2 * ((2 * (R + T) : ℕ) : ℝ)) * ∏ F ∈ ΓS, (Real.exp 3 / (2 : ℝ) ^ 32) ^ F.1.card) fun ΓS hΓS => ?_).trans ?_)
  · have hne0 : ΓS ≠ {F₀} := (Finset.mem_erase.mp hΓS).1
    by_cases hcov : C.edges ⊆ ΓS.biUnion Subtype.val
    · by_cases hprop : ∃ F ∈ ΓS, F.1 ⊂ C.edges
      · rcases hprop with ⟨F, hF, hFss⟩
        have hF0 : ∀ U, qcdClusterIntegrand N Nf β κ F U = 0 := fun U => Finset.sum_eq_zero fun s hs => by
          have ⟨hs1, hs2, hcovF⟩ := mem_coverPairs_iff.mp hs
          have hs1_empty : s.1 = ∅ := Finset.subset_empty.mp (no_plaq_subset_rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ) ▸ fun p hp => mem_plaqsInLinks_iff.mpr ((mem_plaqsInLinks_iff.mp (hs1 hp)).trans hFss.1))
          by_cases h2e : s.2 = ∅
          · rw [hs1_empty, h2e] at hcovF; simp at hcovF; exact absurd hcovF.symm F.2.1.ne_empty
          · obtain ⟨E, hEs⟩ := Finset.nonempty_iff_ne_empty.mpr h2e; have hEc := mem_clustersInLinks_iff.mp (hs2 hEs)
            obtain ⟨v, e₀, he₀, hv, huniq⟩ := C.proper_subset_has_deg_one hEc.2.1 (lt_of_le_of_lt hEc.1 hFss)
            rw [Finset.prod_eq_zero hEs (quarkLoopPerturb_eq_zero_of_deg_one N Nf κ he₀ hv huniq U), mul_zero]
        have hp0 : ∀ U : Config4D N L, ∏ G ∈ ΓS, qcdClusterIntegrand N Nf β κ G (extendBoxSUN 0 U) = 0 := fun U => Finset.prod_eq_zero hF (hF0 (extendBoxSUN 0 U))
        simp_rw [hp0, mul_zero, integral_zero, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_nonneg _)) (Finset.prod_nonneg fun _ _ => by positivity)
      · push Not at hprop
        have hP1 : 2 * (R + T) + 1 ≤ ∑ F ∈ ΓS, F.1.card := by
          have hss : C.edges ⊂ ΓS.biUnion Subtype.val := Finset.ssubset_iff_subset_ne.mpr ⟨hcov, fun hEq => hne0 (by
            have hneΓ : ΓS.Nonempty := by by_contra hem; rw [Finset.not_nonempty_iff_eq_empty.mp hem] at hEq; exact F₀.2.1.ne_empty (hF0_val.trans (by simpa using hEq))
            obtain ⟨F, hF⟩ := hneΓ
            have hFsub : F.1 ⊆ C.edges := hEq.symm ▸ Finset.subset_biUnion_of_mem Subtype.val hF
            have hFeq : F = F₀ := Subtype.ext ((eq_of_le_of_not_lt hFsub (hprop F hF)).trans hF0_val.symm)
            exact Finset.ext fun G => ⟨fun hG => Finset.mem_singleton.mpr (Subtype.ext ((eq_of_le_of_not_lt (hEq.symm ▸ Finset.subset_biUnion_of_mem Subtype.val hG) (hprop G hG)).trans hF0_val.symm)), fun hG => by rw [Finset.mem_singleton.mp hG, ← hFeq]; exact hF⟩)⟩
          exact (by rw [← hP_card]; exact Finset.card_lt_card hss : 2 * (R + T) + 1 ≤ (ΓS.biUnion Subtype.val).card).trans Finset.card_biUnion_le
        have hRat := qcdRatio_forb_bounds hW Ubox C.edges ΓS; dsimp only at hRat
        rw [abs_mul, abs_of_pos hRat.1]
        have hI : |∫ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L)| ≤ ∏ F ∈ ΓS, (Real.exp 1 / Rκ) ^ F.1.card := by
          have hc := (Complex.continuous_re.comp (continuous_wilsonLoop4D N hR' hT' y₀ z₀)).mul (continuous_finsetProd ΓS fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F)
          calc _ = ‖∫ U, _ ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ U, ‖_‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
            _ ≤ ∫ _U, ∏ F ∈ ΓS, (Real.exp 1 / Rκ) ^ F.1.card ∂(μConfig4D N L) := integral_mono (integrable_of_continuous_config4D hc).norm (integrable_const _) fun U => by
                dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
                exact (mul_le_mul ((Complex.abs_re_le_norm _).trans (norm_wilsonLoop4D_le_one N hR' hT' y₀ z₀ U)) (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun F _ => hClustRκ F _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ = _ := by rw [integral_const, probReal_univ, one_smul]
        have hfac : ∏ F ∈ ΓS, (Real.exp 1 / Rκ) ^ F.1.card ≤ ((2 : ℝ) ^ 32 * C_R * κ) ^ (2 * (R + T) + 1) * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := by
          have h1 : ∀ F : LinkClusterZ4, (Real.exp 1 / Rκ) ^ F.1.card = ((2 : ℝ) ^ 32 * C_R * κ) ^ F.1.card * (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := fun F => by
            rw [← mul_pow]; congr 1; rw [hRκ_eq]; field_simp [hκ_pos.ne', hCR_pos.ne']
          simp_rw [h1, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum (a := (2 : ℝ) ^ 32 * C_R * κ)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hle1 hP1) (Finset.prod_nonneg fun _ _ => by positivity)
        have hnn : 0 ≤ ((2 : ℝ) ^ 32 * C_R * κ) ^ (2 * (R + T) + 1) * ∏ F ∈ ΓS, (Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card := mul_nonneg (pow_nonneg (by positivity) _) (Finset.prod_nonneg fun _ _ => by positivity)
        refine (mul_le_mul (hI.trans hfac) hRat.2 hRat.1.le hnn).trans_eq ?_
        rw [hP_card, Real.exp_add, Real.exp_sum]
        calc _ = ((2 : ℝ) ^ 32 * C_R * κ) ^ (2 * (R + T) + 1) * Real.exp (2 * ((2 * (R + T) : ℕ) : ℝ)) * ∏ F ∈ ΓS, ((Real.exp 1 / (2 : ℝ) ^ 32) ^ F.1.card * Real.exp (2 * (F.1.card : ℝ))) := by rw [Finset.prod_mul_distrib]; ring
          _ = _ := by congr 1; exact Finset.prod_congr rfl fun F _ => by rw [mul_comm (2 : ℝ), Real.exp_nat_mul, ← mul_pow, div_mul_eq_mul_div, ← Real.exp_add]; norm_num
    · obtain ⟨e, heS, heN⟩ := Finset.not_subset.mp hcov; rw [hS_eq] at heS; rcases Finset.mem_image.mp heS with ⟨l₀, hl₀, rfl⟩
      have hz := integral_wilsonLoop_prod_eq_zero_of_missing_edge (Nf := Nf) hN (by omega) (by omega) hR' hT' y₀ z₀ β κ ΓS hl₀ fun F hF hmem => heN (Finset.mem_biUnion.mpr ⟨F, hF, hmem⟩)
      have hC : Continuous (fun U : Config4D N L => wilsonLoop4D N hR' hT' y₀ z₀ U * ((∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ)) :=
        (continuous_wilsonLoop4D N hR' hT' y₀ z₀).mul (Complex.continuous_ofReal.comp (continuous_finsetProd ΓS fun F _ => continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hW.2.2.1 F))
      have hre0 : ∫ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L) = 0 := by
        calc _ = ∫ U : Config4D N L, Complex.reCLM (wilsonLoop4D N hR' hT' y₀ z₀ U * ((∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ)) ∂(μConfig4D N L) :=
              integral_congr_ae (Filter.Eventually.of_forall fun U => by simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
          _ = Complex.reCLM (∫ U : Config4D N L, wilsonLoop4D N hR' hT' y₀ z₀ U * ((∏ F ∈ ΓS, qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) : ℝ) : ℂ) ∂(μConfig4D N L)) :=
              Complex.reCLM.integral_comp_comm (integrable_of_continuous_config4D hC)
          _ = 0 := by rw [hz]; simp
      rw [hre0, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_nonneg _)) (Finset.prod_nonneg fun _ _ => by positivity)
  · rw [← Finset.mul_sum]
    have hsub : ((touchVerts Λ (linkVertsZ4 C.edges)).powerset.filter (IsCompatible vertIncompat)).erase {F₀} ⊆ (touchVerts Λ (linkVertsZ4 C.edges)).powerset := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
    have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity).trans (sum_powerset_touchVerts_le Ubox C.edges (c := 3) (by norm_num))
    rw [hP_card] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_nonneg _))).trans_eq (by rw [mul_pow, mul_assoc, ← Real.exp_add, show 2 * ((2 * (R + T) : ℕ) : ℝ) + 2 * ((2 * (R + T) : ℕ) : ℝ) = 4 * ((2 * (R + T) : ℕ) : ℝ) by ring]; ring)

private lemma lead_rect_integral_ge_aux {N Nf : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} {β κ : ℝ}
    (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1) (hκ_32 : |κ| ≤ 1 / 32)
    {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) (hR' : R ≤ L 0) (hT' : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    (hlog1 : 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * (R + T)) * κ ≤ 1) :
    let P : ℕ := 2 * (R + T)
    let M_log : ℝ := 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * P)
    let M_quad : ℝ := 4 * (16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P) ^ 2
    let F₀ : LinkClusterZ4 := rectClusterZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
    ((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ P - (M_log + M_quad) * κ ^ (P + 1) ≤
      ∫ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re *
        ∏ F ∈ ({F₀} : Finset LinkClusterZ4), qcdClusterIntegrand N Nf β κ F (extendBoxSUN 0 U) ∂(μConfig4D N L) := by
  intro P M_log M_quad F₀
  let C := rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have hP_card : C.edges.card = P := card_rectCycleZ4_edges hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  simp_rw [Finset.prod_singleton, show ∀ U, qcdClusterIntegrand N Nf β κ F₀ U = quarkLoopPerturb N Nf κ C.edges U from fun U => qcdClusterIntegrand_rectClusterZ4 hR hT _ _ U]
  have hMain_ge : ((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ P ≤ ∫ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ((Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)) ∂(μConfig4D N L) := by
    have hRe : ∀ U : Config4D N L, (wilsonLoop4D N hR' hT' y₀ z₀ U).re = (1 / (N : ℝ)) * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U) := fun U => by
      unfold wilsonLoop4D suNReTr; rw [show (1 : ℂ) / (N : ℂ) = (((1 / (N : ℝ) : ℝ) : ℂ)) by push_cast; rfl, Complex.re_ofReal_mul]
    simp_rw [hRe, show ∀ U : Config4D N L, (1 / (N : ℝ)) * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U) * ((Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)) = (((Nf : ℝ) / (N : ℝ)) * (2 * κ) ^ P) * (suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)) ^ 2 from fun U => by ring]
    rw [integral_const_mul, integral_rectLoopHol4D_eq_haar (by omega) (by omega) hR' hT' y₀ z₀ (fun g => (suNReTr N g) ^ 2) ((Complex.continuous_re.comp (continuous_suN_trace N)).pow 2)]
    exact (mul_le_mul_of_nonneg_left (suNHaar_reTr_sq_ge_half hN) (by positivity)).trans_eq' (by ring)
  have hErr_pt : ∀ U : Config4D N L, |(wilsonLoop4D N hR' hT' y₀ z₀ U).re * quarkLoopPerturb N Nf κ C.edges (extendBoxSUN 0 U) -
      (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ((Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U))| ≤ (M_log + M_quad) * κ ^ (P + 1) := fun U => by
    rw [← mul_sub, abs_mul]
    have hW1 : |(wilsonLoop4D N hR' hT' y₀ z₀ U).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_wilsonLoop4D_le_one N hR' hT' y₀ z₀ U)
    have hw_le : |quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)| ≤ 16 * (Nf : ℝ) * (N : ℝ) * (16 * κ) ^ P := by
      simpa [show F₀.1 = C.edges from rfl, hP_card, abs_of_pos hκ_pos] using abs_quarkLoopLogWeight_le N Nf hκ_32 F₀.2.1 (extendBoxSUN 0 U)
    have hw_1 : |quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)| ≤ 1 := hw_le.trans (by
      rw [mul_pow]; have hkp : κ ^ P ≤ κ := (pow_le_pow_of_le_one hκ_pos.le hκ_le1 (by omega)).trans_eq (pow_one _)
      exact (show 16 * (Nf : ℝ) * (N : ℝ) * ((16 : ℝ) ^ P * κ ^ P) ≤ 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P * κ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hkp (by positivity)).trans hlog1)
    have hq_exp := abs_exp_sub_one_sub_le hw_1
    have hlog_err := abs_quarkLoopLogWeight_rect_sub_leading_le (Nf := Nf) hκ_32 hR hT hR' hT' y₀ z₀ U
    rw [abs_of_pos hκ_pos, show 4 * (R + T) = 2 * P by omega] at hlog_err
    have h2P : κ ^ (2 * P) ≤ κ ^ (P + 1) := pow_le_pow_of_le_one hκ_pos.le hκ_le1 (by omega)
    have hdiff : |quarkLoopPerturb N Nf κ C.edges (extendBoxSUN 0 U) - (Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)| ≤ (M_log + M_quad) * κ ^ (P + 1) := by
      unfold quarkLoopPerturb
      have htri : |Real.exp (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) - 1 - (Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)| ≤
          |Real.exp (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) - 1 - quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)| +
          |quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U) - (Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U)| := by
        simpa [sub_eq_add_neg, add_assoc] using abs_add_le (Real.exp (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) - 1 - quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U) - (Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U))
      have h1 : 4 * (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) ^ 2 ≤ M_quad * κ ^ (P + 1) := by
        have hsq : (quarkLoopLogWeight N Nf κ C.edges (extendBoxSUN 0 U)) ^ 2 ≤ (16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P) ^ 2 * κ ^ (2 * P) := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hw_le 2).trans_eq (by rw [mul_pow, mul_pow, ← pow_mul, mul_comm P 2]; ring)
        exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (by dsimp [M_quad]; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2P (by positivity))
      have h2 : 16 * (Nf : ℝ) * (N : ℝ) * (16 * κ) ^ (2 * P) ≤ M_log * κ ^ (P + 1) := by
        rw [mul_pow, ← mul_assoc]; exact mul_le_mul_of_nonneg_left h2P (by positivity)
      linarith [htri, hq_exp, hlog_err, h1, h2]
    exact (mul_le_mul hW1 hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcont1 : Continuous (fun U : Config4D N L => (wilsonLoop4D N hR' hT' y₀ z₀ U).re * quarkLoopPerturb N Nf κ C.edges (extendBoxSUN 0 U)) :=
    (Complex.continuous_re.comp (continuous_wilsonLoop4D N hR' hT' y₀ z₀)).mul (by
      have : (fun U : Config4D N L => quarkLoopPerturb N Nf κ C.edges (extendBoxSUN 0 U)) = fun U => qcdClusterIntegrand N Nf β κ F₀ (extendBoxSUN 0 U) := funext fun U => (qcdClusterIntegrand_rectClusterZ4 hR hT _ _ _).symm
      rw [this]; exact continuous_qcdClusterIntegrand_extendBoxSUN (Nf := Nf) 0 β hκ_32 F₀)
  have hcont2 : Continuous (fun U : Config4D N L => (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ((Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U))) :=
    (Complex.continuous_re.comp (continuous_wilsonLoop4D N hR' hT' y₀ z₀)).mul (continuous_const.mul (Complex.continuous_re.comp ((continuous_suN_trace N).comp ((((continuous_prodPath fun x => continuous_apply (rectLink0 hR' y₀ z₀ x 0)).mul (continuous_prodPath fun t => continuous_apply (rectLink3 hT' y₀ z₀ ⟨R, Nat.lt_succ_of_le hR'⟩ t))).mul (continuous_prodPath fun x => continuous_apply (rectLink0 hR' y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT'⟩)).inv).mul (continuous_prodPath fun t => continuous_apply (rectLink3 hT' y₀ z₀ 0 t)).inv))))
  have hInt_diff : |∫ U : Config4D N L, ((wilsonLoop4D N hR' hT' y₀ z₀ U).re * quarkLoopPerturb N Nf κ C.edges (extendBoxSUN 0 U) - (wilsonLoop4D N hR' hT' y₀ z₀ U).re * ((Nf : ℝ) * (2 * κ) ^ P * suNReTr N (rectLoopHol4D N hR' hT' y₀ z₀ U))) ∂(μConfig4D N L)| ≤ (M_log + M_quad) * κ ^ (P + 1) := by
    calc _ = ‖∫ U, _ ∂(μConfig4D N L)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ U, ‖_‖ ∂(μConfig4D N L) := norm_integral_le_integral_norm _
      _ ≤ ∫ _U, (M_log + M_quad) * κ ^ (P + 1) ∂(μConfig4D N L) := integral_mono (integrable_of_continuous_config4D (hcont1.sub hcont2)).norm (integrable_const _) fun U => by rw [Real.norm_eq_abs]; exact hErr_pt U
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  rw [integral_sub (integrable_of_continuous_config4D hcont1) (integrable_of_continuous_config4D hcont2)] at hInt_diff
  linarith [(abs_le.mp hInt_diff).1, hMain_ge]

private lemma sing_mem_compat_touchVerts (Ubox S : Finset LinkZ4) (F₀ : LinkClusterZ4)
    (hF0 : F₀.1 = S) (hsub : S ⊆ Ubox) :
    ({F₀} : Finset LinkClusterZ4) ∈ (touchVerts (linkPolymersIn Ubox) (linkVertsZ4 S)).powerset.filter (IsCompatible vertIncompat) := by
  have hbox : F₀ ∈ linkPolymersIn Ubox := mem_linkPolymersIn_iff.mpr (hF0.symm ▸ hsub)
  have htouch : F₀ ∈ touchVerts (linkPolymersIn Ubox) (linkVertsZ4 S) := Finset.mem_filter.mpr ⟨hbox,
    Finset.not_disjoint_iff.mpr (let ⟨e, he⟩ := F₀.2.1; ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp [linkEndsZ4]⟩,
      Finset.mem_biUnion.mpr ⟨e, hF0 ▸ he, by simp [linkEndsZ4]⟩⟩)⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr htouch),
    fun a ha b hb hne => absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hne⟩

private lemma qcd_rect_re_ge_given_couplings {N Nf : ℕ} (hN : 2 ≤ N) (hNf : 1 ≤ Nf)
    {β κ C_R Rκ : ℝ} (hW_QCD : InCoupledQCDWindow N Nf β κ) (hκ_pos : 0 < κ) (hκ_le1 : κ ≤ 1)
    (hCR_pos : 0 < C_R) (hRκ_eq : Rκ = 1 / (C_R * κ))
    (hClustRκ : ∀ F U, |qcdClusterIntegrand N Nf β κ F U| ≤ (Real.exp 1 / Rκ) ^ F.1.card)
    (hActRκ : ∀ F, |qcdPolymerActivity N Nf β κ F| ≤ (Real.exp 1 / Rκ) ^ F.1.card)
    (hle1 : (2 : ℝ) ^ 32 * C_R * κ ≤ 1)
    {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T)
    (hSmall : (2 : ℝ) ^ 32 * C_R * κ * (2 * ((2 * (R + T) : ℕ) : ℝ)) ≤ 1 / 2)
    (hlog1 : 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * (R + T)) * κ ≤ 1)
    (hErr_small : (((2 : ℝ) ^ 32 * C_R) ^ (2 * (R + T) + 1) * Real.exp (4 * ((2 * (R + T) : ℕ) : ℝ)) +
        2 * (16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * (2 * (R + T))) + 4 * (16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * (R + T))) ^ 2)) *
        κ ^ (2 * (R + T) + 1) ≤ ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)))
    (L : Fin 4 → ℕ) (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR' hT' y₀ z₀ β κ).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNfpos : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast (by omega : 0 < Nf)
  let C := rectCycleZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ); let F₀ : LinkClusterZ4 := rectClusterZ4 hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have hS_eq : C.edges = (rectLoopEdges4D hR' hT' y₀ z₀).image (embedLinkZ4 0) := rectCycleZ4_edges_eq_image hR hT hR' hT' y₀ z₀
  have hP_card : C.edges.card = 2 * (R + T) := card_rectCycleZ4_edges hR hT (y₀.1 : ℤ) (z₀.1 : ℤ)
  have hCsub : C.edges ⊆ boxLinksZ4 0 L := fun e he => by
    rw [hS_eq, Finset.mem_image] at he; rcases he with ⟨l, _, rfl⟩; exact mem_boxLinksZ4_iff.mpr ⟨l, rfl⟩
  rw [(qcdWilsonExpect_re_im N Nf L hR' hT' y₀ z₀ β κ).1,
    qcdExpectReal_eq_sum_touch hW_QCD C.edges (fun U => (wilsonLoop4D N hR' hT' y₀ z₀ U).re) (Complex.continuous_re.comp (continuous_wilsonLoop4D N hR' hT' y₀ z₀))
      fun U V hUV => congrArg Complex.re (wilsonLoop4D_eq_of_eq_on_edges N hR' hT' y₀ z₀ fun l hl => hUV l (hS_eq ▸ Finset.mem_image_of_mem _ hl))]
  rw [show boxLinkPolymers 0 L = linkPolymersIn (boxLinksZ4 0 L) from rfl]
  generalize boxLinksZ4 0 L = Ubox at hCsub ⊢
  rw [← Finset.add_sum_erase _ _ (sing_mem_compat_touchVerts Ubox C.edges F₀ rfl hCsub)]
  have hRat0_bnds := rat_forb_sing_bounds hW_QCD hκ_pos hCR_pos hRκ_eq hActRκ Ubox C.edges F₀ rfl hle1 (by simpa [hP_card] using hSmall)
  dsimp only at hRat0_bnds
  have hTail_le := tail_sum_erased_le_aux hN hW_QCD hκ_pos hCR_pos hRκ_eq hClustRκ hle1 hR hT hR' hT' y₀ z₀ Ubox
  dsimp only at hTail_le
  have hLead_ge := lead_rect_integral_ge_aux (β := β) hN hκ_pos hκ_le1 hW_QCD.2.2.1 hR hT hR' hT' y₀ z₀ hlog1
  dsimp only at hLead_ge
  have hCombine : ∀ (M_t M_lq I0 r0 T0 : ℝ), 0 ≤ M_lq →
      ((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) - M_lq * κ ^ (2 * (R + T) + 1) ≤ I0 →
      (1 / 2 : ℝ) ≤ r0 → r0 ≤ 2 → |T0| ≤ M_t * κ ^ (2 * (R + T) + 1) →
      (M_t + 2 * M_lq) * κ ^ (2 * (R + T) + 1) ≤ ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) →
      ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ≤ I0 * r0 + T0 := fun M_t M_lq I0 r0 T0 hMlq hI hr1 hr2 hT0 hEs => by
    have h1 := mul_le_mul_of_nonneg_right hI (show 0 ≤ r0 by linarith)
    have h2 : ((Nf : ℝ) / (4 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ≤ (((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T))) * r0 :=
      (mul_le_mul_of_nonneg_left hr1 (show (0 : ℝ) ≤ ((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) by positivity)).trans_eq' (by ring)
    have h3 : (M_lq * κ ^ (2 * (R + T) + 1)) * r0 ≤ 2 * M_lq * κ ^ (2 * (R + T) + 1) := by nlinarith [mul_nonneg hMlq (pow_nonneg hκ_pos.le (2 * (R + T) + 1))]
    have h4 : ((Nf : ℝ) / (4 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) = 4 * (((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T))) := by ring
    have h4p : 0 ≤ ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) := by positivity
    have h5 := sub_mul (((Nf : ℝ) / (2 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T))) (M_lq * κ ^ (2 * (R + T) + 1)) r0
    have h6 := add_mul M_t (2 * M_lq) (κ ^ (2 * (R + T) + 1))
    linarith [(abs_le.mp hT0).1, hEs, h1, h2, h3, h4, h4p, h5, h6]
  dsimp only; exact hCombine _ _ _ _ _ (by positivity) hLead_ge hRat0_bnds.1 hRat0_bnds.2 hTail_le hErr_small

/-- **Dynamical Quark-Loop Screening Lower Bound & Exact String Breaking in Full 4D Lattice QCD:**
For EVERY `N ≥ 2` (including `SU(3)`), `N_f ≥ 1`, and every `(0, 3)` rectangle `R × T` (`R, T ≥ 2`),
there exist explicit volume-independent couplings `β > 0, κ > 0` in BOTH `InCoupledQCDWindow N Nf β κ`
and `InStrongCouplingWindow β` such that for **EVERY** 4D box `L` containing the rectangle:
1. Pure-gauge `SU(N)` Yang–Mills (`κ = 0`) obeys the area law `‖⟨W_{R×T}⟩_YM‖ ≤ exp(-σ(β) R T)`;
2. Dynamical sea quarks (`κ > 0`) strictly break that area-law ceiling uniformly in volume `L`:
   `exp(-σ(β) R T) < (N_f / (16 N)) (2 κ)^{2(R+T)} ≤ Re ⟨W_{R×T}⟩_{QCD}`;
3. Full dynamical QCD obeys the volume-uniform perimeter-law upper bound
   `‖⟨W_{R×T}⟩_{QCD}‖ ≤ 2 exp(-(3/4) · 2(R + T))`. -/
theorem qcd_4d_dynamical_quarks_break_area_law {N Nf : ℕ} (hN : 2 ≤ N) (hNf : 1 ≤ Nf)
    {R T : ℕ} (hR : 2 ≤ R) (hT : 2 ≤ T) :
    ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ InCoupledQCDWindow N Nf β κ ∧ InStrongCouplingWindow β ∧
      ∀ (L : Fin 4 → ℕ) (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖wilsonExpect4D N L R T hR' hT' y₀ z₀ β‖ ≤ Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) ∧
        Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) < ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ∧
        ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR' hT' y₀ z₀ β κ).re ∧
        ‖qcdWilsonExpect N Nf L R T hR' hT' y₀ z₀ β κ‖ ≤ 2 * Real.exp (-(3 / 4 : ℝ) * ((2 * (R + T) : ℕ) : ℝ)) := by
  set P : ℕ := 2 * (R + T)
  have hP8 : 8 ≤ P := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNfpos : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast (by omega : 0 < Nf)
  have h2_NfN : (2 : ℝ) ≤ (Nf : ℝ) * (N : ℝ) := by exact_mod_cast (by nlinarith : (2 : ℕ) ≤ Nf * N)
  let C_R : ℝ := (2 : ℝ) ^ 31 * (Nf : ℝ) * (N : ℝ)
  have hCR_ge : (2 : ℝ) ^ 32 ≤ C_R := by dsimp [C_R]; nlinarith
  have hCR_pos : 0 < C_R := by linarith
  let M_tail : ℝ := ((2 : ℝ) ^ 32 * C_R) ^ (P + 1) * Real.exp (4 * (P : ℝ))
  let M_log : ℝ := 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ (2 * P)
  let M_quad : ℝ := 4 * (16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P) ^ 2
  let c_lead : ℝ := ((Nf : ℝ) / (16 * (N : ℝ))) * (2 : ℝ) ^ P
  have hc_pos : 0 < c_lead := by positivity
  let D : ℝ := max ((2 : ℝ) ^ 32 * C_R * (4 * (P : ℝ) + 1)) (max (32 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P) ((M_tail + 2 * (M_log + M_quad)) / c_lead + 1))
  have hD_ge1 : (2 : ℝ) ^ 32 * C_R * (4 * (P : ℝ) + 1) ≤ D := le_max_left _ _
  have hD_ge2 : 32 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD_ge3 : (M_tail + 2 * (M_log + M_quad)) / c_lead + 1 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge1
  let κ : ℝ := 1 / D
  have hκ_pos : 0 < κ := by positivity
  have hκ_le1 : κ ≤ 1 := by rw [div_le_one hD_pos]; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 32 * C_R * (4 * (P : ℝ) + 1) by nlinarith [Nat.cast_nonneg (α := ℝ) P]]
  let Rκ : ℝ := 1 / (C_R * κ)
  have hRκ_eq : Rκ = D / C_R := by dsimp [Rκ, κ]; field_simp [hD_pos.ne', hCR_pos.ne']
  have hRκ_ge : (2 : ℝ) ^ 32 ≤ Rκ := by rw [hRκ_eq, le_div_iff₀ hCR_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) P]
  have hRκ_1 : 1 ≤ Rκ := by linarith
  have hκ_32 : |κ| ≤ 1 / 32 := by rw [abs_of_pos hκ_pos, div_le_div_iff₀ hD_pos (by norm_num)]; nlinarith [Nat.cast_nonneg (α := ℝ) P]
  have hκ_R1 : (2 : ℝ) ^ 21 * Rκ * |κ| ≤ 1 / 2 := by rw [abs_of_pos hκ_pos]; dsimp [Rκ, C_R]; field_simp [hκ_pos.ne', hNfpos.ne', hNpos.ne']; nlinarith
  have hκ_R2 : (2 : ℝ) ^ 30 * Rκ * (Nf : ℝ) * (N : ℝ) * |κ| ≤ 1 / 2 := by rw [abs_of_pos hκ_pos]; dsimp [Rκ, C_R]; field_simp [hκ_pos.ne', hNfpos.ne', hNpos.ne']; norm_num
  have hκ_53 : (2 : ℝ) ^ 53 * |κ| ≤ 1 / 2 := by
    have : (2 : ℝ) ^ 53 * |κ| ≤ (2 : ℝ) ^ 21 * Rκ * |κ| := by rw [show (2 : ℝ) ^ 53 = (2 : ℝ) ^ 21 * (2 : ℝ) ^ 32 by norm_num]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRκ_ge (by positivity)) (abs_nonneg _)
    linarith
  have hκ_62 : (2 : ℝ) ^ 62 * (Nf : ℝ) * (N : ℝ) * |κ| ≤ 1 / 2 := by
    have : (2 : ℝ) ^ 62 * (Nf : ℝ) * (N : ℝ) * |κ| ≤ (2 : ℝ) ^ 30 * Rκ * (Nf : ℝ) * (N : ℝ) * |κ| := by rw [show (2 : ℝ) ^ 62 = (2 : ℝ) ^ 30 * (2 : ℝ) ^ 32 by norm_num]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRκ_ge (by positivity)) hNfpos.le) hNpos.le) (abs_nonneg _)
    linarith
  let ε : ℝ := min ((1 / 2 : ℝ) / (6 * Rκ ^ 4)) ((min (1 / 2 : ℝ) (c_lead * κ ^ P / 2)) / ((2 : ℝ) ^ 45 * Real.exp 5))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let β : ℝ := Real.log (1 + ε) / 2
  have hβ_pos : 0 < β := div_pos (Real.log_pos (by linarith)) zero_lt_two
  have hexpβ : Real.exp (2 * β) - 1 = ε := by rw [show 2 * β = Real.log (1 + ε) by dsimp [β]; ring, Real.exp_log (by linarith)]; ring
  have hPlaq_Rκ : 6 * Rκ ^ 4 * (Real.exp (2 * β) - 1) ≤ 1 / 2 := by
    rw [hexpβ]; exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hW_QCD : InCoupledQCDWindow N Nf β κ := ⟨hβ_pos.le,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRκ_ge 4) (by norm_num)) (by rw [hexpβ]; exact hε_pos.le)).trans hPlaq_Rκ,
    hκ_32, hκ_53, hκ_62⟩
  have hq_le : suNCoupledDecayBase β ≤ min (1 / 2 : ℝ) (c_lead * κ ^ P / 2) := by
    unfold suNCoupledDecayBase; rw [hexpβ]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hW_YM : InStrongCouplingWindow β := ⟨hβ_pos, lt_of_le_of_lt (hq_le.trans (min_le_left _ _)) (by norm_num)⟩
  have hClustRκ : ∀ F U, |qcdClusterIntegrand N Nf β κ F U| ≤ (Real.exp 1 / Rκ) ^ F.1.card :=
    abs_qcdClusterIntegrand_le_of_R hRκ_1 hβ_pos.le hPlaq_Rκ hκ_32 hκ_R1 hκ_R2
  have hActRκ : ∀ F, |qcdPolymerActivity N Nf β κ F| ≤ (Real.exp 1 / Rκ) ^ F.1.card := fun F => by
    unfold qcdPolymerActivity
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : { e : LinkZ4 // e ∈ F.1 } => suNHaarMeasure N)
      (f := fun u : { e : LinkZ4 // e ∈ F.1 } → CompactSU N => qcdClusterIntegrand N Nf β κ F (extendByOneSUN u))
      (C := (Real.exp 1 / Rκ) ^ F.1.card) (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hClustRκ F (extendByOneSUN u))
    simpa [Real.norm_eq_abs, probReal_univ] using h
  have hle1 : (2 : ℝ) ^ 32 * C_R * κ ≤ 1 := by dsimp [κ]; rw [mul_one_div, div_le_one hD_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) P]
  have hSmall : (2 : ℝ) ^ 32 * C_R * κ * (2 * (P : ℝ)) ≤ 1 / 2 := by
    dsimp [κ]; rw [show (2 : ℝ) ^ 32 * C_R * (1 / D) * (2 * (P : ℝ)) = ((2 : ℝ) ^ 32 * C_R * (2 * (P : ℝ))) / D by ring, div_le_iff₀ hD_pos]; nlinarith
  refine ⟨β, κ, hβ_pos, hκ_pos, hW_QCD, hW_YM, fun L hR' hT' y₀ z₀ => ?_⟩
  have hArea := wilsonExpect4D_area_law_uniform hN hW_YM L R T (by omega) (by omega) hR' hT' y₀ z₀
  have hPerim := qcd_4d_wilsonLoop_perimeter_upper hN hW_QCD L R T (by omega) (by omega) hR' hT' y₀ z₀
  have hArea_lt : Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) < ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ P := by
    have hqPos : 0 < suNCoupledDecayBase β := mul_pos (by positivity) (by rw [hexpβ]; exact hε_pos)
    rw [show Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) = (suNCoupledDecayBase β) ^ (R * T) by
      unfold suNCoupledStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]]
    have h1 : (suNCoupledDecayBase β) ^ (R * T) ≤ suNCoupledDecayBase β :=
      (pow_le_pow_of_le_one hqPos.le hW_YM.2.le (by nlinarith : 1 ≤ R * T)).trans_eq (pow_one _)
    have h2 : c_lead * κ ^ P = ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ P := by dsimp [c_lead]; rw [mul_pow]; ring
    linarith [h1, hq_le.trans (min_le_right _ _), mul_pos hc_pos (pow_pos hκ_pos P)]
  refine ⟨hArea, hArea_lt, ?_, hPerim⟩
  have hlog1 : 16 * (Nf : ℝ) * (N : ℝ) * (16 : ℝ) ^ P * κ ≤ 1 := by
    dsimp [κ]; rw [mul_one_div, div_le_one hD_pos]; linarith
  have hErr_small : (M_tail + 2 * (M_log + M_quad)) * κ ^ (P + 1) ≤ ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ P := by
    have h1 : (M_tail + 2 * (M_log + M_quad)) * κ ≤ c_lead := by dsimp [κ]; rw [mul_one_div, div_le_iff₀ hD_pos]; have := (div_le_iff₀ hc_pos).mp (by linarith : (M_tail + 2 * (M_log + M_quad)) / c_lead ≤ D); linarith
    calc (M_tail + 2 * (M_log + M_quad)) * κ ^ (P + 1) = ((M_tail + 2 * (M_log + M_quad)) * κ) * κ ^ P := by rw [pow_succ]; ring
      _ ≤ c_lead * κ ^ P := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ P := by dsimp [c_lead]; rw [mul_pow]; ring
  exact qcd_rect_re_ge_given_couplings hN hNf hW_QCD hκ_pos hκ_le1 hCR_pos rfl hClustRκ hActRκ hle1 hR hT hSmall hlog1 hErr_small L hR' hT' y₀ z₀

/-! ### 3. Concrete `SU(3)` (`N = 3, N_f = 2`) QCD Benchmark & Unified Master Theorem -/

/-- **Concrete `SU(3)` (`N = 3, N_f = 2`) Full 4D Dynamical-Quark Lattice QCD Benchmark.** -/
theorem su3_nf2_full_qcd_benchmark :
    (∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ InCoupledQCDWindow 3 2 β κ) ∧
    (∀ {β κ : ℝ}, InCoupledQCDWindow 3 2 β κ →
      (∀ L : Fin 4 → ℕ, 0 < qcdPartitionFnCoupled 3 L β κ 2) ∧
      Filter.Tendsto (fun n : ℕ => Real.log (qcdPartitionFnCoupled 3 (fun _ => n + 1) β κ 2) / (((n + 1 : ℕ) : ℝ) ^ 4))
        Filter.atTop (nhds (qcdFreeEnergyDensity 3 2 β κ)) ∧
      (∀ (L : Fin 4 → ℕ) (R T : ℕ), 1 ≤ R → 1 ≤ T → ∀ (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
        ‖qcdWilsonExpect 3 2 L R T hR hT y₀ z₀ β κ‖ ≤ 2 * Real.exp (-(3 / 4 : ℝ) * ((2 * (R + T) : ℕ) : ℝ)))) ∧
    (∀ {R T : ℕ}, 2 ≤ R → 2 ≤ T →
      ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ InCoupledQCDWindow 3 2 β κ ∧ InStrongCouplingWindow β ∧
        ∀ (L : Fin 4 → ℕ) (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
          ‖wilsonExpect4D 3 L R T hR' hT' y₀ z₀ β‖ ≤ Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) ∧
          Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) < ((2 : ℝ) / 48) * (2 * κ) ^ (2 * (R + T)) ∧
          ((2 : ℝ) / 48) * (2 * κ) ^ (2 * (R + T)) ≤ (qcdWilsonExpect 3 2 L R T hR' hT' y₀ z₀ β κ).re) := by
  refine ⟨exists_inCoupledQCDWindow 3 2, fun hW => ⟨fun L => qcdPartitionFnCoupled_pos L hW, ?_,
      fun L R T hR1 hT1 hR hT y₀ z₀ => qcd_4d_wilsonLoop_perimeter_upper (by decide) hW L R T hR1 hT1 hR hT y₀ z₀⟩,
    fun hR hT => by
      obtain ⟨β, κ, hβ, hκ, hWQ, hWY, hAll⟩ := qcd_4d_dynamical_quarks_break_area_law (N := 3) (Nf := 2) (by decide) (by decide) hR hT
      refine ⟨β, κ, hβ, hκ, hWQ, hWY, fun L hR' hT' y₀ z₀ => ?_⟩
      have h := hAll L hR' hT' y₀ z₀
      have hc : ((2 : ℕ) : ℝ) / (16 * ((3 : ℕ) : ℝ)) = (2 : ℝ) / 48 := by norm_num
      rw [hc] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩⟩
  have ht := tendsto_qcd_4d_freeEnergyDensity hW (fun n _ => n + 1) (fun _ => Filter.tendsto_add_atTop_nat 1)
  simpa [Fin.prod_univ_four, pow_succ] using ht

/-- **Unified 4D Lattice QCD with Real Grassmann / Berezin Fermions Master Theorem:**
Combines (1) full Grassmann-and-gauge 4D OS reflection positivity (including quark bilinears and
`SU(3)` baryons), (2) Vafa–Witten / Weingarten pion positivity and exact meson dominance,
(3) coupled 4D dynamical-quark polymer convergence, strict positivity of `Z_QCD`, infinite-volume
free-energy density, and volume-uniform exponential decay of connected local correlations, and
(4) volume-uniform perimeter-law upper bound and dynamical quark-loop string breaking for all `N ≥ 2, N_f ≥ 1`. -/
theorem lattice_qcd_4d_grassmann_master :
    (∀ (Lx Ly Lz T : ℕ) (N NfPairs : ℕ) {β κ : ℝ}, 0 ≤ β → |κ| < 1 / 8 →
      ∀ (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))),
        (∀ S, Continuous fun U => F U S) →
        (∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfigSUN4D uC₁ uP uM₁) = F (mergeConfigSUN4D uC₂ uP uM₂)) →
        (osGrassmannExpectQCD N β κ NfPairs F).im = 0 ∧ 0 ≤ (osGrassmannExpectQCD N β κ NfPairs F).re) ∧
    (∀ (L : Fin 4 → ℕ) (N : ℕ) (β : ℝ) {κ : ℝ}, |κ| < 1 / 8 →
      ∀ {Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ}, Γ₁ᴴ * Γ₁ = 1 → Γ₂ᴴ * Γ₂ = 1 → ∀ (x y : Site4D L),
        0 ≤ (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re ∧
        ‖qcdTwoFlavorGrassmannExpect N β κ (chargedMesonOp Γ₁ x * chargedMesonBarOp Γ₂ y)‖ ≤
          (qcdTwoFlavorGrassmannExpect N β κ (chargedPionOp x * chargedPionBarOp y)).re) ∧
    (∀ (N Nf : ℕ) {β κ : ℝ}, InCoupledQCDWindow N Nf β κ →
      (∀ L : Fin 4 → ℕ, 0 < qcdPartitionFnCoupled N L β κ Nf) ∧
      (∀ (Lseq : ℕ → Fin 4 → ℕ), (∀ μ, Filter.Tendsto (fun n => Lseq n μ) Filter.atTop Filter.atTop) →
        Filter.Tendsto (fun n => Real.log (qcdPartitionFnCoupled N (Lseq n) β κ Nf) / (∏ μ : Fin 4, (Lseq n μ : ℝ)))
          Filter.atTop (nhds (qcdFreeEnergyDensity N Nf β κ))) ∧
      (∀ (L : Fin 4 → ℕ) (A B : Finset LinkZ4) (f₁ f₂ : Config4D N L → ℝ) {M₁ M₂ : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ →
        Continuous f₁ → Continuous f₂ → (∀ U, |f₁ U| ≤ M₁) → (∀ U, |f₂ U| ≤ M₂) →
        (∀ U V, (∀ l, embedLinkZ4 0 l ∈ A → U l = V l) → f₁ U = f₁ V) →
        (∀ U V, (∀ l, embedLinkZ4 0 l ∈ B → U l = V l) → f₂ U = f₂ V) →
        ∀ d, (∀ u ∈ linkVertsZ4 A, ∀ v ∈ linkVertsZ4 B, d ≤ siteL1Dist u v) →
          |qcdExpectReal N Nf L β κ (fun U => f₁ U * f₂ U) - qcdExpectReal N Nf L β κ f₁ * qcdExpectReal N Nf L β κ f₂| ≤
            8 * M₁ * M₂ * ((B.card : ℝ) + 1) * Real.exp (6 * (A.card : ℝ) + 6 * (B.card : ℝ)) * Real.exp (-(d : ℝ)))) ∧
    (∀ {N Nf : ℕ}, 2 ≤ N → 1 ≤ Nf → ∀ {R T : ℕ}, 2 ≤ R → 2 ≤ T →
      ∃ β κ : ℝ, 0 < β ∧ 0 < κ ∧ InCoupledQCDWindow N Nf β κ ∧ InStrongCouplingWindow β ∧
        ∀ (L : Fin 4 → ℕ) (hR' : R ≤ L 0) (hT' : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)),
          ‖wilsonExpect4D N L R T hR' hT' y₀ z₀ β‖ ≤ Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) ∧
          Real.exp (-suNCoupledStringTension β * ((R * T : ℕ) : ℝ)) < ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ∧
          ((Nf : ℝ) / (16 * (N : ℝ))) * (2 * κ) ^ (2 * (R + T)) ≤ (qcdWilsonExpect N Nf L R T hR' hT' y₀ z₀ β κ).re ∧
          ‖qcdWilsonExpect N Nf L R T hR' hT' y₀ z₀ β κ‖ ≤ 2 * Real.exp (-(3 / 4 : ℝ) * ((2 * (R + T) : ℕ) : ℝ))) :=
  ⟨fun _ _ _ _ N NfPairs _ _ hβ hκ _ hFc hFs => wilson_qcd_4d_grassmann_os_reflection_positivity N hβ hκ NfPairs hFc hFs,
   fun _ N β _ hκ _ _ hΓ₁ hΓ₂ x y => ⟨(qcdTwoFlavorGrassmannExpect_pion_eq_and_nonneg N β hκ x y).2.2, (vafa_witten_weingarten_pion_dominance N β hκ hΓ₁ hΓ₂ x y).1⟩,
   fun _ _ _ _ hW => ⟨fun L => qcdPartitionFnCoupled_pos L hW, fun Lseq hL => tendsto_qcd_4d_freeEnergyDensity hW Lseq hL,
     fun L A B f₁ f₂ _ _ hM₁ hM₂ hf1c hf2c hf1b hf2b hf1l hf2l d hd => qcd_4d_connected_corr_exp_decay hW L A B f₁ f₂ hM₁ hM₂ hf1c hf2c hf1b hf2b hf1l hf2l d hd⟩,
   fun {_ _} hN hNf {_ _} hR hT => qcd_4d_dynamical_quarks_break_area_law hN hNf hR hT⟩

end

end EverythingIsALie.LatticeGauge.WilsonFermions4D
