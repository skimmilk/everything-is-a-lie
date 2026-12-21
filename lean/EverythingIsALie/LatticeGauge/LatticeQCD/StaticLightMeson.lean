/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.QCDOSBulk

/-!
# Crossing-Link Grassmann+Gauge OS Positivity & Static-Light Two-Meson Wick Contraction
Extends Grassmann+gauge Osterwalder–Seiler reflection positivity on `symL4` to observables coupled
across the temporal cut by factorizable crossing-link matrices (`osCrossPairingNum`,
`wilson_qcd_4d_cross_grassmann_os_nonneg`, `wilson_qcd_4d_cross_grassmann_os_cauchy_schwarz`), and
evaluates the exact Grassmann–Berezin Wick contraction for the flavor-non-singlet two-meson
broken-string state in 4D `SU(N)` Wilson-fermion Lattice QCD (`osCrossPairingNum_twoMeson_eq`). -/
namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.Grassmann EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real
noncomputable section
/-! ### 1. Algebraic Gram Cauchy–Schwarz & Crossing-Link Grassmann+Gauge OS Positivity -/
section CrossGrassmannOS

/-- Pure algebraic Cauchy–Schwarz for a 2×2 positive-semidefinite Hermitian Gram matrix. -/
theorem os_gram_cauchy_schwarz {a b : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hform : ∀ c₁ c₂ : ℂ,
      0 ≤ (star c₁ * c₁ * (a : ℂ) + star c₁ * c₂ * z + star c₂ * c₁ * star z + star c₂ * c₂ * (b : ℂ)).re) :
    ‖z‖ ^ 2 ≤ a * b := by
  have hns : (z * star z).re = ‖z‖ ^ 2 := by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hEval : ∀ r s : ℝ, (star (r : ℂ) * (r : ℂ) * (a : ℂ) + star (r : ℂ) * (-(s : ℂ) * star z) * z +
      star (-(s : ℂ) * star z) * (r : ℂ) * star z + star (-(s : ℂ) * star z) * (-(s : ℂ) * star z) * (b : ℂ)).re =
      r * r * a - 2 * r * s * ‖z‖ ^ 2 + s * s * ‖z‖ ^ 2 * b := fun r s => by
    have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r; have hss : star (s : ℂ) = (s : ℂ) := Complex.conj_ofReal s
    have h1 : (star (r : ℂ) * (r : ℂ) * (a : ℂ)).re = r * r * a := by rw [hsr]; norm_cast
    have h2 : (star (r : ℂ) * (-(s : ℂ) * star z) * z).re = -r * s * ‖z‖ ^ 2 := by rw [hsr, show (r : ℂ) * (-(s : ℂ) * star z) * z = ((-r * s : ℝ) : ℂ) * (z * star z) by push_cast; ring, Complex.re_ofReal_mul, hns]
    have h3 : (star (-(s : ℂ) * star z) * (r : ℂ) * star z).re = -r * s * ‖z‖ ^ 2 := by rw [star_mul', star_neg, star_star, hss, show -(s : ℂ) * z * (r : ℂ) * star z = ((-r * s : ℝ) : ℂ) * (z * star z) by push_cast; ring, Complex.re_ofReal_mul, hns]
    have h4 : (star (-(s : ℂ) * star z) * (-(s : ℂ) * star z) * (b : ℂ)).re = s * s * ‖z‖ ^ 2 * b := by rw [star_mul', star_neg, star_star, hss, show -(s : ℂ) * z * (-(s : ℂ) * star z) * (b : ℂ) = ((s * s * b : ℝ) : ℂ) * (z * star z) by push_cast; ring, Complex.re_ofReal_mul, hns]; ring
    simp only [Complex.add_re, h1, h2, h3, h4]; ring
  by_cases hb0 : b = 0
  · subst hb0; by_contra hgt; push Not at hgt; have hz0 : ‖z‖ ≠ 0 := fun h => by rw [h] at hgt; norm_num at hgt
    have h := hform 1 (-(((a + 1) / (2 * ‖z‖ ^ 2) : ℝ) : ℂ) * star z); rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, hEval] at h
    have heq : 2 * 1 * ((a + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = a + 1 := by field_simp [hz0]
    linarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0); have h := hform (b : ℂ) (-((1 : ℝ) : ℂ) * star z); rw [hEval] at h; nlinarith

variable {N Lx Ly Lz T : ℕ}

/-- Crossing-link-dressed full Grassmann+gauge OS pairing numerator on `symL4 Lx Ly Lz T`. -/
def osCrossPairingNum (N Nf : ℕ) (β κ : ℝ) {ι : Type*} [Fintype ι]
    (M : CrossConfigSUN4D N Lx Ly Lz T → Matrix ι ι ℂ)
    (F G : ι → SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)) : ℂ :=
  ∫ U, (wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i : ι, ∑ j : ι, M (fun e => U e.1) i j *
    berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) *
      embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (G j U) * gExp (-slabWilsonAction Nf U κ))
    ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))

private def crossPhi (N Nf : ℕ) (κ : ℝ)
    (F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf))
    (S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))))
    (g : CrossConfigSUN4D N Lx Ly Lz T) (w : PosConfigSUN4D N Lx Ly Lz T) : ℂ :=
  ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) *
    berezinInt (halfGaugeAutom Nf (fun e => (g e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (g e)⁻¹) w) (fun _ => 1))) *
      gExp (-fermionAction (multiPosDirac Nf w κ)) * ((S.sort (· ≤ ·)).map (crossOddGen Nf)).prod)

private def crossK4 (N : ℕ) (β : ℝ) (wM wP : PosConfigSUN4D N Lx Ly Lz T) : ℝ :=
  Real.exp (β * ∑ a : CrossPlaq4D Lx Ly Lz T × (Fin N × Fin N × Bool),
    suNEntryCoord N (wM (crossPlaqTopLink a.1)) a.2 * suNEntryCoord N (wP (crossPlaqTopLink a.1)) a.2)

private lemma continuous_crossPhi (N Nf : ℕ) (κ : ℝ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ S, Continuous fun U => F U S) (S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N)))) :
    Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => crossPhi N Nf κ F S p.1 p.2) := by
  have hgp : Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => gaugePosW (fun e => (p.1 e)⁻¹) p.2) :=
    continuous_pi fun e => ((((continuous_apply (crossLinkOf (linkSrc4D e.1))).comp continuous_fst).inv).mul ((continuous_apply e).comp continuous_snd)).mul (((continuous_apply (crossLinkOf (linkDst4D e.1))).comp continuous_fst).inv.inv)
  have hGmat : ∀ i j, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => multiPosGauge Nf (fun e => (p.1 e)⁻¹) i j) := fun i j => by
    simp only [multiPosGauge, diagFlavorBlock, Matrix.of_apply, posGaugeOp]; split_ifs
    · exact (continuous_suN_entry N _ _).comp (((continuous_apply _).comp continuous_fst).inv)
    all_goals exact continuous_const
  have hpair : ∀ r c, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => unitaryPairMat (multiPosGauge Nf (fun e => (p.1 e)⁻¹)) r c) := fun r c => by
    simp only [unitaryPairMat, Matrix.conjTranspose_apply]; split_ifs; exacts [continuous_star.comp (hGmat _ _), hGmat _ _, continuous_const]
  have hha : ∀ V, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => halfGaugeAutom Nf (fun e => (p.1 e)⁻¹) (F (mergeConfigSUN4D (fun _ => 1) (gaugePosW (fun e => (p.1 e)⁻¹) p.2) (fun _ => 1))) V) := fun V =>
    continuous_grassmann_linChangeVar hpair (fun U => (hF_cont U).comp (mergeW_pos_cont.comp hgp)) V
  have hact : ∀ V, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => (-fermionAction (multiPosDirac Nf p.2 κ)) V) := fun V => by
    simp only [Grassmann.neg_apply, fermionAction, Grassmann.sum_apply, Grassmann.smul_apply]
    refine Continuous.neg (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const)
    simp only [multiPosDirac, diagFlavorBlock, Matrix.of_apply]; split_ifs; exacts [((continuous_wilsonDirac_entry κ _ _).comp mergeW_pos_cont).comp continuous_snd, continuous_const]
  unfold crossPhi; simp_rw [berezinInt_apply]
  exact continuous_const.mul (continuous_grassmann_mul (g := fun _ => ((S.sort (· ≤ ·)).map (crossOddGen Nf)).prod) (fun V => continuous_grassmann_mul hha (continuous_grassmann_gExp hact) V) (fun _ => continuous_const) Finset.univ)

private lemma continuous_slab_pair_integrand (N Nf : ℕ) (β κ : ℝ) {ι : Type*} [Fintype ι]
    {M : CrossConfigSUN4D N Lx Ly Lz T → Matrix ι ι ℂ} (hM_cont : ∀ i j, Continuous (fun uC => M uC i j))
    {F G : ι → SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ i S, Continuous fun U => F i U S) (hG_cont : ∀ j S, Continuous fun U => G j U S) :
    Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i : ι, ∑ j : ι, M (fun e => U e.1) i j *
      berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) *
        embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (G j U) * gExp (-slabWilsonAction Nf U κ))) := by
  have hact_cont : ∀ S, Continuous fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (-slabWilsonAction Nf U κ) S := fun S => by
    simp only [Grassmann.neg_apply, slabWilsonAction, Grassmann.sum_apply]
    refine Continuous.neg (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_); split_ifs
    · simp only [Grassmann.add_apply, Grassmann.smul_apply, Matrix.submatrix_apply]
      exact (((continuous_wilsonDirac_entry κ _ _).mul continuous_const).add ((continuous_wilsonDirac_entry κ _ _).mul continuous_const)).add ((continuous_wilsonDirac_entry κ _ _).mul continuous_const) |>.add ((continuous_wilsonDirac_entry κ _ _).mul continuous_const)
    · exact continuous_const
  refine (Complex.continuous_ofReal.comp (wilsonBoltzmannSUN_4D_continuous N β)).mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  simp_rw [berezinInt_apply]
  exact ((hM_cont i j).comp (continuous_pi fun e => continuous_apply e.1)).mul (continuous_grassmann_mul (continuous_grassmann_mul
    (continuous_grassmann_embedL (continuous_grassmann_thetaSign (osSignVec Lx Ly Lz T N Nf κ) fun S => (hF_cont i S).comp reflectConfigSUN4D_continuous))
    (continuous_grassmann_embedR (hG_cont j))) (continuous_grassmann_gExp hact_cont) Finset.univ)

private lemma cross_slab_berezinInt_eq (N Nf : ℕ) (κ : ℝ)
    (F₁ F₂ : SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf))
    (g h : CrossConfigSUN4D N Lx Ly Lz T) (wM wP : PosConfigSUN4D N Lx Ly Lz T) :
    let m := multiPosCard Lx Ly Lz T N Nf; let s := osSignVec Lx Ly Lz T N Nf κ
    let uM := gaugePosW (fun e => (g e)⁻¹) wM; let uP := gaugePosW (fun e => (h e)⁻¹) wP
    berezinInt (embedL (n := 2 * m) (thetaSign s (F₁ (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1)))) *
        embedR (m := 2 * m) (F₂ (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1))) *
        gExp (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ)) =
      ∑ S : Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))),
        star (crossPhi N Nf κ F₁ S g wM) * crossPhi N Nf κ F₂ S h wP := by
  intro m s uM uP
  let G₁ := halfGaugeAutom Nf (fun e => (g e)⁻¹) (F₁ (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1))) * gExp (-fermionAction (multiPosDirac Nf wM κ))
  let G₂ := halfGaugeAutom Nf (fun e => (h e)⁻¹) (F₂ (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1))) * gExp (-fermionAction (multiPosDirac Nf wP κ))
  rw [← berezinInt_slabGaugeAutom Nf (fun e => (g e)⁻¹) (fun e => (h e)⁻¹)]
  have hact0 : (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ) ∅ = 0 := by
    simp only [Grassmann.neg_apply, slabWilsonAction, Grassmann.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_; split_ifs
    · simp [Grassmann.add_apply, Grassmann.smul_apply, psiBar, psi, embedL_gen, embedR_gen, mul_apply_empty (gen_apply_empty _)]
    · rfl
  rw [map_mul (slabGaugeAutom Nf _ _), map_mul (slabGaugeAutom Nf _ _), slabGaugeAutom_embedL, slabGaugeAutom_embedR,
    map_gExp le_rfl (slabGaugeAutom Nf (fun e => (g e)⁻¹) (fun e => (h e)⁻¹)) hact0, slabGaugeAutom_neg_slabWilsonAction Nf g h wM wP κ, ← thetaSign_halfGaugeAutom]
  have hL0 : (embedL (n := 2 * m) (thetaSign s (-fermionAction (multiPosDirac Nf wM κ)))) ∅ = 0 := by rw [thetaSign_neg, thetaSign_fermionAction, map_neg]; simp [fermionAction, psiBar, psi, map_sum, map_smul, map_mul, embedL_gen, mul_apply_empty (gen_apply_empty _)]
  have hR0 : (embedR (m := 2 * m) (-fermionAction (multiPosDirac Nf wP κ))) ∅ = 0 := by rw [map_neg]; simp [fermionAction, psiBar, psi, map_sum, map_smul, map_mul, embedR_gen, mul_apply_empty (gen_apply_empty _)]
  have hC0 : (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r)) ∅ = 0 := by rw [Grassmann.smul_apply, Grassmann.sum_apply, Finset.sum_eq_zero fun r _ => mul_apply_empty (embedL_isOdd (isOdd_thetaSign s (crossOddGen_isOdd Nf r))).apply_empty, mul_zero]
  have hLe := embedL_isEven (n := 2 * m) (isEven_thetaSign s (isEven_fermionAction (multiPosDirac Nf wM κ)).neg); have hRe := embedR_isEven (m := 2 * m) (isEven_fermionAction (multiPosDirac Nf wP κ)).neg
  rw [gExp_add (by rw [Grassmann.add_apply, hL0, hR0, add_zero]) hC0 ((hLe.add hRe).mul_comm _), gExp_add hL0 hR0 (hLe.mul_comm _),
    ← map_gExp (Nat.le_add_right _ _) embedL (by rw [thetaSign_neg, thetaSign_fermionAction]; simp [fermionAction_apply_empty]),
    ← map_gExp (Nat.le_add_left _ _) embedR (by simp [fermionAction_apply_empty]), ← thetaSign_gExp]
  have hgLe := embedL_isEven (n := 2 * m) (isEven_thetaSign s (isEven_gExp (isEven_fermionAction (multiPosDirac Nf wM κ)).neg))
  have hrearr : embedL (n := 2 * m) (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (F₁ (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1))))) * embedR (m := 2 * m) (halfGaugeAutom Nf (fun e => (h e)⁻¹) (F₂ (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)))) *
      (embedL (n := 2 * m) (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ)))) * embedR (m := 2 * m) (gExp (-fermionAction (multiPosDirac Nf wP κ))) * gExp (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r))) =
      embedL (n := 2 * m) (thetaSign s G₁) * embedR (m := 2 * m) G₂ * gExp (((2 * |κ| : ℝ) : ℂ) • ∑ r, embedL (n := 2 * m) (thetaSign s (crossOddGen Nf r)) * embedR (m := 2 * m) (crossOddGen Nf r)) := by
    rw [← mul_assoc _ (_ * _)]; congr 1; dsimp only [G₁, G₂]; rw [thetaSign_mul, map_mul, map_mul]
    calc _ = embedL (thetaSign s (halfGaugeAutom Nf (fun e => (g e)⁻¹) (F₁ (mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1))))) * (embedR (halfGaugeAutom Nf (fun e => (h e)⁻¹) (F₂ (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)))) * embedL (thetaSign s (gExp (-fermionAction (multiPosDirac Nf wM κ))))) * embedR (gExp (-fermionAction (multiPosDirac Nf wP κ))) := by simp only [mul_assoc]
      _ = _ := by rw [← hgLe.mul_comm (embedR _)]; simp only [mul_assoc, hgLe.mul_comm]
  rw [hrearr, berezinInt_os_crossing_kernel s (osSignVec_sq Lx Ly Lz T N Nf κ) (crossOddGen Nf) (crossOddGen_isOdd Nf) (2 * |κ|)]
  refine Finset.sum_congr rfl fun S _ => ?_; dsimp only [crossPhi, G₁, G₂, uM, uP]; rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsq : ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) * ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) = ((2 * |κ| : ℝ) : ℂ) ^ S.card := by rw [← Complex.ofReal_mul, ← mul_pow, Real.mul_self_sqrt (by positivity), Complex.ofReal_pow]
  calc ((2 * |κ| : ℝ) : ℂ) ^ S.card * (starRingEnd ℂ) (berezinInt _) * berezinInt _ = (((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ) * ((Real.sqrt (2 * |κ|) ^ S.card : ℝ) : ℂ)) * (starRingEnd ℂ) (berezinInt _) * berezinInt _ := by rw [hsq]
    _ = _ := by ring

private lemma cross_boltzmann_factor (N : ℕ) (β : ℝ) (g h : CrossConfigSUN4D N Lx Ly Lz T) (wM wP : PosConfigSUN4D N Lx Ly Lz T) :
    (wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) : ℂ) =
      ((posWeightSUN4D β wM : ℝ) : ℂ) * ((posWeightSUN4D β wP : ℝ) : ℂ) * (crossK4 N β wM wP : ℂ) := by
  set uM := gaugePosW (fun e => (g e)⁻¹) wM; set uP := gaugePosW (fun e => (h e)⁻¹) wP
  have hinv : ∀ (k : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T), gaugePosW k (gaugePosW (fun e => (k e)⁻¹) u) = u := fun k u => by funext e; simp only [gaugePosW]; group
  rw [wilsonBoltzmannSUN_4D_split, show posWeightSUN4D β uM = posWeightSUN4D β wM from by simp [uM, posWeightSUN4D, posAction_gauge_invW],
    show posWeightSUN4D β uP = posWeightSUN4D β wP from by simp [uP, posWeightSUN4D, posAction_gauge_invW],
    show (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹))) = crossK4 N β wM wP from by
      rw [← Real.exp_sum]; unfold crossK4; congr 1; rw [← Finset.mul_sum, Fintype.sum_prod_type]; congr 1
      refine Finset.sum_congr rfl fun p _ => ?_; rw [crossPlaq_gauge_traceW]; simp only [uM, uP, hinv]; exact suNReTr_mul_inv_eq_coord_sum N _ _]
  push_cast; ring

private lemma mp_integral_comp_c {α β' : Type*} [MeasurableSpace α] [MeasurableSpace β'] [TopologicalSpace β'] [BorelSpace β']
    {μ : Measure α} {ν : Measure β'} {f : α → β'} (hmp : MeasurePreserving f μ ν) {g : β' → ℂ} (hg : Continuous g) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν := by rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma cont_param_c {A B : Type*} [TopologicalSpace A] [CompactSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {μB : Measure B} [IsProbabilityMeasure μB] {f : A × B → ℂ} (hf : Continuous f) : Continuous (fun a => ∫ b, f (a, b) ∂μB) := by
  have hr : Continuous (fun a => (∫ b, f (a, b) ∂μB).re) := by rw [show (fun a => (∫ b, f (a, b) ∂μB).re) = fun a => ∫ b, (f (a, b)).re ∂μB from funext fun a => (Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact (hf.comp (continuous_const.prodMk continuous_id)))).symm]; exact cont_paramW (Complex.continuous_re.comp hf)
  have hi : Continuous (fun a => (∫ b, f (a, b) ∂μB).im) := by rw [show (fun a => (∫ b, f (a, b) ∂μB).im) = fun a => ∫ b, (f (a, b)).im ∂μB from funext fun a => (Complex.imCLM.integral_comp_comm (integrable_of_continuous_compact (hf.comp (continuous_const.prodMk continuous_id)))).symm]; exact cont_paramW (Complex.continuous_im.comp hf)
  exact ((Complex.continuous_ofReal.comp hr).add ((Complex.continuous_ofReal.comp hi).mul continuous_const)).congr fun a => Complex.re_add_im _

private lemma crossK4_symm (N : ℕ) (β : ℝ) (x y : PosConfigSUN4D N Lx Ly Lz T) : crossK4 N β y x = crossK4 N β x y :=
  congrArg (fun t => Real.exp (β * t)) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

private lemma cross_fubini_real_nonneg {κIdx : Type*} [Fintype κIdx] (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    {H : SUNConfig4D N (symL4 Lx Ly Lz T) → ℂ} (hH_cont : Continuous H)
    {φ : κIdx → CrossConfigSUN4D N Lx Ly Lz T → PosConfigSUN4D N Lx Ly Lz T → ℂ}
    (hφ_cont : ∀ i, Continuous (fun p : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => φ i p.1 p.2))
    (hpt : ∀ g h wM wP, H (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) =
      (∑ i : κIdx, star (((posWeightSUN4D β wM : ℝ) : ℂ) * φ i g wM) * (((posWeightSUN4D β wP : ℝ) : ℂ) * φ i h wP)) * (crossK4 N β wM wP : ℂ)) :
    (∫ U, H U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))).im = 0 ∧ 0 ≤ (∫ U, H U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))).re := by
  let μX := muCrossSUN4D N Lx Ly Lz T; let μY := muPosSUN4D N Lx Ly Lz T
  let F_raw : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T → ℂ := fun t => H (mergeConfigSUN4D t.1 t.2.1 t.2.2)
  have hraw : Continuous F_raw := hH_cont.comp mergeW_cont
  have hKc : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => crossK4 N β p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_fst)).mul ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_snd))))
  let G4 : (CrossConfigSUN4D N Lx Ly Lz T × CrossConfigSUN4D N Lx Ly Lz T) × (PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T) → ℂ := fun p => (∑ i : κIdx, star (((posWeightSUN4D β p.2.1 : ℝ) : ℂ) * φ i p.1.1 p.2.1) * (((posWeightSUN4D β p.2.2 : ℝ) : ℂ) * φ i p.1.2 p.2.2)) * (crossK4 N β p.2.1 p.2.2 : ℂ)
  have hG4c : Continuous G4 := (continuous_finsetSum _ fun i _ => (continuous_star.comp ((Complex.continuous_ofReal.comp ((posWeightW_cont β).comp (continuous_fst.comp continuous_snd))).mul ((hφ_cont i).comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))))).mul ((Complex.continuous_ofReal.comp ((posWeightW_cont β).comp (continuous_snd.comp continuous_snd))).mul ((hφ_cont i).comp ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))).mul (Complex.continuous_ofReal.comp (hKc.comp continuous_snd))
  have hG4int : Integrable G4 ((μX.prod μX).prod (μY.prod μY)) := integrable_of_continuous_compact hG4c
  let Φ : κIdx → PosConfigSUN4D N Lx Ly Lz T → ℂ := fun i w => ((posWeightSUN4D β w : ℝ) : ℂ) * ∫ g, φ i g w ∂μX
  have hΦc : ∀ i, Continuous (Φ i) := fun i => (Complex.continuous_ofReal.comp (posWeightW_cont β)).mul (cont_param_c (μB := μX) (f := fun p : PosConfigSUN4D N Lx Ly Lz T × CrossConfigSUN4D N Lx Ly Lz T => φ i p.2 p.1) ((hφ_cont i).comp continuous_swap))
  have hEq : (∫ U, H U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) = ∫ wM, ∫ wP, (∑ i : κIdx, star (Φ i wM) * Φ i wP) * (crossK4 N β wM wP : ℂ) ∂μY ∂μY := by
    have hstep1 : (∫ U, H U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) = ∫ g, ∫ h, ∫ p, F_raw (fun e => (g e)⁻¹ * h e, p) ∂(μY.prod μY) ∂μX ∂μX := by
      rw [← mp_integral_comp_c mp_mergeW hH_cont, integral_prod _ (integrable_of_continuous_compact hraw)]
      have hc : ∀ g : CrossConfigSUN4D N Lx Ly Lz T, (∫ h, ∫ p, F_raw (fun e => (g e)⁻¹ * h e, p) ∂(μY.prod μY) ∂μX) = ∫ uC, ∫ p, F_raw (uC, p) ∂(μY.prod μY) ∂μX := fun g => mp_integral_comp_c (mp_pi_coordwiseW (fun (e : CrossLink4D Lx Ly Lz T) u => (g e)⁻¹ * u) fun _ => measurePreserving_mul_left (suNHaarMeasure N) _) (cont_param_c hraw)
      simp_rw [hc]; simp only [integral_const, probReal_univ, one_smul]; rfl
    have hsh : ∀ g h, (∫ p, F_raw (fun e => (g e)⁻¹ * h e, p) ∂(μY.prod μY)) = ∫ p, G4 ((g, h), p) ∂(μY.prod μY) := fun g h => by
      have hgm : ∀ k : CrossConfigSUN4D N Lx Ly Lz T, MeasurePreserving (gaugePosW (fun e => (k e)⁻¹)) μY μY := fun k => mp_pi_coordwiseW (fun (e : PosLink4D Lx Ly Lz T) u => (k (crossLinkOf (linkSrc4D e.1)))⁻¹ * u * ((k (crossLinkOf (linkDst4D e.1)))⁻¹)⁻¹) fun _ => measurePreserving_left_right_mul_suN N _ _
      rw [← mp_integral_comp_c (((hgm h).prod (hgm g)).comp (Measure.measurePreserving_swap (μ := μY) (ν := μY))) (g := fun p => F_raw (fun e => (g e)⁻¹ * h e, p)) (hraw.comp (continuous_const.prodMk continuous_id))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ⟨wM, wP⟩ => hpt g h wM wP)
    rw [hstep1]; simp_rw [hsh]; rw [← integral_prod (fun gh => ∫ p, G4 (gh, p) ∂(μY.prod μY)) hG4int.integral_prod_left, integral_integral_swap hG4int, integral_prod _ hG4int.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun wM => integral_congr_ae (Filter.Eventually.of_forall fun wP => ?_))
    dsimp only [G4]; rw [integral_mul_const]; congr 1
    rw [integral_finsetSum Finset.univ (f := fun i (a : CrossConfigSUN4D N Lx Ly Lz T × CrossConfigSUN4D N Lx Ly Lz T) => star (((posWeightSUN4D β wM : ℝ) : ℂ) * φ i a.1 wM) * (((posWeightSUN4D β wP : ℝ) : ℂ) * φ i a.2 wP)) fun i _ => integrable_of_continuous_compact (μ := μX.prod μX) ((continuous_star.comp (continuous_const.mul ((hφ_cont i).comp (continuous_fst.prodMk continuous_const)))).mul (continuous_const.mul ((hφ_cont i).comp (continuous_snd.prodMk continuous_const))))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_prod_mul (μ := μX) (ν := μX) (fun g => star (((posWeightSUN4D β wM : ℝ) : ℂ) * φ i g wM)) (fun h => ((posWeightSUN4D β wP : ℝ) : ℂ) * φ i h wP), integral_const_mul]
    congr 1; simp_rw [star_mul', Complex.star_def, Complex.conj_ofReal]; rw [integral_const_mul]; dsimp only [Φ]; rw [map_mul, Complex.conj_ofReal]; congr 1
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (integrable_of_continuous_compact (μ := μX) ((hφ_cont i).comp (continuous_id.prodMk continuous_const)))
  rw [hEq]
  let K : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T → ℂ := fun p => (∑ i : κIdx, star (Φ i p.1) * Φ i p.2) * (crossK4 N β p.1 p.2 : ℂ)
  have hKern : Continuous K := (continuous_finsetSum _ fun i _ => (continuous_star.comp ((hΦc i).comp continuous_fst)).mul ((hΦc i).comp continuous_snd)).mul (Complex.continuous_ofReal.comp hKc)
  have hKi : Integrable K (μY.prod μY) := integrable_of_continuous_compact (μ := μY.prod μY) hKern
  have hProd : (∫ wM, ∫ wP, K (wM, wP) ∂μY ∂μY) = ∫ p, K p ∂(μY.prod μY) := (integral_prod K hKi).symm
  refine ⟨?_, ?_⟩
  · have hIm : (∫ wM, ∫ wP, K (wM, wP) ∂μY ∂μY).im = ∫ wM, ∫ wP, (∑ i : κIdx, star (Φ i wM) * Φ i wP).im * crossK4 N β wM wP ∂μY ∂μY := by
      rw [hProd]; change Complex.imCLM (∫ p, K p ∂(μY.prod μY)) = _; rw [← Complex.imCLM.integral_comp_comm hKi]; change ∫ p, (K p).im ∂(μY.prod μY) = _
      rw [integral_prod (fun p => (K p).im) (integrable_of_continuous_compact (μ := μY.prod μY) (Complex.continuous_im.comp hKern))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [K, Complex.mul_im]))
    have hIntIm : Integrable (Function.uncurry fun wM wP => (∑ i : κIdx, star (Φ i wM) * Φ i wP).im * crossK4 N β wM wP) (μY.prod μY) :=
      (integrable_of_continuous_compact (μ := μY.prod μY) (Complex.continuous_im.comp hKern)).congr (Filter.Eventually.of_forall fun p => by simp [K, Complex.mul_im, Function.uncurry])
    have hsw : (∫ wM, ∫ wP, (∑ i : κIdx, star (Φ i wM) * Φ i wP).im * crossK4 N β wM wP ∂μY ∂μY) = -(∫ wM, ∫ wP, (∑ i : κIdx, star (Φ i wM) * Φ i wP).im * crossK4 N β wM wP ∂μY ∂μY) := by
      conv_lhs => rw [integral_integral_swap hIntIm]
      rw [← integral_neg]; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_); dsimp only; rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only
      have hSsym : (∑ i : κIdx, star (Φ i y) * Φ i x).im = -(∑ i : κIdx, star (Φ i x) * Φ i y).im := by
        have hc : star (∑ i : κIdx, star (Φ i x) * Φ i y) = ∑ i : κIdx, star (Φ i y) * Φ i x := by rw [star_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [star_mul', star_star, mul_comm]
        rw [← hc, Complex.star_def, Complex.conj_im]
      rw [crossK4_symm N β x y, hSsym]; ring
    change (∫ wM, ∫ wP, K (wM, wP) ∂μY ∂μY).im = 0; linarith
  · have hRe : (∫ wM, ∫ wP, K (wM, wP) ∂μY ∂μY).re = ∫ wM, ∫ wP, (∑ i : κIdx, star (Φ i wM) * Φ i wP).re * crossK4 N β wM wP ∂μY ∂μY := by
      rw [hProd]; change Complex.reCLM (∫ p, K p ∂(μY.prod μY)) = _; rw [← Complex.reCLM.integral_comp_comm hKi]; change ∫ p, (K p).re ∂(μY.prod μY) = _
      rw [integral_prod (fun p => (K p).re) (integrable_of_continuous_compact (μ := μY.prod μY) (Complex.continuous_re.comp hKern))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ => integral_congr_ae (Filter.Eventually.of_forall fun _ => by simp [K, Complex.mul_re]))
    change 0 ≤ (∫ wM, ∫ wP, K (wM, wP) ∂μY ∂μY).re; rw [hRe]
    exact exp_inner_pos_def_complex_sum (μ := μY) hβ hΦc (fun a => (continuous_suNEntryCoord N a.2).comp (continuous_apply (crossPlaqTopLink a.1))) (fun w a => abs_suNEntryCoord_le_one N (w (crossPlaqTopLink a.1)) a.2)

/-- **Crossing-Link-Dressed Full Grassmann+Gauge OS Reflection Positivity on `symL4`.** -/
theorem wilson_qcd_4d_cross_grassmann_os_nonneg (N Nf : ℕ) {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) {ι : Type*} [Fintype ι]
    {C M : CrossConfigSUN4D N Lx Ly Lz T → Matrix ι ι ℂ}
    (hC_cont : ∀ r i, Continuous (fun g => C g r i)) (hM_cont : ∀ i j, Continuous (fun uC => M uC i j))
    (hM_fac : ∀ g h, M (fun e => (g e)⁻¹ * h e) = (C g)ᴴ * C h)
    {F : ι → SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ i S, Continuous fun U => F i U S)
    (hF_supp : ∀ i uC₁ uC₂ uP uM₁ uM₂, F i (mergeConfigSUN4D uC₁ uP uM₁) = F i (mergeConfigSUN4D uC₂ uP uM₂)) :
    (osCrossPairingNum N Nf β κ M F F).im = 0 ∧ 0 ≤ (osCrossPairingNum N Nf β κ M F F).re := by
  let φ : ι × Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))) → CrossConfigSUN4D N Lx Ly Lz T → PosConfigSUN4D N Lx Ly Lz T → ℂ :=
    fun p g w => ∑ i : ι, C g p.1 i * crossPhi N Nf κ (F i) p.2 g w
  refine cross_fubini_real_nonneg N hβ (φ := φ) (continuous_slab_pair_integrand N Nf β κ hM_cont hF_cont hF_cont)
    (fun p => continuous_finsetSum Finset.univ fun i _ => ((hC_cont p.1 i).comp continuous_fst).mul (continuous_crossPhi N Nf κ (hF_cont i) p.2)) fun g h wM wP => ?_
  rw [cross_boltzmann_factor N β g h wM wP]
  have hMC : (fun e : CrossLink4D Lx Ly Lz T => mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM) e.1) = fun e => (g e)⁻¹ * h e :=
    funext fun e => merge_cross_sym _ _ _ e.2
  rw [hMC, hM_fac g h]
  have hsum : (∑ i : ι, ∑ j : ι, ((C g)ᴴ * C h) i j *
      berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM))))) *
        embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (F j (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM))) *
        gExp (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) κ))) =
      ∑ p : ι × Finset (Fin (2 * Fintype.card (Fin Nf × BdryIdx Lx Ly Lz T N))), star (φ p g wM) * φ p h wP := by
    have hterm : ∀ i j : ι, berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM))))) * embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (F j (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM))) * gExp (-slabWilsonAction Nf (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) (gaugePosW (fun e => (h e)⁻¹) wP) (gaugePosW (fun e => (g e)⁻¹) wM)) κ)) = ∑ S, star (crossPhi N Nf κ (F i) S g wM) * crossPhi N Nf κ (F j) S h wP := fun i j => by
      rw [reflect_merge_sym, hF_supp i _ (fun _ => 1) _ _ (fun _ => 1), hF_supp j _ (fun _ => 1) _ _ (fun _ => 1)]; exact cross_slab_berezinInt_eq N Nf κ (F i) (F j) g h wM wP
    simp_rw [hterm, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    calc ∑ i : ι, ∑ j : ι, (∑ r : ι, star (C g r i) * C h r j) * ∑ S, star (crossPhi N Nf κ (F i) S g wM) * crossPhi N Nf κ (F j) S h wP
        = ∑ r : ι, ∑ S, (∑ i : ι, star (C g r i) * star (crossPhi N Nf κ (F i) S g wM)) * (∑ j : ι, C h r j * crossPhi N Nf κ (F j) S h wP) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          trans ∑ j : ι, ∑ r : ι, ∑ i : ι, ∑ S, star (C g r i) * C h r j * (star (crossPhi N Nf κ (F i) S g wM) * crossPhi N Nf κ (F j) S h wP); · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
          trans ∑ i : ι, ∑ j : ι, ∑ S, star (C g r i) * C h r j * (star (crossPhi N Nf κ (F i) S g wM) * crossPhi N Nf κ (F j) S h wP); · exact Finset.sum_comm
          trans ∑ i : ι, ∑ S, ∑ j : ι, star (C g r i) * C h r j * (star (crossPhi N Nf κ (F i) S g wM) * crossPhi N Nf κ (F j) S h wP); · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ r : ι, ∑ S, star (φ (r, S) g wM) * φ (r, S) h wP := Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun S _ => by dsimp only [φ]; rw [star_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by rw [star_mul', mul_comm]
  rw [hsum]; simp only [Finset.mul_sum, Finset.sum_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Crossing-Link-Dressed Grassmann+Gauge OS Cauchy–Schwarz Inequality on `symL4`.** -/
theorem wilson_qcd_4d_cross_grassmann_os_cauchy_schwarz (N Nf : ℕ) {β : ℝ} (hβ : 0 ≤ β) (κ : ℝ) {ι : Type*} [Fintype ι]
    {C M : CrossConfigSUN4D N Lx Ly Lz T → Matrix ι ι ℂ}
    (hC_cont : ∀ r i, Continuous (fun g => C g r i)) (hM_cont : ∀ i j, Continuous (fun uC => M uC i j))
    (hM_fac : ∀ g h, M (fun e => (g e)⁻¹ * h e) = (C g)ᴴ * C h)
    {F G : ι → SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)}
    (hF_cont : ∀ i S, Continuous fun U => F i U S) (hF_supp : ∀ i uC₁ uC₂ uP uM₁ uM₂, F i (mergeConfigSUN4D uC₁ uP uM₁) = F i (mergeConfigSUN4D uC₂ uP uM₂))
    (hG_cont : ∀ i S, Continuous fun U => G i U S) (hG_supp : ∀ i uC₁ uC₂ uP uM₁ uM₂, G i (mergeConfigSUN4D uC₁ uP uM₁) = G i (mergeConfigSUN4D uC₂ uP uM₂)) :
    ‖osCrossPairingNum N Nf β κ M F G‖ ^ 2 ≤ (osCrossPairingNum N Nf β κ M F F).re * (osCrossPairingNum N Nf β κ M G G).re := by
  have hFF := wilson_qcd_4d_cross_grassmann_os_nonneg N Nf hβ κ hC_cont hM_cont hM_fac hF_cont hF_supp
  have hGG := wilson_qcd_4d_cross_grassmann_os_nonneg N Nf hβ κ hC_cont hM_cont hM_fac hG_cont hG_supp
  have hExp : ∀ c₁ c₂ : ℂ, osCrossPairingNum N Nf β κ M (fun i U => c₁ • F i U + c₂ • G i U) (fun i U => c₁ • F i U + c₂ • G i U) =
      star c₁ * c₁ * osCrossPairingNum N Nf β κ M F F + star c₁ * c₂ * osCrossPairingNum N Nf β κ M F G +
      star c₂ * c₁ * osCrossPairingNum N Nf β κ M G F + star c₂ * c₂ * osCrossPairingNum N Nf β κ M G G := fun c₁ c₂ => by
    have hint : ∀ (A B : ι → SUNConfig4D N (symL4 Lx Ly Lz T) → Grassmann (2 * multiPosCard Lx Ly Lz T N Nf)),
        (∀ i S, Continuous fun U => A i U S) → (∀ j S, Continuous fun U => B j U S) →
        Integrable (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i : ι, ∑ j : ι, M (fun e => U e.1) i j *
          berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (A i (reflectConfigSUN4D U))) *
            embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (B j U) * gExp (-slabWilsonAction Nf U κ))) (suNConfigMeasure4D N (symL4 Lx Ly Lz T)) :=
      fun _ _ hA hB => integrable_of_continuous_compact (continuous_slab_pair_integrand N Nf β κ hM_cont hA hB)
    have hpt : ∀ U : SUNConfig4D N (symL4 Lx Ly Lz T), (wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i : ι, ∑ j : ι, M (fun e => U e.1) i j *
        berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (c₁ • F i (reflectConfigSUN4D U) + c₂ • G i (reflectConfigSUN4D U))) *
          embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (c₁ • F j U + c₂ • G j U) * gExp (-slabWilsonAction Nf U κ)) =
        star c₁ * c₁ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (F j U) * gExp (-slabWilsonAction Nf U κ))) +
        star c₁ * c₂ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (G j U) * gExp (-slabWilsonAction Nf U κ))) +
        star c₂ * c₁ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (F j U) * gExp (-slabWilsonAction Nf U κ))) +
        star c₂ * c₂ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (G j U) * gExp (-slabWilsonAction Nf U κ))) := fun U => by
      have hterm : ∀ i j : ι, M (fun e => U e.1) i j * berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (c₁ • F i (reflectConfigSUN4D U) + c₂ • G i (reflectConfigSUN4D U))) *
            embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (c₁ • F j U + c₂ • G j U) * gExp (-slabWilsonAction Nf U κ)) =
          star c₁ * c₁ * (M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (F j U) * gExp (-slabWilsonAction Nf U κ))) +
          star c₁ * c₂ * (M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (G j U) * gExp (-slabWilsonAction Nf U κ))) +
          star c₂ * c₁ * (M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (F j U) * gExp (-slabWilsonAction Nf U κ))) +
          star c₂ * c₂ * (M (fun e => U e.1) i j * berezinInt (embedL (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (G j U) * gExp (-slabWilsonAction Nf U κ))) := fun i j => by
        simp only [thetaSign_add, thetaSign_smul, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_eq_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    unfold osCrossPairingNum; simp_rw [hpt]
    let g1 := fun U => star c₁ * c₁ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (F j U) * gExp (-slabWilsonAction Nf U κ)))
    let g2 := fun U => star c₁ * c₂ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (F i (reflectConfigSUN4D U))) * embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (G j U) * gExp (-slabWilsonAction Nf U κ)))
    let g3 := fun U => star c₂ * c₁ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (F j U) * gExp (-slabWilsonAction Nf U κ)))
    let g4 := fun U => star c₂ * c₂ * ((wilsonBoltzmannSUN_4D N β U : ℂ) * ∑ i, ∑ j, M (fun e => U e.1) i j * berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N Nf) (thetaSign (osSignVec Lx Ly Lz T N Nf κ) (G i (reflectConfigSUN4D U))) * embedR (m := 2 * multiPosCard Lx Ly Lz T N Nf) (G j U) * gExp (-slabWilsonAction Nf U κ)))
    have h1c : Integrable g1 _ := (hint F F hF_cont hF_cont).const_mul (star c₁ * c₁); have h2c : Integrable g2 _ := (hint F G hF_cont hG_cont).const_mul (star c₁ * c₂)
    have h3c : Integrable g3 _ := (hint G F hG_cont hF_cont).const_mul (star c₂ * c₁); have h4c : Integrable g4 _ := (hint G G hG_cont hG_cont).const_mul (star c₂ * c₂)
    have h12c : Integrable (fun U => g1 U + g2 U) _ := h1c.add h2c; have h123c : Integrable (fun U => (g1 U + g2 U) + g3 U) _ := h12c.add h3c
    change ∫ U, ((g1 U + g2 U) + g3 U) + g4 U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)) = _
    rw [integral_add h123c h4c, integral_add h12c h3c, integral_add h1c h2c]; dsimp only [g1, g2, g3, g4]
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hLin : ∀ c₁ c₂ : ℂ, (osCrossPairingNum N Nf β κ M (fun i U => c₁ • F i U + c₂ • G i U) (fun i U => c₁ • F i U + c₂ • G i U)).im = 0 ∧
      0 ≤ (osCrossPairingNum N Nf β κ M (fun i U => c₁ • F i U + c₂ • G i U) (fun i U => c₁ • F i U + c₂ • G i U)).re := fun c₁ c₂ =>
    wilson_qcd_4d_cross_grassmann_os_nonneg N Nf hβ κ hC_cont hM_cont hM_fac (fun i S => (continuous_const.mul (hF_cont i S)).add (continuous_const.mul (hG_cont i S)))
      (fun i uC₁ uC₂ uP uM₁ uM₂ => by rw [hF_supp i uC₁ uC₂ uP uM₁ uM₂, hG_supp i uC₁ uC₂ uP uM₁ uM₂])
  have hConj : osCrossPairingNum N Nf β κ M G F = star (osCrossPairingNum N Nf β κ M F G) := by
    have h1 := (hLin 1 1).1; rw [hExp] at h1; simp only [star_one, one_mul, Complex.add_im, hFF.1, hGG.1, zero_add, add_zero] at h1
    have h2 := (hLin 1 Complex.I).1; rw [hExp] at h2
    simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, hFF.1, hGG.1] at h2
    apply Complex.ext <;> simp <;> linarith
  refine os_gram_cauchy_schwarz hFF.2 hGG.2 fun c₁ c₂ => ?_; have h := (hLin c₁ c₂).2; rw [hExp, hConj] at h
  rwa [show osCrossPairingNum N Nf β κ M F F = ((osCrossPairingNum N Nf β κ M F F).re : ℂ) from Complex.ext rfl (by simp [hFF.1]),
    show osCrossPairingNum N Nf β κ M G G = ((osCrossPairingNum N Nf β κ M G G).re : ℂ) from Complex.ext rfl (by simp [hGG.1])] at h
end CrossGrassmannOS

/-! ### 2. Exact Grassmann–Wick Contraction of Static-Light & Two-Meson Correlators on `symL4` -/
section SlabWick
variable {N Lx Ly Lz T : ℕ}
private lemma slabCast_eq (m : ℕ) : 2 * m + 2 * m = 2 * (m + m) := by omega
private def slabCast (m : ℕ) : Grassmann (2 * m + 2 * m) →ₐ[ℂ] Grassmann (2 * (m + m)) :=
  evalOdd (fun r => gen (Fin.cast (slabCast_eq m) r)) (fun _ => gen_mul_self _) (fun _ _ => gen_mul_comm _ _)
private lemma berezinInt_slabCast (m : ℕ) (a : Grassmann (2 * m + 2 * m)) : berezinInt (slabCast m a) = berezinInt a := by
  have hmono : ∀ S : Finset (Fin (2 * m + 2 * m)), slabCast m (monomial S) = monomial (S.map (finCongr (slabCast_eq m)).toEmbedding) := fun S => by
    rw [slabCast, evalOdd_monomial]
    have hSlt : (S.sort (· ≤ ·)).Pairwise (· < ·) := ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
    have hlt : ((S.sort (· ≤ ·)).map (Fin.cast (slabCast_eq m))).Pairwise (· < ·) := List.pairwise_map.mpr (hSlt.imp fun h => h)
    rw [show (S.sort (· ≤ ·)).map (fun i => gen (Fin.cast (slabCast_eq m) i)) = ((S.sort (· ≤ ·)).map (Fin.cast (slabCast_eq m))).map gen from by rw [List.map_map]; rfl, list_prod_gen_of_pairwise_lt _ hlt]
    congr 1; ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_map]; rfl
  conv_lhs => rw [eq_sum_monomial a]
  conv_rhs => rw [eq_sum_monomial a]
  simp_rw [map_sum, map_smul, hmono, berezinInt_apply, monomial_apply]; refine Finset.sum_congr rfl fun S _ => ?_
  have hiff : Finset.univ = S.map (finCongr (slabCast_eq m)).toEmbedding ↔ Finset.univ = S := by
    constructor <;> intro h <;> ext x
    · have hx : finCongr (slabCast_eq m) x ∈ S.map (finCongr (slabCast_eq m)).toEmbedding := h ▸ Finset.mem_univ _; simpa using hx
    · simp [← h]
  rw [if_congr hiff rfl rfl]
private lemma slabCast_embedL_psiBar {m : ℕ} (i : Fin m) : slabCast m (embedL (n := 2 * m) (psiBar i)) = psiBar (finSumFinEquiv (.inl i)) := by simp only [slabCast, psiBar, embedL_gen, evalOdd_gen]; congr 1
private lemma slabCast_embedL_psi {m : ℕ} (i : Fin m) : slabCast m (embedL (n := 2 * m) (psi i)) = psi (finSumFinEquiv (.inl i)) := by simp only [slabCast, psi, embedL_gen, evalOdd_gen]; congr 1
private lemma slabCast_embedR_psiBar {m : ℕ} (i : Fin m) : slabCast m (embedR (m := 2 * m) (psiBar i)) = psiBar (finSumFinEquiv (.inr i)) := by simp only [slabCast, psiBar, embedR_gen, evalOdd_gen]; congr 1; ext; simp [psiBarIdx, finSumFinEquiv]; omega
private lemma slabCast_embedR_psi {m : ℕ} (i : Fin m) : slabCast m (embedR (m := 2 * m) (psi i)) = psi (finSumFinEquiv (.inr i)) := by simp only [slabCast, psi, embedR_gen, evalOdd_gen]; congr 1; ext; simp [psiIdx, finSumFinEquiv]; omega
private def slabFullEquiv (Lx Ly Lz T N Nf : ℕ) : Fin (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf) ≃ Fin Nf × FermionIdx (symL4 Lx Ly Lz T) N :=
  finSumFinEquiv.symm.trans <| ((multiPosEquiv Lx Ly Lz T N Nf).sumCongr (multiPosEquiv Lx Ly Lz T N Nf)).trans <|
    (Equiv.prodSumDistrib (Fin Nf) (PosFermionIdx Lx Ly Lz T N) (PosFermionIdx Lx Ly Lz T N)).symm.trans <| Equiv.prodCongr (Equiv.refl (Fin Nf)) ((Equiv.sumComm _ _).trans fermionHalfSplit)
private lemma slabFullEquiv_inl (Lx Ly Lz T N Nf : ℕ) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) :
    slabFullEquiv Lx Ly Lz T N Nf (finSumFinEquiv (.inl i)) = ((multiPosEquiv Lx Ly Lz T N Nf i).1, fermionHalfSplit (.inr (multiPosEquiv Lx Ly Lz T N Nf i).2)) := by
  simp only [slabFullEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]; rfl
private lemma slabFullEquiv_inr (Lx Ly Lz T N Nf : ℕ) (i : Fin (multiPosCard Lx Ly Lz T N Nf)) :
    slabFullEquiv Lx Ly Lz T N Nf (finSumFinEquiv (.inr i)) = ((multiPosEquiv Lx Ly Lz T N Nf i).1, fermionHalfSplit (.inl (multiPosEquiv Lx Ly Lz T N Nf i).2)) := by
  simp only [slabFullEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr]; rfl
private def slabDiracMat (Nf : ℕ) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (κ : ℝ) :
    Matrix (Fin (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf)) ℂ :=
  Matrix.of fun r s => if (slabFullEquiv Lx Ly Lz T N Nf r).1 = (slabFullEquiv Lx Ly Lz T N Nf s).1 then wilsonDirac U κ (slabFullEquiv Lx Ly Lz T N Nf r).2 (slabFullEquiv Lx Ly Lz T N Nf s).2 else 0

private lemma slabCast_slabWilsonAction (Nf : ℕ) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (κ : ℝ) :
    slabCast (multiPosCard Lx Ly Lz T N Nf) (slabWilsonAction Nf U κ) = fermionAction (slabDiracMat Nf U κ) := by
  let m := multiPosCard Lx Ly Lz T N Nf; unfold fermionAction
  have hsp : ∀ f : Fin (m + m) → Grassmann (2 * (m + m)), ∑ x, f x = ∑ i : Fin m, f (finSumFinEquiv (.inl i)) + ∑ i : Fin m, f (finSumFinEquiv (.inr i)) := fun f => by
    rw [← Equiv.sum_comp (finSumFinEquiv (m := m) (n := m)), Fintype.sum_sum_type]
  have h2 : ∀ f : Fin (m + m) → Fin (m + m) → Grassmann (2 * (m + m)),
      ∑ x, ∑ y, f x y = ∑ i : Fin m, ∑ j : Fin m,
        (f (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inl j)) + f (finSumFinEquiv (.inl i)) (finSumFinEquiv (.inr j)) +
         f (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inl j)) + f (finSumFinEquiv (.inr i)) (finSumFinEquiv (.inr j))) := fun f => by
    rw [hsp]; simp_rw [hsp, Finset.sum_add_distrib]; abel
  rw [h2]; dsimp only [m]; unfold slabWilsonAction; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hf : (multiPosEquiv Lx Ly Lz T N Nf i).1 = (multiPosEquiv Lx Ly Lz T N Nf j).1
  · simp only [hf, ↓reduceIte, map_add, map_smul, map_mul, slabCast_embedL_psiBar, slabCast_embedL_psi, slabCast_embedR_psiBar, slabCast_embedR_psi,
      slabDiracMat, Matrix.of_apply, slabFullEquiv_inl, slabFullEquiv_inr, Matrix.submatrix_apply]
  · simp only [hf, ↓reduceIte, map_zero, slabDiracMat, Matrix.of_apply, slabFullEquiv_inl, slabFullEquiv_inr, zero_smul, add_zero]

private lemma slabDiracMat_det_inv (Nf : ℕ) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    (slabDiracMat Nf U κ).det = (wilsonDirac U κ).det ^ Nf ∧
    ∀ r s, (slabDiracMat Nf U κ)⁻¹ r s = if (slabFullEquiv Lx Ly Lz T N Nf r).1 = (slabFullEquiv Lx Ly Lz T N Nf s).1 then
      (wilsonDirac U κ)⁻¹ (slabFullEquiv Lx Ly Lz T N Nf r).2 (slabFullEquiv Lx Ly Lz T N Nf s).2 else 0 := by
  let e := (slabFullEquiv Lx Ly Lz T N Nf).trans (Equiv.prodComm _ _)
  have hsub : slabDiracMat Nf U κ = (Matrix.blockDiagonal (fun _ : Fin Nf => wilsonDirac U κ)).submatrix e e := by
    ext r s; simp [slabDiracMat, Matrix.blockDiagonal_apply, e]
  have hdet : (slabDiracMat Nf U κ).det = (wilsonDirac U κ).det ^ Nf := by
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hdet, ?_⟩
  let invM : Matrix (Fin (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf)) (Fin (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf)) ℂ :=
    Matrix.of fun r s => if (slabFullEquiv Lx Ly Lz T N Nf r).1 = (slabFullEquiv Lx Ly Lz T N Nf s).1 then
      (wilsonDirac U κ)⁻¹ (slabFullEquiv Lx Ly Lz T N Nf r).2 (slabFullEquiv Lx Ly Lz T N Nf s).2 else 0
  have hmul : slabDiracMat Nf U κ * invM = 1 := by
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)
    ext r s; simp only [Matrix.mul_apply, slabDiracMat, invM, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp (slabFullEquiv Lx Ly Lz T N Nf).symm]; simp_rw [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (slabFullEquiv Lx Ly Lz T N Nf r).1 (Finset.mem_univ _) fun f _ hf => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hf]]
    by_cases hf : (slabFullEquiv Lx Ly Lz T N Nf r).1 = (slabFullEquiv Lx Ly Lz T N Nf s).1
    · simp only [hf, ↓reduceIte]
      have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv (wilsonDirac U κ) hu) (slabFullEquiv Lx Ly Lz T N Nf r).2) (slabFullEquiv Lx Ly Lz T N Nf s).2
      simp only [Matrix.mul_apply, Matrix.one_apply] at h1; rw [h1]
      by_cases h2 : (slabFullEquiv Lx Ly Lz T N Nf r).2 = (slabFullEquiv Lx Ly Lz T N Nf s).2
      · rw [if_pos h2, if_pos ((slabFullEquiv Lx Ly Lz T N Nf).injective (Prod.ext hf h2))]
      · rw [if_neg h2, if_neg fun h => h2 (congrArg (fun x => (slabFullEquiv Lx Ly Lz T N Nf x).2) h)]
    · simp only [hf, ↓reduceIte, mul_zero, Finset.sum_const_zero, if_neg fun h => hf (congrArg (fun x => (slabFullEquiv Lx Ly Lz T N Nf x).1) h)]
  have heq : (slabDiracMat Nf U κ)⁻¹ = invM := Matrix.inv_eq_right_inv hmul
  intro r s; rw [heq]; rfl

private lemma berezinInt_slab_wick_two_flavors {NfPairs : ℕ} (hNf : 1 ≤ NfPairs) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (p₁ p₂ q₁ q₂ : PosFermionIdx Lx Ly Lz T N) :
    let Nf := 2 * NfPairs; let m := multiPosCard Lx Ly Lz T N Nf; let e := multiPosEquiv Lx Ly Lz T N Nf
    let f₀ : Fin Nf := ⟨0, by omega⟩; let f₁ : Fin Nf := ⟨1, by omega⟩
    berezinInt (embedL (n := 2 * m) ((-(1 : ℂ)) • (psiBar (e.symm (f₀, q₁)) * psi (e.symm (f₁, p₁)))) *
        embedR (m := 2 * m) (psiBar (e.symm (f₁, p₂)) * psi (e.symm (f₀, q₂))) * gExp (-slabWilsonAction Nf U κ)) =
      (((wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) *
        (wilsonDirac U κ)⁻¹ (reflectSite4D p₁.1.1, p₁.2.1, p₁.2.2) (p₂.1.1, p₂.2.1, p₂.2.2) *
        (wilsonDirac U κ)⁻¹ (q₂.1.1, q₂.2.1, q₂.2.2) (reflectSite4D q₁.1.1, q₁.2.1, q₁.2.2) := by
  intro Nf m e f₀ f₁; rw [← berezinInt_slabCast m]
  have hact0 : (-slabWilsonAction Nf U κ) ∅ = 0 := by
    simp only [Grassmann.neg_apply, slabWilsonAction, Grassmann.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_; split_ifs
    · simp [Grassmann.add_apply, Grassmann.smul_apply, psiBar, psi, embedL_gen, embedR_gen, mul_apply_empty (gen_apply_empty _)]
    · rfl
  rw [map_mul (slabCast m), map_mul (slabCast m), map_gExp (by omega) (slabCast m) hact0, map_neg (slabCast m), slabCast_slabWilsonAction,
    map_smul embedL, map_mul embedL, map_mul embedR, map_smul (slabCast m), map_mul (slabCast m), map_mul (slabCast m),
    slabCast_embedL_psiBar, slabCast_embedL_psi, slabCast_embedR_psiBar, slabCast_embedR_psi]
  let i₁ : Fin (m + m) := finSumFinEquiv (.inl (e.symm (f₁, p₁))); let j₁ : Fin (m + m) := finSumFinEquiv (.inr (e.symm (f₁, p₂)))
  let i₂ : Fin (m + m) := finSumFinEquiv (.inr (e.symm (f₀, q₂))); let j₂ : Fin (m + m) := finSumFinEquiv (.inl (e.symm (f₀, q₁)))
  have hord : (-(1 : ℂ) • (psiBar j₂ * psi i₁)) * (psiBar j₁ * psi i₂) = (psi i₁ * psiBar j₁) * (psi i₂ * psiBar j₂) := by
    have he1 := (isOdd_psi i₁).mul_isOdd_isEven (isOdd_psiBar j₁); have he2 := (isOdd_psi i₂).mul_isOdd_isEven (isOdd_psiBar j₂)
    have hcomm : psiBar j₂ * psi i₂ = -(psi i₂ * psiBar j₂) := gen_mul_comm (psiBarIdx j₂) (psiIdx i₂)
    rw [neg_smul, one_smul, neg_mul]
    calc -((psiBar j₂ * psi i₁) * (psiBar j₁ * psi i₂)) = -(psiBar j₂ * ((psi i₁ * psiBar j₁) * psi i₂)) := by simp only [mul_assoc]
      _ = -(psiBar j₂ * (psi i₂ * (psi i₁ * psiBar j₁))) := by rw [he1.mul_comm]
      _ = -((psiBar j₂ * psi i₂) * (psi i₁ * psiBar j₁)) := by simp only [mul_assoc]
      _ = (psi i₂ * psiBar j₂) * (psi i₁ * psiBar j₁) := by rw [hcomm, neg_mul, neg_neg]
      _ = (psi i₁ * psiBar j₁) * (psi i₂ * psiBar j₂) := he2.mul_comm _
  rw [hord]; have ⟨hdet, hinv⟩ := slabDiracMat_det_inv Nf U hκ
  have hdet_ne : (slabDiracMat Nf U κ).det ≠ 0 := by rw [hdet]; exact pow_ne_zero _ (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)))
  have hw := berezinInt_wick_unnormalized (k := 2) (slabDiracMat Nf U κ) hdet_ne ![i₁, i₂] ![j₁, j₂]
  have hp : finProd (fun r : Fin 2 => psi (![i₁, i₂] r) * psiBar (![j₁, j₂] r)) = (psi i₁ * psiBar j₁) * (psi i₂ * psiBar j₂) := by rw [finProd, show List.finRange 2 = [0, 1] by decide]; simp
  rw [hp, Matrix.det_fin_two] at hw; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hw; rw [hw, hdet, hinv, hinv, hinv, hinv]
  have hm1 : (-1 : ℂ) ^ (multiPosCard Lx Ly Lz T N Nf + multiPosCard Lx Ly Lz T N Nf) = 1 := by rw [← two_mul, pow_mul]; norm_num
  have hdetR : (wilsonDirac U κ).det ^ Nf = (((wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ) := by rw [Complex.ofReal_pow, ← wilsonDirac_det_eq_ofReal]
  have hfne : f₁ ≠ f₀ := by intro h; have := congrArg Fin.val h; simp [f₀, f₁] at this
  have hfi1 : slabFullEquiv Lx Ly Lz T N Nf i₁ = (f₁, (reflectSite4D p₁.1.1, p₁.2.1, p₁.2.2)) := by rw [show i₁ = finSumFinEquiv (.inl (e.symm (f₁, p₁))) from rfl, slabFullEquiv_inl, Equiv.apply_symm_apply]; rfl
  have hfj1 : slabFullEquiv Lx Ly Lz T N Nf j₁ = (f₁, (p₂.1.1, p₂.2.1, p₂.2.2)) := by rw [show j₁ = finSumFinEquiv (.inr (e.symm (f₁, p₂))) from rfl, slabFullEquiv_inr, Equiv.apply_symm_apply]; rfl
  have hfi2 : slabFullEquiv Lx Ly Lz T N Nf i₂ = (f₀, (q₂.1.1, q₂.2.1, q₂.2.2)) := by rw [show i₂ = finSumFinEquiv (.inr (e.symm (f₀, q₂))) from rfl, slabFullEquiv_inr, Equiv.apply_symm_apply]; rfl
  have hfj2 : slabFullEquiv Lx Ly Lz T N Nf j₂ = (f₀, (reflectSite4D q₁.1.1, q₁.2.1, q₁.2.2)) := by rw [show j₂ = finSumFinEquiv (.inl (e.symm (f₀, q₁))) from rfl, slabFullEquiv_inl, Equiv.apply_symm_apply]; rfl
  simp only [hfi1, hfj1, hfi2, hfj2, hfne, ↓reduceIte, zero_mul, sub_zero, hm1, one_mul, hdetR, mul_assoc]

/-- Positive-time site, temporal Wilson lines, and static-light/two-meson operators on `symL4`. -/
def posSiteAbove (e : CrossLink4D Lx Ly Lz T) (t : ℕ) (ht : t ≤ T) : PosSite4D Lx Ly Lz T :=
  ⟨Function.update (linkDst4D e.1) 3 ⟨T + 1 + t, by show T + 1 + t < 2 * T + 2; omega⟩, by simp [Function.update_self]⟩
lemma posSiteAbove_lt_symL4 (e : CrossLink4D Lx Ly Lz T) {t : ℕ} (ht : t < T) : ((posSiteAbove e t (le_of_lt ht)).1 3).1 < symL4 Lx Ly Lz T 3 := by show T + 1 + t < 2 * T + 1; omega
def posTempLine (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (e : CrossLink4D Lx Ly Lz T) (t : ℕ) (ht : t ≤ T) : CompactSU N :=
  prodPath fun k : Fin t => U (mkLink4D (posSiteAbove e k.1 (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega)))
def fullCrossTempLine (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (e : CrossLink4D Lx Ly Lz T) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) : CompactSU N :=
  (posTempLine (reflectConfigSUN4D U) e t₁ h₁)⁻¹ * U e.1 * posTempLine U e t₂ h₂
def staticLightSlab (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (κ : ℝ) (e : CrossLink4D Lx Ly Lz T) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin N, (fullCrossTempLine U e t₁ t₂ h₁ h₂).1 a b * (wilsonDirac U κ)⁻¹ ((posSiteAbove e t₂ h₂).1, 0, b) (reflectSite4D (posSiteAbove e t₁ h₁).1, 0, a)
def twoMesonPosOp {NfPairs : ℕ} (hNf : 1 ≤ NfPairs) (e₀ eR : CrossLink4D Lx Ly Lz T) (t : ℕ) (ht : t ≤ T)
    (ab : Fin N × Fin N) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) : Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) :=
  let e := multiPosEquiv Lx Ly Lz T N (2 * NfPairs); let f₀ : Fin (2 * NfPairs) := ⟨0, by omega⟩; let f₁ : Fin (2 * NfPairs) := ⟨1, by omega⟩
  (∑ c₁ : Fin N, star ((posTempLine U e₀ t ht).1 ab.1 c₁) • psiBar (e.symm (f₁, (posSiteAbove e₀ t ht, 2, c₁)))) *
  (∑ c₂ : Fin N, (posTempLine U eR t ht).1 ab.2 c₂ • psi (e.symm (f₀, (posSiteAbove eR t ht, 0, c₂))))
def twoMesonCrossC (e₀ eR : CrossLink4D Lx Ly Lz T) (g : CrossConfigSUN4D N Lx Ly Lz T) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun r a => star ((g e₀).1 r.1 a.1) * (g eR).1 r.2 a.2
def twoMesonCrossM (e₀ eR : CrossLink4D Lx Ly Lz T) (uC : CrossConfigSUN4D N Lx Ly Lz T) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ :=
  Matrix.of fun a a' => ((uC e₀)⁻¹).1 a'.1 a.1 * (uC eR).1 a.2 a'.2
lemma twoMesonCrossM_fac (e₀ eR : CrossLink4D Lx Ly Lz T) (g h : CrossConfigSUN4D N Lx Ly Lz T) :
    twoMesonCrossM e₀ eR (fun e => (g e)⁻¹ * h e) = (twoMesonCrossC e₀ eR g)ᴴ * twoMesonCrossC e₀ eR h := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp only [twoMesonCrossM, twoMesonCrossC, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have h1 : (∑ r : Fin N, ∑ s : Fin N, star (star ((g e₀).1 r a) * (g eR).1 s b) * (star ((h e₀).1 r a') * (h eR).1 s b')) =
      (∑ r : Fin N, star ((h e₀).1 r a') * (g e₀).1 r a) * (∑ s : Fin N, star ((g eR).1 s b) * (h eR).1 s b') := by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by rw [star_mul', star_star]; ring
  rw [h1]; congr 1; rw [mul_inv_rev, inv_inv]; rfl
lemma posTempLine_supp (e : CrossLink4D Lx Ly Lz T) (t : ℕ) (ht : t ≤ T) (uC₁ uC₂ : CrossConfigSUN4D N Lx Ly Lz T) (uP uM₁ uM₂ : PosConfigSUN4D N Lx Ly Lz T) :
    posTempLine (mergeConfigSUN4D uC₁ uP uM₁) e t ht = posTempLine (mergeConfigSUN4D uC₂ uP uM₂) e t ht := by
  refine prodPath_congr fun k => ?_
  have hp : isPosLink4D (mkLink4D (posSiteAbove e k.1 (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega))) := by show T + 1 ≤ ((posSiteAbove e k.1 (by omega)).1 3).1; simp [posSiteAbove]
  rw [merge_pos_sym _ _ _ hp, merge_pos_sym _ _ _ hp]
private lemma staticLightSlab_conj (U : SUNConfig4D N (symL4 Lx Ly Lz T)) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (e : CrossLink4D Lx Ly Lz T) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    ∑ c₁ : Fin N, ∑ c₂ : Fin N, ((fullCrossTempLine U e t₁ t₂ h₁ h₂)⁻¹).1 c₂ c₁ *
        (wilsonDirac U κ)⁻¹ (reflectSite4D (posSiteAbove e t₁ h₁).1, 2, c₁) ((posSiteAbove e t₂ h₂).1, 2, c₂) =
      star (staticLightSlab U κ e t₁ t₂ h₁ h₂) := by
  unfold staticLightSlab; rw [star_sum]; refine Finset.sum_congr rfl fun c₁ _ => ?_; rw [star_sum]; refine Finset.sum_congr rfl fun c₂ _ => ?_; rw [star_mul']
  have hU : ((fullCrossTempLine U e t₁ t₂ h₁ h₂)⁻¹).1 c₂ c₁ = star ((fullCrossTempLine U e t₁ t₂ h₁ h₂).1 c₁ c₂) := rfl
  have hS : (wilsonDirac U κ)⁻¹ (reflectSite4D (posSiteAbove e t₁ h₁).1, 2, c₁) ((posSiteAbove e t₂ h₂).1, 2, c₂) =
      star ((wilsonDirac U κ)⁻¹ ((posSiteAbove e t₂ h₂).1, 0, c₂) (reflectSite4D (posSiteAbove e t₁ h₁).1, 0, c₁)) := by
    have h := congrFun (congrFun (quarkPropBlock_gamma5_hermitian U hκ (posSiteAbove e t₂ h₂).1 (reflectSite4D (posSiteAbove e t₁ h₁).1)) (2, c₁)) (2, c₂)
    change (wilsonDirac U κ)⁻¹ (reflectSite4D (posSiteAbove e t₁ h₁).1, 2, c₁) ((posSiteAbove e t₂ h₂).1, 2, c₂) = (spinColorMat γ5E N * (quarkPropBlock U κ (posSiteAbove e t₂ h₂).1 (reflectSite4D (posSiteAbove e t₁ h₁).1))ᴴ * spinColorMat γ5E N) (2, c₁) (2, c₂) at h
    rw [h]; simp only [Matrix.mul_apply, spinColorMat, quarkPropBlock, siteBlock, Matrix.conjTranspose_apply, Fintype.sum_prod_type, γ5E_eq]
    rw [Finset.sum_eq_single_of_mem (0 : Fin 4) (Finset.mem_univ _) fun α _ hα => by fin_cases α <;> simp at hα ⊢, Finset.sum_eq_single_of_mem c₂ (Finset.mem_univ _) fun b _ hb => by simp [hb],
      Finset.sum_eq_single_of_mem (0 : Fin 4) (Finset.mem_univ _) fun α _ hα => by fin_cases α <;> simp at hα ⊢, Finset.sum_eq_single_of_mem c₁ (Finset.mem_univ _) fun a _ ha => by simp [Ne.symm ha]]; simp
  rw [hU, hS, mul_comm]

/-- **Exact Grassmann–Wick Identity for the Two-Meson Crossing-Link OS Pairing on `symL4`.** -/
theorem osCrossPairingNum_twoMeson_eq {NfPairs : ℕ} (hNf : 1 ≤ NfPairs) (β : ℝ) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : |κ| < 1 / 8)
    (e₀ eR : CrossLink4D Lx Ly Lz T) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    osCrossPairingNum N (2 * NfPairs) (β / (N : ℝ)) κ (twoMesonCrossM e₀ eR)
      (twoMesonPosOp hNf e₀ eR t₁ h₁) (twoMesonPosOp hNf e₀ eR t₂ h₂) =
    ∫ U : Config4D N (symL4 Lx Ly Lz T), (star (staticLightSlab U κ e₀ t₁ t₂ h₁ h₂) * staticLightSlab U κ eR t₁ t₂ h₁ h₂) *
      (((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ)) ∂(μConfig4D N (symL4 Lx Ly Lz T)) := by
  unfold osCrossPairingNum; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_); dsimp only
  rw [← boltzmann4D_eq_wilsonBoltzmannSUN_4D N β U]
  have hs0 : ∀ (x : PosSite4D Lx Ly Lz T) (c : Fin N), osSignVec Lx Ly Lz T N (2 * NfPairs) κ ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨0, by omega⟩, (x, 0, c))) = -1 := fun _ _ => by simp [osSignVec, hκ0, γE]
  have hs2 : ∀ (x : PosSite4D Lx Ly Lz T) (c : Fin N), osSignVec Lx Ly Lz T N (2 * NfPairs) κ ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨1, by omega⟩, (x, 2, c))) = 1 := fun _ _ => by simp [osSignVec, hκ0, γE]
  let P₀ : Fin N → Fin N → ℂ := fun a a' => ∑ c₁ : Fin N, ∑ c₁' : Fin N, (posTempLine (reflectConfigSUN4D U) e₀ t₁ h₁).1 a c₁ * star ((posTempLine U e₀ t₂ h₂).1 a' c₁') * (wilsonDirac U κ)⁻¹ (reflectSite4D (posSiteAbove e₀ t₁ h₁).1, 2, c₁) ((posSiteAbove e₀ t₂ h₂).1, 2, c₁')
  let PR : Fin N → Fin N → ℂ := fun b b' => ∑ c₂ : Fin N, ∑ c₂' : Fin N, star ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁).1 b c₂) * (posTempLine U eR t₂ h₂).1 b' c₂' * (wilsonDirac U κ)⁻¹ ((posSiteAbove eR t₂ h₂).1, 0, c₂') (reflectSite4D (posSiteAbove eR t₁ h₁).1, 0, c₂)
  have hpt : ∀ ab ab' : Fin N × Fin N, berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (thetaSign (osSignVec Lx Ly Lz T N (2 * NfPairs) κ) (twoMesonPosOp hNf e₀ eR t₁ h₁ ab (reflectConfigSUN4D U))) *
      embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (twoMesonPosOp hNf e₀ eR t₂ h₂ ab' U) * gExp (-slabWilsonAction (2 * NfPairs) U κ)) =
      (((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * P₀ ab.1 ab'.1 * PR ab.2 ab'.2 := fun ab ab' => by
    dsimp only [twoMesonPosOp, P₀, PR]; rw [thetaSign_mul, thetaSign_sum, thetaSign_sum]
    simp only [thetaSign_smul, thetaSign_psi, thetaSign_psiBar, star_star, hs0, hs2, one_smul, smul_smul]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    have hpull : ∀ c₂ c₁ c₁' c₂' : Fin N,
        berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) ((star ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁).1 ab.2 c₂) * -1) • psiBar ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨0, by omega⟩, (posSiteAbove eR t₁ h₁, 0, c₂))) *
            ((posTempLine (reflectConfigSUN4D U) e₀ t₁ h₁).1 ab.1 c₁ • psi ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨1, by omega⟩, (posSiteAbove e₀ t₁ h₁, 2, c₁))))) *
          embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) ((star ((posTempLine U e₀ t₂ h₂).1 ab'.1 c₁') • psiBar ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨1, by omega⟩, (posSiteAbove e₀ t₂ h₂, 2, c₁')))) *
            ((posTempLine U eR t₂ h₂).1 ab'.2 c₂' • psi ((multiPosEquiv Lx Ly Lz T N (2 * NfPairs)).symm (⟨0, by omega⟩, (posSiteAbove eR t₂ h₂, 0, c₂'))))) * gExp (-slabWilsonAction (2 * NfPairs) U κ)) =
        (star ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁).1 ab.2 c₂) * (posTempLine (reflectConfigSUN4D U) e₀ t₁ h₁).1 ab.1 c₁ *
          star ((posTempLine U e₀ t₂ h₂).1 ab'.1 c₁') * (posTempLine U eR t₂ h₂).1 ab'.2 c₂') *
          ((((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) *
            (wilsonDirac U κ)⁻¹ (reflectSite4D (posSiteAbove e₀ t₁ h₁).1, 2, c₁) ((posSiteAbove e₀ t₂ h₂).1, 2, c₁') *
            (wilsonDirac U κ)⁻¹ ((posSiteAbove eR t₂ h₂).1, 0, c₂') (reflectSite4D (posSiteAbove eR t₁ h₁).1, 0, c₂)) := fun c₂ c₁ c₁' c₂' => by
      have hsc : ∀ (x y z w : ℂ) (a₁ a₂ b₁ b₂ : Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))) (E : Grassmann (2 * multiPosCard Lx Ly Lz T N (2 * NfPairs) + 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs))),
          embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) ((x * -1) • a₁ * (y • a₂)) * embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) ((z • b₁) * (w • b₂)) * E =
          (x * y * z * w) • (embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) ((-(1 : ℂ)) • (a₁ * a₂)) * embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (b₁ * b₂) * E) := fun x y z w a₁ a₂ b₁ b₂ E => by
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_smul]; congr 1; ring
      rw [hsc, map_smul, smul_eq_mul]
      exact congrArg ((star ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁).1 ab.2 c₂) * (posTempLine (reflectConfigSUN4D U) e₀ t₁ h₁).1 ab.1 c₁ *
        star ((posTempLine U e₀ t₂ h₂).1 ab'.1 c₁') * (posTempLine U eR t₂ h₂).1 ab'.2 c₂') * ·)
        (berezinInt_slab_wick_two_flavors hNf U hκ (posSiteAbove e₀ t₁ h₁, 2, c₁) (posSiteAbove e₀ t₂ h₂, 2, c₁') (posSiteAbove eR t₁ h₁, 0, c₂) (posSiteAbove eR t₂ h₂, 0, c₂'))
    simp_rw [hpull]
    have hsw : ∀ (f : Fin N → Fin N → Fin N → Fin N → ℂ), (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ d, ∑ a, ∑ c, ∑ b, f a b c d := fun f => by
      trans ∑ a, ∑ b, ∑ d, ∑ c, f a b c d; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans ∑ a, ∑ d, ∑ b, ∑ c, f a b c d; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsw4 : ∀ (f : Fin N → Fin N → Fin N → Fin N → ℂ), (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := fun f => by
    trans ∑ a, ∑ c, ∑ b, ∑ d, f a b c d; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    trans ∑ a, ∑ d, ∑ b, f a b c d; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    exact Finset.sum_comm
  have hS0 : (∑ a : Fin N, ∑ a' : Fin N, ((U e₀.1)⁻¹).1 a' a * P₀ a a') = star (staticLightSlab U κ e₀ t₁ t₂ h₁ h₂) := by
    rw [← staticLightSlab_conj U hκ e₀ t₁ t₂ h₁ h₂]
    have hinv : (fullCrossTempLine U e₀ t₁ t₂ h₁ h₂)⁻¹ = (posTempLine U e₀ t₂ h₂)⁻¹ * (U e₀.1)⁻¹ * posTempLine (reflectConfigSUN4D U) e₀ t₁ h₁ := by unfold fullCrossTempLine; rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
    simp_rw [P₀, Finset.mul_sum]; rw [hsw4]; refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₁' _ => ?_
    rw [hinv]; simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    have hst : ((posTempLine U e₀ t₂ h₂)⁻¹).1 c₁' a' = star ((posTempLine U e₀ t₂ h₂).1 a' c₁') := rfl
    rw [hst]; ring
  have hSR : (∑ b : Fin N, ∑ b' : Fin N, (U eR.1).1 b b' * PR b b') = staticLightSlab U κ eR t₁ t₂ h₁ h₂ := by
    unfold staticLightSlab; simp_rw [PR, Finset.mul_sum]; rw [hsw4]; refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun c₂' _ => ?_
    unfold fullCrossTempLine; simp only [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_mul]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    have hst : ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁)⁻¹).1 c₂ b = star ((posTempLine (reflectConfigSUN4D U) eR t₁ h₁).1 b c₂) := rfl
    rw [hst]; ring
  have hsum : (∑ ab : Fin N × Fin N, ∑ ab' : Fin N × Fin N, twoMesonCrossM e₀ eR (fun e => U e.1) ab ab' *
      berezinInt (embedL (n := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (thetaSign (osSignVec Lx Ly Lz T N (2 * NfPairs) κ) (twoMesonPosOp hNf e₀ eR t₁ h₁ ab (reflectConfigSUN4D U))) *
        embedR (m := 2 * multiPosCard Lx Ly Lz T N (2 * NfPairs)) (twoMesonPosOp hNf e₀ eR t₂ h₂ ab' U) * gExp (-slabWilsonAction (2 * NfPairs) U κ))) =
      (((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * (star (staticLightSlab U κ e₀ t₁ t₂ h₁ h₂) * staticLightSlab U κ eR t₁ t₂ h₁ h₂) := by
    simp_rw [hpt, twoMesonCrossM, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← hS0, ← hSR]
    calc ∑ a : Fin N, ∑ b : Fin N, ∑ a' : Fin N, ∑ b' : Fin N, (((U e₀.1)⁻¹).1 a' a * (U eR.1).1 b b') * ((((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * P₀ a a' * PR b b')
        = ∑ a : Fin N, ∑ a' : Fin N, ∑ b : Fin N, ∑ b' : Fin N, (((U e₀.1)⁻¹).1 a' a * (U eR.1).1 b b') * ((((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * P₀ a a' * PR b b') :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a : Fin N, ∑ a' : Fin N, ((((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * (((U e₀.1)⁻¹).1 a' a * P₀ a a')) * (∑ b : Fin N, ∑ b' : Fin N, (U eR.1).1 b b' * PR b b') :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => by ring
      _ = (((wilsonDirac U κ).det.re ^ (2 * NfPairs) : ℝ) : ℂ) * ((∑ a : Fin N, ∑ a' : Fin N, ((U e₀.1)⁻¹).1 a' a * P₀ a a') * (∑ b : Fin N, ∑ b' : Fin N, (U eR.1).1 b b' * PR b b')) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [hsum]; push_cast; ring

end SlabWick

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
