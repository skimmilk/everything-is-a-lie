/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsBCAndDLR
import SymmetryPhysics.LatticeGauge.SUN.D4LocalLinkBulk
import SymmetryPhysics.LatticeGauge.SUN.D4BulkPositivity

/-!
# Small-`β` Boundary-Condition Independence, Periodic Torus Limit & DLR Uniqueness for 4D Pure `SU(N)` Yang–Mills

Establishes boundary-condition independence, periodic 4-torus convergence, and Dobrushin–Lanford–Ruelle
(DLR) uniqueness (at most one infinite-volume DLR Gibbs state) for coupled 4D pure `SU(N)`
Yang–Mills lattice gauge theory for **ALL ranks `N : ℕ`** (in particular all `N ≥ 2`, including
pure `SU(3)` Yang–Mills, the QCD gauge group) on ALL bounded continuous local link observables
(both real-valued `F : LocalLinkObsG (CompactSU N)` and complex-valued `F : LocalLinkObs N`,
gauge-invariant Wilson loops as well as non-gauge-invariant local link observables) throughout
the explicit `N`-independent strong-coupling window
`SUND4Gap.InGapWindow β := 0 < β ∧ 84 * (2 ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1`:

1. `sun_smallBeta_fixedBC_exp_decay` & `sun_smallBeta_localObs_fixedBC_exp_decay`: for EVERY
   `E_bdry ⊆ boxBoundaryLinks L`, EVERY prescribed boundary configuration `U_bdry : Config4D N L`
   (covering cold/`1` BC and all fixed BCs), and EVERY local observable with margin `≥ d`, the
   fixed-BC expectation differs from the free-BC expectation by an explicit `O(exp (-d))` bound
   uniform in `U_bdry`, `E_bdry`, and `N`.
2. `sun_smallBeta_bc_independence`, `sun_smallBeta_localObs_bc_independence`, &
   `sun_smallBeta_wilson_bc_independence`: along ANY box exhaustion and ANY sequence of boundary
   configurations, expectations converge to the exact same infinite-volume limit
   (`localLinkExpectInfSUN N β F`, matching `wilsonRectBulkLimitSUN N v₀ R T β` on rectangular
   Wilson loops in `InBulkWindow β`).
3. `sun_smallBeta_torus_exp_decay`, `sun_smallBeta_torus_convergence`, &
   `sun_smallBeta_wilson_torus_convergence`: periodic `T⁴(L_k)` expectations converge
   exponentially to the exact same infinite-volume limit.
4. `sun_smallBeta_unique_dlr_gibbs_state` & `sun_smallBeta_localObs_unique_dlr_gibbs_state`:
   every probability measure `ν` on `LinkZ4 → CompactSU N` satisfying the finite-box DLR equations
   agrees with the infinite-volume bulk expectation on every continuous local link observable
   (at most one infinite-volume DLR Gibbs state).
5. Non-vacuous `SU(3)` witnesses (`su3_bc_indep_witness_single_plaq` and
   `su3_bc_indep_witness_rect`) showing strictly positive single-plaquette bulk expectation
   `0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re` alongside uniform exponential BC-difference decay
   and periodic `T⁴(n + 4)` convergence.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4)
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUND4Bulk
open SymmetryPhysics.LatticeGauge.SUND4OSBulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox IsBoxExhaustion embedLinkZ4 rectLoopEdgesZ4)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk (shiftedEmbedLink4D)

noncomputable section

/-! ### 1. 4-Link `SU(N)` Wilson Plaquette Perturbation & Exact Identification with `boltzmann4D` -/

/-- 4-link `SU(N)` Wilson plaquette perturbation `φ(u₁, u₂, u₃, u₄) = plaqPerturb N β (u₁ u₂ u₃⁻¹ u₄⁻¹)`. -/
def suNPlaqPhi (N : ℕ) (β : ℝ) :
    CompactSU N × CompactSU N × CompactSU N × CompactSU N → ℝ :=
  fun ⟨u₁, u₂, u₃, u₄⟩ => plaqPerturb N β (u₁ * u₂ * u₃⁻¹ * u₄⁻¹)

lemma continuous_suNPlaqPhi (N : ℕ) (β : ℝ) : Continuous (suNPlaqPhi N β) :=
  (continuous_plaqPerturb N β).comp
    (((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_fst.comp (continuous_snd.comp continuous_snd)).inv).mul
      (continuous_snd.comp (continuous_snd.comp continuous_snd)).inv)

lemma abs_suNPlaqPhi_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (x : CompactSU N × CompactSU N × CompactSU N × CompactSU N) :
    |suNPlaqPhi N β x| ≤ Real.exp (2 * β) - 1 :=
  abs_plaqPerturb_le N hβ _

lemma exp_two_beta_sub_one_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.exp (2 * β) - 1 := by
  have : (1 : ℝ) ≤ Real.exp (2 * β) := Real.one_le_exp (by linarith)
  linarith

lemma inGapWindow_of_inBulkWindow {β : ℝ} (hB : InBulkWindow β) : SUND4Gap.InGapWindow β := by
  refine ⟨hB.1, ?_⟩
  have hSub : 0 ≤ Real.exp (2 * β) - 1 := exp_two_beta_sub_one_nonneg hB.1.le
  have hExp : Real.exp 3 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  have h1 : (84 : ℝ) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤
      (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1) := by
    have hCoef : (84 : ℝ) * (2 : ℝ) ^ 20 * Real.exp 3 ≤ (2 : ℝ) ^ 45 * Real.exp 5 := by
      have hNum : (84 : ℝ) * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 45 := by norm_num
      exact mul_le_mul hNum hExp (Real.exp_nonneg _) (by positivity)
    calc (84 : ℝ) * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1))
        = ((84 : ℝ) * (2 : ℝ) ^ 20 * Real.exp 3) * (Real.exp (2 * β) - 1) := by ring
      _ ≤ ((2 : ℝ) ^ 45 * Real.exp 5) * (Real.exp (2 * β) - 1) :=
          mul_le_mul_of_nonneg_right hCoef hSub
      _ = (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1) := by ring
  exact h1.trans hB.2.le

lemma boltzmann4D_eq_linkPartition_mul_glWeight {L : Fin 4 → ℕ} (N : ℕ) (β : ℝ) (U : Config4D N L) :
    boltzmann4D N β U =
      (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (suNPlaqPhi N β)) U := by
  have hZne : linkPartition N β ≠ 0 := (linkPartition_pos N β).ne'
  unfold boltzmann4D glWeight boxPlaqPerturbOf suNPlaqPhi
  change ∏ p : Z2D4.Plaq4D L, linkWeight N β (plaqHol4D N U p) =
    (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
      ∏ p : Z2D4.Plaq4D L, (1 + plaqPerturb N β (plaqHol4D N U p))
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  unfold plaqPerturb; field_simp [hZne]; ring

lemma partitionFn4D_eq_linkPartition_mul_glWeight_int {L : Fin 4 → ℕ} (N : ℕ) (β : ℝ) :
    SUND4Coupled.partitionFn4D N L β =
      (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D L) *
        ∫ U : GLCfg (boxPlaqLattice L) (CompactSU N),
          glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (suNPlaqPhi N β)) U
          ∂(μGLCfg (boxPlaqLattice L) (suNHaarMeasure N)) := by
  unfold SUND4Coupled.partitionFn4D
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => boltzmann4D_eq_linkPartition_mul_glWeight N β U)

lemma extendBoxG_one_eq_extendBoxSUN {L : Fin 4 → ℕ} {N : ℕ} (lo : SiteZ4) (U : Config4D N L) :
    extendBoxG lo U (fun _ => (1 : CompactSU N)) = extendBoxSUN lo U := by
  funext e
  have hEmb : ∀ e4 : Link4D L, shiftedEmbedLink4D lo e4 = embedLinkZ4 lo e4 := fun e4 =>
    Prod.ext rfl (funext fun ρ => by
      simp only [Z2D4Bulk.shiftedEmbedLink4D_apply, SU2D4Bulk.embedLinkZ4_eq,
        Z2D4Bulk.shiftSiteZ4, SU2D4Bulk.embedSiteZ4, Z2D4Thermo.embedSite4D]; ring)
  classical
  unfold extendBoxG extendBoxSUN
  simp only [hEmb]

/-! ### 2. Real & Complex Local Link Observables, Fixed-BC / Torus Expectations & Exact Bulk Matching -/

def sunLocalBoxExpectFreeR (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ)
    (F : LocalLinkObsG (CompactSU N)) : ℝ :=
  localBoxExpectFree (suNHaarMeasure N) (suNPlaqPhi N β) 1 lo L F

def sunLocalBoxExpectBCR (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : Config4D N L) (ω_ext : LinkZ4 → CompactSU N) (β : ℝ)
    (F : LocalLinkObsG (CompactSU N)) : ℝ :=
  localBoxExpectBC (suNHaarMeasure N) (suNPlaqPhi N β) lo L E_bdry U_bdry ω_ext F

def sunGibbsKernelR (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ)
    (F : LocalLinkObsG (CompactSU N)) (ω : LinkZ4 → CompactSU N) : ℝ :=
  localGibbsKernel (suNHaarMeasure N) (suNPlaqPhi N β) lo L F ω

def sunLocalTorusExpectR (N : ℕ) (L : ℕ) [NeZero L] (β : ℝ)
    (F : LocalLinkObsG (CompactSU N)) : ℝ :=
  localTorusExpect (suNHaarMeasure N) (suNPlaqPhi N β) L F

def sunLocalInfExpectR (N : ℕ) (β : ℝ) (F : LocalLinkObsG (CompactSU N)) : ℝ :=
  localInfExpect (suNHaarMeasure N) (suNPlaqPhi N β) 1 F

/-- Extract the real or imaginary part of `F : LocalLinkObs N` as a `LocalLinkObsG (CompactSU N)`. -/
def suNLocalObsPart {N : ℕ} (F : LocalLinkObs N) (part : ℂ → ℝ)
    (hCont : Continuous part) (hNorm : ∀ z : ℂ, |part z| ≤ ‖z‖) :
    LocalLinkObsG (CompactSU N) where
  fn ω := part (F.1 ω)
  supp := F.supp
  bound := F.bound
  bound_nonneg := F.bound_pos.le
  abs_le_bound ω := (hNorm _).trans (F.norm_le_bound ω)
  dep ω₁ ω₂ h := congrArg part (F.supportedOn_supp ω₁ ω₂ h)
  cont := by
    have hEq : (fun ω : LinkZ4 → CompactSU N => part (F.1 ω)) =
        fun ω => part (F.1 (extendByOneSUN (fun e : { e : LinkZ4 // e ∈ F.supp } => ω e.1))) :=
      funext fun ω => congrArg part (F.supportedOn_supp ω _ fun e he => by
        simp only [extendByOneSUN]; rw [dif_pos he])
    rw [hEq]
    exact hCont.comp (F.cont_supp.comp (continuous_pi fun e => continuous_apply e.1))

def suNLocalObsRe {N : ℕ} (F : LocalLinkObs N) : LocalLinkObsG (CompactSU N) :=
  suNLocalObsPart F Complex.re Complex.continuous_re Complex.abs_re_le_norm

def suNLocalObsIm {N : ℕ} (F : LocalLinkObs N) : LocalLinkObsG (CompactSU N) :=
  suNLocalObsPart F Complex.im Complex.continuous_im Complex.abs_im_le_norm

/-- Complex-valued fixed-BC, Gibbs-kernel, periodic-torus, and infinite-volume expectations for
`F : LocalLinkObs N`. -/
def sunLocalBoxExpectBC (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : Config4D N L) (ω_ext : LinkZ4 → CompactSU N) (β : ℝ) (F : LocalLinkObs N) : ℂ :=
  (sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsRe F) : ℂ) +
    Complex.I * (sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsIm F) : ℂ)

def sunGibbsKernel (N : ℕ) (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ)
    (F : LocalLinkObs N) (ω : LinkZ4 → CompactSU N) : ℂ :=
  (sunGibbsKernelR N lo L β (suNLocalObsRe F) ω : ℂ) +
    Complex.I * (sunGibbsKernelR N lo L β (suNLocalObsIm F) ω : ℂ)

def sunLocalTorusExpect (N : ℕ) (L : ℕ) [NeZero L] (β : ℝ) (F : LocalLinkObs N) : ℂ :=
  (sunLocalTorusExpectR N L β (suNLocalObsRe F) : ℂ) +
    Complex.I * (sunLocalTorusExpectR N L β (suNLocalObsIm F) : ℂ)

lemma sunLocalBoxExpectFreeR_eq_re_im (N : ℕ) (B : BoxZ4) (β : ℝ) (F : LocalLinkObs N) :
    sunLocalBoxExpectFreeR N B.lo B.L β (suNLocalObsRe F) = (localLinkExpectBulkSUN N B F β).re ∧
    sunLocalBoxExpectFreeR N B.lo B.L β (suNLocalObsIm F) = (localLinkExpectBulkSUN N B F β).im := by
  have hZpos : 0 < (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D B.L) :=
    pow_pos (linkPartition_pos N β) _
  have hZne : (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D B.L) ≠ 0 := hZpos.ne'
  obtain ⟨hRe, hIm⟩ := localLinkExpectBulkSUN_re_im B F β
  have hMatch : ∀ (part : ℂ → ℝ) (hC : Continuous part) (hN : ∀ z, |part z| ≤ ‖z‖),
      sunLocalBoxExpectFreeR N B.lo B.L β (suNLocalObsPart F part hC hN) =
        (∫ U, part (F.1 (extendBoxSUN B.lo U)) * boltzmann4D N β U ∂(μConfig4D N B.L)) /
          SUND4Coupled.partitionFn4D N B.L β := fun part hC hN => by
    unfold sunLocalBoxExpectFreeR localBoxExpectFree glExpect
    rw [partitionFn4D_eq_linkPartition_mul_glWeight_int N β]
    have hNum : (∫ U : Config4D N B.L, part (F.1 (extendBoxSUN B.lo U)) * boltzmann4D N β U ∂(μConfig4D N B.L)) =
        (linkPartition N β) ^ Fintype.card (Z2D4.Plaq4D B.L) *
          ∫ U : GLCfg (boxPlaqLattice B.L) (CompactSU N),
            part (F.1 (extendBoxSUN B.lo U)) *
              glWeight (boxPlaqLattice B.L) (boxPlaqPerturbOf (suNPlaqPhi N β)) U
            ∂(μGLCfg (boxPlaqLattice B.L) (suNHaarMeasure N)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [boltzmann4D_eq_linkPartition_mul_glWeight N β U]; ring
    rw [hNum, mul_div_mul_left _ _ hZne]
    refine congrArg (· / _) (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_))
    dsimp only [suNLocalObsPart]
    rw [extendBoxG_one_eq_extendBoxSUN B.lo U]
  exact ⟨(hMatch Complex.re Complex.continuous_re Complex.abs_re_le_norm).trans hRe.symm,
    (hMatch Complex.im Complex.continuous_im Complex.abs_im_le_norm).trans hIm.symm⟩

lemma sunLocalInfExpectR_eq_re_im (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (F : LocalLinkObs N) :
    sunLocalInfExpectR N β (suNLocalObsRe F) = (localLinkExpectInfSUN N β F).re ∧
    sunLocalInfExpectR N β (suNLocalObsIm F) = (localLinkExpectInfSUN N β F).im := by
  have hExh : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) :=
    SUND4OSBulk.centeredBox_isBoxExhaustion
  have hMain := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N hExh F hW
  have hReBulk : Tendsto (fun n : ℕ => (localLinkExpectBulkSUN N (centeredBox n) F β).re)
      atTop (𝓝 (localLinkExpectInfSUN N β F).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hMain
  have hImBulk : Tendsto (fun n : ℕ => (localLinkExpectBulkSUN N (centeredBox n) F β).im)
      atTop (𝓝 (localLinkExpectInfSUN N β F).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hMain
  have hReFree := tendsto_localBoxExpectFree_arbitrary_exhaustion (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hExh (suNLocalObsRe F)
  have hImFree := tendsto_localBoxExpectFree_arbitrary_exhaustion (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hExh (suNLocalObsIm F)
  refine ⟨tendsto_nhds_unique hReFree (hReBulk.congr fun n => (sunLocalBoxExpectFreeR_eq_re_im N (centeredBox n) β F).1.symm),
    tendsto_nhds_unique hImFree (hImBulk.congr fun n => (sunLocalBoxExpectFreeR_eq_re_im N (centeredBox n) β F).2.symm)⟩

/-- Rectangular `(0, 3)` `SU(N)` Wilson loop as a `LocalLinkObs N`. -/
def wilsonRectLocalObs (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) : LocalLinkObs N :=
  LocalLinkObs.mkOfSupp (rectLoopEdgesZ4 v₀ R T) (wilsonLoopSUNZ4 N v₀ R T)
    (fun _ _ h => wilsonLoopSUNZ4_eq_of_eq_on_edges N v₀ R T h)
    (by
      have hEdge : ∀ e ∈ rectLoopEdgesZ4 v₀ R T,
          Continuous (fun u : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T } → CompactSU N =>
            extendByOneSUN u e) := fun e he => by
        have : (fun u : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T } → CompactSU N =>
            extendByOneSUN u e) = fun u => u ⟨e, he⟩ := funext fun u => by
          simp only [extendByOneSUN]; rw [dif_pos he]
        rw [this]; exact continuous_apply (⟨e, he⟩ : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T })
      have hHol : Continuous (fun u : { e : LinkZ4 // e ∈ rectLoopEdgesZ4 v₀ R T } → CompactSU N =>
          rectLoopHolSUNZ4 v₀ R T (extendByOneSUN u)) :=
        (((continuous_prodPath fun _ => hEdge _ (by simp [rectLoopEdgesZ4])).mul
          (continuous_prodPath fun _ => hEdge _ (by simp [rectLoopEdgesZ4]))).mul
          (continuous_prodPath fun _ => hEdge _ (by simp [rectLoopEdgesZ4])).inv).mul
          (continuous_prodPath fun _ => hEdge _ (by simp [rectLoopEdgesZ4])).inv
      exact continuous_const.mul ((continuous_suN_trace N).comp hHol))

lemma wilsonRectLocalObs_bound (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) :
    (wilsonRectLocalObs N v₀ R T).bound = 1 := by
  apply le_antisymm _ (wilsonRectLocalObs N v₀ R T).one_le_bound
  unfold LocalLinkObs.bound
  refine max_le le_rfl (csSup_le (Set.range_nonempty _) ?_)
  rintro _ ⟨u, rfl⟩
  exact norm_wilsonLoopSUNZ4_le_one N v₀ R T _

lemma localLinkExpectInfSUN_wilsonRect_eq (N : ℕ) (v₀ : SiteZ4) (R T : ℕ)
    {β : ℝ} (hB : InBulkWindow β) :
    localLinkExpectInfSUN N β (wilsonRectLocalObs N v₀ R T) = wilsonRectBulkLimitSUN N v₀ R T β := by
  have h1 := tendsto_localLinkExpectBulkSUN_arbitrary_exhaustion N
    SUND4OSBulk.centeredBox_isBoxExhaustion (wilsonRectLocalObs N v₀ R T) (inGapWindow_of_inBulkWindow hB)
  have h2 := tendsto_wilsonRectBulkSUN_centeredBox N v₀ R T hB
  have hEqEv : (fun n : ℕ => localLinkExpectBulkSUN N (centeredBox n) (wilsonRectLocalObs N v₀ R T) β) =ᶠ[atTop]
      (fun n : ℕ => wilsonRectBulkSUN N (centeredBox n).lo (centeredBox n).L v₀ R T β) := by
    have hFits : ∀ᶠ n in atTop, SU2D4Bulk.LoopFitsInBox (centeredBox n).lo (centeredBox n).L v₀ R T := by
      have hExh := SUND4OSBulk.centeredBox_isBoxExhaustion
      have h0 := (tendsto_atBot.mp (hExh.1 0)) (v₀ 0)
      have h1' := (tendsto_atBot.mp (hExh.1 1)) (v₀ 1)
      have h2' := (tendsto_atBot.mp (hExh.1 2)) (v₀ 2)
      have h3 := (tendsto_atBot.mp (hExh.1 3)) (v₀ 3)
      have u0 := (tendsto_atTop.mp (hExh.2 0)) (v₀ 0 + (R : ℤ))
      have u1 := (tendsto_atTop.mp (hExh.2 1)) (v₀ 1)
      have u2 := (tendsto_atTop.mp (hExh.2 2)) (v₀ 2)
      have u3 := (tendsto_atTop.mp (hExh.2 3)) (v₀ 3 + (T : ℤ))
      filter_upwards [h0, h1', h2', h3, u0, u1, u2, u3] with n a0 a1 a2 a3 b0 b1 b2 b3
      exact ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩
    filter_upwards [hFits] with n hFit
    unfold wilsonRectBulkSUN localLinkExpectBulkSUN
    rw [if_pos hFit]; rfl
  exact tendsto_nhds_unique h1 (h2.congr' hEqEv.symm)

/-! ### 3. Headline Small-`β` BC Independence, Periodic Torus & Unique DLR Gibbs State Theorems (All `N`) -/

/-- **Uniform exponential fixed-BC decay** for EVERY real continuous local link observable
`F : LocalLinkObsG (CompactSU N)` across ALL ranks `N : ℕ`, ALL boundary link subsets
`E_bdry ⊆ boxBoundaryLinks L`, and ALL boundary gauge configurations `U_bdry : Config4D N L`. -/
theorem sun_smallBeta_fixedBC_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : Config4D N L) (ω_ext : LinkZ4 → CompactSU N) (F : LocalLinkObsG (CompactSU N)) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp d) :
    |sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β F - sunLocalBoxExpectFreeR N lo L β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localBoxExpectBC_diff_free_le (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hEsub U_bdry ω_ext F hM

/-- **Complex-valued uniform exponential fixed-BC decay** for EVERY `F : LocalLinkObs N`. -/
theorem sun_smallBeta_localObs_fixedBC_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : Config4D N L) (ω_ext : LinkZ4 → CompactSU N) (F : LocalLinkObs N) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp d) :
    ‖sunLocalBoxExpectBC N lo L E_bdry U_bdry ω_ext β F - localLinkExpectBulkSUN N ⟨lo, L⟩ F β‖ ≤
      2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by
  have hRe := sun_smallBeta_fixedBC_exp_decay N hW hEsub U_bdry ω_ext (suNLocalObsRe F) hM
  have hIm := sun_smallBeta_fixedBC_exp_decay N hW hEsub U_bdry ω_ext (suNLocalObsIm F) hM
  obtain ⟨hFreeRe, hFreeIm⟩ := sunLocalBoxExpectFreeR_eq_re_im N ⟨lo, L⟩ β F
  rw [hFreeRe] at hRe; rw [hFreeIm] at hIm
  have hSubRe : (sunLocalBoxExpectBC N lo L E_bdry U_bdry ω_ext β F -
      localLinkExpectBulkSUN N ⟨lo, L⟩ F β).re =
      sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsRe F) -
        (localLinkExpectBulkSUN N ⟨lo, L⟩ F β).re := by
    simp [sunLocalBoxExpectBC]
  have hSubIm : (sunLocalBoxExpectBC N lo L E_bdry U_bdry ω_ext β F -
      localLinkExpectBulkSUN N ⟨lo, L⟩ F β).im =
      sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsIm F) -
        (localLinkExpectBulkSUN N ⟨lo, L⟩ F β).im := by
    simp [sunLocalBoxExpectBC]
  have hNorm : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z => by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
  calc ‖sunLocalBoxExpectBC N lo L E_bdry U_bdry ω_ext β F - localLinkExpectBulkSUN N ⟨lo, L⟩ F β‖
      ≤ |sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsRe F) -
          (localLinkExpectBulkSUN N ⟨lo, L⟩ F β).re| +
        |sunLocalBoxExpectBCR N lo L E_bdry U_bdry ω_ext β (suNLocalObsIm F) -
          (localLinkExpectBulkSUN N ⟨lo, L⟩ F β).im| := by
        rw [← hSubRe, ← hSubIm]; exact hNorm _
    _ ≤ F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) +
        F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := add_le_add hRe hIm
    _ = 2 * F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by ring

/-- **Boundary-condition independence** on arbitrary real local link observables `F : LocalLinkObsG (CompactSU N)`. -/
theorem sun_smallBeta_bc_independence (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Config4D N (L k)) (ω_ext : ℕ → LinkZ4 → CompactSU N)
    (F : LocalLinkObsG (CompactSU N)) :
    Tendsto (fun k : ℕ => sunLocalBoxExpectBCR N (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β F)
      atTop (𝓝 (sunLocalInfExpectR N β F)) :=
  tendsto_localBoxExpectBC_arbitrary_exhaustion (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hExh E_bdry hEsub U_bdry ω_ext F

/-- **Boundary-condition independence** on arbitrary complex local observables `F : LocalLinkObs N`,
converging to `localLinkExpectInfSUN N β F`. -/
theorem sun_smallBeta_localObs_bc_independence (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Config4D N (L k)) (ω_ext : ℕ → LinkZ4 → CompactSU N)
    (F : LocalLinkObs N) :
    Tendsto (fun k : ℕ => sunLocalBoxExpectBC N (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β F)
      atTop (𝓝 (localLinkExpectInfSUN N β F)) := by
  obtain ⟨hInfRe, hInfIm⟩ := sunLocalInfExpectR_eq_re_im N hW F
  have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (sun_smallBeta_bc_independence N hW hExh E_bdry hEsub U_bdry ω_ext (suNLocalObsRe F))
  have hIm := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (sun_smallBeta_bc_independence N hW hExh E_bdry hEsub U_bdry ω_ext (suNLocalObsIm F))).const_mul Complex.I
  rw [hInfRe] at hRe; rw [hInfIm] at hIm
  have hSum := hRe.add hIm
  simpa only [sunLocalBoxExpectBC, Function.comp_apply, mul_comm Complex.I, Complex.re_add_im] using hSum

/-- **Wilson-loop boundary-condition independence** for rectangular `R × T` loops in `InBulkWindow β`. -/
theorem sun_smallBeta_wilson_bc_independence (N : ℕ) {β : ℝ} (hB : InBulkWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, Config4D N (L k)) (ω_ext : ℕ → LinkZ4 → CompactSU N)
    (v₀ : SiteZ4) (R T : ℕ) :
    Tendsto (fun k : ℕ => sunLocalBoxExpectBC N (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) β
      (wilsonRectLocalObs N v₀ R T)) atTop (𝓝 (wilsonRectBulkLimitSUN N v₀ R T β)) := by
  rw [← localLinkExpectInfSUN_wilsonRect_eq N v₀ R T hB]
  exact sun_smallBeta_localObs_bc_independence N (inGapWindow_of_inBulkWindow hB)
    hExh E_bdry hEsub U_bdry ω_ext (wilsonRectLocalObs N v₀ R T)

/-- **Periodic 4-torus exponential comparison & convergence** to the infinite-volume bulk limit. -/
theorem sun_smallBeta_torus_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {L : ℕ} [NeZero L] (hL : 4 ≤ L) (F : LocalLinkObsG (CompactSU N)) {d : ℕ}
    (hM : BoxLinkMargin (torusCenterLo L) (torusInnerBoxL L) F.supp d) :
    |sunLocalTorusExpectR N L β F - sunLocalBoxExpectFreeR N (torusCenterLo L) (torusInnerBoxL L) β F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) :=
  localTorusExpect_diff_free_le (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hL F hM

theorem sun_smallBeta_torus_convergence (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop)
    (F : LocalLinkObsG (CompactSU N)) :
    Tendsto (fun k : ℕ => sunLocalTorusExpectR N (L k) β F) atTop (𝓝 (sunLocalInfExpectR N β F)) :=
  tendsto_localTorusExpect (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hL F

theorem sun_smallBeta_localObs_torus_convergence (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop)
    (F : LocalLinkObs N) :
    Tendsto (fun k : ℕ => sunLocalTorusExpect N (L k) β F) atTop (𝓝 (localLinkExpectInfSUN N β F)) := by
  obtain ⟨hInfRe, hInfIm⟩ := sunLocalInfExpectR_eq_re_im N hW F
  have hRe := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (sun_smallBeta_torus_convergence N hW hL (suNLocalObsRe F))
  have hIm := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (sun_smallBeta_torus_convergence N hW hL (suNLocalObsIm F))).const_mul Complex.I
  rw [hInfRe] at hRe; rw [hInfIm] at hIm
  simpa only [sunLocalTorusExpect, Function.comp_apply, mul_comm Complex.I, Complex.re_add_im] using hRe.add hIm

theorem sun_smallBeta_wilson_torus_convergence (N : ℕ) {β : ℝ} (hB : InBulkWindow β)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop)
    (v₀ : SiteZ4) (R T : ℕ) :
    Tendsto (fun k : ℕ => sunLocalTorusExpect N (L k) β (wilsonRectLocalObs N v₀ R T))
      atTop (𝓝 (wilsonRectBulkLimitSUN N v₀ R T β)) := by
  rw [← localLinkExpectInfSUN_wilsonRect_eq N v₀ R T hB]
  exact sun_smallBeta_localObs_torus_convergence N (inGapWindow_of_inBulkWindow hB) hL
    (wilsonRectLocalObs N v₀ R T)

/-- **4D Pure `SU(N)` Yang–Mills DLR Uniqueness (At Most One Infinite-Volume DLR Gibbs State) in `SUND4Gap.InGapWindow β`:**
Every probability measure `ν` on `LinkZ4 → CompactSU N` satisfying the finite-box DLR equation
`∫ ω, F.fn ω ∂ν = ∫ ω, sunGibbsKernelR N (lo k) (L k) β F ω ∂ν` along a box exhaustion obeys
`∫ ω, F.fn ω ∂ν = sunLocalInfExpectR N β F` for EVERY continuous local link observable
`F : LocalLinkObsG (CompactSU N)` (and similarly for every complex `F : LocalLinkObs N`). -/
theorem sun_smallBeta_unique_dlr_gibbs_state (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν : Measure (LinkZ4 → CompactSU N)) [IsProbabilityMeasure ν]
    (F : LocalLinkObsG (CompactSU N))
    (hDLR : ∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, sunGibbsKernelR N (lo k) (L k) β F ω ∂ν) :
    ∫ ω, F.fn ω ∂ν = sunLocalInfExpectR N β F :=
  dlr_unique_gibbs_state_of_localPlaq (suNHaarMeasure N) (suNPlaqPhi N β) 1
    (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
    hW.2 hExh ν F hDLR

theorem sun_smallBeta_localObs_unique_dlr_gibbs_state (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν : Measure (LinkZ4 → CompactSU N)) [IsProbabilityMeasure ν]
    (F : LocalLinkObs N)
    (hDLR : ∀ k, ∫ ω, F.1 ω ∂ν = ∫ ω, sunGibbsKernel N (lo k) (L k) β F ω ∂ν) :
    ∫ ω, F.1 ω ∂ν = localLinkExpectInfSUN N β F := by
  obtain ⟨hInfRe, hInfIm⟩ := sunLocalInfExpectR_eq_re_im N hW F
  have hContF : Continuous F.1 := by
    have hEq : F.1 = fun ω => F.1 (extendByOneSUN (fun e : { e : LinkZ4 // e ∈ F.supp } => ω e.1)) :=
      funext fun ω => F.supportedOn_supp ω _ fun e he => by simp only [extendByOneSUN]; rw [dif_pos he]
    rw [hEq]; exact F.cont_supp.comp (continuous_pi fun e => continuous_apply e.1)
  have hIntF : Integrable F.1 ν :=
    hContF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntK : ∀ k, Integrable (sunGibbsKernel N (lo k) (L k) β F) ν := fun k => by
    have hCRe := continuous_localGibbsKernel (suNHaarMeasure N) (suNPlaqPhi N β)
      (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
      hW.2 (lo k) (L k) (suNLocalObsRe F)
    have hCIm := continuous_localGibbsKernel (suNHaarMeasure N) (suNPlaqPhi N β)
      (continuous_suNPlaqPhi N β) (exp_two_beta_sub_one_nonneg hW.1.le) (abs_suNPlaqPhi_le N hW.1.le)
      hW.2 (lo k) (L k) (suNLocalObsIm F)
    exact ((Complex.continuous_ofReal.comp hCRe).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hCIm))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hReF : ∫ ω, (suNLocalObsRe F).fn ω ∂ν = (∫ ω, F.1 ω ∂ν).re :=
    Complex.reCLM.integral_comp_comm hIntF
  have hImF : ∫ ω, (suNLocalObsIm F).fn ω ∂ν = (∫ ω, F.1 ω ∂ν).im :=
    Complex.imCLM.integral_comp_comm hIntF
  have hReK : ∀ k, ∫ ω, sunGibbsKernelR N (lo k) (L k) β (suNLocalObsRe F) ω ∂ν =
      (∫ ω, sunGibbsKernel N (lo k) (L k) β F ω ∂ν).re := fun k => by
    have h := Complex.reCLM.integral_comp_comm (hIntK k)
    simpa only [Complex.reCLM_apply, sunGibbsKernel, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_zero, add_zero] using h
  have hImK : ∀ k, ∫ ω, sunGibbsKernelR N (lo k) (L k) β (suNLocalObsIm F) ω ∂ν =
      (∫ ω, sunGibbsKernel N (lo k) (L k) β F ω ∂ν).im := fun k => by
    have h := Complex.imCLM.integral_comp_comm (hIntK k)
    simpa only [Complex.imCLM_apply, sunGibbsKernel, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
      zero_add] using h
  have hReEq := sun_smallBeta_unique_dlr_gibbs_state N hW hExh ν (suNLocalObsRe F)
    fun k => by rw [hReF, hReK k, hDLR k]
  have hImEq := sun_smallBeta_unique_dlr_gibbs_state N hW hExh ν (suNLocalObsIm F)
    fun k => by rw [hImF, hImK k, hDLR k]
  exact Complex.ext (by rw [← hReF, hReEq, hInfRe]) (by rw [← hImF, hImEq, hInfIm])

/-! ### 4. Concrete Non-Vacuous Pure `SU(3)` Yang–Mills Witnesses (Single Plaquette & `R × T` Loops) -/

/-- **Pure `SU(3)` Yang–Mills Single-Plaquette Witness:**
Explicit strong-coupling `β₀` in `InBulkPosWindow 3 ∩ SUND4Gap.InGapWindow` with strictly positive
infinite-volume plaquette expectation `0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re`, uniform
exponential fixed-BC decay over ALL boundary gauge configurations `U_bdry`, and periodic
`T⁴(n + 4)` convergence to `wilsonRectBulkLimitSUN 3 0 1 1 β₀`. -/
theorem su3_bc_indep_witness_single_plaq :
    ∃ β₀ : ℝ, InBulkPosWindow 3 β₀ ∧ SUND4Gap.InGapWindow β₀ ∧
      0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : Config4D 3 L) (d : ℕ),
        BoxLinkMargin lo L (wilsonRectLocalObs 3 0 1 1).supp d →
        ‖sunLocalBoxExpectBC 3 lo L (boxBoundaryLinks L) U_bdry (fun _ => 1) β₀
            (wilsonRectLocalObs 3 0 1 1) -
          localLinkExpectBulkSUN 3 ⟨lo, L⟩ (wilsonRectLocalObs 3 0 1 1) β₀‖ ≤
          2 * bcDiffPrefactor (wilsonRectLocalObs 3 0 1 1).supp.card * Real.exp (-(d : ℝ))) ∧
      Tendsto (fun n : ℕ => sunLocalTorusExpect 3 (n + 4) β₀ (wilsonRectLocalObs 3 0 1 1))
        atTop (𝓝 (wilsonRectBulkLimitSUN 3 0 1 1 β₀)) := by
  obtain ⟨β₀, hP₀, hB₀, _⟩ := bulkPosWindow_nonempty (N := 3) (by decide)
  have hW₀ := inGapWindow_of_inBulkWindow hB₀
  have hPos := (wilsonRectBulkLimitSUN_singlePlaq_pos (N := 3) (by decide) 0 hP₀).2.1
  have hSeq : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  refine ⟨β₀, hP₀, hW₀, hPos, fun lo L U_bdry d hM => ?_,
    sun_smallBeta_wilson_torus_convergence 3 hB₀ (L := fun n => n + 4) hSeq 0 1 1⟩
  simpa only [wilsonRectLocalObs_bound, mul_one] using
    sun_smallBeta_localObs_fixedBC_exp_decay 3 hW₀ Finset.Subset.rfl U_bdry (fun _ => 1)
      (wilsonRectLocalObs 3 0 1 1) hM

/-- **Pure `SU(3)` Yang–Mills General `R × T` Loop Witness:**
Uniform exponential fixed-BC decay and periodic `T⁴(n + 4)` convergence to
`wilsonRectBulkLimitSUN 3 0 R T β₀`, alongside strict single-plaquette positivity `0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re`. -/
theorem su3_bc_indep_witness_rect (R T : ℕ) :
    ∃ β₀ : ℝ, InBulkPosWindow 3 β₀ ∧ SUND4Gap.InGapWindow β₀ ∧
      0 < (wilsonRectBulkLimitSUN 3 0 1 1 β₀).re ∧
      (∀ (lo : SiteZ4) (L : Fin 4 → ℕ) (U_bdry : Config4D 3 L) (d : ℕ),
        BoxLinkMargin lo L (wilsonRectLocalObs 3 0 R T).supp d →
        ‖sunLocalBoxExpectBC 3 lo L (boxBoundaryLinks L) U_bdry (fun _ => 1) β₀
            (wilsonRectLocalObs 3 0 R T) -
          localLinkExpectBulkSUN 3 ⟨lo, L⟩ (wilsonRectLocalObs 3 0 R T) β₀‖ ≤
          2 * bcDiffPrefactor (wilsonRectLocalObs 3 0 R T).supp.card * Real.exp (-(d : ℝ))) ∧
      Tendsto (fun n : ℕ => sunLocalTorusExpect 3 (n + 4) β₀ (wilsonRectLocalObs 3 0 R T))
        atTop (𝓝 (wilsonRectBulkLimitSUN 3 0 R T β₀)) := by
  obtain ⟨β₀, hP₀, hB₀, _⟩ := bulkPosWindow_nonempty (N := 3) (by decide)
  have hW₀ := inGapWindow_of_inBulkWindow hB₀
  have hPos := (wilsonRectBulkLimitSUN_singlePlaq_pos (N := 3) (by decide) 0 hP₀).2.1
  have hSeq : Tendsto (fun n : ℕ => n + 4) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  refine ⟨β₀, hP₀, hW₀, hPos, fun lo L U_bdry d hM => ?_,
    sun_smallBeta_wilson_torus_convergence 3 hB₀ (L := fun n => n + 4) hSeq 0 R T⟩
  simpa only [wilsonRectLocalObs_bound, mul_one] using
    sun_smallBeta_localObs_fixedBC_exp_decay 3 hW₀ Finset.Subset.rfl U_bdry (fun _ => 1)
      (wilsonRectLocalObs 3 0 R T) hM

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
