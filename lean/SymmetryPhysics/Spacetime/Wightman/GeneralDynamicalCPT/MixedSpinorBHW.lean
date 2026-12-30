/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.ConjSpinorRep

/-!
# Mixed-Word General-Spinor `n`-Point Bargmann–Hall–Wightman Extension

Generalizes `bhwExtendSpinor` and `bargmann_hall_wightman_npt` to arbitrary mixed field/adjoint
words `b : Fin (m + 1) → Bool` (slot `k` transforming by `slotSpinorRep ρ (b k)`):

1. **Mixed-Word Spinor Action & Local Complex Covariance (`mixedSpinorProdAction`,
   `HasLocalComplexCovarianceMixed`, `hasLocalComplexCovariance_mixed_of_real_sl2c`):**
   Transfers real `SL(2, ℂ)` covariance of any forward-tube holomorphic mixed-word family to local
   complex `SL(2, ℂ) × SL(2, ℂ)` covariance at every point of `ForwardTube m`.
2. **Mixed-Word `n`-Point BHW Gluing (`bhwExtendMixedSpinor`, `bargmann_hall_wightman_npt_mixed`):**
   Reuses `isPathConnected_sl2cForwardFiber_n` and `extendedTube_eqOn_of_jost` to construct the
   unique globally holomorphic `SL(2, ℂ) × SL(2, ℂ)`-covariant extension on `ExtendedTube m`,
   satisfying exact complex `PT = -I₄` covariance.
3. **Unconditional `StandardWightmanField4D` Extended-Tube Continuation (`wightmanExt`,
   `wightmanExt_bhw_package`):**
   Produces `wightmanExt F b α` on `ExtendedTube m` directly from `StandardWightmanField4D ρ H` +
   `IsHolomorphicSpinorRep ρ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Mixed-Word Holomorphic Spinor Action & Local Complex Covariance -/

/-- Mixed-word multi-index holomorphic spinor action
`∑ β, (∏ k, slotHoloRep ρ (b k) g (α k) (β k)) * W β z`. -/
def mixedSpinorProdAction {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool) (g : SL2C × SL2C)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), slotHoloRep ρ (b k) g (α k) (β k)) * W β z

lemma mixedSpinorProdAction_one {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) :
    mixedSpinorProdAction ρ b (1 : SL2C × SL2C) W α z = W α z := by
  simp only [mixedSpinorProdAction, slotHoloRep_one, Matrix.one_apply]
  have hprod (β : Fin (m + 1) → Fin d) :
      (∏ k : Fin (m + 1), if α k = β k then (1 : ℂ) else 0) = if β = α then 1 else 0 := by
    by_cases h : β = α
    · subst h; simp
    · rw [if_neg h]
      have hex : ∃ k, α k ≠ β k := by
        by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp [hprod]

lemma mixedSpinorProdAction_mul {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool)
    (g₁ g₂ : SL2C × SL2C)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) :
    mixedSpinorProdAction ρ b g₁ (fun β w => mixedSpinorProdAction ρ b g₂ W β w) α z =
      mixedSpinorProdAction ρ b (g₁ * g₂) W α z := by
  simp only [mixedSpinorProdAction, slotHoloRep_mul, Matrix.mul_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have hcoeff : (∑ β : Fin (m + 1) → Fin d,
      (∏ k : Fin (m + 1), slotHoloRep ρ (b k) g₁ (α k) (β k)) *
      (∏ k : Fin (m + 1), slotHoloRep ρ (b k) g₂ (β k) (γ k))) =
      ∏ k : Fin (m + 1), ∑ c : Fin d, slotHoloRep ρ (b k) g₁ (α k) c * slotHoloRep ρ (b k) g₂ c (γ k) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun k c => slotHoloRep ρ (b k) g₁ (α k) c * slotHoloRep ρ (b k) g₂ c (γ k)).symm
  rw [← hcoeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun β _ => by ring

lemma mixedSpinorProdAction_congr {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool)
    (g : SL2C × SL2C) {W₁ W₂ : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    {z₁ z₂ : Fin m → (Fin 4 → ℂ)} (h : ∀ β, W₁ β z₁ = W₂ β z₂) (α : Fin (m + 1) → Fin d) :
    mixedSpinorProdAction ρ b g W₁ α z₁ = mixedSpinorProdAction ρ b g W₂ α z₂ := by
  simp only [mixedSpinorProdAction]; exact Finset.sum_congr rfl fun β _ => by rw [h β]

private def mActConfigChart {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) (v : Fin 6 → ℂ) : Fin m → (Fin 4 → ℂ) :=
  fun k => unhermC (mat2OfVec (sl2cChartAVec v) * hermMatC (z k) * mat2OfVec (vecAdjugate (sl2cChartBVec v)))

private lemma mActConfigChart_eq {m : ℕ} {v : Fin 6 → ℂ} (hv : v ∈ Metric.ball 0 (1 / 4 : ℝ))
    (z : Fin m → (Fin 4 → ℂ)) :
    mActConfigChart z v = sl2cPairActConfig (sl2cChartA hv, sl2cChartB hv) z := by
  ext k μ
  rw [sl2cPairActConfig_eq_complexLorentzAct]
  have hBinv : ((sl2cChartB hv)⁻¹).1 = mat2OfVec (vecAdjugate (sl2cChartBVec v)) := by
    rw [← vec_sl2cChartB hv, vecAdjugate_eq_inv, mat2OfVec_vecOfMat2]
  simp only [mActConfigChart, complexLorentzAct, hBinv]; rfl

private lemma mActConfigChart_zero {m : ℕ} (z : Fin m → (Fin 4 → ℂ)) : mActConfigChart z 0 = z := by
  have h0 : (0 : Fin 6 → ℂ) ∈ Metric.ball (0 : Fin 6 → ℂ) (1 / 4 : ℝ) := Metric.mem_ball_self (by norm_num)
  rw [mActConfigChart_eq h0]
  have hA : sl2cChartA h0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cChartA, mat2OfVec, sl2cChartAVec])
  have hB : sl2cChartB h0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [sl2cChartB, mat2OfVec, sl2cChartBVec])
  rw [hA, hB, show (1, 1) = (1 : SL2C × SL2C) from rfl, sl2cPairActConfig_one]

private lemma mActConfigChart_diffOn {m : ℕ} {η : ℝ} (hη4 : η ≤ 1 / 4) (z : Fin m → (Fin 4 → ℂ)) :
    DifferentiableOn ℂ (mActConfigChart z) (Metric.ball 0 η) := by
  have hmat {f : (Fin 6 → ℂ) → Fin 4 → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 η)) (i j : Fin 2) :
      DifferentiableOn ℂ (fun v => mat2OfVec (f v) i j) (Metric.ball 0 η) := by
    fin_cases i <;> fin_cases j
    exacts [(differentiable_apply (0 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (1 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (2 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _),
      (differentiable_apply (3 : Fin 4)).differentiableOn.comp hf (Set.mapsTo_univ _ _)]
  have hAe := hmat (sl2cChartAVec_diff.mono (Metric.ball_subset_ball hη4))
  have hBe := hmat (differentiable_vecAdjugate.differentiableOn.comp
    (sl2cChartBVec_diff.mono (Metric.ball_subset_ball hη4)) (Set.mapsTo_univ _ _))
  exact differentiableOn_pi.mpr fun k => diffOn_unhermC fun i j => by
    simp only [Matrix.mul_apply]; exact DifferentiableOn.fun_sum fun r _ =>
      (DifferentiableOn.fun_sum fun s _ => (hAe i s).fun_mul (differentiableOn_const _)).fun_mul (hBe r j)

private lemma diffOn_finset_prod' {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Set E} (t : Finset ι) (f : ι → E → ℂ) (hf : ∀ i ∈ t, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a t' ha ih =>
    have hmul : (fun x => ∏ i ∈ insert a t', f i x) = fun x => f a x * ∏ i ∈ t', f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hmul]
    exact (hf a (Finset.mem_insert_self a t')).fun_mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Local complex `SL(2, ℂ) × SL(2, ℂ)` covariance for a mixed field/adjoint word `b`. -/
def HasLocalComplexCovarianceMixed {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ) : Prop :=
  ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ (1 : SL2C × SL2C) ∈ U ∧
      ∀ g ∈ U, sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ForwardTube m ∧
        ∀ α, W α (sl2cPairActConfig g z) = mixedSpinorProdAction ρ b g W α z

theorem hasLocalComplexCovariance_mixed_of_real_sl2c {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) (b : Fin (m + 1) → Bool)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = mixedSpinorProdAction ρ b (realSL2CEmbed A) W α z) :
    HasLocalComplexCovarianceMixed ρ b W := by
  have hslot (k : Fin (m + 1)) := isHolomorphicSpinorRep_slotSpinorRep hρ (b k)
  choose Fslot hFslot_diff hFslot_eq using hslot
  intro z hz
  have hcont0 : ContinuousAt (mActConfigChart z) 0 :=
    (mActConfigChart_diffOn le_rfl z).continuousOn.continuousAt (Metric.ball_mem_nhds 0 (by norm_num))
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hcont0.preimage_mem_nhds (by rw [mActConfigChart_zero]; exact (isOpen_forwardTube m).mem_nhds hz))
  let η : ℝ := min η₁ (1 / 4)
  have hη : 0 < η := lt_min hη₁ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hsubq : Metric.ball (0 : Fin 6 → ℂ) η ⊆ Metric.ball 0 (1 / 4 : ℝ) := Metric.ball_subset_ball hη4
  have hmem : ∀ v ∈ Metric.ball (0 : Fin 6 → ℂ) η, mActConfigChart z v ∈ Spacetime.WightmanTube.ForwardTube m :=
    fun v hv => hball₁ (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_left _ _))
  have hvec_cont : Continuous (fun A : SL2C => vecOfMat2 A.1) :=
    continuous_pi fun k => by fin_cases k <;> exact (continuous_apply_apply _ _).comp continuous_subtype_val
  let U : Set (SL2C × SL2C) :=
    { g | vecOfMat2 g.1.1 ∈ Metric.ball (vecOfMat2 1) η ∧ vecOfMat2 g.2.1 ∈ Metric.ball (vecOfMat2 1) η }
  refine ⟨U, (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_fst)).inter
    (Metric.isOpen_ball.preimage (hvec_cont.comp continuous_snd)),
    ⟨Metric.mem_ball_self hη, Metric.mem_ball_self hη⟩, fun g hg => ?_⟩
  have hv_mem := sl2cChartInv_norm_le g.1 g.2 hη (Metric.mem_ball.mp hg.1) (Metric.mem_ball.mp hg.2)
  have hv_q := hsubq hv_mem
  have hrec := sl2cChartInv_recover hv_q
  have hact_g : sl2cPairActConfig g z = mActConfigChart z (sl2cChartInv g.1 g.2) := by
    rw [mActConfigChart_eq hv_q, hrec.1, hrec.2]
  refine ⟨by rw [hact_g]; exact hmem _ hv_mem, fun α => ?_⟩
  let G : (Fin 6 → ℂ) → ℂ := fun v => W α (mActConfigChart z v) -
    ∑ β : Fin (m + 1) → Fin d, (∏ k : Fin (m + 1), Fslot k (sl2cChartAVec v) (sl2cChartBVec v) (α k) (β k)) * W β z
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 η) :=
    ((hholo α).comp (mActConfigChart_diffOn hη4 z) hmem).sub (DifferentiableOn.fun_sum fun β _ =>
      (diffOn_finset_prod' Finset.univ
        (fun k v => Fslot k (sl2cChartAVec v) (sl2cChartBVec v) (α k) (β k))
        (fun k _ => (hFslot_diff k (α k) (β k)).differentiableOn.comp
          ((sl2cChartAVec_diff.mono hsubq).prodMk (sl2cChartBVec_diff.mono hsubq))
          (Set.mapsTo_univ _ _))).mul_const _)
  have h0 := sub_eq_zero.mp (real_vanish_ball6_chart hη hG_diff (fun rv hrv_η => by
    have hrv := hsubq hrv_η; dsimp only [G]
    rw [mActConfigChart_eq hrv, ← vec_sl2cChartA hrv, ← vec_sl2cChartB hrv]
    simp_rw [← hFslot_eq, sl2cChart_real_eq hrv]
    exact sub_eq_zero.mpr (hreal (sl2cChartA hrv) α hz)) (sl2cChartInv g.1 g.2) hv_mem)
  rw [← hact_g, ← vec_sl2cChartA hv_q, ← vec_sl2cChartB hv_q, hrec.1, hrec.2] at h0
  simpa [mixedSpinorProdAction, slotHoloRep, ← hFslot_eq] using h0

/-! ### Section 2: Mixed-Word `n`-Point BHW Gluing & `wightmanExt` -/

open Classical in
/-- Canonical `SL(2, ℂ) × SL(2, ℂ)`-covariant extension of a mixed-word forward-tube spinor
function `W` to `ExtendedTube m`. -/
def bhwExtendMixedSpinor {d m : ℕ} (ρ : SpinorRep d) (b : Fin (m + 1) → Bool)
    (W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  if hz : z ∈ Spacetime.WightmanTube.ExtendedTube m then
    let g := Classical.choose ((mem_extendedTube_iff_sl2cPairAct z).mp hz)
    mixedSpinorProdAction ρ b g⁻¹ W α (sl2cPairActConfig g z)
  else
    W α z

private lemma continuous_sl2c_mul_inv' (g : SL2C × SL2C) :
    Continuous (fun g' : SL2C × SL2C => g' * g⁻¹) :=
  (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _).prodMk
    (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).mul continuous_const) _)

/-- **Unconditional Mixed-Word `n`-Point Bargmann–Hall–Wightman Theorem:**
For every `m : ℕ`, every holomorphic spinor representation `ρ : SpinorRep d`, every mixed
field/adjoint word `b : Fin (m + 1) → Bool`, and every forward-tube holomorphic function `W`
covariant under real `SL(2, ℂ)` via `mixedSpinorProdAction ρ b`, `bhwExtendMixedSpinor ρ b W` is
the unique globally holomorphic, `SL(2, ℂ) × SL(2, ℂ)`-covariant (in particular `PT = -I₄`-covariant)
extension to `ExtendedTube m`. -/
theorem bargmann_hall_wightman_npt_mixed {d m : ℕ} {ρ : SpinorRep d}
    (hρ : IsHolomorphicSpinorRep ρ) (b : Fin (m + 1) → Bool)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = mixedSpinorProdAction ρ b (realSL2CEmbed A) W α z) :
    let W_ext := bhwExtendMixedSpinor ρ b W
    (∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = mixedSpinorProdAction ρ b g⁻¹ W α (sl2cPairActConfig g z)) ∧
    (∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = mixedSpinorProdAction ρ b g W_ext α z) ∧
    (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (-z) = mixedSpinorProdAction ρ b (-1, 1) W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W' α z = W α z) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) ∧
    (∀ W' : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ,
      (∀ α, DifferentiableOn ℂ (W' α) (Spacetime.WightmanTube.ExtendedTube m)) →
      (∀ α, ∀ ξ : Fin m → Momentum, IsJostPoint m ξ → W' α (ofRealConfig ξ) = W_ext α (ofRealConfig ξ)) →
      ∀ α, ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, W' α z = W_ext α z) := by
  have hloc := hasLocalComplexCovariance_mixed_of_real_sl2c hρ b hholo hreal
  intro W_ext
  have hsingle : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m,
      ∀ g₀ ∈ sl2cForwardFiber m z, ∀ g₁ ∈ sl2cForwardFiber m z,
      (fun α => mixedSpinorProdAction ρ b g₀⁻¹ W α (sl2cPairActConfig g₀ z)) =
      (fun α => mixedSpinorProdAction ρ b g₁⁻¹ W α (sl2cPairActConfig g₁ z)) := by
    intro z hz g₀ hg₀ g₁ hg₁
    let Φ : (SL2C × SL2C) → (Fin (m + 1) → Fin d) → ℂ :=
      fun g α => mixedSpinorProdAction ρ b g⁻¹ W α (sl2cPairActConfig g z)
    have hloc_const : ∀ g ∈ sl2cForwardFiber m z, ∃ V : Set (SL2C × SL2C),
        IsOpen V ∧ g ∈ V ∧ ∀ g' ∈ V, Φ g' = Φ g := by
      intro g hg
      obtain ⟨U, hU_open, h1_U, hU⟩ := hloc (sl2cPairActConfig g z) hg
      refine ⟨(fun g' => g' * g⁻¹) ⁻¹' U, hU_open.preimage (continuous_sl2c_mul_inv' g),
        by simpa using h1_U, fun g' hg' => funext fun α => ?_⟩
      set h := g' * g⁻¹
      have hg'_eq : g' = h * g := by simp [h, mul_assoc]
      have hact : sl2cPairActConfig g' z = sl2cPairActConfig h (sl2cPairActConfig g z) := by
        rw [hg'_eq, sl2cPairActConfig_mul]
      have hcov : ∀ β, W β (sl2cPairActConfig g' z) =
          mixedSpinorProdAction ρ b h W β (sl2cPairActConfig g z) := fun β => by
        rw [hact]; exact (hU h hg').2 β
      change mixedSpinorProdAction ρ b g'⁻¹ W α (sl2cPairActConfig g' z) =
        mixedSpinorProdAction ρ b g⁻¹ W α (sl2cPairActConfig g z)
      have hsub := mixedSpinorProdAction_congr ρ b g'⁻¹ hcov α
      rw [hsub, mixedSpinorProdAction_mul, hg'_eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    obtain ⟨γ, hγ_mem⟩ := (isPathConnected_sl2cForwardFiber_n hz).joinedIn g₀ hg₀ g₁ hg₁
    let A : Set unitInterval := { t | Φ (γ t) = Φ g₀ }
    let B : Set unitInterval := { t | Φ (γ t) ≠ Φ g₀ }
    have hA_open : IsOpen A := isOpen_iff_mem_nhds.mpr fun t ht => by
      obtain ⟨V, hV_open, hγt_V, hV_eq⟩ := hloc_const (γ t) (hγ_mem t)
      exact Filter.mem_of_superset ((hV_open.preimage γ.continuous).mem_nhds hγt_V)
        fun s hs => (hV_eq (γ s) hs).trans ht
    have hB_open : IsOpen B := isOpen_iff_mem_nhds.mpr fun t ht => by
      obtain ⟨V, hV_open, hγt_V, hV_eq⟩ := hloc_const (γ t) (hγ_mem t)
      exact Filter.mem_of_superset ((hV_open.preimage γ.continuous).mem_nhds hγt_V)
        fun s hs hEq => ht ((hV_eq (γ s) hs).symm.trans hEq)
    have hB_empty : ¬ (Set.univ ∩ B).Nonempty := fun hne => by
      obtain ⟨_, _, h1, h2⟩ := isPreconnected_univ A B hA_open hB_open
        (fun t _ => by by_cases h : Φ (γ t) = Φ g₀; exact Or.inl h; exact Or.inr h)
        ⟨0, trivial, by simp [A]⟩ hne
      exact h2 h1
    have h1_A : (1 : unitInterval) ∈ A := by
      by_contra hnot; exact hB_empty ⟨1, trivial, hnot⟩
    simpa [A, Φ] using h1_A.symm
  have hformula : ∀ z ∈ Spacetime.WightmanTube.ExtendedTube m, ∀ g ∈ sl2cForwardFiber m z, ∀ α,
      W_ext α z = mixedSpinorProdAction ρ b g⁻¹ W α (sl2cPairActConfig g z) := by
    intro z hz g hg α
    simp only [W_ext, bhwExtendMixedSpinor, dif_pos hz]
    exact congr_fun (hsingle z hz _ (Classical.choose_spec ((mem_extendedTube_iff_sl2cPairAct z).mp hz)) g hg) α
  have hExt_holo : ∀ α, DifferentiableOn ℂ (W_ext α) (Spacetime.WightmanTube.ExtendedTube m) := by
    intro α z₀ hz₀
    obtain ⟨g₀, hg₀⟩ := (mem_extendedTube_iff_sl2cPairAct z₀).mp hz₀
    let V : Set (Fin m → (Fin 4 → ℂ)) := (sl2cPairActConfig g₀) ⁻¹' Spacetime.WightmanTube.ForwardTube m
    have hV_open : IsOpen V := (isOpen_forwardTube m).preimage (differentiable_sl2cPairActConfig g₀).continuous
    have hV_nhds : V ∈ 𝓝 z₀ := hV_open.mem_nhds hg₀
    have hloc_diff : DifferentiableOn ℂ (fun z => mixedSpinorProdAction ρ b g₀⁻¹ W α (sl2cPairActConfig g₀ z)) V := by
      simp only [mixedSpinorProdAction]
      exact DifferentiableOn.fun_sum fun β _ =>
        ((hholo β).comp (differentiable_sl2cPairActConfig g₀).differentiableOn fun _ hz => hz).const_mul _
    have hAt : DifferentiableAt ℂ (fun z => mixedSpinorProdAction ρ b g₀⁻¹ W α (sl2cPairActConfig g₀ z)) z₀ :=
      hloc_diff.differentiableAt hV_nhds
    refine (hAt.congr_of_eventuallyEq (Filter.eventually_of_mem hV_nhds fun z hz => ?_)).differentiableWithinAt
    exact hformula z ((mem_extendedTube_iff_sl2cPairAct z).mpr ⟨g₀, hz⟩) g₀ hz α
  have hExt_FT : ∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m, W_ext α z = W α z := by
    intro α z hz
    have h1_fib : (1 : SL2C × SL2C) ∈ sl2cForwardFiber m z := by
      simpa [sl2cForwardFiber, sl2cPairActConfig_one] using hz
    rw [hformula z (Spacetime.WightmanTube.forwardTube_subset_extendedTube m hz) 1 h1_fib α,
      inv_one, sl2cPairActConfig_one, mixedSpinorProdAction_one]
  have hExt_cov : ∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)),
      z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, W_ext α (sl2cPairActConfig g z) = mixedSpinorProdAction ρ b g W_ext α z := by
    intro g z hz α
    have hgz : sl2cPairActConfig g z ∈ Spacetime.WightmanTube.ExtendedTube m :=
      extendedTube_sl2cPairAct_invariant g hz
    obtain ⟨h, hh⟩ := (mem_extendedTube_iff_sl2cPairAct (sl2cPairActConfig g z)).mp hgz
    have hhg : h * g ∈ sl2cForwardFiber m z := by
      simpa [sl2cForwardFiber, sl2cPairActConfig_mul] using hh
    rw [hformula _ hgz h hh α]
    have hrhs := mixedSpinorProdAction_congr ρ b g (fun β => hformula z hz (h * g) hhg β) α
    rw [hrhs, mixedSpinorProdAction_mul, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
      sl2cPairActConfig_mul]
  refine ⟨hformula, hExt_holo, hExt_FT, hExt_cov, fun z hz α => ?_,
    fun W' hW' hW'_ft α z hz => extendedTube_eqOn_of_forwardTube (hW' α) (hExt_holo α)
      (fun w hw => (hW'_ft α w hw).trans (hExt_FT α w hw).symm) z hz,
    fun W' hW' hW'_jost α z hz => extendedTube_eqOn_of_jost (hW' α) (hExt_holo α) (hW'_jost α) z hz⟩
  rw [← sl2cPairActConfig_neg_one_one z]; exact hExt_cov (-1, 1) z hz α

/-- **Unconditional Extended-Tube Holomorphic Wightman Function for Mixed Field/Adjoint Words:**
Directly from `F : StandardWightmanField4D ρ H`, the unique globally holomorphic
`SL(2, ℂ) × SL(2, ℂ)`-covariant continuation of `tubeLaplace m (wightmanDiffDist F b α)` on
`ExtendedTube m`. -/
def wightmanExt {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {m : ℕ} (b : Fin (m + 1) → Bool)
    (α : Fin (m + 1) → Fin d) (z : Fin m → (Fin 4 → ℂ)) : ℂ :=
  bhwExtendMixedSpinor ρ b (fun γ => tubeLaplace m (wightmanDiffDist F b γ)) α z

/-- Full BHW analytic continuation package for `wightmanExt F b` directly from
`StandardWightmanField4D ρ H` + `IsHolomorphicSpinorRep ρ`. -/
theorem wightmanExt_bhw_package {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    {m : ℕ} (b : Fin (m + 1) → Bool) :
    (∀ α, DifferentiableOn ℂ (wightmanExt F b α) (Spacetime.WightmanTube.ExtendedTube m)) ∧
    (∀ α, ∀ z ∈ Spacetime.WightmanTube.ForwardTube m,
      wightmanExt F b α z = tubeLaplace m (wightmanDiffDist F b α) z) ∧
    (∀ (g : SL2C × SL2C) (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, wightmanExt F b α (sl2cPairActConfig g z) =
        mixedSpinorProdAction ρ b g (wightmanExt F b) α z) ∧
    (∀ (z : Fin m → (Fin 4 → ℂ)), z ∈ Spacetime.WightmanTube.ExtendedTube m →
      ∀ α, wightmanExt F b α (-z) =
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b k) (-1, 1) (α k) (β k)) *
            wightmanExt F b β z) := by
  have hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      tubeLaplace m (wightmanDiffDist F b α) (sl2cPairActConfig (realSL2CEmbed A) z) =
        mixedSpinorProdAction ρ b (realSL2CEmbed A) (fun γ => tubeLaplace m (wightmanDiffDist F b γ)) α z := by
    intro A α z hz
    rw [tubeLaplace_wightmanDiffDist_sl2c_covariant F b A α hz]
    unfold mixedSpinorProdAction
    refine Finset.sum_congr rfl fun β _ => ?_
    congr 1; exact Finset.prod_congr rfl fun k _ => (slotHoloRep_real_eq_spinorOrConjEntry ρ (b k) A (α k) (β k)).symm
  obtain ⟨_, hdh, hft, hcov, hpt, _, _⟩ :=
    bargmann_hall_wightman_npt_mixed hρ b (fun γ => differentiableOn_tubeLaplace m _) hreal
  exact ⟨hdh, hft, hcov, hpt⟩

end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
