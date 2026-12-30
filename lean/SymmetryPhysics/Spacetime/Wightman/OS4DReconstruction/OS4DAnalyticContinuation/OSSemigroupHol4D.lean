/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.Gevrey4D
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975HilbertSemigroup
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975TranslationFact
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SemigroupAnalyticCont
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# 4D OS Holomorphic Semigroup and Algebraic Time Derivatives

Instantiates `SelfAdjointContractionSemigroup (OSHilbert1975 E)` on `osTimeT1975 E` for every
`E : OS1975SchwingerSystem4D`, providing:

1. **Holomorphic Contraction Semigroup (`osHolT E z`, `osTimeU E t`):**
   holomorphic on `{z : ℂ | 0 < z.re}`, contractive (`‖osHolT E z‖ ≤ 1`), multiplicative,
   adjoint-covariant `(osHolT E z)† = osHolT E (star z)`, vacuum-fixing, commuting with
   `osSpaceU1975 E a`, and agreeing with `osTimeT1975 E t` on `(0, ∞)`.
2. **Sharp 1D Cauchy Derivative Bound (`norm_iteratedDeriv_osHolT_inner_le`):**
   `‖iteratedDeriv a (fun w => ⟪u, osHolT E w v⟫_ℂ) z‖ ≤ (a! / (z.re)^a) * ‖u‖ * ‖v‖`.
3. **Algebraic Time-Derivatives on `OrderedBorchersAlg` (`posTimeDeriv`, `osAlgDeriv`, `osAlgDerivIter`):**
   preserving strict time ordering and commuting with `osTimeAlgAct1975` and `osSpaceAlgAct1975`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
  SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

section SemigroupInst

variable (E : OS1975SchwingerSystem4D)

private lemma osTimeT_strongContinuous (ψ : OSHilbert1975 E) :
    Continuous (fun t : {s : ℝ // 0 ≤ s} => osTimeT1975 E t.1 t.2 ψ) := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, ht₀⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, h0⟩ := Metric.tendsto_nhds_nhds.mp (osTimeT1975_tendsto_zero E ψ) ε hε
  have hstep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (hba : b - a < δ) :
      ‖osTimeT1975 E b hb ψ - osTimeT1975 E a ha ψ‖ < ε := by
    have hd : 0 ≤ b - a := sub_nonneg.mpr hab
    rw [osTimeT1975_congr E hb (add_nonneg ha hd) (by ring), osTimeT1975_add E ha hd, ← map_sub]
    have hbd := ((osTimeT1975 E a ha).le_opNorm (osTimeT1975 E (b - a) hd ψ - ψ)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (osTimeT1975_norm_le E ha))
    exact hbd.trans_lt (by
      simpa [dist_eq_norm] using h0 (x := ⟨b - a, hd⟩) (by
        simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg hd] using hba))
  refine ⟨δ, hδ, fun ⟨t, ht⟩ hdist => ?_⟩
  have habs : |t - t₀| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  rw [dist_eq_norm]
  rcases le_total t₀ t with hle | hle
  · exact hstep ht₀ ht hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at habs)
  · rw [norm_sub_rev]
    exact hstep ht ht₀ hle (by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at habs)

/-- The 4D OS time-translation semigroup packaged as a `SelfAdjointContractionSemigroup`. -/
def osSemigroup : SelfAdjointContractionSemigroup (OSHilbert1975 E) where
  op := osTimeT1975 E
  op_zero := ContinuousLinearMap.ext (osTimeT1975_zero E)
  op_add hs ht := ContinuousLinearMap.ext (osTimeT1975_add E hs ht)
  op_selfAdjoint ht := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    ext ψ
    apply ext_inner_left ℂ; intro φ
    rw [ContinuousLinearMap.adjoint_inner_right, osTimeT1975_selfAdj E ht]
  op_norm_le ht := osTimeT1975_norm_le E ht
  op_strongContinuous := osTimeT_strongContinuous E

/-- Holomorphic contraction semigroup `osHolT E z = e^{-z H}` on `{z : ℂ | 0 < z.re}`. -/
def osHolT (z : ℂ) : OSHilbert1975 E →L[ℂ] OSHilbert1975 E := (osSemigroup E).holOp z

/-- Strongly continuous real-time unitary group `osTimeU E t = e^{-i t H}` on `OSHilbert1975 E`. -/
def osTimeU (t : ℝ) : OSHilbert1975 E ≃ₗᵢ[ℂ] OSHilbert1975 E := (osSemigroup E).unitaryOp t

lemma osHolT_ofReal {t : ℝ} (ht : 0 < t) : osHolT E (t : ℂ) = osTimeT1975 E t ht.le :=
  (osSemigroup E).holOp_ofReal ht

lemma osHolT_norm_le {z : ℂ} (hz : 0 < z.re) : ‖osHolT E z‖ ≤ 1 :=
  (osSemigroup E).holOp_norm_le hz

lemma osHolT_add {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    osHolT E (z₁ + z₂) = (osHolT E z₁).comp (osHolT E z₂) :=
  (osSemigroup E).holOp_add hz₁ hz₂

lemma osHolT_adjoint {z : ℂ} (hz : 0 < z.re) : (osHolT E z).adjoint = osHolT E (star z) :=
  (osSemigroup E).holOp_adjoint hz

lemma osHolT_differentiableOn : DifferentiableOn ℂ (osHolT E) {z : ℂ | 0 < z.re} :=
  (osSemigroup E).holOp_differentiableOn

lemma osHolT_vac {z : ℂ} (hz : 0 < z.re) : osHolT E z (osVac1975 E) = osVac1975 E :=
  (osSemigroup E).holOp_fixed (fun _ ht => osTimeT1975_vac E ht) hz

lemma osHolT_comm_spaceU {z : ℂ} (hz : 0 < z.re) (a : Fin 3 → ℝ) (ψ : OSHilbert1975 E) :
    osHolT E z (osSpaceU1975 E a ψ) = osSpaceU1975 E a (osHolT E z ψ) :=
  (osSemigroup E).holOp_comm (B := (osSpaceU1975 E a).toContinuousLinearMap)
    (fun _ ht v => osTimeT1975_comm_spaceU E ht a v) hz ψ

/-- **Sharp 1D Cauchy Derivative Bound for `osHolT E`:**
for every `a : ℕ`, `u v : OSHilbert1975 E`, and `z : ℂ` with `0 < z.re`,
`‖iteratedDeriv a (fun w => ⟪u, osHolT E w v⟫_ℂ) z‖ ≤ (a! / (z.re)^a) * ‖u‖ * ‖v‖`. -/
theorem norm_iteratedDeriv_osHolT_inner_le (a : ℕ) (u v : OSHilbert1975 E) {z : ℂ} (hz : 0 < z.re) :
    ‖iteratedDeriv a (fun w : ℂ => ⟪u, osHolT E w v⟫_ℂ) z‖ ≤
      ((a.factorial : ℝ) / z.re ^ a) * ‖u‖ * ‖v‖ := by
  let F : ℂ → ℂ := fun w => ⟪u, osHolT E w v⟫_ℂ
  have hF_diff : DifferentiableOn ℂ F {w : ℂ | 0 < w.re} := by
    have hclm : DifferentiableOn ℂ (fun w : ℂ => osHolT E w v) {w : ℂ | 0 < w.re} :=
      (osHolT_differentiableOn E).clm_apply (differentiableOn_const v)
    exact (InnerProductSpace.toDual ℂ (OSHilbert1975 E) u).differentiable.comp_differentiableOn hclm
  have hbd_r : ∀ r : ℝ, 0 < r → r < z.re →
      ‖iteratedDeriv a F z‖ ≤ ((a.factorial : ℝ) / r ^ a) * ‖u‖ * ‖v‖ := by
    intro r hr hrz
    have hsub : Metric.closedBall z r ⊆ {w : ℂ | 0 < w.re} := fun w hw => by
      have hdist : ‖w - z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hre := (Complex.abs_re_le_norm (w - z)).trans hdist
      rw [Complex.sub_re] at hre
      have h1 : -r ≤ w.re - z.re := (abs_le.mp hre).1
      change 0 < w.re; linarith
    have hdc : DiffContOnCl ℂ F (Metric.ball z r) :=
      ⟨hF_diff.mono (Metric.ball_subset_closedBall.trans hsub),
        hF_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hsub)⟩
    have hsphere : ∀ w ∈ Metric.sphere z r, ‖F w‖ ≤ ‖u‖ * ‖v‖ := fun w hw => by
      have hw_pos : 0 < w.re := hsub (Metric.sphere_subset_closedBall hw)
      calc ‖⟪u, osHolT E w v⟫_ℂ‖ ≤ ‖u‖ * ‖osHolT E w v‖ := norm_inner_le_norm u _
        _ ≤ ‖u‖ * (‖osHolT E w‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((osHolT E w).le_opNorm v) (norm_nonneg u)
        _ ≤ ‖u‖ * (1 * ‖v‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (osHolT_norm_le E hw_pos) (norm_nonneg v)) (norm_nonneg u)
        _ = ‖u‖ * ‖v‖ := by ring
    have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a hr hdc hsphere
    calc ‖iteratedDeriv a F z‖ ≤ (a.factorial : ℝ) * (‖u‖ * ‖v‖) / r ^ a := hc
      _ = ((a.factorial : ℝ) / r ^ a) * ‖u‖ * ‖v‖ := by ring
  let seq : ℕ → ℝ := fun k => z.re * ((k : ℝ) + 1) / ((k : ℝ) + 2)
  have hseq_pos (k : ℕ) : 0 < seq k := by dsimp [seq]; positivity
  have hseq_lt (k : ℕ) : seq k < z.re := by
    dsimp [seq]; rw [div_lt_iff₀ (by positivity)]
    have : (k : ℝ) + 1 < (k : ℝ) + 2 := by linarith
    nlinarith
  have hseq_tend : Tendsto seq atTop (𝓝 z.re) := by
    have h1 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
      have hrew : (fun k : ℕ => ((k : ℝ) + 1) / ((k : ℝ) + 2)) = fun k : ℕ => 1 - 1 / ((k : ℝ) + 2) :=
        funext fun k => by
          have hk : (k : ℝ) + 2 ≠ 0 := by positivity
          field_simp [hk]; ring
      rw [hrew]
      have ht : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        exact hcomp.congr fun k => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa using tendsto_const_nhds.sub ht
    simpa [seq, mul_div_assoc] using h1.const_mul z.re
  have hrhs_tend : Tendsto (fun k : ℕ => ((a.factorial : ℝ) / (seq k) ^ a) * ‖u‖ * ‖v‖) atTop
      (𝓝 (((a.factorial : ℝ) / z.re ^ a) * ‖u‖ * ‖v‖)) :=
    ((tendsto_const_nhds.div (hseq_tend.pow a) (pow_ne_zero a hz.ne')).mul_const ‖u‖).mul_const ‖v‖
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun k => hbd_r (seq k) (hseq_pos k) (hseq_lt k))

end SemigroupInst

/-! ### Algebraic Time-Derivative on `OSBorchersAlg` -/

/-- Negative Euclidean time-derivative `-∂₀ f` on `PosTestFn4D` (generator of `posShiftTime`). -/
def posTimeDeriv (f : PosTestFn4D) : PosTestFn4D :=
  ⟨-(timeDeriv1TestFn f.1), fun x hx => by
    change -(timeDeriv1TestFn f.1 x) = 0
    rw [timeDeriv1TestFn_eq_zero_of_nonpos f.2 x hx, neg_zero]⟩

lemma posTimeDeriv_posShiftTime (t : ℝ) (ht : 0 ≤ t) (f : PosTestFn4D) :
    posTimeDeriv (posShiftTime t ht f) = posShiftTime t ht (posTimeDeriv f) :=
  Subtype.ext (by
    change -(timeDeriv1TestFn (euclidTransTestFn (euclidTimeVec t) f.1)) =
      euclidTransTestFn (euclidTimeVec t) (-(timeDeriv1TestFn f.1))
    rw [timeDeriv1TestFn_euclidTrans]; ext x; simp [euclidTransTestFn_apply])

lemma posTimeDeriv_posShiftSpace (a : Fin 3 → ℝ) (f : PosTestFn4D) :
    posTimeDeriv (posShiftSpace a f) = posShiftSpace a (posTimeDeriv f) :=
  Subtype.ext (by
    change -(timeDeriv1TestFn (euclidTransTestFn (euclidSpaceVec a) f.1)) =
      euclidTransTestFn (euclidSpaceVec a) (-(timeDeriv1TestFn f.1))
    rw [timeDeriv1TestFn_euclidTrans]; ext x; simp [euclidTransTestFn_apply])

/-- Applying `posTimeDeriv` in one slot of a strictly time-ordered word preserves strict time ordering. -/
lemma isOrderedPosWord_set_posTimeDeriv (w : OrderedOSWord) (i : Fin w.1.length) :
    IsOrderedPosWord (w.1.set i.1 (posTimeDeriv w.1[i.1])) := by
  let n : ℕ := w.1.length
  let F : SchwartzConfig n := prodSchwartz (fun k : Fin n => (w.1[k.1]).1)
  let G : SchwartzConfig n := prodSchwartz (fun k : Fin n =>
    ((w.1.set i.1 (posTimeDeriv w.1[i.1]))[k.1]'(by simp [n])).1)
  have hG_zero_on_open : ∀ (U : Set (Fin n → Momentum)), IsOpen U → (∀ y ∈ U, F y = 0) →
      ∀ y ∈ U, G y = 0 := fun U hU hFU y hy => by
    let dir : Fin n → Momentum := Function.update 0 i (euclidTimeVec 1)
    let c : ℂ := ∏ k ∈ Finset.univ.erase i, (w.1[k.1]).1 (y k)
    have hcurve (s : ℝ) : F (y + s • dir) = (w.1[i.1]).1 (y i + s • euclidTimeVec 1) * c := by
      change (∏ k : Fin n, (w.1[k.1]).1 ((y + s • dir) k)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hi : (y + s • dir) i = y i + s • euclidTimeVec 1 := by simp [dir]
      have hrest : ∏ k ∈ Finset.univ.erase i, (w.1[k.1]).1 ((y + s • dir) k) = c :=
        Finset.prod_congr rfl fun k hk => by simp [dir, (Finset.mem_erase.mp hk).1]
      rw [hi, hrest]
    have hd1 : HasDerivAt (fun s : ℝ => F (y + s • dir)) (timeDeriv1TestFn (w.1[i.1]).1 (y i) * c) 0 := by
      simp_rw [hcurve]
      have hf : HasFDerivAt (⇑(w.1[i.1]).1) (fderiv ℝ (⇑(w.1[i.1]).1) (y i)) (y i + (0 : ℝ) • euclidTimeVec 1) := by
        simpa using (((w.1[i.1]).1.smooth ⊤).differentiable (by simp) (y i)).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => y i + s • euclidTimeVec 1) (euclidTimeVec 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (euclidTimeVec 1)).const_add (y i)
      simpa [Function.comp_def, timeDeriv1TestFn_apply] using (hf.comp_hasDerivAt 0 hl).mul_const c
    have hev0 : (fun s : ℝ => F (y + s • dir)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem ((hU.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
        (by simpa using hy)) fun s hs => hFU _ hs
    have hval0 : timeDeriv1TestFn (w.1[i.1]).1 (y i) * c = 0 :=
      hd1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev0)
    have hGy : G y = -(timeDeriv1TestFn (w.1[i.1]).1 (y i) * c) := by
      change (∏ k : Fin n, ((w.1.set i.1 (posTimeDeriv w.1[i.1]))[k.1]'(by simp [n])).1 (y k)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          ((w.1.set i.1 (posTimeDeriv w.1[i.1]))[k.1]'(by simp)).1 (y k) = c :=
        Finset.prod_congr rfl fun k hk => by
          have hne : i.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h.symm)
          simp [List.getElem_set_of_ne hne]
      rw [hrest, List.getElem_set_self]
      change -(timeDeriv1TestFn (w.1[i.1]).1 (y i)) * c = _; ring
    rw [hGy, hval0, neg_zero]
  have hlim_zero (x' : Fin n → Momentum) (b : Fin n) (U : Set (Fin n → Momentum)) (hU : IsOpen U)
      (hFU : ∀ y ∈ U, F y = 0)
      (hmem : ∀ m : ℕ, Function.update x' b (x' b - euclidTimeVec (1 / ((m : ℝ) + 1))) ∈ U) : G x' = 0 := by
    have htend : Tendsto (fun m : ℕ => Function.update x' b (x' b - euclidTimeVec (1 / ((m : ℝ) + 1))))
        atTop (𝓝 x') := by
      rw [tendsto_pi_nhds]; intro r
      by_cases hrb : r = b
      · subst hrb; simp only [Function.update_self]
        have hv : Tendsto (fun m : ℕ => euclidTimeVec (1 / ((m : ℝ) + 1))) atTop (𝓝 (0 : Momentum)) := by
          rw [tendsto_pi_nhds]; intro μ; fin_cases μ
          · exact tendsto_one_div_add_atTop_nhds_zero_nat
          all_goals exact tendsto_const_nhds
        simpa using tendsto_const_nhds.sub hv
      · simp only [Function.update_of_ne hrb]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ((G.continuous.tendsto x').comp htend)
      (tendsto_const_nhds.congr fun m => (hG_zero_on_open U hU hFU _ (hmem m)).symm)
  intro x hx
  have hG_eq : prodSchwartz (fun k : Fin (w.1.set i.1 (posTimeDeriv w.1[i.1])).length =>
      ((w.1.set i.1 (posTimeDeriv w.1[i.1]))[k.1]).1) x =
      G (fun k : Fin n => x (k.cast List.length_set.symm)) := by
    change (∏ k : Fin (w.1.set i.1 (posTimeDeriv w.1[i.1])).length, _) = ∏ k : Fin n, _
    exact Fintype.prod_equiv (finCongr List.length_set) _ _ fun k => by simp [finCongr_apply]
  rw [hG_eq]
  let x' : Fin n → Momentum := fun k => x (k.cast List.length_set.symm)
  have hx' : ¬ IsStrictlyOrderedPos x' := fun h => hx ⟨fun k => h.1 (k.cast List.length_set),
    fun a b hab => h.2 (a.cast List.length_set) (b.cast List.length_set) hab⟩
  have hnot : (∃ a : Fin n, x' a 0 ≤ 0) ∨ (∃ a b : Fin n, a < b ∧ x' b 0 ≤ x' a 0) := by
    by_contra h; push Not at h; exact hx' ⟨fun a => h.1 a, fun a b hab => h.2 a b hab⟩
  rcases hnot with ⟨a, ha⟩ | ⟨a, b, hab, hba⟩
  · exact hlim_zero x' a {y | y a 0 < 0}
      (isOpen_lt ((continuous_apply 0).comp (continuous_apply a)) continuous_const)
      (fun y hy => w.2 y fun h => not_lt_of_gt hy (h.1 a))
      fun m => by
        have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        show Function.update x' a (x' a - euclidTimeVec (1 / ((m : ℝ) + 1))) a 0 < 0
        simp only [Function.update_self, Pi.sub_apply, euclidTimeVec, Matrix.cons_val_zero]; linarith
  · exact hlim_zero x' b {y | y b 0 < y a 0}
      (isOpen_lt ((continuous_apply 0).comp (continuous_apply b)) ((continuous_apply 0).comp (continuous_apply a)))
      (fun y hy => w.2 y fun h => not_lt_of_gt hy (h.2 a b hab))
      fun m => by
        have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        show Function.update x' b (x' b - euclidTimeVec (1 / ((m : ℝ) + 1))) b 0 <
          Function.update x' b (x' b - euclidTimeVec (1 / ((m : ℝ) + 1))) a 0
        simp only [Function.update_self, Function.update_of_ne hab.ne, Pi.sub_apply,
          euclidTimeVec, Matrix.cons_val_zero]; linarith

/-- Slot-`i` time-differentiated strictly ordered positive-time word. -/
def orderedWordSetDeriv (w : OrderedOSWord) (i : Fin w.1.length) : OrderedOSWord :=
  ⟨w.1.set i.1 (posTimeDeriv w.1[i.1]), isOrderedPosWord_set_posTimeDeriv w i⟩

/-- Leibniz time-derivative of a single strictly ordered positive-time word `w`. -/
def osWordDeriv (w : OrderedOSWord) : OrderedBorchersAlg :=
  ∑ i : Fin w.1.length, Finsupp.single (orderedWordSetDeriv w i) 1

/-- Linear time-derivative operator on `OrderedBorchersAlg`. -/
def osAlgDeriv : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lift OrderedBorchersAlg ℂ OrderedOSWord osWordDeriv

/-- Iterated `a`-th algebraic time-derivative on `OrderedBorchersAlg`. -/
def osAlgDerivIter : ℕ → OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg
  | 0 => LinearMap.id
  | a + 1 => osAlgDeriv.comp (osAlgDerivIter a)

lemma osAlgDeriv_single (w : OrderedOSWord) (c : ℂ) :
    osAlgDeriv (Finsupp.single w c) = c • osWordDeriv w := by
  simp [osAlgDeriv]

lemma osAlgDerivIter_succ_right (a : ℕ) (P : OrderedBorchersAlg) :
    osAlgDerivIter (a + 1) P = osAlgDerivIter a (osAlgDeriv P) := by
  induction a generalizing P with
  | zero => rfl
  | succ a ih =>
    change osAlgDeriv (osAlgDerivIter (a + 1) P) = osAlgDeriv (osAlgDerivIter a (osAlgDeriv P))
    rw [ih]

lemma osAlgDeriv_timeAct (t : ℝ) (ht : 0 ≤ t) (P : OrderedBorchersAlg) :
    osAlgDeriv (osTimeAlgAct1975 t ht P) = osTimeAlgAct1975 t ht (osAlgDeriv P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | single w c =>
    rw [osTimeAlgAct1975_single, osAlgDeriv_single, osAlgDeriv_single, map_smul]
    congr 1; unfold osWordDeriv; rw [map_sum]
    have hlen : (orderedShiftTime t ht w).1.length = w.1.length := List.length_map _
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    rw [osTimeAlgAct1975_single]; congr 1
    apply Subtype.ext
    change (w.1.map (posShiftTime t ht)).set i.1 (posTimeDeriv ((w.1.map (posShiftTime t ht))[i.1])) =
      (w.1.set i.1 (posTimeDeriv (w.1[i.1]'(hlen ▸ i.isLt)))).map (posShiftTime t ht)
    rw [List.map_set, List.getElem_map, posTimeDeriv_posShiftTime]

lemma osAlgDerivIter_timeAct (a : ℕ) (t : ℝ) (ht : 0 ≤ t) (P : OrderedBorchersAlg) :
    osAlgDerivIter a (osTimeAlgAct1975 t ht P) = osTimeAlgAct1975 t ht (osAlgDerivIter a P) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [osAlgDerivIter, LinearMap.comp_apply, ih, osAlgDeriv_timeAct]

lemma osAlgDeriv_spaceAct (y : Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    osAlgDeriv (osSpaceAlgAct1975 y P) = osSpaceAlgAct1975 y (osAlgDeriv P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add x z ihx ihz => simp only [map_add, ihx, ihz]
  | single w c =>
    rw [osSpaceAlgAct1975_single, osAlgDeriv_single, osAlgDeriv_single, map_smul]
    congr 1; unfold osWordDeriv; rw [map_sum]
    have hlen : (orderedShiftSpace y w).1.length = w.1.length := List.length_map _
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun i => ?_
    rw [osSpaceAlgAct1975_single]; congr 1
    apply Subtype.ext
    change (w.1.map (posShiftSpace y)).set i.1 (posTimeDeriv ((w.1.map (posShiftSpace y))[i.1])) =
      (w.1.set i.1 (posTimeDeriv (w.1[i.1]'(hlen ▸ i.isLt)))).map (posShiftSpace y)
    rw [List.map_set, List.getElem_map, posTimeDeriv_posShiftSpace]

lemma osAlgDerivIter_spaceAct (a : ℕ) (y : Fin 3 → ℝ) (P : OrderedBorchersAlg) :
    osAlgDerivIter a (osSpaceAlgAct1975 y P) = osSpaceAlgAct1975 y (osAlgDerivIter a P) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [osAlgDerivIter, LinearMap.comp_apply, ih, osAlgDeriv_spaceAct]

private lemma fderiv_iteratedFDeriv_comm_e0 (φ : TestFn4D) (l : ℕ) :
    ∀ y : Momentum, fderiv ℝ (iteratedFDeriv ℝ l (⇑φ)) y (euclidTimeVec 1) =
      iteratedFDeriv ℝ l (⇑(timeDeriv1TestFn φ)) y := by
  induction l with
  | zero =>
    intro y; ext v
    have hφ0 : (fun z => iteratedFDeriv ℝ 0 (⇑φ) z v) = ⇑φ := funext fun z => by simp
    have hev : HasFDerivAt (fun z => iteratedFDeriv ℝ 0 (⇑φ) z v)
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Momentum) ℂ v).comp
          (fderiv ℝ (iteratedFDeriv ℝ 0 (⇑φ)) y)) y :=
      (ContinuousMultilinearMap.apply ℝ _ ℂ v).hasFDerivAt.comp y
        (((φ.smooth ⊤).differentiable_iteratedFDeriv (by simp) y).hasFDerivAt)
    rw [hφ0] at hev
    have h1 := congr_arg (fun L => L (euclidTimeVec 1)) hev.fderiv
    change fderiv ℝ (⇑φ) y (euclidTimeVec 1) = (fderiv ℝ (iteratedFDeriv ℝ 0 (⇑φ)) y (euclidTimeVec 1)) v at h1
    rw [← h1, iteratedFDeriv_zero_apply, timeDeriv1TestFn_apply]
  | succ l ih =>
    intro y; ext v
    have hstep (g : Momentum → ℂ) (z : Momentum) (w : Fin (l + 1) → Momentum) :
        iteratedFDeriv ℝ (l + 1) g z w = fderiv ℝ (iteratedFDeriv ℝ l g) z (w 0) (Fin.tail w) := by
      rw [iteratedFDeriv_succ_apply_left]
    have hfun : iteratedFDeriv ℝ l (⇑(timeDeriv1TestFn φ)) =
        fun z => fderiv ℝ (iteratedFDeriv ℝ l (⇑φ)) z (euclidTimeVec 1) :=
      funext fun z => (ih z).symm
    have hcd_l : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ l (⇑φ)) :=
      (φ.smooth ⊤).iteratedFDeriv_right (by exact_mod_cast le_top)
    have hcd_l1 : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y :=
      (hcd_l.fderiv_right (m := (1 : ℕ∞)) (WithTop.coe_le_coe.mpr le_top)).differentiable (by simp) y
    have hsym : fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y (euclidTimeVec 1) (v 0) =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y (v 0) (euclidTimeVec 1) := by
      have hcd2 : ContDiffAt ℝ (2 : WithTop ℕ∞) (iteratedFDeriv ℝ l (⇑φ)) y :=
        (hcd_l.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      exact (ContDiffAt.isSymmSndFDerivAt hcd2 (by simp)).eq (euclidTimeVec 1) (v 0)
    have hclm_eval (u : Momentum) :
        HasFDerivAt (fun z => fderiv ℝ (iteratedFDeriv ℝ l (⇑φ)) z u)
          ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y).flip u) y := by
      simpa using hcd_l1.hasFDerivAt.clm_apply (hasFDerivAt_const u y)
    have hlhs : fderiv ℝ (iteratedFDeriv ℝ (l + 1) (⇑φ)) y (euclidTimeVec 1) v =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y (euclidTimeVec 1) (v 0) (Fin.tail v) := by
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (l + 1) => Momentum) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ _ ℂ v
      let ev2 : ContinuousMultilinearMap ℝ (fun _ : Fin l => Momentum) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ _ ℂ (Fin.tail v)
      have h1 : HasFDerivAt (fun z => iteratedFDeriv ℝ (l + 1) (⇑φ) z v)
          (ev.comp (fderiv ℝ (iteratedFDeriv ℝ (l + 1) (⇑φ)) y)) y :=
        ev.hasFDerivAt.comp y (((φ.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top (l + 1)) y).hasFDerivAt)
      have h2 : HasFDerivAt (fun z => fderiv ℝ (iteratedFDeriv ℝ l (⇑φ)) z (v 0) (Fin.tail v))
          (ev2.comp ((fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y).flip (v 0))) y :=
        ev2.hasFDerivAt.comp y (hclm_eval (v 0))
      have hfeq : (fun z => iteratedFDeriv ℝ (l + 1) (⇑φ) z v) =
          fun z => fderiv ℝ (iteratedFDeriv ℝ l (⇑φ)) z (v 0) (Fin.tail v) :=
        funext fun z => hstep (⇑φ) z v
      rw [hfeq] at h1
      exact congr_arg (fun L => L (euclidTimeVec 1)) (h1.unique h2)
    have hrhs : iteratedFDeriv ℝ (l + 1) (⇑(timeDeriv1TestFn φ)) y v =
        fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ l (⇑φ))) y (v 0) (euclidTimeVec 1) (Fin.tail v) := by
      rw [hstep (⇑(timeDeriv1TestFn φ)) y v, hfun, (hclm_eval (euclidTimeVec 1)).fderiv]; rfl
    rw [hlhs, hrhs, hsym]

private lemma hasDerivAt_iteratedFDeriv_timeShift (φ : TestFn4D) (l : ℕ) (x : Momentum) (r : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ l (⇑φ) (x - euclidTimeVec s))
      (-(iteratedFDeriv ℝ l (⇑(timeDeriv1TestFn φ)) (x - euclidTimeVec r))) r := by
  have hlin : HasDerivAt (fun s : ℝ => x - euclidTimeVec s) (-(euclidTimeVec 1)) r := by
    refine hasDerivAt_pi.mpr fun μ => ?_
    fin_cases μ
    · have h0 : HasDerivAt (fun s : ℝ => x 0 - s) (0 - 1) r := (hasDerivAt_const r (x 0)).sub (hasDerivAt_id r)
      simpa [euclidTimeVec] using h0
    all_goals simpa [euclidTimeVec] using hasDerivAt_const r (x _)
  have hfd := ((φ.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top l)
    (x - euclidTimeVec r)).hasFDerivAt
  refine (hfd.comp_hasDerivAt r hlin).congr_deriv ?_
  rw [map_neg, fderiv_iteratedFDeriv_comm_e0 φ l (x - euclidTimeVec r)]

/-- Convergence of the time-translation difference quotient in the Schwartz topology of `TestFn4D`. -/
lemma tendsto_slope_euclidTrans_time (f : TestFn4D) (t₀ : ℝ) :
    Tendsto (fun t : ℝ => ((t - t₀)⁻¹ : ℂ) •
        (euclidTransTestFn (euclidTimeVec t) f - euclidTransTestFn (euclidTimeVec t₀) f))
      (𝓝[≠] t₀) (𝓝 (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f)))) := by
  let g₀ : TestFn4D := euclidTransTestFn (euclidTimeVec t₀) f
  have hrem (h : ℝ) (hh : |h| ≤ 1) (k l : ℕ) :
      SchwartzMap.seminorm ℂ k l
        (euclidTransTestFn (euclidTimeVec (t₀ + h)) f - euclidTransTestFn (euclidTimeVec t₀) f -
          (h : ℂ) • (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f)))) ≤
        |h| ^ 2 * (2 ^ k * (1 + 1) ^ k *
          (SchwartzMap.seminorm ℂ k l (timeDeriv1TestFn (timeDeriv1TestFn g₀)) +
           SchwartzMap.seminorm ℂ 0 l (timeDeriv1TestFn (timeDeriv1TestFn g₀)))) := by
    let R : TestFn4D := euclidTransTestFn (euclidTimeVec (t₀ + h)) f - euclidTransTestFn (euclidTimeVec t₀) f -
      (h : ℂ) • (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f)))
    refine SchwartzMap.seminorm_le_bound ℂ k l R (by positivity) fun x => ?_
    have hR_eq : R = euclidTransTestFn (euclidTimeVec h) g₀ - g₀ + (h : ℂ) • timeDeriv1TestFn g₀ := by
      ext y
      simp only [R, g₀, sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul,
        euclidTransTestFn_add, timeDeriv1TestFn_euclidTrans]
      have hvec : euclidTimeVec h + euclidTimeVec t₀ = euclidTimeVec (t₀ + h) := by
        ext μ; fin_cases μ <;> simp [euclidTimeVec]; ring
      rw [hvec]; ring
    let F : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin l => Momentum) ℂ :=
      fun r => iteratedFDeriv ℝ l (⇑g₀) (x - euclidTimeVec r)
    let F' : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin l => Momentum) ℂ :=
      fun r => -(iteratedFDeriv ℝ l (⇑(timeDeriv1TestFn g₀)) (x - euclidTimeVec r))
    let F'' : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin l => Momentum) ℂ :=
      fun r => iteratedFDeriv ℝ l (⇑(timeDeriv1TestFn (timeDeriv1TestFn g₀))) (x - euclidTimeVec r)
    have hR_val : iteratedFDeriv ℝ l (⇑R) x = F h - F 0 - (h : ℝ) • F' 0 := by
      rw [hR_eq]
      have hcd1 : ContDiffAt ℝ (l : ℕ∞) (⇑(euclidTransTestFn (euclidTimeVec h) g₀)) x :=
        (((euclidTransTestFn _ g₀).smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
      have hcd2 : ContDiffAt ℝ (l : ℕ∞) (⇑g₀) x :=
        ((g₀.smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
      have hcd3 : ContDiffAt ℝ (l : ℕ∞) (⇑(timeDeriv1TestFn g₀)) x :=
        (((timeDeriv1TestFn g₀).smooth ⊤).of_le (by exact_mod_cast le_top)).contDiffAt
      have h1 : iteratedFDeriv ℝ l (⇑(euclidTransTestFn (euclidTimeVec h) g₀ - g₀ + (h : ℂ) • timeDeriv1TestFn g₀)) x =
          iteratedFDeriv ℝ l (⇑(euclidTransTestFn (euclidTimeVec h) g₀) - ⇑g₀) x +
            iteratedFDeriv ℝ l ((h : ℂ) • ⇑(timeDeriv1TestFn g₀)) x :=
        iteratedFDeriv_add_apply (hcd1.sub hcd2) (hcd3.const_smul (h : ℂ))
      rw [h1, iteratedFDeriv_sub_apply hcd1 hcd2, iteratedFDeriv_const_smul_apply hcd3]
      have htr : iteratedFDeriv ℝ l (⇑(euclidTransTestFn (euclidTimeVec h) g₀)) x = F h := by
        have hf : (⇑(euclidTransTestFn (euclidTimeVec h) g₀) : Momentum → ℂ) = fun y => g₀ (y - euclidTimeVec h) :=
          funext fun y => euclidTransTestFn_apply _ _ y
        rw [hf, iteratedFDeriv_comp_sub]
      have h0 : x - euclidTimeVec 0 = x := by
        rw [show euclidTimeVec 0 = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec], sub_zero]
      rw [htr]; ext v; simp [F, F', h0, Complex.real_smul]
    have hv : Continuous euclidTimeVec := continuous_pi fun μ => by
      fin_cases μ; exact continuous_id; all_goals exact continuous_const
    have hcontF' : Continuous F' :=
      (((timeDeriv1TestFn g₀).smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)
        |>.comp (continuous_const.sub hv)).neg
    have hcontF'' : Continuous F'' :=
      ((timeDeriv1TestFn (timeDeriv1TestFn g₀)).smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)
        |>.comp (continuous_const.sub hv)
    have h1 : F h - F 0 = ∫ s in (0 : ℝ)..h, F' s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_iteratedFDeriv_timeShift g₀ l x s)
        (hcontF'.intervalIntegrable 0 h)).symm
    have h2 (s : ℝ) : F' s - F' 0 = ∫ r in (0 : ℝ)..s, F'' r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => by
        have hd := (hasDerivAt_iteratedFDeriv_timeShift (timeDeriv1TestFn g₀) l x r).neg
        rw [neg_neg] at hd; exact hd)
        (hcontF''.intervalIntegrable 0 s)).symm
    have hrew : F h - F 0 - h • F' 0 = ∫ s in (0 : ℝ)..h, (F' s - F' 0) := by
      rw [intervalIntegral.integral_sub (hcontF'.intervalIntegrable 0 h) intervalIntegrable_const,
        ← h1, intervalIntegral.integral_const, sub_zero]
    set B : ℝ := 2 ^ k * (1 + 1) ^ k *
      (SchwartzMap.seminorm ℂ k l (timeDeriv1TestFn (timeDeriv1TestFn g₀)) +
       SchwartzMap.seminorm ℂ 0 l (timeDeriv1TestFn (timeDeriv1TestFn g₀)))
    have hB_nn : 0 ≤ B := by positivity
    have hF''_bd (r : ℝ) (hr : r ∈ Set.uIcc (0 : ℝ) h) : ‖x‖ ^ k * ‖F'' r‖ ≤ B := by
      have hr_abs : |r| ≤ 1 := by
        rcases le_total 0 h with h0 | h0
        · rw [Set.uIcc_of_le h0] at hr; rw [abs_of_nonneg hr.1]
          have hh' : h ≤ 1 := by rwa [abs_of_nonneg h0] at hh
          linarith [hr.2]
        · rw [Set.uIcc_of_ge h0] at hr; rw [abs_of_nonpos hr.2]
          have hh' : -h ≤ 1 := by rwa [abs_of_nonpos h0] at hh
          linarith [hr.1]
      have hvec_le : ‖euclidTimeVec r‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun μ => by
          fin_cases μ; simpa [euclidTimeVec] using hr_abs; all_goals simp [euclidTimeVec]
      have htr := seminorm_euclidTransTestFn_le k l (euclidTimeVec r) (timeDeriv1TestFn (timeDeriv1TestFn g₀))
      have hle := SchwartzMap.le_seminorm ℂ k l
        (euclidTransTestFn (euclidTimeVec r) (timeDeriv1TestFn (timeDeriv1TestFn g₀))) x
      have hfun_eq : iteratedFDeriv ℝ l (⇑(euclidTransTestFn (euclidTimeVec r) (timeDeriv1TestFn (timeDeriv1TestFn g₀)))) x = F'' r := by
        have hf : (⇑(euclidTransTestFn (euclidTimeVec r) (timeDeriv1TestFn (timeDeriv1TestFn g₀))) : Momentum → ℂ) =
            fun y => timeDeriv1TestFn (timeDeriv1TestFn g₀) (y - euclidTimeVec r) :=
          funext fun y => euclidTransTestFn_apply _ _ y
        rw [hf, iteratedFDeriv_comp_sub]
      rw [hfun_eq] at hle
      exact hle.trans (htr.trans (by dsimp only [B]; gcongr))
    rw [hR_val, hrew]
    by_cases hx0 : ‖x‖ ^ k = 0
    · rw [hx0, zero_mul]; positivity
    · have hx_pos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) k) (Ne.symm hx0)
      have hinner : ∀ s ∈ Set.uIoc (0 : ℝ) h, ‖F' s - F' 0‖ ≤ |h| * (B / ‖x‖ ^ k) := fun s hs => by
        rw [h2 s]
        have hs_sub := Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.uIoc_subset_uIcc hs)
        have h1' := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
          (le_div_iff₀' hx_pos).mpr (hF''_bd r (hs_sub (Set.uIoc_subset_uIcc hr)))
        have hs_le : |s| ≤ |h| := by
          have hsI := Set.uIoc_subset_uIcc hs
          rcases le_total 0 h with h0 | h0
          · rw [Set.uIcc_of_le h0] at hsI; rw [abs_of_nonneg hsI.1, abs_of_nonneg h0]; exact hsI.2
          · rw [Set.uIcc_of_ge h0] at hsI; rw [abs_of_nonpos hsI.2, abs_of_nonpos h0]; linarith [hsI.1]
        rw [sub_zero] at h1'
        calc ‖∫ r in (0 : ℝ)..s, F'' r‖ ≤ (B / ‖x‖ ^ k) * |s| := h1'
          _ = |s| * (B / ‖x‖ ^ k) := mul_comm _ _
          _ ≤ |h| * (B / ‖x‖ ^ k) := mul_le_mul_of_nonneg_right hs_le (div_nonneg hB_nn hx_pos.le)
      have hnorm_int : ‖∫ s in (0 : ℝ)..h, (F' s - F' 0)‖ ≤ |h| ^ 2 * (B / ‖x‖ ^ k) := by
        calc ‖∫ s in (0 : ℝ)..h, (F' s - F' 0)‖ ≤ (|h| * (B / ‖x‖ ^ k)) * |h - 0| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hinner
          _ = |h| ^ 2 * (B / ‖x‖ ^ k) := by rw [sub_zero]; ring
      calc ‖x‖ ^ k * ‖∫ s in (0 : ℝ)..h, (F' s - F' 0)‖
          ≤ ‖x‖ ^ k * (|h| ^ 2 * (B / ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left hnorm_int hx_pos.le
        _ = |h| ^ 2 * B := by field_simp [hx_pos.ne']
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _]
  rintro ⟨k, l⟩ ε hε
  set B : ℝ := 2 ^ k * (1 + 1) ^ k *
    (SchwartzMap.seminorm ℂ k l (timeDeriv1TestFn (timeDeriv1TestFn g₀)) +
     SchwartzMap.seminorm ℂ 0 l (timeDeriv1TestFn (timeDeriv1TestFn g₀)))
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℝ := min 1 (ε / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hδ)) fun t ht => ?_
  have hne : t ≠ t₀ := ht.1
  have hdist : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht.2
  set h : ℝ := t - t₀
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  have hh1 : |h| ≤ 1 := (hdist.trans_le (min_le_left _ _)).le
  have hdiff_eq : ((t - t₀)⁻¹ : ℂ) • (euclidTransTestFn (euclidTimeVec t) f - euclidTransTestFn (euclidTimeVec t₀) f) -
      (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f))) =
      ((h⁻¹ : ℝ) : ℂ) • (euclidTransTestFn (euclidTimeVec (t₀ + h)) f - euclidTransTestFn (euclidTimeVec t₀) f -
        (h : ℂ) • (-(euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f)))) := by
    ext y
    have hth : t₀ + h = t := by dsimp [h]; ring
    rw [hth]
    simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul]
    have hc : ((h⁻¹ : ℝ) : ℂ) * ((h : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hh_ne, Complex.ofReal_one]
    have hcast : ((t : ℂ) - (t₀ : ℂ))⁻¹ = ((h⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, Complex.ofReal_inv]
    rw [hcast]; linear_combination -euclidTransTestFn (euclidTimeVec t₀) (timeDeriv1TestFn f) y * hc
  change SchwartzMap.seminorm ℂ k l _ < ε
  rw [hdiff_eq, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
  have hbd := hrem h hh1 k l
  have hlt : |h| * B < ε := by
    have h1 : |h| < ε / (B + 1) := hdist.trans_le (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by linarith : 0 < B + 1)).mp h1
    nlinarith [abs_nonneg h]
  calc |h|⁻¹ * SchwartzMap.seminorm ℂ k l _ ≤ |h|⁻¹ * (|h| ^ 2 * B) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg h))
    _ = |h| * B := by field_simp [abs_ne_zero.mpr hh_ne]
    _ < ε := hlt

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
