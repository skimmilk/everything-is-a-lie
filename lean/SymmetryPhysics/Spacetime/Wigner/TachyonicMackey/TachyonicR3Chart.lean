/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicOrbitAC
import SymmetryPhysics.Spacetime.Wigner.MackeyMultiplicity

/-!
# Tachyonic Measurable `ℝ³` Transport & Variable-Rank `ℓ²`-Embedding

Transports `TachyonChart = Bool × (Fin 3 → ℝ)` via an explicit `Int.floor`/`Int.fract` measurable
equivalence `tachyonToR3 : TachyonChart ≃ᵐ (Fin 3 → ℝ)` to reuse `projSupportOp`, `multFn`,
`indMulOp`, and `exists_constant_rank_fiber_equiv` on `Measure (Fin 3 → ℝ)`:
1. **Measurable Equivalence (`boolRealEquiv`, `tachyonToR3`, `tachyonR3Measure`):** Global
   measurable bijection between `TachyonChart` and `Fin 3 → ℝ` preserving σ-finiteness and
   Lorentz invariance.
2. **Variable-Rank `ℓ²`-Embedding (`exists_tachyon_variable_rank_embedding`):** Combines
   `exists_orth_cyclic_decomp`, `exists_cyclicSubspaceEquiv`, and `pvm_spectralMeasure_ac_tachyonic`
   with the two-sheet inverse `tachyonUnchart : Momentum → TachyonChart`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: Explicit Measurable Equivalence `TachyonChart ≃ᵐ (Fin 3 → ℝ)` -/

private def boolRealToFun (p : Bool × ℝ) : ℝ :=
  (((2 * ⌊p.2⌋ + if p.1 then 0 else 1 : ℤ) : ℝ)) + Int.fract p.2

private def boolRealInvFun (y : ℝ) : Bool × ℝ :=
  (decide (⌊y⌋ % 2 = 0), ((⌊y⌋ / 2 : ℤ) : ℝ) + Int.fract y)

private lemma floor_intCast_add_fract (m : ℤ) (x : ℝ) : ⌊(m : ℝ) + Int.fract x⌋ = m := by
  rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, zero_add]

private lemma fract_intCast_add_fract (m : ℤ) (x : ℝ) : Int.fract ((m : ℝ) + Int.fract x) = Int.fract x := by
  rw [add_comm, Int.fract_add_intCast, Int.fract_fract]

private lemma boolReal_left_inv (p : Bool × ℝ) : boolRealInvFun (boolRealToFun p) = p := by
  rcases p with ⟨b, x⟩
  simp only [boolRealToFun, boolRealInvFun, floor_intCast_add_fract, fract_intCast_add_fract]
  refine Prod.ext ?_ ?_
  · cases b <;> simp [Int.add_emod]
  · have hdiv : (2 * ⌊x⌋ + if b then 0 else 1) / 2 = ⌊x⌋ := by cases b <;> omega
    rw [hdiv, Int.floor_add_fract]

private lemma boolReal_right_inv (y : ℝ) : boolRealToFun (boolRealInvFun y) = y := by
  by_cases h : ⌊y⌋ % 2 = 0
  · simp only [boolRealToFun, boolRealInvFun, floor_intCast_add_fract, fract_intCast_add_fract, h, decide_true, ↓reduceIte, add_zero]
    rw [show 2 * (⌊y⌋ / 2) = ⌊y⌋ by omega, Int.floor_add_fract]
  · simp only [boolRealToFun, boolRealInvFun, floor_intCast_add_fract, fract_intCast_add_fract, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show 2 * (⌊y⌋ / 2) + 1 = ⌊y⌋ by omega, Int.floor_add_fract]

/-- Measurable equivalence `Bool × ℝ ≃ᵐ ℝ` via parity interleaving of integer parts. -/
def boolRealEquiv : Bool × ℝ ≃ᵐ ℝ where
  toFun := boolRealToFun
  invFun := boolRealInvFun
  left_inv := boolReal_left_inv
  right_inv := boolReal_right_inv
  measurable_toFun := by
    have hfl : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
    have hfr : Measurable (Int.fract : ℝ → ℝ) :=
      measurable_id.sub ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hfl)
    have h1 : Measurable fun p : Bool × ℝ => ((2 * ⌊p.2⌋ + if p.1 then 0 else 1 : ℤ) : ℝ) :=
      (measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp
        ((measurable_const.mul (hfl.comp measurable_snd)).add
          ((measurable_from_top (f := fun b : Bool => if b then (0 : ℤ) else 1)).comp measurable_fst))
    exact h1.add (hfr.comp measurable_snd)
  measurable_invFun := by
    have hfl : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
    have hfr : Measurable (Int.fract : ℝ → ℝ) :=
      measurable_id.sub ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp hfl)
    have hb : Measurable fun y : ℝ => decide (⌊y⌋ % 2 = 0) :=
      (measurable_from_top (f := fun k : ℤ => decide (k % 2 = 0))).comp hfl
    have hx : Measurable fun y : ℝ => ((⌊y⌋ / 2 : ℤ) : ℝ) + Int.fract y :=
      ((measurable_from_top (f := fun k : ℤ => ((k / 2 : ℤ) : ℝ))).comp hfl).add hfr
    exact hb.prodMk hx

/-- Measurable equivalence `TachyonChart ≃ᵐ (Fin 3 → ℝ)` applying `boolRealEquiv` to `(b, q 0)`. -/
def tachyonToR3 : TachyonChart ≃ᵐ (Fin 3 → ℝ) where
  toFun x := ![boolRealEquiv (x.1, x.2 0), x.2 1, x.2 2]
  invFun r := ((boolRealEquiv.symm (r 0)).1, ![(boolRealEquiv.symm (r 0)).2, r 1, r 2])
  left_inv x := by refine Prod.ext (by simp) ?_; ext i; fin_cases i <;> simp
  right_inv r := by ext i; fin_cases i <;> simp
  measurable_toFun := measurable_pi_lambda _ fun i => by
    fin_cases i
    · exact boolRealEquiv.measurable.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    · change Measurable fun x : TachyonChart => x.2 1; exact (measurable_pi_apply 1).comp measurable_snd
    · change Measurable fun x : TachyonChart => x.2 2; exact (measurable_pi_apply 2).comp measurable_snd
  measurable_invFun :=
    (measurable_fst.comp (boolRealEquiv.symm.measurable.comp (measurable_pi_apply 0))).prodMk
      (measurable_pi_lambda _ fun i => by
        fin_cases i
        · exact measurable_snd.comp (boolRealEquiv.symm.measurable.comp (measurable_pi_apply 0))
        · change Measurable fun r : Fin 3 → ℝ => r 1; exact measurable_pi_apply 1
        · change Measurable fun r : Fin 3 → ℝ => r 2; exact measurable_pi_apply 2)

/-- Pushforward of `lorentzTachyonicMeasure μ` along `tachyonToR3` onto `Fin 3 → ℝ`. -/
def tachyonR3Measure (μ : ℝ) : Measure (Fin 3 → ℝ) :=
  Measure.map tachyonToR3 (lorentzTachyonicMeasure μ)

lemma measurePreserving_tachyonToR3 (μ : ℝ) :
    MeasurePreserving tachyonToR3 (lorentzTachyonicMeasure μ) (tachyonR3Measure μ) :=
  ⟨tachyonToR3.measurable, rfl⟩

lemma measurePreserving_tachyonToR3_symm (μ : ℝ) :
    MeasurePreserving tachyonToR3.symm (tachyonR3Measure μ) (lorentzTachyonicMeasure μ) :=
  (measurePreserving_tachyonToR3 μ).symm tachyonToR3

instance sigmaFinite_tachyonR3Measure (μ : ℝ) : SigmaFinite (tachyonR3Measure μ) := by
  refine ⟨⟨{
    set := fun n => tachyonToR3.symm ⁻¹' (if n = 0 then {x : TachyonChart | x.2 ∉ tachyonExt μ} else tachyonShell μ n)
    set_mem := fun _ => trivial
    finite := fun n => by
      have hm : MeasurableSet (if n = 0 then {x : TachyonChart | x.2 ∉ tachyonExt μ} else tachyonShell μ n) := by
        split_ifs
        · exact ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.compl
        · exact measurableSet_tachyonShell μ n
      rw [(measurePreserving_tachyonToR3_symm μ).measure_preimage hm.nullMeasurableSet]
      split_ifs
      · rw [ae_iff.mp (ae_mem_tachyonExt μ)]; simp
      · exact lorentzTachyonicMeasure_tachyonShell_lt_top μ n
    spanning := Set.eq_univ_of_forall fun r => Set.mem_iUnion.mpr (by
      let x := tachyonToR3.symm r
      by_cases hx : x.2 ∈ tachyonExt μ
      · have hd : 0 < (∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2 := sub_pos.mpr hx
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2))
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (dist x.2 (0 : Fin 3 → ℝ))
        let n := max N₁ N₂ + 1
        refine ⟨n, ?_⟩; simp only [Set.mem_preimage]
        rw [if_neg (Nat.succ_ne_zero _)]
        refine ⟨trivial, ?_, Metric.mem_closedBall.mpr (hN₂.le.trans (by exact_mod_cast (le_max_right N₁ N₂).trans ((Nat.le_succ _).trans (Nat.le_succ _))))⟩
        have hpos := Real.sqrt_pos.mpr hd
        have h1 : 1 / Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2) < (n : ℝ) + 1 :=
          hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans ((Nat.le_succ _).trans (Nat.le_succ _)))
        rw [div_lt_iff₀ hpos] at h1
        have hlt : 1 / ((n : ℝ) + 1) ≤ Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2) := by rw [div_le_iff₀ (by positivity)]; linarith
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) hlt 2
        rw [Real.sq_sqrt hd.le] at hsq; change μ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 ≤ ∑ i : Fin 3, x.2 i ^ 2; linarith
      · exact ⟨0, by simp [x, hx]⟩) }⟩⟩

/-- Transported tachyonic chart, unchart, and Lorentz boost action on `Fin 3 → ℝ`. -/
def tachyonChartR3 (μ : ℝ) (r : Fin 3 → ℝ) : Momentum := tachyonVec μ (tachyonToR3.symm r)
def tachyonUnchart (p : Momentum) : TachyonChart := (decide (0 < p 0), fun i : Fin 3 => p i.succ)
def tachyonUnchartR3 (p : Momentum) : Fin 3 → ℝ := tachyonToR3 (tachyonUnchart p)
def boostTachyonR3 (μ : ℝ) (A : SL2C) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  tachyonToR3 (boostTachyon μ A (tachyonToR3.symm r))

lemma measurable_tachyonChartR3 (μ : ℝ) : Measurable (tachyonChartR3 μ) :=
  (continuous_pi fun j => by
    fin_cases j
    · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
        ((continuous_tachyonEnergy μ).comp continuous_snd)
    · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (2 : Fin 3)).comp continuous_snd).measurable.comp tachyonToR3.symm.measurable

lemma measurable_tachyonUnchart : Measurable tachyonUnchart := by
  have hdec : Measurable fun p : Momentum => decide (0 < p 0) := fun s _ => by
    have hm : MeasurableSet {p : Momentum | 0 < p 0} := measurableSet_lt measurable_const (measurable_pi_apply 0)
    by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
    · convert MeasurableSet.univ; ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; cases decide (0 < p 0) <;> assumption
    · convert hm; ext p; by_cases h : 0 < p 0 <;> simp [h, ht, hf']
    · convert hm.compl; ext p; by_cases h : 0 < p 0 <;> simp [h, ht, hf']
    · convert MeasurableSet.empty; ext p; by_cases h : 0 < p 0 <;> simp [h, ht, hf']
  exact hdec.prodMk (measurable_pi_lambda _ fun i : Fin 3 => measurable_pi_apply i.succ)

lemma measurable_tachyonUnchartR3 : Measurable tachyonUnchartR3 :=
  tachyonToR3.measurable.comp measurable_tachyonUnchart

lemma measurePreserving_boostTachyonR3 (μ : ℝ) (A : SL2C) :
    MeasurePreserving (boostTachyonR3 μ A) (tachyonR3Measure μ) (tachyonR3Measure μ) :=
  (measurePreserving_tachyonToR3 μ).comp ((measurePreserving_boostTachyon μ A).comp (measurePreserving_tachyonToR3_symm μ))

lemma tachyonUnchartR3_chartR3_ae (μ : ℝ) :
    ∀ᵐ r ∂(tachyonR3Measure μ), tachyonUnchartR3 (tachyonChartR3 μ r) = r :=
  ((measurePreserving_tachyonToR3_symm μ).quasiMeasurePreserving.ae (ae_mem_tachyonExt μ)).mono fun r hr => by
    have hx : tachyonUnchart (tachyonVec μ (tachyonToR3.symm r)) = tachyonToR3.symm r := by
      refine Prod.ext ?_ (funext fun i => by fin_cases i <;> rfl)
      cases hb : (tachyonToR3.symm r).1 <;>
        simp [tachyonUnchart, tachyonVec, tachyonSign, hb, tachyonEnergy_pos hr, not_lt.mpr (tachyonEnergy_pos hr).le]
    change tachyonToR3 (tachyonUnchart (tachyonVec μ (tachyonToR3.symm r))) = r
    rw [hx, tachyonToR3.apply_symm_apply]

lemma tachyonChartR3_unchartR3_of_mem {μ : ℝ} {p : Momentum}
    (hp : minkNormSq p = -(μ ^ 2)) (hp0 : p 0 ≠ 0) :
    tachyonChartR3 μ (tachyonUnchartR3 p) = p := by
  change tachyonVec μ (tachyonToR3.symm (tachyonToR3 (tachyonUnchart p))) = p
  rw [tachyonToR3.symm_apply_apply]
  have hsum : ∑ i : Fin 3, p i.succ ^ 2 = μ ^ 2 + p 0 ^ 2 := by
    rw [minkNormSq_eq] at hp; rw [Fin.sum_univ_three]; change p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = _; linarith
  ext i; fin_cases i <;> try rfl
  change tachyonSign (decide (0 < p 0)) * Real.sqrt ((∑ j : Fin 3, p j.succ ^ 2) - μ ^ 2) = p 0
  rw [hsum, add_sub_cancel_left]
  rcases lt_or_gt_of_ne hp0 with hneg | hpos
  · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]

lemma boostTachyonR3_good_ae (μ : ℝ) (A : SL2C) :
    ∀ᵐ r ∂(tachyonR3Measure μ),
      tachyonChartR3 μ (boostTachyonR3 μ A⁻¹ r) = sl2Act A⁻¹ (tachyonChartR3 μ r) ∧
      boostTachyonR3 μ A (boostTachyonR3 μ A⁻¹ r) = r :=
  ((measurePreserving_tachyonToR3_symm μ).quasiMeasurePreserving.ae (ae_boostTachyon_good μ A⁻¹)).mono fun r ⟨hx, h0⟩ => by
    obtain ⟨_, hvec, hinv⟩ := boostTachyon_good_spec hx h0; rw [inv_inv] at hinv
    refine ⟨?_, ?_⟩
    · change tachyonVec μ (tachyonToR3.symm (tachyonToR3 (boostTachyon μ A⁻¹ (tachyonToR3.symm r)))) = _
      rw [tachyonToR3.symm_apply_apply, hvec]; rfl
    · change tachyonToR3 (boostTachyon μ A (tachyonToR3.symm (tachyonToR3 (boostTachyon μ A⁻¹ (tachyonToR3.symm r))))) = r
      rw [tachyonToR3.symm_apply_apply, hinv, tachyonToR3.apply_symm_apply]

lemma tachyonChartR3_map_measure (μ : ℝ) :
    Measure.map (tachyonChartR3 μ) (tachyonR3Measure μ) = Measure.map (tachyonVec μ) (lorentzTachyonicMeasure μ) := by
  rw [tachyonR3Measure, Measure.map_map (measurable_tachyonChartR3 μ) tachyonToR3.measurable]
  exact congr_arg (fun f => Measure.map f (lorentzTachyonicMeasure μ)) (funext fun x => by simp [tachyonChartR3])

/-- Disjoint finite-measure measurable partition of `(Fin 3 → ℝ, tachyonR3Measure μ)`. -/
def tachyonShellPartR3 (μ : ℝ) (n : ℕ) : Set (Fin 3 → ℝ) :=
  tachyonToR3.symm ⁻¹' (tachyonShell μ n \ ⋃ k < n, tachyonShell μ k)

lemma measurableSet_tachyonShellPartR3 (μ : ℝ) (n : ℕ) : MeasurableSet (tachyonShellPartR3 μ n) :=
  tachyonToR3.symm.measurable ((measurableSet_tachyonShell μ n).diff
    (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_tachyonShell μ k))

lemma pairwise_disjoint_tachyonShellPartR3 (μ : ℝ) : Pairwise (Disjoint on tachyonShellPartR3 μ) :=
  fun _ _ hij => Set.disjoint_left.mpr fun _ hi hj =>
    (lt_or_gt_of_ne hij).elim (fun hlt => hj.2 (Set.mem_biUnion hlt hi.1)) (fun hgt => hi.2 (Set.mem_biUnion hgt hj.1))

lemma tachyonR3Measure_shellPart_lt_top (μ : ℝ) (n : ℕ) :
    tachyonR3Measure μ (tachyonShellPartR3 μ n) < ∞ := by
  have hm : MeasurableSet (tachyonShell μ n \ ⋃ k < n, tachyonShell μ k) :=
    (measurableSet_tachyonShell μ n).diff (MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_tachyonShell μ k)
  rw [tachyonShellPartR3, (measurePreserving_tachyonToR3_symm μ).measure_preimage hm.nullMeasurableSet]
  exact (measure_mono Set.sdiff_subset).trans_lt (lorentzTachyonicMeasure_tachyonShell_lt_top μ n)

lemma ae_exists_mem_tachyonShellPartR3 (μ : ℝ) :
    ∀ᵐ r ∂(tachyonR3Measure μ), ∃ n : ℕ, r ∈ tachyonShellPartR3 μ n := by
  classical
  exact ((measurePreserving_tachyonToR3_symm μ).quasiMeasurePreserving.ae (ae_exists_mem_tachyonShell μ)).mono fun r hex =>
    ⟨Nat.find hex, Nat.find_spec hex, fun h => by
      obtain ⟨k, hk, hqk⟩ := Set.mem_iUnion₂.mp h; exact Nat.find_min hex hk hqk⟩

lemma indMulOp_congr_ae_tm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {μ : Measure (Fin 3 → ℝ)} {s t : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hae : ∀ᵐ r ∂μ, r ∈ s ↔ r ∈ t) : indMulOp (E := E) μ s = indMulOp (E := E) μ t :=
  ContinuousLinearMap.ext fun φ => Lp.ext (by
    filter_upwards [indMulOp_coeFn hs φ, indMulOp_coeFn ht φ, hae] with r h1 h2 hiff
    rw [h1, h2]; by_cases h : r ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)])

/-! ### Section 2: Tachyonic Variable-Rank `ℓ²`-Embedding -/

section TachyonicVarRank
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_tachyon_summand_embedding
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {μ : ℝ} (hμ : 0 < μ) (horb : P.E (momentumOrbit (tachyonicRep μ)) = 1) (v : H) :
    ∃ (S : Set (Fin 3 → ℝ)) (ι : cyclicSubspace P.toMomentumPVM v →ₗᵢ[ℂ] Lp ℂ 2 (tachyonR3Measure μ)),
      MeasurableSet S ∧ (∀ x, ∀ᵐ r ∂(tachyonR3Measure μ), r ∉ S → (ι x) r = 0) ∧
      (∀ g : Lp ℂ 2 (tachyonR3Measure μ), (∀ᵐ r ∂(tachyonR3Measure μ), r ∉ S → g r = 0) → ∃ x, ι x = g) ∧
      (∀ s (hs : MeasurableSet s) (x : cyclicSubspace P.toMomentumPVM v),
        ι ⟨P.E s x.1, cyclicSubspace_pvm_invariant P.toMomentumPVM v hs x.2⟩ =
          indMulOp (E := ℂ) (tachyonR3Measure μ) (tachyonChartR3 μ ⁻¹' s) (ι x)) := by
  classical
  let νR := tachyonR3Measure μ; let ch := tachyonChartR3 μ
  have hch := measurable_tachyonChartR3 μ; have huch := measurable_tachyonUnchartR3
  have hac : P.toMomentumPVM.spectralMeasure v ≪ Measure.map ch νR := by
    rw [tachyonChartR3_map_measure]; exact pvm_spectralMeasure_ac_tachyonic P hU_cont hμ horb v
  obtain ⟨Φ, hΦ_E⟩ := exists_cyclicSubspaceEquiv P.toMomentumPVM v
  let μ₀ := P.toMomentumPVM.spectralMeasure v; let ν₀ : Measure (Fin 3 → ℝ) := Measure.map tachyonUnchartR3 μ₀
  have : IsFiniteMeasure ν₀ := Measure.isFiniteMeasure_map μ₀ tachyonUnchartR3
  have hmp_proj : MeasurePreserving tachyonUnchartR3 μ₀ ν₀ := ⟨huch, rfl⟩
  have horb_ae : ∀ᵐ p ∂μ₀, p ∈ momentumOrbit (tachyonicRep μ) ∧ p 0 ≠ 0 := by
    have h1 : ∀ᵐ p ∂μ₀, p ∈ momentumOrbit (tachyonicRep μ) := by
      rw [ae_iff]; change μ₀ (momentumOrbit (tachyonicRep μ))ᶜ = 0
      rw [P.toMomentumPVM.spectralMeasure_apply v (measurableSet_momentumOrbit _).compl,
        pvm_compl P (measurableSet_momentumOrbit _), horb, sub_self]; simp
    have h2 : ∀ᵐ p ∂μ₀, p 0 ≠ 0 := by
      have htvec_m : Measurable (tachyonVec μ) := (continuous_pi fun j => by
        fin_cases j
        · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
            ((continuous_tachyonEnergy μ).comp continuous_snd)
        · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
        · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
        · exact (continuous_apply (2 : Fin 3)).comp continuous_snd).measurable
      rw [ae_iff]; refine hac ?_
      have hm0 : MeasurableSet {p : Momentum | p 0 = 0} := (isClosed_eq (continuous_apply 0) continuous_const).measurableSet
      rw [show {a : Momentum | ¬a 0 ≠ 0} = {p : Momentum | p 0 = 0} from Set.ext fun _ => not_not]
      rw [tachyonChartR3_map_measure, Measure.map_apply htvec_m hm0]
      exact measure_mono_null (fun x hx hmem => mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hmem).ne' hx)
        (ae_iff.mp (ae_mem_tachyonExt μ))
    exact h1.and h2
  have hν_ac_νR : ν₀ ≪ νR := fun t ht0 => by
    obtain ⟨T, hTsub, hTm, hT0⟩ := exists_measurable_superset_of_null ht0; refine measure_mono_null hTsub ?_
    rw [Measure.map_apply huch hTm]; refine hac ?_
    rw [Measure.map_apply hch (huch hTm)]
    exact measure_mono_null (fun r hr => show ¬(tachyonUnchartR3 (ch r) = r) ∨ r ∈ T from
      if h : tachyonUnchartR3 (ch r) = r then Or.inr (h ▸ hr) else Or.inl h)
      (measure_union_null (ae_iff.mp (tachyonUnchartR3_chartR3_ae μ)) hT0)
  have hmp_chart : MeasurePreserving ch ν₀ μ₀ := ⟨hch, Measure.ext fun s hs => by
    rw [Measure.map_apply hch hs, Measure.map_apply huch (hch hs)]
    refine measure_congr (horb_ae.mono fun p ⟨hp, hp0⟩ => propext ?_)
    have hnorm : minkNormSq p = -(μ ^ 2) := by
      obtain ⟨A, rfl⟩ := hp; rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]; simp [tachyonicRep]
    change ch (tachyonUnchartR3 p) ∈ s ↔ p ∈ s
    rw [show ch (tachyonUnchartR3 p) = p from tachyonChartR3_unchartR3_of_mem hnorm hp0]⟩
  have hinv_ν₀ : ∀ᵐ r ∂ν₀, tachyonUnchartR3 (ch r) = r := hν_ac_νR (ae_iff.mp (tachyonUnchartR3_chartR3_ae μ))
  let Ψ₁ : Lp ℂ 2 ν₀ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (Lp.compMeasurePreservingₗᵢ ℂ tachyonUnchartR3 hmp_proj).toLinearMap
        (Lp.compMeasurePreservingₗᵢ ℂ ch hmp_chart).toLinearMap
        (LinearMap.ext fun g => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ ch hmp_chart g) hmp_proj,
            hmp_proj.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving g hmp_chart), horb_ae] with p h1 h2 ⟨hp, hp0⟩
          simp only [Function.comp_apply] at h2
          have hnorm : minkNormSq p = -(μ ^ 2) := by
            obtain ⟨A, rfl⟩ := hp; rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]; simp [tachyonicRep]
          change (Lp.compMeasurePreserving tachyonUnchartR3 hmp_proj (Lp.compMeasurePreservingₗᵢ ℂ ch hmp_chart g)) p = g p
          rw [h1, Function.comp_apply]; exact h2.trans (by rw [show ch (tachyonUnchartR3 p) = p from tachyonChartR3_unchartR3_of_mem hnorm hp0])))
        (LinearMap.ext fun f => Lp.ext (by
          filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ tachyonUnchartR3 hmp_proj f) hmp_chart,
            hmp_chart.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp_proj), hinv_ν₀] with r h1 h2 hinv
          simp only [Function.comp_apply] at h2
          change (Lp.compMeasurePreserving ch hmp_chart (Lp.compMeasurePreservingₗᵢ ℂ tachyonUnchartR3 hmp_proj f)) r = f r
          rw [h1, Function.comp_apply]; exact h2.trans (by rw [hinv])))
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ tachyonUnchartR3 hmp_proj).norm_map }
  let ρ := ν₀.rnDeriv νR; have hρ_m : Measurable ρ := Measure.measurable_rnDeriv ν₀ νR
  have hν_eq : νR.withDensity ρ = ν₀ := by
    have hdec := Measure.haveLebesgueDecomposition_add ν₀ νR; rw [(Measure.singularPart_eq_zero ν₀ νR).mpr hν_ac_νR, zero_add] at hdec; exact hdec.symm
  let S : Set (Fin 3 → ℝ) := {r | ρ r ≠ 0}; have hSm : MeasurableSet S := (hρ_m (measurableSet_singleton 0)).compl
  let rad : (Fin 3 → ℝ) → ℝ := fun r => Real.sqrt (ρ r).toReal
  have hrad_m : Measurable rad := Real.continuous_sqrt.measurable.comp (ENNReal.measurable_toReal.comp hρ_m)
  have hρ_fin : ∀ᵐ r ∂νR, ρ r < ∞ := Measure.rnDeriv_lt_top ν₀ νR
  have hrad_sq : ∀ᵐ r ∂νR, ENNReal.ofReal (rad r ^ 2) = ρ r :=
    hρ_fin.mono fun r hlt => by rw [Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
  have hnorm_fwd_fn (fm : (Fin 3 → ℝ) → ℂ) (hfm : Measurable fm) : eLpNorm (fun r => (rad r : ℂ) * fm r) 2 νR = eLpNorm fm 2 ν₀ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    congr 1; rw [← hν_eq, lintegral_withDensity_eq_lintegral_mul₀ hρ_m.aemeasurable (hfm.aestronglyMeasurable.enorm.pow_const 2)]
    refine lintegral_congr_ae (hrad_sq.mono fun r hsq => ?_)
    simp only [Pi.mul_apply, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ENNReal.rpow_two]
    rw [show ‖(rad r : ℂ)‖ₑ ^ 2 = ρ r by rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), hsq]]
  have hnorm_fwd (f : Lp ℂ 2 ν₀) : eLpNorm (fun r => (rad r : ℂ) * (Lp.aestronglyMeasurable f).mk f r) 2 νR = eLpNorm f 2 ν₀ :=
    (hnorm_fwd_fn _ (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable).trans (eLpNorm_congr_ae (Lp.aestronglyMeasurable f).ae_eq_mk.symm)
  have hmem_fwd (f : Lp ℂ 2 ν₀) : MemLp (fun r => (rad r : ℂ) * (Lp.aestronglyMeasurable f).mk f r) 2 νR :=
    ⟨(Complex.continuous_ofReal.measurable.comp hrad_m).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.aestronglyMeasurable,
     by rw [hnorm_fwd f]; exact Lp.eLpNorm_lt_top f⟩
  have hfwd_ae {c₁ c₂ : (Fin 3 → ℝ) → ℂ} (h1 : Measurable c₁) (h2 : Measurable c₂) (h : c₁ =ᵐ[ν₀] c₂) :
      (fun r => (rad r : ℂ) * c₁ r) =ᵐ[νR] fun r => (rad r : ℂ) * c₂ r := by
    let N := {r | c₁ r ≠ c₂ r}; have hNm : MeasurableSet N := (measurableSet_eq_fun h1 h2).compl
    have hN0 : ν₀ N = 0 := ae_iff.mp h; rw [← hν_eq, withDensity_apply _ hNm] at hN0
    refine ((ae_restrict_iff' hNm).mp ((lintegral_eq_zero_iff hρ_m).mp hN0)).mono fun r hr => ?_
    dsimp only; by_cases hrN : r ∈ N <;> [exact (by have hρ0 : ρ r = 0 := hr hrN; simp [rad, hρ0]); rw [not_not.mp hrN]]
  let Ψ₂ : Lp ℂ 2 ν₀ →ₗᵢ[ℂ] Lp ℂ 2 νR :=
    { toLinearMap :=
        { toFun := fun f => (hmem_fwd f).toLp _
          map_add' := fun f₁ f₂ => Lp.ext (by
            have hadd : (Lp.aestronglyMeasurable (f₁ + f₂)).mk (f₁ + f₂) =ᵐ[ν₀] fun r => (Lp.aestronglyMeasurable f₁).mk f₁ r + (Lp.aestronglyMeasurable f₂).mk f₂ r := by
              filter_upwards [(Lp.aestronglyMeasurable (f₁ + f₂)).ae_eq_mk, Lp.coeFn_add f₁ f₂, (Lp.aestronglyMeasurable f₁).ae_eq_mk, (Lp.aestronglyMeasurable f₂).ae_eq_mk] with r ha hb hc hd; rw [← ha, hb, Pi.add_apply, hc, hd]
            filter_upwards [(hmem_fwd (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((hmem_fwd f₁).toLp _) ((hmem_fwd f₂).toLp _), (hmem_fwd f₁).coeFn_toLp, (hmem_fwd f₂).coeFn_toLp,
              hfwd_ae (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable ((Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk.measurable.add (Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk.measurable) hadd] with r h1 h2 h3 h4 h5
            rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add])
          map_smul' := fun c f => Lp.ext (by
            have hsm : (Lp.aestronglyMeasurable (c • f)).mk (c • f) =ᵐ[ν₀] fun r => c * (Lp.aestronglyMeasurable f).mk f r := by
              filter_upwards [(Lp.aestronglyMeasurable (c • f)).ae_eq_mk, Lp.coeFn_smul c f, (Lp.aestronglyMeasurable f).ae_eq_mk] with r ha hb hc; rw [← ha, hb, Pi.smul_apply, smul_eq_mul, hc]
            filter_upwards [(hmem_fwd (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hmem_fwd f).toLp _), (hmem_fwd f).coeFn_toLp,
              hfwd_ae (Lp.aestronglyMeasurable _).stronglyMeasurable_mk.measurable (measurable_const.mul (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable) hsm] with r h1 h2 h3 h4
            rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.mul_apply]; ring) }
      norm_map' := fun f => by change ‖(hmem_fwd f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def, hnorm_fwd f] }
  let ι : cyclicSubspace P.toMomentumPVM v →ₗᵢ[ℂ] Lp ℂ 2 νR := Ψ₂.comp (Ψ₁.symm.toLinearIsometry.comp Φ.symm.toLinearIsometry)
  refine ⟨S, ι, hSm, fun x => ?_, fun g hg => ?_, fun s hs x => ?_⟩
  · filter_upwards [(hmem_fwd (Ψ₁.symm (Φ.symm x))).coeFn_toLp] with r hr hrS
    change ((hmem_fwd (Ψ₁.symm (Φ.symm x))).toLp _) r = 0; rw [hr]; have hρ0 : ρ r = 0 := not_not.mp hrS; simp [rad, hρ0]
  · let gm : (Fin 3 → ℝ) → ℂ := (Lp.aestronglyMeasurable g).mk g; let invF : (Fin 3 → ℝ) → ℂ := fun r => if r ∈ S then (((rad r)⁻¹ : ℝ) : ℂ) * gm r else 0
    have hinvF_m : Measurable invF := Measurable.ite hSm ((Complex.continuous_ofReal.measurable.comp hrad_m.inv).mul (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable) measurable_const
    have hcancel : (fun r => (rad r : ℂ) * invF r) =ᵐ[νR] g := by
      filter_upwards [hρ_fin, hg, (Lp.aestronglyMeasurable g).ae_eq_mk] with r hlt hg0 hga
      by_cases hrS : r ∈ S
      · have hrp : 0 < rad r := Real.sqrt_pos.mpr (ENNReal.toReal_pos hrS hlt.ne)
        simp only [invF, hrS, ↓reduceIte]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hrp.ne', Complex.ofReal_one, one_mul]; exact hga.symm
      · simp [invF, hrS, hg0 hrS]
    have hmem_invF : MemLp invF 2 ν₀ := ⟨hinvF_m.aestronglyMeasurable, by rw [← hnorm_fwd_fn invF hinvF_m, eLpNorm_congr_ae hcancel]; exact Lp.eLpNorm_lt_top g⟩
    let f : Lp ℂ 2 ν₀ := hmem_invF.toLp invF; refine ⟨Φ (Ψ₁ f), Lp.ext ?_⟩
    have hfwd_eq := hfwd_ae (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable hinvF_m ((Lp.aestronglyMeasurable f).ae_eq_mk.symm.trans hmem_invF.coeFn_toLp)
    rw [show ι (Φ (Ψ₁ f)) = Ψ₂ f by simp [ι]]; filter_upwards [(hmem_fwd f).coeFn_toLp, hfwd_eq, hcancel] with r h1 h2 h3; change ((hmem_fwd f).toLp _) r = g r; rw [h1, h2, h3]
  · refine Lp.ext ?_; let f₁ := Ψ₁.symm (Φ.symm ⟨P.E s x.1, cyclicSubspace_pvm_invariant P.toMomentumPVM v hs x.2⟩); let f₂ := Ψ₁.symm (Φ.symm x)
    have h12 : (Lp.aestronglyMeasurable f₁).mk f₁ =ᵐ[ν₀] (ch ⁻¹' s).indicator ((Lp.aestronglyMeasurable f₂).mk f₂) := by
      filter_upwards [(Lp.aestronglyMeasurable f₁).ae_eq_mk, Lp.coeFn_compMeasurePreserving (Φ.symm ⟨P.E s x.1, _⟩) hmp_chart,
        hmp_chart.quasiMeasurePreserving.ae_eq_comp (hΦ_E s hs x), Lp.coeFn_compMeasurePreserving (Φ.symm x) hmp_chart, (Lp.aestronglyMeasurable f₂).ae_eq_mk] with r ha hb hc hd he
      simp only [Function.comp_apply] at hc; have hb' : f₁ r = (Φ.symm ⟨P.E s x.1, _⟩) (ch r) := hb; have hd' : f₂ r = (Φ.symm x) (ch r) := hd
      rw [← ha, hb', hc]; by_cases hr : r ∈ ch ⁻¹' s <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show ch r ∈ s from hr), ← hd', he]; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show ch r ∉ s from hr)]]
    have hfwd := hfwd_ae (Lp.aestronglyMeasurable f₁).stronglyMeasurable_mk.measurable ((Lp.aestronglyMeasurable f₂).stronglyMeasurable_mk.measurable.indicator (hch hs)) h12
    filter_upwards [(hmem_fwd f₁).coeFn_toLp, hfwd, indMulOp_coeFn (hch hs) (ι x), (hmem_fwd f₂).coeFn_toLp] with r ha hb hc hd
    change ((hmem_fwd f₁).toLp _) r = (indMulOp (E := ℂ) νR (ch ⁻¹' s) (ι x)) r; have hd' : (ι x) r = (rad r : ℂ) * (Lp.aestronglyMeasurable f₂).mk f₂ r := hd
    rw [ha, hb, hc]; by_cases hr : r ∈ ch ⁻¹' s <;> [rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr, hd']; rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr, mul_zero]]

private lemma exists_assemble_lp_l2_tm {μ : Measure (Fin 3 → ℝ)} (g : ℕ → Lp ℂ 2 μ) (hsum : Summable fun n => ‖g n‖ ^ 2) :
    ∃ φ : Lp L2Seq 2 μ, (∀ n : ℕ, ∀ᵐ r ∂μ, (φ r) n = g n r) ∧ ‖φ‖ ^ 2 = ∑' n, ‖g n‖ ^ 2 := by
  let gm : ℕ → (Fin 3 → ℝ) → ℂ := fun n => (Lp.aestronglyMeasurable (g n)).mk (g n)
  have hgm_m (n : ℕ) : Measurable (gm n) := (Lp.aestronglyMeasurable (g n)).stronglyMeasurable_mk.measurable
  have hgm_ae (n : ℕ) : g n =ᵐ[μ] gm n := (Lp.aestronglyMeasurable (g n)).ae_eq_mk
  let tot : (Fin 3 → ℝ) → ℝ≥0∞ := fun r => ∑' n, ENNReal.ofReal (‖gm n r‖ ^ 2)
  have htot_m : Measurable tot := Measurable.tsum fun n => ((hgm_m n).norm.pow_const 2).ennreal_ofReal
  have hint_tot : ∫⁻ r, tot r ∂μ = ENNReal.ofReal (∑' n, ‖g n‖ ^ 2) := by
    rw [lintegral_tsum fun n => ((hgm_m n).norm.pow_const 2).ennreal_ofReal.aemeasurable, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
    exact tsum_congr fun n => by rw [lp_norm_sq_eq_lintegral (g n)]; exact lintegral_congr_ae ((hgm_ae n).symm.mono fun r hr => by dsimp only; rw [hr])
  let Ssum : Set (Fin 3 → ℝ) := {r | tot r < ∞}; have hSsum_m : MeasurableSet Ssum := measurableSet_lt htot_m measurable_const
  have hSsum_ae : ∀ᵐ r ∂μ, r ∈ Ssum := ae_lt_top htot_m (hint_tot ▸ ENNReal.ofReal_lt_top).ne
  let F : (Fin 3 → ℝ) → L2Seq := fun r =>
    if h : r ∈ Ssum then ⟨fun n => gm n r, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using summable_of_ennreal_tsum_lt_top (fun _ => sq_nonneg _) h)⟩ else 0
  have hF_coord (n : ℕ) (r : Fin 3 → ℝ) : (F r) n = if r ∈ Ssum then gm n r else 0 := by dsimp only [F]; split_ifs with h <;> [rfl; simp]
  have hF_sm : StronglyMeasurable F := stronglyMeasurable_fiberHilb_of_coord ⊤ fun n : ℕ => by
    change Measurable fun r => (F r) n; simp_rw [hF_coord n]; exact Measurable.ite hSsum_m (hgm_m n) measurable_const
  have hF_el : eLpNorm F 2 μ = ENNReal.ofReal (Real.sqrt (∑' n, ‖g n‖ ^ 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
    have hlint : ∫⁻ r, ‖F r‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∑' n, ‖g n‖ ^ 2) := by
      rw [← hint_tot]; refine lintegral_congr_ae (hSsum_ae.mono fun r hr => ?_)
      dsimp only; rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), l2Seq_norm_sq_eq_tsum (F r)]
      exact tsum_congr fun n => by rw [hF_coord n r, if_pos hr]
    rw [hlint, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ => sq_nonneg _) (by norm_num), show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
  have hF_mem : MemLp F 2 μ := ⟨hF_sm.aestronglyMeasurable, by rw [hF_el]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hF_mem.toLp F, fun n => by filter_upwards [hF_mem.coeFn_toLp, hSsum_ae, hgm_ae n] with r h1 h2 h3; rw [h1, hF_coord n r, if_pos h2, h3],
    by rw [Lp.norm_toLp, hF_el, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]⟩

/-- Variable-rank `ℓ²`-embedding for any separable covariant system concentrated on `T_μ`. -/
theorem exists_tachyon_variable_rank_embedding [SeparableSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {μ : ℝ} (hμ : 0 < μ) (horb : P.E (momentumOrbit (tachyonicRep μ)) = 1) :
    ∃ (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n))
      (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 (tachyonR3Measure μ)) (W₀_inv : Lp L2Seq 2 (tachyonR3Measure μ) →L[ℂ] H),
      (∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) ∧ (∀ ψ, W₀_inv (W₀ ψ) = ψ) ∧
      (∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := L2Seq) (tachyonR3Measure μ) (tachyonChartR3 μ ⁻¹' s) ∘L W₀.toContinuousLinearMap) := by
  classical
  let νR := tachyonR3Measure μ; let ch := tachyonChartR3 μ; have hch := measurable_tachyonChartR3 μ
  obtain ⟨v, hsum⟩ := exists_orth_cyclic_decomp P.toMomentumPVM
  have : ∀ n, CompleteSpace (cyclicSubspace P.toMomentumPVM (v n)) := fun n => (isClosed_cyclicSubspace _ _).completeSpace_coe
  let E_sum : H ≃ₗᵢ[ℂ] lp (fun n => cyclicSubspace P.toMomentumPVM (v n)) 2 := hsum.linearIsometryEquiv
  choose S ι hSm hι_supp hι_surj hι_E using fun n => exists_tachyon_summand_embedding P hU_cont hμ horb (v n)
  have hW_ex (ψ : H) : ∃ φ : Lp L2Seq 2 νR, (∀ n : ℕ, ∀ᵐ r ∂νR, (φ r) n = (ι n (E_sum ψ n)) r) ∧ ‖φ‖ = ‖ψ‖ := by
    have hsm : Summable fun n => ‖ι n (E_sum ψ n)‖ ^ 2 := by
      simp_rw [(ι _).norm_map]; simpa using (lp.memℓp (E_sum ψ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    obtain ⟨φ, hφ_c, hφ_n⟩ := exists_assemble_lp_l2_tm (fun n => ι n (E_sum ψ n)) hsm
    refine ⟨φ, hφ_c, ?_⟩
    have hsq : ‖ψ‖ ^ 2 = ∑' n, ‖ι n (E_sum ψ n)‖ ^ 2 := by
      rw [← E_sum.norm_map ψ]; simp_rw [(ι _).norm_map]; simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (E_sum ψ)
    nlinarith [norm_nonneg φ, norm_nonneg ψ]
  choose Wfun hW_coord hW_norm using hW_ex
  let W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 νR :=
    { toLinearMap :=
        { toFun := Wfun
          map_add' := fun ψ₁ ψ₂ => Lp.ext (by
            filter_upwards [ae_all_iff.mpr fun n => hW_coord (ψ₁ + ψ₂) n, ae_all_iff.mpr fun n => hW_coord ψ₁ n, ae_all_iff.mpr fun n => hW_coord ψ₂ n,
              Lp.coeFn_add (Wfun ψ₁) (Wfun ψ₂), ae_all_iff.mpr fun n => Lp.coeFn_add (ι n (E_sum ψ₁ n)) (ι n (E_sum ψ₂ n))] with r h12 h1 h2 ha hb
            refine lp.ext (funext fun n => ?_); rw [h12 n, ha, Pi.add_apply, lp.coeFn_add, Pi.add_apply, h1 n, h2 n, ← Pi.add_apply, ← hb n]
            exact congr_arg (fun f : Lp ℂ 2 νR => f r) (by rw [map_add]; exact map_add (ι n) (E_sum ψ₁ n) (E_sum ψ₂ n)))
          map_smul' := fun c ψ => Lp.ext (by
            filter_upwards [ae_all_iff.mpr fun n => hW_coord (c • ψ) n, ae_all_iff.mpr fun n => hW_coord ψ n, Lp.coeFn_smul c (Wfun ψ),
              ae_all_iff.mpr fun n => Lp.coeFn_smul c (ι n (E_sum ψ n))] with r hc h1 hs1 hs2
            refine lp.ext (funext fun n => ?_); rw [hc n, RingHom.id_apply, hs1, Pi.smul_apply, lp.coeFn_smul, Pi.smul_apply, h1 n, ← Pi.smul_apply, ← hs2 n]
            exact congr_arg (fun f : Lp ℂ 2 νR => f r) (by rw [map_smul]; exact map_smul (ι n) c (E_sum ψ n))) }
      norm_map' := hW_norm }
  have hQ_surj (φ : Lp L2Seq 2 νR) : ∃ ψ : H, W₀ ψ = projSupportOp S hSm φ := by
    let Qφ := projSupportOp S hSm φ; let fn : ℕ → Lp ℂ 2 νR := fun n => constMulCLM νR (innerSL ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ))) Qφ
    have hfn_ae (n : ℕ) : fn n =ᵐ[νR] fun r => (Qφ r) n := (constMulCLM_coeFn νR _ Qφ).mono fun r hr => hr.trans (by simp [lp.inner_single_left])
    have hfn_supp (n : ℕ) : ∀ᵐ r ∂νR, r ∉ S n → fn n r = 0 := by filter_upwards [hfn_ae n, projSupportOp_coeFn S hSm φ] with r h1 h2 hrS; rw [h1, h2 n, if_neg hrS]
    choose xn hxn using fun n => hι_surj n (fn n) (hfn_supp n)
    have hxn_sum : Summable fun n => ‖xn n‖ ^ 2 := by
      have htot : ∑' n, ENNReal.ofReal (‖xn n‖ ^ 2) = ENNReal.ofReal (‖Qφ‖ ^ 2) := by
        have h1 : ∀ n, ENNReal.ofReal (‖xn n‖ ^ 2) = ∫⁻ r, ENNReal.ofReal (‖(Qφ r) n‖ ^ 2) ∂νR := fun n => by
          rw [← (ι n).norm_map (xn n), hxn n, lp_norm_sq_eq_lintegral]; exact lintegral_congr_ae ((hfn_ae n).mono fun r hr => by dsimp only; rw [hr])
        have hmeas (n : ℕ) : AEMeasurable (fun r => ENNReal.ofReal (‖(Qφ r) n‖ ^ 2)) νR :=
          (((Lp.aestronglyMeasurable (fn n)).norm.aemeasurable.pow_const 2).ennreal_ofReal).congr ((hfn_ae n).mono fun r hr => by dsimp only; rw [hr])
        simp_rw [h1]; rw [← lintegral_tsum hmeas, lp_norm_sq_eq_lintegral Qφ]; exact lintegral_congr_ae (ae_of_all _ fun r => (l2Seq_norm_sq_eq_tsum (Qφ r)).symm)
      exact summable_of_ennreal_tsum_lt_top (fun _ => sq_nonneg _) (htot ▸ ENNReal.ofReal_lt_top)
    let x : lp (fun n => cyclicSubspace P.toMomentumPVM (v n)) 2 := ⟨xn, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hxn_sum)⟩
    refine ⟨E_sum.symm x, Lp.ext ?_⟩; filter_upwards [ae_all_iff.mpr fun n => hW_coord (E_sum.symm x) n, ae_all_iff.mpr hfn_ae] with r h1 h2
    refine lp.ext (funext fun n => ?_); change (Wfun (E_sum.symm x) r) n = (Qφ r) n; rw [h1 n, E_sum.apply_symm_apply]; exact (congr_arg (fun f : Lp ℂ 2 νR => f r) (hxn n)).trans (h2 n)
  choose WinvFun hWinv_eq using hQ_surj
  let WinvLM : Lp L2Seq 2 νR →ₗ[ℂ] H :=
    { toFun := WinvFun
      map_add' := fun φ₁ φ₂ => W₀.injective (by rw [map_add, hWinv_eq, hWinv_eq, hWinv_eq, map_add])
      map_smul' := fun c φ => W₀.injective (by rw [RingHom.id_apply, map_smul, hWinv_eq, hWinv_eq, map_smul]) }
  let W₀_inv : Lp L2Seq 2 νR →L[ℂ] H := WinvLM.mkContinuous 1 fun φ => by rw [one_mul]; change ‖WinvFun φ‖ ≤ ‖φ‖; rw [← W₀.norm_map, hWinv_eq]; exact projSupportOp_norm_le S hSm φ
  have hQ_W (ψ : H) : projSupportOp S hSm (W₀ ψ) = W₀ ψ := Lp.ext (by
    filter_upwards [projSupportOp_coeFn S hSm (W₀ ψ), ae_all_iff.mpr fun n => hW_coord ψ n, ae_all_iff.mpr fun n => hι_supp n (E_sum ψ n)] with r h1 h2 h3
    refine lp.ext (funext fun n => ?_); rw [h1 n]; by_cases hr : r ∈ S n <;> [rw [if_pos hr]; (rw [if_neg hr]; change 0 = (Wfun ψ r) n; rw [h2 n, h3 n hr])])
  have hE_comp (s : Set Momentum) (hs : MeasurableSet s) (ψ : H) (n : ℕ) :
      E_sum (P.E s ψ) n = ⟨P.E s (E_sum ψ n).1, cyclicSubspace_pvm_invariant P.toMomentumPVM (v n) hs (E_sum ψ n).2⟩ := by
    have hsum1 := (P.E s).hasSum (hsum.hasSum_linearIsometryEquiv_symm (E_sum ψ)); rw [E_sum.symm_apply_apply] at hsum1
    let yk (k : ℕ) : cyclicSubspace P.toMomentumPVM (v k) := ⟨P.E s (E_sum ψ k).1, cyclicSubspace_pvm_invariant P.toMomentumPVM (v k) hs (E_sum ψ k).2⟩
    have hle (k : ℕ) : ‖yk k‖ ≤ ‖E_sum ψ k‖ := by
      let x : H := (E_sum ψ k).1; change ‖P.E s x‖ ≤ ‖x‖
      have hre := congr_arg Complex.re (by rw [← ContinuousLinearMap.adjoint_inner_right (P.E s), P.selfAdj hs, ← ContinuousLinearMap.comp_apply, P.idem hs] : ⟪P.E s x, P.E s x⟫_ℂ = ⟪x, P.E s x⟫_ℂ)
      simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hre
      nlinarith [hre.le.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm x (P.E s x))), norm_nonneg (P.E s x), norm_nonneg x]
    have hsm : Summable fun k => ‖yk k‖ ^ 2 :=
      (by simpa using (lp.memℓp (E_sum ψ)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) : Summable fun k => ‖E_sum ψ k‖ ^ 2).of_nonneg_of_le
        (fun _ => sq_nonneg _) (fun k => by nlinarith [hle k, norm_nonneg (E_sum ψ k), norm_nonneg (yk k)])
    let y : lp (fun k => cyclicSubspace P.toMomentumPVM (v k)) 2 := ⟨yk, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by simpa using hsm)⟩
    exact congr_arg (fun z : lp _ 2 => z n) (by rw [← (hsum.hasSum_linearIsometryEquiv_symm y).unique hsum1, E_sum.apply_symm_apply] : E_sum (P.E s ψ) = y)
  refine ⟨S, hSm, W₀, W₀_inv, hWinv_eq, fun ψ => W₀.injective ((hWinv_eq (W₀ ψ)).trans (hQ_W ψ)), fun s hs => ContinuousLinearMap.ext fun ψ => Lp.ext ?_⟩
  filter_upwards [ae_all_iff.mpr fun n => hW_coord (P.E s ψ) n, indMulOp_coeFn (hch hs) (W₀ ψ),
    ae_all_iff.mpr fun n => hW_coord ψ n, ae_all_iff.mpr fun n => indMulOp_coeFn (E := ℂ) (hch hs) (ι n (E_sum ψ n))] with r h1 h2 h3 h4
  refine lp.ext (funext fun n => ?_); change (Wfun (P.E s ψ) r) n = ((indMulOp (E := L2Seq) νR (ch ⁻¹' s) (W₀ ψ)) r) n
  rw [h1 n, hE_comp s hs ψ n, hι_E n s hs (E_sum ψ n), h4 n, h2]
  by_cases hr : r ∈ tachyonChartR3 μ ⁻¹' s
  · rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr]; exact (h3 n).symm
  · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr]; rfl

end TachyonicVarRank

end TachyonicMackey

end
end SymmetryPhysics.Spacetime.Wigner
