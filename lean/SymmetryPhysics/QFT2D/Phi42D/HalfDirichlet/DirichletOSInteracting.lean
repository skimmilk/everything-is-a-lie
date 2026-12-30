/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSHalfAction
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSPoly

/-!
# Interacting Continuum Half-Dirichlet `φ⁴₂` Osterwalder–Schrader Reflection Positivity

Proves exact Osterwalder–Schrader reflection positivity for the interacting continuum
Half-Dirichlet `φ⁴₂` measure `dirHDMeasure m hm L hL lam hlam` on every centered square
`dirSquare 0 (0, 0) L` (`m > 0`, `lam ≥ 0`, `L > 0`):

- `dirHDListSchwinger`: list-indexed continuum Half-Dirichlet Schwinger function on `dirSquare 0 (0, 0) L`.
- `dirHDOSBilinFun`: finite-volume continuum Half-Dirichlet OS bilinear pairing on `PosPolyR2`.
- `dirHD_os_reflection_positivity`: for every `m > 0`, `lam ≥ 0`, `L > 0`, and every positive-time
  field polynomial `P : PosPolyR2`, `0 ≤ dirHDOSBilinFun m hm lam hlam L hL P P`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- List-indexed continuum Half-Dirichlet Schwinger function on `dirSquare 0 (0, 0) L`. -/
def dirHDListSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (L : ℝ) (hL : 0 < L)
    (l : List TestFnR2) : ℝ :=
  dirHDSchwinger m hm lam hlam 0 (0, 0) L hL l.length (fun i => l.get i)

/-- Finite-volume continuum Half-Dirichlet OS bilinear pairing on `PosPolyR2` for `dirSquare 0 (0, 0) L`. -/
def dirHDOSBilinFun (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (L : ℝ) (hL : 0 < L)
    (P Q : PosPolyR2) : ℝ :=
  P.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * dirHDListSchwinger m hm lam hlam L hL ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)

/-- **Interacting Continuum Half-Dirichlet `φ⁴₂` Osterwalder–Schrader Reflection Positivity:**
for EVERY mass `m > 0`, EVERY coupling `lam ≥ 0`, EVERY side length `L > 0`, and EVERY
positive-time field polynomial `P : PosPolyR2`,
`0 ≤ dirHDOSBilinFun m hm lam hlam L hL P P`. -/
theorem dirHD_os_reflection_positivity (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (L : ℝ) (hL : 0 < L) (P : PosPolyR2) :
    0 ≤ dirHDOSBilinFun m hm lam hlam L hL P P := by
  have hLm : 0 < L * m := mul_pos hL hm
  have h2Lm : 0 < 2 * (L * m) := mul_pos zero_lt_two hLm
  let μ := gffMeasure (2 * (L * m)) h2Lm
  let φ_fn : TestFnR2 → GFFSample → ℝ := fun f => phiDirSquare m hm 0 (0, 0) L hL f
  let mon : List PosTestFnR2 → GFFSample → ℝ := fun l ω => (l.map fun f => φ_fn f.fn ω).prod
  let F : GFFSample → ℝ := fun ω => P.sum fun l c => c * mon l ω
  have hphi_in : ∀ f : PosTestFnR2, InDirPosTimeL2Closure (L * m) hLm (φ_fn f.fn) := fun f => by
    unfold φ_fn phiDirSquare phiDirUnit
    refine inDirPosTimeL2Closure_smul (L * m) hLm (L ^ 2)
      (dirWickPos_inDirPosTimeL2Closure (L * m) hLm (by omega : 1 ≤ 1)
        (measurable_dirPullback 0 (0, 0) L f.fn) (integrableOn_dirPullback 0 (0, 0) L f.fn).1
        (integrableOn_dirPullback 0 (0, 0) L f.fn).2 fun y _ hy => ?_)
    unfold dirPullback unitToDirSquare euclidIsom; simp only [rot2D_zero, add_zero]
    exact f.posSupp _ (by dsimp only; nlinarith)
  have hphi_mem : ∀ (f : TestFnR2) (q : ℝ≥0∞), q ≠ ∞ → MemLp (φ_fn f) q μ := fun f q hq =>
    (memLp_phiDirUnit_all (L * m) hLm _ _ _ q hq).const_mul (L ^ 2)
  have hmon_props : ∀ l : List PosTestFnR2,
      InDirPosTimeL2Closure (L * m) hLm (mon l) ∧ (∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (mon l) q μ) := fun l => by
    induction l with
    | nil =>
      refine ⟨inDirPosTimeL2Closure_of_trig (L * m) hLm (isDirPosTimeTrig_const (L * m) hLm 1),
        fun q _ => memLp_const (1 : ℝ)⟩
    | cons f rest ih =>
      have hrew : mon (f :: rest) = fun ω => φ_fn f.fn ω * mon rest ω := funext fun ω => by simp [mon]
      rw [hrew]
      exact ⟨inDirPosTimeL2Closure_mul_of_memLp_four (L * m) hLm (hphi_in f) ih.1 (hphi_mem f.fn 4 (by simp)) (ih.2 4 (by simp)),
        fun q hq => memLp_mul_of_all (hphi_mem f.fn) ih.2 q hq⟩
  have hF_props : InDirPosTimeL2Closure (L * m) hLm F ∧ (∀ q : ℝ≥0∞, q ≠ ∞ → MemLp F q μ) := by
    classical
    have hsum : ∀ s : Finset (List PosTestFnR2),
        InDirPosTimeL2Closure (L * m) hLm (fun ω => ∑ l ∈ s, P l * mon l ω) ∧
        (∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω => ∑ l ∈ s, P l * mon l ω) q μ) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨by simpa using inDirPosTimeL2Closure_of_trig (L * m) hLm (isDirPosTimeTrig_const (L * m) hLm 0),
          fun q _ => by simp only [Finset.sum_empty]; exact memLp_const (0 : ℝ)⟩
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨inDirPosTimeL2Closure_add (L * m) hLm (inDirPosTimeL2Closure_smul (L * m) hLm (P a) (hmon_props a).1) ih.1,
          fun q hq => ((hmon_props a).2 q hq).const_mul (P a) |>.add (ih.2 q hq)⟩
    exact hsum P.support
  let E : GFFSample → ℝ := fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionPosUnit (L * m) hLm ω)
  have hE_in : InDirPosTimeL2Closure (L * m) hLm E :=
    exp_neg_dirHDActionPosUnit_inDirPosTimeL2Closure (L * m) hLm (by positivity)
  have hE_mem4 : MemLp E 4 μ := by
    have hEm : Measurable E := Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionPosUnit (L * m) hLm))
    refine ⟨hEm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    have hi4 := (integrable_exp_neg_dirHDActionPosUnit (L * m) hLm (by positivity : 0 ≤ 4 * (L ^ 2 * lam))).1
    have heq : (fun ω => ‖E ω‖ₑ ^ (4 : ℝ≥0∞).toReal) = fun ω => ENNReal.ofReal (Real.exp (-(4 * (L ^ 2 * lam)) * dirHDActionPosUnit (L * m) hLm ω)) :=
      funext fun ω => by
        rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.enorm_eq_ofReal (Real.exp_pos _).le, ENNReal.rpow_natCast,
          ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hi4 (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hFE_in : InDirPosTimeL2Closure (L * m) hLm (fun ω => F ω * E ω) :=
    inDirPosTimeL2Closure_mul_of_memLp_four (L * m) hLm hF_props.1 hE_in (hF_props.2 4 (by simp)) hE_mem4
  have hpos_unnorm : 0 ≤ ∫ ω, F (dirTimeReflect ω) * F ω * Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂μ := by
    refine (free_dir_gff_os_reflection_positivity (L * m) hLm hFE_in).trans_eq (integral_congr_ae ?_)
    filter_upwards [dirHDActionUnit_ae_split (L * m) hLm] with ω hω
    dsimp only [E]; rw [hω, mul_add, Real.exp_add]; ring
  have hphi_tr : ∀ f : TestFnR2, (fun ω => φ_fn f (dirTimeReflect ω)) =ᵐ[μ] φ_fn f.reflect1 := fun f => by
    have hpull : ∀ y : ℝ × ℝ, dirPullback 0 (0, 0) L f (timeReflect y) = dirPullback 0 (0, 0) L f.reflect1 y := fun y => by
      unfold dirPullback unitToDirSquare euclidIsom timeReflect TestFnR2.reflect1
      simp only [rot2D_zero, add_zero]; exact congrArg f.toFun (Prod.ext (by ring) rfl)
    have hstep : ∀ K ω, dirWick (L * m) K 1 (dirPullback 0 (0, 0) L f) (dirTimeReflect ω) =
        dirWick (L * m) K 1 (dirPullback 0 (0, 0) L f.reflect1) ω := fun K ω => by
      rw [dirWick_comp_timeReflect (L * m) K 1 (integrableOn_dirPullback 0 (0, 0) L f).1 ω]
      unfold dirWick; exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [hpull y])
    exact (dirWickLimitRep_comp_mp (L * m) hLm (by omega : 1 ≤ 1) dirTimeReflect (measurePreserving_dirTimeReflect (L * m) hLm)
      (measurable_dirPullback 0 (0, 0) L f) (measurable_dirPullback 0 (0, 0) L f.reflect1)
      (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f.reflect1).1
      (integrableOn_dirPullback 0 (0, 0) L f).2 (integrableOn_dirPullback 0 (0, 0) L f.reflect1).2 hstep).mono fun ω hω => by
        dsimp only at hω ⊢; unfold φ_fn phiDirSquare phiDirUnit; rw [hω]
  have hmon_tr : ∀ l : List PosTestFnR2,
      (fun ω => mon l (dirTimeReflect ω)) =ᵐ[μ] fun ω => ((l.map fun f => f.fn.reflect1).map fun g => φ_fn g ω).prod := fun l => by
    induction l with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons f rest ih =>
      filter_upwards [hphi_tr f.fn, ih] with ω hf hr
      dsimp only [mon] at hr ⊢; simp only [List.map_cons, List.prod_cons]; rw [hf, hr]
  have hlist_prod : ∀ (L : List TestFnR2) (ω : GFFSample),
      (L.map fun g => φ_fn g ω).prod = ∏ i : Fin L.length, φ_fn (L.get i) ω := fun L ω => by
    induction L with
    | nil => simp
    | cons a rest ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact (Fin.prod_univ_succ (f := fun i : Fin (rest.length + 1) => φ_fn ((a :: rest).get i) ω)).symm
  have hpair_eq : ∀ l₁ l₂ : List PosTestFnR2,
      ∫ ω, ((l₁.map fun f => f.fn.reflect1).map fun g => φ_fn g ω).prod * mon l₂ ω *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂μ =
      dirHDPartition m hm L hL lam *
        dirHDListSchwinger m hm lam hlam L hL ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := fun l₁ l₂ => by
    let L12 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
    have hprod_eq : ∀ ω, ((l₁.map fun f => f.fn.reflect1).map fun g => φ_fn g ω).prod * mon l₂ ω =
        ∏ i : Fin L12.length, φ_fn (L12.get i) ω := fun ω => by
      rw [← hlist_prod L12 ω]; simp [L12, mon, List.map_append, List.map_map, Function.comp_def]
    unfold dirHDListSchwinger dirHDSchwinger
    rw [integral_dirHDMeasure_eq m hm L hL hlam, ← mul_assoc, mul_inv_cancel₀ (dirHDPartition_pos m hm L hL hlam).ne', one_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hprod_eq ω, mul_comm])
  have hE2_mem : MemLp (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) 2 μ := by
    have hm_e : Measurable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))
    refine (memLp_two_iff_integrable_sq hm_e.aestronglyMeasurable).mpr ?_
    exact (integrable_exp_neg_dirHDActionUnit (L * m) hLm (by positivity : 0 ≤ 2 * (L ^ 2 * lam))).1.congr
      (Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
  have hterm_int : ∀ l₁ l₂ : List PosTestFnR2,
      Integrable (fun ω => (P l₁ * mon l₁ (dirTimeReflect ω)) * (P l₂ * mon l₂ ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) μ := fun l₁ l₂ => by
    have h1 := ((hmon_props l₁).2 4 (by simp)).comp_measurePreserving (measurePreserving_dirTimeReflect (L * m) hLm) |>.const_mul (P l₁)
    have h2 := ((hmon_props l₂).2 4 (by simp)).const_mul (P l₂)
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    have : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
    exact (h2.mul' h1 (r := 2)).integrable_mul hE2_mem
  have htotal : ∫ ω, F (dirTimeReflect ω) * F ω * Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) ∂μ =
      dirHDPartition m hm L hL lam * dirHDOSBilinFun m hm lam hlam L hL P P := by
    have hexpand : ∀ ω, F (dirTimeReflect ω) * F ω * Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) =
        ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support,
          (P l₁ * mon l₁ (dirTimeReflect ω)) * (P l₂ * mon l₂ ω) * Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) := fun ω => by
      dsimp only [F, Finsupp.sum]
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    simp_rw [hexpand]
    rw [integral_finsetSum P.support fun l₁ _ => integrable_finsetSum P.support fun l₂ _ => hterm_int l₁ l₂]
    unfold dirHDOSBilinFun Finsupp.sum; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [integral_finsetSum P.support fun l₂ _ => hterm_int l₁ l₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    have hae : (fun ω => (P l₁ * mon l₁ (dirTimeReflect ω)) * (P l₂ * mon l₂ ω) *
        Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) =ᵐ[μ]
        fun ω => (P l₁ * P l₂) * (((l₁.map fun f => f.fn.reflect1).map fun g => φ_fn g ω).prod * mon l₂ ω *
          Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω)) :=
      (hmon_tr l₁).mono fun ω h1 => by dsimp only at h1 ⊢; rw [h1]; ring
    rw [integral_congr_ae hae, integral_const_mul, hpair_eq l₁ l₂]; ring
  rw [htotal] at hpos_unnorm
  exact nonneg_of_mul_nonneg_right hpos_unnorm (dirHDPartition_pos m hm L hL hlam)

end

end SymmetryPhysics.QFT2D.Phi42D
