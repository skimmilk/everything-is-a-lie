/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDLimitAndSO2

/-!
# Continuum Half-Dirichlet `φ⁴₂` Symmetries, GKS-I Positivity, and Multilinear `L^∞` Bounds

Establishes the foundational analytical and algebraic properties of `dirHDInfSchwinger`
(parameterized explicitly by `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`):

1. **Time Reflection and Homogeneity (`dirHDSchwinger_reflect1`, `dirHDInfSchwinger_reflect1`,
   `dirHDSchwinger_update_smul`, `dirHDInfSchwinger_update_smul`, `dirHDInfSchwinger_update_add`):**
   exact time-reflection invariance via `dirTimeReflect` and exact multilinearity in each slot.
2. **GKS-I Nonnegativity (`dirHDInfSchwinger_nonneg_of_nonneg`):**
   derived purely from `hMB` by comparing against a unit square disjoint from `supp (f 0)`.
3. **Exact Multilinear `L^∞` Bound & Equicontinuity (`dirHDInfSchwinger_abs_le_prod_supNorm`,
   `dirHDInfSchwinger_sub_abs_le`):**
   proves `|dirHDInfSchwinger n f| ≤ (∏ i, (f i).supNorm) * dirHDInfSchwinger n (fun _ => smoothBumpR2 R)`
   and its telescoping equicontinuity consequence purely from `hMB`, with no extra hypothesis.
4. **List-Indexed Symmetries & OS Bilinear Pairing Properties (`dirHDInfListSchwinger_*`,
   `dirHDInfOSBilinFun_*`, `dirHDInfOSBilinForm`):**
   packages `dirHDInf_os_reflection_positivity` into `OSBilinearForm PosPolyR2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Time Reflection and Multilinearity -/

theorem phiDirSquare_dirTimeReflect_ae (m : ℝ) (hm : 0 < m) (L : ℝ) (hL : 0 < L) (f : TestFnR2) :
    (fun ω => phiDirSquare m hm 0 (0, 0) L hL f (dirTimeReflect ω)) =ᵐ[gffMeasure (2 * (L * m)) (by positivity)]
      phiDirSquare m hm 0 (0, 0) L hL f.reflect1 := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hstep : ∀ K ω, dirWick (L * m) K 1 (dirPullback 0 (0, 0) L f) (dirTimeReflect ω) =
      dirWick (L * m) K 1 (dirPullback 0 (0, 0) L f.reflect1) ω := fun K ω => by
    rw [dirWick_comp_timeReflect (L * m) K 1 (integrableOn_dirPullback 0 (0, 0) L f).1 ω]
    unfold dirWick
    exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only; rw [dirPullback_reflect1 L f y])
  exact (dirWickLimitRep_comp_mp (L * m) hLm (by omega : 1 ≤ 1) dirTimeReflect
    (measurePreserving_dirTimeReflect (L * m) hLm)
    (measurable_dirPullback 0 (0, 0) L f) (measurable_dirPullback 0 (0, 0) L f.reflect1)
    (integrableOn_dirPullback 0 (0, 0) L f).1 (integrableOn_dirPullback 0 (0, 0) L f.reflect1).1
    (integrableOn_dirPullback 0 (0, 0) L f).2 (integrableOn_dirPullback 0 (0, 0) L f.reflect1).2 hstep).mono
    fun ω hω => by dsimp only at hω ⊢; unfold phiDirSquare phiDirUnit; rw [hω]

/-- Exact time-reflection invariance of finite-volume `dirHDSchwinger` on `dirSquare 0 (0, 0) L`. -/
theorem dirHDSchwinger_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (L : ℝ) (hL : 0 < L) {n : ℕ} (f : Fin n → TestFnR2) :
    dirHDSchwinger m hm lam hlam 0 (0, 0) L hL n (fun i => (f i).reflect1) =
      dirHDSchwinger m hm lam hlam 0 (0, 0) L hL n f := by
  have hLm : 0 < L * m := mul_pos hL hm
  let μ := gffMeasure (2 * (L * m)) (by positivity)
  have hT := measurePreserving_dirTimeReflect (L * m) hLm
  unfold dirHDSchwinger
  rw [integral_dirHDMeasure_eq, integral_dirHDMeasure_eq]; congr 1
  have hcomp : ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm (dirTimeReflect ω)) *
        (∏ i : Fin n, phiDirSquare m hm 0 (0, 0) L hL (f i) (dirTimeReflect ω)) ∂μ =
      ∫ ω, Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
        (∏ i : Fin n, phiDirSquare m hm 0 (0, 0) L hL (f i) ω) ∂μ := by
    have hmeas : AEStronglyMeasurable (fun ω => Real.exp (-(L ^ 2 * lam) * dirHDActionUnit (L * m) hLm ω) *
        ∏ i : Fin n, phiDirSquare m hm 0 (0, 0) L hL (f i) ω) μ :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (L * m) hLm))).mul
        (Finset.measurable_prod Finset.univ fun i _ => measurable_phiDirSquare m hm 0 (0, 0) L hL (f i))).aestronglyMeasurable
    have h := integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hmeas)
    rw [hT.map_eq] at h; exact h.symm
  rw [← hcomp]; refine integral_congr_ae ?_
  filter_upwards [dirHDActionUnit_comp_timeReflect (L * m) hLm,
    ae_all_iff.mpr fun i => phiDirSquare_dirTimeReflect_ae m hm L hL (f i)] with ω hVω hφω
  rw [hVω]; congr 1; exact Finset.prod_congr rfl fun i _ => (hφω i).symm

/-- Exact time-reflection invariance of `dirHDInfSchwinger` under `DirichletHDMonotoneAndBounded`. -/
theorem dirHDInfSchwinger_reflect1 {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {n : ℕ} (f : Fin n → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (fun i => (f i).reflect1) =
      dirHDInfSchwinger m hm lam hlam n f := by
  have hsq : ∀ k : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((k : ℝ) + 1)) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (fun i => (f i).reflect1)
  have h2 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n f
  have heq : (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (fun i => (f i).reflect1)) =
      fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n f := funext fun k => by
    rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
    exact dirHDSchwinger_reflect1 m hm lam hlam ((k : ℝ) + 1) (by positivity) f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem phiDirSquare_smul_ae (m : ℝ) (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L)
    (c : ℝ) (f : TestFnR2) :
    phiDirSquare m hm θ a L hL (c • f) =ᵐ[gffMeasure (2 * (L * m)) (by positivity)]
      fun ω => c * phiDirSquare m hm θ a L hL f ω := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hLp : dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L (c • f))
        (integrableOn_dirPullback θ a L (c • f)).1 (integrableOn_dirPullback θ a L (c • f)).2 =
      c • dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f)
        (integrableOn_dirPullback θ a L f).1 (integrableOn_dirPullback θ a L f).2 := by
    refine tendsto_nhds_unique (tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) _ _ _)
      (((tendsto_dirWickLp (L * m) hLm (by omega : 1 ≤ 1) _ _ _).const_smul c).congr fun K => ?_)
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (dirWickLp (L * m) hLm K 1 (integrableOn_dirPullback θ a L f).1),
      MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L (c • f)).1 2 (by simp)),
      MemLp.coeFn_toLp (memLp_dirWick (L * m) hLm K 1 (integrableOn_dirPullback θ a L f).1 2 (by simp))] with ω hsmul hcf hf
    dsimp only [dirWickLp] at hsmul hcf hf ⊢
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hf, hcf]
    unfold dirWick; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [dirPullback, wickPoly_one]; ring)
  filter_upwards [dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L (c • f)) _ _,
    dirWickLimitRep_ae_eq (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f) _ _,
    Lp.coeFn_smul c (dirWickLimit (L * m) hLm (by omega : 1 ≤ 1) (measurable_dirPullback θ a L f) _ _)] with ω h1 h2 h3
  unfold phiDirSquare phiDirUnit; rw [h1, hLp, h3, Pi.smul_apply, smul_eq_mul, ← h2]; ring

theorem dirHDSchwinger_update_smul (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (L : ℝ) (hL : 0 < L) {n : ℕ} (f : Fin n → TestFnR2)
    (i₀ : Fin n) (c : ℝ) (g : TestFnR2) :
    dirHDSchwinger m hm lam hlam θ a L hL n (Function.update f i₀ (c • g)) =
      c * dirHDSchwinger m hm lam hlam θ a L hL n (Function.update f i₀ g) := by
  unfold dirHDSchwinger; rw [← integral_const_mul]
  refine integral_congr_ae (ae_dirHD_of_ae_gff m hm L hL hlam
    ((phiDirSquare_smul_ae m hm θ a L hL c g).mono fun ω hω => ?_))
  have hsplit : ∀ u : TestFnR2, ∏ i : Fin n, phiDirSquare m hm θ a L hL (Function.update f i₀ u i) ω =
      phiDirSquare m hm θ a L hL u ω * ∏ i ∈ Finset.univ.erase i₀, phiDirSquare m hm θ a L hL (f i) ω := fun u => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
    congr 1; exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  dsimp only at hω ⊢; rw [hsplit (c • g), hsplit g, hω]; ring

/-- Exact scalar homogeneity in slot `i₀` for `dirHDInfSchwinger` under `DirichletHDMonotoneAndBounded`. -/
theorem dirHDInfSchwinger_update_smul {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (c : ℝ) (g : TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ (c • g)) =
      c * dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ g) := by
  have hsq : ∀ k : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((k : ℝ) + 1)) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (Function.update f i₀ (c • g))
  have h2 := (dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (Function.update f i₀ g)).const_mul c
  have heq : (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (Function.update f i₀ (c • g))) =
      fun k : ℕ => c * dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (Function.update f i₀ g) :=
    funext fun k => by
      rw [dirHDSchwingerSet_dirSquare, dirHDSchwingerSet_dirSquare]
      exact dirHDSchwinger_update_smul m hm lam hlam 0 (0, 0) ((k : ℝ) + 1) (by positivity) f i₀ c g
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem dirHDInfSchwinger_update_add {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (g h : TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ (g + h)) =
      dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ g) +
        dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ h) := by
  have h0 : g + h = g - (-h) := by ext x; simp
  have hneg : -h = (-1 : ℝ) • h := by ext x; simp
  rw [h0, dirHDInfSchwinger_update_sub hMB, hneg, dirHDInfSchwinger_update_smul hMB]; ring

/-! ### 2. GKS-I Nonnegativity and Exact Multilinear `L^∞` Equicontinuity -/

/-- **GKS-I Nonnegativity on `dirHDInfSchwinger`:**
under `DirichletHDMonotoneAndBounded`, `0 ≤ dirHDInfSchwinger m hm lam hlam n f` for every `n : ℕ`
and every nonnegative `f : Fin n → TestFnR2`, obtained by comparing against a unit square disjoint
from `supp (f 0)`. -/
theorem dirHDInfSchwinger_nonneg_of_nonneg {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i x, 0 ≤ (f i).toFun x) :
    0 ≤ dirHDInfSchwinger m hm lam hlam n f := by
  cases n with
  | zero => rw [dirHDInfSchwinger_zero hMB]; exact zero_le_one
  | succ d =>
    let R₀ : ℕ := (f 0).suppRadius
    let a : ℝ × ℝ := ((R₀ : ℝ) + 2, 0)
    let Ω₀ : Set (ℝ × ℝ) := dirSquare 0 a 1
    have hΩ₀_sq : IsDirSquare Ω₀ := ⟨0, a, 1, zero_lt_one, rfl⟩
    have hpull0 : ∀ y ∈ unitSquare, dirPullback 0 a 1 (f 0) y = 0 := fun y hy => by
      unfold dirPullback unitToDirSquare euclidIsom
      simp only [rot2D_zero, one_mul, a]
      refine (f 0).eq_zero_of_suppRadius_le ?_
      have h1 : (R₀ : ℝ) ≤ (y.1 - 1 / 2) + ((R₀ : ℝ) + 2) := by linarith [hy.1.1]
      exact (h1.trans (le_abs_self _)).trans (le_max_left _ _)
    have hW0 : ∀ K ω, dirWick (1 * m) K 1 (dirPullback 0 a 1 (f 0)) ω = 0 := fun K ω => by
      unfold dirWick
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => by rw [hpull0 y hy, mul_zero]
    have hphi0 : phiDirSquare m hm 0 a 1 zero_lt_one (f 0) =ᵐ[gffMeasure (2 * (1 * m)) (by positivity)] 0 := by
      have hLp0 : dirWickLimit (1 * m) (mul_pos zero_lt_one hm) (by omega : 1 ≤ 1)
            (measurable_dirPullback 0 a 1 (f 0)) (integrableOn_dirPullback 0 a 1 (f 0)).1
            (integrableOn_dirPullback 0 a 1 (f 0)).2 = 0 := by
        refine tendsto_nhds_unique (tendsto_dirWickLp (1 * m) (mul_pos zero_lt_one hm) (by omega : 1 ≤ 1) _ _ _)
          (tendsto_const_nhds.congr fun K => (Lp.ext ?_).symm)
        filter_upwards [MemLp.coeFn_toLp (memLp_dirWick (1 * m) (mul_pos zero_lt_one hm) K 1
          (integrableOn_dirPullback 0 a 1 (f 0)).1 2 (by simp)), Lp.coeFn_zero ℝ 2 (gffMeasure (2 * (1 * m)) (by positivity))]
          with ω h1 h2
        dsimp only [dirWickLp] at h1 ⊢; rw [h1, h2, Pi.zero_apply]; exact hW0 K ω
      filter_upwards [dirWickLimitRep_ae_eq (1 * m) (mul_pos zero_lt_one hm) (by omega : 1 ≤ 1)
          (measurable_dirPullback 0 a 1 (f 0)) _ _,
        Lp.coeFn_zero ℝ 2 (gffMeasure (2 * (1 * m)) (by positivity))] with ω h1 h2
      unfold phiDirSquare phiDirUnit; rw [h1, hLp0, h2, Pi.zero_apply, mul_zero]
    have hS0 : dirHDSchwingerSet m hm lam hlam Ω₀ (d + 1) f = 0 := by
      rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 a 1 zero_lt_one]; unfold dirHDSchwinger
      refine integral_eq_zero_of_ae (ae_dirHD_of_ae_gff m hm 1 zero_lt_one hlam (hphi0.mono fun ω hω => ?_))
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d + 1))) hω
    have hlim := dirHDInfSchwinger_tendsto_of_cofinal hMB
      (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) (d + 1) f
    refine ge_of_tendsto hlim ((eventually_ge_atTop (2 * R₀ + 6)).mono fun k hk => ?_)
    calc (0 : ℝ) = dirHDSchwingerSet m hm lam hlam Ω₀ (d + 1) f := hS0.symm
      _ ≤ dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) (d + 1) f := by
          refine hMB.monotone_nonneg hΩ₀_sq ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩ ?_ f hf
          rintro x ⟨z, hz, rfl⟩
          refine ⟨(z.1 + a.1, z.2 + a.2), ?_, by unfold euclidIsom; simp [rot2D_zero]⟩
          have hkR : (2 * (R₀ : ℝ) + 6) ≤ (k : ℝ) := by exact_mod_cast hk
          dsimp only [centeredOpenSquare, Set.mem_prod, Set.mem_Ioo, a] at hz ⊢
          exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

private lemma abs_dirHDInfSchwinger_le_aux {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (R : ℕ) {n : ℕ} :
    ∀ (r : ℕ) (f : Fin n → TestFnR2),
      (∀ i : Fin n, i.val < r → (f i).SupportedIn R) →
      (∀ i : Fin n, r ≤ i.val → ∀ x, 0 ≤ (f i).toFun x) →
      |dirHDInfSchwinger m hm lam hlam n f| ≤
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i).supNorm) *
          dirHDInfSchwinger m hm lam hlam n (fun i => if i.val < r then TestFnR2.smoothBumpR2 R else f i) := by
  let χ := TestFnR2.smoothBumpR2 R
  intro r; induction r with
  | zero =>
    intro f _ hfnn
    have hnn := dirHDInfSchwinger_nonneg_of_nonneg hMB f (fun i => hfnn i (Nat.zero_le _))
    simp [abs_of_nonneg hnn]
  | succ r ih =>
    intro f hsupp hfnn
    by_cases hrn : r < n
    · let i₀ : Fin n := ⟨r, hrn⟩
      let c : ℝ := (f i₀).supNorm
      let u : TestFnR2 := (1 / 2 : ℝ) • (c • χ + f i₀)
      let v : TestFnR2 := (1 / 2 : ℝ) • (c • χ - f i₀)
      have hpm : ∀ (sgn : ℝ), |sgn| = 1 → ∀ x, 0 ≤ c * χ.toFun x + sgn * (f i₀).toFun x := fun sgn hsgn x => by
        by_cases hx : |x.1| ≤ (R : ℝ) ∧ |x.2| ≤ (R : ℝ)
        · rw [TestFnR2.smoothBumpR2_eq_one R hx.1 hx.2, mul_one]
          have h1 : |sgn * (f i₀).toFun x| ≤ c := by rw [abs_mul, hsgn, one_mul]; exact (f i₀).abs_le_supNorm x
          linarith [(abs_le.mp h1).1]
        · have hf0 : (f i₀).toFun x = 0 := by
            refine hsupp i₀ (show i₀.val < r + 1 by simp [i₀]) x ?_
            by_cases h1 : |x.1| ≤ (R : ℝ)
            · have h2 : (R : ℝ) < |x.2| := lt_of_not_ge fun hle => hx ⟨h1, hle⟩
              rcases lt_or_ge x.2 0 with hlt | hge
              · exact Or.inr (Or.inr (Or.inl (by rw [abs_of_neg hlt] at h2; linarith)))
              · exact Or.inr (Or.inr (Or.inr (by rw [abs_of_nonneg hge] at h2; linarith)))
            · have h1' : (R : ℝ) < |x.1| := lt_of_not_ge h1
              rcases lt_or_ge x.1 0 with hlt | hge
              · exact Or.inl (by rw [abs_of_neg hlt] at h1'; linarith)
              · exact Or.inr (Or.inl (by rw [abs_of_nonneg hge] at h1'; linarith))
          rw [hf0, mul_zero, add_zero]
          exact mul_nonneg (f i₀).supNorm_nonneg (TestFnR2.smoothBumpR2_nonneg R x)
      have hu_nn : ∀ x, 0 ≤ u.toFun x := fun x => by
        dsimp only [u]; simp only [TestFnR2.smul_toFun, TestFnR2.add_toFun]; linarith [hpm 1 (by simp) x]
      have hv_nn : ∀ x, 0 ≤ v.toFun x := fun x => by
        dsimp only [v]; simp only [TestFnR2.smul_toFun, TestFnR2.sub_toFun]; linarith [hpm (-1) (by simp) x]
      have huv_sub : u - v = f i₀ := by ext x; simp only [u, v, TestFnR2.sub_toFun, TestFnR2.smul_toFun, TestFnR2.add_toFun]; ring
      have huv_add : u + v = c • χ := by ext x; simp only [u, v, TestFnR2.add_toFun, TestFnR2.smul_toFun, TestFnR2.sub_toFun]; ring
      have hf_eq : f = Function.update f i₀ (u - v) := by
        funext i; by_cases hi : i = i₀
        · subst hi; rw [Function.update_self, huv_sub]
        · rw [Function.update_of_ne hi]
      have hcond_supp : ∀ w : TestFnR2, ∀ i : Fin n, i.val < r → (Function.update f i₀ w i).SupportedIn R :=
        fun w i hi => by
          have hne : i ≠ i₀ := fun h => by rw [h] at hi; exact lt_irrefl r hi
          rw [Function.update_of_ne hne]; exact hsupp i (by omega)
      have hcond_nn : ∀ w : TestFnR2, (∀ x, 0 ≤ w.toFun x) →
          ∀ i : Fin n, r ≤ i.val → ∀ x, 0 ≤ (Function.update f i₀ w i).toFun x := fun w hw i hi x => by
        by_cases hEq : i = i₀
        · subst hEq; rw [Function.update_self]; exact hw x
        · rw [Function.update_of_ne hEq]; exact hfnn i (by have : i.val ≠ r := fun hv => hEq (Fin.ext hv); omega) x
      have hbu := ih (Function.update f i₀ u) (hcond_supp u) (hcond_nn u hu_nn)
      have hbv := ih (Function.update f i₀ v) (hcond_supp v) (hcond_nn v hv_nn)
      let g₀ : Fin n → TestFnR2 := fun i => if i.val < r then χ else f i
      have hupd_eq : ∀ w : TestFnR2, (fun i : Fin n => if i.val < r then χ else Function.update f i₀ w i) =
          Function.update g₀ i₀ w := fun w => funext fun i => by
        by_cases hEq : i = i₀
        · subst hEq; simp [i₀, Function.update_self]
        · simp [g₀, Function.update_of_ne hEq]
      have hprod_eq : ∀ w : TestFnR2,
          (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (Function.update f i₀ w i).supNorm) =
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i).supNorm := fun w =>
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ i₀ := fun h => by rw [h] at hi; simp [i₀] at hi
          rw [Function.update_of_ne hne]
      rw [hupd_eq u, hprod_eq u] at hbu; rw [hupd_eq v, hprod_eq v] at hbv
      have hS_sub : dirHDInfSchwinger m hm lam hlam n f =
          dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ u) -
            dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ v) := by
        conv_lhs => rw [hf_eq]
        exact dirHDInfSchwinger_update_sub hMB f i₀ u v
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < r + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin n => i.val < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin n => i.val < r) := by simp [i₀]
      have hg_next : Function.update g₀ i₀ χ = fun i : Fin n => if i.val < r + 1 then χ else f i := funext fun i => by
        by_cases hEq : i = i₀
        · subst hEq; simp [i₀]
        · have hne : i.val ≠ r := fun hv => hEq (Fin.ext hv)
          rw [Function.update_of_ne hEq]; dsimp only [g₀]
          by_cases hlt : i.val < r
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      calc |dirHDInfSchwinger m hm lam hlam n f|
          = |dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ u) -
              dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ v)| := by rw [hS_sub]
        _ ≤ |dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ u)| +
              |dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ v)| := abs_sub _ _
        _ ≤ (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i).supNorm) *
              dirHDInfSchwinger m hm lam hlam n (Function.update g₀ i₀ u) +
            (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i).supNorm) *
              dirHDInfSchwinger m hm lam hlam n (Function.update g₀ i₀ v) := add_le_add hbu hbv
        _ = (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i).supNorm) *
              dirHDInfSchwinger m hm lam hlam n (Function.update g₀ i₀ (u + v)) := by
            rw [← mul_add, ← dirHDInfSchwinger_update_add hMB g₀ i₀ u v]
        _ = (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r + 1), (f i).supNorm) *
              dirHDInfSchwinger m hm lam hlam n (fun i => if i.val < r + 1 then χ else f i) := by
            rw [huv_add, dirHDInfSchwinger_update_smul hMB g₀ i₀ c χ, hg_next, hfilt, Finset.prod_insert hnotmem]
            dsimp only [c]; ring
    · have hfilt : Finset.univ.filter (fun i : Fin n => i.val < r + 1) =
          Finset.univ.filter (fun i : Fin n => i.val < r) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.isLt; omega
      have hfn : (fun i : Fin n => if i.val < r + 1 then χ else f i) =
          fun i : Fin n => if i.val < r then χ else f i := funext fun i => by
        have := i.isLt; rw [if_pos (by omega), if_pos (by omega)]
      rw [hfilt, hfn]
      exact ih f (fun i hi => hsupp i (by omega)) (fun i hi => absurd hi (by have := i.isLt; omega))

/-- **Exact Multilinear `L^∞` Bound on `dirHDInfSchwinger`:**
under `DirichletHDMonotoneAndBounded`, for every `R : ℕ`, `n : ℕ`, and `f : Fin n → TestFnR2`
supported in `[-R, R]²`,
`|dirHDInfSchwinger m hm lam hlam n f| ≤ (∏ i, (f i).supNorm) * dirHDInfSchwinger m hm lam hlam n (fun _ => smoothBumpR2 R)`. -/
theorem dirHDInfSchwinger_abs_le_prod_supNorm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {R n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) :
    |dirHDInfSchwinger m hm lam hlam n f| ≤
      (∏ i : Fin n, (f i).supNorm) * dirHDInfSchwinger m hm lam hlam n (fun _ => TestFnR2.smoothBumpR2 R) := by
  have h := abs_dirHDInfSchwinger_le_aux hMB R n f (fun i _ => hf i) (fun i hi => absurd hi (not_le.mpr i.isLt))
  have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  have hif : (fun i : Fin n => if i.val < n then TestFnR2.smoothBumpR2 R else f i) =
      fun _ => TestFnR2.smoothBumpR2 R := funext fun i => if_pos i.isLt
  rwa [hfilt, hif] at h

/-- **Multilinear `L^∞` Equicontinuity Bound on `dirHDInfSchwinger`:**
under `DirichletHDMonotoneAndBounded`, telescoping across the `n` slots yields
`|S_∞^{HD}(f) - S_∞^{HD}(g)| ≤ S_∞^{HD}(χ_R, …, χ_R) * M^(n - 1) * ∑ i, ‖f_i - g_i‖_∞`. -/
theorem dirHDInfSchwinger_sub_abs_le {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {R n : ℕ}
    (f g : Fin n → TestFnR2) (hf : ∀ i, (f i).SupportedIn R) (hg : ∀ i, (g i).SupportedIn R)
    {M : ℝ} (_hM : 0 ≤ M) (hfM : ∀ i, (f i).supNorm ≤ M) (hgM : ∀ i, (g i).supNorm ≤ M) :
    |dirHDInfSchwinger m hm lam hlam n f - dirHDInfSchwinger m hm lam hlam n g| ≤
      dirHDInfSchwinger m hm lam hlam n (fun _ => TestFnR2.smoothBumpR2 R) *
        M ^ (n - 1) * ∑ i : Fin n, (f i - g i).supNorm := by
  let χ := TestFnR2.smoothBumpR2 R
  have hχ_nn : 0 ≤ dirHDInfSchwinger m hm lam hlam n (fun _ => χ) :=
    dirHDInfSchwinger_nonneg_of_nonneg hMB _ fun _ x => TestFnR2.smoothBumpR2_nonneg R x
  let h : ℕ → Fin n → TestFnR2 := fun k i => if i.val < k then g i else f i
  have h0 : h 0 = f := funext fun i => by simp [h]
  have hn : h n = g := funext fun i => by simp [h, i.isLt]
  have htele : ∀ r : ℕ, r ≤ n →
      |dirHDInfSchwinger m hm lam hlam n (h 0) - dirHDInfSchwinger m hm lam hlam n (h r)| ≤
        dirHDInfSchwinger m hm lam hlam n (fun _ => χ) * M ^ (n - 1) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < r), (f i - g i).supNorm := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hrn
      let i₀ : Fin n := ⟨r, by omega⟩
      let d_fn : Fin n → TestFnR2 := Function.update (h (r + 1)) i₀ (f i₀ - g i₀)
      have hr_eq : h r = Function.update (h (r + 1)) i₀ (f i₀) := funext fun i => by
        by_cases hEq : i = i₀
        · subst hEq; simp [h, i₀]
        · have hne : i.val ≠ r := fun hv => hEq (Fin.ext hv)
          rw [Function.update_of_ne hEq]; dsimp only [h]
          by_cases hlt : i.val < r
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      have hr1_eq : h (r + 1) = Function.update (h (r + 1)) i₀ (g i₀) := funext fun i => by
        by_cases hEq : i = i₀
        · subst hEq; simp [h, i₀]
        · rw [Function.update_of_ne hEq]
      have hstep_eq : dirHDInfSchwinger m hm lam hlam n (h r) - dirHDInfSchwinger m hm lam hlam n (h (r + 1)) =
          dirHDInfSchwinger m hm lam hlam n d_fn := by
        dsimp only [d_fn]; rw [dirHDInfSchwinger_update_sub hMB, ← hr_eq, ← hr1_eq]
      have hd_supp : ∀ i : Fin n, (d_fn i).SupportedIn R := fun i => by
        dsimp only [d_fn]; by_cases hEq : i = i₀
        · subst hEq; rw [Function.update_self]; exact TestFnR2.supportedIn_sub (hf i₀) (hg i₀)
        · rw [Function.update_of_ne hEq]; dsimp only [h]; split_ifs
          · exact hg i
          · exact hf i
      have hd_prod : (∏ i : Fin n, (d_fn i).supNorm) ≤ M ^ (n - 1) * (f i₀ - g i₀).supNorm := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), mul_comm]
        have hi0 : (d_fn i₀).supNorm = (f i₀ - g i₀).supNorm := by simp [d_fn]
        rw [hi0]
        refine mul_le_mul_of_nonneg_right ?_ (f i₀ - g i₀).supNorm_nonneg
        have hle_M : ∀ i ∈ Finset.univ.erase i₀, (d_fn i).supNorm ≤ M := fun i hi => by
          have hdi : d_fn i = h (r + 1) i := Function.update_of_ne (Finset.ne_of_mem_erase hi) (f i₀ - g i₀) (h (r + 1))
          rw [hdi]; dsimp only [h]; split_ifs
          · exact hgM i
          · exact hfM i
        calc ∏ i ∈ Finset.univ.erase i₀, (d_fn i).supNorm
            ≤ ∏ _i ∈ Finset.univ.erase i₀, M := Finset.prod_le_prod (fun i _ => (d_fn i).supNorm_nonneg) hle_M
          _ = M ^ (n - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      have hstep_bd : |dirHDInfSchwinger m hm lam hlam n (h r) - dirHDInfSchwinger m hm lam hlam n (h (r + 1))| ≤
          dirHDInfSchwinger m hm lam hlam n (fun _ => χ) * M ^ (n - 1) * (f i₀ - g i₀).supNorm := by
        rw [hstep_eq]
        calc |dirHDInfSchwinger m hm lam hlam n d_fn|
            ≤ (∏ i : Fin n, (d_fn i).supNorm) * dirHDInfSchwinger m hm lam hlam n (fun _ => χ) :=
              dirHDInfSchwinger_abs_le_prod_supNorm hMB d_fn hd_supp
          _ ≤ (M ^ (n - 1) * (f i₀ - g i₀).supNorm) * dirHDInfSchwinger m hm lam hlam n (fun _ => χ) :=
              mul_le_mul_of_nonneg_right hd_prod hχ_nn
          _ = _ := by ring
      have hfilt : Finset.univ.filter (fun i : Fin n => i.val < r + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin n => i.val < r)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
      have hnotmem : i₀ ∉ Finset.univ.filter (fun i : Fin n => i.val < r) := by simp [i₀]
      have htri : |dirHDInfSchwinger m hm lam hlam n (h 0) - dirHDInfSchwinger m hm lam hlam n (h (r + 1))| ≤
          |dirHDInfSchwinger m hm lam hlam n (h 0) - dirHDInfSchwinger m hm lam hlam n (h r)| +
          |dirHDInfSchwinger m hm lam hlam n (h r) - dirHDInfSchwinger m hm lam hlam n (h (r + 1))| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (dirHDInfSchwinger m hm lam hlam n (h 0) - dirHDInfSchwinger m hm lam hlam n (h r))
          (dirHDInfSchwinger m hm lam hlam n (h r) - dirHDInfSchwinger m hm lam hlam n (h (r + 1)))
      rw [hfilt, Finset.sum_insert hnotmem, mul_add]
      linarith [ih (by omega), hstep_bd]
  have hfin := htele n le_rfl
  rw [h0, hn, Finset.filter_true_of_mem fun i _ => i.isLt] at hfin
  exact hfin

/-! ### 3. List-Indexed Symmetries and OS Bilinear Form `dirHDInfOSBilinForm` -/

theorem dirHDInfSchwinger_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (f₁ : Fin n₁ → TestFnR2) (f₂ : Fin n₂ → TestFnR2)
    (hf : ∀ i : Fin n₁, f₁ i = f₂ (finCongr h i)) :
    dirHDInfSchwinger m hm lam hlam n₁ f₁ = dirHDInfSchwinger m hm lam hlam n₂ f₂ := by
  subst h; congr 1; funext i; exact hf i

theorem dirHDInfListSchwinger_nil {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    dirHDInfListSchwinger m hm lam hlam [] = 1 := dirHDInfSchwinger_zero hMB _

theorem dirHDInfListSchwinger_map_reflect1 {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (L : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.map TestFnR2.reflect1) = dirHDInfListSchwinger m hm lam hlam L := by
  unfold dirHDInfListSchwinger
  rw [dirHDInfSchwinger_cast (List.length_map _) m hm lam hlam _ (fun i => (L.get i).reflect1) (fun i => by simp)]
  exact dirHDInfSchwinger_reflect1 hMB (fun i => L.get i)

theorem dirHDInfListSchwinger_map_translate {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (a : ℝ × ℝ) (L : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.map (TestFnR2.translate a)) = dirHDInfListSchwinger m hm lam hlam L := by
  unfold dirHDInfListSchwinger
  rw [dirHDInfSchwinger_cast (List.length_map _) m hm lam hlam _ (fun i => (L.get i).translate a) (fun i => by simp)]
  exact dirHDInfSchwinger_translate hMB a L.length (fun i => L.get i)

theorem dirHDInfListSchwinger_append_comm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (L₁ L₂ : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L₁ ++ L₂) = dirHDInfListSchwinger m hm lam hlam (L₂ ++ L₁) := by
  unfold dirHDInfListSchwinger
  have hlen : (L₁ ++ L₂).length = (L₂ ++ L₁).length := by simp [add_comm]
  let e1 : Fin (L₁ ++ L₂).length ≃ Fin L₁.length ⊕ Fin L₂.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  let e2 : Fin (L₂ ++ L₁).length ≃ Fin L₂.length ⊕ Fin L₁.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  let σ : Equiv.Perm (Fin (L₂ ++ L₁).length) :=
    ((finCongr hlen).symm.trans ((e1.trans (Equiv.sumComm _ _)).trans e2.symm))
  have hget : ∀ i : Fin (L₁ ++ L₂).length, (L₁ ++ L₂).get i = (L₂ ++ L₁).get (σ (finCongr hlen i)) := fun i => by
    have hσ : σ (finCongr hlen i) = e2.symm (Equiv.sumComm _ _ (e1 i)) := by simp [σ]
    rw [hσ]
    rcases hi : e1 i with a | b
    · have hi' : i = e1.symm (Sum.inl a) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left a.isLt, List.getElem_append_right]
    · have hi' : i = e1.symm (Sum.inr b) := by rw [← hi, Equiv.symm_apply_apply]
      rw [hi']; simp [e1, e2, List.get_eq_getElem, List.getElem_append_left b.isLt, List.getElem_append_right]
  rw [dirHDInfSchwinger_cast hlen m hm lam hlam _ (fun j => (L₂ ++ L₁).get (σ j)) hget]
  exact dirHDInfSchwinger_perm hMB σ (fun j => (L₂ ++ L₁).get j)

theorem dirHDInfOSBilinFun_add_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (P₁ P₂ Q : PosPolyR2) :
    dirHDInfOSBilinFun m hm lam hlam (P₁ + P₂) Q =
      dirHDInfOSBilinFun m hm lam hlam P₁ Q + dirHDInfOSBilinFun m hm lam hlam P₂ Q := by
  unfold dirHDInfOSBilinFun
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun l a b => ?_)
  rw [← Finsupp.sum_add]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem dirHDInfOSBilinFun_smul_left (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (r : ℝ) (P Q : PosPolyR2) :
    dirHDInfOSBilinFun m hm lam hlam (r • P) Q = r * dirHDInfOSBilinFun m hm lam hlam P Q := by
  unfold dirHDInfOSBilinFun
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only; rw [Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun l₂ _ => by dsimp only; simp only [smul_eq_mul]; ring

theorem dirHDInfOSBilinFun_symm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P Q : PosPolyR2) :
    dirHDInfOSBilinFun m hm lam hlam P Q = dirHDInfOSBilinFun m hm lam hlam Q P := by
  unfold dirHDInfOSBilinFun Finsupp.sum; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₂ _ => Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  have hS : dirHDInfListSchwinger m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) =
      dirHDInfListSchwinger m hm lam hlam ((l₂.map fun f => f.fn.reflect1) ++ l₁.map PosTestFnR2.fn) := by
    rw [← dirHDInfListSchwinger_map_reflect1 hMB ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn),
      List.map_append, List.map_map, List.map_map]
    have h1 : (l₁.map (TestFnR2.reflect1 ∘ fun f : PosTestFnR2 => f.fn.reflect1)) = l₁.map PosTestFnR2.fn :=
      List.map_congr_left fun f _ => TestFnR2.reflect1_reflect1 f.fn
    rw [h1, dirHDInfListSchwinger_append_comm hMB]; rfl
  rw [hS]; ring

theorem dirHDInfOSBilinFun_one {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) :
    dirHDInfOSBilinFun m hm lam hlam posPolyOne posPolyOne = 1 := by
  simp [dirHDInfOSBilinFun, posPolyOne, dirHDInfListSchwinger_nil hMB]

/-- Infinite-volume continuum Half-Dirichlet OS reflection bilinear form on `PosPolyR2`
(under `hMB : DirichletHDMonotoneAndBounded m hm lam hlam`). -/
def dirHDInfOSBilinForm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) : OSBilinearForm PosPolyR2 where
  toFun := dirHDInfOSBilinFun m hm lam hlam
  add_left := dirHDInfOSBilinFun_add_left m hm lam hlam
  smul_left := dirHDInfOSBilinFun_smul_left m hm lam hlam
  symm := dirHDInfOSBilinFun_symm hMB
  pos_semidef := dirHDInf_os_reflection_positivity hMB

end

end SymmetryPhysics.QFT2D.Phi42D
