/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.ChernWeilPontryagin4D
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.ComplexProjOrientation

/-!
# First Chern 2-Form for `SO(2)` Bundles and Fubini–Study `SO(2)` Connection on `ℂℙⁿ`

Constructs the Chern–Weil first Chern 2-form for smooth `SO(2)` vector bundles and builds the
explicit smooth Fubini–Study `SO(2)` bundle atlas and connection on `ComplexProjManifold n`:

1. **First Chern 2-form (`firstChernFormSO2`):** For any rank-2 smooth orthogonal bundle
   connection `C` whose transition matrices lie in `SO(2)` (`IsSO2Atlas C.atlas`), the local
   2-form `-(1 / (2π)) • Ω_α 1 0` agrees on overlaps, glues to a closed global 2-form
   (`extDeriv_firstChernFormSO2`), and satisfies
   `firstPontryaginForm C = (firstChernFormSO2 C hSO2) ∧ (firstChernFormSO2 C hSO2)`.
2. **Fubini–Study `SO(2)` bundle atlas and connection (`fubiniStudyAtlas n`,
   `fubiniStudyConnection n`):** For every `n : ℕ`, defines the smooth `SO(2)` bundle atlas on
   `ComplexProjManifold n` with transition phase `u_{βα}(p) = P_{βα}(p) / ‖P_{βα}(p)‖` from the
   Hermitian projector `cpProjector`, and constructs its explicit smooth Fubini–Study connection
   with local 1-forms `(1 + ‖y‖²)⁻¹ ∑_j (x_j dy_j - y_j dx_j)`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open scoped BigOperators Classical ContDiff Matrix

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. First Chern 2-Form for Smooth `SO(2)` Bundle Connections -/

section FirstChernSO2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An `O(2)` bundle atlas is an `SO(2)` bundle atlas when every transition matrix has det `1`. -/
def IsSO2Atlas (B : SmoothOrthogonalBundleAtlas I M 2) : Prop :=
  ∀ β α x, B.g β α 0 0 x * B.g β α 1 1 x - B.g β α 0 1 x * B.g β α 1 0 x = 1

private lemma so2_entries {B : SmoothOrthogonalBundleAtlas I M 2} (hSO2 : IsSO2Atlas B)
    (β α : B.ι) (x : ↥(B.U α ⊓ B.U β)) :
    B.g β α 1 1 x = B.g β α 0 0 x ∧ B.g β α 1 0 x = -B.g β α 0 1 x := by
  have h00 : B.g β α 0 0 x * B.g β α 0 0 x + B.g β α 0 1 x * B.g β α 0 1 x = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, matEval, Fin.sum_univ_two] using
      congrFun (congrFun (B.g_orth β α x).2 0) 0
  have h11 : B.g β α 1 0 x * B.g β α 1 0 x + B.g β α 1 1 x * B.g β α 1 1 x = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, matEval, Fin.sum_univ_two] using
      congrFun (congrFun (B.g_orth β α x).2 1) 1
  have hdet := hSO2 β α x
  constructor <;> nlinarith [sq_nonneg (B.g β α 0 0 x - B.g β α 1 1 x), sq_nonneg (B.g β α 0 1 x + B.g β α 1 0 x)]

private lemma skew2_diag_zero {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    {k : ℕ} {η : MatDiffForm I N 2 k} (hskew : matIsSkew η) (i : Fin 2) : η i i = 0 := by
  ext x v; have h := congrArg (fun φ : DiffForm I N k ↦ φ x v) (hskew i i)
  change η i i x v = -(η i i x v) at h; change η i i x v = 0; linarith

lemma localCurvature_so2_10 (C : SmoothOrthogonalBundleConnection I M 2) (α : C.atlas.ι) :
    localCurvature C α 1 0 = extDeriv (C.conn α 1 0) := by
  have h0 := skew2_diag_zero (C.conn_skew α) 0; have h1 := skew2_diag_zero (C.conn_skew α) 1
  change extDeriv (C.conn α 1 0) + (∑ l : Fin 2, DiffForm.wedge (C.conn α 1 l) (C.conn α l 0)) = _
  rw [Fin.sum_univ_two, h0, h1, DiffForm.wedge_zero_right, DiffForm.wedge_zero_left, add_zero, add_zero]

lemma localCurvature_so2_overlap (C : SmoothOrthogonalBundleConnection I M 2)
    (hSO2 : IsSO2Atlas C.atlas) (β α : C.atlas.ι) :
    pullbackForm (opensInterR (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterR _ _) (localCurvature C β 1 0) =
    pullbackForm (opensInterL (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterL _ _) (localCurvature C α 1 0) := by
  have hcov := congrArg (fun M : MatDiffForm I _ 2 2 ↦ M 1 0) (localCurvature_gauge_cov C β α)
  change pullbackForm _ _ (localCurvature C β 1 0) = _ at hcov; rw [hcov]
  set Ω := matPullback (opensInterL (C.atlas.U α) (C.atlas.U β)) (contMDiff_opensInterL _ _) (localCurvature C α)
  have hsk : matIsSkew Ω := fun i j ↦ by
    change pullbackForm _ _ (localCurvature C α j i) = -pullbackForm _ _ (localCurvature C α i j)
    rw [localCurvature_skew C α i j, show -(localCurvature C α i j) = (-1 : ℝ) • localCurvature C α i j by simp,
      pullbackForm_smul]; simp
  have h00 := skew2_diag_zero hsk 0; have h11 := skew2_diag_zero hsk 1; have h01 := hsk 1 0
  ext x v; let w : Fin 2 → TangentSpace I x := v
  obtain ⟨h11g, h10g⟩ := so2_entries hSO2 β α x
  have hnorm : C.atlas.g β α 0 0 x * C.atlas.g β α 0 0 x + C.atlas.g β α 0 1 x * C.atlas.g β α 0 1 x = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, matEval, Fin.sum_univ_two] using
      congrFun (congrFun (C.atlas.g_orth β α x).2 0) 0
  change (∑ l : Fin 2, DiffForm.smulFun (C.atlas.g β α 0 l)
      (∑ m : Fin 2, DiffForm.smulFun (C.atlas.g β α 1 m) (Ω m l))) x w = Ω 1 0 x w
  simp only [Fin.sum_univ_two, DiffForm.add_apply, ContinuousAlternatingMap.add_apply,
    DiffForm.smulFun_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, h00, h11, h01,
    DiffForm.zero_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, DiffForm.neg_apply,
    ContinuousAlternatingMap.neg_apply, h11g, h10g]
  linear_combination Ω 1 0 x w * hnorm

/-- The global smooth Chern–Weil first Chern 2-form `c₁(C) = -(1/(2π)) Ω₁₀` of an `SO(2)` bundle
connection `C`. -/
def firstChernFormSO2 (C : SmoothOrthogonalBundleConnection I M 2) (hSO2 : IsSO2Atlas C.atlas) :
    DiffForm I M 2 :=
  glueLocalDiffForm C.atlas.U C.atlas.covers (fun α ↦ (-(1 / (2 * Real.pi))) • localCurvature C α 1 0)
    (fun α β ↦ by rw [pullbackForm_smul, pullbackForm_smul, (localCurvature_so2_overlap C hSO2 β α).symm])

lemma pullbackForm_firstChernFormSO2_open (C : SmoothOrthogonalBundleConnection I M 2)
    (hSO2 : IsSO2Atlas C.atlas) (α : C.atlas.ι) :
    pullbackForm (Subtype.val : ↥(C.atlas.U α) → M) (contMDiff_opensVal _) (firstChernFormSO2 C hSO2) =
      (-(1 / (2 * Real.pi))) • localCurvature C α 1 0 :=
  pullbackForm_glueLocalDiffForm _ _ _ _ α

/-- The first Chern 2-form of any `SO(2)` bundle connection is closed: `d(c₁(C)) = 0`. -/
theorem extDeriv_firstChernFormSO2 (C : SmoothOrthogonalBundleConnection I M 2)
    (hSO2 : IsSO2Atlas C.atlas) : extDeriv (firstChernFormSO2 C hSO2) = 0 := by
  refine diffForm_eq_of_cover C.atlas.U C.atlas.covers fun α ↦ ?_
  rw [pullbackForm_zero, pullbackForm_extDeriv, pullbackForm_firstChernFormSO2_open,
    extDeriv_smul, localCurvature_so2_10, extDeriv_extDeriv, smul_zero]

/-- Exact Chern–Weil identity `p₁(C) = c₁(C) ∧ c₁(C)` for every `SO(2)` bundle connection `C`. -/
theorem firstPontryaginForm_eq_wedge_firstChernFormSO2 (C : SmoothOrthogonalBundleConnection I M 2)
    (hSO2 : IsSO2Atlas C.atlas) :
    firstPontryaginForm C = DiffForm.wedge (firstChernFormSO2 C hSO2) (firstChernFormSO2 C hSO2) := by
  refine diffForm_eq_of_cover C.atlas.U C.atlas.covers fun α ↦ ?_
  rw [pullbackForm_firstPontryaginForm_open, pullbackForm_wedge, pullbackForm_firstChernFormSO2_open]
  have h00 := skew2_diag_zero (localCurvature_skew C α) 0; have h11 := skew2_diag_zero (localCurvature_skew C α) 1
  have h01 := localCurvature_skew C α 1 0; set η := localCurvature C α 1 0
  have htr : matTrace (matWedge (localCurvature C α) (localCurvature C α)) = (-2 : ℝ) • DiffForm.wedge η η := by
    change (∑ i : Fin 2, ∑ l : Fin 2, DiffForm.wedge (localCurvature C α i l) (localCurvature C α l i)) = _
    simp only [Fin.sum_univ_two, h00, h11, h01, DiffForm.wedge_zero_right, zero_add, add_zero]
    have hnl : DiffForm.wedge (-η) η = -(DiffForm.wedge η η) := by
      rw [show -η = (-1 : ℝ) • η by simp, DiffForm.wedge_smul_left]; simp
    have hnr : DiffForm.wedge η (-η) = -(DiffForm.wedge η η) := by
      rw [show -η = (-1 : ℝ) • η by simp, DiffForm.wedge_smul_right]; simp
    rw [hnl, hnr]; ext x v
    change -(DiffForm.wedge η η x v) + -(DiffForm.wedge η η x v) = (-2 : ℝ) * (DiffForm.wedge η η x v); ring
  change (-(1 / (8 * Real.pi ^ 2))) • matTrace (matWedge (localCurvature C α) (localCurvature C α)) = _
  rw [htr, DiffForm.wedge_smul_left, DiffForm.wedge_smul_right, smul_smul, smul_smul]; congr 1; ring

end FirstChernSO2

/-! ### 2. Fubini–Study `SO(2)` Bundle Atlas and Connection on `ℂℙⁿ` -/

section FubiniStudyConnection

/-- The homogeneous-norm squared `1 + ‖y‖²` on `ℝ^{2n}`. -/
def fsDenom (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n))) : ℝ := 1 + ∑ idx : Fin (2 * n), (y idx) ^ 2

lemma fsDenom_pos (n : ℕ) (y : EuclideanSpace ℝ (Fin (2 * n))) : 0 < fsDenom n y := by
  have h : 0 ≤ ∑ idx : Fin (2 * n), (y idx) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  unfold fsDenom; linarith

private lemma fsDenom_eq_norm_sq_lift (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (2 * n))) :
    ‖cpLiftVec n i ((complexToRealEquiv n).symm y)‖ ^ 2 = fsDenom n y := by
  rw [EuclideanSpace.norm_sq_eq, i.sum_univ_succAbove, cpLiftVec_apply_self, norm_one, one_pow]; congr 1
  rw [show ∑ k : Fin n, ‖cpLiftVec n i ((complexToRealEquiv n).symm y) (i.succAbove k)‖ ^ 2 =
      ‖(complexToRealEquiv n).symm y‖ ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun k _ ↦ by rw [cpLiftVec_apply_succAbove],
    LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma contDiff_fsDenom (n : ℕ) : ContDiff ℝ ∞ (fsDenom n) :=
  contDiff_const.add (ContDiff.sum fun idx _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) idx).contDiff).pow 2)

private lemma contMDiff_cpProjector_entry (n : ℕ) (β α : Fin (n + 1)) :
    ContMDiff (𝓡 (2 * n)) 𝓘(ℝ, ℂ) ∞ (fun p : ComplexProjManifold n ↦ cpProjector n p β α) := by
  intro p₀; obtain ⟨i, hi⟩ := cpAffineChart_exists_mem n p₀
  have hi_atl : cpAffineChart n i ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨i, rfl⟩
  let g : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun y ↦ cpLiftVec n i ((complexToRealEquiv n).symm y)
  have hg_entry : ∀ k, ContDiff ℝ ∞ (fun y ↦ g y k) := fun k ↦
    i.succAboveCases (by simpa [g, cpLiftVec] using (contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin (2 * n)) ↦ (1 : ℂ)))
      (fun a ↦ by
        rw [show (fun y ↦ g y (i.succAbove a)) = (EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ ∘
            (complexToRealEquiv n).symm.toContinuousLinearEquiv from funext fun y ↦ by simp [g, cpLiftVec]]
        exact (((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ).contDiff).comp (complexToRealEquiv n).symm.toContinuousLinearEquiv.contDiff) k
  have hcd : ContDiff ℝ ∞ (fun y ↦ cpProjector n (cpChartInvFun n i y) β α) := by
    rw [show (fun y ↦ cpProjector n (cpChartInvFun n i y) β α) = fun y ↦ (((fsDenom n y)⁻¹ : ℝ) : ℂ) * (g y β * star (g y α)) from
      funext fun y ↦ by
        change (((‖g y‖⁻¹ : ℝ) : ℂ) * g y β) * star (((‖g y‖⁻¹ : ℝ) : ℂ) * g y α) = _
        rw [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hinv : ((‖g y‖⁻¹ : ℝ) : ℂ) * ((‖g y‖⁻¹ : ℝ) : ℂ) = (((fsDenom n y)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, ← sq, fsDenom_eq_norm_sq_lift]
        calc ((‖g y‖⁻¹ : ℝ) : ℂ) * g y β * ((starRingEnd ℂ) (g y α) * ((‖g y‖⁻¹ : ℝ) : ℂ))
            = (((‖g y‖⁻¹ : ℝ) : ℂ) * ((‖g y‖⁻¹ : ℝ) : ℂ)) * (g y β * star (g y α)) := by rw [Complex.star_def]; ring
          _ = _ := by rw [hinv, Complex.star_def]]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_fsDenom n).inv fun y ↦ (fsDenom_pos n y).ne')).mul
      ((hg_entry β).mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hg_entry α)))
  refine ((hcd.contMDiff.contMDiffAt).comp p₀
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 (2 * n)) (subset_maximalAtlas hi_atl)).contMDiffAt
      ((cpAffineChart n i).open_source.mem_nhds hi))).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((cpAffineChart n i).open_source.mem_nhds hi) fun p hp ↦ ?_)
  change cpProjector n p β α = cpProjector n ((cpAffineChart n i).symm ((cpAffineChart n i) p)) β α
  rw [(cpAffineChart n i).left_inv hp]

private def fsPhase (n : ℕ) (β α : Fin (n + 1)) (p : ComplexProjManifold n) : ℂ :=
  cpProjector n p β α / (‖cpProjector n p β α‖ : ℂ)

private lemma fsPhase_eq_of_proj {n : ℕ} {β α : Fin (n + 1)} {z : ComplexSphere n}
    (hα : z.1 α ≠ 0) (hβ : z.1 β ≠ 0) :
    fsPhase n β α (cpProj n z) = (z.1 β / (‖z.1 β‖ : ℂ)) * star (z.1 α / (‖z.1 α‖ : ℂ)) := by
  have hP : cpProjector n (cpProj n z) β α = z.1 β * star (z.1 α) := rfl
  simp only [fsPhase]; rw [show ‖cpProjector n (cpProj n z) β α‖ = ‖z.1 β‖ * ‖z.1 α‖ by rw [hP, norm_mul, norm_star],
    hP, Complex.ofReal_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hβ), Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα)]

private lemma fsPhase_self {n : ℕ} {α : Fin (n + 1)} {p : ComplexProjManifold n}
    (hα : p ∈ cpChartSource n α) : fsPhase n α α p = 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  rw [fsPhase_eq_of_proj hα hα, RCLike.star_def, Complex.mul_conj', norm_div, Complex.norm_real,
    norm_norm, div_self (norm_ne_zero_iff.mpr hα)]; simp

private lemma fsPhase_norm_sq {n : ℕ} {β α : Fin (n + 1)} {p : ComplexProjManifold n}
    (hα : p ∈ cpChartSource n α) (hβ : p ∈ cpChartSource n β) :
    (fsPhase n β α p).re ^ 2 + (fsPhase n β α p).im ^ 2 = 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  have hn : ‖fsPhase n β α (cpProj n z)‖ = 1 := by
    rw [fsPhase_eq_of_proj hα hβ, norm_mul, norm_star, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
      norm_norm, norm_norm, div_self (norm_ne_zero_iff.mpr hβ), div_self (norm_ne_zero_iff.mpr hα), mul_one]
  have hsq : Complex.normSq (fsPhase n β α (cpProj n z)) = 1 := by rw [← Complex.sq_norm, hn, one_pow]
  rw [Complex.normSq_apply] at hsq; nlinarith

private lemma fsPhase_cocycle {n : ℕ} {γ β α : Fin (n + 1)} {p : ComplexProjManifold n}
    (hα : p ∈ cpChartSource n α) (hβ : p ∈ cpChartSource n β) (hγ : p ∈ cpChartSource n γ) :
    fsPhase n γ β p * fsPhase n β α p = fsPhase n γ α p := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  rw [fsPhase_eq_of_proj hβ hγ, fsPhase_eq_of_proj hα hβ, fsPhase_eq_of_proj hα hγ]
  have hunit : star (z.1 β / (‖z.1 β‖ : ℂ)) * (z.1 β / (‖z.1 β‖ : ℂ)) = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hβ)]; simp
  calc (z.1 γ / ↑‖z.1 γ‖) * star (z.1 β / ↑‖z.1 β‖) * ((z.1 β / ↑‖z.1 β‖) * star (z.1 α / ↑‖z.1 α‖))
      = (z.1 γ / ↑‖z.1 γ‖) * (star (z.1 β / ↑‖z.1 β‖) * (z.1 β / ↑‖z.1 β‖)) * star (z.1 α / ↑‖z.1 α‖) := by ring
    _ = (z.1 γ / ↑‖z.1 γ‖) * star (z.1 α / ↑‖z.1 α‖) := by rw [hunit, mul_one]

private lemma contMDiff_fsPhase (n : ℕ) (β α : Fin (n + 1)) :
    ContMDiff (𝓡 (2 * n)) 𝓘(ℝ, ℂ) ∞
      (fun x : ↥((⟨cpChartSource n α, isOpen_cpChartSource n α⟩ : Opens _) ⊓
        ⟨cpChartSource n β, isOpen_cpChartSource n β⟩) ↦ fsPhase n β α x.1) := by
  let Uαβ : Opens (ComplexProjManifold n) := ⟨cpChartSource n α, isOpen_cpChartSource n α⟩ ⊓ ⟨cpChartSource n β, isOpen_cpChartSource n β⟩
  have hP : ContMDiff (𝓡 (2 * n)) 𝓘(ℝ, ℂ) ∞ (fun x : ↥Uαβ ↦ cpProjector n x.1 β α) :=
    (contMDiff_cpProjector_entry n β α).comp (contMDiff_opensVal Uαβ)
  have hne : ∀ x : ↥Uαβ, cpProjector n x.1 β α ≠ 0 := fun x ↦ by
    obtain ⟨z, hz⟩ : ∃ z, cpProj n z = x.1 := Quotient.mk_surjective x.1
    have hα : z.1 α ≠ 0 := by have h := x.2.1; rw [← hz] at h; exact h
    have hβ : z.1 β ≠ 0 := by have h := x.2.2; rw [← hz] at h; exact h
    rw [← hz]; exact mul_ne_zero hβ (star_ne_zero.mpr hα)
  have hnorm : ContMDiff (𝓡 (2 * n)) 𝓘(ℝ) ∞ (fun x : ↥Uαβ ↦ ‖cpProjector n x.1 β α‖) := by
    rw [show (fun x : ↥Uαβ ↦ ‖cpProjector n x.1 β α‖) =
        fun x ↦ Real.sqrt ((cpProjector n x.1 β α).re ^ 2 + (cpProjector n x.1 β α).im ^ 2) from
      funext fun x ↦ by rw [Complex.norm_def, Complex.normSq_apply, sq, sq]]
    intro x
    have hpos : 0 < (cpProjector n x.1 β α).re ^ 2 + (cpProjector n x.1 β α).im ^ 2 := by
      have := Complex.normSq_pos.mpr (hne x); rw [Complex.normSq_apply] at this; nlinarith
    exact (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x
      ((((Complex.reCLM.contDiff.contMDiff.comp hP).pow 2).add ((Complex.imCLM.contDiff.contMDiff.comp hP).pow 2)) x)
  intro x
  refine (((contDiffAt_inv (𝕜 := ℝ) (norm_ne_zero_iff.mpr (hne x))).contMDiffAt.comp x (hnorm x)).smul
    (hP x)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by
      change cpProjector n q.1 β α / (‖cpProjector n q.1 β α‖ : ℂ) =
        (‖cpProjector n q.1 β α‖⁻¹ : ℝ) • cpProjector n q.1 β α
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul])

/-- Smooth Fubini–Study `SO(2)` bundle atlas on `ComplexProjManifold n` built from the Hermitian
projector `cpProjector`. -/
def fubiniStudyAtlas (n : ℕ) : SmoothOrthogonalBundleAtlas (𝓡 (2 * n)) (ComplexProjManifold n) 2 where
  ι := Fin (n + 1); U α := ⟨cpChartSource n α, isOpen_cpChartSource n α⟩; covers := cpAffineChart_exists_mem n
  g β α i j := match i, j with
    | 0, 0 => ⟨fun x ↦ (fsPhase n β α x.1).re, Complex.reCLM.contDiff.contMDiff.comp (contMDiff_fsPhase n β α)⟩
    | 0, 1 => ⟨fun x ↦ -(fsPhase n β α x.1).im, (Complex.imCLM.contDiff.contMDiff.comp (contMDiff_fsPhase n β α)).neg⟩
    | 1, 0 => ⟨fun x ↦ (fsPhase n β α x.1).im, Complex.imCLM.contDiff.contMDiff.comp (contMDiff_fsPhase n β α)⟩
    | 1, 1 => ⟨fun x ↦ (fsPhase n β α x.1).re, Complex.reCLM.contDiff.contMDiff.comp (contMDiff_fsPhase n β α)⟩
  g_orth β α x := by
    have hsq := fsPhase_norm_sq x.2.1 x.2.2
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.transpose_apply, matEval, Fin.sum_univ_two] <;> linarith)
  g_self α x := by have h1 := fsPhase_self x.2.1; ext i j; fin_cases i <;> fin_cases j <;> simp [matEval, h1]
  g_cocycle γ β α x hxα hxβ hxγ := by
    have hcoc := fsPhase_cocycle hxα hxβ hxγ; have hre := congrArg Complex.re hcoc; have him := congrArg Complex.im hcoc
    simp only [Complex.mul_re, Complex.mul_im] at hre him
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, matEval, Fin.sum_univ_two] <;> linarith

lemma fubiniStudyAtlas_isSO2 (n : ℕ) : IsSO2Atlas (fubiniStudyAtlas n) := fun β α x ↦ by
  have hsq := fsPhase_norm_sq x.2.1 x.2.2
  change (fsPhase n β α x.1).re * (fsPhase n β α x.1).re - (-(fsPhase n β α x.1).im) * (fsPhase n β α x.1).im = 1; nlinarith

private def fsTerm (n : ℕ) (j : Fin n) : DiffForm (𝓡 (2 * n)) (EuclideanSpace ℝ (Fin (2 * n))) 1 :=
  DiffForm.smulFun (⟨fun y ↦ y (finProdFinEquiv ((0 : Fin 2), j)), (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv ((0 : Fin 2), j))).contDiff.contMDiff⟩ :
      C^∞⟮𝓡 (2 * n), EuclideanSpace ℝ (Fin (2 * n)); 𝓘(ℝ), ℝ⟯) (coordOneForm (finProdFinEquiv ((1 : Fin 2), j))) -
  DiffForm.smulFun (⟨fun y ↦ y (finProdFinEquiv ((1 : Fin 2), j)), (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv ((1 : Fin 2), j))).contDiff.contMDiff⟩ :
      C^∞⟮𝓡 (2 * n), EuclideanSpace ℝ (Fin (2 * n)); 𝓘(ℝ), ℝ⟯) (coordOneForm (finProdFinEquiv ((0 : Fin 2), j)))

/-- Fubini–Study scalar 1-form `(1 + ‖y‖²)⁻¹ ∑_j (x_j dy_j - y_j dx_j)` on `ℝ^{2n}`. -/
def fsOneForm (n : ℕ) : DiffForm (𝓡 (2 * n)) (EuclideanSpace ℝ (Fin (2 * n))) 1 :=
  DiffForm.smulFun (⟨fun y ↦ (fsDenom n y)⁻¹, ((contDiff_fsDenom n).inv fun y ↦ (fsDenom_pos n y).ne').contMDiff⟩ :
      C^∞⟮𝓡 (2 * n), EuclideanSpace ℝ (Fin (2 * n)); 𝓘(ℝ), ℝ⟯) (∑ j : Fin n, fsTerm n j)

lemma fsOneForm_apply (n : ℕ) (y v : EuclideanSpace ℝ (Fin (2 * n))) :
    fsOneForm n y (fun _ ↦ v) = (fsDenom n y)⁻¹ * ∑ j : Fin n,
        (y (finProdFinEquiv ((0 : Fin 2), j)) * v (finProdFinEquiv ((1 : Fin 2), j)) -
         y (finProdFinEquiv ((1 : Fin 2), j)) * v (finProdFinEquiv ((0 : Fin 2), j))) := by
  let w : Fin 1 → TangentSpace (𝓡 (2 * n)) y := fun _ ↦ v
  change (fsDenom n y)⁻¹ * ((∑ j : Fin n, fsTerm n j) y w) = _; rw [diffForm_sum_apply]; rfl

private lemma fsOneForm_eq_complex (n : ℕ) (α : Fin (n + 1)) (y v : EuclideanSpace ℝ (Fin (2 * n))) :
    fsOneForm n y (fun _ ↦ v) = (fsDenom n y)⁻¹ * ∑ k : Fin (n + 1),
        (star (cpLiftVec n α ((complexToRealEquiv n).symm y) k) *
          ((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) α (0 : ℂ) (fun j ↦ ((complexToRealEquiv n).symm v) j)) : EuclideanSpace ℂ (Fin (n + 1))) k)).im := by
  rw [fsOneForm_apply, α.sum_univ_succAbove, show (star (cpLiftVec n α ((complexToRealEquiv n).symm y) α) *
      ((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) α (0 : ℂ) (fun j ↦ ((complexToRealEquiv n).symm v) j)) : EuclideanSpace ℂ (Fin (n + 1))) α)).im = 0 by simp [cpLiftVec],
    zero_add]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cpLiftVec_apply_succAbove, Fin.insertNth_apply_succAbove, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  change y (finProdFinEquiv ((0 : Fin 2), j)) * v (finProdFinEquiv ((1 : Fin 2), j)) -
      y (finProdFinEquiv ((1 : Fin 2), j)) * v (finProdFinEquiv ((0 : Fin 2), j)) =
    y (finProdFinEquiv ((0 : Fin 2), j)) * v (finProdFinEquiv ((1 : Fin 2), j)) + -y (finProdFinEquiv ((1 : Fin 2), j)) * v (finProdFinEquiv ((0 : Fin 2), j)); ring

private lemma contMDiff_cpAffineChart_sub (n : ℕ) (α : Fin (n + 1)) :
    ContMDiff (𝓡 (2 * n)) (𝓡 (2 * n)) ∞ (fun x : ↥((fubiniStudyAtlas n).U α) ↦ cpAffineChart n α x.1) := fun x ↦
  ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 (2 * n))
    (subset_maximalAtlas (⟨α, rfl⟩ : cpAffineChart n α ∈ atlas _ (ComplexProjManifold n)))).contMDiffAt
    ((cpAffineChart n α).open_source.mem_nhds x.2)).comp x (contMDiff_opensVal _ x)

/-- Local Fubini–Study scalar 1-form `a_α = (cpAffineChart n α)^* (fsOneForm n)` on `U_α`. -/
def fsLocalScalar (n : ℕ) (α : Fin (n + 1)) : DiffForm (𝓡 (2 * n)) ↥((fubiniStudyAtlas n).U α) 1 :=
  pullbackForm (fun x : ↥((fubiniStudyAtlas n).U α) ↦ cpAffineChart n α x.1)
    (contMDiff_cpAffineChart_sub n α) (fsOneForm n)

private def fsLocalMatrix (n : ℕ) (α : Fin (n + 1)) :
    MatDiffForm (𝓡 (2 * n)) ↥((fubiniStudyAtlas n).U α) 2 1 := fun i j ↦ match i, j with
  | 0, 1 => -fsLocalScalar n α | 1, 0 => fsLocalScalar n α | _, _ => 0

private lemma fs_gauge_scalar (n : ℕ) (β α : Fin (n + 1)) :
    pullbackForm (opensInterR ((fubiniStudyAtlas n).U α) ((fubiniStudyAtlas n).U β)) (contMDiff_opensInterR _ _) (fsLocalScalar n β) =
    pullbackForm (opensInterL ((fubiniStudyAtlas n).U α) ((fubiniStudyAtlas n).U β)) (contMDiff_opensInterL _ _) (fsLocalScalar n α) -
    (DiffForm.smulFun ((fubiniStudyAtlas n).g β α 0 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 1 0))) -
     DiffForm.smulFun ((fubiniStudyAtlas n).g β α 1 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 0)))) := by
  ext x v; let w : Fin 1 → TangentSpace (𝓡 (2 * n)) x := v
  let eα := cpAffineChart n α; let eβ := cpAffineChart n β
  have hα_atl : eα ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨α, rfl⟩
  have hβ_atl : eβ ∈ atlas (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) := ⟨β, rfl⟩
  let y := eα x.1; let τ := (𝓡 (2 * n)).extendCoordChange eα eβ
  have hy_τ : y ∈ τ.source := by
    simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      OpenPartialHomeomorph.extend_source, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, mem_inter_iff, mem_preimage, mem_range]
    refine ⟨⟨by simp [eα, cpAffineChart], ⟨y, rfl⟩⟩, ?_⟩
    change eα.symm (eα x.1) ∈ cpChartSource n β; rw [eα.left_inv x.2.1]; exact x.2.2
  obtain ⟨hvb_ne, hτ_ev⟩ := cpExtendCoordChange_eq_complex n α β hy_τ
  let z0 := (complexToRealEquiv n).symm y
  let dv_R : EuclideanSpace ℝ (Fin (2 * n)) :=
    mfderiv (𝓡 (2 * n)) (𝓡 (2 * n)) (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eα q.1) x (w 0)
  let dz : EuclideanSpace ℂ (Fin n) := (complexToRealEquiv n).symm dv_R
  have hα_md : MDifferentiableAt (𝓡 (2 * n)) (𝓡 (2 * n))
      (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eα q.1) x :=
    ((contMDiff_cpAffineChart_sub n α).comp (contMDiff_opensInterL _ _)).mdifferentiable (by simp) x
  have hτ_open : IsOpen τ.source := by
    have : τ.source = eα.target ∩ eα.symm ⁻¹' eβ.source := by ext z; simp [τ, ModelWithCorners.extendCoordChange]
    rw [this]; exact eα.continuousOn_symm.isOpen_inter_preimage eα.open_target eβ.open_source
  have hτ_diff : DifferentiableAt ℝ τ y :=
    (((𝓡 (2 * n)).contDiffOn_extendCoordChange (n := ∞) (subset_maximalAtlas hα_atl)
      (subset_maximalAtlas hβ_atl)).differentiableOn (by simp) y hy_τ).differentiableAt (hτ_open.mem_nhds hy_τ)
  have hA : (pullbackForm (opensInterL _ _) (contMDiff_opensInterL _ _) (fsLocalScalar n α)) x w =
      fsOneForm n y (fun _ ↦ dv_R) := by
    rw [fsLocalScalar, ← pullbackForm_comp]
    change fsOneForm n y (fun i ↦ mfderiv (𝓡 (2 * n)) (𝓡 (2 * n))
      (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eα q.1) x (w i)) = _
    congr 1; ext i; fin_cases i; rfl
  have hτ_fderiv : mfderiv (𝓡 (2 * n)) (𝓡 (2 * n))
      (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eβ q.1) x (w 0) = fderiv ℝ τ y dv_R := by
    have heq_fn : (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eβ q.1) =
        τ ∘ (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eα q.1) := funext fun q ↦ by
      change eβ q.1 = eβ (eα.symm (eα q.1)); rw [eα.left_inv q.2.1]
    rw [heq_fn, mfderiv_comp x hτ_diff.mdifferentiableAt hα_md, mfderiv_eq_fderiv]; rfl
  have hB : (pullbackForm (opensInterR _ _) (contMDiff_opensInterR _ _) (fsLocalScalar n β)) x w =
      fsOneForm n (τ y) (fun _ ↦ fderiv ℝ τ y dv_R) := by
    rw [fsLocalScalar, ← pullbackForm_comp]
    have hpt : eβ x.1 = τ y := by change eβ x.1 = eβ (eα.symm (eα x.1)); rw [eα.left_inv x.2.1]
    change fsOneForm n (eβ x.1) (fun i ↦ mfderiv (𝓡 (2 * n)) (𝓡 (2 * n))
      (fun q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) ↦ eβ q.1) x (w i)) = _
    rw [hpt]; congr 1; ext i; fin_cases i; exact hτ_fderiv
  let v_lift : Fin (n + 1) → ℂ := fun k ↦ cpLiftVec n α z0 k
  let dv_lift : Fin (n + 1) → ℂ := fun k ↦
    (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) α (0 : ℂ) (fun j ↦ dz j)) : EuclideanSpace ℂ (Fin (n + 1))) k
  let dLiftCLM : Fin (n + 1) → (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℂ) := fun k ↦
    (Fin.insertNth (α := fun _ ↦ EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ) α 0
      (fun j ↦ (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ) k).comp
      (complexToRealEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hlift_deriv : ∀ k : Fin (n + 1), HasFDerivAt (fun u ↦ cpLiftVec n α ((complexToRealEquiv n).symm u) k) (dLiftCLM k) y :=
    fun k ↦ α.succAboveCases (by simp only [dLiftCLM, Fin.insertNth_apply_same, cpLiftVec_apply_self, ContinuousLinearMap.zero_comp]; exact hasFDerivAt_const (1 : ℂ) y)
      (fun j ↦ by simp only [dLiftCLM, Fin.insertNth_apply_succAbove, cpLiftVec_apply_succAbove]; exact (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).comp (complexToRealEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt) k
  have hlift_apply : ∀ k : Fin (n + 1), dLiftCLM k dv_R = dv_lift k := fun k ↦
    α.succAboveCases (by simp [dLiftCLM, dv_lift]) (fun j ↦ by simp [dLiftCLM, dv_lift, dz]) k
  have hτ_k : ∀ k : Fin n, ((complexToRealEquiv n).symm (fderiv ℝ τ y dv_R)) k =
      (dv_lift (β.succAbove k) * v_lift β - v_lift (β.succAbove k) * dv_lift β) / (v_lift β) ^ 2 := fun k ↦ by
    have hcomp_k : (fun u ↦ ((complexToRealEquiv n).symm (τ u)) k) =ᶠ[𝓝 y]
        fun u ↦ cpLiftVec n α ((complexToRealEquiv n).symm u) (β.succAbove k) * (cpLiftVec n α ((complexToRealEquiv n).symm u) β)⁻¹ := by
      filter_upwards [hτ_ev] with u hu; rw [hu, LinearIsometryEquiv.symm_apply_apply]; exact div_eq_mul_inv _ _
    have huq := congrArg (· dv_R) ((((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp y
      ((complexToRealEquiv n).symm.toContinuousLinearEquiv.hasFDerivAt.comp y hτ_diff.hasFDerivAt)).unique
      (((hlift_deriv (β.succAbove k)).mul (((hasFDerivAt_inv hvb_ne).restrictScalars ℝ).comp y (hlift_deriv β))).congr_of_eventuallyEq hcomp_k))
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, hlift_apply, smul_eq_mul] at huq
    change ((complexToRealEquiv n).symm (fderiv ℝ τ y dv_R)) k =
      v_lift (β.succAbove k) * (dv_lift β * -(v_lift β ^ 2)⁻¹) + (v_lift β)⁻¹ * dv_lift (β.succAbove k) at huq
    rw [huq]; field_simp [hvb_ne]; ring
  have hden_β : fsDenom n (τ y) = fsDenom n y / ‖v_lift β‖ ^ 2 := by
    rw [← fsDenom_eq_norm_sq_lift n β (τ y), ← fsDenom_eq_norm_sq_lift n α y, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_congr rfl fun k _ ↦ (β.succAboveCases (by rw [cpLiftVec_apply_self, norm_one, one_pow, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hvb_ne))])
      (fun j ↦ by rw [cpLiftVec_apply_succAbove, hτ_ev.self_of_nhds, LinearIsometryEquiv.symm_apply_apply]; change ‖v_lift (β.succAbove j) / v_lift β‖ ^ 2 = _; rw [norm_div, div_pow]) k :
      ‖cpLiftVec n β ((complexToRealEquiv n).symm (τ y)) k‖ ^ 2 = ‖v_lift k‖ ^ 2 / ‖v_lift β‖ ^ 2), ← Finset.sum_div]
  have hB_eval : fsOneForm n (τ y) (fun _ ↦ fderiv ℝ τ y dv_R) =
      fsOneForm n y (fun _ ↦ dv_R) - (star (v_lift β) * dv_lift β).im / ‖v_lift β‖ ^ 2 := by
    rw [fsOneForm_eq_complex n β, fsOneForm_eq_complex n α, hden_β]
    have hnum_k : ∀ k : Fin (n + 1),
        (star (cpLiftVec n β ((complexToRealEquiv n).symm (τ y)) k) *
          ((WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) β (0 : ℂ) (fun j ↦ ((complexToRealEquiv n).symm (fderiv ℝ τ y dv_R)) j)) : EuclideanSpace ℂ (Fin (n + 1))) k)).im =
        (star (v_lift k) * dv_lift k).im / ‖v_lift β‖ ^ 2 - (‖v_lift k‖ ^ 2 / ‖v_lift β‖ ^ 2) * ((star (v_lift β) * dv_lift β).im / ‖v_lift β‖ ^ 2) := fun k ↦ by
      have hvb_sq : star (v_lift β) * v_lift β = ((‖v_lift β‖ ^ 2 : ℝ) : ℂ) := by rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hbn : (‖v_lift β‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvb_ne)
      refine β.succAboveCases (by simp only [cpLiftVec_apply_self, Fin.insertNth_apply_same, mul_zero, Complex.zero_im]; rw [div_self hbn, one_mul, sub_self]) (fun j ↦ ?_) k
      simp only [cpLiftVec_apply_succAbove, Fin.insertNth_apply_succAbove, hτ_k j]; rw [hτ_ev.self_of_nhds, LinearIsometryEquiv.symm_apply_apply]
      change (star (v_lift (β.succAbove j) / v_lift β) * ((dv_lift (β.succAbove j) * v_lift β - v_lift (β.succAbove j) * dv_lift β) / v_lift β ^ 2)).im = _
      have hvj_sq : star (v_lift (β.succAbove j)) * v_lift (β.succAbove j) = ((‖v_lift (β.succAbove j)‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      have hident : star (v_lift (β.succAbove j) / v_lift β) * ((dv_lift (β.succAbove j) * v_lift β - v_lift (β.succAbove j) * dv_lift β) / v_lift β ^ 2) =
          (star (v_lift (β.succAbove j)) * dv_lift (β.succAbove j)) / ((‖v_lift β‖ ^ 2 : ℝ) : ℂ) -
          ((‖v_lift (β.succAbove j)‖ ^ 2 : ℝ) : ℂ) * (star (v_lift β) * dv_lift β) / (((‖v_lift β‖ ^ 2 : ℝ) : ℂ) ^ 2) := by
        rw [star_div₀, ← hvb_sq, ← hvj_sq]; field_simp [hvb_ne, star_ne_zero.mpr hvb_ne]
      rw [hident, Complex.sub_im, Complex.div_ofReal_im, ← Complex.ofReal_pow, Complex.div_ofReal_im, Complex.im_ofReal_mul]; ring
    rw [Finset.sum_congr rfl fun k _ ↦ hnum_k k, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
      show ∑ k : Fin (n + 1), ‖v_lift k‖ ^ 2 = fsDenom n y by rw [← fsDenom_eq_norm_sq_lift n α y, EuclideanSpace.norm_sq_eq]]
    have hbn0 : ‖v_lift β‖ ≠ 0 := norm_ne_zero_iff.mpr hvb_ne; have hdn : fsDenom n y ≠ 0 := (fsDenom_pos n y).ne'
    change (fsDenom n y / ‖v_lift β‖ ^ 2)⁻¹ * ((∑ k : Fin (n + 1), (star (v_lift k) * dv_lift k).im) / ‖v_lift β‖ ^ 2 -
        fsDenom n y / ‖v_lift β‖ ^ 2 * ((star (v_lift β) * dv_lift β).im / ‖v_lift β‖ ^ 2)) =
      (fsDenom n y)⁻¹ * (∑ k : Fin (n + 1), (star (v_lift k) * dv_lift k).im) - (star (v_lift β) * dv_lift β).im / ‖v_lift β‖ ^ 2
    field_simp [hbn0, hdn]
  have hgauge : (DiffForm.smulFun ((fubiniStudyAtlas n).g β α 0 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 1 0))) -
      DiffForm.smulFun ((fubiniStudyAtlas n).g β α 1 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 0)))) x w =
      (star (v_lift β) * dv_lift β).im / ‖v_lift β‖ ^ 2 := by
    let φ : EuclideanSpace ℝ (Fin (2 * n)) → ℂ := fun u ↦
      cpLiftVec n α ((complexToRealEquiv n).symm u) β / (‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖ : ℂ)
    have hφ_eq : ∀ q : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β), fsPhase n β α q.1 = φ (eα q.1) := fun q ↦ by
      have hq : q.1 = cpChartInvFun n α (eα q.1) := (eα.left_inv q.2.1).symm
      have hq1 : (cpNormLift n α ((complexToRealEquiv n).symm (eα q.1))).1 α ≠ 0 := by change cpChartInvFun n α (eα q.1) ∈ cpChartSource n α; rw [← hq]; exact q.2.1
      have hq2 : (cpNormLift n α ((complexToRealEquiv n).symm (eα q.1))).1 β ≠ 0 := by change cpChartInvFun n α (eα q.1) ∈ cpChartSource n β; rw [← hq]; exact q.2.2
      conv_lhs => rw [hq]
      rw [cpChartInvFun, fsPhase_eq_of_proj hq1 hq2]
      have hsc_pos : 0 < ‖cpLiftVec n α ((complexToRealEquiv n).symm (eα q.1))‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (cpLiftVec_ne_zero n α _))
      have hα_one : (cpNormLift n α ((complexToRealEquiv n).symm (eα q.1))).1 α / (‖(cpNormLift n α ((complexToRealEquiv n).symm (eα q.1))).1 α‖ : ℂ) = 1 := by
        simp only [cpNormLift, PiLp.smul_apply, cpLiftVec_apply_self, smul_eq_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos]
        exact div_self (Complex.ofReal_ne_zero.mpr hsc_pos.ne')
      rw [hα_one, star_one, mul_one]
      simp only [cpNormLift, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc_pos, Complex.ofReal_mul, φ]
      rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hsc_pos.ne')]
    have hr_pos : 0 < ‖v_lift β‖ := norm_pos_iff.mpr hvb_ne
    have hnorm_diff : DifferentiableAt ℝ (fun u ↦ ‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖) y := by
      have heq : (fun u ↦ ‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖) =
          fun u ↦ Real.sqrt ((cpLiftVec n α ((complexToRealEquiv n).symm u) β).re ^ 2 + (cpLiftVec n α ((complexToRealEquiv n).symm u) β).im ^ 2) :=
        funext fun u ↦ by rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
      rw [heq]
      have hpos : (v_lift β).re ^ 2 + (v_lift β).im ^ 2 ≠ 0 := by have := Complex.normSq_pos.mpr hvb_ne; rw [Complex.normSq_apply] at this; nlinarith
      exact ((Real.contDiffAt_sqrt (n := 1) hpos).differentiableAt one_ne_zero).comp y
        ((((Complex.reCLM.hasFDerivAt.comp y (hlift_deriv β)).differentiableAt.pow 2).add
          ((Complex.imCLM.hasFDerivAt.comp y (hlift_deriv β)).differentiableAt.pow 2)))
    have hnorm_inv : HasFDerivAt (fun u ↦ (‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖)⁻¹)
        ((-(‖v_lift β‖ ^ 2)⁻¹) • fderiv ℝ (fun u ↦ ‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖) y) y :=
      ((hasFDerivAt_inv hr_pos.ne').comp y hnorm_diff.hasFDerivAt).congr_fderiv (by ext u; simp [smul_eq_mul]; ring)
    have hφ_part : ∀ (L : ℂ →L[ℝ] ℝ), HasFDerivAt (fun u ↦ L (φ u))
        ((‖v_lift β‖ ^ 2)⁻¹ • (‖v_lift β‖ • (L.comp (dLiftCLM β)) - L (v_lift β) • fderiv ℝ (fun u ↦ ‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖) y)) y := fun L ↦ by
      have heq : (fun u ↦ L (φ u)) = fun u ↦ L (cpLiftVec n α ((complexToRealEquiv n).symm u) β) * (‖cpLiftVec n α ((complexToRealEquiv n).symm u) β‖)⁻¹ :=
        funext fun u ↦ by dsimp only [φ]; rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
      rw [heq]; refine ((L.hasFDerivAt.comp y (hlift_deriv β)).mul hnorm_inv).congr_fderiv ?_
      ext u; simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, ContinuousLinearMap.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_def]; dsimp only [v_lift, z0]; field_simp [hr_pos.ne']; ring
    have hd_ext : ∀ (f : C^∞⟮𝓡 (2 * n), ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β); 𝓘(ℝ), ℝ⟯)
        (g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (dg : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ),
        (∀ q, f q = g (eα q.1)) → HasFDerivAt g dg y → extDeriv (DiffForm.ofSmoothFun f) x w = dg dv_R := fun f g dg hfg hdg ↦ by
      have hmfd : mfderiv (𝓡 (2 * n)) 𝓘(ℝ) f x (w 0) = dg dv_R := by
        rw [show (f : ↥((fubiniStudyAtlas n).U α ⊓ (fubiniStudyAtlas n).U β) → ℝ) = g ∘ (fun q ↦ eα q.1) from funext hfg,
          mfderiv_comp x hdg.differentiableAt.mdifferentiableAt hα_md, mfderiv_eq_fderiv, hdg.fderiv]; rfl
      rw [← hmfd]
      dsimp only [extDeriv, extDerivPointwise, euclidExtDeriv, extDerivWithin, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_one]
      have hfc : formInChart (𝓡 (2 * n)) (DiffForm.ofSmoothFun f) (chartAt _ x) =
          fun u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f ((chartAt _ x).symm u)) := by ext u _; rfl
      let c0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin (2 * n)) [⋀^Fin 0]→L[ℝ] ℝ) :=
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (2 * n))) (Fin 0) (1 : ℝ))
      have hf_diff : DifferentiableAt ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin (2 * n))) x).symm) (extChartAt (𝓡 (2 * n)) x x) := by
        simpa [Function.comp_def, writtenInExtChartAt, extChartAt, chartAt_self_eq] using
          (f.contMDiff.mdifferentiable (by simp) x).differentiableWithinAt_writtenInExtChartAt.differentiableAt (by rw [ModelWithCorners.Boundaryless.range_eq_univ]; exact univ_mem)
      simp only [hfc, Fin.val_zero, pow_zero, one_smul]
      rw [show (fun u ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin (2 * n))) (Fin 0)
            (f ((chartAt (EuclideanSpace ℝ (Fin (2 * n))) x).symm u))) = c0 ∘ (f ∘ (chartAt _ x).symm) by ext u _; simp [c0],
        (c0.hasFDerivAt.comp _ hf_diff.hasFDerivAt).fderiv]
      simp only [ContinuousLinearMap.comp_apply, c0, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.constOfIsEmpty_apply, smul_eq_mul, mul_one]
      have hmd : MDifferentiableAt (𝓡 (2 * n)) 𝓘(ℝ) f x := f.contMDiff.mdifferentiable (by simp) x
      rw [mfderiv]; simp only [hmd, ↓reduceIte, writtenInExtChartAt, extChartAt, chartAt_self_eq, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl
    have hd_re := hd_ext ((fubiniStudyAtlas n).g β α 0 0) (fun u ↦ Complex.reCLM (φ u)) _ (fun q ↦ congrArg Complex.re (hφ_eq q)) (hφ_part Complex.reCLM)
    have hd_im := hd_ext ((fubiniStudyAtlas n).g β α 1 0) (fun u ↦ Complex.imCLM (φ u)) _ (fun q ↦ congrArg Complex.im (hφ_eq q)) (hφ_part Complex.imCLM)
    have hg00 : (fubiniStudyAtlas n).g β α 0 0 x = (v_lift β).re / ‖v_lift β‖ := by change (fsPhase n β α x.1).re = _; rw [hφ_eq x]; dsimp only [φ]; rw [Complex.div_ofReal_re]
    have hg10 : (fubiniStudyAtlas n).g β α 1 0 x = (v_lift β).im / ‖v_lift β‖ := by change (fsPhase n β α x.1).im = _; rw [hφ_eq x]; dsimp only [φ]; rw [Complex.div_ofReal_im]
    change (fubiniStudyAtlas n).g β α 0 0 x * extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 1 0)) x w -
      (fubiniStudyAtlas n).g β α 1 0 x * extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 0)) x w = _
    rw [hg00, hg10, hd_re, hd_im]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, hlift_apply β, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have hrn : ‖v_lift β‖ ≠ 0 := hr_pos.ne'; field_simp [hrn]; ring
  change (pullbackForm (opensInterR _ _) _ (fsLocalScalar n β)) x w =
    (pullbackForm (opensInterL _ _) _ (fsLocalScalar n α)) x w -
    (DiffForm.smulFun ((fubiniStudyAtlas n).g β α 0 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 1 0))) -
     DiffForm.smulFun ((fubiniStudyAtlas n).g β α 1 0) (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 0)))) x w
  rw [hA, hB, hB_eval, hgauge]

private lemma extDeriv_sq_sum_eq_one {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (c s : C^∞⟮𝓡 d, N; 𝓘(ℝ), ℝ⟯) (hsq : ∀ q, c q ^ 2 + s q ^ 2 = 1) :
    DiffForm.smulFun c (extDeriv (DiffForm.ofSmoothFun c)) +
      DiffForm.smulFun s (extDeriv (DiffForm.ofSmoothFun s)) = 0 := by
  have h1 : DiffForm.ofSmoothFun (c * c) + DiffForm.ofSmoothFun (s * s) =
      DiffForm.ofSmoothFun ⟨fun _ ↦ (1 : ℝ), contMDiff_const⟩ := by
    ext q v; change c q * c q + s q * s q = 1; nlinarith [hsq q]
  have hd := congrArg extDeriv h1
  rw [extDeriv_add, extDeriv_ofSmoothFun_mul, extDeriv_ofSmoothFun_mul, extDeriv_ofSmoothFun_const] at hd
  ext q v; have hv := congrArg (fun η : DiffForm (𝓡 d) N 1 ↦ η q v) hd
  change (c q * extDeriv (DiffForm.ofSmoothFun c) q v + c q * extDeriv (DiffForm.ofSmoothFun c) q v) +
      (s q * extDeriv (DiffForm.ofSmoothFun s) q v + s q * extDeriv (DiffForm.ofSmoothFun s) q v) = 0 at hv
  change c q * extDeriv (DiffForm.ofSmoothFun c) q v + s q * extDeriv (DiffForm.ofSmoothFun s) q v = 0; linarith

private lemma fubiniStudy_gauge_law (n : ℕ) (β α : Fin (n + 1)) :
    matPullback (opensInterR ((fubiniStudyAtlas n).U α) ((fubiniStudyAtlas n).U β)) (contMDiff_opensInterR _ _) (fsLocalMatrix n β) =
    matSmulRight (matSmulLeft ((fubiniStudyAtlas n).g β α)
        (matPullback (opensInterL ((fubiniStudyAtlas n).U α) ((fubiniStudyAtlas n).U β)) (contMDiff_opensInterL _ _) (fsLocalMatrix n α)))
      (matTranspose ((fubiniStudyAtlas n).g β α)) -
    matSmulRight (matDeriv ((fubiniStudyAtlas n).g β α)) (matTranspose ((fubiniStudyAtlas n).g β α)) := Matrix.ext fun i j ↦ by
  let Uα := (fubiniStudyAtlas n).U α; let Uβ := (fubiniStudyAtlas n).U β
  let gc : C^∞⟮𝓡 (2 * n), ↥(Uα ⊓ Uβ); 𝓘(ℝ), ℝ⟯ := (fubiniStudyAtlas n).g β α 0 0
  let gs : C^∞⟮𝓡 (2 * n), ↥(Uα ⊓ Uβ); 𝓘(ℝ), ℝ⟯ := (fubiniStudyAtlas n).g β α 1 0
  have hsq : ∀ x : ↥(Uα ⊓ Uβ), gc x ^ 2 + gs x ^ 2 = 1 := fun x ↦ fsPhase_norm_sq x.2.1 x.2.2
  have hderiv0 := extDeriv_sq_sum_eq_one gc gs hsq; have hsc := fs_gauge_scalar n β α
  have h11 : (fubiniStudyAtlas n).g β α 1 1 = gc := rfl
  have hd01 : extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 1)) = -extDeriv (DiffForm.ofSmoothFun gs) := by
    have : DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α 0 1) = (-1 : ℝ) • DiffForm.ofSmoothFun gs := by
      ext q v; change -(fsPhase n β α q.1).im = (-1 : ℝ) * (fsPhase n β α q.1).im; ring
    rw [this, extDeriv_smul]; simp
  have hpb_neg : pullbackForm (opensInterL Uα Uβ) (contMDiff_opensInterL _ _) (-fsLocalScalar n α) =
      -pullbackForm (opensInterL Uα Uβ) (contMDiff_opensInterL _ _) (fsLocalScalar n α) := by
    rw [show -fsLocalScalar n α = (-1 : ℝ) • fsLocalScalar n α by simp, pullbackForm_smul]; simp
  have hpb_negR : pullbackForm (opensInterR Uα Uβ) (contMDiff_opensInterR _ _) (-fsLocalScalar n β) =
      -pullbackForm (opensInterR Uα Uβ) (contMDiff_opensInterR _ _) (fsLocalScalar n β) := by
    rw [show -fsLocalScalar n β = (-1 : ℝ) • fsLocalScalar n β by simp, pullbackForm_smul]; simp
  ext x v; let w : Fin 1 → TangentSpace (𝓡 (2 * n)) x := v
  set c : ℝ := gc x; set s : ℝ := gs x
  set dc : ℝ := extDeriv (DiffForm.ofSmoothFun gc) x w; set ds : ℝ := extDeriv (DiffForm.ofSmoothFun gs) x w
  set aα : ℝ := pullbackForm (opensInterL Uα Uβ) (contMDiff_opensInterL _ _) (fsLocalScalar n α) x w
  set aβ : ℝ := pullbackForm (opensInterR Uα Uβ) (contMDiff_opensInterR _ _) (fsLocalScalar n β) x w
  have hsqx : c ^ 2 + s ^ 2 = 1 := hsq x
  have hd0 : c * dc + s * ds = 0 := congrArg (fun η : DiffForm _ _ 1 ↦ η x w) hderiv0
  have hscx : aβ = aα - (c * ds - s * dc) := congrArg (fun η : DiffForm _ _ 1 ↦ η x w) hsc
  have h01x : (fubiniStudyAtlas n).g β α 0 1 x = -s := rfl
  fin_cases i <;> fin_cases j <;> (
    simp only [Fin.zero_eta, Fin.mk_one]
    change (pullbackForm (opensInterR Uα Uβ) _ (fsLocalMatrix n β _ _)) x w =
      (∑ l : Fin 2, DiffForm.smulFun ((fubiniStudyAtlas n).g β α _ l)
        (∑ m : Fin 2, DiffForm.smulFun ((fubiniStudyAtlas n).g β α _ m)
          (pullbackForm (opensInterL Uα Uβ) _ (fsLocalMatrix n α m l)))) x w -
      (∑ l : Fin 2, DiffForm.smulFun ((fubiniStudyAtlas n).g β α _ l)
        (extDeriv (DiffForm.ofSmoothFun ((fubiniStudyAtlas n).g β α _ l)))) x w
    simp only [Fin.sum_univ_two, fsLocalMatrix, pullbackForm_zero, hpb_neg, hpb_negR, hd01, h11,
      DiffForm.add_apply, DiffForm.neg_apply, DiffForm.zero_apply, DiffForm.smulFun_apply,
      ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, h01x])
  · change (0 : ℝ) = (c * (c * 0 + -s * aα) + -s * (c * -aα + -s * 0)) - (c * dc + -s * -ds); linarith
  · change -aβ = (s * (c * 0 + -s * aα) + c * (c * -aα + -s * 0)) - (s * dc + c * -ds)
    linear_combination -hscx + aα * hsqx
  · change aβ = (c * (s * 0 + c * aα) + -s * (s * -aα + c * 0)) - (c * ds + -s * dc)
    linear_combination hscx - aα * hsqx
  · change (0 : ℝ) = (s * (s * 0 + c * aα) + c * (s * -aα + c * 0)) - (s * ds + c * dc); linarith

/-- The Fubini–Study `SO(2)` connection on `fubiniStudyAtlas n` over `ComplexProjManifold n`. -/
def fubiniStudyConnection (n : ℕ) : SmoothOrthogonalBundleConnection (𝓡 (2 * n)) (ComplexProjManifold n) 2 where
  atlas := fubiniStudyAtlas n; conn := fsLocalMatrix n
  conn_skew α i j := by fin_cases i <;> fin_cases j <;> simp [fsLocalMatrix]
  gauge_law := fubiniStudy_gauge_law n

end FubiniStudyConnection

end SymmetryPhysics.Topology.GeometricBordism
