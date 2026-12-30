/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSSlice

/-!
# Spatial-Cutoff Dirichlet Wick Powers and General Finite-Box Wick Orthogonality

Provides the foundational building blocks for positive-time membership of continuum Dirichlet Wick
powers:

1. **Closed Positive-Time Subspace (`dirPosTimeSubmodule`):**
   identifies `InDirPosTimeL2Closure m hm` with a closed linear subspace `K ⊆ Lp ℝ 2`.
2. **Spatial-Cutoff Field and Wick Powers (`dirSpatialField`, `dirSpatialVar`, `dirSpatialWick`,
   `dirSpatialWick_inDirPosTimeL2Closure`):**
   combines `dirSliceRep m hm k₂ x₁` (`1 ≤ k₂ ≤ M`) into `Φ_M(x)` and proves
   `dirSpatialWick m hm M d x ∈ InDirPosTimeL2Closure m hm` for every `x ∈ (1/2, 1) × [0, 1]`.
3. **General Finite-Box Wick Orthogonality (`rectBox`, `dirCovBox`, `phiDirBox`, `dirWickBox`,
   `integral_wickPoly_box_mul`, `integral_dirWickBox_mul_eq`):**
   exact cross-box `L²` inner product for arbitrary nested finite mode sets `B₁ ⊆ B₂`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Closed Positive-Time Subspace and Spatial-Cutoff Wick Powers -/

theorem sin1D_sq_le_two (k : ℕ) (t : ℝ) : (sin1D k t) ^ 2 ≤ 2 := by
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin1D_le k t) 2).trans (by rw [Real.sq_sqrt zero_le_two])

theorem continuous_wickPoly_pair (d : ℕ) : Continuous (fun q : ℝ × ℝ => wickPoly d q.1 q.2) := by
  induction d using Nat.strong_induction_on with
  | h n ih => match n with
    | 0 => exact continuous_const
    | 1 => exact continuous_snd
    | r + 2 => exact (continuous_snd.mul (ih (r + 1) (by omega))).sub ((continuous_const.mul continuous_fst).mul (ih r (by omega)))

theorem summable_slice_k1 (m : ℝ) (hm : 0 < m) (k₂ : ℕ) :
    Summable (fun k₁ : ℕ => if k₁ = 0 then (0 : ℝ) else 8 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹) := by
  have hs := (summable_inv_two_pi_sq_add (mul_pos zero_lt_two (dirFreq_pos hm k₂))).comp_injective Int.ofNat_injective
  refine Summable.of_nonneg_of_le (fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (mul_pos zero_lt_two hm) _).le))
    (fun k₁ => ?_) (hs.mul_left 8)
  split_ifs
  · exact mul_nonneg (by norm_num) (inv_nonneg.mpr (by positivity))
  · rw [gffEig_eq_dirFreq]; exact le_rfl

theorem summable_sin1D_sq_eig (m : ℝ) (hm : 0 < m) (k₂ : ℕ) (x₁ : ℝ) :
    Summable (fun k₁ : ℕ => if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x₁) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun k₁ => by split_ifs; exact le_rfl; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (mul_pos zero_lt_two hm) _).le)) (sq_nonneg _))
    (fun k₁ => ?_) (summable_slice_k1 m hm k₂)
  by_cases hk₁ : k₁ = 0
  · simp [hk₁]
  · rw [if_neg hk₁, if_neg hk₁]
    nlinarith [sin1D_sq_le_two k₁ x₁, inv_nonneg.mpr (gffEig_pos (mul_pos zero_lt_two hm) ((k₁ : ℤ), (k₂ : ℤ))).le]

theorem dirPosTimeSubmodule (m : ℝ) (hm : 0 < m) :
    ∃ K : Submodule ℝ (Lp ℝ 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm))),
      IsClosed (K : Set (Lp ℝ 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)))) ∧
      ∀ v : Lp ℝ 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)),
        v ∈ K ↔ InDirPosTimeL2Closure m hm (v : GFFSample → ℝ) := by
  let μ := gffMeasure (2 * m) (mul_pos zero_lt_two hm)
  let K : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {v | InDirPosTimeL2Closure m hm (v : GFFSample → ℝ)}
      zero_mem' := inDirPosTimeL2Closure_ae_eq m hm (inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_const m hm 0))
        (Lp.coeFn_zero ℝ 2 μ).symm
      add_mem' := fun {u v} hu hv => inDirPosTimeL2Closure_ae_eq m hm (inDirPosTimeL2Closure_add m hm hu hv) (Lp.coeFn_add u v).symm
      smul_mem' := fun a {u} hu => inDirPosTimeL2Closure_ae_eq m hm (inDirPosTimeL2Closure_smul m hm a hu)
        ((Lp.coeFn_smul a u).symm.mono fun _ h => by simpa [Pi.smul_apply, smul_eq_mul] using h) }
  refine ⟨K, isClosed_iff_forall_filter.mpr fun v l _ hl hlim => ?_, fun _ => Iff.rfl⟩
  refine inDirPosTimeL2Closure_of_approx m hm (Lp.memLp v) fun ε hε => ?_
  have h1 : ∀ᶠ w in l, w ∈ (K : Set (Lp ℝ 2 μ)) := Filter.le_principal_iff.mp hl
  have h2 : ∀ᶠ w in l, ‖v - w‖ < ε := (Metric.tendsto_nhds.mp hlim ε hε).mono fun w hw => by rwa [dist_eq_norm, norm_sub_rev] at hw
  obtain ⟨w, hwK, hlt⟩ := (h1.and h2).exists
  refine ⟨(w : GFFSample → ℝ), hwK, ?_⟩
  have heq : ∫ ω, ((v : GFFSample → ℝ) ω - (w : GFFSample → ℝ) ω) ^ 2 ∂μ = ‖v - w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub v w] with ω hsub; rw [hsub, Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
  rw [heq]; exact pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero

/-- Spatial-cutoff Dirichlet field `Φ_M(x) = ∑_{k₂=1}^M sin1D k₂ x₂ dirSliceRep k₂ x₁`. -/
def dirSpatialField (m : ℝ) (hm : 0 < m) (M : ℕ) (x : ℝ × ℝ) (ω : GFFSample) : ℝ :=
  ∑ k₂ ∈ Finset.Icc 1 M, sin1D k₂ x.2 * dirSliceRep m hm k₂ x.1 ω

/-- Exact variance of the spatial-cutoff Dirichlet field `Φ_M(x)`. -/
def dirSpatialVar (m : ℝ) (M : ℕ) (x : ℝ × ℝ) : ℝ :=
  ∑ k₂ ∈ Finset.Icc 1 M, (sin1D k₂ x.2) ^ 2 *
    ∑' k₁ : ℕ, if k₁ = 0 then 0 else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x.1) ^ 2

/-- Spatial-cutoff Wick polynomial `:Φ_M(x)^d:`. -/
def dirSpatialWick (m : ℝ) (hm : 0 < m) (M d : ℕ) (x : ℝ × ℝ) (ω : GFFSample) : ℝ :=
  wickPoly d (dirSpatialVar m M x) (dirSpatialField m hm M x ω)

theorem memLp_dirSpatialField_all (m : ℝ) (hm : 0 < m) (M : ℕ) (x : ℝ × ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (dirSpatialField m hm M x) q (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) :=
  (memLp_finsetSum' (Finset.Icc 1 M) fun k₂ _ =>
    (memLp_dirSliceRep_all m hm k₂ x.1 q hq).const_mul (sin1D k₂ x.2)).ae_eq
    (Eventually.of_forall fun ω => by simp [dirSpatialField, Finset.sum_apply])

theorem memLp_dirSpatialWick_all (m : ℝ) (hm : 0 < m) (M d : ℕ) (x : ℝ × ℝ) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    MemLp (dirSpatialWick m hm M d x) q (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) := by
  induction d using Nat.strong_induction_on generalizing q with
  | h d ih => match d with
    | 0 => exact (memLp_const (1 : ℝ)).ae_eq (Eventually.of_forall fun _ => rfl)
    | 1 => exact memLp_dirSpatialField_all m hm M x q hq
    | r + 2 =>
      have hrew : dirSpatialWick m hm M (r + 2) x = fun ω =>
          dirSpatialField m hm M x ω * dirSpatialWick m hm M (r + 1) x ω -
            (((r : ℝ) + 1) * dirSpatialVar m M x) * dirSpatialWick m hm M r x ω := funext fun ω => by
        simp only [dirSpatialWick, wickPoly]; push_cast; ring
      rw [hrew]
      exact (memLp_mul_of_all (memLp_dirSpatialField_all m hm M x) (fun q' hq' => ih (r + 1) (by omega) q' hq') q hq).sub
        ((ih r (by omega) q hq).const_mul _)

theorem dirSpatialWick_inDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) (M d : ℕ)
    {x : ℝ × ℝ} (hx₁ : x.1 ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    InDirPosTimeL2Closure m hm (dirSpatialWick m hm M d x) := by
  have hphi : InDirPosTimeL2Closure m hm (dirSpatialField m hm M x) := by
    have hsum : ∀ s : Finset ℕ, (∀ k₂ ∈ s, 1 ≤ k₂) →
        InDirPosTimeL2Closure m hm (fun ω => ∑ k₂ ∈ s, sin1D k₂ x.2 * dirSliceRep m hm k₂ x.1 ω) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simpa using inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_const m hm 0)
      | insert a s ha ih =>
        intro hk; simp_rw [Finset.sum_insert ha]
        exact inDirPosTimeL2Closure_add m hm
          (inDirPosTimeL2Closure_smul m hm (sin1D a x.2) (dirSliceRep_inDirPosTimeL2Closure m hm (hk a (Finset.mem_insert_self a s)) hx₁))
          (ih fun k hk' => hk k (Finset.mem_insert_of_mem hk'))
    exact hsum (Finset.Icc 1 M) fun k₂ hk₂ => (Finset.mem_Icc.mp hk₂).1
  induction d using Nat.strong_induction_on with
  | h d ih => match d with
    | 0 => exact inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_const m hm 1)
    | 1 => exact hphi
    | r + 2 =>
      have hrew : dirSpatialWick m hm M (r + 2) x = fun ω =>
          dirSpatialField m hm M x ω * dirSpatialWick m hm M (r + 1) x ω +
            (-(((r : ℝ) + 1) * dirSpatialVar m M x)) * dirSpatialWick m hm M r x ω := funext fun ω => by
        simp only [dirSpatialWick, wickPoly]; push_cast; ring
      rw [hrew]
      exact inDirPosTimeL2Closure_add m hm
        (inDirPosTimeL2Closure_mul_of_memLp_four m hm hphi (ih (r + 1) (by omega))
          (memLp_dirSpatialField_all m hm M x 4 (by simp)) (memLp_dirSpatialWick_all m hm M (r + 1) x 4 (by simp)))
        (inDirPosTimeL2Closure_smul m hm _ (ih r (by omega)))

/-! ### 2. General Finite-Box Wick Orthogonality & Domination Helpers -/

/-- Rectangular positive-mode box `{1, …, K₁} × {1, …, M} ⊆ ℤ × ℤ`. -/
def rectBox (K₁ M : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) K₁ ×ˢ Finset.Icc (1 : ℤ) M

/-- Finite-box Dirichlet covariance kernel `dirCovBox m S x y`. -/
def dirCovBox (m : ℝ) (S : Finset (ℤ × ℤ)) (x y : ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, 4 * (gffEig (2 * m) k)⁻¹ * sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) y

/-- Finite-box Dirichlet field `phiDirBox S ω x`. -/
def phiDirBox (S : Finset (ℤ × ℤ)) (ω : GFFSample) (x : ℝ × ℝ) : ℝ :=
  linMode S (fun k => 2 * sin2D (k.1.toNat, k.2.toNat) x) ω

/-- Smeared finite-box Dirichlet Wick power `dirWickBox m S d g ω`. -/
def dirWickBox (m : ℝ) (S : Finset (ℤ × ℤ)) (d : ℕ) (g : ℝ × ℝ → ℝ) (ω : GFFSample) : ℝ :=
  ∫ x in unitSquare, wickPoly d (dirCovBox m S x x) (phiDirBox S ω x) * g x

theorem dirCovBox_diag_nonneg {m : ℝ} (hm : 0 < m) (S : Finset (ℤ × ℤ)) (x : ℝ × ℝ) :
    0 ≤ dirCovBox m S x x :=
  Finset.sum_nonneg fun k _ => by
    rw [mul_assoc, ← sq]; exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos (mul_pos zero_lt_two hm) k).le)) (sq_nonneg _)

theorem continuous_wickPoly_box (m : ℝ) (S : Finset (ℤ × ℤ)) (d : ℕ) :
    Continuous (fun p : GFFSample × (ℝ × ℝ) => wickPoly d (dirCovBox m S p.2 p.2) (phiDirBox S p.1 p.2)) := by
  have hphi_c : Continuous (fun p : GFFSample × (ℝ × ℝ) => phiDirBox S p.1 p.2) :=
    continuous_finsetSum _ fun k _ => ((continuous_const.mul ((continuous_sin2D _).comp continuous_snd)).mul ((continuous_apply k).comp continuous_fst))
  have hvar_c : Continuous (fun x : ℝ × ℝ => dirCovBox m S x x) :=
    continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul (continuous_sin2D _)
  exact (continuous_wickPoly_pair d).comp ((hvar_c.comp continuous_snd).prodMk hphi_c)

theorem dirWickBox_dom (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ)) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ω x,
      |wickPoly d (dirCovBox m S x x) (phiDirBox S ω x)| ≤ C * (1 + 4 * ∑ k ∈ S, |ω k|) ^ d := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  let V : ℝ := ∑ k ∈ S, 16 * (gffEig (2 * m) k)⁻¹
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (inv_nonneg.mpr (gffEig_pos h2m k).le)
  obtain ⟨C, hC, hW⟩ := wickPoly_bound_uniform d hV_nn
  refine ⟨C, hC, fun ω x => (hW (dirCovBox m S x x) (phiDirBox S ω x) ?_).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hC)⟩
  · rw [abs_of_nonneg (dirCovBox_diag_nonneg hm S x)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hs : (sin2D (k.1.toNat, k.2.toNat) x) ^ 2 ≤ 4 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (abs_sin2D_le _ x) 2).trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (inv_nonneg.mpr (gffEig_pos h2m k).le))
    linarith [show 4 * (gffEig (2 * m) k)⁻¹ * sin2D (k.1.toNat, k.2.toNat) x * sin2D (k.1.toNat, k.2.toNat) x =
      4 * (gffEig (2 * m) k)⁻¹ * (sin2D (k.1.toNat, k.2.toNat) x) ^ 2 by ring]
  · have hcut : |phiDirBox S ω x| ≤ 4 * ∑ k ∈ S, |ω k| := by
      unfold phiDirBox linMode
      calc _ ≤ ∑ k ∈ S, |2 * sin2D (k.1.toNat, k.2.toNat) x * ω k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ S, 4 * |ω k| := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
            nlinarith [abs_sin2D_le (k.1.toNat, k.2.toNat) x, abs_nonneg (ω k)]
        _ = 4 * ∑ k ∈ S, |ω k| := (Finset.mul_sum _ _ _).symm
    linarith

theorem memLp_box_dom (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ)) (d : ℕ) :
    MemLp (fun ω : GFFSample => (1 + 4 * ∑ k ∈ S, |ω k|) ^ d) 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  have hlin : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω : GFFSample => 1 + 4 * ∑ k ∈ S, |ω k|) q (gffMeasure (2 * m) h2m) := fun q hq => by
    have hsum : MemLp (fun ω : GFFSample => ∑ k ∈ S, |ω k|) q (gffMeasure (2 * m) h2m) :=
      (memLp_finsetSum' S fun k _ => (memLp_gff_eval (2 * m) h2m k q hq).norm).ae_eq
        (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])
    exact (memLp_const (1 : ℝ)).add (hsum.const_mul 4)
  exact memLp_pow_of_memLp_all hlin d 2 (by simp)

theorem memLp_wickPoly_box (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ)) (d : ℕ) (x : ℝ × ℝ) :
    MemLp (fun ω => wickPoly d (dirCovBox m S x x) (phiDirBox S ω x)) 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) := by
  obtain ⟨C, _, hbd⟩ := dirWickBox_dom m hm S d
  exact ((memLp_box_dom m hm S d).const_mul C).mono'
    ((continuous_wickPoly_box m S d).comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbd ω x)

theorem memLp_dirWickBox (m : ℝ) (hm : 0 < m) (S : Finset (ℤ × ℤ)) (d : ℕ)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume) :
    MemLp (dirWickBox m S d g) 2 (gffMeasure (2 * m) (mul_pos zero_lt_two hm)) := by
  obtain ⟨C, _, hbd⟩ := dirWickBox_dom m hm S d
  refine ((memLp_box_dom m hm S d).const_mul (C * ∫ x in unitSquare, |g x|)).mono'
    (StronglyMeasurable.integral_prod_right'
      (((continuous_wickPoly_box m S d).measurable.mul (hg_m.comp measurable_snd)).stronglyMeasurable)).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have hgi_abs : Integrable (fun x => (C * (1 + 4 * ∑ k ∈ S, |ω k|) ^ d) * |g x|) (volume.restrict unitSquare) := by
    simpa only [Real.norm_eq_abs] using hg_i.norm.const_mul (C * (1 + 4 * ∑ k ∈ S, |ω k|) ^ d)
  calc |∫ x in unitSquare, wickPoly d (dirCovBox m S x x) (phiDirBox S ω x) * g x|
      ≤ ∫ x in unitSquare, |wickPoly d (dirCovBox m S x x) (phiDirBox S ω x) * g x| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => wickPoly d (dirCovBox m S x x) (phiDirBox S ω x) * g x)
    _ ≤ ∫ x in unitSquare, (C * (1 + 4 * ∑ k ∈ S, |ω k|) ^ d) * |g x| :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hgi_abs
          (Eventually.of_forall fun x => by dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbd ω x) (abs_nonneg _))
    _ = _ := by rw [integral_const_mul]; ring

theorem integral_wickPoly_box_mul (m : ℝ) (hm : 0 < m) {B₁ B₂ : Finset (ℤ × ℤ)} (hB : B₁ ⊆ B₂)
    (d : ℕ) (x y : ℝ × ℝ) :
    ∫ ω, wickPoly d (dirCovBox m B₁ x x) (phiDirBox B₁ ω x) *
        wickPoly d (dirCovBox m B₂ y y) (phiDirBox B₂ ω y) ∂gffMeasure (2 * m) (mul_pos zero_lt_two hm) =
      (d.factorial : ℝ) * (dirCovBox m B₁ x y) ^ d := by
  have h2m : 0 < 2 * m := mul_pos zero_lt_two hm
  let a : ℤ × ℤ → ℝ := fun k => if k ∈ B₁ then 2 * sin2D (k.1.toNat, k.2.toNat) x else 0
  let b : ℤ × ℤ → ℝ := fun k => 2 * sin2D (k.1.toNat, k.2.toNat) y
  have hlin : ∀ ω, phiDirBox B₁ ω x = linMode B₂ a ω := fun ω => by
    unfold phiDirBox linMode; rw [← Finset.sum_subset hB fun k _ hk => by simp [a, hk]]
    exact Finset.sum_congr rfl fun k hk => by simp [a, hk]
  have hv1 : dirCovBox m B₁ x x = ∑ k ∈ B₂, (a k) ^ 2 * (gffEig (2 * m) k)⁻¹ := by
    unfold dirCovBox; rw [← Finset.sum_subset hB fun k _ hk => by simp [a, hk]]
    exact Finset.sum_congr rfl fun k hk => by simp only [a, hk, if_true]; ring
  have hv2 : dirCovBox m B₂ y y = ∑ k ∈ B₂, (b k) ^ 2 * (gffEig (2 * m) k)⁻¹ :=
    Finset.sum_congr rfl fun k _ => by simp only [b]; ring
  have hcov : dirCovBox m B₁ x y = ∑ k ∈ B₂, a k * b k * (gffEig (2 * m) k)⁻¹ := by
    unfold dirCovBox; rw [← Finset.sum_subset hB fun k _ hk => by simp [a, hk]]
    exact Finset.sum_congr rfl fun k hk => by simp only [a, b, hk, if_true]; ring
  simp_rw [hlin, hv1, hv2, phiDirBox]
  rw [integral_wickPoly_linMode_mul (2 * m) h2m B₂ a b d d, if_pos rfl, ← hcov]

theorem integral_dirWickBox_mul_eq (m : ℝ) (hm : 0 < m) {B₁ B₂ : Finset (ℤ × ℤ)} (hB : B₁ ⊆ B₂)
    (d : ℕ) {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) (hg_i : IntegrableOn g unitSquare volume) :
    ∫ ω, dirWickBox m B₁ d g ω * dirWickBox m B₂ d g ω ∂gffMeasure (2 * m) (mul_pos zero_lt_two hm) =
      (d.factorial : ℝ) * ∫ z in unitSquare ×ˢ unitSquare, (dirCovBox m B₁ z.1 z.2) ^ d * (g z.1 * g z.2) := by
  let μ := gffMeasure (2 * m) (mul_pos zero_lt_two hm)
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict unitSquare
  obtain ⟨C1, _, hbd1⟩ := dirWickBox_dom m hm B₁ d; obtain ⟨C2, _, hbd2⟩ := dirWickBox_dom m hm B₂ d
  let H : GFFSample → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun ω z =>
    (wickPoly d (dirCovBox m B₁ z.1 z.1) (phiDirBox B₁ ω z.1) * g z.1) *
    (wickPoly d (dirCovBox m B₂ z.2 z.2) (phiDirBox B₂ ω z.2) * g z.2)
  have hH_int : Integrable (Function.uncurry H) (μ.prod (ν.prod ν)) :=
    ((((memLp_box_dom m hm B₁ d).const_mul C1).integrable_mul ((memLp_box_dom m hm B₂ d).const_mul C2)).mul_prod
      (hg_i.norm.mul_prod hg_i.norm)).mono'
      ((((continuous_wickPoly_box m B₁ d).measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
          (hg_m.comp (measurable_fst.comp measurable_snd))).mul
       (((continuous_wickPoly_box m B₂ d).measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
          (hg_m.comp (measurable_snd.comp measurable_snd)))).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; dsimp only [Function.uncurry, H, Pi.mul_apply, Real.norm_eq_abs]; rw [abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul (hbd1 p.1 p.2.1) (hbd2 p.1 p.2.2) (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg (g p.2.1)) (abs_nonneg (g p.2.2)))
        linarith)
  rw [show ∫ ω, dirWickBox m B₁ d g ω * dirWickBox m B₂ d g ω ∂μ = ∫ ω, ∫ z, H ω z ∂(ν.prod ν) ∂μ from
    integral_congr_ae (Eventually.of_forall fun ω => (integral_prod_mul (f := fun x => wickPoly d (dirCovBox m B₁ x x) (phiDirBox B₁ ω x) * g x)
      (g := fun y => wickPoly d (dirCovBox m B₂ y y) (phiDirBox B₂ ω y) * g y)).symm),
    integral_integral_swap hH_int]
  have hpt : ∀ z : (ℝ × ℝ) × (ℝ × ℝ), ∫ ω, H ω z ∂μ =
      (d.factorial : ℝ) * ((dirCovBox m B₁ z.1 z.2) ^ d * (g z.1 * g z.2)) := fun z => by
    dsimp only [H]
    rw [show (fun ω => (wickPoly d (dirCovBox m B₁ z.1 z.1) (phiDirBox B₁ ω z.1) * g z.1) *
        (wickPoly d (dirCovBox m B₂ z.2 z.2) (phiDirBox B₂ ω z.2) * g z.2)) =
      fun ω => (g z.1 * g z.2) * (wickPoly d (dirCovBox m B₁ z.1 z.1) (phiDirBox B₁ ω z.1) *
        wickPoly d (dirCovBox m B₂ z.2 z.2) (phiDirBox B₂ ω z.2)) from funext fun _ => by ring,
      integral_const_mul, integral_wickPoly_box_mul m hm hB d z.1 z.2]; ring
  simp_rw [hpt, integral_const_mul]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

theorem dirCovBox_rect_eq_sum_range (m : ℝ) (K₁ M : ℕ) (x : ℝ × ℝ) :
    dirCovBox m (rectBox K₁ M) x x = ∑ k₂ ∈ Finset.Icc 1 M, (sin1D k₂ x.2) ^ 2 *
      ∑ k₁ ∈ Finset.range (K₁ + 1), if k₁ = 0 then (0 : ℝ) else 4 * (gffEig (2 * m) ((k₁ : ℤ), (k₂ : ℤ)))⁻¹ * (sin1D k₁ x.1) ^ 2 := by
  unfold dirCovBox rectBox; rw [Finset.sum_product_right]
  refine (Finset.sum_nbij (fun k₂ : ℕ => (k₂ : ℤ))
    (fun k₂ hk₂ => by simp only [Finset.mem_Icc] at hk₂ ⊢; omega)
    (fun a _ b _ h => Int.ofNat.inj h)
    (fun k₂ hk₂ => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk₂; exact ⟨k₂.toNat, Finset.mem_coe.mpr (by simp only [Finset.mem_Icc]; omega), by dsimp only; omega⟩)
    fun k₂ _ => ?_).symm
  rw [Finset.mul_sum, Finset.sum_range_succ', if_pos rfl, mul_zero, add_zero]
  refine Finset.sum_nbij (fun k₁ : ℕ => ((k₁ + 1 : ℕ) : ℤ))
    (fun k₁ hk₁ => by simp only [Finset.mem_range, Finset.mem_Icc] at hk₁ ⊢; omega)
    (fun a _ b _ h => by have := Int.ofNat.inj h; omega)
    (fun k₁ hk₁ => by simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁; exact ⟨k₁.toNat - 1, Finset.mem_coe.mpr (by simp only [Finset.mem_range]; omega), by dsimp only; omega⟩)
    fun k₁ _ => by unfold sin2D; simp only [Int.toNat_natCast, Nat.succ_ne_zero, if_false]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
