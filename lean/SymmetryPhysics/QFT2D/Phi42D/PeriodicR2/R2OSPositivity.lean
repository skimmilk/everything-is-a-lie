/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.R2OSPoly

/-!
# Infinite-Volume `ℝ²` Interacting `φ⁴₂` Osterwalder–Schrader Reflection Positivity

Proves exact infinite-volume `ℝ²` Osterwalder–Schrader reflection positivity, spatial translation
isometry, and positive-time transfer contraction on `PosPolyR2`:

1. **Exact Infinite-Volume `ℝ²` OS Reflection Positivity (`phi4_r2_os_reflection_positivity`):**
   approximates polynomial observables on `T²_{2^k}` by bounded positive-time trigonometric
   polynomials via `(M + 1) sin ((M + 1)⁻¹ φ(f))`, invokes `phi4_2d_os_reflection_positivity`,
   passes `M → ∞` by Dominated Convergence, and takes the infinite-volume limit `k_j → ∞`.
2. **OS Bilinear Form (`phi4R2OSBilinForm`):** packages the symmetric positive-semidefinite
   `OSBilinearForm PosPolyR2`.
3. **Spatial Translation Isometry (`phi4R2OSBilinForm_spaceShift`):** `B(σ_a P, σ_a Q) = B(P, Q)`.
4. **Time-Shift Symmetry & Contraction (`phi4R2OSBilinForm_timeShift_symm`,
   `phi4R2OSBilinForm_timeShift_contraction`):** `B(τ_t P, Q) = B(P, τ_t Q)` and
   `B(τ_t P, τ_t P) ≤ B(P, P)` for all `t ≥ 0`, proved via a `t`-independent Euclidean upper bound
   and iterated OS Cauchy–Schwarz.
-/

namespace SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.LatticeGauge

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Finite-Volume Trigonometric Approximation and Infinite-Volume OS Positivity -/

private lemma torusEmbed_reflect1_ae' (L : ℕ) (f : TestFnR2) :
    torusEmbed L f.reflect1.toFun =ᵐ[volume.restrict unitSquare] fun y => torusEmbed L f.toFun (timeReflect y) := by
  have hz : volume {y : ℝ × ℝ | y.1 = 1 / 2} = 0 := by
    rw [show {y : ℝ × ℝ | y.1 = 1 / 2} = {1 / 2} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1 / 2)] with y _ hhalf
  unfold torusEmbed timeReflect; simp only [TestFnR2.reflect1_toFun]
  rcases lt_or_gt_of_ne hhalf with hlt | hgt
  · rw [if_pos hlt.le, if_neg (by linarith : ¬ 1 - y.1 ≤ 1 / 2)]; congr 1; exact Prod.ext (by ring) rfl
  · rw [if_neg (not_le.mpr hgt), if_pos (by linarith : 1 - y.1 ≤ 1 / 2)]; congr 1; exact Prod.ext (by ring) rfl

private lemma phiTorusFn_gffTimeReflect_ae (k : ℕ) {m : ℝ} (hm : 0 < m) (f : TestFnR2) :
    (fun ω => phiTorusFn k hm f (gffTimeReflect ω)) =ᵐ[torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm]
      phiTorusFn k hm f.reflect1 := by
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  let cL : ℝ := ((2 ^ k : ℕ) : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  have htr_m : Measurable timeReflect := (measurable_const.sub measurable_fst).prodMk measurable_snd
  have hcomp := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) gffTimeReflectEquiv
    (measurePreserving_gffTimeReflect (torusMass (2 ^ k) m) hLm)
    ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL)
    (((measurable_torusEmbed (2 ^ k) f.measurable).comp htr_m).const_mul cL)
    (mul_nonneg hcL f.supNorm_nonneg) (mul_nonneg hcL f.supNorm_nonneg)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm _) hcL)
    (fun N ω => wickSmeared_timeReflect (torusMass (2 ^ k) m) N 1
      ((measurable_torusEmbed (2 ^ k) f.measurable).const_mul cL) (mul_nonneg hcL f.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm y) hcL) ω)
  have hae_test := wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1)
    (((measurable_torusEmbed (2 ^ k) f.measurable).comp htr_m).const_mul cL)
    ((measurable_torusEmbed (2 ^ k) f.reflect1.measurable).const_mul cL)
    (mul_nonneg hcL f.supNorm_nonneg) (mul_nonneg hcL f.reflect1.supNorm_nonneg)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.abs_le_supNorm _) hcL)
    (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ f.reflect1.abs_le_supNorm y) hcL)
    ((torusEmbed_reflect1_ae' (2 ^ k) f).symm.mono fun y hy => by dsimp only [Function.comp_apply] at hy ⊢; rw [hy])
  filter_upwards [(measurePreserving_gffTimeReflect _ hLm).quasiMeasurePreserving.ae (phiSmeared_ae_eq _ hLm _ _ _),
    hcomp, phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) f.reflect1.measurable).const_mul cL) _ _] with ω h1 h2 h3
  change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTimeReflect ω) = _ at h2
  unfold phiTorusFn phiTorus; rw [h1, h2, hae_test, ← h3]

private lemma tendsto_nat_mul_sin_inv (t : ℝ) :
    Tendsto (fun M : ℕ => ((M : ℝ) + 1) * Real.sin (((M : ℝ) + 1)⁻¹ * t)) atTop (nhds t) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0))
    have hseq : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹ * t) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun M => mul_ne_zero (inv_ne_zero (by positivity)) ht⟩
      have h0 : Tendsto (fun M : ℕ => ((M : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.mul_const t
    have hcomp := (hd.comp hseq).const_mul t
    rw [Real.cos_zero, mul_one] at hcomp
    refine hcomp.congr fun M => ?_
    have hM : ((M : ℝ) + 1) ≠ 0 := by positivity
    simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul]
    field_simp [hM, ht]

private lemma list_prod_eq_fin_prod {α : Type*} (L : List α) (g : α → ℝ) :
    (L.map g).prod = ∏ i : Fin L.length, g (L.get i) := by
  rw [← List.prod_ofFn]; congr 1; exact List.ext_get (by simp) (fun i h1 h2 => by simp)

private def posPolyTorusObs (k : ℕ) {m : ℝ} (hm : 0 < m) (P : PosPolyR2) (ω : GFFSample) : ℝ :=
  P.sum fun l c => c * (l.map fun f => phiTorusFn k hm f.fn ω).prod

private def posPolyTorusObsApprox (k : ℕ) {m : ℝ} (hm : 0 < m) (P : PosPolyR2) (M : ℕ) (ω : GFFSample) : ℝ :=
  P.sum fun l c => c * (l.map fun f => ((M : ℝ) + 1) * Real.sin (((M : ℝ) + 1)⁻¹ * phiTorusFn k hm f.fn ω)).prod

private lemma isPosTimeTrig_posPolyTorusObsApprox (k : ℕ) {m : ℝ} (hm : 0 < m) (P : PosPolyR2) (M : ℕ) :
    IsPosTimeTrig (torusMass (2 ^ k) m) (by unfold torusMass; positivity) (posPolyTorusObsApprox k hm P M) := by
  classical
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlist : ∀ l : List PosTestFnR2, IsPosTimeTrig (torusMass (2 ^ k) m) hLm
      (fun ω => (l.map fun f => ((M : ℝ) + 1) * Real.sin (((M : ℝ) + 1)⁻¹ * phiTorusFn k hm f.fn ω)).prod) := by
    intro l; induction l with
    | nil => simpa using isPosTimeTrig_const (torusMass (2 ^ k) m) hLm 1
    | cons f tl ih =>
      simp only [List.map_cons, List.prod_cons]
      exact isPosTimeTrig_mul _ hLm
        (isPosTimeTrig_smul _ hLm ((M : ℝ) + 1)
          (isPosTimeTrig_sin_smul _ hLm (((M : ℝ) + 1)⁻¹) (f.toPosTimeTest k))) ih
  change IsPosTimeTrig _ hLm (fun ω => ∑ l ∈ P.support,
    P l * (l.map fun f => ((M : ℝ) + 1) * Real.sin (((M : ℝ) + 1)⁻¹ * phiTorusFn k hm f.fn ω)).prod)
  induction P.support using Finset.induction_on with
  | empty => simpa using isPosTimeTrig_const _ hLm 0
  | @insert l s hls ih =>
    simp_rw [Finset.sum_insert hls]
    exact isPosTimeTrig_add _ hLm (isPosTimeTrig_smul _ hLm (P l) (hlist l)) ih

private lemma poly_exists_suppRadius (P : PosPolyR2) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ l ∈ P.support, ∀ f ∈ l, f.fn.SupportedIn R ∧ f.fn.reflect1.SupportedIn R := by
  let R : ℕ := max 1 (P.support.sup fun l => l.foldr (fun f acc => max f.fn.suppRadius acc) 0)
  refine ⟨R, le_max_left _ _, fun l hl f hf => ?_⟩
  have hle_fold : ∀ (L : List PosTestFnR2) (g : PosTestFnR2), g ∈ L →
      g.fn.suppRadius ≤ L.foldr (fun a acc => max a.fn.suppRadius acc) 0 := by
    intro L g hg; induction L with
    | nil => cases hg
    | cons a tl ih =>
      simp only [List.mem_cons] at hg; simp only [List.foldr_cons]
      rcases hg with rfl | htl
      · exact le_max_left _ _
      · exact (ih htl).trans (le_max_right _ _)
  have hleR : f.fn.suppRadius ≤ R :=
    (hle_fold l f hf).trans ((Finset.le_sup (f := fun l : List PosTestFnR2 =>
      l.foldr (fun a acc => max a.fn.suppRadius acc) 0) hl).trans (le_max_right _ _))
  have hs := f.fn.supportedIn_of_le hleR
  refine ⟨hs, fun x hx => ?_⟩
  simp only [TestFnR2.reflect1_toFun]
  have hcast : (f.fn.suppRadius : ℝ) ≤ (R : ℝ) := by exact_mod_cast hleR
  refine f.fn.eq_zero_of_suppRadius_le ?_
  rcases hx with h1 | h2 | h3 | h4
  · exact (hcast.trans (by linarith [le_abs_self (-x.1)])).trans (le_max_left _ _)
  · exact (hcast.trans (by linarith [neg_le_abs (-x.1)])).trans (le_max_left _ _)
  · exact (hcast.trans (by linarith [neg_le_abs x.2])).trans (le_max_right _ _)
  · exact (hcast.trans (h4.trans (le_abs_self x.2))).trans (le_max_right _ _)

private lemma torus_os_bilin_eq_integral {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (P : PosPolyR2)
    (hP : ∀ l ∈ P.support, ∀ f ∈ l, f.fn.SupportedIn R ∧ f.fn.reflect1.SupportedIn R) :
    (P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
      c₁ * c₂ * torusListSchwinger k hm hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)) =
      ∫ ω, posPolyTorusObs k hm P (gffTimeReflect ω) * posPolyTorusObs k hm P ω
        ∂torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have hint_pair : ∀ l₁ ∈ P.support, ∀ l₂ ∈ P.support,
      Integrable (fun ω => P l₁ * P l₂ * ((l₁.map fun f => phiTorusFn k hm f.fn (gffTimeReflect ω)).prod *
        (l₂.map fun f => phiTorusFn k hm f.fn ω).prod)) μ ∧
      ∫ ω, P l₁ * P l₂ * ((l₁.map fun f => phiTorusFn k hm f.fn (gffTimeReflect ω)).prod *
        (l₂.map fun f => phiTorusFn k hm f.fn ω).prod) ∂μ =
        P l₁ * P l₂ * torusListSchwinger k hm hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn) := by
    intro l₁ hl₁ l₂ hl₂
    let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
    have hL_supp : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i => by
      have hmem : L.get i ∈ L := List.get_mem L i
      simp only [L, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨f, hf, hEq⟩ | ⟨f, hf, hEq⟩
      · rw [← hEq]; exact (hP l₁ hl₁ f hf).2
      · rw [← hEq]; exact (hP l₂ hl₂ f hf).1
    have hintL := integrable_prod_phiTorusFn hR hk hm hlam (fun i => L.get i) hL_supp
    have hae_l1 : ∀ᵐ ω ∂μ, (l₁.map fun f => phiTorusFn k hm f.fn (gffTimeReflect ω)).prod =
        (l₁.map fun f => phiTorusFn k hm f.fn.reflect1 ω).prod := by
      have hall : ∀ᵐ ω ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm,
          ∀ i : Fin l₁.length, phiTorusFn k hm (l₁.get i).fn (gffTimeReflect ω) =
            phiTorusFn k hm (l₁.get i).fn.reflect1 ω :=
        ae_all_iff.mpr fun i => phiTorusFn_gffTimeReflect_ae k hm (l₁.get i).fn
      filter_upwards [ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le hall] with ω hω
      rw [list_prod_eq_fin_prod, list_prod_eq_fin_prod]
      exact Finset.prod_congr rfl fun i _ => hω i
    have hae_prod : (fun ω => (l₁.map fun f => phiTorusFn k hm f.fn (gffTimeReflect ω)).prod *
        (l₂.map fun f => phiTorusFn k hm f.fn ω).prod) =ᵐ[μ] fun ω => ∏ i : Fin L.length, phiTorusFn k hm (L.get i) ω := by
      filter_upwards [hae_l1] with ω h1
      rw [h1, ← list_prod_eq_fin_prod L (fun g => phiTorusFn k hm g ω)]
      simp only [L, List.map_append, List.prod_append, List.map_map]; rfl
    refine ⟨(hintL.congr hae_prod.symm).const_mul (P l₁ * P l₂), ?_⟩
    rw [integral_const_mul, integral_congr_ae hae_prod]; rfl
  have hexp : ∀ ω, posPolyTorusObs k hm P (gffTimeReflect ω) * posPolyTorusObs k hm P ω =
      ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ *
        ((l₁.map fun f => phiTorusFn k hm f.fn (gffTimeReflect ω)).prod *
          (l₂.map fun f => phiTorusFn k hm f.fn ω).prod) := fun ω => by
    unfold posPolyTorusObs Finsupp.sum
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum P.support fun l₁ hl₁ => integrable_finsetSum P.support fun l₂ hl₂ => (hint_pair l₁ hl₁ l₂ hl₂).1]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
  rw [integral_finsetSum P.support fun l₂ hl₂ => (hint_pair l₁ hl₁ l₂ hl₂).1]
  exact Finset.sum_congr rfl fun l₂ hl₂ => (hint_pair l₁ hl₁ l₂ hl₂).2.symm

private lemma torus_os_pos_and_euclid_le {R k : ℕ} (hR : 1 ≤ R) (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) (P : PosPolyR2)
    (hP : ∀ l ∈ P.support, ∀ f ∈ l, f.fn.SupportedIn R ∧ f.fn.reflect1.SupportedIn R) :
    0 ≤ (P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * torusListSchwinger k hm hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)) ∧
    (P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * torusListSchwinger k hm hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)) ≤
      (P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
        c₁ * c₂ * torusListSchwinger k hm hlam (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn)) := by
  let μ := torusMeasure (2 ^ k) (pow2_ge_one k) m hm lam hlam.le
  have hLm : 0 < torusMass (2 ^ k) m := by unfold torusMass; positivity
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := by unfold torusCoupling; positivity
  rw [torus_os_bilin_eq_integral hR hk hm hlam P hP]
  let G : GFFSample → ℝ := fun ω =>
    ∑ l ∈ P.support, |P l| * (l.map fun f => |phiTorusFn k hm f.fn ω|).prod
  have hG_int_tr : Integrable (fun ω => G (gffTimeReflect ω) * G ω) μ := by
    have hexp : ∀ ω, G (gffTimeReflect ω) * G ω =
        ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, |P l₁| * |P l₂| *
          ((l₁.map fun f => |phiTorusFn k hm f.fn (gffTimeReflect ω)|).prod *
            (l₂.map fun f => |phiTorusFn k hm f.fn ω|).prod) := fun ω => by
      dsimp only [G]; rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [hexp]
    refine integrable_finsetSum P.support fun l₁ hl₁ => integrable_finsetSum P.support fun l₂ hl₂ => ?_
    let L : List TestFnR2 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
    have hL_supp : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i => by
      have hmem : L.get i ∈ L := List.get_mem L i
      simp only [L, List.mem_append, List.mem_map] at hmem
      rcases hmem with ⟨f, hf, hEq⟩ | ⟨f, hf, hEq⟩
      · rw [← hEq]; exact (hP l₁ hl₁ f hf).2
      · rw [← hEq]; exact (hP l₂ hl₂ f hf).1
    have hintL := (integrable_prod_phiTorusFn hR hk hm hlam (fun i => L.get i) hL_supp).abs
    have hae_l1 : ∀ᵐ ω ∂μ, (l₁.map fun f => |phiTorusFn k hm f.fn (gffTimeReflect ω)|).prod =
        (l₁.map fun f => |phiTorusFn k hm f.fn.reflect1 ω|).prod := by
      have hall : ∀ᵐ ω ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm,
          ∀ i : Fin l₁.length, phiTorusFn k hm (l₁.get i).fn (gffTimeReflect ω) =
            phiTorusFn k hm (l₁.get i).fn.reflect1 ω :=
        ae_all_iff.mpr fun i => phiTorusFn_gffTimeReflect_ae k hm (l₁.get i).fn
      filter_upwards [ae_torus_of_ae_gff (pow2_ge_one k) hm hlam.le hall] with ω hω
      rw [list_prod_eq_fin_prod, list_prod_eq_fin_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [hω i]
    have hae_prod : (fun ω => (l₁.map fun f => |phiTorusFn k hm f.fn (gffTimeReflect ω)|).prod *
        (l₂.map fun f => |phiTorusFn k hm f.fn ω|).prod) =ᵐ[μ]
        fun ω => |∏ i : Fin L.length, phiTorusFn k hm (L.get i) ω| := by
      filter_upwards [hae_l1] with ω h1
      rw [h1, Finset.abs_prod, ← list_prod_eq_fin_prod L (fun g => |phiTorusFn k hm g ω|)]
      simp only [L, List.map_append, List.prod_append, List.map_map]; rfl
    exact (hintL.congr hae_prod.symm).const_mul (|P l₁| * |P l₂|)
  constructor
  · have hpos_M : ∀ M : ℕ, 0 ≤ ∫ ω, posPolyTorusObsApprox k hm P M (gffTimeReflect ω) *
        posPolyTorusObsApprox k hm P M ω ∂μ := fun M => by
      have htrig := isPosTimeTrig_posPolyTorusObsApprox k hm P M
      have hB_ex : ∃ B : ℝ, ∀ ω, |posPolyTorusObsApprox k hm P M ω| ≤ B := htrig.2.1
      obtain ⟨B, hB⟩ := hB_ex
      exact phi4_2d_os_reflection_positivity (torusMass (2 ^ k) m) hLm hlamL
        (inPosTimeL2Closure_of_trig _ hLm htrig) hB
    have hbd_M : ∀ M ω, |posPolyTorusObsApprox k hm P M ω| ≤ G ω := fun M ω => by
      unfold posPolyTorusObsApprox Finsupp.sum
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [list_prod_eq_fin_prod, list_prod_eq_fin_prod, Finset.abs_prod]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      have hsin : |Real.sin (((M : ℝ) + 1)⁻¹ * phiTorusFn k hm (l.get i).fn ω)| ≤
          |((M : ℝ) + 1)⁻¹ * phiTorusFn k hm (l.get i).fn ω| := Real.abs_sin_le_abs
      rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (M : ℝ) + 1))] at hsin
      calc ((M : ℝ) + 1) * |Real.sin (((M : ℝ) + 1)⁻¹ * phiTorusFn k hm (l.get i).fn ω)|
          ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1)⁻¹ * |phiTorusFn k hm (l.get i).fn ω|) :=
            mul_le_mul_of_nonneg_left hsin (by positivity)
        _ = |phiTorusFn k hm (l.get i).fn ω| := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hlim_pt : ∀ ω, Tendsto (fun M => posPolyTorusObsApprox k hm P M ω) atTop (nhds (posPolyTorusObs k hm P ω)) := fun ω => by
      unfold posPolyTorusObsApprox posPolyTorusObs Finsupp.sum
      refine tendsto_finsetSum _ fun l _ => (Tendsto.const_mul (P l) ?_)
      simp_rw [list_prod_eq_fin_prod]
      exact tendsto_finsetProd _ fun i _ => tendsto_nat_mul_sin_inv _
    have hlim_int : Tendsto (fun M => ∫ ω, posPolyTorusObsApprox k hm P M (gffTimeReflect ω) *
        posPolyTorusObsApprox k hm P M ω ∂μ) atTop
        (nhds (∫ ω, posPolyTorusObs k hm P (gffTimeReflect ω) * posPolyTorusObs k hm P ω ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun ω => G (gffTimeReflect ω) * G ω)
        (fun M => (((isPosTimeTrig_posPolyTorusObsApprox k hm P M).1.comp measurable_gffTimeReflect).mul
          (isPosTimeTrig_posPolyTorusObsApprox k hm P M).1).aestronglyMeasurable)
        hG_int_tr
        (fun M => Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hbd_M M _) (hbd_M M _) (abs_nonneg _)
            (Finset.sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (by rw [list_prod_eq_fin_prod]; exact Finset.prod_nonneg fun _ _ => abs_nonneg _)))
        (Eventually.of_forall fun ω => (hlim_pt (gffTimeReflect ω)).mul (hlim_pt ω))
    exact ge_of_tendsto hlim_int (Eventually.of_forall hpos_M)
  · have hmeas_X : Measurable (posPolyTorusObs k hm P) := by
      unfold posPolyTorusObs Finsupp.sum
      refine Finset.measurable_sum P.support fun l _ => measurable_const.mul ?_
      simp_rw [list_prod_eq_fin_prod]
      exact Finset.measurable_prod _ fun i _ => measurable_phiTorusFn k hm (l.get i).fn
    have hint_euclid_pair : ∀ l₁ ∈ P.support, ∀ l₂ ∈ P.support,
        Integrable (fun ω => P l₁ * P l₂ * ((l₁.map fun f => phiTorusFn k hm f.fn ω).prod *
          (l₂.map fun f => phiTorusFn k hm f.fn ω).prod)) μ := fun l₁ hl₁ l₂ hl₂ => by
      let L : List TestFnR2 := l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn
      have hL_supp : ∀ i : Fin L.length, (L.get i).SupportedIn R := fun i => by
        have hmem : L.get i ∈ L := List.get_mem L i
        simp only [L, List.mem_append, List.mem_map] at hmem
        rcases hmem with ⟨f, hf, hEq⟩ | ⟨f, hf, hEq⟩
        · rw [← hEq]; exact (hP l₁ hl₁ f hf).1
        · rw [← hEq]; exact (hP l₂ hl₂ f hf).1
      have hL_eq : ∀ ω, (l₁.map fun f => phiTorusFn k hm f.fn ω).prod *
          (l₂.map fun f => phiTorusFn k hm f.fn ω).prod = ∏ i : Fin L.length, phiTorusFn k hm (L.get i) ω :=
        fun ω => by rw [← list_prod_eq_fin_prod L (fun g => phiTorusFn k hm g ω)]; simp [L]; rfl
      simp_rw [hL_eq]; exact (integrable_prod_phiTorusFn hR hk hm hlam (fun i => L.get i) hL_supp).const_mul _
    have hsq_eq : (fun ω => (posPolyTorusObs k hm P ω) ^ 2) = fun ω =>
        ∑ l₁ ∈ P.support, ∑ l₂ ∈ P.support, P l₁ * P l₂ *
          ((l₁.map fun f => phiTorusFn k hm f.fn ω).prod * (l₂.map fun f => phiTorusFn k hm f.fn ω).prod) :=
      funext fun ω => by
        unfold posPolyTorusObs Finsupp.sum; rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun l₁ _ => Finset.sum_congr rfl fun l₂ _ => by ring
    have hint_sq : Integrable (fun ω => (posPolyTorusObs k hm P ω) ^ 2) μ := by
      rw [hsq_eq]
      exact integrable_finsetSum P.support fun l₁ hl₁ => integrable_finsetSum P.support fun l₂ hl₂ => hint_euclid_pair l₁ hl₁ l₂ hl₂
    have hmp : MeasurePreserving gffTimeReflect μ μ :=
      measurePreserving_gffTimeReflect_phi4 (torusMass (2 ^ k) m) hLm hlamL
    have hint_sq_tr : Integrable (fun ω => (posPolyTorusObs k hm P (gffTimeReflect ω)) ^ 2) μ :=
      (hmp.integrable_comp_emb (f := gffTimeReflectEquiv) gffTimeReflectEquiv.measurableEmbedding (g := fun ω => (posPolyTorusObs k hm P ω) ^ 2)).mpr hint_sq
    have hint_avg : Integrable (fun ω => ((posPolyTorusObs k hm P (gffTimeReflect ω)) ^ 2 +
        (posPolyTorusObs k hm P ω) ^ 2) / 2) μ := (hint_sq_tr.add hint_sq).div_const 2
    have hint_lhs : Integrable (fun ω => posPolyTorusObs k hm P (gffTimeReflect ω) * posPolyTorusObs k hm P ω) μ :=
      hint_avg.mono' ((hmeas_X.comp measurable_gffTimeReflect).mul hmeas_X).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [sq_nonneg (|posPolyTorusObs k hm P (gffTimeReflect ω)| - |posPolyTorusObs k hm P ω|),
            sq_abs (posPolyTorusObs k hm P (gffTimeReflect ω)), sq_abs (posPolyTorusObs k hm P ω)])
    have htr_eq : ∫ ω, (posPolyTorusObs k hm P (gffTimeReflect ω)) ^ 2 ∂μ = ∫ ω, (posPolyTorusObs k hm P ω) ^ 2 ∂μ :=
      (measurePreserving_gffTimeReflect_phi4 (torusMass (2 ^ k) m) hLm hlamL).integral_comp' (f := gffTimeReflectEquiv)
        (fun ω => (posPolyTorusObs k hm P ω) ^ 2)
    have hle : ∫ ω, posPolyTorusObs k hm P (gffTimeReflect ω) * posPolyTorusObs k hm P ω ∂μ ≤
        ∫ ω, (posPolyTorusObs k hm P ω) ^ 2 ∂μ := by
      have hmono := integral_mono hint_lhs hint_avg fun ω => by
        nlinarith [sq_nonneg (posPolyTorusObs k hm P (gffTimeReflect ω) - posPolyTorusObs k hm P ω)]
      rw [integral_div, integral_add hint_sq_tr hint_sq, htr_eq] at hmono; linarith
    refine hle.trans_eq ?_
    rw [hsq_eq, integral_finsetSum P.support fun l₁ hl₁ => integrable_finsetSum P.support fun l₂ hl₂ => hint_euclid_pair l₁ hl₁ l₂ hl₂]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
    rw [integral_finsetSum P.support fun l₂ hl₂ => hint_euclid_pair l₁ hl₁ l₂ hl₂]
    refine Finset.sum_congr rfl fun l₂ hl₂ => ?_
    rw [integral_const_mul]; congr 1
    let L : List TestFnR2 := l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn
    have hL_eq : (fun ω => (l₁.map fun f => phiTorusFn k hm f.fn ω).prod *
        (l₂.map fun f => phiTorusFn k hm f.fn ω).prod) = fun ω => ∏ i : Fin L.length, phiTorusFn k hm (L.get i) ω :=
      funext fun ω => by rw [← list_prod_eq_fin_prod L (fun g => phiTorusFn k hm g ω)]; simp [L]; rfl
    rw [hL_eq]; rfl

private lemma eventually_pow2_subseq_ge_os (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, N ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
  (eventually_ge_atTop N).mono fun j hj =>
    hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)

/-- **Exact Infinite-Volume `ℝ²` Osterwalder–Schrader Reflection Positivity:**
for every mass `m > 0`, every coupling `lam > 0`, and every positive-time polynomial `P : PosPolyR2`,
`0 ≤ phi4R2OSBilinFun m hm lam hlam P P`. -/
theorem phi4_r2_os_reflection_positivity (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (P : PosPolyR2) :
    0 ≤ phi4R2OSBilinFun m hm lam hlam P P := by
  obtain ⟨R, hR, hP⟩ := poly_exists_suppRadius P
  have hlim : Tendsto (fun j => P.sum fun l₁ c₁ => P.sum fun l₂ c₂ =>
      c₁ * c₂ * torusListSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam
        ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn))
      atTop (nhds (phi4R2OSBilinFun m hm lam hlam P P)) := by
    unfold phi4R2OSBilinFun Finsupp.sum
    exact tendsto_finsetSum _ fun l₁ _ => tendsto_finsetSum _ fun l₂ _ =>
      (tendsto_torusListSchwinger_subseq m hm lam hlam _).const_mul _
  exact ge_of_tendsto hlim ((eventually_pow2_subseq_ge_os m hm lam hlam (2 * R + 2)).mono fun j hj =>
    (torus_os_pos_and_euclid_le hR hj hm hlam P hP).1)

/-- Infinite-volume `ℝ²` Osterwalder–Schrader reflection bilinear form on `PosPolyR2`. -/
def phi4R2OSBilinForm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) : OSBilinearForm PosPolyR2 where
  toFun := phi4R2OSBilinFun m hm lam hlam
  add_left := phi4R2OSBilinFun_add_left m hm lam hlam
  smul_left := phi4R2OSBilinFun_smul_left m hm lam hlam
  symm := phi4R2OSBilinFun_symm m hm lam hlam
  pos_semidef := phi4_r2_os_reflection_positivity m hm lam hlam

/-! ### 2. Spatial Isometry, Time-Shift Symmetry, and Contraction Bound -/

/-- Spatial translation preserves the infinite-volume `ℝ²` OS inner product. -/
theorem phi4R2OSBilinForm_spaceShift (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (P Q : PosPolyR2) :
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm (posPolySpaceShift a P) (posPolySpaceShift a Q) =
      (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm P Q := by
  change phi4R2OSBilinFun m hm lam hlam (posPolySpaceShift a P) (posPolySpaceShift a Q) =
    phi4R2OSBilinFun m hm lam hlam P Q
  unfold phi4R2OSBilinFun posPolySpaceShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  have heq : ((l₁.map (PosTestFnR2.translateSpace a)).map fun f => f.fn.reflect1) ++
      (l₂.map (PosTestFnR2.translateSpace a)).map PosTestFnR2.fn =
      (((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn).map (TestFnR2.translate (0, a))) := by
    rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun f _ => by ext x; simp [PosTestFnR2.translateSpace]
  rw [heq, phi4R2ListSchwinger_map_translate]

/-- Positive-time shift `τ_t` (`t ≥ 0`) is symmetric for the infinite-volume `ℝ²` OS form. -/
theorem phi4R2OSBilinForm_timeShift_symm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (P Q : PosPolyR2) :
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm (posPolyTimeShift t ht P) Q =
      (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm P (posPolyTimeShift t ht Q) := by
  change phi4R2OSBilinFun m hm lam hlam (posPolyTimeShift t ht P) Q =
    phi4R2OSBilinFun m hm lam hlam P (posPolyTimeShift t ht Q)
  unfold phi4R2OSBilinFun posPolyTimeShift
  simp only [Finsupp.lmapDomain_apply]
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finset.sum_congr rfl fun l₁ _ => ?_
  dsimp only
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun l₂ _ => ?_
  dsimp only; congr 1
  rw [← phi4R2ListSchwinger_map_translate m hm lam hlam (t, 0)
    (((l₁.map (PosTestFnR2.translateTime t ht)).map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)]
  congr 1
  rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun f _ => by
    ext x; simp only [Function.comp_apply, TestFnR2.translate_toFun, TestFnR2.reflect1_toFun,
      PosTestFnR2.translateTime]; congr 1; ext <;> dsimp <;> ring

/-- `s`-independent Euclidean upper bound `B(τ_s P, τ_s P) ≤ E(P)` for all `s ≥ 0`. -/
theorem phi4R2OSBilinForm_timeShift_uniform_bound (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (P : PosPolyR2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (s : ℝ) (hs : 0 ≤ s),
      (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
        (posPolyTimeShift s hs P) (posPolyTimeShift s hs P) ≤ M := by
  let E : PosPolyR2 → ℝ := fun Q => Q.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * phi4R2ListSchwinger m hm lam hlam (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn)
  have hle_E : ∀ Q : PosPolyR2, phi4R2OSBilinFun m hm lam hlam Q Q ≤ E Q := fun Q => by
    obtain ⟨R, hR, hQ⟩ := poly_exists_suppRadius Q
    have hlimL : Tendsto (fun j => Q.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
        c₁ * c₂ * torusListSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam
          ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn))
        atTop (nhds (phi4R2OSBilinFun m hm lam hlam Q Q)) := by
      unfold phi4R2OSBilinFun Finsupp.sum
      exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
        (tendsto_torusListSchwinger_subseq m hm lam hlam _).const_mul _
    have hlimR : Tendsto (fun j => Q.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
        c₁ * c₂ * torusListSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam
          (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn))
        atTop (nhds (E Q)) := by
      dsimp only [E]; unfold Finsupp.sum
      exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
        (tendsto_torusListSchwinger_subseq m hm lam hlam _).const_mul _
    exact le_of_tendsto_of_tendsto hlimL hlimR
      ((eventually_pow2_subseq_ge_os m hm lam hlam (2 * R + 2)).mono fun j hj =>
        (torus_os_pos_and_euclid_le hR hj hm hlam Q hQ).2)
  have hE_shift : ∀ (s : ℝ) (hs : 0 ≤ s), E (posPolyTimeShift s hs P) = E P := fun s hs => by
    dsimp only [E]; unfold posPolyTimeShift; simp only [Finsupp.lmapDomain_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    dsimp only
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    dsimp only; congr 1
    have heq : (l₁.map (PosTestFnR2.translateTime s hs)).map PosTestFnR2.fn ++
        (l₂.map (PosTestFnR2.translateTime s hs)).map PosTestFnR2.fn =
        (l₁.map PosTestFnR2.fn ++ l₂.map PosTestFnR2.fn).map (TestFnR2.translate (s, 0)) := by
      rw [List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]; rfl
    rw [heq, phi4R2ListSchwinger_map_translate]
  exact ⟨E P, (phi4_r2_os_reflection_positivity m hm lam hlam P).trans (hle_E P), fun s hs =>
    (hle_E (posPolyTimeShift s hs P)).trans_eq (hE_shift s hs)⟩

/-- **OS Contraction Bound for Positive-Time Shifts (`B(τ_t P, τ_t P) ≤ B(P, P)`):**
proved via iterated OS Cauchy–Schwarz and the `s`-independent Euclidean upper bound. -/
theorem phi4R2OSBilinForm_timeShift_contraction (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) (P : PosPolyR2) :
    (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
        (posPolyTimeShift t ht P) (posPolyTimeShift t ht P) ≤
      (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm P P := by
  let B := (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm
  have hSymm := (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_isSymm
  have hPos := (phi4R2OSBilinForm m hm lam hlam).toMathlibBilinForm_pos
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s),
      (B (posPolyTimeShift s hs P) (posPolyTimeShift s hs P)) ^ 2 ≤
        B P P * B (posPolyTimeShift (2 * s) (by positivity) P) (posPolyTimeShift (2 * s) (by positivity) P) := by
    intro s hs
    have heq : B (posPolyTimeShift s hs P) (posPolyTimeShift s hs P) =
        B P (posPolyTimeShift (2 * s) (by positivity) P) := by
      rw [phi4R2OSBilinForm_timeShift_symm m hm lam hlam hs P (posPolyTimeShift s hs P)]
      have h2 : posPolyTimeShift s hs (posPolyTimeShift s hs P) = posPolyTimeShift (2 * s) (by positivity) P := by
        have hcomp := congrArg (fun L : PosPolyR2 →ₗ[ℝ] PosPolyR2 => L P) (posPolyTimeShift_add hs hs)
        simpa [two_mul] using hcomp.symm
      rw [h2]
    rw [heq]; exact bilinForm_cauchy_schwarz B hSymm hPos P _
  have hiter : ∀ n : ℕ,
      (B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P)) ^ (2 ^ n) ≤
        (B P P) ^ (2 ^ n - 1) *
          B (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)
            (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      have hpow_eq : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
      have hsub_eq : 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 := by omega
      have hshift2 : posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) =
          posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) := by
        congr 1; ring
      have hsq : ((B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P)) ^ (2 ^ n)) ^ 2 ≤
          ((B P P) ^ (2 ^ n - 1) * B (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)
            (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (hPos _) _) ih 2
      rw [← pow_mul, ← hpow_eq] at hsq
      refine hsq.trans ?_
      rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
      calc (B P P) ^ (2 * (2 ^ n - 1)) * (B (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)
            (posPolyTimeShift ((2 ^ n : ℝ) * t) (by positivity) P)) ^ 2
          ≤ (B P P) ^ (2 * (2 ^ n - 1)) * (B P P * B (posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) P)
              (posPolyTimeShift (2 * ((2 ^ n : ℝ) * t)) (by positivity) P)) :=
            mul_le_mul_of_nonneg_left (hstep _ (by positivity)) (pow_nonneg (hPos _) _)
        _ = (B P P) ^ (2 * (2 ^ n - 1) + 1) * B (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P)
              (posPolyTimeShift ((2 ^ (n + 1) : ℝ) * t) (by positivity) P) := by
            rw [hshift2, pow_succ (B P P)]; ring
        _ = _ := by rw [hsub_eq]
  rcases eq_or_lt_of_le (hPos P) with h0 | hpos
  · have h1 := hstep t ht; rw [← h0, zero_mul] at h1
    have hzero : B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
    linarith
  · by_contra hgt; push Not at hgt
    obtain ⟨M, _, hM⟩ := phi4R2OSBilinForm_timeShift_uniform_bound m hm lam hlam P
    let r : ℝ := B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P) / B P P
    have hr1 : 1 < r := (one_lt_div hpos).mpr hgt
    obtain ⟨n, hn⟩ := exists_nat_gt ((M / B P P) / (r - 1))
    have hbern : 1 + (n : ℝ) * (r - 1) ≤ r ^ (2 ^ n) := by
      have h1 : 1 + ((2 ^ n : ℕ) : ℝ) * (r - 1) ≤ (1 + (r - 1)) ^ (2 ^ n) :=
        one_add_mul_le_pow (by linarith) (2 ^ n)
      have h2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      have h3 : (n : ℝ) * (r - 1) ≤ ((2 ^ n : ℕ) : ℝ) * (r - 1) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      rw [add_sub_cancel] at h1; linarith
    have hupper : r ^ (2 ^ n) ≤ M / B P P := by
      dsimp only [r]; rw [div_pow, div_le_div_iff₀ (pow_pos hpos _) hpos]
      have hi := hiter n
      have hMn := hM ((2 ^ n : ℝ) * t) (by positivity)
      have hpow_split : (B P P) ^ (2 ^ n) = (B P P) ^ (2 ^ n - 1) * B P P := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
      have hstep1 : (B (posPolyTimeShift t ht P) (posPolyTimeShift t ht P)) ^ (2 ^ n) ≤
          (B P P) ^ (2 ^ n - 1) * M :=
        hi.trans (mul_le_mul_of_nonneg_left hMn (pow_nonneg hpos.le _))
      nlinarith [pow_nonneg hpos.le (2 ^ n - 1)]
    have hmul := (div_lt_iff₀ (by linarith : 0 < r - 1)).mp hn
    linarith

end

end SymmetryPhysics.QFT2D.Phi42D
