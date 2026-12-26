/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalThetaWitnesses
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismReembedAndBowl

/-!
# Vertical Homotopy Cylinder and Smooth Radial Bowl Null-Bordism

1. **`thetaBordism_of_verticalHomotopy`:** a continuous vertical homotopy of `NormalThetaStructure θ`
   lifts over the same embedding `s.e` produces a collared straight-cylinder `ThetaBordism`.
2. **`nonempty_thetaBordism_s1Spin_empty` & `thetaBordismGroup_s1Spin_eq_zero`:** explicit smooth
   radial bowl on `Metric.ball 0 (1 + δ) ⊂ ℝ²` with global normal `Spin` framing matching
   `s1NormalFrame`, proving `ThetaBordismGroup.mk (s1SpinThetaManifold k N m hk hN) = 0`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Vertical Homotopy Cylinder -/

section VerticalHomotopy

/-- A continuous vertical homotopy of `NormalThetaStructure θ` lifts over the same embedding `s.e`
induces a collared straight-cylinder `ThetaBordism`. -/
def thetaBordism_of_verticalHomotopy {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (lift₂ : NormalThetaStructure θ
      ⟨normalGaussMap n s.e s.e_imm hN, continuous_normalGaussMap s.e_smooth s.e_imm hN⟩)
    (H : C(unitInterval × s.M, θ.B))
    (hH0 : ∀ x, H (0, x) = s.lift.lift x) (hH1 : ∀ x, H (1, x) = lift₂.lift x)
    (hHmap : ∀ u x, θ.map (H (u, x)) = normalGaussMap n s.e s.e_imm hN x) :
    ThetaBordism hN1 s { s with lift := lift₂ } := by
  let J : Opens ℝ := ⟨Set.Ioo (-(1 / 4 : ℝ)) (1 + 1 / 4), isOpen_Ioo⟩
  let E : ProdOpen s.M J → EuclideanSpace ℝ (Fin (n + k + 1)) := fun p => snocVec (n + k) (s.e p.val.1, p.val.2.1)
  have hE_sm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E :=
    (snocVec (n + k)).contDiff.contMDiff.comp <|
      (s.e_smooth.comp (contMDiff_fst.comp ProdOpen.diffeo.symm.contMDiff)).prodMk_space
        (contMDiff_subtype_val.comp (contMDiff_snd.comp ProdOpen.diffeo.symm.contMDiff))
  have hE_inj : Injective E := fun ⟨⟨x₁, r₁⟩⟩ ⟨⟨x₂, r₂⟩⟩ h => by
    have hp := (snocVec (n + k)).injective h
    exact congrArg ProdOpen.mk (Prod.ext (s.e_inj (Prod.mk.inj hp).1) (Subtype.ext (Prod.mk.inj hp).2))
  have hE_imm : ∀ p : ProdOpen s.M J, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p) := fun p => by
    have hcomp := mfderiv_comp p.val ((hE_sm (ProdOpen.diffeo p.val)).mdifferentiableAt (by simp))
      ((ProdOpen.diffeo.contMDiff p.val).mdifferentiableAt (by simp))
    have hpr : ∀ v : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) p.val,
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (E ∘ ProdOpen.diffeo) p.val v : _) =
          snocVec (n + k) (mfderiv (𝓡 n) (𝓡 (n + k)) s.e p.val.1 v.1, v.2) := fun v => by
      have h1 := ((s.e_smooth p.val.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.val (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p.val))
      have h2 := (hasMFDerivAt_opens_val_real p.val.2).comp p.val (hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := p.val))
      have hsn : HasMFDerivAt ((𝓡 (n + k)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (snocVec (n + k))
          (s.e p.val.1, p.val.2.1) (snocVec (n + k)).toContinuousLinearMap :=
        ⟨(snocVec (n + k)).continuous.continuousAt, (snocVec (n + k)).toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt⟩
      have hEq : E ∘ ProdOpen.diffeo (n := n) = snocVec (n + k) ∘ fun y : s.M × J => (s.e y.1, y.2.1) := rfl
      rw [hEq]
      exact congrArg (fun L => L v) (hsn.comp p.val (h1.prodMk h2)).mfderiv
    have hinj_d : Injective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (E ∘ ProdOpen.diffeo) p.val) := fun a b hab => by
      have h := (snocVec (n + k)).injective ((hpr a).symm.trans (hab.trans (hpr b)))
      exact Prod.ext (s.e_imm p.val.1 (Prod.mk.inj h).1) (Prod.mk.inj h).2
    intro w₁ w₂ hw
    obtain ⟨a₁, rfl⟩ := prodOpen_diffeo_mfderiv_surj p w₁
    obtain ⟨a₂, rfl⟩ := prodOpen_diffeo_mfderiv_surj p w₂
    exact congrArg _ (hinj_d (by rw [hcomp]; exact hw))
  have hgauss : ∀ p : ProdOpen s.M J,
      bordismNormalGaussMap n E hE_imm hN1 p = normalGaussMap n s.e s.e_imm hN p.val.1 := fun ⟨⟨x, r⟩⟩ =>
    bordismNormalGaussMap_eq_normalGaussMap_of_straight s.e_imm hE_imm hN1
      (normalSubspace_prodOpen_straight s.e_smooth s.e_imm hE_sm hE_imm Subset.rfl (fun _ _ _ => rfl) x r.1 r.2)
  exact
    { L := 1, L_pos := zero_lt_one, δ := 1 / 4, δ_pos := by norm_num, δ_lt := by norm_num
      U := ProdOpen s.M J, E := E, E_smooth := hE_sm, E_inj := hE_inj, E_imm := hE_imm
      tau_bounds := fun ⟨⟨_, r⟩⟩ => by
        have hr : -(1 / 4 : ℝ) < r.1 ∧ r.1 < 1 + 1 / 4 := r.2
        simp only [E, snocVec_last]; exact hr
      slab_compact := by
        simpa [E, snocVec_last] using prodOpen_isCompact_Icc (M := s.M) (by norm_num : (-(1 / 4 : ℝ)) < 0) (by norm_num : (1 : ℝ) < 1 + 1 / 4)
      leftCollar := prodOpenSubCollar (M := s.M) (a := -(1 / 4)) (b := 1 + 1 / 4) (c := -(1 / 4)) (d := 1 / 4)
        le_rfl (by norm_num) (fun p => E p (Fin.last (n + k)) < 1 / 4)
        (isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_sm.continuous) continuous_const)
        fun ⟨⟨_, r⟩⟩ => by have hr : -(1 / 4 : ℝ) < r.1 := r.2.1; simp only [E, snocVec_last, Set.mem_Ioo]; exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
      rightCollar := prodOpenSubCollar (M := s.M) (a := -(1 / 4)) (b := 1 + 1 / 4) (c := 1 - 1 / 4) (d := 1 + 1 / 4)
        (by norm_num) le_rfl (fun p => 1 - 1 / 4 < E p (Fin.last (n + k)))
        (isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_sm.continuous))
        fun ⟨⟨_, r⟩⟩ => by have hr : r.1 < 1 + 1 / 4 := r.2.2; simp only [E, snocVec_last, Set.mem_Ioo]; exact ⟨fun h => ⟨h, hr⟩, fun h => h.1⟩
      leftCollar_E := fun _ _ => rfl
      rightCollar_E := fun _ _ => rfl
      F := s.f.comp ⟨fun p => p.val.1, continuous_fst.comp ProdOpen.toProdHomeo.continuous⟩
      leftCollar_F := fun _ _ => rfl
      rightCollar_F := fun _ _ => rfl
      lift := ⟨⟨fun p => H (clampUnit (2 * p.val.2.1 - 1 / 2), p.val.1),
          H.continuous.comp ((continuous_clampUnit.comp ((continuous_const.mul (continuous_subtype_val.comp
            (continuous_snd.comp ProdOpen.toProdHomeo.continuous))).sub continuous_const)).prodMk
            (continuous_fst.comp ProdOpen.toProdHomeo.continuous))⟩,
        fun p => (hHmap _ _).trans (hgauss p).symm⟩
      leftCollar_lift := fun x r => by
        change H (clampUnit (2 * r.1 - 1 / 2), x) = s.lift.lift x
        rw [clampUnit_of_nonpos (by linarith [r.2.2]), hH0 x]
      rightCollar_lift := fun y r => by
        change H (clampUnit (2 * r.1 - 1 / 2), y) = lift₂.lift y
        rw [clampUnit_of_one_le (by linarith [r.2.1]), hH1 y] }

end VerticalHomotopy

/-! ### 2. Smooth Radial Bowl Null-Bordism for `s1SpinThetaManifold` -/

section RadialBowl

private def bowlChi (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 1)
private lemma contDiff_bowlChi : ContDiff ℝ ∞ bowlChi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
private lemma bowlChi_of_le {s : ℝ} (hs : s ≤ 1 / 4) : bowlChi s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
private lemma bowlChi_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) : bowlChi s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

private lemma exists_bowl_c :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 8 ∧ ∀ s : ℝ, c * |deriv bowlChi s| ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_abs.comp (contDiff_bowlChi.continuous_deriv (by simp))).continuousOn
  let M₀ : ℝ := max M 1; have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨min (1 / 8) (1 / (2 * M₀)), lt_min (by norm_num) (by positivity), min_le_left _ _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (0 : ℝ) 1
  · have hle : |deriv bowlChi s| ≤ M₀ := by have h1 := hM s hs; simp only [Function.comp_apply, Real.norm_eq_abs, abs_abs] at h1; exact h1.trans (le_max_left M 1)
    have hmul := mul_le_mul (min_le_right (1 / 8) (1 / (2 * M₀))) hle (abs_nonneg _) (by positivity)
    have hsimp : (1 / (2 * M₀)) * M₀ = 1 / 2 := by field_simp [hM₀.ne']
    linarith
  · have hzero : deriv bowlChi s = 0 := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with hlt | hgt
      · exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Iio_mem_nhds (by linarith : s < 1 / 4)) fun t ht => bowlChi_of_le (le_of_lt ht))).deriv
      · exact ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds (by linarith : 1 / 2 < s)) fun t ht => bowlChi_of_ge (le_of_lt ht))).deriv
    rw [hzero, abs_zero, mul_zero]; norm_num

private lemma bowl_norm_sq_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) y := by
  have h1 := (hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)
  have h2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) => ⟪t, t⟫) ((2 : ℝ) • innerSL ℝ y) y :=
    h1.congr_fderiv (by ext v; simp [real_inner_comm]; ring)
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (real_inner_self_eq_norm_sq z).symm)

private lemma stiefelToGr_padStiefel_eq_bordismNormalGaussMap {n k N : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] {E : U → EuclideanSpace ℝ (Fin (n + k + 1))}
    (himm : ∀ z : U, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z)) (hN1 : n + k + 1 ≤ N) {z : U}
    (F : Stiefel k (n + k + 1)) (hcols : ∀ a : Fin k, stiefelCol F a ∈ normalSubspace (n + 1) E z) :
    stiefelToGr (padStiefel hN1 F) = bordismNormalGaussMap n E himm hN1 z := by
  let P := bordismNormalGaussMap n E himm hN1 z; let Q := stiefelToGr (padStiefel hN1 F)
  have hPF : P.1 * (padStiefel hN1 F).1 = (padStiefel hN1 F).1 := by
    ext i a
    have hcol : (fun j : Fin N => (padStiefel hN1 F).1 j a) = (padVec hN1 (stiefelCol F a) : Fin N → ℝ) := by
      funext j; by_cases hj : j.1 < n + k + 1
      · change (if h : j.1 < n + k + 1 then F.1 ⟨j.1, h⟩ a else 0) = _; rw [dif_pos hj, padVec_apply_lt hN1 _ hj]; rfl
      · change (if h : j.1 < n + k + 1 then F.1 ⟨j.1, h⟩ a else 0) = _; rw [dif_neg hj, padVec_apply_ge hN1 _ (not_lt.mp hj)]
    change (P.1 *ᵥ fun j => (padStiefel hN1 F).1 j a) i = (padStiefel hN1 F).1 i a
    rw [hcol]
    have hmv : P.1 *ᵥ (padVec hN1 (stiefelCol F a) : Fin N → ℝ) = (padVec hN1 (stiefelCol F a) : Fin N → ℝ) := by
      change bordismNormalProjMatrix n E hN1 z *ᵥ _ = _
      rw [bordismNormalProjMatrix_mulVec]
      change (padVec hN1 (normalProj (n + 1) E z (projVec hN1 (padVec hN1 (stiefelCol F a)))) : Fin N → ℝ) = _
      rw [projVec_padVec]
      dsimp only [normalProj]
      rw [Submodule.starProjection_eq_self_iff.mpr (hcols a)]
    rw [congrFun hmv i]; exact (congrFun hcol i).symm
  have hPQ : P.1 * Q.1 = Q.1 := by
    change P.1 * ((padStiefel hN1 F).1 * (padStiefel hN1 F).1ᵀ) = (padStiefel hN1 F).1 * (padStiefel hN1 F).1ᵀ
    rw [← Matrix.mul_assoc, hPF]
  have hQP : Q.1 * P.1 = Q.1 := by
    have := congrArg Matrix.transpose hPQ; rwa [Matrix.transpose_mul, Q.2.1, P.2.1] at this
  let D : Matrix (Fin N) (Fin N) ℝ := P.1 - Q.1
  have hDD : Dᵀ * D = D := by
    rw [show Dᵀ = D by simp only [D, Matrix.transpose_sub, P.2.1, Q.2.1]]
    simp only [D, Matrix.sub_mul, Matrix.mul_sub, P.2.2.1, Q.2.2.1, hPQ, hQP, sub_self, sub_zero]
  have hsum : ∑ i : Fin N, ∑ j : Fin N, (D j i) ^ 2 = 0 := by
    have htr : (Dᵀ * D).trace = 0 := by rw [hDD]; simp only [D, Matrix.trace_sub, P.2.2.2, Q.2.2.2, sub_self]
    linarith [show (Dᵀ * D).trace = ∑ i : Fin N, ∑ j : Fin N, (D j i) ^ 2 by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]]
  refine Subtype.ext (eq_of_sub_eq_zero (by
    ext j i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => Finset.sum_nonneg fun s _ => sq_nonneg (D s r)).mp hsum i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (D r i)).mp hi j (Finset.mem_univ j)))).symm

/-- Explicit collared `Spin` null-bordism of `s1SpinThetaManifold k N m hk hN` via a smoothed
radial bowl in `ℝ^{1+k+1}` (`1 ≤ k`, `1 + k + 1 ≤ N`). -/
theorem nonempty_thetaBordism_s1Spin_empty (k N m : ℕ) (hk : 1 ≤ k) (hN1 : 1 + k + 1 ≤ N) :
    Nonempty (ThetaBordism hN1 (s1SpinThetaManifold k N m hk (by omega))
      (ThetaSingularManifold.empty 1 k N (by omega) (spinStructure k N m) PUnit)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  obtain ⟨c, hc_pos, hc_le, hc_deriv⟩ := exists_bowl_c
  let g : ℝ → ℝ := fun s => s + c * (1 - bowlChi s)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul (contDiff_const.sub contDiff_bowlChi))
  have hg_deriv : ∀ s, HasDerivAt g (1 - c * deriv bowlChi s) s := fun s =>
    ((hasDerivAt_id s).add
      ((((contDiff_bowlChi.differentiable (by simp) s).hasDerivAt.const_sub 1).const_mul c))).congr_deriv (by ring)
  have hg_deriv_pos : ∀ s, 1 / 2 ≤ deriv g s := fun s => by
    rw [(hg_deriv s).deriv]
    have habs : c * deriv bowlChi s ≤ c * |deriv bowlChi s| := mul_le_mul_of_nonneg_left (le_abs_self _) hc_pos.le
    linarith [hc_deriv s]
  have hg_mono : StrictMono g :=
    strictMono_of_deriv_pos fun s => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hg_deriv_pos s)
  have hg_eq_of_ge : ∀ {s}, 1 / 2 ≤ s → g s = s := fun {s} hs => by simp [g, bowlChi_of_ge hs]
  have hdg_eq_one : ∀ {s}, 1 / 2 < s → deriv g s = 1 := fun {s} hs =>
    ((hasDerivAt_id s).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hs) fun t ht => hg_eq_of_ge (le_of_lt ht))).deriv
  have hg_pos_of_nonneg : ∀ {s}, 0 ≤ s → c ≤ g s := fun {s} hs => by
    have h0 : g 0 = c := by simp [g, bowlChi_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [← h0]; exact hg_mono.monotone hs
  have hg_pos_nhds : ∀ s, 0 ≤ s → 0 < g s := fun s hs => lt_of_lt_of_le hc_pos (hg_pos_of_nonneg hs)
  let α : ℝ → ℝ := fun s => (Real.sqrt (g s))⁻¹
  let β : ℝ → ℝ := fun s => 1 - Real.sqrt (g s)
  have hsqrt_cd : ∀ s, 0 ≤ s → ContDiffAt ℝ ∞ (fun t => Real.sqrt (g t)) s := fun s hs =>
    hg_cd.contDiffAt.sqrt (hg_pos_nhds s hs).ne'
  have hα_cd : ∀ s, 0 ≤ s → ContDiffAt ℝ ∞ α s := fun s hs =>
    (hsqrt_cd s hs).inv (Real.sqrt_ne_zero'.mpr (hg_pos_nhds s hs))
  have hβ_cd : ∀ s, 0 ≤ s → ContDiffAt ℝ ∞ β s := fun s hs => contDiffAt_const.sub (hsqrt_cd s hs)
  have hsqrt_deriv : ∀ s, 0 ≤ s → HasDerivAt (fun t => Real.sqrt (g t)) (deriv g s / (2 * Real.sqrt (g s))) s := fun s hs =>
    ((Real.hasDerivAt_sqrt (hg_pos_nhds s hs).ne').comp s (hg_cd.differentiable (by simp) s).hasDerivAt).congr_deriv (by ring)
  have hα_deriv : ∀ s, 0 ≤ s → HasDerivAt α (-(deriv g s) / (2 * g s * Real.sqrt (g s))) s := fun s hs => by
    have hsq_pos : 0 < Real.sqrt (g s) := Real.sqrt_pos.mpr (hg_pos_nhds s hs)
    refine ((hsqrt_deriv s hs).inv hsq_pos.ne').congr_deriv ?_
    have hsq2 : Real.sqrt (g s) ^ 2 = g s := Real.sq_sqrt (hg_pos_nhds s hs).le
    field_simp [hsq_pos.ne', (hg_pos_nhds s hs).ne']; rw [hsq2]
  have hβ_deriv : ∀ s, 0 ≤ s → HasDerivAt β (-(deriv g s) / (2 * Real.sqrt (g s))) s := fun s hs =>
    ((hsqrt_deriv s hs).const_sub 1).congr_deriv (by ring)
  let δ : ℝ := min (1 / 8) (Real.sqrt c / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (Real.sqrt_pos.mpr hc_pos))
  have hδ_le8 : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_lt_sqrt : δ < Real.sqrt c := lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.sqrt_pos.mpr hc_pos))
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 (1 + δ), isOpen_ball⟩
  let E_raw : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun y =>
    snocVec (1 + k) (padVec (by omega : 2 ≤ 1 + k) (α (‖y‖ ^ 2) • y), β (‖y‖ ^ 2))
  let E : U → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun y => E_raw y.1
  have hnorm_sq_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ 2) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ 2) = fun y => ⟪y, y⟫ from funext fun y => (real_inner_self_eq_norm_sq y).symm]
    exact contDiff_id.inner ℝ contDiff_id
  have hE_raw_cd : ContDiff ℝ ∞ E_raw := contDiff_iff_contDiffAt.mpr fun y => by
    have hα_y : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => α (‖z‖ ^ 2)) y :=
      (hα_cd (‖y‖ ^ 2) (sq_nonneg _)).comp (g := α) y hnorm_sq_cd.contDiffAt
    have hβ_y : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => β (‖z‖ ^ 2)) y :=
      (hβ_cd (‖y‖ ^ 2) (sq_nonneg _)).comp (g := β) y hnorm_sq_cd.contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) =>
        padVec (by omega : 2 ≤ 1 + k) (α (‖z‖ ^ 2) • z)) y :=
      (padVec (by omega : 2 ≤ 1 + k)).contDiff.contDiffAt.comp y (hα_y.smul contDiffAt_id)
    exact (snocVec (1 + k)).contDiff.contDiffAt.comp y (h1.prodMk hβ_y)
  have hE_sm : ContMDiff (𝓡 2) (𝓡 (1 + k + 1)) ∞ E := hE_raw_cd.contMDiff.comp contMDiff_subtype_val
  have hE_raw_fderiv : ∀ y v, fderiv ℝ E_raw y v =
      snocVec (1 + k) (padVec (by omega : 2 ≤ 1 + k)
        (α (‖y‖ ^ 2) • v + (2 * deriv α (‖y‖ ^ 2) * ⟪y, v⟫) • y),
        2 * deriv β (‖y‖ ^ 2) * ⟪y, v⟫) := fun y v => by
    have hns := bowl_norm_sq_hasFDerivAt y
    have hα_f0 := (hα_deriv (‖y‖ ^ 2) (sq_nonneg _)).comp_hasFDerivAt y hns
    have hα_f : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => α (‖z‖ ^ 2))
        ((deriv α (‖y‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ y)) y :=
      hα_f0.congr_fderiv (by rw [(hα_deriv (‖y‖ ^ 2) (sq_nonneg _)).deriv])
    have hβ_f0 := (hβ_deriv (‖y‖ ^ 2) (sq_nonneg _)).comp_hasFDerivAt y hns
    have hβ_f : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) => β (‖z‖ ^ 2))
        ((deriv β (‖y‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ y)) y :=
      hβ_f0.congr_fderiv (by rw [(hβ_deriv (‖y‖ ^ 2) (sq_nonneg _)).deriv])
    have hsn : HasFDerivAt E_raw _ y :=
      (snocVec (1 + k)).hasFDerivAt.comp y (((padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.comp y (hα_f.smul (hasFDerivAt_id y))).prodMk hβ_f)
    rw [hsn.fderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    exact congrArg (snocVec (1 + k)) (Prod.ext
      (congrArg (padVec (by omega : 2 ≤ 1 + k)) (by
        simp only [id_eq]
        rw [show deriv α (‖y‖ ^ 2) * (2 * ⟪y, v⟫) = 2 * deriv α (‖y‖ ^ 2) * ⟪y, v⟫ by ring]))
      (by ring))
  have hE_mfderiv : ∀ (y : U) (v : EuclideanSpace ℝ (Fin 2)),
      (mfderiv (𝓡 2) (𝓡 (1 + k + 1)) E y v : EuclideanSpace ℝ (Fin (1 + k + 1))) = fderiv ℝ E_raw y.1 v := fun y v => by
    have hsub : HasMFDerivAt (𝓡 2) (𝓡 2) (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) y
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      refine ⟨continuous_subtype_val.continuousAt, ?_⟩
      have hev : (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) y).symm) =ᶠ[𝓝 y.1] id := by
        filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 2)) y).open_target.mem_nhds (mem_chart_target _ y)] with t ht
        exact (chartAt (EuclideanSpace ℝ (Fin 2)) y).right_inv ht
      exact ((hasFDerivAt_id y.1).congr_of_eventuallyEq hev).hasFDerivWithinAt
    have hE_eq : E = E_raw ∘ Subtype.val := rfl
    rw [hE_eq]
    exact congrArg (fun L => L v) (((hE_raw_cd.differentiable (by simp) y.1).hasFDerivAt.hasMFDerivAt.comp y hsub).mfderiv)
  have hE_inj : Injective E := fun y₁ y₂ h => by
    have hp := (snocVec (1 + k)).injective h
    have hsq : Real.sqrt (g (‖y₁.1‖ ^ 2)) = Real.sqrt (g (‖y₂.1‖ ^ 2)) := by
      have hβ : β (‖y₁.1‖ ^ 2) = β (‖y₂.1‖ ^ 2) := (Prod.mk.inj hp).2; dsimp [β] at hβ; linarith
    have hns : ‖y₁.1‖ ^ 2 = ‖y₂.1‖ ^ 2 := hg_mono.injective
      ((Real.sqrt_inj (hg_pos_nhds _ (sq_nonneg _)).le (hg_pos_nhds _ (sq_nonneg _)).le).mp hsq)
    have hpad : α (‖y₁.1‖ ^ 2) • y₁.1 = α (‖y₂.1‖ ^ 2) • y₂.1 := by
      have h1 := congrArg (projVec (by omega : 2 ≤ 1 + k)) (Prod.mk.inj hp).1
      rwa [projVec_padVec, projVec_padVec] at h1
    rw [hns] at hpad
    exact Subtype.ext (smul_right_injective _ (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hg_pos_nhds _ (sq_nonneg _)))) hpad)
  have hE_imm : ∀ y : U, Injective (mfderiv (𝓡 2) (𝓡 (1 + k + 1)) E y) := fun y v₁ v₂ hv => by
    have hker : ∀ v : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 (1 + k + 1)) E y v : EuclideanSpace ℝ (Fin (1 + k + 1))) = 0 → v = 0 := fun v hv0 => by
      rw [hE_mfderiv, hE_raw_fderiv] at hv0
      have hp := (snocVec (1 + k)).injective (hv0.trans (map_zero _).symm)
      have hdβ_neg : deriv β (‖y.1‖ ^ 2) < 0 := by
        rw [(hβ_deriv (‖y.1‖ ^ 2) (sq_nonneg _)).deriv]
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (lt_of_lt_of_le (by norm_num) (hg_deriv_pos _)))
          (mul_pos two_pos (Real.sqrt_pos.mpr (hg_pos_nhds _ (sq_nonneg _))))
      have hinner : ⟪y.1, v⟫ = 0 := (mul_eq_zero.mp (Prod.mk.inj hp).2).resolve_left (mul_ne_zero two_ne_zero hdβ_neg.ne)
      have hpad0 := congrArg (projVec (by omega : 2 ≤ 1 + k)) (Prod.mk.inj hp).1
      simp only [projVec_padVec, map_zero, hinner, mul_zero, zero_smul, add_zero] at hpad0
      exact (smul_eq_zero.mp hpad0).resolve_left (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hg_pos_nhds _ (sq_nonneg _))))
    exact sub_eq_zero.mp (hker (v₁ - v₂) (by rw [map_sub, hv, sub_self]))
  have hE_last : ∀ y : U, E y (Fin.last (1 + k)) = β (‖y.1‖ ^ 2) := fun y => snocVec_last _ _
  have hβ_lt : ∀ y : U, β (‖y.1‖ ^ 2) < 1 - δ := fun y => by
    have h1 : Real.sqrt c ≤ Real.sqrt (g (‖y.1‖ ^ 2)) := Real.sqrt_le_sqrt (hg_pos_of_nonneg (sq_nonneg _))
    dsimp [β]; linarith
  have hβ_gt : ∀ y : U, -δ < β (‖y.1‖ ^ 2) := fun y => by
    have hy : ‖y.1‖ < 1 + δ := mem_ball_zero_iff.mp y.2
    have hgle : g (‖y.1‖ ^ 2) < (1 + δ) ^ 2 := by
      by_cases h : 1 / 2 ≤ ‖y.1‖ ^ 2
      · rw [hg_eq_of_ge h]; exact pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
      · have h1 : 0 ≤ bowlChi (‖y.1‖ ^ 2) := Real.smoothTransition.nonneg _; dsimp [g]; nlinarith
    have hsq : Real.sqrt (g (‖y.1‖ ^ 2)) < 1 + δ := (Real.sqrt_lt' (by linarith)).mpr hgle
    dsimp [β]; linarith
  have hβ_lt_delta_iff : ∀ y : U, β (‖y.1‖ ^ 2) < δ ↔ 1 - δ < ‖y.1‖ := fun y => by
    constructor
    · intro hlt
      have hg_gt : (1 - δ) ^ 2 < g (‖y.1‖ ^ 2) := (Real.lt_sqrt (by linarith)).mp (by dsimp [β] at hlt; linarith)
      have hhalf : 1 / 2 ≤ ‖y.1‖ ^ 2 := by
        by_contra hlt2; have hlt2' := lt_of_not_ge hlt2
        have h1 : 0 ≤ bowlChi (‖y.1‖ ^ 2) := Real.smoothTransition.nonneg _; dsimp [g] at hg_gt; nlinarith
      rw [hg_eq_of_ge hhalf] at hg_gt
      by_contra hle; linarith [pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt hle) 2]
    · intro hgt
      have hhalf : 1 / 2 ≤ ‖y.1‖ ^ 2 := by nlinarith [hgt, hδ_le8]
      rw [show β (‖y.1‖ ^ 2) = 1 - ‖y.1‖ by dsimp [β]; rw [hg_eq_of_ge hhalf, Real.sqrt_sq (norm_nonneg _)]]; linarith
  let UL : Opens U := ⟨{y : U | E y (Fin.last (1 + k)) < δ},
    isOpen_lt ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous) continuous_const⟩
  let leftCollar : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2)
      (SmoothSphere 1 × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ)) UL ∞ :=
    { toEquiv :=
        { toFun := fun ⟨x, r⟩ =>
            ⟨⟨(1 - r.1) • x.1, by
              change ‖(1 - r.1) • x.1 - 0‖ < 1 + δ
              rw [sub_zero, norm_smul, Real.norm_of_nonneg (by linarith [r.2.2]), norm_eq_of_mem_sphere x, mul_one]; linarith [r.2.1]⟩, by
              change E ⟨(1 - r.1) • x.1, _⟩ (Fin.last (1 + k)) < δ
              rw [hE_last, hβ_lt_delta_iff, norm_smul, Real.norm_of_nonneg (by linarith [r.2.2]), norm_eq_of_mem_sphere x, mul_one]; linarith [r.2.2]⟩
          invFun := fun z =>
            have hz2 : β (‖z.1.1‖ ^ 2) < δ := by rw [← hE_last]; exact z.2
            have hpos : 0 < ‖z.1.1‖ := lt_trans (by linarith) ((hβ_lt_delta_iff z.1).mp hz2)
            (⟨‖z.1.1‖⁻¹ • z.1.1, by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩,
             ⟨1 - ‖z.1.1‖, by
              have h1 : ‖z.1.1‖ < 1 + δ := mem_ball_zero_iff.mp z.1.2
              have h2 : 1 - δ < ‖z.1.1‖ := (hβ_lt_delta_iff z.1).mp hz2
              exact ⟨by linarith, by linarith⟩⟩)
          left_inv := fun ⟨x, r⟩ => by
            have h1r : 0 < 1 - r.1 := by linarith [r.2.2]
            have hnorm : ‖(1 - r.1) • x.1‖ = 1 - r.1 := by
              rw [norm_smul, Real.norm_of_nonneg h1r.le, norm_eq_of_mem_sphere x, mul_one]
            exact Prod.ext (Subtype.ext <| by change ‖(1 - r.1) • x.1‖⁻¹ • ((1 - r.1) • x.1) = x.1; rw [hnorm, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul])
              (Subtype.ext <| by change 1 - ‖(1 - r.1) • x.1‖ = r.1; rw [hnorm]; ring)
          right_inv := fun z => by
            have hz2 : β (‖z.1.1‖ ^ 2) < δ := by rw [← hE_last]; exact z.2
            have hpos : 0 < ‖z.1.1‖ := lt_trans (by linarith) ((hβ_lt_delta_iff z.1).mp hz2)
            apply Subtype.ext; apply Subtype.ext
            change (1 - (1 - ‖z.1.1‖)) • (‖z.1.1‖⁻¹ • z.1.1) = z.1.1
            rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] }
      contMDiff_toFun := contMDiff_opens_mk <| contMDiff_opens_mk <|
        (contMDiff_const.sub (contMDiff_subtype_val.comp contMDiff_snd)).smul
          ((contMDiff_coe_sphere (n := 1) (m := ∞)).comp contMDiff_fst)
      contMDiff_invFun := by
        have hnz : ∀ z : UL, z.1.1 ≠ 0 := fun z hz => by
          have hz2 : β (‖z.1.1‖ ^ 2) < δ := by rw [← hE_last]; exact z.2
          have h := (hβ_lt_delta_iff z.1).mp hz2; rw [hz, norm_zero] at h; linarith
        have hnorm_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z : UL => ‖z.1.1‖) := fun z =>
          (contDiffAt_norm ℝ (hnz z)).contMDiffAt.comp z (contMDiff_subtype_val.comp contMDiff_subtype_val z)
        have hinv_sm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun z : UL => ‖z.1.1‖⁻¹) := fun z =>
          (contDiffAt_inv ℝ (norm_ne_zero_iff.mpr (hnz z))).contMDiffAt.comp z (hnorm_sm z)
        have hdir : ContMDiff (𝓡 2) (𝓡 1) ∞
            (fun z : UL => (⟨‖z.1.1‖⁻¹ • z.1.1, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz z))]⟩ : SmoothSphere 1)) :=
          (hinv_sm.smul (contMDiff_subtype_val.comp contMDiff_subtype_val)).codRestrict_sphere (n := 1) _
        exact hdir.prodMk (contMDiff_opens_mk (contMDiff_const.sub hnorm_sm)) }
  let rightCollar : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 2)
      (PEmpty × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ))
      (⟨{y : U | 1 - δ < E y (Fin.last (1 + k))},
        isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous)⟩ : Opens U) ∞ :=
    { toEquiv :=
        { toFun := fun p => p.1.elim
          invFun := fun z => absurd (lt_trans (by simpa [hE_last] using z.2) (hβ_lt z.1)) (lt_irrefl _)
          left_inv := fun p => p.1.elim
          right_inv := fun z => absurd (lt_trans (by simpa [hE_last] using z.2) (hβ_lt z.1)) (lt_irrefl _) }
      contMDiff_toFun := fun p => p.1.elim
      contMDiff_invFun := fun z => absurd (lt_trans (by simpa [hE_last] using z.2) (hβ_lt z.1)) (lt_irrefl _) }
  -- Explicit global continuous normal vector `n0Raw` orthogonal to `dE(y)` everywhere on `U`
  let n0Raw : U → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun y =>
    let s := ‖y.1‖ ^ 2
    snocVec (1 + k)
      (padVec (by omega : 2 ≤ 1 + k) ((deriv g s / Real.sqrt (g s)) • y.1),
       (g s - s * deriv g s) / (g s * Real.sqrt (g s)))
  have hn0Raw_cont : Continuous n0Raw := by
    have hs_c : Continuous (fun y : U => ‖y.1‖ ^ 2) := (continuous_norm.comp continuous_subtype_val).pow 2
    have hgs_c : Continuous (fun y : U => g (‖y.1‖ ^ 2)) := hg_cd.continuous.comp hs_c
    have hdgs_c : Continuous (fun y : U => deriv g (‖y.1‖ ^ 2)) := (hg_cd.continuous_deriv (by simp)).comp hs_c
    have hsq_c : Continuous (fun y : U => Real.sqrt (g (‖y.1‖ ^ 2))) := Real.continuous_sqrt.comp hgs_c
    exact (snocVec (1 + k)).continuous.comp <|
      ((padVec (by omega : 2 ≤ 1 + k)).continuous.comp <|
        (hdgs_c.div hsq_c fun y => Real.sqrt_ne_zero'.mpr (hg_pos_nhds _ (sq_nonneg _))).smul continuous_subtype_val).prodMk
        ((hgs_c.sub (hs_c.mul hdgs_c)).div (hgs_c.mul hsq_c) fun y =>
          mul_ne_zero (hg_pos_nhds _ (sq_nonneg _)).ne' (Real.sqrt_ne_zero'.mpr (hg_pos_nhds _ (sq_nonneg _))))
  have hn0Raw_ne : ∀ y : U, n0Raw y ≠ 0 := fun y hy => by
    have hp := (snocVec (1 + k)).injective (hy.trans (map_zero _).symm)
    by_cases hy0 : y.1 = 0
    · have h2 := (Prod.mk.inj hp).2
      simp only [hy0, norm_zero, sq, zero_mul, sub_zero] at h2
      have hg0 : 0 < g 0 := hg_pos_nhds 0 le_rfl
      have hnum : g 0 / (g 0 * Real.sqrt (g 0)) ≠ 0 :=
        div_ne_zero hg0.ne' (mul_ne_zero hg0.ne' (Real.sqrt_ne_zero'.mpr hg0))
      exact hnum h2
    · have h1 := congrArg (projVec (by omega : 2 ≤ 1 + k)) (Prod.mk.inj hp).1
      simp only [projVec_padVec, map_zero] at h1
      have hpos : deriv g (‖y.1‖ ^ 2) / Real.sqrt (g (‖y.1‖ ^ 2)) ≠ 0 :=
        div_ne_zero (lt_of_lt_of_le (by norm_num) (hg_deriv_pos _)).ne' (Real.sqrt_ne_zero'.mpr (hg_pos_nhds _ (sq_nonneg _)))
      exact hy0 ((smul_eq_zero.mp h1).resolve_left hpos)
  let n0 : U → EuclideanSpace ℝ (Fin (1 + k + 1)) := fun y => ‖n0Raw y‖⁻¹ • n0Raw y
  have hn0_cont : Continuous n0 :=
    ((continuous_norm.comp hn0Raw_cont).inv₀ fun y => norm_ne_zero_iff.mpr (hn0Raw_ne y)).smul hn0Raw_cont
  have hn0_norm : ∀ y : U, ‖n0 y‖ = 1 := fun y => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn0Raw_ne y))]
  have hn0_ge2 : ∀ (y : U) (i : Fin (1 + k + 1)), 2 ≤ i.1 → i.1 < 1 + k → n0 y i = 0 := fun y i h2 hi => by
    change ‖n0Raw y‖⁻¹ * (n0Raw y i) = 0
    have hi' : i = (⟨i.1, hi⟩ : Fin (1 + k)).castSucc := Fin.ext rfl
    rw [hi', snocVec_castSucc, padVec_apply_ge (by omega : 2 ≤ 1 + k) _ h2, mul_zero]
  have hn0_orth : ∀ (y : U) (v : EuclideanSpace ℝ (Fin 2)), ⟪fderiv ℝ E_raw y.1 v, n0 y⟫ = 0 := fun y v => by
    rw [real_inner_smul_right]; suffices h : ⟪fderiv ℝ E_raw y.1 v, n0Raw y⟫ = 0 by rw [h, mul_zero]
    rw [hE_raw_fderiv, inner_snocVec, inner_padVec_left, projVec_padVec, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm v y.1]
    set s := ‖y.1‖ ^ 2
    have hgs_pos : 0 < g s := hg_pos_nhds s (sq_nonneg _)
    have hsq_pos : 0 < Real.sqrt (g s) := Real.sqrt_pos.mpr hgs_pos
    have hsq2 : Real.sqrt (g s) ^ 2 = g s := Real.sq_sqrt hgs_pos.le
    rw [(hα_deriv s (sq_nonneg _)).deriv, (hβ_deriv s (sq_nonneg _)).deriv]
    dsimp only [α]
    field_simp [hgs_pos.ne', hsq_pos.ne']
    nlinarith [hsq2]
  let F_bowl : U → Stiefel k (1 + k + 1) := fun y =>
    ⟨Matrix.of fun i a => if a.1 = 0 then n0 y i else if i.1 = a.1 + 1 then 1 else 0, by
      ext a b
      rw [Matrix.mul_apply]
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · have hab : a = b := Fin.ext (ha.trans hb.symm); subst hab
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_pos ha, Matrix.one_apply_eq]
        have h1 := congrArg (· ^ 2) (hn0_norm y)
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [sq, Real.norm_eq_abs, sq_abs] using h1
      · have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_pos ha, if_neg hb, Matrix.one_apply_ne hab]
        exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.1 = b.1 + 1
          · rw [if_pos hi, hn0_ge2 y i (by omega) (by omega), zero_mul]
          · simp [hi]
      · have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_neg ha, if_pos hb, Matrix.one_apply_ne hab]
        exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.1 = a.1 + 1
          · rw [if_pos hi, hn0_ge2 y i (by omega) (by omega), mul_zero]
          · simp [hi]
      · simp only [Matrix.transpose_apply, Matrix.of_apply, if_neg ha, if_neg hb]
        rw [Finset.sum_eq_single (⟨a.1 + 1, by omega⟩ : Fin (1 + k + 1))]
        · by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
            simp [hne, Matrix.one_apply_ne hab]
        · intro i _ hi; have hne : i.1 ≠ a.1 + 1 := fun h => hi (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  have hF_bowl_cont : Continuous F_bowl := Continuous.subtype_mk (continuous_matrix fun i a => by
    change Continuous (fun y : U => if a.1 = 0 then n0 y i else if i.1 = a.1 + 1 then 1 else 0)
    split_ifs with h1 h2
    · exact (EuclideanSpace.proj i).continuous.comp hn0_cont
    · exact continuous_const
    · exact continuous_const) _
  have hF_bowl_toGr : ∀ y : U, stiefelToGr (padStiefel hN1 (F_bowl y)) = bordismNormalGaussMap 1 E hE_imm hN1 y := fun y => by
    refine stiefelToGr_padStiefel_eq_bordismNormalGaussMap hE_imm hN1 (F_bowl y) fun a => ?_
    rintro _ ⟨v, rfl⟩
    let v' : EuclideanSpace ℝ (Fin 2) := v
    let w : EuclideanSpace ℝ (Fin (1 + k + 1)) := mfderiv (𝓡 2) (𝓡 (1 + k + 1)) E y v'
    change ⟪w, stiefelCol (F_bowl y) a⟫ = 0
    rw [show w = fderiv ℝ E_raw y.1 v' from hE_mfderiv y v']
    by_cases ha : a.1 = 0
    · have hcol : stiefelCol (F_bowl y) a = n0 y := by ext i; change (if a.1 = 0 then n0 y i else _) = n0 y i; rw [if_pos ha]
      rw [hcol]; exact hn0_orth y v'
    · have hcol : stiefelCol (F_bowl y) a = EuclideanSpace.single (⟨a.1 + 1, by omega⟩ : Fin (1 + k + 1)) 1 := by
        ext i; change (if a.1 = 0 then _ else if i.1 = a.1 + 1 then 1 else 0) = _
        rw [if_neg ha, PiLp.single_apply]; by_cases hi : i = ⟨a.1 + 1, by omega⟩
        · subst hi; simp
        · have hne : i.1 ≠ a.1 + 1 := fun h => hi (Fin.ext h); simp [hi, hne]
      rw [hcol, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, hE_raw_fderiv]
      have hcast : (⟨a.1 + 1, by omega⟩ : Fin (1 + k + 1)) = (⟨a.1 + 1, by omega⟩ : Fin (1 + k)).castSucc := Fin.ext rfl
      rw [hcast, snocVec_castSucc, padVec_apply_ge (by omega : 2 ≤ 1 + k) _ (by dsimp; omega)]
  let s₀ : RealSpinorSphere k (m + 1) := Classical.arbitrary _
  let ptBowl (y : U) : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N :=
    ⟨padStiefel hN1 (F_bowl y), s₀⟩
  have hE_col : ∀ (y : U) (x : SmoothSphere 1) (r : ℝ), r < δ → y.1 = (1 - r) • x.1 →
      E y = snocVec (1 + k) (s1Embed k hk x, r) := fun y x r hr hy => by
    have h1r : 0 < 1 - r := by linarith
    have hnorm : ‖y.1‖ = 1 - r := by
      rw [hy, norm_smul, Real.norm_of_nonneg h1r.le, norm_eq_of_mem_sphere x, mul_one]
    have hsq : Real.sqrt (g (‖y.1‖ ^ 2)) = 1 - r := by
      rw [hg_eq_of_ge (by rw [hnorm]; nlinarith), hnorm, Real.sqrt_sq h1r.le]
    exact congrArg (snocVec (1 + k)) (Prod.ext
      (congrArg (padVec (by omega : 2 ≤ 1 + k)) (by dsimp only [α]; rw [hsq, hy, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]))
      (by dsimp only [β]; rw [hsq]; ring))
  have hF_col : ∀ (y : U) (x : SmoothSphere 1) (r : ℝ), r < δ → y.1 = (1 - r) • x.1 →
      padStiefel hN1 (F_bowl y) = padStiefel (by omega) (s1NormalFrame k hk x) := fun y x r hr hy => by
    have h1r : 0 < 1 - r := by linarith
    have hnorm : ‖y.1‖ = 1 - r := by
      rw [hy, norm_smul, Real.norm_of_nonneg h1r.le, norm_eq_of_mem_sphere x, mul_one]
    have hgt_half : 1 / 2 < ‖y.1‖ ^ 2 := by rw [hnorm]; nlinarith
    have hsq : Real.sqrt (g (‖y.1‖ ^ 2)) = 1 - r := by
      rw [hg_eq_of_ge hgt_half.le, hnorm, Real.sqrt_sq h1r.le]
    have hraw : n0Raw y = snocVec (1 + k) (padVec (by omega : 2 ≤ 1 + k) x.1, 0) := by
      dsimp only [n0Raw]
      rw [hdg_eq_one hgt_half, hsq, hg_eq_of_ge hgt_half.le, mul_one, sub_self, zero_div, one_div,
        hy, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]
    have hn0_eq : n0 y = snocVec (1 + k) (padVec (by omega : 2 ≤ 1 + k) x.1, 0) := by
      have hnr : ‖n0Raw y‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hraw, inner_snocVec,
          real_inner_self_eq_norm_sq, norm_padVec, norm_eq_of_mem_sphere x]; norm_num
      dsimp only [n0]; rw [hnr, inv_one, one_smul, hraw]
    apply Subtype.ext; ext i a
    by_cases hi : i.1 < 1 + k
    · have hi1 : i.1 < 1 + k + 1 := by omega
      change (if hi' : i.1 < 1 + k + 1 then (F_bowl y).1 ⟨i.1, hi'⟩ a else 0) =
        (if hi'' : i.1 < 1 + k then (s1NormalFrame k hk x).1 ⟨i.1, hi''⟩ a else 0)
      rw [dif_pos hi1, dif_pos hi]
      by_cases ha : a.1 = 0
      · simp only [F_bowl, s1NormalFrame, ContinuousMap.coe_mk, Matrix.of_apply, if_pos ha]
        rw [hn0_eq, show (⟨i.1, hi1⟩ : Fin (1 + k + 1)) = (⟨i.1, hi⟩ : Fin (1 + k)).castSucc from Fin.ext rfl, snocVec_castSucc]
        by_cases h2 : i.1 < 2
        · rw [dif_pos h2, padVec_apply_lt (by omega : 2 ≤ 1 + k) x.1 h2]
        · rw [dif_neg h2, padVec_apply_ge (by omega : 2 ≤ 1 + k) x.1 (not_lt.mp h2)]
      · simp [F_bowl, s1NormalFrame, ha]
    · by_cases hi1 : i.1 < 1 + k + 1
      · change (if hi' : i.1 < 1 + k + 1 then (F_bowl y).1 ⟨i.1, hi'⟩ a else 0) =
          (if hi'' : i.1 < 1 + k then (s1NormalFrame k hk x).1 ⟨i.1, hi''⟩ a else 0)
        rw [dif_pos hi1, dif_neg hi, show (⟨i.1, hi1⟩ : Fin (1 + k + 1)) = Fin.last (1 + k) from Fin.ext (by dsimp; omega)]
        by_cases ha : a.1 = 0
        · simp [F_bowl, ha, hn0_eq, snocVec_last]
        · have hne : 1 + k ≠ a.1 + 1 := by omega
          simp [F_bowl, ha, hne]
      · change (if hi' : i.1 < 1 + k + 1 then _ else 0) = (if hi'' : i.1 < 1 + k then _ else 0)
        rw [dif_neg hi1, dif_neg hi]
  exact ⟨
    { L := 1, L_pos := zero_lt_one, δ := δ, δ_pos := hδ_pos, δ_lt := by linarith
      U := U, E := E, E_smooth := hE_sm, E_inj := hE_inj, E_imm := hE_imm
      tau_bounds := fun y => ⟨by rw [hE_last]; exact hβ_gt y, by rw [hE_last]; linarith [hβ_lt y]⟩
      slab_compact := by
        have himg : (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ''
            ((Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.closedBall 0 1) = Metric.closedBall 0 1 :=
          Set.Subset.antisymm (Set.image_preimage_subset _ _) fun z hz =>
            ⟨⟨z, mem_ball_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp hz])⟩, hz, rfl⟩
        have hcl : IsCompact ((Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.closedBall 0 1) :=
          Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg.symm ▸ isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        refine hcl.of_isClosed_subset
          ((isClosed_le continuous_const ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous)).inter
            (isClosed_le ((EuclideanSpace.proj (Fin.last (1 + k))).continuous.comp hE_sm.continuous) continuous_const)) ?_
        intro y ⟨h0, _⟩
        change y.1 ∈ Metric.closedBall 0 1; rw [mem_closedBall_zero_iff]
        have h0' : (0 : ℝ) ≤ β (‖y.1‖ ^ 2) := by rw [← hE_last]; exact h0
        have hg_le : g (‖y.1‖ ^ 2) ≤ 1 := Real.sqrt_le_one.mp (by dsimp [β] at h0'; linarith)
        by_contra hgt; have hgt' := lt_of_not_ge hgt
        rw [hg_eq_of_ge (by nlinarith)] at hg_le; nlinarith
      leftCollar := leftCollar, rightCollar := rightCollar
      leftCollar_E := fun x r => hE_col (leftCollar (x, r)).1 x r.1 r.2.2 rfl
      rightCollar_E := fun y _ => y.elim
      F := ContinuousMap.const U PUnit.unit
      leftCollar_F := fun _ _ => rfl, rightCollar_F := fun y _ => y.elim
      lift := ⟨⟨fun y => Quotient.mk _ (ptBowl y),
          continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
            ((continuous_padStiefel hN1).comp hF_bowl_cont).prodMk continuous_const⟩,
        fun y => hF_bowl_toGr y⟩
      leftCollar_lift := fun x r =>
        congrArg (Quotient.mk _) (congrArg (fun F => (⟨F, s₀⟩ : PrincipalTotal _ _ _ _))
          (hF_col (leftCollar (x, r)).1 x r.1 r.2.2 rfl))
      rightCollar_lift := fun y _ => y.elim }⟩

/-- The bounding Spin circle `s1SpinThetaManifold` represents `0` in `ThetaBordismGroup`. -/
theorem thetaBordismGroup_s1Spin_eq_zero (k N m : ℕ) (hk : 1 ≤ k) (hN2 : 1 + k + 2 ≤ N) :
    (ThetaBordismGroup.mk (s1SpinThetaManifold k N m hk (by omega)) :
      ThetaBordismGroup 1 k N (by omega) hN2 (spinStructure k N m) PUnit) = 0 :=
  ThetaBordismGroup.sound (nonempty_thetaBordism_s1Spin_empty k N m hk (by omega))

end RadialBowl
end SymmetryPhysics.Topology.GeometricBordism.Theta
