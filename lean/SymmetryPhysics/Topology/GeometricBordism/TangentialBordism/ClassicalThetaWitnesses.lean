/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.VeroneseRP2Frame

/-!
# Concrete Classical `θ`-Singular Manifolds (`S¹` with `Spin` and `ℝℙ²` with Tangential `Pin⁻`)

Constructs concrete nonempty `ThetaSingularManifold` witnesses beyond points:

1. **`S¹` with a `Spin` structure (`s1SpinThetaManifold`, `s1LieSpinThetaManifold`):**
   smooth embedding `S¹ ↪ ℝ^{1+k}` (`1 ≤ k`), explicit global orthonormal normal `k`-frame,
   `ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit` for all `1 ≤ k`, `1 + k ≤ N`, `m`,
   plus the twisted (Lie) `Spin` lift at `k = 2`, and concrete witness in
   `ThetaBordismGroup 1 2 5 ... (spinStructure 2 5 0) PUnit`.
2. **`ℝℙ²` with a tangential `Pin⁻` structure (`rp2PinMinusLiftOfSingleFlipFrame`,
   `rp2TangentialPinMinusManifold`):**
   any `g : C(ℝℙ², Gr_k(ℝ^N))` (`1 ≤ k`) framed on `S²` by a continuous `F : C(S², Stiefel k N)`
   with `F(-x) = reflectFirstOrth k • F x` lifts to `tangentialPinMinusStructure k N m`
   (`= normalPinPlusStructure k N m`), using the `+1`-eigenspinor of `ι(e₀) ∈ Pin⁺(k)`. Specializing
   to `veroneseRP2` yields `ThetaSingularManifold 2 4 N hN (tangentialPinMinusStructure 4 N m) PUnit`
   and a concrete witness in `ThetaBordismGroup 2 4 8 ... (tangentialPinMinusStructure 4 8 0) PUnit`.
-/

noncomputable section

open Set Function Filter Topology Matrix Metric CliffordAlgebra
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. `S¹` with Explicit `Spin` Structures -/

/-- Standard smooth embedding `S¹ ↪ ℝ^{1+k}` (`1 ≤ k`) via zero-padding `ℝ² ↪ ℝ^{1+k}`. -/
def s1Embed (k : ℕ) (hk : 1 ≤ k) (x : SmoothSphere 1) : EuclideanSpace ℝ (Fin (1 + k)) :=
  padVec (by omega : 2 ≤ 1 + k) x.1

lemma contMDiff_s1Embed (k : ℕ) (hk : 1 ≤ k) : ContMDiff (𝓡 1) (𝓡 (1 + k)) ∞ (s1Embed k hk) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  exact (padVec (by omega : 2 ≤ 1 + k)).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))

lemma injective_s1Embed (k : ℕ) (hk : 1 ≤ k) : Injective (s1Embed k hk) := fun x y h =>
  Subtype.ext <| by
    have := congrArg (projVec (by omega : 2 ≤ 1 + k)) h
    simpa [s1Embed, projVec_padVec] using this

/-- Derivative of the sphere inclusion `S¹ ↪ ℝ²` is injective and orthogonal to `x`. -/
private lemma s1_coe_mfderiv_inj_and_orth (x : SmoothSphere 1) :
    Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) x) ∧
    ∀ t : TangentSpace (𝓡 1) x,
      ⟪x.1, (mfderiv (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) x t :
        EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hcoe_md : MDifferentiableAt (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) x :=
    (contMDiff_coe_sphere (m := ∞) x).mdifferentiableAt (by simp)
  constructor
  · obtain ⟨i, hi⟩ := rpAffineChart_exists_mem 1 (rpProj 1 x)
    have hxi : x.1 i ≠ 0 := hi
    let s : ℝ := if 0 < x.1 i then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
    let φ := rpHemispherePartialDiffeomorph 1 i s hs
    have hxφ : x ∈ φ.source := by
      change 0 < s * x.1 i; dsimp [s]; split_ifs with h
      · linarith
      · have hlt : x.1 i < 0 := lt_of_le_of_ne (not_lt.mp h) hxi; linarith
    have hcm : rpAffineChart 1 i ∈ IsManifold.maximalAtlas (𝓡 1) ∞ (RealProjManifold 1) :=
      IsManifold.subset_maximalAtlas ⟨i, rfl⟩
    let chartP : RealProjManifold 1 → EuclideanSpace ℝ (Fin 1) := rpAffineChart 1 i
    have hcomp_inj : Injective (mfderiv (𝓡 1) (𝓡 1) (chartP ∘ rpProj 1) x) := by
      have hmd1 : MDifferentiableAt (𝓡 1) (𝓡 1) chartP (rpProj 1 x) :=
        ((contMDiffOn_of_mem_maximalAtlas hcm).contMDiffAt
          ((rpAffineChart 1 i).open_source.mem_nhds hi)).mdifferentiableAt (by simp)
      have hmd2 : MDifferentiableAt (𝓡 1) (𝓡 1) (rpProj 1) x :=
        (contMDiff_rpProj 1 x).mdifferentiableAt (by simp)
      rw [mfderiv_comp x hmd1 hmd2]
      have hinj1 : Injective (mfderiv (𝓡 1) (𝓡 1) chartP (rpProj 1 x)) := by
        have hsymm : MDifferentiableAt (𝓡 1) (𝓡 1) (rpAffineChart 1 i).symm (chartP (rpProj 1 x)) :=
          ((contMDiffOn_symm_of_mem_maximalAtlas hcm).contMDiffAt
            ((rpAffineChart 1 i).open_target.mem_nhds (mem_univ _))).mdifferentiableAt (by simp)
        have hcomp_id := mfderiv_comp (rpProj 1 x) hsymm hmd1
        have hev : ((rpAffineChart 1 i).symm ∘ chartP) =ᶠ[𝓝 (rpProj 1 x)] id := by
          filter_upwards [(rpAffineChart 1 i).open_source.mem_nhds hi] with q hq
          exact (rpAffineChart 1 i).left_inv hq
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp_id
        intro a b hab
        have ha := congrArg (fun f => f a) hcomp_id; have hb := congrArg (fun f => f b) hcomp_id
        simp only [ContinuousLinearMap.comp_apply] at ha hb
        exact ha.trans ((congrArg _ hab).trans hb.symm)
      have hinj2 : Injective (mfderiv (𝓡 1) (𝓡 1) (rpProj 1) x) := by
        have hsymm : MDifferentiableAt (𝓡 1) (𝓡 1) φ.invFun (rpProj 1 x) :=
          (φ.contMDiffOn_invFun.contMDiffAt (φ.open_target.mem_nhds (φ.map_source' hxφ))).mdifferentiableAt (by simp)
        have hcomp_id := mfderiv_comp x hsymm hmd2
        have hev : (φ.invFun ∘ rpProj 1) =ᶠ[𝓝 x] id := by
          filter_upwards [φ.open_source.mem_nhds hxφ] with z hz; exact φ.left_inv' hz
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp_id
        intro a b hab
        have ha := congrArg (fun f => f a) hcomp_id; have hb := congrArg (fun f => f b) hcomp_id
        simp only [ContinuousLinearMap.comp_apply] at ha hb
        exact ha.trans ((congrArg _ hab).trans hb.symm)
      exact hinj1.comp hinj2
    let rat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun v => WithLp.toLp 2 fun j : Fin 1 => v (i.succAbove j) / v i
    have hrat_md : MDifferentiableAt (𝓡 2) (𝓡 1) rat x.1 := by
      have hcd : ContDiffOn ℝ ∞ rat {v : EuclideanSpace ℝ (Fin 2) | v i ≠ 0} :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp_contDiffOn <| contDiffOn_pi.mpr fun j =>
          ((EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).contDiff.contDiffOn).div
            ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn) fun _ hv => hv
      exact (hcd.contMDiffOn.contMDiffAt ((isOpen_ne.preimage (EuclideanSpace.proj i).continuous).mem_nhds hxi)).mdifferentiableAt (by simp)
    have heq : (chartP ∘ rpProj 1) = rat ∘ (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) := rfl
    rw [heq, mfderiv_comp x hrat_md hcoe_md] at hcomp_inj
    exact Injective.of_comp hcomp_inj
  · intro t
    let sqN : EuclideanSpace ℝ (Fin 2) → ℝ := fun u => ⟪u, u⟫
    let df : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      (fderivInnerCLM ℝ (x.1, x.1)).comp ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))
    have hsq_fd : HasFDerivAt sqN df x.1 := (hasFDerivAt_id x.1).inner ℝ (hasFDerivAt_id x.1)
    have hconst : sqN ∘ (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) = fun _ => (1 : ℝ) :=
      funext fun z => by dsimp [sqN]; rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
    have hcomp := mfderiv_comp x hsq_fd.hasMFDerivAt.mdifferentiableAt hcoe_md
    rw [hconst, mfderiv_const, hsq_fd.hasMFDerivAt.mfderiv] at hcomp
    let v : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) x t
    have ht : (0 : ℝ) = df v := congrArg (fun f => (f t : ℝ)) hcomp
    have h0 : ⟪x.1, v⟫ + ⟪v, x.1⟫ = 0 := by
      simpa only [df, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply] using ht.symm
    rw [real_inner_comm v x.1] at h0
    change ⟪x.1, v⟫ = 0; rw [real_inner_comm]; linarith

theorem s1Embed_imm (k : ℕ) (hk : 1 ≤ k) (x : SmoothSphere 1) :
    Injective (mfderiv (𝓡 1) (𝓡 (1 + k)) (s1Embed k hk) x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hcomp := mfderiv_comp x
    ((padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
    ((contMDiff_coe_sphere (n := 1) (m := ∞) x).mdifferentiableAt (by simp))
  change Injective (mfderiv (𝓡 1) (𝓡 (1 + k)) (padVec (by omega : 2 ≤ 1 + k) ∘ Subtype.val) x)
  rw [hcomp]
  have hpad_inj : Injective (mfderiv (𝓡 2) (𝓡 (1 + k)) (padVec (by omega : 2 ≤ 1 + k)) x.1) := by
    rw [(padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.hasMFDerivAt.mfderiv]
    intro u v h
    exact (projVec_padVec (by omega : 2 ≤ 1 + k) u).symm.trans
      ((congrArg (projVec (by omega : 2 ≤ 1 + k)) h).trans (projVec_padVec (by omega : 2 ≤ 1 + k) v))
  exact hpad_inj.comp (s1_coe_mfderiv_inj_and_orth x).1

/-- Global orthonormal normal `k`-frame on `S¹ ↪ ℝ^{1+k}`: radial vector `x` in column `0` and
standard basis vectors `e_{a+1}` in columns `a ≥ 1`. -/
def s1NormalFrame (k : ℕ) (hk : 1 ≤ k) : C(SmoothSphere 1, Stiefel k (1 + k)) where
  toFun x :=
    ⟨Matrix.of fun i a =>
      if a.1 = 0 then (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0)
      else if i.1 = a.1 + 1 then (1 : ℝ) else 0, by
      ext a b; rw [Matrix.mul_apply]
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · have hab : a = b := Fin.ext (ha.trans hb.symm)
        subst hab
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_pos ha, Matrix.one_apply_eq]
        have hsum : (∑ i : Fin (1 + k), (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0) *
            (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0)) = x.1 0 * x.1 0 + x.1 1 * x.1 1 := by
          let e0 : Fin (1 + k) := ⟨0, by omega⟩; let e1 : Fin (1 + k) := ⟨1, by omega⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [e0, e1] at this; omega, Finset.mem_univ e1⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase e0).erase e1,
              (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0) * (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have hne1 : i.1 ≠ 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
              have hne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
              simp [show ¬ i.1 < 2 by omega]
          rw [hrest, add_zero]; simp [e0, e1]
        rw [hsum]
        have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere x)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1; simpa [sq] using h1
      · have hab : a ≠ b := fun h => hb (h ▸ ha)
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_pos ha, if_neg hb, Matrix.one_apply_ne hab]
        exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.1 = b.1 + 1
          · simp [show ¬ i.1 < 2 by omega]
          · simp [hi]
      · have hab : a ≠ b := fun h => ha (h.symm ▸ hb)
        simp only [Matrix.transpose_apply, Matrix.of_apply, if_neg ha, if_pos hb, Matrix.one_apply_ne hab]
        exact Finset.sum_eq_zero fun i _ => by
          by_cases hi : i.1 = a.1 + 1
          · simp [show ¬ i.1 < 2 by omega]
          · simp [hi]
      · simp only [Matrix.transpose_apply, Matrix.of_apply, if_neg ha, if_neg hb]
        rw [Finset.sum_eq_single (⟨a.1 + 1, by omega⟩ : Fin (1 + k))]
        · by_cases hab : a = b
          · subst hab; simp [Matrix.one_apply_eq]
          · have hne : a.1 + 1 ≠ b.1 + 1 := fun h => hab (Fin.ext (by omega))
            simp only [↓reduceIte, if_neg hne, mul_zero, Matrix.one_apply_ne hab]
        · intro i _ hi; have hne : i.1 ≠ a.1 + 1 := fun h => hi (Fin.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h⟩
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun i a => by
    change Continuous (fun x : SmoothSphere 1 =>
      if a.1 = 0 then (if hi : i.1 < 2 then x.1 ⟨i.1, hi⟩ else 0) else if i.1 = a.1 + 1 then 1 else 0)
    split_ifs with h1 h2
    · exact (EuclideanSpace.proj (⟨i.1, h2⟩ : Fin 2)).continuous.comp continuous_subtype_val
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const) _

lemma s1NormalFrame_toGr {k N : ℕ} (hk : 1 ≤ k) (hN : 1 + k ≤ N) (x : SmoothSphere 1) :
    stiefelToGr (padStiefel hN (s1NormalFrame k hk x)) =
      normalGaussMap 1 (s1Embed k hk) (s1Embed_imm k hk) hN x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  refine stiefelToGr_padStiefel_eq_normalGaussMap (s1Embed_imm k hk) hN (s1NormalFrame k hk x) fun a => ?_
  rintro _ ⟨t, rfl⟩
  let v : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 1) (𝓡 2) (Subtype.val : SmoothSphere 1 → EuclideanSpace ℝ (Fin 2)) x t
  let tv : EuclideanSpace ℝ (Fin (1 + k)) := mfderiv (𝓡 1) (𝓡 (1 + k)) (s1Embed k hk) x t
  have htv : tv = padVec (by omega : 2 ≤ 1 + k) v := by
    have hcomp := mfderiv_comp x
      ((padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt)
      ((contMDiff_coe_sphere (n := 1) (m := ∞) x).mdifferentiableAt (by simp))
    change (mfderiv (𝓡 1) (𝓡 (1 + k)) (padVec (by omega : 2 ≤ 1 + k) ∘ Subtype.val) x t : _) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, (padVec (by omega : 2 ≤ 1 + k)).hasFDerivAt.hasMFDerivAt.mfderiv]; rfl
  change ⟪tv, stiefelCol (s1NormalFrame k hk x) a⟫ = 0
  rw [htv]
  by_cases ha : a.1 = 0
  · have hcol : stiefelCol (s1NormalFrame k hk x) a = padVec (by omega : 2 ≤ 1 + k) x.1 := by
      ext i; by_cases hi : i.1 < 2
      · change (if a.1 = 0 then (if h : i.1 < 2 then x.1 ⟨i.1, h⟩ else 0) else _) = _
        rw [if_pos ha, dif_pos hi, padVec_apply_lt _ _ hi]
      · change (if a.1 = 0 then (if h : i.1 < 2 then x.1 ⟨i.1, h⟩ else 0) else _) = _
        rw [if_pos ha, dif_neg hi, padVec_apply_ge _ _ (not_lt.mp hi)]
    rw [hcol, inner_padVec_left, projVec_padVec, real_inner_comm]
    exact (s1_coe_mfderiv_inj_and_orth x).2 t
  · have hcol : stiefelCol (s1NormalFrame k hk x) a = EuclideanSpace.single ⟨a.1 + 1, by omega⟩ (1 : ℝ) := by
      ext i; change (if a.1 = 0 then _ else if i.1 = a.1 + 1 then 1 else 0) = _
      rw [if_neg ha, PiLp.single_apply]; by_cases hi : i = ⟨a.1 + 1, by omega⟩
      · subst hi; simp
      · have hne : i.1 ≠ a.1 + 1 := fun h => hi (Fin.ext h); simp [hi, hne]
    rw [hcol, EuclideanSpace.inner_single_right, one_mul, padVec_apply_ge _ _ (by dsimp; omega)]; simp

/-- Concrete `Spin` structure on `S¹` (`ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit`)
for every `1 ≤ k`, `1 + k ≤ N`, `m : ℕ`. -/
def s1SpinThetaManifold (k N m : ℕ) (hk : 1 ≤ k) (hN : 1 + k ≤ N) :
    ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit where
  M := SmoothSphere 1
  e := s1Embed k hk
  e_smooth := contMDiff_s1Embed k hk
  e_inj := injective_s1Embed k hk
  e_imm := s1Embed_imm k hk
  f := ContinuousMap.const (SmoothSphere 1) PUnit.unit
  lift :=
    let s₀ : RealSpinorSphere k (m + 1) := Classical.arbitrary _
    ⟨⟨fun x => Quotient.mk _ ⟨padStiefel hN (s1NormalFrame k hk x), s₀⟩,
      continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        ((continuous_padStiefel hN).comp (s1NormalFrame k hk).continuous).prodMk continuous_const⟩,
      fun x => s1NormalFrame_toGr hk hN x⟩

theorem nonempty_s1SpinThetaManifold (k N m : ℕ) (hk : 1 ≤ k) (hN : 1 + k ≤ N) :
    Nonempty (ThetaSingularManifold 1 k N hN (spinStructure k N m) PUnit) :=
  ⟨s1SpinThetaManifold k N m hk hN⟩

/-- Twisted (Lie / periodic) `Spin` structure on `S¹` at `k = 2`, obtained by rotating the normal
`2`-frame by `R(x) ∈ SO(2)` of winding number `1`. -/
def s1LieSpinThetaManifold (N m : ℕ) (hN : 1 + 2 ≤ N) :
    ThetaSingularManifold 1 2 N hN (spinStructure 2 N m) PUnit :=
  let rot2 : SmoothSphere 1 → Matrix.orthogonalGroup (Fin 2) ℝ := fun x =>
    ⟨!![x.1 0, -x.1 1; x.1 1, x.1 0], (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (by
      have h1 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) (norm_eq_of_mem_sphere x); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this; simpa [sq] using this
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [sq (x.1 0), sq (x.1 1)])⟩
  have hrot2 : Continuous rot2 := Continuous.subtype_mk (continuous_matrix fun i j => by
    have hc : ∀ r : Fin 2, Continuous (fun x : SmoothSphere 1 => x.1 r) := fun r =>
      (EuclideanSpace.proj r).continuous.comp continuous_subtype_val
    fin_cases i <;> fin_cases j <;> first | exact hc _ | exact (hc _).neg) _
  let s₀ : RealSpinorSphere 2 (m + 1) := ⟨EuclideanSpace.single (0, ∅) 1, by simp⟩
  { M := SmoothSphere 1
    e := s1Embed 2 (by omega)
    e_smooth := contMDiff_s1Embed 2 (by omega)
    e_inj := injective_s1Embed 2 (by omega)
    e_imm := s1Embed_imm 2 (by omega)
    f := ContinuousMap.const (SmoothSphere 1) PUnit.unit
    lift :=
      ⟨⟨fun x => Quotient.mk _ ⟨padStiefel hN (rot2 x • s1NormalFrame 2 (by omega) x), s₀⟩,
        continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
          ((continuous_padStiefel hN).comp (continuous_smul.comp (hrot2.prodMk (s1NormalFrame 2 (by omega)).continuous))).prodMk continuous_const⟩,
        fun x => by
          change stiefelToGr (padStiefel hN (rot2 x • s1NormalFrame 2 (by omega) x)) = _
          rw [padStiefel_smul, stiefelToGr_smul]
          exact s1NormalFrame_toGr (by omega) hN x⟩ }

/-- Concrete `Spin` bordism class of `S¹` in `Ω₁^{Spin}(pt)` (`k = 2, N = 5, m = 0`). -/
def s1SpinBordismClass :
    ThetaBordismGroup 1 2 5 (by omega) (by omega) (spinStructure 2 5 0) PUnit :=
  ThetaBordismGroup.mk (s1SpinThetaManifold 2 5 0 (by omega) (by omega))

/-! ### 2. `Pin⁺(k)` / `Pin⁻(k)` First-Coordinate Reflection and Tangential `Pin⁻` on `ℝℙ²` -/

/-- The unit-vector reflection `ι(e₀) ∈ PinGroup b k` (`1 ≤ k`). -/
def pinFirstReflect (b : Bool) (k : ℕ) (hk : 1 ≤ k) : PinGroup b k :=
  pinOfUnitVec b (EuclideanSpace.single ⟨0, hk⟩ (1 : ℝ)) (by simp)

lemma pinToOrthogonal_pinFirstReflect (b : Bool) (k : ℕ) (hk : 1 ≤ k) :
    pinToOrthogonal b k (pinFirstReflect b k hk) = reflectFirstOrth k := by
  apply Subtype.ext; ext i j
  let e0 : Fin k → ℝ := Pi.single ⟨0, hk⟩ (1 : ℝ)
  let ej : Fin k → ℝ := Pi.single j (1 : ℝ)
  have hmv : (pinToOrthogonal b k (pinFirstReflect b k hk)).1 i j =
      ((pinToOrthogonal b k (pinFirstReflect b k hk)).1 *ᵥ ej) i := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [ej]
    · intro r _ hr; simp [ej, Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hmv, ← cliffordEquivSpinor_ι_singleton b ((pinToOrthogonal b k (pinFirstReflect b k hk)).1 *ᵥ ej) i,
    pinToOrthogonal_mulVec]
  change cliffordEquivSpinor b k (involute (ι (euclidQuadForm (pinSign b) k) e0) *
      ι (euclidQuadForm (pinSign b) k) ej * cliffAdj b (ι (euclidQuadForm (pinSign b) k) e0)) {i} = _
  rw [involute_ι, cliffAdj_ι, neg_mul, neg_mul, mul_smul_comm, mul_assoc]
  have hmul : ι (euclidQuadForm (pinSign b) k) ej * ι (euclidQuadForm (pinSign b) k) e0 =
      if j = ⟨0, hk⟩ then algebraMap ℝ _ (pinSign b)
      else -(ι (euclidQuadForm (pinSign b) k) e0 * ι (euclidQuadForm (pinSign b) k) ej) :=
    ι_single_mul_ι_single b j ⟨0, hk⟩
  by_cases hj : j = ⟨0, hk⟩
  · subst hj
    have h00 : ι (euclidQuadForm (pinSign b) k) e0 * ι (euclidQuadForm (pinSign b) k) e0 =
        algebraMap ℝ _ (pinSign b) := by simpa only [↓reduceIte, e0, ej] using hmul
    rw [h00, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul, pinSign_mul_self,
      one_smul, map_neg, PiLp.neg_apply, cliffordEquivSpinor_ι_singleton]
    simp [e0, reflectFirstOrth, Matrix.diagonal_apply]; by_cases hi : i = ⟨0, hk⟩
    · subst hi; simp
    · simp [hi]
  · rw [if_neg hj] at hmul
    have h00 : ι (euclidQuadForm (pinSign b) k) e0 * ι (euclidQuadForm (pinSign b) k) e0 =
        algebraMap ℝ _ (pinSign b) := by
      simpa only [↓reduceIte, e0] using ι_single_mul_ι_single b ⟨0, hk⟩ ⟨0, hk⟩
    rw [hmul, mul_neg, smul_neg, neg_neg, ← mul_assoc, h00, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_smul, pinSign_mul_self, one_smul, cliffordEquivSpinor_ι_singleton]
    simp [ej, reflectFirstOrth, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; have hi0 : i.1 ≠ 0 := fun h => hj (Fin.ext h); simp [hi0]
    · simp [hij]

lemma pinFirstReflect_sq_pos (k : ℕ) (hk : 1 ≤ k) :
    pinFirstReflect true k hk * pinFirstReflect true k hk = 1 :=
  Subtype.ext <| by
    change ι (euclidQuadForm (pinSign true) k) (Pi.single ⟨0, hk⟩ 1) *
      ι (euclidQuadForm (pinSign true) k) (Pi.single ⟨0, hk⟩ 1) = (1 : RealClifford true k)
    have h := ι_single_mul_ι_single true ⟨0, hk⟩ ⟨0, hk⟩
    rw [if_pos rfl] at h
    exact h.trans (map_one (algebraMap ℝ (RealClifford true k)))

lemma pinFirstReflect_sq_neg (k : ℕ) (hk : 1 ≤ k) :
    pinFirstReflect false k hk * pinFirstReflect false k hk = -1 :=
  Subtype.ext <| by
    change ι (euclidQuadForm (pinSign false) k) (Pi.single ⟨0, hk⟩ 1) *
      ι (euclidQuadForm (pinSign false) k) (Pi.single ⟨0, hk⟩ 1) = (-1 : RealClifford false k)
    have h := ι_single_mul_ι_single false ⟨0, hk⟩ ⟨0, hk⟩
    rw [if_pos rfl] at h
    exact h.trans ((map_neg (algebraMap ℝ (RealClifford false k)) 1).trans
      (congrArg Neg.neg (map_one (algebraMap ℝ (RealClifford false k)))))

/-- Unit spinor `(1/√2)(e_{0, ∅} + e_{0, {0}}) ∈ RealSpinorSphere k (m + 1)`, fixed by
`pinFirstReflect true k hk ∈ Pin⁺(k)`. -/
def pinPlusFixedSpinor (k m : ℕ) (hk : 1 ≤ k) : RealSpinorSphere k (m + 1) :=
  let i0 : Fin k := ⟨0, hk⟩
  let u : EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) :=
    (Real.sqrt 2)⁻¹ • (EuclideanSpace.single (0, (∅ : Finset (Fin k))) 1 +
      EuclideanSpace.single (0, ({i0} : Finset (Fin k))) 1)
  ⟨u, by
    rw [mem_sphere_zero_iff_norm]
    have hne : ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) ≠ (0, {i0}) := by simp
    have horth : ⟪EuclideanSpace.single ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) (1 : ℝ),
        EuclideanSpace.single (0, {i0}) 1⟫ = 0 := by
      rw [EuclideanSpace.inner_single_left, PiLp.single_apply, if_neg hne, mul_zero]
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [show u = _ from rfl, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_add_sq_real, horth,
        PiLp.norm_single, PiLp.norm_single]; norm_num
    nlinarith [norm_nonneg u]⟩

lemma pinFirstReflect_smul_fixedSpinor (k m : ℕ) (hk : 1 ≤ k) :
    pinFirstReflect true k hk • pinPlusFixedSpinor k m hk = pinPlusFixedSpinor k m hk := by
  let i0 : Fin k := ⟨0, hk⟩
  apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
  change cliffordRep true k (ι (euclidQuadForm (pinSign true) k) (Pi.single i0 1))
    ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (pinPlusFixedSpinor k m hk).1 (j, T)) S =
    (pinPlusFixedSpinor k m hk).1 (j, S)
  rw [cliffordRep_ι_single]
  have hfl : flipSign S i0 = 1 := by
    have hfilt : S.filter (· < i0) = ∅ := Finset.filter_eq_empty_iff.mpr fun a _ =>
      not_lt.mpr (Nat.zero_le a.1)
    simp [flipSign, hfilt]
  change flipSign S i0 *
    (if i0 ∈ S then (pinPlusFixedSpinor k m hk).1 (j, S.erase i0)
     else (if True then (1 : ℝ) else -1) * (pinPlusFixedSpinor k m hk).1 (j, insert i0 S)) =
    (pinPlusFixedSpinor k m hk).1 (j, S)
  rw [hfl, one_mul, if_pos trivial, one_mul]
  by_cases hj : j = 0
  · subst hj
    simp only [pinPlusFixedSpinor, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, smul_eq_mul,
      Prod.mk.injEq, true_and]
    change (if i0 ∈ S then (Real.sqrt 2)⁻¹ * ((if S.erase i0 = ∅ then 1 else 0) + if S.erase i0 = {i0} then 1 else 0)
      else (Real.sqrt 2)⁻¹ * ((if insert i0 S = ∅ then 1 else 0) + if insert i0 S = {i0} then 1 else 0)) =
      (Real.sqrt 2)⁻¹ * ((if S = ∅ then 1 else 0) + if S = {i0} then 1 else 0)
    by_cases hS : i0 ∈ S
    · rw [if_pos hS]
      have hne0 : S ≠ ∅ := Finset.ne_empty_of_mem hS
      have hne1 : S.erase i0 ≠ {i0} := fun h => Finset.notMem_erase i0 S (h ▸ Finset.mem_singleton_self i0)
      have heq : S.erase i0 = ∅ ↔ S = {i0} := by
        constructor
        · intro h; ext a; simp only [Finset.mem_singleton]
          exact ⟨fun ha => by_contra fun hne => Finset.notMem_empty a (h ▸ Finset.mem_erase.mpr ⟨hne, ha⟩),
            fun ha => ha ▸ hS⟩
        · rintro rfl; simp
      simp [hne0, hne1, heq]
    · rw [if_neg hS]
      have hne0 : insert i0 S ≠ ∅ := Finset.insert_ne_empty i0 S
      have hne1 : S ≠ {i0} := fun h => hS (h ▸ Finset.mem_singleton_self i0)
      have heq : insert i0 S = {i0} ↔ S = ∅ := by
        constructor
        · intro h; ext a; simp only [Finset.notMem_empty, iff_false]
          intro ha; have : a ∈ ({i0} : Finset (Fin k)) := h ▸ Finset.mem_insert_of_mem ha
          exact hS ((Finset.mem_singleton.mp this) ▸ ha)
        · rintro rfl; simp
      simp [hne0, hne1, heq]
  · split_ifs <;> simp [pinPlusFixedSpinor, hj]

/-- Any continuous `g : ℝℙ² → Gr_k(ℝ^N)` (`1 ≤ k`) framed on `S²` by `F` with
`F(-x) = reflectFirstOrth k • F x` admits an explicit tangential `Pin⁻` (`= normal Pin⁺`) lift. -/
def rp2PinMinusLiftOfSingleFlipFrame {k N m : ℕ} (hk : 1 ≤ k)
    (g : C(RealProjManifold 2, Grassmannian k N))
    (F : C(SmoothSphere 2, Stiefel k N))
    (hgr : ∀ x, stiefelToGr (F x) = g (rpProj 2 x))
    (hneg : ∀ x, F (-x) = reflectFirstOrth k • F x) :
    NormalThetaStructure (tangentialPinMinusStructure k N m) g where
  lift :=
    ⟨Quotient.lift (fun x : SmoothSphere 2 =>
        (Quotient.mk _ ⟨F x, pinPlusFixedSpinor k m hk⟩ : (tangentialPinMinusStructure k N m).B))
        fun x y h => by
          rcases h with rfl | rfl
          · rfl
          · refine Quotient.sound ⟨pinFirstReflect true k hk, ?_⟩
            apply principalTotalEquivProd.injective
            exact Prod.ext
              (by change pinToOrthogonal true k (pinFirstReflect true k hk) • F y = F (-y)
                  rw [pinToOrthogonal_pinFirstReflect, hneg y])
              (pinFirstReflect_smul_fixedSpinor k m hk),
      (isQuotientMap_rpProj 2).continuous_iff.mpr <|
        continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
          F.continuous.prodMk continuous_const⟩
  map_lift p := by
    induction p using Quotient.inductionOn with
    | h x => exact hgr x

/-- Concrete `ℝℙ²` with a tangential `Pin⁻` structure (`= normalPinPlusStructure`), realized via
the Veronese embedding `veroneseRP2 : ℝℙ² ↪ ℝ⁶` for all `N ≥ 6` and `m : ℕ`. -/
def rp2TangentialPinMinusManifold (N m : ℕ) (hN : 2 + 4 ≤ N) :
    ThetaSingularManifold 2 4 N hN (tangentialPinMinusStructure 4 N m) PUnit where
  M := RealProjManifold 2
  e := veroneseRP2
  e_smooth := contMDiff_veroneseRP2
  e_inj := injective_veroneseRP2
  e_imm := veroneseRP2_imm
  f := ContinuousMap.const (RealProjManifold 2) PUnit.unit
  lift := rp2PinMinusLiftOfSingleFlipFrame (k := 4) (N := N) (m := m) (by omega) _
    ⟨fun x => padStiefel hN (veroneseNormalFrame x),
      (continuous_padStiefel hN).comp veroneseNormalFrame.continuous⟩
    (fun x => stiefelToGr_veroneseNormalFrame hN x)
    (fun x => by change padStiefel hN (veroneseNormalFrame (-x)) = _; rw [veroneseNormalFrame_neg, padStiefel_smul]; rfl)

/-- Concrete tangential `Pin⁻` bordism class of `ℝℙ²` in `Ω₂^{Pin⁻}(pt)` (`k = 4, N = 8, m = 0`). -/
def rp2TangentialPinMinusBordismClass :
    ThetaBordismGroup 2 4 8 (by omega) (by omega) (tangentialPinMinusStructure 4 8 0) PUnit :=
  ThetaBordismGroup.mk (rp2TangentialPinMinusManifold 8 0 (by omega))

end SymmetryPhysics.Topology.GeometricBordism.Theta
