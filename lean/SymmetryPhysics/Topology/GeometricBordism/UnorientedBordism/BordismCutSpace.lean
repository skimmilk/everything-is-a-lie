/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.BordismStarGluing

/-!
# Cut-and-Paste Bordism Manifold `CutSpace cP cQ cR`

Constructs the compact Hausdorff smooth `(d + 2)`-manifold with boundary `CutSpace cP cQ cR` by
star open-gluing `(P \ ∂P) × [0, 1]`, `(R \ ∂R) × [0, 1]`, and `(Q \ ∂Q) × [0, 1]` onto
`CutCore d N` (`N × TJunction2D`), together with the side seam reparametrization `sideKappa` /
`sideKappaInv`, compactness `compactSpace_cutSpace`, and the continuous extension `cutMap` of
compatible maps `fP, fQ, fR`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Metric
open scoped Classical

namespace SymmetryPhysics.Topology.GeometricBordism
namespace RelBordismAux

/-! ### 1. Side Seam Reparametrization `sideKappa` / `sideKappaInv` -/

/-- Smooth strictly decreasing seam map `(-tjL - 1, tjL + 1) → (0, 2)` for the upper arms. -/
def sideKappa (lam : ℝ) : ℝ :=
  (1 - lam) + tjL * (2 * smoothStep (-tjL - 1 / 2) (tjL + 1 / 2) lam - 1)

lemma contDiff_sideKappa : ContDiff ℝ ∞ sideKappa :=
  (contDiff_const.sub contDiff_id).add (contDiff_const.mul ((contDiff_const.mul (contDiff_smoothStep _ _)).sub contDiff_const))
lemma sideKappa_zero : sideKappa 0 = 1 := by
  have hmid : ((-tjL - 1 / 2) + (tjL + 1 / 2)) / 2 = (0 : ℝ) := by ring
  unfold sideKappa; rw [← hmid, smoothStep_midpoint (by norm_num [tjL, doubleL])]; ring
lemma sideKappa_of_ge {lam : ℝ} (h : tjL + 1 / 2 ≤ lam) : sideKappa lam = 1 + tjL - lam := by unfold sideKappa; rw [smoothStep_eq_one (by norm_num [tjL, doubleL]) h]; ring
lemma sideKappa_of_le {lam : ℝ} (h : lam ≤ -tjL - 1 / 2) : sideKappa lam = 1 - tjL - lam := by unfold sideKappa; rw [smoothStep_eq_zero (by norm_num [tjL, doubleL]) h]; ring

lemma deriv_sideKappa_neg (lam : ℝ) : deriv sideKappa lam < 0 := by
  let a := -tjL - 1 / 2; let b := tjL + 1 / 2
  have hab : 0 < b - a := by norm_num [a, b, tjL, doubleL]
  have hd_st : HasDerivAt (smoothStep a b) (deriv Real.smoothTransition ((lam - a) / (b - a)) * (b - a)⁻¹) lam := by
    have h1 : HasDerivAt (fun t ↦ (t - a) / (b - a)) (b - a)⁻¹ lam := by simpa [div_eq_mul_inv] using ((hasDerivAt_id lam).sub_const a).div_const (b - a)
    exact ((Real.smoothTransition.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable one_ne_zero _).hasDerivAt.comp lam h1
  have hd : HasDerivAt sideKappa (-1 + tjL * (2 * (deriv Real.smoothTransition ((lam - a) / (b - a)) * (b - a)⁻¹))) lam :=
    (by simpa using (hasDerivAt_const lam (1 : ℝ)).fun_sub (hasDerivAt_id lam) : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) lam).add
      (((hd_st.const_mul 2).sub_const 1).const_mul tjL)
  rw [hd.deriv]; have hmem := deriv_smoothTransition_mem_Icc ((lam - a) / (b - a))
  have hexp2 : Real.exp 2 ≤ 16 := by
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have h1 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)] at h1; linarith
    have hsq : (Real.exp (1 / 2)) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2)]
    calc Real.exp 2 = ((Real.exp (1 / 2)) ^ 2) ^ 2 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      _ ≤ 4 ^ 2 := by nlinarith [sq_nonneg (Real.exp (1 / 2))]
      _ = 16 := by norm_num
  have hval : tjL * (2 * (b - a)⁻¹) ≤ 1 / 256 := by norm_num [a, b, tjL, doubleL]
  nlinarith [hmem.1, hmem.2, inv_pos.mpr hab]

lemma strictAnti_sideKappa : StrictAnti sideKappa := strictAnti_of_deriv_neg deriv_sideKappa_neg
lemma sideKappa_mapsTo : MapsTo sideKappa (Ioo (-tjL - 1) (tjL + 1)) (Ioo 0 2) := fun _ ⟨h1, h2⟩ ↦ by
  have hlo : sideKappa (tjL + 1) = 0 := by rw [sideKappa_of_ge (by norm_num [tjL, doubleL])]; ring
  have hhi : sideKappa (-tjL - 1) = 2 := by rw [sideKappa_of_le (by norm_num [tjL, doubleL])]; ring
  exact ⟨hlo ▸ strictAnti_sideKappa h2, hhi ▸ strictAnti_sideKappa h1⟩

def sideKappaInv (t : ℝ) : ℝ := Function.invFun sideKappa t

lemma sideKappa_surj_Ioo : SurjOn sideKappa (Ioo (-tjL - 1) (tjL + 1)) (Ioo 0 2) := fun y ⟨hy0, hy2⟩ ↦ by
  have hlo : sideKappa (tjL + 1) = 0 := by rw [sideKappa_of_ge (by norm_num [tjL, doubleL])]; ring
  have hhi : sideKappa (-tjL - 1) = 2 := by rw [sideKappa_of_le (by norm_num [tjL, doubleL])]; ring
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' (a := -tjL - 1) (b := tjL + 1) (by norm_num [tjL, doubleL])
    contDiff_sideKappa.continuous.continuousOn (by rw [hlo, hhi]; exact ⟨hy0.le, hy2.le⟩)
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ by rw [← h, hhi] at hfx; linarith,
    lt_of_le_of_ne hx.2 fun h ↦ by rw [h, hlo] at hfx; linarith⟩, hfx⟩

lemma sideKappa_sideKappaInv {t : ℝ} (ht : t ∈ Ioo 0 2) : sideKappa (sideKappaInv t) = t := let ⟨x, _, hx⟩ := sideKappa_surj_Ioo ht; Function.invFun_eq ⟨x, hx⟩
lemma sideKappaInv_sideKappa (lam : ℝ) : sideKappaInv (sideKappa lam) = lam := strictAnti_sideKappa.injective (Function.invFun_eq ⟨lam, rfl⟩)
lemma sideKappaInv_one : sideKappaInv 1 = 0 := by rw [← sideKappa_zero, sideKappaInv_sideKappa]
lemma sideKappaInv_mapsTo : MapsTo sideKappaInv (Ioo 0 2) (Ioo (-tjL - 1) (tjL + 1)) := fun _ ht ↦ by obtain ⟨x, hx, rfl⟩ := sideKappa_surj_Ioo ht; rwa [sideKappaInv_sideKappa]
lemma contDiffOn_sideKappaInv : ContDiffOn ℝ ∞ sideKappaInv (Ioo 0 2) :=
  contDiffOn_inv_of_deriv_ne_zero isOpen_Ioo isOpen_Ioo contDiff_sideKappa.contDiffOn (fun x _ ↦ (deriv_sideKappa_neg x).ne)
    sideKappaInv_mapsTo (fun _ ht ↦ sideKappa_sideKappaInv ht)
    (by have hneg := continuousOn_inv_of_strictMonoOn (f := fun x ↦ sideKappa (-x)) (g := fun y ↦ -sideKappaInv y)
          (a := -(tjL + 1)) (b := tjL + 1) (c := 0) (d := 2)
          (fun _ _ _ _ h ↦ strictAnti_sideKappa (by linarith))
          (fun x hx ↦ sideKappa_mapsTo ⟨by linarith [hx.2], by linarith [hx.1]⟩)
          (fun y hy ↦ ⟨by linarith [(sideKappaInv_mapsTo hy).2], by linarith [(sideKappaInv_mapsTo hy).1]⟩)
          (fun y hy ↦ by simp [sideKappa_sideKappaInv hy])
        exact hneg.neg.congr fun y _ ↦ by simp)

/-! ### 2. Cut-and-Paste Bordism Manifold `CutSpace cP cQ cR` -/

section CutSpace

variable {d : ℕ} {N : Type}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N]

def complOpen {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) : Opens M := ⟨(Set.range c.bdy)ᶜ, (isCompact_range c.continuous_bdy).isClosed.isOpen_compl⟩
omit [IsManifold (𝓡 d) ∞ N] [T2Space N] in
lemma boundary_complOpen {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M] (c : BoundaryCollar (𝓡 d) ∞ N M)
    (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) : ((𝓡 d).prod (𝓡∂ 1)).boundary (complOpen c) = ∅ := by
  ext ⟨p, hp⟩; simp only [mem_empty_iff_false, iff_false]; rw [ModelWithCorners.boundary_open, ← hM]; exact hp

/-- Arm manifold `(M \ ∂M) × [0, 1]` modelled on `(𝓡 (d + 1)).prod (𝓡∂ 1)`. -/
abbrev CutArm {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) : Type :=
  EmptyBdyClosed d (complOpen c) (boundary_complOpen c hM) × Icc (0 : ℝ) 1

private def armOverlap {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) :
    Opens (CutArm c hM) :=
  ⟨{p | p.1.val.1 ∈ c.target},
    c.targetOpen.isOpen.preimage (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))⟩

private def coreSlice (d : ℕ) (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] (V2D : Opens TJunction2D) : Opens (CutCore d N) :=
  ⟨{p | p.snd ∈ V2D}, V2D.isOpen.preimage (continuous_snd.comp CutCore.contMDiff_toProd.continuous)⟩

private structure ArmGlueSpec {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M) where
  V2D : Opens TJunction2D
  toXY : ℝ × ℝ → ℝ × ℝ
  fromXY : ℝ × ℝ → ℝ × ℝ
  contDiff_toXY : ContDiff ℝ ∞ toXY
  contDiff_fromXY : ContDiff ℝ ∞ fromXY
  toXY_mem : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ h : toXY (s, t) ∈ tjSet, (⟨toXY (s, t), h⟩ : TJunction2D) ∈ V2D
  fromXY_mem : ∀ w : TJunction2D, w ∈ V2D → (fromXY w.1).1 ∈ Ioo (0 : ℝ) 1 ∧ (fromXY w.1).2 ∈ Icc (0 : ℝ) 1
  mem_V2D_iff : ∀ w : TJunction2D, w ∈ V2D ↔ 0 < (fromXY w.1).1
  left_inv : ∀ s t, fromXY (toXY (s, t)) = (s, t)
  right_inv : ∀ x y, toXY (fromXY (x, y)) = (x, y)

omit [IsManifold (𝓡 d) ∞ N] [CompactSpace N] [T2Space N] in
private lemma symmVal_pos_of_not_bdy {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    (c : BoundaryCollar (𝓡 d) ∞ N M) {p : M} (hp : p ∈ c.target) (hnb : p ∉ Set.range c.bdy) :
    0 < (c.symmVal ⟨p, hp⟩).2.1 0 := by
  refine lt_of_le_of_ne (c.symmVal ⟨p, hp⟩).2.2 fun h0 ↦ hnb ⟨(c.symmVal ⟨p, hp⟩).1, ?_⟩
  have hmem : ((c.symmVal ⟨p, hp⟩).1, mkHalfClamped 0) ∈ collarOpen N := mkHalfClamped_mem_collar le_rfl one_pos
  exact (collar_val_eq_bdy c hmem rfl rfl).symm.trans (collar_val_eq_of_snd c hp hmem h0)

private def ArmGlueSpec.toDiffeo {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    {c : BoundaryCollar (𝓡 d) ∞ N M} {hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}
    (S : ArmGlueSpec c hM) :
    Diffeomorph ((𝓡 (d + 1)).prod (𝓡∂ 1)) ((𝓡 (d + 1)).prod (𝓡∂ 1)) (armOverlap c hM) (coreSlice d N S.V2D) ∞ := by
  let J := (𝓡 (d + 1)).prod (𝓡∂ 1)
  let toF : armOverlap c hM → coreSlice d N S.V2D := fun a ↦
    let q := c.symmVal ⟨a.1.1.val.1, a.2⟩
    have hs : q.2.1 0 ∈ Ioo (0 : ℝ) 1 := ⟨symmVal_pos_of_not_bdy c a.2 a.1.1.val.2, c.symmVal_mem_collar ⟨a.1.1.val.1, a.2⟩⟩
    ⟨⟨q.1, ⟨S.toXY (q.2.1 0, a.1.2.1), (S.toXY_mem _ hs _ a.1.2.2).1⟩⟩, (S.toXY_mem _ hs _ a.1.2.2).2⟩
  let invF : coreSlice d N S.V2D → armOverlap c hM := fun v ↦
    let st := S.fromXY v.1.snd.1
    have hst := S.fromXY_mem v.1.snd v.2
    have hcol : (v.1.fst, mkHalfClamped st.1) ∈ collarOpen N := mkHalfClamped_mem_collar hst.1.1.le hst.1.2
    have hnb : c.val ⟨(v.1.fst, mkHalfClamped st.1), hcol⟩ ∉ Set.range c.bdy := fun ⟨x, hx⟩ ↦ by
      have h0 : (c.symmVal ⟨c.val ⟨(v.1.fst, mkHalfClamped st.1), hcol⟩, c.val_mem_target _⟩).2.1 0 = 0 := by
        rw [show (⟨c.val ⟨(v.1.fst, mkHalfClamped st.1), hcol⟩, c.val_mem_target _⟩ : c.targetOpen) = ⟨c.bdy x, c.bdy_mem_target x⟩ from Subtype.ext hx.symm, c.symmVal_bdy x]; rfl
      rw [c.symmVal_val, mkHalfClamped_val_zero, max_eq_left hst.1.1.le] at h0; linarith [hst.1.1]
    ⟨(⟨⟨c.val ⟨(v.1.fst, mkHalfClamped st.1), hcol⟩, hnb⟩⟩, ⟨st.2, hst.2⟩), c.val_mem_target _⟩
  refine
    { toEquiv :=
        { toFun := toF, invFun := invF
          left_inv := fun a ↦ by
            apply Subtype.ext; refine Prod.ext (EmptyBdyClosed.ext (Subtype.ext ?_)) (Subtype.ext ?_)
            · exact collar_val_eq_of_snd c a.2 _ (congrArg Prod.fst (S.left_inv _ _))
            · exact congrArg Prod.snd (S.left_inv _ _)
          right_inv := fun ⟨⟨n, ⟨⟨x, y⟩, hts⟩⟩, hv⟩ ↦ by
            apply Subtype.ext; dsimp only [toF, invF]; congr 1
            · rw [c.symmVal_val]
            · apply Subtype.ext
              have hs0 : 0 ≤ (S.fromXY (x, y)).1 := (S.fromXY_mem ⟨(x, y), hts⟩ hv).1.1.le
              change S.toXY ((c.symmVal ⟨c.val _, _⟩).2.1 0, (S.fromXY (x, y)).2) = (x, y)
              rw [c.symmVal_val, mkHalfClamped_val_zero, max_eq_left hs0]; exact S.right_inv x y }
      contMDiff_toFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hEB : ContMDiff (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ (EmptyBdyClosed.val (d := d) (M := complOpen c) (hbdy := boundary_complOpen c hM)) :=
          EmptyBdyClosed.contMDiff_from_iff.mpr contMDiff_id
        have hP : ContMDiff J ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun a : armOverlap c hM ↦ a.1.1.val.1) :=
          contMDiff_subtype_val.comp (hEB.comp (contMDiff_fst.comp contMDiff_subtype_val))
        have hsym : ContMDiff J ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun a : armOverlap c hM ↦ c.symmVal ⟨a.1.1.val.1, a.2⟩) :=
          contMDiff_subtype_val.comp (c.toDiffeomorph.symm.contMDiff.comp ((BoundaryCollar.contMDiff_opens_iff).mpr hP))
        have hT : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun a : armOverlap c hM ↦ a.1.2.1) :=
          contMDiff_icc_val.comp (contMDiff_snd.comp contMDiff_subtype_val)
        have hTJ : ContMDiff J ((𝓡 1).prod (𝓡∂ 1)) ∞ (fun a : armOverlap c hM ↦ (toF a).1.snd) := fun a ↦
          TJunction2D.contMDiffAt_iff_val.mpr (S.contDiff_toXY.contMDiff.comp ((contMDiff_halfCoord.comp (contMDiff_snd.comp hsym)).prodMk_space hT) a)
        exact CutCore.contMDiff_ofProd.comp ((contMDiff_fst.comp hsym).prodMk hTJ)
      contMDiff_invFun := by
        rw [BoundaryCollar.contMDiff_opens_iff]
        have hProd := (CutCore.contMDiff_toProd (d := d) (N := N)).comp (contMDiff_subtype_val (U := coreSlice d N S.V2D))
        have hXY : ContMDiff J 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : coreSlice d N S.V2D ↦ S.fromXY v.1.snd.1) :=
          S.contDiff_fromXY.contMDiff.comp (TJunction2D.contMDiff_val.comp (contMDiff_snd.comp hProd))
        have hcol : ContMDiff J ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun v : coreSlice d N S.V2D ↦
            (⟨(v.1.fst, mkHalfClamped (S.fromXY v.1.snd.1).1),
              mkHalfClamped_mem_collar (S.fromXY_mem v.1.snd v.2).1.1.le (S.fromXY_mem v.1.snd v.2).1.2⟩ : collarOpen N)) :=
          (BoundaryCollar.contMDiff_opens_iff).mpr ((contMDiff_fst.comp hProd).prodMk
            (contMDiffOn_univ.mp (contMDiffOn_mkHalfClamped (contDiff_fst.contMDiff.comp hXY).contMDiffOn fun v _ ↦ (S.fromXY_mem v.1.snd v.2).1.1.le)))
        have hM_map : ContMDiff J ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun v : coreSlice d N S.V2D ↦ (invF v).1.1.val.1) :=
          (contMDiff_subtype_val (U := c.targetOpen)).comp (c.toDiffeomorph.contMDiff.comp hcol)
        have h1 : ContMDiff J (𝓡 (d + 1)) ∞ (fun v : coreSlice d N S.V2D ↦ (invF v).1.1) :=
          EmptyBdyClosed.contMDiff_to_iff.mpr ((BoundaryCollar.contMDiff_opens_iff (U := complOpen c)).mpr hM_map)
        exact h1.prodMk (fun v ↦ contMDiffAt_to_icc ((contDiff_snd.contMDiff.comp hXY) v)) }

omit [T2Space N] in
private lemma ArmGlueSpec.isClosed_graph {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M]
    [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
    {c : BoundaryCollar (𝓡 d) ∞ N M} {hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M}
    (S : ArmGlueSpec c hM) :
    IsClosed {p : CutArm c hM × CutCore d N | ∃ ha : p.1 ∈ armOverlap c hM, (S.toDiffeo ⟨p.1, ha⟩).1 = p.2} := by
  rw [← isOpen_compl_iff, isOpen_prod_iff]
  rintro a b hnot
  have hS_cont : Continuous (fun v : CutCore d N ↦ (S.fromXY v.snd.1).1) :=
    continuous_fst.comp (S.contDiff_fromXY.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp CutCore.contMDiff_toProd.continuous)))
  rcases lt_trichotomy 0 (S.fromXY b.snd.1).1 with hpos | hzero | hneg
  · have hbV : b ∈ coreSlice d N S.V2D := (S.mem_V2D_iff b.snd).mpr hpos
    have hne : a ≠ (S.toDiffeo.symm ⟨b, hbV⟩).1 := fun h ↦ hnot ⟨h ▸ (S.toDiffeo.symm ⟨b, hbV⟩).2, by
      have : (⟨a, h ▸ (S.toDiffeo.symm ⟨b, hbV⟩).2⟩ : armOverlap c hM) = S.toDiffeo.symm ⟨b, hbV⟩ := Subtype.ext h
      rw [this, S.toDiffeo.apply_symm_apply]⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, ha₁, hsym₂, hdisj⟩ := t2_separation hne
    let W : Set (CutCore d N) := Subtype.val '' (S.toDiffeo.symm ⁻¹' (Subtype.val ⁻¹' U₂))
    have hW : IsOpen W := (coreSlice d N S.V2D).isOpen.isOpenMap_subtype_val _ ((hU₂.preimage continuous_subtype_val).preimage S.toDiffeo.symm.continuous)
    refine ⟨U₁, W, hU₁, hW, ha₁, ⟨⟨b, hbV⟩, hsym₂, rfl⟩, fun ⟨a', b'⟩ ⟨ha', ⟨v, hv, hvb⟩⟩ ⟨haO, hEq⟩ ↦ ?_⟩
    have hvEq : S.toDiffeo ⟨a', haO⟩ = v := Subtype.ext (hEq.trans hvb.symm)
    have : a' = (S.toDiffeo.symm v).1 := by rw [← hvEq, S.toDiffeo.symm_apply_apply]
    exact Set.disjoint_left.mp hdisj ha' (this ▸ hv)
  · let s₀ : ℝ := if h : a.1.val.1 ∈ c.target then (c.symmVal ⟨a.1.val.1, h⟩).2.1 0 else 1
    have hs₀ : 0 < s₀ := by
      unfold s₀; split_ifs with h
      · exact symmVal_pos_of_not_bdy c h a.1.val.2
      · exact one_pos
    let δ : ℝ := min (s₀ / 2) (1 / 4)
    have hδ0 : 0 < δ := lt_min (half_pos hs₀) (by norm_num)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let K : Set M := (fun p : N × Icc (0 : ℝ) δ ↦ c.val ⟨(p.1, mkHalfClamped p.2.1), mkHalfClamped_mem_collar p.2.2.1 (lt_of_le_of_lt p.2.2.2 hδ1)⟩) '' univ
    have hK_closed : IsClosed K := (isCompact_univ.image (c.toDiffeomorph.continuous.subtype_val.comp
      ((continuous_fst.prodMk (continuous_mkHalfClamped.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _))).isClosed
    let U : Set (CutArm c hM) := {x | x.1.val.1 ∉ K}
    have hU : IsOpen U := hK_closed.isOpen_compl.preimage (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))
    have haU : a ∈ U := by
      rintro ⟨⟨x, ⟨r, hr0, hrδ⟩⟩, _, hEq⟩
      have hm : a.1.val.1 ∈ c.target := hEq ▸ c.val_mem_target _
      have hsEq : (c.symmVal ⟨a.1.val.1, hm⟩).2.1 0 = r := by
        have hsub : (⟨a.1.val.1, hm⟩ : c.targetOpen) = ⟨c.val ⟨(x, mkHalfClamped r), mkHalfClamped_mem_collar hr0 (lt_of_le_of_lt hrδ hδ1)⟩, c.val_mem_target _⟩ := Subtype.ext hEq.symm
        change (c.symmVal ⟨a.1.val.1, hm⟩).2.1 0 = r; rw [hsub, c.symmVal_val, mkHalfClamped_val_zero, max_eq_left hr0]
      have hs₀' : s₀ = r := by unfold s₀; rw [dif_pos hm, hsEq]
      have : δ ≤ s₀ / 2 := min_le_left _ _; linarith
    refine ⟨U, {v | (S.fromXY v.snd.1).1 < δ}, hU, isOpen_Iio.preimage hS_cont, haU, by change (S.fromXY b.snd.1).1 < δ; linarith,
      fun ⟨a', b'⟩ ⟨ha', hb'⟩ ⟨haO, hEq⟩ ↦ ha' ?_⟩
    have haO' : a'.1.val.1 ∈ c.target := haO
    have hEq' : (S.toDiffeo ⟨a', haO'⟩).1 = b' := hEq
    have h1 : (S.fromXY b'.snd.1).1 = (c.symmVal ⟨a'.1.val.1, haO'⟩).2.1 0 := by
      rw [← hEq']; exact congrArg Prod.fst (S.left_inv _ _)
    have hbLt : (S.fromXY b'.snd.1).1 < δ := hb'
    refine ⟨((c.symmVal ⟨a'.1.val.1, haO'⟩).1, ⟨(c.symmVal ⟨a'.1.val.1, haO'⟩).2.1 0, (c.symmVal ⟨a'.1.val.1, haO'⟩).2.2, by linarith⟩),
      mem_univ _, collar_val_eq_of_snd c haO' _ rfl⟩
  · refine ⟨univ, {v | (S.fromXY v.snd.1).1 < 0}, isOpen_univ, isOpen_Iio.preimage hS_cont, trivial, hneg,
      fun ⟨a', b'⟩ ⟨_, hb'⟩ ⟨haO, hEq⟩ ↦ ?_⟩
    have hb'V : b' ∈ coreSlice d N S.V2D := by
      have hEq' : (S.toDiffeo ⟨a', haO⟩).1 = b' := hEq
      rw [← hEq']; exact (S.toDiffeo ⟨a', haO⟩).2
    have hbLt : (S.fromXY b'.snd.1).1 < 0 := hb'
    linarith [(S.mem_V2D_iff b'.snd).mp hb'V]

lemma tjSet_arm0_le {w : TJunction2D} (hw : w.1.1 < -2 * tjL) : w.1.2 ≤ tjL := by
  have h1 := w.2.2.2.2 (by linarith [tjL_pos])
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_add] at h1; unfold tjC0 at h1
  by_contra hgt; push Not at hgt; linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - w.1.2 < tjL by linarith)]

lemma tjSet_arm1_le {w : TJunction2D} (hw : 2 * tjL < w.1.1) : w.1.2 ≤ tjL := by
  have h1 := w.2.2.2.1 (by linarith [tjL_pos])
  rw [expNegInvGlue.zero_of_nonpos (by linarith), zero_add] at h1; unfold tjC0 at h1
  by_contra hgt; push Not at hgt; linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - w.1.2 < tjL by linarith)]

lemma tjSet_arm2_mem {w : TJunction2D} (hw : 2 * tjL < w.1.2) : w.1.1 ∈ Icc (-tjL) tjL := by
  have hz : expNegInvGlue (2 * tjL - w.1.2) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  constructor
  · by_contra hlt; push Not at hlt; have h1 := w.2.2.2.2 (by linarith [tjL_pos]); rw [hz, add_zero] at h1; unfold tjC0 at h1
    linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL + w.1.1 < tjL by linarith)]
  · by_contra hgt; push Not at hgt; have h1 := w.2.2.2.1 (by linarith [tjL_pos]); rw [hz, add_zero] at h1; unfold tjC0 at h1
    linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - w.1.1 < tjL by linarith)]

private def specP {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
    (cP : BoundaryCollar (𝓡 d) ∞ N P) (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P) : ArmGlueSpec cP hP where
  V2D := ⟨{w | w.1.1 < -2 * tjL}, isOpen_Iio.preimage (continuous_fst.comp continuous_subtype_val)⟩
  toXY p := (-2 * tjL - p.1, tjL * p.2); fromXY q := (-2 * tjL - q.1, q.2 / tjL)
  contDiff_toXY := (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  contDiff_fromXY := (contDiff_const.sub contDiff_fst).prodMk (contDiff_snd.div_const tjL)
  toXY_mem s hs t ht := ⟨tjSet_mem_of_bot ⟨by linarith [hs.2], by linarith [tjL_pos, hs.1]⟩ (mul_nonneg tjL_pos.le ht.1) (by nlinarith [tjL_pos, ht.2]), by change -2 * tjL - s < -2 * tjL; linarith [hs.1]⟩
  fromXY_mem w hw := by
    have hw' : w.1.1 < -2 * tjL := hw
    exact ⟨⟨by change 0 < -2 * tjL - w.1.1; linarith, by change -2 * tjL - w.1.1 < 1; linarith [w.2.1.1]⟩,
      ⟨div_nonneg w.2.2.1.1 tjL_pos.le, (div_le_one tjL_pos).mpr (tjSet_arm0_le hw')⟩⟩
  mem_V2D_iff w := by change w.1.1 < -2 * tjL ↔ 0 < -2 * tjL - w.1.1; constructor <;> intro h <;> linarith
  left_inv s t := Prod.ext (by ring) (by field_simp [tjL_pos.ne'])
  right_inv x y := Prod.ext (by ring) (by field_simp [tjL_pos.ne'])

private def specR {R : Type} [TopologicalSpace R] [T2Space R]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) R] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ R]
    (cR : BoundaryCollar (𝓡 d) ∞ N R) (hR : Set.range cR.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary R) : ArmGlueSpec cR hR where
  V2D := ⟨{w | 2 * tjL < w.1.1}, isOpen_Ioi.preimage (continuous_fst.comp continuous_subtype_val)⟩
  toXY p := (2 * tjL + p.1, tjL * p.2); fromXY q := (q.1 - 2 * tjL, q.2 / tjL)
  contDiff_toXY := (contDiff_const.add contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  contDiff_fromXY := (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.div_const tjL)
  toXY_mem s hs t ht := ⟨tjSet_mem_of_bot ⟨by linarith [tjL_pos, hs.1], by linarith [hs.2]⟩ (mul_nonneg tjL_pos.le ht.1) (by nlinarith [tjL_pos, ht.2]), by change 2 * tjL < 2 * tjL + s; linarith [hs.1]⟩
  fromXY_mem w hw := by
    have hw' : 2 * tjL < w.1.1 := hw
    exact ⟨⟨by change 0 < w.1.1 - 2 * tjL; linarith, by change w.1.1 - 2 * tjL < 1; linarith [w.2.1.2]⟩,
      ⟨div_nonneg w.2.2.1.1 tjL_pos.le, (div_le_one tjL_pos).mpr (tjSet_arm1_le hw')⟩⟩
  mem_V2D_iff w := by change 2 * tjL < w.1.1 ↔ 0 < w.1.1 - 2 * tjL; constructor <;> intro h <;> linarith
  left_inv s t := Prod.ext (by ring) (by field_simp [tjL_pos.ne'])
  right_inv x y := Prod.ext (by ring) (by field_simp [tjL_pos.ne'])

private def specQ {Q : Type} [TopologicalSpace Q] [T2Space Q]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
    (cQ : BoundaryCollar (𝓡 d) ∞ N Q) (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q) : ArmGlueSpec cQ hQ where
  V2D := ⟨{w | 2 * tjL < w.1.2}, isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)⟩
  toXY p := ((2 * p.2 - 1) * tjL, 2 * tjL + p.1); fromXY q := (q.2 - 2 * tjL, (q.1 / tjL + 1) / 2)
  contDiff_toXY := (((contDiff_const.mul contDiff_snd).sub contDiff_const).mul contDiff_const).prodMk (contDiff_const.add contDiff_fst)
  contDiff_fromXY := (contDiff_snd.sub contDiff_const).prodMk (((contDiff_fst.div_const tjL).add contDiff_const).div_const 2)
  toXY_mem s hs t ht := ⟨tjSet_mem_of_top ⟨by nlinarith [tjL_pos, ht.1], by nlinarith [tjL_pos, ht.2]⟩ ⟨by linarith [tjL_pos, hs.1], by linarith [hs.2]⟩, by change 2 * tjL < 2 * tjL + s; linarith [hs.1]⟩
  fromXY_mem w hw := by
    have hw' : 2 * tjL < w.1.2 := hw; have hx := tjSet_arm2_mem hw'
    have h1 : -1 ≤ w.1.1 / tjL := (le_div_iff₀ tjL_pos).mpr (by linarith [hx.1])
    have h2 : w.1.1 / tjL ≤ 1 := (div_le_iff₀ tjL_pos).mpr (by linarith [hx.2])
    exact ⟨⟨by change 0 < w.1.2 - 2 * tjL; linarith, by change w.1.2 - 2 * tjL < 1; linarith [w.2.2.1.2]⟩,
      ⟨by change 0 ≤ (w.1.1 / tjL + 1) / 2; linarith, by change (w.1.1 / tjL + 1) / 2 ≤ 1; linarith⟩⟩
  mem_V2D_iff w := by change 2 * tjL < w.1.2 ↔ 0 < w.1.2 - 2 * tjL; constructor <;> intro h <;> linarith
  left_inv s t := Prod.ext (by ring) (by field_simp [tjL_pos.ne']; ring)
  right_inv x y := Prod.ext (by field_simp [tjL_pos.ne']; ring) (by ring)

variable {P Q R : Type}
  [TopologicalSpace P] [T2Space P] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) P] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ P]
  [TopologicalSpace Q] [T2Space Q] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) Q] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ Q]
  [TopologicalSpace R] [T2Space R] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) R] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ R]

section CutSpaceTriad

variable (cP : BoundaryCollar (𝓡 d) ∞ N P) (cQ : BoundaryCollar (𝓡 d) ∞ N Q) (cR : BoundaryCollar (𝓡 d) ∞ N R)
  (hP : Set.range cP.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary P)
  (hQ : Set.range cQ.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary Q)
  (hR : Set.range cR.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary R)

def cutArms : Fin 3 → Type | 0 => CutArm cP hP | 1 => CutArm cR hR | 2 => CutArm cQ hQ
instance : ∀ i, TopologicalSpace (cutArms cP cQ cR hP hQ hR i) | 0 => inferInstanceAs (TopologicalSpace (CutArm cP hP)) | 1 => inferInstanceAs (TopologicalSpace (CutArm cR hR)) | 2 => inferInstanceAs (TopologicalSpace (CutArm cQ hQ))
instance : ∀ i, T2Space (cutArms cP cQ cR hP hQ hR i) | 0 => inferInstanceAs (T2Space (CutArm cP hP)) | 1 => inferInstanceAs (T2Space (CutArm cR hR)) | 2 => inferInstanceAs (T2Space (CutArm cQ hQ))
instance : ∀ i, ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin (d + 1))) (EuclideanHalfSpace 1)) (cutArms cP cQ cR hP hQ hR i)
  | 0 => inferInstanceAs (ChartedSpace _ (CutArm cP hP)) | 1 => inferInstanceAs (ChartedSpace _ (CutArm cR hR)) | 2 => inferInstanceAs (ChartedSpace _ (CutArm cQ hQ))
instance : ∀ i, IsManifold ((𝓡 (d + 1)).prod (𝓡∂ 1)) ∞ (cutArms cP cQ cR hP hQ hR i)
  | 0 => inferInstanceAs (IsManifold _ _ (CutArm cP hP)) | 1 => inferInstanceAs (IsManifold _ _ (CutArm cR hR)) | 2 => inferInstanceAs (IsManifold _ _ (CutArm cQ hQ))

/-- Star open-gluing data for the cut-and-paste bordism `CutSpace cP cQ cR`. -/
def cutStarData : StarGluingData ((𝓡 (d + 1)).prod (𝓡∂ 1)) (CutCore d N) (cutArms cP cQ cR hP hQ hR) where
  O | 0 => armOverlap cP hP | 1 => armOverlap cR hR | 2 => armOverlap cQ hQ
  V | 0 => coreSlice d N (specP cP hP).V2D | 1 => coreSlice d N (specR cR hR).V2D | 2 => coreSlice d N (specQ cQ hQ).V2D
  φ | 0 => (specP cP hP).toDiffeo | 1 => (specR cR hR).toDiffeo | 2 => (specQ cQ hQ).toDiffeo
  hdisj := fun i j hij ↦ Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
    fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
    · have : p.snd.1.1 < -2 * tjL := hp₁; have : 2 * tjL < p.snd.1.1 := hp₂; linarith [tjL_pos]
    · have h0 := tjSet_arm0_le hp₁; have : 2 * tjL < p.snd.1.2 := hp₂; linarith [tjL_pos]
    · have : 2 * tjL < p.snd.1.1 := hp₁; have : p.snd.1.1 < -2 * tjL := hp₂; linarith [tjL_pos]
    · have h1 := tjSet_arm1_le hp₁; have : 2 * tjL < p.snd.1.2 := hp₂; linarith [tjL_pos]
    · have : 2 * tjL < p.snd.1.2 := hp₁; have h0 := tjSet_arm0_le hp₂; linarith [tjL_pos]
    · have : 2 * tjL < p.snd.1.2 := hp₁; have h1 := tjSet_arm1_le hp₂; linarith [tjL_pos]
  hclosed | 0 => (specP cP hP).isClosed_graph | 1 => (specR cR hR).isClosed_graph | 2 => (specQ cQ hQ).isClosed_graph

/-- The cut-and-paste bordism manifold `CutSpace cP cQ cR`. -/
abbrev CutSpace := (cutStarData cP cQ cR hP hQ hR).Space

lemma compactSpace_cutSpace [CompactSpace P] [CompactSpace Q] [CompactSpace R] :
    CompactSpace (CutSpace cP cQ cR hP hQ hR) := by
  let D := cutStarData cP cQ cR hP hQ hR
  let K2 : Set TJunction2D := {w | w.1.1 ∈ Icc (-2 * tjL - 1 / 2) (2 * tjL + 1 / 2) ∧ w.1.2 ∈ Icc 0 (2 * tjL + 1 / 2)}
  have hK2 : IsCompact K2 := by
    have hK2_raw : IsCompact (tjSet ∩ (Icc (-2 * tjL - 1 / 2) (2 * tjL + 1 / 2) ×ˢ Icc 0 (2 * tjL + 1 / 2))) := by
      refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ inter_subset_right
      have hcG : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).continuous
      have hEq : tjSet ∩ (Icc (-2 * tjL - 1 / 2) (2 * tjL + 1 / 2) ×ˢ Icc 0 (2 * tjL + 1 / 2)) =
          (Icc (-2 * tjL - 1 / 2) (2 * tjL + 1 / 2) ×ˢ Icc 0 (2 * tjL + 1 / 2)) ∩
          ({p : ℝ × ℝ | p.1 ≤ 0} ∪ {p | tjC0 ≤ expNegInvGlue (2 * tjL - p.1) + expNegInvGlue (2 * tjL - p.2)}) ∩
          ({p : ℝ × ℝ | 0 ≤ p.1} ∪ {p | tjC0 ≤ expNegInvGlue (2 * tjL + p.1) + expNegInvGlue (2 * tjL - p.2)}) := by
        ext ⟨x, y⟩; simp only [tjSet, mem_inter_iff, mem_prod, mem_union, mem_ofPred_eq, mem_Icc, mem_Ioo, mem_Ico]
        refine ⟨fun ⟨⟨_, _, hR, hL⟩, hx, hy⟩ ↦ ⟨⟨⟨hx, hy⟩, (le_total x 0).elim Or.inl (fun h ↦ Or.inr (hR h))⟩,
          (le_total 0 x).elim Or.inl (fun h ↦ Or.inr (hL h))⟩, fun ⟨⟨⟨hx, hy⟩, hR⟩, hL⟩ ↦
          ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨hy.1, by linarith [hy.2]⟩,
            fun h0 ↦ by rcases eq_or_lt_of_le h0 with rfl | hpos
                        · rw [sub_zero]; have := expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL by linarith [tjL_pos]); unfold tjC0; linarith [expNegInvGlue.nonneg (2 * tjL - y)]
                        · exact hR.resolve_left (not_le.mpr hpos),
            fun h0 ↦ by rcases eq_or_lt_of_le h0 with rfl | hneg
                        · rw [add_zero]; have := expNegInvGlue_lt_of_lt (by linarith [tjL_pos]) (show tjL < 2 * tjL by linarith [tjL_pos]); unfold tjC0; linarith [expNegInvGlue.nonneg (2 * tjL - y)]
                        · exact hL.resolve_left (not_le.mpr hneg)⟩, hx, hy⟩⟩
      rw [hEq]
      exact ((isClosed_Icc.prod isClosed_Icc).inter ((isClosed_Iic.preimage continuous_fst).union
        (isClosed_Ici.preimage ((hcG.comp (continuous_const.sub continuous_fst)).add (hcG.comp (continuous_const.sub continuous_snd)))))).inter
        ((isClosed_Ici.preimage continuous_fst).union
          (isClosed_Ici.preimage ((hcG.comp (continuous_const.add continuous_fst)).add (hcG.comp (continuous_const.sub continuous_snd)))))
    exact Topology.IsInducing.isCompact_iff ⟨rfl⟩ |>.mpr (by
      have hIm : Subtype.val '' K2 = tjSet ∩ (Icc (-2 * tjL - 1 / 2) (2 * tjL + 1 / 2) ×ˢ Icc 0 (2 * tjL + 1 / 2)) := by
        ext p; exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ ⟨w.2, hw⟩, fun ⟨hp, h1⟩ ↦ ⟨⟨p, hp⟩, h1, rfl⟩⟩
      rw [hIm]; exact hK2_raw)
  have hKC : IsCompact {p : CutCore d N | p.snd ∈ K2} := by
    have hIm : (fun p : N × TJunction2D ↦ (⟨p.1, p.2⟩ : CutCore d N)) '' (univ ×ˢ K2) = {p : CutCore d N | p.snd ∈ K2} := by
      ext ⟨n, w⟩; simp only [mem_image, mem_prod, mem_univ, true_and, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, _⟩, hw, h⟩ ↦ by cases h; exact hw, fun hw ↦ ⟨(n, w), hw, rfl⟩⟩
    exact hIm ▸ (isCompact_univ.prod hK2).image CutCore.contMDiff_ofProd.continuous
  have hArmK : ∀ {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
      (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M),
      IsCompact {p : CutArm c hM | p.1.val.1 ∉ c.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}} := fun {M} _ _ _ _ _ c hM ↦ by
    let S : Set M := (c.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2})ᶜ
    have hS_closed : IsClosed S := by
      rw [show S = (Subtype.val '' (c.toDiffeomorph.toHomeomorph '' ((fun q : collarOpen N ↦ q.1.2.1 0) ⁻¹' Iio (1 / 2))))ᶜ by
        simp [S, BoundaryCollar.val, ← Set.image_comp]; rfl]
      exact (c.targetOpen.isOpen.isOpenMap_subtype_val _ (c.toDiffeomorph.toHomeomorph.isOpenMap _
        (isOpen_Iio.preimage (continuous_halfCoord.comp (continuous_snd.comp continuous_subtype_val))))).isClosed_compl
    have hsub : S ⊆ (Set.range c.bdy)ᶜ := fun x hx ⟨y, hy⟩ ↦ hx ⟨⟨(y, 0), mem_collarDomain_zero _⟩, by norm_num, hy⟩
    let K1 : Set (EmptyBdyClosed d (complOpen c) (boundary_complOpen c hM)) := {p | p.val.1 ∈ S}
    have hK1 : IsCompact K1 := by
      rw [(show Topology.IsInducing (fun p : EmptyBdyClosed d (complOpen c) (boundary_complOpen c hM) ↦ p.val.1) from
        ⟨by rw [show (fun p : EmptyBdyClosed d (complOpen c) (boundary_complOpen c hM) ↦ p.val.1) = Subtype.val ∘ EmptyBdyClosed.val from rfl, ← induced_compose]; rfl⟩).isCompact_iff]
      rw [show (fun p : EmptyBdyClosed d (complOpen c) (boundary_complOpen c hM) ↦ p.val.1) '' K1 = S by
        ext x; exact ⟨fun ⟨p, hp, h⟩ ↦ h ▸ hp, fun hx ↦ ⟨⟨⟨x, hsub hx⟩⟩, hx, rfl⟩⟩]; exact hS_closed.isCompact
    have hEqP : K1 ×ˢ (univ : Set (Icc (0 : ℝ) 1)) = {p : CutArm c hM | p.1.val.1 ∉ c.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}} := by
      ext ⟨x, y⟩; simp [K1, S]
    exact hEqP ▸ hK1.prod isCompact_univ
  have hNotSmall : ∀ {M : Type} [TopologicalSpace M] [T2Space M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) M] [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ M]
      (c : BoundaryCollar (𝓡 d) ∞ N M) (hM : Set.range c.bdy = ((𝓡 d).prod (𝓡∂ 1)).boundary M)
      (S : ArmGlueSpec c hM) {n : N} {w : TJunction2D} (hwV : (⟨n, w⟩ : CutCore d N) ∈ coreSlice d N S.V2D),
      1 / 2 ≤ (S.fromXY w.1).1 →
      (S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).1.1.val.1 ∉ c.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2} :=
    fun {M} _ _ _ _ c _ S {n} {w} hwV hge ⟨q, hql, hEq⟩ ↦ by
      have hql' : q.1.2.1 0 < 1 / 2 := hql
      have h1 : (c.symmVal ⟨(S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).1.1.val.1, (S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).2⟩).2.1 0 = (S.fromXY w.1).1 := by
        change (c.symmVal ⟨c.val _, _⟩).2.1 0 = _; rw [c.symmVal_val, mkHalfClamped_val_zero, max_eq_left (S.fromXY_mem w hwV).1.1.le]
      have h2 : (c.symmVal ⟨(S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).1.1.val.1, (S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).2⟩).2.1 0 = q.1.2.1 0 := by
        rw [show (⟨(S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).1.1.val.1, (S.toDiffeo.symm ⟨⟨n, w⟩, hwV⟩).2⟩ : c.targetOpen) = ⟨c.val q, c.val_mem_target q⟩ from Subtype.ext hEq.symm, c.symmVal_val]
      linarith
  refine D.compactSpace_of_cover hKC (KA := fun
    | 0 => {p : CutArm cP hP | p.1.val.1 ∉ cP.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}}
    | 1 => {p : CutArm cR hR | p.1.val.1 ∉ cR.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}}
    | 2 => {p : CutArm cQ hQ | p.1.val.1 ∉ cQ.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}})
    (fun | 0 => hArmK cP hP | 1 => hArmK cR hR | 2 => hArmK cQ hQ) fun z ↦ ?_
  refine Quotient.inductionOn' z fun | .inr ⟨n, w⟩ => ?_ | .inl ⟨i, a⟩ => ?_
  · by_cases h0 : w.1.1 < -2 * tjL - 1 / 2
    · have hwV : ⟨n, w⟩ ∈ D.V 0 := by change w.1.1 < -2 * tjL; linarith
      exact Or.inr ⟨0, ((D.φ 0).symm ⟨⟨n, w⟩, hwV⟩).1, hNotSmall cP hP (specP cP hP) hwV (by change 1 / 2 ≤ -2 * tjL - w.1.1; linarith),
        by rw [D.ιArm_eq_ιCore, (D.φ 0).apply_symm_apply]; rfl⟩
    · by_cases h1 : 2 * tjL + 1 / 2 < w.1.1
      · have hwV : ⟨n, w⟩ ∈ D.V 1 := by change 2 * tjL < w.1.1; linarith
        exact Or.inr ⟨1, ((D.φ 1).symm ⟨⟨n, w⟩, hwV⟩).1, hNotSmall cR hR (specR cR hR) hwV (by change 1 / 2 ≤ w.1.1 - 2 * tjL; linarith),
          by rw [D.ιArm_eq_ιCore, (D.φ 1).apply_symm_apply]; rfl⟩
      · by_cases h2 : 2 * tjL + 1 / 2 < w.1.2
        · have hwV : ⟨n, w⟩ ∈ D.V 2 := by change 2 * tjL < w.1.2; linarith
          exact Or.inr ⟨2, ((D.φ 2).symm ⟨⟨n, w⟩, hwV⟩).1, hNotSmall cQ hQ (specQ cQ hQ) hwV (by change 1 / 2 ≤ w.1.2 - 2 * tjL; linarith),
            by rw [D.ιArm_eq_ιCore, (D.φ 2).apply_symm_apply]; rfl⟩
        · exact Or.inl ⟨⟨n, w⟩, ⟨⟨not_lt.mp h0, not_lt.mp h1⟩, w.2.2.1.1, not_lt.mp h2⟩, rfl⟩
  · fin_cases i
    · by_cases hq : a.1.val.1 ∈ cP.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}
      · rcases hq with ⟨q, hql, hEq⟩; have haO : a ∈ D.O 0 := by change a.1.val.1 ∈ cP.target; rw [← hEq]; exact cP.val_mem_target q
        have hql' : q.1.2.1 0 < 1 / 2 := hql
        refine Or.inl ⟨(D.φ 0 ⟨a, haO⟩).1, ?_, (D.ιArm_eq_ιCore 0 ⟨a, haO⟩).symm⟩
        have hs : (cP.symmVal ⟨a.1.val.1, haO⟩).2.1 0 = q.1.2.1 0 := by
          rw [show (⟨a.1.val.1, haO⟩ : cP.targetOpen) = ⟨cP.val q, cP.val_mem_target q⟩ from Subtype.ext hEq.symm, cP.symmVal_val]
        exact ⟨⟨by change -2 * tjL - 1 / 2 ≤ -2 * tjL - _; linarith, by change -2 * tjL - _ ≤ 2 * tjL + 1 / 2; linarith [tjL_pos, q.1.2.2]⟩,
          mul_nonneg tjL_pos.le a.2.2.1, by change tjL * a.2.1 ≤ 2 * tjL + 1 / 2; nlinarith [tjL_pos, a.2.2.2]⟩
      · exact Or.inr ⟨0, a, hq, rfl⟩
    · by_cases hq : a.1.val.1 ∈ cR.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}
      · rcases hq with ⟨q, hql, hEq⟩; have haO : a ∈ D.O 1 := by change a.1.val.1 ∈ cR.target; rw [← hEq]; exact cR.val_mem_target q
        have hql' : q.1.2.1 0 < 1 / 2 := hql
        refine Or.inl ⟨(D.φ 1 ⟨a, haO⟩).1, ?_, (D.ιArm_eq_ιCore 1 ⟨a, haO⟩).symm⟩
        have hs : (cR.symmVal ⟨a.1.val.1, haO⟩).2.1 0 = q.1.2.1 0 := by
          rw [show (⟨a.1.val.1, haO⟩ : cR.targetOpen) = ⟨cR.val q, cR.val_mem_target q⟩ from Subtype.ext hEq.symm, cR.symmVal_val]
        exact ⟨⟨by change -2 * tjL - 1 / 2 ≤ 2 * tjL + _; linarith [tjL_pos, q.1.2.2], by change 2 * tjL + _ ≤ 2 * tjL + 1 / 2; linarith⟩,
          mul_nonneg tjL_pos.le a.2.2.1, by change tjL * a.2.1 ≤ 2 * tjL + 1 / 2; nlinarith [tjL_pos, a.2.2.2]⟩
      · exact Or.inr ⟨1, a, hq, rfl⟩
    · by_cases hq : a.1.val.1 ∈ cQ.val '' {q : collarOpen N | q.1.2.1 0 < 1 / 2}
      · rcases hq with ⟨q, hql, hEq⟩; have haO : a ∈ D.O 2 := by change a.1.val.1 ∈ cQ.target; rw [← hEq]; exact cQ.val_mem_target q
        have hql' : q.1.2.1 0 < 1 / 2 := hql
        refine Or.inl ⟨(D.φ 2 ⟨a, haO⟩).1, ?_, (D.ιArm_eq_ιCore 2 ⟨a, haO⟩).symm⟩
        have hs : (cQ.symmVal ⟨a.1.val.1, haO⟩).2.1 0 = q.1.2.1 0 := by
          rw [show (⟨a.1.val.1, haO⟩ : cQ.targetOpen) = ⟨cQ.val q, cQ.val_mem_target q⟩ from Subtype.ext hEq.symm, cQ.symmVal_val]
        exact ⟨⟨by change -2 * tjL - 1 / 2 ≤ (2 * a.2.1 - 1) * tjL; nlinarith [tjL_pos, a.2.2.1],
                by change (2 * a.2.1 - 1) * tjL ≤ 2 * tjL + 1 / 2; nlinarith [tjL_pos, a.2.2.2]⟩,
          by change 0 ≤ 2 * tjL + _; linarith [tjL_pos, q.1.2.2], by change 2 * tjL + _ ≤ 2 * tjL + 1 / 2; linarith⟩
      · exact Or.inr ⟨2, a, hq, rfl⟩

/-- Continuous map `CutSpace cP cQ cR → X` extending `fP, fQ, fR` across the T-junction core. -/
def cutMap {X : Type*} (fP : P → X) (fQ : Q → X) (fR : R → X) :
    CutSpace cP cQ cR hP hQ hR → X :=
  (cutStarData cP cQ cR hP hQ hR).liftMap
    (fun ⟨n, w⟩ ↦
      if h0 : w.1.1 < -2 * tjL then fP (cP.val ⟨(n, mkHalfClamped (-2 * tjL - w.1.1)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.1.1])⟩)
      else if h1 : 2 * tjL < w.1.1 then fR (cR.val ⟨(n, mkHalfClamped (w.1.1 - 2 * tjL)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.1.2])⟩)
      else if h2 : 2 * tjL < w.1.2 then fQ (cQ.val ⟨(n, mkHalfClamped (w.1.2 - 2 * tjL)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.2.1.2])⟩)
      else fP (cP.bdy n))
    (fun | 0 => fun a ↦ fP a.1.val.1 | 1 => fun a ↦ fR a.1.val.1 | 2 => fun a ↦ fQ a.1.val.1)
    (fun
      | 0 => fun a ↦ by
        have h0 : (((cutStarData cP cQ cR hP hQ hR).φ 0) a).1.snd.1.1 < -2 * tjL := ((cutStarData cP cQ cR hP hQ hR).φ 0 a).2
        dsimp only; rw [dif_pos h0]
        exact (congrArg fP (collar_val_eq_of_snd cP a.2 _ (by change -2 * tjL - (-2 * tjL - _) = _; ring))).symm
      | 1 => fun a ↦ by
        have h1 : 2 * tjL < (((cutStarData cP cQ cR hP hQ hR).φ 1) a).1.snd.1.1 := ((cutStarData cP cQ cR hP hQ hR).φ 1 a).2
        have h0 : ¬ (((cutStarData cP cQ cR hP hQ hR).φ 1) a).1.snd.1.1 < -2 * tjL := by linarith [tjL_pos]
        dsimp only; rw [dif_neg h0, dif_pos h1]
        exact (congrArg fR (collar_val_eq_of_snd cR a.2 _ (by change (2 * tjL + _) - 2 * tjL = _; ring))).symm
      | 2 => fun a ↦ by
        have h2 : 2 * tjL < (((cutStarData cP cQ cR hP hQ hR).φ 2) a).1.snd.1.2 := ((cutStarData cP cQ cR hP hQ hR).φ 2 a).2
        have hax := tjSet_arm2_mem h2
        have h0 : ¬ (((cutStarData cP cQ cR hP hQ hR).φ 2) a).1.snd.1.1 < -2 * tjL := by linarith [tjL_pos, hax.1]
        have h1 : ¬ 2 * tjL < (((cutStarData cP cQ cR hP hQ hR).φ 2) a).1.snd.1.1 := by linarith [tjL_pos, hax.2]
        dsimp only; rw [dif_neg h0, dif_neg h1, dif_pos h2]
        exact (congrArg fQ (collar_val_eq_of_snd cQ a.2 _ (by change (2 * tjL + _) - 2 * tjL = _; ring))).symm)

lemma continuous_cutMap {X : Type*} [TopologicalSpace X]
    {fP : P → X} {fQ : Q → X} {fR : R → X} (hfP : Continuous fP) (hfQ : Continuous fQ) (hfR : Continuous fR)
    (hPQ : ∀ x, fP (cP.bdy x) = fQ (cQ.bdy x)) (hQR : ∀ x, fQ (cQ.bdy x) = fR (cR.bdy x)) :
    Continuous (cutMap cP cQ cR hP hQ hR fP fQ fR) := by
  let fC : CutCore d N → X := fun ⟨n, w⟩ ↦
    if h0 : w.1.1 < -2 * tjL then fP (cP.val ⟨(n, mkHalfClamped (-2 * tjL - w.1.1)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.1.1])⟩)
    else if h1 : 2 * tjL < w.1.1 then fR (cR.val ⟨(n, mkHalfClamped (w.1.1 - 2 * tjL)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.1.2])⟩)
    else if h2 : 2 * tjL < w.1.2 then fQ (cQ.val ⟨(n, mkHalfClamped (w.1.2 - 2 * tjL)), mkHalfClamped_mem_collar (by linarith) (by linarith [w.2.2.1.2])⟩)
    else fP (cP.bdy n)
  have hfst : Continuous (fun p : CutCore d N ↦ p.fst) := continuous_fst.comp CutCore.contMDiff_toProd.continuous
  have hX : Continuous (fun p : CutCore d N ↦ p.snd.1.1) := continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp CutCore.contMDiff_toProd.continuous))
  have hY : Continuous (fun p : CutCore d N ↦ p.snd.1.2) := continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp CutCore.contMDiff_toProd.continuous))
  have hfC : Continuous fC := by
    let g0 : CutCore d N → X := fun p ↦ fP (cP.val ⟨(p.fst, mkHalfClamped (max (-2 * tjL - p.snd.1.1) 0)),
      mkHalfClamped_mem_collar (le_max_right _ _) (max_lt (by linarith [p.snd.2.1.1]) one_pos)⟩)
    let g1 : CutCore d N → X := fun p ↦ fR (cR.val ⟨(p.fst, mkHalfClamped (max (p.snd.1.1 - 2 * tjL) 0)),
      mkHalfClamped_mem_collar (le_max_right _ _) (max_lt (by linarith [p.snd.2.1.2]) one_pos)⟩)
    let g2 : CutCore d N → X := fun p ↦ fQ (cQ.val ⟨(p.fst, mkHalfClamped (max (p.snd.1.2 - 2 * tjL) 0)),
      mkHalfClamped_mem_collar (le_max_right _ _) (max_lt (by linarith [p.snd.2.2.1.2]) one_pos)⟩)
    have hg0 : Continuous g0 := hfP.comp (cP.toDiffeomorph.continuous.subtype_val.comp
      ((hfst.prodMk (continuous_mkHalfClamped.comp ((continuous_const.sub hX).max continuous_const))).subtype_mk _))
    have hg1 : Continuous g1 := hfR.comp (cR.toDiffeomorph.continuous.subtype_val.comp
      ((hfst.prodMk (continuous_mkHalfClamped.comp ((hX.sub continuous_const).max continuous_const))).subtype_mk _))
    have hg2 : Continuous g2 := hfQ.comp (cQ.toDiffeomorph.continuous.subtype_val.comp
      ((hfst.prodMk (continuous_mkHalfClamped.comp ((hY.sub continuous_const).max continuous_const))).subtype_mk _))
    have h01 : Continuous (fun p : CutCore d N ↦ if p.snd.1.1 ≤ 0 then g0 p else g1 p) :=
      Continuous.if_le hg0 hg1 hX continuous_const fun p hp ↦ by
        dsimp only [g0, g1]
        exact (congrArg fP (collar_val_eq_bdy cP _ rfl (by rw [hp, max_eq_right (by linarith [tjL_pos])]))).trans
          ((hPQ p.fst).trans ((hQR p.fst).trans (congrArg fR (collar_val_eq_bdy cR _ rfl (by rw [hp, max_eq_right (by linarith [tjL_pos])]))).symm))
    have hall : Continuous (fun p : CutCore d N ↦ if p.snd.1.2 ≤ 2 * tjL then (if p.snd.1.1 ≤ 0 then g0 p else g1 p) else g2 p) :=
      Continuous.if_le h01 hg2 hY continuous_const fun p hp ↦ by
        have hax : p.snd.1.1 ∈ Icc (-tjL) tjL := by
          have hz : expNegInvGlue (2 * tjL - p.snd.1.2) = 0 := by rw [hp, sub_self]; exact expNegInvGlue.zero
          constructor
          · by_contra hlt; push Not at hlt; have h := p.snd.2.2.2.2 (by linarith [tjL_pos]); rw [hz, add_zero] at h; unfold tjC0 at h
            linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL + p.snd.1.1 < tjL by linarith)]
          · by_contra hgt; push Not at hgt; have h := p.snd.2.2.2.1 (by linarith [tjL_pos]); rw [hz, add_zero] at h; unfold tjC0 at h
            linarith [expNegInvGlue_lt_of_lt tjL_pos (show 2 * tjL - p.snd.1.1 < tjL by linarith)]
        dsimp only [g0, g1, g2]
        have hq0 : g2 p = fQ (cQ.bdy p.fst) := congrArg fQ (collar_val_eq_bdy cQ _ rfl (by rw [hp, sub_self, max_self]))
        split_ifs
        · exact (congrArg fP (collar_val_eq_bdy cP _ rfl (max_eq_right (by linarith [tjL_pos, hax.1])))).trans ((hPQ p.fst).trans hq0.symm)
        · exact (congrArg fR (collar_val_eq_bdy cR _ rfl (max_eq_right (by linarith [tjL_pos, hax.2])))).trans ((hQR p.fst).symm.trans hq0.symm)
    refine hall.congr fun ⟨n, w⟩ ↦ ?_; dsimp only [fC, g0, g1, g2]
    split_ifs with hle2 hle0 hlt0 hgt1 hgt2 hgt1' hgt2'
    · congr 2; exact Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (max_eq_left (by linarith))))
    · linarith [tjL_pos]
    · linarith
    · exact congrArg fP (collar_val_eq_bdy cP _ rfl (max_eq_right (by linarith)))
    · linarith [tjL_pos]
    · congr 2; exact Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (max_eq_left (by linarith))))
    · linarith
    · exact (congrArg fR (collar_val_eq_bdy cR _ rfl (max_eq_right (by linarith)))).trans ((hQR n).symm.trans (hPQ n).symm)
    · linarith [tjSet_arm0_le (by assumption : w.1.1 < -2 * tjL), tjL_pos]
    · linarith [tjSet_arm1_le (by assumption : 2 * tjL < w.1.1), tjL_pos]
    · congr 2; exact Subtype.ext (Prod.ext rfl (congrArg mkHalfClamped (max_eq_left (by linarith))))
    · linarith
  exact (cutStarData cP cQ cR hP hQ hR).continuous_liftMap _ _ hfC
    (fun | 0 => hfP.comp (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))
         | 1 => hfR.comp (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))
         | 2 => hfQ.comp (continuous_subtype_val.comp (EmptyBdyClosed.toHomeomorph.continuous.comp continuous_fst))) _

end CutSpaceTriad
end CutSpace
end RelBordismAux
end SymmetryPhysics.Topology.GeometricBordism
