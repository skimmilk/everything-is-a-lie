/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomBordism

/-!
# The Generalized Pontryagin–Thom Homomorphism `Ωₙ^θ(X) →+ π_{n+k}(X_+ ∧ Mθ)`

Constructs the generalized Pontryagin–Thom group homomorphism for any `[SOEquivariantStructure θ]`
and any topological space `X` (`2 ≤ n + k`, `n + k + 2 ≤ N`):

1. `thetaPontryaginThomClass` and `thetaPontryaginThomClass_bordism_invariant`.
2. `thetaPontryaginThomClass_sum`: additivity via `ThetaBordism.slideSecond` and
   disjoint-halfspace additivity.
3. `thetaPontryaginThomHom : ThetaBordismGroup n k N h2 hN2 θ X →+ PointedHomotopyGroup (n + k) (HalfSmash X (Mθ θ) (mthetaBase θ)) _`.
4. Naturality in `X` (`thetaPontryaginThomHom_natural_map`), naturality in `θ`
   (`thetaPontryaginThomHom_natural_structure`), and compatibility with `ptHomotopyClass`
   (`halfSmashToMO_comp_thetaPontryaginThomHom`).
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Generalized Pontryagin–Thom Class and Additivity -/

section MainHomomorphism

/-- Canonical generalized Pontryagin–Thom homotopy class of `s : ThetaSingularManifold` in
`π_{n+k}(HalfSmash X (Mθ θ))`. -/
def thetaPontryaginThomClass {n k N : ℕ} {hN : n + k ≤ N} {θ : TangentialStructure k N}
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N hN θ X) :
    PointedHomotopyGroup (n + k) (HalfSmash X (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  thetaPtHomotopyClass s
    (compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj).some

/-- `thetaPontryaginThomClass` agrees with `thetaPtHomotopyClass` for any tubular neighborhood `T`. -/
theorem thetaPontryaginThomClass_eq_thetaPtHomotopyClass {n k N : ℕ} {hN : n + k ≤ N}
    (hN1 : n + k + 1 ≤ N) {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    thetaPontryaginThomClass s = thetaPtHomotopyClass s T :=
  thetaPtHomotopyClass_eq_of_thetaBordism (ThetaBordism.refl hN1 s) _ T

/-- **Bordism invariance:** `θ`-bordant manifolds have equal generalized Pontryagin–Thom classes. -/
theorem thetaPontryaginThomClass_bordism_invariant {n k N : ℕ} {hN : n + k ≤ N}
    {hN1 : n + k + 1 ≤ N} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (hB : Nonempty (ThetaBordism hN1 s t)) :
    thetaPontryaginThomClass s = thetaPontryaginThomClass t :=
  let ⟨B⟩ := hB; thetaPtHomotopyClass_eq_of_thetaBordism B _ _

private lemma mfderiv_sumElim_inl_inr_theta {n d : ℕ} {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
    {f₁ : M₁ → EuclideanSpace ℝ (Fin d)} (hf₁ : ContMDiff (𝓡 n) (𝓡 d) ∞ f₁)
    {f₂ : M₂ → EuclideanSpace ℝ (Fin d)} (hf₂ : ContMDiff (𝓡 n) (𝓡 d) ∞ f₂) :
    (∀ x : M₁, mfderiv (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inl x) = mfderiv (𝓡 n) (𝓡 d) f₁ x) ∧
      (∀ y : M₂, mfderiv (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inr y) = mfderiv (𝓡 n) (𝓡 d) f₂ y) := by
  have hcd : ContMDiff (𝓡 n) (𝓡 d) ∞ (Sum.elim f₁ f₂) := hf₁.sumElim hf₂
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have hc : chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inl x : M₁ ⊕ M₂) =
        (chartAt (EuclideanSpace ℝ (Fin n)) x).lift_openEmbedding Topology.IsOpenEmbedding.inl := by
      change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin n)) (M := M₁) (M' := M₂)).chartAt (Sum.inl x) = _
      unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin n)))]; rfl
    have hsymm : ∀ v, (chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inl x : M₁ ⊕ M₂)).symm v =
        Sum.inl ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm v) := fun v => by rw [hc]; rfl
    have hfun : writtenInExtChartAt (𝓡 n) (𝓡 d) (Sum.inl x) (Sum.elim f₁ f₂) =
        writtenInExtChartAt (𝓡 n) (𝓡 d) x f₁ :=
      funext fun v => by simp [writtenInExtChartAt, extChartAt, hsymm]
    have hpt : extChartAt (𝓡 n) (Sum.inl x : M₁ ⊕ M₂) (Sum.inl x) = extChartAt (𝓡 n) x x := by
      simp [extChartAt, hc]; exact Sum.inl_injective.extend_apply _ _ x
    exact HasMFDerivAt.mfderiv (⟨(hcd (Sum.inl x)).continuousAt, by
      rw [hfun, hpt]; exact ((hf₁ x).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩ :
      HasMFDerivAt (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inl x)
        (mfderiv (𝓡 n) (𝓡 d) f₁ x :
          TangentSpace (𝓡 n) (Sum.inl x : M₁ ⊕ M₂) →L[ℝ] TangentSpace (𝓡 d) (Sum.elim f₁ f₂ (Sum.inl x))))
  · have hc : chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inr y : M₁ ⊕ M₂) =
        (chartAt (EuclideanSpace ℝ (Fin n)) y).lift_openEmbedding Topology.IsOpenEmbedding.inr := by
      change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin n)) (M := M₁) (M' := M₂)).chartAt (Sum.inr y) = _
      unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin n)))]; rfl
    have hsymm : ∀ v, (chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inr y : M₁ ⊕ M₂)).symm v =
        Sum.inr ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm v) := fun v => by rw [hc]; rfl
    have hfun : writtenInExtChartAt (𝓡 n) (𝓡 d) (Sum.inr y) (Sum.elim f₁ f₂) =
        writtenInExtChartAt (𝓡 n) (𝓡 d) y f₂ :=
      funext fun v => by simp [writtenInExtChartAt, extChartAt, hsymm]
    have hpt : extChartAt (𝓡 n) (Sum.inr y : M₁ ⊕ M₂) (Sum.inr y) = extChartAt (𝓡 n) y y := by
      simp [extChartAt, hc]; exact Sum.inr_injective.extend_apply _ _ y
    exact HasMFDerivAt.mfderiv (⟨(hcd (Sum.inr y)).continuousAt, by
      rw [hfun, hpt]; exact ((hf₂ y).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩ :
      HasMFDerivAt (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inr y)
        (mfderiv (𝓡 n) (𝓡 d) f₂ y :
          TangentSpace (𝓡 n) (Sum.inr y : M₁ ⊕ M₂) →L[ℝ] TangentSpace (𝓡 d) (Sum.elim f₁ f₂ (Sum.inr y))))

private lemma thetaCollapseMapAt_branch_eq {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s s' : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (T' : TubularNeighborhood (Nat.le_add_right n k) s'.e_smooth s'.e_imm)
    {ε : ℝ} (hε0 : 0 < ε) (hεT : ε ≤ T.radius) (hεT' : ε ≤ T'.radius)
    (ι : s.M → s'.M) (shift : EuclideanSpace ℝ (Fin (n + k)))
    (he_ι : ∀ x, s'.e (ι x) = s.e x + shift)
    (hf_ι : ∀ x, s'.f (ι x) = s.f x)
    (hlift_ι : ∀ x, s'.lift.lift (ι x) = s.lift.lift x)
    (hN_ι : ∀ x, normalSubspace n s'.e (ι x) = normalSubspace n s.e x)
    {y : EuclideanSpace ℝ (Fin (n + k))}
    (hcap : ∀ (hy' : y ∈ T'.nbhd), ‖T'.fiberVec ⟨y, hy'⟩‖ < ε → ∃ x : s.M, T'.retract ⟨y, hy'⟩ = ι x) :
    thetaCollapseMapAt s' T' ε hε0 hεT' y = thetaCollapseMapAt s T ε hε0 hεT (y - shift) := by
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) s.e_smooth s.e_imm
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) s'.e_smooth s'.e_imm
  by_cases hIn : ∃ hy' : y ∈ T'.nbhd, ‖T'.fiberVec ⟨y, hy'⟩‖ < ε
  · rcases hIn with ⟨hy', hfv⟩
    obtain ⟨x, hx⟩ := hcap hy' hfv
    let w := T'.fiberVec ⟨y, hy'⟩
    have hws : w ∈ normalSubspace n s.e x := by rw [← hN_ι x, ← hx]; exact T'.fiberVec_mem_normal ⟨y, hy'⟩
    let pd : NormalOpenDiskBundle n s.e T.radius := ⟨⟨(x, w), hws⟩, hfv.trans_le hεT⟩
    have hy_eq : normalExp n s.e pd.1 = y - shift := by
      have h1 : s.e x + shift + w = y := by have := (T'.val_eq_emb_add_fiberVec ⟨y, hy'⟩).symm; rw [hx, he_ι x] at this; exact this
      change s.e x + w = y - shift; rw [← h1]; abel
    have hyS : y - shift ∈ T.nbhd := by rw [← hy_eq, ← T.diffeo_val pd]; exact (T.diffeo pd).2
    have hsub : (⟨y - shift, hyS⟩ : T.nbhd) = T.diffeo pd := Subtype.ext (by rw [T.diffeo_val pd, hy_eq])
    have hretS : T.retract ⟨y - shift, hyS⟩ = x := by rw [hsub]; simp [TubularNeighborhood.retract, normalBundleProj, pd]
    have hfvS : T.fiberVec ⟨y - shift, hyS⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
    rw [show thetaCollapseMapAt s' T' ε hε0 hεT' y = _ from thetaCollapseFunAt_of_mem s' T' hε0 hy' hfv,
      show thetaCollapseMapAt s T ε hε0 hεT (y - shift) = _ from thetaCollapseFunAt_of_mem s T hε0 hyS (hfvS ▸ hfv)]
    have hfx : s'.f (T'.retract ⟨y, hy'⟩) = s.f (T.retract ⟨y - shift, hyS⟩) := by rw [hx, hretS, hf_ι x]
    have hlift : s'.lift.lift (T'.retract ⟨y, hy'⟩) = s.lift.lift (T.retract ⟨y - shift, hyS⟩) := by
      rw [hx, hretS, hlift_ι x]
    rw [hfx]; congr 1; apply congrArg thomMk; apply Subtype.ext
    exact thetaTotalSpace_ext hlift (congrArg (ε⁻¹ • padVec hN ·) hfvS.symm)
  · have hnotS : ¬ ∃ hyS : y - shift ∈ T.nbhd, ‖T.fiberVec ⟨y - shift, hyS⟩‖ < ε := by
      rintro ⟨hyS, hfvS⟩
      let x := T.retract ⟨y - shift, hyS⟩; let w := T.fiberVec ⟨y - shift, hyS⟩
      have hws : w ∈ normalSubspace n s'.e (ι x) := by rw [hN_ι x]; exact T.fiberVec_mem_normal ⟨y - shift, hyS⟩
      let pd : NormalOpenDiskBundle n s'.e T'.radius := ⟨⟨(ι x, w), hws⟩, hfvS.trans_le hεT'⟩
      have hy_eq : normalExp n s'.e pd.1 = y := by
        have h1 : s.e x + w = y - shift := (T.val_eq_emb_add_fiberVec ⟨y - shift, hyS⟩).symm
        change s'.e (ι x) + w = y; rw [he_ι x, show s.e x + shift + w = (s.e x + w) + shift by abel, h1, sub_add_cancel]
      have hy' : y ∈ T'.nbhd := by rw [← hy_eq, ← T'.diffeo_val pd]; exact (T'.diffeo pd).2
      have hsub : (⟨y, hy'⟩ : T'.nbhd) = T'.diffeo pd := Subtype.ext (by rw [T'.diffeo_val pd, hy_eq])
      have hfv' : T'.fiberVec ⟨y, hy'⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
      exact hIn ⟨hy', hfv' ▸ hfvS⟩
    have hL : thetaCollapseMapAt s' T' ε hε0 hεT' y = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
      by_cases hy' : y ∈ T'.nbhd
      · exact thetaCollapseFunAt_of_ge s' T' hε0 hy' (not_lt.mp fun h => hIn ⟨hy', h⟩)
      · exact thetaCollapseFunAt_of_not_mem s' T' hε0 hy'
    have hR : thetaCollapseMapAt s T ε hε0 hεT (y - shift) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
      by_cases hyS : y - shift ∈ T.nbhd
      · exact thetaCollapseFunAt_of_ge s T hε0 hyS (not_lt.mp fun h => hnotS ⟨hyS, h⟩)
      · exact thetaCollapseFunAt_of_not_mem s T hε0 hyS
    exact hL.trans hR.symm

/-- **Additivity:** `thetaPontryaginThomClass (s.sum _ t) = thetaPontryaginThomClass s + thetaPontryaginThomClass t`. -/
theorem thetaPontryaginThomClass_sum {n k N : ℕ} (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s t : ThetaSingularManifold n k N (by omega) θ X) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    thetaPontryaginThomClass (s.sum (by omega) t) =
      thetaPontryaginThomClass s + thetaPontryaginThomClass t := by
  have : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  have hpos : 0 < n + k := by omega
  let i₀ : Fin (n + k) := ⟨0, hpos⟩; let e₀ : EuclideanSpace ℝ (Fin (n + k)) := EuclideanSpace.single i₀ 1
  obtain ⟨T_s⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj
  obtain ⟨T_t⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) t.e_smooth t.e_imm t.e_inj
  obtain ⟨Ms, hMs⟩ := (isCompact_univ.image s.e_smooth.continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + k)))
  obtain ⟨Mt, hMt⟩ := (isCompact_univ.image t.e_smooth.continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + k)))
  let a : ℝ := max (max Ms Mt) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hs_bd : ∀ x, |(s.e x) i₀| < a := fun x =>
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (s.e x) i₀ : |(s.e x) i₀| ≤ ‖s.e x‖).trans_lt <|
      (by simpa [Metric.mem_ball, dist_zero_right] using hMs ⟨x, mem_univ _, rfl⟩ : ‖s.e x‖ < Ms).trans_le
        ((le_max_left Ms Mt).trans (le_max_left _ _))
  have ht_bd : ∀ y, |(t.e y) i₀| < a := fun y =>
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (t.e y) i₀ : |(t.e y) i₀| ≤ ‖t.e y‖).trans_lt <|
      (by simpa [Metric.mem_ball, dist_zero_right] using hMt ⟨y, mem_univ _, rfl⟩ : ‖t.e y‖ < Mt).trans_le
        ((le_max_right Ms Mt).trans (le_max_left _ _))
  let D : ℝ := 4 * a + 4
  have hdisjD : ∀ x y, s.e x ≠ (t.shift (D • e₀)).e y := fun x y h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i₀) h
    simp only [ThetaSingularManifold.shift, PiLp.add_apply, PiLp.smul_apply, e₀, PiLp.single_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h0
    linarith [(abs_lt.mp (hs_bd x)).2, (abs_lt.mp (ht_bd y)).1, ha_pos]
  let st' := s.disjointSum (t.shift (D • e₀)) hdisjD
  have hB_slide : Nonempty (ThetaBordism (by omega) (s.sum hpos t) st') :=
    ThetaBordism.slideSecond h2 (by omega) s t (ThetaSingularManifold.sepShift hpos s t) D
      (fun x y h => by linarith [ThetaSingularManifold.sepShift_lt hpos s t x y])
      (fun x y h => by linarith [(abs_lt.mp (hs_bd x)).2, (abs_lt.mp (ht_bd y)).1, ha_pos])
  rw [thetaPontryaginThomClass_bordism_invariant hB_slide]
  obtain ⟨T_st⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) st'.e_smooth st'.e_imm st'.e_inj
  let ε : ℝ := min (min T_s.radius T_t.radius) (min T_st.radius 1)
  have hε0 : 0 < ε := lt_min (lt_min T_s.radius_pos T_t.radius_pos) (lt_min T_st.radius_pos zero_lt_one)
  have hεs : ε ≤ T_s.radius := (min_le_left _ _).trans (min_le_left _ _)
  have hεt : ε ≤ T_t.radius := (min_le_left _ _).trans (min_le_right _ _)
  have hεst : ε ≤ T_st.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) st' T_st,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T_s,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) t T_t,
      ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass st' T_st ε hε0 hεst,
      ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass s T_s ε hε0 hεs,
      ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass t T_t ε hε0 hεt]
  let sh : ℝ := 2 * a + 2
  let c_sh : EuclideanSpace ℝ (Fin (n + k)) := sh • e₀
  let fL : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => thetaCollapseMapAt s T_s ε hε0 hεs (y - (-c_sh)),
      (thetaCollapseMapAt s T_s ε hε0 hεs).continuous.comp (continuous_id.sub continuous_const)⟩
  let fR : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => thetaCollapseMapAt t T_t ε hε0 hεt (y - c_sh),
      (thetaCollapseMapAt t T_t ε hε0 hεt).continuous.comp (continuous_id.sub continuous_const)⟩
  let hMap : C(EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ)) :=
    ⟨fun y => thetaCollapseMapAt st' T_st ε hε0 hεst (y - (-c_sh)),
      (thetaCollapseMapAt st' T_st ε hε0 hεst).continuous.comp (continuous_id.sub continuous_const)⟩
  have hfL_supp : ∀ y ∉ Metric.ball 0 (ptSupportRadius T_s + ‖c_sh‖),
      thetaCollapseMapAt s T_s ε hε0 hεs (y - (-c_sh)) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
    fun y hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T_s ε hε0 hεs fun hb => by
      have hb' : ‖y + c_sh‖ < ptSupportRadius T_s := by simpa [Metric.mem_ball, dist_zero_right, sub_neg_eq_add] using hb
      have htri : ‖y‖ ≤ ‖y + c_sh‖ + ‖c_sh‖ := by simpa using norm_sub_le (y + c_sh) c_sh
      exact hy (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
  have hfR_supp : ∀ y ∉ Metric.ball 0 (ptSupportRadius T_t + ‖c_sh‖),
      thetaCollapseMapAt t T_t ε hε0 hεt (y - c_sh) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
    fun y hy => thetaCollapseMapAt_eq_basepoint_outside_ball t T_t ε hε0 hεt fun hb => by
      have hb' : ‖y - c_sh‖ < ptSupportRadius T_t := by simpa [Metric.mem_ball, dist_zero_right] using hb
      have htri : ‖y‖ ≤ ‖y - c_sh‖ + ‖c_sh‖ := by simpa using norm_add_le (y - c_sh) c_sh
      exact hy (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
  have hh_supp : ∀ y ∉ Metric.ball 0 (ptSupportRadius T_st + ‖c_sh‖),
      thetaCollapseMapAt st' T_st ε hε0 hεst (y - (-c_sh)) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
    fun y hy => thetaCollapseMapAt_eq_basepoint_outside_ball st' T_st ε hε0 hεst fun hb => by
      have hb' : ‖y + c_sh‖ < ptSupportRadius T_st := by simpa [Metric.mem_ball, dist_zero_right, sub_neg_eq_add] using hb
      have htri : ‖y‖ ≤ ‖y + c_sh‖ + ‖c_sh‖ := by simpa using norm_sub_le (y + c_sh) c_sh
      exact hy (by simp only [Metric.mem_ball, dist_zero_right]; linarith)
  have hmf := mfderiv_sumElim_inl_inr_theta s.e_smooth (t.shift (D • e₀)).e_smooth
  have hN_L : ∀ x, normalSubspace n st'.e (Sum.inl x) = normalSubspace n s.e x := fun x => by
    unfold normalSubspace tangentSubspace; congr 1; ext w
    constructor
    · rintro ⟨v, hv⟩; refine ⟨v, (DFunLike.congr_fun (hmf.1 x) v).symm.trans hv⟩
    · rintro ⟨v, hv⟩; refine ⟨v, (DFunLike.congr_fun (hmf.1 x) v).trans hv⟩
  have hN_R : ∀ y, normalSubspace n st'.e (Sum.inr y) = normalSubspace n t.e y := fun y => by
    have h1 : normalSubspace n st'.e (Sum.inr y) = normalSubspace n (t.shift (D • e₀)).e y := by
      unfold normalSubspace tangentSubspace; congr 1; ext w
      constructor
      · rintro ⟨v, hv⟩; refine ⟨v, (DFunLike.congr_fun (hmf.2 y) v).symm.trans hv⟩
      · rintro ⟨v, hv⟩; refine ⟨v, (DFunLike.congr_fun (hmf.2 y) v).trans hv⟩
    exact h1.trans (normalSubspace_add_const t.e_smooth (D • e₀) y)
  have htr_st : thetaPtHomotopyClassAt st' T_st ε hε0 hεst =
      homotopyGroupClassOfBallSupport hMap _ (ptSupportRadius T_st + ‖c_sh‖) hh_supp :=
    (homotopyGroupClassOfBallSupport_translate
      (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball st' T_st ε hε0 hεst hy) (-c_sh) hh_supp).symm
  have htr_s : thetaPtHomotopyClassAt s T_s ε hε0 hεs =
      homotopyGroupClassOfBallSupport fL _ (ptSupportRadius T_s + ‖c_sh‖) hfL_supp :=
    (homotopyGroupClassOfBallSupport_translate
      (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T_s ε hε0 hεs hy) (-c_sh) hfL_supp).symm
  have htr_t : thetaPtHomotopyClassAt t T_t ε hε0 hεt =
      homotopyGroupClassOfBallSupport fR _ (ptSupportRadius T_t + ‖c_sh‖) hfR_supp :=
    (homotopyGroupClassOfBallSupport_translate
      (fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball t T_t ε hε0 hεt hy) c_sh hfR_supp).symm
  rw [htr_st, htr_s, htr_t]
  refine homotopyGroupClassOfBallSupport_disjoint_add h2 hfL_supp hfR_supp hh_supp
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · change thetaCollapseMapAt s T_s ε hε0 hεs (y - (-c_sh)) = _
    rw [sub_neg_eq_add]
    by_cases hyT : y + c_sh ∈ T_s.nbhd
    · apply thetaCollapseFunAt_of_ge s T_s hε0 hyT; by_contra hlt; push Not at hlt
      have hy0 : 0 ≤ y i₀ := hy
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i₀) (T_s.val_eq_emb_add_fiberVec ⟨y + c_sh, hyT⟩)
      have hfv : |(T_s.fiberVec ⟨y + c_sh, hyT⟩) i₀| < ε :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T_s.fiberVec ⟨y + c_sh, hyT⟩) i₀) hlt
      simp only [PiLp.add_apply, c_sh, PiLp.smul_apply, e₀, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hval hfv
      dsimp only [sh] at hval hfv; linarith [(abs_lt.mp (hs_bd (T_s.retract ⟨y + c_sh, hyT⟩))).2, (abs_lt.mp hfv).2]
    · exact thetaCollapseFunAt_of_not_mem s T_s hε0 hyT
  · change thetaCollapseMapAt t T_t ε hε0 hεt (y - c_sh) = _
    by_cases hyT : y - c_sh ∈ T_t.nbhd
    · apply thetaCollapseFunAt_of_ge t T_t hε0 hyT; by_contra hlt; push Not at hlt
      have hy0 : y i₀ ≤ 0 := hy
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i₀) (T_t.val_eq_emb_add_fiberVec ⟨y - c_sh, hyT⟩)
      have hfv : |(T_t.fiberVec ⟨y - c_sh, hyT⟩) i₀| < ε :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T_t.fiberVec ⟨y - c_sh, hyT⟩) i₀) hlt
      simp only [PiLp.sub_apply, PiLp.add_apply, c_sh, PiLp.smul_apply, e₀, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at hval hfv
      dsimp only [sh] at hval hfv; linarith [(abs_lt.mp (ht_bd (T_t.retract ⟨y - c_sh, hyT⟩))).1, (abs_lt.mp hfv).1]
    · exact thetaCollapseFunAt_of_not_mem t T_t hε0 hyT
  · change thetaCollapseMapAt st' T_st ε hε0 hεst (y - (-c_sh)) = thetaCollapseMapAt s T_s ε hε0 hεs (y - (-c_sh))
    rw [sub_neg_eq_add]
    simpa only [sub_zero] using thetaCollapseMapAt_branch_eq s st' T_s T_st hε0 hεs hεst Sum.inl 0
      (fun x => by simp [st', ThetaSingularManifold.disjointSum]) (fun _ => rfl) (fun _ => rfl) hN_L
      (y := y + c_sh) fun hy' hfv => by
        cases hret : T_st.retract ⟨y + c_sh, hy'⟩ with
        | inl x => exact ⟨x, rfl⟩
        | inr z =>
          exfalso
          have hy0 : y i₀ ≤ 0 := hy
          have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i₀) (T_st.val_eq_emb_add_fiberVec ⟨y + c_sh, hy'⟩)
          rw [hret] at hval
          have hfv0 : |(T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀| < ε :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀) hfv
          have hval' : y i₀ + sh = (t.e z) i₀ + D + (T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀ := by
            have hs : st'.e (Sum.inr z) = t.e z + D • e₀ := rfl
            rw [hs] at hval
            simpa [c_sh, e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using hval
          dsimp only [D, sh] at hval'; linarith [(abs_lt.mp (ht_bd z)).1, (abs_lt.mp hfv0).1]
  · change thetaCollapseMapAt st' T_st ε hε0 hεst (y - (-c_sh)) = thetaCollapseMapAt t T_t ε hε0 hεt (y - c_sh)
    rw [sub_neg_eq_add]
    have hsub : y + c_sh - D • e₀ = y - c_sh := by
      rw [show D • e₀ = c_sh + c_sh by rw [← add_smul]; congr 1; dsimp [D, sh]; ring]; abel
    rw [← hsub]
    exact thetaCollapseMapAt_branch_eq t st' T_t T_st hε0 hεt hεst Sum.inr (D • e₀)
      (fun z => rfl) (fun _ => rfl) (fun _ => rfl) hN_R
      (y := y + c_sh) fun hy' hfv => by
        cases hret : T_st.retract ⟨y + c_sh, hy'⟩ with
        | inr z => exact ⟨z, rfl⟩
        | inl x =>
          exfalso
          have hy0 : 0 ≤ y i₀ := hy
          have hval := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k)) => v i₀) (T_st.val_eq_emb_add_fiberVec ⟨y + c_sh, hy'⟩)
          rw [hret] at hval
          have hfv0 : |(T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀| < ε :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀) hfv
          have hval' : y i₀ + sh = (s.e x) i₀ + (T_st.fiberVec ⟨y + c_sh, hy'⟩) i₀ := by
            simpa [st', ThetaSingularManifold.disjointSum,
              c_sh, e₀, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using hval
          dsimp only [sh] at hval'; linarith [(abs_lt.mp (hs_bd x)).2, (abs_lt.mp hfv0).2]

/-! ### 2. Group Homomorphism, Naturality, and Compatibility with `MO(k, N)` -/

/-- **The Generalized Pontryagin–Thom Homomorphism**
`Ωₙ^θ(X) →+ π_{n+k}(HalfSmash X (Mθ θ))` for any `[SOEquivariantStructure θ]` and any topological
space `X` (`2 ≤ n + k`, `n + k + 2 ≤ N`). -/
def thetaPontryaginThomHom (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ]
    (X : Type*) [TopologicalSpace X] :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    ThetaBordismGroup n k N h2 hN2 θ X →+
      PointedHomotopyGroup (n + k) (HalfSmash X (Mθ θ) (mthetaBase θ))
        (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  { toFun := Quotient.lift thetaPontryaginThomClass fun _ _ hB =>
      thetaPontryaginThomClass_bordism_invariant hB
    map_zero' := by
      have : IsEmpty (ThetaSingularManifold.empty n k N (by omega) θ X).M :=
        inferInstanceAs (IsEmpty PEmpty)
      exact thetaPtHomotopyClass_of_isEmpty _ (by omega) _
    map_add' := fun a b => Quotient.inductionOn₂ a b fun s t => thetaPontryaginThomClass_sum h2 hN2 s t }

@[simp] lemma thetaPontryaginThomHom_mk {n k N : ℕ} {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N (by omega) θ X) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    thetaPontryaginThomHom n k N h2 hN2 θ X (ThetaBordismGroup.mk s) =
      thetaPontryaginThomClass s := rfl

lemma inducedAddHom_homotopyGroupClassOfBallSupport {m : ℕ} [Nonempty (Fin m)]
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(EuclideanSpace ℝ (Fin m), Y)) (R : ℝ)
    (hf : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R, f x = y₀) :
    inducedAddHom m g hg (homotopyGroupClassOfBallSupport f y₀ R hf) =
      homotopyGroupClassOfBallSupport (g.comp f) z₀ R (fun x hx => by
        change g (f x) = z₀; rw [hf x hx, hg]) := by
  change Additive.ofMul (inducedMap m g hg (spherePointedHomotopyClassEquivPi m y₀
    (PointedHomotopyClass.mk (extendOfBallSupport f y₀ R hf)))) = _
  rw [← spherePointedHomotopyClassEquivPi_postcomp m ⟨g, hg⟩]
  congr 2; apply congrArg PointedHomotopyClass.mk; ext z
  rcases (show z = smoothSphereBasepoint m ∨ ∃ y : EuclideanSpace ℝ (Fin m),
      z = onePointEuclideanHomeoSphere m y by
    cases hz : (onePointEuclideanHomeoSphere m).symm z using OnePoint.rec with
    | infty => exact Or.inl (by simpa using congrArg (onePointEuclideanHomeoSphere m) hz)
    | coe y => exact Or.inr ⟨y, by simpa using congrArg (onePointEuclideanHomeoSphere m) hz⟩) with
    rfl | ⟨y, rfl⟩
  · change g (extendOfBallSupport f y₀ R hf (smoothSphereBasepoint m)) =
      extendOfBallSupport (g.comp f) z₀ R _ (smoothSphereBasepoint m)
    simp [extendOfBallSupport, hg]
  · change g (extendOfBallSupport f y₀ R hf (onePointEuclideanHomeoSphere m y)) =
      extendOfBallSupport (g.comp f) z₀ R _ (onePointEuclideanHomeoSphere m y)
    simp [extendOfBallSupport]

/-- **Naturality in the target space `X`:** for any continuous `φ : C(X, Y)`,
`(φ_+ ∧ id)_* ∘ Φ_X = Φ_Y ∘ Ωₙ^θ(φ)`. -/
theorem thetaPontryaginThomHom_natural_map {n k N : ℕ} {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (φ : C(X, Y)) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    (inducedAddHom (n + k)
        (halfSmashMap (y₁ := mthetaBase θ) (y₂ := mthetaBase θ) φ (ContinuousMap.id (Mθ θ)) rfl)
        (halfSmashMap_basepoint (y₁ := mthetaBase θ) (y₂ := mthetaBase θ) φ _ rfl)).comp
        (thetaPontryaginThomHom n k N h2 hN2 θ X) =
      (thetaPontryaginThomHom n k N h2 hN2 θ Y).comp
        (ThetaBordismGroup.map (h2 := h2) (hN2 := hN2) (θ := θ) φ) := by
  have : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  ext a; refine Quotient.inductionOn a fun s => ?_
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj
  change inducedAddHom (n + k) _ _ (thetaPontryaginThomClass s) = thetaPontryaginThomClass (s.map φ)
  rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) (s.map φ) T]
  unfold thetaPtHomotopyClass thetaPtHomotopyClassAt
  rw [inducedAddHom_homotopyGroupClassOfBallSupport]
  let hMap := halfSmashMap (y₁ := mthetaBase θ) (y₂ := mthetaBase θ) φ (ContinuousMap.id (Mθ θ)) rfl
  have hfun : hMap.comp (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl) =
      thetaCollapseMapAt (s.map φ) T T.radius T.radius_pos le_rfl := by
    ext y; change hMap (thetaCollapseFunAt s T T.radius T.radius_pos y) =
      thetaCollapseFunAt (s.map φ) T T.radius T.radius_pos y
    by_cases hy : y ∈ T.nbhd
    · by_cases hlt : ‖T.fiberVec ⟨y, hy⟩‖ < T.radius
      · rw [thetaCollapseFunAt_of_mem s T T.radius_pos hy hlt,
          thetaCollapseFunAt_of_mem (s.map φ) T T.radius_pos hy hlt]
        exact halfSmashMap_mk _ _ _ _ _
      · rw [thetaCollapseFunAt_of_ge s T T.radius_pos hy (not_lt.mp hlt),
          thetaCollapseFunAt_of_ge (s.map φ) T T.radius_pos hy (not_lt.mp hlt)]
        exact halfSmashMap_basepoint _ _ _
    · rw [thetaCollapseFunAt_of_not_mem s T T.radius_pos hy,
        thetaCollapseFunAt_of_not_mem (s.map φ) T T.radius_pos hy]
      exact halfSmashMap_basepoint _ _ _
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _
    (ContinuousMap.comp (hMap.comp (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl)) ContinuousMap.snd)
    (fun _ => rfl) (fun y => congrArg (fun f : C(_, _) => f y) hfun)
    (fun _ y hy => by
      change hMap (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl y) = _
      rw [thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy]
      exact halfSmashMap_basepoint _ _ _)

/-- **Naturality in the tangential structure `θ`:** for any `g : TangentialHom θ₁ θ₂`,
`(id_+ ∧ Mg)_* ∘ Φ_{θ₁} = Φ_{θ₂} ∘ changeStructure g`. -/
theorem thetaPontryaginThomHom_natural_structure {n k N : ℕ} {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
    {θ₁ θ₂ : TangentialStructure k N} [SOEquivariantStructure θ₁] [SOEquivariantStructure θ₂]
    (g : TangentialHom θ₁ θ₂) (X : Type*) [TopologicalSpace X] :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    (inducedAddHom (n + k)
        (halfSmashMap (y₁ := mthetaBase θ₁) (y₂ := mthetaBase θ₂) (ContinuousMap.id X) g.thomMap g.thomMap_basepoint)
        (halfSmashMap_basepoint (y₁ := mthetaBase θ₁) (y₂ := mthetaBase θ₂) _ _ _)).comp
        (thetaPontryaginThomHom n k N h2 hN2 θ₁ X) =
      (thetaPontryaginThomHom n k N h2 hN2 θ₂ X).comp
        (ThetaBordismGroup.changeStructure (h2 := h2) (hN2 := hN2) g) := by
  have : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  ext a; refine Quotient.inductionOn a fun s => ?_
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj
  change inducedAddHom (n + k) _ _ (thetaPontryaginThomClass s) =
    thetaPontryaginThomClass (s.changeStructure g)
  rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T,
      thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) (s.changeStructure g) T]
  unfold thetaPtHomotopyClass thetaPtHomotopyClassAt
  rw [inducedAddHom_homotopyGroupClassOfBallSupport]
  let hMap := halfSmashMap (y₁ := mthetaBase θ₁) (y₂ := mthetaBase θ₂) (ContinuousMap.id X) g.thomMap g.thomMap_basepoint
  have hfun : hMap.comp (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl) =
      thetaCollapseMapAt (s.changeStructure g) T T.radius T.radius_pos le_rfl := by
    ext y; change hMap (thetaCollapseFunAt s T T.radius T.radius_pos y) =
      thetaCollapseFunAt (s.changeStructure g) T T.radius T.radius_pos y
    by_cases hy : y ∈ T.nbhd
    · by_cases hlt : ‖T.fiberVec ⟨y, hy⟩‖ < T.radius
      · rw [thetaCollapseFunAt_of_mem s T T.radius_pos hy hlt,
          thetaCollapseFunAt_of_mem (s.changeStructure g) T T.radius_pos hy hlt]
        change hMap (halfSmashMk (s.f (T.retract ⟨y, hy⟩)) (thomMk (mkThetaDiskPoint s _ _ hlt))) = _
        rw [halfSmashMap_mk]
        change halfSmashMk (s.f (T.retract ⟨y, hy⟩))
          (thomMk ⟨g.liftTotal (mkThetaDiskPoint s _ _ hlt).1, _⟩) = _
        congr 1; apply congrArg thomMk; apply Subtype.ext
        refine thetaTotalSpace_ext rfl ?_
        have hcast_val : ∀ {P₁ P₂ : Grassmannian k N} (h : P₁ = P₂) (v : TautFiber k N P₁),
            (cast (congrArg (TautFiber k N) h) v).1 = v.1 := fun h _ => by subst h; rfl
        exact hcast_val (g.map_comp _).symm _
      · rw [thetaCollapseFunAt_of_ge s T T.radius_pos hy (not_lt.mp hlt),
          thetaCollapseFunAt_of_ge (s.changeStructure g) T T.radius_pos hy (not_lt.mp hlt)]
        exact halfSmashMap_basepoint _ _ _
    · rw [thetaCollapseFunAt_of_not_mem s T T.radius_pos hy,
        thetaCollapseFunAt_of_not_mem (s.changeStructure g) T T.radius_pos hy]
      exact halfSmashMap_basepoint _ _ _
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _
    (ContinuousMap.comp (hMap.comp (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl)) ContinuousMap.snd)
    (fun _ => rfl) (fun y => congrArg (fun f : C(_, _) => f y) hfun)
    (fun _ y hy => by
      change hMap (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl y) = _
      rw [thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy]
      exact halfSmashMap_basepoint _ _ _)

/-- **Compatibility with the unoriented `MO(k, N)` collapse:** post-composing
`thetaPontryaginThomHom` with `halfSmashToMO X θ` recovers the unoriented `ptHomotopyClass`
(and hence `pontryaginThomHom` whenever `n + 1 < k`). -/
theorem halfSmashToMO_comp_thetaPontryaginThomHom {n k N : ℕ} {h2 : 2 ≤ n + k} {hN2 : n + k + 2 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N (by omega) θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
    inducedAddHom (n + k) (halfSmashToMO X θ) (halfSmashToMO_basepoint X θ)
        (thetaPontryaginThomHom n k N h2 hN2 θ X (ThetaBordismGroup.mk s)) =
      ptHomotopyClass T (by omega) := by
  have : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  rw [thetaPontryaginThomHom_mk, thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T]
  unfold thetaPtHomotopyClass thetaPtHomotopyClassAt ptHomotopyClass ptHomotopyClassAt
  rw [inducedAddHom_homotopyGroupClassOfBallSupport]
  have hfun : (halfSmashToMO X θ).comp (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl) =
      ptCollapseMapAt T (by omega) T.radius T.radius_pos le_rfl := by
    ext y; change halfSmashToMO X θ (thetaCollapseFunAt s T T.radius T.radius_pos y) =
      ptCollapseFunAt T (by omega) T.radius T.radius_pos y
    unfold thetaCollapseFunAt ptCollapseFunAt; split_ifs with hy hlt
    · rw [halfSmashToMO_mk]
      change thomMk ⟨Bundle.Pullback.lift θ.map (mkThetaDiskPoint s _ _ hlt).1, _⟩ = _
      congr 1; apply Subtype.ext; apply tautTotalSpace_ext (s.lift.map_lift _); rfl
    · exact halfSmashToMO_basepoint X θ
    · exact halfSmashToMO_basepoint X θ
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _
    (ContinuousMap.comp ((halfSmashToMO X θ).comp
      (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl)) ContinuousMap.snd)
    (fun _ => rfl) (fun y => congrArg (fun f : C(_, _) => f y) hfun)
    (fun _ y hy => by
      change halfSmashToMO X θ (thetaCollapseMapAt s T T.radius T.radius_pos le_rfl y) = _
      rw [thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy,
        halfSmashToMO_basepoint])

end MainHomomorphism

end SymmetryPhysics.Topology.GeometricBordism.Theta
