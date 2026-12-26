/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.WhitneyTubular

/-!
# The Pontryagin–Thom Homomorphism

Completes the Pontryagin–Thom construction for closed smooth `n`-manifolds (`n + 1 < k`,
`n + k + 2 ≤ N`): translation invariance and disjoint-halfspace additivity in
`PointedHomotopyGroup`, canonical class `pontryaginThomClass`, bordism invariance
`pontryaginThomMap_bordism_invariant`, group homomorphism `pontryaginThomHom`, and sanity checks.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Translation invariance and disjoint-halfspace additivity -/

section HomotopyOperations

open scoped unitInterval Topology.Homotopy

/-- Translating a ball-supported map `ℝ^m → X` preserves its class in `PointedHomotopyGroup m X x₀`. -/
theorem homotopyGroupClassOfBallSupport_translate {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    {f : C(EuclideanSpace ℝ (Fin m), X)} {Rf R' : ℝ}
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rf, f y = x₀)
    (v : EuclideanSpace ℝ (Fin m))
    (hf' : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R', f (y - v) = x₀) :
    homotopyGroupClassOfBallSupport
        ⟨fun y => f (y - v), f.continuous.comp (continuous_id.sub continuous_const)⟩ x₀ R' hf' =
      homotopyGroupClassOfBallSupport f x₀ Rf hf := by
  let H : C(I × EuclideanSpace ℝ (Fin m), X) :=
    ⟨fun sy => f (sy.2 - (1 - sy.1.1) • v),
      f.continuous.comp (continuous_snd.sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const))⟩
  refine homotopyGroupClassOfBallSupport_eq_of_homotopy hf' hf H
    (fun y => by simp [H]) (fun y => by simp [H])
    (R := max Rf 0 + ‖v‖ + 1) fun s y hy => hf _ fun hball => hy ?_
  have h1 : ‖y - (1 - s.1) • v‖ < Rf := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have h2 : ‖(1 - s.1) • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
    exact mul_le_of_le_one_left (norm_nonneg v) (by linarith [s.2.1])
  have h3 := norm_add_le (y - (1 - s.1) • v) ((1 - s.1) • v)
  simp only [sub_add_cancel] at h3
  simp only [Metric.mem_ball, dist_zero_right]; linarith [le_max_left Rf 0]

/-- Disjoint-halfspace additivity in `PointedHomotopyGroup m X x₀` for `2 ≤ m`. -/
theorem homotopyGroupClassOfBallSupport_disjoint_add {m : ℕ} (hm : 2 ≤ m) {X : Type*}
    [TopologicalSpace X] {x₀ : X} {f g h : C(EuclideanSpace ℝ (Fin m), X)} {Rf Rg Rh : ℝ}
    (hf : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rf, f y = x₀)
    (hg : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rg, g y = x₀)
    (hh : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) Rh, h y = x₀)
    (hf_neg : ∀ y, 0 ≤ y ⟨0, by omega⟩ → f y = x₀)
    (hg_pos : ∀ y, y ⟨0, by omega⟩ ≤ 0 → g y = x₀)
    (hh_neg : ∀ y, y ⟨0, by omega⟩ ≤ 0 → h y = f y)
    (hh_pos : ∀ y, 0 ≤ y ⟨0, by omega⟩ → h y = g y) :
    letI : Nontrivial (Fin m) := fin_nontrivial_of_two_le hm
    homotopyGroupClassOfBallSupport h x₀ Rh hh =
      homotopyGroupClassOfBallSupport f x₀ Rf hf + homotopyGroupClassOfBallSupport g x₀ Rg hg := by
  have : Nontrivial (Fin m) := fin_nontrivial_of_two_le hm
  let i₀ : Fin m := ⟨0, by omega⟩
  let pf := pointedMapEquivGenLoop m x₀ (extendOfBallSupport f x₀ Rf hf)
  let pg := pointedMapEquivGenLoop m x₀ (extendOfBallSupport g x₀ Rg hg)
  let ph := pointedMapEquivGenLoop m x₀ (extendOfBallSupport h x₀ Rh hh)
  have hpf_ge : ∀ t : I^(Fin m), 1 / 2 ≤ (t i₀ : ℝ) → pf t = x₀ := fun t ht => by
    by_cases hbd : t ∈ Cube.boundary (Fin m)
    · exact pf.2 t hbd
    · change extendOfBallSupport f x₀ Rf hf (cubeToSphere m t) = x₀
      have hcs : cubeToSphere m t = onePointEuclideanHomeoSphere m (cubeInteriorToEuclidean m t) := by
        simp [cubeToSphere, cubeToOnePoint, hbd]
      rw [hcs, extendOfBallSupport, extendOfCompactSupport_apply_coe]
      apply hf_neg; change 0 ≤ openUnitToReal (t i₀ : ℝ)
      have hlt1 : (t i₀ : ℝ) < 1 := lt_of_le_of_ne (t i₀).2.2 fun heq => hbd ⟨i₀, Or.inr (Subtype.ext heq)⟩
      unfold openUnitToReal
      exact div_nonneg (by linarith) (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (t i₀ : ℝ) - 1)]; linarith)
  have hpg_le : ∀ t : I^(Fin m), (t i₀ : ℝ) ≤ 1 / 2 → pg t = x₀ := fun t ht => by
    by_cases hbd : t ∈ Cube.boundary (Fin m)
    · exact pg.2 t hbd
    · change extendOfBallSupport g x₀ Rg hg (cubeToSphere m t) = x₀
      have hcs : cubeToSphere m t = onePointEuclideanHomeoSphere m (cubeInteriorToEuclidean m t) := by
        simp [cubeToSphere, cubeToOnePoint, hbd]
      rw [hcs, extendOfBallSupport, extendOfCompactSupport_apply_coe]
      apply hg_pos; change openUnitToReal (t i₀ : ℝ) ≤ 0
      have hgt0 : 0 < (t i₀ : ℝ) := lt_of_le_of_ne (t i₀).2.1 fun heq => hbd ⟨i₀, Or.inl (Subtype.ext heq.symm)⟩
      unfold openUnitToReal
      exact div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by rw [abs_of_nonpos (by linarith : 2 * (t i₀ : ℝ) - 1 ≤ 0)]; linarith)
  let updL : I → (I^(Fin m)) → (I^(Fin m)) := fun s t i =>
    if i = i₀ then ⟨(1 - s.1 / 2) * (t i₀).1, by nlinarith [s.2.1, s.2.2, (t i₀).2.1],
      by nlinarith [s.2.1, s.2.2, (t i₀).2.1, (t i₀).2.2]⟩ else t i
  let updR : I → (I^(Fin m)) → (I^(Fin m)) := fun s t i =>
    if i = i₀ then ⟨s.1 / 2 + (1 - s.1 / 2) * (t i₀).1, by nlinarith [s.2.1, s.2.2, (t i₀).2.1],
      by nlinarith [s.2.1, s.2.2, (t i₀).2.1, (t i₀).2.2]⟩ else t i
  have hupdL_cont : Continuous (fun p : I × (I^(Fin m)) => updL p.1 p.2) :=
    continuous_pi fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [updL, ↓reduceIte]
        exact Continuous.subtype_mk
          ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).mul
            (continuous_subtype_val.comp ((continuous_apply i₀).comp continuous_snd))) _
      · simp only [updL, if_neg hi]; exact (continuous_apply i).comp continuous_snd
  have hupdR_cont : Continuous (fun p : I × (I^(Fin m)) => updR p.1 p.2) :=
    continuous_pi fun i => by
      by_cases hi : i = i₀
      · subst hi; simp only [updR, ↓reduceIte]
        exact Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).div_const 2).add
          ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).mul
            (continuous_subtype_val.comp ((continuous_apply i₀).comp continuous_snd)))) _
      · simp only [updR, if_neg hi]; exact (continuous_apply i).comp continuous_snd
  have hupdL_bd : ∀ s t, t ∈ Cube.boundary (Fin m) → pf (updL s t) = x₀ := fun s t ht => by
    rcases ht with ⟨i, hi | hi⟩
    · by_cases hEq : i = i₀
      · subst hEq; exact pf.2 _ ⟨i₀, Or.inl (by apply Subtype.ext; simp [updL, hi])⟩
      · exact pf.2 _ ⟨i, Or.inl (by simp [updL, hEq, hi])⟩
    · by_cases hEq : i = i₀
      · subst hEq; exact hpf_ge _ (by simp [updL, hi]; linarith [s.2.2])
      · exact pf.2 _ ⟨i, Or.inr (by simp [updL, hEq, hi])⟩
  have hupdR_bd : ∀ s t, t ∈ Cube.boundary (Fin m) → pg (updR s t) = x₀ := fun s t ht => by
    rcases ht with ⟨i, hi | hi⟩
    · by_cases hEq : i = i₀
      · subst hEq; exact hpg_le _ (by simp [updR, hi]; linarith [s.2.2])
      · exact pg.2 _ ⟨i, Or.inl (by simp [updR, hEq, hi])⟩
    · by_cases hEq : i = i₀
      · subst hEq; exact pg.2 _ ⟨i₀, Or.inr (by apply Subtype.ext; simp [updR, hi])⟩
      · exact pg.2 _ ⟨i, Or.inr (by simp [updR, hEq, hi])⟩
  let pf' : Ω^ (Fin m) X x₀ :=
    ⟨⟨fun t => pf (updL 1 t), pf.1.continuous.comp (hupdL_cont.comp (continuous_const.prodMk continuous_id))⟩,
      fun t ht => hupdL_bd 1 t ht⟩
  let pg' : Ω^ (Fin m) X x₀ :=
    ⟨⟨fun t => pg (updR 1 t), pg.1.continuous.comp (hupdR_cont.comp (continuous_const.prodMk continuous_id))⟩,
      fun t ht => hupdR_bd 1 t ht⟩
  have hL_hom : GenLoop.Homotopic pf pf' :=
    ⟨{ toFun := fun p => pf (updL p.1 p.2)
       continuous_toFun := pf.1.continuous.comp hupdL_cont
       map_zero_left := fun t => congrArg pf (funext fun i => by by_cases hi : i = i₀ <;> simp [updL, hi])
       map_one_left := fun _ => rfl
       prop' := fun s t ht => (hupdL_bd s t ht).trans (pf.2 t ht).symm }⟩
  have hR_hom : GenLoop.Homotopic pg pg' :=
    ⟨{ toFun := fun p => pg (updR p.1 p.2)
       continuous_toFun := pg.1.continuous.comp hupdR_cont
       map_zero_left := fun t => congrArg pg (funext fun i => by by_cases hi : i = i₀ <;> simp [updR, hi])
       map_one_left := fun _ => rfl
       prop' := fun s t ht => (hupdR_bd s t ht).trans (pg.2 t ht).symm }⟩
  have htrans_eq : GenLoop.transAt i₀ pf' pg' = ph := by
    ext t
    change (if (t i₀ : ℝ) ≤ 1 / 2 then pf' (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ))))
      else pg' (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ) - 1)))) = ph t
    by_cases hle : (t i₀ : ℝ) ≤ 1 / 2
    · rw [if_pos hle]
      have hupd_eq : updL 1 (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ)))) = t := by
        funext j; by_cases hj : j = i₀
        · subst hj; apply Subtype.ext; simp only [updL, ↓reduceIte, Function.update_self]
          rw [Set.projIcc_of_mem zero_le_one (⟨by linarith [(t i₀).2.1], by linarith⟩ : 2 * (t i₀ : ℝ) ∈ Set.Icc 0 1)]
          change (1 - (1 : ℝ) / 2) * (2 * (t i₀ : ℝ)) = (t i₀ : ℝ); ring
        · simp [updL, hj]
      have h1 : pf' (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ)))) = pf t := by
        change pf (updL 1 _) = pf t; rw [hupd_eq]
      rw [h1]; by_cases hbd : t ∈ Cube.boundary (Fin m)
      · exact (pf.2 t hbd).trans (ph.2 t hbd).symm
      · have hcs : cubeToSphere m t = onePointEuclideanHomeoSphere m (cubeInteriorToEuclidean m t) := by
          simp [cubeToSphere, cubeToOnePoint, hbd]
        change extendOfBallSupport f x₀ Rf hf (cubeToSphere m t) = extendOfBallSupport h x₀ Rh hh (cubeToSphere m t)
        rw [hcs, extendOfBallSupport, extendOfBallSupport, extendOfCompactSupport_apply_coe, extendOfCompactSupport_apply_coe]
        refine (hh_neg _ ?_).symm; change openUnitToReal (t i₀ : ℝ) ≤ 0
        have hgt0 : 0 < (t i₀ : ℝ) := lt_of_le_of_ne (t i₀).2.1 fun heq => hbd ⟨i₀, Or.inl (Subtype.ext heq.symm)⟩
        unfold openUnitToReal
        exact div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by rw [abs_of_nonpos (by linarith : 2 * (t i₀ : ℝ) - 1 ≤ 0)]; linarith)
    · rw [if_neg hle]; push Not at hle
      have hupd_eq : updR 1 (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ) - 1))) = t := by
        funext j; by_cases hj : j = i₀
        · subst hj; apply Subtype.ext; simp only [updR, ↓reduceIte, Function.update_self]
          rw [Set.projIcc_of_mem zero_le_one (⟨by linarith, by linarith [(t i₀).2.2]⟩ : 2 * (t i₀ : ℝ) - 1 ∈ Set.Icc 0 1)]
          change (1 : ℝ) / 2 + (1 - (1 : ℝ) / 2) * (2 * (t i₀ : ℝ) - 1) = (t i₀ : ℝ); ring
        · simp [updR, hj]
      have h1 : pg' (Function.update t i₀ (Set.projIcc 0 1 zero_le_one (2 * (t i₀ : ℝ) - 1))) = pg t := by
        change pg (updR 1 _) = pg t; rw [hupd_eq]
      rw [h1]; by_cases hbd : t ∈ Cube.boundary (Fin m)
      · exact (pg.2 t hbd).trans (ph.2 t hbd).symm
      · have hcs : cubeToSphere m t = onePointEuclideanHomeoSphere m (cubeInteriorToEuclidean m t) := by
          simp [cubeToSphere, cubeToOnePoint, hbd]
        change extendOfBallSupport g x₀ Rg hg (cubeToSphere m t) = extendOfBallSupport h x₀ Rh hh (cubeToSphere m t)
        rw [hcs, extendOfBallSupport, extendOfBallSupport, extendOfCompactSupport_apply_coe, extendOfCompactSupport_apply_coe]
        refine (hh_pos _ ?_).symm; change 0 ≤ openUnitToReal (t i₀ : ℝ)
        have hlt1 : (t i₀ : ℝ) < 1 := lt_of_le_of_ne (t i₀).2.2 fun heq => hbd ⟨i₀, Or.inr (Subtype.ext heq)⟩
        unfold openUnitToReal
        exact div_nonneg (by linarith)
          (by rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (t i₀ : ℝ) - 1)]; linarith)
  let qf : π_ m X x₀ := ⟦pf⟧; let qg : π_ m X x₀ := ⟦pg⟧; let qh : π_ m X x₀ := ⟦ph⟧
  let qf' : π_ m X x₀ := ⟦pf'⟧; let qg' : π_ m X x₀ := ⟦pg'⟧
  have hpi : qh = qf * qg := by
    have hL : qf = qf' := Quotient.sound hL_hom; have hR : qg = qg' := Quotient.sound hR_hom
    have hmul : qg' * qf' = (⟦GenLoop.transAt i₀ pf' pg'⟧ : π_ m X x₀) := HomotopyGroup.mul_spec
    rw [hL, hR, mul_comm]; exact (congrArg (fun l => (⟦l⟧ : π_ m X x₀)) htrans_eq.symm).trans hmul.symm
  exact congrArg Additive.ofMul hpi

end HomotopyOperations

/-! ### 2. Pontryagin–Thom class, bordism invariance, and group homomorphism -/

section MainMap

private lemma abs_apply_le_norm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma mfderiv_sumElim_inl_inr {n d : ℕ} {M₁ M₂ : Type*}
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
    have hfun : writtenInExtChartAt (𝓡 n) (𝓡 d) (Sum.inl x) (Sum.elim f₁ f₂) = writtenInExtChartAt (𝓡 n) (𝓡 d) x f₁ :=
      funext fun v => by simp [writtenInExtChartAt, extChartAt, hsymm]
    have hpt : extChartAt (𝓡 n) (Sum.inl x : M₁ ⊕ M₂) (Sum.inl x) = extChartAt (𝓡 n) x x := by
      simp [extChartAt, hc]; exact Sum.inl_injective.extend_apply _ _ x
    have h2 : HasMFDerivAt (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inl x)
        (mfderiv (𝓡 n) (𝓡 d) f₁ x :
          TangentSpace (𝓡 n) (Sum.inl x : M₁ ⊕ M₂) →L[ℝ] TangentSpace (𝓡 d) (Sum.elim f₁ f₂ (Sum.inl x))) :=
      ⟨(hcd (Sum.inl x)).continuousAt, by rw [hfun, hpt]; exact ((hf₁ x).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
    exact HasMFDerivAt.mfderiv h2
  · have hc : chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inr y : M₁ ⊕ M₂) =
        (chartAt (EuclideanSpace ℝ (Fin n)) y).lift_openEmbedding Topology.IsOpenEmbedding.inr := by
      change (ChartedSpace.sum (H := EuclideanSpace ℝ (Fin n)) (M := M₁) (M' := M₂)).chartAt (Sum.inr y) = _
      unfold ChartedSpace.sum; rw [dif_pos (⟨0⟩ : Nonempty (EuclideanSpace ℝ (Fin n)))]; rfl
    have hsymm : ∀ v, (chartAt (EuclideanSpace ℝ (Fin n)) (Sum.inr y : M₁ ⊕ M₂)).symm v =
        Sum.inr ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm v) := fun v => by rw [hc]; rfl
    have hfun : writtenInExtChartAt (𝓡 n) (𝓡 d) (Sum.inr y) (Sum.elim f₁ f₂) = writtenInExtChartAt (𝓡 n) (𝓡 d) y f₂ :=
      funext fun v => by simp [writtenInExtChartAt, extChartAt, hsymm]
    have hpt : extChartAt (𝓡 n) (Sum.inr y : M₁ ⊕ M₂) (Sum.inr y) = extChartAt (𝓡 n) y y := by
      simp [extChartAt, hc]; exact Sum.inr_injective.extend_apply _ _ y
    have h2 : HasMFDerivAt (𝓡 n) (𝓡 d) (Sum.elim f₁ f₂) (Sum.inr y)
        (mfderiv (𝓡 n) (𝓡 d) f₂ y :
          TangentSpace (𝓡 n) (Sum.inr y : M₁ ⊕ M₂) →L[ℝ] TangentSpace (𝓡 d) (Sum.elim f₁ f₂ (Sum.inr y))) :=
      ⟨(hcd (Sum.inr y)).continuousAt, by rw [hfun, hpt]; exact ((hf₂ y).mdifferentiableAt (by simp)).hasMFDerivAt.2⟩
    exact HasMFDerivAt.mfderiv h2

/-- The canonical Pontryagin–Thom homotopy class in `PointedHomotopyGroup (n + k) (MO k N)` of a
closed smooth `n`-manifold `s` (`n + 1 < k`, `n + k + 2 ≤ N`), obtained by choosing any weak
Whitney embedding `s.M ↪ ℝ^{n+k}` and tubular neighbourhood. -/
def pontryaginThomClass (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n)) :
    PointedHomotopyGroup (n + k) (MO k N)
      (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  let hEmb := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  let e := hEmb.choose
  have hSpec := hEmb.choose_spec
  let T := (compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) hSpec.1 hSpec.2.2 hSpec.2.1).some
  ptHomotopyClass T (by omega : n + k ≤ N)

/-- `pontryaginThomClass` agrees with `ptHomotopyClass` for any smooth embedding `e : s.M ↪ ℝ^{n+k}`
and any tubular neighbourhood `T` (embedding-, isotopy-, and radius-independence). -/
theorem pontryaginThomClass_eq_ptHomotopyClass {n k N : ℕ} (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    {s : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n)}
    {e : s.M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_inj : Injective e) (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm) :
    pontryaginThomClass n k N hk hN s = ptHomotopyClass T (by omega) := by
  unfold pontryaginThomClass
  let hEmb := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  exact ptHomotopyClass_eq_of_smoothBordism hk (by omega) (SmoothBordism.refl s)
    hEmb.choose_spec.1 hEmb.choose_spec.2.1 hEmb.choose_spec.2.2 _ he he_inj he_imm T

/-- **Bordism invariance of the Pontryagin–Thom map.** Bordant closed smooth `n`-manifolds map to
the same homotopy class in `PointedHomotopyGroup (n + k) (MO k N)` for `n + 1 < k`, `n + k + 2 ≤ N`. -/
theorem pontryaginThomMap_bordism_invariant
    (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (s t : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n))
    (hB : Nonempty (SmoothBordism s t)) :
    pontryaginThomClass n k N hk hN s = pontryaginThomClass n k N hk hN t := by
  rcases hB with ⟨B⟩
  unfold pontryaginThomClass
  let hS := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  let hT := exists_weak_whitney_embedding (n := n) (d := n + k) (M := t.M) (by omega)
  exact ptHomotopyClass_eq_of_smoothBordism hk (by omega) B
    hS.choose_spec.1 hS.choose_spec.2.1 hS.choose_spec.2.2 _
    hT.choose_spec.1 hT.choose_spec.2.1 hT.choose_spec.2.2 _

private lemma ptCollapseMapAt_branch_eq {n k N : ℕ} (hN0 : n + k ≤ N) {M M' : Type*}
    [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace M'] [CompactSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M']
    {e : M → EuclideanSpace ℝ (Fin (n + k))} {he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e}
    {he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)}
    (T : TubularNeighborhood (Nat.le_add_right n k) he he_imm)
    {e' : M' → EuclideanSpace ℝ (Fin (n + k))} {he' : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e'}
    {he'_imm : ∀ z, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e' z)}
    (T' : TubularNeighborhood (Nat.le_add_right n k) he' he'_imm)
    {ε : ℝ} (hε0 : 0 < ε) (hεT : ε ≤ T.radius) (hεT' : ε ≤ T'.radius)
    (ι : M → M') (shift : EuclideanSpace ℝ (Fin (n + k)))
    (he_ι : ∀ x, e' (ι x) = e x + shift)
    (hN_ι : ∀ x, normalSubspace n e' (ι x) = normalSubspace n e x)
    (hG_ι : ∀ x, normalGaussMap n e' he'_imm hN0 (ι x) = normalGaussMap n e he_imm hN0 x)
    {y : EuclideanSpace ℝ (Fin (n + k))}
    (hcap : ∀ (hy' : y ∈ T'.nbhd), ‖T'.fiberVec ⟨y, hy'⟩‖ < ε → ∃ x : M, T'.retract ⟨y, hy'⟩ = ι x) :
    ptCollapseMapAt T' hN0 ε hε0 hεT' y = ptCollapseMapAt T hN0 ε hε0 hεT (y - shift) := by
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he he_imm
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he' he'_imm
  by_cases hIn : ∃ hy' : y ∈ T'.nbhd, ‖T'.fiberVec ⟨y, hy'⟩‖ < ε
  · rcases hIn with ⟨hy', hfv⟩
    obtain ⟨x, hx⟩ := hcap hy' hfv
    let w := T'.fiberVec ⟨y, hy'⟩
    have hws : w ∈ normalSubspace n e x := by rw [← hN_ι x, ← hx]; exact T'.fiberVec_mem_normal ⟨y, hy'⟩
    let pd : NormalOpenDiskBundle n e T.radius := ⟨⟨(x, w), hws⟩, hfv.trans_le hεT⟩
    have hy_eq : normalExp n e pd.1 = y - shift := by
      have h1 : e x + shift + w = y := by have := (T'.val_eq_emb_add_fiberVec ⟨y, hy'⟩).symm; rw [hx, he_ι x] at this; exact this
      change e x + w = y - shift; rw [← h1]; abel
    have hyS : y - shift ∈ T.nbhd := by rw [← hy_eq, ← T.diffeo_val pd]; exact (T.diffeo pd).2
    have hsub : (⟨y - shift, hyS⟩ : T.nbhd) = T.diffeo pd :=
      Subtype.ext (by rw [T.diffeo_val pd, hy_eq])
    have hretS : T.retract ⟨y - shift, hyS⟩ = x := by rw [hsub]; simp [TubularNeighborhood.retract, normalBundleProj, pd]
    have hfvS : T.fiberVec ⟨y - shift, hyS⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
    rw [show ptCollapseMapAt T' hN0 ε hε0 hεT' y = _ from ptCollapseFunAt_of_mem T' hN0 hε0 hy' hfv,
      show ptCollapseMapAt T hN0 ε hε0 hεT (y - shift) = _ from ptCollapseFunAt_of_mem T hN0 hε0 hyS (hfvS ▸ hfv)]
    congr 1; apply Subtype.ext; apply tautTotalSpace_ext
    · rw [hx, hretS]; exact hG_ι x
    · change ε⁻¹ • padVec hN0 w = ε⁻¹ • padVec hN0 (T.fiberVec ⟨y - shift, hyS⟩); rw [hfvS]
  · have hnotS : ¬ ∃ hyS : y - shift ∈ T.nbhd, ‖T.fiberVec ⟨y - shift, hyS⟩‖ < ε := by
      rintro ⟨hyS, hfvS⟩
      let x := T.retract ⟨y - shift, hyS⟩; let w := T.fiberVec ⟨y - shift, hyS⟩
      have hws : w ∈ normalSubspace n e' (ι x) := by rw [hN_ι x]; exact T.fiberVec_mem_normal ⟨y - shift, hyS⟩
      let pd : NormalOpenDiskBundle n e' T'.radius := ⟨⟨(ι x, w), hws⟩, hfvS.trans_le hεT'⟩
      have hy_eq : normalExp n e' pd.1 = y := by
        have h1 : e x + w = y - shift := (T.val_eq_emb_add_fiberVec ⟨y - shift, hyS⟩).symm
        change e' (ι x) + w = y; rw [he_ι x, show e x + shift + w = (e x + w) + shift by abel, h1, sub_add_cancel]
      have hy' : y ∈ T'.nbhd := by rw [← hy_eq, ← T'.diffeo_val pd]; exact (T'.diffeo pd).2
      have hsub : (⟨y, hy'⟩ : T'.nbhd) = T'.diffeo pd := Subtype.ext (by rw [T'.diffeo_val pd, hy_eq])
      have hfv' : T'.fiberVec ⟨y, hy'⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
      exact hIn ⟨hy', hfv' ▸ hfvS⟩
    have h1 : ptCollapseMapAt T' hN0 ε hε0 hεT' y = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
      by_cases hy' : y ∈ T'.nbhd
      · exact ptCollapseFunAt_of_ge T' hN0 hε0 hy' (not_lt.mp fun h => hIn ⟨hy', h⟩)
      · exact ptCollapseFunAt_of_not_mem T' hN0 hε0 hy'
    have h2 : ptCollapseMapAt T hN0 ε hε0 hεT (y - shift) = thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
      by_cases hyS : y - shift ∈ T.nbhd
      · exact ptCollapseFunAt_of_ge T hN0 hε0 hyS (not_lt.mp fun h => hnotS ⟨hyS, h⟩)
      · exact ptCollapseFunAt_of_not_mem T hN0 hε0 hyS
    exact h1.trans h2.symm

/-- Additivity of `pontryaginThomClass` under disjoint union `s.sum t`. -/
theorem pontryaginThomClass_sum (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N)
    (s t : HausdorffSingularManifold.{0} PUnit (∞ : WithTop ℕ∞) (𝓡 n)) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    pontryaginThomClass n k N hk hN (s.sum t) =
      pontryaginThomClass n k N hk hN s + pontryaginThomClass n k N hk hN t := by
  let _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  have hN0 : n + k ≤ N := by omega
  obtain ⟨e_s, he_s, he_s_inj, he_s_imm⟩ := exists_weak_whitney_embedding (n := n) (d := n + k) (M := s.M) (by omega)
  obtain ⟨e_t, he_t, he_t_inj, he_t_imm⟩ := exists_weak_whitney_embedding (n := n) (d := n + k) (M := t.M) (by omega)
  obtain ⟨T_s⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) he_s he_s_imm he_s_inj
  obtain ⟨T_t⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) he_t he_t_imm he_t_inj
  let R : ℝ := max (max (ptSupportRadius T_s) (ptSupportRadius T_t)) 1 + 1
  have hRs : ptSupportRadius T_s < R := by
    dsimp [R]; linarith [le_trans (le_max_left _ _) (le_max_left (max (ptSupportRadius T_s) (ptSupportRadius T_t)) 1)]
  have hRt : ptSupportRadius T_t < R := by
    dsimp [R]; linarith [le_trans (le_max_right _ _) (le_max_left (max (ptSupportRadius T_s) (ptSupportRadius T_t)) 1)]
  let i₀ : Fin (n + k) := ⟨0, by omega⟩
  let v₀ : EuclideanSpace ℝ (Fin (n + k)) := R • EuclideanSpace.single i₀ (1 : ℝ)
  have hv₀_0 : v₀ i₀ = R := by simp [v₀]
  let e_sum : s.M ⊕ t.M → EuclideanSpace ℝ (Fin (n + k)) := Sum.elim (fun x => e_s x - v₀) (fun y => e_t y + v₀)
  have hcd_s : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (fun x => e_s x - v₀) := he_s.sub contMDiff_const
  have hcd_t : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ (fun y => e_t y + v₀) := he_t.add contMDiff_const
  have he_sum_cd : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_sum := hcd_s.sumElim hcd_t
  obtain ⟨h_mf_L', h_mf_R'⟩ := mfderiv_sumElim_inl_inr hcd_s hcd_t
  have h_mf_L : ∀ x : s.M, mfderiv (𝓡 n) (𝓡 (n + k)) e_sum (Sum.inl x) = mfderiv (𝓡 n) (𝓡 (n + k)) e_s x := fun x => by
    rw [h_mf_L' x]
    have hsub := ((he_s x).mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const (c := v₀) (x := x))
    have hm := hsub.mfderiv; change mfderiv (𝓡 n) (𝓡 (n + k)) (fun x' => e_s x' - v₀) x = _ at hm
    ext v; exact (congrArg (fun L => L v) hm).trans (sub_zero _)
  have h_mf_R : ∀ y : t.M, mfderiv (𝓡 n) (𝓡 (n + k)) e_sum (Sum.inr y) = mfderiv (𝓡 n) (𝓡 (n + k)) e_t y := fun y => by
    rw [h_mf_R' y]
    have hadd := ((he_t y).mdifferentiableAt (by simp)).hasMFDerivAt.add (hasMFDerivAt_const (c := v₀) (x := y))
    have hm := hadd.mfderiv; change mfderiv (𝓡 n) (𝓡 (n + k)) (fun y' => e_t y' + v₀) y = _ at hm
    ext v; exact (congrArg (fun L => L v) hm).trans (add_zero _)
  have he_sum_imm : ∀ z : s.M ⊕ t.M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_sum z) := by
    rintro (x | y); exact (h_mf_L x) ▸ he_s_imm x; exact (h_mf_R y) ▸ he_t_imm y
  have hnorm_s : ∀ x : s.M, ‖e_s x‖ < R := fun x =>
    lt_trans (by change ‖e_s x‖ < (exists_ball_bound_nbhd T_s).choose
                 simpa [Metric.mem_ball, dist_zero_right] using
                   (exists_ball_bound_nbhd T_s).choose_spec.2 (e_s x) (T_s.mem_nbhd_of_mem_range x)) hRs
  have hnorm_t : ∀ y : t.M, ‖e_t y‖ < R := fun y =>
    lt_trans (by change ‖e_t y‖ < (exists_ball_bound_nbhd T_t).choose
                 simpa [Metric.mem_ball, dist_zero_right] using
                   (exists_ball_bound_nbhd T_t).choose_spec.2 (e_t y) (T_t.mem_nbhd_of_mem_range y)) hRt
  have he_sum_inj : Injective e_sum := by
    rintro (x₁ | y₁) (x₂ | y₂) hEq
    · exact congrArg Sum.inl (he_s_inj (sub_left_inj.mp hEq))
    · exfalso; have h0 := congrArg (fun w => w i₀) hEq
      simp only [e_sum, Sum.elim_inl, Sum.elim_inr, PiLp.sub_apply, PiLp.add_apply, hv₀_0] at h0
      linarith [(abs_le.mp (abs_apply_le_norm (e_s x₁) i₀)).2, (abs_le.mp (abs_apply_le_norm (e_t y₂) i₀)).1, hnorm_s x₁, hnorm_t y₂]
    · exfalso; have h0 := congrArg (fun w => w i₀) hEq
      simp only [e_sum, Sum.elim_inl, Sum.elim_inr, PiLp.sub_apply, PiLp.add_apply, hv₀_0] at h0
      linarith [(abs_le.mp (abs_apply_le_norm (e_s x₂) i₀)).2, (abs_le.mp (abs_apply_le_norm (e_t y₁) i₀)).1, hnorm_s x₂, hnorm_t y₁]
    · exact congrArg Sum.inr (he_t_inj (add_right_cancel hEq))
  obtain ⟨T_sum⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) he_sum_cd he_sum_imm he_sum_inj
  let ε : ℝ := min (min T_sum.radius T_s.radius) T_t.radius / 2
  have hε_pos : 0 < ε := by positivity [T_sum.radius_pos, T_s.radius_pos, T_t.radius_pos]
  have hε_lt_min : ε < min (min T_sum.radius T_s.radius) T_t.radius := by dsimp only [ε] at hε_pos ⊢; linarith
  have hε_sum : ε ≤ T_sum.radius := (hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hε_s : ε ≤ T_s.radius := (hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hε_t : ε ≤ T_t.radius := (hε_lt_min.trans_le (min_le_right _ _)).le
  have hNs_eq : ∀ x : s.M, normalSubspace n e_sum (Sum.inl x) = normalSubspace n e_s x := fun x => by
    simp only [normalSubspace, tangentSubspace, h_mf_L x]; rfl
  have hNt_eq : ∀ y : t.M, normalSubspace n e_sum (Sum.inr y) = normalSubspace n e_t y := fun y => by
    simp only [normalSubspace, tangentSubspace, h_mf_R y]; rfl
  have hGs_eq : ∀ x : s.M, normalGaussMap n e_sum he_sum_imm hN0 (Sum.inl x) = normalGaussMap n e_s he_s_imm hN0 x := fun x => by
    apply Subtype.ext; ext i j; simp only [normalGaussMap, normalProjMatrix, normalProjOp, normalProj, hNs_eq x]
  have hGt_eq : ∀ y : t.M, normalGaussMap n e_sum he_sum_imm hN0 (Sum.inr y) = normalGaussMap n e_t he_t_imm hN0 y := fun y => by
    apply Subtype.ext; ext i j; simp only [normalGaussMap, normalProjMatrix, normalProjOp, normalProj, hNt_eq y]
  let bp := thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)
  let fs : C(EuclideanSpace ℝ (Fin (n + k)), MO k N) :=
    ⟨fun y => ptCollapseMapAt T_s hN0 ε hε_pos hε_s (y - (-v₀)),
      (ptCollapseMapAt T_s hN0 ε hε_pos hε_s).continuous.comp (continuous_id.sub continuous_const)⟩
  let ft : C(EuclideanSpace ℝ (Fin (n + k)), MO k N) :=
    ⟨fun y => ptCollapseMapAt T_t hN0 ε hε_pos hε_t (y - v₀),
      (ptCollapseMapAt T_t hN0 ε hε_pos hε_t).continuous.comp (continuous_id.sub continuous_const)⟩
  have hfs_ball : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_s + ‖-v₀‖ + 1), fs y = bp := fun y hy =>
    ptCollapseMapAt_eq_basepoint_outside_ball T_s hN0 ε hε_pos hε_s fun hb => hy <| by
      have h1 : ‖y - (-v₀)‖ < ptSupportRadius T_s := by simpa [Metric.mem_ball, dist_zero_right] using hb
      have h2 := norm_add_le (y - (-v₀)) (-v₀); simp only [sub_add_cancel] at h2
      simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hft_ball : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) (ptSupportRadius T_t + ‖v₀‖ + 1), ft y = bp := fun y hy =>
    ptCollapseMapAt_eq_basepoint_outside_ball T_t hN0 ε hε_pos hε_t fun hb => hy <| by
      have h1 : ‖y - v₀‖ < ptSupportRadius T_t := by simpa [Metric.mem_ball, dist_zero_right] using hb
      have h2 := norm_add_le (y - v₀) v₀; simp only [sub_add_cancel] at h2
      simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hfs_neg : ∀ y, 0 ≤ y i₀ → fs y = bp := fun y hy =>
    ptCollapseMapAt_eq_basepoint_outside_ball T_s hN0 ε hε_pos hε_s fun hb => by
      have h1 : ‖y + v₀‖ < ptSupportRadius T_s := by simpa [Metric.mem_ball, dist_zero_right, sub_neg_eq_add] using hb
      have h2 := (abs_le.mp (abs_apply_le_norm (y + v₀) i₀)).2; simp only [PiLp.add_apply, hv₀_0] at h2; linarith
  have hft_pos : ∀ y, y i₀ ≤ 0 → ft y = bp := fun y hy =>
    ptCollapseMapAt_eq_basepoint_outside_ball T_t hN0 ε hε_pos hε_t fun hb => by
      have h1 : ‖y - v₀‖ < ptSupportRadius T_t := by simpa [Metric.mem_ball, dist_zero_right] using hb
      have h2 := (abs_le.mp (abs_apply_le_norm (y - v₀) i₀)).1; simp only [PiLp.sub_apply, hv₀_0] at h2; linarith
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he_s he_s_imm
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) he_t he_t_imm
  have hh_neg : ∀ y, y i₀ ≤ 0 → ptCollapseMapAt T_sum hN0 ε hε_pos hε_sum y = fs y := fun y hy =>
    ptCollapseMapAt_branch_eq hN0 T_s T_sum hε_pos hε_s hε_sum Sum.inl (-v₀)
      (fun x => by simp [e_sum, sub_eq_add_neg]) hNs_eq hGs_eq fun hyT hfv => by
        cases hr : T_sum.retract ⟨y, hyT⟩ with
        | inl x => exact ⟨x, rfl⟩
        | inr z =>
          exfalso; set fv := T_sum.fiberVec ⟨y, hyT⟩
          have hadd : e_t z + v₀ + fv = y := by
            have := (T_sum.val_eq_emb_add_fiberVec ⟨y, hyT⟩).symm; simpa [e_sum, hr, fv] using this
          have hwt : fv ∈ normalSubspace n e_t z := by
            rw [← hNt_eq z, ← hr]; exact T_sum.fiberVec_mem_normal ⟨y, hyT⟩
          let pd : NormalOpenDiskBundle n e_t T_t.radius := ⟨⟨(z, fv), hwt⟩, hfv.trans_le hε_t⟩
          have hm : normalExp n e_t pd.1 ∈ Metric.ball 0 (ptSupportRadius T_t) :=
            (exists_ball_bound_nbhd T_t).choose_spec.2 _ (by rw [← T_t.diffeo_val pd]; exact (T_t.diffeo pd).2)
          have hnorm : ‖y - v₀‖ < ptSupportRadius T_t := by
            rw [show y - v₀ = normalExp n e_t pd.1 by change y - v₀ = e_t z + fv; rw [← hadd]; abel]
            simpa [Metric.mem_ball, dist_zero_right] using hm
          have hle := (abs_le.mp (abs_apply_le_norm (y - v₀) i₀)).1
          simp only [PiLp.sub_apply, hv₀_0] at hle; linarith
  have hh_pos : ∀ y, 0 ≤ y i₀ → ptCollapseMapAt T_sum hN0 ε hε_pos hε_sum y = ft y := fun y hy =>
    ptCollapseMapAt_branch_eq hN0 T_t T_sum hε_pos hε_t hε_sum Sum.inr v₀
      (fun z => rfl) hNt_eq hGt_eq fun hyT hfv => by
        cases hr : T_sum.retract ⟨y, hyT⟩ with
        | inr z => exact ⟨z, rfl⟩
        | inl x =>
          exfalso; set fv := T_sum.fiberVec ⟨y, hyT⟩
          have hadd : e_s x - v₀ + fv = y := by
            have := (T_sum.val_eq_emb_add_fiberVec ⟨y, hyT⟩).symm; simpa [e_sum, hr, fv] using this
          have hws : fv ∈ normalSubspace n e_s x := by
            rw [← hNs_eq x, ← hr]; exact T_sum.fiberVec_mem_normal ⟨y, hyT⟩
          let pd : NormalOpenDiskBundle n e_s T_s.radius := ⟨⟨(x, fv), hws⟩, hfv.trans_le hε_s⟩
          have hm : normalExp n e_s pd.1 ∈ Metric.ball 0 (ptSupportRadius T_s) :=
            (exists_ball_bound_nbhd T_s).choose_spec.2 _ (by rw [← T_s.diffeo_val pd]; exact (T_s.diffeo pd).2)
          have hnorm : ‖y + v₀‖ < ptSupportRadius T_s := by
            rw [show y + v₀ = normalExp n e_s pd.1 by change y + v₀ = e_s x + fv; rw [← hadd]; abel]
            simpa [Metric.mem_ball, dist_zero_right] using hm
          have hle := (abs_le.mp (abs_apply_le_norm (y + v₀) i₀)).2
          simp only [PiLp.add_apply, hv₀_0] at hle; linarith
  rw [pontryaginThomClass_eq_ptHomotopyClass hk hN he_sum_cd he_sum_inj he_sum_imm T_sum,
      pontryaginThomClass_eq_ptHomotopyClass hk hN he_s he_s_inj he_s_imm T_s,
      pontryaginThomClass_eq_ptHomotopyClass hk hN he_t he_t_inj he_t_imm T_t,
      ← ptHomotopyClassAt_eq_ptHomotopyClass T_sum hN0 ε hε_pos hε_sum,
      ← ptHomotopyClassAt_eq_ptHomotopyClass T_s hN0 ε hε_pos hε_s,
      ← ptHomotopyClassAt_eq_ptHomotopyClass T_t hN0 ε hε_pos hε_t]
  have hadd := homotopyGroupClassOfBallSupport_disjoint_add (by omega : 2 ≤ n + k) hfs_ball hft_ball
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T_sum hN0 ε hε_pos hε_sum hy)
    hfs_neg hft_pos hh_neg hh_pos
  have htr_s := homotopyGroupClassOfBallSupport_translate
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T_s hN0 ε hε_pos hε_s hy) (-v₀) hfs_ball
  have htr_t := homotopyGroupClassOfBallSupport_translate
    (fun _ hy => ptCollapseMapAt_eq_basepoint_outside_ball T_t hN0 ε hε_pos hε_t hy) v₀ hft_ball
  exact hadd.trans (congrArg₂ (· + ·) htr_s htr_t)

/-- The Pontryagin–Thom group homomorphism `𝔑_n(pt) →+ π_{n+k}(MO(k, N))` (`n + 1 < k`, `n + k + 2 ≤ N`). -/
def pontryaginThomHom (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    UnorientedBordismGroup n PUnit →+
      PointedHomotopyGroup (n + k) (MO k N)
        (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  { toFun := Quotient.lift (pontryaginThomClass n k N hk hN)
      fun s t hB => pontryaginThomMap_bordism_invariant n k N hk hN s t hB
    map_zero' := by
      change pontryaginThomClass n k N hk hN (HausdorffSingularManifold.empty PUnit PEmpty (𝓡 n)) = 0
      unfold pontryaginThomClass
      exact ptHomotopyClass_of_isEmpty (by omega : 1 ≤ n + k) _ _
    map_add' := fun a b => Quotient.inductionOn₂' a b fun s t => pontryaginThomClass_sum n k N hk hN s t }

end MainMap

/-! ### 3. Concrete sanity checks -/

section SanityChecks

/-- The empty `n`-manifold maps to `0` under `pontryaginThomHom`. -/
theorem pontryaginThomHom_empty (n k N : ℕ) (hk : n + 1 < k) (hN : n + k + 2 ≤ N) :
    letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
    pontryaginThomHom n k N hk hN 0 = 0 := by
  let _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le (by omega)
  exact map_zero _

/-- Twice the Pontryagin–Thom class of a single point vanishes in `π_k(MO(k, N))`. -/
theorem two_nsmul_pontryaginThomHom_point (k N : ℕ) (hk : 1 < k) (hN : k + 2 ≤ N) :
    letI : Nontrivial (Fin (0 + k)) := fin_nontrivial_of_two_le (by omega)
    (2 : ℕ) • pontryaginThomHom 0 k N hk (by omega)
      (UnorientedBordismGroupK.mk pointSingularManifold) = 0 := by
  let _ : Nontrivial (Fin (0 + k)) := fin_nontrivial_of_two_le (by omega)
  rw [← map_nsmul, two_nsmul_point_eq_zero, map_zero]

/-- For a single point `Unit` embedded at `0 ∈ ℝ^k` (`k ≤ N`), the Pontryagin–Thom collapse map
at `0` hits the zero section of `MO(k, N)` and is distinct from the basepoint `∞`. -/
theorem ptCollapseMap_point_ne_basepoint {k N : ℕ} (hkN : k ≤ N) :
    let e : Unit → EuclideanSpace ℝ (Fin (0 + k)) := fun _ => 0
    have he : ContMDiff (𝓡 0) (𝓡 (0 + k)) ∞ e := contMDiff_const
    have he_imm : ∀ x : Unit, Injective (mfderiv (𝓡 0) (𝓡 (0 + k)) e x) := fun _ v₁ v₂ _ => by
      exact PiLp.ext fun i => i.elim0
    ∀ T : TubularNeighborhood (Nat.le_add_right 0 k) he he_imm,
      ptCollapseMap T (by omega : 0 + k ≤ N) (0 : EuclideanSpace ℝ (Fin (0 + k))) ≠
        thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := by
  intro e he he_imm T
  have h0 : (0 : EuclideanSpace ℝ (Fin (0 + k))) ∈ T.nbhd := T.mem_nbhd_of_mem_range ()
  have hfv : T.fiberVec ⟨0, h0⟩ = 0 := by simpa [e] using (T.val_eq_emb_add_fiberVec ⟨0, h0⟩).symm
  rw [show ptCollapseMap T (by omega) 0 = _ from
    ptCollapseFunAt_of_mem T (by omega) T.radius_pos h0 (by rw [hfv, norm_zero]; exact T.radius_pos)]
  intro hEq
  have hnorm : ‖(T.radius⁻¹ • padVec (by omega : 0 + k ≤ N) (T.fiberVec ⟨0, h0⟩))‖ = 1 :=
    (thomMk_eq_basepoint_iff _).mp hEq
  rw [hfv, map_zero, smul_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- For the unit `n`-sphere `SmoothSphere n ⊂ ℝ^{n+1}` with its explicit half-radius tubular
neighbourhood, the Pontryagin–Thom collapse map at the basepoint `e₀ ∈ S^n` hits the zero section
of `MO(1, n + 1)` and is distinct from `thomBasepoint`. -/
theorem ptCollapseMap_sphere_ne_basepoint (n : ℕ) :
    ptCollapseMap (sphereHalfTubularNeighborhood n) le_rfl
      (smoothSphereBasepoint n : EuclideanSpace ℝ (Fin (n + 1))) ≠
      thomBasepoint (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (n + 1)) := by
  let T := sphereHalfTubularNeighborhood n
  let x₀ := smoothSphereBasepoint n
  have hx₀ : (x₀ : EuclideanSpace ℝ (Fin (n + 1))) ∈ T.nbhd := T.mem_nbhd_of_mem_range x₀
  have hret : T.retract ⟨x₀.1, hx₀⟩ = x₀ := by
    rw [sphereHalfTubularNeighborhood_retract]
    apply Subtype.ext
    have hnorm : ‖(x₀ : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp x₀.2
    have hne : (x₀ : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    simp [sphereTotalRetract, hne, hnorm]
  have hfv : T.fiberVec ⟨x₀.1, hx₀⟩ = 0 := by
    have h := T.val_eq_emb_add_fiberVec ⟨x₀.1, hx₀⟩
    rw [hret] at h; simpa using h.symm
  rw [show ptCollapseMap T le_rfl x₀.1 = _ from
    ptCollapseFunAt_of_mem T le_rfl T.radius_pos hx₀ (by rw [hfv, norm_zero]; exact T.radius_pos)]
  intro hEq
  have hnorm : ‖(T.radius⁻¹ • padVec le_rfl (T.fiberVec ⟨x₀.1, hx₀⟩))‖ = 1 :=
    (thomMk_eq_basepoint_iff _).mp hEq
  rw [hfv, map_zero, smul_zero, norm_zero] at hnorm
  exact zero_ne_one hnorm

end SanityChecks

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
