/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinShearHomotopy

/-!
# Stable-Range Equivalence of `Spin` Geometric Bordism Groups

Completes geometric range stability for `spinStructure k N m`:

1. **Codimension-1 injectivity (`spinDoubleStab_injective`):**
   given a `(d + 1)`-bordism `B` between two stabilized `Spin(k, N, 2m + 1)` manifolds
   (`d + 3 ≤ k`, `d + k + 2 ≤ N`), shears the `(d + k)`-th coordinate into the remaining
   `d + k + 1` coordinates via `exists_shear_step_on_compact`, lifts the resulting linear-shear
   Gauss map homotopy via `exists_thetaHomotopy_lift` (constant on both collars), and aligns the
   endpoint via `cycle3SO` to pull back a bordism in `Spin(k, N, 2m + 1)`.
2. **Full `spinStabHom` stabilization (`thetaStabilizeHom_spinStabHom_bijective`):**
   factors `thetaStabilizeHom h2 hN2 hNN' X (spinStabHom k N N' m m' hNN' hmm')` into four
   bijections (`spinMultHom`, `spinDoubleStabHom`, `spinMultHom`, `spinBordismAmbientHom`) for
   all `d : ℕ`, `d + 3 ≤ k`, `d + k + 2 ≤ N`, `N + 1 ≤ N'`, `m ≤ m'`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Topology Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.PontryaginThom SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
  SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section RangeStability

private lemma exists_bordism_shear_vec {d k N m : ℕ} {hN2 : d + k + 2 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold d k N (by omega) (spinStructure k N (2 * m + 1)) X}
    (B : ThetaBordism (by omega : d + (k + 1) + 1 ≤ N + 1)
      (thetaStabilize (spinDoubleStabHom k N m) s)
      (thetaStabilize (spinDoubleStabHom k N m) t))
    (hk : d + 3 ≤ k) :
    ∃ (M₀ : ℝ) (a : EuclideanSpace ℝ (Fin (d + k + 1))),
      0 < M₀ ∧
      (∀ z : B.U, -3 * B.δ / 4 ≤ B.E z (Fin.last (d + (k + 1))) →
        B.E z (Fin.last (d + (k + 1))) ≤ B.L + 3 * B.δ / 4 →
        |B.E z ⟨d + k, by omega⟩| ≤ M₀) ∧
      |a (Fin.last (d + k))| < B.δ / (8 * M₀) ∧
      Set.InjOn (fun z => bordismDropU d k (B.E z) - B.E z ⟨d + k, by omega⟩ • a)
        {z : B.U | -3 * B.δ / 4 ≤ B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) ≤ B.L + 3 * B.δ / 4} ∧
      (∀ z : B.U, -3 * B.δ / 4 ≤ B.E z (Fin.last (d + (k + 1))) →
        B.E z (Fin.last (d + (k + 1))) ≤ B.L + 3 * B.δ / 4 →
        Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1))
          (fun y => bordismDropU d k (B.E y) - B.E y ⟨d + k, by omega⟩ • a) z)) := by
  let τ : B.U → ℝ := fun z => B.E z (Fin.last (d + (k + 1)))
  let u : B.U → ℝ := fun z => B.E z ⟨d + k, by omega⟩
  have hu_sm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ u :=
    (EuclideanSpace.proj (⟨d + k, by omega⟩ : Fin (d + (k + 1) + 1))).contDiff.contMDiff.comp B.E_smooth
  let F : B.U → EuclideanSpace ℝ (Fin (d + k + 1)) := fun z => bordismDropU d k (B.E z)
  have hF_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ F := (bordismDropU d k).contDiff.contMDiff.comp B.E_smooth
  have hFu_inj : Injective (fun z => (F z, u z)) := fun z₁ z₂ h => B.E_inj <| PiLp.ext fun i => by
    have h1 := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
    by_cases hi : i.1 < d + k
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (⟨i.1, hi⟩ : Fin (d + k)).castSucc) h1
      simp only [F, bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearEquiv.coe_coe, snocVec_castSucc] at this
      exact this
    · by_cases hi2 : i.1 = d + k
      · have : i = ⟨d + k, by omega⟩ := Fin.ext hi2; rw [this]; exact h2'
      · have : i = Fin.last (d + (k + 1)) := Fin.ext (by simp; omega); rw [this]
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k))) h1
        simp only [F, bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearEquiv.coe_coe, snocVec_last] at this
        exact this
  have hFu_imm : ∀ z : B.U, ∀ v : TangentSpace (𝓡 (d + 1)) z,
      mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) F z v = 0 → mfderiv (𝓡 (d + 1)) 𝓘(ℝ, ℝ) u z v = 0 → v = 0 := by
    intro z v hFv huv
    have hFd := DFunLike.congr_fun (((bordismDropU d k).hasFDerivAt.hasMFDerivAt.comp z ((B.E_smooth z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) v
    let prU : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) →L[ℝ] ℝ := EuclideanSpace.proj ⟨d + k, by omega⟩
    have hud := DFunLike.congr_fun ((prU.hasFDerivAt.hasMFDerivAt.comp z ((B.E_smooth z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv) v
    let w : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) := mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) B.E z v
    have hDw : bordismDropU d k w = 0 := hFd.symm.trans hFv
    have huw : w ⟨d + k, by omega⟩ = 0 := hud.symm.trans huv
    exact B.E_imm z <| (PiLp.ext fun i => by
      by_cases hi : i.1 < d + k
      · have := congrArg (fun x : EuclideanSpace ℝ (Fin (d + k + 1)) => x (⟨i.1, hi⟩ : Fin (d + k)).castSucc) hDw
        simp only [bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearEquiv.coe_coe, snocVec_castSucc, PiLp.zero_apply] at this
        exact this
      · by_cases hi2 : i.1 = d + k
        · have : i = ⟨d + k, by omega⟩ := Fin.ext hi2; rw [this]; exact huw
        · have : i = Fin.last (d + (k + 1)) := Fin.ext (by simp; omega); rw [this]
          have := congrArg (fun x : EuclideanSpace ℝ (Fin (d + k + 1)) => x (Fin.last (d + k))) hDw
          simp only [bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearEquiv.coe_coe, snocVec_last, PiLp.zero_apply] at this
          exact this).trans (map_zero _).symm
  let K₀ : Set B.U := {z | -3 * B.δ / 4 ≤ τ z ∧ τ z ≤ B.L + 3 * B.δ / 4}
  have hK₀ : IsCompact K₀ := bordism_slab_compact_extended B (by linarith [B.δ_pos]) (by linarith [B.δ_pos]) (by linarith [B.δ_pos]) (by linarith [B.δ_pos])
  obtain ⟨M₀, hM₀_pos, hM₀⟩ : ∃ M₀ > 0, ∀ z ∈ K₀, |u z| ≤ M₀ := by
    by_cases hne : K₀.Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hK₀.exists_isMaxOn hne hu_sm.continuous.abs.continuousOn
      exact ⟨|u z₀| + 1, by positivity, fun z hz => le_trans (hz₀ hz) (by linarith)⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let W_open : Set (EuclideanSpace ℝ (Fin (d + k + 1))) := {a | |a (Fin.last (d + k))| < B.δ / (8 * M₀)}
  obtain ⟨a, haW, ha_inj, ha_imm⟩ := exists_shear_step_on_compact (by omega : 2 * (d + 1) < d + k + 1)
    hK₀ hF_sm hu_sm (hFu_inj.injOn) (fun z _ v h1 h2 => hFu_imm z v h1 h2)
    (W_open := W_open) (isOpen_lt (EuclideanSpace.proj (Fin.last (d + k))).continuous.abs continuous_const)
    ⟨0, by simp [W_open]; exact div_pos B.δ_pos (by positivity)⟩
  exact ⟨M₀, a, hM₀_pos, fun z h1 h2 => hM₀ z ⟨h1, h2⟩, haW, ha_inj, fun z h1 h2 => ha_imm z ⟨h1, h2⟩⟩

private lemma bordism_u_eq_zero_of_collar {d k N m : ℕ} {hN : d + k ≤ N} {hN1 : d + (k + 1) + 1 ≤ N + 1}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold d k N hN (spinStructure k N (2 * m + 1)) X}
    (B : ThetaBordism hN1 (thetaStabilize (spinDoubleStabHom k N m) s) (thetaStabilize (spinDoubleStabHom k N m) t))
    (z : B.U) (hz : B.E z (Fin.last (d + (k + 1))) < B.δ ∨ B.L - B.δ < B.E z (Fin.last (d + (k + 1)))) :
    B.E z ⟨d + k, by omega⟩ = 0 := by
  have hcast : (⟨d + k, by omega⟩ : Fin (d + (k + 1) + 1)) = (Fin.last (d + k)).castSucc := rfl
  rcases hz with hL | hR
  · have hEq := congrArg (fun v : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) => v (Fin.last (d + k)).castSucc)
      (B.leftCollar_E (B.leftCollar.symm ⟨z, hL⟩).1 (B.leftCollar.symm ⟨z, hL⟩).2)
    rw [congrArg Subtype.val (B.leftCollar.apply_symm_apply _), snocVec_castSucc] at hEq
    exact (congrArg (fun i => B.E z i) hcast).trans (hEq.trans (padVec_apply_ge (Nat.le_succ (d + k)) _ (by simp)))
  · have hEq := congrArg (fun v : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) => v (Fin.last (d + k)).castSucc)
      (B.rightCollar_E (B.rightCollar.symm ⟨z, hR⟩).1 (B.rightCollar.symm ⟨z, hR⟩).2)
    rw [congrArg Subtype.val (B.rightCollar.apply_symm_apply _), snocVec_castSucc] at hEq
    exact (congrArg (fun i => B.E z i) hcast).trans (hEq.trans (padVec_apply_ge (Nat.le_succ (d + k)) _ (by simp)))

private lemma shearLr_imm {d k : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) U] [IsManifold (𝓡 (d + 1)) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (d + (k + 1) + 1))}
    (hE_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) ∞ E)
    (hE_imm : ∀ z : U, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E z))
    (a : EuclideanSpace ℝ (Fin (d + k + 1))) (Umid : TopologicalSpace.Opens U)
    (ha_imm : ∀ z : Umid, Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1))
      (fun y => bordismDropU d k (E y) - E y ⟨d + k, by omega⟩ • a) z.1))
    (r : unitInterval) (z : Umid) :
    Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun w : Umid => shearLr d k a r (E w.1)) z) := by
  have hEmid_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) ∞ (fun w : Umid => E w.1) := hE_sm.comp contMDiff_subtype_val
  have hF1_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ (fun y : U => bordismDropU d k (E y) - E y ⟨d + k, by omega⟩ • a) :=
    (contDiff_fst.sub (contDiff_snd.smul (contDiff_const (c := a)))).contMDiff.comp
      (((bordismDropU d k).contDiff.contMDiff.comp hE_sm).prodMk_space
        (((EuclideanSpace.proj (⟨d + k, by omega⟩ : Fin (d + (k + 1) + 1)) :
          EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) →L[ℝ] ℝ).contDiff.contMDiff).comp hE_sm))
  have hcomp : ∀ v, mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun w : Umid => shearLr d k a r (E w.1)) z v =
      shearLr d k a r (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E z.1 v) := fun v => by
    have h1 := ((shearLr d k a r).hasFDerivAt.hasMFDerivAt.comp z ((hEmid_sm z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := mfderiv_comp z ((hE_sm z.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (d + 1)) (n := ∞) z).mdifferentiableAt (by simp))
    rw [mfderiv_opensVal' Umid z] at h2
    exact (DFunLike.congr_fun h1 v).trans (congrArg (shearLr d k a r) (DFunLike.congr_fun h2 v))
  intro v₁ v₂ hv
  by_cases hr1 : (r : ℝ) = 1
  · have hr' : r = 1 := Subtype.ext hr1; subst hr'
    have hF1d : ∀ w, bordismDropU d k (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun y : Umid => shearLr d k a 1 (E y.1)) z w) =
        mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) (fun y => bordismDropU d k (E y) - E y ⟨d + k, by omega⟩ • a) z.1 w := fun w => by
      have h1 := ((bordismDropU d k).hasFDerivAt.hasMFDerivAt.comp z
        ((((shearLr d k a 1).contDiff.contMDiff.comp hEmid_sm) z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      have h2 := mfderiv_comp z ((hF1_sm z.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := 𝓡 (d + 1)) (n := ∞) z).mdifferentiableAt (by simp))
      rw [mfderiv_opensVal' Umid z] at h2
      have heq : (bordismDropU d k ∘ (shearLr d k a 1 ∘ (fun y : Umid => E y.1))) =
          (fun y => bordismDropU d k (E y) - E y ⟨d + k, by omega⟩ • a) ∘ Subtype.val :=
        funext fun y => shearLr_one_drop d k a (E y.1)
      rw [heq] at h1; exact (DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun h2 w)
    exact ha_imm z ((hF1d v₁).symm.trans ((congrArg (bordismDropU d k) hv).trans (hF1d v₂)))
  · have hLr_inj : Injective (shearLr d k a r) := fun w₁ w₂ hw => by
      have hdiff : shearLr d k a r (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      have hu0 : (1 - (r : ℝ)) * (w₁ - w₂) ⟨d + k, by omega⟩ = 0 := by
        have := congrArg (fun x : EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) => x ⟨d + k, by omega⟩) hdiff
        have haU : shearEmbVec d k a ⟨d + k, by omega⟩ = 1 := by simp [shearEmbVec]
        change (w₁ - w₂) ⟨d + k, by omega⟩ - (r : ℝ) * ((w₁ - w₂) ⟨d + k, by omega⟩ * shearEmbVec d k a ⟨d + k, by omega⟩) = 0 at this
        rw [haU] at this; linarith
      have hw_u : (w₁ - w₂) ⟨d + k, by omega⟩ = 0 := (mul_eq_zero.mp hu0).resolve_left (sub_ne_zero.mpr (Ne.symm hr1))
      rw [shearLr_u0 d k a r _ hw_u] at hdiff; exact sub_eq_zero.mp hdiff
    exact hE_imm z.1 (hLr_inj ((hcomp v₁).symm.trans (hv.trans (hcomp v₂))))

private lemma exists_bordism_sheared_lift {d k N m : ℕ} {hN2 : d + k + 2 ≤ N}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold d k N (by omega) (spinStructure k N (2 * m + 1)) X}
    (B : ThetaBordism (by omega : d + (k + 1) + 1 ≤ N + 1)
      (thetaStabilize (spinDoubleStabHom k N m) s) (thetaStabilize (spinDoubleStabHom k N m) t))
    (a : EuclideanSpace ℝ (Fin (d + k + 1)))
    (ha_imm : ∀ z : B.U, -3 * B.δ / 4 ≤ B.E z (Fin.last (d + (k + 1))) →
      B.E z (Fin.last (d + (k + 1))) ≤ B.L + 3 * B.δ / 4 →
      Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1))
        (fun y => bordismDropU d k (B.E y) - B.E y ⟨d + k, by omega⟩ • a) z))
    (U' : TopologicalSpace.Opens B.U)
    (hU'_eq : ∀ z : B.U, z ∈ U' ↔ -B.δ / 2 < B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) < B.L + B.δ / 2)
    (E' : U' → EuclideanSpace ℝ (Fin (d + k + 1)))
    (hE'_eq : ∀ z : U', E' z = bordismDropU d k (B.E z.1) - B.E z.1 ⟨d + k, by omega⟩ • a)
    (hE'_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ E')
    (hE'_imm : ∀ z : U', Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E' z)) :
    ∃ g₁ : C(U', (spinStructure (k + 1) (N + 1) m).B),
      (∀ z : U', (spinStructure (k + 1) (N + 1) m).map
          (SOEquivariantStructure.act (cycle3SO (by omega : d + k + 1 < N)) (g₁ z)) =
        padGr le_rfl (stabilizeGr (bordismNormalGaussMap d (k := k) E' hE'_imm (by omega) z))) ∧
      (∀ z : U', B.E z.1 (Fin.last (d + (k + 1))) < B.δ ∨ B.L - B.δ < B.E z.1 (Fin.last (d + (k + 1))) →
        g₁ z = B.lift.lift z.1) := by
  have hτ_sm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : B.U => B.E z (Fin.last (d + (k + 1)))) :=
    (EuclideanSpace.proj (Fin.last (d + (k + 1)))).contDiff.contMDiff.comp B.E_smooth
  have hLr_cont : Continuous (shearLr d k a) := continuous_const.sub (continuous_subtype_val.smul continuous_const)
  let Umid : TopologicalSpace.Opens B.U := ⟨{z | -3 * B.δ / 4 < B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) < B.L + 3 * B.δ / 4},
    (isOpen_lt continuous_const hτ_sm.continuous).inter (isOpen_lt hτ_sm.continuous continuous_const)⟩
  let Emid : Umid → EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) := fun z => B.E z.1
  have hEmid_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) ∞ Emid := B.E_smooth.comp contMDiff_subtype_val
  have hEmid_imm : ∀ (r : unitInterval) (z : Umid),
      Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun w => shearLr d k a r (Emid w)) z) :=
    fun r z => shearLr_imm B.E_smooth B.E_imm a Umid (fun w => ha_imm w.1 (le_of_lt w.2.1) (le_of_lt w.2.2)) r z
  let K₁ : Set B.U := {z | -B.δ / 2 ≤ B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) ≤ B.L + B.δ / 2}
  have hK₁ : IsCompact K₁ := bordism_slab_compact_extended B (by linarith [B.δ_pos]) (by linarith [B.δ_pos]) (by linarith [B.δ_pos]) (by linarith [B.δ_pos])
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁
  have h34_12 : -3 * B.δ / 4 < -B.δ / 2 := by linarith [B.δ_pos]
  have h12_34 : B.L + B.δ / 2 < B.L + 3 * B.δ / 4 := by linarith [B.δ_pos]
  let inclK : K₁ → Umid := fun z => ⟨z.1, lt_of_lt_of_le h34_12 z.2.1, lt_of_le_of_lt z.2.2 h12_34⟩
  have hinclK : Continuous inclK := Continuous.subtype_mk continuous_subtype_val _
  let P_mid : C(unitInterval × Umid, Grassmannian (k + 1) (N + 1)) :=
    ⟨_, continuous_bordismNormalGaussMap_linear (k := k + 1) hEmid_sm (shearLr d k a) hLr_cont hEmid_imm (by omega)⟩
  let P_hom : C(unitInterval × K₁, Grassmannian (k + 1) (N + 1)) :=
    P_mid.comp ⟨fun p => (p.1, inclK p.2), continuous_fst.prodMk (hinclK.comp continuous_snd)⟩
  have hP0 : ∀ z : K₁, (spinStructure (k + 1) (N + 1) m).map (B.lift.lift z.1) = P_hom (0, z) := fun z => by
    rw [B.lift.map_lift z.1]
    refine bordismNormalGaussMap_eq_of_normalSubspace_eq_het B.E_imm (hEmid_imm 0) (by omega) ?_
    have hLr0 : (fun w : Umid => shearLr d k a 0 (Emid w)) = B.E ∘ Subtype.val := funext fun w => by simp [shearLr, Emid]
    have hcomp := mfderiv_comp (inclK z) ((B.E_smooth z.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (d + 1)) (n := ∞) (inclK z)).mdifferentiableAt (by simp))
    rw [mfderiv_opensVal' Umid (inclK z)] at hcomp
    have hmf_eq : ∀ v, mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun w : Umid => shearLr d k a 0 (Emid w)) (inclK z) v =
        mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) B.E z.1 v := fun v => by rw [hLr0]; exact DFunLike.congr_fun hcomp v
    ext v; simp only [normalSubspace, Submodule.mem_orthogonal, tangentSubspace]
    exact ⟨fun h u ⟨x, hx⟩ => h u ⟨x, (hmf_eq x).symm.trans hx⟩, fun h u ⟨x, hx⟩ => h u ⟨x, (hmf_eq x).trans hx⟩⟩
  obtain ⟨G, _, hGmap, hGconst⟩ := exists_thetaHomotopy_lift (spinStructure (k + 1) (N + 1) m) P_hom
    ⟨fun z : K₁ => B.lift.lift z.1, B.lift.lift.continuous.comp continuous_subtype_val⟩ hP0
  let inclU : U' → Umid := fun z => ⟨z.1, lt_trans h34_12 ((hU'_eq z.1).mp z.2).1, lt_trans ((hU'_eq z.1).mp z.2).2 h12_34⟩
  have hinclU_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + 1)) ∞ inclU := contMDiff_opens_mk contMDiff_subtype_val
  let E₁ : U' → EuclideanSpace ℝ (Fin (d + (k + 1) + 1)) := fun z => shearLr d k a 1 (Emid (inclU z))
  have hE₁_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) ∞ E₁ := ((shearLr d k a 1).contDiff.contMDiff.comp hEmid_sm).comp hinclU_sm
  have hE₁_mf : ∀ (z : U') (v : EuclideanSpace ℝ (Fin (d + 1))),
      mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E₁ z v =
        mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) (fun w : Umid => shearLr d k a 1 (Emid w)) (inclU z) v := fun z v => by
    have hc := mfderiv_comp z ((((shearLr d k a 1).contDiff.contMDiff.comp hEmid_sm) (inclU z)).mdifferentiableAt (by simp))
      ((hinclU_sm z).mdifferentiableAt (by simp))
    rw [mfderiv_opens_incl' inclU hinclU_sm rfl z] at hc
    exact DFunLike.congr_fun hc v
  have hE₁_imm : ∀ z : U', Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + (k + 1) + 1)) E₁ z) := fun z v₁ v₂ hv =>
    hEmid_imm 1 (inclU z) ((hE₁_mf z v₁).symm.trans (hv.trans (hE₁_mf z v₂)))
  let C3 := cycle3SO (by omega : d + k + 1 < N)
  have halign : ∀ w : U', C3.1 *ᵥ padVec (by omega : d + (k + 1) + 1 ≤ N + 1) (E₁ w) =
      (padVec (by omega : d + k + 1 ≤ N + 1) (E' w) : Fin (N + 1) → ℝ) := fun w => funext fun i => by
    rw [cycle3SO_mulVec (by omega : d + k + 1 < N)]
    have hdrop := shearLr_one_drop d k a (B.E w.1); have hu0 := shearLr_one_last_u d k a (B.E w.1)
    by_cases hi1 : i.1 = d + k
    · rw [if_pos hi1, padVec_apply_lt (by omega : d + (k + 1) + 1 ≤ N + 1) _ (by dsimp; omega),
        padVec_apply_lt (by omega : d + k + 1 ≤ N + 1) _ (by omega)]
      have hlast1 : (⟨d + k + 1, by omega⟩ : Fin (d + (k + 1) + 1)) = Fin.last (d + (k + 1)) := Fin.ext (by simp; omega)
      have hlast2 : (⟨i.1, by omega⟩ : Fin (d + k + 1)) = Fin.last (d + k) := Fin.ext hi1
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (Fin.last (d + k))) hdrop
      rw [hlast1, hlast2]
      simpa [hE'_eq w, E₁, bordismDropU, snocVec_last, Emid, inclU] using this
    · by_cases hi2 : i.1 = d + k + 1
      · rw [if_neg hi1, if_pos hi2, padVec_apply_ge (by omega : d + (k + 1) + 1 ≤ N + 1) _ (by simp; omega),
          padVec_apply_ge (by omega : d + k + 1 ≤ N + 1) _ (by omega)]
      · by_cases hi3 : i.1 = N
        · rw [if_neg hi1, if_neg hi2, if_pos hi3, padVec_apply_lt (by omega : d + (k + 1) + 1 ≤ N + 1) _ (by dsimp; omega),
            padVec_apply_ge (by omega : d + k + 1 ≤ N + 1) _ (by omega)]; exact hu0
        · rw [if_neg hi1, if_neg hi2, if_neg hi3]
          by_cases hi4 : i.1 < d + k
          · rw [padVec_apply_lt (by omega : d + (k + 1) + 1 ≤ N + 1) _ (by omega),
              padVec_apply_lt (by omega : d + k + 1 ≤ N + 1) _ (by omega)]
            have hcs : (⟨i.1, by omega⟩ : Fin (d + k + 1)) = (⟨i.1, hi4⟩ : Fin (d + k)).castSucc := rfl
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (d + k + 1)) => v (⟨i.1, hi4⟩ : Fin (d + k)).castSucc) hdrop
            simp only [bordismDropU, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
              ContinuousLinearEquiv.coe_coe, snocVec_castSucc, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at this
            rw [hE'_eq w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcs, bordismDropU,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
              snocVec_castSucc]
            exact this
          · rw [padVec_apply_ge (by omega : d + (k + 1) + 1 ≤ N + 1) _ (by omega),
              padVec_apply_ge (by omega : d + k + 1 ≤ N + 1) _ (by omega)]
  refine ⟨⟨fun z => G (1, ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩),
      G.continuous.comp (continuous_const.prodMk (Continuous.subtype_mk continuous_subtype_val _))⟩, ?_, ?_⟩
  · intro z
    dsimp only [ContinuousMap.coe_mk]
    rw [SOEquivariantStructure.map_act, hGmap 1 ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩]
    have hP1_eq : P_hom (1, ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩) =
        bordismNormalGaussMap d (k := k + 1) E₁ hE₁_imm (by omega) z := by
      have hincl_eq : inclK ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩ = inclU z := Subtype.ext rfl
      change bordismNormalGaussMap d (k := k + 1) (fun w => shearLr d k a 1 (Emid w)) (hEmid_imm 1) (by omega)
          (inclK ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩) = _
      rw [hincl_eq]
      refine bordismNormalGaussMap_eq_of_normalSubspace_eq_het (hEmid_imm 1) hE₁_imm (by omega) ?_
      ext v; simp only [normalSubspace, Submodule.mem_orthogonal, tangentSubspace]
      exact ⟨fun h u ⟨x, hx⟩ => h u ⟨x, (hE₁_mf z x).symm.trans hx⟩, fun h u ⟨x, hx⟩ => h u ⟨x, (hE₁_mf z x).trans hx⟩⟩
    rw [hP1_eq]; exact cycle3SO_smul_bordismNormalGaussMap_linear hN2 hE₁_sm hE₁_imm hE'_sm hE'_imm halign z
  · intro z hz
    exact hGconst ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩
      (fun r => bordismNormalGaussMap_eq_of_normalSubspace_eq_het (hEmid_imm r) (hEmid_imm 0) (by omega) <| by
        have hopen : IsOpen {w : Umid | B.E w.1 (Fin.last (d + (k + 1))) < B.δ ∨ B.L - B.δ < B.E w.1 (Fin.last (d + (k + 1)))} :=
          (isOpen_lt (hτ_sm.continuous.comp continuous_subtype_val) continuous_const).union
            (isOpen_lt continuous_const (hτ_sm.continuous.comp continuous_subtype_val))
        have hev : (fun w : Umid => shearLr d k a r (Emid w)) =ᶠ[𝓝 (inclK ⟨z.1, le_of_lt ((hU'_eq z.1).mp z.2).1, le_of_lt ((hU'_eq z.1).mp z.2).2⟩)] (fun w : Umid => shearLr d k a 0 (Emid w)) :=
          Filter.Eventually.mono (hopen.mem_nhds hz) fun w hw => by
            dsimp only
            rw [shearLr_u0 d k a r (Emid w) (bordism_u_eq_zero_of_collar B w.1 hw),
              shearLr_u0 d k a 0 (Emid w) (bordism_u_eq_zero_of_collar B w.1 hw)]
        change normalSubspace (d + 1) (fun w : Umid => shearLr d k a r (Emid w)) (inclK _) =
          normalSubspace (d + 1) (fun w : Umid => shearLr d k a 0 (Emid w)) (inclK _)
        simp only [normalSubspace, tangentSubspace, hev.mfderiv_eq]) 1

private lemma sheared_bordism_tau_props {d k N m : ℕ} {hN : d + k ≤ N} {hN1 : d + (k + 1) + 1 ≤ N + 1}
    {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold d k N hN (spinStructure k N (2 * m + 1)) X}
    (B : ThetaBordism hN1 (thetaStabilize (spinDoubleStabHom k N m) s) (thetaStabilize (spinDoubleStabHom k N m) t))
    {M₀ : ℝ} (hM₀_pos : 0 < M₀) (a : EuclideanSpace ℝ (Fin (d + k + 1)))
    (hM₀ : ∀ z : B.U, -3 * B.δ / 4 ≤ B.E z (Fin.last (d + (k + 1))) → B.E z (Fin.last (d + (k + 1))) ≤ B.L + 3 * B.δ / 4 → |B.E z ⟨d + k, by omega⟩| ≤ M₀)
    (haW : |a (Fin.last (d + k))| < B.δ / (8 * M₀)) {U' : TopologicalSpace.Opens B.U}
    (hU' : ∀ z : B.U, z ∈ U' ↔ -B.δ / 2 < B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) < B.L + B.δ / 2)
    (E' : U' → EuclideanSpace ℝ (Fin (d + k + 1)))
    (hE' : ∀ z : U', E' z = bordismDropU d k (B.E z.1) - B.E z.1 ⟨d + k, by omega⟩ • a) :
    (∀ z : U', E' z (Fin.last (d + k)) < B.δ / 2 ↔ B.E z.1 (Fin.last (d + (k + 1))) < B.δ / 2) ∧
    (∀ z : U', B.L - B.δ / 2 < E' z (Fin.last (d + k)) ↔ B.L - B.δ / 2 < B.E z.1 (Fin.last (d + (k + 1)))) ∧
    (∀ z : U', -(B.δ / 2) < E' z (Fin.last (d + k)) ∧ E' z (Fin.last (d + k)) < B.L + B.δ / 2) ∧
    IsCompact {z : U' | 0 ≤ E' z (Fin.last (d + k)) ∧ E' z (Fin.last (d + k)) ≤ B.L} := by
  have h34_12 : -3 * B.δ / 4 ≤ -B.δ / 2 := by linarith only [B.δ_pos]
  have h12_34 : B.L + B.δ / 2 ≤ B.L + 3 * B.δ / 4 := by linarith only [B.δ_pos]
  have hτ'_eq : ∀ z : U', E' z (Fin.last (d + k)) = B.E z.1 (Fin.last (d + (k + 1))) - B.E z.1 ⟨d + k, by omega⟩ * a (Fin.last (d + k)) := fun z => by
    rw [hE' z]; change (bordismDropU d k (B.E z.1)) (Fin.last (d + k)) - B.E z.1 ⟨d + k, by omega⟩ * a (Fin.last (d + k)) = _; simp [bordismDropU, snocVec_last]
  have hτ'_diff : ∀ z : U', |E' z (Fin.last (d + k)) - B.E z.1 (Fin.last (d + (k + 1)))| ≤ B.δ / 8 := fun z => by
    rw [hτ'_eq, sub_sub_cancel_left, abs_neg, abs_mul]; have hz := (hU' z.1).mp z.2
    have huM : |B.E z.1 ⟨d + k, by omega⟩| ≤ M₀ := hM₀ z.1 (le_trans h34_12 (le_of_lt hz.1)) (le_trans (le_of_lt hz.2) h12_34)
    calc |B.E z.1 ⟨d + k, by omega⟩| * |a (Fin.last (d + k))| ≤ M₀ * (B.δ / (8 * M₀)) := mul_le_mul huM haW.le (abs_nonneg _) hM₀_pos.le
      _ = B.δ / 8 := by field_simp [hM₀_pos.ne']
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · by_cases hL : B.E z.1 (Fin.last (d + (k + 1))) < B.δ
    · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inl hL), zero_mul, sub_zero]
    · by_cases hR : B.L - B.δ < B.E z.1 (Fin.last (d + (k + 1)))
      · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inr hR), zero_mul, sub_zero]
      · have hd := (abs_le.mp (hτ'_diff z)).1; have hge := not_lt.mp hL
        exact iff_of_false (not_lt.mpr (by linarith only [hd, hge, B.δ_pos])) (not_lt.mpr (by linarith only [hge, B.δ_pos]))
  · by_cases hL : B.E z.1 (Fin.last (d + (k + 1))) < B.δ
    · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inl hL), zero_mul, sub_zero]
    · by_cases hR : B.L - B.δ < B.E z.1 (Fin.last (d + (k + 1)))
      · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inr hR), zero_mul, sub_zero]
      · have hd := (abs_le.mp (hτ'_diff z)).2; have hle := not_lt.mp hR
        exact iff_of_false (not_lt.mpr (by linarith only [hd, hle, B.δ_pos])) (not_lt.mpr (by linarith only [hle, B.δ_pos]))
  · have hz := (hU' z.1).mp z.2
    by_cases hL : B.E z.1 (Fin.last (d + (k + 1))) < B.δ
    · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inl hL), zero_mul, sub_zero]; exact ⟨by rw [← neg_div]; exact hz.1, hz.2⟩
    · by_cases hR : B.L - B.δ < B.E z.1 (Fin.last (d + (k + 1)))
      · rw [hτ'_eq, bordism_u_eq_zero_of_collar B z.1 (Or.inr hR), zero_mul, sub_zero]; exact ⟨by rw [← neg_div]; exact hz.1, hz.2⟩
      · have hd := abs_le.mp (hτ'_diff z); have h1 := not_lt.mp hL; have h2' := not_lt.mp hR
        exact ⟨by linarith only [hd.1, h1, B.δ_pos], by linarith only [hd.2, h2', B.δ_pos]⟩
  · refine (Topology.IsInducing.subtypeVal.isCompact_iff).mpr ?_; convert B.slab_compact using 1
    ext z; simp only [mem_image, Subtype.exists]
    refine ⟨fun ⟨w, hwU, ⟨h0, hL⟩, hw⟩ => hw ▸ ⟨by by_contra hlt; have hlt' := lt_of_not_ge hlt; rw [hτ'_eq ⟨w, hwU⟩, bordism_u_eq_zero_of_collar B w (Or.inl (lt_trans hlt' B.δ_pos)), zero_mul, sub_zero] at h0; exact not_lt.mpr h0 hlt',
      by by_contra hlt; have hlt' := lt_of_not_ge hlt; rw [hτ'_eq ⟨w, hwU⟩, bordism_u_eq_zero_of_collar B w (Or.inr (lt_trans (by linarith only [B.δ_pos]) hlt')), zero_mul, sub_zero] at hL; exact not_lt.mpr hL hlt'⟩,
      fun ⟨h0, hL⟩ => ?_⟩
    have hzU : z ∈ U' := (hU' z).mpr ⟨lt_of_lt_of_le (by linarith only [B.δ_pos]) h0, lt_of_le_of_lt hL (by linarith only [B.δ_pos])⟩
    refine ⟨z, hzU, ?_, rfl⟩; change 0 ≤ E' ⟨z, hzU⟩ (Fin.last (d + k)) ∧ E' ⟨z, hzU⟩ (Fin.last (d + k)) ≤ B.L
    by_cases h1 : B.E z (Fin.last (d + (k + 1))) < B.δ
    · rw [hτ'_eq ⟨z, hzU⟩, bordism_u_eq_zero_of_collar B z (Or.inl h1), zero_mul, sub_zero]; exact ⟨h0, hL⟩
    · by_cases h2 : B.L - B.δ < B.E z (Fin.last (d + (k + 1)))
      · rw [hτ'_eq ⟨z, hzU⟩, bordism_u_eq_zero_of_collar B z (Or.inr h2), zero_mul, sub_zero]; exact ⟨h0, hL⟩
      · have hd := abs_le.mp (hτ'_diff ⟨z, hzU⟩); have h1' := not_lt.mp h1; have h2' := not_lt.mp h2
        exact ⟨by linarith only [hd.1, h1', B.δ_pos], by linarith only [hd.2, h2', B.δ_pos]⟩

/-- Injectivity of `thetaStabilizeHom` along `spinDoubleStabHom` for `d + 3 ≤ k`, `d + k + 2 ≤ N`. -/
theorem spinDoubleStab_injective {d k N m : ℕ} (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N)
    (hk : d + 3 ≤ k) (X : Type*) [TopologicalSpace X] :
    Injective (thetaStabilizeHom h2 hN2 le_rfl X (spinDoubleStabHom k N m)) := by
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun s t hab' => ?_) hab
  change thetaStabilizeHom h2 hN2 le_rfl X (spinDoubleStabHom k N m) (ThetaBordismGroup.mk s) =
    thetaStabilizeHom h2 hN2 le_rfl X (spinDoubleStabHom k N m) (ThetaBordismGroup.mk t) at hab'
  rw [thetaStabilizeHom_mk, thetaStabilizeHom_mk] at hab'
  obtain ⟨B⟩ := ThetaBordismGroup.exact hab'
  have hτ_sm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : B.U => B.E z (Fin.last (d + (k + 1)))) :=
    (EuclideanSpace.proj (Fin.last (d + (k + 1)))).contDiff.contMDiff.comp B.E_smooth
  have hu_sm : ContMDiff (𝓡 (d + 1)) 𝓘(ℝ, ℝ) ∞ (fun z : B.U => B.E z ⟨d + k, by omega⟩) :=
    (EuclideanSpace.proj (⟨d + k, by omega⟩ : Fin (d + (k + 1) + 1))).contDiff.contMDiff.comp B.E_smooth
  have hF_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ (fun z => bordismDropU d k (B.E z)) :=
    (bordismDropU d k).contDiff.contMDiff.comp B.E_smooth
  obtain ⟨M₀, a, hM₀_pos, hM₀, haW, ha_inj, ha_imm⟩ := exists_bordism_shear_vec (hN2 := hN2) B hk
  have h34_12 : -3 * B.δ / 4 ≤ -B.δ / 2 := by linarith only [B.δ_pos]
  have h12_34 : B.L + B.δ / 2 ≤ B.L + 3 * B.δ / 4 := by linarith only [B.δ_pos]
  let U' : TopologicalSpace.Opens B.U := ⟨{z | -B.δ / 2 < B.E z (Fin.last (d + (k + 1))) ∧ B.E z (Fin.last (d + (k + 1))) < B.L + B.δ / 2},
    (isOpen_lt continuous_const hτ_sm.continuous).inter (isOpen_lt hτ_sm.continuous continuous_const)⟩
  let E' : U' → EuclideanSpace ℝ (Fin (d + k + 1)) := fun z => bordismDropU d k (B.E z.1) - B.E z.1 ⟨d + k, by omega⟩ • a
  have hE'_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ E' :=
    ((contDiff_fst.sub (contDiff_snd.smul contDiff_const)).contMDiff.comp (hF_sm.prodMk_space hu_sm)).comp contMDiff_subtype_val
  have hE'_inj : Injective E' := fun z₁ z₂ h => Subtype.ext <|
    ha_inj ⟨le_trans h34_12 (le_of_lt z₁.2.1), le_trans (le_of_lt z₁.2.2) h12_34⟩
      ⟨le_trans h34_12 (le_of_lt z₂.2.1), le_trans (le_of_lt z₂.2.2) h12_34⟩ h
  have hE'_imm : ∀ z : U', Injective (mfderiv (𝓡 (d + 1)) (𝓡 (d + k + 1)) E' z) := fun z v₁ v₂ hv => by
    have hE0_sm : ContMDiff (𝓡 (d + 1)) (𝓡 (d + k + 1)) ∞ (fun y : B.U => bordismDropU d k (B.E y) - B.E y ⟨d + k, by omega⟩ • a) :=
      (contDiff_fst.sub (contDiff_snd.smul (contDiff_const (c := a)))).contMDiff.comp (hF_sm.prodMk_space hu_sm)
    have hc := mfderiv_comp z ((hE0_sm z.1).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 (d + 1)) (n := ∞) z).mdifferentiableAt (by simp))
    rw [mfderiv_opensVal' U' z] at hc
    exact ha_imm z.1 (le_trans h34_12 (le_of_lt z.2.1)) (le_trans (le_of_lt z.2.2) h12_34)
      ((DFunLike.congr_fun hc v₁).symm.trans (hv.trans (DFunLike.congr_fun hc v₂)))
  obtain ⟨g₁, hg₁_map, hg₁_collar⟩ := exists_bordism_sheared_lift (hN2 := hN2) B a ha_imm U' (fun _ => Iff.rfl) E' (fun _ => rfl) hE'_sm hE'_imm
  obtain ⟨hτ'_lt_iff, hτ'_gt_iff, hτ'_bounds, hslab_cmp⟩ :=
    sheared_bordism_tau_props B hM₀_pos a hM₀ haW (fun _ => Iff.rfl) E' (fun _ => rfl)
  let C3 := cycle3SO (by omega : d + k + 1 < N)
  let eD := (spinDoubleStabHom_isClosedEmbedding k N m).isEmbedding.toHomeomorph
  have hmem' : ∀ z : U', SOEquivariantStructure.act C3 (g₁ z) ∈ Set.range (spinDoubleStabHom k N m).toFun := fun z =>
    (mem_range_spinDoubleStabHom_iff (by omega) _).mpr <| by
      rw [hg₁_map z]; exact padGr_stabilizeGr_last _
  let JL' : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-(B.δ / 2)) (B.δ / 2), isOpen_Ioo⟩
  let JR' : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (B.L - B.δ / 2) (B.L + B.δ / 2), isOpen_Ioo⟩
  let WL' : TopologicalSpace.Opens U' := ⟨{z : U' | E' z (Fin.last (d + k)) < B.δ / 2},
    isOpen_lt ((EuclideanSpace.proj (Fin.last (d + k))).continuous.comp hE'_sm.continuous) continuous_const⟩
  let WR' : TopologicalSpace.Opens U' := ⟨{z : U' | B.L - B.δ / 2 < E' z (Fin.last (d + k))},
    isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (d + k))).continuous.comp hE'_sm.continuous)⟩
  have hJL_sub : ∀ r : JL', r.1 ∈ Set.Ioo (-B.δ) B.δ := fun r => ⟨by linarith only [r.2.1, B.δ_pos], by linarith only [r.2.2, B.δ_pos]⟩
  have hJR_sub : ∀ r : JR', r.1 ∈ Set.Ioo (B.L - B.δ) (B.L + B.δ) := fun r => ⟨by linarith only [r.2.1, B.δ_pos], by linarith only [r.2.2, B.δ_pos]⟩
  have hJL_E : ∀ (x : (thetaStabilize (spinDoubleStabHom k N m) s).M) (r : JL'),
      B.E (B.leftCollar (x, (⟨r.1, hJL_sub r⟩ : (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)))).1
        (Fin.last (d + (k + 1))) = r.1 := fun x r =>
    (congrArg (fun v => v (Fin.last (d + (k + 1)))) (B.leftCollar_E x ⟨r.1, hJL_sub r⟩)).trans (snocVec_last _ _)
  have hJR_E : ∀ (y : (thetaStabilize (spinDoubleStabHom k N m) t).M) (r : JR'),
      B.E (B.rightCollar (y, (⟨r.1, hJR_sub r⟩ : (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)))).1
        (Fin.last (d + (k + 1))) = r.1 := fun y r =>
    (congrArg (fun v => v (Fin.last (d + (k + 1)))) (B.rightCollar_E y ⟨r.1, hJR_sub r⟩)).trans (snocVec_last _ _)
  let leftCollar' : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (s.M × JL') WL' ∞ :=
    restrictBordismCollar B.leftCollar hJL_sub (fun z => lt_trans ((hτ'_lt_iff z.1).mp z.2) (by linarith only [B.δ_pos]))
      (fun p => ⟨(hJL_E p.1 p.2).symm ▸ (by linarith only [p.2.2.1] : -B.δ / 2 < p.2.1),
        (hJL_E p.1 p.2).symm ▸ (by linarith only [p.2.2.2, B.δ_lt, B.δ_pos] : p.2.1 < B.L + B.δ / 2)⟩)
      (fun p => by
        change E' _ (Fin.last (d + k)) < B.δ / 2; rw [hτ'_lt_iff]
        exact (hJL_E p.1 p.2).symm ▸ p.2.2.2)
      (fun z => by
        have hE : B.E z.1.1 (Fin.last (d + (k + 1))) =
            (B.leftCollar.symm ⟨z.1.1, lt_trans ((hτ'_lt_iff z.1).mp z.2) (by linarith only [B.δ_pos])⟩).2.1 := by
          set p := B.leftCollar.symm ⟨z.1.1, lt_trans ((hτ'_lt_iff z.1).mp z.2) (by linarith only [B.δ_pos])⟩
          have := congrArg (fun v => v (Fin.last (d + (k + 1)))) (B.leftCollar_E p.1 p.2)
          rw [congrArg Subtype.val (B.leftCollar.apply_symm_apply _), snocVec_last] at this; exact this
        exact ⟨hE ▸ (show -(B.δ / 2) < B.E z.1.1 (Fin.last (d + (k + 1))) from by rw [← neg_div]; exact z.1.2.1),
          hE ▸ (hτ'_lt_iff z.1).mp z.2⟩)
  let rightCollar' : Diffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) (t.M × JR') WR' ∞ :=
    restrictBordismCollar B.rightCollar hJR_sub (fun z => lt_trans (by linarith only [B.δ_pos]) ((hτ'_gt_iff z.1).mp z.2))
      (fun p => ⟨(hJR_E p.1 p.2).symm ▸ (by linarith only [p.2.2.1, B.δ_lt, B.δ_pos] : -B.δ / 2 < p.2.1),
        (hJR_E p.1 p.2).symm ▸ p.2.2.2⟩)
      (fun p => by
        change B.L - B.δ / 2 < E' _ (Fin.last (d + k)); rw [hτ'_gt_iff]
        exact (hJR_E p.1 p.2).symm ▸ p.2.2.1)
      (fun z => by
        have hE : B.E z.1.1 (Fin.last (d + (k + 1))) =
            (B.rightCollar.symm ⟨z.1.1, lt_trans (by linarith only [B.δ_pos]) ((hτ'_gt_iff z.1).mp z.2)⟩).2.1 := by
          set p := B.rightCollar.symm ⟨z.1.1, lt_trans (by linarith only [B.δ_pos]) ((hτ'_gt_iff z.1).mp z.2)⟩
          have := congrArg (fun v => v (Fin.last (d + (k + 1)))) (B.rightCollar_E p.1 p.2)
          rw [congrArg Subtype.val (B.rightCollar.apply_symm_apply _), snocVec_last] at this; exact this
        exact ⟨hE ▸ (hτ'_gt_iff z.1).mp z.2, hE ▸ z.1.2.2⟩)
  have hleft_val : ∀ (x : s.M) (r : JL'), (leftCollar' (x, r)).1.1 = (B.leftCollar (x, ⟨r.1, hJL_sub r⟩)).1 := fun _ _ => rfl
  have hright_val : ∀ (y : t.M) (r : JR'), (rightCollar' (y, r)).1.1 = (B.rightCollar (y, ⟨r.1, hJR_sub r⟩)).1 := fun _ _ => rfl
  refine ThetaBordismGroup.sound ⟨{
    L := B.L, L_pos := B.L_pos, δ := B.δ / 2, δ_pos := half_pos B.δ_pos, δ_lt := by linarith only [B.δ_lt, B.δ_pos]
    U := U', E := E', E_smooth := hE'_sm, E_inj := hE'_inj, E_imm := hE'_imm
    tau_bounds := hτ'_bounds, slab_compact := hslab_cmp
    leftCollar := leftCollar', rightCollar := rightCollar'
    leftCollar_E := fun x r => by
      have hE := B.leftCollar_E x ⟨r.1, hJL_sub r⟩
      have hτL : B.E (leftCollar' (x, r)).1.1 (Fin.last (d + (k + 1))) < B.δ := by
        rw [hleft_val, hE, snocVec_last]; exact lt_trans r.2.2 (by linarith only [B.δ_pos])
      change bordismDropU d k (B.E (leftCollar' (x, r)).1.1) - B.E (leftCollar' (x, r)).1.1 ⟨d + k, by omega⟩ • a = snocVec (d + k) (s.e x, r.1)
      rw [bordism_u_eq_zero_of_collar B _ (Or.inl hτL), zero_smul, sub_zero, hleft_val]; dsimp only [bordismDropU]; rw [hE]
      exact PiLp.ext fun i => Fin.lastCases (by simp [snocVec_last]) (fun j => by
        have h1 : (⟨j.1, by omega⟩ : Fin (d + (k + 1) + 1)) = (⟨j.1, by omega⟩ : Fin (d + (k + 1))).castSucc := rfl
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
          snocVec_castSucc, projVec]
        change (snocVec (d + (k + 1)) ((thetaStabilize (spinDoubleStabHom k N m) s).e x, r.1)) ⟨j.1, by omega⟩ = (s.e x) j
        rw [h1, snocVec_castSucc]; exact padVec_apply_lt (Nat.le_succ (d + k)) (s.e x) j.2) i
    rightCollar_E := fun y r => by
      have hE := B.rightCollar_E y ⟨r.1, hJR_sub r⟩
      have hτR : B.L - B.δ < B.E (rightCollar' (y, r)).1.1 (Fin.last (d + (k + 1))) := by
        rw [hright_val, hE, snocVec_last]; exact lt_trans (by linarith only [B.δ_pos]) r.2.1
      change bordismDropU d k (B.E (rightCollar' (y, r)).1.1) - B.E (rightCollar' (y, r)).1.1 ⟨d + k, by omega⟩ • a = snocVec (d + k) (t.e y, r.1)
      rw [bordism_u_eq_zero_of_collar B _ (Or.inr hτR), zero_smul, sub_zero, hright_val]; dsimp only [bordismDropU]; rw [hE]
      exact PiLp.ext fun i => Fin.lastCases (by simp [snocVec_last]) (fun j => by
        have h1 : (⟨j.1, by omega⟩ : Fin (d + (k + 1) + 1)) = (⟨j.1, by omega⟩ : Fin (d + (k + 1))).castSucc := rfl
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
          snocVec_castSucc, projVec]
        change (snocVec (d + (k + 1)) ((thetaStabilize (spinDoubleStabHom k N m) t).e y, r.1)) ⟨j.1, by omega⟩ = (t.e y) j
        rw [h1, snocVec_castSucc]; exact padVec_apply_lt (Nat.le_succ (d + k)) (t.e y) j.2) i
    F := B.F.comp ⟨Subtype.val, continuous_subtype_val⟩
    leftCollar_F := fun x r => B.leftCollar_F x ⟨r.1, hJL_sub r⟩
    rightCollar_F := fun y r => B.rightCollar_F y ⟨r.1, hJR_sub r⟩
    lift := ⟨⟨fun z => eD.symm ⟨SOEquivariantStructure.act C3 (g₁ z), hmem' z⟩,
        eD.symm.continuous.comp (Continuous.subtype_mk (SOEquivariantStructure.continuous_act.comp
          (continuous_const.prodMk g₁.continuous)) _)⟩,
      fun z => padStabGr_injective <| ((spinDoubleStabHom k N m).map_comp _).symm.trans <|
        (congrArg (spinStructure (k + 1) (N + 1) m).map (congrArg Subtype.val (eD.apply_symm_apply _))).trans (hg₁_map z)⟩
    leftCollar_lift := fun x r => (spinDoubleStabHom_isClosedEmbedding k N m).injective <|
      (congrArg Subtype.val (eD.apply_symm_apply _)).trans <| by
        dsimp only
        have hτL : B.E (leftCollar' (x, r)).1.1 (Fin.last (d + (k + 1))) < B.δ := by
          rw [hleft_val, B.leftCollar_E x ⟨r.1, hJL_sub r⟩, snocVec_last]; exact lt_trans r.2.2 (by linarith only [B.δ_pos])
        rw [hg₁_collar (leftCollar' (x, r)).1 (Or.inl hτL), hleft_val, B.leftCollar_lift x ⟨r.1, hJL_sub r⟩]
        exact act_cycle3SO_stabSwapRot_stabilize hN2 (s.lift.lift x) fun i hi => by
          rw [s.lift.map_lift x]; exact normalGaussMap_entry_eq_zero_of_ge s.e_imm (by omega) x hi i
    rightCollar_lift := fun y r => (spinDoubleStabHom_isClosedEmbedding k N m).injective <|
      (congrArg Subtype.val (eD.apply_symm_apply _)).trans <| by
        dsimp only
        have hτR : B.L - B.δ < B.E (rightCollar' (y, r)).1.1 (Fin.last (d + (k + 1))) := by
          rw [hright_val, B.rightCollar_E y ⟨r.1, hJR_sub r⟩, snocVec_last]; exact lt_trans (by linarith only [B.δ_pos]) r.2.1
        rw [hg₁_collar (rightCollar' (y, r)).1 (Or.inr hτR), hright_val, B.rightCollar_lift y ⟨r.1, hJR_sub r⟩]
        exact act_cycle3SO_stabSwapRot_stabilize hN2 (t.lift.lift y) fun i hi => by
          rw [t.lift.map_lift y]; exact normalGaussMap_entry_eq_zero_of_ge t.e_imm (by omega) y hi i }⟩

/-- **Main geometric stabilization theorem for `Spin` bordism:** for `d + 3 ≤ k`, `d + k + 2 ≤ N`,
`N + 1 ≤ N'`, and `m ≤ m'`, the codimension-1 stabilization homomorphism along `spinStabHom` is
bijective. -/
theorem thetaStabilizeHom_spinStabHom_bijective {d k N N' m m' : ℕ}
    (h2 : 2 ≤ d + k) (hN2 : d + k + 2 ≤ N) (hNN' : N + 1 ≤ N') (hmm' : m ≤ m')
    (hk : d + 3 ≤ k) (X : Type*) [TopologicalSpace X] :
    Bijective (thetaStabilizeHom h2 hN2 hNN' X (spinStabHom k N N' m m' hNN' hmm')) := by
  have hdim_k : d + 1 < (m + 1) * 2 ^ k := by
    have h1 : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
    have h2' : 2 ^ (d + 3) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have h3 : 2 ^ k ≤ (m + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdim_k1 : d + 1 < (m + 1) * 2 ^ (k + 1) := by
    have : (m + 1) * 2 ^ k ≤ (m + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
    omega
  let f1 := ThetaBordismGroup.changeStructure (n := d) (k := k) (N := N) (h2 := h2) (hN2 := hN2) (X := X)
    (spinMultHom k N (by omega : m ≤ 2 * m + 1))
  let f2 := thetaStabilizeHom (n := d) (k := k) (N := N) (N' := N + 1) h2 hN2 le_rfl X (spinDoubleStabHom k N m)
  let f3 := ThetaBordismGroup.changeStructure (n := d) (k := k + 1) (N := N + 1) (h2 := by omega) (hN2 := by omega) (X := X)
    (spinMultHom (k + 1) (N + 1) hmm')
  let f4 := spinBordismAmbientHom (d := d) (k := k + 1) (N := N + 1) (N' := N') (m := m') (by omega) (by omega) hNN' X
  have hbij : Bijective (f4 ∘ f3 ∘ f2 ∘ f1) :=
    (spinBordismAmbient_bijective (by omega) (by omega) hNN' X).comp <|
      (spinBordismMult_bijective (by omega) (by omega) hmm' hdim_k1 X).comp <|
        (show Bijective f2 from ⟨spinDoubleStab_injective h2 hN2 hk X, spinDoubleStab_surjective h2 hN2 hk X⟩).comp
          (spinBordismMult_bijective h2 hN2 (by omega) hdim_k X)
  have heq : (thetaStabilizeHom h2 hN2 hNN' X (spinStabHom k N N' m m' hNN' hmm') : _ → _) = f4 ∘ f3 ∘ f2 ∘ f1 := by
    funext a; refine Quotient.inductionOn a fun s => ?_
    change thetaStabilizeHom h2 hN2 hNN' X (spinStabHom k N N' m m' hNN' hmm') (ThetaBordismGroup.mk s) =
      f4 (f3 (f2 (f1 (ThetaBordismGroup.mk s))))
    rw [thetaStabilizeHom_mk]
    change ThetaBordismGroup.mk (thetaStabilize (spinStabHom k N N' m m' hNN' hmm') s) =
      f4 (f3 (thetaStabilizeHom h2 hN2 le_rfl X (spinDoubleStabHom k N m) (ThetaBordismGroup.mk (s.changeStructure _))))
    rw [thetaStabilizeHom_mk]
    refine ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega) (Diffeomorph.refl (𝓡 d) s.M ∞)
      (fun _ => rfl) (fun _ => rfl) fun x => ?_⟩
    change padSpinB hNN' ((spinMultHom (k + 1) (N + 1) hmm').toFun
        (SOEquivariantStructure.act (stabSwapRot (by omega : d + k ≤ N) le_rfl)
          ((spinDoubleStabHom k N m).toFun ((spinMultHom k N (by omega)).toFun (s.lift.lift x))))) =
      SOEquivariantStructure.act (stabSwapRot (by omega : d + k ≤ N) hNN')
        ((spinStabHom k N N' m m' hNN' hmm').toFun (s.lift.lift x))
    generalize s.lift.lift x = bx
    induction bx using Quotient.inductionOn' with | h p =>
    refine (congrArg (Quotient.mk _) (principalTotalEquivProd.injective (Prod.ext (Subtype.ext ?_) ?_))).symm
    · ext i a
      change ((stabSwapRot (by omega : d + k ≤ N) hNN').1 * (stabilizeStiefel hNN' p.frame).1) i a =
        (padStiefel hNN' (stiefelLeftMul (stabSwapRot (by omega : d + k ≤ N) le_rfl) (stabilizeStiefel le_rfl p.frame))).1 i a
      let v : EuclideanSpace ℝ (Fin N') := (EuclideanSpace.equiv (Fin N') ℝ).symm fun j => (stabilizeStiefel hNN' p.frame).1 j a
      let v0 : EuclideanSpace ℝ (Fin (N + 1)) := (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun j => (stabilizeStiefel le_rfl p.frame).1 j a
      have hv_eq : ∀ (j : Fin (N + 1)), v ⟨j.1, lt_of_lt_of_le j.2 hNN'⟩ = v0 j := fun j => by
        dsimp only [v, v0]; change (stabilizeStiefel hNN' p.frame).1 ⟨j.1, lt_of_lt_of_le j.2 hNN'⟩ a = (stabilizeStiefel le_rfl p.frame).1 j a
        refine Fin.lastCases (by rw [stabilizeStiefel_apply_last, stabilizeStiefel_apply_last]) (fun a' => ?_) a
        rw [stabilizeStiefel_apply_castSucc, stabilizeStiefel_apply_castSucc]
      have hv_ge : ∀ (j : Fin N'), N + 1 ≤ j.1 → v j = 0 := fun j hj => by
        dsimp only [v]; change (stabilizeStiefel hNN' p.frame).1 j a = 0
        refine Fin.lastCases (by rw [stabilizeStiefel_apply_last, if_neg (by omega)]) (fun a' => ?_) a
        rw [stabilizeStiefel_apply_castSucc, dif_neg (by omega)]
      have hL : ((stabSwapRot (by omega : d + k ≤ N) hNN').1 * (stabilizeStiefel hNN' p.frame).1) i a =
          ((stabSwapRot (by omega : d + k ≤ N) hNN').1 *ᵥ v) i := rfl
      rw [hL, stabSwapRot_mulVec (by omega : d + k ≤ N) hNN', dif_pos (by omega : d + k < N)]
      change _ = if hi : i.1 < N + 1 then ((stabSwapRot (by omega : d + k ≤ N) le_rfl).1 *ᵥ v0) ⟨i.1, hi⟩ else 0
      by_cases hi : i.1 < N + 1
      · rw [dif_pos hi, stabSwapRot_mulVec (by omega : d + k ≤ N) le_rfl, dif_pos (by omega : d + k < N)]
        by_cases h1 : i.1 = d + k
        · rw [if_pos h1, if_pos h1]; exact hv_eq (Fin.last N)
        · by_cases h2' : i.1 = N
          · rw [if_neg h1, if_pos h2', if_neg h1, if_pos h2']; exact congrArg Neg.neg (hv_eq ⟨d + k, by omega⟩)
          · rw [if_neg h1, if_neg h2', if_neg h1, if_neg h2']; exact hv_eq ⟨i.1, hi⟩
      · rw [dif_neg hi, if_neg (by omega), if_neg (by omega)]; exact hv_ge i (not_lt.mp hi)
    · rw [spinorDoubleEquiv_pad]
      apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
      change (if hj : j.1 < m + 1 then spinorStepLin k _ S else 0) =
        if hj' : j.1 < m + 1 then (if hj'' : j.1 < m + 1 then spinorStepLin k _ S else 0) else 0
      by_cases hj : j.1 < m + 1 <;> simp [hj]
  rw [heq]; exact hbij

/-- Concrete non-vacuous sanity check: `thetaStabilizeHom` along `spinStabHom` is bijective at
`(d = 0, k = 3, N = 5, N' = 6, m = 0, m' = 1)`. -/
theorem mspinRangeStability_sanity :
    Bijective (thetaStabilizeHom (n := 0) (k := 3) (N := 5) (N' := 6) (by omega) (by omega) le_rfl PUnit.{1}
      (spinStabHom 3 5 6 0 1 le_rfl (by omega))) :=
  thetaStabilizeHom_spinStabHom_bijective (by omega) (by omega) le_rfl (by omega) (by omega) PUnit.{1}

end RangeStability

end SymmetryPhysics.Topology.GeometricBordism.Theta
