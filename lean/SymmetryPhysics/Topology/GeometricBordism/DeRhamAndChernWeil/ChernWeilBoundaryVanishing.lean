/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.BoundaryImmersionAndFrames

/-!
# Vanishing of the Chern–Weil First Pontryagin Integral on Oriented 4-Boundaries

Proves that for every compact Hausdorff smooth oriented 5-manifold with boundary `W` and every
smooth orthogonal connection `connBdy` on `T(∂W)`, the Chern–Weil first Pontryagin integral over
the oriented boundary vanishes:
`∫_{∂W} p₁(R_{connBdy}) = 0`.

Using `exists_boundaryTangentFrameData W` from `BoundaryImmersionAndFrames`, the proof builds a
smooth `GL(5, ℝ)` intertwiner between `connBdy ⊕ flatTrivialConnection 1` and `i^* CW` on `∂W`,
then combines `integralForm_firstPontryaginForm_eq_of_gl_intertwiner`,
`firstPontryaginForm_directSum`, `firstPontryaginForm_flatTrivial`, and
`integralForm_boundary_firstPontryaginForm_eq_zero`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-- **Chern–Weil first Pontryagin vanishing on oriented 4-boundaries:**
For every compact Hausdorff smooth oriented 5-manifold with boundary `W` and every smooth
orthogonal tangent-bundle connection `connBdy` on `∂W`, `∫_{∂W} p₁(R_{connBdy}) = 0`. -/
theorem integralForm_firstPontryaginCurvatureForm_eq_zero_of_orientedBoundary
    (W : OrientedCompactManifoldWithBoundary 4)
    (connBdy : SmoothOrthogonalConnection 4 (boundaryOf W).carrier) :
    integralForm (𝓡 4) (stdBasis 4) (boundaryOrientedAtlas W.orientedAtlas)
      (firstPontryaginCurvatureForm connBdy) = 0 := by
  let O := W.orientedAtlas
  let J := Model5Bdy
  obtain ⟨⟨N, f, hf_sm, hf_imm, eW, heW_sm, heW_orth, heW_span,
    ⟨⟨ιW, UW, covW, gW, gW_orth, gW_self, gW_coc⟩, connW, skewW, lawW⟩,
    hCW_ι, hCW_U, hCW_g, V_norm, hV_norm_sm, u_norm, hV_eq_df, hu_norm_pos⟩⟩ :=
    exists_boundaryTangentFrameData W
  dsimp only at hCW_ι; subst hCW_ι
  dsimp only at hCW_U hCW_g
  let CW : SmoothOrthogonalBundleConnection J W.carrier 5 :=
    ⟨⟨O.ι, UW, covW, gW, gW_orth, gW_self, gW_coc⟩, connW, skewW, lawW⟩
  let df (w : W.carrier) : Space5Bdy →L[ℝ] EuclideanSpace ℝ (Fin N) := mfderiv J (𝓡 N) f w
  have hparseval : ∀ (α : O.ι) (w : W.carrier) (hα : w ∈ (O.chart α).source) (u : EuclideanSpace ℝ (Fin N)),
      u ∈ LinearMap.range (df w).toLinearMap →
      u = ∑ s : Fin 5, inner ℝ (eW α s ⟨w, hα⟩) u • eW α s ⟨w, hα⟩ :=
    fun α w hα u hu ↦ eq_sum_inner_of_orthonormal_span_bd (heW_orth α ⟨w, hα⟩) (heW_span α ⟨w, hα⟩ ▸ hu)
  let ι_bdy : (boundaryOf W).carrier → W.carrier := Subtype.val
  have hι : ContMDiff (𝓡 4) J ∞ ι_bdy := contMDiff_boundary_val
  let C₁ : SmoothOrthogonalBundleConnection (𝓡 4) (boundaryOf W).carrier 5 :=
    directSumConnection connBdy.toBundleConnection (flatTrivialConnection (𝓡 4) (boundaryOf W).carrier 1)
  let C₂ : SmoothOrthogonalBundleConnection (𝓡 4) (boundaryOf W).carrier 5 :=
    pullbackConnection ι_bdy hι CW
  have hmem_src : ∀ (β : C₂.atlas.ι) (q : (boundaryOf W).carrier),
      q ∈ C₂.atlas.U β → ι_bdy q ∈ (O.chart β).source := fun β q hq ↦ by
    have hU := hCW_U β
    change ι_bdy q ∈ (UW β : Set W.carrier) at hq
    rwa [hU] at hq
  have hg_eq : ∀ (β₂ β₁ : C₂.atlas.ι) (r s : Fin 5) (q : (boundaryOf W).carrier)
      (hβ₁ : q ∈ C₂.atlas.U β₁) (hβ₂ : q ∈ C₂.atlas.U β₂),
      C₂.atlas.g β₂ β₁ r s ⟨q, hβ₁, hβ₂⟩ =
        inner ℝ (eW β₂ r ⟨ι_bdy q, hmem_src β₂ q hβ₂⟩) (eW β₁ s ⟨ι_bdy q, hmem_src β₁ q hβ₁⟩) :=
    fun β₂ β₁ r s q hβ₁ hβ₂ ↦ hCW_g β₂ β₁ r s (ι_bdy q) (hmem_src β₁ q hβ₁) (hmem_src β₂ q hβ₂)
  have hfb_sm : ContMDiff (𝓡 4) (𝓡 N) ∞ (f ∘ ι_bdy) := hf_sm.comp hι
  have hdf_bdy : ∀ (q : (boundaryOf W).carrier) (v : EuclideanSpace ℝ (Fin 4)),
      mfderiv (𝓡 4) (𝓡 N) (f ∘ ι_bdy) q v = df (ι_bdy q) (v, 0) := fun q v ↦ by
    have hcomp := mfderiv_comp (I := 𝓡 4) (I' := J) (I'' := 𝓡 N) q
      ((hf_sm (ι_bdy q)).mdifferentiableAt (by simp)) ((hι q).mdifferentiableAt (by simp))
    have hv : mfderiv (𝓡 4) (𝓡 N) (f ∘ ι_bdy) q v = df (ι_bdy q) (mfderiv (𝓡 4) J ι_bdy q v) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ L v) hcomp
    exact hv.trans (congrArg (df (ι_bdy q)) (mfderiv_boundary_val q v))
  let η_bdy (β : C₂.atlas.ι) (r : Fin 5) : DiffForm (𝓡 4) ↥(C₂.atlas.U β) 1 :=
    ∑ a : Fin N, DiffForm.smulFun
      ⟨fun q ↦ eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2⟩ a,
        ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞)).contMDiff.comp
          ((heW_sm β r).comp ((ContMDiff.subtypeVal_comp_iff _ _).mp (hι.comp (contMDiff_opensVal _))))⟩
      (pullbackForm ((f ∘ ι_bdy) ∘ (Subtype.val : ↥(C₂.atlas.U β) → (boundaryOf W).carrier))
        (hfb_sm.comp (contMDiff_opensVal _)) (coordOneForm a))
  have hη_bdy_apply : ∀ (β : C₂.atlas.ι) (r : Fin 5) (q : ↥(C₂.atlas.U β)) (v : EuclideanSpace ℝ (Fin 4)),
      η_bdy β r q (fun _ ↦ v) = inner ℝ (eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2⟩) (df (ι_bdy q.1) (v, 0)) := fun β r q v ↦ by
    let term : Fin N → DiffForm (𝓡 4) ↥(C₂.atlas.U β) 1 := fun a ↦
      DiffForm.smulFun
        ⟨fun q ↦ eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2⟩ a,
          ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff (n := ∞)).contMDiff.comp
            ((heW_sm β r).comp ((ContMDiff.subtypeVal_comp_iff _ _).mp (hι.comp (contMDiff_opensVal _))))⟩
        (pullbackForm ((f ∘ ι_bdy) ∘ (Subtype.val : ↥(C₂.atlas.U β) → (boundaryOf W).carrier))
          (hfb_sm.comp (contMDiff_opensVal _)) (coordOneForm a))
    have hsum : (∑ a : Fin N, term a) q (fun _ ↦ v) = ∑ a : Fin N, term a q (fun _ ↦ v) :=
      diffForm_sum_apply Finset.univ term q (fun _ ↦ v)
    refine hsum.trans ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcomp := mfderiv_comp (I := 𝓡 4) (I' := 𝓡 4) (I'' := 𝓡 N) q
      ((hfb_sm q.1).mdifferentiableAt (by simp)) ((contMDiff_opensVal (C₂.atlas.U β) q).mdifferentiableAt (by simp))
    rw [mfderiv_opensVal] at hcomp
    let u : EuclideanSpace ℝ (Fin N) :=
      mfderiv (𝓡 4) (𝓡 N) ((f ∘ ι_bdy) ∘ (Subtype.val : ↥(C₂.atlas.U β) → _)) q v
    have hcv : u = df (ι_bdy q.1) (v, 0) :=
      (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ L v) hcomp).trans (hdf_bdy q.1 v)
    change eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2⟩ a * u a =
      (df (ι_bdy q.1) (v, 0)) a * eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2⟩ a
    rw [hcv]; ring
  let colVec (α : C₁.atlas.ι) (q : ↥(C₁.atlas.U α)) (k : Fin 5) : EuclideanSpace ℝ (Fin N) :=
    match (finSumFinEquiv (m := 4) (n := 1)).symm k with
    | Sum.inl j => df (ι_bdy q.1) (connBdy.dualFrame α.1 ⟨q.1, q.2.1⟩ j, 0)
    | Sum.inr _ => V_norm (ι_bdy q.1)
  have hcol_mem : ∀ α q k, colVec α q k ∈ LinearMap.range (df (ι_bdy q.1)).toLinearMap := fun α q k ↦ by
    dsimp only [colVec]; cases (finSumFinEquiv (m := 4) (n := 1)).symm k with
    | inl j => exact ⟨_, rfl⟩
    | inr _ => exact ⟨u_norm (ι_bdy q.1), (hV_eq_df (ι_bdy q.1)).symm⟩
  let P_mat (α : C₁.atlas.ι) (β : C₂.atlas.ι) : MatSmoothFun (𝓡 4) ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) 5 :=
    fun r k ↦
      ⟨fun q ↦ inner ℝ (eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2.2⟩) (colVec α ⟨q.1, q.2.1⟩ k), by
        dsimp only [colVec]
        rcases (finSumFinEquiv (m := 4) (n := 1)).symm k with j | _
        · let toPair : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) → ↥(connBdy.toBundleConnection.atlas.U α.1 ⊓ C₂.atlas.U β) :=
            fun q ↦ ⟨q.1, q.2.1.1, q.2.2⟩
          have htoPair : ContMDiff (𝓡 4) (𝓡 4) ∞ toPair :=
            (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal _)
          have heq : (fun q : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β) ↦
              inner ℝ (eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2.2⟩)
                (df (ι_bdy q.1) (connBdy.dualFrame α.1 ⟨q.1, q.2.1.1⟩ j, 0))) =
              (fun z : ↥(connBdy.toBundleConnection.atlas.U α.1 ⊓ C₂.atlas.U β) ↦
                η_bdy β r ⟨z.1, z.2.2⟩ (fun _ ↦ connBdy.dualFrame α.1 ⟨z.1, z.2.1⟩ j)) ∘ toPair :=
            funext fun q ↦ (hη_bdy_apply β r ⟨q.1, q.2.2⟩ (connBdy.dualFrame α.1 ⟨q.1, q.2.1.1⟩ j)).symm
          rw [heq]
          exact (contMDiff_eval_oneForm_dualFrame connBdy α.1 (C₂.atlas.U β) (η_bdy β r) j).comp htoPair
        · exact contMDiff_inner_euclid_bd
            ((heW_sm β r).comp ((ContMDiff.subtypeVal_comp_iff _ _).mp (hι.comp (contMDiff_opensVal _))))
            (hV_norm_sm.comp (hι.comp (contMDiff_opensVal _)))⟩
  have hP_det : ∀ α β (q : ↥(C₁.atlas.U α ⊓ C₂.atlas.U β)), (matEval (P_mat α β) q).det ≠ 0 := fun ⟨α₁, α₂⟩ β q hdet ↦ by
    obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hsum0 : ∑ k : Fin 5, c k • colVec (α₁, α₂) ⟨q.1, q.2.1⟩ k = 0 := by
      have hmem : ∑ k : Fin 5, c k • colVec (α₁, α₂) ⟨q.1, q.2.1⟩ k ∈ LinearMap.range (df (ι_bdy q.1)).toLinearMap :=
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hcol_mem (α₁, α₂) ⟨q.1, q.2.1⟩ k)
      rw [hparseval β (ι_bdy q.1) (hmem_src β q.1 q.2.2) _ hmem]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hr := congrFun hc_zero r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, matEval, Matrix.of_apply, P_mat] at hr
      have hin : inner ℝ (eW β r ⟨ι_bdy q.1, hmem_src β q.1 q.2.2⟩) (∑ k : Fin 5, c k • colVec (α₁, α₂) ⟨q.1, q.2.1⟩ k) = 0 := by
        rw [inner_sum]; simp_rw [inner_smul_right]; simpa [mul_comm] using hr
      rw [hin, zero_smul]
    rw [← (finSumFinEquiv (m := 4) (n := 1)).sum_comp, Fintype.sum_sum_type] at hsum0
    simp only [colVec, Equiv.symm_apply_apply, Fin.sum_univ_one] at hsum0
    let vt : EuclideanSpace ℝ (Fin 4) :=
      ∑ j : Fin 4, c (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j)) • connBdy.dualFrame α₁ ⟨q.1, q.2.1.1⟩ j
    have hdf_eq : df (ι_bdy q.1) (((vt, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) +
        c (finSumFinEquiv (m := 4) (n := 1) (Sum.inr 0)) • u_norm (ι_bdy q.1)) = 0 := by
      rw [map_add, map_smul, show df (ι_bdy q.1) (u_norm (ι_bdy q.1)) = V_norm (ι_bdy q.1) from (hV_eq_df (ι_bdy q.1)).symm]
      have hpair : ((vt, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) =
          ∑ j : Fin 4, c (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j)) •
            ((connBdy.dualFrame α₁ ⟨q.1, q.2.1.1⟩ j, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) :=
        Prod.ext (by simp only [vt, Prod.fst_sum, Prod.smul_fst]; rfl)
          (by simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero])
      rw [hpair, map_sum]; simp_rw [map_smul]; exact hsum0
    have hvec0 : ((vt, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) +
        c (finSumFinEquiv (m := 4) (n := 1) (Sum.inr 0)) • u_norm (ι_bdy q.1) = 0 :=
      hf_imm (ι_bdy q.1) (hdf_eq.trans (map_zero (df (ι_bdy q.1))).symm)
    have hc4 : c (finSumFinEquiv (m := 4) (n := 1) (Sum.inr 0)) = 0 := by
      have hsnd := congrArg (fun p : Space5Bdy ↦ p.2 0) hvec0
      simp only [Prod.snd_add, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply, zero_add, Prod.snd_zero] at hsnd
      exact (mul_eq_zero.mp hsnd).resolve_right (hu_norm_pos q.1).ne'
    have htang0 : vt = 0 := by simpa [hc4] using congrArg Prod.fst hvec0
    refine hc_ne (funext fun k ↦ ?_)
    rcases hk : (finSumFinEquiv (m := 4) (n := 1)).symm k with j | a
    · have hk' : k = finSumFinEquiv (m := 4) (n := 1) (Sum.inl j) := by rw [← hk, Equiv.apply_symm_apply]
      rw [hk']
      have heval := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ connBdy.coframe α₁ j ⟨q.1, q.2.1.1⟩ (fun _ ↦ v)) htang0
      have hzero : connBdy.coframe α₁ j ⟨q.1, q.2.1.1⟩ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 4))) = 0 :=
        (connBdy.coframe α₁ j ⟨q.1, q.2.1.1⟩).map_coord_zero (0 : Fin 1) rfl
      rw [hzero] at heval
      have hsum_cf := oneForm_sum_smul' Finset.univ (connBdy.coframe α₁ j ⟨q.1, q.2.1.1⟩)
        (fun l ↦ c (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l))) (fun l ↦ connBdy.dualFrame α₁ ⟨q.1, q.2.1.1⟩ l)
      have hheval : ∑ l : Fin 4, c (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l)) *
          connBdy.coframe α₁ j ⟨q.1, q.2.1.1⟩ (fun _ ↦ connBdy.dualFrame α₁ ⟨q.1, q.2.1.1⟩ l) = 0 :=
        hsum_cf.symm.trans heval
      simpa [connBdy.coframe_dualFrame] using hheval
    · have hk' : k = finSumFinEquiv (m := 4) (n := 1) (Sum.inr 0) := by
        rw [Subsingleton.elim a 0] at hk; rw [← hk, Equiv.apply_symm_apply]
      rw [hk']; exact hc4
  have hg1_ll : ∀ (α₁ α₂ : C₁.atlas.ι) q hα₁ hα₂ (j l : Fin 4),
      C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j))
        (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l)) ⟨q, hα₁, hα₂⟩ =
        connBdy.toBundleConnection.atlas.g α₂.1 α₁.1 j l ⟨q, hα₁.1, hα₂.1⟩ := fun _ _ _ _ _ _ _ ↦ by
    simp [C₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun]; rfl
  have hg1_lr : ∀ (α₁ α₂ : C₁.atlas.ι) q hα₁ hα₂ (j : Fin 4) (b : Fin 1),
      C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j))
        (finSumFinEquiv (m := 4) (n := 1) (Sum.inr b)) ⟨q, hα₁, hα₂⟩ = 0 := fun _ _ _ _ _ _ _ ↦ by
    simp [C₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun]; rfl
  have hg1_rl : ∀ (α₁ α₂ : C₁.atlas.ι) q hα₁ hα₂ (a : Fin 1) (l : Fin 4),
      C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inr a))
        (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l)) ⟨q, hα₁, hα₂⟩ = 0 := fun _ _ _ _ _ _ _ ↦ by
    simp [C₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun]; rfl
  have hg1_rr : ∀ (α₁ α₂ : C₁.atlas.ι) q hα₁ hα₂ (a b : Fin 1),
      C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inr a))
        (finSumFinEquiv (m := 4) (n := 1) (Sum.inr b)) ⟨q, hα₁, hα₂⟩ = 1 := fun _ _ _ _ _ a b ↦ by
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    simp [C₁, directSumConnection, directSumBundleAtlas, matBlockDiagFun, matPullbackFun,
      flatTrivialConnection, trivialBundleAtlas]; rfl
  let Φ : GLBundleIntertwiner C₁.atlas C₂.atlas :=
    { P := P_mat
      Q := fun α β ↦ matSmoothInv (P_mat α β) (hP_det α β)
      inv_pair := fun α β ↦ matIsInvPair_matSmoothInv (P_mat α β) (hP_det α β)
      intertwine := fun α₁ α₂ β₁ β₂ q hα₁ hα₂ hβ₁ hβ₂ ↦ Matrix.ext fun r k ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, matEval, Matrix.of_apply, P_mat]
        let vR : EuclideanSpace ℝ (Fin N) := eW β₂ r ⟨ι_bdy q, hmem_src β₂ q hβ₂⟩
        have hL : ∀ l : Fin 5,
            ∑ s : Fin 5, C₂.atlas.g β₂ β₁ r s ⟨q, hβ₁, hβ₂⟩ *
              inner ℝ (eW β₁ s ⟨ι_bdy q, hmem_src β₁ q hβ₁⟩) (colVec α₁ ⟨q, hα₁⟩ l) =
            inner ℝ vR (colVec α₁ ⟨q, hα₁⟩ l) := fun l ↦ by
          have h2 := congrArg (fun u ↦ inner ℝ vR u)
            (hparseval β₁ (ι_bdy q) (hmem_src β₁ q hβ₁) (colVec α₁ ⟨q, hα₁⟩ l) (hcol_mem α₁ ⟨q, hα₁⟩ l))
          rw [inner_sum] at h2; simp only [inner_smul_right] at h2
          rw [h2]; exact Finset.sum_congr rfl fun s _ ↦ by rw [hg_eq β₂ β₁ r s q hβ₁ hβ₂]; ring
        refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ ↦
          congrArg (· * C₁.atlas.g α₂ α₁ k l ⟨q, hα₁, hα₂⟩) (hL l).symm)
        change inner ℝ vR (colVec α₂ ⟨q, hα₂⟩ k) =
          ∑ l : Fin 5, inner ℝ vR (colVec α₁ ⟨q, hα₁⟩ l) * C₁.atlas.g α₂ α₁ k l ⟨q, hα₁, hα₂⟩
        rw [← (finSumFinEquiv (m := 4) (n := 1)).sum_comp, Fintype.sum_sum_type]
        rcases hk : (finSumFinEquiv (m := 4) (n := 1)).symm k with j | a
        · have hk' : k = finSumFinEquiv (m := 4) (n := 1) (Sum.inl j) := by rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          have hcol2 : colVec α₂ ⟨q, hα₂⟩ (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j)) =
              df (ι_bdy q) (connBdy.dualFrame α₂.1 ⟨q, hα₂.1⟩ j, 0) := by
            simp only [colVec, Equiv.symm_apply_apply]
          rw [hcol2, dualFrame_transition connBdy α₂.1 α₁.1 ⟨q, hα₁.1, hα₂.1⟩ j]
          have hpair : ((∑ l : Fin 4, connBdy.toBundleConnection.atlas.g α₂.1 α₁.1 j l ⟨q, hα₁.1, hα₂.1⟩ •
              connBdy.dualFrame α₁.1 ⟨q, hα₁.1⟩ l, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) =
              ∑ l : Fin 4, connBdy.toBundleConnection.atlas.g α₂.1 α₁.1 j l ⟨q, hα₁.1, hα₂.1⟩ •
                ((connBdy.dualFrame α₁.1 ⟨q, hα₁.1⟩ l, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy) :=
            Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst]; rfl)
              (by simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero])
          have hLHS : inner ℝ vR (df (ι_bdy q)
              ((∑ l : Fin 4, connBdy.toBundleConnection.atlas.g α₂.1 α₁.1 j l ⟨q, hα₁.1, hα₂.1⟩ •
                connBdy.dualFrame α₁.1 ⟨q, hα₁.1⟩ l, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy)) =
              ∑ l : Fin 4, connBdy.toBundleConnection.atlas.g α₂.1 α₁.1 j l ⟨q, hα₁.1, hα₂.1⟩ *
                inner ℝ vR (df (ι_bdy q) ((connBdy.dualFrame α₁.1 ⟨q, hα₁.1⟩ l, (0 : EuclideanSpace ℝ (Fin 1))) : Space5Bdy)) := by
            rw [hpair, map_sum, inner_sum]; simp_rw [map_smul, inner_smul_right]
          refine hLHS.trans ?_
          have hR2 : ∑ b : Fin 1, inner ℝ vR
              (colVec α₁ ⟨q, hα₁⟩ (finSumFinEquiv (m := 4) (n := 1) (Sum.inr b))) *
              C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inl j))
                (finSumFinEquiv (m := 4) (n := 1) (Sum.inr b)) ⟨q, hα₁, hα₂⟩ = 0 :=
            Finset.sum_eq_zero fun b _ ↦ by rw [hg1_lr α₁ α₂ q hα₁ hα₂ j b, mul_zero]
          rw [hR2, add_zero]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hg1_ll α₁ α₂ q hα₁ hα₂ j l, mul_comm]
          congr 1; simp only [colVec, Equiv.symm_apply_apply]
        · have hk' : k = finSumFinEquiv (m := 4) (n := 1) (Sum.inr a) := by rw [← hk, Equiv.apply_symm_apply]
          rw [hk']
          have hcol2 : colVec α₂ ⟨q, hα₂⟩ (finSumFinEquiv (m := 4) (n := 1) (Sum.inr a)) = V_norm (ι_bdy q) := by
            simp only [colVec, Equiv.symm_apply_apply]
          rw [hcol2]
          have hR1 : ∑ l : Fin 4, inner ℝ vR
              (colVec α₁ ⟨q, hα₁⟩ (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l))) *
              C₁.atlas.g α₂ α₁ (finSumFinEquiv (m := 4) (n := 1) (Sum.inr a))
                (finSumFinEquiv (m := 4) (n := 1) (Sum.inl l)) ⟨q, hα₁, hα₂⟩ = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by rw [hg1_rl α₁ α₂ q hα₁ hα₂ a l, mul_zero]
          rw [hR1, zero_add, Fin.sum_univ_one, hg1_rr α₁ α₂ q hα₁ hα₂ a 0, mul_one]
          simp only [colVec, Equiv.symm_apply_apply] }
  have heq_int := integralForm_firstPontryaginForm_eq_of_gl_intertwiner
    (boundaryOrientedAtlas W.orientedAtlas) C₁ C₂ Φ
  have hC₁ : firstPontryaginForm C₁ = firstPontryaginCurvatureForm connBdy := by
    rw [show firstPontryaginForm C₁ = firstPontryaginForm connBdy.toBundleConnection +
      firstPontryaginForm (flatTrivialConnection (𝓡 4) (boundaryOf W).carrier 1) from
        firstPontryaginForm_directSum _ _,
      firstPontryaginForm_flatTrivial, add_zero]; rfl
  exact (congrArg (integralForm (𝓡 4) (stdBasis 4) (boundaryOrientedAtlas W.orientedAtlas)) hC₁.symm).trans
    (heq_int.trans (integralForm_boundary_firstPontryaginForm_eq_zero W CW))

end SymmetryPhysics.Topology.GeometricBordism
