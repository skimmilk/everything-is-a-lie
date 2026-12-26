/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaStabilizationHomotopy
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinBordism1ToTheta

/-!
# Geometric Tangential Stabilization and `π₁ˢ(MSpin) ≃+ ZMod 2`

Bridges tangential spectrum structure maps to geometric codimension-1 stabilization of
`θ`-singular manifolds and computes the stable 1-stem of `MSpin`:

1. **Geometric stabilization (`thetaStabilize`, `thetaStabilizeHom`, `thetaStabilizeHom_mk`):**
   for any `f : TangentialHom (padStructure θ.stabilize hNN') θ'` with `[SOEquivariantStructure θ']`,
   identifies `halfSmashStructMap X f ∘ Σ(thetaPontryaginThomClass s)` with
   `thetaPontryaginThomClass (thetaStabilize f s)` via a pointwise identity at radius
   `r = min T.radius T'.radius`.
2. **Stabilization on `π₁(MSpin)` (`piSpin1EquivZMod2_comp_mspinStep`):**
   shows `thetaStabilize (spinStabHom ...)` sends `[s1LieSpinThetaManifoldK]` to
   `[s1LieSpinThetaManifoldK]`, hence intertwines `piSpin1EquivZMod2` across all `(k, N, m)` in
   the stable range `2 < k`, `k + 3 ≤ N`, `2 ≤ m`.
3. **Stable 1-stem (`pi1StableMSpinEquivZMod2`, `pi1StableMSpinEquivZMod2_of`):**
   `stableHomotopyGroup mspinSpectrum 1 ≃+ ZMod 2`, with concrete non-vacuous witness
   `pi1StableMSpin_nontrivial`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Topology Topology.Homotopy Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators SymmetryPhysics.Topology.GeometricBordism.Tubular
  SymmetryPhysics.Topology.GeometricBordism.Thom SymmetryPhysics.Topology.GeometricBordism.Tangential
  SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Geometric Stabilization `thetaStabilize` and `thetaStabilizeHom_mk` -/

section GeometricStabilization

private lemma thetaStabilize_e_imm {n k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x)) (x : M) :
    Injective (mfderiv (𝓡 n) (𝓡 (n + (k + 1))) ((padVec (Nat.le_succ (n + k))) ∘ e) x) :=
  fun t₁ t₂ ht => he_imm x (padVec_injective (Nat.le_succ (n + k)) <|
    (mfderiv_padVec_succ_comp he x t₁).symm.trans
      ((congrArg (fun v : TangentSpace (𝓡 (n + (k + 1))) _ =>
        (v : EuclideanSpace ℝ (Fin (n + (k + 1))))) ht).trans (mfderiv_padVec_succ_comp he x t₂)))

/-- Geometrically stabilize a `θ`-singular manifold `s` in `ℝ^{n+k}` to a `θ'`-singular manifold
in `ℝ^{n+k+1}` along `f : TangentialHom (padStructure θ.stabilize hNN') θ'`. -/
def thetaStabilize {n k N N' : ℕ} {hN : n + k ≤ N} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    [SOEquivariantStructure θ'] {X : Type*} [TopologicalSpace X]
    (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (s : ThetaSingularManifold n k N hN θ X) :
    ThetaSingularManifold n (k + 1) N' (by omega) θ' X where
  M := s.M
  e := (padVec (Nat.le_succ (n + k))) ∘ s.e
  e_smooth := (padVec (Nat.le_succ (n + k))).contMDiff.comp s.e_smooth
  e_inj := (padVec_injective (Nat.le_succ (n + k))).comp s.e_inj
  e_imm := thetaStabilize_e_imm s.e_smooth s.e_imm
  lift :=
    ⟨⟨fun x => SOEquivariantStructure.act (stabSwapRot hN hNN') (f.toFun (s.lift.lift x)),
      (SOEquivariantStructure.continuous_act (θ := θ')).comp
        (continuous_const.prodMk (f.toFun.continuous.comp s.lift.lift.continuous))⟩,
      fun x => by
        change θ'.map (SOEquivariantStructure.act (stabSwapRot hN hNN') (f.toFun (s.lift.lift x))) = _
        rw [SOEquivariantStructure.map_act,
          show θ'.map (f.toFun (s.lift.lift x)) = padGr hNN' (stabilizeGr (θ.map (s.lift.lift x))) from
            f.map_comp (s.lift.lift x),
          s.lift.map_lift x]
        exact stabSwapRot_smul_normalGaussMap hN hNN' s.e_smooth s.e_imm
          (thetaStabilize_e_imm s.e_smooth s.e_imm) x⟩
  f := s.f

private lemma two_projIcc_sub_one_eq {u r : ℝ} (hr0 : 0 < r) (hu : |u| < r) :
    2 * (Set.projIcc (0 : ℝ) 1 zero_le_one ((u / r + 1) / 2) : ℝ) - 1 = r⁻¹ * u := by
  have hu1 : -1 < u / r := (lt_div_iff₀ hr0).mpr (by linarith [(abs_lt.mp hu).1])
  have hu2 : u / r < 1 := (div_lt_iff₀ hr0).mpr (by linarith [(abs_lt.mp hu).2])
  rw [Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]; field_simp [hr0.ne']; ring

/-- Pointwise identity relating the `SO(N')`-rotated suspended collapse map to the collapse map of
`thetaStabilize f s` at any common radius `0 < r ≤ min T.radius T'.radius`. -/
lemma soActHalfSmash_suspThetaCollapseMapAt_eq {n k N N' : ℕ} {hN : n + k ≤ N} {hNN' : N + 1 ≤ N'}
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    [SOEquivariantStructure θ'] {X : Type*} [TopologicalSpace X]
    (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (T' : TubularNeighborhood (Nat.le_add_right n (k + 1)) (thetaStabilize f s).e_smooth (thetaStabilize f s).e_imm)
    (r : ℝ) (hr0 : 0 < r) (hrT : r ≤ T.radius) (hrT' : r ≤ T'.radius)
    (z : EuclideanSpace ℝ (Fin (n + k + 1))) :
    soActHalfSmash (θ := θ') (X := X) (stabSwapRot hN hNN') (suspThetaCollapseMapAt s T r hr0 hrT f z) =
      thetaCollapseMapAt (thetaStabilize f s) T' r hr0 hrT' z := by
  set y := splitInit z; set u := splitLast z
  set sI : I := Set.projIcc 0 1 zero_le_one ((u / r + 1) / 2)
  have hzu : z = snocCLM (y, u) :=
    PiLp.ext fun i => Fin.lastCases (by simp [snocCLM, u, splitLast]) (fun j => by simp [snocCLM, y, splitInit]) i
  have hpad_snoc : ∀ a : EuclideanSpace ℝ (Fin (n + k)),
      padVec (Nat.le_succ (n + k)) a = snocCLM (a, 0) := fun a =>
    PiLp.ext fun i => Fin.lastCases (by simp [snocCLM]) (fun j => by simp [snocCLM]) i
  by_cases hcase : ∃ hy : y ∈ T.nbhd, ‖T.fiberVec ⟨y, hy⟩‖ ^ 2 + u ^ 2 < r ^ 2
  · rcases hcase with ⟨hy, hsq⟩
    set x := T.retract ⟨y, hy⟩; set v := T.fiberVec ⟨y, hy⟩
    have hv_lt : ‖v‖ < r := by nlinarith [sq_nonneg u, norm_nonneg v]
    have hu_abs : |u| < r := abs_lt.mpr ⟨by nlinarith [sq_nonneg ‖v‖], by nlinarith [sq_nonneg ‖v‖]⟩
    have hw_mem : snocCLM (v, u) ∈ normalSubspace n (thetaStabilize f s).e x :=
      (normalSubspace_padVec_succ_iff s.e_smooth x (snocCLM (v, u))).mpr
        (by rw [splitInit_snocCLM]; exact T.fiberVec_mem_normal ⟨y, hy⟩)
    have hw_norm : ‖snocCLM (v, u)‖ < r := by
      have hnsq : ‖snocCLM (v, u)‖ ^ 2 = ‖v‖ ^ 2 + u ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, EuclideanSpace.norm_sq_eq]; simp [snocCLM]
      nlinarith [norm_nonneg (snocCLM (v, u))]
    let p' : NormalOpenDiskBundle n (thetaStabilize f s).e T'.radius :=
      ⟨⟨(x, snocCLM (v, u)), hw_mem⟩, lt_of_lt_of_le hw_norm hrT'⟩
    have hdp' : (T'.diffeo p' : EuclideanSpace ℝ (Fin (n + k + 1))) = z := by
      have h1 := T'.diffeo_val p'
      change (T'.diffeo p' : EuclideanSpace ℝ (Fin (n + k + 1))) = padVec (Nat.le_succ (n + k)) (s.e x) + snocCLM (v, u) at h1
      rw [h1, hpad_snoc, ← map_add, show (s.e x, (0 : ℝ)) + (v, u) = (s.e x + v, u) by simp,
        ← T.val_eq_emb_add_fiberVec ⟨y, hy⟩, ← hzu]
    have hz' : z ∈ T'.nbhd := hdp' ▸ (T'.diffeo p').2
    have hret' : T'.retract ⟨z, hz'⟩ = x := by
      let _ := chartedSpaceNormalBundle (Nat.le_add_right n (k + 1)) (thetaStabilize f s).e_smooth (thetaStabilize f s).e_imm
      rw [show (⟨z, hz'⟩ : T'.nbhd) = T'.diffeo p' from Subtype.ext hdp'.symm,
        TubularNeighborhood.retract, T'.diffeo.symm_apply_apply]; rfl
    have hfv' : T'.fiberVec ⟨z, hz'⟩ = snocCLM (v, u) := by
      let _ := chartedSpaceNormalBundle (Nat.le_add_right n (k + 1)) (thetaStabilize f s).e_smooth (thetaStabilize f s).e_imm
      rw [show (⟨z, hz'⟩ : T'.nbhd) = T'.diffeo p' from Subtype.ext hdp'.symm,
        TubularNeighborhood.fiberVec, T'.diffeo.symm_apply_apply]
    rw [show thetaCollapseMapAt (thetaStabilize f s) T' r hr0 hrT' z = _ from
      thetaCollapseFunAt_of_mem (thetaStabilize f s) T' hr0 hz' (by rw [hfv']; exact hw_norm)]
    have h2s : 2 * sI.1 - 1 = r⁻¹ * u := two_projIcc_sub_one_eq hr0 hu_abs
    set dp := mkThetaDiskPoint s hr0 (T.fiberVec_mem_normal ⟨y, hy⟩) hv_lt
    have hlt1 : ‖dp.1.2.1‖ ^ 2 + (2 * sI.1 - 1) ^ 2 < 1 := by
      change ‖r⁻¹ • padVec hN v‖ ^ 2 + (2 * sI.1 - 1) ^ 2 < 1
      rw [h2s, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), norm_padVec]
      have : (r⁻¹ * ‖v‖) ^ 2 + (r⁻¹ * u) ^ 2 = (‖v‖ ^ 2 + u ^ 2) / r ^ 2 := by field_simp [hr0.ne']
      rw [this, div_lt_one (by positivity)]; exact hsq
    have hLHS : soActHalfSmash (θ := θ') (X := X) (stabSwapRot hN hNN')
        (suspThetaCollapseMapAt s T r hr0 hrT f z) =
        halfSmashMk (s.f x) (soActThom (θ := θ') (stabSwapRot hN hNN')
          (thetaClampStructMap f (suspMk (mthetaBase θ) (thomMk dp) sI))) := by
      change soActHalfSmash (θ := θ') (X := X) (stabSwapRot hN hNN')
        (halfSmashClampStructMap X f (suspMk _ (thetaCollapseMapAt s T r hr0 hrT y) sI)) = _
      rw [show thetaCollapseMapAt s T r hr0 hrT y = halfSmashMk (s.f x) (thomMk dp) from
        thetaCollapseFunAt_of_mem s T hr0 hy hv_lt, halfSmashClampStructMap_suspMk_halfSmashMk]; rfl
    rw [hLHS, thetaClampStructMap_mk_lt f dp sI hlt1]
    have hheq : ∀ {b₁ b₂ : θ'.B} (hb : b₁ = b₂) (v₁ : θ'.tautBundle b₁) (v₂ : θ'.tautBundle b₂),
        v₁.1 = v₂.1 → HEq v₁ v₂ := by rintro _ _ rfl _ _ h; exact heq_of_eq (Subtype.ext h)
    have hb_eq : SOEquivariantStructure.act (stabSwapRot hN hNN') (f.toFun (s.lift.lift x)) =
        (thetaStabilize f s).lift.lift (T'.retract ⟨z, hz'⟩) :=
      congrArg (fun a => SOEquivariantStructure.act (stabSwapRot hN hNN') (f.toFun (s.lift.lift a))) hret'.symm
    refine congrArg₂ (halfSmashMk (y₀ := mthetaBase θ')) (congrArg s.f hret'.symm)
      (congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext hb_eq (hheq hb_eq _ _ ?_))))
    change soActVec (stabSwapRot hN hNN') (snocPad hNN' (r⁻¹ • padVec hN v) (2 * sI.1 - 1)) =
      r⁻¹ • padVec (by omega : n + (k + 1) ≤ N') (T'.fiberVec ⟨z, hz'⟩)
    rw [h2s, snocPad_smul, hfv', ← stabSwapRot_snocPad_padVec hN hNN' v u]
    ext i; change ((stabSwapRot hN hNN').1 *ᵥ (r⁻¹ • (snocPad hNN' (padVec hN v) u : Fin N' → ℝ))) i = _
    rw [Matrix.mulVec_smul]; rfl
  · have hRHS : thetaCollapseMapAt (thetaStabilize f s) T' r hr0 hrT' z =
        halfSmashBasepoint X (Mθ θ') (mthetaBase θ') := by
      by_cases hz' : z ∈ T'.nbhd
      · refine thetaCollapseFunAt_of_ge (thetaStabilize f s) T' hr0 hz' (not_lt.mp fun hlt' => hcase ?_)
        set x := T'.retract ⟨z, hz'⟩; set w := T'.fiberVec ⟨z, hz'⟩
        have hzy : y = s.e x + splitInit w := by
          simpa [y, x, w, thetaStabilize, hpad_snoc, map_add] using congrArg splitInit (T'.val_eq_emb_add_fiberVec ⟨z, hz'⟩)
        have hzu' : u = splitLast w := by
          simpa [u, x, w, thetaStabilize, hpad_snoc, map_add] using congrArg splitLast (T'.val_eq_emb_add_fiberVec ⟨z, hz'⟩)
        have hnsq : ‖splitInit w‖ ^ 2 + u ^ 2 = ‖w‖ ^ 2 := by
          rw [hzu', EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          change (∑ i : Fin (n + k), ‖w i.castSucc‖ ^ 2) + (w (Fin.last (n + k))) ^ 2 =
            ∑ i : Fin (n + k + 1), ‖w i‖ ^ 2
          simp only [Real.norm_eq_abs, sq_abs]
          exact (Fin.sum_univ_castSucc (n := n + k) fun i : Fin (n + k + 1) => (w i) ^ 2).symm
        let p : NormalOpenDiskBundle n s.e T.radius :=
          ⟨⟨(x, splitInit w), (normalSubspace_padVec_succ_iff s.e_smooth x w).mp (T'.fiberVec_mem_normal ⟨z, hz'⟩)⟩,
            lt_of_lt_of_le (by nlinarith [sq_nonneg u, norm_nonneg (splitInit w), norm_nonneg w]) hrT⟩
        have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = y := (T.diffeo_val p).trans hzy.symm
        have hy : y ∈ T.nbhd := hdp ▸ (T.diffeo p).2
        have hfv : T.fiberVec ⟨y, hy⟩ = splitInit w := by
          let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) s.e_smooth s.e_imm
          rw [show (⟨y, hy⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm,
            TubularNeighborhood.fiberVec, T.diffeo.symm_apply_apply]
        exact ⟨hy, by rw [hfv, hnsq]; nlinarith [norm_nonneg w]⟩
      · exact thetaCollapseFunAt_of_not_mem (thetaStabilize f s) T' hr0 hz'
    rw [hRHS]
    change soActHalfSmash (θ := θ') (X := X) (stabSwapRot hN hNN')
      (halfSmashClampStructMap X f (suspMk _ (thetaCollapseMapAt s T r hr0 hrT y) sI)) = _
    by_cases hy : y ∈ T.nbhd
    · by_cases hv_lt : ‖T.fiberVec ⟨y, hy⟩‖ < r
      · have hsq_ge : r ^ 2 ≤ ‖T.fiberVec ⟨y, hy⟩‖ ^ 2 + u ^ 2 := not_lt.mp fun hlt => hcase ⟨hy, hlt⟩
        by_cases hu : |u| < r
        · have h2s : 2 * sI.1 - 1 = r⁻¹ * u := two_projIcc_sub_one_eq hr0 hu
          set dp := mkThetaDiskPoint s hr0 (T.fiberVec_mem_normal ⟨y, hy⟩) hv_lt
          have hge1 : 1 ≤ ‖dp.1.2.1‖ ^ 2 + (2 * sI.1 - 1) ^ 2 := by
            change 1 ≤ ‖r⁻¹ • padVec hN (T.fiberVec ⟨y, hy⟩)‖ ^ 2 + (2 * sI.1 - 1) ^ 2
            rw [h2s, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), norm_padVec]
            have : (r⁻¹ * ‖T.fiberVec ⟨y, hy⟩‖) ^ 2 + (r⁻¹ * u) ^ 2 = (‖T.fiberVec ⟨y, hy⟩‖ ^ 2 + u ^ 2) / r ^ 2 := by
              field_simp [hr0.ne']
            rw [this, one_le_div (by positivity)]; exact hsq_ge
          rw [show thetaCollapseMapAt s T r hr0 hrT y = halfSmashMk (s.f (T.retract ⟨y, hy⟩)) (thomMk dp) from
            thetaCollapseFunAt_of_mem s T hr0 hy hv_lt, halfSmashClampStructMap_suspMk_halfSmashMk]
          change halfSmashMk (s.f (T.retract ⟨y, hy⟩)) (soActThom (θ := θ') (stabSwapRot hN hNN')
            (thetaClampStructMap f (suspMk (mthetaBase θ) (thomMk dp) sI))) = _
          rw [thetaClampStructMap_mk_ge f dp sI hge1, soActThom_base, halfSmashMk_base]
        · rcases le_abs.mp (not_lt.mp hu) with hpos | hneg
          · have h1 : sI = 1 := Set.projIcc_of_right_le zero_le_one (by have : 1 ≤ u / r := (le_div_iff₀ hr0).mpr (by linarith); linarith)
            rw [h1, suspMk_eq_basepoint (Or.inr (Or.inr rfl))]; rfl
          · have h0 : sI = 0 := Set.projIcc_of_le_left zero_le_one (by have : u / r ≤ -1 := (div_le_iff₀ hr0).mpr (by linarith); linarith)
            rw [h0, suspMk_eq_basepoint (Or.inr (Or.inl rfl))]; rfl
      · rw [show thetaCollapseMapAt s T r hr0 hrT y = _ from thetaCollapseFunAt_of_ge s T hr0 hy (not_lt.mp hv_lt),
          suspMk_eq_basepoint (Or.inl rfl)]; rfl
    · rw [show thetaCollapseMapAt s T r hr0 hrT y = _ from thetaCollapseFunAt_of_not_mem s T hr0 hy,
        suspMk_eq_basepoint (Or.inl rfl)]; rfl

/-- Stabilization homomorphism `Ω_n^{θ}(X) →+ Ω_n^{θ'}(X)` intertwining `thetaPontryaginThomEquiv`
with `halfSmashStructMap X f ∘ suspHomotopyHom`. -/
def thetaStabilizeHom {n k N N' : ℕ} (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) (hNN' : N + 1 ≤ N')
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    [SOEquivariantStructure θ] [SOEquivariantStructure θ'] (X : Type*) [TopologicalSpace X]
    (f : TangentialHom (padStructure θ.stabilize hNN') θ') :
    ThetaBordismGroup n k N h2 hN2 θ X →+
      ThetaBordismGroup n (k + 1) N' (by omega) (by omega) θ' X :=
  letI : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  letI : Nontrivial (Fin (n + (k + 1))) := fin_nontrivial_of_two_le (by omega)
  ((thetaPontryaginThomEquiv n (k + 1) N' (by omega) (by omega) θ' X).symm.toAddMonoidHom.comp
    ((inducedAddHom (n + k + 1) (halfSmashStructMap X f) (halfSmashStructMap_base X f)).comp
      (suspHomotopyHom (n + k) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))))).comp
    (thetaPontryaginThomEquiv n k N h2 hN2 θ X).toAddMonoidHom

/-- `thetaStabilizeHom` sends `[s]` to `[thetaStabilize f s]`. -/
theorem thetaStabilizeHom_mk {n k N N' : ℕ} (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) (hNN' : N + 1 ≤ N')
    {θ : TangentialStructure k N} {θ' : TangentialStructure (k + 1) N'}
    [SOEquivariantStructure θ] [SOEquivariantStructure θ'] (X : Type*) [TopologicalSpace X]
    (f : TangentialHom (padStructure θ.stabilize hNN') θ')
    (s : ThetaSingularManifold n k N (by omega) θ X) :
    thetaStabilizeHom h2 hN2 hNN' X f (ThetaBordismGroup.mk s) =
      ThetaBordismGroup.mk (thetaStabilize f s) := by
  let _ : Nontrivial (Fin (n + k)) := fin_nontrivial_of_two_le h2
  let _ : Nontrivial (Fin (n + (k + 1))) := fin_nontrivial_of_two_le (by omega)
  apply (thetaPontryaginThomEquiv n (k + 1) N' (by omega) (by omega) θ' X).injective
  rw [show (thetaPontryaginThomEquiv n (k + 1) N' (by omega) (by omega) θ' X)
      (thetaStabilizeHom h2 hN2 hNN' X f (ThetaBordismGroup.mk s)) =
      inducedAddHom (n + k + 1) (halfSmashStructMap X f) (halfSmashStructMap_base X f)
        (suspHomotopyHom (n + k) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
          (thetaPontryaginThomClass s)) from
    (thetaPontryaginThomEquiv n (k + 1) N' (by omega) (by omega) θ' X).apply_symm_apply _]
  change inducedAddHom (n + k + 1) (halfSmashStructMap X f) (halfSmashStructMap_base X f)
      (suspHomotopyHom (n + k) _ (thetaPontryaginThomClass s)) =
    thetaPontryaginThomClass (thetaStabilize f s)
  obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj
  obtain ⟨T'⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n (k + 1))
    (thetaStabilize f s).e_smooth (thetaStabilize f s).e_imm (thetaStabilize f s).e_inj
  let r := min T.radius T'.radius
  have hr0 : 0 < r := lt_min T.radius_pos T'.radius_pos
  have hrT : r ≤ T.radius := min_le_left _ _
  have hrT' : r ≤ T'.radius := min_le_right _ _
  rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T,
    thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) (thetaStabilize f s) T',
    ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass s T r hr0 hrT,
    ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass (thetaStabilize f s) T' r hr0 hrT',
    inducedAddHom_halfSmashStructMap_eq_clamp (n + k + 1) X f,
    inducedAddHom_halfSmashClamp_susp_eq s T r hr0 hrT f]
  have hrot : inducedAddHom (n + k + 1) (soActHalfSmash (θ := θ') (X := X) (stabSwapRot (by omega : n + k ≤ N) hNN'))
      (soActHalfSmash_base _) (homotopyGroupClassOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrT f) _
        (ptSupportRadius T + r + 1) (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrT f hz)) =
      homotopyGroupClassOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrT f) _
        (ptSupportRadius T + r + 1) (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrT f hz) :=
    congrFun (congrArg DFunLike.coe (inducedAddHom_soActHalfSmash_eq_id (n + k + 1) (θ := θ') (X := X)
      (stabSwapRotPath (by omega : n + k ≤ N) hNN') (stabSwapRotPath_zero _ _))) _
  rw [← hrot]
  have hcomp_pt : inducedAddHom (n + k + 1) (soActHalfSmash (θ := θ') (X := X) (stabSwapRot (by omega : n + k ≤ N) hNN'))
      (soActHalfSmash_base _) (homotopyGroupClassOfBallSupport (suspThetaCollapseMapAt s T r hr0 hrT f) _
        (ptSupportRadius T + r + 1) (fun _ hz => suspThetaCollapseMapAt_support s T r hr0 hrT f hz)) =
      homotopyGroupClassOfBallSupport ((soActHalfSmash (θ := θ') (X := X) (stabSwapRot (by omega : n + k ≤ N) hNN')).comp
        (suspThetaCollapseMapAt s T r hr0 hrT f)) _ (ptSupportRadius T + r + 1)
        (fun z hz => by
          change soActHalfSmash _ (suspThetaCollapseMapAt s T r hr0 hrT f z) = _
          rw [suspThetaCollapseMapAt_support s T r hr0 hrT f hz, soActHalfSmash_base]) := by
    apply congrArg Additive.ofMul
    change inducedMap (n + k + 1) (soActHalfSmash (θ := θ') (stabSwapRot (by omega : n + k ≤ N) hNN'))
        (soActHalfSmash_base _) (spherePointedHomotopyClassEquivPi (n + k + 1) _ (PointedHomotopyClass.mk _)) =
      spherePointedHomotopyClassEquivPi (n + k + 1) _ (PointedHomotopyClass.mk _)
    rw [← spherePointedHomotopyClassEquivPi_postcomp (n + k + 1)
      ⟨soActHalfSmash (θ := θ') (stabSwapRot (by omega : n + k ≤ N) hNN'), soActHalfSmash_base _⟩]
    refine congrArg (spherePointedHomotopyClassEquivPi (n + k + 1) _) (congrArg PointedHomotopyClass.mk ?_)
    ext w
    cases h : (onePointEuclideanHomeoSphere (n + k + 1)).symm w using OnePoint.rec with
    | infty =>
      rw [show w = smoothSphereBasepoint (n + k + 1) by simpa using congrArg (onePointEuclideanHomeoSphere (n + k + 1)) h]
      change soActHalfSmash _ (extendOfBallSupport _ _ _ _ (smoothSphereBasepoint _)) =
        extendOfBallSupport _ _ _ _ (smoothSphereBasepoint _)
      simp only [extendOfBallSupport, extendOfCompactSupport_apply_base, soActHalfSmash_base]
    | coe y =>
      rw [show w = onePointEuclideanHomeoSphere (n + k + 1) (y : OnePoint (EuclideanSpace ℝ (Fin (n + k + 1)))) by
        simpa using congrArg (onePointEuclideanHomeoSphere (n + k + 1)) h]
      change soActHalfSmash _ (extendOfBallSupport _ _ _ _ (onePointEuclideanHomeoSphere (n + k + 1) (y : OnePoint _))) =
        extendOfBallSupport _ _ _ _ (onePointEuclideanHomeoSphere (n + k + 1) (y : OnePoint _))
      simp only [extendOfBallSupport, extendOfCompactSupport_apply_coe]; rfl
  rw [hcomp_pt]
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _
    ⟨fun p => thetaCollapseMapAt (thetaStabilize f s) T' r hr0 hrT' p.2,
      (thetaCollapseMapAt (thetaStabilize f s) T' r hr0 hrT').continuous.comp continuous_snd⟩
    (fun z => (soActHalfSmash_suspThetaCollapseMapAt_eq f s T T' r hr0 hrT hrT' z).symm)
    (fun _ => rfl) (R := ptSupportRadius T')
    (fun _ z hz => thetaCollapseMapAt_eq_basepoint_outside_ball (thetaStabilize f s) T' r hr0 hrT' hz)

end GeometricStabilization

/-! ### 2. Stabilization on `π₁(MSpin)` and `π₁ˢ(MSpin) ≃+ ZMod 2` -/

section StablePi1MSpin

/-- Degree-casting isomorphism on `PointedHomotopyGroup` along `h : m₁ = m₂`. -/
def piDegCast {m₁ m₂ : ℕ} (h : m₁ = m₂) [Nontrivial (Fin m₁)] [Nontrivial (Fin m₂)]
    {X : Type*} [TopologicalSpace X] {x₀ : X} :
    PointedHomotopyGroup m₁ X x₀ ≃+ PointedHomotopyGroup m₂ X x₀ := by
  subst h; exact AddEquiv.refl _

private lemma s1Lie_stabilize_mk_eq {k N N' m m' : ℕ} (hk : 2 ≤ k) (hN : 1 + k ≤ N)
    (hNN' : N + 1 ≤ N') (hmm' : m ≤ m') (h2' : 2 ≤ 1 + (k + 1)) (hN2' : 1 + (k + 1) + 2 ≤ N') :
    (ThetaBordismGroup.mk (thetaStabilize (spinStabHom k N N' m m' hNN' hmm')
        (s1LieSpinThetaManifoldK.{0} k N m hk hN)) :
      ThetaBordismGroup 1 (k + 1) N' h2' hN2' (spinStructure (k + 1) N' m') PUnit.{1}) =
      ThetaBordismGroup.mk (s1LieSpinThetaManifoldK.{0} (k + 1) N' m' (by omega) (by omega)) := by
  have he_eq : ∀ x : SmoothSphere 1,
      (padVec (Nat.le_succ (1 + k))) (s1Embed k (by omega) x) = s1Embed (k + 1) (by omega) x := fun x => by
    ext i; by_cases hi : i.1 < 2
    · simp [s1Embed, padVec_apply_lt, show i.1 < 1 + k by omega, hi]
    · by_cases hik : i.1 < 1 + k
      · simp [s1Embed, padVec_apply_lt, hik, padVec_apply_ge, show 2 ≤ i.1 by omega]
      · simp [s1Embed, padVec_apply_ge, show 1 + k ≤ i.1 by omega, show 2 ≤ i.1 by omega]
  have hlift : ∀ x : SmoothSphere 1,
      (thetaStabilize (spinStabHom k N N' m m' hNN' hmm') (s1LieSpinThetaManifoldK.{0} k N m hk hN)).lift.lift x =
        (s1LieSpinThetaManifoldK.{0} (k + 1) N' m' (by omega) (by omega)).lift.lift x := fun x => by
    let Rmat : ∀ d, Matrix (Fin d) (Fin d) ℝ := fun d => Matrix.of fun r s =>
      if r.1 = 0 ∧ s.1 = 0 then x.1 0 else if r.1 = 0 ∧ s.1 = 1 then -(x.1 1)
      else if r.1 = 1 ∧ s.1 = 0 then x.1 1 else if r.1 = 1 ∧ s.1 = 1 then x.1 0 else if r = s then 1 else 0
    apply congrArg (Quotient.mk _); apply principalTotalEquivProd.injective; refine Prod.ext ?_ ?_
    · apply Subtype.ext; ext i a
      change ((stabSwapRot hN hNN').1 *ᵥ (fun r : Fin N' => (stabilizeStiefel hNN'
        (padStiefel hN (_ • s1NormalFrame k (by omega) x))).1 r a)) i =
        (padStiefel (by omega : 1 + (k + 1) ≤ N') (_ • s1NormalFrame (k + 1) (by omega) x)).1 i a
      rw [show (fun r : Fin N' => (stabilizeStiefel hNN' _).1 r a) =
          (EuclideanSpace.equiv (Fin N') ℝ).symm (fun r : Fin N' => (stabilizeStiefel hNN' _).1 r a) from rfl,
        stabSwapRot_mulVec hN hNN']
      have hpad_zero : ∀ (F : Stiefel k (1 + k)) (r : Fin N') (hr : 1 + k ≤ r.1) (a' : Fin k),
          (stabilizeStiefel hNN' (padStiefel hN F)).1 r a'.castSucc = 0 := by
        intro F r hr a'
        change Fin.lastCases (motive := fun _ => ℝ) (if r.1 = N then (1 : ℝ) else 0)
          (fun b => if h : r.1 < N then (padStiefel hN F).1 ⟨r.1, h⟩ b else (0 : ℝ)) a'.castSucc = 0
        rw [Fin.lastCases_castSucc]; split_ifs with h
        · change (if h' : r.1 < 1 + k then F.1 ⟨r.1, h'⟩ a' else (0 : ℝ)) = 0; rw [dif_neg (not_lt.mpr hr)]
        · rfl
      have hlast : ∀ (F : Stiefel k (1 + k)) (r : Fin N'), (stabilizeStiefel hNN' (padStiefel hN F)).1 r (Fin.last k) =
          if r.1 = N then 1 else 0 := fun F r => by
        change Fin.lastCases (motive := fun _ => ℝ) (if r.1 = N then 1 else 0)
          (fun b => if h : r.1 < N then (padStiefel hN F).1 ⟨r.1, h⟩ b else 0) (Fin.last k) = _; rw [Fin.lastCases_last]
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · simp_rw [hlast]
        have hRHS : (if hi : i.1 < 1 + (k + 1) then ((s1NormalFrame (k + 1) (by omega) x).1 * (Rmat (k + 1))ᵀ) ⟨i.1, hi⟩ (Fin.last k) else 0) =
            if i.1 = 1 + k then 1 else 0 := by
          by_cases hi : i.1 < 1 + (k + 1)
          · rw [dif_pos hi, Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)]
            · rw [show (Rmat (k + 1))ᵀ (Fin.last k) (Fin.last k) = 1 by simp [Rmat, show k ≠ 0 by omega, show k ≠ 1 by omega], mul_one]
              change (if k = 0 then _ else if i.1 = k + 1 then 1 else 0) = _
              rw [if_neg (by omega)]; simp only [Nat.add_comm 1 k]
            · intro b _ hne; rw [show (Rmat (k + 1))ᵀ b (Fin.last k) = 0 by
                simp only [Rmat, Matrix.transpose_apply, Matrix.of_apply, Fin.val_last]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg hne.symm], mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [dif_neg hi, if_neg (by omega)]
        change _ = if hi : i.1 < 1 + (k + 1) then ((s1NormalFrame (k + 1) (by omega) x).1 * (Rmat (k + 1))ᵀ) ⟨i.1, hi⟩ (Fin.last k) else 0
        rw [hRHS]; split_ifs <;> simp_all <;> omega
      · by_cases hi : i.1 < 1 + k
        · have hLHS : ∀ (F : Stiefel k (1 + k)), (if hlt : 1 + k < N then
              if i.1 = 1 + k then (stabilizeStiefel hNN' (padStiefel hN F)).1 ⟨N, by omega⟩ a'.castSucc
              else if i.1 = N then -((stabilizeStiefel hNN' (padStiefel hN F)).1 ⟨1 + k, by omega⟩ a'.castSucc)
              else (stabilizeStiefel hNN' (padStiefel hN F)).1 i a'.castSucc
            else (stabilizeStiefel hNN' (padStiefel hN F)).1 i a'.castSucc) = F.1 ⟨i.1, hi⟩ a' := fun F => by
            split_ifs <;> [omega; omega; skip; skip]
            all_goals
              change Fin.lastCases (motive := fun _ => ℝ) (if i.1 = N then 1 else 0)
                (fun b => if h : i.1 < N then (padStiefel hN F).1 ⟨i.1, h⟩ b else 0) a'.castSucc = _
              rw [Fin.lastCases_castSucc, dif_pos (by omega)]
              change (if h' : i.1 < 1 + k then F.1 ⟨i.1, h'⟩ a' else 0) = _; rw [dif_pos hi]
          refine (hLHS _).trans ?_
          change ((s1NormalFrame k (by omega) x).1 * (Rmat k)ᵀ) ⟨i.1, hi⟩ a' =
            (if hi' : i.1 < 1 + (k + 1) then ((s1NormalFrame (k + 1) (by omega) x).1 * (Rmat (k + 1))ᵀ) ⟨i.1, hi'⟩ a'.castSucc else 0)
          rw [dif_pos (by omega), Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
            show (s1NormalFrame (k + 1) (by omega) x).1 ⟨i.1, by omega⟩ (Fin.last k) = 0 by
              change (if k = 0 then _ else if i.1 = k + 1 then 1 else 0) = 0; rw [if_neg (by omega), if_neg (by omega)],
            zero_mul, add_zero]
          exact Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·) rfl (by
            simp only [Rmat, Matrix.transpose_apply, Matrix.of_apply, Fin.val_castSucc, Fin.castSucc_inj])
        · have hLHS : ∀ (F : Stiefel k (1 + k)), (if hlt : 1 + k < N then
              if i.1 = 1 + k then (stabilizeStiefel hNN' (padStiefel hN F)).1 ⟨N, by omega⟩ a'.castSucc
              else if i.1 = N then -((stabilizeStiefel hNN' (padStiefel hN F)).1 ⟨1 + k, by omega⟩ a'.castSucc)
              else (stabilizeStiefel hNN' (padStiefel hN F)).1 i a'.castSucc
            else (stabilizeStiefel hNN' (padStiefel hN F)).1 i a'.castSucc) = 0 := fun F => by
            split_ifs <;> [exact hpad_zero F ⟨N, by omega⟩ (by omega) a';
              rw [hpad_zero F ⟨1 + k, by omega⟩ le_rfl a', neg_zero];
              exact hpad_zero F i (not_lt.mp hi) a'; exact hpad_zero F i (not_lt.mp hi) a']
          refine (hLHS _).trans ?_; symm
          change (if hi' : i.1 < 1 + (k + 1) then ((s1NormalFrame (k + 1) (by omega) x).1 * (Rmat (k + 1))ᵀ) ⟨i.1, hi'⟩ a'.castSucc else 0) = 0
          split_ifs with hi'
          · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ => Fin.lastCases ?_ (fun b' => ?_) b
            · rw [show (Rmat (k + 1))ᵀ (Fin.last k) a'.castSucc = 0 by
                simp only [Rmat, Matrix.transpose_apply, Matrix.of_apply, Fin.val_castSucc, Fin.val_last]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  if_neg (Fin.castSucc_ne_last a')], mul_zero]
            · rw [show (s1NormalFrame (k + 1) (by omega) x).1 ⟨i.1, hi'⟩ b'.castSucc = 0 by
                change (if b'.1 = 0 then (if h2 : i.1 < 2 then _ else 0) else if i.1 = b'.1 + 1 then 1 else 0) = 0
                split_ifs <;> first | rfl | omega, zero_mul]
          · rfl
    · apply Subtype.ext; apply PiLp.ext; rintro ⟨j, S⟩
      change (if hj : j.1 < m + 1 then (if Fin.last k ∉ S then
        (if ((⟨j.1, hj⟩ : Fin (m + 1)), S.preimage Fin.castSuccEmb
            (fun _ _ _ _ h => Fin.castSuccEmb.injective h)) =
          ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)), (∅ : Finset (Fin k))) then (1 : ℝ) else 0) else 0) else 0) =
        if (j, S) = ((⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)), (∅ : Finset (Fin (k + 1)))) then 1 else 0
      by_cases hj : j.1 = 0
      · have hj' : j = ⟨0, Nat.succ_pos m'⟩ := Fin.ext hj
        rw [dif_pos (by omega : j.1 < m + 1)]
        by_cases hS : S = ∅
        · subst hS; simp [hj']
        · rw [if_neg (show (j, S) ≠ ((⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)), (∅ : Finset (Fin (k + 1)))) from
            fun h => hS (congrArg Prod.snd h))]
          by_cases hL : Fin.last k ∉ S
          · rw [if_pos hL, if_neg]; intro heq; apply hS; ext a
            refine Fin.lastCases (by simp [hL]) (fun a' => ?_) a
            simpa [Finset.mem_preimage] using Finset.ext_iff.mp (congrArg Prod.snd heq) a'
          · rw [if_neg hL]
      · rw [if_neg (show (j, S) ≠ ((⟨0, Nat.succ_pos m'⟩ : Fin (m' + 1)), (∅ : Finset (Fin (k + 1)))) from
          fun h => hj (congrArg (fun p : Fin (m' + 1) => p.1) (congrArg Prod.fst h)))]
        by_cases h1 : j.1 < m + 1
        · rw [dif_pos h1]; by_cases h2 : Fin.last k ∉ S
          · rw [if_pos h2, if_neg (fun h3 => hj (congrArg (fun p : Fin (m + 1) => p.1) (congrArg Prod.fst h3)))]
          · rw [if_neg h2]
        · rw [dif_neg h1]
  exact ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega)
    (Diffeomorph.refl (𝓡 1) (SmoothSphere 1) ∞) (fun x => (he_eq x).symm) (fun _ => rfl) (fun x => (hlift x).symm)⟩

/-- Stabilization `spinStabHom` intertwines `piSpin1EquivZMod2` across all `(k, N, m) → (k + 1, N', m')`
in the stable range `2 < k`, `k + 3 ≤ N`, `N + 1 ≤ N'`, `2 ≤ m`, `m ≤ m'`. -/
theorem piSpin1EquivZMod2_comp_mspinStep (k N N' m m' : ℕ) (hk : 2 < k) (hN : k + 3 ≤ N)
    (hNN' : N + 1 ≤ N') (hm : 2 ≤ m) (hmm' : m ≤ m') :
    letI : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega)
    letI : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega)
    ∀ x : PointedHomotopyGroup (1 + k) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)),
      piSpin1EquivZMod2 (k + 1) N' m' (by omega) (by omega) (by omega)
        (inducedAddHom (1 + k + 1) (thetaStructMap (spinStabHom k N N' m m' hNN' hmm'))
          (thetaStructMap_base _) (suspHomotopyHom (1 + k) _ x)) =
      piSpin1EquivZMod2 k N m hk hN hm x := by
  let _ : Nontrivial (Fin (1 + k)) := fin_nontrivial_of_two_le (by omega)
  let _ : Nontrivial (Fin (1 + (k + 1))) := fin_nontrivial_of_two_le (by omega)
  intro x
  let θ := spinStructure k N m; let θ' := spinStructure (k + 1) N' m'
  let f := spinStabHom k N N' m m' hNN' hmm'
  have hcomm : ∀ z : PointedHomotopyGroup (1 + k) (HalfSmash PUnit (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ)),
      inducedAddHom (1 + k + 1) (thetaStructMap f) (thetaStructMap_base f)
        (suspHomotopyHom (1 + k) (mthetaBase θ) (halfSmashPUnitPiEquiv (1 + k) θ z)) =
      halfSmashPUnitPiEquiv (1 + k + 1) θ'
        (inducedAddHom (1 + k + 1) (halfSmashStructMap PUnit f) (halfSmashStructMap_base PUnit f)
          (suspHomotopyHom (1 + k) (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ)) z)) := fun z => by
    let e := halfSmashPUnitHomeomorph (Mθ θ) (mthetaBase θ)
    let e' := halfSmashPUnitHomeomorph (Mθ θ') (mthetaBase θ')
    have hnat := suspHomotopyHom_natural (y₀ := mthetaBase θ) (1 + k) ⟨e, e.continuous⟩ rfl z
    rw [show halfSmashPUnitPiEquiv (1 + k) θ z = inducedAddHom (y₀ := mthetaBase θ) (1 + k) ⟨e, e.continuous⟩ rfl z from rfl,
      ← hnat]
    have hmap : (thetaStructMap f).comp (suspMap ⟨e, e.continuous⟩ rfl) =
        (⟨e', e'.continuous⟩ : C(_, _)).comp (halfSmashStructMap PUnit f) := by
      ext w; induction w using Quotient.inductionOn with | h p =>
      rcases p with ⟨a, s⟩
      induction a using Quotient.inductionOn with | h o => cases o with
      | inr _ => rfl | inl xy => rcases xy with ⟨⟨⟩, y⟩; rfl
    rcases suspHomotopyHom (1 + k) (halfSmashBasepoint PUnit (Mθ θ) (mthetaBase θ)) z with a
    refine Quotient.inductionOn a fun q => congrArg Additive.ofMul (congrArg Quotient.mk' ?_)
    ext t; exact congrFun (congrArg DFunLike.coe hmap) (q t)
  set y := (thetaPontryaginThomPointEquiv.{0} 1 k N (by omega) (by omega) θ).symm x
  have hx : x = halfSmashPUnitPiEquiv (1 + k) θ (thetaPontryaginThomEquiv 1 k N (by omega) (by omega) θ PUnit y) :=
    ((thetaPontryaginThomPointEquiv.{0} 1 k N (by omega) (by omega) θ).apply_symm_apply x).symm
  rw [hx, hcomm, show inducedAddHom (1 + k + 1) (halfSmashStructMap PUnit f) (halfSmashStructMap_base PUnit f)
      (suspHomotopyHom (1 + k) _ (thetaPontryaginThomEquiv 1 k N (by omega) (by omega) θ PUnit y)) =
    thetaPontryaginThomEquiv 1 (k + 1) N' (by omega) (by omega) θ' PUnit
      (thetaStabilizeHom (by omega) (by omega) hNN' PUnit f y) from
    ((thetaPontryaginThomEquiv 1 (k + 1) N' (by omega) (by omega) θ' PUnit).apply_symm_apply _).symm]
  change thetaBordismSpin1EquivZMod2 (k + 1) N' m' (by omega) (by omega) (by omega)
      ((thetaPontryaginThomPointEquiv.{0} 1 (k + 1) N' (by omega) (by omega) θ').symm
        (thetaPontryaginThomPointEquiv.{0} 1 (k + 1) N' (by omega) (by omega) θ'
          (thetaStabilizeHom (by omega) (by omega) hNN' PUnit f y))) =
    thetaBordismSpin1EquivZMod2 k N m hk hN hm
      ((thetaPontryaginThomPointEquiv.{0} 1 k N (by omega) (by omega) θ).symm
        (thetaPontryaginThomPointEquiv.{0} 1 k N (by omega) (by omega) θ y))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  rcases thetaBordismGroup_spin1_eq_zero_or_s1Lie k N m hk hN hm y with hy0 | hyl
  · rw [hy0, map_zero, map_zero, map_zero]
  · rw [hyl, thetaStabilizeHom_mk, s1Lie_stabilize_mk_eq (by omega) (by omega) hNN' hmm' (by omega)]
    have hval : ∀ (k₁ N₁ m₁ : ℕ) (hk₁ : 2 < k₁) (hN₁ : k₁ + 3 ≤ N₁) (hm₁ : 2 ≤ m₁),
        thetaBordismSpin1EquivZMod2 k₁ N₁ m₁ hk₁ hN₁ hm₁
          (ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k₁ N₁ m₁ (by omega) (by omega))) =
        spinBordism1ParityHom (spinBordism1Class SpinManifold1.lieSpinCircleManifold) := fun k₁ N₁ m₁ hk₁ hN₁ hm₁ => by
      change spinBordism1ParityHom (thetaToSpinBordism1Hom k₁ N₁ m₁ (by omega) (by omega)
        (ThetaBordismGroup.mk (s1LieSpinThetaManifoldK k₁ N₁ m₁ (by omega) (by omega)))) = _
      rw [thetaToSpinBordism1Hom_s1Lie]
    rw [hval (k + 1) N' m' (by omega) (by omega) (by omega), hval k N m hk hN hm]

private lemma mspin1_shift : stableShift (1 : ℤ) = 1 := by decide
private lemma mspin1_deg : stableDeg (1 : ℤ) = 2 := by decide
private lemma mspin1_deg_eq (j : ℕ) : stableDeg 1 + j = 1 + (stableShift 1 + j) := by rw [mspin1_shift, mspin1_deg]; omega
private lemma mspin1_k_gt (j : ℕ) (hj : 2 ≤ j) : 2 < stableShift 1 + j := by rw [mspin1_shift]; omega
private lemma mspin1_N_ge (j : ℕ) : (stableShift 1 + j) + 3 ≤ mspinAmbientDim (stableShift 1 + j) := by simp [mspinAmbientDim]; omega
private lemma mspin1_m_ge (j : ℕ) : 2 ≤ mspinSpinorMult (stableShift 1 + j) := by simp [mspinSpinorMult]

/-- Level-`j` (`j ≥ 2`) isomorphism `π_{2+j}(MSpin_{1+j}) ≃+ ZMod 2`. -/
def mspin1LevelEquiv (j : ℕ) (hj : 2 ≤ j) :
    spectrumLevelGroup mspinSpectrum 1 j ≃+ ZMod 2 :=
  letI : Nontrivial (Fin (stableDeg 1 + j)) := fin_nontrivial_of_two_le (by rw [mspin1_deg]; omega)
  letI : Nontrivial (Fin (1 + (stableShift 1 + j))) := fin_nontrivial_of_two_le (by rw [mspin1_shift]; omega)
  (piDegCast (mspin1_deg_eq j)).trans
    (piSpin1EquivZMod2 (stableShift 1 + j) (mspinAmbientDim (stableShift 1 + j))
      (mspinSpinorMult (stableShift 1 + j)) (mspin1_k_gt j hj) (mspin1_N_ge j) (mspin1_m_ge j))

private lemma mspin1LevelEquiv_step (j : ℕ) (hj : 2 ≤ j) (x : spectrumLevelGroup mspinSpectrum 1 j) :
    mspin1LevelEquiv (j + 1) (by omega) (spectrumStepHom mspinSpectrum 1 j x) =
      mspin1LevelEquiv j hj x := by
  let _ : Nontrivial (Fin (stableDeg 1 + j)) := fin_nontrivial_of_two_le (by rw [mspin1_deg]; omega)
  let _ : Nontrivial (Fin (1 + (stableShift 1 + j))) := fin_nontrivial_of_two_le (by rw [mspin1_shift]; omega)
  let _ : Nontrivial (Fin (stableDeg 1 + (j + 1))) := fin_nontrivial_of_two_le (by rw [mspin1_deg]; omega)
  let _ : Nontrivial (Fin (1 + (stableShift 1 + (j + 1)))) := fin_nontrivial_of_two_le (by rw [mspin1_shift]; omega)
  have hcast : ∀ {a b : ℕ} (hab : a = b) [Nontrivial (Fin a)] [Nontrivial (Fin (a + 1))]
      [Nontrivial (Fin b)] [Nontrivial (Fin (b + 1))] (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      {x₀ : X} {y₀ : Y} (g : C(ReducedSuspension X x₀, Y)) (hg : g (suspBasepoint x₀) = y₀)
      (z : PointedHomotopyGroup a X x₀),
      piDegCast (congrArg (· + 1) hab) (inducedAddHom (a + 1) g hg (suspHomotopyHom a x₀ z)) =
        inducedAddHom (b + 1) g hg (suspHomotopyHom b x₀ (piDegCast hab z)) := by
    rintro a _ rfl _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  have hstep : piDegCast (mspin1_deg_eq (j + 1)) (spectrumStepHom mspinSpectrum 1 j x) =
      inducedAddHom (1 + (stableShift 1 + j) + 1)
        (thetaStructMap (mspinSpectrumData.stabHom (stableShift 1 + j))) (thetaStructMap_base _)
        (suspHomotopyHom (1 + (stableShift 1 + j)) _ (piDegCast (mspin1_deg_eq j) x)) :=
    hcast (mspin1_deg_eq j)
      (mspinSpectrum.space (stableShift 1 + j)) (mspinSpectrum.space (stableShift 1 + (j + 1)))
      (mspinSpectrum.structMap (stableShift 1 + j)) (mspinSpectrum.structMap_base (stableShift 1 + j)) x
  exact (congrArg (piSpin1EquivZMod2 (stableShift 1 + (j + 1)) (mspinAmbientDim (stableShift 1 + (j + 1)))
      (mspinSpinorMult (stableShift 1 + (j + 1))) (mspin1_k_gt (j + 1) (by omega))
      (mspin1_N_ge (j + 1)) (mspin1_m_ge (j + 1))) hstep).trans
    (piSpin1EquivZMod2_comp_mspinStep (stableShift 1 + j) (mspinAmbientDim (stableShift 1 + j))
      (mspinAmbientDim (stableShift 1 + j + 1)) (mspinSpinorMult (stableShift 1 + j))
      (mspinSpinorMult (stableShift 1 + j + 1)) (mspin1_k_gt j hj) (mspin1_N_ge j)
      (by simp [mspinAmbientDim]) (mspin1_m_ge j) (by simp [mspinSpinorMult]) _)

private lemma mspin_step1_bijective (j : ℕ) (hj : 2 ≤ j) :
    Function.Bijective (spectrumStepHom mspinSpectrum 1 j) := by
  have heq : (spectrumStepHom mspinSpectrum 1 j : _ → _) =
      (mspin1LevelEquiv (j + 1) (by omega)).symm ∘ mspin1LevelEquiv j hj :=
    funext fun x => ((mspin1LevelEquiv (j + 1) (by omega)).eq_symm_apply).mpr (mspin1LevelEquiv_step j hj x)
  rw [heq]; exact (mspin1LevelEquiv (j + 1) (by omega)).symm.bijective.comp (mspin1LevelEquiv j hj).bijective

/-- **Stable 1-stem of `MSpin`:** `π₁ˢ(MSpin) ≃+ ZMod 2`. -/
def pi1StableMSpinEquivZMod2 : stableHomotopyGroup mspinSpectrum 1 ≃+ ZMod 2 :=
  (SeqColimit.equivOfEventuallyBijective (spectrumStepHom mspinSpectrum 1) (r₀ := 2) (r := 2)
      le_rfl mspin_step1_bijective).symm.trans (mspin1LevelEquiv 2 le_rfl)

/-- Evaluation of `pi1StableMSpinEquivZMod2` on any level `r ≥ 2`. -/
theorem pi1StableMSpinEquivZMod2_of (r : ℕ) (hr : 2 ≤ r) (x : spectrumLevelGroup mspinSpectrum 1 r) :
    pi1StableMSpinEquivZMod2 (stableHomotopyGroupOf mspinSpectrum 1 r x) =
      mspin1LevelEquiv r hr x := by
  have hiter : ∀ {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (y : spectrumLevelGroup mspinSpectrum 1 s),
      mspin1LevelEquiv t (hs.trans hst) (iterStep (spectrumStepHom mspinSpectrum 1) hst y) = mspin1LevelEquiv s hs y := by
    intro s t hs hst y; induction t with
    | zero => omega
    | succ t' ih => rcases eq_or_lt_of_le hst with rfl | hlt
                    · simp
                    · rw [iterStep_succ _ (Nat.le_of_lt_succ hlt), mspin1LevelEquiv_step t' (hs.trans (Nat.le_of_lt_succ hlt)), ih (Nat.le_of_lt_succ hlt)]
  obtain ⟨y, hy⟩ := (SeqColimit.of_bijective_of_eventually_bijective (spectrumStepHom mspinSpectrum 1)
    (r₀ := 2) (r := 2) le_rfl mspin_step1_bijective).2 (stableHomotopyGroupOf mspinSpectrum 1 r x)
  rw [← hy, show pi1StableMSpinEquivZMod2 (SeqColimit.of (spectrumStepHom mspinSpectrum 1) 2 y) = mspin1LevelEquiv 2 le_rfl y from by
    unfold pi1StableMSpinEquivZMod2
    exact (AddEquiv.trans_apply _ _ _).trans (congrArg (mspin1LevelEquiv 2 le_rfl) (AddEquiv.symm_apply_apply _ y))]
  obtain ⟨m, h2m, hrm, hm⟩ := Quotient.exact hy; rw [← hiter le_rfl h2m y, hm, hiter hr hrm x]

/-- Concrete non-vacuous witness: `pi1StableMSpinEquivZMod2` hits `1 ≠ 0 ∈ ZMod 2`. -/
theorem pi1StableMSpin_nontrivial :
    ∃ x : stableHomotopyGroup mspinSpectrum 1, pi1StableMSpinEquivZMod2 x = 1 ∧ x ≠ 0 :=
  ⟨pi1StableMSpinEquivZMod2.symm 1, pi1StableMSpinEquivZMod2.apply_symm_apply 1, fun h =>
    one_ne_zero (α := ZMod 2) (by simpa [pi1StableMSpinEquivZMod2.apply_symm_apply] using congrArg pi1StableMSpinEquivZMod2 h)⟩

end StablePi1MSpin

end SymmetryPhysics.Topology.GeometricBordism.Theta
