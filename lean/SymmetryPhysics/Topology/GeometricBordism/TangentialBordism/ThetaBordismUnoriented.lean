/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismGroup
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSlab
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismGluing
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ZeroDimBordismNonzero

/-!
# Unoriented Recovery and Non-Triviality of `θ`-Bordism Groups

This file connects the general `θ`-bordism groups `ThetaBordismGroup n k N h2 hN2 θ X` to the
abstract smooth unoriented bordism groups `UnorientedBordismGroup n X` (`SmoothBordismCore.lean`):
1. `thetaBordismToUnorientedHom : ThetaBordismGroup n k N h2 hN2 θ X →+ UnorientedBordismGroup n X`,
   forgetting the Euclidean embedding and normal `θ`-lift via the compact manifold-with-boundary
   slab `ThetaBordism.toSmoothBordism`.
2. `thetaBordismToUnorientedHom_surjective`: for `θ = unorientedStructure k N` and `n + 1 ≤ k`,
   `thetaBordismToUnorientedHom` is surjective over every topological space `X` (via weak Whitney
   embedding `exists_weak_whitney_embedding`).
3. `collaredBordismDataToTheta`: converts any boundaryless collared bordism extension
   `CollaredBordismData s.e t.e` into a collared `ThetaBordism` for `θ = unorientedStructure k N`.
4. `thetaBordismToUnorientedHom_bijective` and `thetaBordismUnorientedEquiv`: for `n + 1 < k`,
   `thetaBordismToUnorientedHom` is an isomorphism `Ωₙ^{O(k, N)}(pt) ≃+ 𝔑ₙ(pt)`.
5. Concrete non-triviality checks: both `Ω₀^{O(2, 4)}(pt)` and `Ω₀^{SO(2, 4)}(pt)` are
   `Nontrivial`, witnessed by `pointOThetaManifold` and `pointSOThetaManifold`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Forgetful homomorphism `Ωₙ^θ(X) →+ 𝔑ₙ(X)` and surjectivity for `O` -/

section ForgetfulAndSurjective

/-- Canonical forgetful group homomorphism `Ωₙ^θ(X) →+ 𝔑ₙ(X)` forgetting the Euclidean embedding
and normal `θ`-structure via the compact manifold-with-boundary slab `ThetaBordism.toSmoothBordism`. -/
def thetaBordismToUnorientedHom {n k N : ℕ} (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X] :
    ThetaBordismGroup n k N h2 hN2 θ X →+ UnorientedBordismGroup n X where
  toFun := Quotient.lift (fun s => UnorientedBordismGroupK.mk s.toHausdorff)
    fun _ _ ⟨B⟩ => Quotient.sound ⟨B.toSmoothBordism⟩
  map_zero' := Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) PEmpty ∞)
    fun x => x.elim⟩
  map_add' a b := Quotient.inductionOn₂ a b fun s t =>
    Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) (s.M ⊕ t.M) ∞)
      fun z => by cases z <;> rfl⟩

@[simp] lemma thetaBordismToUnorientedHom_mk {n k N : ℕ} (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X] (s : ThetaSingularManifold n k N (by omega) θ X) :
    thetaBordismToUnorientedHom h2 hN2 (ThetaBordismGroup.mk s) =
      UnorientedBordismGroupK.mk s.toHausdorff := rfl

/-- Over every topological space `X`, when `n + 1 ≤ k`, the forgetful homomorphism from unoriented
`θ`-bordism `Ωₙ^{O(k, N)}(X)` to `UnorientedBordismGroup n X` is surjective (by weak Whitney
embedding into `ℝ^{n+k}`). -/
theorem thetaBordismToUnorientedHom_surjective {n k N : ℕ} (hnk : n + 1 ≤ k)
    (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) {X : Type*} [TopologicalSpace X] :
    Function.Surjective (thetaBordismToUnorientedHom (n := n) (k := k) (N := N) h2 hN2
      (θ := unorientedStructure k N) (X := X)) := by
  intro c
  refine Quotient.inductionOn c fun s => ?_
  obtain ⟨e, he_sm, he_inj, he_imm⟩ :=
    exists_weak_whitney_embedding (n := n) (d := n + k) (by omega) (M := s.M)
  let sθ : ThetaSingularManifold n k N (by omega) (unorientedStructure k N) X :=
    { M := s.M
      e := e, e_smooth := he_sm, e_inj := he_inj, e_imm := he_imm
      f := ⟨s.f, s.hf⟩
      lift := ⟨⟨normalGaussMap n e he_imm (by omega),
        continuous_normalGaussMap he_sm he_imm (by omega)⟩, fun _ => rfl⟩ }
  refine ⟨ThetaBordismGroup.mk sθ, ?_⟩
  exact Quotient.sound ⟨SmoothBordism.ofDiffeomorph (Diffeomorph.refl (𝓡 n) s.M ∞) fun _ => rfl⟩

end ForgetfulAndSurjective

/-! ### 2. Smoothness across an immersion and `CollaredBordismData → ThetaBordism` -/

section CollaredDataToTheta

/-- If `e : M → ℝ^D` is a smooth immersion (`m ≤ D`), `g : P → M` is continuous at `p₀`, and
`e ∘ g` is `C^∞` at `p₀`, then `g` is `C^∞` at `p₀` (via the local normal exponential inverse). -/
private lemma contMDiffAt_of_comp_immersion {m D : ℕ} (hmD : m ≤ D)
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [IsManifold (𝓡 m) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin D)} (he : ContMDiff (𝓡 m) (𝓡 D) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 m) (𝓡 D) e x))
    {g : P → M} {p₀ : P} (hg_cont : ContinuousAt g p₀)
    (hcomp : ContMDiffAt IP (𝓡 D) ∞ (e ∘ g) p₀) :
    ContMDiffAt IP (𝓡 m) ∞ g p₀ := by
  let _ := chartedSpaceNormalBundle hmD he himm
  have _ := isManifold_normalBundle hmD he himm
  obtain ⟨φ, hφ_mem, hφ_eq, hφ_symm⟩ := exists_normalExp_localDiffeo_at_zero hmD he himm (g p₀)
  have hzero_cont : Continuous (normalZeroSection m e) :=
    (continuous_id.prodMk continuous_const).subtype_mk _
  have hpre : {p : P | normalZeroSection m e (g p) ∈ φ.source} ∈ 𝓝 p₀ :=
    (hzero_cont.continuousAt.comp hg_cont).preimage_mem_nhds (φ.open_source.mem_nhds hφ_mem)
  have he_mem : e (g p₀) ∈ φ.target := by
    have h1 : φ (normalZeroSection m e (g p₀)) = e (g p₀) := by
      rw [hφ_eq _ hφ_mem]; simp [normalExp, normalZeroSection]
    rw [← h1]; exact φ.map_source hφ_mem
  have h_retr : ContMDiffAt IP (𝓡 m) ∞ (fun p => normalBundleProj m e (φ.symm (e (g p)))) p₀ :=
    (contMDiff_normalBundleProj hmD he himm).contMDiffAt.comp p₀
      ((hφ_symm.contMDiffAt (φ.open_target.mem_nhds he_mem)).comp p₀ hcomp)
  refine h_retr.congr_of_eventuallyEq (Filter.Eventually.mono hpre fun p hp => ?_)
  have h1 : φ (normalZeroSection m e (g p)) = e (g p) := by
    rw [hφ_eq _ hp]; simp [normalExp, normalZeroSection]
  dsimp only; rw [← h1, φ.left_inv hp]; rfl

private lemma normalSubspace_opens_eq {m D : ℕ} {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
    (O : Opens U) {E : U → EuclideanSpace ℝ (Fin D)} (hE : ContMDiff (𝓡 m) (𝓡 D) ∞ E) (z : O) :
    normalSubspace m (fun w : O => E w.1) z = normalSubspace m E z.1 := by
  have hcomp : mfderiv (𝓡 m) (𝓡 D) (fun w : O => E w.1) z =
      (mfderiv (𝓡 m) (𝓡 D) E z.1).comp (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : O → U) z) :=
    mfderiv_comp z (hE z.1 |>.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (I := 𝓡 m) (n := ∞) z).mdifferentiableAt (by simp))
  have hpt : ∀ w' : TangentSpace (𝓡 m) z,
      ((mfderiv (𝓡 m) (𝓡 D) (fun w : O => E w.1) z) w' : EuclideanSpace ℝ (Fin D)) =
        (mfderiv (𝓡 m) (𝓡 D) E z.1) ((mfderiv (𝓡 m) (𝓡 m) (Subtype.val : O → U) z) w') :=
    fun w' => DFunLike.congr_fun hcomp w'
  have hbij := mfderiv_opens_subtype_val_bijective (m := m) O z
  have htan : tangentSubspace m (fun w : O => E w.1) z = tangentSubspace m E z.1 := by
    ext u
    constructor
    · rintro ⟨w', rfl⟩
      exact ⟨_, (hpt w').symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨w', hw'⟩ := hbij.2 w
      exact ⟨w', (hpt w').trans (congrArg (mfderiv (𝓡 m) (𝓡 D) E z.1) hw')⟩
  simp only [normalSubspace, htan]

/-- Convert a boundaryless collared bordism extension `C : CollaredBordismData s.e t.e` into a
collared `ThetaBordism` for `θ = unorientedStructure k N`. -/
def collaredBordismDataToTheta {n k N : ℕ} {hN : n + k ≤ N} (hN1 : n + k + 1 ≤ N)
    {s t : ThetaSingularManifold n k N hN (unorientedStructure k N) PUnit}
    (C : CollaredBordismData (s := s.toHausdorff) (t := t.toHausdorff) s.e t.e) :
    ThetaBordism hN1 s t := by
  letI := C.topU; letI := C.t2U; letI := C.chartedU; letI := C.manifoldU
  let δ : ℝ := min C.δ (1 / 8)
  have hδ_pos : 0 < δ := lt_min C.δ_pos (by norm_num)
  have hδ_leC : δ ≤ C.δ := min_le_left _ _
  have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
  have hτ_cont : Continuous (fun u : C.U => (C.E u) (Fin.last (n + k))) :=
    (EuclideanSpace.proj (Fin.last (n + k))).continuous.comp C.E_smooth.continuous
  let U_open : Opens C.U :=
    ⟨{u : C.U | u ∈ C.V ∧ -δ < (C.E u) (Fin.last (n + k)) ∧ (C.E u) (Fin.last (n + k)) < 1 + δ},
      C.V_open.inter ((isOpen_lt continuous_const hτ_cont).inter (isOpen_lt hτ_cont continuous_const))⟩
  let E' : U_open → EuclideanSpace ℝ (Fin (n + k + 1)) := fun z => C.E z.1
  have hE'_sm : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E' := C.E_smooth.comp contMDiff_subtype_val
  have hE'_inj : Injective E' := fun z₁ z₂ h =>
    Subtype.ext (C.E_inj (C.V_sub_K z₁.2.1) (C.V_sub_K z₂.2.1) h)
  have hE'_imm : ∀ z : U_open, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z) := fun z => by
    have hcomp : mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E' z =
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) C.E z.1).comp
          (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Subtype.val : U_open → C.U) z) :=
      mfderiv_comp z (C.E_smooth z.1 |>.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) z).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (C.E_imm z.1 (C.V_sub_K z.2.1)).comp
      (mfderiv_opens_subtype_val_bijective (m := n + 1) U_open z).1
  have hK_compact : CompactSpace C.K := isCompact_iff_compactSpace.mp C.K_compact
  have heK_ind : Topology.IsInducing (fun u : C.K => C.E u.1) :=
    ((C.E_smooth.continuous.comp continuous_subtype_val).isClosedEmbedding
      (fun u₁ u₂ h => Subtype.ext (C.E_inj u₁.2 u₂.2 h))).isInducing
  have hse_ind : Topology.IsInducing s.e :=
    (s.e_smooth.continuous.isClosedEmbedding s.e_inj).isInducing
  have hte_ind : Topology.IsInducing t.e :=
    (t.e_smooth.continuous.isClosedEmbedding t.e_inj).isInducing
  let OL : Opens U_open :=
    ⟨{z : U_open | (E' z) (Fin.last (n + k)) < δ},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_sm.continuous) continuous_const⟩
  let OR : Opens U_open :=
    ⟨{z : U_open | 1 - δ < (E' z) (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE'_sm.continuous)⟩
  have hL_memU : ∀ (x : s.M) (r : Set.Ioo (-δ) δ), C.leftPt x r.1 ∈ U_open := fun x r => by
    have hK := C.leftPt_mem_K x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC)
    have hE := C.leftPt_E x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC)
    have hτ : (C.E (C.leftPt x r.1)) (Fin.last (n + k)) = r.1 := by rw [hE, snocVec_last]
    exact ⟨C.mem_V_of_last _ hK (by linarith [r.2.1, hδ_le8]) (by linarith [r.2.2, hδ_le8]),
      by rw [hτ]; exact r.2.1, by rw [hτ]; linarith [r.2.2]⟩
  have hR_memU : ∀ (y : t.M) (r : Set.Ioo (1 - δ) (1 + δ)), C.rightPt y r.1 ∈ U_open := fun y r => by
    have hK := C.rightPt_mem_K y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8])
    have hE := C.rightPt_E y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8])
    have hτ : (C.E (C.rightPt y r.1)) (Fin.last (n + k)) = r.1 := by rw [hE, snocVec_last]
    exact ⟨C.mem_V_of_last _ hK (by linarith [r.2.1, hδ_le8]) (by linarith [r.2.2, hδ_le8]),
      by rw [hτ]; linarith [r.2.1, hδ_le8], by rw [hτ]; exact r.2.2⟩
  have hL_cap : ∀ z : OL, ∃ x : s.M, z.1.1 = C.leftPt x ((E' z.1) (Fin.last (n + k))) := fun z =>
    C.left_collar_capture z.1.1 (C.V_sub_K z.1.2.1) (by linarith [z.1.2.2.1, hδ_le8])
      (lt_of_lt_of_le z.2 hδ_leC)
  have hR_cap : ∀ z : OR, ∃ y : t.M, z.1.1 = C.rightPt y ((E' z.1) (Fin.last (n + k))) := fun z =>
    C.right_collar_capture z.1.1 (C.V_sub_K z.1.2.1)
      (by have hz : 1 - δ < (C.E z.1.1) (Fin.last (n + k)) := z.2; linarith [hδ_leC])
      (by linarith [z.1.2.2.2, hδ_le8])
  let leftCol : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ)) OL ∞ :=
    { toEquiv :=
        { toFun := fun p => ⟨⟨C.leftPt p.1 p.2.1, hL_memU p.1 p.2⟩, by
            change (C.E (C.leftPt p.1 p.2.1)) (Fin.last (n + k)) < δ
            rw [C.leftPt_E p.1 p.2.1 (by linarith [p.2.2.1, hδ_le8]) (lt_of_lt_of_le p.2.2.2 hδ_leC), snocVec_last]
            exact p.2.2.2⟩
          invFun := fun z => ((hL_cap z).choose, ⟨(E' z.1) (Fin.last (n + k)), z.1.2.2.1, z.2⟩)
          left_inv := fun ⟨x, r⟩ => by
            apply Prod.ext
            · have hspec := (hL_cap ⟨⟨C.leftPt x r.1, hL_memU x r⟩, by
                change (C.E (C.leftPt x r.1)) (Fin.last (n + k)) < δ
                rw [C.leftPt_E x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC), snocVec_last]
                exact r.2.2⟩).choose_spec
              have hE1 := C.leftPt_E x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC)
              have hτ : (C.E (C.leftPt x r.1)) (Fin.last (n + k)) = r.1 := by rw [hE1, snocVec_last]
              have hE2 := C.leftPt_E (hL_cap ⟨⟨C.leftPt x r.1, hL_memU x r⟩, by
                  change (C.E (C.leftPt x r.1)) (Fin.last (n + k)) < δ; rw [hτ]; exact r.2.2⟩).choose
                ((E' ⟨C.leftPt x r.1, hL_memU x r⟩) (Fin.last (n + k)))
                (by change -1 / 2 ≤ (C.E (C.leftPt x r.1)) (Fin.last (n + k)); rw [hτ]; linarith [r.2.1, hδ_le8])
                (by change (C.E (C.leftPt x r.1)) (Fin.last (n + k)) < C.δ; rw [hτ]; exact lt_of_lt_of_le r.2.2 hδ_leC)
              have hEq : snocVec (n + k) (s.e x, r.1) =
                  snocVec (n + k) (s.e (hL_cap ⟨⟨C.leftPt x r.1, hL_memU x r⟩, by
                    change (C.E (C.leftPt x r.1)) (Fin.last (n + k)) < δ; rw [hτ]; exact r.2.2⟩).choose,
                    (E' ⟨C.leftPt x r.1, hL_memU x r⟩) (Fin.last (n + k))) :=
                hE1.symm.trans ((congrArg C.E hspec).trans hE2)
              exact (s.e_inj (by simpa [projVec_snocVec] using congrArg (projVec (Nat.le_succ (n + k))) hEq)).symm
            · ext
              change (C.E (C.leftPt x r.1)) (Fin.last (n + k)) = r.1
              rw [C.leftPt_E x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC), snocVec_last]
          right_inv := fun z => Subtype.ext (Subtype.ext (hL_cap z).choose_spec.symm) }
      contMDiff_toFun := by
        intro p
        have hcontK : Continuous (fun q : s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) =>
            (⟨C.leftPt q.1 q.2.1, C.leftPt_mem_K q.1 q.2.1 (by linarith [q.2.2.1, hδ_le8])
              (lt_of_lt_of_le q.2.2.2 hδ_leC)⟩ : C.K)) := by
          rw [heK_ind.continuous_iff]
          have hsnoc : Continuous (fun q : s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) =>
              snocVec (n + k) (s.e q.1, q.2.1)) :=
            (snocVec (n + k)).continuous.comp
              ((s.e_smooth.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          exact hsnoc.congr fun q =>
            (C.leftPt_E q.1 q.2.1 (by linarith [q.2.2.1, hδ_le8]) (lt_of_lt_of_le q.2.2.2 hδ_leC)).symm
        have hcontU : Continuous (fun q : s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) =>
            (⟨C.leftPt q.1 q.2.1, hL_memU q.1 q.2⟩ : U_open)) :=
          (continuous_subtype_val.comp hcontK).subtype_mk _
        have hcomp : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) ∞
            (E' ∘ fun q : s.M × (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ) =>
              (⟨C.leftPt q.1 q.2.1, hL_memU q.1 q.2⟩ : U_open)) :=
          ((snocVec (n + k)).contDiff.contMDiff.comp
            ((s.e_smooth.comp contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))).congr
            fun q => C.leftPt_E q.1 q.2.1 (by linarith [q.2.2.1, hδ_le8]) (lt_of_lt_of_le q.2.2.2 hδ_leC)
        exact contMDiffAt_opens_mk
          (contMDiffAt_of_comp_immersion (by omega : n + 1 ≤ n + k + 1) hE'_sm hE'_imm
            hcontU.continuousAt (hcomp p))
      contMDiff_invFun := by
        intro z
        have hse_eq : ∀ w : OL, s.e (hL_cap w).choose = projVec (Nat.le_succ (n + k)) (E' w.1) := fun w => by
          have hspec := congrArg C.E (hL_cap w).choose_spec
          have hE2 := C.leftPt_E (hL_cap w).choose ((E' w.1) (Fin.last (n + k)))
            (by linarith [w.1.2.2.1, hδ_le8]) (lt_of_lt_of_le w.2 hδ_leC)
          have hEq : E' w.1 = snocVec (n + k) (s.e (hL_cap w).choose, (E' w.1) (Fin.last (n + k))) :=
            hspec.trans hE2
          simpa [projVec_snocVec] using (congrArg (projVec (Nat.le_succ (n + k))) hEq).symm
        have hcont1 : Continuous (fun w : OL => (hL_cap w).choose) := by
          rw [hse_ind.continuous_iff]
          exact ((projVec (Nat.le_succ (n + k))).continuous.comp
            (hE'_sm.continuous.comp continuous_subtype_val)).congr fun w => (hse_eq w).symm
        have hcd1 : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (fun w : OL => (hL_cap w).choose) z :=
          contMDiffAt_of_comp_immersion (Nat.le_add_right n k) s.e_smooth s.e_imm hcont1.continuousAt
            (((projVec (Nat.le_succ (n + k))).contDiff.contMDiff.comp
              (hE'_sm.comp contMDiff_subtype_val)).congr (fun w => hse_eq w) z)
        have hcd2 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
            (fun w : OL => (⟨(E' w.1) (Fin.last (n + k)), w.1.2.2.1, w.2⟩ :
              (⟨Set.Ioo (-δ) δ, isOpen_Ioo⟩ : Opens ℝ))) z :=
          contMDiffAt_opens_mk
            (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + k))).contDiff.contMDiff.comp
              (hE'_sm.comp contMDiff_subtype_val)) z)
        exact hcd1.prodMk hcd2 }
  let rightCol : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (t.M × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ)) OR ∞ :=
    { toEquiv :=
        { toFun := fun p => ⟨⟨C.rightPt p.1 p.2.1, hR_memU p.1 p.2⟩, by
            change 1 - δ < (C.E (C.rightPt p.1 p.2.1)) (Fin.last (n + k))
            rw [C.rightPt_E p.1 p.2.1 (by linarith [p.2.2.1, hδ_leC]) (by linarith [p.2.2.2, hδ_le8]), snocVec_last]
            exact p.2.2.1⟩
          invFun := fun z => ((hR_cap z).choose, ⟨(E' z.1) (Fin.last (n + k)), z.2, z.1.2.2.2⟩)
          left_inv := fun ⟨y, r⟩ => by
            apply Prod.ext
            · have hspec := (hR_cap ⟨⟨C.rightPt y r.1, hR_memU y r⟩, by
                change 1 - δ < (C.E (C.rightPt y r.1)) (Fin.last (n + k))
                rw [C.rightPt_E y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8]), snocVec_last]
                exact r.2.1⟩).choose_spec
              have hE1 := C.rightPt_E y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8])
              have hτ : (C.E (C.rightPt y r.1)) (Fin.last (n + k)) = r.1 := by rw [hE1, snocVec_last]
              have hE2 := C.rightPt_E (hR_cap ⟨⟨C.rightPt y r.1, hR_memU y r⟩, by
                  change 1 - δ < (C.E (C.rightPt y r.1)) (Fin.last (n + k)); rw [hτ]; exact r.2.1⟩).choose
                ((E' ⟨C.rightPt y r.1, hR_memU y r⟩) (Fin.last (n + k)))
                (by change 1 - C.δ < (C.E (C.rightPt y r.1)) (Fin.last (n + k)); rw [hτ]; linarith [r.2.1, hδ_leC])
                (by change (C.E (C.rightPt y r.1)) (Fin.last (n + k)) ≤ 3 / 2; rw [hτ]; linarith [r.2.2, hδ_le8])
              have hEq : snocVec (n + k) (t.e y, r.1) =
                  snocVec (n + k) (t.e (hR_cap ⟨⟨C.rightPt y r.1, hR_memU y r⟩, by
                    change 1 - δ < (C.E (C.rightPt y r.1)) (Fin.last (n + k)); rw [hτ]; exact r.2.1⟩).choose,
                    (E' ⟨C.rightPt y r.1, hR_memU y r⟩) (Fin.last (n + k))) :=
                hE1.symm.trans ((congrArg C.E hspec).trans hE2)
              exact (t.e_inj (by simpa [projVec_snocVec] using congrArg (projVec (Nat.le_succ (n + k))) hEq)).symm
            · ext
              change (C.E (C.rightPt y r.1)) (Fin.last (n + k)) = r.1
              rw [C.rightPt_E y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8]), snocVec_last]
          right_inv := fun z => Subtype.ext (Subtype.ext (hR_cap z).choose_spec.symm) }
      contMDiff_toFun := by
        intro p
        have hcontK : Continuous (fun q : t.M × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ) =>
            (⟨C.rightPt q.1 q.2.1, C.rightPt_mem_K q.1 q.2.1 (by linarith [q.2.2.1, hδ_leC])
              (by linarith [q.2.2.2, hδ_le8])⟩ : C.K)) := by
          rw [heK_ind.continuous_iff]
          have hsnoc : Continuous (fun q : t.M × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ) =>
              snocVec (n + k) (t.e q.1, q.2.1)) :=
            (snocVec (n + k)).continuous.comp
              ((t.e_smooth.continuous.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          exact hsnoc.congr fun q =>
            (C.rightPt_E q.1 q.2.1 (by linarith [q.2.2.1, hδ_leC]) (by linarith [q.2.2.2, hδ_le8])).symm
        have hcontU : Continuous (fun q : t.M × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ) =>
            (⟨C.rightPt q.1 q.2.1, hR_memU q.1 q.2⟩ : U_open)) :=
          (continuous_subtype_val.comp hcontK).subtype_mk _
        have hcomp : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) ∞
            (E' ∘ fun q : t.M × (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ) =>
              (⟨C.rightPt q.1 q.2.1, hR_memU q.1 q.2⟩ : U_open)) :=
          ((snocVec (n + k)).contDiff.contMDiff.comp
            ((t.e_smooth.comp contMDiff_fst).prodMk_space (contMDiff_subtype_val.comp contMDiff_snd))).congr
            fun q => C.rightPt_E q.1 q.2.1 (by linarith [q.2.2.1, hδ_leC]) (by linarith [q.2.2.2, hδ_le8])
        exact contMDiffAt_opens_mk
          (contMDiffAt_of_comp_immersion (by omega : n + 1 ≤ n + k + 1) hE'_sm hE'_imm
            hcontU.continuousAt (hcomp p))
      contMDiff_invFun := by
        intro z
        have hte_eq : ∀ w : OR, t.e (hR_cap w).choose = projVec (Nat.le_succ (n + k)) (E' w.1) := fun w => by
          have hspec := congrArg C.E (hR_cap w).choose_spec
          have hE2 := C.rightPt_E (hR_cap w).choose ((E' w.1) (Fin.last (n + k)))
            (by have hw : 1 - δ < (C.E w.1.1) (Fin.last (n + k)) := w.2; linarith [hδ_leC])
            (by linarith [w.1.2.2.2, hδ_le8])
          have hEq : E' w.1 = snocVec (n + k) (t.e (hR_cap w).choose, (E' w.1) (Fin.last (n + k))) :=
            hspec.trans hE2
          simpa [projVec_snocVec] using (congrArg (projVec (Nat.le_succ (n + k))) hEq).symm
        have hcont1 : Continuous (fun w : OR => (hR_cap w).choose) := by
          rw [hte_ind.continuous_iff]
          exact ((projVec (Nat.le_succ (n + k))).continuous.comp
            (hE'_sm.continuous.comp continuous_subtype_val)).congr fun w => (hte_eq w).symm
        have hcd1 : ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ (fun w : OR => (hR_cap w).choose) z :=
          contMDiffAt_of_comp_immersion (Nat.le_add_right n k) t.e_smooth t.e_imm hcont1.continuousAt
            (((projVec (Nat.le_succ (n + k))).contDiff.contMDiff.comp
              (hE'_sm.comp contMDiff_subtype_val)).congr (fun w => hte_eq w) z)
        have hcd2 : ContMDiffAt (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
            (fun w : OR => (⟨(E' w.1) (Fin.last (n + k)), w.2, w.1.2.2.2⟩ :
              (⟨Set.Ioo (1 - δ) (1 + δ), isOpen_Ioo⟩ : Opens ℝ))) z :=
          contMDiffAt_opens_mk
            (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (n + k))).contDiff.contMDiff.comp
              (hE'_sm.comp contMDiff_subtype_val)) z)
        exact hcd1.prodMk hcd2 }
  exact
    { L := 1, L_pos := zero_lt_one, δ := δ, δ_pos := hδ_pos, δ_lt := by linarith [hδ_le8]
      U := U_open, E := E', E_smooth := hE'_sm, E_inj := hE'_inj, E_imm := hE'_imm
      tau_bounds := fun z => z.2.2
      slab_compact := by
        let K_slab : Set C.U := C.K ∩ {u : C.U | 0 ≤ (C.E u) (Fin.last (n + k)) ∧ (C.E u) (Fin.last (n + k)) ≤ 1}
        have hK_slab_c : IsCompact K_slab :=
          C.K_compact.inter_right
            ((isClosed_le continuous_const hτ_cont).inter (isClosed_le hτ_cont continuous_const))
        have hsub : K_slab ⊆ U_open := fun u hu =>
          ⟨C.mem_V_of_last u hu.1 (by linarith [hu.2.1]) (by linarith [hu.2.2]),
            by linarith [hu.2.1, hδ_pos], by linarith [hu.2.2, hδ_pos]⟩
        have : CompactSpace K_slab := isCompact_iff_compactSpace.mp hK_slab_c
        have hcomp_img : IsCompact ((fun u : K_slab => (⟨u.1, hsub u.2⟩ : U_open)) '' Set.univ) :=
          isCompact_univ.image (continuous_subtype_val.subtype_mk _)
        convert hcomp_img using 1
        ext z; constructor
        · intro hz; exact ⟨⟨z.1, C.V_sub_K z.2.1, hz⟩, mem_univ _, Subtype.ext rfl⟩
        · rintro ⟨⟨u, hu⟩, _, rfl⟩; exact hu.2
      leftCollar := leftCol, rightCollar := rightCol
      leftCollar_E := fun x r => C.leftPt_E x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC)
      rightCollar_E := fun y r => C.rightPt_E y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8])
      F := ContinuousMap.const U_open PUnit.unit
      leftCollar_F := fun _ _ => rfl
      rightCollar_F := fun _ _ => rfl
      lift := ⟨⟨bordismNormalGaussMap n E' hE'_imm hN1,
        continuous_bordismNormalGaussMap hE'_sm hE'_imm hN1⟩, fun _ => rfl⟩
      leftCollar_lift := fun x r => by
        have hsx : s.lift.lift x = normalGaussMap n s.e s.e_imm hN x := s.lift.map_lift x
        change bordismNormalGaussMap n E' hE'_imm hN1 (leftCol (x, r)).1 = s.lift.lift x
        rw [hsx]
        exact bordismNormalGaussMap_eq_normalGaussMap_of_straight s.e_imm hE'_imm hN1 fun v => by
          rw [normalSubspace_opens_eq U_open C.E_smooth]
          exact C.left_normalSubspace x r.1 (by linarith [r.2.1, hδ_le8]) (lt_of_lt_of_le r.2.2 hδ_leC) v
      rightCollar_lift := fun y r => by
        have hty : t.lift.lift y = normalGaussMap n t.e t.e_imm hN y := t.lift.map_lift y
        change bordismNormalGaussMap n E' hE'_imm hN1 (rightCol (y, r)).1 = t.lift.lift y
        rw [hty]
        exact bordismNormalGaussMap_eq_normalGaussMap_of_straight t.e_imm hE'_imm hN1 fun v => by
          rw [normalSubspace_opens_eq U_open C.E_smooth]
          exact C.right_normalSubspace y r.1 (by linarith [r.2.1, hδ_leC]) (by linarith [r.2.2, hδ_le8]) v }

end CollaredDataToTheta

/-! ### 3. Unoriented isomorphism `Ωₙ^{O(k, N)}(pt) ≃+ 𝔑ₙ(pt)` and non-triviality checks -/

section UnorientedEquivAndSanity

/-- For `θ = unorientedStructure k N` and `n + 1 < k`, the forgetful homomorphism
`thetaBordismToUnorientedHom : Ωₙ^{O(k, N)}(pt) →+ 𝔑ₙ(pt)` is bijective. -/
theorem thetaBordismToUnorientedHom_bijective {n k N : ℕ} (hnk : n + 1 < k)
    (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) :
    Function.Bijective (thetaBordismToUnorientedHom (n := n) (k := k) (N := N) h2 hN2
      (θ := unorientedStructure k N) (X := PUnit)) := by
  refine ⟨?_, thetaBordismToUnorientedHom_surjective (by omega) h2 hN2⟩
  intro a b hab
  refine Quotient.inductionOn₂ a b (fun s t h => ?_) hab
  obtain ⟨B⟩ := Quotient.exact h
  obtain ⟨C⟩ := exists_collared_bordism_extension hnk B s.e_smooth s.e_inj s.e_imm
    t.e_smooth t.e_inj t.e_imm
  exact ThetaBordismGroup.sound ⟨collaredBordismDataToTheta (by omega) C⟩

/-- Canonical group isomorphism `Ωₙ^{O(k, N)}(pt) ≃+ UnorientedBordismGroup n PUnit` when `n + 1 < k`. -/
def thetaBordismUnorientedEquiv {n k N : ℕ} (hnk : n + 1 < k)
    (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N) :
    ThetaBordismGroup n k N h2 hN2 (unorientedStructure k N) PUnit ≃+
      UnorientedBordismGroup n PUnit :=
  AddEquiv.ofBijective _ (thetaBordismToUnorientedHom_bijective hnk h2 hN2)

/-- Non-vacuous witness: the unoriented point `pointOThetaManifold` is nonzero in `Ω₀^{O(2, 4)}(pt)`. -/
theorem pointOThetaManifold_ne_zero :
    (ThetaBordismGroup.mk pointOThetaManifold :
      ThetaBordismGroup 0 2 4 (by omega) (by omega) (unorientedStructure 2 4) PUnit) ≠ 0 := by
  intro h
  have h0 := congrArg (thetaBordismToUnorientedHom (n := 0) (k := 2) (N := 4) (by omega) (by omega)
    (θ := unorientedStructure 2 4) (X := PUnit)) h
  rw [map_zero, thetaBordismToUnorientedHom_mk] at h0
  exact point_ne_zero h0

/-- `Ω₀^{O(2, 4)}(pt)` is nontrivial. -/
theorem nontrivial_thetaBordism_unoriented_zero :
    Nontrivial (ThetaBordismGroup 0 2 4 (by omega) (by omega) (unorientedStructure 2 4) PUnit) :=
  ⟨ThetaBordismGroup.mk pointOThetaManifold, 0, pointOThetaManifold_ne_zero⟩

/-- Non-vacuous witness: the oriented point `pointSOThetaManifold` is nonzero in `Ω₀^{SO(2, 4)}(pt)`. -/
theorem pointSOThetaManifold_ne_zero :
    (ThetaBordismGroup.mk pointSOThetaManifold :
      ThetaBordismGroup 0 2 4 (by omega) (by omega) (orientedStructure 2 4) PUnit) ≠ 0 := by
  intro h
  have h0 := congrArg (thetaBordismToUnorientedHom (n := 0) (k := 2) (N := 4) (by omega) (by omega)
    (θ := orientedStructure 2 4) (X := PUnit)) h
  rw [map_zero, thetaBordismToUnorientedHom_mk] at h0
  exact point_ne_zero h0

/-- `Ω₀^{SO(2, 4)}(pt)` is nontrivial. -/
theorem nontrivial_thetaBordism_oriented_zero :
    Nontrivial (ThetaBordismGroup 0 2 4 (by omega) (by omega) (orientedStructure 2 4) PUnit) :=
  ⟨ThetaBordismGroup.mk pointSOThetaManifold, 0, pointSOThetaManifold_ne_zero⟩

end UnorientedEquivAndSanity

end SymmetryPhysics.Topology.GeometricBordism.Theta
