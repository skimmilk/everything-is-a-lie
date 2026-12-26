/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomMap
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaHomotopyPreimageBordism
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomLeftInverse

/-!
# Generalized Pontryagin–Thom Inverse Map and Injectivity

Constructs the inverse map
`thetaPontryaginThomInv : π_{n+k}(X_+ ∧ Mθ(k, N)) → Ωₙ^θ(X)`
for every `[SOEquivariantStructure θ]`, every topological space `X`, and all `n, k, N : ℕ` with
`2 ≤ n + k` and `n + k + 2 ≤ N`, and proves it is a left inverse to `thetaPontryaginThomHom`:

1. **The `k = 0` boundary case (`2 ≤ n`):** both `Ωₙ^θ(X)` and `πₙ(X_+ ∧ Mθ(0, N))` are
   subsingletons (`subsingleton_thetaBordismGroup_of_k_zero`,
   `subsingleton_pointedHomotopyGroup_halfSmash_of_k_zero`).
2. **Well-definedness for `1 ≤ k`:** `zeroPreimageThetaManifold_bordant_of_homotopyClass_eq`,
   `thetaPontryaginThomInv`, and `thetaPontryaginThomInv_eq_mk_of_transverse`.
3. **Left inverse and injectivity (all `k : ℕ`):** packages `thetaCollapseMap s T` as
   `thetaCollapseBallSupported s T`, shows `P = 0` is a good perturbation matrix with constant
   Grassmannian path so Kato's lift is `1 ∈ SO(N)`, and proves `thetaPontryaginThomInv_comp_hom`
   and `thetaPontryaginThomHom_injective`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. The `k = 0` Boundary Case (`2 ≤ n`) -/

section CodimensionZero

/-- Any compact smooth `n`-manifold smoothly immersed in `ℝ^n` (`1 ≤ n`) is empty. -/
lemma isEmpty_of_k_zero {n N : ℕ} (hn : 1 ≤ n) {hN : n + 0 ≤ N}
    {θ : TangentialStructure 0 N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n 0 N hN θ X) : IsEmpty s.M := by
  refine ⟨fun x₀ => ?_⟩
  have hcomp : IsCompact (Set.range s.e) := isCompact_range s.e_smooth.continuous
  have hclosed : IsClosed (Set.range s.e) := hcomp.isClosed
  have hopen : IsOpen (Set.range s.e) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, rfl⟩
    let c := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hcd : ContDiffAt ℝ ∞ (s.e ∘ c.symm) (c x) := by
      have h1 := (contMDiffAt_iff.mp (s.e_smooth x)).2.contDiffAt
        (by simp [modelWithCornersSelf_coe] : range (𝓡 n) ∈ 𝓝 (extChartAt (𝓡 n) x x))
      simpa [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        chartAt_self_eq] using h1
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 0)) :=
      mfderiv (𝓡 n) (𝓡 (n + 0)) s.e x
    have hfd : HasFDerivAt (s.e ∘ c.symm) L (c x) := by
      have h1 := ((s.e_smooth x).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
        (by simp [modelWithCornersSelf_coe] : range (𝓡 n) ∈ 𝓝 (extChartAt (𝓡 n) x x))
      exact h1
    have hsfd : HasStrictFDerivAt (s.e ∘ c.symm) L (c x) := by
      have h2 := hcd.hasStrictFDerivAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      rw [hfd.fderiv] at h2; exact h2
    have hbij : Bijective L :=
      ⟨s.e_imm x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp (s.e_imm x)⟩
    let Leq : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 0)) :=
      (LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv
    have hsfd' : HasStrictFDerivAt (s.e ∘ c.symm) (Leq : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 0))) (c x) := hsfd
    have hmap : Filter.map (s.e ∘ c.symm) (𝓝 (c x)) = 𝓝 ((s.e ∘ c.symm) (c x)) :=
      hsfd'.map_nhds_eq_of_equiv
    have hmem_nhds : (s.e ∘ c.symm) '' c.target ∈ 𝓝 (s.e x) := by
      have hcx : (s.e ∘ c.symm) (c x) = s.e x := by
        simp [Function.comp_apply, c.left_inv (mem_chart_source _ x)]
      rw [← hcx, ← hmap]
      exact Filter.image_mem_map (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x)))
    exact Filter.mem_of_superset hmem_nhds fun _ ⟨u, _, hu⟩ => ⟨c.symm u, hu⟩
  have _ : Nonempty s.M := ⟨x₀⟩
  have huniv : Set.range s.e = Set.univ :=
    isClopen_iff.mp ⟨hclosed, hopen⟩ |>.resolve_left (Set.range_nonempty s.e).ne_empty
  obtain ⟨C, hC⟩ := (huniv ▸ hcomp.isBounded).subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 0)))
  have hle : ‖(|C| + 1) • EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 0)) (1 : ℝ)‖ ≤ C := by
    have hmem := hC (mem_univ ((|C| + 1) • EuclideanSpace.single (⟨0, by omega⟩ : Fin (n + 0)) (1 : ℝ)))
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), PiLp.norm_single,
    Real.norm_eq_abs, abs_one, mul_one] at hle
  linarith [le_abs_self C]

/-- For `k = 0` (`2 ≤ n`), `ThetaBordismGroup n 0 N h2 hN2 θ X` is a subsingleton. -/
theorem subsingleton_thetaBordismGroup_of_k_zero {n N : ℕ} (h2 : 2 ≤ n + 0) (hN2 : n + 0 + 2 ≤ N)
    (θ : TangentialStructure 0 N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    Subsingleton (ThetaBordismGroup n 0 N h2 hN2 θ X) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ c : ThetaBordismGroup n 0 N h2 hN2 θ X, c = 0 := fun c =>
    Quotient.inductionOn c fun s => by
      have hE := isEmpty_of_k_zero (by omega) s
      exact ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega)
        { toEquiv := { toFun := fun x => (hE.false x).elim, invFun := fun e => e.elim
                       left_inv := fun x => (hE.false x).elim, right_inv := fun e => e.elim }
          contMDiff_toFun := fun x => (hE.false x).elim
          contMDiff_invFun := fun e => e.elim }
        (fun x => (hE.false x).elim) (fun x => (hE.false x).elim) (fun x => (hE.false x).elim)⟩
  rw [hzero a, hzero b]

private lemma tautFiber_zero_eq_zero {N : ℕ} (P : Grassmannian 0 N) (v : TautFiber 0 N P) :
    v.1 = 0 := by
  have htr : ∑ i : Fin N, ∑ j : Fin N, (P.1 i j) ^ 2 = 0 := by
    have h1 : ∀ i : Fin N, ∑ j : Fin N, (P.1 i j) ^ 2 = (P.1 * P.1) i i := fun i => by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, ← congrFun (congrFun P.2.1 j) i]; rfl
    simp_rw [h1, P.2.2.1]; simpa [Matrix.trace, Matrix.diag] using P.2.2.2
  have hP0 : P.1 = 0 := by
    ext i j
    have hi : ∑ j' : Fin N, (P.1 i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _).mp htr i (Finset.mem_univ i)
    have hij : (P.1 i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  ext i; have h := congrFun v.2 i; rw [hP0, Matrix.zero_mulVec] at h; exact h.symm

/-- For `k = 0` (`2 ≤ n`), `PointedHomotopyGroup (n + 0) (HalfSmash X (Mθ θ) _) _` is a subsingleton. -/
theorem subsingleton_pointedHomotopyGroup_halfSmash_of_k_zero {n N : ℕ} (h2 : 2 ≤ n + 0)
    (θ : TangentialStructure 0 N) (X : Type*) [TopologicalSpace X] :
    Subsingleton (PointedHomotopyGroup (n + 0)
      (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))) := by
  have hopen_mtheta : IsOpen ({mthetaBase θ} : Set (Mθ θ)) := by
    change IsOpen (Quotient.mk (thomSetoid (EuclideanSpace ℝ (Fin 0)) θ.tautBundle) ⁻¹'
      ({mthetaBase θ} : Set (Mθ θ)))
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · have hempty : Sum.inl ⁻¹' (Quotient.mk (thomSetoid (EuclideanSpace ℝ (Fin 0)) θ.tautBundle) ⁻¹'
          ({mthetaBase θ} : Set (Mθ θ))) = ∅ := by
        ext d; simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro h; have h1 : ‖d.1.2‖ = 1 := (thomMk_eq_basepoint_iff d).mp h
        have h0 : (d.1.2 : TautFiber 0 N (θ.map d.1.1)).1 = 0 := tautFiber_zero_eq_zero _ _
        have hn0 : ‖d.1.2‖ = 0 := by change ‖d.1.2.1‖ = 0; rw [h0, norm_zero]
        linarith
      rw [hempty]; exact isOpen_empty
    · convert isOpen_univ using 1
      ext ⟨⟩; exact iff_true_intro rfl
  have hopen_base : IsOpen ({halfSmashBasepoint X (Mθ θ) (mthetaBase θ)} :
      Set (HalfSmash X (Mθ θ) (mthetaBase θ))) := by
    change IsOpen ((Quotient.mk (halfSmashSetoid X (Mθ θ) (mthetaBase θ)) :
      (X × Mθ θ) ⊕ PUnit → HalfSmash X (Mθ θ) (mthetaBase θ)) ⁻¹'
      {halfSmashBasepoint X (Mθ θ) (mthetaBase θ)})
    rw [isOpen_sum_iff]
    refine ⟨?_, ?_⟩
    · convert hopen_mtheta.preimage continuous_snd using 1
      ext ⟨x, y⟩; exact halfSmashMk_eq_basepoint_iff x y
    · convert isOpen_univ using 1
      ext ⟨⟩; exact iff_true_intro rfl
  have hclosed_base : IsClosed ({halfSmashBasepoint X (Mθ θ) (mthetaBase θ)} :
      Set (HalfSmash X (Mθ θ) (mthetaBase θ))) := by
    rw [← isOpen_compl_iff]
    have heq : ({halfSmashBasepoint X (Mθ θ) (mthetaBase θ)} : Set _)ᶜ =
        Set.range (openDiskToHalfSmash X θ) := (range_openDiskToHalfSmash X θ).symm
    rw [heq]; exact (isOpenEmbedding_openDiskToHalfSmash θ).isOpen_range
  have : Nonempty (Fin (n + 0)) := ⟨⟨0, by omega⟩⟩
  have hzero : ∀ α : PointedHomotopyGroup (n + 0)
      (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)), α = 0 := fun α => by
    obtain ⟨f, hf_eq⟩ := exists_ballSupportedTheta_of_homotopyClass (n + 0) 0 N θ X α
    let S : Set (EuclideanSpace ℝ (Fin (n + 0))) :=
      f.toContinuousMap ⁻¹' {halfSmashBasepoint X (Mθ θ) (mthetaBase θ)}
    have hclopen : IsClopen S :=
      ⟨hclosed_base.preimage f.toContinuousMap.continuous, hopen_base.preimage f.toContinuousMap.continuous⟩
    have hne : S.Nonempty := by
      refine ⟨f.radius • EuclideanSpace.single ⟨0, by omega⟩ 1, f.support_ball _ ?_⟩
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos f.radius_pos, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one,
        not_lt, le_rfl]
    have huniv : S = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
    have hconst : f.toContinuousMap = ContinuousMap.const _ (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) := by
      ext y; exact Set.ext_iff.mp huniv y |>.mpr (mem_univ y)
    rw [← hf_eq, BallSupportedTheta.homotopyClass]
    have h1 := homotopyGroupClassOfBallSupport_const_eq_zero (n + 0)
      (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) f.radius
    have h2 : homotopyGroupClassOfBallSupport f.toContinuousMap (halfSmashBasepoint X (Mθ θ) (mthetaBase θ))
        f.radius f.support_ball =
        homotopyGroupClassOfBallSupport (ContinuousMap.const _ (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)))
          (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) f.radius (fun _ _ => rfl) := by
      congr 1
    exact h2.trans h1
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end CodimensionZero

/-! ### 2. Well-Defined Inverse Map `thetaPontryaginThomInv` -/

section InverseMap

/-- Two ball-supported transverse maps representing the same pointed homotopy class in
`π_{n+k}(X_+ ∧ Mθ(k, N))` (`1 ≤ k`, `n + k + 2 ≤ N`) have `θ`-bordant zero-section preimages. -/
theorem zeroPreimageThetaManifold_bordant_of_homotopyClass_eq {n k N : ℕ}
    (hk : 1 ≤ k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    {h₀ h₁ : BallSupportedTheta (n + k) k N θ X}
    (T₀ : TransverseZeroData h₀.toMO.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toMO.toContinuousMap Set.univ)
    (P₀ P₁ : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP₀ : letI := chartedSpaceZeroPreimage h₀.toMO T₀
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h₀.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T₀.fiberVec x.1) Set.univ P₀)
    (hP₁ : letI := chartedSpaceZeroPreimage h₁.toMO T₁
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h₁.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T₁.fiberVec x.1) Set.univ P₁)
    (heq : h₀.homotopyClass = h₁.homotopyClass) :
    ThetaBordant (by omega)
      (zeroPreimageThetaManifoldWithMatrix h₀ T₀ (by omega) P₀ hP₀)
      (zeroPreimageThetaManifoldWithMatrix h₁ T₁ (by omega) P₁ hP₁) := by
  have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨R, H, _, hH0, hH1, hHR⟩ := exists_ballSupportedTheta_homotopy_of_eq heq
  obtain ⟨G, hGL, hGR, hGRball, ⟨TG⟩⟩ := exists_theta_transverse_homotopy T₀ T₁ H hH0 hH1 hHR
  exact collaredHomotopyThetaBordant hk hN2 T₀ T₁ G hGL hGR hGRball TG P₀ P₁ hP₀ hP₁

/-- **Generalized Pontryagin–Thom inverse map**
`π_{n+k}(X_+ ∧ Mθ(k, N)) → Ωₙ^θ(X)` (`2 ≤ n + k`, `n + k + 2 ≤ N`). -/
def thetaPontryaginThomInv (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    PointedHomotopyGroup (n + k)
      (HalfSmash X (Mθ θ) (mthetaBase θ)) (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) →
      ThetaBordismGroup n k N h2 hN2 θ X :=
  fun α =>
    if hk : 1 ≤ k then
      have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
      let hf := exists_ballSupportedTheta_of_homotopyClass (n + k) k N θ X α
      let f := hf.choose
      let hT := exists_theta_transverse_approx f
      let h := hT.choose
      let T_h := Classical.choice hT.choose_spec.2
      letI := chartedSpaceZeroPreimage h.toMO T_h
      haveI := isManifold_zeroPreimage h.toMO T_h
      let hP := exists_goodMatrix_on_compact hk (by omega : n + k + 1 ≤ N)
        (contMDiff_zeroPreimage_val h.toMO T_h) (mfderiv_zeroPreimage_val_injective h.toMO T_h)
        isCompact_univ (contMDiff_fderiv_zeroPreimage h.toMO T_h)
      ThetaBordismGroup.mk (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) hP.choose hP.choose_spec)
    else 0

/-- Direct evaluation of `thetaPontryaginThomInv` on any ball-supported transverse map `h` with
transversality witness `T_h` and good perturbation matrix `P_vec` (`1 ≤ k`). -/
theorem thetaPontryaginThomInv_eq_mk_of_transverse {n k N : ℕ} (hk : 1 ≤ k)
    (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    {θ : TangentialStructure k N} [SOEquivariantStructure θ] {X : Type*} [TopologicalSpace X]
    (h : BallSupportedTheta (n + k) k N θ X) (T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ)
    (P_vec : EuclideanSpace ℝ (Fin ((n + k) * N)))
    (hP : letI := chartedSpaceZeroPreimage h.toMO T_h
      IsGoodPerturbMatrix (by omega : n + k ≤ N)
        (Subtype.val : ZeroPreimage h.toMO → EuclideanSpace ℝ (Fin (n + k)))
        (fun x => fderiv ℝ T_h.fiberVec x.1) Set.univ P_vec) :
    thetaPontryaginThomInv n k N h2 hN2 θ X h.homotopyClass =
      ThetaBordismGroup.mk (zeroPreimageThetaManifoldWithMatrix h T_h (by omega) P_vec hP) := by
  unfold thetaPontryaginThomInv
  rw [dif_pos hk]
  have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
  set f := (exists_ballSupportedTheta_of_homotopyClass (n + k) k N θ X h.homotopyClass).choose
  have hf : f.homotopyClass = h.homotopyClass :=
    (exists_ballSupportedTheta_of_homotopyClass (n + k) k N θ X h.homotopyClass).choose_spec
  set h' := (exists_theta_transverse_approx f).choose
  have hh' := (exists_theta_transverse_approx f).choose_spec
  exact ThetaBordismGroup.sound
    (zeroPreimageThetaManifold_bordant_of_homotopyClass_eq hk hN2
      (Classical.choice hh'.2) T_h _ P_vec _ hP (hh'.1.trans hf))

end InverseMap

/-! ### 3. Left Inverse and Injectivity of `thetaPontryaginThomHom` -/

section LeftInverse

/-- Package `thetaCollapseMap s T` as a `BallSupportedTheta` whose `MO`-projection is
`ptCollapseBallSupported T hN`. -/
def thetaCollapseBallSupported {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    BallSupportedTheta (n + k) k N θ X where
  toContinuousMap := thetaCollapseMap s T
  radius := ptSupportRadius T
  radius_pos := ptSupportRadius_pos T
  support_ball := fun _ hy => thetaCollapseMapAt_eq_basepoint_outside_ball s T T.radius T.radius_pos le_rfl hy

lemma thetaCollapseBallSupported_toMO {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm) :
    (thetaCollapseBallSupported s T).toMO = ptCollapseBallSupported T hN := by
  have hmap : (thetaCollapseBallSupported s T).toMO.toContinuousMap =
      (ptCollapseBallSupported T hN).toContinuousMap := by
    ext y
    change halfSmashToMO X θ (thetaCollapseFunAt s T T.radius T.radius_pos y) =
      ptCollapseFunAt T hN T.radius T.radius_pos y
    unfold thetaCollapseFunAt ptCollapseFunAt
    split_ifs with hy hlt
    · rw [halfSmashToMO_mk]
      change θ.thomMap (thomMk (mkThetaDiskPoint s T.radius_pos (T.fiberVec_mem_normal ⟨y, hy⟩) hlt)) =
        thomMk (mkTautDiskPoint (himm := s.e_imm) hN T.radius_pos (T.fiberVec_mem_normal ⟨y, hy⟩) hlt)
      refine congrArg thomMk (Subtype.ext ?_)
      refine Bundle.TotalSpace.ext (s.lift.map_lift (T.retract ⟨y, hy⟩)) ?_
      have hheq : ∀ (P₁ P₂ : Grassmannian k N) (hP : P₁ = P₂)
          (v₁ : TautFiber k N P₁) (v₂ : TautFiber k N P₂), v₁.1 = v₂.1 → HEq v₁ v₂ := by
        rintro P₁ _ rfl v₁ v₂ hv; exact heq_of_eq (Subtype.ext hv)
      exact hheq _ _ (s.lift.map_lift (T.retract ⟨y, hy⟩)) _ _ rfl
    · exact halfSmashToMO_basepoint X θ
    · exact halfSmashToMO_basepoint X θ
  unfold BallSupportedTheta.toMO thetaCollapseBallSupported ptCollapseBallSupported
  dsimp only
  congr 1

private lemma fderiv_ptCollapse_fiberVec_normal' {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (x : s.M) {v : EuclideanSpace ℝ (Fin (n + k))} (hv : v ∈ normalSubspace n s.e x) :
    fderiv ℝ (ptCollapseSmoothNearZero T hN).fiberVec (s.e x) v =
      T.radius⁻¹ • padVec hN v := by
  let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) s.e_smooth s.e_imm
  let D := ptCollapseSmoothNearZero T hN
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + k)) := fun t => s.e x + t • v
  have hγ : HasDerivAt γ v 0 := by
    rw [show γ = fun t => s.e x + t • v from rfl, hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hdiff : DifferentiableAt ℝ D.fiberVec (γ 0) := by
    have h0 : γ 0 = s.e x := by simp [γ]
    rw [h0]
    exact (D.contDiffOn_fiber.contDiffAt
      (T.nbhd.isOpen.mem_nhds (T.mem_nbhd_of_mem_range x))).differentiableAt (by simp)
  have hchain : HasDerivAt (D.fiberVec ∘ γ) (fderiv ℝ D.fiberVec (s.e x) v) 0 := by
    have h0 : γ 0 = s.e x := by simp [γ]
    simpa [h0] using hdiff.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hg : HasDerivAt (fun t : ℝ => t • (T.radius⁻¹ • padVec hN v)) (T.radius⁻¹ • padVec hN v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (T.radius⁻¹ • padVec hN v)
  have hδ : 0 < T.radius / (‖v‖ + 1) := div_pos T.radius_pos (by positivity)
  have hev : (D.fiberVec ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ => t • (T.radius⁻¹ • padVec hN v)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have ht_lt : |t| < T.radius / (‖v‖ + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have htv_lt : ‖t • v‖ < T.radius := by
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |t| * (‖v‖ + 1) < T.radius := (lt_div_iff₀ (by positivity : 0 < ‖v‖ + 1)).mp ht_lt
      nlinarith [abs_nonneg t]
    let p : NormalOpenDiskBundle n s.e T.radius := ⟨⟨(x, t • v), Submodule.smul_mem _ t hv⟩, htv_lt⟩
    have hdp : (T.diffeo p : EuclideanSpace ℝ (Fin (n + k))) = γ t := T.diffeo_val p
    have hy : γ t ∈ T.nbhd := hdp ▸ (T.diffeo p).2
    have hfv : T.fiberVec ⟨γ t, hy⟩ = t • v := by
      rw [show (⟨γ t, hy⟩ : T.nbhd) = T.diffeo p from Subtype.ext hdp.symm]; simp [TubularNeighborhood.fiberVec, p]
    change (if hy' : γ t ∈ T.nbhd then T.radius⁻¹ • padVec hN (T.fiberVec ⟨γ t, hy'⟩) else 0) =
      t • (T.radius⁻¹ • padVec hN v)
    rw [dif_pos hy, hfv, map_smul, smul_comm]
  exact hchain.unique (hg.congr_of_eventuallyEq hev)

private lemma normalSubspace_zeroPreimageDiffeomorph {n k N : ℕ} {hN : n + k ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    (s : ThetaSingularManifold n k N hN θ X)
    (T : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (y : ZeroPreimage (ptCollapseBallSupported T hN)) :
    letI := chartedSpaceZeroPreimage (ptCollapseBallSupported T hN) (ptCollapseTransverseZeroData T hN)
    normalSubspace n (Subtype.val : ZeroPreimage (ptCollapseBallSupported T hN) → EuclideanSpace ℝ (Fin (n + k))) y =
      normalSubspace n s.e ((zeroPreimageDiffeomorph T hN).symm y) := by
  let _ := chartedSpaceZeroPreimage (ptCollapseBallSupported T hN) (ptCollapseTransverseZeroData T hN)
  have _ := isManifold_zeroPreimage (ptCollapseBallSupported T hN) (ptCollapseTransverseZeroData T hN)
  let φ := zeroPreimageDiffeomorph T hN
  have hcomp : Subtype.val ∘ φ = s.e := funext fun _ => rfl
  let m := φ.symm y
  have hφm : φ m = y := φ.apply_symm_apply y
  have hmf : mfderiv (𝓡 n) (𝓡 (n + k)) s.e m =
      (mfderiv (𝓡 n) (𝓡 (n + k)) (Subtype.val : ZeroPreimage (ptCollapseBallSupported T hN) → _) y).comp
        (mfderiv (𝓡 n) (𝓡 n) φ m) := by
    have h1 := mfderiv_comp m
      ((contMDiff_zeroPreimage_val _ _ (φ m)).mdifferentiableAt (by simp))
      ((φ.contMDiff m).mdifferentiableAt (by simp))
    rw [hcomp, hφm] at h1; exact h1
  have hmf_inv2 : mfderiv (𝓡 n) (𝓡 n) φ m ∘L mfderiv (𝓡 n) (𝓡 n) φ.symm y =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) y) := by
    have h1 := mfderiv_comp y ((φ.contMDiff (φ.symm y)).mdifferentiableAt (by simp))
      ((φ.symm.contMDiff y).mdifferentiableAt (by simp))
    have hid : (φ ∘ φ.symm : ZeroPreimage _ → ZeroPreimage _) = id := funext fun z => φ.right_inv z
    rw [hid, mfderiv_id] at h1; exact h1.symm
  have htan : tangentSubspace n (Subtype.val : ZeroPreimage (ptCollapseBallSupported T hN) → _) y =
      tangentSubspace n s.e m := by
    ext u; constructor
    · rintro ⟨t, rfl⟩
      refine ⟨mfderiv (𝓡 n) (𝓡 n) φ.symm y t, ?_⟩
      change (mfderiv (𝓡 n) (𝓡 (n + k)) s.e m) (mfderiv (𝓡 n) (𝓡 n) φ.symm y t) = _
      rw [hmf]
      change mfderiv (𝓡 n) (𝓡 (n + k)) Subtype.val y
        ((mfderiv (𝓡 n) (𝓡 n) φ m ∘L mfderiv (𝓡 n) (𝓡 n) φ.symm y) t) = _
      rw [hmf_inv2]; rfl
    · rintro ⟨t, rfl⟩
      exact ⟨mfderiv (𝓡 n) (𝓡 n) φ m t, (DFunLike.congr_fun hmf t).symm⟩
  change (tangentSubspace n Subtype.val y)ᗮ = (tangentSubspace n s.e m)ᗮ
  rw [htan]

/-- **Left inverse of the generalized Pontryagin–Thom homomorphism:**
`thetaPontryaginThomInv (thetaPontryaginThomHom x) = x` for all `x ∈ Ωₙ^θ(X)` (`2 ≤ n + k`,
`n + k + 2 ≤ N`). -/
theorem thetaPontryaginThomInv_comp_hom (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X]
    (x : ThetaBordismGroup n k N h2 hN2 θ X) :
    thetaPontryaginThomInv n k N h2 hN2 θ X (thetaPontryaginThomHom n k N h2 hN2 θ X x) = x := by
  by_cases hk : 1 ≤ k
  · refine Quotient.inductionOn x fun s => ?_
    have hN0 : n + k ≤ N := by omega
    obtain ⟨T⟩ := compactSubmanifold_tubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm s.e_inj
    change thetaPontryaginThomInv n k N h2 hN2 θ X (thetaPontryaginThomClass s) =
      ThetaBordismGroup.mk s
    rw [thetaPontryaginThomClass_eq_thetaPtHomotopyClass (by omega) s T]
    let h := thetaCollapseBallSupported s T
    have htoMO : h.toMO = ptCollapseBallSupported T hN0 := thetaCollapseBallSupported_toMO s T
    have hclass : h.homotopyClass = thetaPtHomotopyClass s T := rfl
    rw [← hclass]
    let Tz0 := ptCollapseTransverseZeroData T hN0
    let T_h : TransverseZeroData h.toMO.toContinuousMap Set.univ := htoMO.symm ▸ Tz0
    let _ := chartedSpaceZeroPreimage h.toMO T_h
    have _ := isManifold_zeroPreimage h.toMO T_h
    -- Transport the `ptCollapseBallSupported` diffeomorphism and normal-derivative properties across `htoMO`:
    have htrans : ∀ (g : BallSupportedMO (n + k) k N) (hg : g = ptCollapseBallSupported T hN0),
        let Tz : TransverseZeroData g.toContinuousMap Set.univ := hg.symm ▸ Tz0
        letI := chartedSpaceZeroPreimage g Tz
        haveI := isManifold_zeroPreimage g Tz
        ∃ (e_g : ZeroPreimage g ≃ₘ⟮𝓡 n, 𝓡 n⟯ s.M),
          (∀ z : ZeroPreimage g, s.e (e_g z) = z.1) ∧
          (∀ z : ZeroPreimage g, normalSubspace n (Subtype.val : ZeroPreimage g → _) z =
            normalSubspace n s.e (e_g z)) ∧
          (∀ (z : ZeroPreimage g) (v : EuclideanSpace ℝ (Fin (n + k))),
            v ∈ normalSubspace n (Subtype.val : ZeroPreimage g → _) z →
            fderiv ℝ Tz.fiberVec z.1 v = T.radius⁻¹ • padVec hN0 v) ∧
          (∀ z : ZeroPreimage g,
            Tz.baseProj z.1 (Tz.zero_subset ⟨mem_univ _, z.2⟩) =
              normalGaussMap n s.e s.e_imm hN0 (e_g z)) ∧
          IsGoodPerturbMatrix hN0
            (Subtype.val : ZeroPreimage g → EuclideanSpace ℝ (Fin (n + k)))
            (fun z => fderiv ℝ Tz.fiberVec z.1) Set.univ 0 := by
      rintro g rfl
      let _ := chartedSpaceZeroPreimage (ptCollapseBallSupported T hN0) Tz0
      have _ := isManifold_zeroPreimage (ptCollapseBallSupported T hN0) Tz0
      refine ⟨(zeroPreimageDiffeomorph T hN0).symm,
        fun z => congrArg Subtype.val ((zeroPreimageDiffeomorph T hN0).apply_symm_apply z),
        fun z => normalSubspace_zeroPreimageDiffeomorph s T z,
        fun z v hv => by
          have hmz : s.e ((zeroPreimageDiffeomorph T hN0).symm z) = z.1 :=
            congrArg Subtype.val ((zeroPreimageDiffeomorph T hN0).apply_symm_apply z)
          rw [← hmz]
          exact fderiv_ptCollapse_fiberVec_normal' s T _
            (by rwa [← normalSubspace_zeroPreimageDiffeomorph s T z]),
        fun _ => rfl,
        ⟨by simp, fun z _ v hv hne r hr hEq => ?_⟩⟩
      have hzero_vec : vecToCLM (0 : EuclideanSpace ℝ (Fin ((n + k) * N))) v = 0 := by
        ext a; simp [vecToCLM, vecToMat, Matrix.mulVec, dotProduct]
      rw [hzero_vec] at hEq
      have hmz : s.e ((zeroPreimageDiffeomorph T hN0).symm z) = z.1 :=
        congrArg Subtype.val ((zeroPreimageDiffeomorph T hN0).apply_symm_apply z)
      have hfd : fderiv ℝ Tz0.fiberVec z.1 v = T.radius⁻¹ • padVec hN0 v := by
        rw [← hmz]
        exact fderiv_ptCollapse_fiberVec_normal' s T _
          (by rwa [← normalSubspace_zeroPreimageDiffeomorph s T z])
      have hsum : (r * T.radius⁻¹) • padVec hN0 v + padVec hN0 v = (r * T.radius⁻¹ + 1) • padVec hN0 v := by
        rw [add_smul, one_smul]
      rw [hfd, smul_smul, hsum, eq_comm, neg_eq_zero, smul_eq_zero] at hEq
      have hpos : 0 < r * T.radius⁻¹ + 1 := by positivity [T.radius_pos]
      exact hne (padVec_injective hN0 ((hEq.resolve_left hpos.ne').trans (map_zero _).symm))
    obtain ⟨e_h, he_h, hnorm_h, hfd_h, hbase_h, hGood⟩ := htrans h.toMO htoMO
    rw [thetaPontryaginThomInv_eq_mk_of_transverse hk h2 hN2 h T_h 0 hGood]
    -- With `P = 0`, `zeroPreimagePlanePath` is constant in `t`, so Kato's `SO(N)`-lift is `1`:
    have hconst_path : ∀ (z : ZeroPreimage h.toMO) (t : unitInterval),
        zeroPreimagePlanePath h T_h hN0 0 hGood (t, z) =
          zeroPreimagePlanePath h T_h hN0 0 hGood (0, z) := fun z t => by
      rw [zeroPreimagePlanePath_zero]
      dsimp only [zeroPreimagePlanePath, ContinuousMap.coe_mk]
      refine grassmannianOfSubmodule_eq_of_mem_iff _ _ fun w => ?_
      rw [zeroPreimageB_map h T_h z, hbase_h z]
      have hzero_vec : ∀ v, vecToCLM (0 : EuclideanSpace ℝ (Fin ((n + k) * N))) v = 0 := fun v => by
        ext a; simp [vecToCLM, vecToMat, Matrix.mulVec, dotProduct]
      have hmap_eq : Submodule.map (matrixNormalHomotopy hN0 (fun z' => fderiv ℝ T_h.fiberVec z'.1) 0 (t, z)).toLinearMap
          (normalSubspace n Subtype.val z) =
          Submodule.map (padVec hN0).toLinearMap (normalSubspace n s.e (e_h z)) := by
        let c : ℝ := (1 - 2 * (t : ℝ)) * T.radius⁻¹ + 2 * (t : ℝ)
        have hc_pos : (t : ℝ) ≤ 1 / 2 → 0 < c := fun ht => by
          have ht0 : 0 ≤ (t : ℝ) := t.2.1
          have hrpos : 0 < T.radius⁻¹ := inv_pos.mpr T.radius_pos
          dsimp only [c]
          by_cases ht' : (t : ℝ) = 0
          · rw [ht']; linarith
          · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht')
            have h1 : 0 ≤ (1 - 2 * (t : ℝ)) * T.radius⁻¹ := mul_nonneg (by linarith) hrpos.le
            linarith
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩
          have hv' : v ∈ normalSubspace n s.e (e_h z) := hnorm_h z ▸ hv
          dsimp only [matrixNormalHomotopy]; split_ifs with ht
          · refine ⟨c • v, Submodule.smul_mem _ _ hv', ?_⟩
            change (padVec hN0) (c • v) =
              (1 - 2 * (t : ℝ)) • fderiv ℝ T_h.fiberVec z.1 v + (2 * (t : ℝ)) • (padVec hN0 v + vecToCLM 0 v)
            rw [hzero_vec, add_zero, hfd_h z v hv, map_smul, smul_smul, ← add_smul]
          · exact ⟨v, hv', by simp [hzero_vec]⟩
        · rintro ⟨v, hv', rfl⟩
          have hv : v ∈ normalSubspace n (Subtype.val : ZeroPreimage h.toMO → _) z := (hnorm_h z).symm ▸ hv'
          dsimp only [matrixNormalHomotopy]; split_ifs with ht
          · refine ⟨c⁻¹ • v, Submodule.smul_mem _ _ hv, ?_⟩
            change (1 - 2 * (t : ℝ)) • fderiv ℝ T_h.fiberVec z.1 (c⁻¹ • v) +
              (2 * (t : ℝ)) • (padVec hN0 (c⁻¹ • v) + vecToCLM 0 (c⁻¹ • v)) = padVec hN0 v
            rw [hzero_vec, add_zero, hfd_h z (c⁻¹ • v) (Submodule.smul_mem _ _ hv),
              map_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
            have hcoeff : (1 - 2 * (t : ℝ)) * T.radius⁻¹ * c⁻¹ + 2 * (t : ℝ) * c⁻¹ = 1 := by
              have hne : c ≠ 0 := (hc_pos ht).ne'
              have : (1 - 2 * (t : ℝ)) * T.radius⁻¹ * c⁻¹ + 2 * (t : ℝ) * c⁻¹ = c * c⁻¹ := by
                dsimp only [c]; ring
              rw [this, mul_inv_cancel₀ hne]
            rw [hcoeff, one_smul]
          · exact ⟨v, hv, by simp [hzero_vec]⟩
      rw [hmap_eq]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact normalGaussMap_mulVec_padVec s.e_imm hN0 hv
      · intro hw
        have hmul : normalProjMatrix n s.e hN0 (e_h z) *ᵥ w = (w : Fin N → ℝ) := hw
        rw [normalProjMatrix_mulVec] at hmul
        exact ⟨normalProj n s.e (e_h z) (projVec hN0 w), normalProj_mem _ (e_h z) _, PiLp.ext fun i => congrFun hmul i⟩
    have hA_one : ∀ z : ZeroPreimage h.toMO,
        (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 0 hGood)).choose (1, z) = 1 :=
      fun z => (exists_soLift_of_homotopy (zeroPreimagePlanePath h T_h hN0 0 hGood)).choose_spec.2.2
        z (hconst_path z) 1
    have hgr0 : ∀ P : Grassmannian k N, grProjVec P 0 = 0 := fun P => by
      ext i; simp [grProjVec]
    have hval : ∀ y : s.M, h.toContinuousMap (s.e y) =
        halfSmashMk (s.f y) (mkMTheta (s.lift.lift y) 0) := fun y => by
      change thetaCollapseFunAt s T T.radius T.radius_pos (s.e y) = _
      have hret : T.retract ⟨s.e y, T.mem_nbhd_of_mem_range y⟩ = y := T.retract_apply_emb y
      have h1 := T.val_eq_emb_add_fiberVec ⟨s.e y, T.mem_nbhd_of_mem_range y⟩
      rw [hret] at h1
      have h0 : T.fiberVec ⟨s.e y, T.mem_nbhd_of_mem_range y⟩ = 0 := by simpa using h1.symm
      rw [thetaCollapseFunAt_of_mem s T T.radius_pos (T.mem_nbhd_of_mem_range y)
        (by rw [h0, norm_zero]; exact T.radius_pos)]
      refine congrArg₂ halfSmashMk (congrArg s.f hret) ?_
      rw [mkMTheta_of_norm_le_one (by rw [hgr0, norm_zero]; norm_num)]
      refine congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext (congrArg s.lift.lift hret) ?_))
      have hheq : ∀ (b₁ b₂ : θ.B) (hb : b₁ = b₂) (v₁ : θ.tautBundle b₁) (v₂ : θ.tautBundle b₂),
          v₁.1 = v₂.1 → HEq v₁ v₂ := by rintro b₁ _ rfl v₁ v₂ hv; exact heq_of_eq (Subtype.ext hv)
      refine hheq _ _ (congrArg s.lift.lift hret) _ _ ?_
      change T.radius⁻¹ • padVec hN0 (T.fiberVec ⟨s.e y, T.mem_nbhd_of_mem_range y⟩) =
        grProjVec (θ.map (s.lift.lift y)) 0
      rw [h0, map_zero, smul_zero, hgr0]
    have hlift_eq : ∀ z : ZeroPreimage h.toMO,
        liftHalfSmashOpen (zeroPreimage_ne_base h z) =
          (s.f (e_h z), ⟨Bundle.TotalSpace.mk (s.lift.lift (e_h z)) 0, by simp⟩) := fun z => by
      apply (isOpenEmbedding_openDiskToHalfSmash θ).injective
      rw [openDiskToHalfSmash_liftHalfSmashOpen, ← he_h z, hval (e_h z)]
      unfold openDiskToHalfSmash openDiskToMTheta
      rw [mkMTheta_of_norm_le_one (by rw [hgr0, norm_zero]; norm_num)]
      refine congrArg (halfSmashMk (s.f (e_h z)))
        (congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext ?_)))))
      exact hgr0 _
    exact ThetaBordismGroup.sound ⟨ThetaBordism.ofDiffeomorph (by omega) e_h
      (fun z => he_h z)
      (fun z => by
        change s.f (e_h z) = (liftHalfSmashOpen (zeroPreimage_ne_base h z)).1
        rw [hlift_eq z])
      (fun z => by
        change s.lift.lift (e_h z) = SOEquivariantStructure.act _ (zeroPreimageB h z)
        rw [hA_one z, SOEquivariantStructure.one_act]
        change s.lift.lift (e_h z) = (liftHalfSmashOpen (zeroPreimage_ne_base h z)).2.1.1
        rw [hlift_eq z])⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    exact (subsingleton_thetaBordismGroup_of_k_zero h2 hN2 θ X).elim _ _

/-- **Injectivity of the generalized Pontryagin–Thom homomorphism** (`2 ≤ n + k`, `n + k + 2 ≤ N`). -/
theorem thetaPontryaginThomHom_injective (n k N : ℕ) (h2 : 2 ≤ n + k) (hN2 : n + k + 2 ≤ N)
    (θ : TangentialStructure k N) [SOEquivariantStructure θ] (X : Type*) [TopologicalSpace X] :
    Function.Injective (thetaPontryaginThomHom n k N h2 hN2 θ X) :=
  Function.LeftInverse.injective (thetaPontryaginThomInv_comp_hom n k N h2 hN2 θ X)

end LeftInverse

end SymmetryPhysics.Topology.GeometricBordism.Theta
