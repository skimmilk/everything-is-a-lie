/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrassmannianCohomology
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinEmbeddingAndLocalSections
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SimplicialSerreBase

/-!
# Simplex-Trivial Fibration Structure for `BSpin(k, N, m) → Gr̃_k(ℝ^N)`

Constructs the `SimplexTrivialFibration` structure on the forgetful projection
`π : (spinStructure k N m).B → OrientedGrassmannian k N` with fiber `ℝℙ^{D-1}`
(`D = (m + 1) * 2 ^ k`):

1. **Spinor fiber identification (`spinorSphereHomeoSmoothSphere`, `bSpinFiberMap`):** identifies
   `RealSpinorSphere k (m + 1)` with `SmoothSphere (bSpinFiberDim k m)` intertwining `-1 ∈ Spin(k)`
   with antipodal negation, yielding the continuous fiber map `ℝℙ^{D-1} → BSpin(k, N, m)` over any
   frame `F : Stiefel k N`.
2. **Simplex lifting (`exists_stiefelLift_of_stdSimplex`):** lifts every continuous map
   `stdSimplex ℝ (Fin (n + 1)) → Gr̃_k(ℝ^N)` continuously to `Stiefel k N` via
   `KatoGrassmannianLift.exists_soLift_of_homotopy` and connectivity of `unitInterval`.
3. **Simplex-trivial fibration (`bSpinTrivialFibration`):** trivializes each pullback over `Δ[n]`
   against `topSSet (RealProjManifold (bSpinFiberDim k m))` via `surjective_spinToSO` and
   compactness (`Continuous.homeoOfEquivCompactToT2`).
-/

noncomputable section

open CategoryTheory Limits Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators RealInnerProductSpace unitInterval Classical

namespace SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.OrientedGrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Spinor Fiber Identification -/

/-- Real projective fiber dimension `(m + 1) * 2 ^ k - 1` of `BSpin(k, N, m) → Gr̃_k(ℝ^N)`. -/
def bSpinFiberDim (k m : ℕ) : ℕ := (m + 1) * 2 ^ k - 1

lemma bSpinFiberDim_add_one (k m : ℕ) : bSpinFiberDim k m + 1 = (m + 1) * 2 ^ k := by
  have hpos : 1 ≤ (m + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos m) (Nat.two_pow_pos k)
  unfold bSpinFiberDim; omega

/-- Index equivalence between spinor coordinates `Fin (m + 1) × Finset (Fin k)` and
`Fin (bSpinFiberDim k m + 1)`. -/
def spinorIdxEquiv (k m : ℕ) : Fin (m + 1) × Finset (Fin k) ≃ Fin (bSpinFiberDim k m + 1) :=
  (Fintype.equivFin (Fin (m + 1) × Finset (Fin k))).trans
    (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin, bSpinFiberDim_add_one]))

/-- Linear isometry `EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) ≃ₗᵢ EuclideanSpace ℝ (Fin D)`. -/
def spinorSpaceLinEquiv (k m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (bSpinFiberDim k m + 1)) where
  toFun u := (EuclideanSpace.equiv _ ℝ).symm fun i => u ((spinorIdxEquiv k m).symm i)
  invFun v := (EuclideanSpace.equiv _ ℝ).symm fun p => v (spinorIdxEquiv k m p)
  map_add' _ _ := PiLp.ext fun _ => rfl
  map_smul' _ _ := PiLp.ext fun _ => rfl
  left_inv _ := PiLp.ext fun _ => by simp
  right_inv _ := PiLp.ext fun _ => by simp
  norm_map' u := by
    change ‖(EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinorIdxEquiv k m).symm i))‖ = ‖u‖
    have hsq : ‖(EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinorIdxEquiv k m).symm i))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (spinorIdxEquiv k m)]
      exact Finset.sum_congr rfl fun _ _ => by simp
    nlinarith [norm_nonneg ((EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinorIdxEquiv k m).symm i))), norm_nonneg u]

/-- Homeomorphism `RealSpinorSphere k (m + 1) ≃ₜ SmoothSphere (bSpinFiberDim k m)`. -/
def spinorSphereHomeoSmoothSphere (k m : ℕ) :
    RealSpinorSphere k (m + 1) ≃ₜ SmoothSphere (bSpinFiberDim k m) where
  toFun s := ⟨spinorSpaceLinEquiv k m s.1, by
    rw [mem_sphere_zero_iff_norm, (spinorSpaceLinEquiv k m).norm_map]; exact mem_sphere_zero_iff_norm.mp s.2⟩
  invFun y := ⟨(spinorSpaceLinEquiv k m).symm y.1, by
    rw [mem_sphere_zero_iff_norm, (spinorSpaceLinEquiv k m).symm.norm_map]; exact mem_sphere_zero_iff_norm.mp y.2⟩
  left_inv s := Subtype.ext ((spinorSpaceLinEquiv k m).symm_apply_apply s.1)
  right_inv y := Subtype.ext ((spinorSpaceLinEquiv k m).apply_symm_apply y.1)
  continuous_toFun := ((spinorSpaceLinEquiv k m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((spinorSpaceLinEquiv k m).symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma spinorSphereHomeoSmoothSphere_neg_smul (k m : ℕ) (s : RealSpinorSphere k (m + 1)) :
    spinorSphereHomeoSmoothSphere k m ((-1 : SpinGroup k) • s) = -(spinorSphereHomeoSmoothSphere k m s) := by
  apply Subtype.ext
  have hneg : ((-1 : SpinGroup k) • s).1 = -s.1 := PiLp.ext fun ⟨j, S⟩ => by
    change cliffordRep false k (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => s.1 (j, T)) S = -(s.1 (j, S)); simp
  change spinorSpaceLinEquiv k m ((-1 : SpinGroup k) • s).1 = -(spinorSpaceLinEquiv k m s.1)
  rw [hneg, map_neg]

lemma spinorSphereHomeoSmoothSphere_symm_neg (k m : ℕ) (y : SmoothSphere (bSpinFiberDim k m)) :
    (spinorSphereHomeoSmoothSphere k m).symm (-y) = (-1 : SpinGroup k) • (spinorSphereHomeoSmoothSphere k m).symm y := by
  apply (spinorSphereHomeoSmoothSphere k m).injective
  rw [spinorSphereHomeoSmoothSphere_neg_smul, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- Fiber inclusion `ℝℙ^{D-1} → BSpin(k, N, m)` determined by a frame `F : Stiefel k N`. -/
def bSpinFiberMap (k N m : ℕ) (F : Stiefel k N) :
    C(RealProjManifold (bSpinFiberDim k m), (spinStructure k N m).B) where
  toFun := Quotient.lift (fun y : SmoothSphere (bSpinFiberDim k m) =>
    (Quotient.mk _ (⟨F, (spinorSphereHomeoSmoothSphere k m).symm y⟩ :
      PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N) :
      (spinStructure k N m).B)) fun y₁ y₂ h => by
    rcases rpProj_eq_iff.mp (Quotient.sound h) with rfl | hneg
    · rfl
    · refine Quotient.sound ⟨-1, principalTotalEquivProd.injective (Prod.ext ?_ ?_)⟩
      · change ((soToOrthogonal k).comp (spinToSO k)) (-1) • F = F
        rw [MonoidHom.comp_apply, (spinToSO_eq_one_iff (-1 : SpinGroup k)).mpr (Or.inr rfl), map_one, one_smul]
      · change (-1 : SpinGroup k) • (spinorSphereHomeoSmoothSphere k m).symm y₂ =
          (spinorSphereHomeoSmoothSphere k m).symm y₁
        rw [← spinorSphereHomeoSmoothSphere_symm_neg, ← hneg]
  continuous_toFun := by
    have hcont : Continuous (fun y : SmoothSphere (bSpinFiberDim k m) =>
        (Quotient.mk _ (⟨F, (spinorSphereHomeoSmoothSphere k m).symm y⟩ :
          PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N) :
          (spinStructure k N m).B)) :=
      continuous_quotient_mk'.comp (principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
        continuous_const.prodMk (spinorSphereHomeoSmoothSphere k m).symm.continuous)
    exact hcont.quotient_lift _

/-! ### 2. Continuous Frame Lifting over Standard Simplices -/

private def stiefelFlip {k N : ℕ} (F : Stiefel k N) : Stiefel k N :=
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j => if j.1 = 0 then (-1 : ℝ) else 1
  have hD : D ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
    ext i j; simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]; split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne, h]
  (⟨D, hD⟩ : Matrix.orthogonalGroup (Fin k) ℝ) • F

private lemma orientFlip_ne_self {k N : ℕ} (hk : 1 ≤ k) (F : Stiefel k N) :
    (Quotient.mk _ (stiefelFlip F) : OrientedGrassmannian k N) ≠ Quotient.mk _ F := by
  intro h; obtain ⟨R, hR⟩ := Quotient.exact h
  let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j => if j.1 = 0 then (-1 : ℝ) else 1
  have hmat : F.1 * R.1ᵀ = F.1 * Dᵀ := congrArg Subtype.val hR
  have hRT : R.1ᵀ = Dᵀ := by
    calc R.1ᵀ = (F.1ᵀ * F.1) * R.1ᵀ := by rw [F.2, Matrix.one_mul]
      _ = (F.1ᵀ * F.1) * Dᵀ := by rw [Matrix.mul_assoc, hmat, ← Matrix.mul_assoc]
      _ = Dᵀ := by rw [F.2, Matrix.one_mul]
  have hdet := congrArg Matrix.det hRT
  rw [Matrix.det_transpose, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2,
    Matrix.det_diagonal] at hdet
  have hprod : (∏ j : Fin k, if j.1 = 0 then (-1 : ℝ) else 1) = -1 := by
    rw [Finset.prod_eq_single ⟨0, hk⟩ (fun j _ hj => if_neg (fun h0 => hj (Fin.ext h0))) (fun h => absurd (Finset.mem_univ _) h)]; simp
  linarith

private lemma stiefel_same_gr_cases {k N : ℕ} (hk : 1 ≤ k) (F G : Stiefel k N)
    (hgr : stiefelToGr F = stiefelToGr G) :
    (Quotient.mk _ F : OrientedGrassmannian k N) = Quotient.mk _ G ∨
      (Quotient.mk _ (stiefelFlip F) : OrientedGrassmannian k N) = Quotient.mk _ G := by
  let R : Matrix (Fin k) (Fin k) ℝ := G.1ᵀ * F.1
  have hP : F.1 * F.1ᵀ = G.1 * G.1ᵀ := congrArg Subtype.val hgr
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
    calc (G.1ᵀ * F.1)ᵀ * (G.1ᵀ * F.1) = F.1ᵀ * (G.1 * G.1ᵀ) * F.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = F.1ᵀ * (F.1 * F.1ᵀ) * F.1 := by rw [hP]
      _ = (F.1ᵀ * F.1) * (F.1ᵀ * F.1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [F.2, Matrix.one_mul]
  have hGF : G.1 * R = F.1 := by
    calc G.1 * (G.1ᵀ * F.1) = (G.1 * G.1ᵀ) * F.1 := by simp only [Matrix.mul_assoc]
      _ = (F.1 * F.1ᵀ) * F.1 := by rw [hP]
      _ = F.1 * (F.1ᵀ * F.1) := by simp only [Matrix.mul_assoc]
      _ = F.1 := by rw [F.2, Matrix.mul_one]
  have hsq : R.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hR_orth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1; exact h1
  rcases sq_eq_one_iff.mp hsq with hpos | hneg
  · left
    have hRT_so : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (by rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hR_orth),
         by rw [Matrix.det_transpose]; exact hpos⟩
    exact Quotient.sound ⟨⟨Rᵀ, hRT_so⟩, Subtype.ext (by change G.1 * Rᵀᵀ = F.1; rw [Matrix.transpose_transpose, hGF])⟩
  · right
    let D : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun j => if j.1 = 0 then (-1 : ℝ) else 1
    have hD_det : D.det = -1 := by
      rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hk⟩ (fun j _ hj => if_neg (fun h0 => hj (Fin.ext h0)))
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
      ext i j; simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq, ↓reduceIte]; split_ifs <;> norm_num
      · simp [Matrix.diagonal_apply_ne, h]
    have hRD_orth : R * D ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
      (Matrix.orthogonalGroup (Fin k) ℝ).mul_mem hR_orth hD_orth
    have hRDT_so : (R * D)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ :=
      Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff' _ ℝ).mpr (by rw [Matrix.transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff _ ℝ).mp hRD_orth),
         by rw [Matrix.det_transpose, Matrix.det_mul, hneg, hD_det]; norm_num⟩
    exact Quotient.sound ⟨⟨(R * D)ᵀ, hRDT_so⟩,
      Subtype.ext (by change G.1 * (R * D)ᵀᵀ = F.1 * Dᵀ; rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, hGF, Matrix.diagonal_transpose])⟩

/-- Every continuous map `stdSimplex ℝ (Fin (n + 1)) → Gr̃_k(ℝ^N)` (`1 ≤ k`) lifts continuously
to `Stiefel k N`. -/
lemma exists_stiefelLift_of_stdSimplex {k N : ℕ} (hk : 1 ≤ k) {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), OrientedGrassmannian k N)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), Stiefel k N),
      ∀ t, (Quotient.mk _ (F t) : OrientedGrassmannian k N) = f t := by
  let Δ := stdSimplex ℝ (Fin (n + 1))
  have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  let v₀ : Δ := ⟨Pi.single 0 1, fun i => by by_cases h : i = 0 <;> simp [h], by simp⟩
  obtain ⟨F₀, hF₀⟩ := Quotient.mk_surjective (f v₀)
  let hlin : C(unitInterval × Δ, Δ) :=
    ⟨fun p => ⟨fun i => (1 - (p.1 : ℝ)) * v₀.1 i + (p.1 : ℝ) * p.2.1 i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (v₀.2.1 i)) (mul_nonneg p.1.2.1 (p.2.2.1 i)),
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, v₀.2.2, p.2.2.2]; ring⟩,
      Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))) _⟩
  obtain ⟨A, hA0, hA_act, _⟩ := exists_soLift_of_homotopy ((orientedGrProj k N).comp (f.comp hlin))
  refine ⟨⟨fun t => stiefelLeftMul (A (1, t)) F₀,
    (continuous_stiefelLeftMul k N).comp ((A.continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩, fun t => ?_⟩
  let γ₁ : unitInterval → OrientedGrassmannian k N := fun u => Quotient.mk _ (stiefelLeftMul (A (u, t)) F₀)
  let γ₂ : unitInterval → OrientedGrassmannian k N := fun u => Quotient.mk _ (stiefelFlip (stiefelLeftMul (A (u, t)) F₀))
  let γf : unitInterval → OrientedGrassmannian k N := fun u => f (hlin (u, t))
  let S₁ : Set unitInterval := {u | γ₁ u = γf u}
  let S₂ : Set unitInterval := {u | γ₂ u = γf u}
  have hcl₁ : IsClosed S₁ := @isClosed_eq _ _ _ _ (orientedStructure k N).t2B _ _
    (continuous_quotient_mk'.comp ((continuous_stiefelLeftMul k N).comp ((A.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)))
    (f.continuous.comp (hlin.continuous.comp (continuous_id.prodMk continuous_const)))
  have hcl₂ : IsClosed S₂ := @isClosed_eq _ _ _ _ (orientedStructure k N).t2B _ _
    (continuous_quotient_mk'.comp (continuous_smul.comp (continuous_const.prodMk ((continuous_stiefelLeftMul k N).comp
      ((A.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_const)))))
    (f.continuous.comp (hlin.continuous.comp (continuous_id.prodMk continuous_const)))
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext u; simp only [S₁, S₂, Set.mem_union, Set.mem_univ, iff_true]
    change γ₁ u = γf u ∨ γ₂ u = γf u
    obtain ⟨G, hG⟩ := Quotient.mk_surjective (γf u); rw [← hG]
    refine stiefel_same_gr_cases hk (stiefelLeftMul (A (u, t)) F₀) G ?_
    have hP0 : ((orientedGrProj k N).comp (f.comp hlin)) (0, t) = stiefelToGr F₀ := by
      have h0 : hlin (0, t) = v₀ := Subtype.ext (funext fun i => by simp [hlin])
      change orientedGrProj k N (f (hlin (0, t))) = stiefelToGr F₀; rw [h0, ← hF₀]; rfl
    have hPu : ((orientedGrProj k N).comp (f.comp hlin)) (u, t) = stiefelToGr G := by
      change orientedGrProj k N (γf u) = stiefelToGr G; rw [← hG]; rfl
    rw [stiefelToGr_leftMul, ← hP0, hA_act u t, hPu]
  have h0_mem : (0 : unitInterval) ∈ S₁ := by
    have h0 : hlin (0, t) = v₀ := Subtype.ext (funext fun i => by simp [hlin])
    change Quotient.mk _ (stiefelLeftMul (A (0, t)) F₀) = f (hlin (0, t))
    rw [hA0 t, h0, ← hF₀]; exact congrArg (Quotient.mk _) (Subtype.ext (Matrix.one_mul F₀.1))
  have hclopen : IsClopen S₁ := ⟨hcl₁, by
    rw [← isClosed_compl_iff, show S₁ᶜ = S₂ by
      ext u; exact ⟨fun hu => (by rw [hunion]; trivial : u ∈ S₁ ∪ S₂).resolve_left hu,
        fun h2 h1 => orientFlip_ne_self hk _ (h2.trans h1.symm)⟩]; exact hcl₂⟩
  have h1_mem : (1 : unitInterval) ∈ S₁ := by
    rw [isClopen_iff.mp hclopen |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0_mem⟩)]; trivial
  have h1 : hlin (1, t) = t := Subtype.ext (funext fun i => by simp [hlin])
  change γ₁ 1 = f t; rw [← h1]; exact h1_mem

/-! ### 3. Pullback Trivialization and `bSpinTrivialFibration` -/

private def bSpinPullbackHomeo {k N m n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), OrientedGrassmannian k N))
    (F : C(stdSimplex ℝ (Fin (n + 1)), Stiefel k N))
    (hF : ∀ t, (Quotient.mk _ (F t) : OrientedGrassmannian k N) = f t) :
    (stdSimplex ℝ (Fin (n + 1)) × RealProjManifold (bSpinFiberDim k m)) ≃ₜ
      { x : (spinStructure k N m).B × stdSimplex ℝ (Fin (n + 1)) // (spinToOriented k N m).toFun x.1 = f x.2 } := by
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  have : T2Space (spinStructure k N m).B := (spinStructure k N m).t2B
  let fwd : stdSimplex ℝ (Fin (n + 1)) × RealProjManifold (bSpinFiberDim k m) →
      { x : (spinStructure k N m).B × stdSimplex ℝ (Fin (n + 1)) // (spinToOriented k N m).toFun x.1 = f x.2 } :=
    fun p => ⟨(bSpinFiberMap k N m (F p.1) p.2, p.1), by
      obtain ⟨y, hy⟩ := Quotient.mk_surjective p.2; rw [← hy]; exact hF p.1⟩
  have hfwd_cont : Continuous fwd := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_fst) _
    have hq : IsQuotientMap (Prod.map (id : stdSimplex ℝ (Fin (n + 1)) → _) (rpProj (bSpinFiberDim k m))) :=
      (continuous_id.prodMap (continuous_rpProj _)).isClosedMap.isQuotientMap
        (continuous_id.prodMap (continuous_rpProj _)) (Function.Surjective.prodMap Function.surjective_id Quotient.mk_surjective)
    rw [hq.continuous_iff]
    let gTot : stdSimplex ℝ (Fin (n + 1)) × SmoothSphere (bSpinFiberDim k m) →
        PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N :=
      fun p => ⟨F p.1, (spinorSphereHomeoSmoothSphere k m).symm p.2⟩
    have hg_cont : Continuous gTot := principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
      (F.continuous.comp continuous_fst).prodMk ((spinorSphereHomeoSmoothSphere k m).symm.continuous.comp continuous_snd)
    exact continuous_quotient_mk'.comp hg_cont
  have hfwd_inj : Function.Injective fwd := fun ⟨t₁, q₁⟩ ⟨t₂, q₂⟩ h => by
    have ht : t₁ = t₂ := congrArg (fun z => z.1.2) h; subst ht
    obtain ⟨y₁, rfl⟩ := Quotient.mk_surjective q₁; obtain ⟨y₂, rfl⟩ := Quotient.mk_surjective q₂
    have hq : (Quotient.mk _ (⟨F t₁, (spinorSphereHomeoSmoothSphere k m).symm y₁⟩ :
        PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N) :
        (spinStructure k N m).B) =
      Quotient.mk _ ⟨F t₁, (spinorSphereHomeoSmoothSphere k m).symm y₂⟩ := congrArg (fun z => z.1.1) h
    obtain ⟨g, hg⟩ := Quotient.exact hq
    have hFmat : (F t₁).1 * (spinToSO k g).1ᵀ = (F t₁).1 := congrArg (fun z => z.frame.1) hg
    have hR1 : spinToSO k g = 1 := Subtype.ext <| by
      have hT : (spinToSO k g).1ᵀ = 1 := by
        calc (spinToSO k g).1ᵀ = ((F t₁).1ᵀ * (F t₁).1) * (spinToSO k g).1ᵀ := by rw [(F t₁).2, Matrix.one_mul]
          _ = 1 := by rw [Matrix.mul_assoc, hFmat, (F t₁).2]
      simpa using congrArg Matrix.transpose hT
    have hfib : g • (spinorSphereHomeoSmoothSphere k m).symm y₂ = (spinorSphereHomeoSmoothSphere k m).symm y₁ :=
      congrArg PrincipalTotal.fiber hg
    refine Prod.ext rfl (rpProj_eq_iff.mpr ?_)
    rcases (spinToSO_eq_one_iff g).mp hR1 with rfl | rfl
    · left; exact (spinorSphereHomeoSmoothSphere k m).symm.injective (by simpa [one_smul] using hfib.symm)
    · right; exact (spinorSphereHomeoSmoothSphere k m).symm.injective (by rw [spinorSphereHomeoSmoothSphere_symm_neg, hfib])
  have hfwd_surj : Function.Surjective fwd := fun ⟨⟨e, t⟩, het⟩ => by
    obtain ⟨⟨G, s⟩, rfl⟩ := Quotient.mk_surjective e
    obtain ⟨A, hA⟩ := Quotient.exact (het.trans (hF t).symm)
    obtain ⟨g, hg⟩ := surjective_spinToSO k A
    refine ⟨(t, rpProj (bSpinFiberDim k m) (spinorSphereHomeoSmoothSphere k m (g⁻¹ • s))), Subtype.ext (Prod.ext ?_ rfl)⟩
    have hstep : (fwd (t, rpProj (bSpinFiberDim k m) (spinorSphereHomeoSmoothSphere k m (g⁻¹ • s)))).1.1 =
        (Quotient.mk _ (⟨F t, (spinorSphereHomeoSmoothSphere k m).symm
          (spinorSphereHomeoSmoothSphere k m (g⁻¹ • s))⟩ :
          PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N) :
          (spinStructure k N m).B) := rfl
    rw [hstep, Homeomorph.symm_apply_apply]
    refine Quotient.sound ⟨g⁻¹, principalTotalEquivProd.injective (Prod.ext ?_ rfl)⟩
    have hG : ((soToOrthogonal k).comp (spinToSO k)) g • F t = G := by
      change soToOrthogonal k (spinToSO k g) • F t = G; rw [hg]; exact hA
    change ((soToOrthogonal k).comp (spinToSO k)) g⁻¹ • G = F t; rw [← hG, map_inv, inv_smul_smul]
  exact hfwd_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)

/-- **Simplex-trivial fibration structure** on `topSSetMap (spinToOriented k N m).toFun` with fiber
`topSSet (RealProjManifold (bSpinFiberDim k m))` (`1 ≤ k`). -/
def bSpinTrivialFibration (k N m : ℕ) (hk : 1 ≤ k) :
    SimplexTrivialFibration (topSSetMap (spinToOriented k N m).toFun)
      (topSSet (RealProjManifold (bSpinFiberDim k m))) where
  triv {n} b := by
    let f : C(stdSimplex ℝ (Fin (n + 1)), OrientedGrassmannian k N) :=
      (TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv (op ⦋n⦌) b
    let hLift := exists_stiefelLift_of_stdSimplex hk f
    let e := bSpinPullbackHomeo (m := m) f (Classical.choose hLift) (Classical.choose_spec hLift)
    let topMap : ∀ {q : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{0}).obj q),
        C(stdSimplex ℝ (Fin (q.unop.len + 1)), stdSimplex ℝ (Fin (n + 1))) :=
      fun s => (SimplexCategory.toTop₀.map (SSet.stdSimplex.objEquiv.{0} s)).hom
    have hnat_top : ∀ {q : SimplexCategoryᵒᵖ} (s : (Δ[n] : SSet.{0}).obj q)
        (α : (topSSet (spinStructure k N m).B).obj q),
        (topSSetMap (spinToOriented k N m).toFun).app q α =
          (topSSet (OrientedGrassmannian k N)).map (SSet.stdSimplex.objEquiv.{0} s).op b ↔
        ∀ u, (spinToOriented k N m).toFun (((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q α) u) = f (topMap s u) :=
      fun {q} s α => ⟨fun h u => congrArg (fun z => ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv q z) u) h,
        fun h => ((TopCat.of (OrientedGrassmannian k N)).toSSetObjEquiv q).injective (ContinuousMap.ext h)⟩
    have htopMap_comp : ∀ {q₁ q₂ : SimplexCategoryᵒᵖ} (φ : q₁ ⟶ q₂) (s : (Δ[n] : SSet.{0}).obj q₁)
        (u : stdSimplex ℝ (Fin (q₂.unop.len + 1))),
        topMap ((Δ[n] : SSet.{0}).map φ s) u = topMap s ((SimplexCategory.toTop₀.map φ.unop).hom u) := fun φ s u => by
      dsimp only [topMap]
      have h1 : SSet.stdSimplex.objEquiv.{0} ((Δ[n] : SSet.{0}).map φ s) = φ.unop ≫ SSet.stdSimplex.objEquiv.{0} s := rfl
      rw [h1, SimplexCategory.toTop₀.map_comp]; rfl
    exact
      { hom :=
          { app := fun q => TypeCat.ofHom fun x =>
              (x.1.2, ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q).symm
                ⟨fun u => (e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u),
                  (hnat_top x.1.2 x.1.1).mp x.2 u⟩).2,
                  continuous_snd.comp (e.symm.continuous.comp (Continuous.subtype_mk
                    (((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1).continuous.prodMk (topMap x.1.2).continuous) _))⟩)
            naturality := fun q₁ q₂ φ => by
              ext x; refine Prod.ext rfl ?_
              apply ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q₂).injective; ext u
              change (e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q₁ x.1.1)
                  ((SimplexCategory.toTop₀.map φ.unop).hom u), topMap ((Δ[n] : SSet.{0}).map φ x.1.2) u), _⟩).2 =
                (e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q₁ x.1.1)
                  ((SimplexCategory.toTop₀.map φ.unop).hom u), topMap x.1.2 ((SimplexCategory.toTop₀.map φ.unop).hom u)), _⟩).2
              congr 2; apply Subtype.ext; exact Prod.ext rfl (htopMap_comp φ x.1.2 u) }
        inv :=
          { app := fun q => TypeCat.ofHom fun y =>
              ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q).symm
                  ⟨fun u => (e (topMap y.1 u, ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2) u)).1.1,
                    (continuous_fst.comp (continuous_subtype_val.comp e.continuous)).comp
                      ((topMap y.1).continuous.prodMk ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2).continuous)⟩, y.1),
                (hnat_top y.1 _).mpr fun u => by
                  have hprop := (e (topMap y.1 u, ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2) u)).2
                  exact hprop⟩
            naturality := fun q₁ q₂ φ => by
              ext y; refine Subtype.ext (Prod.ext ?_ rfl)
              apply ((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q₂).injective; ext u
              change (e (topMap ((Δ[n] : SSet.{0}).map φ y.1) u,
                  ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q₁ y.2)
                    ((SimplexCategory.toTop₀.map φ.unop).hom u))).1.1 =
                (e (topMap y.1 ((SimplexCategory.toTop₀.map φ.unop).hom u),
                  ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q₁ y.2)
                    ((SimplexCategory.toTop₀.map φ.unop).hom u))).1.1
              rw [htopMap_comp φ y.1 u] }
        hom_inv_id := by
          ext q x; refine Subtype.ext (Prod.ext ?_ rfl)
          apply ((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q).injective; ext u
          have h1 := congrArg (fun z => z.1.2) (e.apply_symm_apply ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u),
            (hnat_top x.1.2 x.1.1).mp x.2 u⟩)
          have h2 := congrArg (fun z => z.1.1) (e.apply_symm_apply ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u),
            (hnat_top x.1.2 x.1.1).mp x.2 u⟩)
          change (e (topMap x.1.2 u, (e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u), _⟩).2)).1.1 =
            ((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u
          have hpair : (topMap x.1.2 u, (e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u),
              (hnat_top x.1.2 x.1.1).mp x.2 u⟩).2) =
            e.symm ⟨(((TopCat.of (spinStructure k N m).B).toSSetObjEquiv q x.1.1) u, topMap x.1.2 u),
              (hnat_top x.1.2 x.1.1).mp x.2 u⟩ := Prod.ext h1.symm rfl
          rw [hpair]; exact h2
        inv_hom_id := by
          refine CartesianMonoidalCategory.hom_ext _ _ (by ext q y; rfl) ?_
          ext q y; apply ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q).injective; ext u
          change (e.symm ⟨((e (topMap y.1 u, ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2) u)).1.1,
            topMap y.1 u), _⟩).2 = ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2) u
          exact congrArg Prod.snd (e.symm_apply_apply (topMap y.1 u, ((TopCat.of (RealProjManifold (bSpinFiberDim k m))).toSSetObjEquiv q y.2) u)) }
  triv_fst _ := rfl

/-! ### 4. Spinor Loop Embedding `ℝℙ¹ → ℝℙ^{D-1}` and Stiefel Frame Homotopy -/

/-- Identification of `S¹ ⊂ ℝ²` with the unit circle `Circle ⊂ ℂ`. -/
def sphere1ToCircle (u : SmoothSphere 1) : Circle :=
  ⟨⟨u.1 0, u.1 1⟩, mem_sphere_zero_iff_norm.mpr <| by
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    have hsq : ‖(⟨u.1 0, u.1 1⟩ : ℂ)‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; simpa [sq] using h
    nlinarith [norm_nonneg (⟨u.1 0, u.1 1⟩ : ℂ)]⟩

lemma fin0_ne_fin1 {k : ℕ} (hk : 2 ≤ k) : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

/-- Canonical `Spin(2) ↪ Spin(k)` loop in the `(0, 1)`-plane parameterized by `S¹`. -/
def spinLoopGen {k : ℕ} (hk : 2 ≤ k) (u : SmoothSphere 1) : SpinGroup k :=
  spinEmbed (fin2Embed ⟨0, by omega⟩ ⟨1, by omega⟩ (fin0_ne_fin1 hk)) (circleToSpinTwo (sphere1ToCircle u))

lemma continuous_spinLoopGen {k : ℕ} (hk : 2 ≤ k) : Continuous (spinLoopGen hk) := by
  let e01 : RealClifford false 2 := CliffordAlgebra.ι _ (Pi.single 0 1) * CliffordAlgebra.ι _ (Pi.single 1 1)
  have hcl : Continuous (fun u : Circle => (circleToSpinTwo u).1.1) := by
    rw [show (fun u : Circle => (circleToSpinTwo u).1.1) = fun u : Circle => (cliffordHomeoSpinor false 2).symm
        ((u : ℂ).re • cliffordEquivSpinor false 2 1 + (u : ℂ).im • cliffordEquivSpinor false 2 e01) from
      funext fun u => by
        change (circleToSpinTwo u).1.1 = (cliffordEquivSpinor false 2).symm _
        rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.symm_apply_apply]; simp [circleToSpinTwo, Algebra.algebraMap_eq_smul_one, e01]; rfl]
    exact (cliffordHomeoSpinor false 2).symm.continuous.comp <|
      ((Complex.continuous_re.comp continuous_subtype_val).smul continuous_const).add
        ((Complex.continuous_im.comp continuous_subtype_val).smul continuous_const)
  have hcirc : Continuous (circleToSpinTwo : Circle → SpinGroup 2) := (hcl.subtype_mk _).subtype_mk _
  have htoC : Continuous sphere1ToCircle := Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val).prodMk
        ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val))) _
  exact (continuous_spinEmbed _).comp (hcirc.comp htoC)

/-- Vacuum unit spinor in `RealSpinorSphere k (m + 1)` supported at `(0, ∅)`. -/
def spinorVac (k m : ℕ) : RealSpinorSphere k (m + 1) :=
  ⟨EuclideanSpace.single ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) 1, by simp⟩

lemma spinLoopGen_smul_vac {k m : ℕ} (hk : 2 ≤ k) (u : SmoothSphere 1) :
    (spinLoopGen hk u • spinorVac k m).1 =
      u.1 0 • EuclideanSpace.single ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) (1 : ℝ) +
      u.1 1 • EuclideanSpace.single ((0 : Fin (m + 1)), ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k))) (1 : ℝ) := by
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fin0_ne_fin1 hk
  have hcl : (spinLoopGen hk u).1.1 = algebraMap ℝ (RealClifford false k) (u.1 0) +
      u.1 1 • (CliffordAlgebra.ι _ (Pi.single i0 (1 : ℝ)) * CliffordAlgebra.ι _ (Pi.single i1 (1 : ℝ))) := by
    change cliffordEmbed (fin2Embed i0 i1 h01) (algebraMap ℝ (RealClifford false 2) (u.1 0) +
      u.1 1 • (CliffordAlgebra.ι _ (Pi.single 0 (1 : ℝ)) * CliffordAlgebra.ι _ (Pi.single 1 (1 : ℝ)))) = _
    rw [map_add, AlgHom.commutes, map_smul, map_mul, cliffordEmbed_ι, cliffordEmbed_ι,
      extendByZero_single, extendByZero_single, fin2Embed_zero, fin2Embed_one]
  have hrep1 : cliffordRep false k (CliffordAlgebra.ι _ (Pi.single i1 (1 : ℝ))) (vacSpinor k) = EuclideanSpace.single ({i1} : Finset (Fin k)) 1 := by
    ext S; rw [cliffordRep_ι_single]
    change flipSign S i1 * (if i1 ∈ S then (vacSpinor k) (S.erase i1) else pinSign false * (vacSpinor k) (insert i1 S)) =
      (EuclideanSpace.single ({i1} : Finset (Fin k)) (1 : ℝ)) S
    by_cases hS : S = {i1}
    · subst hS
      have hflt : ({i1} : Finset (Fin k)).filter (· < i1) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]; rintro rfl; exact lt_irrefl _
      simp [vacSpinor, flipSign, hflt, PiLp.single_apply]
    · rw [PiLp.single_apply, if_neg hS]
      by_cases hi1 : i1 ∈ S
      · rw [if_pos hi1]; have hne : S.erase i1 ≠ ∅ := fun he => hS (by rw [← Finset.insert_erase hi1, he]; rfl)
        simp [vacSpinor, hne]
      · rw [if_neg hi1]; simp [vacSpinor, Finset.insert_ne_empty i1 S]
  have hrep01 : cliffordRep false k (CliffordAlgebra.ι _ (Pi.single i0 (1 : ℝ)) * CliffordAlgebra.ι _ (Pi.single i1 (1 : ℝ))) (vacSpinor k) =
      EuclideanSpace.single ({i0, i1} : Finset (Fin k)) 1 := by
    rw [map_mul, Module.End.mul_apply, hrep1]; ext S; rw [cliffordRep_ι_single]
    change flipSign S i0 * (if i0 ∈ S then (EuclideanSpace.single ({i1} : Finset (Fin k)) (1 : ℝ)) (S.erase i0)
      else pinSign false * (EuclideanSpace.single ({i1} : Finset (Fin k)) (1 : ℝ)) (insert i0 S)) =
      (EuclideanSpace.single ({i0, i1} : Finset (Fin k)) (1 : ℝ)) S
    by_cases hS : S = {i0, i1}
    · subst hS
      have her : ({i0, i1} : Finset (Fin k)).erase i0 = {i1} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hx, h⟩ => h.resolve_left hx, fun h => ⟨h ▸ h01.symm, Or.inr h⟩⟩
      have hflt : ({i0, i1} : Finset (Fin k)).filter (· < i0) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hlt <;> exact Nat.not_lt_zero _ hlt
      simp [flipSign, her, hflt]
    · have hR : (EuclideanSpace.single ({i0, i1} : Finset (Fin k)) (1 : ℝ)) S = 0 := by simp [hS]
      rw [hR]
      by_cases hi0 : i0 ∈ S
      · rw [if_pos hi0]; have hne : S.erase i0 ≠ {i1} := fun he => hS (by rw [← Finset.insert_erase hi0, he])
        simp [hne]
      · rw [if_neg hi0]; have hne : insert i0 S ≠ {i1} := fun he => h01 (Finset.mem_singleton.mp (he ▸ Finset.mem_insert_self i0 S))
        simp [hne]
  refine PiLp.ext fun ⟨j, S⟩ => ?_
  change cliffordRep false k (spinLoopGen hk u).1.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => (spinorVac k m).1 (j, T)) S = _
  rw [hcl, map_add, map_smul, AlgHom.commutes]
  by_cases hj : j = 0
  · subst hj
    have hv : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (spinorVac k m).1 (0, T)) = vacSpinor k :=
      PiLp.ext fun T => by simp [spinorVac, vacSpinor, PiLp.single_apply]
    rw [hv, LinearMap.add_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply, hrep01]
    simp [vacSpinor, PiLp.single_apply]
    split_ifs <;> ring
  · have hv : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (spinorVac k m).1 (j, T)) = 0 :=
      PiLp.ext fun T => by simp [spinorVac, hj]
    rw [hv, map_zero]; simp [hj]

lemma spinLoopGen_neg_smul_vac {k m : ℕ} (hk : 2 ≤ k) (u : SmoothSphere 1) :
    spinLoopGen hk (-u) • spinorVac k m = (-1 : SpinGroup k) • (spinLoopGen hk u • spinorVac k m) := by
  apply Subtype.ext; rw [spinLoopGen_smul_vac]
  have hneg' : ((-1 : SpinGroup k) • (spinLoopGen hk u • spinorVac k m)).1 = -(spinLoopGen hk u • spinorVac k m).1 :=
    PiLp.ext fun ⟨j, S⟩ => by change cliffordRep false k (-1) _ S = -_; simp
  rw [hneg', spinLoopGen_smul_vac]; ext p; change (-u.1 0) * _ + (-u.1 1) * _ = -(u.1 0 * _ + u.1 1 * _); ring

/-- Linear embedding `ℝℙ¹ → ℝℙ^{D-1}` generated by the `Spin(2) ↪ Spin(k)` orbit of `spinorVac`. -/
def rpOneToFiber {k m : ℕ} (hk : 2 ≤ k) : C(RealProjManifold 1, RealProjManifold (bSpinFiberDim k m)) where
  toFun := Quotient.lift (fun u : SmoothSphere 1 =>
    rpProj (bSpinFiberDim k m) (spinorSphereHomeoSmoothSphere k m (spinLoopGen hk u • spinorVac k m)))
    fun u₁ u₂ h => by
      rcases rpProj_eq_iff.mp (Quotient.sound h) with rfl | hneg
      · rfl
      · rw [hneg, spinLoopGen_neg_smul_vac, spinorSphereHomeoSmoothSphere_neg_smul, rpProj_neg]
  continuous_toFun := ((continuous_rpProj _).comp ((spinorSphereHomeoSmoothSphere k m).continuous.comp
    (continuous_smul.comp ((continuous_spinLoopGen hk).prodMk continuous_const)))).quotient_lift _

/-- Explicit Stiefel frame homotopy contracting the `SO(2)` rotation of the first two coordinates
into the orthogonal `(k, k + 1)`-plane (`2 ≤ k`, `k + 2 ≤ N`). -/
def famFrame {k N : ℕ} (hk : 2 ≤ k) (hN : k + 2 ≤ N) (t : unitInterval) (u : SmoothSphere 1) : Stiefel k N :=
  let M : Matrix (Fin N) (Fin k) ℝ := fun r j =>
    let c := Real.cos ((t : ℝ) * Real.pi / 2); let d := Real.sin ((t : ℝ) * Real.pi / 2)
    let a := u.1 0 ^ 2 - u.1 1 ^ 2; let b := 2 * u.1 0 * u.1 1
    if j.1 = 0 then (if r.1 = 0 then c * a else if r.1 = 1 then c * (-b) else if r.1 = k then d else 0)
    else if j.1 = 1 then (if r.1 = 0 then c * b else if r.1 = 1 then c * a else if r.1 = k + 1 then d else 0)
    else if r.1 = j.1 then 1 else 0
  ⟨M, by
    ext j₁ j₂
    have hxy : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
      have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp u.2); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h; simpa [sq] using h
    have hab : (u.1 0 ^ 2 - u.1 1 ^ 2) ^ 2 + (2 * u.1 0 * u.1 1) ^ 2 = 1 := by nlinarith [hxy]
    have hcd : Real.cos ((t : ℝ) * Real.pi / 2) ^ 2 + Real.sin ((t : ℝ) * Real.pi / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    let r0 : Fin N := ⟨0, by omega⟩; let r1 : Fin N := ⟨1, by omega⟩
    let rk : Fin N := ⟨k, by omega⟩; let rk1 : Fin N := ⟨k + 1, by omega⟩
    have h01 : r0 ≠ r1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    have hsub3 : ∀ (x : Fin N) (f : Fin N → ℝ), x ≠ r0 → x ≠ r1 → (∀ r, r ∉ ({r0, r1, x} : Finset (Fin N)) → f r = 0) →
        ∑ r : Fin N, f r = f r0 + f r1 + f x := fun x f hx0 hx1 hsupp => by
      rw [← Finset.sum_subset (Finset.subset_univ {r0, r1, x}) (fun r _ hr => hsupp r hr),
        Finset.sum_insert (by simp [h01, hx0.symm]), Finset.sum_insert (by simp [hx1.symm]), Finset.sum_singleton]; ring
    change ∑ r : Fin N, M r j₁ * M r j₂ = if j₁ = j₂ then 1 else 0
    by_cases hj1 : j₁.1 = 0 <;> by_cases hj2 : j₂.1 = 0
    · rw [if_pos (Fin.ext (by omega)), hsub3 rk _ (fun h => by have : k = 0 := congrArg Fin.val h; omega)
        (fun h => by have : k = 1 := congrArg Fin.val h; omega)
        (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, r0, r1, rk] at hr
                        simp [M, hj1, hj2, hr.1, hr.2.1, hr.2.2])]
      simp only [M, hj1, hj2, r0, r1, rk, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show k ≠ 0 by omega, show k ≠ 1 by omega]; nlinarith [hab, hcd]
    · rw [if_neg (fun h => hj2 (by rw [← h]; exact hj1))]
      by_cases hj2' : j₂.1 = 1
      · rw [← Finset.sum_subset (Finset.subset_univ {r0, r1}) (fun r _ hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, r0, r1] at hr
            dsimp only [M]; split_ifs <;> first | omega | ring),
          Finset.sum_pair h01]; simp [M, hj1, hj2', r0, r1]; ring
      · exact Finset.sum_eq_zero fun r _ => by dsimp only [M]; split_ifs <;> first | omega | ring
    · rw [if_neg (fun h => hj1 (by rw [h]; exact hj2))]
      by_cases hj1' : j₁.1 = 1
      · rw [← Finset.sum_subset (Finset.subset_univ {r0, r1}) (fun r _ hr => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, r0, r1] at hr
            dsimp only [M]; split_ifs <;> first | omega | ring),
          Finset.sum_pair h01]; simp [M, hj1', hj2, r0, r1]; ring
      · exact Finset.sum_eq_zero fun r _ => by dsimp only [M]; split_ifs <;> first | omega | ring
    · by_cases hj1' : j₁.1 = 1 <;> by_cases hj2' : j₂.1 = 1
      · rw [if_pos (Fin.ext (by omega)), hsub3 rk1 _ (fun h => by have : k + 1 = 0 := congrArg Fin.val h; omega)
          (fun h => by have : k + 1 = 1 := congrArg Fin.val h; omega)
          (fun r hr => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff, r0, r1, rk1] at hr
                          simp [M, hj1', hj2', hr.1, hr.2.1, hr.2.2])]
        simp only [M, hj1', hj2', r0, r1, rk1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, show k + 1 ≠ 0 by omega, show k + 1 ≠ 1 by omega]; nlinarith [hab, hcd]
      · rw [if_neg (fun h => hj2' (by rw [← h]; exact hj1'))]; exact Finset.sum_eq_zero fun r _ => by dsimp only [M]; split_ifs <;> first | omega | ring
      · rw [if_neg (fun h => hj1' (by rw [h]; exact hj2'))]; exact Finset.sum_eq_zero fun r _ => by dsimp only [M]; split_ifs <;> first | omega | ring
      · rw [Finset.sum_eq_single ⟨j₁.1, by omega⟩ (fun r _ hr => by simp only [M, hj1, hj1', hj2, hj2', ↓reduceIte]; rw [if_neg (fun h => hr (Fin.ext h)), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]; simp only [M, hj1, hj1', hj2, hj2', ↓reduceIte]
        by_cases h12 : j₁ = j₂
        · subst h12; simp
        · rw [if_neg h12, if_neg (fun h => h12 (Fin.ext h)), mul_zero]⟩

/-- Concrete non-vacuous sanity check: `bSpinTrivialFibration 2 6 0` has fiber `ℝℙ³` (`dim = 3`)
and its `0`-simplex trivialization preserves the `Δ[0]` projection. -/
theorem bSpinFibration_triv_sanity :
    bSpinFiberDim 2 0 = 3 ∧
    ∀ b : (topSSet (OrientedGrassmannian 2 6)) _⦋0⦌,
      ((bSpinTrivialFibration 2 6 0 (by omega)).triv b).hom ≫
        fst Δ[0] (topSSet (RealProjManifold (bSpinFiberDim 2 0))) =
      simplexPullbackProj (topSSetMap (spinToOriented 2 6 0).toFun) b :=
  ⟨rfl, fun b => (bSpinTrivialFibration 2 6 0 (by omega)).triv_fst b⟩

end SymmetryPhysics.Topology.GeometricBordism.BSpinCohomology
