/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.Sp1ToSpin4

/-!
# The Geometric Witten `SU(2)` Map `(ℍℙ^n)_+ ∧ MSpin → MSpin`

Constructs the geometric Whitney-smash map underlying the Witten `SU(2)` anomaly invariant:

1. **Quaternionic Stiefel frame (`quatFrame`, `quatFrame_rightMul`, `quatFrame_taut_mem`):**
   associates to each `z ∈ S^{4n+3} ⊂ ℍ^{n+1}` the orthonormal 4-frame
   `(z, zi, zj, zk) ∈ Stiefel 4 (4(n+1))`, equivariant for `sp1ToSpin4 : Sp(1) → Spin(4)`.
2. **Block-diagonal frames (`blockStiefel`, `blockStiefel_smul`):** combines frames in
   `Stiefel k N` and `Stiefel 4 M` into `Stiefel (k + 4) (N + M)` equivariantly under
   `Spin(k) × Spin(4) → Spin(k + 4)`.
3. **Whitney-smash map (`mspinWhitneySmashAux`, `mspinWhitneySmash`):** pointed continuous map
   `(ℍℙ^n)_+ ∧ MSpin(k, N, m) → MSpin(k + 4, N + 4n, m)` (`1 ≤ n`), built from `blockStiefel`
   and `spinorTensorPlus` across `thomTautQuatLineHomeomorphQuatProj (n - 1)`, together with
   the chiral unit-spinor path `wittenSpinor4Path` from `vacSpinor 4` to `wittenSpinor4` and
   a non-vacuous witness that `mspinWhitneySmash` maps zero-section points off `mthetaBase`.
-/

noncomputable section

open Matrix Set Metric Topology FiberBundle Function
open scoped BigOperators Classical Quaternion RealInnerProductSpace unitInterval
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec

namespace SymmetryPhysics.Topology.GeometricBordism.WittenSU2

/-! ### Part 1: Quaternionic Stiefel Frame and Block-Diagonal Direct Sum -/

private def quatBasis (a : Fin 4) : ℍ :=
  Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℝ) a 1))

private lemma quatTuple_quatBasis (a b : Fin 4) :
    Quaternion.linearIsometryEquivTuple (quatBasis a) b = Pi.single (M := fun _ : Fin 4 => ℝ) a 1 b := by
  rw [quatBasis, Quaternion.linearIsometryEquivTuple.apply_symm_apply]

/-- Orthonormal 4-frame `(z, zi, zj, zk) ∈ Stiefel 4 (4(n+1))` spanning the tautological
quaternionic line `z · ℍ ⊂ ℍ^{n+1} ≃ ℝ^{4(n+1)}`. -/
def quatFrame (n : ℕ) (z : QuatSphere n) : Stiefel 4 (4 * (n + 1)) :=
  ⟨Matrix.of fun idx a => quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis a)) idx, by
    ext a b; rw [Matrix.mul_apply]
    have hinner : (∑ idx : Fin (4 * (n + 1)),
        quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis a)) idx *
          quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis b)) idx) =
        ⟪quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis a)),
          quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis b))⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; simp [mul_comm]
    change (∑ idx : Fin (4 * (n + 1)),
      quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis a)) idx *
        quatToRealEquiv (n + 1) (quatRightMul z.1 (quatBasis b)) idx) = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b
    rw [hinner]
    have hpol : ∀ c₁ c₂ : ℍ, ⟪quatToRealEquiv (n + 1) (quatRightMul z.1 c₁),
        quatToRealEquiv (n + 1) (quatRightMul z.1 c₂)⟫ =
        ⟪Quaternion.linearIsometryEquivTuple c₁, Quaternion.linearIsometryEquivTuple c₂⟫ := fun c₁ c₂ => by
      have hnorm : ∀ c : ℍ, ‖quatToRealEquiv (n + 1) (quatRightMul z.1 c)‖ = ‖Quaternion.linearIsometryEquivTuple c‖ := fun c => by
        rw [(quatToRealEquiv (n + 1)).norm_map, Quaternion.linearIsometryEquivTuple.norm_map,
          norm_quatRightMul, norm_eq_of_mem_sphere z, one_mul]
      have hadd : quatRightMul z.1 (c₁ + c₂) = quatRightMul z.1 c₁ + quatRightMul z.1 c₂ := PiLp.ext fun _ => mul_add _ _ _
      rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← map_add, ← map_add, ← hadd, hnorm (c₁ + c₂), hnorm c₁, hnorm c₂]
    rw [hpol, quatBasis, quatBasis, Quaternion.linearIsometryEquivTuple.apply_symm_apply,
      Quaternion.linearIsometryEquivTuple.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]⟩

lemma quatFrame_rightMul (n : ℕ) (z : QuatSphere n) (q : UnitQuat) :
    quatFrame n (sp1ActSphere n q z) = soToOrthogonal 4 (spinToSO 4 (sp1ToSpin4 q)⁻¹) • quatFrame n z := by
  apply Subtype.ext; ext idx a
  change quatToRealEquiv (n + 1) (quatRightMul (quatRightMul z.1 q.1) (quatBasis a)) idx =
    ((quatFrame n z).1 * (spinToSO 4 (sp1ToSpin4 q)⁻¹).1ᵀ) idx a
  rw [quatRightMul_mul, Matrix.mul_apply, map_inv]
  have hinvT : ((spinToSO 4 (sp1ToSpin4 q))⁻¹).1ᵀ = (spinToSO 4 (sp1ToSpin4 q)).1 := by
    have hmul : (spinToSO 4 (sp1ToSpin4 q)).1 * ((spinToSO 4 (sp1ToSpin4 q))⁻¹).1 = 1 :=
      congrArg (fun A : Matrix.specialOrthogonalGroup (Fin 4) ℝ => A.1) (mul_inv_cancel _)
    have hEq : ((spinToSO 4 (sp1ToSpin4 q))⁻¹).1 = (spinToSO 4 (sp1ToSpin4 q)).1ᵀ := by
      calc ((spinToSO 4 (sp1ToSpin4 q))⁻¹).1
          = ((spinToSO 4 (sp1ToSpin4 q)).1ᵀ * (spinToSO 4 (sp1ToSpin4 q)).1) * ((spinToSO 4 (sp1ToSpin4 q))⁻¹).1 := by
              rw [(Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp (spinToSO 4 (sp1ToSpin4 q)).2.1, Matrix.one_mul]
        _ = (spinToSO 4 (sp1ToSpin4 q)).1ᵀ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [hEq, Matrix.transpose_transpose]
  rw [hinvT]
  have hqa : q.1 * quatBasis a = ∑ b : Fin 4, ((spinToSO 4 (sp1ToSpin4 q)).1 b a) • quatBasis b := by
    have hcol : ∀ b : Fin 4, (spinToSO 4 (sp1ToSpin4 q)).1 b a = quatLeftMulVec q.1 (Pi.single a 1) b := fun b => by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (spinToSO_sp1ToSpin4_mulVec q (Pi.single a 1)) b
    apply Quaternion.linearIsometryEquivTuple.injective; apply PiLp.ext; intro b
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b]
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, quatTuple_quatBasis, Pi.single_eq_same, mul_one, hcol b]; rfl
    · intro c _ hcb; rw [map_smul, PiLp.smul_apply, smul_eq_mul, quatTuple_quatBasis, Pi.single_eq_of_ne (Ne.symm hcb), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hqa]
  have hrm : quatRightMul z.1 (∑ b : Fin 4, ((spinToSO 4 (sp1ToSpin4 q)).1 b a) • quatBasis b) =
      ∑ b : Fin 4, ((spinToSO 4 (sp1ToSpin4 q)).1 b a) • quatRightMul z.1 (quatBasis b) := by
    apply PiLp.ext; intro j; simp [quatRightMul, Finset.mul_sum]
  rw [hrm, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun b _ => by simp [quatFrame, map_smul, mul_comm]

lemma quatFrame_taut_mem (n : ℕ) (z : QuatSphere n) (v : TautQuatLineFiber n (hpProj n z)) :
    ((quatFrame n z).1 * (quatFrame n z).1ᵀ) *ᵥ (quatToRealEquiv (n + 1) v.1) = quatToRealEquiv (n + 1) v.1 := by
  obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n z v.1).mp v.2
  have hc_exp : c = ∑ a : Fin 4, Quaternion.linearIsometryEquivTuple c a • quatBasis a := by
    apply Quaternion.linearIsometryEquivTuple.injective; apply PiLp.ext; intro b
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single b]
    · rw [map_smul, PiLp.smul_apply, smul_eq_mul, quatTuple_quatBasis, Pi.single_eq_same, mul_one]
    · intro a _ hab; rw [map_smul, PiLp.smul_apply, smul_eq_mul, quatTuple_quatBasis, Pi.single_eq_of_ne (Ne.symm hab), mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hv_col : quatToRealEquiv (n + 1) v.1 =
      (quatFrame n z).1 *ᵥ (fun a : Fin 4 => Quaternion.linearIsometryEquivTuple c a) := by
    have hrm : v.1 = ∑ a : Fin 4, Quaternion.linearIsometryEquivTuple c a • quatRightMul z.1 (quatBasis a) := by
      rw [hc]; conv_lhs => rw [hc_exp]
      apply PiLp.ext; intro j; simp [quatRightMul, Finset.mul_sum]
    funext idx; rw [hrm, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simpa [Matrix.mulVec, dotProduct, quatFrame, map_smul] using
      Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) => mul_comm (Quaternion.linearIsometryEquivTuple c a) _
  rw [hv_col, Matrix.mulVec_mulVec, Matrix.mul_assoc, (quatFrame n z).2, Matrix.mul_one]

private lemma castAdd4_ne_natAdd {k : ℕ} (a : Fin k) (b : Fin 4) : Fin.castAdd 4 a ≠ Fin.natAdd k b := fun h => by
  have hv : a.1 = k + b.1 := congrArg Fin.val h; omega

/-- Block-diagonal direct sum of Stiefel frames `F₁ ∈ Stiefel k N` and `F₂ ∈ Stiefel 4 M`. -/
def blockStiefel {k N M : ℕ} (F₁ : Stiefel k N) (F₂ : Stiefel 4 M) : Stiefel (k + 4) (N + M) :=
  ⟨Matrix.of fun i a => Fin.addCases
      (fun i₁ => Fin.addCases (fun a₁ => F₁.1 i₁ a₁) (fun _ => 0) a)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun a₂ => F₂.1 i₂ a₂) a) i, by
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun a₁ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b)
      (fun a₂ => Fin.addCases (fun b₁ => ?_) (fun b₂ => ?_) b) a
    · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_inj] using congrFun (congrFun F₁.2 a₁) b₁
    · simp [castAdd4_ne_natAdd a₁ b₂]
    · simp [(castAdd4_ne_natAdd b₁ a₂).symm]
    · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_inj] using congrFun (congrFun F₂.2 a₂) b₂⟩

lemma blockStiefel_smul {k N M : ℕ} (g₁ : SpinGroup k) (g₂ : SpinGroup 4)
    (F₁ : Stiefel k N) (F₂ : Stiefel 4 M) :
    blockStiefel (soToOrthogonal k (spinToSO k g₁) • F₁) (soToOrthogonal 4 (spinToSO 4 g₂) • F₂) =
      soToOrthogonal (k + 4) (spinToSO (k + 4) (spinEmbed (Fin.castAddEmb 4) g₁ * spinEmbed (Fin.natAddEmb k) g₂)) •
        blockStiefel F₁ F₂ := by
  have h1r : ∀ (x : Fin (k + 4)) (s : Fin 4),
      (spinToSO (k + 4) (spinEmbed (Fin.castAddEmb 4) g₁)).1 x (Fin.natAdd k s) = if x = Fin.natAdd k s then 1 else 0 := fun x s =>
    spinToSO_spinEmbed_apply_notMem_right (Fin.castAddEmb 4) g₁ x fun ⟨r, hr⟩ => castAdd4_ne_natAdd r s hr
  have h1l : ∀ (x₂ : Fin 4) (r : Fin k),
      (spinToSO (k + 4) (spinEmbed (Fin.castAddEmb 4) g₁)).1 (Fin.natAdd k x₂) (Fin.castAdd 4 r) = 0 := fun x₂ r =>
    spinToSO_spinEmbed_apply_notMem_left (Fin.castAddEmb 4) g₁ (fun ⟨r', hr'⟩ => castAdd4_ne_natAdd r' x₂ hr') r
  have h2r : ∀ (x : Fin (k + 4)) (y₁ : Fin k),
      (spinToSO (k + 4) (spinEmbed (Fin.natAddEmb k) g₂)).1 x (Fin.castAdd 4 y₁) = if x = Fin.castAdd 4 y₁ then 1 else 0 := fun x y₁ =>
    spinToSO_spinEmbed_apply_notMem_right (Fin.natAddEmb k) g₂ x fun ⟨s, hs⟩ => castAdd4_ne_natAdd y₁ s hs.symm
  have h2l : ∀ (r : Fin k) (y₂ : Fin 4),
      (spinToSO (k + 4) (spinEmbed (Fin.natAddEmb k) g₂)).1 (Fin.castAdd 4 r) (Fin.natAdd k y₂) = 0 := fun r y₂ =>
    spinToSO_spinEmbed_apply_notMem_left (Fin.natAddEmb k) g₂ (fun ⟨s, hs⟩ => castAdd4_ne_natAdd r s hs.symm) y₂
  have hmat : ∀ (x y : Fin (k + 4)),
      (spinToSO (k + 4) (spinEmbed (Fin.castAddEmb 4) g₁ * spinEmbed (Fin.natAddEmb k) g₂)).1 x y =
        Fin.addCases (fun x₁ => Fin.addCases (fun y₁ => (spinToSO k g₁).1 x₁ y₁) (fun _ => 0) y)
          (fun x₂ => Fin.addCases (fun _ => 0) (fun y₂ => (spinToSO 4 g₂).1 x₂ y₂) y) x := fun x y => by
    rw [map_mul]; change ((spinToSO (k + 4) _).1 * (spinToSO (k + 4) _).1) x y = _
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun x₁ => Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y)
      (fun x₂ => Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y) x
    · simp only [h1r, h2r, castAdd4_ne_natAdd, (castAdd4_ne_natAdd _ _).symm, ↓reduceIte,
        Finset.sum_const_zero, add_zero, Fin.castAdd_inj, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, Fin.addCases_left]
      exact spinToSO_spinEmbed_apply_mem (Fin.castAddEmb 4) g₁ x₁ y₁
    · simp [h1r, h2l, castAdd4_ne_natAdd]
    · simp [h1l, h2r, (castAdd4_ne_natAdd _ _).symm]
    · simp only [h1l, h1r, zero_mul, Finset.sum_const_zero, zero_add, Fin.natAdd_inj,
        ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.addCases_right]
      exact spinToSO_spinEmbed_apply_mem (Fin.natAddEmb k) g₂ x₂ y₂
  apply Subtype.ext; ext i a
  change (blockStiefel _ _).1 i a = ((blockStiefel F₁ F₂).1 * (spinToSO (k + 4) _).1ᵀ) i a
  rw [Matrix.mul_apply, Fin.sum_univ_add]; simp_rw [Matrix.transpose_apply, hmat]
  refine Fin.addCases (fun i₁ => Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a)
    (fun i₂ => Fin.addCases (fun a₁ => ?_) (fun a₂ => ?_) a) i
  · simp only [blockStiefel, Fin.addCases_left, Fin.addCases_right, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    change (F₁.1 * (spinToSO k g₁).1ᵀ) i₁ a₁ = _; rw [Matrix.mul_apply]; rfl
  · simp [blockStiefel]
  · simp [blockStiefel]
  · simp only [blockStiefel, Fin.addCases_left, Fin.addCases_right, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, zero_add]
    change (F₂.1 * (spinToSO 4 g₂).1ᵀ) i₂ a₂ = _; rw [Matrix.mul_apply]; rfl

/-! ### Part 2: Pointed Whitney-Smash Map `(ℍℙ^n)_+ ∧ MSpin → MSpin` -/

private lemma compactT2_diskBundle_spin (k N m : ℕ) :
    CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) ∧
    T2Space (DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) := by
  let θ := spinStructure k N m
  let P := PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N
  have : CompactSpace P := principalTotalHomeoProd.symm.compactSpace
  have : CompactSpace θ.B := isCompact_univ_iff.mp <| by
    have huniv : (Set.univ : Set θ.B) = Set.range (Quotient.mk (MulAction.orbitRel (SpinGroup k) P)) :=
      (Set.range_eq_univ.mpr Quotient.mk_surjective).symm
    rw [huniv]; exact isCompact_range continuous_quotient_mk'
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let emb : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle →
      θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun d => (d.1.1, ⟨d.1.2.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact d.2⟩)
  let g : θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 →
      θ.B × (Grassmannian k N × EuclideanSpace ℝ (Fin N)) := fun p => (p.1, (θ.map p.1, p.2.1))
  have hcomp_ind : IsInducing (g ∘ emb) :=
    (IsInducing.id.prodMap (isInducing_tautEmbed k N)).comp
      ((inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).comp IsInducing.subtypeVal)
  have hemb_cont : Continuous emb :=
    ((Pullback.continuous_proj _ _ θ.map).comp continuous_subtype_val).prodMk <|
      Continuous.subtype_mk (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
        ((Pullback.continuous_lift _ _ θ.map).comp continuous_subtype_val))) _
  have hemb_ind : IsInducing emb :=
    hcomp_ind.of_comp hemb_cont (continuous_fst.prodMk ((θ.map.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)))
  have hemb_inj : Injective emb := fun d₁ d₂ h => by
    have h1 : d₁.1.1 = d₂.1.1 := congrArg Prod.fst h
    have h2 : d₁.1.2.1 = d₂.1.2.1 := congrArg (fun p => p.2.1) h
    rcases d₁ with ⟨⟨b₁, ⟨v₁, hv₁⟩⟩, hd₁⟩; rcases d₂ with ⟨⟨b₂, ⟨v₂, hv₂⟩⟩, hd₂⟩
    dsimp only at h1 h2; subst h1; subst h2; rfl
  have hrange_closed : IsClosed (Set.range emb) := by
    have heq : Set.range emb = {p : θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 |
        (θ.map p.1).1 *ᵥ p.2.1.ofLp = p.2.1.ofLp} := by
      ext ⟨b, ⟨v, hv⟩⟩; constructor
      · rintro ⟨d, hd⟩; have h1 : d.1.1 = b := congrArg Prod.fst hd
        have h2 : d.1.2.1 = v := congrArg (fun p => p.2.1) hd; subst h1; subst h2; exact d.1.2.2
      · intro hmul; exact ⟨⟨Bundle.TotalSpace.mk b ⟨v, hmul⟩, by change ‖v‖ ≤ 1; have h := hv; rwa [Metric.mem_closedBall, dist_zero_right] at h⟩, rfl⟩
    rw [heq]
    have hvec : Continuous (fun p : θ.B × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 => p.2.1.ofLp) :=
      (EuclideanSpace.equiv (Fin N) ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact isClosed_eq ((continuous_subtype_val.comp (θ.map.continuous.comp continuous_fst)).matrix_mulVec hvec) hvec
  exact ⟨isCompact_univ_iff.mp <| hemb_ind.isCompact_iff.mpr (by rw [Set.image_univ]; exact hrange_closed.isCompact),
    (IsEmbedding.mk hemb_ind hemb_inj).t2Space⟩

/-- Classifying-space pairing `ℍℙ^{k0} × BSpin(k, N, m) → BSpin(k + 4, N + 4(k0 + 1), m)`. -/
def mspinWhitneyBase (k N m k0 : ℕ) :
    QuatProjManifold k0 × (spinStructure k N m).B → (spinStructure (k + 4) (N + 4 * (k0 + 1)) m).B :=
  fun q => Quotient.liftOn₂ q.1 q.2 (fun z p =>
    Quotient.mk _ (PrincipalTotal.mk (blockStiefel p.frame (quatFrame k0 z)) (spinorTensorPlus k m p.fiber)))
    (fun z₁ p₁ z₂ p₂ ⟨u, hu⟩ ⟨g, hg⟩ => Quotient.sound
      ⟨spinEmbed (Fin.castAddEmb 4) g * spinEmbed (Fin.natAddEmb k) (sp1ToSpin4 u), by
        have hz₂ : z₂ = sp1ActSphere k0 u z₁ := Subtype.ext hu.symm
        have hp₁ : p₁ = g • p₂ := hg.symm; subst hz₂; subst hp₁
        apply principalTotalEquivProd.injective; refine Prod.ext ?_ ?_
        · change soToOrthogonal (k + 4) (spinToSO (k + 4) _) • blockStiefel p₂.frame (quatFrame k0 (sp1ActSphere k0 u z₁)) =
            blockStiefel (soToOrthogonal k (spinToSO k g) • p₂.frame) (quatFrame k0 z₁)
          rw [← blockStiefel_smul, quatFrame_rightMul k0 z₁ u, ← mul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_smul]
        · change (spinEmbed (Fin.castAddEmb 4) g * spinEmbed (Fin.natAddEmb k) (sp1ToSpin4 u)) •
            spinorTensorPlus k m p₂.fiber = spinorTensorPlus k m (g • p₂.fiber)
          rw [mul_smul, spinorTensorPlus_smul_right, spinorTensorPlus_smul_left]⟩)

/-- Radial max-norm preserving direct sum `ℝ^N × ℝ^M → ℝ^{N + M}` with `‖(v₁, v₂)‖ ↦ max ‖v₁‖ ‖v₂‖`. -/
def mspinWhitneyScale {N M : ℕ} (v : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin (N + M)) :=
  let d := Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)
  if d = 0 then 0 else (max ‖v.1‖ ‖v.2‖ / d) • WithLp.toLp 2 (Fin.addCases (fun i₁ => v.1 i₁) (fun i₂ => v.2 i₂))

lemma norm_mspinWhitneyScale {N M : ℕ} (v₁ : EuclideanSpace ℝ (Fin N)) (v₂ : EuclideanSpace ℝ (Fin M)) :
    ‖mspinWhitneyScale (v₁, v₂)‖ = max ‖v₁‖ ‖v₂‖ := by
  dsimp only [mspinWhitneyScale]; set d := Real.sqrt (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)
  have hjn : ‖(WithLp.toLp 2 (Fin.addCases (fun i₁ => v₁ i₁) (fun i₂ => v₂ i₂)) : EuclideanSpace ℝ (Fin (N + M)))‖ = d := by
    have hsq : ‖(WithLp.toLp 2 (Fin.addCases (fun i₁ => v₁ i₁) (fun i₂ => v₂ i₂)) : EuclideanSpace ℝ (Fin (N + M)))‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp
    dsimp only [d]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  by_cases hd : d = 0
  · have hsq : ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 = 0 := by have := congrArg (· ^ 2) hd; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
    have h1 : v₁ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₁‖, sq_nonneg ‖v₂‖, norm_nonneg v₁])
    have h2 : v₂ = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v₁‖, sq_nonneg ‖v₂‖, norm_nonneg v₂])
    simp [hd, h1, h2]
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hd)
    rw [if_neg hd, norm_smul, hjn, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (le_trans (norm_nonneg v₁) (le_max_left _ _)) hd_pos.le), div_mul_cancel₀ _ hd]

lemma mspinWhitneyScale_mem {k N m k0 : ℕ} (x : QuatProjManifold k0) (b : (spinStructure k N m).B)
    (v₁ : (spinStructure k N m).tautBundle b) (v₂ : TautQuatLineFiber k0 x) :
    ((spinStructure (k + 4) (N + 4 * (k0 + 1)) m).map (mspinWhitneyBase k N m k0 (x, b))).1 *ᵥ
      (mspinWhitneyScale (v₁.1, quatToRealEquiv (k0 + 1) v₂.1)).ofLp =
      (mspinWhitneyScale (v₁.1, quatToRealEquiv (k0 + 1) v₂.1)).ofLp := by
  have hmem : ((spinStructure (k + 4) (N + 4 * (k0 + 1)) m).map (mspinWhitneyBase k N m k0 (x, b))).1 *ᵥ
      (WithLp.toLp 2 (Fin.addCases (fun i₁ => v₁.1 i₁) (fun i₂ => (quatToRealEquiv (k0 + 1) v₂.1) i₂)) :
        EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1)))).ofLp =
      (WithLp.toLp 2 (Fin.addCases (fun i₁ => v₁.1 i₁) (fun i₂ => (quatToRealEquiv (k0 + 1) v₂.1) i₂)) :
        EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1)))).ofLp := by
    obtain ⟨z, rfl⟩ : ∃ z, hpProj k0 z = x := Quotient.mk_surjective x
    obtain ⟨p, rfl⟩ : ∃ p, Quotient.mk _ p = b := Quotient.mk_surjective b
    have h1 : (p.frame.1 * p.frame.1ᵀ) *ᵥ v₁.1 = v₁.1 := v₁.2
    have h2 := quatFrame_taut_mem k0 z v₂
    funext i
    change (((blockStiefel p.frame (quatFrame k0 z)).1 * (blockStiefel p.frame (quatFrame k0 z)).1ᵀ) *ᵥ _) i = _
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [blockStiefel, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using congrFun h1 i₁
    · simpa [blockStiefel, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using congrFun h2 i₂
  dsimp only [mspinWhitneyScale]; split_ifs
  · exact Matrix.mulVec_zero _
  · rw [WithLp.ofLp_smul, Matrix.mulVec_smul]; exact congrArg (_ • ·) hmem

/-- Pointed Whitney-smash map `(ℍℙ^{k0+1})_+ ∧ MSpin(k, N, m) → MSpin(k + 4, N + 4*(k0 + 1), m)`. -/
def mspinWhitneySmashAux (k N m k0 : ℕ) :
    C(HalfSmash (QuatProjManifold (k0 + 1)) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)),
      Mθ (spinStructure (k + 4) (N + 4 * (k0 + 1)) m)) := by
  let θk := spinStructure k N m
  let θSum := spinStructure (k + 4) (N + 4 * (k0 + 1)) m
  let baseMap := mspinWhitneyBase k N m k0
  have hbase_cont : Continuous baseMap := by
    let P := PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N
    let rawBase : QuatSphere k0 × P → θSum.B := fun zp =>
      Quotient.mk _ (PrincipalTotal.mk (blockStiefel zp.2.frame (quatFrame k0 zp.1)) (spinorTensorPlus k m zp.2.fiber))
    have hframe : Continuous (fun zp : QuatSphere k0 × P => blockStiefel zp.2.frame (quatFrame k0 zp.1)) :=
      Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => by
        refine Fin.addCases (fun i₁ => Fin.addCases (fun a₁ => ?_) (fun _ => ?_) a)
          (fun i₂ => Fin.addCases (fun _ => ?_) (fun a₂ => ?_) a) i
        · exact ((continuous_apply a₁).comp ((continuous_apply i₁).comp
            ((continuous_subtype_val : Continuous fun F : Stiefel k N => F.1).comp
              (continuous_fst.comp (principalTotalHomeoProd.continuous.comp continuous_snd))))).congr
            fun _ => by simp; rfl
        · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
        · exact (continuous_const (y := (0 : ℝ))).congr fun _ => by simp
        · exact ((EuclideanSpace.proj i₂).continuous.comp ((quatToRealEquiv (k0 + 1)).continuous.comp
            (continuous_quatRightMul (continuous_subtype_val.comp continuous_fst)
              (continuous_const (y := quatBasis a₂))))).congr
            fun _ => by simp [quatFrame]) _
    have hrawBase : Continuous rawBase := continuous_quotient_mk'.comp <|
      principalTotalHomeoProd.isInducing.continuous_iff.mpr <| hframe.prodMk
      ((spinorTensorPlus k m).continuous.comp (continuous_snd.comp (principalTotalHomeoProd.continuous.comp continuous_snd)))
    have : CompactSpace P := principalTotalHomeoProd.symm.compactSpace
    have : T2Space P := principalTotalHomeoProd.isEmbedding.t2Space
    have : LocallyCompactSpace P := inferInstance
    let leftBase : QuatProjManifold k0 × P → θSum.B := fun qp => baseMap (qp.1, Quotient.mk _ qp.2)
    have hleftBase : Continuous leftBase := isQuotientMap_quotient_mk'.continuous_lift_prod_left hrawBase
    have : LocallyCompactSpace (QuatProjManifold k0) := inferInstance
    exact isQuotientMap_quotient_mk'.continuous_lift_prod_right hleftBase
  have hscale_cont : Continuous (mspinWhitneyScale (N := N) (M := 4 * (k0 + 1))) := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    by_cases hv : Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) = 0
    · rw [Metric.continuousAt_iff]; intro ε hε; refine ⟨ε, hε, fun w hw => ?_⟩
      have hv0 : v = (0, 0) := by
        have hsq : ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 = 0 := by have := congrArg (· ^ 2) hv; rwa [Real.sq_sqrt (by positivity), zero_pow (by norm_num)] at this
        exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.1]))
          (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖, norm_nonneg v.2]))
      have h0 : mspinWhitneyScale v = 0 := by simp [mspinWhitneyScale, hv]
      rw [hv0, Prod.dist_eq] at hw; rw [h0, dist_zero_right, norm_mspinWhitneyScale]; simpa [dist_zero_right] using hw
    · have hcont_nz : ContinuousAt (fun w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (4 * (k0 + 1))) =>
          (max ‖w.1‖ ‖w.2‖ / Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) •
            (WithLp.toLp 2 (Fin.addCases (fun i₁ => w.1 i₁) (fun i₂ => w.2 i₂)) : EuclideanSpace ℝ (Fin (N + 4 * (k0 + 1))))) v :=
        (((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)).continuousAt.div
          (Real.continuous_sqrt.comp (((continuous_norm.comp continuous_fst).pow 2).add ((continuous_norm.comp continuous_snd).pow 2))).continuousAt
          hv).smul ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp (continuous_pi fun i =>
            Fin.addCases (fun i₁ => ((EuclideanSpace.proj i₁).continuous.comp continuous_fst).congr fun _ => by simp)
              (fun i₂ => ((EuclideanSpace.proj i₂).continuous.comp continuous_snd).congr fun _ => by simp) i)).continuousAt
      refine hcont_nz.congr ?_
      filter_upwards [(isOpen_ne.preimage (Real.continuous_sqrt.comp (((continuous_norm.comp continuous_fst).pow 2).add
        ((continuous_norm.comp continuous_snd).pow 2)))).mem_nhds hv] with w hw
      have hw' : Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≠ 0 := hw
      change _ = if Real.sqrt (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) = 0 then 0 else _
      rw [if_neg hw']
  let diskProdMap : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) ×
      DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle → Mθ θSum := fun q =>
    thomMk ⟨Bundle.TotalSpace.mk (baseMap (q.1.1.1, q.2.1.1))
      ⟨mspinWhitneyScale (q.2.1.2.1, quatToRealEquiv (k0 + 1) q.1.1.2.1),
        mspinWhitneyScale_mem q.1.1.1 q.2.1.1 q.2.1.2 q.1.1.2⟩,
      by change ‖mspinWhitneyScale _‖ ≤ 1; rw [norm_mspinWhitneyScale, (quatToRealEquiv (k0 + 1)).norm_map]; exact max_le q.2.2 q.1.2⟩
  have hdisk_cont : Continuous diskProdMap := by
    refine continuous_thomMk.comp <| Continuous.subtype_mk ?_ _
    rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin (k + 4)))
      (TautFiber (k + 4) (N + 4 * (k0 + 1))) θSum.map).continuous_iff]
    have hbase_q : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) ×
        DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle => baseMap (q.1.1.1, q.2.1.1)) :=
      hbase_cont.comp ((continuous_fst.comp ((isInducing_hpTautEmbed k0).continuous.comp
        (continuous_subtype_val.comp continuous_fst))).prodMk
        ((Pullback.continuous_proj _ _ θk.map).comp (continuous_subtype_val.comp continuous_snd)))
    refine hbase_q.prodMk ?_
    rw [(isInducing_tautEmbed (k + 4) (N + 4 * (k0 + 1))).continuous_iff]
    exact (θSum.map.continuous.comp hbase_q).prodMk <| hscale_cont.comp <|
      (continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
        ((Pullback.continuous_lift _ _ θk.map).comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      ((quatToRealEquiv (k0 + 1)).continuous.comp (continuous_snd.comp
        ((isInducing_hpTautEmbed k0).continuous.comp (continuous_subtype_val.comp continuous_fst))))
  have hdisk_bdry : ∀ d₁ d₂, ‖d₁.1.2‖ = 1 ∨ ‖d₂.1.2‖ = 1 → diskProdMap (d₁, d₂) = mthetaBase θSum := fun d₁ d₂ h =>
    (thomMk_eq_basepoint_iff _).mpr <| by
      change ‖mspinWhitneyScale _‖ = 1; rw [norm_mspinWhitneyScale, (quatToRealEquiv (k0 + 1)).norm_map]
      have h1 : ‖d₁.1.2.1‖ ≤ 1 := d₁.2; have h2 : ‖d₂.1.2.1‖ ≤ 1 := d₂.2
      rcases h with h1e | h2e
      · have : ‖d₁.1.2.1‖ = 1 := h1e; exact le_antisymm (max_le h2 h1) (by linarith [le_max_right ‖d₂.1.2.1‖ ‖d₁.1.2.1‖])
      · have : ‖d₂.1.2.1‖ = 1 := h2e; exact le_antisymm (max_le h2 h1) (by linarith [le_max_left ‖d₂.1.2.1‖ ‖d₁.1.2.1‖])
  let D1 := DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) ⊕ PUnit.{1}
  let D2 := DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle ⊕ PUnit.{1}
  let sumMap : D1 × D2 → Mθ θSum := fun
    | (Sum.inl d₁, Sum.inl d₂) => diskProdMap (d₁, d₂)
    | _ => mthetaBase θSum
  have hsum_cont : Continuous sumMap := by
    let e1 : D1 × D2 ≃ₜ (DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × D2) ⊕ (PUnit.{1} × D2) :=
      Homeomorph.sumProdDistrib
    let e2 : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × D2 ≃ₜ
        (DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) ×
          DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle) ⊕
        (DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × PUnit.{1}) :=
      Homeomorph.prodSumDistrib
    have h1 : Continuous (fun p : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × D2 =>
        sumMap (Sum.inl p.1, p.2)) :=
      ((hdisk_cont.sumElim (continuous_const (y := mthetaBase θSum))).comp e2.continuous).congr fun ⟨d₁, o₂⟩ => by
        cases o₂ <;> rfl
    exact ((h1.sumElim (continuous_const (y := mthetaBase θSum))).comp e1.continuous).congr fun ⟨o₁, o₂⟩ => by
      cases o₁ <;> rfl
  have hsum_bdry : ∀ (o₁ : D1) (o₂ : D2), isThomBoundary o₁ ∨ isThomBoundary o₂ → sumMap (o₁, o₂) = mthetaBase θSum := by
    rintro (d₁ | ⟨⟩) (d₂ | ⟨⟩) h
    · exact hdisk_bdry d₁ d₂ h
    · rfl
    · rfl
    · rfl
  let leftLift : ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × D2 → Mθ θSum := fun ⟨x, o₂⟩ =>
    Quotient.liftOn x (fun o₁ => sumMap (o₁, o₂)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · exact (hsum_bdry a o₂ (Or.inl ha)).trans (hsum_bdry b o₂ (Or.inl hb)).symm
  haveI : CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle) := (compactT2_diskBundle_spin k N m).1
  haveI : T2Space (DiskBundle (EuclideanSpace ℝ (Fin k)) θk.tautBundle) := (compactT2_diskBundle_spin k N m).2
  haveI : LocallyCompactSpace D2 := inferInstance
  have hleft_cont : Continuous leftLift := isQuotientMap_quotient_mk'.continuous_lift_prod_left hsum_cont
  let prodFun : ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0) × Mθ θk → Mθ θSum := fun ⟨x, y⟩ =>
    Quotient.liftOn y (fun o₂ => leftLift (x, o₂)) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · induction x using Quotient.inductionOn with | h o₁ => exact (hsum_bdry o₁ a (Or.inr ha)).trans (hsum_bdry o₁ b (Or.inr hb)).symm
  haveI : CompactSpace (ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) :=
    (thomTautQuatLineHomeomorphQuatProj k0).symm.compactSpace
  haveI : T2Space (ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) :=
    (thomTautQuatLineHomeomorphQuatProj k0).isEmbedding.t2Space
  haveI : LocallyCompactSpace (ThomSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0)) := inferInstance
  have hprod_cont : Continuous prodFun := isQuotientMap_quotient_mk'.continuous_lift_prod_right hleft_cont
  let raw : QuatProjManifold (k0 + 1) × Mθ θk → Mθ θSum :=
    fun p => prodFun ((thomTautQuatLineHomeomorphQuatProj k0).symm p.1, p.2)
  exact ⟨halfSmashLift (mthetaBase θSum) raw fun x => by
      change prodFun ((thomTautQuatLineHomeomorphQuatProj k0).symm x, Quotient.mk _ (Sum.inr PUnit.unit)) = _
      induction (thomTautQuatLineHomeomorphQuatProj k0).symm x using Quotient.inductionOn with | h o₁ => exact hsum_bdry o₁ _ (Or.inr trivial),
    continuous_halfSmashLift (hprod_cont.comp
      (((thomTautQuatLineHomeomorphQuatProj k0).symm.continuous.comp continuous_fst).prodMk continuous_snd)) _⟩

lemma mspinWhitneySmashAux_mk (k N m k0 : ℕ)
    (d₁ : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber k0))
    (d₂ : DiskBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) :
    mspinWhitneySmashAux k N m k0
      (halfSmashMk (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁)) (thomMk d₂)) =
      thomMk (F := EuclideanSpace ℝ (Fin (k + 4))) (E := (spinStructure (k + 4) (N + 4 * (k0 + 1)) m).tautBundle)
        ⟨Bundle.TotalSpace.mk (mspinWhitneyBase k N m k0 (d₁.1.1, d₂.1.1))
          ⟨mspinWhitneyScale (d₂.1.2.1, quatToRealEquiv (k0 + 1) d₁.1.2.1),
            mspinWhitneyScale_mem d₁.1.1 d₂.1.1 d₂.1.2 d₁.1.2⟩,
          by change ‖mspinWhitneyScale _‖ ≤ 1; rw [norm_mspinWhitneyScale, (quatToRealEquiv (k0 + 1)).norm_map]; exact max_le d₂.2 d₁.2⟩ := by
  dsimp only [mspinWhitneySmashAux, ContinuousMap.coe_mk]
  rw [halfSmashLift_mk]
  change Quotient.liftOn (thomMk d₂) _ _ = _
  rw [show thomMk d₂ = Quotient.mk _ (Sum.inl d₂) from rfl, Quotient.liftOn_mk]
  change Quotient.liftOn ((thomTautQuatLineHomeomorphQuatProj k0).symm (thomTautQuatLineHomeomorphQuatProj k0 (thomMk d₁))) _ _ = _
  rw [Homeomorph.symm_apply_apply, show thomMk d₁ = Quotient.mk _ (Sum.inl d₁) from rfl, Quotient.liftOn_mk]

/-- **Pointed Whitney-smash map `(ℍℙ^n)_+ ∧ MSpin(k, N, m) → MSpin(k + 4, N + 4 * n, m)`** (`1 ≤ n`). -/
def mspinWhitneySmash (k N m n : ℕ) (hn : 1 ≤ n) :
    C(HalfSmash (QuatProjManifold n) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m)),
      Mθ (spinStructure (k + 4) (N + 4 * n) m)) :=
  (Nat.sub_add_cancel hn).symm ▸ mspinWhitneySmashAux k N m (n - 1)

lemma mspinWhitneySmash_base (k N m n : ℕ) (hn : 1 ≤ n) :
    mspinWhitneySmash k N m n hn
      (halfSmashBasepoint (QuatProjManifold n) (Mθ (spinStructure k N m)) (mthetaBase (spinStructure k N m))) =
      mthetaBase (spinStructure (k + 4) (N + 4 * n) m) := by
  obtain ⟨k0, rfl⟩ : ∃ k0, k0 + 1 = n := ⟨n - 1, Nat.sub_add_cancel hn⟩; rfl

/-! ### Part 3: Chiral Spinor Path and Non-Vacuous Sanity Witness -/

/-- Normalized linear path `t ↦ (1 - t) e_∅ + t wittenSpinor4` in the unit sphere of `SpinorSpace 4`. -/
def wittenSpinor4Path (t : unitInterval) : SpinorSpace 4 :=
  ‖((1 - (t : ℝ)) • vacSpinor 4 + (t : ℝ) • wittenSpinor4)‖⁻¹ • ((1 - (t : ℝ)) • vacSpinor 4 + (t : ℝ) • wittenSpinor4)

lemma wittenSpinor4Path_raw_ne_zero (t : unitInterval) : (1 - (t : ℝ)) • vacSpinor 4 + (t : ℝ) • wittenSpinor4 ≠ 0 := fun h => by
  have h0 := congrArg (fun u : SpinorSpace 4 => u ∅) h
  have hv : vacSpinor 4 ∅ = 1 := by simp [vacSpinor]
  have hw := wittenSpinor4_empty_pos; have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, PiLp.zero_apply] at h0
  by_cases ht : (t : ℝ) = 0; · rw [ht] at h0; norm_num at h0
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith

lemma norm_wittenSpinor4Path (t : unitInterval) : ‖wittenSpinor4Path t‖ = 1 := by
  rw [wittenSpinor4Path, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (wittenSpinor4Path_raw_ne_zero t))]

lemma continuous_wittenSpinor4Path : Continuous wittenSpinor4Path :=
  ((continuous_const.sub continuous_subtype_val).smul continuous_const |>.add (continuous_subtype_val.smul continuous_const)).norm.inv₀
    (fun t => norm_ne_zero_iff.mpr (wittenSpinor4Path_raw_ne_zero t)) |>.smul
    ((continuous_const.sub continuous_subtype_val).smul continuous_const |>.add (continuous_subtype_val.smul continuous_const))

lemma wittenSpinor4Path_zero : wittenSpinor4Path 0 = vacSpinor 4 := by
  have hv : ‖vacSpinor 4‖ = 1 := by
    have hsq : ‖vacSpinor 4‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (∅ : Finset (Fin 4)) (fun _ _ hS => by simp [vacSpinor, hS])
        (fun h => absurd (Finset.mem_univ _) h)]; simp [vacSpinor]
    nlinarith [norm_nonneg (vacSpinor 4)]
  simp [wittenSpinor4Path, hv]

lemma wittenSpinor4Path_one : wittenSpinor4Path 1 = wittenSpinor4 := by simp [wittenSpinor4Path, norm_wittenSpinor4]

/-- Non-vacuous witness: `mspinWhitneySmashAux` maps a zero-section pair `(x₀, y₀)` to a
non-basepoint point `≠ mthetaBase` in `MSpin(4, 18, 8)`. -/
theorem mspinWhitneySmashAux_ne_base_witness :
    ∃ z : HalfSmash (QuatProjManifold 2) (Mθ (spinStructure 0 10 8)) (mthetaBase (spinStructure 0 10 8)),
      mspinWhitneySmashAux 0 10 8 1 z ≠ mthetaBase (spinStructure 4 18 8) := by
  let d1 : DiskBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber 1) :=
    ⟨Bundle.TotalSpace.mk (hpBasepoint 1) 0, by simp⟩
  let f0 : Stiefel 0 10 := ⟨Matrix.of fun _ a => Fin.elim0 a, by ext a; exact Fin.elim0 a⟩
  let s0 : RealSpinorSphere 0 9 := ⟨(EuclideanSpace.equiv (Fin 9 × Finset (Fin 0)) ℝ).symm fun p =>
    if p.1 = 0 then 1 else 0, by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖((EuclideanSpace.equiv (Fin 9 × Finset (Fin 0)) ℝ).symm fun p =>
        if p.1 = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 9)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 9 × Finset (Fin 0)) ℝ).symm fun p =>
      if p.1 = 0 then (1 : ℝ) else 0)]⟩
  let b0 : (spinStructure 0 10 8).B := Quotient.mk _ (PrincipalTotal.mk f0 s0)
  let d2 : DiskBundle (EuclideanSpace ℝ (Fin 0)) (spinStructure 0 10 8).tautBundle :=
    ⟨Bundle.TotalSpace.mk b0 0, by simp⟩
  refine ⟨halfSmashMk (thomTautQuatLineHomeomorphQuatProj 1 (thomMk d1)) (thomMk d2), ?_⟩
  intro h
  rw [mspinWhitneySmashAux_mk] at h
  have h2 := (thomMk_eq_basepoint_iff (F := EuclideanSpace ℝ (Fin 4)) (E := (spinStructure 4 18 8).tautBundle) _).mp h
  change ‖mspinWhitneyScale ((0 : EuclideanSpace ℝ (Fin 10)), quatToRealEquiv 2 (0 : QuatSpace 2))‖ = 1 at h2
  rw [norm_mspinWhitneyScale] at h2; simp at h2

end SymmetryPhysics.Topology.GeometricBordism.WittenSU2
