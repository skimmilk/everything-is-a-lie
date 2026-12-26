/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinEmbeddingAndLocalSections
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralThomSpaceAndFiniteness
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.GrassmannianManifold

/-!
# Topological Manifold Structure and Finite-Type Integral Homology of `BSpin` and `MSpin`

Constructs a topological manifold `ChartedSpace` on `(spinStructure k N m).B` from
`exists_local_section_spinPrincipal`, `exists_local_section_spinToSO`, and the Grassmannian and
sphere atlases, and deduces finite generation of the integral singular homology of:

1. `BSpin(k, N, m) = (spinStructure k N m).B` (`bSpin_intHomology_finite`),
2. the tautological unit sphere bundle `S(γ_k → BSpin(k, N, m))` (`bSpinSphereBundle_intHomology_finite`),
3. the Thom space `Mθ (spinStructure k N m)` (`mspin_intHomology_finite`).
-/

noncomputable section

open Matrix FiberBundle Topology Metric Set Function
open scoped BigOperators RealInnerProductSpace Classical Manifold
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology

namespace SymmetryPhysics.Topology.GeometricBordism.BSpinManifoldAndThom

/-! ### 1. Spinor Sphere Homeomorphism and Topological Manifold `ChartedSpace` on `BSpin` -/

private def spinFiberDim (k m : ℕ) : ℕ := (m + 1) * 2 ^ k - 1

private lemma spinFiberDim_add_one (k m : ℕ) : spinFiberDim k m + 1 = (m + 1) * 2 ^ k := by
  have hpos : 1 ≤ (m + 1) * 2 ^ k := Nat.mul_pos (Nat.succ_pos m) (Nat.two_pow_pos k)
  unfold spinFiberDim; omega

private def spinIdxEquiv (k m : ℕ) : Fin (m + 1) × Finset (Fin k) ≃ Fin (spinFiberDim k m + 1) :=
  (Fintype.equivFin (Fin (m + 1) × Finset (Fin k))).trans
    (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_fin, spinFiberDim_add_one]))

private def spinSpaceLinEquiv (k m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin k)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (spinFiberDim k m + 1)) where
  toFun u := (EuclideanSpace.equiv _ ℝ).symm fun i => u ((spinIdxEquiv k m).symm i)
  invFun v := (EuclideanSpace.equiv _ ℝ).symm fun p => v (spinIdxEquiv k m p)
  map_add' _ _ := PiLp.ext fun _ => rfl
  map_smul' _ _ := PiLp.ext fun _ => rfl
  left_inv _ := PiLp.ext fun _ => by simp
  right_inv _ := PiLp.ext fun _ => by simp
  norm_map' u := by
    change ‖(EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinIdxEquiv k m).symm i))‖ = ‖u‖
    have hsq : ‖(EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinIdxEquiv k m).symm i))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (spinIdxEquiv k m)]
      exact Finset.sum_congr rfl fun _ _ => by simp
    nlinarith [norm_nonneg ((EuclideanSpace.equiv _ ℝ).symm (fun i => u ((spinIdxEquiv k m).symm i))), norm_nonneg u]

private def spinSphereHomeo (k m : ℕ) : RealSpinorSphere k (m + 1) ≃ₜ SmoothSphere (spinFiberDim k m) where
  toFun s := ⟨spinSpaceLinEquiv k m s.1, by
    rw [mem_sphere_zero_iff_norm, (spinSpaceLinEquiv k m).norm_map]; exact mem_sphere_zero_iff_norm.mp s.2⟩
  invFun y := ⟨(spinSpaceLinEquiv k m).symm y.1, by
    rw [mem_sphere_zero_iff_norm, (spinSpaceLinEquiv k m).symm.norm_map]; exact mem_sphere_zero_iff_norm.mp y.2⟩
  left_inv s := Subtype.ext ((spinSpaceLinEquiv k m).symm_apply_apply s.1)
  right_inv y := Subtype.ext ((spinSpaceLinEquiv k m).apply_symm_apply y.1)
  continuous_toFun := ((spinSpaceLinEquiv k m).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((spinSpaceLinEquiv k m).symm.continuous.comp continuous_subtype_val).subtype_mk _

private def eucProdHomeoSpin (d r : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin r) ≃ₜ EuclideanSpace ℝ (Fin (d + r)) where
  toFun p := (EuclideanSpace.equiv (Fin (d + r)) ℝ).symm (fun k => Sum.elim p.1.ofLp p.2.ofLp (finSumFinEquiv.symm k))
  invFun v := ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => v.ofLp (finSumFinEquiv (Sum.inl i))),
               (EuclideanSpace.equiv (Fin r) ℝ).symm (fun j => v.ofLp (finSumFinEquiv (Sum.inr j))))
  left_inv p := Prod.ext (PiLp.ext fun i => by simp) (PiLp.ext fun j => by simp)
  right_inv v := PiLp.ext fun k => by
    have h := (finSumFinEquiv.apply_symm_apply k).symm
    cases h2 : finSumFinEquiv.symm k <;> simp [h2] at h ⊢ <;> rw [h]
  continuous_toFun := (EuclideanSpace.equiv (Fin (d + r)) ℝ).symm.continuous.comp <|
    continuous_pi fun k => by
      cases h : finSumFinEquiv.symm k with
      | inl i => exact (EuclideanSpace.proj i).continuous.comp continuous_fst
      | inr j => exact (EuclideanSpace.proj j).continuous.comp continuous_snd
  continuous_invFun := ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i => (EuclideanSpace.proj _).continuous)).prodMk
    ((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.comp (continuous_pi fun j => (EuclideanSpace.proj _).continuous))

private lemma so_inv_val {N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) : A⁻¹.1 = A.1ᵀ := by
  have h1 : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  calc A⁻¹.1 = (A.1ᵀ * A.1) * A⁻¹.1 := by rw [(Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1, Matrix.one_mul]
    _ = A.1ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

private def bSpinChartInv (k N m : ℕ)
    (p₀ : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N)
    (q : Grassmannian k N × RealSpinorSphere k (m + 1)) : (spinStructure k N m).B :=
  Quotient.mk _ (⟨stiefelLeftMul (katoRot (stiefelToGr p₀.frame) q.1) p₀.frame, q.2⟩ :
    PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N)

private lemma bSpinChartInv_injOn (k N m : ℕ)
    (p₀ : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N) :
    Set.InjOn (bSpinChartInv k N m p₀)
      {q | ‖matToCLM (stiefelToGr p₀.frame).1 - matToCLM q.1.1‖ ≤ katoDelta N / 2 ∧
        1 / 2 ≤ ⟪q.2.1, p₀.fiber.1⟫} := by
  intro q₁ hq₁ q₂ hq₂ hEq
  have hδ : 0 < katoDelta N := katoDelta_pos N
  have hlt₁ : ‖matToCLM (stiefelToGr p₀.frame).1 - matToCLM q₁.1.1‖ < katoDelta N :=
    lt_of_le_of_lt hq₁.1 (half_lt_self hδ)
  have hlt₂ : ‖matToCLM (stiefelToGr p₀.frame).1 - matToCLM q₂.1.1‖ < katoDelta N :=
    lt_of_le_of_lt hq₂.1 (half_lt_self hδ)
  have hgr : q₁.1 = q₂.1 := by
    have hm := congrArg (spinStructure k N m).map hEq
    change stiefelToGr (stiefelLeftMul (katoRot (stiefelToGr p₀.frame) q₁.1) p₀.frame) =
      stiefelToGr (stiefelLeftMul (katoRot (stiefelToGr p₀.frame) q₂.1) p₀.frame) at hm
    rwa [stiefelToGr_leftMul, stiefelToGr_leftMul, katoRot_smul hlt₁, katoRot_smul hlt₂] at hm
  obtain ⟨g, hg⟩ := Quotient.exact hEq; dsimp only at hg
  let F₁ := stiefelLeftMul (katoRot (stiefelToGr p₀.frame) q₁.1) p₀.frame
  have hgF : ((soToOrthogonal k).comp (spinToSO k)) g • F₁ = F₁ := by
    have h1 := congrArg PrincipalTotal.frame hg; dsimp only at h1; rwa [← hgr] at h1
  have hρ1 : ((soToOrthogonal k).comp (spinToSO k)) g = 1 := by
    have hmat : F₁.1 * (((soToOrthogonal k).comp (spinToSO k)) g).1ᵀ = F₁.1 := congrArg Subtype.val hgF
    have hT : (((soToOrthogonal k).comp (spinToSO k)) g).1ᵀ = 1 := by
      calc _ = (F₁.1ᵀ * F₁.1) * (((soToOrthogonal k).comp (spinToSO k)) g).1ᵀ := by rw [F₁.2, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc, hmat, F₁.2]
    exact Subtype.ext (by simpa using congrArg Matrix.transpose hT)
  rcases (spinToSO_eq_one_iff g).mp (Subtype.ext (congrArg (fun M : Matrix.orthogonalGroup (Fin k) ℝ => M.1) hρ1)) with rfl | rfl
  · exact Prod.ext hgr (by simpa [one_smul] using (congrArg PrincipalTotal.fiber hg).symm)
  · exfalso
    have hfib : (-1 : SpinGroup k) • q₂.2 = q₁.2 := congrArg PrincipalTotal.fiber hg
    have hneg : ((-1 : SpinGroup k) • q₂.2).1 = -q₂.2.1 := PiLp.ext fun ⟨j, S⟩ => by
      change cliffordRep false k (-1) _ S = -(q₂.2.1 (j, S)); simp
    have hle1 : (1 / 2 : ℝ) ≤ ⟪q₁.2.1, p₀.fiber.1⟫ := hq₁.2
    rw [← hfib, hneg, inner_neg_left] at hle1; linarith [hq₂.2]

private lemma continuousOn_katoRot_left {k N : ℕ} (P₀ : Grassmannian k N) :
    ContinuousOn (fun P : Grassmannian k N => katoRot P₀ P)
      {P | ‖matToCLM P₀.1 - matToCLM P.1‖ < katoDelta N} :=
  ContinuousOn.comp (g := fun pq : Grassmannian k N × Grassmannian k N => katoRot pq.1 pq.2)
    (f := fun P : Grassmannian k N => (P₀, P))
    (continuousOn_katoRot k N) (continuous_const.prodMk continuous_id).continuousOn fun _ h => h

private lemma exists_open_in_bSpinChartInv (k N m : ℕ)
    (p₀ : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N) :
    ∃ src : Set (spinStructure k N m).B, IsOpen src ∧ (Quotient.mk _ p₀ : (spinStructure k N m).B) ∈ src ∧
      src ⊆ bSpinChartInv k N m p₀ ''
        {q | ‖matToCLM (stiefelToGr p₀.frame).1 - matToCLM q.1.1‖ < katoDelta N / 2 ∧
          1 / 2 < ⟪q.2.1, p₀.fiber.1⟫} := by
  let ρ := (soToOrthogonal k).comp (spinToSO k); let E := RealSpinorSphere k (m + 1)
  let P₀ : Grassmannian k N := stiefelToGr p₀.frame
  let δ := katoDelta N; have hδ : 0 < δ := katoDelta_pos N
  have hρ_cont : Continuous ρ := (continuous_soToOrthogonal k).comp (continuous_spinToSO k)
  obtain ⟨U_SO, σ_SO, hU_SO_open, h1_U_SO, hσ_SO_cont, hσ_SO_1, hσ_SO_sec⟩ := exists_local_section_spinToSO k (1 : SpinGroup k)
  rw [map_one] at h1_U_SO hσ_SO_1
  have hframe_cont : Continuous (fun p : PrincipalTotal (SpinGroup k) ρ E N => p.frame) :=
    continuous_fst.comp principalTotalHomeoProd.continuous
  have hgr_cont : Continuous (fun p : PrincipalTotal (SpinGroup k) ρ E N => stiefelToGr p.frame) :=
    (continuous_stiefelToGr k N).comp hframe_cont
  let W₀ : Set (PrincipalTotal (SpinGroup k) ρ E N) := {p | ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.frame).1‖ < δ / 2}
  have hW₀_open : IsOpen W₀ := isOpen_lt
    (f := fun p : PrincipalTotal (SpinGroup k) ρ E N => ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.frame).1‖)
    (g := fun _ => δ / 2)
    ((continuous_const.sub ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp hgr_cont))).norm) continuous_const
  let Rmat : PrincipalTotal (SpinGroup k) ρ E N → Matrix (Fin k) (Fin k) ℝ :=
    fun p => p₀.frame.1ᵀ * ((katoRot P₀ (stiefelToGr p.frame)).1ᵀ * p.frame.1)
  have hRmat_cont : ContinuousOn Rmat W₀ := continuousOn_iff_continuous_domRestrict.mpr <|
    continuous_const.matrix_mul (((continuous_subtype_val.comp ((continuousOn_katoRot_left P₀).comp_continuous
      (hgr_cont.comp continuous_subtype_val) fun p => lt_of_lt_of_le (show ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.1.frame).1‖ < δ / 2 from p.2)
        (half_le_self hδ.le))).matrix_transpose).matrix_mul (continuous_subtype_val.comp (hframe_cont.comp continuous_subtype_val)))
  let W₁ : Set (PrincipalTotal (SpinGroup k) ρ E N) := W₀ ∩ {p | 0 < (Rmat p).det}
  have hRmat_p₀ : Rmat p₀ = 1 := by
    change p₀.frame.1ᵀ * ((katoRot P₀ P₀).1ᵀ * p₀.frame.1) = 1
    rw [katoRot_self, OneMemClass.coe_one, Matrix.transpose_one, Matrix.one_mul, p₀.frame.2]
  have hp₀_W₁ : p₀ ∈ W₁ :=
    ⟨by change ‖matToCLM P₀.1 - matToCLM P₀.1‖ < δ / 2; simp [half_pos hδ],
     by change 0 < (Rmat p₀).det; rw [hRmat_p₀, Matrix.det_one]; exact zero_lt_one⟩
  have hRmat_SO : ∀ p ∈ W₁, Rmat p ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ := fun p hp => by
    let A := katoRot P₀ (stiefelToGr p.frame); let G := stiefelLeftMul A⁻¹ p.frame
    have hG_eq : G.1 = A.1ᵀ * p.frame.1 := by change A⁻¹.1 * p.frame.1 = _; rw [so_inv_val]
    have hG_gr : G.1 * G.1ᵀ = p₀.frame.1 * p₀.frame.1ᵀ := congrArg Subtype.val
      (show stiefelToGr G = P₀ by rw [stiefelToGr_leftMul, ← katoRot_smul (lt_of_lt_of_le hp.1 (half_le_self hδ.le)), inv_smul_smul])
    have horth : Rmat p ∈ Matrix.orthogonalGroup (Fin k) ℝ := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
      change (p₀.frame.1ᵀ * (A.1ᵀ * p.frame.1))ᵀ * (p₀.frame.1ᵀ * (A.1ᵀ * p.frame.1)) = 1; rw [← hG_eq]
      calc (p₀.frame.1ᵀ * G.1)ᵀ * (p₀.frame.1ᵀ * G.1) = G.1ᵀ * (p₀.frame.1 * p₀.frame.1ᵀ) * G.1 := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (G.1ᵀ * G.1) * (G.1ᵀ * G.1) := by rw [← hG_gr]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [G.2, Matrix.one_mul]
    have hsq : ((Rmat p).det) ^ 2 = 1 := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp horth)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; linarith [sq (Rmat p).det]
    exact ⟨horth, (sq_eq_one_iff.mp hsq).resolve_right fun h => by linarith [show 0 < (Rmat p).det from hp.2]⟩
  let Rso : PrincipalTotal (SpinGroup k) ρ E N → Matrix.specialOrthogonalGroup (Fin k) ℝ :=
    fun p => if hp : p ∈ W₁ then ⟨Rmat p, hRmat_SO p hp⟩ else 1
  have hRso_p₀ : Rso p₀ = 1 := Subtype.ext (by dsimp only [Rso]; rw [dif_pos hp₀_W₁]; exact hRmat_p₀)
  have hRso_cont : ContinuousOn Rso W₁ := continuousOn_iff_continuous_domRestrict.mpr <|
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (hRmat_cont.mono inter_subset_left)) fun p => hRmat_SO p.1 p.2).congr fun p => by
      change (⟨Rmat p.1, hRmat_SO p.1 p.2⟩ : Matrix.specialOrthogonalGroup (Fin k) ℝ) = Rso p.1; dsimp only [Rso]; rw [dif_pos p.2]
  let gFun : PrincipalTotal (SpinGroup k) ρ E N → SpinGroup k := fun p => σ_SO (Rso p)
  let Vp : Set (PrincipalTotal (SpinGroup k) ρ E N) := (W₁ ∩ Rso ⁻¹' U_SO) ∩ {p | 1 / 2 < ⟪(gFun p • p.fiber).1, p₀.fiber.1⟫}
  have hVp_open : IsOpen Vp :=
    ((continuous_subtype_val.comp_continuousOn (continuous_smul.comp_continuousOn
      ((hσ_SO_cont.comp (hRso_cont.mono inter_subset_left) fun _ hp => hp.2).prodMk
        (continuous_snd.comp principalTotalHomeoProd.continuous).continuousOn))).inner continuousOn_const).isOpen_inter_preimage
      (hRso_cont.isOpen_inter_preimage ((continuous_id.matrix_det.comp_continuousOn hRmat_cont).isOpen_inter_preimage hW₀_open isOpen_Ioi) hU_SO_open) isOpen_Ioi
  have hp₀_Vp : p₀ ∈ Vp := ⟨⟨hp₀_W₁, by change Rso p₀ ∈ U_SO; rw [hRso_p₀]; exact h1_U_SO⟩, by
    change 1 / 2 < ⟪(gFun p₀ • p₀.fiber).1, p₀.fiber.1⟫
    rw [show gFun p₀ = 1 by dsimp only [gFun]; rw [hRso_p₀, hσ_SO_1], one_smul, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p₀.fiber.2]; norm_num⟩
  have : ContinuousSMul (SpinGroup k) (PrincipalTotal (SpinGroup k) ρ E N) := continuousSMul_principalTotal hρ_cont
  refine ⟨Quotient.mk _ '' Vp, isOpenQuotientMap_orbitRel_mk.isOpenMap Vp hVp_open, ⟨p₀, hp₀_Vp, rfl⟩, ?_⟩
  rintro _ ⟨p, hpV, rfl⟩
  have hlt : ‖matToCLM P₀.1 - matToCLM (stiefelToGr p.frame).1‖ < δ := lt_of_lt_of_le hpV.1.1.1 (half_le_self hδ.le)
  refine ⟨(stiefelToGr p.frame, gFun p • p.fiber), ⟨hpV.1.1.1, hpV.2⟩,
    Quotient.sound ⟨gFun p, principalTotalEquivProd.injective (Prod.ext ?_ rfl)⟩⟩
  let A := katoRot P₀ (stiefelToGr p.frame); let G := stiefelLeftMul A⁻¹ p.frame
  have hG_eq : G.1 = A.1ᵀ * p.frame.1 := by change A⁻¹.1 * p.frame.1 = _; rw [so_inv_val]
  have hG_gr : G.1 * G.1ᵀ = p₀.frame.1 * p₀.frame.1ᵀ := congrArg Subtype.val
    (show stiefelToGr G = P₀ by rw [stiefelToGr_leftMul, ← katoRot_smul hlt, inv_smul_smul])
  have hRval : (ρ (gFun p)).1 = p₀.frame.1ᵀ * G.1 := by
    change (spinToSO k (gFun p)).1 = _; rw [hσ_SO_sec (Rso p) hpV.1.2]; dsimp only [Rso]; rw [dif_pos hpV.1.1]; exact congrArg (p₀.frame.1ᵀ * ·) hG_eq.symm
  apply Subtype.ext; change p.frame.1 * (ρ (gFun p)).1ᵀ = A.1 * p₀.frame.1
  rw [hRval, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc p.frame.1 * (G.1ᵀ * p₀.frame.1) = (A.1 * A.1ᵀ) * p.frame.1 * (G.1ᵀ * p₀.frame.1) := by
        rw [(Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp A.2.1, Matrix.one_mul]
    _ = A.1 * (G.1 * G.1ᵀ) * p₀.frame.1 := by rw [hG_eq]; simp only [Matrix.mul_assoc]
    _ = A.1 * p₀.frame.1 * (p₀.frame.1ᵀ * p₀.frame.1) := by rw [hG_gr]; simp only [Matrix.mul_assoc]
    _ = A.1 * p₀.frame.1 := by rw [p₀.frame.2, Matrix.mul_one]

private def openPartialHomeomorph_of_closedEmbedding {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {K W : Set β} {src : Set α} (f : β → α) (y₀ : β)
    (hWK : W ⊆ K) (hW_open : IsOpen W) (hsrc_open : IsOpen src)
    (hsrc_sub : src ⊆ f '' W) (hfK : ContinuousOn f K)
    (hEmb : Topology.IsClosedEmbedding (fun q : ↥K => f q.1)) :
    OpenPartialHomeomorph α β := by
  let ψ : ↥K → α := fun q => f q.1
  let eK : ↥K ≃ₜ Set.range ψ := hEmb.isEmbedding.toHomeomorph
  have hsrc_rng : src ⊆ Set.range ψ := fun b hb => by
    obtain ⟨q, hqW, rfl⟩ := hsrc_sub hb; exact ⟨⟨q, hWK hqW⟩, rfl⟩
  let toFun : α → β := fun b => if hb : b ∈ Set.range ψ then (eK.symm ⟨b, hb⟩).1 else y₀
  have hto_eq : ∀ q : ↥K, toFun (ψ q) = q.1 := fun q => by
    dsimp only [toFun]; rw [dif_pos ⟨q, rfl⟩]; exact congrArg Subtype.val (eK.symm_apply_apply q)
  have hto_cont : ContinuousOn toFun src :=
    continuousOn_iff_continuous_domRestrict.mpr <|
      (continuous_subtype_val.comp (eK.symm.continuous.comp (continuous_subtype_val.subtype_mk fun b => hsrc_rng b.2))).congr
        fun b => by change (eK.symm ⟨b.1, hsrc_rng b.2⟩).1 = toFun b.1; dsimp only [toFun]; rw [dif_pos (hsrc_rng b.2)]
  exact
    { toFun := toFun, invFun := f, source := src, target := W ∩ f ⁻¹' src
      map_source' := fun b hb => by
        obtain ⟨q, hqW, rfl⟩ := hsrc_sub hb; rw [hto_eq ⟨q, hWK hqW⟩]; exact ⟨hqW, hb⟩
      map_target' := fun _ hq => hq.2
      left_inv' := fun b hb => by
        obtain ⟨q, hqW, rfl⟩ := hsrc_sub hb; rw [hto_eq ⟨q, hWK hqW⟩]
      right_inv' := fun q hq => hto_eq ⟨q, hWK hq.1⟩
      open_source := hsrc_open
      open_target := (hfK.mono hWK).isOpen_inter_preimage hW_open hsrc_open
      continuousOn_toFun := hto_cont
      continuousOn_invFun := hfK.mono (inter_subset_left.trans hWK) }

private lemma exists_bSpinLocalChart (k N m : ℕ)
    (p₀ : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N) :
    ∃ e : OpenPartialHomeomorph (spinStructure k N m).B (Grassmannian k N × RealSpinorSphere k (m + 1)),
      (Quotient.mk _ p₀ : (spinStructure k N m).B) ∈ e.source := by
  let P₀ : Grassmannian k N := stiefelToGr p₀.frame
  have hδ : 0 < katoDelta N := katoDelta_pos N
  let Ks : Set (Grassmannian k N × RealSpinorSphere k (m + 1)) :=
    {q | ‖matToCLM P₀.1 - matToCLM q.1.1‖ ≤ katoDelta N / 2 ∧ 1 / 2 ≤ ⟪q.2.1, p₀.fiber.1⟫}
  let W : Set (Grassmannian k N × RealSpinorSphere k (m + 1)) :=
    {q | ‖matToCLM P₀.1 - matToCLM q.1.1‖ < katoDelta N / 2 ∧ 1 / 2 < ⟪q.2.1, p₀.fiber.1⟫}
  have hW_sub : W ⊆ Ks := fun _ hq => ⟨le_of_lt hq.1, le_of_lt hq.2⟩
  have hW_open : IsOpen W :=
    (isOpen_lt (f := fun q : Grassmannian k N × RealSpinorSphere k (m + 1) => ‖matToCLM P₀.1 - matToCLM q.1.1‖)
      (g := fun _ => katoDelta N / 2)
      ((continuous_const.sub ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp continuous_fst))).norm)
      continuous_const).inter
    (isOpen_lt (f := fun _ : Grassmannian k N × RealSpinorSphere k (m + 1) => (1 / 2 : ℝ))
      (g := fun q => ⟪q.2.1, p₀.fiber.1⟫)
      continuous_const ((continuous_subtype_val.comp continuous_snd).inner continuous_const))
  have hKs_cl : IsClosed Ks :=
    (isClosed_le (f := fun q : Grassmannian k N × RealSpinorSphere k (m + 1) => ‖matToCLM P₀.1 - matToCLM q.1.1‖)
      (g := fun _ => katoDelta N / 2)
      ((continuous_const.sub ((continuous_matToCLM N).comp (continuous_grassmannian_val.comp continuous_fst))).norm)
      continuous_const).inter
    (isClosed_le (f := fun _ : Grassmannian k N × RealSpinorSphere k (m + 1) => (1 / 2 : ℝ))
      (g := fun q => ⟪q.2.1, p₀.fiber.1⟫)
      continuous_const ((continuous_subtype_val.comp continuous_snd).inner continuous_const))
  have : CompactSpace (SmoothSphere (spinFiberDim k m)) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (RealSpinorSphere k (m + 1)) := (spinSphereHomeo k m).symm.compactSpace
  have : CompactSpace ↥Ks := isCompact_iff_compactSpace.mp hKs_cl.isCompact
  have hψ_cont : Continuous (fun q : ↥Ks => bSpinChartInv k N m p₀ q.1) :=
    continuous_quotient_mk'.comp <| principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
      ((continuous_stiefelLeftMul k N).comp <|
        (((continuousOn_katoRot_left P₀).comp_continuous (continuous_fst.comp continuous_subtype_val) fun q =>
          lt_of_le_of_lt q.2.1 (half_lt_self hδ)).prodMk continuous_const)).prodMk
        (continuous_snd.comp continuous_subtype_val)
  have hψ_inj : Function.Injective (fun q : ↥Ks => bSpinChartInv k N m p₀ q.1) := fun q₁ q₂ hEq =>
    Subtype.ext (bSpinChartInv_injOn k N m p₀ q₁.2 q₂.2 hEq)
  have : T2Space (spinStructure k N m).B := (spinStructure k N m).t2B
  obtain ⟨src, hsrc_open, hb₀_src, hsrc_sub⟩ := exists_open_in_bSpinChartInv k N m p₀
  exact ⟨openPartialHomeomorph_of_closedEmbedding (bSpinChartInv k N m p₀) (P₀, p₀.fiber)
    hW_sub hW_open hsrc_open hsrc_sub (continuousOn_iff_continuous_domRestrict.mpr hψ_cont)
    (hψ_cont.isClosedEmbedding hψ_inj), hb₀_src⟩

/-- Topological manifold `ChartedSpace` on `BSpin(k, N, m) = (spinStructure k N m).B`. -/
@[instance_reducible]
def bSpinChartedSpace (k N m : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (k * (N - k) + spinFiberDim k m))) (spinStructure k N m).B := by
  let D := spinFiberDim k m
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (D + 1))) = D + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let ch : (spinStructure k N m).B →
      OpenPartialHomeomorph (spinStructure k N m).B (EuclideanSpace ℝ (Fin (k * (N - k) + D))) := fun b₀ =>
    let p₀ := (Quotient.exists_rep b₀).choose
    let tr := (exists_bSpinLocalChart k N m p₀).choose.transHomeomorph
      ((Homeomorph.refl (Grassmannian k N)).prodCongr (spinSphereHomeo k m))
    (tr.trans ((chartAt (EuclideanSpace ℝ (Fin (k * (N - k)))) (tr b₀).1).prod
      (chartAt (EuclideanSpace ℝ (Fin D)) (tr b₀).2))).transHomeomorph (eucProdHomeoSpin (k * (N - k)) D)
  exact
    { atlas := Set.range ch, chartAt := ch, chart_mem_atlas := fun b => ⟨b, rfl⟩
      mem_chart_source := fun b₀ => by
        let p₀ := (Quotient.exists_rep b₀).choose
        have hp₀ : Quotient.mk _ p₀ = b₀ := (Quotient.exists_rep b₀).choose_spec
        refine ⟨?_, ⟨mem_chart_source _ _, mem_chart_source _ _⟩⟩
        change b₀ ∈ (exists_bSpinLocalChart k N m p₀).choose.source
        rw [← hp₀]; exact (exists_bSpinLocalChart k N m p₀).choose_spec }

/-! ### 2. Finite-Type Integral Homology of `BSpin(k, N, m)` and `MSpin_k` -/

/-- `BSpin(k, N, m) = (spinStructure k N m).B` is compact. -/
theorem compactSpace_bSpin (k N m : ℕ) : CompactSpace (spinStructure k N m).B := by
  have : CompactSpace (SmoothSphere (spinFiberDim k m)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (RealSpinorSphere k (m + 1)) :=
    (spinSphereHomeo k m).symm.compactSpace
  have : CompactSpace (PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k))
      (RealSpinorSphere k (m + 1)) N) := principalTotalHomeoProd.symm.compactSpace
  exact Quotient.compactSpace

/-- Every integral singular homology group `H_q(BSpin(k, N, m); ℤ)` is finitely generated. -/
theorem bSpin_intHomology_finite (k N m q : ℕ) :
    Module.Finite ℤ (IntTopHomology (spinStructure k N m).B q) := by
  let _ := bSpinChartedSpace k N m
  have : T2Space (spinStructure k N m).B := (spinStructure k N m).t2B
  have : CompactSpace (spinStructure k N m).B := compactSpace_bSpin k N m
  exact intManifold_homology_finite (k * (N - k) + spinFiberDim k m) (spinStructure k N m).B q

/-- Every integral singular homology group of the unit sphere bundle `S(γ_k → BSpin(k, N, m))`
(`1 ≤ k`) is finitely generated. -/
theorem bSpinSphereBundle_intHomology_finite {k N m : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Module.Finite ℤ (IntTopHomology (SphereBundle (EuclideanSpace ℝ (Fin k)) (spinStructure k N m).tautBundle) q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let θ := spinStructure (r + 1) N m
  let _ := bSpinChartedSpace (r + 1) N m
  have : T2Space θ.B := θ.t2B
  have : CompactSpace θ.B := compactSpace_bSpin (r + 1) N m
  have : T2Space (Bundle.TotalSpace (EuclideanSpace ℝ (Fin (r + 1))) θ.tautBundle) := by
    have hemb : Topology.IsEmbedding (Bundle.pullbackTotalSpaceEmbedding
        (F := EuclideanSpace ℝ (Fin (r + 1))) (E := TautFiber (r + 1) N) θ.map) :=
      ⟨inducing_pullbackTotalSpaceEmbedding _ _ _, fun ⟨b₁, v₁⟩ ⟨b₂, v₂⟩ h => by
        have hb : b₁ = b₂ := congrArg Prod.fst h
        subst hb
        exact Bundle.TotalSpace.ext rfl (Bundle.TotalSpace.mk.inj (congrArg Prod.snd h)).2⟩
    exact hemb.t2Space
  have : CompactSpace (SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) θ.tautBundle) := by
    let Ssub : Set (θ.B × EuclideanSpace ℝ (Fin N)) :=
      fun p => (θ.map p.1).1 *ᵥ p.2.ofLp = p.2.ofLp ∧ ‖p.2‖ = 1
    let eS : SphereBundle (EuclideanSpace ℝ (Fin (r + 1))) θ.tautBundle ≃ₜ ↥Ssub :=
      { toFun := fun s => ⟨(s.1.1, s.1.2.1), s.1.2.2, s.2⟩
        invFun := fun p => ⟨Bundle.TotalSpace.mk' _ p.1.1 ⟨p.1.2, p.2.1⟩, p.2.2⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        continuous_toFun := (((FiberBundle.continuous_proj _ _).comp continuous_subtype_val).prodMk
          (continuous_snd.comp ((isInducing_tautEmbed (r + 1) N).continuous.comp
            ((Pullback.continuous_lift _ _ _).comp continuous_subtype_val)))).subtype_mk _
        continuous_invFun := continuous_induced_rng.mpr ((inducing_pullbackTotalSpaceEmbedding _ _ _).continuous_iff.mpr
          ((continuous_fst.comp continuous_subtype_val).prodMk ((isInducing_tautEmbed (r + 1) N).continuous_iff.mpr
            ((θ.map.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
              (continuous_snd.comp continuous_subtype_val))))) }
    let Pset : Set (θ.B × Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      fun p => (θ.map p.1).1 *ᵥ p.2.1.ofLp = p.2.1.ofLp
    have hcl : IsClosed Pset :=
      isClosed_eq (continuous_pi fun i =>
        continuous_finsetSum Finset.univ fun j _ =>
          (((continuous_apply j).comp ((continuous_apply i).comp
            (continuous_grassmannian_val.comp θ.map.continuous))).comp continuous_fst).mul
            ((EuclideanSpace.proj j).continuous.comp (continuous_subtype_val.comp continuous_snd)))
        (continuous_pi fun i => (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd))
    have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : CompactSpace ↥Pset := isCompact_iff_compactSpace.mp hcl.isCompact
    let eS2 : ↥Ssub ≃ₜ ↥Pset :=
      { toFun := fun p => ⟨(p.1.1, ⟨p.1.2, by rw [Metric.mem_sphere, dist_zero_right]; exact p.2.2⟩), p.2.1⟩
        invFun := fun p => ⟨(p.1.1, p.1.2.1), p.2, by rw [← dist_zero_right]; exact Metric.mem_sphere.mp p.1.2.2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
            (fun x => by rw [Metric.mem_sphere, dist_zero_right]; exact x.2.2))) (fun x => x.2.1)
        continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _ }
    exact (eS.trans eS2).symm.compactSpace
  exact sphereBundle_intHomology_finite (B := θ.B) (d := (r + 1) * (N - (r + 1)) + spinFiberDim (r + 1) m)
    (r := r) θ.tautBundle θ.continuous_norm q

/-- Every integral singular homology group `H_q(Mθ (spinStructure k N m); ℤ)` (`1 ≤ k`) is
finitely generated. -/
theorem mspin_intHomology_finite {k N m : ℕ} (hk : 1 ≤ k) (q : ℕ) :
    Module.Finite ℤ (IntTopHomology (Mθ (spinStructure k N m)) q) :=
  thomSpace_intHomology_finite (B := (spinStructure k N m).B) (spinStructure k N m).tautBundle
    (spinStructure k N m).continuous_norm (bSpin_intHomology_finite k N m)
    (bSpinSphereBundle_intHomology_finite hk) q

/-- Concrete sanity check: `BSpin(3, 9, 2)` and `Mθ (spinStructure 3 9 2)` have finitely generated
integral singular homology in degree `3`, and `Mθ (spinStructure 3 9 2)` is inhabited. -/
theorem bSpinManifoldAndThom_sanity :
    Nonempty (Mθ (spinStructure 3 9 2)) ∧
      Module.Finite ℤ (IntTopHomology (spinStructure 3 9 2).B 3) ∧
      Module.Finite ℤ (IntTopHomology (Mθ (spinStructure 3 9 2)) 3) :=
  ⟨⟨thomBasepoint _ _⟩, bSpin_intHomology_finite 3 9 2 3, mspin_intHomology_finite (by omega) 3⟩

end SymmetryPhysics.Topology.GeometricBordism.BSpinManifoldAndThom
