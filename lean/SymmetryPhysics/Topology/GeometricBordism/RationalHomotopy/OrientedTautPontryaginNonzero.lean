/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OrientedGrassmannianBundle
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.FirstPontryaginBordism

/-!
# Non-Vanishing of the First Pontryagin Class of `γ_k → Gr̃_k(ℝ^N)` over `ℚ`

Constructs an explicit classifying map `cp2ToOrientedGr : ℂℙ² → Gr̃_k(ℝ^N)` (`k ≥ 2`, `N ≥ k + 4`)
whose pullback of the tautological `k`-plane bundle `(orientedStructure k N).tautBundle` is
isomorphic to `γ₁^ℂ ⊕ ℝ^{k - 2}`, proving:

1. **`cp2ToOrientedGr`:** continuous map `ComplexProjManifold 2 → (orientedStructure k N).B`.
2. **`orientedTaut_p1_intToRat_ne_zero`:** `p₁((orientedStructure k N).tautBundle)` maps to a
   nonzero class in `H^4(Gr̃_k(ℝ^N); ℚ)` for all `2 ≤ k` and `k + 4 ≤ N`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical TensorProduct

namespace SymmetryPhysics.Topology.GeometricBordism.RationalTopology

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.ComplexProj
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

private abbrev cp2Line : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3) → Type :=
  TautLineBundle (Fin 3 → ℂ) (cpTrivBundle 3)

private local instance : CompactSpace (ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) :=
  compactSpace_complexProjBundle (E := cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : FiberBundle ℂ cp2Line :=
  instFiberBundleTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : VectorBundle ℂ ℂ cp2Line :=
  instVectorBundleComplexTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))
private local instance : VectorBundle ℝ ℂ cp2Line :=
  instVectorBundleRealTautLine (cpTrivBundle 3) (ContinuousLinearEquiv.refl ℂ (Fin 3 → ℂ))

private def c3ToRN (N : ℕ) (z : Fin 3 → ℂ) (i : Fin N) : ℝ :=
  if h : i.1 < 6 then
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).re else (z ⟨i.1 / 2, by omega⟩).im
  else 0

private lemma c3ToRN_add (N : ℕ) (z w : Fin 3 → ℂ) (i : Fin N) :
    c3ToRN N (z + w) i = c3ToRN N z i + c3ToRN N w i := by
  unfold c3ToRN; split_ifs <;> simp

private lemma c3ToRN_smul_real (N : ℕ) (r : ℝ) (z : Fin 3 → ℂ) (i : Fin N) :
    c3ToRN N (r • z) i = r * c3ToRN N z i := by
  unfold c3ToRN; split_ifs <;> simp

private lemma c3ToRN_dot_self {N : ℕ} (hN : 6 ≤ N) (z : Fin 3 → ℂ) :
    ∑ i : Fin N, c3ToRN N z i * c3ToRN N z i = ∑ a : Fin 3, ((z a).re ^ 2 + (z a).im ^ 2) := by
  let e6 : Fin 6 ⊕ Fin (N - 6) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
  rw [← e6.sum_comp, Fintype.sum_sum_type]
  have hR : ∑ r : Fin (N - 6), c3ToRN N z (e6 (Sum.inr r)) * c3ToRN N z (e6 (Sum.inr r)) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      have : ¬((e6 (Sum.inr r)).1 < 6) := by simp [e6]
      simp [c3ToRN, this]
  rw [hR, add_zero, Fin.sum_univ_six, Fin.sum_univ_three]
  simp [c3ToRN, e6, sq]; ring

private lemma c3ToRN_dot_I {N : ℕ} (hN : 6 ≤ N) (z : Fin 3 → ℂ) :
    ∑ i : Fin N, c3ToRN N z i * c3ToRN N (Complex.I • z) i = 0 := by
  let e6 : Fin 6 ⊕ Fin (N - 6) ≃ Fin N := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
  rw [← e6.sum_comp, Fintype.sum_sum_type]
  have hR : ∑ r : Fin (N - 6), c3ToRN N z (e6 (Sum.inr r)) * c3ToRN N (Complex.I • z) (e6 (Sum.inr r)) = 0 :=
    Finset.sum_eq_zero fun r _ => by
      have : ¬((e6 (Sum.inr r)).1 < 6) := by simp [e6]
      simp [c3ToRN, this]
  rw [hR, add_zero, Fin.sum_univ_six]
  simp [c3ToRN, e6]; ring

private def cp2FrameMat (k N : ℕ) (z : ComplexSphere 2) : Matrix (Fin N) (Fin k) ℝ :=
  fun i j =>
    if j.1 = 0 then c3ToRN N z.1.ofLp i
    else if j.1 = 1 then c3ToRN N (Complex.I • z.1.ofLp) i
    else if i.1 = j.1 + 4 then 1 else 0

private def cp2Frame {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) (z : ComplexSphere 2) : Stiefel k N :=
  ⟨cp2FrameMat k N z, by
    have hnorm1 : ∑ a : Fin 3, ((z.1.ofLp a).re ^ 2 + (z.1.ofLp a).im ^ 2) = 1 := by
      have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
      rw [EuclideanSpace.norm_sq_eq, one_pow] at h1
      have hsq : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      simpa [hsq] using h1
    have hI_norm : ∑ a : Fin 3, (((Complex.I • z.1.ofLp) a).re ^ 2 + ((Complex.I • z.1.ofLp) a).im ^ 2) = 1 := by
      simpa [add_comm] using hnorm1
    ext a b
    change (∑ i : Fin N, cp2FrameMat k N z i a * cp2FrameMat k N z i b) = (1 : Matrix (Fin k) (Fin k) ℝ) a b
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · simp only [cp2FrameMat, hb0, ↓reduceIte, Matrix.one_apply, show a = b from Fin.ext (ha0.trans hb0.symm)]
      exact (c3ToRN_dot_self (by omega) z.1.ofLp).trans hnorm1
    · by_cases hb1 : b.1 = 1
      · simp only [cp2FrameMat, ha0, hb1, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        exact c3ToRN_dot_I (by omega) z.1.ofLp
      · simp only [cp2FrameMat, ha0, hb0, hb1, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · simp [c3ToRN, show ¬(i.1 < 6) by omega]
        · ring
    · by_cases ha1 : a.1 = 1
      · simp only [cp2FrameMat, ha1, hb0, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        simpa [mul_comm] using c3ToRN_dot_I (by omega) z.1.ofLp
      · simp only [cp2FrameMat, ha0, ha1, hb0, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with hi
        · simp [c3ToRN, show ¬(i.1 < 6) by omega]
        · ring
    · by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
      · simp only [cp2FrameMat, hb1, ↓reduceIte, Matrix.one_apply, show a = b from Fin.ext (ha1.trans hb1.symm)]
        exact (c3ToRN_dot_self (by omega) (Complex.I • z.1.ofLp)).trans hI_norm
      · simp only [cp2FrameMat, ha1, hb0, hb1, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 = b.1 + 4
        · rw [if_pos hi]; simp [c3ToRN, show ¬(i.1 < 6) by omega]
        · rw [if_neg hi]; ring
      · simp only [cp2FrameMat, ha0, ha1, hb1, ↓reduceIte, Matrix.one_apply, show a ≠ b from fun h => by subst h; omega]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i.1 = a.1 + 4
        · rw [if_pos hi]; simp [c3ToRN, show ¬(i.1 < 6) by omega]
        · rw [if_neg hi]; ring
      · simp only [cp2FrameMat, ha0, ha1, hb0, hb1, ↓reduceIte, Matrix.one_apply]
        rw [Finset.sum_eq_single ⟨a.1 + 4, by omega⟩]
        · by_cases hab : a = b
          · subst hab; simp
          · have : a.1 + 4 ≠ b.1 + 4 := fun h => hab (Fin.ext (by omega))
            simp only [hab, this, ↓reduceIte, mul_zero]
        · intro i _ hi; have : i.1 ≠ a.1 + 4 := fun h => hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h⟩

private lemma cp2Frame_smul {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) (u : Circle)
    (z w : ComplexSphere 2) (hu : (u : ℂ) • z.1 = w.1) :
    MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N)
      (cp2Frame hk hN w) (cp2Frame hk hN z) := by
  let e2 : Fin 2 ⊕ Fin (k - 2) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have he2_0 : (e2 (Sum.inl 0)).1 = 0 := rfl
  have he2_1 : (e2 (Sum.inl 1)).1 = 1 := rfl
  have he2_r : ∀ r : Fin (k - 2), (e2 (Sum.inr r)).1 = 2 + r.1 := fun _ => rfl
  let A2 : Matrix (Fin 2) (Fin 2) ℝ := ![![(u : ℂ).re, (u : ℂ).im], ![-(u : ℂ).im, (u : ℂ).re]]
  let R : Matrix (Fin k) (Fin k) ℝ :=
    (Matrix.fromBlocks A2 0 0 (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ)).submatrix e2.symm e2.symm
  have hu2 : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have h2 := congrArg (· ^ 2) (Circle.norm_coe u)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, one_pow] at h2; simpa [sq] using h2
  have hA2_orth : A2ᵀ * A2 = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        A2, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq, ↓reduceIte]; nlinarith [hu2])
  have hRorth : R ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext a b
    rw [Matrix.mul_apply, ← e2.sum_comp, Fintype.sum_sum_type]
    cases ha : e2.symm a with
    | inl i₁ =>
      cases hb : e2.symm b with
      | inl i₂ =>
        have h1 := congrFun (congrFun hA2_orth i₁) i₂
        have heq : a = b ↔ i₁ = i₂ := ⟨fun h => by rw [h, hb] at ha; exact Sum.inl.inj ha.symm,
          fun h => e2.symm.injective (by rw [ha, hb, h])⟩
        simpa [R, ha, hb, heq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
      | inr r₂ => simp [R, ha, hb, show a ≠ b from fun h => by rw [h, hb] at ha; cases ha]
    | inr r₁ =>
      cases hb : e2.symm b with
      | inl i₂ => simp [R, ha, hb, show a ≠ b from fun h => by rw [h, hb] at ha; cases ha]
      | inr r₂ =>
        have heq : a = b ↔ r₁ = r₂ := ⟨fun h => by rw [h, hb] at ha; exact Sum.inr.inj ha.symm,
          fun h => e2.symm.injective (by rw [ha, hb, h])⟩
        simp only [R, Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, ha, hb,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
          Finset.sum_const_zero, zero_add, Matrix.one_apply, heq, mul_ite, mul_one, mul_zero]
        by_cases h12 : r₁ = r₂
        · subst h12; simp
        · simp [h12, Ne.symm h12]
  have hRdet : R.det = 1 := by
    have h1 := Matrix.det_reindex_self e2 (Matrix.fromBlocks A2 0 0 (1 : Matrix (Fin (k - 2)) (Fin (k - 2)) ℝ))
    change R.det = _ at h1
    rw [h1, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
    dsimp [A2]; linarith [hu2]
  have hR_ll : ∀ i j, R (e2 (Sum.inl i)) (e2 (Sum.inl j)) = A2 i j := fun i j => by
    simp [R]
  have hR_lr : ∀ i r, R (e2 (Sum.inl i)) (e2 (Sum.inr r)) = 0 := fun i r => by
    simp [R]
  refine ⟨⟨R, hRorth, hRdet⟩, Subtype.ext ?_⟩
  ext i c
  change (∑ j : Fin k, cp2FrameMat k N z i j * R c j) = cp2FrameMat k N w i c
  rw [← e2.sum_comp, Fintype.sum_sum_type]
  have hwz : ∀ a : Fin 3, w.1.ofLp a = (u : ℂ) * z.1.ofLp a := fun a => by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v.ofLp a) hu.symm; simpa using this
  cases hc : e2.symm c with
  | inl j0 =>
    have hcv : c = e2 (Sum.inl j0) := e2.symm_apply_eq.mp hc
    subst hcv
    simp only [hR_ll, hR_lr, mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
    fin_cases j0
    · simp only [Fin.isValue, Fin.zero_eta, A2, Matrix.cons_val_zero, cp2FrameMat, he2_0, he2_1, ↓reduceIte, Nat.one_ne_zero]
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      unfold c3ToRN; split_ifs <;> simp [hwz, Complex.mul_re, Complex.mul_im] <;> ring
    · simp only [Fin.isValue, Fin.mk_one, A2, cp2FrameMat, he2_0, he2_1, ↓reduceIte, Nat.one_ne_zero]
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      unfold c3ToRN; split_ifs <;> simp [hwz, Complex.mul_re, Complex.mul_im] <;> ring
  | inr r0 =>
    have hcv : c = e2 (Sum.inr r0) := e2.symm_apply_eq.mp hc
    subst hcv
    simp only [R, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
      Matrix.one_apply, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [cp2FrameMat, he2_r, show 2 + r0.1 ≠ 0 by omega, show 2 + r0.1 ≠ 1 by omega, ↓reduceIte]

/-- Classifying map `ℂℙ² → Gr̃_k(ℝ^N)` (`k ≥ 2`, `N ≥ k + 4`) pulling back `γ_k` to `γ₁^ℂ ⊕ ℝ^{k-2}`. -/
def cp2ToOrientedGr {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    C(ComplexProjManifold 2, (orientedStructure k N).B) where
  toFun := Quotient.lift (fun z : ComplexSphere 2 => (Quotient.mk _ (cp2Frame hk hN z) : (orientedStructure k N).B))
    (fun z w ⟨u, hu⟩ => (Quotient.sound (cp2Frame_smul hk hN u z w hu)).symm)
  continuous_toFun := by
    have hf : Continuous (cp2Frame hk hN : ComplexSphere 2 → Stiefel k N) := by
      refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
      by_cases hj0 : j.1 = 0
      · simp only [cp2FrameMat, hj0, ↓reduceIte]; unfold c3ToRN
        split_ifs
        · exact Complex.continuous_re.comp ((EuclideanSpace.proj _).continuous.comp continuous_subtype_val)
        · exact Complex.continuous_im.comp ((EuclideanSpace.proj _).continuous.comp continuous_subtype_val)
        · exact continuous_const
      · by_cases hj1 : j.1 = 1
        · simp only [cp2FrameMat, hj1, Nat.one_ne_zero, ↓reduceIte]; unfold c3ToRN
          split_ifs
          · have hI : Continuous (fun z : ComplexSphere 2 => (Complex.I • z.1.ofLp) (⟨i.1 / 2, by omega⟩ : Fin 3)) :=
              continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) (⟨i.1 / 2, by omega⟩ : Fin 3)).continuous.comp continuous_subtype_val)
            exact Complex.continuous_re.comp hI
          · have hI : Continuous (fun z : ComplexSphere 2 => (Complex.I • z.1.ofLp) (⟨i.1 / 2, by omega⟩ : Fin 3)) :=
              continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℂ) (⟨i.1 / 2, by omega⟩ : Fin 3)).continuous.comp continuous_subtype_val)
            exact Complex.continuous_im.comp hI
          · exact continuous_const
        · simp only [cp2FrameMat, hj0, hj1, ↓reduceIte]; exact continuous_const
    exact (continuous_quotient_mk' (s := MulAction.orbitRel (Matrix.specialOrthogonalGroup (Fin k) ℝ) (Stiefel k N))).comp hf
      |>.quotient_lift _

private def cp2PToM : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3) ≃ₜ ComplexProjManifold 2 :=
  (cpSpaceHomeoBundle 3).symm.trans (complexProjSpaceHomeomorphManifold 2)

private def cp2BundleMap {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    C(ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3), (orientedStructure k N).B) :=
  (cp2ToOrientedGr hk hN).comp ⟨cp2PToM, cp2PToM.continuous⟩

private abbrev cp2TrivE (k : ℕ) : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3) → Type :=
  Bundle.Trivial (ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) (EuclideanSpace ℝ (Fin (k - 2)))

private theorem cp2BundlePullbackData {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    ∃ (φ : C(Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k),
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle))
      (ψ : ∀ p, (cp2Line ×ᵇ cp2TrivE k) p ≃ₗ[ℝ] (orientedStructure k N).tautBundle (cp2BundleMap hk hN p)),
      ∀ (p : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) (v : (cp2Line ×ᵇ cp2TrivE k) p),
        φ (Bundle.TotalSpace.mk' _ p v) = Bundle.TotalSpace.mk' _ (cp2BundleMap hk hN p) (ψ p v) := by
  let f := cp2BundleMap hk hN
  let vecMap (w : Fin 3 → ℂ) (y : EuclideanSpace ℝ (Fin (k - 2))) : EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm fun i =>
      if h6 : i.1 < 6 then c3ToRN N w i
      else if hk4 : i.1 < k + 4 then y.ofLp ⟨i.1 - 6, by omega⟩ else 0
  have hmem : ∀ (p : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) (w : cp2Line p) (y : cp2TrivE k p),
      vecMap w.1 y ∈ TautSubmodule ((orientedStructure k N).map (f p)) := fun p w y => by
    obtain ⟨z, hz⟩ := Quotient.exists_rep (cp2PToM p)
    have hfp : f p = Quotient.mk _ (cp2Frame hk hN z) := by change cp2ToOrientedGr hk hN (cp2PToM p) = _; rw [← hz]; rfl
    have hz_ne : (z.1.ofLp : Fin 3 → ℂ) ≠ 0 := fun h0 => by
      have h1 := norm_eq_of_mem_sphere z
      rw [show z.1 = 0 from PiLp.ext fun a => congrFun h0 a, norm_zero] at h1; norm_num at h1
    have hpr : p = projBundleMk (Bundle.TotalSpace.mk' (Fin 3 → ℂ) (E := cpTrivBundle 3) PUnit.unit z.1.ofLp) hz_ne := by
      have h1 : cpProj 2 z = cp2PToM p := hz
      have h2 := congrArg cp2PToM.symm h1.symm
      rw [cp2PToM.symm_apply_apply] at h2; exact h2
    have hw_span : ∃ c : ℂ, w.1 = c • z.1.ofLp := by
      rcases w.2 with ⟨q, c, hq, hwc⟩
      have hq' : Quotient.mk (complexProjBundleSetoid (Fin 3 → ℂ) (cpTrivBundle 3)) q =
          Quotient.mk (complexProjBundleSetoid (Fin 3 → ℂ) (cpTrivBundle 3))
            ⟨Bundle.TotalSpace.mk' (Fin 3 → ℂ) (E := cpTrivBundle 3) PUnit.unit z.1.ofLp, hz_ne⟩ := hq.trans hpr
      rcases Quotient.exact hq' with ⟨lam, hlam⟩
      have hqeq : (lam : ℂ) • q.1.2 = z.1.ofLp := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlam).2
      have hweq : c • q.1.2 = w.1 := eq_of_heq (Bundle.TotalSpace.ext_iff.mp hwc).2
      refine ⟨c * (lam : ℂ)⁻¹, ?_⟩
      rw [← hweq, ← hqeq, smul_smul, mul_assoc, inv_mul_cancel₀ lam.ne_zero, mul_one]
    obtain ⟨c, hc⟩ := hw_span
    let F := cp2Frame hk hN z
    let v0 : Fin k → ℝ := fun j =>
      if hj0 : j.1 = 0 then c.re else if hj1 : j.1 = 1 then c.im else y.ofLp ⟨j.1 - 2, by omega⟩
    have hv_eq : (vecMap w.1 y).ofLp = F.1 *ᵥ v0 := by
      ext i
      let e2 : Fin 2 ⊕ Fin (k - 2) ≃ Fin k := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
      have he2_0 : (e2 (Sum.inl 0)).1 = 0 := rfl
      have he2_1 : (e2 (Sum.inl 1)).1 = 1 := rfl
      have he2_r : ∀ r : Fin (k - 2), (e2 (Sum.inr r)).1 = 2 + r.1 := fun _ => rfl
      rw [Matrix.mulVec, dotProduct, ← e2.sum_comp, Fintype.sum_sum_type, Fin.sum_univ_two]
      change (if h6 : i.1 < 6 then c3ToRN N w.1 i else if hk4 : i.1 < k + 4 then y.ofLp ⟨i.1 - 6, by omega⟩ else 0) = _
      by_cases h6 : i.1 < 6
      · rw [dif_pos h6]
        have hR : ∑ r : Fin (k - 2), F.1 i (e2 (Sum.inr r)) * v0 (e2 (Sum.inr r)) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hne : i.1 ≠ 2 + r.1 + 4 := by omega
            simp only [F, cp2Frame, cp2FrameMat, he2_r, show 2 + r.1 ≠ 0 by omega,
              show 2 + r.1 ≠ 1 by omega, hne, ↓reduceIte, zero_mul]
        rw [hR, add_zero]
        simp only [F, cp2Frame, cp2FrameMat, v0, he2_0, he2_1, ↓reduceIte, ↓reduceDIte, Nat.one_ne_zero]
        rw [hc]; unfold c3ToRN; split_ifs <;> simp <;> ring
      · rw [dif_neg h6]
        have h01 : F.1 i (e2 (Sum.inl 0)) = 0 ∧ F.1 i (e2 (Sum.inl 1)) = 0 := by
          constructor
          · change cp2FrameMat k N z i (e2 (Sum.inl 0)) = 0
            simp only [cp2FrameMat, he2_0, ↓reduceIte, c3ToRN, h6, ↓reduceDIte]
          · change cp2FrameMat k N z i (e2 (Sum.inl 1)) = 0
            simp only [cp2FrameMat, he2_1, Nat.one_ne_zero, ↓reduceIte, c3ToRN, h6, ↓reduceDIte]
        rw [h01.1, h01.2, zero_mul, zero_mul, add_zero, zero_add]
        by_cases hk4 : i.1 < k + 4
        · rw [dif_pos hk4, Finset.sum_eq_single ⟨i.1 - 6, by omega⟩]
          · have h2ne0 : 2 + (i.1 - 6) ≠ 0 := by omega
            have h2ne1 : 2 + (i.1 - 6) ≠ 1 := by omega
            have heqi : i.1 = 2 + (i.1 - 6) + 4 := by omega
            have hF1 : cp2FrameMat k N z i (e2 (Sum.inr ⟨i.1 - 6, by omega⟩)) = 1 := by
              dsimp only [cp2FrameMat]; rw [he2_r, if_neg h2ne0, if_neg h2ne1, if_pos heqi]
            have hv1 : v0 (e2 (Sum.inr ⟨i.1 - 6, by omega⟩)) = y.ofLp ⟨i.1 - 6, by omega⟩ := by
              dsimp only [v0]; rw [dif_neg (by rw [he2_r]; omega), dif_neg (by rw [he2_r]; omega)]
              exact congrArg y.ofLp (Fin.ext (by change (e2 (Sum.inr ⟨i.1 - 6, by omega⟩)).1 - 2 = i.1 - 6; rw [he2_r]; change 2 + (i.1 - 6) - 2 = i.1 - 6; omega))
            change y.ofLp ⟨i.1 - 6, by omega⟩ =
              cp2FrameMat k N z i (e2 (Sum.inr ⟨i.1 - 6, by omega⟩)) * v0 (e2 (Sum.inr ⟨i.1 - 6, by omega⟩))
            rw [hF1, hv1, one_mul]
          · intro r _ hr
            have hne : i.1 ≠ 2 + r.1 + 4 := fun h => hr (Fin.ext (by dsimp only; omega))
            change cp2FrameMat k N z i (e2 (Sum.inr r)) * v0 (e2 (Sum.inr r)) = 0
            simp only [cp2FrameMat, he2_r, show 2 + r.1 ≠ 0 by omega,
              show 2 + r.1 ≠ 1 by omega, hne, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [dif_neg hk4]; symm
          exact Finset.sum_eq_zero fun r _ => by
            have hne : i.1 ≠ 2 + r.1 + 4 := by omega
            change cp2FrameMat k N z i (e2 (Sum.inr r)) * v0 (e2 (Sum.inr r)) = 0
            simp only [cp2FrameMat, he2_r, show 2 + r.1 ≠ 0 by omega,
              show 2 + r.1 ≠ 1 by omega, hne, ↓reduceIte, zero_mul]
    change ((orientedStructure k N).map (f p)).1 *ᵥ (vecMap w.1 y).ofLp = (vecMap w.1 y).ofLp
    rw [hfp]; change (F.1 * F.1ᵀ) *ᵥ (vecMap w.1 y).ofLp = (vecMap w.1 y).ofLp
    rw [hv_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc, F.2, Matrix.mul_one]
  let ψMap (p : ComplexProjBundle (Fin 3 → ℂ) (cpTrivBundle 3)) :
      (cp2Line ×ᵇ cp2TrivE k) p →ₗ[ℝ] (orientedStructure k N).tautBundle (f p) :=
    { toFun := fun v => ⟨vecMap v.1.1 v.2, hmem p v.1 v.2⟩
      map_add' := fun a b => Subtype.ext (PiLp.ext fun i => by
        change (if h6 : i.1 < 6 then c3ToRN N (a.1.1 + b.1.1) i else if hk4 : i.1 < k + 4 then (a.2 + b.2).ofLp ⟨i.1 - 6, by omega⟩ else 0) =
          (if h6 : i.1 < 6 then c3ToRN N a.1.1 i else if hk4 : i.1 < k + 4 then a.2.ofLp ⟨i.1 - 6, by omega⟩ else 0) +
          (if h6 : i.1 < 6 then c3ToRN N b.1.1 i else if hk4 : i.1 < k + 4 then b.2.ofLp ⟨i.1 - 6, by omega⟩ else 0)
        split_ifs
        · exact c3ToRN_add N a.1.1 b.1.1 i
        · rfl
        · simp)
      map_smul' := fun r a => Subtype.ext (PiLp.ext fun i => by
        change (if h6 : i.1 < 6 then c3ToRN N (r • a.1.1) i else if hk4 : i.1 < k + 4 then (r • a.2).ofLp ⟨i.1 - 6, by omega⟩ else 0) =
          r * (if h6 : i.1 < 6 then c3ToRN N a.1.1 i else if hk4 : i.1 < k + 4 then a.2.ofLp ⟨i.1 - 6, by omega⟩ else 0)
        split_ifs
        · exact c3ToRN_smul_real N r a.1.1 i
        · rfl
        · simp) }
  let ψ : ∀ p, (cp2Line ×ᵇ cp2TrivE k) p ≃ₗ[ℝ] (orientedStructure k N).tautBundle (f p) := fun p =>
    LinearEquiv.ofBijective (ψMap p) (by
      have hinj : Function.Injective (ψMap p) := fun a b hab => by
        have hv := congrArg (fun x => x.1.ofLp) hab
        refine Prod.ext (Subtype.ext (funext fun j => Complex.ext ?_ ?_)) (PiLp.ext fun j => ?_)
        · have hj := j.2
          have h1 := congrFun hv ⟨2 * j.1, by omega⟩
          change (if h6 : 2 * j.1 < 6 then c3ToRN N a.1.1 ⟨2 * j.1, by omega⟩ else _) =
            (if h6 : 2 * j.1 < 6 then c3ToRN N b.1.1 ⟨2 * j.1, by omega⟩ else _) at h1
          have hlt : 2 * j.1 < 6 := by omega
          have hmod : (2 * j.1) % 2 = 0 := by omega
          have hdiv : (⟨2 * j.1 / 2, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp only; omega)
          simpa only [c3ToRN, hlt, hmod, hdiv, ↓reduceDIte, ↓reduceIte] using h1
        · have hj := j.2
          have h1 := congrFun hv ⟨2 * j.1 + 1, by omega⟩
          change (if h6 : 2 * j.1 + 1 < 6 then c3ToRN N a.1.1 ⟨2 * j.1 + 1, by omega⟩ else _) =
            (if h6 : 2 * j.1 + 1 < 6 then c3ToRN N b.1.1 ⟨2 * j.1 + 1, by omega⟩ else _) at h1
          have hlt : 2 * j.1 + 1 < 6 := by omega
          have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
          have hdiv : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp only; omega)
          simpa only [c3ToRN, hlt, hmod, hdiv, ↓reduceDIte, ↓reduceIte] using h1
        · have hj := j.2
          have h1 := congrFun hv ⟨j.1 + 6, by omega⟩
          change (if h6 : j.1 + 6 < 6 then c3ToRN N a.1.1 ⟨j.1 + 6, by omega⟩ else if hk4 : j.1 + 6 < k + 4 then a.2.ofLp ⟨j.1 + 6 - 6, by omega⟩ else 0) =
            (if h6 : j.1 + 6 < 6 then c3ToRN N b.1.1 ⟨j.1 + 6, by omega⟩ else if hk4 : j.1 + 6 < k + 4 then b.2.ofLp ⟨j.1 + 6 - 6, by omega⟩ else 0) at h1
          have hlt6 : ¬(j.1 + 6 < 6) := by omega
          have hltk : j.1 + 6 < k + 4 := by omega
          have hsub : (⟨j.1 + 6 - 6, by omega⟩ : Fin (k - 2)) = j := Fin.ext (by dsimp only; omega)
          simpa only [hlt6, hltk, hsub, ↓reduceDIte] using h1
      let tL := trivializationAt ℂ cp2Line p
      have eL : cp2Line p ≃ₗ[ℝ] ℂ := (tL.linearEquivAt ℂ p (mem_baseSet_trivializationAt ℂ cp2Line p)).restrictScalars ℝ
      have : FiniteDimensional ℝ (cp2Line p) := Module.Finite.equiv eL.symm
      have : FiniteDimensional ℝ ((cp2Line ×ᵇ cp2TrivE k) p) := inferInstanceAs (FiniteDimensional ℝ (cp2Line p × cp2TrivE k p))
      let tG := trivializationAt (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle (f p)
      have eG := tG.linearEquivAt ℝ (f p) (mem_baseSet_trivializationAt _ _ (f p))
      have : FiniteDimensional ℝ ((orientedStructure k N).tautBundle (f p)) := Module.Finite.equiv eG.symm
      have hfin : Module.finrank ℝ ((cp2Line ×ᵇ cp2TrivE k) p) = Module.finrank ℝ ((orientedStructure k N).tautBundle (f p)) := by
        have hL : Module.finrank ℝ (cp2Line p) = 2 := by rw [eL.finrank_eq, Complex.finrank_real_complex]
        have hT : Module.finrank ℝ (cp2TrivE k p) = k - 2 := finrank_euclideanSpace_fin (𝕜 := ℝ)
        have hG : Module.finrank ℝ ((orientedStructure k N).tautBundle (f p)) = k := by
          rw [eG.finrank_eq, finrank_euclideanSpace_fin]
        change Module.finrank ℝ (cp2Line p × cp2TrivE k p) = _
        rw [Module.finrank_prod, hL, hT, hG]; omega
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩)
  let φ : C(Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (orientedStructure k N).tautBundle) :=
    ⟨fun x => Bundle.TotalSpace.mk' _ (f x.1) (ψ x.1 x.2), by
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) (orientedStructure k N).map).continuous_iff]
      refine (f.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk ((isInducing_tautEmbed k N).continuous_iff.mpr ?_)
      refine (((orientedStructure k N).map.continuous.comp (f.continuous.comp (FiberBundle.continuous_proj _ _)))).prodMk ?_
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      by_cases h6 : i.1 < 6
      · have hwC : Continuous (fun x : Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k) => x.2.1.1) :=
          continuous_snd.comp ((Bundle.Trivial.trivialization PUnit.{1} (Fin 3 → ℂ)).continuousOn_toFun.comp_continuous
            (continuous_snd.comp ((continuous_induced_dom (f := tautLineEmbed (Fin 3 → ℂ) (cpTrivBundle 3))).comp
              (prodPr1 cp2Line (cp2TrivE k)).continuous)) fun _ => trivial)
        change Continuous (fun x : Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k) =>
          if h6' : i.1 < 6 then c3ToRN N x.2.1.1 i else _)
        simp only [h6, ↓reduceDIte]; unfold c3ToRN; simp only [h6, ↓reduceDIte]
        split_ifs
        · exact Complex.continuous_re.comp ((continuous_apply _).comp hwC)
        · exact Complex.continuous_im.comp ((continuous_apply _).comp hwC)
      · by_cases hk4 : i.1 < k + 4
        · change Continuous (fun x : Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k) =>
            if h6' : i.1 < 6 then _ else if hk4' : i.1 < k + 4 then x.2.2.ofLp ⟨i.1 - 6, by omega⟩ else 0)
          simp only [h6, hk4, ↓reduceDIte]
          have hyC : Continuous (fun x : Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k) => x.2.2) :=
            continuous_snd.comp ((Bundle.Trivial.trivialization _ _).continuousOn_toFun.comp_continuous
              ((prodPr1 (cp2TrivE k) cp2Line).continuous.comp (prodSwap cp2Line (cp2TrivE k)).continuous) fun _ => trivial)
          exact (EuclideanSpace.proj ⟨i.1 - 6, by omega⟩).continuous.comp hyC
        · change Continuous (fun x : Bundle.TotalSpace (ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ cp2TrivE k) =>
            if h6' : i.1 < 6 then _ else if hk4' : i.1 < k + 4 then _ else 0)
          simp only [h6, hk4, ↓reduceDIte]; exact continuous_const⟩
  exact ⟨φ, ψ, fun _ _ => rfl⟩

/-- `p₁(γ_k)` is nonzero in rational cohomology `H^4(Gr̃_k(ℝ^N); ℚ)` for `k ≥ 2`, `N ≥ k + 4`. -/
theorem orientedTaut_p1_intToRat_ne_zero {k N : ℕ} (hk : 2 ≤ k) (hN : k + 4 ≤ N) :
    letI : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
    intToRatCohomology (topSSet (orientedStructure k N).B) 4
      (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1) ≠ 0 := by
  let _ : CompactSpace (orientedStructure k N).B := instCompactSpaceOrientedGrassmannian k N
  intro h0
  let pToM := cp2PToM
  let f := cp2BundleMap hk hN
  let E_tr := cp2TrivE k
  obtain ⟨φ, ψ, hφ_eq⟩ := cp2BundlePullbackData hk hN
  let eF12 : (ℂ × EuclideanSpace ℝ (Fin (k - 2))) ≃L[ℝ] (Fin (2 + (k - 2)) → ℝ) :=
    (complexToFin2Real.prodCongr (EuclideanSpace.equiv (Fin (k - 2)) ℝ).toContinuousLinearEquiv).trans (prodFinEquiv 2 (k - 2))
  let eFk : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin (2 + (k - 2)) → ℝ) :=
    (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr (by omega)))
  have hfinEq : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂)
      (e₁ : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin r₁ → ℝ))
      (e₂ : EuclideanSpace ℝ (Fin k) ≃L[ℝ] (Fin r₂ → ℝ)),
      pontryaginClassGen (orientedStructure k N).tautBundle e₁ 1 =
        pontryaginClassGen (orientedStructure k N).tautBundle e₂ 1 := by
    intro r₁ r₂ hr; subst hr; intro e₁ e₂
    have hid : ∀ u : IntTopCohomology (orientedStructure k N).B 4,
        intTopCohomologyMap (ContinuousMap.id _) 4 u = u := fun u => Quotient.inductionOn' u fun _ => rfl
    exact (hid _).symm.trans (pontryaginClassGen_pullback e₁ e₂ (ContinuousMap.id _)
      (ContinuousMap.id _) (fun _ => LinearEquiv.refl ℝ _) (fun _ _ => rfl) 1)
  have hp_eq : pontryaginClass (r := k) (orientedStructure k N).tautBundle 1 =
      pontryaginClassGen (orientedStructure k N).tautBundle eFk 1 :=
    hfinEq (by omega) (EuclideanSpace.equiv (Fin k) ℝ).toContinuousLinearEquiv eFk
  have hpull : intTopCohomologyMap f 4 (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1) =
      pontryaginClassGen (F := ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ E_tr) eF12 1 := by
    rw [hp_eq]
    exact pontryaginClassGen_pullback eFk eF12 f φ ψ hφ_eq 1
  have hstab := pontryaginClassGen_add_trivial_two_smul cp2Line complexToFin2Real
    (EuclideanSpace.equiv (Fin (k - 2)) ℝ).toContinuousLinearEquiv eF12
  have hL : pontryaginClassGen cp2Line complexToFin2Real 1 =
      intCup (topSSet _) (chernClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1)
        (chernClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) :=
    pontryaginClass_complexLine_eq_c1_sq cp2Line
  have hc1_pull : intTopCohomologyMap ⟨pToM.symm, pToM.symm.continuous⟩ 2
      (chernClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1) = -cp2ManifoldHyperplaneClass := by
    rw [chernClassGen_top cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm]
    have hcomp : ∀ z, intTopCohomologyMap ⟨pToM.symm, pToM.symm.continuous⟩ 2 z =
        intTopCohomologyMap ⟨(complexProjSpaceHomeomorphManifold 2).symm, (complexProjSpaceHomeomorphManifold 2).symm.continuous⟩ 2
          (intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2 z) :=
      fun z => Quotient.inductionOn' z fun _ => rfl
    have hneg : intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2
        (complexEulerClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) = -cpHyperplaneClass 2 := by
      change _ = -intTopCohomologyMap ⟨cpSpaceHomeoBundle 3, (cpSpaceHomeoBundle 3).continuous⟩ 2
        (-complexEulerClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm)
      rw [map_neg, neg_neg]
    rw [hcomp, hneg, map_neg]; rfl
  have heval : (2 : ℤ) * intTopKronecker 4 (intTopCohomologyMap (cp2ToOrientedGr hk hN) 4
      (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1))
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 2 := by
    have hfc : ∀ u : IntTopCohomology (orientedStructure k N).B 4,
        intTopCohomologyMap (cp2ToOrientedGr hk hN) 4 u =
        intTopCohomologyMap ⟨pToM.symm, pToM.symm.continuous⟩ 4 (intTopCohomologyMap f 4 u) := fun u =>
      Quotient.inductionOn' u fun α => congrArg (intCohomologyMk _ 4) (Subtype.ext (funext fun σ => congrArg α.1 (by
        apply ((TopCat.of (orientedStructure k N).B).toSSetObjEquiv (op ⦋4⦌)).injective
        ext t; exact congrArg (cp2ToOrientedGr hk hN) (pToM.apply_symm_apply _).symm)))
    change (2 : ℤ) • intTopKronecker 4 _ _ = 2
    rw [← LinearMap.smul_apply, ← map_zsmul, hfc, ← map_zsmul, hpull]
    have hstabZ : (2 : ℤ) • pontryaginClassGen (F := ℂ × EuclideanSpace ℝ (Fin (k - 2))) (cp2Line ×ᵇ E_tr) eF12 1 =
        (2 : ℤ) • pontryaginClassGen cp2Line complexToFin2Real 1 := by
      simpa [two_zsmul, two_nsmul] using hstab
    rw [hstabZ, hL, map_zsmul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
    let c1L := chernClassGen cp2Line (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm 1
    have hcup : intTopCohomologyMap ⟨pToM.symm, pToM.symm.continuous⟩ (2 + 2) (intCup (topSSet _) c1L c1L) =
        intCup (topSSet (ComplexProjManifold 2)) cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass := by
      rw [intTopCohomologyMap_intCup, hc1_pull, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    rw [hcup]
    change (2 : ℤ) * intIntersectionPairing 1 (ComplexProjManifold 2) (complexProjIntOrientation 2)
      cp2ManifoldHyperplaneClass cp2ManifoldHyperplaneClass = 2
    rw [cp2_hyperplane_self_intersection, mul_one]
  have h1 : intToRatCohomology (topSSet (ComplexProjManifold 2)) 4
      (intTopCohomologyMap (cp2ToOrientedGr hk hN) 4 (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1)) = 0 := by
    have hnat : ∀ u : IntTopCohomology (orientedStructure k N).B 4,
        intToRatCohomology (topSSet (ComplexProjManifold 2)) 4 (intTopCohomologyMap (cp2ToOrientedGr hk hN) 4 u) =
        ratCohomologyMap (topSSetMap (cp2ToOrientedGr hk hN)) 4
          (intToRatCohomology (topSSet (orientedStructure k N).B) 4 u) :=
      fun u => Quotient.inductionOn' u fun _ => rfl
    rw [hnat, h0, map_zero]
  have hk0 := congrArg (fun x => ratKronecker (topSSet (ComplexProjManifold 2)) 4 x
    (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2))) h1
  have hkr : ∀ (u : IntTopCohomology (ComplexProjManifold 2) 4) (z : IntTopHomology (ComplexProjManifold 2) 4),
      ratKronecker (topSSet (ComplexProjManifold 2)) 4 (intToRatCohomology _ 4 u) z = (intTopKronecker 4 u z : ℚ) := fun u z =>
    Quotient.inductionOn' u fun α => Submodule.Quotient.induction_on _ z fun c => by
      change ratKroneckerChain _ 4 (fun σ => (α.1 σ : ℚ)) c.1 = (intKronecker _ 4 α.1 c.1 : ℚ)
      refine Finsupp.induction_linear c.1 (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ m => by
        simp [ratKroneckerChain_single, intKronecker, mul_comm]
  rw [hkr, map_zero] at hk0
  have hint0 : intTopKronecker 4 (intTopCohomologyMap (cp2ToOrientedGr hk hN) 4
      (pontryaginClass (r := k) (orientedStructure k N).tautBundle 1))
      (intManifoldFundamentalClass 4 (ComplexProjManifold 2) (complexProjIntOrientation 2)) = 0 :=
    Int.cast_eq_zero.mp hk0
  omega

/-- Concrete non-vacuous sanity check: `p₁(γ₂)` is nonzero in `H^4(Gr̃_2(ℝ^6); ℚ)`. -/
theorem orientedTautPontryaginNonzero_sanity :
    letI : CompactSpace (orientedStructure 2 6).B := instCompactSpaceOrientedGrassmannian 2 6
    intToRatCohomology (topSSet (orientedStructure 2 6).B) 4
      (pontryaginClass (r := 2) (orientedStructure 2 6).tautBundle 1) ≠ 0 :=
  orientedTaut_p1_intToRat_ne_zero le_rfl le_rfl

end SymmetryPhysics.Topology.GeometricBordism.RationalTopology
