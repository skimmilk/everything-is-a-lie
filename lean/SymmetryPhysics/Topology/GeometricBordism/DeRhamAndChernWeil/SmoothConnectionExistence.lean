/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SmoothBundleConnection

/-!
# Existence of Smooth Orthogonal Connections on Vector and Tangent Bundles

Proves two general existence theorems for smooth orthogonal connections on compact Hausdorff
smooth manifolds:

1. **Bundle connections via partitions of unity (`exists_connection_of_atlas`):** Every smooth
   rank-`r` orthogonal bundle atlas `B : SmoothOrthogonalBundleAtlas I M r` on a compact Hausdorff
   manifold (with or without boundary) admits a smooth orthogonal connection `C` with `C.atlas = B`,
   constructed globally by gluing `-(dg_{βα}) g_{βα}ᵀ` with a smooth partition of unity.
2. **Tangent-bundle connections (`exists_smoothOrthogonalConnection`):** Every compact Hausdorff
   smooth boundaryless `d`-manifold `M` admits a `SmoothOrthogonalConnection d M`. Using Mathlib's
   compact Whitney embedding `f : M ↪ ℝ^N`, smooth Gram–Schmidt orthonormalization of the
   pushed-forward coordinate frames on each chart produces smooth local orthonormal coframes `θ_α`
   of `T^* M` with orthogonal transition matrices `g_{βα}(x) = ⟨e_β(x), e_α(x)⟩`, to which
   `exists_connection_of_atlas` applies.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold Matrix
open scoped Classical ContDiff BigOperators Matrix RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Existence of an Orthogonal Connection on Any Smooth Orthogonal Bundle Atlas -/

section AtlasConnectionExistence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

private lemma diffForm_sum_eval {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {ι' : Type*} {k : ℕ} (s : Finset ι') (f : ι' → DiffForm I X k) (x : X) (w : Fin k → E) :
    (∑ c ∈ s, f c) x w = ∑ c ∈ s, f c x w := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih

/-- **Partition-of-unity existence:** Every smooth orthogonal bundle atlas on a compact Hausdorff
manifold (with or without boundary) admits a smooth orthogonal connection. -/
theorem exists_connection_of_atlas {r : ℕ} (B : SmoothOrthogonalBundleAtlas I M r) :
    ∃ C : SmoothOrthogonalBundleConnection I M r, C.atlas = B := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (s := Set.univ) isClosed_univ
    (fun α : B.ι ↦ (B.U α : Set M)) (fun α ↦ (B.U α).isOpen) (fun x _ ↦ mem_iUnion.mpr (B.covers x))
  have hfin : {α : B.ι | (Function.support (ρ α)).Nonempty}.Finite := by
    simpa [inter_univ] using ρ.locallyFinite.finite_nonempty_inter_compact isCompact_univ
  let S := hfin.toFinset
  let ρU (β α : B.ι) : C^∞⟮I, ↥(B.U β); 𝓘(ℝ), ℝ⟯ :=
    ⟨ρ α ∘ Subtype.val, (ρ α).contMDiff.comp (contMDiff_opensVal (B.U β))⟩
  let V (β α : B.ι) : Opens ↥(B.U β) :=
    ⟨Subtype.val ⁻¹' (B.U α : Set M), (B.U α).isOpen.preimage continuous_subtype_val⟩
  have hsub (β α : B.ι) : tsupport (ρU β α) ⊆ (V β α : Set ↥(B.U β)) := fun x hx ↦ hρ α <|
    ((image_closure_subset_closure_image continuous_subtype_val).trans
      (closure_mono (by rintro _ ⟨y, hy, rfl⟩; exact hy))) ⟨x, hx, rfl⟩
  let toInter (β α : B.ι) : ↥(V β α) → ↥(B.U α ⊓ B.U β) := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩
  have htoInter (β α : B.ι) : ContMDiff I I ∞ (toInter β α) :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp ((contMDiff_opensVal (B.U β)).comp (contMDiff_opensVal _))
  have hmf_toInter : ∀ (β α : B.ι) (x : ↥(V β α)),
      mfderiv I I (toInter β α) x = ContinuousLinearMap.id ℝ E := fun β α x ↦ by
    have hcomp := mfderiv_comp (I := I) (I' := I) (I'' := I) x
      ((contMDiff_opensVal (B.U α ⊓ B.U β) (toInter β α x)).mdifferentiableAt (by simp))
      ((htoInter β α x).mdifferentiableAt (by simp))
    have hR := mfderiv_comp (I := I) (I' := I) (I'' := I) x
      ((contMDiff_opensVal (B.U β) x.1).mdifferentiableAt (by simp))
      ((contMDiff_opensVal (V β α) x).mdifferentiableAt (by simp))
    have heq : (Subtype.val : ↥(B.U α ⊓ B.U β) → M) ∘ toInter β α =
        (Subtype.val : ↥(B.U β) → M) ∘ (Subtype.val : ↥(V β α) → ↥(B.U β)) := rfl
    rw [heq, hR, mfderiv_opensVal, mfderiv_opensVal, mfderiv_opensVal] at hcomp
    ext v; exact (congrArg (fun L : E →L[ℝ] E ↦ L v) hcomp).symm
  let term (β α : B.ι) : MatDiffForm I ↥(B.U β) r 1 := fun i j ↦
    extendByZeroDiffForm (V β α) (ρU β α) (hsub β α)
      (matPullback (toInter β α) (htoInter β α)
        (-matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α))) i j)
  let A (β : B.ι) : MatDiffForm I ↥(B.U β) r 1 := ∑ α ∈ S, term β α
  have hterm_eval : ∀ (β α : B.ι) (x : ↥(B.U β)) (hx : x.1 ∈ B.U α) (a b : Fin r) (w : Fin 1 → E),
      term β α a b x w = -(ρ α x.1 * ∑ l : Fin r, B.g β α b l ⟨x.1, hx, x.2⟩ *
        extDeriv (DiffForm.ofSmoothFun (B.g β α a l)) ⟨x.1, hx, x.2⟩ w) := fun β α x hx a b w ↦ by
    have h1 := congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
      (extendByZeroDiffForm_apply_mem (V β α) (ρU β α) (hsub β α)
        (matPullback (toInter β α) (htoInter β α)
          (-matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α))) a b) ⟨x, hx⟩)
    have h2 : (matPullback (toInter β α) (htoInter β α)
        (-matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α))) a b) ⟨x, hx⟩ w =
        -(∑ l : Fin r, B.g β α b l ⟨x.1, hx, x.2⟩ *
          extDeriv (DiffForm.ofSmoothFun (B.g β α a l)) ⟨x.1, hx, x.2⟩ w) := by
      have hp := congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
        (pullbackForm_apply (toInter β α) (htoInter β α)
          ((-matSmulRight (matDeriv (B.g β α)) (matTranspose (B.g β α))) a b) ⟨x, hx⟩)
      rw [hmf_toInter β α ⟨x, hx⟩] at hp
      refine hp.trans ?_
      change -(∑ l : Fin r, DiffForm.smulFun (B.g β α b l)
        (extDeriv (DiffForm.ofSmoothFun (B.g β α a l)))) ⟨x.1, hx, x.2⟩ w = _
      rw [diffForm_sum_eval]; rfl
    exact h1.trans (Eq.trans (congrArg (ρ α x.1 * ·) h2) (by ring))
  have hterm_zero : ∀ (β α : B.ι) (x : ↥(B.U β)) (hx : x.1 ∉ B.U α) (a b : Fin r) (w : Fin 1 → E),
      term β α a b x w = 0 := fun β α x hx a b w ↦
    congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
      (extendByZeroDiffForm_apply_notMem_tsupport (V β α) (ρU β α) (hsub β α) _ fun h ↦ hx (hsub β α h))
  have hterm_skew : ∀ β α, matIsSkew (term β α) := fun β α i j ↦ by
    ext x v; let w : Fin 1 → E := v
    by_cases hx : x.1 ∈ B.U α
    · have h0 := congrArg (fun η : DiffForm I ↥(B.U α ⊓ B.U β) 1 ↦ η ⟨x.1, hx, x.2⟩ w)
        (congrFun (congrFun (matDeriv_orth_transpose (B.g β α) (B.g_orth β α)) j) i)
      have horth : (∑ l : Fin r, B.g β α i l ⟨x.1, hx, x.2⟩ *
            extDeriv (DiffForm.ofSmoothFun (B.g β α j l)) ⟨x.1, hx, x.2⟩ w) +
          (∑ l : Fin r, B.g β α j l ⟨x.1, hx, x.2⟩ *
            extDeriv (DiffForm.ofSmoothFun (B.g β α i l)) ⟨x.1, hx, x.2⟩ w) = 0 := by
        change (∑ l : Fin r, DiffForm.smulFun (B.g β α i l) (extDeriv (DiffForm.ofSmoothFun (B.g β α j l))))
            ⟨x.1, hx, x.2⟩ w + (∑ l : Fin r, DiffForm.smulFun (B.g β α j l)
              (extDeriv (DiffForm.ofSmoothFun (B.g β α i l)))) ⟨x.1, hx, x.2⟩ w = 0 at h0
        rw [diffForm_sum_eval, diffForm_sum_eval] at h0; exact h0
      change term β α j i x w = -(term β α i j x w)
      rw [hterm_eval β α x hx j i w, hterm_eval β α x hx i j w]
      have : (∑ l, B.g β α i l ⟨x.1, hx, x.2⟩ * extDeriv (DiffForm.ofSmoothFun (B.g β α j l)) ⟨x.1, hx, x.2⟩ w) =
          -(∑ l, B.g β α j l ⟨x.1, hx, x.2⟩ * extDeriv (DiffForm.ofSmoothFun (B.g β α i l)) ⟨x.1, hx, x.2⟩ w) := by
        linarith
      rw [this]; ring
    · change term β α j i x w = -(term β α i j x w)
      rw [hterm_zero β α x hx j i w, hterm_zero β α x hx i j w, neg_zero]
  refine ⟨⟨B, A, fun β i j ↦ by
    simp only [A, Matrix.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ hterm_skew β α i j, fun γ β ↦ Matrix.ext fun i j ↦ ?_⟩, rfl⟩
  ext x v; let w : Fin 1 → E := v
  have hxβ : x.1 ∈ B.U β := x.2.1; have hxγ : x.1 ∈ B.U γ := x.2.2
  let xβ : ↥(B.U β) := ⟨x.1, hxβ⟩; let xγ : ↥(B.U γ) := ⟨x.1, hxγ⟩
  have hsum1 : ∑ α ∈ S, ρ α x.1 = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun α hα ↦ by
      rw [Finset.mem_coe, Finite.mem_toFinset]; exact ⟨x.1, hα⟩]
    exact ρ.sum_eq_one (mem_univ x.1)
  have hpt : ∀ α ∈ S, term γ α i j xγ w =
      (∑ m : Fin r, B.g γ β j m x * ∑ k : Fin r, B.g γ β i k x * term β α k m xβ w) -
      ρ α x.1 * (∑ k : Fin r, B.g γ β j k x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w) := fun α _ ↦ by
    by_cases hα : x.1 ∈ B.U α
    · let xαβ : ↥(B.U α ⊓ B.U β) := ⟨x.1, hα, hxβ⟩
      let xαγ : ↥(B.U α ⊓ B.U γ) := ⟨x.1, hα, hxγ⟩
      let W : Opens M := B.U α ⊓ (B.U β ⊓ B.U γ)
      let j1 : W → ↥(B.U α ⊓ B.U β) := fun z ↦ ⟨z.1, z.2.1, z.2.2.1⟩
      let j2 : W → ↥(B.U β ⊓ B.U γ) := fun z ↦ ⟨z.1, z.2.2.1, z.2.2.2⟩
      let j3 : W → ↥(B.U α ⊓ B.U γ) := fun z ↦ ⟨z.1, z.2.1, z.2.2.2⟩
      have hj1 : ContMDiff I I ∞ j1 := (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal W)
      have hj2 : ContMDiff I I ∞ j2 := (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal W)
      have hj3 : ContMDiff I I ∞ j3 := (ContMDiff.subtypeVal_comp_iff _ _).mp (contMDiff_opensVal W)
      let xW : W := ⟨x.1, hα, hxβ, hxγ⟩
      have hcoe : ∀ (f : Fin r → C^∞⟮I, ↥W; 𝓘(ℝ), ℝ⟯) (z : W), (∑ k, f k) z = ∑ k, f k z := fun f z ↦ by
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hcoc : ∀ a b, matPullbackFun j3 hj3 (B.g γ α) a b =
          ∑ k : Fin r, matPullbackFun j2 hj2 (B.g γ β) a k * matPullbackFun j1 hj1 (B.g β α) k b := fun a b ↦ by
        ext z; rw [hcoe]
        change B.g γ α a b ⟨z.1, z.2.1, z.2.2.2⟩ =
          ∑ k : Fin r, B.g γ β a k ⟨z.1, z.2.2.1, z.2.2.2⟩ * B.g β α k b ⟨z.1, z.2.1, z.2.2.1⟩
        simpa [matEval, Matrix.mul_apply] using (congrFun (congrFun (B.g_cocycle γ β α z.1 z.2.1 z.2.2.1 z.2.2.2) a) b).symm
      have hd_pb : ∀ {U' : Opens M} (f : W → U') (hf : ContMDiff I I ∞ f) (hval : Subtype.val ∘ f = Subtype.val)
          (G : MatSmoothFun I U' r) (a b : Fin r),
          extDeriv (DiffForm.ofSmoothFun (matPullbackFun f hf G a b)) xW w =
            extDeriv (DiffForm.ofSmoothFun (G a b)) (f xW) w := fun f hf hval G a b ↦ by
        have hp := congrArg (fun M ↦ M a b xW w) (matPullback_matDeriv f hf G)
        have hp2 := congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
          (pullbackForm_apply f hf (extDeriv (DiffForm.ofSmoothFun (G a b))) xW)
        rw [mfderiv_opens_of_val f hf hval xW] at hp2; exact hp.symm.trans hp2
      have hdcoc : ∀ a b, extDeriv (DiffForm.ofSmoothFun (B.g γ α a b)) xαγ w =
          ∑ k : Fin r, (B.g β α k b xαβ * extDeriv (DiffForm.ofSmoothFun (B.g γ β a k)) x w +
            B.g γ β a k x * extDeriv (DiffForm.ofSmoothFun (B.g β α k b)) xαβ w) := fun a b ↦ by
        have hsum_d : extDeriv (DiffForm.ofSmoothFun (matPullbackFun j3 hj3 (B.g γ α) a b)) =
            ∑ k : Fin r, extDeriv (DiffForm.ofSmoothFun
              (matPullbackFun j2 hj2 (B.g γ β) a k * matPullbackFun j1 hj1 (B.g β α) k b)) := by
          rw [← extDeriv_sum]; congr 1; ext z u; simp [hcoc, DiffForm.ofSmoothFun, diffForm_sum_apply, hcoe]
        simp_rw [extDeriv_ofSmoothFun_mul] at hsum_d
        have hR := congrArg (fun η : DiffForm I W 1 ↦ η xW w) hsum_d
        rw [diffForm_sum_eval] at hR
        rw [← hd_pb j3 hj3 rfl (B.g γ α) a b, hR]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change B.g β α k b xαβ * extDeriv (DiffForm.ofSmoothFun (matPullbackFun j2 hj2 (B.g γ β) a k)) xW w +
          B.g γ β a k x * extDeriv (DiffForm.ofSmoothFun (matPullbackFun j1 hj1 (B.g β α) k b)) xW w = _
        rw [hd_pb j2 hj2 rfl (B.g γ β) a k, hd_pb j1 hj1 rfl (B.g β α) k b]
      have htr : ∑ l : Fin r, B.g γ α j l xαγ * extDeriv (DiffForm.ofSmoothFun (B.g γ α i l)) xαγ w =
          ∑ k : Fin r, B.g γ β j k x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w +
          ∑ m : Fin r, ∑ k : Fin r, B.g γ β j m x * (B.g γ β i k x *
            (∑ l : Fin r, B.g β α m l xαβ * extDeriv (DiffForm.ofSmoothFun (B.g β α k l)) xαβ w)) := by
        have hgj : ∀ l, B.g γ α j l xαγ = ∑ m, B.g γ β j m x * B.g β α m l xαβ := fun l ↦ by
          simpa [matEval, Matrix.mul_apply] using (congrFun (congrFun (B.g_cocycle γ β α x.1 hα hxβ hxγ) j) l).symm
        simp_rw [hgj, hdcoc, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
        congr 1
        · calc ∑ l, ∑ k, ∑ m, B.g γ β j m x * B.g β α m l xαβ *
                (B.g β α k l xαβ * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w)
              = ∑ k, ∑ m, (∑ l, B.g β α m l xαβ * B.g β α k l xαβ) *
                  (B.g γ β j m x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w) := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
            _ = ∑ k, ∑ m, (if m = k then (1 : ℝ) else 0) *
                  (B.g γ β j m x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w) := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
                have h : (∑ l, B.g β α m l xαβ * B.g β α k l xαβ) = if m = k then 1 else 0 := by
                  simpa [matEval, Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (B.g_orth β α xαβ).2 m) k
                rw [h]
            _ = ∑ k, B.g γ β j k x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w := by simp
        · calc ∑ l, ∑ k, ∑ m, B.g γ β j m x * B.g β α m l xαβ *
                (B.g γ β i k x * extDeriv (DiffForm.ofSmoothFun (B.g β α k l)) xαβ w)
              = ∑ m, ∑ k, ∑ l, B.g γ β j m x * (B.g γ β i k x *
                  (B.g β α m l xαβ * extDeriv (DiffForm.ofSmoothFun (B.g β α k l)) xαβ w)) := by
                rw [Finset.sum_comm]; refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
                  Finset.sum_congr rfl fun l _ ↦ by ring
            _ = _ := Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hterm_eval γ α xγ hα i j w]
      have hsum_b : (∑ m : Fin r, B.g γ β j m x * ∑ k : Fin r, B.g γ β i k x * term β α k m xβ w) =
          -(ρ α x.1 * ∑ m : Fin r, ∑ k : Fin r, B.g γ β j m x * (B.g γ β i k x *
            ∑ l : Fin r, B.g β α m l xαβ * extDeriv (DiffForm.ofSmoothFun (B.g β α k l)) xαβ w)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hterm_eval β α xβ hα k m w]; ring
      rw [hsum_b]
      change -(ρ α x.1 * ∑ l, B.g γ α j l xαγ * extDeriv (DiffForm.ofSmoothFun (B.g γ α i l)) xαγ w) = _
      rw [htr]; ring
    · have h0 : ρ α x.1 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hα (hρ α h)
      have hzb : ∀ k m, term β α k m xβ w = 0 := fun k m ↦ hterm_zero β α xβ hα k m w
      rw [hterm_zero γ α xγ hα i j w, h0, zero_mul, sub_zero]; simp [hzb]
  have hmat_sum : ∀ {δ : B.ι} (s : Finset B.ι) (a b : Fin r) (y : B.U δ),
      ((∑ α ∈ s, term δ α) a b) y w = ∑ α ∈ s, (term δ α a b) y w := fun {δ} s a b y ↦ by
    induction s using Finset.induction_on with
    | empty => rfl | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc]; exact congrArg (_ + ·) ih
  have hL : matPullback (opensInterR (B.U β) (B.U γ)) (contMDiff_opensInterR _ _) (A γ) i j x w =
      ∑ α ∈ S, term γ α i j xγ w :=
    (congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
      (pullbackForm_opensInterR_eq _ (A γ i j) x)).trans (hmat_sum S i j xγ)
  have hR1 : matSmulRight (matSmulLeft (B.g γ β)
      (matPullback (opensInterL (B.U β) (B.U γ)) (contMDiff_opensInterL _ _) (A β)))
      (matTranspose (B.g γ β)) i j x w =
      ∑ α ∈ S, ∑ m : Fin r, B.g γ β j m x * ∑ k : Fin r, B.g γ β i k x * term β α k m xβ w := by
    have h1 : matSmulRight (matSmulLeft (B.g γ β)
        (matPullback (opensInterL (B.U β) (B.U γ)) (contMDiff_opensInterL _ _) (A β)))
        (matTranspose (B.g γ β)) i j x w =
        ∑ m : Fin r, B.g γ β j m x * ∑ k : Fin r, B.g γ β i k x * (A β k m xβ w) := by
      change (∑ m : Fin r, DiffForm.smulFun (B.g γ β j m) (∑ k : Fin r, DiffForm.smulFun (B.g γ β i k)
        (pullbackForm (opensInterL (B.U β) (B.U γ)) (contMDiff_opensInterL _ _) (A β k m)))) x w = _
      rw [diffForm_sum_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      change B.g γ β j m x * (∑ k : Fin r, DiffForm.smulFun (B.g γ β i k)
        (pullbackForm (opensInterL (B.U β) (B.U γ)) (contMDiff_opensInterL _ _) (A β k m))) x w = _
      rw [diffForm_sum_apply]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact congrArg (B.g γ β i k x * ·) (congrArg (fun φ : ContinuousAlternatingMap ℝ E ℝ (Fin 1) ↦ φ w)
        (pullbackForm_opensInterL_eq _ (A β k m) x))
    rw [h1]
    have h2 : (∑ m : Fin r, B.g γ β j m x * ∑ k : Fin r, B.g γ β i k x * A β k m xβ w) =
        ∑ m : Fin r, ∑ k : Fin r, ∑ α ∈ S, B.g γ β j m x * (B.g γ β i k x * term β α k m xβ w) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hmat_sum S k m xβ, Finset.mul_sum, Finset.mul_sum]
    rw [h2]
    calc ∑ m : Fin r, ∑ k : Fin r, ∑ α ∈ S, B.g γ β j m x * (B.g γ β i k x * term β α k m xβ w)
        = ∑ m : Fin r, ∑ α ∈ S, ∑ k : Fin r, B.g γ β j m x * (B.g γ β i k x * term β α k m xβ w) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ = ∑ α ∈ S, ∑ m : Fin r, ∑ k : Fin r, B.g γ β j m x * (B.g γ β i k x * term β α k m xβ w) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
  have hR2 : matSmulRight (matDeriv (B.g γ β)) (matTranspose (B.g γ β)) i j x w =
      ∑ k : Fin r, B.g γ β j k x * extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)) x w := by
    change (∑ k : Fin r, DiffForm.smulFun (B.g γ β j k) (extDeriv (DiffForm.ofSmoothFun (B.g γ β i k)))) x w = _
    rw [diffForm_sum_apply]; rfl
  change matPullback (opensInterR (B.U β) (B.U γ)) (contMDiff_opensInterR _ _) (A γ) i j x w =
    matSmulRight (matSmulLeft (B.g γ β)
      (matPullback (opensInterL (B.U β) (B.U γ)) (contMDiff_opensInterL _ _) (A β)))
      (matTranspose (B.g γ β)) i j x w -
    matSmulRight (matDeriv (B.g γ β)) (matTranspose (B.g γ β)) i j x w
  rw [hL, Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← hR1, ← Finset.sum_mul, hsum1, one_mul, hR2]

end AtlasConnectionExistence

/-! ### 2. Smooth Gram–Schmidt Orthonormalization in `ℝ^N` -/

section SmoothGramSchmidt

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {N : ℕ}

private lemma contMDiff_normalize {v : X → EuclideanSpace ℝ (Fin N)}
    (hv : ContMDiff I (𝓡 N) ∞ v) (hne : ∀ x, v x ≠ 0) :
    ContMDiff I (𝓡 N) ∞ (fun x ↦ (‖v x‖⁻¹ : ℝ) • v x) := by
  have hnorm_sq : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖v x‖ ^ 2) := by
    have heq : (fun x ↦ ‖v x‖ ^ 2) = fun x ↦ ∑ a : Fin N, (v x a) ^ 2 := funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs]
    rw [heq]; exact ContMDiff.sum fun a _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hv).pow 2
  have hnorm : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖v x‖) := fun x ↦
    ((Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne x)))).contMDiffAt.comp x (hnorm_sq x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (v y))).symm)
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (‖v x‖⁻¹ : ℝ)) := fun x ↦
    ((contDiffAt_inv ℝ (norm_ne_zero_iff.mpr (hne x))).contMDiffAt).comp x (hnorm x)
  exact hinv.smul hv

private lemma contMDiff_inner_euclid {u v : X → EuclideanSpace ℝ (Fin N)}
    (hu : ContMDiff I (𝓡 N) ∞ u) (hv : ContMDiff I (𝓡 N) ∞ v) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (u x) (v x)) := by
  have heq : (fun x ↦ inner ℝ (u x) (v x)) = fun x ↦ ∑ a : Fin N, v x a * u x a := funext fun x ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [heq]
  exact ContMDiff.sum fun a _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hv).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hu)

private lemma smooth_gram_schmidt {d : ℕ} (w : Fin d → X → EuclideanSpace ℝ (Fin N))
    (hw_smooth : ∀ i, ContMDiff I (𝓡 N) ∞ (w i)) (hw_indep : ∀ x, LinearIndependent ℝ (fun i ↦ w i x)) :
    ∀ k (hk : k ≤ d), ∃ e : Fin k → X → EuclideanSpace ℝ (Fin N),
      (∀ i, ContMDiff I (𝓡 N) ∞ (e i)) ∧ (∀ x i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) ∧
      (∀ x, Submodule.span ℝ (Set.range (fun i : Fin k ↦ e i x)) =
        Submodule.span ℝ (Set.range (fun i : Fin k ↦ w ⟨i.1, lt_of_lt_of_le i.2 hk⟩ x)))
  | 0, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun _ i ↦ i.elim0, fun _ ↦ by simp [Set.range_eq_empty]⟩
  | k + 1, hk => by
    obtain ⟨ePrev, hPrev_sm, hPrev_orth, hPrev_span⟩ := smooth_gram_schmidt w hw_smooth hw_indep k (Nat.le_of_succ_le hk)
    let wk : X → EuclideanSpace ℝ (Fin N) := w ⟨k, hk⟩
    let u : X → EuclideanSpace ℝ (Fin N) := fun x ↦ wk x - ∑ j : Fin k, inner ℝ (wk x) (ePrev j x) • ePrev j x
    have hu_sm : ContMDiff I (𝓡 N) ∞ u := (hw_smooth ⟨k, hk⟩).sub (ContMDiff.sum fun j _ ↦
      (contMDiff_inner_euclid (hw_smooth ⟨k, hk⟩) (hPrev_sm j)).smul (hPrev_sm j))
    have hu_ne : ∀ x, u x ≠ 0 := fun x h0 ↦ by
      have hwk_mem : wk x ∈ Submodule.span ℝ (Set.range (fun j : Fin k ↦ ePrev j x)) := by
        rw [sub_eq_zero.mp h0]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hPrev_span x] at hwk_mem
      have hnot : (⟨k, hk⟩ : Fin d) ∉ Set.range (fun j : Fin k ↦ (⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩ : Fin d)) := by
        rintro ⟨j, hj⟩; exact (Nat.ne_of_lt j.2) (congrArg Fin.val hj)
      exact (hw_indep x).notMem_span_image hnot (by rwa [← Set.range_comp])
    let ek : X → EuclideanSpace ℝ (Fin N) := fun x ↦ (‖u x‖⁻¹ : ℝ) • u x
    have hek_orth : ∀ x (j : Fin k), inner ℝ (ek x) (ePrev j x) = 0 := fun x j ↦ by
      simp [ek, real_inner_smul_left, u, inner_sub_left, sum_inner, hPrev_orth x]
    have hek_norm : ∀ x, inner ℝ (ek x) (ek x) = 1 := fun x ↦ by
      rw [real_inner_self_eq_norm_sq, show ‖ek x‖ = 1 by
        simp only [ek, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne x)), one_pow]
    let e : Fin (k + 1) → X → EuclideanSpace ℝ (Fin N) := Fin.snoc ePrev ek
    refine ⟨e, fun i ↦ Fin.lastCases (by simpa [e] using contMDiff_normalize hu_sm hu_ne)
      (fun i' ↦ by simpa [e] using hPrev_sm i') i, fun x i j ↦ ?_, fun x ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa [e] using hek_norm x
      · simp [e, hek_orth x j', (Fin.castSucc_lt_last j').ne']
      · rw [real_inner_comm]; simp [e, hek_orth x i', (Fin.castSucc_lt_last i').ne]
      · simp [e, hPrev_orth x i' j']
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hprev_sub : ∀ j : Fin k, ePrev j x ∈ Submodule.span ℝ (Set.range (fun a : Fin (k + 1) ↦ w ⟨a.1, lt_of_lt_of_le a.2 hk⟩ x)) := fun j ↦ by
          have hmem : ePrev j x ∈ Submodule.span ℝ (Set.range (fun a : Fin k ↦ ePrev a x)) := Submodule.subset_span ⟨j, rfl⟩
          rw [hPrev_span x] at hmem
          exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.castSucc, rfl⟩) hmem
        refine Fin.lastCases ?_ (fun i' ↦ by simpa [e] using hprev_sub i') i
        simp only [e, Fin.snoc_last, ek, u]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨Fin.last k, rfl⟩)
          (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hprev_sub j)))
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · have hwk_eq : wk x = ‖u x‖ • ek x + ∑ j : Fin k, inner ℝ (wk x) (ePrev j x) • ePrev j x := by
            simp only [ek, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu_ne x)), one_smul, u]; abel
          change wk x ∈ _; rw [hwk_eq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last k, by simp [e]⟩))
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.castSucc, by simp [e]⟩))
        · have hmem : w ⟨i'.1, lt_of_lt_of_le i'.2 (Nat.le_of_succ_le hk)⟩ x ∈
              Submodule.span ℝ (Set.range (fun a : Fin k ↦ ePrev a x)) := by
            rw [hPrev_span x]; exact Submodule.subset_span ⟨i', rfl⟩
          exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨a.castSucc, by simp [e]⟩) hmem

end SmoothGramSchmidt

/-! ### 3. Existence of a Smooth Orthogonal Connection on `TM` -/

section TangentBundleExistence

private lemma eq_sum_inner_of_orthonormal_span {d N : ℕ} {e : Fin d → EuclideanSpace ℝ (Fin N)}
    (horth : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    {v : EuclideanSpace ℝ (Fin N)} (hv : v ∈ Submodule.span ℝ (Set.range e)) :
    v = ∑ j : Fin d, inner ℝ (e j) v • e j := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
  rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • e i) (fun _ ↦ zero_smul _ _)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_sum]; simp [inner_smul_right, horth]

/-- **Existence of a Smooth Orthogonal Connection on `TM`:** Every compact Hausdorff smooth
boundaryless `d`-manifold `M` admits a `SmoothOrthogonalConnection d M` (with smooth local
orthonormal coframes trivializing `T^* M`). -/
theorem exists_smoothOrthogonalConnection
    (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    [BoundarylessManifold (𝓡 d) M] :
    Nonempty (SmoothOrthogonalConnection d M) := by
  obtain ⟨N, f, hf_sm, _, hf_imm⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 d) (M := M)
  let df (x : M) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) := mfderiv (𝓡 d) (𝓡 N) f x
  let ι := {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d)) // c ∈ atlas _ M}
  let U : ι → Opens M := fun α ↦ ⟨α.1.source, α.1.open_source⟩
  have hcov : ∀ x : M, ∃ α : ι, x ∈ U α := fun x ↦ ⟨⟨chartAt _ x, chart_mem_atlas _ x⟩, mem_chart_source _ x⟩
  have hframe : ∀ α : ι, ∃ e : Fin d → ↥(U α) → EuclideanSpace ℝ (Fin N),
      (∀ i, ContMDiff (𝓡 d) (𝓡 N) ∞ (e i)) ∧ (∀ x i j, inner ℝ (e i x) (e j x) = if i = j then 1 else 0) ∧
      (∀ x, Submodule.span ℝ (Set.range (fun i ↦ e i x)) = LinearMap.range (df x.1).toLinearMap) := by
    intro α
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin N) := f ∘ α.1.symm
    have hF_sm : ContDiffOn ℝ ∞ F α.1.target := by
      have h1 := (contMDiffOn_iff_of_mem_maximalAtlas' (subset_maximalAtlas α.2)
        (subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin N))))
        Subset.rfl (fun _ _ ↦ mem_univ _)).mp (hf_sm.contMDiffOn (s := α.1.source))
      simpa [F, chartAt_self_eq, α.1.image_source_eq_target] using h1
    let φ : ↥(U α) → EuclideanSpace ℝ (Fin d) := fun x ↦ α.1 x.1
    have hφ_sm : ContMDiff (𝓡 d) (𝓡 d) ∞ φ := by
      have hα_sm : ContMDiffOn (𝓡 d) (𝓡 d) ∞ α.1 α.1.source := by
        rw [contMDiffOn_iff_of_mem_maximalAtlas' (subset_maximalAtlas α.2)
          (subset_maximalAtlas (chart_mem_atlas _ (0 : EuclideanSpace ℝ (Fin d)))) Subset.rfl (fun _ _ ↦ mem_univ _)]
        have himg : (α.1.extend (𝓡 d)) '' α.1.source = α.1.target := by
          simpa [OpenPartialHomeomorph.extend_coe] using α.1.image_source_eq_target
        rw [himg]
        exact (contDiffOn_id (𝕜 := ℝ) (s := α.1.target)).congr fun y hy ↦ by simpa [chartAt_self_eq] using α.1.right_inv hy
      exact hα_sm.comp_contMDiff (contMDiff_opensVal (U α)) (fun z ↦ z.2)
    let w : Fin d → ↥(U α) → EuclideanSpace ℝ (Fin N) := fun i x ↦
      fderiv ℝ F (φ x) ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i)
    have hw_sm : ∀ i, ContMDiff (𝓡 d) (𝓡 N) ∞ (w i) := fun i x ↦ by
      have hfd_sm : ContDiffOn ℝ ∞ (fderiv ℝ F) α.1.target := hF_sm.fderiv_of_isOpen α.1.open_target (by simp)
      have hcomp := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N))
        ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis i)).contDiff.contDiffOn.comp hfd_sm (fun _ _ ↦ mem_univ _)
      exact ((hcomp (φ x) (α.1.map_source x.2)).contDiffAt
        (α.1.open_target.mem_nhds (α.1.map_source x.2))).contMDiffAt.comp x (hφ_sm x)
    have hcd_bij : ∀ x : ↥(U α), ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
        Function.Bijective L ∧ fderiv ℝ F (φ x) = (df x.1).comp L := fun x ↦ by
      let e₂ := chartAt (EuclideanSpace ℝ (Fin d)) x.1; let τ₁ := α.1.symm.trans e₂; let τ₂ := e₂.symm.trans α.1
      have hsrc₁ : φ x ∈ τ₁.source := ⟨α.1.map_source x.2, by
        change α.1.symm (α.1 x.1) ∈ e₂.source; rw [α.1.left_inv x.2]; exact mem_chart_source _ x.1⟩
      have hsrc₂ : e₂ x.1 ∈ τ₂.source := ⟨e₂.map_source (mem_chart_source _ x.1), by
        change e₂.symm (e₂ x.1) ∈ α.1.source; rw [e₂.left_inv (mem_chart_source _ x.1)]; exact x.2⟩
      have hτ₁_val : τ₁ (φ x) = e₂ x.1 := by change e₂ (α.1.symm (α.1 x.1)) = e₂ x.1; rw [α.1.left_inv x.2]
      have hτ₂_val : τ₂ (e₂ x.1) = φ x := by change α.1 (e₂.symm (e₂ x.1)) = α.1 x.1; rw [e₂.left_inv (mem_chart_source _ x.1)]
      have hτ₁_sm : ContDiffOn ℝ ∞ τ₁ τ₁.source := by
        simpa [τ₁, ModelWithCorners.extendCoordChange] using
          (𝓡 d).contDiffOn_extendCoordChange (subset_maximalAtlas α.2) (subset_maximalAtlas (chart_mem_atlas _ x.1))
      have hτ₂_sm : ContDiffOn ℝ ∞ τ₂ τ₂.source := by
        simpa [τ₂, ModelWithCorners.extendCoordChange] using
          (𝓡 d).contDiffOn_extendCoordChange (subset_maximalAtlas (chart_mem_atlas _ x.1)) (subset_maximalAtlas α.2)
      have hτ₁_diff : HasFDerivAt τ₁ (fderiv ℝ τ₁ (φ x)) (φ x) :=
        ((hτ₁_sm.differentiableOn (by simp) _ hsrc₁).differentiableAt (τ₁.open_source.mem_nhds hsrc₁)).hasFDerivAt
      have hτ₂_diff : HasFDerivAt τ₂ (fderiv ℝ τ₂ (e₂ x.1)) (e₂ x.1) :=
        ((hτ₂_sm.differentiableOn (by simp) _ hsrc₂).differentiableAt (τ₂.open_source.mem_nhds hsrc₂)).hasFDerivAt
      have hL_ev : (τ₂ ∘ τ₁) =ᶠ[𝓝 (φ x)] id := by
        filter_upwards [τ₁.open_source.mem_nhds hsrc₁] with z hz
        have hz1 : z ∈ α.1.target := hz.1; have hz2 : α.1.symm z ∈ e₂.source := hz.2
        change α.1 (e₂.symm (e₂ (α.1.symm z))) = z; rw [e₂.left_inv hz2, α.1.right_inv hz1]
      have hR_ev : (τ₁ ∘ τ₂) =ᶠ[𝓝 (e₂ x.1)] id := by
        filter_upwards [τ₂.open_source.mem_nhds hsrc₂] with z hz
        have hz1 : z ∈ e₂.target := hz.1; have hz2 : e₂.symm z ∈ α.1.source := hz.2
        change e₂ (α.1.symm (α.1 (e₂.symm z))) = z; rw [α.1.left_inv hz2, e₂.right_inv hz1]
      have hcompL : (fderiv ℝ τ₂ (e₂ x.1)).comp (fderiv ℝ τ₁ (φ x)) = ContinuousLinearMap.id ℝ _ := by
        have h := ((hτ₁_val.symm ▸ hτ₂_diff).comp (φ x) hτ₁_diff).unique ((hasFDerivAt_id (φ x)).congr_of_eventuallyEq hL_ev)
        rwa [hτ₁_val] at h
      have hcompR : (fderiv ℝ τ₁ (φ x)).comp (fderiv ℝ τ₂ (e₂ x.1)) = ContinuousLinearMap.id ℝ _ := by
        have h := ((hτ₂_val.symm ▸ hτ₁_diff).comp (e₂ x.1) hτ₂_diff).unique ((hasFDerivAt_id (e₂ x.1)).congr_of_eventuallyEq hR_ev)
        rwa [hτ₂_val] at h
      refine ⟨fderiv ℝ τ₁ (φ x),
        ⟨Function.LeftInverse.injective fun v ↦ congrArg (· v) hcompL,
          Function.RightInverse.surjective fun v ↦ congrArg (· v) hcompR⟩, ?_⟩
      have hmd : MDifferentiableAt (𝓡 d) (𝓡 N) f x.1 := (hf_sm x.1).mdifferentiableAt (by simp)
      have hmf : df x.1 = fderiv ℝ (f ∘ e₂.symm) (e₂ x.1) := ContinuousLinearMap.ext fun v ↦ by
        change (if MDifferentiableAt (𝓡 d) (𝓡 N) f x.1 then
          fderivWithin ℝ (writtenInExtChartAt (𝓡 d) (𝓡 N) x.1 f) (Set.range (𝓡 d)) (extChartAt (𝓡 d) x.1 x.1) else 0) v = _
        rw [if_pos hmd, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]; rfl
      have hf2_diff : HasFDerivAt (f ∘ e₂.symm) (fderiv ℝ (f ∘ e₂.symm) (e₂ x.1)) (e₂ x.1) := by
        have h1 := hmd.differentiableWithinAt_writtenInExtChartAt
        rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at h1; exact h1.hasFDerivAt
      have hF_ev : ((f ∘ e₂.symm) ∘ τ₁) =ᶠ[𝓝 (φ x)] F := by
        filter_upwards [τ₁.open_source.mem_nhds hsrc₁] with z hz
        have hz2 : α.1.symm z ∈ e₂.source := hz.2
        change f (e₂.symm (e₂ (α.1.symm z))) = f (α.1.symm z); rw [e₂.left_inv hz2]
      have hF_has : HasFDerivAt F ((fderiv ℝ (f ∘ e₂.symm) (e₂ x.1)).comp (fderiv ℝ τ₁ (φ x))) (φ x) := by
        have h := ((hτ₁_val.symm ▸ hf2_diff).comp (φ x) hτ₁_diff).congr_of_eventuallyEq hF_ev.symm; rwa [hτ₁_val] at h
      rw [hF_has.fderiv, hmf]
    have hw_indep : ∀ x : ↥(U α), LinearIndependent ℝ (fun i ↦ w i x) := fun x ↦ by
      obtain ⟨L, hL_bij, hL_eq⟩ := hcd_bij x
      exact (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.map'
        (fderiv ℝ F (φ x)).toLinearMap (LinearMap.ker_eq_bot.mpr (by rw [hL_eq]; exact (hf_imm x.1).comp hL_bij.1))
    obtain ⟨e, he_sm, he_orth, he_span⟩ := smooth_gram_schmidt w hw_sm hw_indep d le_rfl
    refine ⟨e, he_sm, he_orth, fun x ↦ ?_⟩
    rw [he_span x]
    have hrange_w : Submodule.span ℝ (Set.range (fun i : Fin d ↦ w i x)) = LinearMap.range (fderiv ℝ F (φ x)).toLinearMap := by
      have hmap := Submodule.map_span (fderiv ℝ F (φ x)).toLinearMap (Set.range (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)
      rw [← Set.range_comp, (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.span_eq, Submodule.map_top] at hmap; exact hmap.symm
    obtain ⟨L, hL_bij, hL_eq⟩ := hcd_bij x
    refine hrange_w.trans ?_; rw [hL_eq]; ext u; simp only [LinearMap.mem_range]; constructor
    · rintro ⟨v, rfl⟩; exact ⟨L v, rfl⟩
    · rintro ⟨v, rfl⟩; obtain ⟨y, rfl⟩ := hL_bij.2 v; exact ⟨y, rfl⟩
  choose e he_sm he_orth he_span using hframe
  let g (β α : ι) : MatSmoothFun (𝓡 d) ↥(U α ⊓ U β) d := fun i j ↦
    ⟨fun x ↦ inner ℝ (e β i ⟨x.1, x.2.2⟩) (e α j ⟨x.1, x.2.1⟩),
      contMDiff_inner_euclid ((he_sm β i).comp (contMDiff_opensInterR _ _)) ((he_sm α j).comp (contMDiff_opensInterL _ _))⟩
  have hparseval : ∀ (α : ι) (x : M) (hα : x ∈ U α) (v : EuclideanSpace ℝ (Fin N)),
      v ∈ LinearMap.range (df x).toLinearMap → v = ∑ k : Fin d, inner ℝ (e α k ⟨x, hα⟩) v • e α k ⟨x, hα⟩ :=
    fun α x hα v hv ↦ eq_sum_inner_of_orthonormal_span (he_orth α ⟨x, hα⟩) (he_span α ⟨x, hα⟩ ▸ hv)
  have he_mem : ∀ (α : ι) (x : ↥(U α)) (i : Fin d), e α i x ∈ LinearMap.range (df x.1).toLinearMap :=
    fun α x i ↦ he_span α x ▸ Submodule.subset_span ⟨i, rfl⟩
  let B : SmoothOrthogonalBundleAtlas (𝓡 d) M d :=
    { ι := ι, U := U, covers := hcov, g := g
      g_orth := fun β α x ↦ by
        have hxα : x.1 ∈ U α := x.2.1; have hxβ : x.1 ∈ U β := x.2.2
        constructor <;> ext i j
        · have h2 := congrArg (fun u ↦ inner ℝ (e α i ⟨x.1, hxα⟩) u) (hparseval β x.1 hxβ (e α j ⟨x.1, hxα⟩) (he_mem α ⟨x.1, hxα⟩ j))
          rw [inner_sum] at h2; simp only [inner_smul_right] at h2
          change ∑ k : Fin d, inner ℝ (e β k ⟨x.1, hxβ⟩) (e α i ⟨x.1, hxα⟩) * inner ℝ (e β k ⟨x.1, hxβ⟩) (e α j ⟨x.1, hxα⟩) = if i = j then 1 else 0
          rw [← he_orth α ⟨x.1, hxα⟩ i j, h2]; exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (e α i _)]; ring
        · have h2 := congrArg (fun u ↦ inner ℝ (e β i ⟨x.1, hxβ⟩) u) (hparseval α x.1 hxα (e β j ⟨x.1, hxβ⟩) (he_mem β ⟨x.1, hxβ⟩ j))
          rw [inner_sum] at h2; simp only [inner_smul_right] at h2
          change ∑ k : Fin d, inner ℝ (e β i ⟨x.1, hxβ⟩) (e α k ⟨x.1, hxα⟩) * inner ℝ (e β j ⟨x.1, hxβ⟩) (e α k ⟨x.1, hxα⟩) = if i = j then 1 else 0
          rw [← he_orth β ⟨x.1, hxβ⟩ i j, h2]; exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (e β j _)]; ring
      g_self := fun α x ↦ Matrix.ext fun i j ↦ he_orth α ⟨x.1, x.2.1⟩ i j
      g_cocycle := fun γ β α x hα hβ hγ ↦ Matrix.ext fun i j ↦ by
        have h2 := congrArg (fun u ↦ inner ℝ (e γ i ⟨x, hγ⟩) u) (hparseval β x hβ (e α j ⟨x, hα⟩) (he_mem α ⟨x, hα⟩ j))
        rw [inner_sum] at h2; simp only [inner_smul_right] at h2
        change ∑ k : Fin d, inner ℝ (e γ i ⟨x, hγ⟩) (e β k ⟨x, hβ⟩) * inner ℝ (e β k ⟨x, hβ⟩) (e α j ⟨x, hα⟩) = inner ℝ (e γ i ⟨x, hγ⟩) (e α j ⟨x, hα⟩)
        rw [h2]; exact Finset.sum_congr rfl fun k _ ↦ by ring }
  obtain ⟨C, hC_atlas⟩ := exists_connection_of_atlas B
  let θ_B (α : ι) (i : Fin d) : DiffForm (𝓡 d) ↥(U α) 1 :=
    ∑ a : Fin N, DiffForm.smulFun
      ⟨fun x ↦ e α i x a, (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp (he_sm α i)⟩
      (pullbackForm (f ∘ (Subtype.val : U α → M)) (hf_sm.comp (contMDiff_opensVal (U α))) (coordOneForm a))
  have hθ_apply : ∀ (α : ι) (i : Fin d) (x : ↥(U α)) (v : EuclideanSpace ℝ (Fin d)),
      θ_B α i x (fun _ ↦ v) = inner ℝ (e α i x) (df x.1 v) := fun α i x v ↦ by
    rw [diffForm_sum_eval, EuclideanSpace.inner_eq_star_dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcomp := mfderiv_comp (I := 𝓡 d) (I' := 𝓡 d) (I'' := 𝓡 N) x
      ((hf_sm x.1).mdifferentiableAt (by simp)) ((contMDiff_opensVal (U α) x).mdifferentiableAt (by simp))
    rw [mfderiv_opensVal] at hcomp
    let dcomp : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      mfderiv (𝓡 d) (𝓡 N) (f ∘ (Subtype.val : U α → M)) x
    have hcomp_v : dcomp v = df x.1 v := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N) ↦ L v) hcomp
    change e α i x a * (dcomp v) a = (df x.1 v) a * e α i x a; rw [hcomp_v]; ring
  have hθ_bij : ∀ (α : ι) (x : ↥(U α)),
      Function.Bijective (fun v : TangentSpace (𝓡 d) x.1 ↦ WithLp.toLp 2 (fun i : Fin d ↦ θ_B α i x (fun _ ↦ v))) := fun α x ↦ by
    refine ⟨fun v₁ v₂ hv ↦ ?_, fun u ↦ ?_⟩
    · let w₁ : EuclideanSpace ℝ (Fin d) := v₁; let w₂ : EuclideanSpace ℝ (Fin d) := v₂
      have hinner : ∀ i : Fin d, inner ℝ (e α i x) (df x.1 w₁) = inner ℝ (e α i x) (df x.1 w₂) := fun i ↦ by
        rw [← hθ_apply α i x w₁, ← hθ_apply α i x w₂]; exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) hv
      exact hf_imm x.1 (show df x.1 w₁ = df x.1 w₂ by
        rw [hparseval α x.1 x.2 (df x.1 w₁) ⟨w₁, rfl⟩, hparseval α x.1 x.2 (df x.1 w₂) ⟨w₂, rfl⟩]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hinner k])
    · obtain ⟨v, hv⟩ : ∑ k : Fin d, u k • e α k x ∈ LinearMap.range (df x.1).toLinearMap :=
        Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (he_mem α x k)
      refine ⟨v, ?_⟩; ext i; change θ_B α i x (fun _ ↦ v) = u i
      rw [hθ_apply α i x v, show df x.1 v = ∑ k : Fin d, u k • e α k x from hv, inner_sum]; simp [inner_smul_right, he_orth α x]
  have hθ_trans : ∀ (β α : ι) (i : Fin d),
      pullbackForm (opensInterR (U α) (U β)) (contMDiff_opensInterR _ _) (θ_B β i) =
      ∑ j : Fin d, DiffForm.smulFun (g β α i j)
        (pullbackForm (opensInterL (U α) (U β)) (contMDiff_opensInterL _ _) (θ_B α j)) := fun β α i ↦ by
    ext x v; have hxα : x.1 ∈ U α := x.2.1; have hxβ : x.1 ∈ U β := x.2.2
    let w : EuclideanSpace ℝ (Fin d) := v 0
    have hv : v = fun _ ↦ w := funext fun a ↦ congrArg v (Subsingleton.elim a 0)
    rw [hv]
    have hL : (pullbackForm (opensInterR (U α) (U β)) (contMDiff_opensInterR _ _) (θ_B β i)) x (fun _ ↦ w) =
        θ_B β i ⟨x.1, hxβ⟩ (fun _ ↦ w) :=
      congrArg (fun φ : ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin d)) ℝ (Fin 1) ↦ φ (fun _ ↦ w))
        (pullbackForm_opensInterR_eq _ (θ_B β i) x)
    have hR : (∑ j : Fin d, DiffForm.smulFun (g β α i j)
        (pullbackForm (opensInterL (U α) (U β)) (contMDiff_opensInterL _ _) (θ_B α j))) x (fun _ ↦ w) =
        ∑ j : Fin d, inner ℝ (e β i ⟨x.1, hxβ⟩) (e α j ⟨x.1, hxα⟩) * θ_B α j ⟨x.1, hxα⟩ (fun _ ↦ w) := by
      rw [diffForm_sum_eval]; refine Finset.sum_congr rfl fun j _ ↦
        congrArg (inner ℝ (e β i ⟨x.1, hxβ⟩) (e α j ⟨x.1, hxα⟩) * ·)
          (congrArg (fun φ : ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin d)) ℝ (Fin 1) ↦ φ (fun _ ↦ w))
            (pullbackForm_opensInterL_eq _ (θ_B α j) x))
    change (pullbackForm (opensInterR (U α) (U β)) _ (θ_B β i)) x (fun _ ↦ w) = _
    rw [hL, hR, hθ_apply β i ⟨x.1, hxβ⟩ w]
    have h2 := congrArg (fun u ↦ inner ℝ (e β i ⟨x.1, hxβ⟩) u) (hparseval α x.1 hxα (df x.1 w) ⟨w, rfl⟩)
    rw [inner_sum] at h2; simp only [inner_smul_right] at h2
    rw [h2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hθ_apply α j ⟨x.1, hxα⟩ w]; ring
  rcases C with ⟨atlas, conn, skew, law⟩; dsimp only at hC_atlas; subst hC_atlas
  exact ⟨⟨⟨B, conn, skew, law⟩, θ_B, hθ_bij, hθ_trans⟩⟩

end TangentBundleExistence

end SymmetryPhysics.Topology.GeometricBordism
