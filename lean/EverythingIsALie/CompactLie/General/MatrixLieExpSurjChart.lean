/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.MatrixLieExpSurjBase
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Cartan Local Exponential Chart and Compactness on `O(n)`

Builds on `CompactMatrixLieExpSurjBase` to prove:
1. `isCompact_orthogonalGroup_set` and `isTopologicalGroup_orthogonalGroup`: compactness and
   topological group structure of `Matrix.orthogonalGroup ι ℝ` for any finite type `ι`.
2. `compact_orth_subgroup_local_exp`: Cartan's closed-subgroup local exponential chart — for every
   closed subgroup `G ≤ O(ι)` and its maximal skew-symmetric Lie algebra `𝔤`, there exists `ε > 0`
   such that every `u ∈ G` with `frobNormSq (u.1 - 1) < ε²` has the form `NormedSpace.exp X` for
   some `X ∈ 𝔤` with `frobNormSq X ≤ (1 / 2)²`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma isCompact_orthogonalGroup_set :
    IsCompact (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
  have hcl : IsClosed (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) := by
    have heq : (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) = { Q | Q * Qᵀ = 1 } := by
      ext Q; exact Matrix.mem_orthogonalGroup_iff (n := ι) (R := ℝ)
    rw [heq]
    have hT : Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
      continuous_pi fun i => continuous_pi fun j => (continuous_apply i).comp (continuous_apply j)
    exact isClosed_eq (continuous_id.matrix_mul hT) continuous_const
  have hclF : IsClosed (FrobMat.toMat ⁻¹' (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ))) :=
    hcl.preimage FrobMat.continuous_toMat
  have hbdF : Bornology.IsBounded
      (FrobMat.toMat ⁻¹' (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ))) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : FrobMat ι)]
    refine ⟨Real.sqrt (Fintype.card ι), fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hAtA : A.toMatᵀ * A.toMat = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (n := ι) (R := ℝ)).mp hA
    have hsq : ‖A‖ ^ 2 = (Fintype.card ι : ℝ) := by
      rw [← FrobMat.of_toMat A, FrobMat.norm_sq_eq_frobNormSq, frobNormSq, frobInner, hAtA,
        Matrix.trace_one]
    have hnn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith [norm_nonneg A, Real.sq_sqrt hnn, Real.sqrt_nonneg (Fintype.card ι)]
  have hcompF := Metric.isCompact_of_isClosed_isBounded hclF hbdF
  have himg : FrobMat.toMat '' (FrobMat.toMat ⁻¹' (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ))) =
      (Matrix.orthogonalGroup ι ℝ : Set (Matrix ι ι ℝ)) :=
    Set.image_preimage_eq _ (fun A => ⟨FrobMat.of A, rfl⟩)
  rw [← himg]; exact hcompF.image FrobMat.continuous_toMat

lemma isTopologicalGroup_orthogonalGroup :
    IsTopologicalGroup (Matrix.orthogonalGroup ι ℝ) where
  continuous_mul := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := continuous_induced_rng.mpr <| by
    have heq : (Subtype.val ∘ fun a : Matrix.orthogonalGroup ι ℝ => a⁻¹) = fun a => a.1ᵀ :=
      funext orth_inv_val_gen
    rw [heq]
    exact continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)

private def matToEucl (ι : Type*) [Fintype ι] :
    Matrix ι ι ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × ι) where
  toFun A := WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j => v.ofLp (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl

omit [DecidableEq ι] in
private lemma inner_matToEucl (A B : Matrix ι ι ℝ) :
    inner ℝ (matToEucl ι A) (matToEucl ι B) = frobInner A B := by
  rw [frobInner_eq_sum, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change ∑ p : ι × ι, B p.1 p.2 * A p.1 p.2 = ∑ i : ι, ∑ j : ι, A i j * B i j
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma norm_matToEucl (A : Matrix ι ι ℝ) :
    ‖matToEucl ι A‖ = ‖FrobMat.of A‖ := by
  have h1 : ‖matToEucl ι A‖ ^ 2 = frobNormSq A := by
    rw [← real_inner_self_eq_norm_sq, inner_matToEucl]; rfl
  rw [← FrobMat.norm_sq_eq_frobNormSq] at h1
  nlinarith [norm_nonneg (matToEucl ι A), norm_nonneg (FrobMat.of A)]

private def frobToEuclCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    FrobMat ι →L[ℝ] EuclideanSpace ℝ (ι × ι) :=
  { toFun := fun A => matToEucl ι A.toMat
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := (PiLp.continuous_toLp 2 _).comp <|
      (continuous_pi fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp FrobMat.continuous_toMat)) }

private def euclToFrobCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    EuclideanSpace ℝ (ι × ι) →L[ℝ] FrobMat ι :=
  { toFun := fun v => FrobMat.of ((matToEucl ι).symm v)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := FrobMat.continuous_of.comp <|
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _) }

private def skewEuclCLM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    FrobMat ι →L[ℝ] (soSub ι).map (matToEucl ι).toLinearMap :=
  { toFun := fun A => ⟨matToEucl ι (skewPart A.toMat), Submodule.mem_map_of_mem (skewPart_transpose A.toMat)⟩
    map_add' := fun A B => Subtype.ext <| by
      change matToEucl ι (skewPart (A.toMat + B.toMat)) =
        matToEucl ι (skewPart A.toMat) + matToEucl ι (skewPart B.toMat)
      rw [← map_add]; congr 1; ext i j; simp [skewPart, Matrix.transpose_add]; ring
    map_smul' := fun c A => Subtype.ext <| by
      change matToEucl ι (skewPart (c • A.toMat)) = c • matToEucl ι (skewPart A.toMat)
      rw [← map_smul]; congr 1; ext i j; simp [skewPart, Matrix.transpose_smul]; ring
    cont := by
      have hsk_cont : Continuous (fun A : FrobMat ι => skewPart A.toMat) := by
        unfold skewPart
        exact (continuous_const : Continuous fun _ : FrobMat ι => (1 / 2 : ℝ)).smul
          ((FrobMat.continuous_toMat (ι := ι)).sub <|
          continuous_pi fun i : ι => continuous_pi fun j : ι =>
            (continuous_apply i).comp ((continuous_apply j).comp (FrobMat.continuous_toMat (ι := ι))))
      exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <|
        continuous_pi fun p : ι × ι => (continuous_apply p.2).comp ((continuous_apply p.1).comp hsk_cont)) _ }

/-- **Cartan's Local Exponential Chart:** for any closed subgroup `G ≤ O(ι)` and its maximal
skew-symmetric Lie algebra `𝔤`, every element of `G` sufficiently close to `1` is `exp X` for
some `X ∈ 𝔤` with `‖X‖_F ≤ 1 / 2`. -/
theorem compact_orth_subgroup_local_exp
    (G : Subgroup (Matrix.orthogonalGroup ι ℝ))
    (hG_closed : IsClosed (G : Set (Matrix.orthogonalGroup ι ℝ)))
    (𝔤 : Submodule ℝ (Matrix ι ι ℝ))
    (hskew : ∀ X ∈ 𝔤, Xᵀ = -X)
    (hexp : ∀ X ∈ 𝔤, ∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X))
    (hmax : ∀ X : Matrix ι ι ℝ, Xᵀ = -X →
      (∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X)) → X ∈ 𝔤) :
    ∃ ε > 0, ∀ u ∈ G, frobNormSq (u.1 - 1) < ε ^ 2 →
      ∃ X ∈ 𝔤, frobNormSq X ≤ (1 / 2) ^ 2 ∧ NormedSpace.exp X = u.1 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (ι × ι)) := 𝔤.map (matToEucl ι).toLinearMap
  let Kperp : Submodule ℝ (EuclideanSpace ℝ (ι × ι)) := (orthCompInSo 𝔤).map (matToEucl ι).toLinearMap
  let Sso : Submodule ℝ (EuclideanSpace ℝ (ι × ι)) := (soSub ι).map (matToEucl ι).toLinearMap
  have hK_mem {v : EuclideanSpace ℝ (ι × ι)} (hv : v ∈ K) : (matToEucl ι).symm v ∈ 𝔤 := by
    obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hv; simpa using hX
  have hKp_mem {v : EuclideanSpace ℝ (ι × ι)} (hv : v ∈ Kperp) : (matToEucl ι).symm v ∈ orthCompInSo 𝔤 := by
    obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hv; simpa using hY
  have hSso_mem {v : EuclideanSpace ℝ (ι × ι)} (hv : v ∈ Sso) : ((matToEucl ι).symm v)ᵀ = -(matToEucl ι).symm v := by
    obtain ⟨Z, hZ, rfl⟩ := Submodule.mem_map.mp hv
    change ((matToEucl ι).symm (matToEucl ι Z))ᵀ = -(matToEucl ι).symm (matToEucl ι Z)
    rw [(matToEucl ι).symm_apply_apply]; exact hZ
  have hadd_mem (p : K × Kperp) : p.1.1 + p.2.1 ∈ Sso := by
    have h1 : (matToEucl ι).symm p.1.1 ∈ soSub ι := hskew _ (hK_mem p.1.2)
    have h2 : (matToEucl ι).symm p.2.1 ∈ soSub ι := (hKp_mem p.2.2).1
    have hsum : matToEucl ι ((matToEucl ι).symm p.1.1 + (matToEucl ι).symm p.2.1) = p.1.1 + p.2.1 := by
      rw [map_add, (matToEucl ι).apply_symm_apply, (matToEucl ι).apply_symm_apply]
    rw [← hsum]; exact Submodule.mem_map_of_mem ((soSub ι).add_mem h1 h2)
  have hsub_mem (Z : Sso) : Z.1 - K.starProjection Z.1 ∈ Kperp := by
    have hproj_in : (matToEucl ι).symm (K.starProjection Z.1) ∈ 𝔤 :=
      hK_mem (Submodule.starProjection_apply_mem K Z.1)
    have hZmat : ((matToEucl ι).symm Z.1)ᵀ = -(matToEucl ι).symm Z.1 := hSso_mem Z.2
    have hmem : (matToEucl ι).symm (Z.1 - K.starProjection Z.1) ∈ orthCompInSo 𝔤 := by
      refine ⟨by rw [map_sub, Matrix.transpose_sub, hZmat, hskew _ hproj_in]; abel, fun W hW => ?_⟩
      have h0 := (Submodule.sub_starProjection_mem_orthogonal (K := K) Z.1)
        (matToEucl ι W) (Submodule.mem_map_of_mem hW)
      have heq : Z.1 - K.starProjection Z.1 = matToEucl ι ((matToEucl ι).symm (Z.1 - K.starProjection Z.1)) :=
        ((matToEucl ι).apply_symm_apply _).symm
      rw [heq, inner_matToEucl] at h0; exact h0
    have hrec : matToEucl ι ((matToEucl ι).symm (Z.1 - K.starProjection Z.1)) = Z.1 - K.starProjection Z.1 :=
      (matToEucl ι).apply_symm_apply _
    rw [← hrec]; exact Submodule.mem_map_of_mem hmem
  let soLin : (K × Kperp) ≃ₗ[ℝ] Sso :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, hadd_mem p⟩
      map_add' := fun _ _ => Subtype.ext (by change _ + _ + (_ + _) = _ + _ + (_ + _); abel)
      map_smul' := fun c p => Subtype.ext (by change c • p.1.1 + c • p.2.1 = c • (p.1.1 + p.2.1); rw [smul_add])
      invFun := fun Z => (⟨K.starProjection Z.1, Submodule.starProjection_apply_mem K Z.1⟩,
        ⟨Z.1 - K.starProjection Z.1, hsub_mem Z⟩)
      left_inv := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => by
        have hy_orth : y ∈ Kᗮ := fun v hv => by
          obtain ⟨W, hW, rfl⟩ := Submodule.mem_map.mp hv
          have hy' : y = matToEucl ι ((matToEucl ι).symm y) := ((matToEucl ι).apply_symm_apply y).symm
          rw [hy']; change inner ℝ (matToEucl ι W) (matToEucl ι ((matToEucl ι).symm y)) = 0
          rw [inner_matToEucl]; exact (hKp_mem hy).2 W hW
        have hproj : K.starProjection (x + y) = x := by
          rw [map_add, Submodule.starProjection_eq_self_iff.mpr hx,
            (Submodule.starProjection_apply_eq_zero_iff K).mpr hy_orth, add_zero]
        exact Prod.ext (Subtype.ext hproj) (Subtype.ext (by simp [hproj]))
      right_inv := fun ⟨z, hz⟩ => Subtype.ext (by simp) }
  let soCLE : (K × Kperp) ≃L[ℝ] Sso := soLin.toContinuousLinearEquiv
  let Φ : (K × Kperp) → Sso := fun p =>
    skewEuclCLM ι (NormedSpace.exp (euclToFrobCLM ι p.1.1) * NormedSpace.exp (euclToFrobCLM ι p.2.1))
  have hΦ0 : Φ 0 = 0 := Subtype.ext <| by
    change matToEucl ι (skewPart (NormedSpace.exp (0 : FrobMat ι) * NormedSpace.exp 0).toMat) = 0
    rw [NormedSpace.exp_zero, mul_one]
    change matToEucl ι (skewPart (1 : Matrix ι ι ℝ)) = 0
    simp [skewPart]
  have hΦ : HasStrictFDerivAt Φ (soCLE : (K × Kperp) →L[ℝ] Sso) 0 := by
    let i1 : (K × Kperp) →L[ℝ] FrobMat ι :=
      (euclToFrobCLM ι).comp (K.subtypeL.comp (ContinuousLinearMap.fst ℝ K Kperp))
    let i2 : (K × Kperp) →L[ℝ] FrobMat ι :=
      (euclToFrobCLM ι).comp (Kperp.subtypeL.comp (ContinuousLinearMap.snd ℝ K Kperp))
    have h1 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := FrobMat ι)).comp 0 i1.hasStrictFDerivAt
    have h2 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := FrobMat ι)).comp 0 i2.hasStrictFDerivAt
    let mulB := ContinuousLinearMap.mul ℝ (FrobMat ι)
    have hmul := (mulB.hasStrictFDerivAt.comp 0 h1).clm_apply h2
    refine ((skewEuclCLM ι).hasStrictFDerivAt.comp 0 hmul).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => Subtype.ext ?_
    change matToEucl ι (skewPart ((NormedSpace.exp (0 : FrobMat ι) * FrobMat.of ((matToEucl ι).symm p.2.1) +
      FrobMat.of ((matToEucl ι).symm p.1.1) * NormedSpace.exp (0 : FrobMat ι)).toMat)) = p.1.1 + p.2.1
    rw [NormedSpace.exp_zero, one_mul, mul_one]
    change matToEucl ι (skewPart ((matToEucl ι).symm p.2.1 + (matToEucl ι).symm p.1.1)) = p.1.1 + p.2.1
    rw [add_comm,
      skewPart_eq_self_of_skew (by rw [Matrix.transpose_add, hskew _ (hK_mem p.1.2), (hKp_mem p.2.2).1, neg_add]),
      map_add, (matToEucl ι).apply_symm_apply, (matToEucl ι).apply_symm_apply]
  let ψ : Sso → K × Kperp := hΦ.localInverse Φ soCLE 0
  have hψ0 : ψ 0 = 0 := by rw [← hΦ0]; exact hΦ.localInverse_apply_image
  have hψ_cont : ContinuousAt ψ 0 := by
    have hder := hΦ.to_localInverse; rw [hΦ0] at hder; exact hder.continuousAt
  have hψ_rinv : ∀ᶠ z in nhds (0 : Sso), Φ (ψ z) = z := by
    have h := hΦ.eventually_right_inverse; rwa [hΦ0] at h
  have hprod_cont : Continuous (fun p : K × Kperp =>
      NormedSpace.exp (euclToFrobCLM ι p.1.1) * NormedSpace.exp (euclToFrobCLM ι p.2.1)) :=
    (NormedSpace.exp_continuous.comp ((euclToFrobCLM ι).continuous.comp (continuous_subtype_val.comp continuous_fst))).mul
      (NormedSpace.exp_continuous.comp ((euclToFrobCLM ι).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  have hball_prod : ∀ᶠ p : K × Kperp in nhds 0,
      ‖p.1.1‖ ≤ 1 / 2 ∧
        ‖NormedSpace.exp (euclToFrobCLM ι p.1.1) * NormedSpace.exp (euclToFrobCLM ι p.2.1) - 1‖ < 1 / 2 := by
    have h1 : ∀ᶠ p : K × Kperp in nhds 0, ‖p‖ < 1 / 2 := by
      have hm := Metric.ball_mem_nhds (0 : K × Kperp) (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hm] with p hp; simpa [Metric.mem_ball, dist_zero_right] using hp
    have h2 : ∀ᶠ p : K × Kperp in nhds 0,
        ‖NormedSpace.exp (euclToFrobCLM ι p.1.1) * NormedSpace.exp (euclToFrobCLM ι p.2.1) - 1‖ < 1 / 2 := by
      have h0 : NormedSpace.exp (euclToFrobCLM ι (0 : K × Kperp).1.1) *
          NormedSpace.exp (euclToFrobCLM ι (0 : K × Kperp).2.1) = 1 := by simp [NormedSpace.exp_zero]
      have ht : Filter.Tendsto (fun p : K × Kperp =>
          NormedSpace.exp (euclToFrobCLM ι p.1.1) * NormedSpace.exp (euclToFrobCLM ι p.2.1)) (nhds 0) (nhds 1) := by
        have hc := hprod_cont.continuousAt (x := 0); rwa [ContinuousAt, h0] at hc
      have hm := ht.eventually (Metric.ball_mem_nhds (1 : FrobMat ι) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hm] with p hp; simpa [Metric.mem_ball, dist_eq_norm] using hp
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨(le_max_left ‖p.1‖ ‖p.2‖).trans (le_of_lt hp1), hp2⟩
  have hgood : ∀ᶠ z : Sso in nhds 0,
      Φ (ψ z) = z ∧ ‖(ψ z).1.1‖ ≤ 1 / 2 ∧
        ‖NormedSpace.exp (euclToFrobCLM ι (ψ z).1.1) * NormedSpace.exp (euclToFrobCLM ι (ψ z).2.1) - 1‖ < 1 / 2 := by
    have hpull := (hψ_cont.tendsto.mono_right (by rw [hψ0])).eventually hball_prod
    filter_upwards [hψ_rinv, hpull] with z hz1 hz2; exact ⟨hz1, hz2.1, hz2.2⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hgood
  set δ₁ := min δ (1 / 2); have hδ₁pos : 0 < δ₁ := lt_min hδpos (by norm_num)
  have hdecomp : ∀ u : Matrix.orthogonalGroup ι ℝ, ‖FrobMat.of (u.1 - 1)‖ < δ₁ →
      let p := ψ (skewEuclCLM ι (FrobMat.of u.1))
      ‖p.1.1‖ ≤ 1 / 2 ∧
        u.1 = NormedSpace.exp ((matToEucl ι).symm p.1.1) * NormedSpace.exp ((matToEucl ι).symm p.2.1) := fun u hu => by
    have hz_norm : ‖skewEuclCLM ι (FrobMat.of u.1)‖ < δ := by
      have heq : skewEuclCLM ι (FrobMat.of u.1) = skewEuclCLM ι (FrobMat.of (u.1 - 1)) :=
        Subtype.ext (by change matToEucl ι (skewPart u.1) = matToEucl ι (skewPart (u.1 - 1)); rw [skewPart_sub_one])
      rw [heq]; change ‖matToEucl ι (skewPart (u.1 - 1))‖ < δ
      rw [norm_matToEucl]
      exact (norm_skewPart_le _).trans_lt (hu.trans_le (min_le_left _ _))
    have hspec := hδ (by simpa [dist_zero_right] using hz_norm)
    refine ⟨hspec.2.1, ?_⟩
    set p := ψ (skewEuclCLM ι (FrobMat.of u.1))
    set Qp : Matrix.orthogonalGroup ι ℝ :=
      ⟨NormedSpace.exp ((matToEucl ι).symm p.1.1), exp_mem_orth_of_skew (hskew _ (hK_mem p.1.2))⟩ *
      ⟨NormedSpace.exp ((matToEucl ι).symm p.2.1), exp_mem_orth_of_skew (hKp_mem p.2.2).1⟩
    have hQp_lt : ‖FrobMat.of (Qp.1 - 1)‖ < 1 / 2 := by
      have h := hspec.2.2
      change ‖NormedSpace.exp (FrobMat.of ((matToEucl ι).symm p.1.1)) *
        NormedSpace.exp (FrobMat.of ((matToEucl ι).symm p.2.1)) - 1‖ < 1 / 2 at h
      simpa [Qp, FrobMat.of_sub, FrobMat.of_mul, FrobMat.of_exp] using h
    have hQp_sk : skewPart Qp.1 = skewPart u.1 := by
      have h := congrArg (fun z : Sso => (matToEucl ι).symm z.1) hspec.1
      change (matToEucl ι).symm (matToEucl ι (skewPart (NormedSpace.exp (FrobMat.of ((matToEucl ι).symm p.1.1)) *
        NormedSpace.exp (FrobMat.of ((matToEucl ι).symm p.2.1))).toMat)) =
        (matToEucl ι).symm (matToEucl ι (skewPart u.1)) at h
      rw [(matToEucl ι).symm_apply_apply, (matToEucl ι).symm_apply_apply] at h
      simpa [Qp, ← FrobMat.of_exp, ← FrobMat.of_mul] using h
    exact (congrArg Subtype.val (orth_eq_of_skewPart_eq hQp_lt (hu.trans_le (min_le_right _ _)) hQp_sk)).symm
  -- Cartan's compactness argument on the unit sphere of `Kperp`.
  by_contra hno; push Not at hno
  have hseq : ∀ n : ℕ, ∃ u ∈ G, ‖FrobMat.of (u.1 - 1)‖ < min δ₁ (1 / ((n : ℝ) + 1)) ∧
      ∀ X ∈ 𝔤, frobNormSq X ≤ (1 / 2) ^ 2 → NormedSpace.exp X ≠ u.1 := fun n => by
    have hε : 0 < min δ₁ (1 / ((n : ℝ) + 1)) := lt_min hδ₁pos (by positivity)
    obtain ⟨u, huG, hu_sq, hu_no⟩ := hno (min δ₁ (1 / ((n : ℝ) + 1))) hε
    rw [← FrobMat.norm_sq_eq_frobNormSq] at hu_sq
    exact ⟨u, huG, by nlinarith [norm_nonneg (FrobMat.of (u.1 - 1))], hu_no⟩
  choose u huG hu_lt hu_no using hseq
  let p : ℕ → K × Kperp := fun n => ψ (skewEuclCLM ι (FrobMat.of (u n).1))
  have hp_eq (n : ℕ) : (u n).1 =
      NormedSpace.exp ((matToEucl ι).symm (p n).1.1) * NormedSpace.exp ((matToEucl ι).symm (p n).2.1) :=
    (hdecomp (u n) ((hu_lt n).trans_le (min_le_left _ _))).2
  have hp_le (n : ℕ) : ‖(p n).1.1‖ ≤ 1 / 2 := (hdecomp (u n) ((hu_lt n).trans_le (min_le_left _ _))).1
  have hYn_ne (n : ℕ) : (p n).2 ≠ 0 := by
    intro h0
    have hex : NormedSpace.exp ((matToEucl ι).symm (p n).1.1) = (u n).1 := by
      rw [hp_eq n, h0]; change _ = _ * NormedSpace.exp ((matToEucl ι).symm 0)
      simp [NormedSpace.exp_zero]
    have hsq : frobNormSq ((matToEucl ι).symm (p n).1.1) ≤ (1 / 2) ^ 2 := by
      rw [← FrobMat.norm_sq_eq_frobNormSq, ← norm_matToEucl, (matToEucl ι).apply_symm_apply]
      have := hp_le n; nlinarith [norm_nonneg (p n).1.1]
    exact hu_no n _ (hK_mem (p n).1.2) hsq hex
  have hu_tend : Filter.Tendsto (fun n => FrobMat.of ((u n).1 - 1)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => le_of_lt ((hu_lt n).trans_le (min_le_right _ _)))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hp_tend : Filter.Tendsto p Filter.atTop (nhds 0) := by
    have hsk : Filter.Tendsto (fun n => skewEuclCLM ι (FrobMat.of (u n).1)) Filter.atTop (nhds 0) := by
      have heq : (fun n => skewEuclCLM ι (FrobMat.of (u n).1)) =
          fun n => skewEuclCLM ι (FrobMat.of ((u n).1 - 1)) :=
        funext fun n => Subtype.ext (by change matToEucl ι (skewPart (u n).1) = matToEucl ι (skewPart ((u n).1 - 1)); rw [skewPart_sub_one])
      rw [heq]; simpa only [Function.comp_def, map_zero] using (skewEuclCLM ι).continuous.continuousAt.tendsto.comp hu_tend
    simpa only [p, Function.comp_def, hψ0] using hψ_cont.tendsto.comp hsk
  have hY_tend : Filter.Tendsto (fun n => ‖(p n).2‖) Filter.atTop (nhds 0) := by
    simpa using (continuous_snd.continuousAt.tendsto.comp hp_tend).norm
  let r : ℕ → ℝ := fun n => ‖(p n).2‖
  have hr_pos (n : ℕ) : 0 < r n := norm_pos_iff.mpr (hYn_ne n)
  let W : ℕ → Kperp := fun n => (r n)⁻¹ • (p n).2
  have hW_mem (n : ℕ) : W n ∈ Metric.sphere (0 : Kperp) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr_pos n)), inv_mul_cancel₀ (ne_of_gt (hr_pos n))]
  obtain ⟨W₀, hW₀_sph, φ, hφ_mono, hW_tend⟩ := (isCompact_sphere (0 : Kperp) 1).tendsto_subseq hW_mem
  have hW₀_norm : ‖W₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hW₀_sph
  let W₀M : Matrix ι ι ℝ := (matToEucl ι).symm W₀.1
  have hW₀_exp : ∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • W₀M) := fun t => by
    let k : ℕ → ℤ := fun n => ⌊t / r (φ n)⌋
    have hexpY (n : ℕ) : ∃ h ∈ G, h.1 = NormedSpace.exp ((matToEucl ι).symm (p (φ n)).2.1) := by
      obtain ⟨gX, hgX_mem, hgX_eq⟩ := hexp _ (hK_mem (p (φ n)).1.2) 1
      rw [one_smul] at hgX_eq
      refine ⟨gX⁻¹ * u (φ n), G.mul_mem (G.inv_mem hgX_mem) (huG (φ n)), ?_⟩
      change (gX⁻¹).1 * (u (φ n)).1 = _
      rw [orth_inv_val_gen, hgX_eq, exp_transpose, hskew _ (hK_mem (p (φ n)).1.2), hp_eq (φ n),
        ← Matrix.mul_assoc, exp_neg_mul_exp, Matrix.one_mul]
    choose h hhG hh_eq using hexpY
    have hpow_eq (n : ℕ) : (h n ^ k n).1 =
        NormedSpace.exp (((k n : ℝ) * r (φ n)) • (matToEucl ι).symm (W (φ n)).1) := by
      have hheq : h n = ⟨NormedSpace.exp ((matToEucl ι).symm (p (φ n)).2.1),
          exp_mem_orth_of_skew (hKp_mem (p (φ n)).2.2).1⟩ := Subtype.ext (hh_eq n)
      rw [hheq, orth_zpow_exp (hKp_mem (p (φ n)).2.2).1 (k n)]; congr 1
      change (k n : ℝ) • (matToEucl ι).symm (p (φ n)).2.1 =
        ((k n : ℝ) * r (φ n)) • (matToEucl ι).symm ((r (φ n))⁻¹ • (p (φ n)).2.1)
      rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ (ne_of_gt (hr_pos (φ n))), mul_one]
    have hkr_tend : Filter.Tendsto (fun n => (k n : ℝ) * r (φ n)) Filter.atTop (nhds t) := by
      have hr_sub := hY_tend.comp hφ_mono.tendsto_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub hr_sub) tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · have hlt := Int.lt_floor_add_one (t / r (φ n)); have hrp := hr_pos (φ n)
        have hmul := mul_lt_mul_of_pos_right (by linarith : t / r (φ n) - 1 < (k n : ℝ)) hrp
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hrp), one_mul] at hmul; exact le_of_lt hmul
      · have hle := Int.floor_le (t / r (φ n)); have hrp := hr_pos (φ n)
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hrp)
        rwa [div_mul_cancel₀ _ (ne_of_gt hrp)] at hmul
    have hsymm_cont : Continuous (fun v : Kperp => (matToEucl ι).symm v.1) :=
      FrobMat.continuous_toMat.comp ((euclToFrobCLM ι).continuous.comp continuous_subtype_val)
    have harg_tend : Filter.Tendsto (fun n => ((k n : ℝ) * r (φ n)) • (matToEucl ι).symm (W (φ n)).1)
        Filter.atTop (nhds (t • W₀M)) :=
      hkr_tend.smul (hsymm_cont.continuousAt.tendsto.comp hW_tend)
    have hmat_tend : Filter.Tendsto (fun n => (h n ^ k n).1) Filter.atTop
        (nhds (NormedSpace.exp (t • W₀M))) := by
      simp_rw [hpow_eq]; exact exp_continuous_mat.continuousAt.tendsto.comp harg_tend
    let g₀ : Matrix.orthogonalGroup ι ℝ :=
      ⟨NormedSpace.exp (t • W₀M),
        exp_mem_orth_of_skew (by rw [Matrix.transpose_smul, (hKp_mem W₀.2).1, smul_neg])⟩
    exact ⟨g₀, hG_closed.mem_of_tendsto (tendsto_subtype_rng.mpr hmat_tend)
      (Filter.Eventually.of_forall fun n => G.zpow_mem (hhG n) (k n)), rfl⟩
  have hzero : frobNormSq W₀M = 0 := (hKp_mem W₀.2).2 W₀M (hmax W₀M (hKp_mem W₀.2).1 hW₀_exp)
  have hnorm0 : ‖W₀‖ = 0 := by
    have h1 : ‖W₀.1‖ ^ 2 = 0 := by
      rw [← (matToEucl ι).apply_symm_apply W₀.1, norm_matToEucl, FrobMat.norm_sq_eq_frobNormSq]; exact hzero
    change ‖W₀.1‖ = 0; nlinarith [norm_nonneg W₀.1]
  linarith

end
end EverythingIsALie.CompactLie