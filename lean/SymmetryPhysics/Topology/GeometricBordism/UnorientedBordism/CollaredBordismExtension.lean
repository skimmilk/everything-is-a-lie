/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.WeakWhitneyBordism

/-!
# Collared Bordism Extension Helpers and Inductive Shear Projection

Supporting constructions for collared bordism extensions in Euclidean space:

1. Smooth 1D transition helpers `psiL`, `rho`, `sigma` built from `Real.smoothTransition`.
2. `CollaredBordismData`: packaged boundaryless collared bordism extension in `ℝ^{n+k+1}` matching
   boundary embeddings `e_s : s.M → ℝ^{n+k}` at `τ = 0` and `e_t : t.M → ℝ^{n+k}` at `τ = 1`.
3. Coordinate-packing (`packEquiv`), collar sublevel compactness (`isClosed_collar_sublevel`),
   interior-manifold chart lift (`contMDiffAt_to_interiorManifold`), diffeomorphism/seam transfer
   lemmas, collar normal-subspace characterization (`normalSubspace_of_straight_chart`), and the
   inductive generic shear projection (`exists_bordism_shear_drop`).
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Smooth 1D collar transition functions -/

section Smooth1D

/-- Smooth collar coordinate map `psiL`: equals `t` for `t ≤ 1/4`, equals `1/2` for `t ≥ 1/2`,
and has strictly positive derivative on `(-∞, 1/2)`. -/
def psiL (t : ℝ) : ℝ := 1 / 2 - (1 / 2 - t) * (1 - Real.smoothTransition (4 * t - 1))
/-- Smooth cutoff `rho`: equals `1` for `t ≤ 1/2` and `0` for `t ≥ 3/4`. -/
def rho (t : ℝ) : ℝ := 1 - Real.smoothTransition (4 * t - 2)
/-- Smooth cutoff `sigma`: equals `0` for `t ≤ 1/4` and `1` for `t ≥ 3/8`. -/
def sigma (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 2)

lemma contDiff_psiL : ContDiff ℝ ∞ psiL :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))
lemma contDiff_rho : ContDiff ℝ ∞ rho :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
lemma contDiff_sigma : ContDiff ℝ ∞ sigma :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma psiL_of_le {t : ℝ} (ht : t ≤ 1 / 4) : psiL t = t := by
  simp [psiL, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 1 ≤ 0)]
lemma psiL_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : psiL t = 1 / 2 := by
  simp [psiL, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 1)]
lemma rho_of_le {t : ℝ} (ht : t ≤ 1 / 2) : rho t = 1 := by
  simp [rho, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t - 2 ≤ 0)]
lemma rho_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : rho t = 0 := by
  simp [rho, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t - 2)]
lemma sigma_of_le {t : ℝ} (ht : t ≤ 1 / 4) : sigma t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma sigma_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : sigma t = 1 := Real.smoothTransition.one_of_one_le (by linarith)

lemma deriv_psiL_pos {t : ℝ} (ht : t < 1 / 2) : 0 < deriv psiL t := by
  have hs : DifferentiableAt ℝ Real.smoothTransition (4 * t - 1) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have hlin : HasDerivAt (fun x : ℝ => 4 * x - 1) 4 t := by
    simpa using ((hasDerivAt_id t).const_mul 4).sub_const 1
  have hg : HasDerivAt (fun x : ℝ => 1 / 2 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
  have hpsi : HasDerivAt psiL
      (-((-1) * (1 - Real.smoothTransition (4 * t - 1)) +
        (1 / 2 - t) * (-(deriv Real.smoothTransition (4 * t - 1) * 4)))) t :=
    (hg.mul ((hs.hasDerivAt.comp t hlin).const_sub 1)).const_sub (1 / 2 : ℝ)
  rw [hpsi.deriv]
  have h1 : 0 < 1 - Real.smoothTransition (4 * t - 1) := sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by linarith))
  have h2 : 0 ≤ deriv Real.smoothTransition (4 * t - 1) := Real.smoothTransition.monotone.deriv_nonneg
  nlinarith

lemma strictMonoOn_psiL : StrictMonoOn psiL (Set.Iio (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Iio (1 / 2)) contDiff_psiL.continuous.continuousOn
    fun _ hx => deriv_psiL_pos (by simpa [interior_Iio] using hx)
lemma psiL_lt_half {t : ℝ} (ht : t < 1 / 2) : psiL t < 1 / 2 := by
  have h1 : 0 < 1 - Real.smoothTransition (4 * t - 1) := sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one (by linarith))
  unfold psiL; nlinarith
lemma psiL_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ psiL t := by
  by_cases h : t < 1 / 2
  · have hle : 1 - Real.smoothTransition (4 * t - 1) ≤ 1 := by linarith [Real.smoothTransition.nonneg (4 * t - 1)]
    unfold psiL; nlinarith
  · rw [psiL_of_ge (not_lt.mp h)]; norm_num

end Smooth1D

/-! ### 2. Collared bordism extension interface -/

/-- Packaged boundaryless collared bordism extension in `ℝ^{n+k+1}` matching boundary embeddings
`e_s : s.M → ℝ^{n+k}` at `τ = 0` and `e_t : t.M → ℝ^{n+k}` at `τ = 1`. -/
structure CollaredBordismData {n k : ℕ}
    {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)}
    (e_s : s.M → EuclideanSpace ℝ (Fin (n + k)))
    (e_t : t.M → EuclideanSpace ℝ (Fin (n + k))) where
  U : Type
  [topU : TopologicalSpace U]
  [t2U : T2Space U]
  [chartedU : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
  [manifoldU : IsManifold (𝓡 (n + 1)) ∞ U]
  K : Set U
  K_compact : IsCompact K
  V : Set U
  V_open : IsOpen V
  V_sub_K : V ⊆ K
  E : U → EuclideanSpace ℝ (Fin (n + k + 1))
  E_smooth : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E
  E_inj : Set.InjOn E K
  E_imm : ∀ z ∈ K, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E z)
  δ : ℝ
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 4
  mem_V_of_last : ∀ z ∈ K, -1 / 4 ≤ (E z) (Fin.last (n + k)) → (E z) (Fin.last (n + k)) ≤ 5 / 4 → z ∈ V
  leftPt : s.M → ℝ → U
  leftPt_mem_K : ∀ x τ, -1 / 2 ≤ τ → τ < δ → leftPt x τ ∈ K
  leftPt_E : ∀ x τ, -1 / 2 ≤ τ → τ < δ → E (leftPt x τ) = snocVec (n + k) (e_s x, τ)
  rightPt : t.M → ℝ → U
  rightPt_mem_K : ∀ y τ, 1 - δ < τ → τ ≤ 3 / 2 → rightPt y τ ∈ K
  rightPt_E : ∀ y τ, 1 - δ < τ → τ ≤ 3 / 2 → E (rightPt y τ) = snocVec (n + k) (e_t y, τ)
  left_collar_capture : ∀ z ∈ K, -1 / 2 ≤ (E z) (Fin.last (n + k)) → (E z) (Fin.last (n + k)) < δ →
    ∃ x : s.M, z = leftPt x ((E z) (Fin.last (n + k)))
  left_normalSubspace : ∀ x : s.M, ∀ τ : ℝ, -1 / 2 < τ → τ < δ →
    ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      v ∈ normalSubspace (n + 1) E (leftPt x τ) ↔
        v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e_s x
  right_collar_capture : ∀ z ∈ K, 1 - δ < (E z) (Fin.last (n + k)) → (E z) (Fin.last (n + k)) ≤ 3 / 2 →
    ∃ y : t.M, z = rightPt y ((E z) (Fin.last (n + k)))
  right_normalSubspace : ∀ y : t.M, ∀ τ : ℝ, 1 - δ < τ → τ < 3 / 2 →
    ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
      v ∈ normalSubspace (n + 1) E (rightPt y τ) ↔
        v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e_t y

attribute [instance] CollaredBordismData.topU CollaredBordismData.t2U
  CollaredBordismData.chartedU CollaredBordismData.manifoldU

/-! ### 3. Diffeomorphism transfer and inductive shear drop -/

section Helpers

/-- Continuous linear equivalence concatenating `ℝ^m × ℝ^L ≃L[ℝ] ℝ^{m+L}`. -/
def packEquiv (m L : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin L)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + L)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 fun i : Fin (m + L) =>
        if hi : i.1 < m then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - m, by omega⟩
      invFun := fun v =>
        (WithLp.toLp 2 fun i : Fin m => v ⟨i.1, by omega⟩,
         WithLp.toLp 2 fun j : Fin L => v ⟨m + j.1, by omega⟩)
      map_add' := fun p q => by ext i; by_cases hi : i.1 < m <;> simp [hi]
      map_smul' := fun c p => by ext i; by_cases hi : i.1 < m <;> simp [hi]
      left_inv := fun ⟨a, b⟩ => Prod.ext (by ext i; simp [i.2]) (by ext j; simp)
      right_inv := fun v => by
        ext i; by_cases hi : i.1 < m
        · simp [hi]
        · simp [hi, Nat.add_sub_cancel' (not_lt.mp hi)] }

lemma packEquiv_zero (m L : ℕ) (v : EuclideanSpace ℝ (Fin m)) :
    packEquiv m L (v, 0) = padVec (Nat.le_add_right m L) v := by
  ext i; by_cases hi : i.1 < m
  · simp [packEquiv, hi, padVec_apply_lt _ _ hi]
  · simp [packEquiv, hi, padVec_apply_ge _ _ (not_lt.mp hi)]

/-- For a boundary collar `c` of a compact manifold `M` in a Hausdorff manifold `W` and any `r < 1`,
the collar sublevel `{w ∈ c.target | t(w) ≤ r}` is closed in `W`. -/
lemma isClosed_collar_sublevel {n : ℕ} {M W : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace W] [T2Space W]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    (c : BoundaryCollar (𝓡 n) ∞ M W) {r : ℝ} (hr1 : r < 1) :
    IsClosed {w : W | ∃ hw : w ∈ c.target, (c.symmVal ⟨w, hw⟩).2.1 0 ≤ r} := by
  let S : Set (M × Icc (0 : ℝ) r) := Set.univ
  have hcomp : IsCompact S := isCompact_univ
  let φ : M × Icc (0 : ℝ) r → W := fun p =>
    c.val ⟨(p.1, mkHalf p.2.1 p.2.2.1), lt_of_le_of_lt p.2.2.2 hr1⟩
  have hφ : Continuous φ := by
    have hsub : Continuous (fun p : M × Icc (0 : ℝ) r =>
        (⟨(p.1, mkHalf p.2.1 p.2.2.1), lt_of_le_of_lt p.2.2.2 hr1⟩ : collarOpen M)) := by
      refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
      refine Continuous.subtype_mk ?_ _
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_subtype_val.comp continuous_snd)
    exact continuous_subtype_val.comp (c.toDiffeomorph.continuous.comp hsub)
  have heq : {w : W | ∃ hw : w ∈ c.target, (c.symmVal ⟨w, hw⟩).2.1 0 ≤ r} = φ '' S := by
    ext w; constructor
    · rintro ⟨hw, hle⟩
      refine ⟨((c.symmVal ⟨w, hw⟩).1, ⟨(c.symmVal ⟨w, hw⟩).2.1 0, (c.symmVal ⟨w, hw⟩).2.2, hle⟩),
        mem_univ _, ?_⟩
      change c.val ⟨((c.symmVal ⟨w, hw⟩).1, mkHalf ((c.symmVal ⟨w, hw⟩).2.1 0) _), _⟩ = w
      have hmk : mkHalf ((c.symmVal ⟨w, hw⟩).2.1 0) (c.symmVal ⟨w, hw⟩).2.2 = (c.symmVal ⟨w, hw⟩).2 := by
        ext i; rw [Subsingleton.elim i 0]; rfl
      have hpair : (⟨((c.symmVal ⟨w, hw⟩).1, mkHalf ((c.symmVal ⟨w, hw⟩).2.1 0) _),
          lt_of_le_of_lt hle hr1⟩ : collarOpen M) = c.toDiffeomorph.symm ⟨w, hw⟩ :=
        Subtype.ext (Prod.ext rfl hmk)
      rw [hpair]; exact c.val_symmVal ⟨w, hw⟩
    · rintro ⟨⟨x, t, ht0, htr⟩, -, rfl⟩
      refine ⟨c.val_mem_target _, ?_⟩
      have hsv : c.symmVal ⟨φ (x, ⟨t, ht0, htr⟩), c.val_mem_target _⟩ = (x, mkHalf t ht0) :=
        c.symmVal_val ⟨(x, mkHalf t ht0), lt_of_le_of_lt htr hr1⟩
      rw [hsv]; exact htr
  rw [heq]; exact (hcomp.image hφ).isClosed

/-- A map into `InteriorManifold n W` whose composition with `InteriorManifold.val` is `C^∞` at `x₀`
is `C^∞` at `x₀` in the boundaryless manifold structure on `InteriorManifold n W`. -/
lemma contMDiffAt_to_interiorManifold {n : ℕ} {E H X W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W]
    {ψ : X → InteriorManifold n W} {x₀ : X}
    (hψ : ContMDiffAt J ((𝓡 n).prod (𝓡∂ 1)) ∞ (InteriorManifold.val ∘ ψ) x₀) :
    ContMDiffAt J (𝓡 (n + 1)) ∞ ψ x₀ := by
  have hcont : ContinuousAt ψ x₀ :=
    (InteriorManifold.isOpenEmbedding_val (n := n) (W := W)).isInducing.continuousAt_iff.mpr hψ.continuousAt
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  exact (prodFinOneEquiv n).contDiff.contDiffWithinAt.comp (extChartAt J x₀ x₀)
    (contMDiffAt_iff.mp hψ).2 (mapsTo_univ _ _)

lemma contMDiffAt_and_imm_of_openDiffeo {E H W₁ W₂ F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    [TopologicalSpace W₁] [ChartedSpace H W₁] [IsManifold J ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace H W₂] [IsManifold J ∞ W₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : TopologicalSpace.Opens W₁} {V : TopologicalSpace.Opens W₂}
    (Φ : Diffeomorph J J U V ∞) {f : W₂ → F} (u : U)
    (hf : ContMDiffAt J 𝓘(ℝ, F) ∞ (fun w : U => f (Φ w).1) u)
    (hinj : Injective (mfderiv J 𝓘(ℝ, F) (fun w : U => f (Φ w).1) u)) :
    ContMDiffAt J 𝓘(ℝ, F) ∞ f (Φ u).1 ∧ Injective (mfderiv J 𝓘(ℝ, F) f (Φ u).1) := by
  have hf' : ContMDiffAt J 𝓘(ℝ, F) ∞ (fun w : U => f (Φ w).1) (Φ.symm (Φ u)) := by simpa using hf
  have hfV : ContMDiffAt J 𝓘(ℝ, F) ∞ (f ∘ (Subtype.val : V → W₂)) (Φ u) :=
    (hf'.comp (Φ u) Φ.symm.contMDiffAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by simp)
  have hf_at : ContMDiffAt J 𝓘(ℝ, F) ∞ f (Φ u).1 :=
    (contMDiffAt_subtype_iff (U := V) (f := f) (x := Φ u)).mp hfV
  refine ⟨hf_at, ?_⟩
  have hι : ContMDiffAt J J ∞ (Subtype.val : V → W₂) (Φ u) := contMDiff_subtype_val (Φ u)
  have hcomp1 := mfderiv_comp (Φ u) (hf_at.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  have hcomp2 := mfderiv_comp u (hfV.mdifferentiableAt (by simp)) (Φ.contMDiffAt.mdifferentiableAt (by simp))
  have hsub_inj : Injective (mfderiv J 𝓘(ℝ, F) (f ∘ (Subtype.val : V → W₂)) (Φ u)) := by
    have hbij : Surjective (mfderiv J J Φ u) := by
      have hΦs : Φ.symm (Φ u) = u := Φ.symm_apply_apply u
      have h1 : HasMFDerivAt J J Φ (Φ.symm (Φ u)) (mfderiv J J Φ (Φ.symm (Φ u))) :=
        (Φ.contMDiffAt (x := Φ.symm (Φ u))).mdifferentiableAt (by simp) |>.hasMFDerivAt
      have h2 : HasMFDerivAt J J Φ.symm (Φ u) (mfderiv J J Φ.symm (Φ u)) :=
        (Φ.symm.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
      have hcomp := (h1.comp (Φ u) h2).mfderiv
      rw [show (Φ ∘ Φ.symm) = id from funext Φ.apply_symm_apply, mfderiv_id] at hcomp
      have hsurj : ∀ {a : U} (ha : a = u), Surjective (mfderiv J J Φ a) → Surjective (mfderiv J J Φ u) := by
        rintro _ rfl h; exact h
      exact hsurj hΦs fun v => ⟨mfderiv J J Φ.symm (Φ u) v, (DFunLike.congr_fun hcomp v).symm⟩
    intro v₁ v₂ hv; obtain ⟨w₁, rfl⟩ := hbij v₁; obtain ⟨w₂, rfl⟩ := hbij v₂
    congr 1; apply hinj; rw [show (fun w : U => f (Φ w).1) = (f ∘ Subtype.val) ∘ Φ from rfl, hcomp2]; exact hv
  have hι_surj : Surjective (mfderiv J J (Subtype.val : V → W₂) (Φ u)) := by
    let g : W₂ → V := fun w => if hw : w ∈ V then ⟨w, hw⟩ else Φ u
    have hg : ContMDiffAt J J ∞ g (Φ u).1 :=
      (contMDiffAt_subtype_iff (U := V) (f := g) (x := Φ u)).mp
        (contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by simp [g, v.2]))
    have hg0 : g (Φ u).1 = Φ u := by simp [g, (Φ u).2]
    have hinv := mfderiv_comp (Φ u).1 (hg0 ▸ hι.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    have heq : (Subtype.val ∘ g) =ᶠ[𝓝 (Φ u).1] id :=
      Filter.Eventually.mono (V.isOpen.mem_nhds (Φ u).2) fun w hw => by
        dsimp only [g, Function.comp_apply, id_eq]; rw [dif_pos (show w ∈ V from hw)]
    rw [heq.mfderiv_eq, mfderiv_id] at hinv
    have hsurj : ∀ {a : V} (ha : a = Φ u), Surjective (mfderiv J J Subtype.val a) → Surjective (mfderiv J J Subtype.val (Φ u)) := by
      rintro _ rfl h; exact h
    exact hsurj hg0 fun v => ⟨mfderiv J J g (Φ u).1 v, (DFunLike.congr_fun hinv v).symm⟩
  intro v₁ v₂ hv; obtain ⟨w₁, rfl⟩ := hι_surj v₁; obtain ⟨w₂, rfl⟩ := hι_surj v₂
  congr 1; apply hsub_inj; rw [hcomp1]; exact hv

lemma contMDiffAt_and_imm_seam {n : ℕ} {N W₁ W₂ F : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    [TopologicalSpace W₁] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₁]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₁]
    [TopologicalSpace W₂] [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) W₂]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) ∞ W₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (D : GluingData (𝓡 n) ∞ N W₁ W₂) {f : D.GluedManifold → F} (x₀ : N) {z : D.GluedManifold}
    (hz : z ∈ D.U_seam)
    (hf : ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ (f ∘ (D.seamHomeo x₀).symm) (D.seamHomeo x₀ z))
    (hinj : Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) (f ∘ (D.seamHomeo x₀).symm) (D.seamHomeo x₀ z))) :
    ContMDiffAt ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) ∞ f z ∧
      Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) 𝓘(ℝ, F) f z) := by
  let J := (𝓡 n).prod (𝓡∂ 1); let p := D.seamHomeo x₀ z
  let eN := chartAt (EuclideanSpace ℝ (Fin n)) p.1; let φ := D.seamChart x₀ eN
  let ψ : OpenPartialHomeomorph (N × EuclideanHalfSpace 1)
      (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) :=
    eN.prod (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1))
  have hφ : φ ∈ atlas _ D.GluedManifold := Or.inr ⟨x₀, eN, chart_mem_atlas _ p.1, rfl⟩
  have hψ : ψ ∈ atlas _ (N × EuclideanHalfSpace 1) :=
    Set.mem_image2.mpr ⟨eN, chart_mem_atlas _ p.1, _, mem_singleton _, rfl⟩
  have hzφ : z ∈ φ.source := ⟨hz, ⟨mem_chart_source _ p.1, mem_univ _⟩⟩
  have hsh : ContMDiffAt J J ∞ (D.seamHomeo x₀) z :=
    (((contMDiffOn_symm_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hψ)).contMDiffAt
      (ψ.open_target.mem_nhds ⟨eN.map_source (mem_chart_source _ p.1), mem_univ _⟩)).comp z
      ((contMDiffOn_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hφ)).contMDiffAt
        (φ.open_source.mem_nhds hzφ))).congr_of_eventuallyEq
      (Filter.Eventually.mono (φ.open_source.mem_nhds hzφ) fun _ hw => (ψ.left_inv hw.2).symm)
  have hsh_s : ContMDiffAt J J ∞ (D.seamHomeo x₀).symm p :=
    (((contMDiffOn_symm_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hφ)).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hzφ))).comp p
      ((contMDiffOn_of_mem_maximalAtlas (I := J) (n := ∞) (IsManifold.subset_maximalAtlas hψ)).contMDiffAt
        (ψ.open_source.mem_nhds ⟨mem_chart_source _ p.1, mem_univ _⟩))).congr_of_eventuallyEq
      (Filter.Eventually.mono (Filter.inter_mem
        ((D.seamHomeo x₀).open_target.mem_nhds ((D.seamHomeo x₀).map_source hz))
        (ψ.open_source.mem_nhds ⟨mem_chart_source _ p.1, mem_univ _⟩)) fun q hq => by
        change (D.seamHomeo x₀).symm q = (D.seamHomeo x₀).symm (ψ.symm (ψ q)); rw [ψ.left_inv hq.2])
  have hf_z : ContMDiffAt J 𝓘(ℝ, F) ∞ f z :=
    (hf.comp z hsh).congr_of_eventuallyEq
      (Filter.Eventually.mono (D.isOpen_U_seam.mem_nhds hz) fun _ hw => by simp [(D.seamHomeo x₀).left_inv hw])
  refine ⟨hf_z, ?_⟩
  have hpz : (D.seamHomeo x₀).symm p = z := (D.seamHomeo x₀).left_inv hz
  have hcongr : ∀ {a b : D.GluedManifold} (hab : a = b),
      Injective (mfderiv J 𝓘(ℝ, F) f a) → Injective (mfderiv J 𝓘(ℝ, F) f b) := by
    rintro _ _ rfl h; exact h
  apply hcongr hpz
  have hcomp := mfderiv_comp p (hpz.symm ▸ hf_z.mdifferentiableAt (by simp))
    (hsh_s.mdifferentiableAt (by simp))
  have hsurj : Surjective (mfderiv J J (D.seamHomeo x₀).symm p) := by
    let fwd : D.GluedManifold → N × EuclideanHalfSpace 1 := D.seamHomeo x₀
    let bwd : N × EuclideanHalfSpace 1 → D.GluedManifold := (D.seamHomeo x₀).symm
    have hinv : mfderiv J J (bwd ∘ fwd) z = (mfderiv J J bwd p).comp (mfderiv J J fwd z) :=
      mfderiv_comp z (hsh_s.mdifferentiableAt (by simp)) (hsh.mdifferentiableAt (by simp))
    have heq : (bwd ∘ fwd) =ᶠ[𝓝 z] id :=
      Filter.Eventually.mono (D.isOpen_U_seam.mem_nhds hz) fun _ hw => (D.seamHomeo x₀).left_inv hw
    rw [heq.mfderiv_eq, mfderiv_id] at hinv
    intro v; exact ⟨mfderiv J J fwd z v, (DFunLike.congr_fun hinv v).symm⟩
  intro v₁ v₂ hv
  obtain ⟨u₁, rfl⟩ := hsurj v₁; obtain ⟨u₂, rfl⟩ := hsurj v₂
  congr 1; exact hinj (by rw [hcomp]; exact hv)

lemma normalSubspace_of_straight_chart {n k : ℕ} {M U : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))} (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    {ψ : M × ℝ → U} {x : M} {τ : ℝ}
    (hψ : ContMDiffAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ ψ (x, τ))
    (hE_imm : Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (ψ (x, τ))))
    (hEψ : E ∘ ψ =ᶠ[𝓝 (x, τ)] fun p => snocVec (n + k) (e p.1, p.2))
    (v : EuclideanSpace ℝ (Fin (n + k + 1))) :
    v ∈ normalSubspace (n + 1) E (ψ (x, τ)) ↔
      v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e x := by
  let Llin : (TangentSpace (𝓡 n) x × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + k + 1)) :=
    (snocVec (n + k)).toLinearMap.comp ((mfderiv (𝓡 n) (𝓡 (n + k)) e x).toLinearMap.prodMap LinearMap.id)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + k + 1))) := LinearMap.range Llin
  have hle : S ≤ tangentSubspace (n + 1) E (ψ (x, τ)) := by
    rintro _ ⟨⟨w, s⟩, rfl⟩
    have hcomp := mfderiv_comp (x, τ) ((hE _).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    have h1 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k)) (fun p : M × ℝ => e p.1) (x, τ)
        ((mfderiv (𝓡 n) (𝓡 (n + k)) e x).comp (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 n) x) ℝ)) :=
      ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (x, τ)
        (hasMFDerivAt_fst (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := (x, τ)))
    have h2 : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun p : M × ℝ => p.2) (x, τ)
        (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) x) ℝ) :=
      hasMFDerivAt_snd (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (x := (x, τ))
    have hsnoc : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (fun p : M × ℝ => snocVec (n + k) (e p.1, p.2)) (x, τ)
        ((snocVec (n + k)).toContinuousLinearMap.comp
          (((mfderiv (𝓡 n) (𝓡 (n + k)) e x).comp (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 n) x) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 n) x) ℝ))) :=
      (snocVec (n + k)).hasFDerivAt.hasMFDerivAt.comp (x, τ) (h1.prodMk h2)
    rw [hEψ.mfderiv_eq.trans hsnoc.mfderiv] at hcomp
    refine ⟨mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ψ (x, τ) (w, s), ?_⟩
    exact (DFunLike.congr_fun hcomp (w, s)).symm
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 (n + 1)) (ψ (x, τ))) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (n + 1))))
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hdim_T : Module.finrank ℝ (tangentSubspace (n + 1) E (ψ (x, τ))) = n + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (ψ (x, τ))).toLinearMap
    rw [LinearMap.ker_eq_bot.mpr hE_imm, finrank_bot, add_zero] at hrn
    change Module.finrank ℝ (tangentSubspace (n + 1) E (ψ (x, τ))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) at hrn
    rw [hrn, finrank_euclideanSpace_fin]
  have hLlin_inj : Injective Llin := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hp => by
    have h : ((mfderiv (𝓡 n) (𝓡 (n + k)) e x) a₁, b₁) = ((mfderiv (𝓡 n) (𝓡 (n + k)) e x) a₂, b₂) :=
      (snocVec (n + k)).injective hp
    exact Prod.ext (he_imm x (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hdim_S : Module.finrank ℝ S = n + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Llin
    rw [LinearMap.ker_eq_bot.mpr hLlin_inj, finrank_bot, add_zero] at hrn
    rw [hrn, Module.finrank_prod, Module.finrank_self]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = n + 1
    rw [finrank_euclideanSpace_fin]
  have hEqT : tangentSubspace (n + 1) E (ψ (x, τ)) = S :=
    (Submodule.eq_of_le_of_finrank_eq hle (hdim_S.trans hdim_T.symm)).symm
  rw [normalSubspace, hEqT, Submodule.mem_orthogonal]
  have hv_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, v (Fin.last (n + k))) = v :=
    (snocVec (n + k)).apply_symm_apply v
  constructor
  · intro hv
    have hlast : v (Fin.last (n + k)) = 0 := by
      have h0 := hv (snocVec (n + k) (0, 1)) ⟨(0, 1), by
        change snocVec (n + k) (mfderiv (𝓡 n) (𝓡 (n + k)) e x 0, 1) = snocVec (n + k) (0, 1)
        rw [map_zero]; rfl⟩
      rw [← hv_eq, inner_snocVec, inner_zero_left, zero_add, one_mul] at h0; exact h0
    refine ⟨hlast, (Submodule.mem_orthogonal _ _).mpr fun w hw => ?_⟩
    rcases hw with ⟨u, rfl⟩
    let eu : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x u
    have h0 := hv _ ⟨(u, 0), rfl⟩
    change ⟪snocVec (n + k) (eu, 0), v⟫ = 0 at h0
    rw [← hv_eq, inner_snocVec, zero_mul, add_zero] at h0; exact h0
  · rintro ⟨hlast, hproj⟩ _ ⟨⟨u, s⟩, rfl⟩
    let eu : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x u
    change ⟪snocVec (n + k) (eu, s), v⟫ = 0
    rw [← hv_eq, inner_snocVec, hlast, mul_zero, add_zero]
    exact (Submodule.mem_orthogonal _ _).mp hproj eu ⟨u, rfl⟩

theorem exists_bordism_shear_drop {n k : ℕ} (hnk : n + 1 < k)
    {M_L M_R U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U]
    [IsManifold (𝓡 (n + 1)) ∞ U] {K : Set U} (hK : IsCompact K)
    {e_s : M_L → EuclideanSpace ℝ (Fin (n + k))} {e_t : M_R → EuclideanSpace ℝ (Fin (n + k))}
    {leftPt : M_L → ℝ → U} {rightPt : M_R → ℝ → U} :
    ∀ (L : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∀ (f : U → EuclideanSpace ℝ (Fin (n + k + L))) (τ : U → ℝ),
        ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + L)) ∞ f → ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ τ →
        Set.InjOn (fun z => (f z, τ z)) K →
        (∀ z ∈ K, ∀ v : TangentSpace (𝓡 (n + 1)) z,
          mfderiv (𝓡 (n + 1)) (𝓡 (n + k + L)) f z v = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ z v = 0 → v = 0) →
        (∀ x s, -3 / 4 < s → s < 1 / 4 →
          f (leftPt x s) = padVec (Nat.le_add_right (n + k) L) (e_s x) ∧ τ (leftPt x s) = s) →
        (∀ y s, 3 / 4 < s → s < 7 / 4 →
          f (rightPt y s) = padVec (Nat.le_add_right (n + k) L) (e_t y) ∧ τ (rightPt y s) = s) →
        (∀ z ∈ K, (¬ ∃ x s, -3 / 4 < s ∧ s < δ ∧ z = leftPt x s) →
          (¬ ∃ y s, 1 - δ < s ∧ s < 7 / 4 ∧ z = rightPt y s) → δ ≤ τ z ∧ τ z ≤ 1 - δ) →
      ∃ (δ' : ℝ) (_ : 0 < δ') (_ : δ' ≤ δ) (f' : U → EuclideanSpace ℝ (Fin (n + k))) (τ' : U → ℝ),
        ContMDiff (𝓡 (n + 1)) (𝓡 (n + k)) ∞ f' ∧ ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ τ' ∧
        Set.InjOn (fun z => (f' z, τ' z)) K ∧
        (∀ z ∈ K, ∀ v : TangentSpace (𝓡 (n + 1)) z,
          mfderiv (𝓡 (n + 1)) (𝓡 (n + k)) f' z v = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ' z v = 0 → v = 0) ∧
        (∀ x s, -3 / 4 < s → s < 1 / 4 → f' (leftPt x s) = e_s x ∧ τ' (leftPt x s) = s) ∧
        (∀ y s, 3 / 4 < s → s < 7 / 4 → f' (rightPt y s) = e_t y ∧ τ' (rightPt y s) = s) ∧
        (∀ z ∈ K, (¬ ∃ x s, -3 / 4 < s ∧ s < δ' ∧ z = leftPt x s) →
          (¬ ∃ y s, 1 - δ' < s ∧ s < 7 / 4 ∧ z = rightPt y s) → δ' ≤ τ' z ∧ τ' z ≤ 1 - δ')
  | 0, δ, hδ0, _, f, τ, hf, hτ, hinj, himm, hL, hR, hmid =>
    ⟨δ, hδ0, le_rfl, f, τ, hf, hτ, hinj, himm,
      fun x s h1 h2 => ⟨by ext j; simpa using congrArg (fun v => v j) (hL x s h1 h2).1, (hL x s h1 h2).2⟩,
      fun y s h1 h2 => ⟨by ext j; simpa using congrArg (fun v => v j) (hR y s h1 h2).1, (hR y s h1 h2).2⟩, hmid⟩
  | L + 1, δ, hδ0, hδle, f, τ, hf, hτ, hinj, himm, hL, hR, hmid => by
    let D := n + k + L
    let pr : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D) := projVec (Nat.le_succ D)
    let lc : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last D)
    let F : U → EuclideanSpace ℝ (Fin (D + 1)) := fun z => snocVec D (pr (f z), τ z)
    let u : U → ℝ := fun z => lc (f z)
    have hF : ContMDiff (𝓡 (n + 1)) (𝓡 (D + 1)) ∞ F :=
      (snocVec D).contDiff.contMDiff.comp ((pr.contDiff.contMDiff.comp hf).prodMk_space hτ)
    have hu : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ u := lc.contDiff.contMDiff.comp hf
    have hF_inj : Set.InjOn (fun z => (F z, u z)) K := fun z₁ hz₁ z₂ hz₂ hEq => by
      have hpr : pr (f z₁) = pr (f z₂) := by simpa [F] using congrArg (fun p => projVec (Nat.le_succ D) p.1) hEq
      have hτe : τ z₁ = τ z₂ := by simpa [F] using congrArg (fun p => p.1 (Fin.last D)) hEq
      have hlc : lc (f z₁) = lc (f z₂) := congrArg Prod.snd hEq
      exact hinj hz₁ hz₂ (Prod.ext ((snocVec D).symm.injective (Prod.ext hpr hlc)) hτe)
    have hF_imm : ∀ z ∈ K, ∀ v : TangentSpace (𝓡 (n + 1)) z,
        mfderiv (𝓡 (n + 1)) (𝓡 (D + 1)) F z v = 0 → mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) u z v = 0 → v = 0 := by
      intro z hz v hFv huv
      have hpr_f : mfderiv (𝓡 (n + 1)) (𝓡 D) (pr ∘ f) z v = 0 := by
        have hcomp := (pr.hasFDerivAt.hasMFDerivAt.comp z ((hF z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [show (pr ∘ F) = pr ∘ f from funext fun _ => projVec_snocVec _ _] at hcomp
        exact (DFunLike.congr_fun hcomp v).trans (by
          change pr (mfderiv (𝓡 (n + 1)) (𝓡 (D + 1)) F z v) = 0; rw [hFv]; exact map_zero pr)
      have hτ0 : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) τ z v = 0 := by
        have hcomp := (lc.hasFDerivAt.hasMFDerivAt.comp z ((hF z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [show (lc ∘ F) = τ from funext fun _ => snocVec_last _ _] at hcomp
        exact (DFunLike.congr_fun hcomp v).trans (by
          change lc (mfderiv (𝓡 (n + 1)) (𝓡 (D + 1)) F z v) = 0; rw [hFv]; exact map_zero lc)
      set w : EuclideanSpace ℝ (Fin (D + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (D + 1)) f z v
      have h1 : pr w = 0 := by
        have hcomp := (pr.hasFDerivAt.hasMFDerivAt.comp z ((hf z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        exact (DFunLike.congr_fun hcomp v).symm.trans hpr_f
      have h2 : lc w = 0 := by
        have hcomp := (lc.hasFDerivAt.hasMFDerivAt.comp z ((hf z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        exact (DFunLike.congr_fun hcomp v).symm.trans huv
      exact himm z hz v ((snocVec D).symm.injective (Prod.ext h1 h2)) hτ0
    obtain ⟨M, hM⟩ := (hK.image hu.continuous).isBounded.subset_ball (0 : ℝ)
    let M₀ : ℝ := max M 0 + 1; have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [le_max_right M 0]
    have hu_le : ∀ z ∈ K, |u z| ≤ M₀ := fun z hz => by
      have hb : |u z| < M := by simpa [Metric.mem_ball, Real.dist_eq] using hM ⟨z, hz, rfl⟩
      dsimp [M₀]; linarith [le_max_left M 0]
    let η : ℝ := δ / (2 * M₀); have hη_pos : 0 < η := div_pos hδ0 (by positivity)
    obtain ⟨a, haW, ha_inj, ha_imm⟩ := exists_shear_step_on_compact (by omega : 2 * (n + 1) < D + 1)
      hK hF hu hF_inj hF_imm
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (Fin.last D)).continuous) continuous_const)
      ⟨0, by simpa using hη_pos⟩
    let F' : U → EuclideanSpace ℝ (Fin (D + 1)) := fun z => F z - u z • a
    have hF' : ContMDiff (𝓡 (n + 1)) (𝓡 (D + 1)) ∞ F' :=
      (contDiff_fst.sub (contDiff_snd.smul contDiff_const)).contMDiff.comp (hF.prodMk_space hu)
    let f' : U → EuclideanSpace ℝ (Fin D) := fun z => projVec (Nat.le_succ D) (F' z)
    let τ' : U → ℝ := fun z => F' z (Fin.last D)
    have huL : ∀ x s, -3 / 4 < s → s < 1 / 4 → u (leftPt x s) = 0 := fun x s h1 h2 => by
      change (f (leftPt x s)) (Fin.last D) = 0
      rw [(hL x s h1 h2).1, padVec_apply_ge (Nat.le_add_right (n + k) (L + 1)) (e_s x) (by dsimp [D]; omega)]
    have huR : ∀ y s, 3 / 4 < s → s < 7 / 4 → u (rightPt y s) = 0 := fun y s h1 h2 => by
      change (f (rightPt y s)) (Fin.last D) = 0
      rw [(hR y s h1 h2).1, padVec_apply_ge (Nat.le_add_right (n + k) (L + 1)) (e_t y) (by dsimp [D]; omega)]
    obtain ⟨δ', hδ'0, hδ'le, f_out, τ_out, hf_out, hτ_out, hout_inj, hout_imm, houtL, houtR, hout_mid⟩ :=
      exists_bordism_shear_drop (e_s := e_s) (e_t := e_t) (leftPt := leftPt) (rightPt := rightPt)
        hnk hK L (δ / 2) (half_pos hδ0) (by linarith) f' τ'
        ((projVec (Nat.le_succ D)).contDiff.contMDiff.comp hF')
        ((EuclideanSpace.proj (Fin.last D)).contDiff.contMDiff.comp hF')
        (fun z₁ hz₁ z₂ hz₂ hEq => ha_inj hz₁ hz₂ ((snocVec D).symm.injective hEq))
        (fun z hz v hfv hτv => by
          apply ha_imm z hz; rw [map_zero]
          set w : EuclideanSpace ℝ (Fin (D + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (D + 1)) F' z v
          have h1 : pr w = 0 := by
            have hcomp := (pr.hasFDerivAt.hasMFDerivAt.comp z ((hF' z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
            exact (DFunLike.congr_fun hcomp v).symm.trans hfv
          have h2 : lc w = 0 := by
            have hcomp := (lc.hasFDerivAt.hasMFDerivAt.comp z ((hF' z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
            exact (DFunLike.congr_fun hcomp v).symm.trans hτv
          exact (snocVec D).symm.injective (Prod.ext h1 h2))
        (fun x s h1 h2 => ⟨by
            ext j; simp only [f', F', F, huL x s h1 h2, zero_smul, sub_zero, projVec_snocVec, pr, projVec_apply, (hL x s h1 h2).1]
            by_cases hj : j.1 < n + k
            · rw [padVec_apply_lt (Nat.le_add_right (n + k) (L + 1)) (e_s x) (i := ⟨j.1, by omega⟩) hj,
                padVec_apply_lt (Nat.le_add_right (n + k) L) (e_s x) hj]
            · rw [padVec_apply_ge (Nat.le_add_right (n + k) (L + 1)) (e_s x) (i := ⟨j.1, by omega⟩) (not_lt.mp hj),
                padVec_apply_ge (Nat.le_add_right (n + k) L) (e_s x) (not_lt.mp hj)],
          by simp [τ', F', F, huL x s h1 h2, (hL x s h1 h2).2]⟩)
        (fun y s h1 h2 => ⟨by
            ext j; simp only [f', F', F, huR y s h1 h2, zero_smul, sub_zero, projVec_snocVec, pr, projVec_apply, (hR y s h1 h2).1]
            by_cases hj : j.1 < n + k
            · rw [padVec_apply_lt (Nat.le_add_right (n + k) (L + 1)) (e_t y) (i := ⟨j.1, by omega⟩) hj,
                padVec_apply_lt (Nat.le_add_right (n + k) L) (e_t y) hj]
            · rw [padVec_apply_ge (Nat.le_add_right (n + k) (L + 1)) (e_t y) (i := ⟨j.1, by omega⟩) (not_lt.mp hj),
                padVec_apply_ge (Nat.le_add_right (n + k) L) (e_t y) (not_lt.mp hj)],
          by simp [τ', F', F, huR y s h1 h2, (hR y s h1 h2).2]⟩)
        (fun z hz hnotL hnotR => by
          by_cases hLδ : ∃ x s, -3 / 4 < s ∧ s < δ ∧ z = leftPt x s
          · rcases hLδ with ⟨x, s, hs1, hs2, rfl⟩
            have hs_ge : δ / 2 ≤ s := not_lt.mp fun hlt => hnotL ⟨x, s, hs1, hlt, rfl⟩
            have hτs : τ' (leftPt x s) = s := by
              simp [τ', F', F, huL x s hs1 (lt_of_lt_of_le hs2 hδle), (hL x s hs1 (lt_of_lt_of_le hs2 hδle)).2]
            rw [hτs]; exact ⟨hs_ge, by linarith⟩
          · by_cases hRδ : ∃ y s, 1 - δ < s ∧ s < 7 / 4 ∧ z = rightPt y s
            · rcases hRδ with ⟨y, s, hs1, hs2, rfl⟩
              have hs_le : s ≤ 1 - δ / 2 := not_lt.mp fun hlt => hnotR ⟨y, s, hlt, hs2, rfl⟩
              have hτs : τ' (rightPt y s) = s := by
                simp [τ', F', F, huR y s (by linarith) hs2, (hR y s (by linarith) hs2).2]
              rw [hτs]; exact ⟨by linarith, hs_le⟩
            · have hm := hmid z hz hLδ hRδ
              have hshift : |u z * a (Fin.last D)| ≤ δ / 2 := by
                rw [abs_mul]
                have h1 : |u z| * |a (Fin.last D)| ≤ M₀ * η :=
                  mul_le_mul (hu_le z hz) (le_of_lt haW) (abs_nonneg _) hM₀_pos.le
                have h2 : M₀ * η = δ / 2 := by dsimp [η]; field_simp [hM₀_pos.ne']
                linarith
              have hτ'_eq : τ' z = τ z - u z * a (Fin.last D) := by simp [τ', F', F]
              rw [hτ'_eq]; constructor <;> linarith [(abs_le.mp hshift).1, (abs_le.mp hshift).2])
    exact ⟨δ', hδ'0, le_trans hδ'le (by linarith), f_out, τ_out, hf_out, hτ_out, hout_inj, hout_imm,
      houtL, houtR, hout_mid⟩

end Helpers

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
