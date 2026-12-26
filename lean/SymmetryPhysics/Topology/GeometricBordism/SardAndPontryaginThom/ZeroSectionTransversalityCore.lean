/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothApproxBundle
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem

/-!
# Zero-Section Transversality Definitions and Single-Chart Sard Perturbation

This core module builds the linear-algebraic and local perturbation machinery for zero-section
transversality in `MO(k, N)`:

1. **Linear helpers:** `tautProjCLM`, `tautLiftVec`, `contDiffOn_tautLiftVec`,
   `isOpen_setOf_surjective`, and `prodRealEquivEuclid`.
2. **Transversality and chart independence:** `IsTransverseToZeroAt`,
   `fderiv_fiberVec_mem_taut`, `isTransverseToZeroAt_of_chart`, `IsTransverseToZero`, and
   `TransverseZeroData`.
3. **Single-chart Sard perturbation:** `transverse_perturb_step` applies
   `SardTheorem.dense_setOf_isRegularValueOn` and bump-weighted fiber translations to achieve
   transversality on a compact chart subset while preserving openness on a previously transverse
   compact set.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Transversality

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Surjectivity Openness, `tautProjCLM`, and Smooth `tautLiftVec` -/

section LinearHelpers

@[simp] lemma euclidToMat_grEmbed {k N : ℕ} (P : Grassmannian k N) :
    euclidToMat (grEmbed k N P) = P.1 := euclidToMat_matToEuclid P.1

/-- Coordinate projection `ℝ^N →L[ℝ] ℝ^k` corresponding to the fiber coordinate of `tautTriv e`. -/
def tautProjCLM {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := tautProj e
      map_add' := fun _ _ => by ext a; rfl
      map_smul' := fun _ _ => by ext a; rfl }

@[simp] lemma tautProjCLM_apply {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (v : EuclideanSpace ℝ (Fin N)) : tautProjCLM e v = tautProj e v := rfl

/-- Ambient Euclidean vector formula for `tautLift e P y`, defined for arbitrary `N × N` matrices. -/
def tautLiftVec {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (Q : Matrix (Fin N) (Fin N) ℝ)
    (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm <| Q *ᵥ fun i =>
    match e.symm i with
    | Sum.inl a => ((block11 e Q)⁻¹ *ᵥ y) a
    | Sum.inr _ => 0

lemma tautLiftVec_mem {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (P : Grassmannian k N) (y : EuclideanSpace ℝ (Fin k)) :
    P.1 *ᵥ tautLiftVec e P.1 y = (tautLiftVec e P.1 y : Fin N → ℝ) :=
  (tautLift e P y).2

lemma tautProjCLM_tautLiftVec {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    {P : Grassmannian k N} (hP : P ∈ grChartSource e) (y : EuclideanSpace ℝ (Fin k)) :
    tautProjCLM e (tautLiftVec e P.1 y) = y :=
  tautProj_tautLift e hP y

lemma tautLiftVec_zero {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (Q : Matrix (Fin N) (Fin N) ℝ) :
    tautLiftVec e Q 0 = 0 := by
  ext i
  have hu : (fun j : Fin N => match e.symm j with
      | Sum.inl a => ((block11 e Q)⁻¹ *ᵥ (0 : EuclideanSpace ℝ (Fin k))) a
      | Sum.inr _ => 0) = 0 := by
    funext j; cases e.symm j with
    | inl a => exact congrFun (Matrix.mulVec_zero (block11 e Q)⁻¹) a
    | inr _ => rfl
  change (Q *ᵥ _) i = 0; rw [hu, Matrix.mulVec_zero]; rfl

lemma contDiffOn_tautLiftVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} (e : Fin k ⊕ Fin (N - k) ≃ Fin N) {U : Set E}
    {Pfn : E → EuclideanSpace ℝ (Fin (N * N))}
    (hP : ContDiffOn ℝ ∞ Pfn U)
    (hdet : ∀ x ∈ U, (block11 e (euclidToMat (Pfn x))).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E =>
      tautLiftVec e (euclidToMat (Pfn p.2)) p.1) (Set.univ ×ˢ U) := by
  have hQ : ∀ r c : Fin N, ContDiffOn ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin k) × E => euclidToMat (Pfn p.2) r c) (Set.univ ×ˢ U) :=
    fun r c => ((EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (c, r))).contDiff.comp_contDiffOn
      (hP.comp contDiff_snd.contDiffOn fun _ hp => hp.2))
  have hinv := contDiffOn_mat_inv_smooth (M := fun p : EuclideanSpace ℝ (Fin k) × E =>
      block11 e (euclidToMat (Pfn p.2))) (fun a b => hQ _ _) (fun p hp => hdet p.2 hp.2)
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]; intro i
  have hterm : ∀ j : Fin N, ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E =>
      euclidToMat (Pfn p.2) i j *
        match e.symm j with
        | Sum.inl a => ((block11 e (euclidToMat (Pfn p.2)))⁻¹ *ᵥ p.1) a
        | Sum.inr _ => 0) (Set.univ ×ˢ U) := fun j => by
    cases h : e.symm j with
    | inr _ => simpa [h] using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin k) × E => (0 : ℝ)) _)
    | inl a =>
      have hvec : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E =>
          ∑ a' : Fin k, (block11 e (euclidToMat (Pfn p.2)))⁻¹ a a' * p.1 a') (Set.univ ×ˢ U) :=
        ContDiffOn.sum fun a' _ =>
          (hinv a a').mul ((EuclideanSpace.proj (𝕜 := ℝ) a').contDiff.comp_contDiffOn
            contDiff_fst.contDiffOn)
      exact (hQ i j).mul hvec
  change ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E => ∑ j : Fin N,
      euclidToMat (Pfn p.2) i j *
        match e.symm j with
        | Sum.inl a => ((block11 e (euclidToMat (Pfn p.2)))⁻¹ *ᵥ p.1) a
        | Sum.inr _ => 0) (Set.univ ×ˢ U)
  exact ContDiffOn.sum fun j _ => hterm j

/-- Surjective continuous linear maps `E →L[ℝ] ℝ^k` form an open subset of `E →L[ℝ] ℝ^k`. -/
theorem isOpen_setOf_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} :
    IsOpen {L : E →L[ℝ] EuclideanSpace ℝ (Fin k) | Surjective L} := by
  rw [isOpen_iff_mem_nhds]
  intro L₀ hL₀
  choose u hu using fun i : Fin k => hL₀ (EuclideanSpace.single i (1 : ℝ))
  let R : EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    ∑ i : Fin k, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (u i)
  have hL₀R : L₀.comp R = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) := by
    ext y j
    have h1 : (L₀.comp R) y = ∑ i : Fin k, y i • EuclideanSpace.single i (1 : ℝ) := by
      simp only [ContinuousLinearMap.comp_apply, R, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, map_sum, map_smul, hu]; rfl
    rw [h1, ContinuousLinearMap.id_apply]
    have h2 : (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin k, y i • EuclideanSpace.single i (1 : ℝ)) =
        ∑ i : Fin k, y i * (if j = i then (1 : ℝ) else 0) := by
      rw [map_sum]; simp [map_smul, PiLp.single_apply]
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin k, y i • EuclideanSpace.single i (1 : ℝ)) = y j
    rw [h2]; simp
  let φ : (E →L[ℝ] EuclideanSpace ℝ (Fin k)) → ℝ := fun L => (L.comp R).det
  have hφ_cont : Continuous φ := ContinuousLinearMap.continuous_det.comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin k)) E (EuclideanSpace ℝ (Fin k))).flip R).continuous
  have hL₀_mem : φ L₀ ≠ 0 := by
    change LinearMap.det (L₀.comp R).toLinearMap ≠ 0
    rw [hL₀R]; simp
  refine mem_of_superset ((isOpen_ne.preimage hφ_cont).mem_nhds hL₀_mem) fun L hL => ?_
  obtain ⟨uA, huA⟩ := (LinearMap.isUnit_iff_isUnit_det (L.comp R).toLinearMap).mpr
    (isUnit_iff_ne_zero.mpr hL)
  have hR : (L.comp R).toLinearMap.comp uA.inv = LinearMap.id := by rw [← huA]; exact uA.val_inv
  intro y
  exact ⟨R (uA.inv y), by simpa using LinearMap.congr_fun hR y⟩

/-- Linear homeomorphism identifying `ℝ × ℝ^m` with `ℝ^{m+1}` via `Fin.cons`. -/
def prodRealEquivEuclid (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (LinearEquiv.ofLinearMap
    { toFun := fun p => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons p.1 fun i => p.2 i)
      map_add' := fun _ _ => by ext i; refine Fin.cases rfl (fun _ => rfl) i
      map_smul' := fun _ _ => by ext i; refine Fin.cases rfl (fun _ => rfl) i }
    { toFun := fun v => (v 0, (EuclideanSpace.equiv (Fin m) ℝ).symm fun i => v i.succ)
      map_add' := fun _ _ => Prod.ext rfl (by ext i; rfl)
      map_smul' := fun _ _ => Prod.ext rfl (by ext i; rfl) }
    (LinearMap.ext fun v => by ext i; refine Fin.cases rfl (fun _ => rfl) i)
    (LinearMap.ext fun ⟨_, _⟩ => Prod.ext rfl (by ext i; rfl))).toContinuousLinearEquiv

end LinearHelpers

/-! ### 2. Zero-Section Transversality and Chart Independence -/

section TransversalityDef

/-- `D` is transverse to the zero section at `x ∈ D.nbhd` if whenever `D.fiberVec x = 0`, in every
`tautTriv e` chart containing `D.baseProj x hx`, `fderiv ℝ (tautProjCLM e ∘ D.fiberVec) x` is
surjective. -/
def IsTransverseToZeroAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S) (x : E) : Prop :=
  ∃ hx : x ∈ D.nbhd,
    D.fiberVec x = 0 →
      ∀ e : Fin k ⊕ Fin (N - k) ≃ Fin N, D.baseProj x hx ∈ grChartSource e →
        Surjective (fderiv ℝ (tautProjCLM e ∘ D.fiberVec) x)

/-- Differentiating `P(z) *ᵥ v(z) = v(z)` at a zero `v(x) = 0` shows `Df_v(x)` lands in `range P(x)`. -/
lemma fderiv_fiberVec_mem_taut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    {x : E} (hx : x ∈ D.nbhd) (hv0 : D.fiberVec x = 0) (u : E) :
    (D.baseProj x hx).1 *ᵥ (fderiv ℝ D.fiberVec x u) = (fderiv ℝ D.fiberVec x u : Fin N → ℝ) := by
  have hA : ∀ i j : Fin N, DifferentiableAt ℝ (fun z => euclidToMat (D.baseEmb z) i j) x :=
    fun i j => (((EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, i))).contDiff.comp_contDiffOn
      D.contDiffOn_base).contDiffAt (D.isOpen_nbhd.mem_nhds hx)).differentiableAt (by simp)
  have hdv : DifferentiableAt ℝ D.fiberVec x :=
    (D.contDiffOn_fiber.contDiffAt (D.isOpen_nbhd.mem_nhds hx)).differentiableAt (by simp)
  have hvj : ∀ j : Fin N, HasFDerivAt (fun z => D.fiberVec z j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ D.fiberVec x)) x :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hdv.hasFDerivAt
  have hEq : ∀ i : Fin N, (fun z => ∑ j : Fin N, euclidToMat (D.baseEmb z) i j * D.fiberVec z j) =ᶠ[𝓝 x]
      (fun z => D.fiberVec z i) := fun i => by
    filter_upwards [D.isOpen_nbhd.mem_nhds hx] with z hz
    have hP : euclidToMat (D.baseEmb z) = (D.baseProj z hz).1 := by
      rw [D.baseEmb_eq z hz, euclidToMat_grEmbed]
    simpa [hP, Matrix.mulVec, dotProduct] using congrFun (D.fiberVec_mem z hz) i
  funext i
  have hL : HasFDerivAt (fun z => ∑ j : Fin N, euclidToMat (D.baseEmb z) i j * D.fiberVec z j)
      (∑ j : Fin N, euclidToMat (D.baseEmb x) i j •
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ D.fiberVec x))) x := by
    have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hA i j).hasFDerivAt.mul (hvj j)
    refine hsum.congr_fderiv ?_; ext w; simp [hv0]
  have hval := DFunLike.congr_fun ((hL.congr_of_eventuallyEq (hEq i).symm).unique (hvj i)) u
  have hP0 : euclidToMat (D.baseEmb x) = (D.baseProj x hx).1 := by
    rw [D.baseEmb_eq x hx, euclidToMat_grEmbed]
  simpa [Matrix.mulVec, dotProduct, hP0] using hval

/-- **Chart independence of zero-section transversality**: surjectivity in a single `tautTriv e₀`
chart containing `D.baseProj x hx` implies surjectivity in every `tautTriv e` chart. -/
theorem isTransverseToZeroAt_of_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S)
    {x : E} (hx : x ∈ D.nbhd) (e₀ : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (hP₀ : D.baseProj x hx ∈ grChartSource e₀)
    (hsurj : D.fiberVec x = 0 → Surjective (fderiv ℝ (tautProjCLM e₀ ∘ D.fiberVec) x)) :
    IsTransverseToZeroAt D x := by
  refine ⟨hx, fun hv0 e hPe w => ?_⟩
  have hdv : DifferentiableAt ℝ D.fiberVec x :=
    (D.contDiffOn_fiber.contDiffAt (D.isOpen_nbhd.mem_nhds hx)).differentiableAt (by simp)
  have hfd_comp : ∀ e' : Fin k ⊕ Fin (N - k) ≃ Fin N,
      fderiv ℝ (tautProjCLM e' ∘ D.fiberVec) x = (tautProjCLM e').comp (fderiv ℝ D.fiberVec x) :=
    fun e' => ((tautProjCLM e').hasFDerivAt.comp x hdv.hasFDerivAt).fderiv
  let v : TautFiber k N (D.baseProj x hx) := tautLift e (D.baseProj x hx) w
  obtain ⟨u, hu⟩ := hsurj hv0 (tautProj e₀ v.1)
  rw [hfd_comp e₀] at hu
  let du : TautFiber k N (D.baseProj x hx) :=
    ⟨fderiv ℝ D.fiberVec x u, fderiv_fiberVec_mem_taut D hx hv0 u⟩
  have hdu_eq : du = v := by
    rw [← tautLift_tautProj e₀ hP₀ du, ← tautLift_tautProj e₀ hP₀ v]
    exact congrArg (tautLift e₀ (D.baseProj x hx)) hu
  refine ⟨u, ?_⟩
  rw [hfd_comp e]; change tautProj e du.1 = w; rw [hdu_eq]; exact tautProj_tautLift e hPe w

/-- `D` is transverse to the zero section on `S` if it is transverse at every zero in `S`. -/
def IsTransverseToZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S : Set E} (D : SmoothNearZeroData f S) : Prop :=
  ∀ x ∈ S, f x ∈ zeroSection k N → IsTransverseToZeroAt D x

/-- Combined smoothness and transversality witness for `f : E → MO k N` on `S`. -/
structure TransverseZeroData {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} (f : E → MO k N) (S : Set E) extends SmoothNearZeroData f S where
  transverse : IsTransverseToZero toSmoothNearZeroData

end TransversalityDef

/-! ### 3. Single-Chart Sard Perturbation Step -/

section SardPerturbationStep

private lemma exists_uniform_delta_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {K : Set E} (hK : IsCompact K) {P : EuclideanSpace ℝ (Fin k) → E → Prop}
    (hloc : ∀ x ∈ K, ∃ r > 0, ∀ y, ‖y‖ < r → ∀ z ∈ Metric.ball x r, z ∈ K → P y z) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ z ∈ K, P y z := by
  choose r hr_pos hr_spec using fun x : K => hloc x.1 x.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (r x))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  by_cases hs_ne : s.Nonempty
  · refine ⟨s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun x _ => hr_pos x, fun y hy z hz => ?_⟩
    rcases mem_iUnion₂.mp (hs hz) with ⟨x, hxs, hzx⟩
    exact hr_spec x y (hy.trans_le (Finset.inf'_le r hxs)) z hzx hz
  · exact ⟨1, zero_lt_one, fun _ _ z hz => by
      have := hs hz; simp [Finset.not_nonempty_iff_eq_empty.mp hs_ne] at this⟩

private noncomputable def tautPerturbShift {E : Type*} {k N : ℕ}
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (V : Set E) (baseEmb : E → EuclideanSpace ℝ (Fin (N * N)))
    (ρ : E → ℝ) (p : EuclideanSpace ℝ (Fin k) × E) : EuclideanSpace ℝ (Fin N) :=
  letI := Classical.decPred (· ∈ V)
  if p.2 ∈ V then ρ p.2 • tautLiftVec e (euclidToMat (baseEmb p.2)) p.1 else 0

private lemma tautPerturbShift_zero_left {E : Type*} {k N : ℕ}
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (V : Set E) (baseEmb : E → EuclideanSpace ℝ (Fin (N * N)))
    (ρ : E → ℝ) (x : E) : tautPerturbShift e V baseEmb ρ (0, x) = 0 := by
  unfold tautPerturbShift; split_ifs <;> simp [tautLiftVec_zero]

private lemma tautPerturbShift_zero_out {E : Type*} [TopologicalSpace E] {k N : ℕ}
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (V : Set E) (baseEmb : E → EuclideanSpace ℝ (Fin (N * N)))
    (ρ : E → ℝ) (y : EuclideanSpace ℝ (Fin k)) {x : E} (hx : x ∉ tsupport ρ) :
    tautPerturbShift e V baseEmb ρ (y, x) = 0 := by
  unfold tautPerturbShift; split_ifs <;> simp [image_eq_zero_of_notMem_tsupport hx]

private lemma contDiffOn_tautPerturbShift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S_dom V : Set E} (D : SmoothNearZeroData f S_dom)
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N) (hV_open : IsOpen V) (hV_sub : V ⊆ D.nbhd)
    (hV_chart : ∀ x (hx : x ∈ V), D.baseProj x (hV_sub hx) ∈ grChartSource e)
    {ρ : E → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (hρ_supp : tsupport ρ ⊆ V) :
    ContDiffOn ℝ ∞ (tautPerturbShift e V D.baseEmb ρ) (Set.univ ×ˢ D.nbhd) := by
  intro ⟨y₀, x₀⟩ ⟨_, hx₀⟩
  by_cases hxC : x₀ ∈ tsupport ρ
  · have hxV : x₀ ∈ V := hρ_supp hxC
    have hdet : ∀ x ∈ V, (block11 e (euclidToMat (D.baseEmb x))).det ≠ 0 := fun x hx => by
      rw [D.baseEmb_eq x (hV_sub hx), euclidToMat_grEmbed]; exact hV_chart x hx
    have hcdV : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E =>
        ρ p.2 • tautLiftVec e (euclidToMat (D.baseEmb p.2)) p.1) (Set.univ ×ˢ V) :=
      (hρ_cd.comp contDiff_snd).contDiffOn.smul
        (contDiffOn_tautLiftVec e (D.contDiffOn_base.mono hV_sub) hdet)
    exact ((hcdV.contDiffAt ((isOpen_univ.prod hV_open).mem_nhds ⟨mem_univ _, hxV⟩)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_univ.prod hV_open).mem_nhds ⟨mem_univ _, hxV⟩)
        fun p hp => by unfold tautPerturbShift; exact if_pos hp.2)).contDiffWithinAt
  · exact ((contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin N)))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((isOpen_univ.prod (isClosed_tsupport ρ).isOpen_compl).mem_nhds
        (x := (y₀, x₀)) ⟨mem_univ y₀, hxC⟩)
        fun p hp => tautPerturbShift_zero_out e V D.baseEmb ρ p.1 hp.2)).contDiffWithinAt

private noncomputable def perturbHomotopyFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S_dom : Set E} (D : SmoothNearZeroData f S_dom)
    (w : EuclideanSpace ℝ (Fin k) → E → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin k)) (p : unitInterval × E) : MO k N :=
  letI := Classical.decPred (· ∈ D.nbhd)
  if hx : p.2 ∈ D.nbhd then mkMO (D.baseProj p.2 hx) (w ((p.1 : ℝ) • y) p.2) else f p.2

private lemma continuous_perturbHomotopyFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : C(E, MO k N)} {S_dom C : Set E} (D : SmoothNearZeroData f S_dom)
    {w : EuclideanSpace ℝ (Fin k) → E → EuclideanSpace ℝ (Fin N)}
    (hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin k) × E => w p.1 p.2) (Set.univ ×ˢ D.nbhd))
    (y : EuclideanSpace ℝ (Fin k)) (hC_closed : IsClosed C) (hC_sub : C ⊆ D.nbhd)
    (hw_out : ∀ t : unitInterval, ∀ x, x ∉ C → perturbHomotopyFun D w y (t, x) = f x) :
    Continuous (perturbHomotopyFun D w y) := by
  rw [continuous_iff_continuousAt]; rintro ⟨t₀, x₀⟩
  by_cases hx₀ : x₀ ∈ D.nbhd
  · have hcont_D : ContinuousOn (perturbHomotopyFun D w y) ((univ : Set unitInterval) ×ˢ D.nbhd) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hP_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ D.nbhd : Set (unitInterval × E)) =>
          D.baseProj p.1.2 p.2.2) := by
        have hcomp : Continuous (fun p : ((univ : Set unitInterval) ×ˢ D.nbhd : Set (unitInterval × E)) =>
            grEmbed k N (D.baseProj p.1.2 p.2.2)) :=
          (D.contDiffOn_base.continuousOn.comp_continuous (continuous_snd.comp continuous_subtype_val)
            fun p => p.2.2).congr fun p => D.baseEmb_eq p.1.2 p.2.2
        exact ((contMDiff_grEmbed k N).continuous.isClosedEmbedding
          (grEmbed_injective k N)).continuous_iff.mpr hcomp
      have hw_c : Continuous (fun p : ((univ : Set unitInterval) ×ˢ D.nbhd : Set (unitInterval × E)) =>
          w ((p.1.1 : ℝ) • y) p.1.2) :=
        hw_cont.comp_continuous
          (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).smul continuous_const).prodMk
            (continuous_snd.comp continuous_subtype_val)) fun p => ⟨mem_univ _, p.2.2⟩
      exact ((continuous_mkMO k N).comp (hP_c.prodMk hw_c)).congr fun p => by
        have hp2 : p.1.2 ∈ D.nbhd := p.2.2
        change mkMO (D.baseProj p.1.2 hp2) (w ((p.1.1 : ℝ) • y) p.1.2) =
          perturbHomotopyFun D w y p.1
        unfold perturbHomotopyFun; split_ifs; rfl
    exact hcont_D.continuousAt ((isOpen_univ.prod D.isOpen_nbhd).mem_nhds ⟨mem_univ _, hx₀⟩)
  · have hxC : x₀ ∈ Cᶜ := fun hc => hx₀ (hC_sub hc)
    have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ Cᶜ) := isOpen_univ.prod hC_closed.isOpen_compl
    exact (f.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds (x := (t₀, x₀)) ⟨mem_univ t₀, hxC⟩)
        fun p hp => hw_out p.1 p.2 hp.2)

private lemma exists_delta_preserve_transverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k N : ℕ} {f : E → MO k N} {S_dom A : Set E} (D : SmoothNearZeroData f S_dom)
    (hA_compact : IsCompact A) (hA_sub : A ⊆ D.nbhd) (hA_tr : ∀ x ∈ A, IsTransverseToZeroAt D x)
    {w : EuclideanSpace ℝ (Fin k) → E → EuclideanSpace ℝ (Fin N)}
    (hw_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E => w p.1 p.2) (Set.univ ×ˢ D.nbhd))
    (hw0 : ∀ x, w 0 x = D.fiberVec x) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ x ∈ A,
      w y x = 0 → ∃ e' : Fin k ⊕ Fin (N - k) ≃ Fin N,
        (∃ hxD : x ∈ D.nbhd, D.baseProj x hxD ∈ grChartSource e') ∧
        Surjective (fderiv ℝ (tautProjCLM e' ∘ w y) x) :=
  exists_uniform_delta_of_local hA_compact fun x hxA => by
    have hxD : x ∈ D.nbhd := hA_sub hxA
    by_cases hv0 : D.fiberVec x = 0
    · obtain ⟨e', he'⟩ := grChart_exists_mem (D.baseProj x hxD)
      have hsurj0 : Surjective (fderiv ℝ (tautProjCLM e' ∘ D.fiberVec) x) := (hA_tr x hxA).2 hv0 e' he'
      have hdet_cont : ContinuousAt (fun z => (block11 e' (euclidToMat (D.baseEmb z))).det) x :=
        (continuousOn_matrix_det fun a b =>
          (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (e' (Sum.inl b), e' (Sum.inl a)))).continuous.comp_continuousOn
            D.contDiffOn_base.continuousOn).continuousAt (D.isOpen_nbhd.mem_nhds hxD)
      have hdet0 : (block11 e' (euclidToMat (D.baseEmb x))).det ≠ 0 := by
        rw [D.baseEmb_eq x hxD, euclidToMat_grEmbed]; exact he'
      obtain ⟨r₁, hr₁, hr₁_det⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0))
      let G : EuclideanSpace ℝ (Fin k) × E → EuclideanSpace ℝ (Fin k) :=
        fun p => tautProjCLM e' (w p.1 p.2)
      have hG_cd : ContDiffOn ℝ ∞ G (Set.univ ×ˢ D.nbhd) :=
        (tautProjCLM e').contDiff.comp_contDiffOn hw_cd
      let dG : EuclideanSpace ℝ (Fin k) × E → (E →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
        fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k)) E)
      have hdG_eq : ∀ y, ∀ z ∈ D.nbhd, dG (y, z) = fderiv ℝ (tautProjCLM e' ∘ w y) z := fun y z hz => by
        have hd : DifferentiableAt ℝ G (y, z) :=
          (hG_cd.contDiffAt ((isOpen_univ.prod D.isOpen_nbhd).mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt (by simp)
        have hin : HasFDerivAt (fun z' : E => (y, z'))
            (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin k)) E) z :=
          (hasFDerivAt_const y z).prodMk (hasFDerivAt_id z)
        exact (hd.hasFDerivAt.comp z hin).fderiv.symm
      have hdG_cont : ContinuousAt dG (0, x) := by
        have hfd_cont := (hG_cd.fderiv_of_isOpen (m := ∞) (isOpen_univ.prod D.isOpen_nbhd) (by simp)).continuousOn
        exact (((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin k) × E)
          (EuclideanSpace ℝ (Fin k))).flip (ContinuousLinearMap.inr ℝ _ _)).continuous.comp_continuousOn
          hfd_cont).continuousAt ((isOpen_univ.prod D.isOpen_nbhd).mem_nhds ⟨mem_univ _, hxD⟩)
      have hsurj_dG : Surjective (dG (0, x)) := by
        rw [hdG_eq 0 x hxD]
        have heq0 : (tautProjCLM e' ∘ w 0) = (tautProjCLM e' ∘ D.fiberVec) := by
          funext z; simp [hw0]
        rwa [heq0]
      obtain ⟨r₂, hr₂, hr₂_surj⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (hdG_cont.preimage_mem_nhds (isOpen_setOf_surjective.mem_nhds hsurj_dG))
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy z hz hzA _ => ⟨e', ⟨hA_sub hzA, ?_⟩, ?_⟩⟩
      · have hne := hr₁_det (Metric.ball_subset_ball (min_le_left _ _) hz)
        change (block11 e' (euclidToMat (D.baseEmb z))).det ≠ 0 at hne
        rwa [D.baseEmb_eq z (hA_sub hzA), euclidToMat_grEmbed] at hne
      · rw [← hdG_eq y z (hA_sub hzA)]
        exact hr₂_surj (by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [dist_zero_right] using hy.trans_le (min_le_right _ _),
            (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)⟩)
    · have hv_ne : w 0 x ≠ 0 := by simpa [hw0] using hv0
      have hcont := hw_cd.continuousOn.continuousAt
        ((isOpen_univ.prod D.isOpen_nbhd).mem_nhds (x := (0, x)) ⟨mem_univ 0, hxD⟩)
      obtain ⟨r, hr, hr_ne⟩ := Metric.nhds_basis_ball.mem_iff.mp
        (hcont.preimage_mem_nhds (isOpen_ne.mem_nhds hv_ne))
      exact ⟨r, hr, fun y hy z hz _ hw0' => by
        have hmem : (y, z) ∈ Metric.ball (0, x) r := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa [dist_zero_right] using hy, Metric.mem_ball.mp hz⟩
        exact absurd hw0' (hr_ne hmem)⟩

private lemma exists_delta_mem_open {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace β] {k : ℕ} {U K : Set E} {O : Set β}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hO : IsOpen O)
    {F : EuclideanSpace ℝ (Fin k) × E → β} (hF : ContinuousOn F (Set.univ ×ˢ U))
    (h0 : ∀ x ∈ K, F (0, x) ∈ O) :
    ∃ δ > 0, ∀ y, ‖y‖ < δ → ∀ x ∈ K, F (y, x) ∈ O :=
  exists_uniform_delta_of_local hK fun x hx => by
    have hcont := hF.continuousAt ((isOpen_univ.prod hU).mem_nhds (x := (0, x)) ⟨mem_univ 0, hKU hx⟩)
    obtain ⟨r, hr, hr_mem⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hcont.preimage_mem_nhds (hO.mem_nhds (h0 x hx)))
    refine ⟨r, hr, fun y hy z hz _ => hr_mem ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [dist_zero_right] using hy, Metric.mem_ball.mp hz⟩

/-- **Single-chart Sard perturbation**: achieves transversality on `A ∪ B` while preserving the
base projection `D.baseProj`, the open neighborhood `D.nbhd`, the enclosing set `U_zero`, and the
values of `f` outside `tsupport ρ ⊆ V`. -/
theorem transverse_perturb_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m k N : ℕ} (eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    {f : C(E, MO k N)} {S_dom U_zero A B V W_B : Set E}
    (hS_closed : IsClosed S_dom) (hU_open : IsOpen U_zero)
    (hA_compact : IsCompact A) (hV_open : IsOpen V) (hWB_open : IsOpen W_B)
    (D : SmoothNearZeroData f S_dom)
    (hZ_sub : S_dom ∩ f ⁻¹' zeroSection k N ⊆ U_zero)
    (hA_sub : A ⊆ D.nbhd) (hA_tr : ∀ x ∈ A, IsTransverseToZeroAt D x)
    (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (hV_sub : V ⊆ D.nbhd) (hV_chart : ∀ x (hx : x ∈ V), D.baseProj x (hV_sub hx) ∈ grChartSource e)
    (hB_WB : B ⊆ W_B) (hWB_V : W_B ⊆ V)
    {ρ : E → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_one : ∀ x ∈ W_B, ρ x = 1) (hρ_supp : tsupport ρ ⊆ V) (hρ_compact : IsCompact (tsupport ρ)) :
    ∃ (g : C(E, MO k N)) (H : C(unitInterval × E, MO k N)) (Dg : SmoothNearZeroData g S_dom)
      (hnb : Dg.nbhd = D.nbhd),
      (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) ∧
      (∀ t x, x ∉ tsupport ρ → H (t, x) = f x) ∧
      (∀ t x, x ∈ tsupport ρ → H (t, x) ∈ openDiskMO k N 1) ∧
      (∀ x, Dg.baseEmb x = D.baseEmb x) ∧
      (∀ x (hx : x ∈ D.nbhd), Dg.baseProj x (hnb.symm ▸ hx) = D.baseProj x hx) ∧
      (S_dom ∩ g ⁻¹' zeroSection k N ⊆ U_zero) ∧
      (∀ x ∈ A ∪ B, IsTransverseToZeroAt Dg x) := by
  let C := tsupport ρ
  let Φ := tautPerturbShift e V D.baseEmb ρ
  have hΦ_zero_left : ∀ x, Φ (0, x) = 0 := tautPerturbShift_zero_left e V D.baseEmb ρ
  have hΦ_zero_out : ∀ y x, x ∉ C → Φ (y, x) = 0 := fun y _ hxC =>
    tautPerturbShift_zero_out e V D.baseEmb ρ y hxC
  have hΦ_cd : ContDiffOn ℝ ∞ Φ (Set.univ ×ˢ D.nbhd) :=
    contDiffOn_tautPerturbShift D e hV_open hV_sub hV_chart hρ_cd hρ_supp
  have hΦ_mem : ∀ y x (hx : x ∈ D.nbhd),
      (D.baseProj x hx).1 *ᵥ Φ (y, x) = (Φ (y, x) : Fin N → ℝ) := fun y x hx => by
    unfold Φ tautPerturbShift; split_ifs with hxV
    · have hP : euclidToMat (D.baseEmb x) = (D.baseProj x hx).1 := by
        rw [D.baseEmb_eq x hx, euclidToMat_grEmbed]
      rw [hP]
      change (D.baseProj x hx).1 *ᵥ (ρ x • (tautLiftVec e (D.baseProj x hx).1 y : Fin N → ℝ)) =
        ρ x • (tautLiftVec e (D.baseProj x hx).1 y : Fin N → ℝ)
      rw [Matrix.mulVec_smul, tautLiftVec_mem]
    · simp [Matrix.mulVec_zero]
  let w : EuclideanSpace ℝ (Fin k) → E → EuclideanSpace ℝ (Fin N) := fun y x => D.fiberVec x - Φ (y, x)
  have hw_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin k) × E => w p.1 p.2) (Set.univ ×ˢ D.nbhd) :=
    (D.contDiffOn_fiber.comp contDiff_snd.contDiffOn fun _ hp => hp.2).sub hΦ_cd
  have hw_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin k) × E => w p.1 p.2) (Set.univ ×ˢ D.nbhd) :=
    hw_cd.continuousOn
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ : ∃ δ₁ > 0, ∀ y, ‖y‖ < δ₁ → ∀ x ∈ C, ‖w y x‖ < 1 :=
    exists_delta_mem_open D.isOpen_nbhd hρ_compact (hρ_supp.trans hV_sub) isOpen_Iio
      (continuous_norm.comp_continuousOn hw_cont) fun x hx => by
        simpa [w, hΦ_zero_left] using D.fiberVec_norm_lt x (hV_sub (hρ_supp hx))
  let K_out : Set E := (S_dom ∩ C) \ U_zero
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ : ∃ δ₂ > 0, ∀ y, ‖y‖ < δ₂ → ∀ x ∈ K_out, w y x ≠ 0 :=
    exists_delta_mem_open D.isOpen_nbhd ((hρ_compact.inter_left hS_closed).diff hU_open)
      (fun _ hx => hV_sub (hρ_supp hx.1.2)) isOpen_ne hw_cont fun x hx => by
        rw [show w 0 x = D.fiberVec x by simp [w, hΦ_zero_left]]
        intro hv0; exact hx.2 (hZ_sub ⟨hx.1.1, (D.mem_zeroSection_iff (hV_sub (hρ_supp hx.1.2))).mpr hv0⟩)
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ :=
    exists_delta_preserve_transverse D hA_compact hA_sub hA_tr hw_cd
      (fun x => by simp [w, hΦ_zero_left])
  let δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  let U_m : Set (EuclideanSpace ℝ (Fin m)) := eE.symm ⁻¹' W_B
  have hUm_open : IsOpen U_m := hWB_open.preimage eE.symm.continuous
  let ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) :=
    fun u => tautProjCLM e (D.fiberVec (eE.symm u))
  have hψ_cd : ContDiffOn ℝ ∞ ψ U_m :=
    (tautProjCLM e).contDiff.comp_contDiffOn
      (D.contDiffOn_fiber.comp eE.symm.contDiff.contDiffOn fun _ hu => hV_sub (hWB_V hu))
  obtain ⟨y, hy_ball, hy_reg⟩ := (dense_setOf_isRegularValueOn hUm_open hψ_cd).inter_open_nonempty
    (Metric.ball 0 δ) Metric.isOpen_ball ⟨0, Metric.mem_ball_self hδ_pos⟩
  have hy_norm : ‖y‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
  have hy₁ : ‖y‖ < δ₁ := hy_norm.trans_le (min_le_left _ _)
  have hy₂ : ‖y‖ < δ₂ := hy_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hy₃ : ‖y‖ < δ₃ := hy_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hH_out : ∀ (t : unitInterval) (x : E), x ∉ tsupport ρ → perturbHomotopyFun D w y (t, x) = f x :=
    fun t x hxC => by
      unfold perturbHomotopyFun; split_ifs with hxD
      · simp only [w, hΦ_zero_out _ x hxC, sub_zero]; exact (D.eq_mkMO x hxD).symm
      · rfl
  let H : C(unitInterval × E, MO k N) :=
    ⟨perturbHomotopyFun D w y,
      continuous_perturbHomotopyFun D hw_cont y hρ_compact.isClosed (hρ_supp.trans hV_sub) hH_out⟩
  let g : C(E, MO k N) := ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hH0 : ∀ x, H (0, x) = f x := fun x => by
    change perturbHomotopyFun D w y (0, x) = f x
    unfold perturbHomotopyFun; split_ifs with hxD
    · simp only [Set.Icc.coe_zero, zero_smul, w, hΦ_zero_left, sub_zero]
      exact (D.eq_mkMO x hxD).symm
    · rfl
  have hg_D : ∀ x (hx : x ∈ D.nbhd), g x = mkMO (D.baseProj x hx) (w y x) := fun x hx => by
    change perturbHomotopyFun D w y (1, x) = _
    unfold perturbHomotopyFun; split_ifs with h
    · simp only [Set.Icc.coe_one, one_smul]
    · exact absurd hx h
  have hw_mem : ∀ x (hx : x ∈ D.nbhd), (D.baseProj x hx).1 *ᵥ w y x = (w y x : Fin N → ℝ) := fun x hx => by
    change (D.baseProj x hx).1 *ᵥ ((D.fiberVec x : Fin N → ℝ) - (Φ (y, x) : Fin N → ℝ)) = _
    rw [Matrix.mulVec_sub, D.fiberVec_mem x hx, hΦ_mem y x hx]; rfl
  have hw_lt : ∀ x, x ∈ D.nbhd → ‖w y x‖ < 1 := fun x hx => by
    by_cases hxC : x ∈ C
    · exact hδ₁ y hy₁ x hxC
    · simp only [w, hΦ_zero_out y x hxC, sub_zero]; exact D.fiberVec_norm_lt x hx
  have hg_zero_U : S_dom ∩ g ⁻¹' zeroSection k N ⊆ U_zero := by
    rintro x ⟨hxS, hxz⟩
    by_cases hxC : x ∈ C
    · by_contra hxU
      have hxD : x ∈ D.nbhd := hV_sub (hρ_supp hxC)
      change g x ∈ zeroSection k N at hxz
      rw [hg_D x hxD, mkMO_mem_zeroSection_iff, grProjVec_eq_self (hw_mem x hxD)] at hxz
      exact hδ₂ y hy₂ x ⟨⟨hxS, hxC⟩, hxU⟩ hxz
    · change g x ∈ zeroSection k N at hxz
      rw [show g x = f x from hH_out 1 x hxC] at hxz
      exact hZ_sub ⟨hxS, hxz⟩
  have hg_zero_D : S_dom ∩ g ⁻¹' zeroSection k N ⊆ D.nbhd := by
    rintro x ⟨hxS, hxz⟩
    by_cases hxC : x ∈ C
    · exact hV_sub (hρ_supp hxC)
    · change g x ∈ zeroSection k N at hxz
      rw [show g x = f x from hH_out 1 x hxC] at hxz
      exact D.zero_subset ⟨hxS, hxz⟩
  let Dg : SmoothNearZeroData g S_dom :=
    { nbhd := D.nbhd, isOpen_nbhd := D.isOpen_nbhd, zero_subset := hg_zero_D,
      baseProj := D.baseProj, baseEmb := D.baseEmb, fiberVec := w y,
      baseEmb_eq := D.baseEmb_eq, eq_mkMO := hg_D,
      fiberVec_mem := hw_mem, fiberVec_norm_lt := hw_lt,
      contDiffOn_base := D.contDiffOn_base,
      contDiffOn_fiber := hw_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx => ⟨mem_univ _, hx⟩ }
  have hAB : ∀ x ∈ A ∪ B, IsTransverseToZeroAt Dg x := by
    rintro x (hxA | hxB)
    · by_cases hw0 : w y x = 0
      · obtain ⟨e', ⟨hxD, he'⟩, hsurj⟩ := hδ₃ y hy₃ x hxA hw0
        exact isTransverseToZeroAt_of_chart Dg hxD e' he' (fun _ => hsurj)
      · exact ⟨hA_sub hxA, fun h => absurd h hw0⟩
    · have hxWB : x ∈ W_B := hB_WB hxB
      have hxV : x ∈ V := hWB_V hxWB
      have hxD : x ∈ D.nbhd := hV_sub hxV
      refine isTransverseToZeroAt_of_chart Dg hxD e (hV_chart x hxV) fun hw0 => ?_
      have heq_WB : (tautProjCLM e ∘ w y) =ᶠ[𝓝 x] fun z => ψ (eE z) - y := by
        filter_upwards [hWB_open.mem_nhds hxWB] with z hz
        have hzV : z ∈ V := hWB_V hz
        have hP : euclidToMat (D.baseEmb z) = (D.baseProj z (hV_sub hzV)).1 := by
          rw [D.baseEmb_eq z (hV_sub hzV), euclidToMat_grEmbed]
        change tautProjCLM e (D.fiberVec z - Φ (y, z)) = tautProjCLM e (D.fiberVec (eE.symm (eE z))) - y
        have hΦz : Φ (y, z) = tautLiftVec e (D.baseProj z (hV_sub hzV)).1 y := by
          unfold Φ tautPerturbShift; rw [if_pos hzV, hρ_one z hz, one_smul, hP]
        rw [eE.symm_apply_apply, map_sub, hΦz, tautProjCLM_tautLiftVec e (hV_chart z hzV)]
      have hψx : ψ (eE x) = y := by
        have h0 := heq_WB.self_of_nhds
        change tautProjCLM e (w y x) = ψ (eE x) - y at h0
        change w y x = 0 at hw0
        rw [hw0, map_zero] at h0; exact sub_eq_zero.mp h0.symm
      have hsurj_ψ : Surjective (fderiv ℝ ψ (eE x)) := hy_reg (eE x) (by simpa [U_m] using hxWB) hψx
      have hdψ : DifferentiableAt ℝ ψ (eE x) :=
        (hψ_cd.contDiffAt (hUm_open.mem_nhds (by simpa [U_m] using hxWB))).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (tautProjCLM e ∘ w y) x = (fderiv ℝ ψ (eE x)).comp eE.toContinuousLinearMap := by
        rw [heq_WB.fderiv_eq]
        exact ((hdψ.hasFDerivAt.comp x eE.toContinuousLinearMap.hasFDerivAt).sub_const y).fderiv
      change Surjective (fderiv ℝ (tautProjCLM e ∘ w y) x)
      rw [hfd_eq]; exact hsurj_ψ.comp eE.surjective
  refine ⟨g, H, Dg, rfl, hH0, fun _ => rfl, hH_out, fun t x hxC => ?_,
    fun _ => rfl, fun _ _ => rfl, hg_zero_U, hAB⟩
  change perturbHomotopyFun D w y (t, x) ∈ openDiskMO k N 1
  rw [show perturbHomotopyFun D w y (t, x) = _ from dif_pos (hV_sub (hρ_supp hxC)), mkMO_mem_openDiskMO_iff le_rfl]
  exact (norm_grProjVec_le _ _).trans_lt (hδ₁ ((t : ℝ) • y) (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) t.2.2).trans_lt hy₁) x hxC)

end SardPerturbationStep

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
