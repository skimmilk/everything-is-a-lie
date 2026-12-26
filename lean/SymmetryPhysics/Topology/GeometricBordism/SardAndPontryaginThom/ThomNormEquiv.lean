/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Lp.ProdLp
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TautologicalThom

/-!
# Change-of-Norm Homeomorphism on Thom Spaces and Euclidean Direct-Sum Suspension

1. `thomHomeomorphOfEquivNorm`: fiberwise radial rescaling `v ↦ (N₁ v / N₂ v) • v` (`0 ↦ 0`)
   between two continuously varying, uniformly equivalent, positively homogeneous fiber norms on a
   real vector bundle `E → B` induces `@ThomSpace B F E N₁ ≃ₜ @ThomSpace B F E N₂`.
2. `thomWithLpProdHomeomorph` and `thomEuclideanDirectSumRealHomeomorph`: comparing the Euclidean
   (`L²`) norm `√(‖v‖² + ‖w‖²)` on `WithLp 2 (E₁ b × E₂ b)` with `max ‖v‖ ‖w‖` via
   `1 ≤ √(a² + b²) / max a b ≤ √2` yields `Th(E ⊕₂ ℝ) ≃ₜ Σ(Th E)` with no compactness assumption.
3. `TautWhitneyFiber k n`: the `k`-fold Euclidean Whitney multiple `k γ₁` over
   `RealProjManifold n` with continuous `L²` fiber norm `√(∑ ‖vᵢ‖²)` and `VectorBundle ℝ` structure.
4. `thomSpace_suspension_and_rp_identities`: Euclidean direct-sum suspension combined with
   `Th(γ₁ over ℝℙⁿ) ≃ₜ ℝℙⁿ⁺¹` and `MO(1, n + 1) ≃ₜ ℝℙⁿ⁺¹`.
-/

noncomputable section

open Set Metric FiberBundle Topology
open scoped Manifold

namespace SymmetryPhysics.Topology.GeometricBordism.Thom

open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. General Change-of-Norm Homeomorphism on Thom Spaces -/

/-- Any continuous Riemannian bundle has a continuous fiber norm on its total space. -/
lemma continuous_norm_of_isContinuousRiemannianBundle {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] :
    Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖) := by
  have heq : (fun p : Bundle.TotalSpace F E => ‖p.2‖) = fun p => Real.sqrt (inner ℝ p.2 p.2) :=
    funext fun p => by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]; exact Real.continuous_sqrt.comp (continuous_id.inner_bundle continuous_id)

open Classical in
/-- Continuity of fiberwise radial rescaling `v ↦ (n₁ v / n₂ v) • v` (`0 ↦ 0`) on a real vector
bundle assuming `n₁ ≤ C * n₂`. -/
private lemma continuous_radialRescale {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (n₁ n₂ : ∀ b, E b → ℝ) (hn₁_nn : ∀ b v, 0 ≤ n₁ b v) (hn₂_nn : ∀ b v, 0 ≤ n₂ b v)
    (hn₂_z : ∀ b v, n₂ b v = 0 ↔ v = 0)
    (hn₁_c : Continuous (fun p : Bundle.TotalSpace F E => n₁ p.1 p.2))
    (hn₂_c : Continuous (fun p : Bundle.TotalSpace F E => n₂ p.1 p.2))
    (C : ℝ) (hle : ∀ b v, n₁ b v ≤ C * n₂ b v) :
    Continuous (fun p : Bundle.TotalSpace F E => Bundle.TotalSpace.mk' F p.1
      (if p.2 = 0 then (0 : E p.1) else (n₁ p.1 p.2 / n₂ p.1 p.2) • p.2)) := by
  let Φ : Bundle.TotalSpace F E → Bundle.TotalSpace F E := fun p =>
    Bundle.TotalSpace.mk' F p.1 (if p.2 = 0 then 0 else (n₁ p.1 p.2 / n₂ p.1 p.2) • p.2)
  rw [continuous_iff_continuousAt]; intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj F E).continuousAt, ?_⟩
  set t := trivializationAt F E p₀.1
  have hmem : ∀ᶠ p in 𝓝 p₀, p.1 ∈ t.baseSet :=
    ((FiberBundle.continuous_proj F E).isOpen_preimage _ t.open_baseSet).mem_nhds
      (mem_baseSet_trivializationAt F E p₀.1)
  have ht_snd : ContinuousAt (fun p : Bundle.TotalSpace F E => (t p).2) p₀ :=
    ((FiberBundle.continuousAt_totalSpace (F := F) (E := E) id).mp continuousAt_id).2
  have hlin : ∀ {b : B} (_ : b ∈ t.baseSet) (v : E b),
      (t (Bundle.TotalSpace.mk' F b v)).2 = t.linearMapAt ℝ b v :=
    fun hb v => by rw [Bundle.Trivialization.linearMapAt_apply, if_pos hb]
  have ht_eq : ∀ p : Bundle.TotalSpace F E, p.1 ∈ t.baseSet →
      (t (Φ p)).2 = if p.2 = 0 then (0 : F) else (n₁ p.1 p.2 / n₂ p.1 p.2) • (t p).2 := by
    intro p hp
    change (t (Bundle.TotalSpace.mk' F p.1 _)).2 = _; rw [hlin hp]
    split_ifs with hv
    · exact map_zero (t.linearMapAt ℝ p.1)
    · rw [map_smul, ← hlin hp p.2]
  by_cases hv₀ : p₀.2 = 0
  · have hzero : (t p₀).2 = 0 := by
      rw [hlin (mem_baseSet_trivializationAt F E p₀.1) p₀.2, hv₀, map_zero]
    rw [ContinuousAt, ht_eq p₀ (mem_baseSet_trivializationAt F E p₀.1), if_pos hv₀]
    refine squeeze_zero_norm' (a := fun p => max C 0 * ‖(t p).2‖) ?_
      (by simpa [hzero] using (tendsto_const_nhds (x := max C 0)).mul ht_snd.norm)
    filter_upwards [hmem] with p hp
    rw [ht_eq p hp]
    split_ifs with hv
    · simpa using mul_nonneg (le_max_right C 0) (norm_nonneg (t p).2)
    · have hpos : 0 < n₂ p.1 p.2 :=
        lt_of_le_of_ne (hn₂_nn p.1 p.2) (Ne.symm (mt (hn₂_z p.1 p.2).mp hv))
      have hdiv_le : n₁ p.1 p.2 / n₂ p.1 p.2 ≤ max C 0 :=
        ((div_le_iff₀ hpos).mpr (hle p.1 p.2)).trans (le_max_left C 0)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hn₁_nn p.1 p.2) hpos.le)]
      exact mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)
  · have hn2_ne : n₂ p₀.1 p₀.2 ≠ 0 := mt (hn₂_z p₀.1 p₀.2).mp hv₀
    refine ((hn₁_c.continuousAt.div hn₂_c.continuousAt hn2_ne).smul ht_snd).congr ?_
    filter_upwards [hmem, (isOpen_ne.preimage hn₂_c).mem_nhds hn2_ne] with p hp hne
    rw [ht_eq p hp, if_neg (fun h => hne ((hn₂_z p.1 p.2).mpr h))]; rfl

/-- Change-of-norm homeomorphism on Thom spaces via fiberwise radial rescaling
`v ↦ (N₁ v / N₂ v) • v` (`0 ↦ 0`). -/
def thomHomeomorphOfEquivNorm {B F : Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (N₁ N₂ : ∀ b, Norm (E b))
    (h₁_nn : ∀ b (v : E b), 0 ≤ (N₁ b).norm v) (h₂_nn : ∀ b (v : E b), 0 ≤ (N₂ b).norm v)
    (h₁_z : ∀ b (v : E b), (N₁ b).norm v = 0 ↔ v = 0) (h₂_z : ∀ b (v : E b), (N₂ b).norm v = 0 ↔ v = 0)
    (h₁_s : ∀ b (r : ℝ) (v : E b), (N₁ b).norm (r • v) = |r| * (N₁ b).norm v)
    (h₂_s : ∀ b (r : ℝ) (v : E b), (N₂ b).norm (r • v) = |r| * (N₂ b).norm v)
    (h₁_c : Continuous (fun p : Bundle.TotalSpace F E => (N₁ p.1).norm p.2))
    (h₂_c : Continuous (fun p : Bundle.TotalSpace F E => (N₂ p.1).norm p.2))
    (c C : ℝ) (hc : 0 < c)
    (hle₁ : ∀ b (v : E b), c * (N₂ b).norm v ≤ (N₁ b).norm v)
    (hle₂ : ∀ b (v : E b), (N₁ b).norm v ≤ C * (N₂ b).norm v) :
    @ThomSpace B F E N₁ ≃ₜ @ThomSpace B F E N₂ := by
  classical
  let n₁ : ∀ b, E b → ℝ := fun b => (N₁ b).norm
  let n₂ : ∀ b, E b → ℝ := fun b => (N₂ b).norm
  have hcancel : ∀ {m₁ m₂ : ∀ b, E b → ℝ},
      (∀ b v, 0 ≤ m₁ b v) → (∀ b v, 0 ≤ m₂ b v) →
      (∀ b v, m₁ b v = 0 ↔ v = 0) → (∀ b v, m₂ b v = 0 ↔ v = 0) →
      (∀ b (r : ℝ) v, m₁ b (r • v) = |r| * m₁ b v) → (∀ b (r : ℝ) v, m₂ b (r • v) = |r| * m₂ b v) →
      ∀ (b : B) (v : E b), let w : E b := if v = 0 then 0 else (m₁ b v / m₂ b v) • v
        (if w = 0 then (0 : E b) else (m₂ b w / m₁ b w) • w) = v :=
    fun {m₁ m₂} hm₁_nn hm₂_nn hm₁_z hm₂_z hm₁_s hm₂_s b v => by
    by_cases hv : v = 0
    · simp [hv]
    · have h1pos : 0 < m₁ b v := lt_of_le_of_ne (hm₁_nn b v) (Ne.symm (mt (hm₁_z b v).mp hv))
      have h2pos : 0 < m₂ b v := lt_of_le_of_ne (hm₂_nn b v) (Ne.symm (mt (hm₂_z b v).mp hv))
      have hrpos : 0 < m₁ b v / m₂ b v := div_pos h1pos h2pos
      simp only [if_neg hv, if_neg (smul_ne_zero hrpos.ne' hv), hm₁_s, hm₂_s, abs_of_pos hrpos]
      rw [smul_smul, show m₁ b v / m₂ b v * m₂ b v / (m₁ b v / m₂ b v * m₁ b v) * (m₁ b v / m₂ b v) = 1 by
        rw [div_mul_cancel₀ _ h2pos.ne', div_mul_eq_mul_div, mul_comm (m₁ b v),
          div_self (mul_ne_zero hrpos.ne' h1pos.ne')], one_smul]
  let eTot : Bundle.TotalSpace F E ≃ₜ Bundle.TotalSpace F E :=
    { toFun := fun p => Bundle.TotalSpace.mk' F p.1 (if p.2 = 0 then 0 else (n₁ p.1 p.2 / n₂ p.1 p.2) • p.2)
      invFun := fun p => Bundle.TotalSpace.mk' F p.1 (if p.2 = 0 then 0 else (n₂ p.1 p.2 / n₁ p.1 p.2) • p.2)
      left_inv := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (hcancel h₁_nn h₂_nn h₁_z h₂_z h₁_s h₂_s b v))
      right_inv := fun ⟨b, v⟩ => Bundle.TotalSpace.ext rfl (heq_of_eq (hcancel h₂_nn h₁_nn h₂_z h₁_z h₂_s h₁_s b v))
      continuous_toFun := continuous_radialRescale n₁ n₂ h₁_nn h₂_nn h₂_z h₁_c h₂_c C hle₂
      continuous_invFun := continuous_radialRescale n₂ n₁ h₂_nn h₁_nn h₁_z h₂_c h₁_c c⁻¹
        fun b v => by rw [inv_mul_eq_div, le_div_iff₀' hc]; exact hle₁ b v }
  refine @thomHomeomorphOfTotalHomeo B B F F E E _ _ N₁ N₂ eTot fun p => ?_
  change (N₂ p.1).norm (if p.2 = 0 then 0 else (n₁ p.1 p.2 / n₂ p.1 p.2) • p.2) = (N₁ p.1).norm p.2
  by_cases hv : p.2 = 0
  · rw [if_pos hv, hv, (h₁_z p.1 0).mpr rfl, (h₂_z p.1 0).mpr rfl]
  · have h2pos : 0 < n₂ p.1 p.2 := lt_of_le_of_ne (h₂_nn p.1 p.2) (Ne.symm (mt (h₂_z p.1 p.2).mp hv))
    rw [if_neg hv, h₂_s, abs_of_nonneg (div_nonneg (h₁_nn p.1 p.2) h2pos.le),
      div_mul_cancel₀ _ h2pos.ne']

/-! ### 2. Euclidean (`WithLp 2`) Product Bundles and Direct-Sum Suspension -/

private def withLpProdOfLp {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
    (p : Bundle.TotalSpace (WithLp 2 (F₁ × F₂)) (fun b => WithLp 2 (E₁ b × E₂ b))) :
    Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b) :=
  Bundle.TotalSpace.mk' (F₁ × F₂) p.1 (@WithLp.ofLp 2 (E₁ p.1 × E₂ p.1) p.2)

instance instTopologicalSpaceWithLpProd {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b))] :
    TopologicalSpace (Bundle.TotalSpace (WithLp 2 (F₁ × F₂)) (fun b => WithLp 2 (E₁ b × E₂ b))) :=
  TopologicalSpace.induced (withLpProdOfLp (F₁ := F₁) (F₂ := F₂)) inferInstance

/-- Canonical total-space homeomorphism forgetting the `WithLp 2` wrapper on product fibers. -/
def withLpProdTotalHomeomorph {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b))] :
    Bundle.TotalSpace (WithLp 2 (F₁ × F₂)) (fun b => WithLp 2 (E₁ b × E₂ b)) ≃ₜ
      Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b) where
  toFun := withLpProdOfLp
  invFun q := Bundle.TotalSpace.mk' (WithLp 2 (F₁ × F₂)) q.1 (WithLp.toLp 2 q.2)
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := IsInducing.continuous (⟨rfl⟩ : IsInducing (withLpProdOfLp (F₁ := F₁) (F₂ := F₂)))
  continuous_invFun :=
    (⟨rfl⟩ : IsInducing (withLpProdOfLp (F₁ := F₁) (F₂ := F₂))).continuous_iff.mpr continuous_id

private lemma max_le_sqrt_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
  max_le ((Real.sqrt_sq ha).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))
    ((Real.sqrt_sq hb).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith)))

private lemma sqrt_add_sq_le_sqrt_two_mul_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt 2 * max a b := by
  refine (Real.sqrt_le_iff).mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (le_trans ha (le_max_left a b)), ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [sq_le_sq' (by linarith [le_max_left a b]) (le_max_left a b),
    sq_le_sq' (by linarith [le_max_right a b]) (le_max_right a b)]

/-- For any two normed real vector bundles `E₁, E₂ → B` with continuous fiber norms, the Euclidean
(`L²`) Whitney sum Thom space is homeomorphic to the product-norm Thom space. -/
def thomWithLpProdHomeomorph {B : Type*} [TopologicalSpace B]
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] {E₁ : B → Type*} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)]
    [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℝ (E₁ b)] [FiberBundle F₁ E₁]
    [VectorBundle ℝ F₁ E₁] {E₂ : B → Type*} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)] [FiberBundle F₂ E₂]
    [VectorBundle ℝ F₂ E₂]
    (hnorm₁ : Continuous (fun p : Bundle.TotalSpace F₁ E₁ => ‖p.2‖))
    (hnorm₂ : Continuous (fun p : Bundle.TotalSpace F₂ E₂ => ‖p.2‖)) :
    ThomSpace (WithLp 2 (F₁ × F₂)) (fun b => WithLp 2 (E₁ b × E₂ b)) ≃ₜ
      ThomSpace (F₁ × F₂) (fun b => E₁ b × E₂ b) := by
  let N_L2 : ∀ b, Norm (E₁ b × E₂ b) := fun b => ⟨fun v => ‖WithLp.toLp 2 v‖⟩
  let N_max : ∀ b, Norm (E₁ b × E₂ b) := fun b => Prod.toNorm
  have h1_c := hnorm₁.comp (continuous_fst.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous)
  have h2_c := hnorm₂.comp (continuous_snd.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous)
  have hL2_eq : ∀ b (v : E₁ b × E₂ b), (N_L2 b).norm v = Real.sqrt (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) :=
    fun b v => WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 v)
  have hL2_c : Continuous (fun p : Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b) => (N_L2 p.1).norm p.2) := by
    convert Real.continuous_sqrt.comp ((h1_c.pow 2).add (h2_c.pow 2)) using 1; exact funext fun p => hL2_eq p.1 p.2
  have hmax_c : Continuous (fun p : Bundle.TotalSpace (F₁ × F₂) (fun b => E₁ b × E₂ b) => (N_max p.1).norm p.2) := by
    convert h1_c.max h2_c using 1; exact funext fun p => Prod.norm_def p.2
  refine (@thomHomeomorphOfTotalHomeo B B (WithLp 2 (F₁ × F₂)) (F₁ × F₂)
      (fun b => WithLp 2 (E₁ b × E₂ b)) (fun b => E₁ b × E₂ b) _ _ _ N_L2
      withLpProdTotalHomeomorph fun _ => rfl).trans <|
    thomHomeomorphOfEquivNorm N_L2 N_max
      (fun _ v => norm_nonneg (WithLp.toLp 2 v)) (fun _ v => norm_nonneg v)
      (fun _ v => by change ‖WithLp.toLp 2 v‖ = 0 ↔ v = 0; rw [norm_eq_zero]; exact (WithLp.linearEquiv 2 ℝ _).symm.map_eq_zero_iff)
      (fun _ v => norm_eq_zero)
      (fun _ r v => by change ‖r • WithLp.toLp 2 v‖ = |r| * ‖WithLp.toLp 2 v‖; rw [norm_smul, Real.norm_eq_abs])
      (fun _ r v => by change ‖r • v‖ = |r| * ‖v‖; rw [norm_smul, Real.norm_eq_abs])
      hL2_c hmax_c 1 (Real.sqrt 2) one_pos
      (fun _ v => by rw [one_mul, hL2_eq]; exact max_le_sqrt_add_sq (norm_nonneg _) (norm_nonneg _))
      (fun _ v => by rw [hL2_eq]; exact sqrt_add_sq_le_sqrt_two_mul_max (norm_nonneg _) (norm_nonneg _))

/-- Euclidean direct-sum suspension theorem: for any real vector bundle `E → B` with continuous
fiber norm, the Euclidean (`L²`) direct sum `E ⊕₂ ℝ` satisfies `Th(E ⊕₂ ℝ) ≃ₜ Σ(Th E)`. -/
def thomEuclideanDirectSumRealHomeomorph {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*}
    [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    ThomSpace (WithLp 2 (F × ℝ)) (fun b => WithLp 2 (E b × Bundle.Trivial B ℝ b)) ≃ₜ
      ReducedSuspension (ThomSpace F E) (thomBasepoint F E) :=
  (thomWithLpProdHomeomorph hnorm
    (continuous_norm.comp (continuous_snd.comp (Bundle.Trivial.homeomorphProd B ℝ).continuous))).trans
    thomDirectSumRealHomeomorph

/-! ### 3. `k`-Fold Euclidean Whitney Multiple `k γ₁` over `ℝℙⁿ` -/

/-- Fiber of the `k`-fold Euclidean Whitney multiple `k γ₁` over `ℝℙⁿ` with the `L²` norm. -/
abbrev TautWhitneyFiber (k n : ℕ) (p : RealProjManifold n) : Type :=
  PiLp 2 (fun _ : Fin k => TautFiber 1 (n + 1) (realProjHomeomorphGrassmannian n p))

/-- Ambient embedding of `k γ₁` into `ℝℙⁿ × (ℝ^{n+1})^k` with the `L²` norm. -/
def tautWhitneyEmbed (k n : ℕ) (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n)) :
    RealProjManifold n × PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) :=
  (p.1, WithLp.toLp 2 (fun i : Fin k => (p.2 i).1))

instance instTopologicalSpaceTautWhitneyTotal (k n : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n)) :=
  TopologicalSpace.induced (tautWhitneyEmbed k n) inferInstance

lemma isInducing_tautWhitneyEmbed (k n : ℕ) : IsInducing (tautWhitneyEmbed k n) := ⟨rfl⟩

/-- Explicit Euclidean (`L²`) norm formula on fibers of `TautWhitneyFiber k n`. -/
lemma tautWhitneyFiber_norm_eq (k n : ℕ) (p : RealProjManifold n) (v : TautWhitneyFiber k n p) :
    ‖v‖ = Real.sqrt (∑ i : Fin k, ‖v i‖ ^ 2) := PiLp.norm_eq_of_L2 v

/-- The Euclidean fiber norm on `TautWhitneyFiber k n` is continuous on its total space. -/
lemma continuous_tautWhitneyFiber_norm (k n : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n) => ‖p.2‖) := by
  have heq : (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n) => ‖p.2‖) =
      fun p => ‖(tautWhitneyEmbed k n p).2‖ := funext fun p => by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; rfl
  rw [heq]; exact continuous_norm.comp (continuous_snd.comp (isInducing_tautWhitneyEmbed k n).continuous)

/-- Local linear trivialization of `TautWhitneyFiber k n` over the pulled-back Grassmannian chart. -/
def tautWhitneyTriv (k n : ℕ) (e : Fin 1 ⊕ Fin ((n + 1) - 1) ≃ Fin (n + 1)) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin k))
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n) → RealProjManifold n) := by
  let h := realProjHomeomorphGrassmannian n
  exact
    { toFun := fun p => (p.1, WithLp.toLp 2 (fun i : Fin k => (tautProj e (p.2 i).1) 0))
      invFun := fun q => Bundle.TotalSpace.mk q.1 (WithLp.toLp 2 (fun i : Fin k =>
        tautLift e (h q.1) (WithLp.toLp 2 (fun _ : Fin 1 => q.2 i))))
      source := Bundle.TotalSpace.proj ⁻¹' (h ⁻¹' grChartSource e)
      target := (h ⁻¹' grChartSource e) ×ˢ Set.univ
      map_source' := fun _ hp => ⟨hp, mem_univ _⟩, map_target' := fun _ hq => hq.1
      left_inv' := fun ⟨p, v⟩ hp => Bundle.TotalSpace.ext rfl (heq_of_eq (PiLp.ext fun i => by
        change tautLift e (h p) (WithLp.toLp 2 (fun _ : Fin 1 => (tautProj e (v i).1) 0)) = v i
        rw [show WithLp.toLp 2 (fun _ : Fin 1 => (tautProj e (v i).1) 0) = tautProj e (v i).1 from
          PiLp.ext fun j => by fin_cases j; rfl]; exact tautLift_tautProj e hp (v i)))
      right_inv' := fun ⟨p, w⟩ hq => Prod.ext rfl (PiLp.ext fun i => by
        change (tautProj e (tautLift e (h p) (WithLp.toLp 2 (fun _ : Fin 1 => w i))).1) 0 = w i
        rw [tautProj_tautLift e hq.1])
      open_source := ((isOpen_grChartSource e).preimage h.continuous).preimage
        (continuous_fst.comp (isInducing_tautWhitneyEmbed k n).continuous)
      open_target := ((isOpen_grChartSource e).preimage h.continuous).prod isOpen_univ
      continuousOn_toFun := ((continuous_fst.comp (isInducing_tautWhitneyEmbed k n).continuous).prodMk <|
        (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i =>
          (EuclideanSpace.proj (e (Sum.inl 0))).continuous.comp <| (PiLp.continuous_apply 2 _ i).comp <|
            continuous_snd.comp (isInducing_tautWhitneyEmbed k n).continuous).continuousOn
      continuousOn_invFun := by
        rw [(isInducing_tautWhitneyEmbed k n).continuousOn_iff]
        refine continuousOn_fst.prodMk <| (PiLp.continuous_toLp 2 _).comp_continuousOn <|
          continuousOn_pi.mpr fun i =>
            (continuous_snd.comp (isInducing_tautEmbed 1 (n + 1)).continuous).comp_continuousOn
              ((tautTriv e).continuousOn_invFun.comp
                ((h.continuous.comp continuous_fst).prodMk <| (PiLp.continuous_toLp 2 _).comp <|
                  continuous_pi fun _ => (EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
                fun _ hq => ⟨hq.1, mem_univ _⟩)
      baseSet := h ⁻¹' grChartSource e, open_baseSet := (isOpen_grChartSource e).preimage h.continuous
      source_eq := rfl, target_eq := rfl, proj_toFun := fun _ _ => rfl }

instance instTautWhitneyTrivIsLinear (k n : ℕ) (e : Fin 1 ⊕ Fin ((n + 1) - 1) ≃ Fin (n + 1)) :
    (tautWhitneyTriv k n e).IsLinear ℝ where
  linear _ _ := { map_add := fun _ _ => PiLp.ext fun _ => rfl, map_smul := fun _ _ => PiLp.ext fun _ => rfl }

instance instFiberBundleTautWhitneyFiber (k n : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n) where
  totalSpaceMk_isInducing' p := by
    rw [isInducing_iff_nhds]; intro v
    rw [(isInducing_tautWhitneyEmbed k n).nhds_eq_comap, Filter.comap_comap]
    change 𝓝 v = Filter.comap (fun w : TautWhitneyFiber k n p =>
      (p, WithLp.toLp 2 (fun i : Fin k => (w i).1))) (𝓝 (p, WithLp.toLp 2 (fun i : Fin k => (v i).1)))
    rw [nhds_prod_eq, Filter.comap_prod]; dsimp only [Function.comp_def]
    rw [Filter.comap_const_of_mem (fun _ ht => mem_of_mem_nhds ht), top_inf_eq]
    exact (show Isometry (fun w : TautWhitneyFiber k n p => WithLp.toLp 2 (fun i : Fin k => (w i).1))
      from fun _ _ => by rw [PiLp.edist_eq_of_L2, PiLp.edist_eq_of_L2]; rfl).isUniformInducing.isInducing.nhds_eq_comap v
  trivializationAtlas' := Set.range (tautWhitneyTriv k n)
  trivializationAt' p := tautWhitneyTriv k n (Classical.choose (grChart_exists_mem (realProjHomeomorphGrassmannian n p)))
  mem_baseSet_trivializationAt' p := Classical.choose_spec (grChart_exists_mem (realProjHomeomorphGrassmannian n p))
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

instance instVectorBundleTautWhitneyFiber (k n : ℕ) :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n) where
  trivialization_linear' t ht := by rcases ht.out with ⟨e, rfl⟩; infer_instance
  continuousOn_coordChange' t₁ t₂ ht₁ ht₂ := by
    rcases ht₁.out with ⟨e₁, rfl⟩; rcases ht₂.out with ⟨e₂, rfl⟩
    let h := realProjHomeomorphGrassmannian n
    have : MemTrivializationAtlas (tautTriv e₁) := ⟨⟨e₁, rfl⟩⟩
    have : MemTrivializationAtlas (tautTriv e₂) := ⟨⟨e₂, rfl⟩⟩
    let φ : RealProjManifold n → ℝ := fun p =>
      (Bundle.Trivialization.coordChangeL ℝ (tautTriv e₁) (tautTriv e₂) (h p) (EuclideanSpace.single 0 1)) 0
    have hφ_c : ContinuousOn φ ((h ⁻¹' grChartSource e₁) ∩ (h ⁻¹' grChartSource e₂)) :=
      ((EuclideanSpace.proj 0).continuous.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single 0 1)).continuous).comp_continuousOn
        ((continuousOn_coordChange (R := ℝ) (tautTriv e₁) (tautTriv e₂)).comp
          h.continuous.continuousOn fun _ hp => hp)
    refine (hφ_c.smul (continuousOn_const (c :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))))).congr fun p hp => ?_
    ext w i
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin k) => z i)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (tautWhitneyTriv k n e₁) (tautWhitneyTriv k n e₂) hp w)
    have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (tautTriv e₁) (tautTriv e₂) hp
        (WithLp.toLp 2 (fun _ : Fin 1 => w i)))
    have hw : WithLp.toLp 2 (fun _ : Fin 1 => w i) = w i • EuclideanSpace.single 0 (1 : ℝ) :=
      PiLp.ext fun j => by fin_cases j; simp
    change (Bundle.Trivialization.coordChangeL ℝ (tautWhitneyTriv k n e₁) (tautWhitneyTriv k n e₂) p w) i = φ p * w i
    rw [h1.trans h2.symm, hw, map_smul]; simp [φ, mul_comm]

/-! ### 4. Assembled Thom-Space Suspension and `ℝℙ` Identities -/

/-- Combined Thom-space suspension and real projective space identities:
1. For any real vector bundle `E → B` with continuous fiber norm, `Th(E ⊕₂ ℝ) ≃ₜ Σ(Th E)`.
2. For every `n : ℕ`, `Th(γ₁ over ℝℙⁿ) ≃ₜ ℝℙⁿ⁺¹`.
3. For every `n : ℕ`, `MO(1, n + 1) ≃ₜ ℝℙⁿ⁺¹`. -/
theorem thomSpace_suspension_and_rp_identities
    {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type*} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    Nonempty (ThomSpace (WithLp 2 (F × ℝ)) (fun b => WithLp 2 (E b × Bundle.Trivial B ℝ b)) ≃ₜ
      ReducedSuspension (ThomSpace F E) (thomBasepoint F E)) ∧
    (∀ n : ℕ, Nonempty (ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) ≃ₜ
      RealProjManifold (n + 1))) ∧
    (∀ n : ℕ, Nonempty (MO 1 (n + 1) ≃ₜ RealProjManifold (n + 1))) :=
  ⟨⟨thomEuclideanDirectSumRealHomeomorph hnorm⟩,
   fun n => ⟨thomTautLineHomeomorphRealProj n⟩,
   fun n => ⟨moOneHomeomorphRealProj n⟩⟩

/-! ### 5. Sanity Checks -/

/-- Euclidean suspension applies directly to `TautWhitneyFiber k n`. -/
example (k n : ℕ) :
    ThomSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
      (fun p => WithLp 2 (TautWhitneyFiber k n p × Bundle.Trivial (RealProjManifold n) ℝ p)) ≃ₜ
      ReducedSuspension (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k n))
        (thomBasepoint _ _) :=
  thomEuclideanDirectSumRealHomeomorph (continuous_tautWhitneyFiber_norm k n)

/-- Instantiation of `thomSpace_suspension_and_rp_identities` on `TautFiber k N`. -/
example (k N : ℕ) :
    Nonempty (ThomSpace (WithLp 2 (EuclideanSpace ℝ (Fin k) × ℝ))
      (fun P => WithLp 2 (TautFiber k N P × Bundle.Trivial (Grassmannian k N) ℝ P)) ≃ₜ
      ReducedSuspension (MO k N) (thomBasepoint _ _)) ∧
    (∀ n : ℕ, Nonempty (ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n) ≃ₜ
      RealProjManifold (n + 1))) ∧
    (∀ n : ℕ, Nonempty (MO 1 (n + 1) ≃ₜ RealProjManifold (n + 1))) :=
  thomSpace_suspension_and_rp_identities continuous_norm_of_isContinuousRiemannianBundle

end SymmetryPhysics.Topology.GeometricBordism.Thom
