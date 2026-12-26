/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PontryaginThomCollapse
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.SardTheorem

/-!
# Sharp-Dimension Easy Sard Fiber Perturbations (`1 ≤ k`, `n + k + 2 ≤ N`)

Refines the matrix Sard argument by projectivizing the rank-`k` normal fiber (giving `k - 1`
projective coordinates instead of `k`), achieving the sharp codimension bound `n + k + 2 ≤ N` for:

1. **Single homotopy matrix on any compact subset `K ⊆ U`** of a `d`-manifold immersed in
   `ℝ^{d+k}` (`1 ≤ k`, `d + k + 1 ≤ N`, covering both `n`-manifolds `d = n` and `(n + 1)`-manifold
   bordisms `d = n + 1`): `exists_goodMatrix_on_compact`.
2. **2-parameter matrix uniqueness on an `n`-manifold** (`1 ≤ k`, `n + k + 2 ≤ N`):
   `exists_connectingMatrix_on_compact`, connecting any two good matrices `P₀, P₁` via a
   piecewise-linear path `P₀ → Q → P₁` inside `Metric.ball 0 (1 / 2)`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section MatrixHelpers

private lemma easy_sard_measure_zero_on {m d : ℕ} (hmd : m < d)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' U) = 0 := by
  have hall : criticalSetOn f U = U := by
    ext x; simp only [criticalSetOn, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _ hsurj
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp at hle; omega
  rw [← hall]; exact sard_criticalValues_measure_zero hU hf

/-- Unflatten `ℝ^{m * N}` into an `N × m` matrix. -/
def vecToMat {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) : Matrix (Fin N) (Fin m) ℝ :=
  fun a j => P (finProdFinEquiv (j, a))

/-- Flatten an `N × m` matrix into `ℝ^{m * N}`. -/
def matToVec {m N : ℕ} (M : Matrix (Fin N) (Fin m) ℝ) : EuclideanSpace ℝ (Fin (m * N)) :=
  (WithLp.equiv 2 (Fin (m * N) → ℝ)).symm fun idx =>
    M (finProdFinEquiv.symm idx).2 (finProdFinEquiv.symm idx).1

lemma matToVec_vecToMat {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) :
    matToVec (vecToMat P) = P := by
  ext idx; simp only [matToVec, vecToMat, WithLp.equiv_symm_apply]
  exact congrArg P (finProdFinEquiv.apply_symm_apply idx)

/-- Continuous linear map `ℝ^m →L[ℝ] ℝ^N` represented by `P : ℝ^{m * N}`. -/
def vecToCLM {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N))) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin N → ℝ)).symm (vecToMat P *ᵥ v)
      map_add' := fun u v => by ext a; change (vecToMat P *ᵥ (u + v)) a = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c u => by ext a; change (vecToMat P *ᵥ (c • u)) a = _; rw [Matrix.mulVec_smul]; rfl }

lemma vecToCLM_add {m N : ℕ} (P Q : EuclideanSpace ℝ (Fin (m * N))) :
    vecToCLM (P + Q) = vecToCLM P + vecToCLM Q := by
  ext v a; simp only [vecToCLM, vecToMat, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, _root_.add_apply, WithLp.equiv_symm_apply, PiLp.add_apply,
    Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vecToCLM_smul {m N : ℕ} (c : ℝ) (P : EuclideanSpace ℝ (Fin (m * N))) :
    vecToCLM (c • P) = c • vecToCLM P := by
  ext v a; simp only [vecToCLM, vecToMat, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, _root_.smul_apply, WithLp.equiv_symm_apply, PiLp.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma continuous_vecToCLM (m N : ℕ) : Continuous (vecToCLM (m := m) (N := N)) :=
  (LinearMap.mk { toFun := vecToCLM, map_add' := vecToCLM_add } vecToCLM_smul).continuous_of_finiteDimensional

lemma norm_vecToCLM_le {m N : ℕ} (P : EuclideanSpace ℝ (Fin (m * N)))
    (v : EuclideanSpace ℝ (Fin m)) : ‖vecToCLM P v‖ ≤ ‖P‖ * ‖v‖ := by
  have hsq : ‖vecToCLM P v‖ ^ 2 ≤ (‖P‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hP_sum : ∑ idx : Fin (m * N), ‖P idx‖ ^ 2 = ∑ a : Fin N, ∑ j : Fin m, (vecToMat P a j) ^ 2 := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
        simp [vecToMat, Real.norm_eq_abs, sq_abs]
    rw [hP_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin m => vecToMat P a j) (fun j : Fin m => v j)
    have hv_eq : ∑ j : Fin m, (v j) ^ 2 = ∑ j : Fin m, ‖v j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have hlhs : ‖(vecToCLM P v) a‖ ^ 2 = (∑ j : Fin m, vecToMat P a j * v j) ^ 2 := by
      simp [vecToCLM, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    rw [hlhs, ← hv_eq]; exact hcs
  nlinarith [norm_nonneg (vecToCLM P v), mul_nonneg (norm_nonneg P) (norm_nonneg v)]

/-- Predicate asserting that `P_vec` has norm `< 1/2` and induces a fiberwise-injective two-stage
homotopy from `A` to `padVec` over `K`. -/
def IsGoodPerturbMatrix {d k N : ℕ} (hN0 : d + k ≤ N) {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    (E : U → EuclideanSpace ℝ (Fin (d + k)))
    (A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (K : Set U) (P_vec : EuclideanSpace ℝ (Fin ((d + k) * N))) : Prop :=
  ‖P_vec‖ < 1 / 2 ∧
  ∀ x ∈ K, ∀ v ∈ normalSubspace d E x, v ≠ 0 → ∀ r : ℝ, 0 ≤ r →
    vecToCLM P_vec v ≠ -(r • A x v + padVec hN0 v)

/-- Two-stage piecewise-linear homotopy `I × U → (ℝ^{d+k} →L[ℝ] ℝ^N)` from `A` to `padVec hN0`
determined by a perturbation matrix `P_vec`. -/
def matrixNormalHomotopy {d k N : ℕ} (hN0 : d + k ≤ N) {U : Type*}
    (A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (P_vec : EuclideanSpace ℝ (Fin ((d + k) * N))) (p : unitInterval × U) :
    EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let P := vecToCLM P_vec
  if (p.1 : ℝ) ≤ 1 / 2 then
    (1 - 2 * (p.1 : ℝ)) • A p.2 + (2 * (p.1 : ℝ)) • (padVec hN0 + P)
  else
    padVec hN0 + (2 - 2 * (p.1 : ℝ)) • P

lemma matrixNormalHomotopy_zero {d k N : ℕ} (hN0 : d + k ≤ N) {U : Type*}
    (A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (P_vec : EuclideanSpace ℝ (Fin ((d + k) * N))) (x : U) :
    matrixNormalHomotopy hN0 A P_vec (0, x) = A x := by
  change (if (0 : ℝ) ≤ 1 / 2 then _ else _) = A x
  rw [if_pos (by norm_num)]; ext v; simp

lemma matrixNormalHomotopy_one {d k N : ℕ} (hN0 : d + k ≤ N) {U : Type*}
    (A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (P_vec : EuclideanSpace ℝ (Fin ((d + k) * N))) (x : U) :
    matrixNormalHomotopy hN0 A P_vec (1, x) = padVec hN0 := by
  change (if (1 : ℝ) ≤ 1 / 2 then _ else _) = padVec hN0
  rw [if_neg (by norm_num)]; ext v; simp

lemma continuous_matrixNormalHomotopy {d k N : ℕ} (hN0 : d + k ≤ N)
    {U X : Type*} [TopologicalSpace U] [TopologicalSpace X]
    {A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))} (hA : Continuous A)
    {Pfn : X → EuclideanSpace ℝ (Fin ((d + k) * N))} (hP : Continuous Pfn) :
    Continuous (fun q : X × unitInterval × U => matrixNormalHomotopy hN0 A (Pfn q.1) q.2) := by
  let S₁ : Set (X × unitInterval × U) := {q | (q.2.1 : ℝ) ≤ 1 / 2}
  let S₂ : Set (X × unitInterval × U) := {q | 1 / 2 ≤ (q.2.1 : ℝ)}
  have hS₁ : IsClosed S₁ := isClosed_le (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
  have hPclm : Continuous (fun q : X × unitInterval × U => vecToCLM (Pfn q.1)) :=
    (continuous_vecToCLM (d + k) N).comp (hP.comp continuous_fst)
  have ht : Continuous (fun q : X × unitInterval × U => (q.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have h1 : Continuous (fun q : X × unitInterval × U =>
      (1 - 2 * (q.2.1 : ℝ)) • A q.2.2 + (2 * (q.2.1 : ℝ)) • (padVec hN0 + vecToCLM (Pfn q.1))) :=
    ((continuous_const.sub (continuous_const.mul ht)).smul (hA.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_const.mul ht).smul (continuous_const.add hPclm))
  have h2 : Continuous (fun q : X × unitInterval × U =>
      padVec hN0 + (2 - 2 * (q.2.1 : ℝ)) • vecToCLM (Pfn q.1)) :=
    continuous_const.add ((continuous_const.sub (continuous_const.mul ht)).smul hPclm)
  rw [← continuousOn_univ, ← (eq_univ_of_forall fun q : X × unitInterval × U => le_total (q.2.1 : ℝ) (1 / 2) :
    S₁ ∪ S₂ = Set.univ)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · exact h1.continuousOn.congr fun q hq => by
      have hq' : (q.2.1 : ℝ) ≤ 1 / 2 := hq
      dsimp only [matrixNormalHomotopy]; rw [if_pos hq']
  · exact h2.continuousOn.congr fun q hq => by
      dsimp only [matrixNormalHomotopy]; split_ifs with hle
      · have heq : (q.2.1 : ℝ) = 1 / 2 := le_antisymm hle hq
        ext v; simp [heq]; norm_num
      · rfl

lemma matrixNormalHomotopy_injective {d k N : ℕ} (hN0 : d + k ≤ N) {U : Type*} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) U]
    {E : U → EuclideanSpace ℝ (Fin (d + k))}
    {A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    {K : Set U} {P_vec : EuclideanSpace ℝ (Fin ((d + k) * N))}
    (hA_inj : ∀ x ∈ K, ∀ v ∈ normalSubspace d E x, A x v = 0 → v = 0)
    (hgood : IsGoodPerturbMatrix hN0 E A K P_vec)
    {s : unitInterval} {x : U} (hx : x ∈ K)
    {v : EuclideanSpace ℝ (Fin (d + k))} (hv : v ∈ normalSubspace d E x)
    (h0 : matrixNormalHomotopy hN0 A P_vec (s, x) v = 0) : v = 0 := by
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · have hL0' : (1 - 2 * (s : ℝ)) • A x v + (2 * (s : ℝ)) • (padVec hN0 v + vecToCLM P_vec v) = 0 := by
      have hL : matrixNormalHomotopy hN0 A P_vec (s, x) =
          (1 - 2 * (s : ℝ)) • A x + (2 * (s : ℝ)) • (padVec hN0 + vecToCLM P_vec) := if_pos hs
      rw [hL] at h0; exact h0
    by_cases hs0 : (s : ℝ) = 0
    · simp only [hs0, mul_zero, sub_zero, one_smul, zero_smul, add_zero] at hL0'
      exact hA_inj x hx v hv hL0'
    · have hs_pos : 0 < 2 * (s : ℝ) := by linarith [lt_of_le_of_ne s.2.1 (Ne.symm hs0)]
      by_contra hne
      have hdiv : ((1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) • A x v + (padVec hN0 v + vecToCLM P_vec v) = 0 := by
        have hmul := congrArg ((2 * (s : ℝ))⁻¹ • ·) hL0'
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul, smul_zero] at hmul
        rw [div_eq_inv_mul]; exact hmul
      have hsum : ((1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) • A x v + padVec hN0 v + vecToCLM P_vec v = 0 := by
        rw [add_assoc]; exact hdiv
      exact hgood.2 x hx v hv hne ((1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) (div_nonneg (by linarith) hs_pos.le)
        (eq_neg_of_add_eq_zero_right hsum)
  · push Not at hs
    have hL : matrixNormalHomotopy hN0 A P_vec (s, x) = padVec hN0 + (2 - 2 * (s : ℝ)) • vecToCLM P_vec :=
      if_neg (not_le.mpr hs)
    rw [hL] at h0
    by_contra hne
    have ht0 : 0 ≤ 2 - 2 * (s : ℝ) := by linarith [s.2.2]
    have ht1 : 2 - 2 * (s : ℝ) ≤ 1 := by linarith
    have h2 : ‖(2 - 2 * (s : ℝ)) • vecToCLM P_vec v‖ ≤ (1 / 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      have hP_le : ‖vecToCLM P_vec v‖ ≤ (1 / 2) * ‖v‖ :=
        (norm_vecToCLM_le P_vec v).trans (mul_le_mul_of_nonneg_right hgood.1.le (norm_nonneg v))
      exact (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)).trans (by simpa using hP_le)
    have h3 : padVec hN0 v = -((2 - 2 * (s : ℝ)) • vecToCLM P_vec v) := eq_neg_of_add_eq_zero_left h0
    have h4 : ‖v‖ ≤ (1 / 2) * ‖v‖ := by
      calc ‖v‖ = ‖padVec hN0 v‖ := (norm_padVec hN0 v).symm
        _ = ‖(2 - 2 * (s : ℝ)) • vecToCLM P_vec v‖ := by rw [h3, norm_neg]
        _ ≤ (1 / 2) * ‖v‖ := h2
    linarith [norm_pos_iff.mpr hne]

end MatrixHelpers

/-! ### 1. Sharp-Dimension Sard Measure-Zero Lemma for Parameterized Fiber Constraints -/

section SharpSardCore

private lemma measure_zero_fiber_constraint {d k N p : ℕ} (hk : 1 ≤ k) (hdim : d + (k - 1) + p < N)
    {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] [IsManifold (𝓡 d) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (d + k))} (hE : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ E)
    (himm : ∀ x : U, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) E x))
    {K : Set U} (hK : IsCompact K)
    {O_par : Set (EuclideanSpace ℝ (Fin p))} (hO_open : IsOpen O_par)
    {R : U × EuclideanSpace ℝ (Fin p) → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hR_cd : ContMDiffOn ((𝓡 d).prod (𝓡 p))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ R (Set.univ ×ˢ O_par)) :
    volume {Q : EuclideanSpace ℝ (Fin ((d + k) * N)) |
      ∃ x ∈ K, ∃ v ∈ normalSubspace d E x, v ≠ 0 ∧ ∃ y ∈ O_par, vecToCLM Q v = R (x, y) v} = 0 := by
  let m : ℕ := d + k
  let m₁ : ℕ := m - 1; have hm_eq : m = m₁ + 1 := by omega
  let finM : Fin (m₁ + 1) ≃ Fin m := finCongr hm_eq.symm
  let k₁ : ℕ := k - 1; have hk_eq : m - d = k₁ + 1 := by omega
  let finK : Fin (k₁ + 1) ≃ Fin (m - d) := finCongr hk_eq.symm
  let D_of : (x : U) → NormalTrivData d m (Nat.le_add_right d k) E x := fun x =>
    Classical.choice (exists_normalTrivData (Nat.le_add_right d k) hE himm x)
  obtain ⟨s_cov, hs_cov⟩ := hK.elim_finite_subcover
    (fun x : U => (D_of x).W) (fun x => (D_of x).hW_open)
    (fun x _ => mem_iUnion.mpr ⟨x, (D_of x).hx₀W⟩)
  let badPiece : U → Fin (m - d) → Fin m → Set (EuclideanSpace ℝ (Fin (m * N))) := fun x₀ j₀ i =>
    {Q | ∃ x ∈ (D_of x₀).W, ∃ w : EuclideanSpace ℝ (Fin (m - d)),
      w j₀ ≠ 0 ∧ (normalProj d E x ((D_of x₀).B w)) i ≠ 0 ∧
      ∃ y ∈ O_par, vecToCLM Q (normalProj d E x ((D_of x₀).B w)) =
        R (x, y) (normalProj d E x ((D_of x₀).B w))}
  have hpiece_zero : ∀ x₀ j₀ i, volume (badPiece x₀ j₀ i) = 0 := fun x₀ j₀ i => by
    let D := D_of x₀
    let domDim : ℕ := d + k₁ + p + m₁ * N
    have hdom_lt : domDim < m * N := by
      have h1 : m * N = m₁ * N + N := by rw [hm_eq, Nat.add_mul, one_mul]
      dsimp [domDim, k₁]; omega
    let projU : EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun a => q ⟨a.1, by omega⟩
          map_add' := fun _ _ => by ext a; rfl
          map_smul' := fun _ _ => by ext a; rfl }
    let projW : EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin k₁) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun b => q ⟨d + b.1, by omega⟩
          map_add' := fun _ _ => by ext b; rfl
          map_smul' := fun _ _ => by ext b; rfl }
    let projY : EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun c => q ⟨d + k₁ + c.1, by omega⟩
          map_add' := fun _ _ => by ext c; rfl
          map_smul' := fun _ _ => by ext c; rfl }
    let projQ : Fin m₁ → EuclideanSpace ℝ (Fin domDim) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun j =>
      LinearMap.toContinuousLinearMap
        { toFun := fun q => (WithLp.equiv 2 _).symm fun a =>
            q ⟨d + k₁ + p + (finProdFinEquiv (j, a)).1, by have := (finProdFinEquiv (j, a)).2; omega⟩
          map_add' := fun _ _ => by ext a; rfl
          map_smul' := fun _ _ => by ext a; rfl }
    let j0 : Fin (k₁ + 1) := finK.symm j₀
    let wLift : EuclideanSpace ℝ (Fin k₁) → EuclideanSpace ℝ (Fin (m - d)) := fun w =>
      (WithLp.equiv 2 _).symm fun t => j0.succAboveCases (1 : ℝ) (fun b => w b) (finK.symm t)
    have hwLift_cd : ContDiff ℝ ∞ wLift := by
      refine (EuclideanSpace.equiv (Fin (m - d)) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun t => ?_)
      by_cases ht : finK.symm t = j0
      · have : (fun w : EuclideanSpace ℝ (Fin k₁) => j0.succAboveCases (1 : ℝ) (fun b => w b) (finK.symm t)) =
            fun _ => (1 : ℝ) := funext fun _ => by simp [ht]
        rw [this]; exact contDiff_const
      · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq ht
        have : (fun w : EuclideanSpace ℝ (Fin k₁) => j0.succAboveCases (1 : ℝ) (fun b => w b) (finK.symm t)) =
            fun w => w b := funext fun _ => by simp [← hb]
        rw [this]; exact (EuclideanSpace.proj (𝕜 := ℝ) b).contDiff
    let vFn : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin m) := fun q =>
      normalProj d E (D.cM.symm (projU q)) (D.B (wLift (projW q)))
    let U_dom : Set (EuclideanSpace ℝ (Fin domDim)) :=
      {q | projU q ∈ D.cM.target ∧ projY q ∈ O_par ∧ (vFn q) i ≠ 0}
    have hP_cd : ContDiffOn ℝ ∞ (fun u => normalProj d E (D.cM.symm u)) D.cM.target :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiff_normalProj hE himm).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas D.hcM)))
    have hR_loc : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin domDim) =>
        R (D.cM.symm (projU q), projY q)) {q | projU q ∈ D.cM.target ∧ projY q ∈ O_par} := by
      rw [← contMDiffOn_iff_contDiffOn]
      have h1 : ContMDiffOn (𝓡 domDim) (𝓡 d) ∞ (fun q => D.cM.symm (projU q))
          {q | projU q ∈ D.cM.target ∧ projY q ∈ O_par} :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas D.hcM)).comp
          projU.contDiff.contMDiff.contMDiffOn fun _ hq => hq.1
      exact hR_cd.comp (h1.prodMk projY.contDiff.contMDiff.contMDiffOn) fun _ hq => ⟨mem_univ _, hq.2⟩
    have hvFn_cd : ContDiffOn ℝ ∞ vFn {q | projU q ∈ D.cM.target ∧ projY q ∈ O_par} :=
      (hP_cd.comp projU.contDiff.contDiffOn fun _ hq => hq.1).clm_apply
        (D.B.contDiff.comp (hwLift_cd.comp projW.contDiff)).contDiffOn
    have hU_open : IsOpen U_dom := by
      have hU_eq : U_dom = {q | projU q ∈ D.cM.target ∧ projY q ∈ O_par} ∩
          ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ vFn) ⁻¹' {y : ℝ | y ≠ 0} := by
        ext q; simp [U_dom, and_assoc]
      rw [hU_eq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hvFn_cd.continuousOn).isOpen_inter_preimage
        ((D.cM.open_target.preimage projU.continuous).inter (hO_open.preimage projY.continuous)) isOpen_ne
    let i0 : Fin (m₁ + 1) := finM.symm i
    let vNorm : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin m) := fun q =>
      ((vFn q) i)⁻¹ • vFn q
    have hvNorm_cd : ContDiffOn ℝ ∞ vNorm U_dom :=
      (((EuclideanSpace.proj i).contDiff.comp_contDiffOn (hvFn_cd.mono fun _ hq => ⟨hq.1, hq.2.1⟩)).inv
        fun _ hq => hq.2.2).smul (hvFn_cd.mono fun _ hq => ⟨hq.1, hq.2.1⟩)
    let colI : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin N) := fun q =>
      R (D.cM.symm (projU q), projY q) (vNorm q) -
        ∑ j : Fin m₁, (vNorm q (finM (i0.succAbove j))) • projQ j q
    have hcolI_cd : ContDiffOn ℝ ∞ colI U_dom :=
      ((hR_loc.mono fun _ hq => ⟨hq.1, hq.2.1⟩).clm_apply hvNorm_cd).sub
        (ContDiffOn.sum fun j _ =>
          ((EuclideanSpace.proj (finM (i0.succAbove j))).contDiff.comp_contDiffOn hvNorm_cd).smul
            (projQ j).contDiff.contDiffOn)
    let colVec : EuclideanSpace ℝ (Fin domDim) → Fin m → EuclideanSpace ℝ (Fin N) := fun q col =>
      i0.succAboveCases (colI q) (fun j => projQ j q) (finM.symm col)
    let Ψ : EuclideanSpace ℝ (Fin domDim) → EuclideanSpace ℝ (Fin (m * N)) := fun q =>
      matToVec fun a col => colVec q col a
    have hΨ_cd : ContDiffOn ℝ ∞ Ψ U_dom := by
      refine (EuclideanSpace.equiv (Fin (m * N)) ℝ).symm.contDiff.comp_contDiffOn ?_
      rw [contDiffOn_pi]; intro idx
      let col := (finProdFinEquiv.symm idx).1; let a := (finProdFinEquiv.symm idx).2
      change ContDiffOn ℝ ∞ (fun q => colVec q col a) U_dom
      by_cases hcol : finM.symm col = i0
      · have hfn : (fun q => colVec q col a) = fun q => colI q a := funext fun q => by simp [colVec, hcol]
        rw [hfn]; exact (EuclideanSpace.proj a).contDiff.comp_contDiffOn hcolI_cd
      · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hcol
        have hfn : (fun q => colVec q col a) = fun q => projQ j q a := funext fun q => by simp [colVec, ← hj]
        rw [hfn]; exact (EuclideanSpace.proj a).contDiff.comp_contDiffOn (projQ j).contDiff.contDiffOn
    have hsub : badPiece x₀ j₀ i ⊆ Ψ '' U_dom := by
      rintro Q ⟨x, hxW, w, hwj₀, hvi, y, hyO, hQv⟩
      let w' : EuclideanSpace ℝ (Fin (m - d)) := (w j₀)⁻¹ • w
      let w_rest : EuclideanSpace ℝ (Fin k₁) := (WithLp.equiv 2 _).symm fun b => w' (finK (j0.succAbove b))
      have hwLift_eq : wLift w_rest = w' := by
        ext t
        change j0.succAboveCases (1 : ℝ) (fun b => w_rest b) (finK.symm t) = w' t
        by_cases ht : finK.symm t = j0
        · rw [ht]
          simp [w', show t = j₀ from by rw [← finK.apply_symm_apply t, ht, finK.apply_symm_apply],
            inv_mul_cancel₀ hwj₀]
        · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq ht
          rw [← hb]; simp [w_rest, show t = finK (j0.succAbove b) from by rw [← finK.apply_symm_apply t, ← hb]]
      let v' : EuclideanSpace ℝ (Fin m) := (w j₀)⁻¹ • normalProj d E x (D.B w)
      have hv'_eq : normalProj d E x (D.B (wLift w_rest)) = v' := by
        rw [hwLift_eq]; dsimp only [w', v']; rw [map_smul, map_smul]
      have hv'i : v' i ≠ 0 := mul_ne_zero (inv_ne_zero hwj₀) hvi
      have hQv' : vecToCLM Q v' = R (x, y) v' := by dsimp only [v']; rw [map_smul, map_smul, hQv]
      let q : EuclideanSpace ℝ (Fin domDim) := (WithLp.equiv 2 _).symm fun t =>
        if h1 : t.1 < d then D.cM x ⟨t.1, h1⟩
        else if h2 : t.1 < d + k₁ then w_rest ⟨t.1 - d, by omega⟩
        else if h3 : t.1 < d + k₁ + p then y ⟨t.1 - (d + k₁), by omega⟩
        else
          let idxQ : Fin (m₁ * N) := ⟨t.1 - (d + k₁ + p), by have ht := t.2; dsimp [domDim] at ht; omega⟩
          vecToMat Q (finProdFinEquiv.symm idxQ).2 (finM (i0.succAbove (finProdFinEquiv.symm idxQ).1))
      have hqU : projU q = D.cM x := by ext a; simp [projU, q]
      have hqW : projW q = w_rest := by
        ext b; simp only [projW, q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.equiv_symm_apply]
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun idx => w_rest idx) (Fin.ext (by simp))
      have hqY : projY q = y := by
        ext c; simp only [projY, q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.equiv_symm_apply]
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun idx => y idx) (Fin.ext (by simp))
      have hqQ : ∀ j : Fin m₁, ∀ a : Fin N, projQ j q a = vecToMat Q a (finM (i0.succAbove j)) :=
        fun j a => by
          simp only [projQ, q, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            WithLp.equiv_symm_apply]
          have hlt := (finProdFinEquiv (j, a)).2
          rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
          have heq_idx : (⟨d + k₁ + p + (finProdFinEquiv (j, a)).1 - (d + k₁ + p),
              by omega⟩ : Fin (m₁ * N)) = finProdFinEquiv (j, a) := Fin.ext (by simp)
          rw [heq_idx, Equiv.symm_apply_apply]
      have hcx : D.cM.symm (projU q) = x := by rw [hqU, D.cM.left_inv (D.hW_sub hxW)]
      have hqv : vFn q = v' := by simp [vFn, hcx, hqW, hv'_eq]
      refine ⟨q, ⟨hqU ▸ D.cM.map_source (D.hW_sub hxW), hqY ▸ hyO, hqv ▸ hv'i⟩, ?_⟩
      rw [← matToVec_vecToMat Q]; change matToVec _ = matToVec _; congr 1; ext a col
      change colVec q col a = vecToMat Q a col
      have hcol_eq : col = finM (finM.symm col) := (finM.apply_symm_apply col).symm
      rw [hcol_eq]
      refine i0.succAboveCases ?_ ?_ (finM.symm col)
      · rw [show colVec q (finM i0) = colI q by simp [colVec], show finM i0 = i from finM.apply_symm_apply i]
        have hQv'' : vecToCLM Q (vNorm q) = R (x, y) (vNorm q) := by
          simp only [vNorm, hqv, map_smul, hQv']
        have hsum_Q : (vecToCLM Q (vNorm q)) a =
            vecToMat Q a i + ∑ j : Fin m₁, (vNorm q (finM (i0.succAbove j))) *
              vecToMat Q a (finM (i0.succAbove j)) := by
          change ∑ col' : Fin m, vecToMat Q a col' * vNorm q col' = _
          rw [← finM.sum_comp, Fin.sum_univ_succAbove _ i0]
          rw [show finM i0 = i from finM.apply_symm_apply i, show vNorm q i = 1 by simp [vNorm, hqv, inv_mul_cancel₀ hv'i],
            mul_one]
          congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin N) => u a) hQv''
        rw [hsum_Q] at h1
        change (R (D.cM.symm (projU q), projY q) (vNorm q) -
          ∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) • projQ j q) a = vecToMat Q a i
        rw [hcx, hqY, PiLp.sub_apply]
        have hsum_q : (∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) • projQ j q) a =
            ∑ j : Fin m₁, vNorm q (finM (i0.succAbove j)) * vecToMat Q a (finM (i0.succAbove j)) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, smul_eq_mul, hqQ j a]
        rw [hsum_q, ← h1]; ring
      · intro j
        rw [show colVec q (finM (i0.succAbove j)) = projQ j q by simp [colVec]]
        exact hqQ j a
    exact measure_mono_null hsub (easy_sard_measure_zero_on hdom_lt hU_open hΨ_cd)
  have hcover : {Q : EuclideanSpace ℝ (Fin (m * N)) |
      ∃ x ∈ K, ∃ v ∈ normalSubspace d E x, v ≠ 0 ∧ ∃ y ∈ O_par, vecToCLM Q v = R (x, y) v} ⊆
      ⋃ x₀ ∈ s_cov, ⋃ j₀ : Fin (m - d), ⋃ i : Fin m, badPiece x₀ j₀ i := by
    rintro Q ⟨x, hxK, v, hv_norm, hv_ne, y, hyO, hQv⟩
    obtain ⟨x₀, hx₀s, hxW⟩ := mem_iUnion₂.mp (hs_cov hxK)
    let D := D_of x₀
    have hF_range : LinearMap.range ((normalProj d E x).comp D.B).toLinearMap = normalSubspace d E x := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨w', rfl⟩; exact normalProj_mem E x _
      · have hF_inj : Injective ((normalProj d E x).comp D.B) := fun w₁ w₂ h =>
          (D.hA_bij x hxW).1 (congrArg D.σ h)
        rw [LinearMap.finrank_range_of_inj hF_inj, finrank_normalSubspace (himm x),
          finrank_euclideanSpace_fin]
    obtain ⟨w, hw⟩ := (hF_range ▸ hv_norm : v ∈ LinearMap.range ((normalProj d E x).comp D.B).toLinearMap)
    have hw_ne : w ≠ 0 := fun h0 => hv_ne (by rw [← hw, h0]; simp)
    obtain ⟨j₀, hwj₀⟩ : ∃ j₀ : Fin (m - d), w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_ne (PiLp.ext hall)
    obtain ⟨i, hvi⟩ : ∃ i : Fin m, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (PiLp.ext hall)
    refine mem_iUnion₂.mpr ⟨x₀, hx₀s, mem_iUnion.mpr ⟨j₀, mem_iUnion.mpr ⟨i, x, hxW, w, hwj₀, ?_, y, hyO, ?_⟩⟩⟩
    · change (normalProj d E x (D.B w)) i ≠ 0; rw [show normalProj d E x (D.B w) = v from hw]; exact hvi
    · rw [show normalProj d E x (D.B w) = v from hw]; exact hQv
  exact measure_mono_null hcover <|
    (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun x₀ _ =>
      measure_iUnion_null fun j₀ => measure_iUnion_null fun i => hpiece_zero x₀ j₀ i

end SharpSardCore

/-! ### 2. Single Good Matrix (`d + k + 1 ≤ N`) and 2-Parameter Uniqueness (`n + k + 2 ≤ N`) -/

section MainSardTheorems

/-- **Sharp-dimension single perturbation matrix:** on any compact subset `K ⊆ U` of a `d`-manifold
immersed in `ℝ^{d+k}` (`1 ≤ k`, `d + k + 1 ≤ N`), finds `P_vec ∈ Metric.ball 0 (1 / 2)` satisfying
`IsGoodPerturbMatrix hN0 E A K P_vec`. Applies both to `n`-manifolds (`d = n`) and to compact slabs
of `(n + 1)`-manifold bordisms (`d = n + 1`, `n + k + 2 ≤ N`). -/
theorem exists_goodMatrix_on_compact {d k N : ℕ} (hk : 1 ≤ k) (hN1 : d + k + 1 ≤ N)
    {U : Type*} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin d)) U] [IsManifold (𝓡 d) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin (d + k))} (hE : ContMDiff (𝓡 d) (𝓡 (d + k)) ∞ E)
    (himm : ∀ x : U, Injective (mfderiv (𝓡 d) (𝓡 (d + k)) E x))
    {K : Set U} (hK : IsCompact K)
    {A : U → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hA_cd : ContMDiff (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ A) :
    ∃ P_vec : EuclideanSpace ℝ (Fin ((d + k) * N)),
      IsGoodPerturbMatrix (by omega : d + k ≤ N) E A K P_vec := by
  have hN0 : d + k ≤ N := by omega
  let R : U × EuclideanSpace ℝ (Fin 1) → (EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun p => -((p.2 0) • A p.1 + padVec hN0)
  have hR_cd : ContMDiffOn ((𝓡 d).prod (𝓡 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (d + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ R (Set.univ ×ˢ Set.univ) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp contMDiff_snd).smul
      (hA_cd.comp contMDiff_fst)).add contMDiff_const).neg.contMDiffOn
  have hnull := measure_zero_fiber_constraint hk (by omega : d + (k - 1) + 1 < N) hE himm hK
    isOpen_univ hR_cd
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin ((d + k) * N))) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨P_vec, hP_ball, hP_not⟩ : ∃ P_vec ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin ((d + k) * N))) (1 / 2),
      P_vec ∉ {Q | ∃ x ∈ K, ∃ v ∈ normalSubspace d E x, v ≠ 0 ∧ ∃ y ∈ (Set.univ : Set _),
        vecToCLM Q v = R (x, y) v} := by
    by_contra hall; push Not at hall; exact hball_pos.ne' (measure_mono_null hall hnull)
  refine ⟨P_vec, by simpa [Metric.mem_ball, dist_zero_right] using hP_ball, fun x hx v hv hne r _ hEq => ?_⟩
  apply hP_not
  refine ⟨x, hx, v, hv, hne, (WithLp.equiv 2 _).symm fun _ => r, mem_univ _, ?_⟩
  simpa [R] using hEq

/-- **2-parameter matrix uniqueness (`1 ≤ k`, `n + k + 2 ≤ N`):** given any two good perturbation
matrices `P₀, P₁` for `A` on a compact `K ⊆ M`, finds a third matrix `Q ∈ Metric.ball 0 (1 / 2)`
such that every convex combination `(1 - u) • P₀ + u • Q` and `(1 - u) • P₁ + u • Q` (`u ∈ [0, 1]`)
is a good perturbation matrix for `A` on `K`. -/
theorem exists_connectingMatrix_on_compact {n k N : ℕ} (hk : 1 ≤ k) (hN2 : n + k + 2 ≤ N)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {K : Set M} (hK : IsCompact K)
    {A : M → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N))}
    (hA_cd : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ A)
    {P₀ P₁ : EuclideanSpace ℝ (Fin ((n + k) * N))}
    (hP₀ : IsGoodPerturbMatrix (by omega : n + k ≤ N) e A K P₀)
    (hP₁ : IsGoodPerturbMatrix (by omega : n + k ≤ N) e A K P₁) :
    ∃ Q : EuclideanSpace ℝ (Fin ((n + k) * N)),
      (∀ u : unitInterval, IsGoodPerturbMatrix (by omega : n + k ≤ N) e A K ((1 - (u : ℝ)) • P₀ + (u : ℝ) • Q)) ∧
      (∀ u : unitInterval, IsGoodPerturbMatrix (by omega : n + k ≤ N) e A K ((1 - (u : ℝ)) • P₁ + (u : ℝ) • Q)) := by
  have hN0 : n + k ≤ N := by omega
  let O_par : Set (EuclideanSpace ℝ (Fin 2)) := {y | 0 < y 0}
  have hO_open : IsOpen O_par := isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
  let R_of : EuclideanSpace ℝ (Fin ((n + k) * N)) →
      M × EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    fun P_base p =>
      -((p.2 0)⁻¹ • (((1 - p.2 0) • vecToCLM P_base) + ((p.2 1) • A p.1 + padVec hN0)))
  have hR_cd : ∀ P_base, ContMDiffOn ((𝓡 n).prod (𝓡 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ (R_of P_base)
      (Set.univ ×ˢ O_par) := fun P_base => by
    have hu_cd : ContMDiffOn ((𝓡 n).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × EuclideanSpace ℝ (Fin 2) => p.2 0) (Set.univ ×ˢ O_par) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
    have hu_inv : ContMDiffOn ((𝓡 n).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × EuclideanSpace ℝ (Fin 2) => (p.2 0)⁻¹) (Set.univ ×ˢ O_par) :=
      (contDiffOn_inv (𝕜 := ℝ) (n := ∞)).contMDiffOn.comp hu_cd fun _ hp => ne_of_gt hp.2
    have hr_cd : ContMDiffOn ((𝓡 n).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × EuclideanSpace ℝ (Fin 2) => p.2 1) (Set.univ ×ˢ O_par) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
    exact (hu_inv.smul (((contMDiffOn_const.sub hu_cd).smul contMDiffOn_const).add
      ((hr_cd.smul (hA_cd.comp contMDiff_fst).contMDiffOn).add contMDiffOn_const))).neg
  let badOf := fun P_base => {Q : EuclideanSpace ℝ (Fin ((n + k) * N)) |
    ∃ x ∈ K, ∃ v ∈ normalSubspace n e x, v ≠ 0 ∧ ∃ y ∈ O_par, vecToCLM Q v = R_of P_base (x, y) v}
  have hnull : volume (badOf P₀ ∪ badOf P₁) = 0 :=
    measure_union_null
      (measure_zero_fiber_constraint hk (by omega : n + (k - 1) + 2 < N) he himm hK hO_open (hR_cd P₀))
      (measure_zero_fiber_constraint hk (by omega : n + (k - 1) + 2 < N) he himm hK hO_open (hR_cd P₁))
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin ((n + k) * N))) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  obtain ⟨Q, hQ_ball, hQ_not⟩ : ∃ Q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin ((n + k) * N))) (1 / 2),
      Q ∉ badOf P₀ ∪ badOf P₁ := by
    by_contra hall; push Not at hall; exact hball_pos.ne' (measure_mono_null hall hnull)
  have hQ_norm : ‖Q‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hQ_ball
  have hseg : ∀ (P_base : EuclideanSpace ℝ (Fin ((n + k) * N))),
      IsGoodPerturbMatrix hN0 e A K P_base → Q ∉ badOf P_base →
      ∀ u : unitInterval, IsGoodPerturbMatrix hN0 e A K ((1 - (u : ℝ)) • P_base + (u : ℝ) • Q) :=
    fun P_base hPb hQnb u => by
      refine ⟨?_, fun x hx v hv hne r hr hEq => ?_⟩
      · calc ‖(1 - (u : ℝ)) • P_base + (u : ℝ) • Q‖
            ≤ ‖(1 - (u : ℝ)) • P_base‖ + ‖(u : ℝ) • Q‖ := norm_add_le _ _
          _ = (1 - (u : ℝ)) * ‖P_base‖ + (u : ℝ) * ‖Q‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr u.2.2), abs_of_nonneg u.2.1]
          _ < (1 - (u : ℝ)) * (1 / 2) + (u : ℝ) * (1 / 2) := by
              by_cases hu0 : (u : ℝ) = 0
              · rw [hu0]; linarith [hPb.1]
              · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
                nlinarith [sub_nonneg.mpr u.2.2, hPb.1, hQ_norm]
          _ = 1 / 2 := by ring
      · by_cases hu0 : (u : ℝ) = 0
        · simp only [hu0, sub_zero, one_smul, zero_smul, add_zero] at hEq
          exact hPb.2 x hx v hv hne r hr hEq
        · have hu_pos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
          apply hQnb
          let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 _).symm ![((u : ℝ)), r]
          refine ⟨x, hx, v, hv, hne, y, by simpa [O_par, y] using hu_pos, ?_⟩
          rw [vecToCLM_add, vecToCLM_smul, vecToCLM_smul] at hEq
          have h1 : (u : ℝ) • vecToCLM Q v =
              -((1 - (u : ℝ)) • vecToCLM P_base v + (r • A x v + padVec hN0 v)) := by
            have hadd : (1 - (u : ℝ)) • vecToCLM P_base v + (u : ℝ) • vecToCLM Q v =
                -(r • A x v + padVec hN0 v) := hEq
            have h2 := eq_neg_of_add_eq_zero_left (show (u : ℝ) • vecToCLM Q v +
                ((1 - (u : ℝ)) • vecToCLM P_base v + (r • A x v + padVec hN0 v)) = 0 by
              calc _ = ((1 - (u : ℝ)) • vecToCLM P_base v + (u : ℝ) • vecToCLM Q v) +
                    (r • A x v + padVec hN0 v) := by abel
                _ = 0 := by rw [hadd, neg_add_cancel])
            exact h2
          have h2 := congrArg ((u : ℝ)⁻¹ • ·) h1
          rw [smul_smul, inv_mul_cancel₀ hu_pos.ne', one_smul, smul_neg] at h2
          simpa [R_of, y] using h2
  exact ⟨Q, hseg P₀ hP₀ (fun h => hQ_not (Or.inl h)), hseg P₁ hP₁ (fun h => hQ_not (Or.inr h))⟩

end MainSardTheorems

end SymmetryPhysics.Topology.GeometricBordism.Theta
