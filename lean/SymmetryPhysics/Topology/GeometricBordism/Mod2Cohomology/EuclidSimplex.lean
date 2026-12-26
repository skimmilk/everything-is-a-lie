/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.HalfSpaceStokes
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.AffineSimplexGeometry

/-!
# Euclidean Standard Simplices and Euclidean Simplex Stokes' Theorem

This file establishes the Euclidean coordinate model of standard simplices and proves Stokes'
theorem for smooth differential forms on Euclidean standard simplices:

1. **Standard Euclidean simplex & affine maps:** `euclidSimplex`, `euclidSimplexOpen`,
   `euclidSimplexOpen_ae_eq`, `baryWeight`, `euclidToStdSimp`, `mapEuclid`, `affMapEuclid`, and
   `faceMapEuclid`.
2. **Combinatorial & measure-preserving tools:** `alt_sub_zero_eq_sum_removeNth` and the unimodular
   affine bijection `simplexFace0Equiv`.
3. **Euclidean Simplex Stokes:** `euclidSimplex_stokes`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace MeasureTheory
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Euclidean Standard Simplex and Affine Maps -/

section EuclidSimplex

/-- Standard Euclidean `k`-simplex `{x ∈ ℝ^k | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}`. -/
def euclidSimplex (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
/-- Open interior `{x ∈ ℝ^k | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}` of `euclidSimplex k`. -/
def euclidSimplexOpen (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}

lemma isClosed_euclidSimplex (k : ℕ) : IsClosed (euclidSimplex k) := by
  rw [show euclidSimplex k = (⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | (0 : ℝ) ≤ EuclideanSpace.proj i x}) ∩
      {x : EuclideanSpace ℝ (Fin k) | ∑ i : Fin k, EuclideanSpace.proj i x ≤ (1 : ℝ)} by ext x; simp [euclidSimplex]]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous) continuous_const)

lemma isOpen_euclidSimplexOpen (k : ℕ) : IsOpen (euclidSimplexOpen k) := by
  rw [show euclidSimplexOpen k = (⋂ i : Fin k, {x : EuclideanSpace ℝ (Fin k) | (0 : ℝ) < EuclideanSpace.proj i x}) ∩
      {x : EuclideanSpace ℝ (Fin k) | ∑ i : Fin k, EuclideanSpace.proj i x < (1 : ℝ)} by ext x; simp [euclidSimplexOpen]]
  exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj i).continuous) continuous_const)

lemma euclidSimplexOpen_subset (k : ℕ) : euclidSimplexOpen k ⊆ euclidSimplex k :=
  fun _ hx ↦ ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩

lemma isCompact_euclidSimplex (k : ℕ) : IsCompact (euclidSimplex k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_euclidSimplex k) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin k))]
  refine ⟨Real.sqrt k, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum (g := fun _ : Fin k ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp))
  have hle : x i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]; nlinarith [hx.1 i]

lemma euclidSimplex_zero_eq_univ : euclidSimplex 0 = Set.univ := by ext x; simp [euclidSimplex]

lemma volume_euclidSimplex_zero : volume (euclidSimplex 0) = 1 := by
  rw [euclidSimplex_zero_eq_univ]
  have hmp := (PiLp.volume_preserving_ofLp (Fin 0)).measure_preimage MeasurableSet.univ.nullMeasurableSet
  have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
    rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by simp, Measure.pi_pi]; simp
  simpa [h1] using hmp

lemma euclidSimplexOpen_ae_eq (k : ℕ) : euclidSimplexOpen k =ᵐ[volume] euclidSimplex k := by
  cases k with
  | zero => rw [show euclidSimplexOpen 0 = euclidSimplex 0 by ext x; simp [euclidSimplexOpen, euclidSimplex]]; rfl
  | succ m =>
    rw [ae_eq_set]; refine ⟨measure_mono_null (Set.sdiff_eq_empty.mpr (euclidSimplexOpen_subset _)).subset measure_empty, ?_⟩
    have hsub : euclidSimplex (m + 1) \ euclidSimplexOpen (m + 1) ⊆
        (⋃ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) | x i = 0}) ∪ {x | ∑ i, x i = 1} := by
      rintro x ⟨hx, hnot⟩
      by_cases hsum : ∑ i, x i = 1
      · exact Or.inr hsum
      · left; rw [Set.mem_iUnion]; by_contra hall; push Not at hall
        exact hnot ⟨fun i ↦ lt_of_le_of_ne (hx.1 i) (Ne.symm (hall i)), lt_of_le_of_ne hx.2 hsum⟩
    refine measure_mono_null hsub (measure_union_null (measure_iUnion_null fun i ↦ Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap) fun htop ↦ by
        have hmem : stdBasis (m + 1) i ∈ LinearMap.ker (EuclideanSpace.proj i).toLinearMap := htop ▸ Submodule.mem_top
        simp [LinearMap.mem_ker, stdBasis_apply] at hmem) ?_)
    let L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ :=
      ∑ i : Fin (m + 1), (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap
    have hL : ∀ x, L x = ∑ i, x i := fun x ↦ by simp [L]
    have hker : volume (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin (m + 1)))) = 0 :=
      Measure.addHaar_submodule volume _ fun htop ↦ by
        have hmem : stdBasis (m + 1) 0 ∈ LinearMap.ker L := htop ▸ Submodule.mem_top
        rw [LinearMap.mem_ker, hL] at hmem; simp [stdBasis_apply] at hmem
    have hS1 : {x : EuclideanSpace ℝ (Fin (m + 1)) | ∑ i, x i = 1} = (fun v ↦ (-stdBasis (m + 1) 0) + v) ⁻¹' (LinearMap.ker L : Set _) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker, hL]
      rw [show ∑ i : Fin (m + 1), (-stdBasis (m + 1) 0 + x) i = -1 + ∑ i, x i by simp [Finset.sum_add_distrib, stdBasis_apply]]
      constructor <;> intro h <;> linarith
    rw [hS1, (measurePreserving_add_left volume (-stdBasis (m + 1) 0)).measure_preimage (NullMeasurableSet.of_null hker), hker]

/-- Barycentric weights `(1 - ∑ x, x 0, ..., x (k - 1))` of `x ∈ ℝ^k`. -/
def baryWeight {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : Fin (k + 1) → ℝ := Fin.cons (1 - ∑ i : Fin k, x i) (fun i ↦ x i)
lemma baryWeight_sum {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) : ∑ i : Fin (k + 1), baryWeight x i = 1 := by
  rw [Fin.sum_univ_succ]; simp [baryWeight]
lemma baryWeight_nonneg {k : ℕ} {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ euclidSimplex k) (i : Fin (k + 1)) : 0 ≤ baryWeight x i := by
  refine Fin.cases ?_ (fun j ↦ hx.1 j) i; simp [baryWeight]; linarith [hx.2]
lemma contDiff_baryWeight {k : ℕ} (i : Fin (k + 1)) : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) ↦ baryWeight x i) :=
  Fin.cases (contDiff_const.sub (ContDiff.sum fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff))
    (fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff) i

/-- Continuous map `euclidSimplex k → StdSimp k` sending `x` to `(1 - ∑ x, x_0, ..., x_{k-1})`. -/
def euclidToStdSimp (k : ℕ) (x : euclidSimplex k) : StdSimp k := ⟨baryWeight x.1, baryWeight_nonneg x.2, baryWeight_sum x.1⟩

/-- Global affine map `ℝ^m → ℝ^n` extending `affineSimplex v`. -/
def affMapEuclid {m n : ℕ} (v : Fin (m + 1) → StdSimp n) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦ ∑ i : Fin (m + 1), baryWeight x i * (v i).1 j.succ

lemma contDiff_affMapEuclid {m n : ℕ} (v : Fin (m + 1) → StdSimp n) : ContDiff ℝ ∞ (affMapEuclid v) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun _ ↦ ContDiff.sum fun i _ ↦ (contDiff_baryWeight i).mul contDiff_const)

lemma affMapEuclid_mem {m n : ℕ} (v : Fin (m + 1) → StdSimp n) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ euclidSimplex m) : affMapEuclid v x ∈ euclidSimplex n := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · change 0 ≤ ∑ i : Fin (m + 1), baryWeight x i * (v i).1 j.succ
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (baryWeight_nonneg hx i) ((v i).2.1 j.succ)
  · change ∑ j : Fin n, ∑ i : Fin (m + 1), baryWeight x i * (v i).1 j.succ ≤ 1
    calc ∑ j : Fin n, ∑ i : Fin (m + 1), baryWeight x i * (v i).1 j.succ
        = ∑ i : Fin (m + 1), baryWeight x i * ∑ j : Fin n, (v i).1 j.succ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin (m + 1), baryWeight x i * 1 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by have hs := (v i).2.2; rw [Fin.sum_univ_succ] at hs; linarith [(v i).2.1 0]) (baryWeight_nonneg hx i)
      _ = 1 := by simp [baryWeight_sum]

lemma euclidToStdSimp_affMapEuclid {m n : ℕ} (v : Fin (m + 1) → StdSimp n) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ euclidSimplex m) :
    euclidToStdSimp n ⟨affMapEuclid v x, affMapEuclid_mem v hx⟩ = affineSimplex v (euclidToStdSimp m ⟨x, hx⟩) := by
  ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
  change baryWeight (affMapEuclid v x) 0 = (affineSimplex v (euclidToStdSimp m ⟨x, hx⟩)).1 0
  have h1 := baryWeight_sum (affMapEuclid v x); have h2 := (affineSimplex v (euclidToStdSimp m ⟨x, hx⟩)).2.2
  rw [Fin.sum_univ_succ] at h1 h2
  have hrest : ∑ b : Fin n, baryWeight (affMapEuclid v x) b.succ =
      ∑ b : Fin n, (affineSimplex v (euclidToStdSimp m ⟨x, hx⟩)).1 b.succ := rfl
  linarith

/-- Global affine map `ℝ^m → ℝ^n` extending `stdSimplex.map φ`. -/
def mapEuclid {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  affMapEuclid (fun i ↦ stdVertex (φ i)) x
lemma contDiff_mapEuclid {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) : ContDiff ℝ ∞ (mapEuclid φ) := contDiff_affMapEuclid _
lemma mapEuclid_mem {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ euclidSimplex m) : mapEuclid φ x ∈ euclidSimplex n := affMapEuclid_mem _ hx

lemma euclidToStdSimp_mapEuclid {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ euclidSimplex m) :
    euclidToStdSimp n ⟨mapEuclid φ x, mapEuclid_mem φ hx⟩ = stdSimplex.map φ (euclidToStdSimp m ⟨x, hx⟩) := by
  change euclidToStdSimp n ⟨affMapEuclid (fun i ↦ stdVertex (φ i)) x, affMapEuclid_mem _ hx⟩ = _
  rw [euclidToStdSimp_affMapEuclid (hx := hx)]
  ext j; simp only [affineSimplex_apply, stdVertex_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : φ i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- The `i`-th affine face embedding `ℝ^k → ℝ^{k+1}` matching `i.succAbove`. -/
def faceMapEuclid {k : ℕ} (i : Fin (k + 2)) : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (k + 1)) :=
  mapEuclid i.succAbove

lemma faceMapEuclid_zero_apply {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) :
    faceMapEuclid (0 : Fin (k + 2)) y = WithLp.toLp 2 (Fin.cons (1 - ∑ a : Fin k, y a) (fun a ↦ y a)) := by
  ext j; change (∑ a : Fin (k + 1), baryWeight y a * (stdVertex ((0 : Fin (k + 2)).succAbove a)) j.succ) = _
  simp only [stdVertex_apply, Fin.succAbove_zero, Fin.succ_inj]
  rw [Finset.sum_eq_single j (fun a _ ha ↦ by simp [Ne.symm ha]) (by simp)]; simp [baryWeight]

lemma faceMapEuclid_succ_apply {k : ℕ} (j : Fin (k + 1)) (y : EuclideanSpace ℝ (Fin k)) :
    faceMapEuclid j.succ y = WithLp.toLp 2 (j.insertNth (α := fun _ ↦ ℝ) 0 (fun a ↦ y a)) := by
  ext b; change (∑ a : Fin (k + 1), baryWeight y a * (stdVertex (j.succ.succAbove a)) b.succ) =
    j.insertNth (α := fun _ ↦ ℝ) 0 (fun a ↦ y a) b
  simp only [stdVertex_apply]
  by_cases hbj : b = j
  · subst hbj; rw [Fin.insertNth_apply_same, Finset.sum_eq_zero]
    intro a _; simp [Ne.symm (Fin.succAbove_ne b.succ a)]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hbj
    rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single m.succ (fun a _ ha ↦ by
      rw [if_neg, mul_zero]; intro h; apply ha
      exact Fin.succAbove_right_injective (h.symm.trans (Fin.succ_succAbove_succ j m).symm)) (by simp)]
    rw [if_pos (Fin.succ_succAbove_succ j m).symm, mul_one]; rfl

lemma fderiv_faceMapEuclid_zero {k : ℕ} (y : EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    fderiv ℝ (faceMapEuclid (0 : Fin (k + 2))) y (stdBasis k a) = stdBasis (k + 1) a.succ - stdBasis (k + 1) 0 := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ∑ b : Fin k, (EuclideanSpace.proj b).smulRight (stdBasis (k + 1) b.succ - stdBasis (k + 1) 0)
  have hEq : faceMapEuclid (0 : Fin (k + 2)) = fun z ↦ stdBasis (k + 1) 0 + L z := by
    funext z; rw [faceMapEuclid_zero_apply]; ext j
    have hL : (L z).ofLp j = ∑ b : Fin k, z b * ((if j = b.succ then (1 : ℝ) else 0) - if j = 0 then 1 else 0) := by
      simp [L, stdBasis_apply, Pi.single_apply]
    change Fin.cons (α := fun _ ↦ ℝ) (1 - ∑ b : Fin k, z b) (fun b ↦ z b) j = (stdBasis (k + 1) 0).ofLp j + (L z).ofLp j
    rw [hL]; refine Fin.cases ?_ (fun m ↦ ?_) j
    · simp [stdBasis_apply, Ne.symm (Fin.succ_ne_zero _)]; ring
    · simp only [Fin.cons_succ, stdBasis_apply, PiLp.single_apply, Fin.succ_ne_zero, ite_false, zero_add, sub_zero, Fin.succ_inj]
      rw [Finset.sum_eq_single m (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]; simp
  have hd : HasFDerivAt (fun z ↦ stdBasis (k + 1) 0 + L z) (0 + L) y :=
    (hasFDerivAt_const (stdBasis (k + 1) 0) y).add L.hasFDerivAt
  rw [zero_add] at hd; rw [hEq, hd.fderiv]; simp [L, stdBasis_apply]

lemma fderiv_faceMapEuclid_succ {k : ℕ} (j : Fin (k + 1)) (y : EuclideanSpace ℝ (Fin k)) (a : Fin k) :
    fderiv ℝ (faceMapEuclid j.succ) y (stdBasis k a) = stdBasis (k + 1) (j.succAbove a) := by
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    ∑ b : Fin k, (EuclideanSpace.proj b).smulRight (stdBasis (k + 1) (j.succAbove b))
  have hEq : faceMapEuclid j.succ = fun z ↦ L z := by
    funext z; rw [faceMapEuclid_succ_apply]; ext b
    have hL : (L z).ofLp b = ∑ c : Fin k, z c * (if b = j.succAbove c then (1 : ℝ) else 0) := by
      simp [L, stdBasis_apply, Pi.single_apply]
    change j.insertNth (α := fun _ ↦ ℝ) 0 (fun a ↦ z a) b = (L z).ofLp b; rw [hL]
    by_cases hbj : b = j
    · subst hbj; simp [Fin.insertNth_apply_same, Ne.symm (Fin.succAbove_ne b _)]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hbj
      rw [Fin.insertNth_apply_succAbove, Finset.sum_eq_single m (fun c _ hc ↦ by
        simp [Fin.succAbove_right_injective.ne hc.symm]) (by simp)]; simp
  rw [hEq, L.hasFDerivAt.fderiv]; simp [L, stdBasis_apply]

end EuclidSimplex

/-! ### 2. Alternating Face-0 Identity and Unimodular Involution -/

section EuclidStokesHelpers

/-- Alternating-form identity for the `0`-th face of the standard simplex:
`α(v_1 - v_0, ..., v_k - v_0) = ∑ j : Fin (k + 1), (-1)^j * α(j.removeNth v)`. -/
lemma alt_sub_zero_eq_sum_removeNth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 1) → E) :
    α (fun a : Fin k ↦ v a.succ - v 0) = ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * α (j.removeNth v) := by
  have hstep : ∀ n (hn : n ≤ k),
      α (fun a : Fin k ↦ if a.1 < n then v a.succ - v 0 else v a.succ) =
        α ((0 : Fin (k + 1)).removeNth v) +
          ∑ j : Fin n, (-1 : ℝ) ^ (j.1 + 1) * α ((⟨j.1 + 1, by omega⟩ : Fin (k + 1)).removeNth v) := by
    intro n; induction n with
    | zero => intro _; simp; rfl
    | succ n ih =>
      cases k with
      | zero => intro hn; omega
      | succ k' =>
      intro hn; let fn : Fin (k' + 1) → E := fun a ↦ if a.1 < n then v a.succ - v 0 else v a.succ
      have hupd : (fun a : Fin (k' + 1) ↦ if a.1 < n + 1 then v a.succ - v 0 else v a.succ) =
          Function.update fn ⟨n, by omega⟩ (v (⟨n, by omega⟩ : Fin (k' + 1)).succ - v 0) := by
        ext a; by_cases ha : a = ⟨n, by omega⟩
        · subst ha; simp
        · rw [Function.update_of_ne ha]; dsimp only [fn]
          have hne : a.1 ≠ n := fun h ↦ ha (Fin.ext h)
          by_cases hlt : a.1 < n <;> simp [hlt, show a.1 < n + 1 ↔ a.1 < n by omega]
      have hfn : Function.update fn ⟨n, by omega⟩ (v (⟨n, by omega⟩ : Fin (k' + 1)).succ) = fn := by
        ext a; by_cases ha : a = ⟨n, by omega⟩
        · subst ha; simp [fn]
        · rw [Function.update_of_ne ha]
      rw [hupd, α.map_update_sub, hfn, ih (by omega), Fin.sum_univ_castSucc]
      have hdrop : ∀ r (hr : r ≤ n),
          α (Function.update (fun a : Fin (k' + 1) ↦ if a.1 < r then v a.succ - v 0 else v a.succ) ⟨n, by omega⟩ (v 0)) =
            α (Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0)) := by
        intro r; induction r with
        | zero => intro _; simp
        | succ r ihr =>
          intro hr
          let gr : Fin (k' + 1) → E := Function.update (fun a : Fin (k' + 1) ↦ if a.1 < r then v a.succ - v 0 else v a.succ) ⟨n, by omega⟩ (v 0)
          have hne_rn : (⟨r, by omega⟩ : Fin (k' + 1)) ≠ ⟨n, by omega⟩ := fun h ↦ by have h' := congrArg Fin.val h; simp at h'; omega
          have hu : Function.update (fun a : Fin (k' + 1) ↦ if a.1 < r + 1 then v a.succ - v 0 else v a.succ) ⟨n, by omega⟩ (v 0) =
              Function.update gr ⟨r, by omega⟩ (v (⟨r, by omega⟩ : Fin (k' + 1)).succ - v 0) := by
            ext a; by_cases har : a = ⟨r, by omega⟩
            · subst har; simp [Function.update_of_ne hne_rn]
            · rw [Function.update_of_ne har]; dsimp only [gr]
              by_cases han : a = ⟨n, by omega⟩
              · subst han; simp
              · rw [Function.update_of_ne han, Function.update_of_ne han]
                have hne : a.1 ≠ r := fun h ↦ har (Fin.ext h)
                by_cases hlt : a.1 < r <;> simp [hlt, show a.1 < r + 1 ↔ a.1 < r by omega]
          have hu1 : Function.update gr ⟨r, by omega⟩ (v (⟨r, by omega⟩ : Fin (k' + 1)).succ) = gr := by
            ext a; by_cases har : a = ⟨r, by omega⟩ <;> simp [har, gr, Function.update_of_ne, hne_rn]
          have hu2 : α (Function.update gr ⟨r, by omega⟩ (v 0)) = 0 :=
            α.map_eq_zero_of_eq _ (i := ⟨r, by omega⟩) (j := ⟨n, by omega⟩) (by simp [gr, Function.update_of_ne hne_rn.symm]) hne_rn
          rw [hu, α.map_update_sub, hu1, hu2, sub_zero]; exact ihr (by omega)
      rw [hdrop n le_rfl]
      let p : Equiv.Perm (Fin (k' + 1)) := (Fin.cycleRange ⟨n, by omega⟩).symm
      have hperm : Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0) ∘ p =
          (⟨n + 1, by omega⟩ : Fin (k' + 2)).removeNth v := by
        ext a; simp only [Function.comp_apply, Fin.removeNth, p]
        refine Fin.cases ?_ (fun m ↦ ?_) a
        · rw [show (Fin.cycleRange (⟨n, by omega⟩ : Fin (k' + 1))).symm 0 = ⟨n, by omega⟩ from
            (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self _).symm, Function.update_self]; congr 1
        · have hm : (Fin.cycleRange (⟨n, by omega⟩ : Fin (k' + 1))).symm m.succ = (⟨n, by omega⟩ : Fin (k' + 1)).succAbove m := by
            rw [Equiv.symm_apply_eq]
            by_cases hlt : m.castSucc < (⟨n, by omega⟩ : Fin (k' + 1))
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.cycleRange_of_lt hlt]; ext; simp
            · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt), Fin.cycleRange_of_gt (lt_of_le_of_lt (not_lt.mp hlt) (Fin.castSucc_lt_succ (i := m)))]
          rw [hm, Function.update_of_ne (Fin.succAbove_ne _ _)]; congr 1
          exact (Fin.succ_succAbove_succ (⟨n, by omega⟩ : Fin (k' + 1)) m).symm
      have hsign : α (Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0)) =
          (-1 : ℝ) ^ n * α ((⟨n + 1, by omega⟩ : Fin (k' + 2)).removeNth v) := by
        have hmp := α.toAlternatingMap.map_perm (Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0)) p
        change α (Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0) ∘ p) =
          (Equiv.Perm.sign p : ℤ) • α (Function.update (fun a : Fin (k' + 1) ↦ v a.succ) ⟨n, by omega⟩ (v 0)) at hmp
        rw [hperm, show Equiv.Perm.sign p = Equiv.Perm.sign (Fin.cycleRange (⟨n, by omega⟩ : Fin (k' + 1))) from
          Equiv.Perm.sign_inv _, Fin.sign_cycleRange, zsmul_eq_mul] at hmp
        have hsq : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
        push_cast at hmp; rw [hmp, ← mul_assoc, hsq, one_mul]
      rw [hsign]; simp only [Fin.val_castSucc, Fin.val_last, pow_succ]; ring
  have hfull := hstep k le_rfl
  rw [show (fun a : Fin k ↦ if a.1 < k then v a.succ - v 0 else v a.succ) = fun a ↦ v a.succ - v 0 from funext fun a ↦ if_pos a.2] at hfull
  rw [hfull, Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]; rfl

private lemma simplexInvFun_inv {n : ℕ} (l : Fin n) (u : Fin n → ℝ) :
    (fun a ↦ if a = l then -(∑ b, if b = l then -(∑ c, u c) else u b) else if a = l then -(∑ c, u c) else u a) = u := by
  ext a; by_cases hal : a = l
  · subst hal; simp only [ite_true]
    have hrest : ∑ x ∈ Finset.univ.filter (· ≠ a), u x = (∑ c, u c) - u a := by
      rw [← Finset.sum_erase_eq_sub (Finset.mem_univ a)]; congr 1; ext x; simp [and_comm]
    have hsum : ∑ b : Fin n, (if b = a then -(∑ c, u c) else u b) = -u a := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.filter_eq', if_pos (Finset.mem_univ a), Finset.card_singleton, one_smul, hrest]; ring
    rw [hsum, neg_neg]
  · simp [hal]

private def simplexInvLin {n : ℕ} (l : Fin n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun u a := if a = l then -(∑ b, u b) else u a
  invFun u a := if a = l then -(∑ b, u b) else u a
  map_add' u v := by ext a; by_cases hal : a = l <;> simp [hal, Finset.sum_add_distrib]; ring
  map_smul' c u := by ext a; by_cases hal : a = l <;> simp [hal, Finset.mul_sum]
  left_inv := simplexInvFun_inv l
  right_inv := simplexInvFun_inv l

private lemma measurePreserving_simplexInvLin {n : ℕ} (l : Fin n) :
    MeasurePreserving (simplexInvLin l) volume volume := by
  have hcomp : ((simplexInvLin l).symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
      ((simplexInvLin l).symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id :=
    LinearMap.ext fun u ↦ (simplexInvLin l).left_inv u
  have hdet_sq : (LinearMap.det ((simplexInvLin l).symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have habs : |LinearMap.det ((simplexInvLin l).symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hm : Measurable (simplexInvLin l) := (simplexInvLin l).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hm, ?_⟩
  ext s hs; rw [Measure.map_apply hm hs, Measure.addHaar_preimage_linearEquiv volume (simplexInvLin l) s, habs]; simp

/-- Unimodular affine bijection preserving the coordinate simplex and sending the `l.succ` upper
face to `faceMapEuclid 0`. -/
private def simplexFace0Equiv {m : ℕ} (l : Fin (m + 1)) : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
  ((simplexInvLin l).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight (Pi.single l (1 : ℝ)))).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Fin.cycleRange l))

private lemma simplexFace0Equiv_apply {m : ℕ} (l : Fin (m + 1)) (u : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    simplexFace0Equiv l u a =
      if (Fin.cycleRange l).symm a = l then 1 - ∑ b, u b else u ((Fin.cycleRange l).symm a) := by
  change (Equiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Fin.cycleRange l)
    ((simplexInvLin l u) + Pi.single l (1 : ℝ))) a = _
  rw [Equiv.piCongrLeft_apply_eq_cast]; simp only [cast_eq, Pi.add_apply, simplexInvLin,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  split_ifs <;> ring

private lemma measurePreserving_simplexFace0Equiv {m : ℕ} (l : Fin (m + 1)) :
    MeasurePreserving (simplexFace0Equiv l) volume volume := by
  have h : (simplexFace0Equiv l : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Fin.cycleRange l)) ∘
        fun x ↦ x + Pi.single l (1 : ℝ)) ∘ (simplexInvLin l) := rfl
  rw [h]
  exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m + 1) ↦ ℝ) (Fin.cycleRange l)).comp
    (measurePreserving_add_right volume (Pi.single l (1 : ℝ)))).comp (measurePreserving_simplexInvLin l)

private lemma simplexFace0Equiv_sum {m : ℕ} (l : Fin (m + 1)) (u : Fin (m + 1) → ℝ) :
    ∑ a : Fin (m + 1), simplexFace0Equiv l u a = 1 - u l := by
  simp_rw [simplexFace0Equiv_apply]
  rw [Equiv.sum_comp (Fin.cycleRange l).symm (fun c ↦ if c = l then 1 - ∑ b, u b else u c),
    Finset.sum_ite, Finset.sum_const, Finset.filter_eq', if_pos (Finset.mem_univ l), Finset.card_singleton, one_smul]
  have hrest : ∑ x ∈ Finset.univ.filter (· ≠ l), u x = (∑ b, u b) - u l := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ l)]; congr 1; ext x; simp [and_comm]
  rw [hrest]; ring

private lemma simplexFace0Equiv_preimage_simplex {m : ℕ} (l : Fin (m + 1)) :
    simplexFace0Equiv l ⁻¹' {y : Fin (m + 1) → ℝ | (∀ a, 0 ≤ y a) ∧ ∑ a, y a ≤ 1} =
      {u : Fin (m + 1) → ℝ | (∀ a, 0 ≤ u a) ∧ ∑ a, u a ≤ 1} := by
  ext u; simp only [Set.mem_preimage, Set.mem_ofPred_eq, simplexFace0Equiv_sum]
  constructor
  · rintro ⟨hnonneg, hsum⟩
    have hl : 0 ≤ u l := by linarith
    have h0 : 0 ≤ 1 - ∑ b, u b := by
      have := hnonneg ((Fin.cycleRange l) l); rw [simplexFace0Equiv_apply, Equiv.symm_apply_apply, if_pos rfl] at this; exact this
    refine ⟨fun a ↦ ?_, by linarith⟩
    by_cases hal : a = l
    · exact hal ▸ hl
    · have := hnonneg ((Fin.cycleRange l) a); rw [simplexFace0Equiv_apply, Equiv.symm_apply_apply, if_neg hal] at this; exact this
  · rintro ⟨hnonneg, hsum⟩
    refine ⟨fun a ↦ ?_, by linarith [hnonneg l]⟩
    rw [simplexFace0Equiv_apply]; split_ifs
    · linarith
    · exact hnonneg _

private lemma insertNth_simplexFace0Equiv {m : ℕ} (l : Fin (m + 1)) (u : Fin (m + 1) → ℝ) :
    l.succ.insertNth (α := fun _ ↦ ℝ) (1 - ∑ a, simplexFace0Equiv l u a) (simplexFace0Equiv l u) =
      Fin.cons (1 - ∑ b, u b) u := by
  ext c; rw [simplexFace0Equiv_sum]; refine Fin.cases ?_ (fun b ↦ ?_) c
  · rw [Fin.cons_zero, show (0 : Fin (m + 2)) = l.succ.succAbove 0 by ext; simp [Fin.succAbove],
      Fin.insertNth_apply_succAbove, simplexFace0Equiv_apply,
      if_pos ((Equiv.symm_apply_eq _).mpr (Fin.cycleRange_self l).symm)]
  · rw [Fin.cons_succ]
    by_cases hbl : b = l
    · subst hbl; rw [Fin.insertNth_apply_same]; ring
    · rcases lt_or_gt_of_ne hbl with hlt | hgt
      · have hpos : b.succ = l.succ.succAbove ⟨b.1 + 1, by omega⟩ := by
          ext; simp only [Fin.succAbove, Fin.val_succ]; split_ifs with h
          · rfl
          · exfalso; exact h (show b.1 + 1 < l.1 + 1 from Nat.add_lt_add_right hlt 1)
        rw [hpos, Fin.insertNth_apply_succAbove, simplexFace0Equiv_apply,
          show (Fin.cycleRange l).symm ⟨b.1 + 1, by omega⟩ = b from (Equiv.symm_apply_eq _).mpr (by
            rw [Fin.cycleRange_of_lt hlt]; ext; simp [Fin.val_add, Nat.mod_eq_of_lt (show b.1 + 1 < m + 1 by omega)]),
          if_neg hbl]
      · have hpos : b.succ = l.succ.succAbove b := by
          ext; simp only [Fin.succAbove, Fin.val_succ]; split_ifs with h
          · exfalso; have : b.1 < l.1 + 1 := h; omega
          · rfl
        rw [hpos, Fin.insertNth_apply_succAbove, simplexFace0Equiv_apply,
          show (Fin.cycleRange l).symm b = b from (Equiv.symm_apply_eq _).mpr (Fin.cycleRange_of_gt hgt).symm, if_neg hbl]

end EuclidStokesHelpers

/-! ### 3. Euclidean Simplex Stokes' Theorem -/

section EuclidSimplexStokes

/-- Euclidean Simplex Stokes' Theorem on `euclidSimplex (k + 1)`. -/
theorem euclidSimplex_stokes {k : ℕ} {U : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hU : IsOpen U)
    (hsub : euclidSimplex (k + 1) ⊆ U)
    (α : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin (k + 1)) [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ContDiffOn ℝ ∞ α U) :
    ∫ x in euclidSimplex (k + 1), (euclidExtDeriv α Set.univ x) (stdBasis (k + 1)) =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) *
        ∫ y in euclidSimplex k, α (faceMapEuclid i y) (fun a ↦ fderiv ℝ (faceMapEuclid i) y (stdBasis k a)) := by
  have hα_at : ∀ x ∈ U, ContDiffAt ℝ ∞ α x := fun x hx ↦ hα.contDiffAt (hU.mem_nhds hx)
  let g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun j x ↦
    (-1 : ℝ) ^ (j : ℕ) * fderiv ℝ (fun z ↦ α z (j.removeNth (stdBasis (k + 1)))) x (stdBasis (k + 1) j)
  have hg_cont : ∀ j : Fin (k + 1), ContinuousOn (g j) U := fun j ↦
    continuousOn_const.mul ((ContinuousLinearMap.apply ℝ ℝ (stdBasis (k + 1) j)).continuous.comp_continuousOn
      ((((ContinuousAlternatingMap.apply ℝ _ ℝ (j.removeNth (stdBasis (k + 1)))).contDiff.comp_contDiffOn hα).fderivWithin
        hU.uniqueDiffOn (m := 0) (by simp)).continuousOn.congr fun x hx ↦ by rw [fderivWithin_of_isOpen hU hx]; rfl))
  have hg_int : ∀ j : Fin (k + 1), IntegrableOn (g j) (euclidSimplex (k + 1)) volume := fun j ↦
    ((hg_cont j).mono hsub).integrableOn_compact (isCompact_euclidSimplex (k + 1))
  have hpoint : EqOn (fun x ↦ (euclidExtDeriv α Set.univ x) (stdBasis (k + 1)))
      (fun x ↦ ∑ j : Fin (k + 1), g j x) (euclidSimplex (k + 1)) := fun x hx ↦ by
    dsimp only; unfold euclidExtDeriv; rw [extDerivWithin_univ, extDeriv_apply ((hα_at x (hsub hx)).differentiableAt (by simp))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [zsmul_eq_mul]; push_cast; rfl
  rw [setIntegral_congr_fun (isClosed_euclidSimplex (k + 1)).measurableSet hpoint, integral_finsetSum _ fun j _ ↦ hg_int j]
  let Sfun : Set (Fin k → ℝ) := {y | (∀ a, 0 ≤ y a) ∧ ∑ a, y a ≤ 1}
  have hSfun_meas : MeasurableSet Sfun := by
    rw [show Sfun = (⋂ a : Fin k, {y : Fin k → ℝ | (0 : ℝ) ≤ y a}) ∩ {y : Fin k → ℝ | ∑ a : Fin k, y a ≤ (1 : ℝ)} by ext y; simp [Sfun]]
    exact (MeasurableSet.iInter fun a ↦ measurableSet_le measurable_const (measurable_pi_apply a)).inter
      (measurableSet_le (Finset.measurable_sum _ fun a _ ↦ measurable_pi_apply a) measurable_const)
  have hSfun_comp : IsCompact Sfun := by
    rw [show Sfun = (EuclideanSpace.equiv (Fin k) ℝ) '' euclidSimplex k from
      Set.ext fun y ↦ ⟨fun hy ↦ ⟨WithLp.toLp 2 y, hy, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩]
    exact (isCompact_euclidSimplex k).image (EuclideanSpace.equiv (Fin k) ℝ).continuous
  have hj_ftc : ∀ j : Fin (k + 1),
      ∫ x in euclidSimplex (k + 1), g j x = (-1 : ℝ) ^ (j : ℕ) * ∫ y in Sfun,
        (α (WithLp.toLp 2 (j.insertNth (1 - ∑ a, y a) y)) (j.removeNth (stdBasis (k + 1))) -
         α (WithLp.toLp 2 (j.insertNth 0 y)) (j.removeNth (stdBasis (k + 1)))) := fun j ↦ by
    let e := (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j)
    have hmp : MeasurePreserving e volume volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j).comp (PiLp.volume_preserving_ofLp (Fin (k + 1)))
    let T : Set (ℝ × (Fin k → ℝ)) := {p | p.2 ∈ Sfun ∧ p.1 ∈ Icc 0 (1 - ∑ a, p.2 a)}
    have hpre : e ⁻¹' T = euclidSimplex (k + 1) := by
      ext x; simp only [Set.mem_preimage, T, Sfun, Set.mem_ofPred_eq, Set.mem_Icc, euclidSimplex]
      have hsum : ∑ i : Fin (k + 1), x i = x j + ∑ a : Fin k, x (j.succAbove a) := Fin.sum_univ_succAbove _ j
      simp only [show (e x).1 = x j from rfl, show ∀ a, (e x).2 a = x (j.succAbove a) from fun _ ↦ rfl]; constructor
      · rintro ⟨⟨hy, _⟩, ht0, htsum⟩
        refine ⟨fun i ↦ ?_, by linarith⟩
        by_cases hij : i = j
        · exact hij ▸ ht0
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij; exact hy a
      · rintro ⟨hx0, hxsum⟩; exact ⟨⟨fun a ↦ hx0 _, by linarith [hx0 j]⟩, hx0 j, by linarith⟩
    have hT_meas : MeasurableSet T :=
      (hSfun_meas.preimage measurable_snd).inter ((measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (measurable_const.sub (Finset.measurable_sum _ fun a _ ↦
          (measurable_pi_apply a).comp measurable_snd))))
    have hcomp : ∫ x in euclidSimplex (k + 1), g j x = ∫ p in T, g j (e.symm p) := by
      rw [← hpre]; exact (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ g j (e.symm p)) T).symm.trans
        (setIntegral_congr_fun (hpre ▸ (isClosed_euclidSimplex (k + 1)).measurableSet) fun x _ ↦ by simp) |>.symm
    have hint_T : Integrable (Set.indicator T (fun p ↦ g j (e.symm p))) volume := by
      rw [integrable_indicator_iff hT_meas, IntegrableOn]
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding (f := fun p ↦ g j (e.symm p)) (s := T)).mp
        ((hpre ▸ hg_int j).congr_fun (fun x _ ↦ by simp) (hpre ▸ (isClosed_euclidSimplex (k + 1)).measurableSet))
    rw [hcomp, ← integral_indicator hT_meas, Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
      ← integral_const_mul, ← integral_indicator hSfun_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; by_cases hy : y ∈ Sfun
    · rw [Set.indicator_of_mem hy]
      have hind : (fun t : ℝ ↦ T.indicator (fun p ↦ g j (e.symm p)) (t, y)) =
          (Icc (0 : ℝ) (1 - ∑ a, y a)).indicator (fun t ↦ g j (e.symm (t, y))) := by
        funext t; by_cases ht : t ∈ Icc (0 : ℝ) (1 - ∑ a, y a)
        · rw [Set.indicator_of_mem (show (t, y) ∈ T from ⟨hy, ht⟩), Set.indicator_of_mem ht]
        · rw [Set.indicator_of_notMem (show (t, y) ∉ T from fun h ↦ ht h.2), Set.indicator_of_notMem ht]
      rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 - ∑ a, y a by linarith [hy.2])]
      let γ : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun t ↦ WithLp.toLp 2 (j.insertNth t y)
      have hγ_lin : ∀ t, γ t = γ 0 + t • stdBasis (k + 1) j := fun t ↦ by
        ext i; simp only [γ, PiLp.add_apply, PiLp.smul_apply, stdBasis_apply, PiLp.single_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij; simp [Fin.succAbove_ne]
      have hγ_mem : ∀ t ∈ Icc (0 : ℝ) (1 - ∑ a, y a), γ t ∈ euclidSimplex (k + 1) := fun t ht ↦ by
        rw [← hpre, Set.mem_preimage, show γ t = e.symm (t, y) from rfl, e.apply_symm_apply]; exact ⟨hy, ht⟩
      let F : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (j : ℕ) * α (γ t) (j.removeNth (stdBasis (k + 1)))
      have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) (1 - ∑ a, y a), HasDerivAt F (g j (e.symm (t, y))) t := fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith [hy.2])] at ht; rw [show e.symm (t, y) = γ t from rfl]
        have hd_α : HasFDerivAt (fun z ↦ α z (j.removeNth (stdBasis (k + 1))))
            (fderiv ℝ (fun z ↦ α z (j.removeNth (stdBasis (k + 1)))) (γ t)) (γ t) :=
          ((ContinuousAlternatingMap.apply ℝ _ ℝ (j.removeNth (stdBasis (k + 1)))).differentiableAt.comp (γ t)
            ((hα_at (γ t) (hsub (hγ_mem t ht))).differentiableAt (by simp))).hasFDerivAt
        have hd_γ : HasDerivAt γ (stdBasis (k + 1) j) t := by
          rw [show γ = fun r ↦ γ 0 + r • stdBasis (k + 1) j from funext hγ_lin]
          simpa using ((hasDerivAt_id t).smul_const (stdBasis (k + 1) j)).const_add (γ 0)
        simpa [F, g] using (hd_α.comp_hasDerivAt t hd_γ).const_mul ((-1 : ℝ) ^ (j : ℕ))
      have hcont_g : ContinuousOn (fun t ↦ g j (e.symm (t, y))) (Icc 0 (1 - ∑ a, y a)) :=
        (hg_cont j).comp (show Continuous γ by rw [show γ = fun r ↦ γ 0 + r • stdBasis (k + 1) j from funext hγ_lin]; fun_prop).continuousOn
          fun t ht ↦ hsub (hγ_mem t ht)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_g.intervalIntegrable_of_Icc (by linarith [hy.2]))]
      simp only [F, γ]; ring
    · rw [Set.indicator_of_notMem hy]
      simp_rw [show ∀ t : ℝ, T.indicator (fun p ↦ g j (e.symm p)) (t, y) = 0 from fun t ↦ Set.indicator_of_notMem (fun h ↦ hy h.1) _]; simp
  simp_rw [hj_ftc]
  have hSfun_to_euclid : ∀ f : EuclideanSpace ℝ (Fin k) → ℝ, ∫ y in Sfun, f (WithLp.toLp 2 y) = ∫ y in euclidSimplex k, f y := fun f ↦
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding f (euclidSimplex k)
  have hint_face : ∀ (φ : (Fin k → ℝ) → Fin (k + 1) → ℝ) (_ : Continuous φ)
      (_ : ∀ y ∈ Sfun, WithLp.toLp 2 (φ y) ∈ euclidSimplex (k + 1)) (j : Fin (k + 1)),
      IntegrableOn (fun y : Fin k → ℝ ↦ α (WithLp.toLp 2 (φ y)) (j.removeNth (stdBasis (k + 1)))) Sfun volume :=
    fun φ hφc hφm j ↦ ((ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
      (hα.continuousOn.comp ((EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.comp hφc).continuousOn
        fun y hy ↦ hsub (hφm y hy))).integrableOn_compact hSfun_comp
  have hint_ins : ∀ (c : (Fin k → ℝ) → ℝ) (_ : Continuous c) (_ : ∀ y ∈ Sfun, 0 ≤ c y ∧ c y + ∑ a, y a ≤ 1)
      (j : Fin (k + 1)), IntegrableOn (fun y : Fin k → ℝ ↦ α (WithLp.toLp 2 (j.insertNth (c y) y)) (j.removeNth (stdBasis (k + 1)))) Sfun volume :=
    fun c hcc hcm j ↦ hint_face _ (continuous_pi fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa only [Fin.insertNth_apply_same] using hcc
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij; simpa only [Fin.insertNth_apply_succAbove] using continuous_apply a)
      (fun y hy ↦ ⟨fun i ↦ by
        by_cases hij : i = j
        · subst hij; simpa [Fin.insertNth_apply_same] using (hcm y hy).1
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hij; simpa [Fin.insertNth_apply_succAbove] using hy.1 a,
        by change ∑ i, j.insertNth (c y) y i ≤ 1; rw [Fin.sum_univ_succAbove _ j]
           simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using (hcm y hy).2⟩) j
  have hsplit : (∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * ∫ y in Sfun,
      (α (WithLp.toLp 2 (j.insertNth (1 - ∑ a, y a) y)) (j.removeNth (stdBasis (k + 1))) -
       α (WithLp.toLp 2 (j.insertNth 0 y)) (j.removeNth (stdBasis (k + 1))))) =
      (∑ j : Fin (k + 1), (-1 : ℝ) ^ (j : ℕ) * ∫ y in Sfun,
        α (WithLp.toLp 2 (j.insertNth (1 - ∑ a, y a) y)) (j.removeNth (stdBasis (k + 1)))) +
      ∑ j : Fin (k + 1), (-1 : ℝ) ^ (j.succ : ℕ) * ∫ y in Sfun,
        α (WithLp.toLp 2 (j.insertNth 0 y)) (j.removeNth (stdBasis (k + 1))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sub (hint_ins (fun y ↦ 1 - ∑ a, y a) (continuous_const.sub (continuous_finsetSum _ fun a _ ↦ continuous_apply a))
          (fun y hy ↦ ⟨by linarith [hy.2], by linarith⟩) j)
        (hint_ins (fun _ ↦ 0) continuous_const (fun y hy ↦ ⟨le_rfl, by linarith [hy.2]⟩) j),
      Fin.val_succ, pow_succ]; ring
  rw [hsplit, Fin.sum_univ_succ (f := fun i : Fin (k + 2) ↦ (-1 : ℝ) ^ (i : ℕ) *
    ∫ y in euclidSimplex k, α (faceMapEuclid i y) (fun a ↦ fderiv ℝ (faceMapEuclid i) y (stdBasis k a)))]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_mul]
    have hupper_eq : ∀ j : Fin (k + 1),
        ∫ y in Sfun, α (WithLp.toLp 2 (j.insertNth (1 - ∑ a, y a) y)) (j.removeNth (stdBasis (k + 1))) =
          ∫ u in Sfun, α (WithLp.toLp 2 (Fin.cons (1 - ∑ a, u a) u)) (j.removeNth (stdBasis (k + 1))) := fun j ↦ by
      refine Fin.cases (by simp) (fun l ↦ ?_) j
      cases k with
      | zero => exact Fin.elim0 l
      | succ m =>
        have hcov := (measurePreserving_simplexFace0Equiv l).setIntegral_preimage_emb (simplexFace0Equiv l).measurableEmbedding
          (fun y ↦ α (WithLp.toLp 2 (l.succ.insertNth (1 - ∑ a, y a) y)) (l.succ.removeNth (stdBasis (m + 2)))) Sfun
        rw [simplexFace0Equiv_preimage_simplex l] at hcov; rw [← hcov]
        exact setIntegral_congr_fun hSfun_meas fun u _ ↦ by rw [insertNth_simplexFace0Equiv l u]
    simp_rw [hupper_eq, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint_face (fun u ↦ Fin.cons (1 - ∑ a, u a) u)
      (continuous_pi fun i ↦ Fin.cases (continuous_const.sub (continuous_finsetSum _ fun a _ ↦ continuous_apply a))
        (fun a ↦ continuous_apply a) i)
      (fun u hu ↦ ⟨fun i ↦ Fin.cases (by simp; linarith [hu.2]) (fun a ↦ hu.1 a) i,
        by change ∑ i, Fin.cons (1 - ∑ a, u a) u i ≤ 1; rw [Fin.sum_univ_succ]; simp⟩) j).const_mul _, ← hSfun_to_euclid]
    refine setIntegral_congr_fun hSfun_meas fun u _ ↦ ?_
    rw [faceMapEuclid_zero_apply, show (fun a : Fin k ↦ fderiv ℝ (faceMapEuclid (0 : Fin (k + 2))) (WithLp.toLp 2 u) (stdBasis k a)) =
      fun a : Fin k ↦ stdBasis (k + 1) a.succ - stdBasis (k + 1) 0 from funext (fderiv_faceMapEuclid_zero _), alt_sub_zero_eq_sum_removeNth]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; rw [← hSfun_to_euclid]
    refine setIntegral_congr_fun hSfun_meas fun y _ ↦ ?_
    rw [faceMapEuclid_succ_apply]; congr 1; funext a; exact (fderiv_faceMapEuclid_succ j _ a).symm

/-- Non-vacuous sanity check: the 1-dimensional standard simplex `[0, 1]` has Lebesgue volume `1`. -/
theorem volume_euclidSimplex_one : volume (euclidSimplex 1) = 1 := by
  have hpre : euclidFin1Equiv ⁻¹' Icc (0 : ℝ) 1 = euclidSimplex 1 := by
    ext x; simp only [Set.mem_preimage, Set.mem_Icc, euclidSimplex, Fin.forall_fin_one, Fin.sum_univ_one]; rfl
  rw [← hpre, volume_preserving_euclidFin1Equiv.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]; simp

end EuclidSimplexStokes

end SymmetryPhysics.Topology.GeometricBordism
