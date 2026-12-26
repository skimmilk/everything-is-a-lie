/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.SuccPred
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Affine Simplices, Barycenters, and Subdivision Diameter Shrinkage

This module develops affine simplices on the standard topological simplex
`Δ^n = stdSimplex ℝ (Fin (n + 1))`, their cone and barycenter operations, the finite sets
`sdSimplices` and `sdSimplicesIter` of affine simplices produced by iterated barycentric
subdivision, the diameter shrinkage inequality `simplexDiam u ≤ (n / (n + 1)) ^ k`, and
face heredity of iterated subdivisions.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision

open scoped BigOperators

/-! ### 1. Affine Simplices on `stdSimplex ℝ (Fin (n + 1))` -/

/-- The standard topological `n`-simplex `Δ^n = stdSimplex ℝ (Fin (n + 1))`. -/
abbrev StdSimp (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

/-- An affine `m`-simplex in `Δ^n` specified by its `m + 1` vertices in `Δ^n`. -/
abbrev AffSimplex (n m : ℕ) : Type := Fin (m + 1) → StdSimp n

/-- The `i`-th standard vertex of `Δ^n`. -/
noncomputable def stdVertex {n : ℕ} (i : Fin (n + 1)) : StdSimp n :=
  ⟨Pi.single i (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · simp⟩

@[simp]
lemma stdVertex_apply {n : ℕ} (i j : Fin (n + 1)) :
    (stdVertex i : StdSimp n) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [stdVertex]
  · simp [stdVertex, h]

/-- The affine map `Δ^m → Δ^n` determined by vertices `v : Fin (m + 1) → Δ^n`. -/
noncomputable def affineSimplex {n m : ℕ} (v : AffSimplex n m) : C(StdSimp m, StdSimp n) where
  toFun t :=
    ⟨fun j => ∑ i : Fin (m + 1), t i * (v i) j, by
      refine ⟨fun j => Finset.sum_nonneg fun i _ =>
        mul_nonneg (stdSimplex.zero_le t i) (stdSimplex.zero_le (v i) j), ?_⟩
      rw [Finset.sum_comm]
      calc ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), t i * (v i) j
          = ∑ i : Fin (m + 1), t i * ∑ j : Fin (n + 1), (v i) j := by
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
        _ = ∑ i : Fin (m + 1), t i * 1 := by
            refine Finset.sum_congr rfl fun i _ => by rw [stdSimplex.sum_eq_one (v i)]
        _ = 1 := by simp [stdSimplex.sum_eq_one t]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun j => continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _

@[simp]
lemma affineSimplex_apply {n m : ℕ} (v : AffSimplex n m) (t : StdSimp m) (j : Fin (n + 1)) :
    (affineSimplex v t) j = ∑ i : Fin (m + 1), t i * (v i) j := rfl

@[simp]
lemma affineSimplex_stdVertex (n : ℕ) :
    affineSimplex (stdVertex : AffSimplex n n) = ContinuousMap.id (StdSimp n) := by
  ext t j
  simp [affineSimplex_apply, stdVertex_apply]

@[simp]
lemma affineSimplex_eval_stdVertex {n m : ℕ} (v : AffSimplex n m) (i : Fin (m + 1)) :
    affineSimplex v (stdVertex i) = v i := by
  ext j
  change ∑ a : Fin (m + 1), (stdVertex i) a * (v a) j = (v i) j
  simp [stdVertex_apply]

lemma affineSimplex_comp {k n m : ℕ} (w : AffSimplex k n) (v : AffSimplex n m) :
    (affineSimplex w).comp (affineSimplex v) = affineSimplex (fun i => affineSimplex w (v i)) := by
  ext t r
  change ∑ j : Fin (n + 1), (∑ i : Fin (m + 1), t i * (v i) j) * (w j) r =
    ∑ i : Fin (m + 1), t i * ∑ j : Fin (n + 1), (v i) j * (w j) r
  calc ∑ j : Fin (n + 1), (∑ i : Fin (m + 1), t i * (v i) j) * (w j) r
      = ∑ j : Fin (n + 1), ∑ i : Fin (m + 1), t i * ((v i) j * (w j) r) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), t i * ((v i) j * (w j) r) := Finset.sum_comm
    _ = ∑ i : Fin (m + 1), t i * ∑ j : Fin (n + 1), (v i) j * (w j) r := by
        refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm

/-- The `i`-th face of the standard `(n + 1)`-simplex as an affine `n`-simplex in `Δ^{n+1}`. -/
noncomputable def faceVerts {n : ℕ} (i : Fin (n + 2)) : AffSimplex (n + 1) n :=
  fun a => stdVertex (i.succAbove a)

lemma affineSimplex_faceVerts {n : ℕ} (i : Fin (n + 2)) :
    affineSimplex (faceVerts i) = ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩ := by
  ext t j
  change ∑ a : Fin (n + 1), t a * (stdVertex (i.succAbove a)) j =
    FunOnFinite.linearMap ℝ ℝ i.succAbove t j
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [stdVertex_apply]
  by_cases h : i.succAbove a = j
  · simp [h]
  · have h' : j ≠ i.succAbove a := Ne.symm h
    simp [h, h']

lemma affineSimplex_comp_faceVerts {k m : ℕ} (v : AffSimplex k (m + 1)) (i : Fin (m + 2)) :
    (affineSimplex v).comp (affineSimplex (faceVerts i)) = affineSimplex (v ∘ i.succAbove) := by
  rw [affineSimplex_comp]
  congr 1
  funext a
  exact affineSimplex_eval_stdVertex v (i.succAbove a)

/-- Cone of an affine `m`-simplex `v` in `Δ^n` from a point `p ∈ Δ^n`. -/
def coneVerts {n m : ℕ} (p : StdSimp n) (v : AffSimplex n m) : AffSimplex n (m + 1) :=
  Fin.cons p v

lemma coneVerts_comp_succAbove_zero {n m : ℕ} (p : StdSimp n) (v : AffSimplex n m) :
    coneVerts p v ∘ (0 : Fin (m + 2)).succAbove = v := by
  funext a
  simp [coneVerts]

lemma coneVerts_comp_succAbove_succ {n m : ℕ} (p : StdSimp n) (v : AffSimplex n (m + 1))
    (i : Fin (m + 2)) :
    coneVerts p v ∘ i.succ.succAbove = coneVerts p (v ∘ i.succAbove) := by
  funext a
  refine Fin.cases ?_ ?_ a
  · simp [coneVerts]
  · intro b
    have hsucc : i.succ.succAbove b.succ = (i.succAbove b).succ := by
      apply Fin.ext
      simp only [Fin.succAbove]
      split_ifs <;> simp [Fin.lt_def] at * <;> omega
    simp [coneVerts, hsucc]

lemma affineSimplex_coneVerts {k n m : ℕ} (w : AffSimplex k n) (p : StdSimp n)
    (v : AffSimplex n m) :
    (fun a => affineSimplex w (coneVerts p v a)) =
      coneVerts (affineSimplex w p) (fun a => affineSimplex w (v a)) := by
  funext a
  refine Fin.cases ?_ ?_ a <;> simp [coneVerts]

/-- The barycenter of an affine `m`-simplex `v` in `Δ^n`. -/
noncomputable def barycenter {n m : ℕ} (v : AffSimplex n m) : StdSimp n :=
  ⟨fun j => ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (v i) j, by
    have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hm.le)
      (Finset.sum_nonneg fun i _ => stdSimplex.zero_le (v i) j), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (v i) j = (m + 1 : ℝ) := by
      simp_rw [stdSimplex.sum_eq_one]
      simp
    rw [hsum, inv_mul_cancel₀ hm.ne']⟩

@[simp]
lemma barycenter_apply {n m : ℕ} (v : AffSimplex n m) (j : Fin (n + 1)) :
    (barycenter v) j = ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (v i) j := rfl

lemma affineSimplex_barycenter {k n m : ℕ} (w : AffSimplex k n) (v : AffSimplex n m) :
    affineSimplex w (barycenter v) = barycenter (fun i => affineSimplex w (v i)) := by
  ext r
  change ∑ j : Fin (n + 1), (((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (v i) j) * (w j) r =
    ((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (v i) j * (w j) r
  calc ∑ j : Fin (n + 1), (((m + 1 : ℝ)⁻¹) * ∑ i : Fin (m + 1), (v i) j) * (w j) r
      = ((m + 1 : ℝ)⁻¹) *
          ∑ j : Fin (n + 1), ∑ i : Fin (m + 1), (v i) j * (w j) r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = ((m + 1 : ℝ)⁻¹) *
          ∑ i : Fin (m + 1), ∑ j : Fin (n + 1), (v i) j * (w j) r := by
        rw [Finset.sum_comm]

/-! ### 2. Diameter of Affine Simplices -/

/-- The vertex diameter of an affine `m`-simplex `v` in `Δ^n` (for the standard `L∞` metric
inherited by `stdSimplex ℝ (Fin (n + 1))`). -/
noncomputable def simplexDiam {n m : ℕ} (v : AffSimplex n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin (m + 1) × Fin (m + 1) => dist (v p.1) (v p.2))

lemma simplexDiam_nonneg {n m : ℕ} (v : AffSimplex n m) : 0 ≤ simplexDiam v := by
  have h : dist (v 0) (v 0) ≤ simplexDiam v :=
    Finset.le_sup' (f := fun p : Fin (m + 1) × Fin (m + 1) => dist (v p.1) (v p.2))
      (Finset.mem_univ (0, 0))
  simpa using h

lemma dist_vertices_le_simplexDiam {n m : ℕ} (v : AffSimplex n m) (i j : Fin (m + 1)) :
    dist (v i) (v j) ≤ simplexDiam v :=
  Finset.le_sup' (f := fun p : Fin (m + 1) × Fin (m + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

lemma abs_sub_vertices_le_simplexDiam {n m : ℕ} (v : AffSimplex n m) (i j : Fin (m + 1))
    (k : Fin (n + 1)) :
    |(v i) k - (v j) k| ≤ simplexDiam v := by
  have h1 : |(v i) k - (v j) k| = dist ((v i) k) ((v j) k) := (Real.dist_eq _ _).symm
  rw [h1]
  exact (dist_le_pi_dist (v i).1 (v j).1 k).trans (dist_vertices_le_simplexDiam v i j)

lemma dist_le_of_forall_abs_sub_le {n : ℕ} {x y : StdSimp n} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k : Fin (n + 1), |x k - y k| ≤ M) : dist x y ≤ M := by
  change dist x.1 y.1 ≤ M
  rw [dist_pi_le_iff hM]
  intro k
  rw [Real.dist_eq]
  exact h k

lemma simplexDiam_le_iff {n m : ℕ} (v : AffSimplex n m) {M : ℝ} :
    simplexDiam v ≤ M ↔ ∀ i j : Fin (m + 1), dist (v i) (v j) ≤ M := by
  unfold simplexDiam
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i j; exact h (i, j) (Finset.mem_univ _)
  · intro h p _; exact h p.1 p.2

lemma dist_affineSimplex_le_simplexDiam {n m : ℕ} (v : AffSimplex n m) (s t : StdSimp m) :
    dist (affineSimplex v s) (affineSimplex v t) ≤ simplexDiam v := by
  refine dist_le_of_forall_abs_sub_le (simplexDiam_nonneg v) fun k => ?_
  have hdiff : (affineSimplex v s) k - (affineSimplex v t) k =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), s i * t j * ((v i) k - (v j) k) := by
    have hs := stdSimplex.sum_eq_one s
    have ht := stdSimplex.sum_eq_one t
    calc (∑ i, s i * (v i) k) - (∑ j, t j * (v j) k)
        = (∑ i, s i * (v i) k) * (∑ j, t j) -
            (∑ i, s i) * (∑ j, t j * (v j) k) := by rw [hs, ht, mul_one, one_mul]
      _ = (∑ i, ∑ j, s i * t j * (v i) k) -
            (∑ i, ∑ j, s i * t j * (v j) k) := by
          congr 1
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, s i * t j * ((v i) k - (v j) k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i, ∑ j, s i * t j * ((v i) k - (v j) k)|
      ≤ ∑ i, |∑ j, s i * t j * ((v i) k - (v j) k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |s i * t j * ((v i) k - (v j) k)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, s i * t j * simplexDiam v := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have hst : 0 ≤ s i * t j :=
          mul_nonneg (stdSimplex.zero_le s i) (stdSimplex.zero_le t j)
        rw [abs_mul, abs_of_nonneg hst]
        exact mul_le_mul_of_nonneg_left (abs_sub_vertices_le_simplexDiam v i j k) hst
    _ = simplexDiam v := by
        have hs := stdSimplex.sum_eq_one s
        have ht := stdSimplex.sum_eq_one t
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ht, mul_one, hs, one_mul]

lemma dist_barycenter_vertex_le {n m : ℕ} (v : AffSimplex n m) (j : Fin (m + 1)) :
    dist (barycenter v) (v j) ≤ ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v := by
  have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  refine dist_le_of_forall_abs_sub_le (mul_nonneg (by positivity) (simplexDiam_nonneg v)) fun k => ?_
  have hdiff : (barycenter v) k - (v j) k =
      ((m + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.univ.erase j, ((v i) k - (v j) k) := by
    have hcard : (∑ _i : Fin (m + 1), (v j) k) = (m + 1 : ℝ) * (v j) k := by
      simp [Finset.sum_const]
    have hsplit : ∑ i : Fin (m + 1), ((v i) k - (v j) k) =
        ∑ i ∈ Finset.univ.erase j, ((v i) k - (v j) k) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_add]
    rw [barycenter_apply, ← hsplit, Finset.sum_sub_distrib, hcard, mul_sub,
      inv_mul_cancel_left₀ hm.ne']
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hm.le)]
  calc ((m + 1 : ℝ)⁻¹) * |∑ i ∈ Finset.univ.erase j, ((v i) k - (v j) k)|
      ≤ ((m + 1 : ℝ)⁻¹) * ∑ i ∈ Finset.univ.erase j, |(v i) k - (v j) k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm.le)
    _ ≤ ((m + 1 : ℝ)⁻¹) * ∑ _i ∈ Finset.univ.erase j, simplexDiam v :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => abs_sub_vertices_le_simplexDiam v i j k)
          (inv_nonneg.mpr hm.le)
    _ = ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
        ring

lemma dist_barycenter_affineSimplex_le {n m : ℕ} (v : AffSimplex n m) (s : StdSimp m) :
    dist (barycenter v) (affineSimplex v s) ≤ ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v := by
  have hM : 0 ≤ ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v :=
    mul_nonneg (by positivity) (simplexDiam_nonneg v)
  refine dist_le_of_forall_abs_sub_le hM fun k => ?_
  have hdiff : (barycenter v) k - (affineSimplex v s) k =
      ∑ j : Fin (m + 1), s j * ((barycenter v) k - (v j) k) := by
    have hs := stdSimplex.sum_eq_one s
    calc (barycenter v) k - ∑ j, s j * (v j) k
        = (∑ j, s j) * (barycenter v) k - ∑ j, s j * (v j) k := by rw [hs, one_mul]
      _ = ∑ j, s j * ((barycenter v) k - (v j) k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ j, s j * ((barycenter v) k - (v j) k)|
      ≤ ∑ j, |s j * ((barycenter v) k - (v j) k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, s j * (((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hsj := stdSimplex.zero_le s j
        rw [abs_mul, abs_of_nonneg hsj]
        have hbj : |(barycenter v) k - (v j) k| ≤
            ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v := by
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist (barycenter v).1 (v j).1 k).trans (dist_barycenter_vertex_le v j)
        exact mul_le_mul_of_nonneg_left hbj hsj
    _ = ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v := by
        rw [← Finset.sum_mul, stdSimplex.sum_eq_one s, one_mul]

lemma simplexDiam_stdVertex_le_one (n : ℕ) : simplexDiam (stdVertex : AffSimplex n n) ≤ 1 := by
  rw [simplexDiam_le_iff]
  intro i j
  refine dist_le_of_forall_abs_sub_le zero_le_one fun k => ?_
  rw [stdVertex_apply, stdVertex_apply]
  split_ifs <;> norm_num

lemma simplexDiam_face_le {n m : ℕ} (v : AffSimplex n (m + 1)) (i : Fin (m + 2)) :
    simplexDiam (v ∘ i.succAbove) ≤ simplexDiam v := by
  rw [simplexDiam_le_iff]
  intro a b
  exact dist_vertices_le_simplexDiam v (i.succAbove a) (i.succAbove b)

/-! ### 3. Subdivision Simplex Sets, Diameter Shrinkage, and Face Heredity -/

open Classical in
/-- Finite set of all `m`-simplices in the first barycentric subdivision of `Δ^m`. -/
noncomputable def sdSimplices (m : ℕ) : Finset (AffSimplex m m) :=
  match m with
  | 0 => {stdVertex}
  | m + 1 =>
    Finset.univ.biUnion fun i : Fin (m + 2) =>
      (sdSimplices m).image fun u =>
        coneVerts (barycenter (stdVertex : AffSimplex (m + 1) (m + 1)))
          (fun a => affineSimplex (faceVerts i) (u a))

open Classical in
/-- Finite set of all `n`-simplices in the `k`-th iterated barycentric subdivision of `Δ^n`. -/
noncomputable def sdSimplicesIter (n k : ℕ) : Finset (AffSimplex n n) :=
  match k with
  | 0 => {stdVertex}
  | k + 1 =>
    (sdSimplicesIter n k).biUnion fun u =>
      (sdSimplices n).image fun w => fun a => affineSimplex u (w a)

/-- Diameter shrinkage for one barycentric subdivision of an affine `m`-simplex `v` in `Δ^n`. -/
theorem simplexDiam_sdSimplices_le {n : ℕ} :
    ∀ {m : ℕ} (v : AffSimplex n m) {u : AffSimplex m m},
      u ∈ sdSimplices m →
      simplexDiam (fun a => affineSimplex v (u a)) ≤ ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam v
  | 0, v, u, hu => by
    have hu' : u = stdVertex := by simpa [sdSimplices] using hu
    subst hu'
    rw [simplexDiam_le_iff]
    intro i j
    fin_cases i; fin_cases j
    simp
  | m + 1, v, u, hu => by
    classical
    obtain ⟨i, w, hw, rfl⟩ := by simpa [sdSimplices] using hu
    have hvface : (fun a => affineSimplex v (affineSimplex (faceVerts i) (w a))) =
        fun a => affineSimplex (v ∘ i.succAbove) (w a) := by
      funext a
      exact congrArg (fun f : C(StdSimp m, StdSimp n) => f (w a)) (affineSimplex_comp_faceVerts v i)
    have hih : simplexDiam (fun a => affineSimplex (v ∘ i.succAbove) (w a)) ≤
        ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam (v ∘ i.succAbove) :=
      simplexDiam_sdSimplices_le (v ∘ i.succAbove) hw
    have hratio : ((m : ℝ) / (m + 1 : ℝ)) ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) := by
      have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      push_cast
      rw [div_le_div_iff₀ hm1 (by linarith)]
      nlinarith
    have hsub : simplexDiam (fun a => affineSimplex (v ∘ i.succAbove) (w a)) ≤
        (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * simplexDiam v :=
      calc simplexDiam (fun a => affineSimplex (v ∘ i.succAbove) (w a))
          ≤ ((m : ℝ) / (m + 1 : ℝ)) * simplexDiam (v ∘ i.succAbove) := hih
        _ ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * simplexDiam (v ∘ i.succAbove) :=
            mul_le_mul_of_nonneg_right hratio (simplexDiam_nonneg _)
        _ ≤ (((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) + 1 : ℝ)) * simplexDiam v :=
            mul_le_mul_of_nonneg_left (simplexDiam_face_le v i) (by positivity)
    rw [simplexDiam_le_iff]
    intro p q
    have hbar : affineSimplex v (barycenter (stdVertex : AffSimplex (m + 1) (m + 1))) =
        barycenter v := by
      rw [affineSimplex_barycenter]
      congr 1; funext a; exact affineSimplex_eval_stdVertex v a
    refine Fin.cases ?_ (fun a => ?_) p <;> refine Fin.cases ?_ (fun b => ?_) q
    · simp only [coneVerts, Fin.cons_zero, dist_self]
      exact mul_nonneg (by positivity) (simplexDiam_nonneg v)
    · simp only [coneVerts, Fin.cons_zero, Fin.cons_succ, hbar]
      exact dist_barycenter_affineSimplex_le v (affineSimplex (faceVerts i) (w b))
    · simp only [coneVerts, Fin.cons_zero, Fin.cons_succ, hbar, dist_comm]
      exact dist_barycenter_affineSimplex_le v (affineSimplex (faceVerts i) (w a))
    · simp only [coneVerts, Fin.cons_succ]
      have ha : affineSimplex v (affineSimplex (faceVerts i) (w a)) =
          affineSimplex (v ∘ i.succAbove) (w a) := congrFun hvface a
      have hb : affineSimplex v (affineSimplex (faceVerts i) (w b)) =
          affineSimplex (v ∘ i.succAbove) (w b) := congrFun hvface b
      rw [ha, hb]
      exact (dist_vertices_le_simplexDiam (fun c => affineSimplex (v ∘ i.succAbove) (w c)) a b).trans hsub

/-- Diameter shrinkage for `k`-fold iterated barycentric subdivision on `Δ^n`. -/
theorem simplexDiam_sdSimplicesIter_le (n : ℕ) :
    ∀ (k : ℕ) {u : AffSimplex n n}, u ∈ sdSimplicesIter n k →
      simplexDiam u ≤ ((n : ℝ) / (n + 1 : ℝ)) ^ k
  | 0, u, hu => by
    have hu' : u = stdVertex := by simpa [sdSimplicesIter] using hu
    subst hu'
    simpa using simplexDiam_stdVertex_le_one n
  | k + 1, u, hu => by
    classical
    obtain ⟨v, hv, w, hw, rfl⟩ := by simpa [sdSimplicesIter] using hu
    calc simplexDiam (fun a => affineSimplex v (w a))
        ≤ ((n : ℝ) / (n + 1 : ℝ)) * simplexDiam v := simplexDiam_sdSimplices_le v hw
      _ ≤ ((n : ℝ) / (n + 1 : ℝ)) * ((n : ℝ) / (n + 1 : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left (simplexDiam_sdSimplicesIter_le n k hv) (by positivity)
      _ = ((n : ℝ) / (n + 1 : ℝ)) ^ (k + 1) := by rw [pow_succ']

/-- Face heredity: every simplex in the `k`-th subdivision of a face of `Δ^{n+1}` is a face
of some simplex in the `k`-th subdivision of `Δ^{n+1}`. -/
theorem sdSimplicesIter_face_heredity {n : ℕ} (j : Fin (n + 2)) :
    ∀ (k : ℕ) {w : AffSimplex n n}, w ∈ sdSimplicesIter n k →
      ∃ u ∈ sdSimplicesIter (n + 1) k, ∃ r : Fin (n + 2),
        (fun a => affineSimplex (faceVerts j) (w a)) = u ∘ r.succAbove
  | 0, w, hw => by
    have hw' : w = stdVertex := by simpa [sdSimplicesIter] using hw
    subst hw'
    refine ⟨stdVertex, by simp [sdSimplicesIter], j, ?_⟩
    funext a
    simp [faceVerts]
  | k + 1, w, hw => by
    classical
    obtain ⟨v, hv, z, hz, rfl⟩ := by simpa [sdSimplicesIter] using hw
    obtain ⟨u, hu, r, hr⟩ := sdSimplicesIter_face_heredity j k hv
    let s : AffSimplex (n + 1) (n + 1) :=
      coneVerts (barycenter (stdVertex : AffSimplex (n + 1) (n + 1)))
        (fun a => affineSimplex (faceVerts r) (z a))
    have hs : s ∈ sdSimplices (n + 1) :=
      Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
    refine ⟨fun a => affineSimplex u (s a),
      Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩, 0, ?_⟩
    funext a
    simp only [Function.comp_apply, s, coneVerts, Fin.succAbove_zero, Fin.cons_succ]
    have hcomp1 := congrArg (fun f : C(StdSimp n, StdSimp (n + 1)) => f (z a))
      (affineSimplex_comp (faceVerts j) v)
    have hcomp2 := congrArg (fun f : C(StdSimp n, StdSimp (n + 1)) => f (z a))
      (affineSimplex_comp_faceVerts u r)
    change (affineSimplex (faceVerts j)).comp (affineSimplex v) (z a) =
      (affineSimplex u).comp (affineSimplex (faceVerts r)) (z a)
    rw [hcomp1, hcomp2, hr]

/-- Monotonicity of subdivision images: every simplex in `sdSimplicesIter n (k + 1)` has
image contained in the image of some simplex in `sdSimplicesIter n k`. -/
lemma sdSimplicesIter_succ_range_subset {n k : ℕ} {u : AffSimplex n n}
    (hu : u ∈ sdSimplicesIter n (k + 1)) :
    ∃ v ∈ sdSimplicesIter n k, Set.range (affineSimplex u) ⊆ Set.range (affineSimplex v) := by
  classical
  obtain ⟨v, hv, w, _, rfl⟩ := by simpa [sdSimplicesIter] using hu
  refine ⟨v, hv, ?_⟩
  rintro y ⟨t, rfl⟩
  have h := congrArg (fun f : C(StdSimp n, StdSimp n) => f t) (affineSimplex_comp v w)
  exact ⟨affineSimplex w t, h⟩

end SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
