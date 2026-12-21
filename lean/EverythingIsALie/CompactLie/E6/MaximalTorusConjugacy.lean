/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.Connectedness
import EverythingIsALie.CompactLie.General.MatrixLieExpSurj

/-!
# Exponential Surjectivity, Path-Connectedness, and Full-Group Maximal-Torus Conjugacy for `CompactE6`

Builds on `CompactE6Connectedness` and `CompactMatrixLieExpSurj` to prove the flagship `E₆`
group-level structural theorems unconditionally on all of `CompactE6`:
1. **Exponential Bridge & Lie-Algebra Maximality (`e6ExpMat_eq_normedSpace_exp`, `e6LieAlg_of_exp_mem`):**
   identifies `e6ExpMat X t` with `NormedSpace.exp (t • X)` and proves that every skew-Hermitian
   `X : Mat27C` whose one-parameter exponential stays in `CompactE6` lies in `E6LieAlg`.
2. **Full-Group Exponential Surjectivity & Path-Connectedness (`e6Exp_surjective`, `compactE6_isPathConnected`):**
   applies `compact_unitary_subgroup_exp_surjective` to `CompactE6` using `compactE6_preconnectedSpace`.
3. **Unconditional Full-Group Maximal-Torus Conjugacy (`compactE6_maximal_torus_conjugacy`,
   `compactE6_maximal_torus_conjugacy_dominant`, `compactE6_conj_invariant_eq_iff_torus`):**
   combines `e6Exp_surjective` with Hunt variational Cartan conjugacy (`CompactE6CartanConjugacy`),
   together with concrete non-torus sanity checks (`e6Swap34`, `e6SimpleRefl 0`) and the master
   summary theorem `compact_e6_exp_and_torus_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.E6TorusConj
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Exponential Bridge `e6ExpMat = NormedSpace.exp` & Maximality `e6LieAlg_of_exp_mem` -/

private lemma mat27CLM_mul (A B : Mat27C) : mat27CLM (A * B) = mat27CLM A * mat27CLM B := by
  ext v i; simp [mat27CLM_apply, Matrix.mulVec_mulVec]

private lemma mat27CLM_one : mat27CLM (1 : Mat27C) = 1 := by
  ext v i; simp [mat27CLM_apply]

private lemma mat27CLM_smul (t : ℝ) (X : Mat27C) : t • mat27CLM X = mat27CLM (t • X) := by
  ext v i; simp [mat27CLM_apply, Matrix.smul_mulVec]

private lemma mat27CLM_pow (A : Mat27C) (n : ℕ) : (mat27CLM A) ^ n = mat27CLM (A ^ n) := by
  induction n with
  | zero => exact mat27CLM_one.symm
  | succ k ih => rw [pow_succ, pow_succ, ih, mat27CLM_mul]

/-- Exact match between the operator exponential `e6ExpMat X t` and `NormedSpace.exp (t • X)`. -/
theorem e6ExpMat_eq_normedSpace_exp (X : Mat27C) (t : ℝ) :
    e6ExpMat X t = NormedSpace.exp (t • X) := by
  have hsumR : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • mat27CLM X) ^ n) (e6ExpCLM X t) := by
    simpa [e6ExpCLM, NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • mat27CLM X)
  let ev : (Vec27C →L[ℝ] Vec27C) →+ Mat27C :=
    { toFun := fun L => Matrix.of fun i j => L (Pi.single j 1) i
      map_zero' := by ext i j; rfl
      map_add' := fun A B => by ext i j; rfl }
  have hev_cont : Continuous ev :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (ContinuousLinearMap.apply ℝ Vec27C (Pi.single j 1)).continuous
  have hmap : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • (t • X) ^ n) (e6ExpMat X t) := by
    have hm := hsumR.map ev hev_cont
    have hfn : (⇑ev ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • mat27CLM X) ^ n) =
        fun n : ℕ => (n.factorial : ℚ)⁻¹ • (t • X) ^ n := funext fun n => by
      change Matrix.of (fun i j => ((n.factorial : ℝ)⁻¹ • (t • mat27CLM X) ^ n) (Pi.single j 1) i) = _
      rw [mat27CLM_smul, mat27CLM_pow]
      ext i j
      simp [mat27CLM_apply, Rat.smul_def, Complex.real_smul]
    rwa [hfn] at hm
  rw [NormedSpace.exp_eq_tsum ℚ]; exact hmap.tsum_eq.symm

private lemma hasDerivAt_det3_zero (A A' : ℝ → Mat3C)
    (h : ∀ i j : Fin 3, HasDerivAt (fun t => A t i j) (A' 0 i j) 0) :
    HasDerivAt (fun t => (A t).det) (((A 0).adjugate * A' 0).trace) 0 := by
  have hmul3 (a b c : ℝ → ℂ) (a' b' c' : ℂ) (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
      (hc : HasDerivAt c c' 0) :
      HasDerivAt (fun t => a t * b t * c t) (a' * b 0 * c 0 + a 0 * b' * c 0 + a 0 * b 0 * c') 0 :=
    ((ha.mul hb).mul hc).congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hd : (fun t => (A t).det) = fun t =>
      A t 0 0 * A t 1 1 * A t 2 2 - A t 0 0 * A t 1 2 * A t 2 1 - A t 0 1 * A t 1 0 * A t 2 2 +
      A t 0 1 * A t 1 2 * A t 2 0 + A t 0 2 * A t 1 0 * A t 2 1 - A t 0 2 * A t 1 1 * A t 2 0 :=
    funext fun t => by simp [Matrix.det_fin_three]
  rw [hd]
  have h1 := (((((hmul3 _ _ _ _ _ _ (h 0 0) (h 1 1) (h 2 2)).sub (hmul3 _ _ _ _ _ _ (h 0 0) (h 1 2) (h 2 1))).sub
    (hmul3 _ _ _ _ _ _ (h 0 1) (h 1 0) (h 2 2))).add (hmul3 _ _ _ _ _ _ (h 0 1) (h 1 2) (h 2 0))).add
    (hmul3 _ _ _ _ _ _ (h 0 2) (h 1 0) (h 2 1))).sub (hmul3 _ _ _ _ _ _ (h 0 2) (h 1 1) (h 2 0))
  refine h1.congr_deriv ?_
  simp [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring

private lemma hasDerivAt_trace_mul3_zero (A B C A' B' C' : ℝ → Mat3C)
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' 0 i j) 0)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (B' 0 i j) 0)
    (hC : ∀ i j, HasDerivAt (fun t => C t i j) (C' 0 i j) 0) :
    HasDerivAt (fun t => (A t * B t * C t).trace)
      ((B 0 * C 0 * A' 0).trace + (C 0 * A 0 * B' 0).trace + (A 0 * B 0 * C' 0).trace) 0 := by
  have heq : (fun t => (A t * B t * C t).trace) = fun t =>
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A t i j * B t j k * C t k i := funext fun t => by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [heq]
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ((hA i j).mul (hB j k)).mul (hC k i)
  refine hd.congr_deriv ?_
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- **Lie Algebra Maximality (`E6LieAlg`):** every skew-Hermitian `27 × 27` matrix whose
one-parameter exponential stays in `CompactE6` lies in `E6LieAlg`. -/
theorem e6LieAlg_of_exp_mem (X : Mat27C) (hskew : Xᴴ = -X)
    (hexp : ∀ t : ℝ, ∃ g ∈ CompactE6, g.1 = NormedSpace.exp (t • X)) : X ∈ E6LieAlg := by
  refine ⟨hskew, fun v => ?_⟩
  let M (s : ℝ) : TriC := albertToTri (e6ExpCLM X s v)
  let M' (s : ℝ) : TriC := albertToTri (X *ᵥ e6ExpCLM X s v)
  have hconst (s : ℝ) : triCubic (M s) = triCubic (albertToTri v) := by
    obtain ⟨g, hgE6, hgEq⟩ := hexp s
    change triCubic (albertToTri (e6ExpCLM X s v)) = _
    rw [← e6ExpMat_mulVec, e6ExpMat_eq_normedSpace_exp, ← hgEq, triCubic_albertToTri, triCubic_albertToTri]
    exact hgE6 v
  have hsm (r : ℝ) (w : Vec27C) : albertToTri (r • w) = (r : ℂ) • albertToTri w := by
    simpa [Complex.real_smul] using albertToTri_smul (r : ℂ) w
  have hcomp (L : Vec27C →ₗ[ℝ] ℂ) : HasDerivAt (fun r => L (e6ExpCLM X r v)) (L (X *ᵥ e6ExpCLM X 0 v)) 0 :=
    L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_e6ExpCLM_apply X v 0)
  have h1 (i j : Fin 3) : HasDerivAt (fun r => (M r).1 i j) ((M' 0).1 i j) 0 :=
    hcomp (LinearMap.mk (AddHom.mk (fun w => (albertToTri w).1 i j) fun a b => by simp [albertToTri_add])
      fun r a => by simp [hsm, Complex.real_smul])
  have h2 (i j : Fin 3) : HasDerivAt (fun r => (M r).2.1 i j) ((M' 0).2.1 i j) 0 :=
    hcomp (LinearMap.mk (AddHom.mk (fun w => (albertToTri w).2.1 i j) fun a b => by simp [albertToTri_add])
      fun r a => by simp [hsm, Complex.real_smul])
  have h3 (i j : Fin 3) : HasDerivAt (fun r => (M r).2.2 i j) ((M' 0).2.2 i j) 0 :=
    hcomp (LinearMap.mk (AddHom.mk (fun w => (albertToTri w).2.2 i j) fun a b => by simp [albertToTri_add])
      fun r a => by simp [hsm, Complex.real_smul])
  have hd_cub : HasDerivAt (fun r => triCubic (M r))
      (triCubicDeriv (albertToTri v) (albertToTri (X *ᵥ v))) 0 := by
    have hd := (((hasDerivAt_det3_zero (fun r => (M r).1) (fun r => (M' r).1) h1).add
      (hasDerivAt_det3_zero (fun r => (M r).2.1) (fun r => (M' r).2.1) h2)).add
      (hasDerivAt_det3_zero (fun r => (M r).2.2) (fun r => (M' r).2.2) h3)).sub
      (hasDerivAt_trace_mul3_zero (fun r => (M r).1) (fun r => (M r).2.1) (fun r => (M r).2.2)
        (fun r => (M' r).1) (fun r => (M' r).2.1) (fun r => (M' r).2.2) h1 h2 h3)
    refine hd.congr_deriv ?_
    simp only [M, M', e6ExpCLM_zero, one_apply_eq_self, triCubicDeriv, Matrix.sub_mul, Matrix.trace_sub]
    ring
  have hd_zero : HasDerivAt (fun r => triCubic (M r)) 0 0 := by
    simpa [hconst] using hasDerivAt_const (0 : ℝ) (triCubic (albertToTri v))
  exact hd_cub.unique hd_zero

/-! ### 2. Full-Group Exponential Surjectivity & Path-Connectedness of `CompactE6` -/

/-- **Unconditional Full-Group Exponential Surjectivity (`E₆`):**
every element of `CompactE6` is the Lie exponential `e6Exp X 1` of some `X ∈ E6LieAlg`. -/
theorem e6Exp_surjective (g : CompactE6) : ∃ X : E6LieAlg, e6Exp X 1 = g := by
  obtain ⟨X, hXmem, hXeq⟩ := compact_unitary_subgroup_exp_surjective
    CompactE6 isClosed_compactE6 compactE6_preconnectedSpace E6LieAlg
    (fun X hX => hX.1)
    (fun X hX t => ⟨(e6Exp ⟨X, hX⟩ t).1, (e6Exp ⟨X, hX⟩ t).2, e6ExpMat_eq_normedSpace_exp X t⟩)
    e6LieAlg_of_exp_mem g
  refine ⟨⟨X, hXmem⟩, Subtype.ext <| Subtype.ext ?_⟩
  change e6ExpMat X 1 = g.1.1
  rw [e6ExpMat_eq_normedSpace_exp, one_smul, hXeq]

/-- **Path-Connectedness of `CompactE6`:** every pair of elements in `CompactE6` is joined by an
explicit continuous path (via `t ↦ e6Exp X t`). -/
theorem compactE6_isPathConnected : PathConnectedSpace CompactE6 := by
  have hj1 (g : CompactE6) : Joined (1 : CompactE6) g := by
    obtain ⟨X, hX⟩ := e6Exp_surjective g
    exact ⟨{ toFun := fun t => e6Exp X (t : ℝ)
             continuous_toFun := (continuous_e6Exp X).comp continuous_subtype_val
             source' := by simp [e6Exp_zero]
             target' := by simpa using hX }⟩
  exact ⟨⟨1⟩, fun x y => (hj1 x).symm.trans (hj1 y)⟩

/-! ### 3. Unconditional Full-Group Maximal-Torus Conjugacy, Class Functions & Sanity Checks -/

/-- **Unconditional Full-Group Maximal-Torus Conjugacy (`CompactE6`):**
every `g : CompactE6` is conjugate inside `CompactE6` to a rank-6 torus element `e6TorusAngle θ`. -/
theorem compactE6_maximal_torus_conjugacy (g : CompactE6) :
    ∃ (h : CompactE6) (θ : Fin 6 → ℝ), h * g * h⁻¹ = e6TorusAngle θ := by
  obtain ⟨X, rfl⟩ := e6Exp_surjective g
  exact e6_exp_exists_conj_torus X 1

/-- Equivalent maximal-torus conjugacy directly in `(α₁, α₂, θ)` coordinates (`e6Torus`). -/
theorem compactE6_maximal_torus_conjugacy_torus (g : CompactE6) :
    ∃ (h : CompactE6) (α₁ α₂ : ℝ) (θ : Fin 4 → ℝ), h * g * h⁻¹ = e6Torus α₁ α₂ θ := by
  obtain ⟨h, φ, hφ⟩ := compactE6_maximal_torus_conjugacy g
  exact ⟨h, (e6AngleToTorus φ).1, (e6AngleToTorus φ).2.1, (e6AngleToTorus φ).2.2, hφ⟩

/-- **Dominant-Chamber Maximal-Torus Conjugacy (`CompactE6`):**
every `g : CompactE6` is conjugate to `e6Exp (e6OfCartan φ) 1` with `φ` in the closed dominant Weyl chamber. -/
theorem compactE6_maximal_torus_conjugacy_dominant (g : CompactE6) :
    ∃ (h : CompactE6) (φ : Fin 6 → ℝ), IsDominantE6Cartan φ ∧ h * g * h⁻¹ = e6Exp (e6OfCartan φ) 1 := by
  obtain ⟨X, rfl⟩ := e6Exp_surjective g
  obtain ⟨h, φ, hφ, hdom⟩ := e6_exists_conj_dominant_cartan X
  exact ⟨h, φ, hdom, by rw [e6Exp_conj, hφ]⟩

/-- **Full-Group Class-Function Determination on `T⁶`:**
two conjugation-invariant functions on `CompactE6` are equal iff they agree on `e6TorusAngle`. -/
theorem compactE6_conj_invariant_eq_iff_torus {α : Type*} (f₁ f₂ : CompactE6 → α)
    (h₁ : ∀ g x : CompactE6, f₁ (g * x * g⁻¹) = f₁ x)
    (h₂ : ∀ g x : CompactE6, f₂ (g * x * g⁻¹) = f₂ x) :
    f₁ = f₂ ↔ ∀ θ : Fin 6 → ℝ, f₁ (e6TorusAngle θ) = f₂ (e6TorusAngle θ) := by
  constructor
  · intro heq θ; rw [heq]
  · intro htor; funext g
    obtain ⟨h, θ, hθ⟩ := compactE6_maximal_torus_conjugacy g
    rw [← h₁ h g, ← h₂ h g, hθ, htor θ]

/-- Sanity check 1: `e6Swap34` lies strictly outside the maximal torus `e6TorusAngle`, yet has an
explicit Lie-algebra logarithm `e6Swap34Gen` and conjugates into `e6TorusAngle`. -/
theorem e6Swap34_non_torus_sanity :
    (∀ θ : Fin 6 → ℝ, e6Swap34 ≠ e6TorusAngle θ) ∧
    (e6Exp e6Swap34Gen (Real.pi / 2) = e6Swap34) ∧
    (∃ (h : CompactE6) (θ : Fin 6 → ℝ), h * e6Swap34 * h⁻¹ = e6TorusAngle θ) := by
  refine ⟨fun θ h => ?_, e6Exp_swap34Gen_pi_div_two, compactE6_maximal_torus_conjugacy e6Swap34⟩
  have hm := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ triToAlbert (0, 0, Matrix.single 2 1 1))).1 0 1) h
  have hL : (albertToTri (e6Swap34.1.1 *ᵥ triToAlbert (0, 0, Matrix.single 2 1 1))).1 0 1 = Complex.I := by
    change (albertToTri (triEndMat swap34Tri *ᵥ triToAlbert (0, 0, Matrix.single 2 1 1))).1 0 1 = Complex.I
    rw [triEndMat_mulVec _ (fun M N => Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
        (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
          (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))))
      (fun c M => Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
        (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring))
          (by ext i j; fin_cases i <;> fin_cases j <;> (simp [swap34Tri]; try ring)))),
      albertToTri_triToAlbert, albertToTri_triToAlbert]
    simp [swap34Tri, Matrix.single]
  have hR : (albertToTri ((e6TorusAngle θ).1.1 *ᵥ triToAlbert (0, 0, Matrix.single 2 1 1))).1 0 1 = 0 := by
    rw [e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed]
    change (albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ triToAlbert (0, 0, Matrix.single 2 1 1))).1 0 1 = 0
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert, albertToTri_triToAlbert]
    simp [su3CubedTri]
  rw [hL, hR] at hm; exact Complex.I_ne_zero hm

/-- Sanity check 2: `e6SimpleRefl 0` lies strictly outside the maximal torus `e6TorusAngle`, yet
has an exponential preimage and conjugates into `e6TorusAngle`. -/
theorem e6SimpleRefl0_non_torus_sanity :
    (∀ θ : Fin 6 → ℝ, e6SimpleRefl 0 ≠ e6TorusAngle θ) ∧
    (∃ X : E6LieAlg, e6Exp X 1 = e6SimpleRefl 0) ∧
    (∃ (h : CompactE6) (θ : Fin 6 → ℝ), h * e6SimpleRefl 0 * h⁻¹ = e6TorusAngle θ) := by
  refine ⟨fun θ h => ?_, e6Exp_surjective (e6SimpleRefl 0), compactE6_maximal_torus_conjugacy (e6SimpleRefl 0)⟩
  have hconj := e6SimpleRefl_conj 0 ![Real.pi / 2, 0, 0, 0, 0, 0]
  rw [h] at hconj
  have hcomm : e6TorusAngle θ * e6TorusAngle ![Real.pi / 2, 0, 0, 0, 0, 0] * (e6TorusAngle θ)⁻¹ =
      e6TorusAngle ![Real.pi / 2, 0, 0, 0, 0, 0] := by
    have hadd (φ₁ φ₂ : Fin 6 → ℝ) : e6TorusAngle φ₁ * e6TorusAngle φ₂ = e6TorusAngle (φ₁ + φ₂) := by
      simp only [e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed, ← map_mul]
      congr 1; refine Prod.ext ?_ (Prod.ext ?_ ?_)
      all_goals
        refine Subtype.ext ?_
        change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
        rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, ← phaseC_add]; congr 1
          fin_cases i <;> (simp [e6TriA, e6TriB, e6TriC, e6AngleToV]; ring)
        · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hadd, mul_inv_eq_iff_eq_mul, hadd, add_comm]
  rw [hcomm] at hconj
  have hAct0 : e6WeylAngleAct (e6Refl 0) ![Real.pi / 2, 0, 0, 0, 0, 0] 0 = -(Real.pi / 2) := by
    rw [e6WeylAngleAct, e6Refl_inv]
    simp [e6Refl, e6ReflMat, e6Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring
  have h0 := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ albertEC 0)).1 0 0) hconj
  have hA (φ : Fin 6 → ℝ) : (albertToTri ((e6TorusAngle φ).1.1 *ᵥ albertEC 0)).1 0 0 = phaseC (φ 0) := by
    rw [e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed]
    change (albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ albertEC 0)).1 0 0 = _
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
    have ha0 : (albertToTri (albertEC 0)).1 0 0 = 1 := by simp [albertToTri, albertEC]
    simp only [su3CubedTri, su3Diag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.star_apply, ← phaseC_neg, ha0, mul_one, ← phaseC_add]
    congr 1; simp [e6TriB, e6AngleToV]; ring
  rw [hA, hA, hAct0] at h0
  have him := congrArg Complex.im h0
  simp only [Matrix.cons_val_zero, phaseC, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two] at him
  linarith

/-- **Master Theorem (`CompactE6` Exponential Surjectivity, Path-Connectedness & Maximal-Torus Conjugacy):**
bundles Lie-algebra maximality, path-connectedness, unconditional full-group exponential surjectivity,
maximal-torus conjugacy (both angle and dominant-chamber forms), full-group class-function
determination on `T⁶`, and concrete non-torus sanity checks. -/
theorem compact_e6_exp_and_torus_conjugacy_master :
    (∀ X : Mat27C, Xᴴ = -X → (∀ t : ℝ, ∃ g ∈ CompactE6, g.1 = NormedSpace.exp (t • X)) → X ∈ E6LieAlg) ∧
    PathConnectedSpace CompactE6 ∧
    (∀ g : CompactE6, ∃ X : E6LieAlg, e6Exp X 1 = g) ∧
    (∀ g : CompactE6, ∃ (h : CompactE6) (θ : Fin 6 → ℝ), h * g * h⁻¹ = e6TorusAngle θ) ∧
    (∀ g : CompactE6, ∃ (h : CompactE6) (φ : Fin 6 → ℝ), IsDominantE6Cartan φ ∧ h * g * h⁻¹ = e6Exp (e6OfCartan φ) 1) ∧
    (∀ (f₁ f₂ : CompactE6 → ℂ), (∀ g x, f₁ (g * x * g⁻¹) = f₁ x) → (∀ g x, f₂ (g * x * g⁻¹) = f₂ x) →
      (f₁ = f₂ ↔ ∀ θ : Fin 6 → ℝ, f₁ (e6TorusAngle θ) = f₂ (e6TorusAngle θ))) ∧
    ((∀ θ : Fin 6 → ℝ, e6Swap34 ≠ e6TorusAngle θ) ∧ (∀ θ : Fin 6 → ℝ, e6SimpleRefl 0 ≠ e6TorusAngle θ)) :=
  ⟨e6LieAlg_of_exp_mem, compactE6_isPathConnected, e6Exp_surjective, compactE6_maximal_torus_conjugacy,
   compactE6_maximal_torus_conjugacy_dominant, compactE6_conj_invariant_eq_iff_torus,
   ⟨e6Swap34_non_torus_sanity.1, e6SimpleRefl0_non_torus_sanity.1⟩⟩

end
end EverythingIsALie.CompactLie.E6TorusConj
