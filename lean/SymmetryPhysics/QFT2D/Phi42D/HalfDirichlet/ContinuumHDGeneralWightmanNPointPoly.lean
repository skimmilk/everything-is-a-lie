/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointBase

/-!
# Polynomial Expansion & Weighted Minkowski Fourier Transforms for Finite-Order Distributions

Provides the exact finite monomial expansion of the `SO(2)`/`SO⁺(1, 1)`-invariant lightcone
derivative symbol `tubeDerivPoly d (w₀ + Δx)`, defines the shifted and unshifted weighted
`(m + 1)`-point Minkowski Fourier transforms `nPointShiftedWeightedMinkFourier` and
`nPointWeightedMinkFourier`, proves their integrability against any `DirHDTemperedNPointData m`,
and establishes the uniform `w₀ → 0` dominated-convergence boundary-value lemma.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointPoly

/-- Multiply a smooth compactly supported test function `f : TestFnR2` by the monomial
`x ↦ x.1 ^ a * x.2 ^ b`. -/
def TestFnR2.mulMonomial (f : TestFnR2) (a b : ℕ) : TestFnR2 where
  toFun x := x.1 ^ a * x.2 ^ b * f.toFun x
  contDiff := ((contDiff_fst.pow a).mul (contDiff_snd.pow b)).mul f.contDiff
  hasCompactSupport := f.hasCompactSupport.mul_left

@[simp] lemma TestFnR2.mulMonomial_toFun (f : TestFnR2) (a b : ℕ) (x : ℝ × ℝ) :
    (f.mulMonomial a b).toFun x = x.1 ^ a * x.2 ^ b * f.toFun x := rfl

lemma TestFnR2.mulMonomial_add (f g : TestFnR2) (a b : ℕ) :
    (f + g).mulMonomial a b = f.mulMonomial a b + g.mulMonomial a b := by
  ext x; simp [TestFnR2.mulMonomial_toFun, mul_add]

lemma TestFnR2.mulMonomial_smul (c : ℝ) (f : TestFnR2) (a b : ℕ) :
    (c • f).mulMonomial a b = c • (f.mulMonomial a b) := by
  ext x; simp [TestFnR2.mulMonomial_toFun]; ring

/-- Abel summation identity relating vertex-momentum plane waves `vertexMom p i` to
difference-coordinate plane waves `x k.succ - x k.castSucc`. -/
lemma abel_coneExpKernel_prod {m : ℕ} (x : Fin (m + 1) → ℝ × ℝ) (p : Fin m → ℂ) :
    (∏ i : Fin (m + 1), coneExpKernel (I * ((x i).1 : ℂ), ((x i).2 : ℂ)) (vertexMom p i)) =
      ∏ k : Fin m, coneExpKernel
        (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ), (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (p k) := by
  unfold coneExpKernel; rw [← Complex.exp_sum, ← Complex.exp_sum]; congr 1
  have h1 : ∀ (c : Fin (m + 1) → ℂ) (q : Fin m → ℂ),
      (∑ i : Fin (m + 1), c i * vertexMom q i) = ∑ k : Fin m, (c k.succ - c k.castSucc) * q k := fun c q => by
    unfold vertexMom
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) => c i * if h : 0 < i.1 then q ⟨i.1 - 1, by omega⟩ else 0),
      Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) => c i * if h : i.1 < m then q ⟨i.1, h⟩ else 0)]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add, Fin.val_succ,
      Nat.succ_pos, add_tsub_cancel_right, Fin.val_castSucc, Fin.is_lt, Fin.val_last, add_zero]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hre : (∑ i : Fin (m + 1), (-(I * ((x i).1 : ℂ))) * ((vertexMom p i).re : ℂ)) =
      ∑ k : Fin m, (-(I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ))) * ((p k).re : ℂ) := by
    have := h1 (fun i => -(I * ((x i).1 : ℂ))) (fun k => ((p k).re : ℂ))
    have hvm (i : Fin (m + 1)) : ((vertexMom p i).re : ℂ) = vertexMom (fun k => ((p k).re : ℂ)) i := by
      unfold vertexMom
      by_cases h1' : 0 < i.1 <;> by_cases h2' : i.1 < m <;> simp [h1', h2', Complex.sub_re]
    simp_rw [hvm]; rw [this]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  have him : (∑ i : Fin (m + 1), (I * ((x i).2 : ℂ)) * ((vertexMom p i).im : ℂ)) =
      ∑ k : Fin m, (I * (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) * ((p k).im : ℂ) := by
    have := h1 (fun i => I * ((x i).2 : ℂ)) (fun k => ((p k).im : ℂ))
    have hvm (i : Fin (m + 1)) : ((vertexMom p i).im : ℂ) = vertexMom (fun k => ((p k).im : ℂ)) i := by
      unfold vertexMom
      by_cases h1' : 0 < i.1 <;> by_cases h2' : i.1 < m <;> simp [h1', h2', Complex.sub_im]
    simp_rw [hvm]; rw [this]
    exact Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hre, him]

/-! ### 1. Exact Monomial Expansion of `tubeDerivPoly d (w₀ + Δx)` -/

/-- Coefficients of the 11-term monomial expansion of `(w.1 + I (y.1 - x.1))² + (w.2 + (y.2 - x.2))²`. -/
def minkQuadCoeff (w : ℂ × ℂ) (r : Fin 11) : ℂ :=
  match r.1 with
  | 0 => w.1 ^ 2 + w.2 ^ 2
  | 1 => 2 * I * w.1
  | 2 => -2 * I * w.1
  | 3 => 2 * w.2
  | 4 => -2 * w.2
  | 5 => -1
  | 6 => 2
  | 7 => -1
  | 8 => 1
  | 9 => -2
  | _ => 1

def minkQuadA0 (r : Fin 11) : ℕ :=
  match r.1 with | 2 => 1 | 6 => 1 | 7 => 2 | _ => 0

def minkQuadB0 (r : Fin 11) : ℕ :=
  match r.1 with | 4 => 1 | 9 => 1 | 10 => 2 | _ => 0

def minkQuadA1 (r : Fin 11) : ℕ :=
  match r.1 with | 1 => 1 | 5 => 2 | 6 => 1 | _ => 0

def minkQuadB1 (r : Fin 11) : ℕ :=
  match r.1 with | 3 => 1 | 8 => 2 | 9 => 1 | _ => 0

lemma continuous_minkQuadCoeff (r : Fin 11) : Continuous (fun w : ℂ × ℂ => minkQuadCoeff w r) := by
  fin_cases r <;> dsimp [minkQuadCoeff] <;> fun_prop

lemma minkQuad_expand (w : ℂ × ℂ) (x y : ℝ × ℝ) :
    (w.1 + I * ((y.1 - x.1 : ℝ) : ℂ)) ^ 2 + (w.2 + ((y.2 - x.2 : ℝ) : ℂ)) ^ 2 =
      ∑ r : Fin 11, minkQuadCoeff w r *
        ((((x.1 ^ minkQuadA0 r * x.2 ^ minkQuadB0 r : ℝ) : ℂ)) *
          (((y.1 ^ minkQuadA1 r * y.2 ^ minkQuadB1 r : ℝ) : ℂ))) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [minkQuadCoeff, minkQuadA0, minkQuadB0, minkQuadA1, minkQuadB1,
    Fin.val_zero, Fin.val_succ, pow_zero, pow_one, one_mul, mul_one,
    Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_sub]
  linear_combination ((y.1 : ℂ) - (x.1 : ℂ)) ^ 2 * Complex.I_sq

/-- Index type for the finite monomial expansion of `tubeDerivPoly d (w₀ + Δx)`. -/
abbrev TubePolyIdx (m d : ℕ) := (Fin m × Fin d) → Fin 11

def tubePolyCoeff {m d : ℕ} (w₀ : Fin m → ℂ × ℂ) (α : TubePolyIdx m d) : ℂ :=
  ∏ q : Fin m × Fin d, minkQuadCoeff (w₀ q.1) (α q)

def tubeExpA {m d : ℕ} (α : TubePolyIdx m d) (i : Fin (m + 1)) : ℕ :=
  ∑ q : Fin m × Fin d,
    ((if q.1.castSucc = i then minkQuadA0 (α q) else 0) +
      (if q.1.succ = i then minkQuadA1 (α q) else 0))

def tubeExpB {m d : ℕ} (α : TubePolyIdx m d) (i : Fin (m + 1)) : ℕ :=
  ∑ q : Fin m × Fin d,
    ((if q.1.castSucc = i then minkQuadB0 (α q) else 0) +
      (if q.1.succ = i then minkQuadB1 (α q) else 0))

lemma continuous_tubePolyCoeff {m d : ℕ} (α : TubePolyIdx m d) :
    Continuous (fun w₀ : Fin m → ℂ × ℂ => tubePolyCoeff w₀ α) :=
  continuous_finsetProd Finset.univ fun q _ =>
    (continuous_minkQuadCoeff (α q)).comp (continuous_apply q.1)

lemma tubeDerivPoly_shift_expand {m : ℕ} (d : ℕ) (w₀ : Fin m → ℂ × ℂ)
    (x : Fin (m + 1) → ℝ × ℝ) :
    tubeDerivPoly d (fun k => (w₀ k) +
        (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
          (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) =
      ∑ α : TubePolyIdx m d, tubePolyCoeff w₀ α *
        ∏ i : Fin (m + 1), (((x i).1 ^ tubeExpA α i * (x i).2 ^ tubeExpB α i : ℝ) : ℂ) := by
  unfold tubeDerivPoly
  have h1 : (∏ k : Fin m, (((w₀ k).1 + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)) ^ 2 +
        ((w₀ k).2 + (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) ^ 2) ^ d) =
      ∏ q : Fin m × Fin d,
        ∑ r : Fin 11, minkQuadCoeff (w₀ q.1) r *
          ((((x q.1.castSucc).1 ^ minkQuadA0 r * (x q.1.castSucc).2 ^ minkQuadB0 r : ℝ) : ℂ) *
            (((x q.1.succ).1 ^ minkQuadA1 r * (x q.1.succ).2 ^ minkQuadB1 r : ℝ) : ℂ)) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← minkQuad_expand (w₀ k) (x k.castSucc) (x k.succ)]
  change (∏ k : Fin m, (((w₀ k).1 + I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ)) ^ 2 +
        ((w₀ k).2 + (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) ^ 2) ^ d) = _
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  have hfactor (q : Fin m × Fin d) :
      ((((x q.1.castSucc).1 ^ minkQuadA0 (α q) * (x q.1.castSucc).2 ^ minkQuadB0 (α q) : ℝ) : ℂ) *
        (((x q.1.succ).1 ^ minkQuadA1 (α q) * (x q.1.succ).2 ^ minkQuadB1 (α q) : ℝ) : ℂ)) =
      ∏ i : Fin (m + 1),
        (((x i).1 ^ ((if q.1.castSucc = i then minkQuadA0 (α q) else 0) +
            (if q.1.succ = i then minkQuadA1 (α q) else 0)) *
          (x i).2 ^ ((if q.1.castSucc = i then minkQuadB0 (α q) else 0) +
            (if q.1.succ = i then minkQuadB1 (α q) else 0)) : ℝ) : ℂ) := by
    have hA : (∏ i : Fin (m + 1), (x i).1 ^ (if q.1.castSucc = i then minkQuadA0 (α q) else 0)) =
        (x q.1.castSucc).1 ^ minkQuadA0 (α q) := by
      rw [Finset.prod_eq_single q.1.castSucc (fun i _ hi => by simp [hi.symm]) (by simp)]; simp
    have hA' : (∏ i : Fin (m + 1), (x i).1 ^ (if q.1.succ = i then minkQuadA1 (α q) else 0)) =
        (x q.1.succ).1 ^ minkQuadA1 (α q) := by
      rw [Finset.prod_eq_single q.1.succ (fun i _ hi => by simp [hi.symm]) (by simp)]; simp
    have hB : (∏ i : Fin (m + 1), (x i).2 ^ (if q.1.castSucc = i then minkQuadB0 (α q) else 0)) =
        (x q.1.castSucc).2 ^ minkQuadB0 (α q) := by
      rw [Finset.prod_eq_single q.1.castSucc (fun i _ hi => by simp [hi.symm]) (by simp)]; simp
    have hB' : (∏ i : Fin (m + 1), (x i).2 ^ (if q.1.succ = i then minkQuadB1 (α q) else 0)) =
        (x q.1.succ).2 ^ minkQuadB1 (α q) := by
      rw [Finset.prod_eq_single q.1.succ (fun i _ hi => by simp [hi.symm]) (by simp)]; simp
    rw [← Complex.ofReal_prod, ← Complex.ofReal_mul]; congr 1
    simp_rw [pow_add, Finset.prod_mul_distrib, hA, hA', hB, hB']; ring
  simp_rw [hfactor]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_prod]; congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  rfl

/-! ### 2. Shifted & Unshifted Weighted `(m + 1)`-Point Minkowski Fourier Transforms -/

/-- Shifted weighted `(m + 1)`-point Minkowski Fourier transform for derivative order `d`:
integrates `tubeDerivPoly d (w₀ + Δx)` against `∏ i, f_i(x_i)` and the difference plane waves. -/
def nPointShiftedWeightedMinkFourier {m : ℕ} (d : ℕ) (w₀ : Fin m → ℂ × ℂ)
    (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) : ℂ :=
  ∫ x : Fin (m + 1) → ℝ × ℝ,
    tubeDerivPoly d (fun k => (w₀ k) +
      (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
        (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) *
    (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
    (∏ k : Fin m, coneExpKernel
      (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
        (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (p k))

/-- Unshifted (`w₀ = 0`) weighted `(m + 1)`-point Minkowski Fourier transform for derivative order `d`. -/
def nPointWeightedMinkFourier {m : ℕ} (d : ℕ)
    (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) : ℂ :=
  nPointShiftedWeightedMinkFourier d (fun _ => (0, 0)) f p

lemma nPointShiftedWeightedMinkFourier_eq_sum {m : ℕ} (d : ℕ) (w₀ : Fin m → ℂ × ℂ)
    (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) :
    nPointShiftedWeightedMinkFourier d w₀ f p =
      ∑ α : TubePolyIdx m d,
        tubePolyCoeff w₀ α *
          nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p := by
  unfold nPointShiftedWeightedMinkFourier
  have hterm_eq (x : Fin (m + 1) → ℝ × ℝ) :
      tubeDerivPoly d (fun k => (w₀ k) +
        (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
          (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) *
      (∏ i : Fin (m + 1), ((f i).toFun (x i) : ℂ)) *
      (∏ k : Fin m, coneExpKernel
        (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
          (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (p k)) =
      ∑ α : TubePolyIdx m d, tubePolyCoeff w₀ α *
        ∏ i : Fin (m + 1),
          ((((f i).mulMonomial (tubeExpA α i) (tubeExpB α i)).toFun (x i) : ℂ) *
            coneExpKernel (I * ((x i).1 : ℂ), ((x i).2 : ℂ)) (vertexMom p i)) := by
    rw [tubeDerivPoly_shift_expand, ← abel_coneExpKernel_prod, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mul_assoc, mul_assoc]; congr 1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [TestFnR2.mulMonomial_toFun, Complex.ofReal_mul]; ring
  have hterm_int (α : TubePolyIdx m d) :
      Integrable (fun x : Fin (m + 1) → ℝ × ℝ => tubePolyCoeff w₀ α *
        ∏ i : Fin (m + 1),
          ((((f i).mulMonomial (tubeExpA α i) (tubeExpB α i)).toFun (x i) : ℂ) *
            coneExpKernel (I * ((x i).1 : ℂ), ((x i).2 : ℂ)) (vertexMom p i))) volume := by
    let g (i : Fin (m + 1)) (y : ℝ × ℝ) : ℂ :=
      (((f i).mulMonomial (tubeExpA α i) (tubeExpB α i)).toFun y : ℂ) *
        coneExpKernel (I * (y.1 : ℂ), (y.2 : ℂ)) (vertexMom p i)
    have hg : ∀ i, Integrable (g i) (volume : Measure (ℝ × ℝ)) := fun i =>
      integrable_minkFourier_integrand ((f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) (vertexMom p i)
    exact (Integrable.fintype_prod (f := g) hg).const_mul (tubePolyCoeff w₀ α)
  simp_rw [hterm_eq]
  rw [integral_finsetSum Finset.univ fun α _ => hterm_int α]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]; congr 1
  unfold nPointMinkFourier minkFourier
  exact integral_fintype_prod_eq_prod fun i y =>
    ((((f i).mulMonomial (tubeExpA α i) (tubeExpB α i)).toFun y : ℂ) *
      coneExpKernel (I * (y.1 : ℂ), (y.2 : ℂ)) (vertexMom p i))

lemma nPointShiftedWeightedMinkFourier_zero_order {m : ℕ} (w₀ : Fin m → ℂ × ℂ)
    (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) :
    nPointShiftedWeightedMinkFourier 0 w₀ f p = nPointMinkFourier f p := by
  unfold nPointShiftedWeightedMinkFourier nPointMinkFourier minkFourier
  simp_rw [tubeDerivPoly_zero, one_mul, ← abel_coneExpKernel_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun i y =>
    ((f i).toFun y : ℂ) * coneExpKernel (I * (y.1 : ℂ), (y.2 : ℂ)) (vertexMom p i)

lemma nPointWeightedMinkFourier_zero_order {m : ℕ} (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) :
    nPointWeightedMinkFourier 0 f p = nPointMinkFourier f p :=
  nPointShiftedWeightedMinkFourier_zero_order _ f p

lemma continuous_nPointShiftedWeightedMinkFourier {m : ℕ} (d : ℕ) (w₀ : Fin m → ℂ × ℂ)
    (f : Fin (m + 1) → TestFnR2) :
    Continuous (nPointShiftedWeightedMinkFourier d w₀ f) := by
  have heq : nPointShiftedWeightedMinkFourier d w₀ f = fun p =>
      ∑ α : TubePolyIdx m d, tubePolyCoeff w₀ α *
        nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p :=
    funext fun p => nPointShiftedWeightedMinkFourier_eq_sum d w₀ f p
  rw [heq]
  exact continuous_finsetSum Finset.univ fun α _ =>
    continuous_const.mul (continuous_nPointMinkFourier _)

theorem DirHDTemperedNPointData.integrable_nPointShiftedWeightedMinkFourier {m : ℕ}
    (D : DirHDTemperedNPointData m) (d : ℕ) (w₀ : Fin m → ℂ × ℂ) (f : Fin (m + 1) → TestFnR2) :
    Integrable (fun p : Fin m → ℂ => D.ρ p * nPointShiftedWeightedMinkFourier d w₀ f p) D.ν := by
  have heq : (fun p : Fin m → ℂ => D.ρ p * nPointShiftedWeightedMinkFourier d w₀ f p) =
      fun p => ∑ α : TubePolyIdx m d, tubePolyCoeff w₀ α *
        (D.ρ p * nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p) := by
    funext p; rw [nPointShiftedWeightedMinkFourier_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun α _ =>
    (D.integrable_nPointMinkFourier _).const_mul _

/-- **Uniform `w₀ → 0` Dominated-Convergence Lemma** for finite-order tempered cone distributions:
for any sequence `w₀ n ∈ ForwardTube2D m` tending to `0`, the damped shifted integral converges to
`∫ p, D.ρ p * nPointWeightedMinkFourier D.derivOrder f p ∂D.ν`. -/
theorem DirHDTemperedNPointData.tendsto_reg_wightman {m : ℕ} (D : DirHDTemperedNPointData m)
    {w₀ : ℕ → Fin m → ℂ × ℂ} (hw₀_mem : ∀ n, w₀ n ∈ ForwardTube2D m)
    (hw₀_zero : Tendsto w₀ atTop (𝓝 (fun _ => (0, 0))))
    (f : Fin (m + 1) → TestFnR2) :
    Tendsto (fun n : ℕ => ∫ p : Fin m → ℂ,
        D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ n k) (p k)) *
          nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p ∂D.ν)
      atTop (𝓝 (∫ p : Fin m → ℂ, D.ρ p * nPointWeightedMinkFourier D.derivOrder f p ∂D.ν)) := by
  have hM : ∀ α : TubePolyIdx m D.derivOrder, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖tubePolyCoeff (w₀ n) α‖ ≤ M := fun α => by
    have ht : Tendsto (fun n => ‖tubePolyCoeff (w₀ n) α‖) atTop (𝓝 ‖tubePolyCoeff (fun _ => (0, 0)) α‖) :=
      ((continuous_tubePolyCoeff α).norm.tendsto _).comp hw₀_zero
    obtain ⟨M, hM⟩ := ht.bddAbove_range
    exact ⟨max M 0, le_max_right _ _, fun n => (hM ⟨n, rfl⟩).trans (le_max_left _ _)⟩
  choose M hM_nn hM_le using hM
  let B : (Fin m → ℂ) → ℝ := fun p =>
    ∑ α : TubePolyIdx m D.derivOrder, M α *
      ‖D.ρ p * nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p‖
  have hB_int : Integrable B D.ν :=
    integrable_finsetSum Finset.univ fun α _ =>
      (D.integrable_nPointMinkFourier _).norm.const_mul (M α)
  refine tendsto_integral_of_dominated_convergence (bound := B)
    (fun n => (D.ρ_meas.mul (continuous_finsetProd Finset.univ
      (f := fun k (p : Fin m → ℂ) => coneExpKernel (w₀ n k) (p k)) fun k _ => by
        unfold coneExpKernel; fun_prop).aestronglyMeasurable).mul
      (continuous_nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f).aestronglyMeasurable)
    hB_int
    (fun n => D.coneSupp.mono fun p hp => by
      have hker : ‖∏ k : Fin m, coneExpKernel (w₀ n k) (p k)‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ =>
          coneExpKernel_norm_le_one (euclidTube2D_subset_closed (hw₀_mem n k)) (hp k)
      have hsum : ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ ≤ B p := by
        rw [nPointShiftedWeightedMinkFourier_eq_sum, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
        rw [show D.ρ p * (tubePolyCoeff (w₀ n) α *
            nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p) =
            tubePolyCoeff (w₀ n) α * (D.ρ p *
              nPointMinkFourier (fun i => (f i).mulMonomial (tubeExpA α i) (tubeExpB α i)) p) by ring,
          norm_mul]
        exact mul_le_mul_of_nonneg_right (hM_le α n) (norm_nonneg _)
      calc ‖D.ρ p * (∏ k : Fin m, coneExpKernel (w₀ n k) (p k)) *
            nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖
          = ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ *
            ‖∏ k : Fin m, coneExpKernel (w₀ n k) (p k)‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ ‖D.ρ p * nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hker
        _ ≤ B p := hsum)
    (ae_of_all _ fun p => by
      have hprod : Tendsto (fun n : ℕ => ∏ k : Fin m, coneExpKernel (w₀ n k) (p k)) atTop (𝓝 1) := by
        have h1 (k : Fin m) : Tendsto (fun n : ℕ => coneExpKernel (w₀ n k) (p k)) atTop (𝓝 1) := by
          have hk : Tendsto (fun n => w₀ n k) atTop (𝓝 (0, 0)) := (continuous_apply k).tendsto _ |>.comp hw₀_zero
          have hker_c : Continuous (fun w : ℂ × ℂ => coneExpKernel w (p k)) := by unfold coneExpKernel; fun_prop
          have h0 : coneExpKernel ((0 : ℂ), (0 : ℂ)) (p k) = 1 := by unfold coneExpKernel; simp
          simpa [Function.comp_def, h0] using (hker_c.tendsto (0, 0)).comp hk
        simpa using tendsto_finsetProd Finset.univ fun k _ => h1 k
      have hW : Tendsto (fun n : ℕ => nPointShiftedWeightedMinkFourier D.derivOrder (w₀ n) f p)
          atTop (𝓝 (nPointWeightedMinkFourier D.derivOrder f p)) := by
        unfold nPointWeightedMinkFourier
        simp_rw [nPointShiftedWeightedMinkFourier_eq_sum]
        refine tendsto_finsetSum Finset.univ fun α _ => ?_
        have hc : Tendsto (fun n => tubePolyCoeff (w₀ n) α) atTop (𝓝 (tubePolyCoeff (fun _ => (0, 0)) α)) :=
          ((continuous_tubePolyCoeff α).tendsto _).comp hw₀_zero
        exact hc.mul_const _
      simpa using (tendsto_const_nhds.mul hprod).mul hW)

end NPointPoly

end

end SymmetryPhysics.QFT2D.Phi42D
