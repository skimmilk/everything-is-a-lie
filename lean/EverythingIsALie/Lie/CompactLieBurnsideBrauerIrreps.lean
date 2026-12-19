/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactLieBurnsideBrauerBase
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Kronecker Tensor Powers, Hermitian Complete Reducibility, and Burnside–Brauer Irrep Existence

Builds on `CompactLieBurnsideBrauerBase` to prove the general Burnside–Brauer existence theorem
for compact connected matrix Lie groups:
1. **General `k`-fold Kronecker tensor power** `TensorPowSpace ι k` (`tensorPowMat`,
   `tensorPowLieMat`, exact trace identity `trace_tensorPowMat : Tr(A^{⊗ k}) = (Tr A)^k`,
   Lie bracket homomorphism `tensorPowLieMat_bracket`, exponential compatibility
   `tensorPowAct_eq_exp`, and ODE submodule invariance `tensorPowAct_preserves_submodule`).
2. **Non-dependent Hermitian subspace trace** `subTrace` and **Hermitian complete reducibility**
   (`exists_irred_decomp_of_adjoint_closed`) decomposing any finite-dimensional adjoint-closed
   Hermitian `L`-module into irreducible `L`-submodules whose traces sum to the full trace.
3. **Burnside–Brauer Irreducible Existence Theorem** (`burnside_brauer_exists_irrep`):
   every dominant weight `lam : Fin r → ℕ` appears as an explicit `L`-irreducible, `G`-invariant
   unitary subrepresentation `W ⊆ TensorPowSpace ι k` with exact torus character `weylChar lam`.
-/

namespace EverythingIsALie.Lie.CompactLieGeneralHaar

open scoped Matrix BigOperators
open LieAlgebra LieModule Module EverythingIsALie.Lie
noncomputable section

/-! ### 1. General `k`-Fold Kronecker Tensor Power `V^{⊗ k}` and ODE `exp`-Invariance -/

/-- Index type and Euclidean carrier space for the `k`-fold Kronecker tensor power `(ℂ^ι)^{⊗ k}`. -/
abbrev TensorPowIdx (ι : Type*) (k : ℕ) : Type _ := Fin k → ι
abbrev TensorPowSpace (ι : Type*) (k : ℕ) : Type _ := EuclideanSpace ℂ (TensorPowIdx ι k)

/-- `k`-fold Kronecker matrix power `A^{⊗ k}`. -/
def tensorPowMat {ι : Type*} (k : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (TensorPowIdx ι k) (TensorPowIdx ι k) ℂ :=
  Matrix.of fun α β => ∏ i : Fin k, A (α i) (β i)

/-- `k`-fold Lie algebra derivation action `d(A^{⊗ k})` on `(ℂ^ι)^{⊗ k}`. -/
def tensorPowLieMat {ι : Type*} [DecidableEq ι] (k : ℕ) (X : Matrix ι ι ℂ) :
    Matrix (TensorPowIdx ι k) (TensorPowIdx ι k) ℂ :=
  Matrix.of fun α β => ∑ i : Fin k, X (α i) (β i) * ∏ j ∈ Finset.univ.erase i, (if α j = β j then (1 : ℂ) else 0)

theorem tensorPowMat_one {ι : Type*} [DecidableEq ι] (k : ℕ) :
    tensorPowMat k (1 : Matrix ι ι ℂ) = 1 := by
  ext α β; simp only [tensorPowMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · rw [if_neg h]; obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by by_contra! hall; exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem tensorPowMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (A B : Matrix ι ι ℂ) :
    tensorPowMat k (A * B) = tensorPowMat k A * tensorPowMat k B := by
  ext α β; simp only [tensorPowMat, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun i c => A (α i) c * B c (β i))]
  exact Finset.sum_congr rfl fun γ _ => Finset.prod_mul_distrib

theorem tensorPowMat_conjTranspose {ι : Type*} (k : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowMat k A)ᴴ = tensorPowMat k Aᴴ := by
  ext α β; simp [tensorPowMat, Matrix.conjTranspose_apply, star_prod]

theorem tensorPowMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (U : Matrix.unitaryGroup ι ℂ) :
    tensorPowMat k U.1 ∈ Matrix.unitaryGroup (TensorPowIdx ι k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorPowMat_conjTranspose,
    ← tensorPowMat_mul]
  have hu : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rw [hu, tensorPowMat_one]

/-- Exact trace identity: `Tr(A^{⊗ k}) = (Tr A)^k`. -/
theorem trace_tensorPowMat {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (A : Matrix ι ι ℂ) :
    (tensorPowMat k A).trace = A.trace ^ k := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPowMat, Matrix.of_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (c : ι) => A c c), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma tensorPowLieMat_add {ι : Type*} [DecidableEq ι] (k : ℕ) (X Y : Matrix ι ι ℂ) :
    tensorPowLieMat k (X + Y) = tensorPowLieMat k X + tensorPowLieMat k Y := by
  ext α β; simp [tensorPowLieMat, add_mul, Finset.sum_add_distrib]

lemma tensorPowLieMat_smul {ι : Type*} [DecidableEq ι] (k : ℕ) (c : ℂ) (X : Matrix ι ι ℂ) :
    tensorPowLieMat k (c • X) = c • tensorPowLieMat k X := by
  ext α β; simp [tensorPowLieMat, Finset.mul_sum, mul_assoc]

lemma tensorPowLieMat_conjTranspose {ι : Type*} [DecidableEq ι] (k : ℕ) (X : Matrix ι ι ℂ) :
    (tensorPowLieMat k X)ᴴ = tensorPowLieMat k Xᴴ := by
  ext α β; simp only [tensorPowLieMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_prod]
  refine Finset.sum_congr rfl fun i _ => congrArg (star (X (β i) (α i)) * ·)
    (Finset.prod_congr rfl fun j _ => by
      by_cases h : β j = α j
      · simp [h]
      · simp [h, Ne.symm h])

theorem tensorPowLieMat_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (X Y : Matrix ι ι ℂ) :
    tensorPowLieMat k (X * Y - Y * X) =
      tensorPowLieMat k X * tensorPowLieMat k Y - tensorPowLieMat k Y * tensorPowLieMat k X := by
  let term (A : Matrix ι ι ℂ) (r : Fin k) : Matrix (TensorPowIdx ι k) (TensorPowIdx ι k) ℂ :=
    Matrix.of fun α β => A (α r) (β r) * ∏ j ∈ Finset.univ.erase r, (if α j = β j then (1 : ℂ) else 0)
  have hmul (A B : Matrix ι ι ℂ) (r q : Fin k) :
      term A r * term B q = if r = q then term (A * B) r else
        Matrix.of fun α β => A (α r) (β r) * B (α q) (β q) *
          ∏ j ∈ (Finset.univ.erase r).erase q, (if α j = β j then (1 : ℂ) else 0) := by
    by_cases hrq : r = q
    · subst hrq; rw [if_pos rfl]; ext α β; simp only [Matrix.mul_apply, term, Matrix.of_apply]
      have hzero : ∀ γ : TensorPowIdx ι k, (∃ s ≠ r, γ s ≠ β s) →
          (A (α r) (γ r) * ∏ j ∈ Finset.univ.erase r, if α j = γ j then (1 : ℂ) else 0) *
          (B (γ r) (β r) * ∏ j ∈ Finset.univ.erase r, if γ j = β j then 1 else 0) = 0 := fun γ ⟨s, hsr, hsne⟩ => by
        have hp0 : (∏ j ∈ Finset.univ.erase r, if γ j = β j then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg hsne)
        rw [hp0]; ring
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun c : ι => Function.update β r c))
        fun γ _ hnot => hzero γ (by
          by_contra! hall; apply hnot; refine Finset.mem_image.mpr ⟨γ r, Finset.mem_univ _, funext fun s => ?_⟩
          by_cases hsr : s = r; · subst hsr; simp
          · rw [Function.update_of_ne hsr, hall s hsr]),
        Finset.sum_image (fun c₁ _ c₂ _ heq => by simpa using congrFun heq r), Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Function.update_self]
      have hp1 : (∏ j ∈ Finset.univ.erase r, if α j = Function.update β r c j then (1 : ℂ) else 0) =
          ∏ j ∈ Finset.univ.erase r, if α j = β j then (1 : ℂ) else 0 :=
        Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hp2 : (∏ j ∈ Finset.univ.erase r, if Function.update β r c j = β j then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun j hj => if_pos (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
      rw [hp1, hp2]; ring
    · rw [if_neg hrq]; ext α β; simp only [Matrix.mul_apply, term, Matrix.of_apply]
      let γ₀ : TensorPowIdx ι k := Function.update α r (β r)
      rw [Finset.sum_eq_single γ₀]
      · dsimp only [γ₀]
        have hr1 : Finset.univ.erase r = insert q ((Finset.univ.erase r).erase q) :=
          (Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hrq, Finset.mem_univ q⟩)).symm
        have hq1 : Finset.univ.erase q = insert r ((Finset.univ.erase q).erase r) :=
          (Finset.insert_erase (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩)).symm
        conv_lhs => rw [hr1, hq1, Finset.prod_insert (Finset.notMem_erase _ _), Finset.prod_insert (Finset.notMem_erase _ _)]
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hrq), ↓reduceIte, one_mul]
        have hpA : (∏ j ∈ (Finset.univ.erase r).erase q, if α j = Function.update α r (β r) j then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun j hj => if_pos (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 _ _).symm
        have hpB : (∏ j ∈ (Finset.univ.erase q).erase r, if Function.update α r (β r) j = β j then (1 : ℂ) else 0) =
            ∏ j ∈ (Finset.univ.erase r).erase q, if α j = β j then (1 : ℂ) else 0 := by
          rw [Finset.erase_right_comm]
          exact Finset.prod_congr rfl fun j hj => by simp only [Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
        rw [hpA, hpB]; ring
      · intro γ _ hne; obtain ⟨s, hs⟩ : ∃ s, γ s ≠ γ₀ s := by by_contra! hall; exact hne (funext hall)
        by_cases hsr : s = r
        · subst hsr; dsimp only [γ₀] at hs; rw [Function.update_self] at hs
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ s⟩) (if_neg hs)]; ring
        · dsimp only [γ₀] at hs; rw [Function.update_of_ne hsr] at hs
          rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg (Ne.symm hs))]; ring
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum (A : Matrix ι ι ℂ) : tensorPowLieMat k A = ∑ r : Fin k, term A r := by ext α β; rw [Matrix.sum_apply]; rfl
  rw [hsum (X * Y - Y * X), hsum X, hsum Y, Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · rw [hmul X Y r r, hmul Y X r r, if_pos rfl, if_pos rfl]; ext α β; simp [term, sub_mul]
  · intro q _ hqr; rw [hmul X Y r q, hmul Y X q r, if_neg (Ne.symm hqr), if_neg hqr]
    ext α β; simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply]; rw [Finset.erase_right_comm]; ring
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma hasDerivAt_tensorPowMat {ι : Type*} [DecidableEq ι] (k : ℕ)
    {γ : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} (h0 : γ 0 = 1)
    (hd : ∀ a b, HasDerivAt (fun t : ℝ => γ t a b) (X a b) 0) (α β : TensorPowIdx ι k) :
    HasDerivAt (fun t : ℝ => tensorPowMat k (γ t) α β) (tensorPowLieMat k X α β) 0 := by
  refine (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k))) fun i _ => hd (α i) (β i)).congr_deriv ?_
  simp only [tensorPowLieMat, Matrix.of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_; rw [mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [h0, Matrix.one_apply]

/-- **Exponential Compatibility for `k`-fold Tensor Powers:**
for any 1-parameter matrix subgroup `γ` with `γ'(0) = X`, `tensorPowMat k (γ t) = exp (t • d(X^{⊗ k}))`. -/
theorem tensorPowAct_eq_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    {γ : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hd : ∀ a b, HasDerivAt (fun t : ℝ => γ t a b) (X a b) 0) (t : ℝ) :
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowMat k (γ t))) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k X))) := by
  let P : ℝ → (TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k) :=
    fun u => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowMat k (γ u)))
  let A : TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k X))
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => WithLp.ofLp_injective _ <| by
    change (tensorPowMat k (γ 0) *ᵥ w.ofLp) = w.ofLp
    rw [h0, tensorPowMat_one, Matrix.one_mulVec]
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => WithLp.ofLp_injective _ <| by
    change tensorPowMat k (γ (s + u)) *ᵥ w.ofLp = tensorPowMat k (γ s) *ᵥ (tensorPowMat k (γ u) *ᵥ w.ofLp)
    rw [hadd s u, tensorPowMat_mul, Matrix.mulVec_mulVec]
  let toCLM : (TensorPowIdx ι k → TensorPowIdx ι k → ℂ) →ₗ[ℂ] (TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  have hPderiv0 : HasDerivAt P A 0 := (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 <|
    hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hasDerivAt_tensorPowMat k h0 hd α β
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * A)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-A) 0 := ((show HasDerivAt P A (-(0 : ℝ)) by rw [neg_zero]; exact hPderiv0).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ A)
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-A)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hneg0.const_mul (P (-s))
    have hshift : HasDerivAt (fun u : ℝ => P (-s) * P (-(u - s))) (P (-s) * (-A)) s := (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    rw [show (fun u : ℝ => P (-s) * P (-(u - s))) = fun u => P (-u) from funext fun u => by rw [← hPadd, show -s + -(u - s) = -u by ring]] at hshift
    exact hshift.congr_deriv (ContinuousLinearMap.ext fun _ => by simp)
  let F : ℝ → (TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k) := fun u => P (-u) * NormedSpace.exp (u • A)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' A s)).congr_deriv (ContinuousLinearMap.ext fun _ => by simp)
  have h1 : P t * F t = P t * 1 := by rw [is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0]; dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
  simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1; exact h1.symm

/-- **ODE Submodule Invariance:** any subspace `W ⊆ (ℂ^ι)^{⊗ k}` preserved by `tensorPowLieMat k X`
is preserved by `tensorPowMat k (γ t)` for every `t : ℝ`. -/
theorem tensorPowAct_preserves_submodule {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    {γ : ℝ → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hd : ∀ a b, HasDerivAt (fun t : ℝ => γ t a b) (X a b) 0) (W : Submodule ℂ (TensorPowSpace ι k))
    (hW : ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowLieMat k X) v ∈ W) (t : ℝ) {v : TensorPowSpace ι k} (hv : v ∈ W) :
    Matrix.toEuclideanLin (tensorPowMat k (γ t)) v ∈ W := by
  let A : TensorPowSpace ι k →L[ℂ] TensorPowSpace ι k := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k X))
  have hPeq := tensorPowAct_eq_exp k h0 hadd hd t
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v ∈ W := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ']; change (t • A) (((t • A) ^ n) v) ∈ W; rw [smul_apply]; exact (show (t : ℝ) • A _ = (t : ℂ) • A _ from rfl) ▸ W.smul_mem (t : ℂ) (hW _ ih)
  exact W.closed_of_finiteDimensional.mem_of_tendsto
    (hPeq ▸ ((ContinuousLinearMap.apply ℂ (TensorPowSpace ι k) v).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))) <|
    Filter.Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      rw [show (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • A) ^ n) v by simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl]
      exact Submodule.sum_mem W fun n _ => W.smul_mem _ (hpow n)

/-! ### 2. Hermitian Complete Reducibility and Burnside–Brauer Irrep Existence -/

private lemma inner_orthProj_eq {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ M) (u : W) (v : M) :
    inner ℂ (u : M) (W.orthogonalProjectionOnto v : M) = inner ℂ (u : M) v := by
  have hsub : v - (W.orthogonalProjectionOnto v : M) ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
  have h0 : inner ℂ (u : M) (v - (W.orthogonalProjectionOnto v : M)) = 0 :=
    (Submodule.mem_orthogonal W _).mp hsub u.1 u.2
  rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm

private lemma orthProj_eq_zero_of_mem_orth {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ M) {v : M} (hv : v ∈ Wᗮ) : W.orthogonalProjectionOnto v = 0 := by
  have h0 : inner ℂ (W.orthogonalProjectionOnto v : M) (W.orthogonalProjectionOnto v : M) = 0 := by
    rw [inner_orthProj_eq W (W.orthogonalProjectionOnto v) v]
    exact (Submodule.mem_orthogonal W _).mp hv _ (W.orthogonalProjectionOnto v).2
  exact Subtype.ext (inner_self_eq_zero.mp h0)

/-- Non-dependent subspace trace `Tr_W(P_W ∘ T ∘ ι_W)` on any finite-dimensional Hermitian subspace `W`. -/
def subTrace {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ M) (T : M →ₗ[ℂ] M) : ℂ :=
  LinearMap.trace ℂ W (W.orthogonalProjectionOnto.toLinearMap.comp (T.comp W.subtype))

lemma subTrace_eq_trace_restrict {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hW : ∀ v ∈ W, T v ∈ W) :
    subTrace W T = LinearMap.trace ℂ W (T.restrict hW) := by
  unfold subTrace; congr 1; apply LinearMap.ext; intro v
  change W.orthogonalProjectionOnto (T v.1) = ⟨T v.1, hW v.1 v.2⟩
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T v.1, hW v.1 v.2⟩

lemma subTrace_eq_sum_onb {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (W : Submodule ℂ M) (T : M →ₗ[ℂ] M) :
    subTrace W T = ∑ i : Fin (Module.finrank ℂ W),
      inner ℂ ((stdOrthonormalBasis ℂ W i : W) : M) (T ((stdOrthonormalBasis ℂ W i : W) : M)) := by
  let b := stdOrthonormalBasis ℂ W
  rw [subTrace, LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  exact inner_orthProj_eq W (b i) (T (b i).1)

lemma subTrace_top {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (T : M →ₗ[ℂ] M) : subTrace (⊤ : Submodule ℂ M) T = LinearMap.trace ℂ M T := by
  have htop : ∀ v ∈ (⊤ : Submodule ℂ M), T v ∈ (⊤ : Submodule ℂ M) := fun _ _ => trivial
  rw [subTrace_eq_trace_restrict (⊤ : Submodule ℂ M) T htop]
  let e : (⊤ : Submodule ℂ M) ≃ₗ[ℂ] M := Submodule.topEquiv
  have hconj : e.conj (T.restrict htop) = T := LinearMap.ext fun _ => rfl
  exact (LinearMap.trace_conj' (T.restrict htop) e).symm.trans (congrArg _ hconj)

lemma subTrace_orth_add {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    {V U : Submodule ℂ M} (hUV : U ≤ V) (T : M →ₗ[ℂ] M) :
    subTrace V T = subTrace U T + subTrace (V ⊓ Uᗮ) T := by
  let U' : Submodule ℂ M := V ⊓ Uᗮ
  let e1 : (U × U') →ₗ[ℂ] V :=
    { toFun := fun p => ⟨p.1.1 + p.2.1, V.add_mem (hUV p.1.2) p.2.2.1⟩
      map_add' := fun _ _ => Subtype.ext (by simp; abel)
      map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }
  have he1_inj : Function.Injective e1 := fun p q h => by
    have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val h
    have hsub : p.1.1 - q.1.1 = q.2.1 - p.2.1 := by
      exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hval]; abel)
    have hmem : p.1.1 - q.1.1 ∈ U ⊓ Uᗮ := ⟨U.sub_mem p.1.2 q.1.2, hsub ▸ Uᗮ.sub_mem q.2.2.2 p.2.2.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hmem
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hmem)) (Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hmem)).symm)
  have he1_surj : Function.Surjective e1 := fun v => by
    let u : U := U.orthogonalProjectionOnto v.1
    refine ⟨(u, ⟨v.1 - u.1, V.sub_mem v.2 (hUV u.2), Submodule.sub_starProjection_mem_orthogonal v.1⟩), Subtype.ext ?_⟩
    change u.1 + (v.1 - u.1) = v.1; abel
  let e : (U × U') ≃ₗ[ℂ] V := LinearEquiv.ofBijective e1 ⟨he1_inj, he1_surj⟩
  have he_val (p : U × U') : (e p).1 = p.1.1 + p.2.1 := rfl
  let b1 := stdOrthonormalBasis ℂ U; let b2 := stdOrthonormalBasis ℂ U'
  let b : Basis (Fin (Module.finrank ℂ U) ⊕ Fin (Module.finrank ℂ U')) ℂ V :=
    (b1.toBasis.prod b2.toBasis).map e
  rw [subTrace, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fintype.sum_sum_type,
    subTrace_eq_sum_onb U T, subTrace_eq_sum_onb U' T]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hbi : (b (Sum.inl i)).1 = (b1 i).1 := by
      simp only [b, Basis.map_apply, Basis.prod_apply, LinearMap.coe_inl, OrthonormalBasis.coe_toBasis, he_val]; simp
    have hrepr (w : V) : b.repr w (Sum.inl i) = inner ℂ (b1 i).1 w.1 := by
      rw [Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inl]
      have hfst : (e.symm w).1 = U.orthogonalProjectionOnto w.1 := by
        have hw : w.1 = (e.symm w).1.1 + (e.symm w).2.1 :=
          (congrArg Subtype.val (e.apply_symm_apply w)).symm.trans (he_val (e.symm w))
        rw [hw, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.symm w).1,
          orthProj_eq_zero_of_mem_orth U (e.symm w).2.2.2, add_zero]
      rw [hfst, b1.coe_toBasis_repr_apply, b1.repr_apply_apply]
      exact inner_orthProj_eq U (b1 i) w.1
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr]
    change inner ℂ (b1 i).1 (V.orthogonalProjectionOnto (T (b (Sum.inl i)).1)).1 = inner ℂ (b1 i).1 (T (b1 i).1)
    rw [hbi]; exact inner_orthProj_eq V ⟨(b1 i).1, hUV (b1 i).2⟩ (T (b1 i).1)
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : (b (Sum.inr j)).1 = (b2 j).1 := by
      simp only [b, Basis.map_apply, Basis.prod_apply, LinearMap.coe_inr, OrthonormalBasis.coe_toBasis, he_val]; simp
    have hrepr (w : V) : b.repr w (Sum.inr j) = inner ℂ (b2 j).1 w.1 := by
      rw [Basis.map_repr, LinearEquiv.trans_apply, Basis.prod_repr_inr]
      have hsnd : (e.symm w).2.1 = w.1 - (U.orthogonalProjectionOnto w.1).1 := by
        have hw : w.1 = (e.symm w).1.1 + (e.symm w).2.1 :=
          (congrArg Subtype.val (e.apply_symm_apply w)).symm.trans (he_val (e.symm w))
        have h1 : U.orthogonalProjectionOnto w.1 = (e.symm w).1 := by
          rw [hw, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.symm w).1,
            orthProj_eq_zero_of_mem_orth U (e.symm w).2.2.2, add_zero]
        rw [h1]; exact eq_sub_of_add_eq' hw.symm
      rw [b2.coe_toBasis_repr_apply, b2.repr_apply_apply]
      change inner ℂ (b2 j).1 (e.symm w).2.1 = inner ℂ (b2 j).1 w.1
      rw [hsnd, inner_sub_right, show inner ℂ (b2 j).1 (U.orthogonalProjectionOnto w.1).1 = 0 by
        rw [← inner_conj_symm, (Submodule.mem_orthogonal U _).mp (b2 j).2.2 _ (U.orthogonalProjectionOnto w.1).2, map_zero], sub_zero]
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr]
    change inner ℂ (b2 j).1 (V.orthogonalProjectionOnto (T (b (Sum.inr j)).1)).1 = inner ℂ (b2 j).1 (T (b2 j).1)
    rw [hbj]; exact inner_orthProj_eq V ⟨(b2 j).1, (b2 j).2.1⟩ (T (b2 j).1)

/-- Orthogonal complement of an `L`-submodule is an `L`-submodule when the `L`-action is adjoint-closed. -/
def orthogonalLieSubmodule {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [LieRingModule L M] [LieModule ℂ L M]
    (hstar : ∀ X : L, ∃ Y : L, ∀ u v : M, inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅Y, v⁆)
    (U : LieSubmodule ℂ L M) : LieSubmodule ℂ L M where
  toSubmodule := U.toSubmoduleᗮ
  lie_mem {X u} hu := by
    change u ∈ U.toSubmoduleᗮ at hu; change ⁅X, u⁆ ∈ U.toSubmoduleᗮ
    rw [Submodule.mem_orthogonal] at hu ⊢; intro v hv
    obtain ⟨Y, hY⟩ := hstar X
    rw [← inner_conj_symm, hY u v, inner_conj_symm, hu ⁅Y, v⁆ (U.lie_mem hv)]

/-- **Hermitian Complete Reducibility:** any finite-dimensional Hermitian `L`-module whose
`L`-action is adjoint-closed decomposes into a finite list of irreducible `L`-submodules whose
subspace traces sum to the full trace for EVERY linear operator `T`. -/
theorem exists_irred_decomp_of_adjoint_closed {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule L M] [LieModule ℂ L M]
    (hstar : ∀ X : L, ∃ Y : L, ∀ u v : M, inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅Y, v⁆)
    (V : LieSubmodule ℂ L M) :
    ∃ Ws : List (LieSubmodule ℂ L M),
      (∀ W ∈ Ws, W ≤ V ∧ LieModule.IsIrreducible ℂ L W) ∧
      ∀ T : M →ₗ[ℂ] M, subTrace V.toSubmodule T = (Ws.map fun W => subTrace W.toSubmodule T).sum := by
  have hmain : ∀ (n : ℕ) (V : LieSubmodule ℂ L M), Module.finrank ℂ V ≤ n →
      ∃ Ws : List (LieSubmodule ℂ L M),
        (∀ W ∈ Ws, W ≤ V ∧ LieModule.IsIrreducible ℂ L W) ∧
        ∀ T : M →ₗ[ℂ] M, subTrace V.toSubmodule T = (Ws.map fun W => subTrace W.toSubmodule T).sum := fun n => by
    induction n with
    | zero =>
      intro V hle; have h0 : Module.finrank ℂ V.toSubmodule = 0 := Nat.eq_zero_of_le_zero hle
      refine ⟨[], fun _ h => absurd h (List.not_mem_nil), fun T => ?_⟩
      rw [subTrace_eq_sum_onb]; exact Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)
    | succ n ih =>
      intro V hle
      by_cases hbot : V = ⊥
      · subst hbot; refine ⟨[], fun _ h => absurd h (List.not_mem_nil), fun T => ?_⟩
        rw [subTrace_eq_sum_onb]
        exact Finset.sum_eq_zero fun i _ => by
          have h0 : ((stdOrthonormalBasis ℂ (⊥ : Submodule ℂ M) i : (⊥ : Submodule ℂ M)) : M) = 0 :=
            (stdOrthonormalBasis ℂ (⊥ : Submodule ℂ M) i).2
          change inner ℂ ((stdOrthonormalBasis ℂ (⊥ : Submodule ℂ M) i : (⊥ : Submodule ℂ M)) : M) _ = 0
          rw [h0, inner_zero_left]
      · have _ : Nontrivial V := by
          obtain ⟨v, hv, hv0⟩ : ∃ v ∈ V, v ≠ 0 := by by_contra! hall; exact hbot (eq_bot_iff.mpr fun v hv => hall v hv)
          exact ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
        by_cases hirr : LieModule.IsIrreducible ℂ L V
        · exact ⟨[V], fun W hW => by rw [List.mem_singleton.mp hW]; exact ⟨le_rfl, hirr⟩, fun _ => by simp⟩
        · have hexP : ∃ P : LieSubmodule ℂ L V, P ≠ ⊥ ∧ P ≠ ⊤ := by
            by_contra! hall; exact hirr (LieModule.IsIrreducible.mk fun P hPb => hall P hPb)
          obtain ⟨P, hPbot, hPtop⟩ := hexP
          let U : LieSubmodule ℂ L M := P.map V.incl
          have hUV : U ≤ V := fun _ ⟨w, _, hw⟩ => hw ▸ w.2
          have hU_ne_bot : U ≠ ⊥ := fun h0 =>
            hPbot (eq_bot_iff.mpr fun w hw => Subtype.ext (show (w : M) ∈ (⊥ : LieSubmodule ℂ L M) from h0 ▸ ⟨w, hw, rfl⟩))
          have hU_lt : U < V := lt_of_le_of_ne hUV fun heq =>
            hPtop (eq_top_iff.mpr fun w _ => by
              have hw : (w : M) ∈ U := by rw [heq]; exact w.2
              obtain ⟨u, hu, huw⟩ := hw; exact Subtype.ext huw ▸ hu)
          let U' : LieSubmodule ℂ L M := V ⊓ orthogonalLieSubmodule hstar U
          have hU_pos : 0 < Module.finrank ℂ U := by
            obtain ⟨u, hu, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by by_contra! hall; exact hU_ne_bot (eq_bot_iff.mpr fun v hv => hall v hv)
            exact Module.finrank_pos_iff.mpr ⟨⟨⟨u, hu⟩, 0, fun h => hu0 (congrArg Subtype.val h)⟩⟩
          have hU'_pos : 0 < Module.finrank ℂ U' := by
            obtain ⟨v, hvV, hvU⟩ : ∃ v ∈ V, v ∉ U := by by_contra! hall; exact hU_lt.ne (le_antisymm hUV hall)
            let w := v - (U.toSubmodule.orthogonalProjectionOnto v).1
            have hw0 : w ≠ 0 := fun h0 => hvU ((sub_eq_zero.mp h0) ▸ (U.toSubmodule.orthogonalProjectionOnto v).2)
            have hwU' : w ∈ U' := ⟨V.sub_mem hvV (hUV (U.toSubmodule.orthogonalProjectionOnto v).2),
              Submodule.sub_starProjection_mem_orthogonal v⟩
            exact Module.finrank_pos_iff.mpr ⟨⟨⟨w, hwU'⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
          have hrank_add : Module.finrank ℂ U + Module.finrank ℂ U' = Module.finrank ℂ V := by
            have h1 := subTrace_orth_add (U := U.toSubmodule) (V := V.toSubmodule) hUV LinearMap.id
            have htr_id (S : Submodule ℂ M) : subTrace S LinearMap.id = (Module.finrank ℂ S : ℂ) := by
              rw [subTrace_eq_trace_restrict S LinearMap.id fun _ hv => hv]
              change LinearMap.trace ℂ S LinearMap.id = _; rw [LinearMap.trace_id]
            rw [htr_id, htr_id, htr_id] at h1; exact_mod_cast h1.symm
          obtain ⟨Ws₁, hWs₁, htr₁⟩ := ih U (by omega)
          obtain ⟨Ws₂, hWs₂, htr₂⟩ := ih U' (by omega)
          refine ⟨Ws₁ ++ Ws₂, fun W hW => ?_, fun T => ?_⟩
          · rcases List.mem_append.mp hW with h1 | h2
            · exact ⟨(hWs₁ W h1).1.trans hUV, (hWs₁ W h1).2⟩
            · exact ⟨(hWs₂ W h2).1.trans inf_le_left, (hWs₂ W h2).2⟩
          · rw [List.map_append, List.sum_append, ← htr₁ T, ← htr₂ T]
            exact subTrace_orth_add (U := U.toSubmodule) (V := V.toSubmodule) hUV T
  exact hmain (Module.finrank ℂ V) V le_rfl

/-- Canonical `LieRingModule L (TensorPowSpace ι k)` induced by a Lie algebra matrix representation `ρL`. -/
@[instance_reducible]
def tensorPowLieRingModule {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (k : ℕ) : LieRingModule L (TensorPowSpace ι k) where
  bracket X v := Matrix.toEuclideanLin (tensorPowLieMat k (ρL X)) v
  add_lie X Y v := by
    change Matrix.toEuclideanLin (tensorPowLieMat k (ρL (X + Y))) v = _
    rw [map_add, tensorPowLieMat_add, map_add, LinearMap.add_apply]
  lie_add X u v := map_add _ u v
  leibniz_lie X Y v := WithLp.ofLp_injective _ <| funext fun α => by
    change (tensorPowLieMat k (ρL X) *ᵥ (tensorPowLieMat k (ρL Y) *ᵥ v.ofLp)) α =
      (tensorPowLieMat k (ρL ⁅X, Y⁆) *ᵥ v.ofLp) α +
      (tensorPowLieMat k (ρL Y) *ᵥ (tensorPowLieMat k (ρL X) *ᵥ v.ofLp)) α
    rw [hρL_lie X Y, tensorPowLieMat_bracket, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, sub_add_cancel]

/-- Canonical `LieModule ℂ L (TensorPowSpace ι k)` induced by `ρL`. -/
theorem tensorPowLieModule {L ι : Type*} [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X) (k : ℕ) :
    @LieModule ℂ L (TensorPowSpace ι k) _ _ _ _ _ (tensorPowLieRingModule ρL hρL_lie k) :=
  letI := tensorPowLieRingModule ρL hρL_lie k
  { smul_lie := fun c X v => by
      change Matrix.toEuclideanLin (tensorPowLieMat k (ρL (c • X))) v = _
      rw [map_smul, tensorPowLieMat_smul, map_smul, LinearMap.smul_apply]; rfl
    lie_smul := fun c X v => map_smul _ c v }

lemma inner_toEuclideanLin_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (u v : EuclideanSpace ℂ α) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    RCLike.inner_apply, map_sum, map_mul, starRingEnd_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Burnside–Brauer Irreducible Existence Theorem:**
Every dominant weight `lam : Fin r → ℕ` appears as an explicit `L`-irreducible, `G`-invariant
unitary subrepresentation `W ⊆ TensorPowSpace ι k` with exact torus character `weylChar lam`. -/
theorem burnside_brauer_exists_irrep {r : ℕ} {G L ι : Type*}
    [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℂ L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (hρG_faith : Function.Injective ρG) (hρG_real : ∀ g : G, ((ρG g).1.trace).im = 0)
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (hρL_star : ∀ X : L, ∃ Y : L, ρL Y = (ρL X)ᴴ)
    (hexp_gen : ∀ g : G, ∃ (γ : ℝ → G) (X : L), γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      γ 1 = g ∧ ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0)
    (torus : (Fin r → ℝ) → G) (htorus_cont : Continuous torus) (htorus_zero : torus 0 = 1)
    (htorus_per : ∀ θ (k : Fin r → ℤ), torus (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = torus θ)
    (W_denom : (Fin r → ℝ) → ℝ) (hW_cont : Continuous W_denom) (hW_nn : ∀ θ, 0 ≤ W_denom θ)
    (hW_per : ∀ θ (k : Fin r → ℤ), W_denom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = W_denom θ)
    (hW_pos : ∀ δ : ℝ, 0 < δ → ∃ θ₀ : Fin r → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < W_denom θ₀)
    {c_W : ℝ} (hcW_pos : 0 < c_W)
    (weylChar : (Fin r → ℕ) → (Fin r → ℝ) → ℂ)
    (hchar_cont : ∀ lam, Continuous (weylChar lam))
    (hchar_per : ∀ lam θ (k : Fin r → ℤ), weylChar lam (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = weylChar lam θ)
    (hchar_pos : ∀ lam, 0 < (weylChar lam 0).re)
    (hchar_ker : ∀ lam θ, torus θ = 1 → weylChar lam θ = weylChar lam 0)
    (hchar_ortho : ∀ lam mu : Fin r → ℕ,
      ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ => weylChar mu θ * star (weylChar lam θ) * (W_denom θ : ℂ)) =
        if mu = lam then 1 else 0)
    (hirrep_char : ∀ (k : ℕ), letI := tensorPowLieRingModule ρL hρL_lie k; letI := tensorPowLieModule ρL hρL_lie k;
      ∀ (W : LieSubmodule ℂ L (TensorPowSpace ι k)), LieModule.IsIrreducible ℂ L W →
        ∃ μ : Fin r → ℕ, ∀ θ : Fin r → ℝ,
          subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) = weylChar μ θ)
    (lam : Fin r → ℕ) :
    ∃ (k : ℕ), letI := tensorPowLieRingModule ρL hρL_lie k; letI := tensorPowLieModule ρL hρL_lie k;
      ∃ (W : LieSubmodule ℂ L (TensorPowSpace ι k)),
        LieModule.IsIrreducible ℂ L W ∧
        (∀ g : G, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W) ∧
        (∀ θ : Fin r → ℝ,
          subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) = weylChar lam θ) := by
  let χ_V : G → ℝ := fun g => ((ρG g).1.trace).re
  have hχV_cont : Continuous χ_V := Complex.continuous_re.comp (continuous_finsetSum _ fun a _ => hρG_cont a a)
  obtain ⟨k, hk_ne⟩ := burnside_brauer_pos_multiplicity torus htorus_cont htorus_zero htorus_per
    χ_V hχV_cont (Nat.cast_pos.mpr Fintype.card_pos) (fun g => unitary_re_trace_bounds (ρG g))
    (faithful_unitary_re_trace_eq_card_iff ρG hρG_faith) W_denom hW_cont hW_nn hW_per hW_pos
    (weylChar lam) (hchar_cont lam) (hchar_per lam) (hchar_pos lam) (hchar_ker lam)
  let _ := tensorPowLieRingModule ρL hρL_lie k; let _ := tensorPowLieModule ρL hρL_lie k
  have hstar_k : ∀ X : L, ∃ Y : L, ∀ u v : TensorPowSpace ι k, inner ℂ ⁅X, u⁆ v = inner ℂ u ⁅Y, v⁆ := fun X => by
    obtain ⟨Y, hY⟩ := hρL_star X
    exact ⟨Y, fun u v => by
      change inner ℂ (Matrix.toEuclideanLin (tensorPowLieMat k (ρL X)) u) v =
        inner ℂ u (Matrix.toEuclideanLin (tensorPowLieMat k (ρL Y)) v)
      rw [hY, ← tensorPowLieMat_conjTranspose, inner_toEuclideanLin_conjTranspose]⟩
  obtain ⟨Ws, hWs_irr, hWs_tr⟩ := exists_irred_decomp_of_adjoint_closed hstar_k (⊤ : LieSubmodule ℂ L (TensorPowSpace ι k))
  have htr_sum (θ : Fin r → ℝ) : (χ_V (torus θ) : ℂ) ^ k =
      (Ws.map fun W => subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))).sum := by
    have hre_eq : (χ_V (torus θ) : ℂ) = (ρG (torus θ)).1.trace := Complex.ext rfl (by simp [hρG_real])
    rw [hre_eq, ← trace_tensorPowMat k (ρG (torus θ)).1, ← hWs_tr]
    have htop_eq : (⊤ : LieSubmodule ℂ L (TensorPowSpace ι k)).toSubmodule = ⊤ := rfl
    rw [htop_eq, subTrace_top]
    let B := (EuclideanSpace.basisFun (TensorPowIdx ι k) ℂ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℂ B]
    have hmat : LinearMap.toMatrix B B (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) =
        tensorPowMat k (ρG (torus θ)).1 := by
      ext α β; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change (tensorPowMat k (ρG (torus θ)).1 *ᵥ Pi.single β 1) α = _; rw [Matrix.mulVec_single_one]; rfl
    rw [hmat]
  have hsum_ne :
      (Ws.map fun W => ((1 : ℂ) / (c_W : ℂ)) *
        torusIntegral r (fun θ => subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) *
          star (weylChar lam θ) * (W_denom θ : ℂ))).sum ≠ 0 := by
    have hlist_int : ∀ (L0 : List (LieSubmodule ℂ L (TensorPowSpace ι k))),
        (∀ W ∈ L0, LieModule.IsIrreducible ℂ L W) →
        ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ =>
          (L0.map fun W => subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))).sum *
            star (weylChar lam θ) * (W_denom θ : ℂ)) =
        (L0.map fun W => ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ =>
          subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) *
            star (weylChar lam θ) * (W_denom θ : ℂ))).sum := fun L0 => by
      induction L0 with
      | nil => intro _; simp [torusIntegral_zero_fun]
      | cons W rest ih =>
        intro hL0
        obtain ⟨μW, hμW⟩ := hirrep_char k W (hL0 W (List.mem_cons_self ..))
        have hcontW : Continuous (fun θ => subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))) := by
          simp_rw [hμW]; exact hchar_cont μW
        have hcontRest : Continuous (fun θ => (rest.map fun W' => subTrace W'.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))).sum) := by
          clear ih hμW hcontW
          induction rest with
          | nil => exact continuous_const
          | cons W' rs ihr =>
            obtain ⟨μ', hμ'⟩ := hirrep_char k W' (hL0 W' (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            simp only [List.map_cons, List.sum_cons]
            exact (show Continuous (fun θ => subTrace W'.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))) by
              simp_rw [hμ']; exact hchar_cont μ').add
              (ihr fun U hU => hL0 U (by rcases List.mem_cons.mp hU with rfl | h2; exact List.mem_cons_self ..; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2)))
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [torusIntegral_add r
          (f := fun θ => subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) * star (weylChar lam θ) * (W_denom θ : ℂ))
          (g := fun θ => (rest.map fun W' => subTrace W'.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1))).sum * star (weylChar lam θ) * (W_denom θ : ℂ))
          ((hcontW.mul (continuous_star.comp (hchar_cont lam))).mul (Complex.continuous_ofReal.comp hW_cont))
          ((hcontRest.mul (continuous_star.comp (hchar_cont lam))).mul (Complex.continuous_ofReal.comp hW_cont)),
          mul_add, ih fun U hU => hL0 U (List.mem_cons_of_mem _ hU)]
    rw [← hlist_int Ws (fun W hW => (hWs_irr W hW).2)]
    simp_rw [← htr_sum]
    exact mul_ne_zero (one_div_ne_zero (Complex.ofReal_ne_zero.mpr hcW_pos.ne')) hk_ne
  obtain ⟨W, hW_mem, hW_ne⟩ : ∃ W ∈ Ws,
      ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ =>
        subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) *
          star (weylChar lam θ) * (W_denom θ : ℂ)) ≠ 0 := by
    by_contra! hall
    exact hsum_ne (List.sum_eq_zero fun z hz => by obtain ⟨W, hW, rfl⟩ := List.mem_map.mp hz; exact hall W hW)
  obtain ⟨μ, hμ⟩ := hirrep_char k W (hWs_irr W hW_mem).2
  have hμ_eq : μ = lam := by
    by_contra hne; simp_rw [hμ] at hW_ne; rw [hchar_ortho lam μ, if_neg hne] at hW_ne; exact hW_ne rfl
  subst hμ_eq
  refine ⟨k, W, (hWs_irr W hW_mem).2, fun g v hv => ?_, hμ⟩
  obtain ⟨γ, X, hγ0, hγadd, hγ1, hγd⟩ := hexp_gen g
  rw [← hγ1]
  exact tensorPowAct_preserves_submodule k (γ := fun t => (ρG (γ t)).1) (X := ρL X)
    (by rw [hγ0, map_one]; rfl) (fun s t => by rw [hγadd s t, map_mul]; rfl) hγd
    W.toSubmodule (fun u hu => W.lie_mem (x := X) hu) 1 hv

end
end EverythingIsALie.Lie.CompactLieGeneralHaar
