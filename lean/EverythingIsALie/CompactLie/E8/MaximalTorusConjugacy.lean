/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.Connectedness
import EverythingIsALie.CompactLie.General.MatrixLieExpSurj

/-!
# Unconditional Exponential Surjectivity and Full-Group Maximal-Torus Conjugacy for Compact `E₈`

Builds on `CompactE8Connectedness`, `E8ComplexRootSystem`, and `CompactMatrixLieExpSurj` to prove:
1. `e8_derivation_isInner`, `e8ExpMat_eq_exp`, and `e8LieAlg_of_exp_mem`: every derivation of
   `e₈^{comp}` is inner, `e8ExpMat X t = NormedSpace.exp (t • e8AdMat X)`, and `e8AdLieAlg` is
   maximal among skew-symmetric generators of one-parameter subgroups in `CompactE8`.
2. **`e8Exp_surjective`**: every `g : CompactE8` satisfies `∃ X : E8LieAlg, e8Exp X 1 = g`.
3. **`compactE8_maximal_torus_conjugacy`** and **`compactE8_maximal_torus_conjugacy_dominant`**:
   every `g : CompactE8` is `CompactE8`-conjugate to `e8Torus θ` (with `e8AngleFromCartan θ` in
   the closed dominant `E₈` Weyl chamber).
4. **`compactE8_conj_invariant_eq_iff_torus`**: conjugation-invariant functions on `CompactE8`
   are uniquely determined by their restriction to `e8Torus`.
5. Concrete off-torus witnesses (`e8ChevalleyInv`, `e8RootRefl (e8SimplePosRoot 0)`) and the
   flagship master theorem `compact_e8_root_system_and_torus_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.E8Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.CompactLie.E8Group hiding E8C
noncomputable section

/-! ### 1. Inner Derivations (`H¹(e₈, e₈) = 0`), Matrix Exponential Bridge, and Lie Algebra Maximality -/

/-- **Every derivation of `e₈^{comp}` is inner (`Der(e₈) = ad(e₈)`):**
proved directly from `e8_killing_form_eq_neg_sixty_dot`. -/
theorem e8_derivation_isInner (D : Mat248R)
    (hD : ∀ x y : Vec248R, D *ᵥ e8Bracket x y = e8Bracket (D *ᵥ x) y + e8Bracket x (D *ᵥ y)) :
    ∃ Z : E8LieAlg, D = e8AdMat Z := by
  let Z : E8LieAlg := fun i => -(1 / 60 : ℝ) * (D * e8AdMat (Pi.single i 1)).trace
  have htr_eq (Y : Vec248R) : (e8AdMat Z * e8AdMat Y).trace = (D * e8AdMat Y).trace := by
    have hY : Y = ∑ i : Fin 248, Y i • Pi.single i (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : e8AdMat Y = ∑ i : Fin 248, Y i • e8AdMat (Pi.single i 1) := by
      conv_lhs => rw [hY]
      exact (map_sum e8AdMatLM _ _).trans (Finset.sum_congr rfl fun i _ => e8AdMat_smul _ _)
    rw [e8_killing_form_eq_neg_sixty_dot, hsum, Matrix.mul_sum, Matrix.trace_sum]
    simp only [dotProduct, Z, Finset.mul_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  let δ : Mat248R := D - e8AdMat Z
  have hδ_tr (Y : Vec248R) : (δ * e8AdMat Y).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, htr_eq Y, sub_self]
  have hδ_comm (Y : Vec248R) : δ * e8AdMat Y - e8AdMat Y * δ = e8AdMat (δ *ᵥ Y) :=
    Matrix.ext_of_mulVec_single fun j => by
      let v : Vec248R := Pi.single j 1
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec]
      have h1 : D *ᵥ e8Bracket Y v - e8Bracket Y (D *ᵥ v) = e8Bracket (D *ᵥ Y) v := by
        rw [hD Y v, add_sub_cancel_right]
      have h2 : e8AdMat Z *ᵥ e8Bracket Y v - e8Bracket Y (e8AdMat Z *ᵥ v) = e8Bracket (e8AdMat Z *ᵥ Y) v := by
        have hb := congrArg (· *ᵥ v) (e8AdMat_bracket Z Y)
        rw [e8AdMat_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec] at hb
        rw [e8AdMat_mulVec, e8AdMat_mulVec, e8AdMat_mulVec]; exact hb.symm
      change (D - e8AdMat Z) *ᵥ e8Bracket Y v - e8Bracket Y ((D - e8AdMat Z) *ᵥ v) = e8Bracket ((D - e8AdMat Z) *ᵥ Y) v
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        show e8Bracket Y (D *ᵥ v - e8AdMat Z *ᵥ v) = e8Bracket Y (D *ᵥ v) - e8Bracket Y (e8AdMat Z *ᵥ v) by
          rw [sub_eq_add_neg, e8Bracket_add_right, show e8Bracket Y (-(e8AdMat Z *ᵥ v)) = -e8Bracket Y (e8AdMat Z *ᵥ v) by
            simpa using e8Bracket_smul_right (-1) Y _, ← sub_eq_add_neg],
        show e8Bracket (D *ᵥ Y - e8AdMat Z *ᵥ Y) v = e8Bracket (D *ᵥ Y) v - e8Bracket (e8AdMat Z *ᵥ Y) v by
          rw [sub_eq_add_neg, e8Bracket_add_left, show e8Bracket (-(e8AdMat Z *ᵥ Y)) v = -e8Bracket (e8AdMat Z *ᵥ Y) v by
            simpa using e8Bracket_smul_left (-1) _ v, ← sub_eq_add_neg],
        ← h1, ← h2]; abel
  have hδ_zero (X : Vec248R) : δ *ᵥ X = 0 := by
    have htr0 : (e8AdMat (δ *ᵥ X) * e8AdMat (δ *ᵥ X)).trace = 0 := by
      generalize hY : δ *ᵥ X = Y
      have h1 : e8AdMat (δ *ᵥ X) * e8AdMat Y = (δ * e8AdMat X - e8AdMat X * δ) * e8AdMat Y := by rw [← hδ_comm X]
      rw [← hY] at h1 ⊢
      rw [h1, Matrix.sub_mul, Matrix.trace_sub,
        show (e8AdMat X * δ * e8AdMat (δ *ᵥ X)).trace = (δ * e8AdMat (δ *ᵥ X) * e8AdMat X).trace by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc],
        Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.trace_sub, ← Matrix.mul_sub, ← e8AdMat_bracket X (δ *ᵥ X)]
      exact hδ_tr (e8Bracket X (δ *ᵥ X))
    rw [e8_killing_form_eq_neg_sixty_dot] at htr0
    have hdot0 : dotProduct (δ *ᵥ X) (δ *ᵥ X) = 0 := by linarith
    funext i
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hdot0 i (Finset.mem_univ i))
  exact ⟨Z, sub_eq_zero.mp (Matrix.ext_of_mulVec_single fun j => by rw [Matrix.zero_mulVec]; exact hδ_zero (Pi.single j 1))⟩

private def mat248CLM (M : Mat248R) : Vec248R →L[ℝ] Vec248R :=
  (Matrix.mulVecLin M).toContinuousLinearMap

private def frobMat248ToCLM : FrobMat (Fin 248) →+* (Vec248R →L[ℝ] Vec248R) where
  toFun M := mat248CLM M.toMat
  map_one' := ContinuousLinearMap.ext fun v => Matrix.one_mulVec v
  map_mul' A B := ContinuousLinearMap.ext fun v => (Matrix.mulVec_mulVec v A.toMat B.toMat).symm
  map_zero' := ContinuousLinearMap.ext fun v => Matrix.zero_mulVec v
  map_add' A B := ContinuousLinearMap.ext fun v => Matrix.add_mulVec A.toMat B.toMat v

private lemma continuous_frobMat248ToCLM : Continuous frobMat248ToCLM := by
  let L : FrobMat (Fin 248) →ₗ[ℝ] (Vec248R →L[ℝ] Vec248R) :=
    { toFun := frobMat248ToCLM, map_add' := frobMat248ToCLM.map_add'
      map_smul' := fun c A => ContinuousLinearMap.ext fun v => Matrix.smul_mulVec c A.toMat v }
  exact L.continuous_of_finiteDimensional

/-- Exact identification of `e8ExpMat X t` with the matrix exponential `NormedSpace.exp (t • e8AdMat X)`. -/
theorem e8ExpMat_eq_exp (X : E8LieAlg) (t : ℝ) :
    e8ExpMat X t = NormedSpace.exp (t • e8AdMat X) := by
  have hclm : mat248CLM (NormedSpace.exp (t • e8AdMat X)) = e8ExpCLM X t := by
    have hmap := NormedSpace.map_exp frobMat248ToCLM continuous_frobMat248ToCLM (FrobMat.of (t • e8AdMat X))
    change mat248CLM (NormedSpace.exp (FrobMat.of (t • e8AdMat X))).toMat =
      NormedSpace.exp (mat248CLM (t • e8AdMat X)) at hmap
    rw [FrobMat.toMat_exp] at hmap
    have hsm : mat248CLM (t • e8AdMat X) = t • adCLM X :=
      ContinuousLinearMap.ext fun v => by
        change (t • e8AdMat X) *ᵥ v = t • e8Bracket X v
        rw [Matrix.smul_mulVec, e8AdMat_mulVec]
    rwa [hsm] at hmap
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [e8ExpMat_mulVec, ← hclm]; rfl

private lemma hasDerivAt_exp_smul_mulVec_zero (X : Mat248R) (v : Vec248R) (i : Fin 248) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ v) i) ((X *ᵥ v) i) 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
  have hd := (hasDerivAt_exp_smul_entry X i j 0).mul_const (v j)
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hd

private lemma e8Bracket_basis_expand (a b : Vec248R) :
    e8Bracket a b = ∑ i : Fin 248, ∑ j : Fin 248, (a i * b j) • e8Bracket (Pi.single i 1) (Pi.single j 1) := by
  have hx : a = ∑ i : Fin 248, a i • Pi.single i (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hy : b = ∑ j : Fin 248, b j • Pi.single j (1 : ℝ) := funext fun k => by simp [Finset.sum_apply, Pi.single_apply]
  have hsumL : ∀ (s : Finset (Fin 248)) (f : Fin 248 → Vec248R) (z : Vec248R),
      e8Bracket (∑ i ∈ s, f i) z = ∑ i ∈ s, e8Bracket (f i) z := fun s f z =>
    Finset.induction_on s (by simp) fun c t hc ih => by rw [Finset.sum_insert hc, e8Bracket_add_left, ih, Finset.sum_insert hc]
  have hsumR : ∀ (s : Finset (Fin 248)) (z : Vec248R) (f : Fin 248 → Vec248R),
      e8Bracket z (∑ j ∈ s, f j) = ∑ j ∈ s, e8Bracket z (f j) := fun s z f =>
    Finset.induction_on s (by simp) fun c t hc ih => by rw [Finset.sum_insert hc, e8Bracket_add_right, ih, Finset.sum_insert hc]
  conv_lhs => rw [hx, hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e8Bracket_smul_left]; conv_lhs => rw [hy, hsumR]
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [e8Bracket_smul_right, smul_smul]

/-- **Maximality of `e8AdLieAlg = ad(e₈^{comp})`:** any skew-symmetric `248 × 248` matrix whose
one-parameter exponential subgroup lies in `CompactE8` belongs to `e8AdLieAlg`. -/
theorem e8LieAlg_of_exp_mem (X : Mat248R) (_hX : Xᵀ = -X)
    (hexp : ∀ t : ℝ, ∃ g ∈ CompactE8, g.1 = NormedSpace.exp (t • X)) :
    X ∈ e8AdLieAlg := by
  have hder : ∀ a b : Vec248R, X *ᵥ e8Bracket a b = e8Bracket (X *ᵥ a) b + e8Bracket a (X *ᵥ b) := fun a b => by
    have heq (t : ℝ) : NormedSpace.exp (t • X) *ᵥ e8Bracket a b =
        e8Bracket (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) := by
      obtain ⟨g, hgE8, hgEq⟩ := hexp t; rw [← hgEq]; exact (hgE8 a b).symm
    funext k
    have hdL : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ e8Bracket a b) k)
        ((X *ᵥ e8Bracket a b) k) 0 := hasDerivAt_exp_smul_mulVec_zero X (e8Bracket a b) k
    have hdR : HasDerivAt
        (fun t : ℝ => e8Bracket (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k)
        ((e8Bracket (X *ᵥ a) b + e8Bracket a (X *ᵥ b)) k) 0 := by
      have hfun : (fun t : ℝ => e8Bracket (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k) =
          fun t => ∑ i : Fin 248, ∑ j : Fin 248,
            ((NormedSpace.exp (t • X) *ᵥ a) i * (NormedSpace.exp (t • X) *ᵥ b) j) *
              e8Bracket (Pi.single i 1) (Pi.single j 1) k := funext fun t => by
        rw [e8Bracket_basis_expand]; simp [Finset.sum_apply]
      rw [hfun]
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
          ((hasDerivAt_exp_smul_mulVec_zero X a i).mul
            (hasDerivAt_exp_smul_mulVec_zero X b j)).mul_const
            (e8Bracket (Pi.single i 1) (Pi.single j 1) k)
      refine hd.congr_deriv ?_
      simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      rw [Pi.add_apply, e8Bracket_basis_expand (X *ᵥ a) b, e8Bracket_basis_expand a (X *ᵥ b)]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [show (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ e8Bracket a b) k) =
        fun t => e8Bracket (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k from
      funext fun t => congrFun (heq t) k] at hdL
    exact hdL.unique hdR
  obtain ⟨Z, rfl⟩ := e8_derivation_isInner X hder
  exact e8AdMat_mem_e8AdLieAlg Z

/-! ### 2. Unconditional `e8Exp_surjective` and Full-Group Maximal-Torus Conjugacy -/

/-- **Unconditional Surjectivity of `e8Exp : E8LieAlg → CompactE8`:**
every `g : CompactE8` lies in the image of the Lie exponential map `X ↦ e8Exp X 1`. -/
theorem e8Exp_surjective (g : CompactE8) : ∃ X : E8LieAlg, e8Exp X 1 = g := by
  have hskew : ∀ M ∈ e8AdLieAlg, Mᵀ = -M := fun _ hM => e8AdLieAlg_skew hM
  have hexp : ∀ M ∈ e8AdLieAlg, ∀ t : ℝ, ∃ h ∈ CompactE8, h.1 = NormedSpace.exp (t • M) := by
    rintro _ ⟨X, rfl⟩ t; exact ⟨(e8Exp X t).1, (e8Exp X t).2, e8ExpMat_eq_exp X t⟩
  obtain ⟨M, ⟨X, rfl⟩, hgEq⟩ := compact_orth_subgroup_exp_surjective CompactE8 isClosed_compactE8
    instPreconnectedSpaceCompactE8 e8AdLieAlg hskew hexp e8LieAlg_of_exp_mem g
  refine ⟨X, Subtype.ext <| Subtype.ext ?_⟩
  change e8ExpMat X 1 = g.1.1
  rw [e8ExpMat_eq_exp, one_smul, hgEq]; rfl

/-- **Full-Group Maximal-Torus Conjugacy for Compact `E₈`:**
every element `g : CompactE8` is `CompactE8`-conjugate to a torus element `e8Torus θ`. -/
theorem compactE8_maximal_torus_conjugacy (g : CompactE8) :
    ∃ (h : CompactE8) (θ : Fin 8 → ℝ), h * g * h⁻¹ = e8Torus θ := by
  obtain ⟨X, rfl⟩ := e8Exp_surjective g
  exact e8_exp_exists_conj_torus X 1

/-- **Dominant-Chamber Maximal-Torus Conjugacy for Compact `E₈`:**
every `g : CompactE8` is conjugate to `e8Torus θ` with `e8AngleFromCartan θ` in the closed
dominant `E₈` Weyl chamber. -/
theorem compactE8_maximal_torus_conjugacy_dominant (g : CompactE8) :
    ∃ (h : CompactE8) (θ : Fin 8 → ℝ), IsDominantE8Cartan (e8AngleFromCartan θ) ∧ h * g * h⁻¹ = e8Torus θ := by
  obtain ⟨X, rfl⟩ := e8Exp_surjective g
  obtain ⟨h, φ, hdom, hAd⟩ := e8_exists_conj_dominant_cartan X
  refine ⟨h, e8CartanFromAngle φ, by rwa [e8AngleFromCartan_right_inv], ?_⟩
  rw [e8Exp_conj, hAd, ← e8TorusRaw_eq_e8Exp, e8Torus, e8AngleFromCartan_right_inv]

/-- **Class-Function Determination on `T⁸ ⊂ E₈`:**
two conjugation-invariant functions on `CompactE8` are equal everywhere if and only if they
agree on the maximal torus `e8Torus`. -/
theorem compactE8_conj_invariant_eq_iff_torus {α : Type*} (f₁ f₂ : CompactE8 → α)
    (h₁ : ∀ h g : CompactE8, f₁ (h * g * h⁻¹) = f₁ g)
    (h₂ : ∀ h g : CompactE8, f₂ (h * g * h⁻¹) = f₂ g) :
    (∀ g : CompactE8, f₁ g = f₂ g) ↔ (∀ θ : Fin 8 → ℝ, f₁ (e8Torus θ) = f₂ (e8Torus θ)) := by
  constructor
  · intro hall θ; exact hall (e8Torus θ)
  · intro hT g
    obtain ⟨h, θ, hconj⟩ := compactE8_maximal_torus_conjugacy g
    rw [← h₁ h g, ← h₂ h g, hconj, hT θ]

/-! ### 2. Concrete Off-Torus Sanity Checks and Flagship Master Theorem -/

private lemma e8Torus_mulVec_regCartan (θ : Fin 8 → ℝ) :
    (e8Torus θ).1.1 *ᵥ e8RegCartan = e8RegCartan := by
  change e8TorusRawMat (e8AngleFromCartan θ) *ᵥ e8OfCartan e8RhoVec = e8OfCartan e8RhoVec
  rw [e8TorusRawMat_mulVec]; apply e8Vec_ext <;> funext i <;> simp [e8TorusAct, e8OfCartan]

theorem e8ChevalleyInv_not_in_torus : ∀ θ : Fin 8 → ℝ, e8ChevalleyInv ≠ e8Torus θ := fun θ heq => by
  have hv := congrArg (fun g : CompactE8 => dotProduct (halfVec ℝ (e8SimpleVec 0)) (e8CartanPart (g.1.1 *ᵥ e8RegCartan))) heq
  have hC : e8CartanPart (e8ChevalleyInv.1.1 *ᵥ e8RegCartan) = -e8RhoVec := funext fun k => by
    change (e8ChevalleyMat *ᵥ e8OfCartan e8RhoVec) (e8IdxEquiv248 (Sum.inl k)) = -e8RhoVec k
    simp [e8ChevalleyMat, e8ChevSign, e8OfCartan, e8MkVec, Matrix.mulVec_diagonal]
  rw [e8Torus_mulVec_regCartan, hC, dotProduct_neg, e8RegCartan, e8OfCartan, e8CartanPart_mk,
    e8RhoVec_dot_simple 0] at hv
  linarith

theorem e8SimpleRefl0_not_in_torus : ∀ θ : Fin 8 → ℝ, e8RootRefl (e8SimplePosRoot 0) ≠ e8Torus θ := fun θ heq => by
  have hv := congrArg (fun g : CompactE8 => dotProduct (halfVec ℝ (e8SimpleVec 0)) (e8CartanPart (g.1.1 *ᵥ e8RegCartan))) heq
  rw [e8Torus_mulVec_regCartan, e8RegCartan, e8RootRefl_mulVec_cartan] at hv
  simp only [e8OfCartan, e8CartanPart_mk] at hv
  have hdot0 : dotProduct (halfVec ℝ (e8SimpleVec 0)) (halfVec ℝ (e8SimpleVec 0)) = 2 := by
    have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec 0) (e8SimpleVec_isE8Vec 0)
    rw [(e8SimpleVec_isE8Vec 0).1] at h; simpa [dotProduct] using h
  simp only [e8RootReflect, e8SimplePosRoot, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    e8RhoVec_dot_simple 0, hdot0] at hv
  linarith

/-- Concrete non-trivial sanity check: `e8ChevalleyInv` and `e8RootRefl (e8SimplePosRoot 0)`
both lie strictly outside `e8Torus`, yet are realized by `e8Exp · 1` and conjugate into `e8Torus`. -/
theorem compactE8_concrete_sanity :
    ((∀ θ : Fin 8 → ℝ, e8ChevalleyInv ≠ e8Torus θ) ∧
      (∃ X : E8LieAlg, e8Exp X 1 = e8ChevalleyInv) ∧
      (∃ (h : CompactE8) (θ : Fin 8 → ℝ), h * e8ChevalleyInv * h⁻¹ = e8Torus θ)) ∧
    ((∀ θ : Fin 8 → ℝ, e8RootRefl (e8SimplePosRoot 0) ≠ e8Torus θ) ∧
      (∃ X : E8LieAlg, e8Exp X 1 = e8RootRefl (e8SimplePosRoot 0)) ∧
      (∃ (h : CompactE8) (θ : Fin 8 → ℝ), h * e8RootRefl (e8SimplePosRoot 0) * h⁻¹ = e8Torus θ)) :=
  ⟨⟨e8ChevalleyInv_not_in_torus, e8Exp_surjective _, compactE8_maximal_torus_conjugacy _⟩,
   ⟨e8SimpleRefl0_not_in_torus, e8Exp_surjective _, compactE8_maximal_torus_conjugacy _⟩⟩

/-- **Flagship Master Theorem (`E₈` Complex Root System, Connectedness, Exponential Surjectivity,
and Full-Group Maximal-Torus Conjugacy):** -/
theorem compact_e8_root_system_and_torus_conjugacy_master :
    (Module.finrank ℂ E8C = 248 ∧ Fintype.card e8CartanC.root = 240 ∧ e8PosBase.support.card = 8) ∧
    (weylRho e8PosBase = e8LatWt e8Rho) ∧
    IsConnected (Set.univ : Set CompactE8) ∧
    (∀ g : CompactE8, ∃ X : E8LieAlg, e8Exp X 1 = g) ∧
    (∀ g : CompactE8, ∃ (h : CompactE8) (θ : Fin 8 → ℝ), h * g * h⁻¹ = e8Torus θ) ∧
    (∀ g : CompactE8, ∃ (h : CompactE8) (θ : Fin 8 → ℝ),
      IsDominantE8Cartan (e8AngleFromCartan θ) ∧ h * g * h⁻¹ = e8Torus θ) ∧
    (∀ (f₁ f₂ : CompactE8 → ℂ),
      (∀ h g : CompactE8, f₁ (h * g * h⁻¹) = f₁ g) →
      (∀ h g : CompactE8, f₂ (h * g * h⁻¹) = f₂ g) →
      ((∀ g : CompactE8, f₁ g = f₂ g) ↔ (∀ θ : Fin 8 → ℝ, f₁ (e8Torus θ) = f₂ (e8Torus θ)))) ∧
    ((∀ θ : Fin 8 → ℝ, e8ChevalleyInv ≠ e8Torus θ) ∧
      (∀ θ : Fin 8 → ℝ, e8RootRefl (e8SimplePosRoot 0) ≠ e8Torus θ)) :=
  ⟨⟨finrank_E8C, card_e8CartanC_root, e8_complex_root_system_sanity.2.2.1⟩,
   weylRho_e8_eq, compactE8_isConnected, e8Exp_surjective, compactE8_maximal_torus_conjugacy,
   compactE8_maximal_torus_conjugacy_dominant,
   fun f₁ f₂ h₁ h₂ => compactE8_conj_invariant_eq_iff_torus f₁ f₂ h₁ h₂,
   ⟨e8ChevalleyInv_not_in_torus, e8SimpleRefl0_not_in_torus⟩⟩

end
end EverythingIsALie.CompactLie.E8Haar
