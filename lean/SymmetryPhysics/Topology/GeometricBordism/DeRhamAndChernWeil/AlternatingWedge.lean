/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Pointwise Wedge Product and Smooth Pullback of Alternating Maps

This file develops the algebraic and analytic foundations for continuous alternating `k`-forms
`E [⋀^Fin k]→L[ℝ] ℝ` on real normed spaces:

- `altDomCongr` and `altDomCongrCLM`: reindexing a `ContinuousAlternatingMap` along an index
  equivalence.
- `altWedge` and `altWedgeCLM`: the continuous bilinear exterior (wedge) product using the
  shuffle-sum convention (`AlternatingMap.domCoprod`), proved bilinear, compatible with linear
  pullbacks, graded-commutative (`altWedge_comm`), and associative up to index reindexing
  (`altWedge_assoc`).
- `contDiff_compContinuousLinearMap`, `contDiffOn_compContinuousLinearMap`, and
  `contDiffOn_altWedge`: `C^∞` smoothness of linear pullbacks and pointwise wedge products.
-/

noncomputable section

open Set Function
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

section PointwiseWedge

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Reindex the arguments of a continuous alternating map along `e : ι ≃ ι'`. -/
def altDomCongr {ι ι' : Type*} (e : ι ≃ ι') (f : E [⋀^ι]→L[ℝ] ℝ) : E [⋀^ι']→L[ℝ] ℝ where
  toContinuousMultilinearMap := f.toContinuousMultilinearMap.domDomCongr e
  map_eq_zero_of_eq' v i j hv hij :=
    f.map_eq_zero_of_eq (v ∘ e) (i := e.symm i) (j := e.symm j)
      (by simp [hv]) (fun h ↦ hij (e.symm.injective h))

@[simp] lemma altDomCongr_apply {ι ι' : Type*} (e : ι ≃ ι') (f : E [⋀^ι]→L[ℝ] ℝ) (v : ι' → E) :
    altDomCongr e f v = f (v ∘ e) := rfl

lemma altDomCongr_compContinuousLinearMap {ι ι' : Type*} (e : ι ≃ ι')
    (f : F [⋀^ι]→L[ℝ] ℝ) (L : E →L[ℝ] F) :
    (altDomCongr e f).compContinuousLinearMap L = altDomCongr e (f.compContinuousLinearMap L) := by ext v; rfl

/-- `altDomCongr` as a continuous linear map. -/
def altDomCongrCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') :
    (E [⋀^ι]→L[ℝ] ℝ) →L[ℝ] (E [⋀^ι']→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := altDomCongr e
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
    1 fun f ↦ by
      rw [one_mul]
      refine ContinuousAlternatingMap.opNorm_le_bound _ (norm_nonneg f) fun v ↦ ?_
      change ‖f (v ∘ e)‖ ≤ ‖f‖ * ∏ i' : ι', ‖v i'‖
      rw [← Fintype.prod_equiv e (fun i ↦ ‖v (e i)‖) (fun i' ↦ ‖v i'‖) fun _ ↦ rfl]
      exact f.le_opNorm (v ∘ e)

@[simp] lemma altDomCongrCLM_apply {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (f : E [⋀^ι]→L[ℝ] ℝ) : altDomCongrCLM E e f = altDomCongr e f := rfl

/-- Unbundled alternating wedge product on `AlternatingMap`, combining `AlternatingMap.domCoprod`,
multiplication `ℝ ⊗ ℝ →ₗ ℝ`, and `finSumFinEquiv`. -/
def altMapWedge {p q : ℕ} (α : E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E [⋀^Fin q]→ₗ[ℝ] ℝ) :
    E [⋀^Fin (p + q)]→ₗ[ℝ] ℝ :=
  ((LinearMap.mul' ℝ ℝ).compAlternatingMap (α.domCoprod β)).domDomCongr finSumFinEquiv

/-- Full-permutation formula: `p! * q! * (α ∧ β)(v)` equals the signed sum over all permutations
of `Fin p ⊕ Fin q`. -/
lemma factorial_mul_altMapWedge_apply {p q : ℕ}
    (α : E [⋀^Fin p]→ₗ[ℝ] ℝ) (β : E [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin (p + q) → E) :
    ((p.factorial * q.factorial : ℕ) : ℝ) * altMapWedge α β v =
      ∑ σ : Equiv.Perm (Fin p ⊕ Fin q),
        (Equiv.Perm.sign σ : ℤ) •
          (α (fun i ↦ v (finSumFinEquiv (σ (Sum.inl i)))) *
           β (fun j ↦ v (finSumFinEquiv (σ (Sum.inr j))))) := by
  have h := congrArg (fun m ↦ LinearMap.mul' ℝ ℝ (m (v ∘ finSumFinEquiv)))
    (MultilinearMap.domCoprod_alternization_eq α β)
  rw [Fintype.card_fin, Fintype.card_fin, AlternatingMap.smul_apply, map_nsmul, nsmul_eq_mul] at h
  change ((p.factorial * q.factorial : ℕ) : ℝ) *
      LinearMap.mul' ℝ ℝ (α.domCoprod β (v ∘ finSumFinEquiv)) = _
  rw [← h]
  simp only [MultilinearMap.alternatization_apply, map_sum, MultilinearMap.domDomCongr_apply,
    MultilinearMap.domCoprod_apply, AlternatingMap.coe_multilinearMap, Function.comp_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, LinearMap.mul'_apply]

private lemma norm_altMapWedge_le {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → E) :
    ‖altMapWedge α.toAlternatingMap β.toAlternatingMap v‖ ≤
      ((Nat.choose (p + q) p : ℝ) * ‖α‖ * ‖β‖) * ∏ i : Fin (p + q), ‖v i‖ := by
  have hne : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac := factorial_mul_altMapWedge_apply α.toAlternatingMap β.toAlternatingMap v
  have hinv : altMapWedge α.toAlternatingMap β.toAlternatingMap v =
      (((p.factorial * q.factorial : ℕ) : ℝ))⁻¹ *
        ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), (Equiv.Perm.sign σ : ℤ) •
          (α.toAlternatingMap (fun i ↦ v (finSumFinEquiv (σ (Sum.inl i)))) *
           β.toAlternatingMap (fun j ↦ v (finSumFinEquiv (σ (Sum.inr j))))) := by
    rw [← hfac, inv_mul_cancel_left₀ hne]
  rw [hinv, norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum : ‖∑ σ : Equiv.Perm (Fin p ⊕ Fin q), (Equiv.Perm.sign σ : ℤ) •
        (α.toAlternatingMap (fun i ↦ v (finSumFinEquiv (σ (Sum.inl i)))) *
         β.toAlternatingMap (fun j ↦ v (finSumFinEquiv (σ (Sum.inr j)))))‖ ≤
      ((p + q).factorial : ℝ) * (‖α‖ * ‖β‖ * ∏ i : Fin (p + q), ‖v i‖) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖α‖ * ‖β‖ * ∏ i : Fin (p + q), ‖v i‖)
      fun σ _ ↦ ?_).trans_eq (by simp [Fintype.card_perm, Fintype.card_sum, Fintype.card_fin]))
    rw [norm_isUnit_zsmul _ (Units.isUnit _), norm_mul]
    have hprod : (∏ i : Fin p, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
        (∏ j : Fin q, ‖v (finSumFinEquiv (σ (Sum.inr j)))‖) = ∏ i : Fin (p + q), ‖v i‖ := by
      rw [← Fintype.prod_sum_type (f := fun s : Fin p ⊕ Fin q ↦ ‖v (finSumFinEquiv (σ s))‖)]
      exact Fintype.prod_equiv (σ.trans finSumFinEquiv) _ _ fun _ ↦ rfl
    calc ‖α _‖ * ‖β _‖ ≤ (‖α‖ * ∏ i, ‖v (finSumFinEquiv (σ (Sum.inl i)))‖) *
          (‖β‖ * ∏ j, ‖v (finSumFinEquiv (σ (Sum.inr j)))‖) :=
        mul_le_mul (α.le_opNorm _) (β.le_opNorm _) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      _ = ‖α‖ * ‖β‖ * ∏ i, ‖v i‖ := by rw [← hprod]; ring
  have hchoose : (((p.factorial * q.factorial : ℕ) : ℝ))⁻¹ * ((p + q).factorial : ℝ) =
      (Nat.choose (p + q) p : ℝ) := by
    have hnat : (p + q).choose p * (p.factorial * q.factorial) = (p + q).factorial := by
      rw [← mul_assoc]; simpa [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    have hcast : ((Nat.choose (p + q) p : ℝ)) * ((p.factorial * q.factorial : ℕ) : ℝ) =
        ((p + q).factorial : ℝ) := by exact_mod_cast hnat
    rw [← hcast]; field_simp [hne]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by rw [← mul_assoc, hchoose]; ring)

/-- Continuous wedge product of two continuous alternating forms (shuffle-sum convention). -/
def altWedge {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    E [⋀^Fin (p + q)]→L[ℝ] ℝ :=
  (altMapWedge α.toAlternatingMap β.toAlternatingMap).mkContinuous
    ((Nat.choose (p + q) p : ℝ) * ‖α‖ * ‖β‖) (norm_altMapWedge_le α β)

@[simp] lemma altWedge_apply {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) : altWedge α β v = altMapWedge α.toAlternatingMap β.toAlternatingMap v := rfl

lemma norm_altWedge_le {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    ‖altWedge α β‖ ≤ (Nat.choose (p + q) p : ℝ) * ‖α‖ * ‖β‖ :=
  AlternatingMap.mkContinuous_norm_le _ (by positivity) _

lemma factorial_mul_altWedge_apply {p q : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin (p + q) → E) :
    ((p.factorial * q.factorial : ℕ) : ℝ) * altWedge α β v =
      ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), (Equiv.Perm.sign σ : ℤ) •
        (α (fun i ↦ v (finSumFinEquiv (σ (Sum.inl i)))) *
         β (fun j ↦ v (finSumFinEquiv (σ (Sum.inr j))))) :=
  factorial_mul_altMapWedge_apply α.toAlternatingMap β.toAlternatingMap v

lemma altWedge_add_left {p q : ℕ} (α₁ α₂ : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge (α₁ + α₂) β = altWedge α₁ β + altWedge α₂ β := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  simp only [ContinuousAlternatingMap.add_apply, mul_add, factorial_mul_altWedge_apply,
    add_mul, smul_add, Finset.sum_add_distrib]

lemma altWedge_add_right {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β₁ β₂ : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge α (β₁ + β₂) = altWedge α β₁ + altWedge α β₂ := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  simp only [ContinuousAlternatingMap.add_apply, mul_add, factorial_mul_altWedge_apply,
    smul_add, Finset.sum_add_distrib]

lemma altWedge_smul_left {p q : ℕ} (c : ℝ) (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge (c • α) β = c • altWedge α β := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm (((p.factorial * q.factorial : ℕ) : ℝ)) c, mul_assoc,
    factorial_mul_altWedge_apply, factorial_mul_altWedge_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring

lemma altWedge_smul_right {p q : ℕ} (c : ℝ) (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge α (c • β) = c • altWedge α β := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← mul_assoc,
    mul_comm (((p.factorial * q.factorial : ℕ) : ℝ)) c, mul_assoc,
    factorial_mul_altWedge_apply, factorial_mul_altWedge_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul]; ring

lemma altWedge_zero_left {p q : ℕ} (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge (0 : E [⋀^Fin p]→L[ℝ] ℝ) β = 0 := by simpa using altWedge_smul_left (0 : ℝ) (0 : E [⋀^Fin p]→L[ℝ] ℝ) β

lemma altWedge_zero_right {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) :
    altWedge α (0 : E [⋀^Fin q]→L[ℝ] ℝ) = 0 := by simpa using altWedge_smul_right (0 : ℝ) α (0 : E [⋀^Fin q]→L[ℝ] ℝ)

/-- Bundled continuous bilinear map `(α, β) ↦ altWedge α β`. -/
def altWedgeCLM (p q : ℕ) :
    (E [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin (p + q)]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous₂
    { toFun := fun α ↦
        { toFun := fun β ↦ altWedge α β
          map_add' := altWedge_add_right α
          map_smul' := fun c β ↦ altWedge_smul_right c α β }
      map_add' := fun α₁ α₂ ↦ by ext β v; exact congrArg (· v) (altWedge_add_left α₁ α₂ β)
      map_smul' := fun c α ↦ by ext β v; exact congrArg (· v) (altWedge_smul_left c α β) }
    (Nat.choose (p + q) p : ℝ)
    fun α β ↦ by simpa [mul_assoc] using norm_altWedge_le α β

@[simp] lemma altWedgeCLM_apply {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedgeCLM p q α β = altWedge α β := rfl

lemma altWedge_compContinuousLinearMap {p q : ℕ} (L : E →L[ℝ] F)
    (α : F [⋀^Fin p]→L[ℝ] ℝ) (β : F [⋀^Fin q]→L[ℝ] ℝ) :
    (altWedge α β).compContinuousLinearMap L =
      altWedge (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    factorial_mul_altWedge_apply, Function.comp_def]

lemma altWedge_constOfIsEmpty_left {q : ℕ} (c : ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) β =
      c • altDomCongr (finCongr (Nat.zero_add q).symm) β := by
  ext v; apply mul_left_cancel₀ (by positivity : ((Nat.factorial 0 * q.factorial : ℕ) : ℝ) ≠ 0)
  rw [factorial_mul_altWedge_apply]
  let e₀ : Fin 0 ⊕ Fin q ≃ Fin q := Equiv.emptySum (Fin 0) (Fin q)
  rw [← Equiv.sum_comp (Equiv.permCongr e₀.symm)]
  simp only [Nat.factorial_zero, one_mul, ContinuousAlternatingMap.constOfIsEmpty_apply,
    ContinuousAlternatingMap.smul_apply, altDomCongr_apply, smul_eq_mul]
  have hbody : ∀ τ : Equiv.Perm (Fin q),
      (Equiv.Perm.sign (Equiv.permCongr e₀.symm τ) : ℤ) •
          (c * β (fun j ↦ v (finSumFinEquiv (Equiv.permCongr e₀.symm τ (Sum.inr j))))) =
        c * β (v ∘ finCongr (Nat.zero_add q).symm) := fun τ ↦ by
    rw [Equiv.Perm.sign_permCongr]
    have harg : (fun j ↦ v (finSumFinEquiv (Equiv.permCongr e₀.symm τ (Sum.inr j)))) =
        (v ∘ finCongr (Nat.zero_add q).symm) ∘ τ := by
      ext j; simp [e₀, Equiv.permCongr_apply, finSumFinEquiv_apply_right]
    have hperm := β.toAlternatingMap.map_congr_perm (v ∘ finCongr (Nat.zero_add q).symm) τ
    rw [harg]
    change (Equiv.Perm.sign τ : ℤ) • (c * β.toAlternatingMap ((v ∘ _) ∘ τ)) =
      c * β.toAlternatingMap (v ∘ _)
    rw [hperm]; simp only [zsmul_eq_mul, Units.smul_def]; ring
  simp_rw [hbody, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

private lemma finRotate_pow_val {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    (((finRotate n) ^ k) i : ℕ) = (i + k) % n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases m with _ | m
  · simp [Nat.mod_one]
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    split_ifs with h
    · have hmod : ((i : ℕ) + k) % (m + 2) = m + 1 := ih.symm.trans (by rw [h]; simp [Fin.last])
      have h1 : ((i : ℕ) + (k + 1)) % (m + 2) = 0 := by
        rw [← Nat.add_assoc, Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : 1 < m + 2), Nat.mod_self]
      simp [h1]
    · have hne : ((finRotate (m + 2) ^ k) i : ℕ) + 1 < m + 2 := by
        have hlt := ((finRotate (m + 2) ^ k) i).isLt
        have hne' : ((finRotate (m + 2) ^ k) i : ℕ) ≠ m + 1 := fun heq ↦
          h (Fin.ext (by simp [Fin.last, heq]))
        omega
      rw [ih] at hne ⊢
      have h2 : ((i : ℕ) + (k + 1)) % (m + 2) = (((i : ℕ) + k) % (m + 2) + 1) % (m + 2) := by
        rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m + 2)]
      exact (Nat.mod_eq_of_lt hne).symm.trans h2.symm

private lemma sign_finSumFin_comm (p q : ℕ) :
    Equiv.Perm.sign ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin p) (Fin q))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm q p)))) = (-1 : ℤˣ) ^ (p * q) := by
  set π : Equiv.Perm (Fin (p + q)) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin p) (Fin q))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm q p)))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · suffices π = 1 by rw [this]; simp
    ext x; simp only [π, Equiv.trans_apply, Equiv.sumComm_apply, finCongr_apply, Fin.val_cast,
      Equiv.Perm.one_apply]
    rcases h : finSumFinEquiv.symm x with a | b
    · exact a.elim0
    · rw [show x = finSumFinEquiv (Sum.inr b) by rw [← h, Equiv.apply_symm_apply]]
      simp [finSumFinEquiv_apply_right]; rfl
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · suffices π = 1 by rw [this]; simp
    ext x; simp only [π, Equiv.trans_apply, Equiv.sumComm_apply, finCongr_apply, Fin.val_cast,
      Equiv.Perm.one_apply]
    rcases h : finSumFinEquiv.symm x with a | b
    · rw [show x = finSumFinEquiv (Sum.inl a) by rw [← h, Equiv.apply_symm_apply]]
      simp [finSumFinEquiv_apply_right]; rfl
    · exact b.elim0
  have hrot : π = (finRotate (p + q)) ^ q := by
    ext x; rw [finRotate_pow_val (by omega) q x]
    by_cases hx : (x : ℕ) < p
    · rw [show x = Fin.castAdd q ⟨x, hx⟩ by ext; rfl]
      simp only [π, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply,
        Sum.swap_inl, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
        Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show x = Fin.natAdd p ⟨x - p, by omega⟩ by ext; dsimp; omega]
      simp only [π, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply,
        Sum.swap_inr, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
        Fin.val_natAdd]
      rw [show p + ((x : ℕ) - p) + q = ((x : ℕ) - p) + (p + q) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [hrot, map_pow, sign_finRotate, ← pow_mul]
  obtain ⟨m, hm⟩ : Even ((q - 1) * q) := by
    rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(k + k - 1) * k, by ring⟩
    · exact ⟨k * (2 * k + 1), by simp; ring⟩
  rw [show (p + q - 1) * q = p * q + 2 * m by
    have : (p + q - 1) * q = p * q + (q - 1) * q := by rw [← Nat.add_mul]; congr 1; omega
    omega, pow_add, pow_mul]; simp

/-- Graded commutativity of the pointwise wedge product:
`α ∧ β = (-1)^(p * q) • altDomCongr (finCongr (Nat.add_comm q p)) (β ∧ α)`. -/
lemma altWedge_comm {p q : ℕ} (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) :
    altWedge α β =
      (-1 : ℝ) ^ (p * q) • altDomCongr (finCongr (Nat.add_comm q p)) (altWedge β α) := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0)
  rw [factorial_mul_altWedge_apply]
  simp only [ContinuousAlternatingMap.smul_apply, altDomCongr_apply, smul_eq_mul]
  rw [show ((p.factorial * q.factorial : ℕ) : ℝ) * ((-1 : ℝ) ^ (p * q) *
      altWedge β α (v ∘ finCongr (Nat.add_comm q p))) = (-1 : ℝ) ^ (p * q) *
        (((q.factorial * p.factorial : ℕ) : ℝ) * altWedge β α (v ∘ finCongr (Nat.add_comm q p)))
      by push_cast; ring, factorial_mul_altWedge_apply]
  let c : Fin q ⊕ Fin p ≃ Fin p ⊕ Fin q := Equiv.sumComm (Fin q) (Fin p)
  let π : Equiv.Perm (Fin p ⊕ Fin q) :=
    c.symm.trans (finSumFinEquiv.trans ((finCongr (Nat.add_comm q p)).trans finSumFinEquiv.symm))
  let Φ : Equiv.Perm (Fin q ⊕ Fin p) ≃ Equiv.Perm (Fin p ⊕ Fin q) :=
    (Equiv.permCongr c).trans (Equiv.mulLeft π)
  rw [← Equiv.sum_comp Φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hπ_sign : Equiv.Perm.sign π = (-1 : ℤˣ) ^ (p * q) := by
    rw [← Equiv.Perm.sign_permCongr (finSumFinEquiv (m := p) (n := q)) π]
    convert sign_finSumFin_comm p q using 2; ext x; simp [π, c, Equiv.permCongr_apply]
  have hsign : (Equiv.Perm.sign (Φ τ) : ℤ) = (-1 : ℤ) ^ (p * q) * (Equiv.Perm.sign τ : ℤ) := by
    have : Equiv.Perm.sign (Φ τ) = (-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign τ := by
      simp [Φ, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, hπ_sign]
    rw [this]; push_cast; ring
  have harg_l : ∀ i : Fin p, finSumFinEquiv ((Φ τ) (Sum.inl i)) =
      finCongr (Nat.add_comm q p) (finSumFinEquiv (τ (Sum.inr i))) := fun i ↦ by
    simp [Φ, π, c, Equiv.permCongr_apply]
  have harg_r : ∀ j : Fin q, finSumFinEquiv ((Φ τ) (Sum.inr j)) =
      finCongr (Nat.add_comm q p) (finSumFinEquiv (τ (Sum.inl j))) := fun j ↦ by
    simp [Φ, π, c, Equiv.permCongr_apply]
  simp only [hsign, harg_l, harg_r, zsmul_eq_mul, Function.comp_apply]; push_cast; ring

private lemma triple_altWedge_left {p q r : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (γ : E [⋀^Fin r]→L[ℝ] ℝ)
    (v : Fin (p + q + r) → E) :
    ((p.factorial * q.factorial * r.factorial : ℕ) : ℝ) * altWedge (altWedge α β) γ v =
      ∑ σ : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r), (Equiv.Perm.sign σ : ℤ) •
        (α (fun i ↦ v (finSumFinEquiv (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin r))
            (σ (Sum.inl (Sum.inl i)))))) *
         β (fun j ↦ v (finSumFinEquiv (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin r))
            (σ (Sum.inl (Sum.inr j)))))) *
         γ (fun k ↦ v (finSumFinEquiv (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin r))
            (σ (Sum.inr k)))))) := by
  let eL := Equiv.sumCongr (finSumFinEquiv (m := p) (n := q)) (Equiv.refl (Fin r))
  apply mul_left_cancel₀ (by positivity : (((p + q).factorial : ℕ) : ℝ) ≠ 0)
  rw [show (((p + q).factorial : ℕ) : ℝ) * (((p.factorial * q.factorial * r.factorial : ℕ) : ℝ) *
      altWedge (altWedge α β) γ v) = ((p.factorial * q.factorial : ℕ) : ℝ) *
        ((((p + q).factorial * r.factorial : ℕ) : ℝ) * altWedge (altWedge α β) γ v) by push_cast; ring,
    factorial_mul_altWedge_apply, ← Equiv.sum_comp (Equiv.permCongr eL), Finset.mul_sum]
  let term (σ : Equiv.Perm ((Fin p ⊕ Fin q) ⊕ Fin r)) : ℝ := (Equiv.Perm.sign σ : ℤ) •
      (α (fun i ↦ v (finSumFinEquiv (eL (σ (Sum.inl (Sum.inl i)))))) *
       β (fun j ↦ v (finSumFinEquiv (eL (σ (Sum.inl (Sum.inr j)))))) *
       γ (fun k ↦ v (finSumFinEquiv (eL (σ (Sum.inr k))))))
  have hexp : ∀ σ, ((p.factorial * q.factorial : ℕ) : ℝ) *
      ((Equiv.Perm.sign (Equiv.permCongr eL σ) : ℤ) •
        (altWedge α β (fun a ↦ v (finSumFinEquiv (Equiv.permCongr eL σ (Sum.inl a)))) *
         γ (fun k ↦ v (finSumFinEquiv (Equiv.permCongr eL σ (Sum.inr k)))))) =
      ∑ ρ : Equiv.Perm (Fin p ⊕ Fin q), term (σ * Equiv.Perm.sumCongr ρ 1) := fun σ ↦ by
    rw [Equiv.Perm.sign_permCongr, zsmul_eq_mul, ← mul_assoc,
      mul_comm (((p.factorial * q.factorial : ℕ) : ℝ)), mul_assoc, ← mul_assoc _ (altWedge α β _),
      factorial_mul_altWedge_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [term, Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, map_one, mul_one,
      Units.val_mul, Int.cast_mul, zsmul_eq_mul, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.Perm.one_apply, Equiv.permCongr_apply, eL,
      Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ ρ : Equiv.Perm (Fin p ⊕ Fin q),
      ∑ σ, term (σ * Equiv.Perm.sumCongr ρ 1) = ∑ σ, term σ := fun ρ ↦
    Equiv.sum_comp (Equiv.mulRight (Equiv.Perm.sumCongr ρ (1 : Equiv.Perm (Fin r)))) term
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
    Fintype.card_fin, nsmul_eq_mul]; rfl

private lemma triple_altWedge_right {p q r : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (γ : E [⋀^Fin r]→L[ℝ] ℝ)
    (v : Fin (p + (q + r)) → E) :
    ((p.factorial * q.factorial * r.factorial : ℕ) : ℝ) * altWedge α (altWedge β γ) v =
      ∑ σ : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r)), (Equiv.Perm.sign σ : ℤ) •
        (α (fun i ↦ v (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv
            (σ (Sum.inl i))))) *
         β (fun j ↦ v (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv
            (σ (Sum.inr (Sum.inl j)))))) *
         γ (fun k ↦ v (finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv
            (σ (Sum.inr (Sum.inr k))))))) := by
  let eR := Equiv.sumCongr (Equiv.refl (Fin p)) (finSumFinEquiv (m := q) (n := r))
  apply mul_left_cancel₀ (by positivity : (((q + r).factorial : ℕ) : ℝ) ≠ 0)
  rw [show (((q + r).factorial : ℕ) : ℝ) * (((p.factorial * q.factorial * r.factorial : ℕ) : ℝ) *
      altWedge α (altWedge β γ) v) = ((q.factorial * r.factorial : ℕ) : ℝ) *
        (((p.factorial * (q + r).factorial : ℕ) : ℝ) * altWedge α (altWedge β γ) v) by push_cast; ring,
    factorial_mul_altWedge_apply, ← Equiv.sum_comp (Equiv.permCongr eR), Finset.mul_sum]
  let term (σ : Equiv.Perm (Fin p ⊕ (Fin q ⊕ Fin r))) : ℝ := (Equiv.Perm.sign σ : ℤ) •
      (α (fun i ↦ v (finSumFinEquiv (eR (σ (Sum.inl i))))) *
       β (fun j ↦ v (finSumFinEquiv (eR (σ (Sum.inr (Sum.inl j)))))) *
       γ (fun k ↦ v (finSumFinEquiv (eR (σ (Sum.inr (Sum.inr k)))))))
  have hexp : ∀ σ, ((q.factorial * r.factorial : ℕ) : ℝ) *
      ((Equiv.Perm.sign (Equiv.permCongr eR σ) : ℤ) •
        (α (fun i ↦ v (finSumFinEquiv (Equiv.permCongr eR σ (Sum.inl i)))) *
         altWedge β γ (fun b ↦ v (finSumFinEquiv (Equiv.permCongr eR σ (Sum.inr b)))))) =
      ∑ ρ : Equiv.Perm (Fin q ⊕ Fin r), term (σ * Equiv.Perm.sumCongr 1 ρ) := fun σ ↦ by
    rw [Equiv.Perm.sign_permCongr, zsmul_eq_mul, ← mul_assoc,
      mul_comm (((q.factorial * r.factorial : ℕ) : ℝ)), mul_assoc,
      show ((q.factorial * r.factorial : ℕ) : ℝ) * (α _ * altWedge β γ _) =
        α _ * (((q.factorial * r.factorial : ℕ) : ℝ) * altWedge β γ _) by ring,
      factorial_mul_altWedge_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [term, Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, map_one, one_mul,
      Units.val_mul, Int.cast_mul, zsmul_eq_mul, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, Equiv.Perm.one_apply, Equiv.permCongr_apply, eR,
      Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner : ∀ ρ : Equiv.Perm (Fin q ⊕ Fin r),
      ∑ σ, term (σ * Equiv.Perm.sumCongr 1 ρ) = ∑ σ, term σ := fun ρ ↦
    Equiv.sum_comp (Equiv.mulRight (Equiv.Perm.sumCongr (1 : Equiv.Perm (Fin p)) ρ)) term
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_sum,
    Fintype.card_fin, nsmul_eq_mul]; rfl

/-- Associativity of the pointwise wedge product up to `finCongr (Nat.add_assoc p q r)`. -/
lemma altWedge_assoc {p q r : ℕ}
    (α : E [⋀^Fin p]→L[ℝ] ℝ) (β : E [⋀^Fin q]→L[ℝ] ℝ) (γ : E [⋀^Fin r]→L[ℝ] ℝ) :
    altDomCongr (finCongr (Nat.add_assoc p q r)) (altWedge (altWedge α β) γ) =
      altWedge α (altWedge β γ) := by
  ext v; apply mul_left_cancel₀ (by positivity : ((p.factorial * q.factorial * r.factorial : ℕ) : ℝ) ≠ 0)
  simp only [altDomCongr_apply]
  rw [triple_altWedge_left, triple_altWedge_right]
  let a : (Fin p ⊕ Fin q) ⊕ Fin r ≃ Fin p ⊕ (Fin q ⊕ Fin r) := Equiv.sumAssoc (Fin p) (Fin q) (Fin r)
  rw [← Equiv.sum_comp (Equiv.permCongr a.symm)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Equiv.Perm.sign_permCongr]
  have hidx : ∀ s : Fin p ⊕ (Fin q ⊕ Fin r),
      finCongr (Nat.add_assoc p q r)
          (finSumFinEquiv (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin r)) (a.symm s))) =
        finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv s) := fun s ↦ by
    rcases s with i | (j | k)
    · ext; simp [a, finSumFinEquiv_apply_left]
    · ext; simp [a, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    · ext; simp [a, finSumFinEquiv_apply_right, Nat.add_assoc]
  simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_symm]
  have h1 : ∀ i : Fin p, a (Sum.inl (Sum.inl i)) = Sum.inl i := fun _ ↦ rfl
  have h2 : ∀ j : Fin q, a (Sum.inl (Sum.inr j)) = Sum.inr (Sum.inl j) := fun _ ↦ rfl
  have h3 : ∀ k : Fin r, a (Sum.inr k) = Sum.inr (Sum.inr k) := fun _ ↦ rfl
  simp_rw [h1, h2, h3, hidx]

end PointwiseWedge

/-! ### 2. Smoothness of Pullbacks and Wedge Products -/

section SmoothPullback

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Normalized alternatization map from continuous multilinear maps to continuous alternating maps,
giving a continuous linear left inverse to `toContinuousMultilinearMap`. -/
def alternatizeMultilinearCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ) :=
  let aux : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℝ →ₗ[ℝ] (E [⋀^Fin k]→ₗ[ℝ] ℝ) :=
    { toFun := fun m ↦ (k.factorial : ℝ)⁻¹ • MultilinearMap.alternatization m.toMultilinearMap
      map_add' := fun m₁ m₂ ↦ by ext v; simp [MultilinearMap.alternatization_apply, smul_add]
      map_smul' := fun c m ↦ by
        ext v
        simp only [RingHom.id_apply, MultilinearMap.alternatization_apply,
          AlternatingMap.smul_apply, MultilinearMap.domDomCongr_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        change (k.factorial : ℝ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) • (c * m (v ∘ σ))) =
          c * ((k.factorial : ℝ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) • m (v ∘ σ)))
        simp only [zsmul_eq_mul]; ring }
  AlternatingMap.mkContinuousLinear aux 1 fun m v ↦ by
    change ‖(k.factorial : ℝ)⁻¹ • MultilinearMap.alternatization m.toMultilinearMap v‖ ≤
      1 * ‖m‖ * ∏ i : Fin k, ‖v i‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
    have hsum : ‖MultilinearMap.alternatization m.toMultilinearMap v‖ ≤
        (k.factorial : ℝ) * (‖m‖ * ∏ i : Fin k, ‖v i‖) := by
      rw [MultilinearMap.alternatization_apply]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖m‖ * ∏ i : Fin k, ‖v i‖)
        fun σ _ ↦ ?_).trans_eq (by simp [Fintype.card_perm, Fintype.card_fin]))
      rw [Units.smul_def, norm_isUnit_zsmul _ (Units.isUnit _),
        ← Fintype.prod_equiv σ (fun i ↦ ‖v (σ i)‖) (fun i ↦ ‖v i‖) fun _ ↦ rfl]
      exact m.le_opNorm (v ∘ σ)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel_left₀ (by positivity) _)

lemma alternatizeMultilinearCLM_toContinuousMultilinearMap {k : ℕ} (α : E [⋀^Fin k]→L[ℝ] ℝ) :
    alternatizeMultilinearCLM E k α.toContinuousMultilinearMap = α := by
  ext v
  change (k.factorial : ℝ)⁻¹ *
    (MultilinearMap.alternatization α.toAlternatingMap.toMultilinearMap v) = α v
  rw [AlternatingMap.coe_alternatization, Fintype.card_fin, AlternatingMap.smul_apply,
    nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (k.factorial : ℝ) ≠ 0)]; rfl

private lemma contDiff_postCompCLM (k : ℕ) {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ContDiff ℝ ∞
      (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) (G →L[ℝ] H)) × (F →L[ℝ] G) ↦
        (ContinuousLinearMap.compL ℝ F G H).flip p.2 |>.compContinuousMultilinearMap p.1) := by
  have hb : IsBoundedBilinearMap ℝ
      (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ F) (G →L[ℝ] H)) × (F →L[ℝ] G) ↦
        (ContinuousLinearMap.compL ℝ F G H).flip p.2 |>.compContinuousMultilinearMap p.1) :=
    { add_left := fun m₁ m₂ L ↦ by ext v w; rfl
      smul_left := fun c m L ↦ by ext v w; rfl
      add_right := fun m L₁ L₂ ↦ by ext v w; simp
      smul_right := fun c m L ↦ by ext v w; simp
      bound := ⟨1, zero_lt_one, fun m L ↦ by
        rw [one_mul]
        refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg m) (norm_nonneg L)) fun v ↦ ?_
        change ‖(m v).comp L‖ ≤ ‖m‖ * ‖L‖ * ∏ i : Fin k, ‖v i‖
        calc
          ‖(m v).comp L‖ ≤ ‖m v‖ * ‖L‖ := (m v).opNorm_comp_le L
          _ ≤ (‖m‖ * ∏ i : Fin k, ‖v i‖) * ‖L‖ := mul_le_mul_of_nonneg_right (m.le_opNorm v) (norm_nonneg L)
          _ = ‖m‖ * ‖L‖ * ∏ i : Fin k, ‖v i‖ := by ring⟩ }
  exact hb.contDiff

private lemma contDiff_compCLM_multilinear.{uF, uG} {F : Type uF} {G : Type uG}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] :
    ∀ (k : ℕ) {H : Type uG} [NormedAddCommGroup H] [NormedSpace ℝ H],
      ContDiff ℝ ∞
        (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ G) H) × (F →L[ℝ] G) ↦
          p.1.compContinuousLinearMap (fun _ : Fin k ↦ p.2))
  | 0, H, _, _ => by
    let T := ContinuousMultilinearMap.compContinuousLinearMapL (𝕜 := ℝ)
      (E := fun _ : Fin 0 ↦ F) (E₁ := fun _ : Fin 0 ↦ G) (F := H) (fun _ : Fin 0 ↦ 0)
    have hEq : (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ G) H) × (F →L[ℝ] G) ↦
        p.1.compContinuousLinearMap (fun _ : Fin 0 ↦ p.2)) = fun p ↦ T p.1 := by
      funext p; apply ContinuousMultilinearMap.ext; intro v
      change p.1 (fun i ↦ p.2 (v i)) = p.1 (fun i ↦ (0 : F →L[ℝ] G) (v i))
      congr 1; funext i; exact i.elim0
    rw [hEq]; exact T.contDiff.comp contDiff_fst
  | k + 1, H, _, _ => by
    let eG := (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (k + 1) ↦ G) H).toContinuousLinearEquiv.toContinuousLinearMap
    let eF := (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (k + 1) ↦ F) H).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : ContDiff ℝ ∞ (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ G) H) × (F →L[ℝ] G) ↦
        (eG p.1).compContinuousLinearMap (fun _ : Fin k ↦ p.2)) :=
      (contDiff_compCLM_multilinear k (H := G →L[ℝ] H)).comp ((eG.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    have h2 : ContDiff ℝ ∞ (fun p : (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) ↦ G) H) × (F →L[ℝ] G) ↦
        ((ContinuousLinearMap.compL ℝ F G H).flip p.2).compContinuousMultilinearMap
          ((eG p.1).compContinuousLinearMap (fun _ : Fin k ↦ p.2))) :=
      (contDiff_postCompCLM (F := F) (G := G) (H := H) k).comp (h1.prodMk contDiff_snd)
    have h3 := eF.contDiff.comp h2
    convert h3 using 1
    funext p; apply ContinuousMultilinearMap.ext; intro v
    change p.1 (fun i ↦ p.2 (v i)) =
      p.1 (Fin.snoc (fun i : Fin k ↦ p.2 (v i.castSucc)) (p.2 (v (Fin.last k))))
    congr 1; funext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Pullback `(α, L) ↦ α.compContinuousLinearMap L` is `C^∞`. -/
lemma contDiff_compContinuousLinearMap.{uF, uG} {F : Type uF} {G : Type uG}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ} :
    ContDiff ℝ ∞
      (fun p : (G [⋀^Fin k]→L[ℝ] ℝ) × (F →L[ℝ] G) ↦ p.1.compContinuousLinearMap p.2) := by
  let up : ℝ →L[ℝ] ULift.{uG} ℝ :=
    { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, cont := continuous_uliftUp }
  let down : ULift.{uG} ℝ →L[ℝ] ℝ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, cont := continuous_uliftDown }
  let liftM := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ G) ℝ (ULift.{uG} ℝ) up
  let unliftM := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k ↦ F) (ULift.{uG} ℝ) ℝ down
  have h1 : ContDiff ℝ ∞ (fun p : (G [⋀^Fin k]→L[ℝ] ℝ) × (F →L[ℝ] G) ↦
      unliftM ((liftM p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k ↦ p.2))) := by
    simpa [Function.comp_def] using
      unliftM.contDiff.comp ((contDiff_compCLM_multilinear (F := F) (G := G) k (H := ULift.{uG} ℝ)).comp
        ((liftM.contDiff.comp ((ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ)
          (E := G) (F := ℝ) (ι := Fin k)).toContinuousLinearMap.contDiff.comp contDiff_fst)).prodMk contDiff_snd))
  convert (alternatizeMultilinearCLM F k).contDiff.comp h1 using 1
  funext p
  have heq : unliftM ((liftM p.1.toContinuousMultilinearMap).compContinuousLinearMap (fun _ : Fin k ↦ p.2)) =
      (p.1.compContinuousLinearMap p.2).toContinuousMultilinearMap := by
    apply ContinuousMultilinearMap.ext; intro v; rfl
  simp only [Function.comp_apply, heq, alternatizeMultilinearCLM_toContinuousMultilinearMap]

lemma contDiffOn_compContinuousLinearMap {k : ℕ} {s : Set E}
    {f : E → G [⋀^Fin k]→L[ℝ] ℝ} {L : E → F →L[ℝ] G}
    (hf : ContDiffOn ℝ ∞ f s) (hL : ContDiffOn ℝ ∞ L s) :
    ContDiffOn ℝ ∞ (fun x ↦ (f x).compContinuousLinearMap (L x)) s :=
  contDiff_compContinuousLinearMap.comp_contDiffOn (hf.prodMk hL)

lemma contDiffOn_altWedge {p q : ℕ} {s : Set E}
    {α : E → F [⋀^Fin p]→L[ℝ] ℝ} {β : E → F [⋀^Fin q]→L[ℝ] ℝ}
    (hα : ContDiffOn ℝ ∞ α s) (hβ : ContDiffOn ℝ ∞ β s) :
    ContDiffOn ℝ ∞ (fun x ↦ altWedge (α x) (β x)) s := by
  simpa [Function.comp_def] using ((altWedgeCLM (E := F) p q).contDiff.comp_contDiffOn hα).clm_apply hβ

end SmoothPullback

end SymmetryPhysics.Topology.GeometricBordism
