/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.DifferentialForms

/-!
# Exterior Derivative and de Rham Cohomology

This file develops the exterior derivative on Euclidean domains and smooth manifolds, proves its
axioms (`d² = 0`, graded Leibniz rule, and naturality under pullbacks), and constructs de Rham
cohomology `DeRhamCohomology I M k` as a contravariant functor with cup/wedge product.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open scoped Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Euclidean Exterior Derivative and Graded Leibniz Rule -/

section EuclideanExtDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev euclidExtDeriv {k : ℕ} (η : E → E [⋀^Fin k]→L[ℝ] ℝ) (s : Set E) (x : E) :
    E [⋀^Fin (k + 1)]→L[ℝ] ℝ := _root_.extDerivWithin η s x

private lemma minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top

/-- `d(dη) = 0` on Euclidean subsets with `UniqueDiffOn` at points of `s ∩ closure (interior s)`. -/
theorem euclidExtDeriv_euclidExtDeriv {k : ℕ} {η : E → E [⋀^Fin k]→L[ℝ] ℝ} {s : Set E} {x : E}
    (hη : ContDiffWithinAt ℝ ∞ η s x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ closure (interior s)) (h'x : x ∈ s) :
    euclidExtDeriv (euclidExtDeriv η s) s x = 0 :=
  extDerivWithin_extDerivWithin_apply hη minSmoothness_two_le_infty hs hx h'x

/-- Pullback naturality of the Euclidean exterior derivative. -/
theorem euclidExtDeriv_pullback {k : ℕ} {η : F → F [⋀^Fin k]→L[ℝ] ℝ} {f : E → F} {s : Set E} {t : Set F} {x : E}
    (hη : DifferentiableWithinAt ℝ η t (f x)) (hf : ContDiffWithinAt ℝ ∞ f s x) (hs : UniqueDiffOn ℝ s)
    (hxc : x ∈ closure (interior s)) (hxs : x ∈ s) (hst : MapsTo f s t) :
    euclidExtDeriv (fun z ↦ (η (f z)).compContinuousLinearMap (fderivWithin ℝ f s z)) s x =
      (euclidExtDeriv η t (f x)).compContinuousLinearMap (fderivWithin ℝ f s x) :=
  extDerivWithin_pullback hη hf minSmoothness_two_le_infty hs hxc hxs hst

lemma fderivWithin_eq_of_nhdsWithin_eq {f : E → F} {s t : Set E} {x : E}
    (h : 𝓝[s] x = 𝓝[t] x) (ht : UniqueDiffWithinAt ℝ t x) : fderivWithin ℝ f s x = fderivWithin ℝ f t x := by
  by_cases hd : DifferentiableWithinAt ℝ f s x
  · exact ((show HasFDerivWithinAt f (fderivWithin ℝ f s x) t x by simpa only [HasFDerivWithinAt, h] using hd.hasFDerivWithinAt).fderivWithin ht).symm
  · have hd' : ¬ DifferentiableWithinAt ℝ f t x := fun ⟨f', hf'⟩ ↦ hd ⟨f', by simpa only [HasFDerivWithinAt, ← h] using hf'⟩
    rw [fderivWithin_zero_of_not_differentiableWithinAt hd, fderivWithin_zero_of_not_differentiableWithinAt hd']

lemma euclidExtDeriv_eq_of_nhdsWithin_eq {k : ℕ} {η : E → E [⋀^Fin k]→L[ℝ] ℝ} {s t : Set E} {x : E}
    (h : 𝓝[s] x = 𝓝[t] x) (ht : UniqueDiffWithinAt ℝ t x) : euclidExtDeriv η s x = euclidExtDeriv η t x := by
  simp only [euclidExtDeriv, extDerivWithin, fderivWithin_eq_of_nhdsWithin_eq h ht]

private lemma cycleRange_symm_succ {n : ℕ} (j : Fin (n + 1)) (k : Fin n) : (Fin.cycleRange j).symm k.succ = j.succAbove k := by
  refine (Fin.cycleRange j).symm_apply_eq.mpr ?_
  by_cases h : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.cycleRange_of_lt h]; ext; simp
  · have hge : j ≤ k.castSucc := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.cycleRange_of_gt (lt_of_le_of_lt hge (Fin.castSucc_lt_succ (i := k)))]

private def permSplitEquiv (n : ℕ) : Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := (Fin.cycleRange p.1).symm * Equiv.Perm.decomposeFin.symm (0, p.2)
  invFun τ := (τ 0, (Equiv.Perm.decomposeFin ((Fin.cycleRange (τ 0)) * τ)).2)
  left_inv := fun ⟨i, σ⟩ ↦ by
    have h0 : ((Fin.cycleRange i).symm * Equiv.Perm.decomposeFin.symm (0, σ)) 0 = i := by simp [Equiv.Perm.mul_apply]
    refine Prod.ext h0 ?_
    have hmul : Fin.cycleRange i * ((Fin.cycleRange i).symm * Equiv.Perm.decomposeFin.symm (0, σ)) =
        Equiv.Perm.decomposeFin.symm (0, σ) := by ext a; simp [Equiv.Perm.mul_apply]
    simp only [h0, hmul, Equiv.apply_symm_apply]
  right_inv τ := by
    have hfst : (Equiv.Perm.decomposeFin (Fin.cycleRange (τ 0) * τ)).1 = 0 := by simp [Equiv.Perm.decomposeFin, Equiv.Perm.mul_apply]
    show (Fin.cycleRange (τ 0)).symm * Equiv.Perm.decomposeFin.symm _ = τ
    rw [show (0, (Equiv.Perm.decomposeFin (Fin.cycleRange (τ 0) * τ)).2) =
      Equiv.Perm.decomposeFin (Fin.cycleRange (τ 0) * τ) from Prod.ext hfst.symm rfl, Equiv.symm_apply_apply]
    ext a; simp [Equiv.Perm.mul_apply]

private lemma euclidExtDeriv_altWedge_const_right {p q : ℕ}
    {α : E → E [⋀^Fin p]→L[ℝ] ℝ} (β₀ : E [⋀^Fin q]→L[ℝ] ℝ) {s : Set E} {x : E}
    (hα : DifferentiableWithinAt ℝ α s x) (hs : UniqueDiffWithinAt ℝ s x) :
    euclidExtDeriv (fun y ↦ altWedge (α y) β₀) s x =
      altDomCongr (finCongr (by omega : p + 1 + q = p + q + 1)) (altWedge (euclidExtDeriv α s x) β₀) := by
  ext v
  apply mul_left_cancel₀ (show ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0 by positivity)
  apply mul_left_cancel₀ (show (((p + 1 : ℕ) : ℝ)) ≠ 0 by positivity)
  have hdiff_w : DifferentiableWithinAt ℝ (fun y ↦ altWedge (α y) β₀) s x :=
    ((altWedgeCLM (E := E) p q).flip β₀).differentiableAt.comp_differentiableWithinAt x hα
  rw [extDerivWithin_apply hdiff_w hs, Finset.mul_sum,
    show ((p + 1 : ℕ) : ℝ) * (((p.factorial * q.factorial : ℕ) : ℝ) *
        altDomCongr (finCongr (by omega : p + 1 + q = p + q + 1)) (altWedge (euclidExtDeriv α s x) β₀) v) =
      (((p + 1).factorial * q.factorial : ℕ) : ℝ) *
        altWedge (euclidExtDeriv α s x) β₀ (v ∘ finCongr (by omega : p + 1 + q = p + q + 1)) by
      simp only [altDomCongr_apply, Nat.factorial_succ]; push_cast; ring, factorial_mul_altWedge_apply]
  let e1 : Fin (p + 1) ⊕ Fin q ≃ Fin (p + q + 1) := (finSumFinEquiv (m := p + 1) (n := q)).trans (finCongr (by omega))
  change ((p + 1 : ℕ) : ℝ) * _ = ∑ τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q), (Equiv.Perm.sign τ : ℤ) •
    (euclidExtDeriv α s x (fun i ↦ v (e1 (τ (Sum.inl i)))) * β₀ (fun j ↦ v (e1 (τ (Sum.inr j)))))
  rw [show (∑ τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q), (Equiv.Perm.sign τ : ℤ) •
        (euclidExtDeriv α s x (fun i ↦ v (e1 (τ (Sum.inl i)))) * β₀ (fun j ↦ v (e1 (τ (Sum.inr j)))))) =
      ∑ j : Fin (p + 1), ∑ τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q), (Equiv.Perm.sign τ : ℤ) •
        ((-1 : ℝ) ^ (j : ℕ) * (fderivWithin ℝ (fun y ↦ α y (j.removeNth (fun i ↦ v (e1 (τ (Sum.inl i)))))) s x
          (v (e1 (τ (Sum.inl j)))) * β₀ (fun k ↦ v (e1 (τ (Sum.inr k)))))) by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [extDerivWithin_apply hα hs, Finset.sum_mul, zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring]
  have hj_eq : ∀ j : Fin (p + 1),
      ∑ τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q), (Equiv.Perm.sign τ : ℤ) • ((-1 : ℝ) ^ (j : ℕ) *
        (fderivWithin ℝ (fun y ↦ α y (j.removeNth (fun i ↦ v (e1 (τ (Sum.inl i)))))) s x
          (v (e1 (τ (Sum.inl j)))) * β₀ (fun k ↦ v (e1 (τ (Sum.inr k)))))) =
      ∑ τ : Equiv.Perm (Fin (p + 1) ⊕ Fin q), (Equiv.Perm.sign τ : ℤ) •
        (fderivWithin ℝ (fun y ↦ α y (fun i : Fin p ↦ v (e1 (τ (Sum.inl i.succ))))) s x
          (v (e1 (τ (Sum.inl 0)))) * β₀ (fun k ↦ v (e1 (τ (Sum.inr k))))) := fun j ↦ by
    let ρ : Equiv.Perm (Fin (p + 1) ⊕ Fin q) := Equiv.Perm.sumCongr (Fin.cycleRange j) 1
    rw [← Equiv.sum_comp (Equiv.mulRight ρ)]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsign : ((Equiv.Perm.sign (τ * ρ) : ℤ) : ℝ) * (-1 : ℝ) ^ (j : ℕ) = (Equiv.Perm.sign τ : ℤ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr, map_one, mul_one, Fin.sign_cycleRange]; push_cast
      rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    have hrem : j.removeNth (fun i ↦ v (e1 ((τ * ρ) (Sum.inl i)))) = fun i : Fin p ↦ v (e1 (τ (Sum.inl i.succ))) := by
      ext i; simp only [Fin.removeNth, ρ, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl]
      rw [← cycleRange_symm_succ j i, Equiv.apply_symm_apply]
    have hmr : (Equiv.mulRight ρ) τ = τ * ρ := rfl
    rw [hmr, zsmul_eq_mul, zsmul_eq_mul, hrem,
      show (τ * ρ) (Sum.inl j) = τ (Sum.inl 0) by simp [ρ, Equiv.Perm.mul_apply],
      show (fun k : Fin q ↦ v (e1 ((τ * ρ) (Sum.inr k)))) = fun k ↦ v (e1 (τ (Sum.inr k))) by
        funext k; simp [ρ, Equiv.Perm.mul_apply], ← mul_assoc, hsign]
  simp_rw [hj_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; congr 1
  have hLHS_exp : ∀ i : Fin (p + q + 1),
      ((p.factorial * q.factorial : ℕ) : ℝ) *
        ((-1 : ℤ) ^ (i : ℕ) • fderivWithin ℝ (fun y ↦ altWedge (α y) β₀ (i.removeNth v)) s x (v i)) =
      ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), ((-1 : ℝ) ^ (i : ℕ) * (Equiv.Perm.sign σ : ℤ)) *
        (fderivWithin ℝ (fun y ↦ α y (fun a ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inl a))))) s x (v i) *
         β₀ (fun b ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inr b))))) := fun i ↦ by
    have hfun : (fun y ↦ ((p.factorial * q.factorial : ℕ) : ℝ) * altWedge (α y) β₀ (i.removeNth v)) =
        fun y ↦ ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (α y (fun a ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inl a)))) *
           β₀ (fun b ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inr b))))) := funext fun y ↦ by
      rw [factorial_mul_altWedge_apply]; exact Finset.sum_congr rfl fun σ _ ↦ zsmul_eq_mul _ _
    have hfd_sc : fderivWithin ℝ (fun y ↦ ((p.factorial * q.factorial : ℕ) : ℝ) *
        altWedge (α y) β₀ (i.removeNth v)) s x (v i) =
        ((p.factorial * q.factorial : ℕ) : ℝ) * fderivWithin ℝ (fun y ↦ altWedge (α y) β₀ (i.removeNth v)) s x (v i) := by
      rw [fderivWithin_const_mul hs (hdiff_w.continuousAlternatingMap_apply_const (i.removeNth v))]; rfl
    have hfd_sum : fderivWithin ℝ (fun y ↦ ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (α y (fun a ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inl a)))) *
         β₀ (fun b ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inr b)))))) s x (v i) =
        ∑ σ : Equiv.Perm (Fin p ⊕ Fin q), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (fderivWithin ℝ (fun y ↦ α y (fun a ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inl a))))) s x (v i) *
           β₀ (fun b ↦ i.removeNth v (finSumFinEquiv (σ (Sum.inr b))))) := by
      rw [fderivWithin_fun_sum hs (fun σ _ ↦ ((hα.continuousAlternatingMap_apply_const _).mul_const _).const_mul _),
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [fderivWithin_const_mul hs ((hα.continuousAlternatingMap_apply_const _).mul_const _),
        fderivWithin_mul_const hs (hα.continuousAlternatingMap_apply_const _)]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [zsmul_eq_mul, ← mul_assoc, mul_comm (((p.factorial * q.factorial : ℕ) : ℝ)), mul_assoc,
      ← hfd_sc, hfun, hfd_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by push_cast; ring
  simp_rw [hLHS_exp]; rw [← Fintype.sum_prod_type']
  let Φ : Fin (p + q + 1) × Equiv.Perm (Fin p ⊕ Fin q) ≃ Equiv.Perm (Fin (p + 1) ⊕ Fin q) :=
    ((Equiv.refl (Fin (p + q + 1))).prodCongr (Equiv.permCongr finSumFinEquiv)).trans
      ((permSplitEquiv (p + q)).trans (Equiv.permCongr e1.symm))
  rw [← Equiv.sum_comp Φ]; refine Finset.sum_congr rfl fun ⟨i, σ⟩ _ ↦ ?_
  have he1_0 : e1 (Sum.inl 0) = 0 := by ext; simp [e1, finSumFinEquiv_apply_left]
  have he1_l : ∀ a : Fin p, e1 (Sum.inl a.succ) = (finSumFinEquiv (Sum.inl a)).succ := fun a ↦ by ext; simp [e1, finSumFinEquiv_apply_left]
  have he1_r : ∀ b : Fin q, e1 (Sum.inr b) = (finSumFinEquiv (Sum.inr b)).succ := fun b ↦ by ext; simp [e1, finSumFinEquiv_apply_right]; omega
  have hsign : (Equiv.Perm.sign (Φ (i, σ)) : ℤ) = (-1 : ℤ) ^ (i : ℕ) * (Equiv.Perm.sign σ : ℤ) := by
    simp [Φ, permSplitEquiv, Equiv.Perm.sign_mul, Equiv.Perm.decomposeFin.symm_sign]
  have h0 : e1 (Φ (i, σ) (Sum.inl 0)) = i := by simp [Φ, Equiv.permCongr_apply, he1_0, permSplitEquiv, Equiv.Perm.mul_apply]
  have hinl : ∀ a : Fin p, e1 (Φ (i, σ) (Sum.inl a.succ)) = i.succAbove (finSumFinEquiv (σ (Sum.inl a))) := fun a ↦ by
    simp [Φ, Equiv.permCongr_apply, he1_l, permSplitEquiv, Equiv.Perm.mul_apply]
  have hinr : ∀ b : Fin q, e1 (Φ (i, σ) (Sum.inr b)) = i.succAbove (finSumFinEquiv (σ (Sum.inr b))) := fun b ↦ by
    simp [Φ, Equiv.permCongr_apply, he1_r, permSplitEquiv, Equiv.Perm.mul_apply]
  simp only [hsign, h0, hinl, hinr, zsmul_eq_mul, Fin.removeNth]; push_cast; rfl

/-- Graded Leibniz rule for the Euclidean exterior derivative:
`d(α ∧ β) = dα ∧ β + (-1)^p • α ∧ dβ`. -/
theorem euclidExtDeriv_wedge {p q : ℕ}
    {α : E → E [⋀^Fin p]→L[ℝ] ℝ} {β : E → E [⋀^Fin q]→L[ℝ] ℝ} {s : Set E} {x : E}
    (hα : DifferentiableWithinAt ℝ α s x) (hβ : DifferentiableWithinAt ℝ β s x)
    (hs : UniqueDiffWithinAt ℝ s x) :
    euclidExtDeriv (fun y ↦ altWedge (α y) (β y)) s x =
      altDomCongr (finCongr (by omega : p + 1 + q = p + q + 1)) (altWedge (euclidExtDeriv α s x) (β x)) +
      (-1 : ℝ) ^ p • altWedge (α x) (euclidExtDeriv β s x) := by
  have hB : IsBoundedBilinearMap ℝ (fun ab : (E [⋀^Fin p]→L[ℝ] ℝ) × (E [⋀^Fin q]→L[ℝ] ℝ) ↦ altWedge ab.1 ab.2) :=
    (altWedgeCLM (E := E) p q).isBoundedBilinearMap
  have hbil := (hB.hasFDerivAt (α x, β x)).comp_hasFDerivWithinAt x (hα.hasFDerivWithinAt.prodMk hβ.hasFDerivWithinAt)
  have hL := ((altWedgeCLM (E := E) p q).flip (β x)).hasFDerivAt.comp_hasFDerivWithinAt x hα.hasFDerivWithinAt
  have hR := (altWedgeCLM (E := E) p q (α x)).hasFDerivAt.comp_hasFDerivWithinAt x hβ.hasFDerivWithinAt
  have hfd_eq : fderivWithin ℝ (fun y ↦ altWedge (α y) (β y)) s x =
      fderivWithin ℝ (fun y ↦ altWedge (α y) (β x)) s x + fderivWithin ℝ (fun y ↦ altWedge (α x) (β y)) s x := by
    change fderivWithin ℝ ((fun ab : (E [⋀^Fin p]→L[ℝ] ℝ) × (E [⋀^Fin q]→L[ℝ] ℝ) ↦ altWedge ab.1 ab.2) ∘ fun y ↦ (α y, β y)) s x =
      fderivWithin ℝ (⇑((altWedgeCLM (E := E) p q).flip (β x)) ∘ α) s x + fderivWithin ℝ (⇑(altWedgeCLM (E := E) p q (α x)) ∘ β) s x
    rw [hbil.fderivWithin hs, hL.fderivWithin hs, hR.fderivWithin hs]; ext w v; simp [IsBoundedBilinearMap.deriv, add_comm]
  have hsplit : euclidExtDeriv (fun y ↦ altWedge (α y) (β y)) s x =
      euclidExtDeriv (fun y ↦ altWedge (α y) (β x)) s x + euclidExtDeriv (fun y ↦ altWedge (α x) (β y)) s x := by
    simp only [euclidExtDeriv, extDerivWithin, hfd_eq, ContinuousAlternatingMap.alternatizeUncurryFin_add]
  rw [hsplit, euclidExtDeriv_altWedge_const_right (β x) hα hs]; congr 1
  have hdom_d : ∀ (ψ : E → E [⋀^Fin (q + p)]→L[ℝ] ℝ), DifferentiableWithinAt ℝ ψ s x →
      euclidExtDeriv (fun y ↦ altDomCongrCLM E (finCongr (Nat.add_comm q p)) (ψ y)) s x =
        altDomCongr (finCongr (by omega : q + p + 1 = p + q + 1)) (euclidExtDeriv ψ s x) := by
    intro ψ hψ; ext v
    rw [extDerivWithin_apply ((altDomCongrCLM E _).differentiableAt.comp_differentiableWithinAt x hψ) hs,
      altDomCongr_apply, extDerivWithin_apply hψ hs]
    let e := finCongr (by omega : q + p + 1 = p + q + 1); rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrem : (e i).removeNth v ∘ finCongr (Nat.add_comm q p) = i.removeNth (v ∘ e) := by
      ext j; simp only [Fin.removeNth, Function.comp_apply, e, finCongr_apply]
      congr 1; ext; by_cases h : (j : ℕ) < (i : ℕ) <;> simp [Fin.succAbove, Fin.lt_def, h]
    simp only [altDomCongrCLM_apply, altDomCongr_apply, hrem, Function.comp_apply]; rfl
  rw [show (fun y ↦ altWedge (α x) (β y)) = fun y ↦ (-1 : ℝ) ^ (p * q) •
      altDomCongrCLM E (finCongr (Nat.add_comm q p)) (altWedge (β y) (α x)) from funext fun y ↦ altWedge_comm _ _]
  unfold euclidExtDeriv; rw [extDerivWithin_fun_smul _ _ hs]
  change (-1 : ℝ) ^ (p * q) • euclidExtDeriv _ s x = _
  have hdiff_r : DifferentiableWithinAt ℝ (fun y ↦ altWedge (β y) (α x)) s x :=
    ((altWedgeCLM (E := E) q p).flip (α x)).differentiableAt.comp_differentiableWithinAt x hβ
  rw [hdom_d _ hdiff_r, euclidExtDeriv_altWedge_const_right (α x) hβ hs]; ext v
  have h3 := congrArg (· (v ∘ finCongr (by omega : q + 1 + p = p + q + 1))) (altWedge_comm (euclidExtDeriv β s x) (α x))
  simp only [ContinuousAlternatingMap.smul_apply, altDomCongr_apply, smul_eq_mul] at h3 ⊢
  rw [show (v ∘ finCongr (by omega : q + p + 1 = p + q + 1)) ∘ finCongr (by omega : q + 1 + p = q + p + 1) =
      v ∘ finCongr (by omega : q + 1 + p = p + q + 1) from rfl, h3,
    show (v ∘ finCongr (by omega : q + 1 + p = p + q + 1)) ∘ finCongr (Nat.add_comm p (q + 1)) = v by
      ext i; simp [Function.comp_apply], ← mul_assoc, ← pow_add,
    show p * q + (q + 1) * p = p + 2 * (p * q) by ring, pow_add, pow_mul]; norm_num

end EuclideanExtDeriv

/-! ### 2. Manifold Exterior Derivative -/

section ManifoldExtDeriv

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private lemma nhdsWithin_eq_range_of_mem {s : Set E} {y : E}
    (hs_sub : s ⊆ Set.range I) (hs_nhds : s ∈ 𝓝[Set.range I] y) : 𝓝[s] y = 𝓝[Set.range I] y := by
  rw [← inter_eq_left.mpr hs_sub]; exact nhdsWithin_inter_of_mem hs_nhds
private lemma mem_closure_interior_of_mem_nhdsWithin_range {s : Set E} {y : E}
    (hy : y ∈ Set.range I) (hs_nhds : s ∈ 𝓝[Set.range I] y) : y ∈ closure (interior s) := by
  have hcl := I.range_subset_closure_interior hy
  rw [mem_closure_iff_nhds] at hcl ⊢; intro o ho
  obtain ⟨u, hu, hyu, hu_sub⟩ := mem_nhdsWithin.mp hs_nhds
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := hcl (o ∩ u) (Filter.inter_mem ho (hu.mem_nhds hyu))
  exact ⟨z, hz1, interior_maximal (fun w hw ↦ hu_sub ⟨hw.1, interior_subset hw.2⟩) (hu.inter isOpen_interior) ⟨hz2, hz3⟩⟩
private lemma euclidExtDeriv_pullback_range {k : ℕ}
    {φ : E → E [⋀^Fin k]→L[ℝ] ℝ} {ψ : E' → E' [⋀^Fin k]→L[ℝ] ℝ} {F : E → E'} {s : Set E} {t : Set E'} {y : E}
    (hy : y ∈ s) (hs_sub : s ⊆ Set.range I) (hs_nhds : ∀ z ∈ s, s ∈ 𝓝[Set.range I] z)
    (ht_sub : t ⊆ Set.range J) (ht_nhds : t ∈ 𝓝[Set.range J] (F y))
    (hF_maps : MapsTo F s t) (hF_diff : ContDiffOn ℝ ∞ F s) (hψ_diff : DifferentiableWithinAt ℝ ψ t (F y))
    (heq : ∀ z ∈ s, φ z = (ψ (F z)).compContinuousLinearMap (fderivWithin ℝ F (Set.range I) z)) :
    euclidExtDeriv φ (Set.range I) y =
      (euclidExtDeriv ψ (Set.range J) (F y)).compContinuousLinearMap (fderivWithin ℝ F (Set.range I) y) := by
  have hs_uniq : UniqueDiffOn ℝ s := fun z hz ↦ (I.uniqueDiffOn _ (hs_sub hz)).mono_nhds (nhdsWithin_le_iff.mpr (hs_nhds z hz))
  have hpb := euclidExtDeriv_pullback hψ_diff (hF_diff y hy) hs_uniq
    (mem_closure_interior_of_mem_nhdsWithin_range (hs_sub hy) (hs_nhds y hy)) hy hF_maps
  have hev : φ =ᶠ[𝓝[s] y] fun z ↦ (ψ (F z)).compContinuousLinearMap (fderivWithin ℝ F s z) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [heq z hz, fderivWithin_eq_of_nhdsWithin_eq (nhdsWithin_eq_range_of_mem hs_sub (hs_nhds z hz)) (I.uniqueDiffOn _ (hs_sub hz))]
  rw [← euclidExtDeriv_eq_of_nhdsWithin_eq (nhdsWithin_eq_range_of_mem hs_sub (hs_nhds y hy)) (I.uniqueDiffOn _ (hs_sub hy))]
  unfold euclidExtDeriv; rw [hev.extDerivWithin_eq_of_mem hy]; change euclidExtDeriv _ s y = _
  rw [hpb, euclidExtDeriv_eq_of_nhdsWithin_eq (nhdsWithin_eq_range_of_mem ht_sub ht_nhds) (J.uniqueDiffOn _ (ht_sub (hF_maps hy))),
    fderivWithin_eq_of_nhdsWithin_eq (nhdsWithin_eq_range_of_mem hs_sub (hs_nhds y hy)) (I.uniqueDiffOn _ (hs_sub hy))]
private lemma contDiff_alternatizeUncurryFin (k : ℕ) :
    ContDiff ℝ ∞ (fun L : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ ↦ ContinuousAlternatingMap.alternatizeUncurryFin L) := by
  refine IsBoundedLinearMap.contDiff
    ⟨⟨ContinuousAlternatingMap.alternatizeUncurryFin_add, ContinuousAlternatingMap.alternatizeUncurryFin_smul⟩,
      (k + 1 : ℝ), by positivity, fun L ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  calc ‖∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • L (v i) (i.removeNth v)‖
      ≤ ∑ i : Fin (k + 1), ‖(-1 : ℤ) ^ (i : ℕ) • L (v i) (i.removeNth v)‖ := norm_sum_le _ _
    _ = ∑ i : Fin (k + 1), ‖L (v i) (i.removeNth v)‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [zsmul_eq_mul, norm_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    _ ≤ ∑ i : Fin (k + 1), ‖L‖ * ∏ j : Fin (k + 1), ‖v j‖ := Finset.sum_le_sum fun i _ ↦ by
        have h1 := (L (v i)).le_opNorm (i.removeNth v); have h2 := L.le_opNorm (v i)
        calc ‖L (v i) (i.removeNth v)‖ ≤ ‖L (v i)‖ * ∏ j, ‖i.removeNth v j‖ := h1
          _ ≤ (‖L‖ * ‖v i‖) * ∏ j, ‖i.removeNth v j‖ := by gcongr
          _ = ‖L‖ * (‖v i‖ * ∏ j : Fin k, ‖v (i.succAbove j)‖) := by rw [mul_assoc]; rfl
          _ = ‖L‖ * ∏ j, ‖v j‖ := by rw [Fin.prod_univ_succAbove (fun j ↦ ‖v j‖) i]
    _ = (k + 1 : ℝ) * ‖L‖ * ∏ j : Fin (k + 1), ‖v j‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
/-- Pointwise exterior derivative in the preferred chart at `x`. -/
def extDerivPointwise {k : ℕ} (η : DiffForm I M k) (x : M) : ContinuousAlternatingMap ℝ (TangentSpace I x) ℝ (Fin (k + 1)) :=
  (euclidExtDeriv (formInChart I η (chartAt H x)) (Set.range I) (extChartAt I x x)).compContinuousLinearMap
    (modelToTangent I x).symm.toContinuousLinearMap
lemma formInChart_extDerivPointwise {k : ℕ} (η : DiffForm I M k)
    {e : OpenPartialHomeomorph M H} (he : e ∈ maximalAtlas I ∞ M) {y : E} (hy : y ∈ (e.extend I).target) :
    formInChart I (extDerivPointwise η) e y = euclidExtDeriv (formInChart I η e) (Set.range I) y := by
  let x := (e.extend I).symm y; let e' := chartAt H x
  have he' : e' ∈ maximalAtlas I ∞ M := subset_maximalAtlas (chart_mem_atlas H x)
  let τ := I.extendCoordChange e e'
  have hy_src : y ∈ τ.source := ⟨hy, by rw [e'.extend_source]; exact mem_chart_source H x⟩
  have hτy : τ y = extChartAt I x x := rfl
  have hpb := euclidExtDeriv_pullback_range (I := I) (J := I)
    (φ := formInChart I η e) (ψ := formInChart I η e') (F := τ) (s := τ.source) (t := (e'.extend I).target) hy_src
    (fun _ hz ↦ e.extend_target_subset_range hz.1)
    (fun z hz ↦ (e.extend I).right_inv hz.1 ▸ I.extendCoordChange_source_mem_nhdsWithin'
      (by have := (e.extend I).map_target hz.1; rwa [e.extend_source] at this)
      (by have := hz.2; rwa [e'.extend_source] at this))
    (fun _ hz ↦ e'.extend_target_subset_range hz) (hτy ▸ extChartAt_target_mem_nhdsWithin x)
    (fun _ hz ↦ (e'.extend I).map_source hz.2) (I.contDiffOn_extendCoordChange he he')
    ((η.smooth_in_maximalAtlas he' (τ y) ((e'.extend I).map_source hy_src.2)).differentiableWithinAt (by simp))
    (fun _ hz ↦ formInChart_eq_of_chartChange I η he he' hz)
  have hcd' : (modelToTangent I x).symm.toContinuousLinearMap.comp (chartTangentDeriv I e y) = fderivWithin ℝ τ (Set.range I) y := by
    rw [chartTangentDeriv_comp_coordChange I he he' hy_src]; ext v
    have hsymm : (e'.extend I).symm (extChartAt I x x) = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
    change (modelToTangent I x).symm ((modelToTangent I x) ((modelToTangent I ((e'.extend I).symm (τ y))).symm
      (chartTangentDeriv I e' (τ y) (fderivWithin ℝ τ (Set.range I) y v)))) = _
    rw [hτy, hsymm, chartTangentDeriv_chartAt_self]
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  rw [hpb]; ext v
  have hv : (fun i ↦ (modelToTangent I x).symm (chartTangentDeriv I e y (v i))) =
      fun i ↦ fderivWithin ℝ τ (Set.range I) y (v i) := funext fun i ↦ congrArg (· (v i)) hcd'
  change (euclidExtDeriv (formInChart I η e') (Set.range I) (extChartAt I x x))
    (fun i ↦ (modelToTangent I x).symm (chartTangentDeriv I e y (v i))) =
    (euclidExtDeriv (formInChart I η e') (Set.range I) (τ y)) (fun i ↦ fderivWithin ℝ τ (Set.range I) y (v i))
  rw [hτy, hv]
/-- Exterior derivative `d : DiffForm I M k → DiffForm I M (k + 1)` on a smooth manifold. -/
def extDeriv {k : ℕ} (η : DiffForm I M k) : DiffForm I M (k + 1) where
  toFun := extDerivPointwise η
  smooth_in_chart e he := by
    have himg : (e.extend I) '' e.source = (e.extend I).target := by rw [← e.extend_source (I := I)]; exact (e.extend I).image_source_eq_target
    have hfd : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ (formInChart I η e) (Set.range I) y) (e.extend I).target := by
      rw [← himg]; exact contDiffOn_fderivWithin_range_of_open_image I e.open_source Subset.rfl (himg.symm ▸ η.smooth_in_chart e he)
    exact ((contDiff_alternatizeUncurryFin (E := E) k).comp_contDiffOn hfd).congr fun y hy ↦
      formInChart_extDerivPointwise η (subset_maximalAtlas he) hy

lemma formInChart_extDeriv {k : ℕ} (η : DiffForm I M k) {e : OpenPartialHomeomorph M H}
    (he : e ∈ maximalAtlas I ∞ M) {y : E} (hy : y ∈ (e.extend I).target) :
    formInChart I (extDeriv η) e y = euclidExtDeriv (formInChart I η e) (Set.range I) y :=
  formInChart_extDerivPointwise η he hy
lemma extDeriv_add {k : ℕ} (α β : DiffForm I M k) : extDeriv (α + β) = extDeriv α + extDeriv β := by
  ext x v
  have hadd := extDerivWithin_add (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    (((α.smooth_in_chart _ (chart_mem_atlas H x) _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x))
    (((β.smooth_in_chart _ (chart_mem_atlas H x) _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin x))
  rw [show formInChart I α (chartAt H x) + formInChart I β (chartAt H x) = formInChart I (α + β) (chartAt H x) by ext y w; rfl] at hadd
  exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) hadd
lemma extDeriv_smul {k : ℕ} (c : ℝ) (η : DiffForm I M k) : extDeriv (c • η) = c • extDeriv η := by
  ext x v
  have h := extDerivWithin_smul c (formInChart I η (chartAt H x)) (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
  rw [show c • formInChart I η (chartAt H x) = formInChart I (c • η) (chartAt H x) by ext y w; rfl] at h
  exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) h
lemma extDeriv_zero {k : ℕ} : extDeriv (0 : DiffForm I M k) = 0 := by simpa using extDeriv_smul (0 : ℝ) (0 : DiffForm I M k)
lemma extDeriv_castDegree {k₁ k₂ : ℕ} (h : k₁ = k₂) (η : DiffForm I M k₁) :
    extDeriv (DiffForm.castDegree h η) = DiffForm.castDegree (congrArg (· + 1) h) (extDeriv η) := by
  subst h; have hc : ∀ {n : ℕ} (α : DiffForm I M n), DiffForm.castDegree rfl α = α := fun α ↦ by ext x v; rfl
  rw [hc, hc]
/-- `d² = 0` on smooth manifolds. -/
theorem extDeriv_extDeriv {k : ℕ} (η : DiffForm I M k) : extDeriv (extDeriv η) = 0 := by
  ext x v
  have he : chartAt H x ∈ maximalAtlas I ∞ M := subset_maximalAtlas (chart_mem_atlas H x)
  have hnhds := extChartAt_target_mem_nhdsWithin (I := I) x
  have hev : formInChart I (extDeriv η) (chartAt H x) =ᶠ[𝓝[Set.range I] (extChartAt I x x)]
      euclidExtDeriv (formInChart I η (chartAt H x)) (Set.range I) := by
    filter_upwards [hnhds] with z hz; exact formInChart_extDeriv η he hz
  have hEq : euclidExtDeriv (formInChart I (extDeriv η) (chartAt H x)) (Set.range I) (extChartAt I x x) = 0 := by
    unfold euclidExtDeriv; rw [hev.extDerivWithin_eq_of_mem (extChartAt_target_subset_range x (mem_extChartAt_target x))]
    exact euclidExtDeriv_euclidExtDeriv ((η.smooth_in_maximalAtlas he _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin hnhds)
      I.uniqueDiffOn (I.range_subset_closure_interior (extChartAt_target_subset_range x (mem_extChartAt_target x)))
      (extChartAt_target_subset_range x (mem_extChartAt_target x))
  exact congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) hEq
/-- Graded Leibniz rule on smooth manifolds: `d(α ∧ β) = dα ∧ β + (-1)^p • α ∧ dβ`. -/
theorem extDeriv_wedge {p q : ℕ} (α : DiffForm I M p) (β : DiffForm I M q) :
    extDeriv (DiffForm.wedge α β) =
      DiffForm.castDegree (by omega : p + 1 + q = p + q + 1) (DiffForm.wedge (extDeriv α) β) +
      (-1 : ℝ) ^ p • DiffForm.wedge α (extDeriv β) := by
  ext x v
  have he : chartAt H x ∈ maximalAtlas I ∞ M := subset_maximalAtlas (chart_mem_atlas H x)
  have hnhds := extChartAt_target_mem_nhdsWithin (I := I) x
  have hleib := euclidExtDeriv_wedge
    (((α.smooth_in_maximalAtlas he _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hnhds)
    (((β.smooth_in_maximalAtlas he _ (mem_extChartAt_target x)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin hnhds)
    (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
  rw [show (fun y ↦ altWedge (formInChart I α (chartAt H x) y) (formInChart I β (chartAt H x) y)) =
    formInChart I (DiffForm.wedge α β) (chartAt H x) by funext y; exact (DiffForm.formInChart_wedge α β _ y).symm] at hleib
  have hcomp_id : ∀ {m : ℕ} (φ : E [⋀^Fin m]→L[ℝ] ℝ),
      (φ.compContinuousLinearMap (modelToTangent I x).symm.toContinuousLinearMap).compContinuousLinearMap
        (modelToTangent I x).toContinuousLinearMap = φ := fun φ ↦ by
    ext w; change φ (fun i ↦ (modelToTangent I x).symm ((modelToTangent I x) (w i))) = φ w
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  have h1 := congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) hleib
  simp only [extDeriv, extDerivPointwise, DiffForm.add_apply, DiffForm.smul_apply, DiffForm.castDegree_apply,
    DiffForm.wedge, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, altDomCongr_apply, formInChart_chartAt_self,
    hcomp_id, ContinuousLinearEquiv.coe_coe, Function.comp_def] at h1 ⊢
  exact h1
/-- Naturality of the exterior derivative under smooth pullbacks: `f^*(dη) = d(f^* η)`. -/
theorem pullbackForm_extDeriv {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k) :
    pullbackForm f hf (extDeriv η) = extDeriv (pullbackForm f hf η) := by
  ext x v
  have he₁ : chartAt H x ∈ maximalAtlas I ∞ M := subset_maximalAtlas (chart_mem_atlas H x)
  have he₂ : chartAt H' (f x) ∈ maximalAtlas J ∞ N := subset_maximalAtlas (chart_mem_atlas H' (f x))
  let U : Set M := (chartAt H x).source ∩ f ⁻¹' (chartAt H' (f x)).source
  have hU : IsOpen U := (chartAt H x).open_source.inter ((chartAt H' (f x)).open_source.preimage hf.continuous)
  have hxU : x ∈ U := ⟨mem_chart_source H x, mem_chart_source H' (f x)⟩
  let F : E → E' := (extChartAt J (f x)) ∘ f ∘ (extChartAt I x).symm
  have hFx : F (extChartAt I x x) = extChartAt J (f x) (f x) := by
    change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x x))) = _
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hpb := euclidExtDeriv_pullback_range (I := I) (J := J)
    (φ := formInChart I (pullbackForm f hf η) (chartAt H x)) (ψ := formInChart J η (chartAt H' (f x))) (F := F)
    (s := (extChartAt I x) '' U) (t := (extChartAt J (f x)).target) ⟨x, hxU, rfl⟩
    (by rintro _ ⟨w, hw, rfl⟩; exact extChartAt_target_subset_range x ((extChartAt I x).map_source (by rw [extChartAt_source]; exact hw.1)))
    (by rintro _ ⟨w, hw, rfl⟩; exact extend_image_mem_nhdsWithin I hU inter_subset_left hw)
    (fun _ hz ↦ extChartAt_target_subset_range (f x) hz) (hFx ▸ extChartAt_target_mem_nhdsWithin (f x))
    (by rintro _ ⟨w, hw, rfl⟩; change extChartAt J (f x) (f ((extChartAt I x).symm (extChartAt I x w))) ∈ _
        rw [(extChartAt I x).left_inv (by rw [extChartAt_source]; exact hw.1)]
        exact (extChartAt J (f x)).map_source (by rw [extChartAt_source]; exact hw.2))
    ((contMDiffOn_iff_of_mem_maximalAtlas' he₁ he₂ inter_subset_left (fun _ h ↦ h.2)).mp (hf.contMDiffOn (s := U)))
    (by rw [hFx]; exact (η.smooth_in_maximalAtlas he₂ _ (mem_extChartAt_target (f x))).differentiableWithinAt (by simp))
    (by rintro _ ⟨w, hw, rfl⟩
        exact formInChart_pullback_eq f hf η he₁ he₂ ((extChartAt I x).map_source (by rw [extChartAt_source]; exact hw.1))
          (by change f ((extChartAt I x).symm (extChartAt I x w)) ∈ _; rw [(extChartAt I x).left_inv (by rw [extChartAt_source]; exact hw.1)]; exact hw.2))
  have hxf : f (((chartAt H x).extend I).symm (extChartAt I x x)) ∈ (chartAt H' (f x)).source := by
    change f ((extChartAt I x).symm (extChartAt I x x)) ∈ _; rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]; exact hxU.2
  have hEq : formInChart I (extDeriv (pullbackForm f hf η)) (chartAt H x) (extChartAt I x x) =
      formInChart I (pullbackForm f hf (extDeriv η)) (chartAt H x) (extChartAt I x x) := by
    rw [formInChart_extDeriv _ he₁ (mem_extChartAt_target x), hpb,
      ← formInChart_extDeriv η he₂ (hFx ▸ mem_extChartAt_target (f x))]
    exact (formInChart_pullback_eq f hf (extDeriv η) he₁ he₂ (mem_extChartAt_target x) hxf).symm
  have hval := congrArg (· (fun i ↦ (modelToTangent I x).symm (v i))) hEq.symm
  simp only [formInChart_chartAt_self, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hval
  have hcomp : (⇑(modelToTangent I x).toContinuousLinearMap ∘ fun i ↦ (modelToTangent I x).symm (v i)) = v :=
    funext fun i ↦ (modelToTangent I x).apply_symm_apply (v i)
  rwa [hcomp] at hval
/-- Combined exterior derivative axioms on any smooth manifold. -/
theorem exteriorDerivative_axioms :
    (∀ (k : ℕ) (η : DiffForm I M k), extDeriv (extDeriv η) = 0) ∧
    (∀ (p q : ℕ) (α : DiffForm I M p) (β : DiffForm I M q),
      extDeriv (DiffForm.wedge α β) =
        DiffForm.castDegree (by omega : p + 1 + q = p + q + 1) (DiffForm.wedge (extDeriv α) β) +
        (-1 : ℝ) ^ p • DiffForm.wedge α (extDeriv β)) ∧
    (∀ (k : ℕ) (f : M → N) (hf : ContMDiff I J ∞ f) (η : DiffForm J N k),
      pullbackForm f hf (extDeriv η) = extDeriv (pullbackForm f hf η)) :=
  ⟨fun _ ↦ extDeriv_extDeriv, fun _ _ ↦ extDeriv_wedge, fun _ ↦ pullbackForm_extDeriv⟩
/-- Exterior derivative of `f • η` for a smooth scalar function `f`. -/
lemma extDeriv_smulFun {k : ℕ} (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (η : DiffForm I M k) :
    extDeriv (DiffForm.smulFun f η) =
      DiffForm.castDegree (by omega : 0 + 1 + k = k + 1) (DiffForm.wedge (extDeriv (DiffForm.ofSmoothFun f)) η) +
      DiffForm.smulFun f (extDeriv η) := by
  have hconst : ∀ {m : ℕ} (α : DiffForm I M m) (x : M) (w : Fin m → TangentSpace I x),
      DiffForm.castDegree (Nat.zero_add m) (DiffForm.wedge (DiffForm.ofSmoothFun f) α) x w = f x • α x w := by
    intro m α x w
    have h := congrArg (· (fun i : Fin (0 + m) ↦ (modelToTangent I x).symm (w (finCongr (Nat.zero_add m) i))))
      (altWedge_constOfIsEmpty_left (f x) ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap))
    have hc : (ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)).compContinuousLinearMap
        (modelToTangent I x).toContinuousLinearMap = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x) := by ext; rfl
    change altWedge ((ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (f x)).compContinuousLinearMap
        (modelToTangent I x).toContinuousLinearMap)
        ((α x).compContinuousLinearMap (modelToTangent I x).toContinuousLinearMap)
        (fun i ↦ (modelToTangent I x).symm (w (finCongr (Nat.zero_add m) i))) = f x • α x w
    rw [hc, h]; simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      altDomCongr_apply, Function.comp_def]; rfl
  rw [show DiffForm.smulFun f η = DiffForm.castDegree (Nat.zero_add k) (DiffForm.wedge (DiffForm.ofSmoothFun f) η) by
    ext x v; exact (hconst η x v).symm, extDeriv_castDegree, extDeriv_wedge]; ext x v
  have h1 := hconst (extDeriv η) x v
  simp only [DiffForm.castDegree_apply, DiffForm.add_apply, ContinuousAlternatingMap.add_apply,
    pow_zero, one_smul, Function.comp_def] at h1 ⊢
  change _ + _ = _ + f x • (extDeriv η x) v; rw [← h1]; congr 1

end ManifoldExtDeriv

/-! ### 3. De Rham Cohomology -/

section DeRham

variable {E H E' H' E'' H'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def extDerivLinearMap (k : ℕ) : DiffForm I M k →ₗ[ℝ] DiffForm I M (k + 1) where
  toFun := extDeriv; map_add' := extDeriv_add; map_smul' := extDeriv_smul
abbrev closedForms (k : ℕ) : Submodule ℝ (DiffForm I M k) := LinearMap.ker (extDerivLinearMap I M k)
private def extDerivToClosed (k : ℕ) : DiffForm I M k →ₗ[ℝ] closedForms I M (k + 1) where
  toFun η := ⟨extDeriv η, by simp [closedForms, extDerivLinearMap, extDeriv_extDeriv]⟩
  map_add' _ _ := Subtype.ext (extDeriv_add _ _)
  map_smul' c η := Subtype.ext (extDeriv_smul c η)
def exactForms : ∀ k : ℕ, Submodule ℝ (closedForms I M k)
  | 0 => ⊥
  | k + 1 => Submodule.map (extDerivToClosed I M k) ⊤
/-- The `k`-th de Rham cohomology group `H^k_{dR}(M) = ker(d_k) / im(d_{k-1})`. -/
abbrev DeRhamCohomology (k : ℕ) : Type _ := closedForms I M k ⧸ exactForms I M k
def deRhamMk {k : ℕ} (η : DiffForm I M k) (hη : extDeriv η = 0) : DeRhamCohomology I M k :=
  Submodule.Quotient.mk ⟨η, hη⟩
variable {I M}
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold K ∞ P]
lemma mem_exactForms_of_castDegree {k m : ℕ} (h : m + 1 = k) {η : closedForms I M k}
    (γ : DiffForm I M m) (hγ : DiffForm.castDegree h (extDeriv γ) = η.1) : η ∈ exactForms I M k := by
  subst h; rw [exactForms, Submodule.mem_map]; refine ⟨γ, trivial, Subtype.ext ?_⟩; rw [← hγ]; ext x v; rfl
/-- Contravariant pullback map `f^* : H^k_{dR}(N) →ₗ[ℝ] H^k_{dR}(M)`. -/
def deRhamPullback {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) : DeRhamCohomology J N k →ₗ[ℝ] DeRhamCohomology I M k :=
  Submodule.mapQ (exactForms J N k) (exactForms I M k)
    { toFun := fun η ↦ ⟨pullbackForm f hf η.1, by
        have hη : extDeriv η.1 = 0 := η.2; change extDeriv (pullbackForm f hf η.1) = 0
        rw [← pullbackForm_extDeriv f hf η.1, hη, pullbackForm_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (pullbackForm_add f hf _ _)
      map_smul' := fun c η ↦ Subtype.ext (pullbackForm_smul f hf c η.1) }
    (by cases k with
      | zero => intro x hx; rw [exactForms, Submodule.mem_bot] at hx; subst hx; simp
      | succ k =>
        intro x hx; rw [exactForms, Submodule.mem_map] at hx; rcases hx with ⟨α, _, rfl⟩
        rw [Submodule.mem_comap, exactForms, Submodule.mem_map]
        exact ⟨pullbackForm f hf α, trivial, Subtype.ext (pullbackForm_extDeriv f hf α).symm⟩)
theorem deRhamPullback_id {k : ℕ} :
    deRhamPullback (I := I) (J := I) (M := M) (N := M) id contMDiff_id (k := k) = LinearMap.id := by
  ext ⟨η, hη⟩; exact congrArg Submodule.Quotient.mk (Subtype.ext (pullbackForm_id η))
theorem deRhamPullback_comp {k : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P) (hg : ContMDiff J K ∞ g) :
    deRhamPullback (g ∘ f) (hg.comp hf) (k := k) = (deRhamPullback f hf).comp (deRhamPullback g hg) := by
  ext ⟨η, hη⟩; exact congrArg Submodule.Quotient.mk (Subtype.ext (pullbackForm_comp f hf g hg η))
private lemma wedge_closed {p q : ℕ} (α : closedForms I M p) (β : closedForms I M q) : extDeriv (DiffForm.wedge α.1 β.1) = 0 := by
  have hα : extDeriv α.1 = 0 := α.2; have hβ : extDeriv β.1 = 0 := β.2
  rw [extDeriv_wedge, hα, hβ, DiffForm.wedge_zero_left, DiffForm.wedge_zero_right, smul_zero, add_zero]; ext x v; rfl
private def deRhamWedgeAux {p q : ℕ} (α : closedForms I M p) : DeRhamCohomology I M q →ₗ[ℝ] DeRhamCohomology I M (p + q) :=
  Submodule.liftQ (exactForms I M q)
    { toFun := fun β ↦ deRhamMk I M (DiffForm.wedge α.1 β.1) (wedge_closed α β)
      map_add' := fun _ _ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.wedge_add_right _ _ _))
      map_smul' := fun _ _ ↦ congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.wedge_smul_right _ _ _)) }
    (by cases q with
      | zero => intro x hx; rw [exactForms, Submodule.mem_bot] at hx; subst hx; simp
      | succ q =>
        intro x hx; rw [exactForms, Submodule.mem_map] at hx; rcases hx with ⟨γ, _, hγ⟩
        have hγ' : extDeriv γ = x.1 := congrArg Subtype.val hγ; have hα : extDeriv α.1 = 0 := α.2
        rw [LinearMap.mem_ker]; change Submodule.Quotient.mk _ = (0 : DeRhamCohomology I M (p + (q + 1)))
        rw [Submodule.Quotient.mk_eq_zero]; dsimp only [exactForms]; rw [Submodule.mem_map]
        refine ⟨(-1 : ℝ) ^ p • DiffForm.wedge α.1 γ, trivial, Subtype.ext ?_⟩
        change extDeriv ((-1 : ℝ) ^ p • DiffForm.wedge α.1 γ) = DiffForm.wedge α.1 x.1
        rw [extDeriv_smul, extDeriv_wedge, hα, DiffForm.wedge_zero_left,
          show DiffForm.castDegree (by omega : p + 1 + q = p + q + 1) (0 : DiffForm I M (p + 1 + q)) = 0 by ext y v; rfl,
          zero_add, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num; rw [hγ'])
/-- Cup/wedge product on de Rham cohomology `H^p_{dR}(M) →ₗ[ℝ] H^q_{dR}(M) →ₗ[ℝ] H^{p+q}_{dR}(M)`. -/
def deRhamWedge {p q : ℕ} : DeRhamCohomology I M p →ₗ[ℝ] DeRhamCohomology I M q →ₗ[ℝ] DeRhamCohomology I M (p + q) :=
  Submodule.liftQ (exactForms I M p)
    { toFun := deRhamWedgeAux
      map_add' := fun _ _ ↦ by ext ⟨β, hβ⟩; exact congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.wedge_add_left _ _ _))
      map_smul' := fun _ _ ↦ by ext ⟨β, hβ⟩; exact congrArg Submodule.Quotient.mk (Subtype.ext (DiffForm.wedge_smul_left _ _ _)) }
    (by cases p with
      | zero => intro x hx; rw [exactForms, Submodule.mem_bot] at hx; subst hx; simp
      | succ p =>
        intro x hx; rw [exactForms, Submodule.mem_map] at hx; rcases hx with ⟨γ, _, hγ⟩
        have hγ' : extDeriv γ = x.1 := congrArg Subtype.val hγ
        rw [LinearMap.mem_ker]; ext ⟨β, hβ⟩; have hβ' : extDeriv β = 0 := hβ
        change Submodule.Quotient.mk _ = (0 : DeRhamCohomology I M (p + 1 + q)); rw [Submodule.Quotient.mk_eq_zero]
        refine mem_exactForms_of_castDegree (by omega : p + q + 1 = p + 1 + q) (DiffForm.wedge γ β) ?_
        change DiffForm.castDegree _ (extDeriv (DiffForm.wedge γ β)) = DiffForm.wedge x.1 β
        rw [extDeriv_wedge, hβ', DiffForm.wedge_zero_right, smul_zero, add_zero, hγ']
        ext y v; simp only [DiffForm.castDegree_apply]; congr 1)

end DeRham

/-! ### 4. Concrete Sanity Check on `ℝ²` -/

section SanityCheck
private def r2CoordFun (i : Fin 2) : C^∞⟮𝓡 2, EuclideanSpace ℝ (Fin 2); 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x ↦ x i, (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff⟩
/-- On `ℝ²`, `d(x₀ · dx₁) ≠ 0` and `d(d(x₀ · dx₁)) = 0`. -/
theorem extDeriv_r2_sanity :
    let α : DiffForm (𝓡 2) (EuclideanSpace ℝ (Fin 2)) 1 := DiffForm.smulFun (r2CoordFun 0) (coordOneForm (n := 2) 1)
    extDeriv α ≠ 0 ∧ extDeriv (extDeriv α) = 0 := by
  intro α; refine ⟨fun hzero ↦ ?_, extDeriv_extDeriv α⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let dx₁ : EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
      ((ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap)
  have hf : formInChart (𝓡 2) α (chartAt _ (0 : EuclideanSpace ℝ (Fin 2))) = fun x ↦ x 0 • dx₁ := funext fun x ↦ by
    rw [show formInChart (𝓡 2) α (chartAt _ (0 : EuclideanSpace ℝ (Fin 2))) x =
        (α x).compContinuousLinearMap (modelToTangent (𝓡 2) x).toContinuousLinearMap from formInChart_chartAt_self (𝓡 2) α x]
    ext v; simp only [α, DiffForm.smulFun, coordOneForm, DiffForm.ofEuclidean, r2CoordFun, dx₁,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.smul_apply, ContinuousLinearEquiv.coe_coe]; rfl
  have hdiff : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 • dx₁) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.smul (differentiableAt_const _)
  have hcalc : (extDeriv α) 0 ![e₀, e₁] = 1 := by
    change euclidExtDeriv (formInChart (𝓡 2) α (chartAt _ 0)) (Set.range (𝓡 2)) 0 ![e₀, e₁] = 1
    rw [hf, show Set.range (𝓡 2) = Set.univ by ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z, rfl⟩⟩,
      extDerivWithin_apply hdiff.differentiableWithinAt uniqueDiffWithinAt_univ, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Matrix.cons_val_zero, Matrix.cons_val_one]
    change fderivWithin ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 • dx₁) (fun _ ↦ e₁)) Set.univ 0 e₀ +
      -(fderivWithin ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 • dx₁) (fun _ ↦ e₀)) Set.univ 0 e₁) = 1
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 • dx₁) (fun _ ↦ e₁)) =
        fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y by funext y; simp [dx₁, e₁],
      show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 • dx₁) (fun _ ↦ e₀)) = 0 by funext y; simp [dx₁, e₀],
      fderivWithin_univ, fderivWithin_univ, ContinuousLinearMap.fderiv]; simp [e₀]
  exact one_ne_zero (hcalc.symm.trans (congrArg (fun η ↦ η 0 ![e₀, e₁]) hzero))
end SanityCheck
end SymmetryPhysics.Topology.GeometricBordism
