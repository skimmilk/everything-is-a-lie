/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.StrictLocalityWLC4D

/-!
# Shared Antiunitary CPT Operator & Multi-Field Joint WLC for Relatively Local Fields

Proves the shared-CPT pillar of the 4D Borchers Equivalence Class Theorem:

1. **`borchers_shared_cpt_on_borchers`:**
   If `φ` is local and cyclic (`Even ρ₁.parity ↔ Even ρ₂.parity`) and `ψ` is relatively local to
   `φ`, then the unique antiunitary CPT operator `Θ` of `φ` ALSO transforms `ψ` by the exact CPT
   rule on every Borchers word vector of `φ`.
2. **`borchers_shared_cpt_joint_system`:**
   By adjoint induction on word length using `field_adj_inner` and `cptSpinorMatrix_star_eq`, `Θ`
   satisfies `IsCPTOperatorOn4D` on the full joint direct-sum system `φ ⊕ ψ`, so by Jost's converse
   (`cpt_implies_wlc_4d`) the joint system `(φ, ψ)` unconditionally satisfies
   `WeakLocalCommutativity4D` at every real Jost point.
3. **`borchers_shared_cpt_three_fields`:**
   Same adjoint induction for the triple direct-sum system `(φ ⊕ ψ₁) ⊕ ψ₂` when both `ψ₁` and `ψ₂`
   are relatively local to `φ`, giving `IsCPTOperatorOn4D Φ₃ Θ ∧ WeakLocalCommutativity4D Φ₃`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

section SharedCPT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

private lemma parity_mul_eq_parity {p₁ p₂ : ℕ} (hpar : Even p₁ ↔ Even p₂) :
    ((-1 : ℂ) ^ (p₁ * p₂)) = (-1 : ℂ) ^ p₁ := by
  by_cases h : Even p₁
  · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
  · have h1 := Nat.not_even_iff_odd.mp h
    have h2 := Nat.not_even_iff_odd.mp (mt hpar.mpr h)
    rw [(h1.mul h2).neg_one_pow, h1.neg_one_pow]

private lemma dense_cptWord_span {d : ℕ} {ρ : SpinorRep d}
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) :
    Dense (Submodule.span ℂ
      (Set.range fun w' : BorchersWord d => (pureCptWordEval F.toPureWightmanField4D w' : H)) : Set H) := by
  let Θ := cptOpOfWLC F hρ hwlc
  have hdense_img : Dense (Θ '' (pureBorchersSubmodule F.toPureWightmanField4D : Set H)) :=
    dense_iff_closure_eq.mpr (by
      change closure (⇑Θ.toHomeomorph '' (pureBorchersSubmodule F.toPureWightmanField4D : Set H)) = Set.univ
      rw [← Θ.toHomeomorph.image_closure, (dense_pureBorchersSubmodule F).closure_eq,
        Set.image_univ, Θ.toHomeomorph.surjective.range_eq])
  refine hdense_img.mono ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp
    (v := fun w' : BorchersWord d => (evalPureStarWord F.toPureWightmanField4D w' : H))).mp hu
  rw [← hc, map_finsuppSum]
  exact Submodule.sum_mem _ fun w' _ => by
    dsimp only; rw [map_smulₛₗ, cptOpOfWLC_apply, cptCLMOfWLC_evalPureStarWord]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w', rfl⟩)

/-- **Shared CPT Transformation on `pureBorchersSubmodule φ`:**
If `φ` is local and cyclic (`Even ρ₁.parity ↔ Even ρ₂.parity`) and `ψ` is relatively local to
`φ`, then the unique antiunitary CPT operator `Θ := cptOpOfWLC (φ.toStandardWightmanField4D hcyc) ...`
also transforms `ψ` by its exact CPT rule on every Borchers word vector of `φ`. -/
theorem borchers_shared_cpt_on_borchers {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    (ψ : FieldOnBackground4D bg ρ₂) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (hrel : RelativelyLocal4D φ ψ) :
    let Fφ := φ.toStandardWightmanField4D hcyc
    let hwlc_φ : WeakLocalCommutativity4D (φ.toStandardWightmanField4D hcyc) :=
      weakLocalCommutativity_of_strictLocality (φ.toStandardWightmanField4D hcyc) hρ₁
        ((relativelyLocal4D_self_iff_strictLocal φ hcyc).mp hloc)
    let Θ : H ≃ₗᵢ⋆[ℂ] H := cptOpOfWLC Fφ hρ₁ hwlc_φ
    ∀ (b : Bool) (β : Fin d₂) (g : TestFn4D) (w : BorchersWord d₁),
      Θ (ψ.op b β g (evalPureStarWord φ.toPureWightmanField4D w) : H) =
        ∑ γ : Fin d₂, cptSpinorMatrix ρ₂ b β γ •
          (ψ.op (!b) γ (cptTestFn g) (pureCptWordEval φ.toPureWightmanField4D w) : H) := by
  intro Fφ hwlc_φ Θ b₀ β₀ g₀ w
  let Φ := directSumStandardField φ hcyc ψ hpar
  let ρsum := directSumSpinorRep ρ₁ ρ₂ hpar
  have hρsum : IsHolomorphicSpinorRep ρsum := isHolomorphicSpinorRep_directSum hρ₁ hρ₂ hpar
  have hsingle_wlc : ∀ {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin (d₁ + d₂)),
      (∃ k₀ : Fin (m + 1), ∀ k : Fin (m + 1), k ≠ k₀ → ∃ i : Fin d₁, α k = finSumFinEquiv (Sum.inl i)) →
      ∀ ξ : Fin m → Momentum, IsJostPoint m ξ →
        wightmanExt Φ b α (ofRealConfig ξ) =
          ((-1 : ℂ) ^ (ρsum.parity * ((m + 1) * m / 2))) *
            wightmanExt Φ (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
              (ofRealConfig (-revRealConfig ξ)) := by
    intro m b α ⟨k₀, hk₀⟩ ξ hξ
    refine wightmanExt_jost_wlc_of_word_swap Φ hρsum b α (fun i j hij f₁ f₂ hsep u => ?_) ξ hξ
    by_cases hi : i = k₀
    · obtain ⟨j₁, hj₁⟩ := hk₀ j (fun h => hij (hi.trans h.symm))
      cases hαi : finSumFinEquiv.symm (α i) with
      | inl i₁ =>
        have hi' : α i = finSumFinEquiv (Sum.inl i₁) := by rw [← hαi, Equiv.apply_symm_apply]
        rw [hi', hj₁]
        have h := congr_arg Subtype.val (hloc (b i) (b j) i₁ j₁ f₁ f₂ hsep u)
        rw [parity_mul_eq_parity Iff.rfl] at h
        apply Subtype.ext
        cases hbi : b i <;> cases hbj : b j <;> simp only [hbi, hbj, FieldOnBackground4D.op,
          Bool.false_eq_true, ↓reduceIte, Submodule.coe_smul_of_tower] at h ⊢ <;>
          (simp only [Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
            FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, pureFieldOrAdj,
            Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, directSumSpinorRep]; exact h)
      | inr i₂ =>
        have hi' : α i = finSumFinEquiv (Sum.inr i₂) := by rw [← hαi, Equiv.apply_symm_apply]
        rw [hi', hj₁]
        have h := congr_arg Subtype.val (relativelyLocal4D_symm hrel (b i) (b j) i₂ j₁ f₁ f₂ hsep u)
        rw [mul_comm, parity_mul_eq_parity hpar] at h
        apply Subtype.ext
        cases hbi : b i <;> cases hbj : b j <;> simp only [hbi, hbj, FieldOnBackground4D.op,
          Bool.false_eq_true, ↓reduceIte, Submodule.coe_smul_of_tower] at h ⊢ <;>
          (simp only [Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
            FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, pureFieldOrAdj,
            Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, directSumSpinorRep]; exact h)
    · obtain ⟨i₁, hi₁⟩ := hk₀ i hi
      cases hαj : finSumFinEquiv.symm (α j) with
      | inl j₁ =>
        have hj' : α j = finSumFinEquiv (Sum.inl j₁) := by rw [← hαj, Equiv.apply_symm_apply]
        rw [hi₁, hj']
        have h := congr_arg Subtype.val (hloc (b i) (b j) i₁ j₁ f₁ f₂ hsep u)
        rw [parity_mul_eq_parity Iff.rfl] at h
        apply Subtype.ext
        cases hbi : b i <;> cases hbj : b j <;> simp only [hbi, hbj, FieldOnBackground4D.op,
          Bool.false_eq_true, ↓reduceIte, Submodule.coe_smul_of_tower] at h ⊢ <;>
          (simp only [Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
            FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, pureFieldOrAdj,
            Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, directSumSpinorRep]; exact h)
      | inr j₂ =>
        have hj' : α j = finSumFinEquiv (Sum.inr j₂) := by rw [← hαj, Equiv.apply_symm_apply]
        rw [hi₁, hj']
        have h := congr_arg Subtype.val (hrel (b i) (b j) i₁ j₂ f₁ f₂ hsep u)
        rw [parity_mul_eq_parity hpar] at h
        apply Subtype.ext
        cases hbi : b i <;> cases hbj : b j <;> simp only [hbi, hbj, FieldOnBackground4D.op,
          Bool.false_eq_true, ↓reduceIte, Submodule.coe_smul_of_tower] at h ⊢ <;>
          (simp only [Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
            FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, pureFieldOrAdj,
            Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply, directSumSpinorRep]; exact h)
  refine sub_eq_zero.mp (eq_zero_of_orth_dense_span (dense_cptWord_span Fφ hρ₁ hwlc_φ) ?_)
  rintro _ ⟨w', rfl⟩
  dsimp only
  rw [← inner_conj_symm, map_eq_zero, inner_sub_right, sub_eq_zero]
  let w₁ : BorchersWord (d₁ + d₂) :=
    (b₀, finSumFinEquiv (Sum.inr β₀), g₀) :: w.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)
  let w₂ : BorchersWord (d₁ + d₂) :=
    w'.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)
  have hev_w₁ : (evalPureStarWord Φ.toPureWightmanField4D w₁ : H) =
      (ψ.op b₀ β₀ g₀ (evalPureStarWord φ.toPureWightmanField4D w) : H) := by
    have htail : evalPureStarWord Φ.toPureWightmanField4D (w.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)) =
        evalPureStarWord φ.toPureWightmanField4D w :=
      Subtype.ext (evalPureStarWord_directSum_inl φ hcyc ψ hpar w)
    simp only [w₁, evalPureStarWord, htail]
    cases b₀ <;> (simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, FieldOnBackground4D.op,
      Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
      FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hev_w₂ : (evalPureStarWord Φ.toPureWightmanField4D w₂ : H) =
      (evalPureStarWord φ.toPureWightmanField4D w' : H) :=
    evalPureStarWord_directSum_inl φ hcyc ψ hpar w'
  have hcpt_inl (ws : BorchersWord d₁) :
      pureCptWordEval Φ.toPureWightmanField4D (ws.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)) =
        pureCptWordEval φ.toPureWightmanField4D ws := by
    induction ws with
    | nil => rfl
    | cons p ws' ih =>
      rcases p with ⟨b, α, f⟩
      simp only [List.map_cons, pureCptWordEval, ih]
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      simp only [cptSpinorMatrix_directSum_inl, Equiv.symm_apply_apply, zero_smul,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun γ _ => ?_
      cases b <;> (simp only [pureFieldOrAdj, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
        FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hcpt_w₂ : (pureCptWordEval Φ.toPureWightmanField4D w₂ : H) =
      (pureCptWordEval φ.toPureWightmanField4D w' : H) := congr_arg Subtype.val (hcpt_inl w')
  have hcpt_w₁ : (pureCptWordEval Φ.toPureWightmanField4D w₁ : H) =
      ∑ γ : Fin d₂, cptSpinorMatrix ρ₂ b₀ β₀ γ •
        (ψ.op (!b₀) γ (cptTestFn g₀) (pureCptWordEval φ.toPureWightmanField4D w) : H) := by
    simp only [w₁, pureCptWordEval, hcpt_inl w, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [cptSpinorMatrix_directSum_inr, Equiv.symm_apply_apply, zero_smul,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun γ _ => ?_
    cases b₀ <;> (simp only [pureFieldOrAdj, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      FieldOnBackground4D.op, Φ, directSumStandardField, FieldOnBackground4D.toStandardWightmanField4D,
      FieldOnBackground4D.toPureWightmanField4D, directSumFieldOnBg, Equiv.symm_apply_apply]; rfl)
  have hlhs : ⟪(pureCptWordEval Fφ.toPureWightmanField4D w' : H),
      Θ (ψ.op b₀ β₀ g₀ (evalPureStarWord φ.toPureWightmanField4D w) : H)⟫_ℂ =
      ⟪(evalPureStarWord Φ.toPureWightmanField4D w₁ : H),
       (evalPureStarWord Φ.toPureWightmanField4D w₂ : H)⟫_ℂ := by
    rw [← cptCLMOfWLC_evalPureStarWord Fφ hρ₁ hwlc_φ w', ← cptOpOfWLC_apply,
      antiunitary_inner Θ, hev_w₁, hev_w₂]; rfl
  have hrhs_eq : ⟪(pureCptWordEval Fφ.toPureWightmanField4D w' : H),
      ∑ γ : Fin d₂, cptSpinorMatrix ρ₂ b₀ β₀ γ •
        (ψ.op (!b₀) γ (cptTestFn g₀) (pureCptWordEval φ.toPureWightmanField4D w) : H)⟫_ℂ =
      ⟪(pureCptWordEval Φ.toPureWightmanField4D w₂ : H),
       (pureCptWordEval Φ.toPureWightmanField4D w₁ : H)⟫_ℂ := by
    rw [hcpt_w₁, hcpt_w₂]; rfl
  rw [hlhs, hrhs_eq]
  symm
  let p : ℕ := w₂.length; let q : ℕ := w₁.length
  let b₁ : Fin p → Bool := fun i => w₂[i.1].1
  let α₁ : Fin p → Fin (d₁ + d₂) := fun i => w₂[i.1].2.1
  let f₁ : Fin p → TestFn4D := fun i => w₂[i.1].2.2
  let b₂ : Fin q → Bool := fun j => w₁[j.1].1
  let α₂ : Fin q → Fin (d₁ + d₂) := fun j => w₁[j.1].2.1
  let f₂ : Fin q → TestFn4D := fun j => w₁[j.1].2.2
  have hw₂_fn : w₂ = List.ofFn fun i : Fin p => (b₁ i, α₁ i, f₁ i) :=
    List.ext_getElem (by simp only [List.length_ofFn]; rfl) fun i _ _ => by rw [List.getElem_ofFn]
  have hw₁_fn : w₁ = List.ofFn fun j : Fin q => (b₂ j, α₂ j, f₂ j) :=
    List.ext_getElem (by simp only [List.length_ofFn]; rfl) fun j _ _ => by rw [List.getElem_ofFn]
  let u : BorchersWord (d₁ + d₂) := wlcAdjWord w₁ ++ w₂
  have hulen : u.length = q + p := by simp [u, wlcAdjWord, p, q]
  have hq_pos : 0 < q := by simp [q, w₁]
  let m : ℕ := q + p - 1
  have hu : u.length = m + 1 := by omega
  have hm_eq : q + p = m + 1 := by omega
  let bu : Fin (m + 1) → Bool := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).1
  let αu : Fin (m + 1) → Fin (d₁ + d₂) := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.1
  let fu : Fin (m + 1) → TestFn4D := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.2
  have hu_ofFn : u = List.ofFn fun k : Fin (m + 1) => (bu k, αu k, fu k) :=
    List.ext_getElem (by simp [hu]) fun k _ _ => by rw [List.getElem_ofFn]
  have hu_single : ∃ k₀ : Fin (m + 1), ∀ k : Fin (m + 1), k ≠ k₀ →
      ∃ i : Fin d₁, αu k = finSumFinEquiv (Sum.inl i) := by
    refine ⟨⟨w.length, by simp only [q, w₁, List.length_cons, List.length_map] at hm_eq; omega⟩, fun k hk => ?_⟩
    have hq_eq : (wlcAdjWord w₁).length = w.length + 1 := by simp [wlcAdjWord, w₁]
    by_cases hlt : k.1 < w.length + 1
    · have hne : k.1 ≠ w.length := fun h => hk (Fin.ext h)
      have hget : u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm) = (wlcAdjWord w₁)[k.1]'(by omega) :=
        List.getElem_append_left (by omega)
      have hidx : w₁.length - 1 - k.1 = (w.length - 1 - k.1) + 1 := by simp [w₁]; omega
      have hget2 : (wlcAdjWord w₁)[k.1]'(by omega) =
          let x := w₁[(w.length - 1 - k.1) + 1]'(by simp [w₁]; omega)
          (!x.1, x.2.1, conjTestFn x.2.2) := by
        simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse, hidx]
      simp only [αu, hget, hget2, w₁, List.getElem_cons_succ, List.getElem_map]
      exact ⟨(w[w.length - 1 - k.1]'(by omega)).2.1, rfl⟩
    · have hge : (wlcAdjWord w₁).length ≤ k.1 := by omega
      have hget : u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm) = w₂[k.1 - (wlcAdjWord w₁).length]'(by
          simp only [w₂, p, List.length_map] at hm_eq ⊢; simp only [q, w₁, List.length_cons, List.length_map] at hm_eq
          have := k.2; omega) := List.getElem_append_right hge
      simp only [αu, hget, w₂, List.getElem_map]
      exact ⟨(w'[k.1 - (wlcAdjWord w₁).length]'(by
          simp only [w₂, p, List.length_map] at hm_eq; simp only [q, w₁, List.length_cons, List.length_map] at hm_eq
          have := k.2; omega)).2.1, rfl⟩
  have hlt_p {a : ℕ} (ha : a < p) : p - 1 - a < p :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt ha) Nat.zero_lt_one)
  have hlt_q {k : Fin (m + 1)} (hk : p ≤ k.1) : k.1 - p < q :=
    Nat.sub_lt_left_of_lt_add hk (Nat.lt_of_lt_of_eq k.2 (hm_eq.symm.trans (add_comm q p)))
  have hu_lt {k : Fin (m + 1)} (hk : k.1 < p) :
      u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
        (b₁ ⟨p - 1 - k.1, hlt_p hk⟩, α₁ ⟨p - 1 - k.1, hlt_p hk⟩, f₁ ⟨p - 1 - k.1, hlt_p hk⟩) := by
    have hlen2 : (wlcAdjWord w₁).length = q := by simp [wlcAdjWord, q]
    have hge : (wlcAdjWord w₁).length ≤ (Fin.rev k).1 := by simp only [hlen2, Fin.val_rev]; omega
    have hidx : (Fin.rev k).1 - (wlcAdjWord w₁).length = p - 1 - k.1 := by simp only [hlen2, Fin.val_rev]; omega
    exact (List.getElem_append_right hge).trans (by congr 1)
  have hu_ge {k : Fin (m + 1)} (hk : p ≤ k.1) :
      u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
        (!(b₂ ⟨k.1 - p, hlt_q hk⟩), α₂ ⟨k.1 - p, hlt_q hk⟩, conjTestFn (f₂ ⟨k.1 - p, hlt_q hk⟩)) := by
    have hlen2 : (wlcAdjWord w₁).length = q := by simp [wlcAdjWord, q]
    have hlt : (Fin.rev k).1 < (wlcAdjWord w₁).length := by simp only [hlen2, Fin.val_rev]; omega
    have hidx : w₁.length - 1 - (Fin.rev k).1 = k.1 - p := by simp only [show w₁.length = q from rfl, Fin.val_rev]; omega
    calc u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm)
        = (wlcAdjWord w₁)[(Fin.rev k).1]'hlt := List.getElem_append_left hlt
      _ = (fun x => (!x.1, x.2.1, conjTestFn x.2.2)) (w₁[w₁.length - 1 - (Fin.rev k).1]'(by omega)) := by
            simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse]
      _ = _ := by congr 2
  let e : ((Fin p → Fin (d₁ + d₂)) × (Fin q → Fin (d₁ + d₂))) ≃ (Fin (m + 1) → Fin (d₁ + d₂)) :=
    { toFun := fun βp k => if hk : k.1 < p then βp.1 ⟨p - 1 - k.1, by omega⟩ else βp.2 ⟨k.1 - p, by omega⟩
      invFun := fun β => (fun i => β ⟨p - 1 - i.1, by omega⟩, fun j => β ⟨p + j.1, by omega⟩)
      left_inv := fun ⟨β₁, β₂⟩ => Prod.ext
        (funext fun i => by dsimp only; rw [dif_pos (by omega : p - 1 - i.1 < p)]; congr 1; exact Fin.ext (by dsimp; omega))
        (funext fun j => by dsimp only; rw [dif_neg (by omega : ¬ p + j.1 < p)]; congr 1; exact Fin.ext (by dsimp; omega))
      right_inv := fun β => funext fun k => by
        by_cases hk : k.1 < p
        · dsimp only; rw [dif_pos hk]; congr 1; exact Fin.ext (by dsimp; omega)
        · dsimp only; rw [dif_neg hk]; congr 1; exact Fin.ext (by dsimp; omega) }
  let negF : TestFn4D → TestFn4D := fun f => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
  have hword_eq (β₁ : Fin p → Fin (d₁ + d₂)) (β₂ : Fin q → Fin (d₁ + d₂)) :
      wlcAdjWord (List.ofFn fun i : Fin p => (!(b₁ i), β₁ i, cptTestFn (f₁ i))) ++
        (List.ofFn fun j : Fin q => (!(b₂ j), β₂ j, cptTestFn (f₂ j))) =
      List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), e (β₁, β₂) k, negF (fu (Fin.rev k))) := by
    refine List.ext_getElem (by simp only [List.length_append, List.length_ofFn, wlcAdjWord,
      List.length_map, List.length_reverse]; omega) fun k h1 h2 => ?_
    simp only [List.length_ofFn] at h2; rw [List.getElem_ofFn]
    by_cases hk : k < p
    · have hrev := hu_lt (k := ⟨k, h2⟩) hk
      rw [List.getElem_append_left (by simp [wlcAdjWord]; exact hk)]
      simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse, List.length_ofFn,
        List.getElem_ofFn, Bool.not_not, bu, fu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext rfl ?_); ext x; simp [conjTestFn_apply, cptTestFn_apply, negF]
    · have hrev := hu_ge (k := ⟨k, h2⟩) (by dsimp; omega)
      rw [List.getElem_append_right (by simp [wlcAdjWord]; omega)]
      simp only [wlcAdjWord, List.length_map, List.length_reverse, List.length_ofFn,
        List.getElem_ofFn, bu, fu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte]
      refine Prod.ext rfl (Prod.ext rfl ?_); ext x; simp [conjTestFn_apply, cptTestFn_apply, negF]
  have hcoeff_eq (β₁ : Fin p → Fin (d₁ + d₂)) (β₂ : Fin q → Fin (d₁ + d₂)) :
      (starRingEnd ℂ) (∏ i : Fin p, cptSpinorMatrix ρsum (b₁ i) (α₁ i) (β₁ i)) *
        (∏ j : Fin q, cptSpinorMatrix ρsum (b₂ j) (α₂ j) (β₂ j)) =
      cptPhaseScalar ρsum ^ (m + 1) *
        ∏ k : Fin (m + 1), slotHoloRep ρsum (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k) := by
    rw [map_prod]
    have hp_prod : (∏ i : Fin p, (starRingEnd ℂ) (cptSpinorMatrix ρsum (b₁ i) (α₁ i) (β₁ i))) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.1 < p),
          (cptPhaseScalar ρsum * slotHoloRep ρsum (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
      refine (Finset.prod_bij (fun (i : Fin p) _ => (⟨p - 1 - i.1, by omega⟩ : Fin (m + 1)))
        (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun i₁ _ i₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        (fun k hk => ⟨⟨p - 1 - k.1, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
        fun i _ => ?_)
      have hk : p - 1 - i.1 < p := by omega
      have hrev := hu_lt (k := ⟨p - 1 - i.1, by omega⟩) hk
      have hi_eq : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
      simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hi_eq]
      exact cptSpinorMatrix_star_eq hρsum (b₁ i) (α₁ i) (β₁ i)
    have hq_prod : (∏ j : Fin q, cptSpinorMatrix ρsum (b₂ j) (α₂ j) (β₂ j)) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k.1 < p),
          (cptPhaseScalar ρsum * slotHoloRep ρsum (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
      refine (Finset.prod_bij (fun (j : Fin q) _ => (⟨p + j.1, by omega⟩ : Fin (m + 1)))
        (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun j₁ _ j₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
        (fun k hk => ⟨⟨k.1 - p, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
        fun j _ => ?_)
      have hk : ¬ p + j.1 < p := by omega
      have hrev := hu_ge (k := ⟨p + j.1, by omega⟩) (by dsimp; omega)
      have hj_eq : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
      simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hj_eq]; rfl
    rw [hp_prod, hq_prod, Finset.prod_filter_mul_prod_filter_not, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  conv_lhs => rw [hw₂_fn, hw₁_fn, pureCptWordEval_ofFn_wlc, pureCptWordEval_ofFn_wlc]
  rw [sum_inner]
  dsimp only [ρsum] at hcoeff_eq
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc, inner_evalPureStarWord_eq_vac_wlc,
    hword_eq, hcoeff_eq]
  rw [← Fintype.sum_prod_type']
  have hreindex := Equiv.sum_comp e fun β : Fin (m + 1) → Fin (d₁ + d₂) =>
    cptPhaseScalar ρsum ^ (m + 1) *
      (∏ k : Fin (m + 1), slotHoloRep ρsum (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (β k)) *
      ⟪Φ.Ω, (evalPureStarWord Φ.toPureWightmanField4D
        (List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), β k, negF (fu (Fin.rev k)))) : H)⟫_ℂ
  rw [hreindex]
  simp_rw [mul_assoc, ← Finset.mul_sum, negF]
  rw [← wightmanVac_cpt_of_word_jost Φ hρsum bu αu (hsingle_wlc bu αu hu_single) fu,
    ← hu_ofFn, ← inner_evalPureStarWord_eq_vac_wlc]

/-- **Generic Adjoint Induction Lemma:**
If an antiunitary `Θ : H ≃ₗᵢ⋆[ℂ] H` is the CPT operator of a cyclic local field `φ` on `bg`, and
transforms a field `Ψ` on `bg` (forming a `StandardWightmanField4D` with `domain = bg.domain`)
on all `φ`-Borchers words, then `Θ` satisfies `IsCPTOperatorOn4D` on `Ψ` and hence `Ψ` satisfies
`WeakLocalCommutativity4D`. -/
private theorem cpt_and_wlc_of_borchers_step {d₁ d : ℕ} {ρ₁ : SpinorRep d₁} {ρ : SpinorRep d}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hwlc_φ : WeakLocalCommutativity4D (φ.toStandardWightmanField4D hcyc))
    (Ψ : FieldOnBackground4D bg ρ) (hρ : IsHolomorphicSpinorRep ρ)
    (hcycΨ : Dense (Submodule.span ℂ (localPureStarFieldMonomials Ψ.toPureWightmanField4D Set.univ) : Set H))
    (hstep : ∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w' : BorchersWord d₁),
      cptOpOfWLC (φ.toStandardWightmanField4D hcyc) hρ₁ hwlc_φ
        (Ψ.op b α f (evalPureStarWord φ.toPureWightmanField4D w') : H) =
        ∑ γ : Fin d, cptSpinorMatrix ρ b α γ •
          (Ψ.op (!b) γ (cptTestFn f) (pureCptWordEval φ.toPureWightmanField4D w') : H)) :
    let Θ := cptOpOfWLC (φ.toStandardWightmanField4D hcyc) hρ₁ hwlc_φ
    let FΨ := Ψ.toStandardWightmanField4D hcycΨ
    IsCPTOperatorOn4D FΨ Θ ∧ WeakLocalCommutativity4D FΨ := by
  intro Θ FΨ
  let Fφ := φ.toStandardWightmanField4D hcyc
  have hΘ_φ := wlc_implies_cpt_4d Fφ hρ₁ hwlc_φ
  have hword : ∀ w : BorchersWord d,
      Θ (evalPureStarWord FΨ.toPureWightmanField4D w : H) =
        (pureCptWordEval FΨ.toPureWightmanField4D w : H) := by
    intro w; induction w with
    | nil => exact hΘ_φ.2.1
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      refine sub_eq_zero.mp (eq_zero_of_orth_dense_span (dense_cptWord_span Fφ hρ₁ hwlc_φ) ?_)
      rintro _ ⟨v, rfl⟩
      rw [← inner_conj_symm, map_eq_zero, inner_sub_right, sub_eq_zero]
      have hconj_cpt : conjTestFn (cptTestFn (conjTestFn f)) = cptTestFn f := by
        ext z; simp [conjTestFn_apply, cptTestFn_apply]
      calc ⟪(pureCptWordEval Fφ.toPureWightmanField4D v : H),
              Θ (evalPureStarWord FΨ.toPureWightmanField4D ((b, α, f) :: w') : H)⟫_ℂ
          = ⟪(evalPureStarWord FΨ.toPureWightmanField4D ((b, α, f) :: w') : H),
              (evalPureStarWord Fφ.toPureWightmanField4D v : H)⟫_ℂ := by
            rw [← cptCLMOfWLC_evalPureStarWord Fφ hρ₁ hwlc_φ v, ← cptOpOfWLC_apply, antiunitary_inner Θ]
        _ = ⟪(evalPureStarWord FΨ.toPureWightmanField4D w' : H),
              (Ψ.op (!b) α (conjTestFn f) (evalPureStarWord φ.toPureWightmanField4D v) : H)⟫_ℂ :=
            Ψ.op_adj_inner b α f _ _
        _ = ⟪Θ (Ψ.op (!b) α (conjTestFn f) (evalPureStarWord φ.toPureWightmanField4D v) : H),
              Θ (evalPureStarWord FΨ.toPureWightmanField4D w' : H)⟫_ℂ := (antiunitary_inner Θ _ _).symm
        _ = ⟪∑ γ : Fin d, cptSpinorMatrix ρ (!b) α γ •
                (Ψ.op b γ (cptTestFn (conjTestFn f)) (pureCptWordEval φ.toPureWightmanField4D v) : H),
              (pureCptWordEval FΨ.toPureWightmanField4D w' : H)⟫_ℂ := by
            rw [hstep (!b) α (conjTestFn f) v, Bool.not_not, ih]
        _ = ∑ γ : Fin d, (starRingEnd ℂ) (cptSpinorMatrix ρ (!b) α γ) *
              ⟪(pureCptWordEval φ.toPureWightmanField4D v : H),
                (Ψ.op (!b) γ (cptTestFn f) (pureCptWordEval FΨ.toPureWightmanField4D w') : H)⟫_ℂ := by
            rw [sum_inner]; refine Finset.sum_congr rfl fun γ _ => ?_
            rw [inner_smul_left]; congr 1
            exact (Ψ.op_adj_inner b γ (cptTestFn (conjTestFn f))
              (pureCptWordEval φ.toPureWightmanField4D v)
              (pureCptWordEval FΨ.toPureWightmanField4D w')).trans (by rw [hconj_cpt])
        _ = ⟪(pureCptWordEval φ.toPureWightmanField4D v : H),
              (pureCptWordEval FΨ.toPureWightmanField4D ((b, α, f) :: w') : H)⟫_ℂ := by
            simp only [pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum, inner_smul_right]
            refine Finset.sum_congr rfl fun γ _ => ?_
            congr 1
            have hs := cptSpinorMatrix_star_eq hρ (!b) α γ
            simpa [cptSpinorMatrix] using hs
  have hΘ_Ψ : IsCPTOperatorOn4D FΨ Θ := by
    refine ⟨hΘ_φ.2.1, hΘ_φ.2.2.1, fun b α f w => ?_⟩
    have hmem : Θ (evalPureStarWord FΨ.toPureWightmanField4D w : H) ∈ FΨ.domain := by
      rw [hword w]; exact (pureCptWordEval FΨ.toPureWightmanField4D w).2
    refine ⟨hmem, ?_⟩
    have hdom : (⟨Θ (evalPureStarWord FΨ.toPureWightmanField4D w : H), hmem⟩ : FΨ.domain) =
        pureCptWordEval FΨ.toPureWightmanField4D w := Subtype.ext (hword w)
    rw [hdom]
    simpa [evalPureStarWord, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      hword ((b, α, f) :: w)
  exact ⟨hΘ_Ψ, cpt_implies_wlc_4d FΨ hρ (isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘ_Ψ)⟩

/-- **Shared CPT Operator & Joint WLC for `(φ, ψ)` (`borchers_shared_cpt_joint_system`):**
If `φ` is local and cyclic (`Even ρ₁.parity ↔ Even ρ₂.parity`) and `ψ` is relatively local to
`φ`, then `Θ` of `φ` is the CPT operator of `φ ⊕ ψ`, and `φ ⊕ ψ` satisfies `WeakLocalCommutativity4D`. -/
theorem borchers_shared_cpt_joint_system {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    (ψ : FieldOnBackground4D bg ρ₂) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (hrel : RelativelyLocal4D φ ψ) :
    let Fφ := φ.toStandardWightmanField4D hcyc
    let hwlc_φ : WeakLocalCommutativity4D (φ.toStandardWightmanField4D hcyc) :=
      weakLocalCommutativity_of_strictLocality (φ.toStandardWightmanField4D hcyc) hρ₁
        ((relativelyLocal4D_self_iff_strictLocal φ hcyc).mp hloc)
    let Θ : H ≃ₗᵢ⋆[ℂ] H := cptOpOfWLC Fφ hρ₁ hwlc_φ
    let Φ := directSumStandardField φ hcyc ψ hpar
    IsCPTOperatorOn4D Φ Θ ∧ WeakLocalCommutativity4D Φ := by
  intro Fφ hwlc_φ Θ Φ
  have hΘ_φ := wlc_implies_cpt_4d Fφ hρ₁ hwlc_φ
  have hΘ_ψ := borchers_shared_cpt_on_borchers φ hρ₁ hcyc hloc ψ hρ₂ hpar hrel
  exact cpt_and_wlc_of_borchers_step φ hρ₁ hcyc hwlc_φ (directSumFieldOnBg φ ψ hpar)
    (isHolomorphicSpinorRep_directSum hρ₁ hρ₂ hpar) Φ.vacuum_cyclic fun b α f w' => by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      cases hα : finSumFinEquiv.symm α with
      | inl i =>
        have hi : α = finSumFinEquiv (Sum.inl i) := by rw [← hα, Equiv.apply_symm_apply]
        subst hi
        simp only [cptSpinorMatrix_directSum_inl, Equiv.symm_apply_apply, zero_smul,
          Finset.sum_const_zero, add_zero]
        obtain ⟨hmem, heq⟩ := hΘ_φ.2.2.2.1 b i f w'
        have hdom : (⟨Θ (evalPureStarWord Fφ.toPureWightmanField4D w' : H), hmem⟩ : Fφ.domain) =
            pureCptWordEval Fφ.toPureWightmanField4D w' :=
          Subtype.ext ((cptOpOfWLC_apply Fφ hρ₁ hwlc_φ _).trans (cptCLMOfWLC_evalPureStarWord Fφ hρ₁ hwlc_φ w'))
        rw [hdom] at heq
        dsimp only [Fφ] at heq
        cases b <;> (simp only [FieldOnBackground4D.op, pureFieldOrAdj, directSumFieldOnBg,
          Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Equiv.symm_apply_apply] at heq ⊢; exact heq)
      | inr j =>
        have hj : α = finSumFinEquiv (Sum.inr j) := by rw [← hα, Equiv.apply_symm_apply]
        subst hj
        simp only [cptSpinorMatrix_directSum_inr, Equiv.symm_apply_apply, zero_smul,
          Finset.sum_const_zero, zero_add]
        have hψ := hΘ_ψ b j f w'
        cases b <;> simpa [FieldOnBackground4D.op, directSumFieldOnBg, Equiv.symm_apply_apply] using hψ

/-- **Triple-Field Shared CPT & Joint WLC (`borchers_shared_cpt_three_fields`):**
If `φ` is local and cyclic, and both `ψ₁, ψ₂` have the same parity as `φ` and are relatively local
to `φ`, then `Θ` of `φ` is the CPT operator of `(φ ⊕ ψ₁) ⊕ ψ₂`, which unconditionally satisfies
`WeakLocalCommutativity4D` at every real Jost point! -/
theorem borchers_shared_cpt_three_fields {d₁ d₂ d₃ : ℕ}
    {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂} {ρ₃ : SpinorRep d₃}
    (φ : FieldOnBackground4D bg ρ₁) (hρ₁ : IsHolomorphicSpinorRep ρ₁)
    (hcyc : Dense (Submodule.span ℂ (localPureStarFieldMonomials φ.toPureWightmanField4D Set.univ) : Set H))
    (hloc : RelativelyLocal4D φ φ)
    (ψ₁ : FieldOnBackground4D bg ρ₂) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar₁ : Even ρ₁.parity ↔ Even ρ₂.parity) (hrel₁ : RelativelyLocal4D φ ψ₁)
    (ψ₂ : FieldOnBackground4D bg ρ₃) (hρ₃ : IsHolomorphicSpinorRep ρ₃)
    (hpar₂ : Even ρ₁.parity ↔ Even ρ₃.parity) (hrel₂ : RelativelyLocal4D φ ψ₂) :
    let Fφ := φ.toStandardWightmanField4D hcyc
    let hwlc_φ : WeakLocalCommutativity4D (φ.toStandardWightmanField4D hcyc) :=
      weakLocalCommutativity_of_strictLocality (φ.toStandardWightmanField4D hcyc) hρ₁
        ((relativelyLocal4D_self_iff_strictLocal φ hcyc).mp hloc)
    let Θ : H ≃ₗᵢ⋆[ℂ] H := cptOpOfWLC Fφ hρ₁ hwlc_φ
    let φ12 := directSumFieldOnBg φ ψ₁ hpar₁
    let hcyc12 := (directSumStandardField φ hcyc ψ₁ hpar₁).vacuum_cyclic
    let Φ₃ := directSumStandardField φ12 hcyc12 ψ₂ hpar₂
    IsCPTOperatorOn4D Φ₃ Θ ∧ WeakLocalCommutativity4D Φ₃ := by
  intro Fφ hwlc_φ Θ φ12 hcyc12 Φ₃
  have hΘ_φ := wlc_implies_cpt_4d Fφ hρ₁ hwlc_φ
  have hΘ_ψ₁ := borchers_shared_cpt_on_borchers φ hρ₁ hcyc hloc ψ₁ hρ₂ hpar₁ hrel₁
  have hΘ_ψ₂ := borchers_shared_cpt_on_borchers φ hρ₁ hcyc hloc ψ₂ hρ₃ hpar₂ hrel₂
  have hρ12 := isHolomorphicSpinorRep_directSum hρ₁ hρ₂ hpar₁
  exact cpt_and_wlc_of_borchers_step φ hρ₁ hcyc hwlc_φ (directSumFieldOnBg φ12 ψ₂ hpar₂)
    (isHolomorphicSpinorRep_directSum hρ12 hρ₃ hpar₂) Φ₃.vacuum_cyclic fun b α f w' => by
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
      cases hα : finSumFinEquiv.symm α with
      | inl ij =>
        have hij : α = finSumFinEquiv (Sum.inl ij) := by rw [← hα, Equiv.apply_symm_apply]
        subst hij
        simp_rw [cptSpinorMatrix_directSum_inl (directSumSpinorRep ρ₁ ρ₂ hpar₁) ρ₃ hpar₂,
          Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, add_zero]
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        cases hij' : finSumFinEquiv.symm ij with
        | inl i =>
          have hi : ij = finSumFinEquiv (Sum.inl i) := by rw [← hij', Equiv.apply_symm_apply]
          subst hi
          simp_rw [cptSpinorMatrix_directSum_inl ρ₁ ρ₂ hpar₁,
            Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, add_zero]
          obtain ⟨hmem, heq⟩ := hΘ_φ.2.2.2.1 b i f w'
          have hdom : (⟨Θ (evalPureStarWord Fφ.toPureWightmanField4D w' : H), hmem⟩ : Fφ.domain) =
              pureCptWordEval Fφ.toPureWightmanField4D w' :=
            Subtype.ext ((cptOpOfWLC_apply Fφ hρ₁ hwlc_φ _).trans (cptCLMOfWLC_evalPureStarWord Fφ hρ₁ hwlc_φ w'))
          rw [hdom] at heq
          dsimp only [Fφ] at heq
          cases b <;> (simp only [FieldOnBackground4D.op, pureFieldOrAdj, directSumFieldOnBg, φ12,
            Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, Equiv.symm_apply_apply] at heq ⊢; exact heq)
        | inr j =>
          have hj : ij = finSumFinEquiv (Sum.inr j) := by rw [← hij', Equiv.apply_symm_apply]
          subst hj
          simp_rw [cptSpinorMatrix_directSum_inr ρ₁ ρ₂ hpar₁,
            Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, zero_add]
          have hψ₁ := hΘ_ψ₁ b j f w'
          cases b <;> simpa [FieldOnBackground4D.op, directSumFieldOnBg, φ12, Equiv.symm_apply_apply] using hψ₁
      | inr k =>
        have hk : α = finSumFinEquiv (Sum.inr k) := by rw [← hα, Equiv.apply_symm_apply]
        subst hk
        simp_rw [cptSpinorMatrix_directSum_inr (directSumSpinorRep ρ₁ ρ₂ hpar₁) ρ₃ hpar₂,
          Equiv.symm_apply_apply, zero_smul, Finset.sum_const_zero, zero_add]
        have hψ₂ := hΘ_ψ₂ b k f w'
        cases b <;> simpa [FieldOnBackground4D.op, directSumFieldOnBg, Equiv.symm_apply_apply] using hψ₂

end SharedCPT
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
