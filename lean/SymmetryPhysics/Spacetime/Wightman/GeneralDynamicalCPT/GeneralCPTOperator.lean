/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.GeneralSpinorDistributionalCPT

/-!
# Constructive Unconditional Antiunitary CPT Operator `Θ : H ≃ₗᵢ⋆[ℂ] H`

Constructs the antiunitary CPT operator `generalCptOp F hρ hloc : H ≃ₗᵢ⋆[ℂ] H` directly from
`StandardWightmanField4D ρ H` + `IsHolomorphicSpinorRep ρ` + `RightStatisticsLocality F`:

1. **Explicit CPT Spinor Matrix (`cptSpinorMatrix`):**
   `cptSpinorMatrix ρ b := cptPhaseScalar ρ • slotHoloRep ρ (!b) (-1, 1)` satisfies:
   - `star (cptSpinorMatrix ρ b α β) = cptPhaseScalar ρ * slotHoloRep ρ b (-1, 1) α β`;
   - `(cptSpinorMatrix ρ b).map star * cptSpinorMatrix ρ (!b) = (-1)^ρ.parity • 1`;
   - commutation with `(slotSpinorRep ρ (!b)).toRealRep A` for all `A : SL2C`.
2. **Borchers-Word Inner-Product Identity (`inner_pureCptWordEval_eq`):**
   Derives `⟪pureCptWordEval F w₁, pureCptWordEval F w₂⟫_ℂ = ⟪evalPureStarWord F w₂, evalPureStarWord F w₁⟫_ℂ`
   for all mixed Borchers words `w₁, w₂` directly from `evalPureStarWord_vac_cpt`.
3. **Antiunitary Extension (`generalCptOp`) & Exact Properties:**
   Extends from the dense Borchers submodule (`F.vacuum_cyclic`) to a conjugate-linear isometric
   equivalence `Θ : H ≃ₗᵢ⋆[ℂ] H` with `Θ⁴ = 1`, vacuum invariance, Poincaré CPT covariance,
   exact mixed-word field/adjoint CPT transformation, and exact square law `Θ² = (-1)^(ρ.parity * F)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Explicit CPT Spinor Matrix `C_b = η_ρ • slotHoloRep ρ (!b) (-1, 1)` -/

/-- Explicit spinor CPT transformation matrix for field (`b = false`) or adjoint (`b = true`):
`C_b = η_ρ • slotHoloRep ρ (!b) (-1, 1)`, where `η_ρ = 1` for `Even ρ.parity` and `η_ρ = I` for
`Odd ρ.parity`. -/
def cptSpinorMatrix {d : ℕ} (ρ : SpinorRep d) (b : Bool) : Matrix (Fin d) (Fin d) ℂ :=
  cptPhaseScalar ρ • slotHoloRep ρ (!b) (-1, 1)

lemma cptSpinorMatrix_star_eq {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (b : Bool) (α β : Fin d) :
    star (cptSpinorMatrix ρ b α β) = cptPhaseScalar ρ * slotHoloRep ρ b (-1, 1) α β := by
  change star (cptPhaseScalar ρ * slotHoloRep ρ (!b) (-1, 1) α β) = _
  rw [star_mul', cptPhaseScalar_star]
  have hmat := congr_fun (congr_fun (slotHoloRep_neg_one_one_star_eq hρ b) α) β
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hmat
  have hsq : ((-1 : ℂ) ^ ρ.parity) * ((-1 : ℂ) ^ ρ.parity) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hmat]; linear_combination (cptPhaseScalar ρ * slotHoloRep ρ b (-1, 1) α β) * hsq

lemma cptSpinorMatrix_conj_mul {d : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    (b : Bool) :
    (cptSpinorMatrix ρ b).map star * cptSpinorMatrix ρ (!b) =
      ((-1 : ℂ) ^ ρ.parity) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  unfold cptSpinorMatrix
  rw [Bool.not_not]
  have hmap : (cptPhaseScalar ρ • slotHoloRep ρ (!b) (-1, 1)).map star =
      star (cptPhaseScalar ρ) • (slotHoloRep ρ (!b) (-1, 1)).map star := by
    ext i j; simp
  rw [hmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul, cptPhaseScalar_mul_star, one_smul,
    slotHoloRep_neg_one_one_conj_mul hρ b]

lemma cptSpinorMatrix_comm_real {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A : SL2C) :
    cptSpinorMatrix ρ b * (slotSpinorRep ρ (!b)).toRealRep A =
      (slotSpinorRep ρ (!b)).toRealRep A * cptSpinorMatrix ρ b := by
  unfold cptSpinorMatrix
  rw [Matrix.smul_mul, Matrix.mul_smul, slotHoloRep_neg_one_one_comm_real ρ (!b) A]

/-! ### Section 2: Borchers-Word CPT Action & Inner-Product Compatibility -/

section OperatorConstruction
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def negTestFnOp (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
private lemma conjTestFn_invol_op (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by
  ext x; simp [conjTestFn_apply]
private lemma conjTestFn_cptTestFn_op (f : TestFn4D) : conjTestFn (cptTestFn f) = negTestFnOp f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFnOp]
private lemma negTestFn_conjTestFn_op (f : TestFn4D) : negTestFnOp (conjTestFn f) = cptTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFnOp]
private def pureAdjWord (w : BorchersWord d) : BorchersWord d :=
  w.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)

private lemma inner_evalPureStarWord_eq_vac (F : PureWightmanField4D ρ H)
    (w₂ w₁ : BorchersWord d) :
    ⟪(evalPureStarWord F w₂ : H), (evalPureStarWord F w₁ : H)⟫_ℂ =
      ⟪F.Ω, (evalPureStarWord F (pureAdjWord w₂ ++ w₁) : H)⟫_ℂ := by
  induction w₂ generalizing w₁ with
  | nil => simp [pureAdjWord, evalPureStarWord]
  | cons p w₂' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [evalPureStarWord, pureAdjWord, List.reverse_cons, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append]
    have hadj (ψ χ : F.domain) :
        ⟪(pureFieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ =
          ⟪(ψ : H), (pureFieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
      cases b
      · exact F.field_adj_inner α f ψ χ
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
        have h := F.field_adj_inner α (conjTestFn f) χ ψ; rw [conjTestFn_invol_op] at h; exact h.symm
    rw [hadj]; exact ih ((!b, α, conjTestFn f) :: w₁)

/-- Recursive CPT image of a mixed Borchers word vector `evalPureStarWord F w` inside `F.domain`. -/
def pureCptWordEval (F : PureWightmanField4D ρ H) : BorchersWord d → F.domain
  | [] => ⟨F.Ω, F.Ω_mem_domain⟩
  | (b, α, f) :: w =>
      ∑ β : Fin d, cptSpinorMatrix ρ b α β •
        pureFieldOrAdj F (!b) β (cptTestFn f) (pureCptWordEval F w)

private lemma pureCptWordEval_ofFn (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (pureCptWordEval F (List.ofFn fun i => (b i, α i, f i)) : H) =
        ∑ β : Fin n → Fin d,
          (∏ i : Fin n, cptSpinorMatrix ρ (b i) (α i) (β i)) •
            (evalPureStarWord F (List.ofFn fun i => (!(b i), β i, cptTestFn (f i))) : H)
  | 0, _, _, _ => by
      simp only [List.ofFn_zero, pureCptWordEval, evalPureStarWord, Finset.univ_unique,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | n + 1, b, α, f => by
      conv_lhs => simp only [List.ofFn_succ, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      have htail : pureCptWordEval F (List.ofFn fun i : Fin n => (b i.succ, α i.succ, f i.succ)) =
          ∑ β' : Fin n → Fin d,
            (∏ i : Fin n, cptSpinorMatrix ρ (b i.succ) (α i.succ) (β' i)) •
              evalPureStarWord F (List.ofFn fun i : Fin n => (!(b i.succ), β' i, cptTestFn (f i.succ))) := by
        apply Subtype.ext
        rw [pureCptWordEval_ofFn F (fun i => b i.succ) (fun i => α i.succ) (fun i => f i.succ)]
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      simp_rw [htail, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Finset.smul_sum, smul_smul]
      let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun β => (β 0, fun j => β j.succ)
          left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
          right_inv := fun β => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.sum_prod_type']
      refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (Equiv.sum_comp e fun β : Fin (n + 1) → Fin d =>
          (∏ i : Fin (n + 1), cptSpinorMatrix ρ (b i) (α i) (β i)) •
            (evalPureStarWord F (List.ofFn fun i => (!(b i), β i, cptTestFn (f i))) : H))
      rw [Fin.prod_univ_succ]; simp [e, List.ofFn_succ, evalPureStarWord]

/-- **Exact Borchers-Word CPT Inner-Product Compatibility:**
Directly from `evalPureStarWord_vac_cpt`, `pureCptWordEval` reverses inner products on all pairs
of mixed Borchers words `w₁, w₂`. -/
theorem inner_pureCptWordEval_eq (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) (w₁ w₂ : BorchersWord d) :
    ⟪(pureCptWordEval F.toPureWightmanField4D w₁ : H),
     (pureCptWordEval F.toPureWightmanField4D w₂ : H)⟫_ℂ =
      ⟪(evalPureStarWord F.toPureWightmanField4D w₂ : H),
       (evalPureStarWord F.toPureWightmanField4D w₁ : H)⟫_ℂ := by
  let p : ℕ := w₁.length; let q : ℕ := w₂.length
  let b₁ : Fin p → Bool := fun i => w₁[i.1].1
  let α₁ : Fin p → Fin d := fun i => w₁[i.1].2.1
  let f₁ : Fin p → TestFn4D := fun i => w₁[i.1].2.2
  let b₂ : Fin q → Bool := fun j => w₂[j.1].1
  let α₂ : Fin q → Fin d := fun j => w₂[j.1].2.1
  let f₂ : Fin q → TestFn4D := fun j => w₂[j.1].2.2
  have hw₁ : w₁ = List.ofFn fun i : Fin p => (b₁ i, α₁ i, f₁ i) :=
    List.ext_getElem (by simp [p]) fun i h1 h2 => by simp [b₁, α₁, f₁]
  have hw₂ : w₂ = List.ofFn fun j : Fin q => (b₂ j, α₂ j, f₂ j) :=
    List.ext_getElem (by simp [q]) fun j h1 h2 => by simp [b₂, α₂, f₂]
  let u : BorchersWord d := pureAdjWord w₂ ++ w₁
  have hulen : u.length = q + p := by simp [u, pureAdjWord, p, q]
  cases hu : u.length with
  | zero =>
    have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero hp0
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero hq0
    subst h1; subst h2; rfl
  | succ m =>
    have hm_eq : q + p = m + 1 := hulen ▸ hu
    have hlt_p {a : ℕ} (ha : a < p) : p - 1 - a < p :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt ha) Nat.zero_lt_one)
    have hlt_q {k : Fin (m + 1)} (hk : p ≤ k.1) : k.1 - p < q :=
      Nat.sub_lt_left_of_lt_add hk (Nat.lt_of_lt_of_eq k.2 (hm_eq.symm.trans (add_comm q p)))
    let bu : Fin (m + 1) → Bool := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).1
    let αu : Fin (m + 1) → Fin d := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.1
    let fu : Fin (m + 1) → TestFn4D := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.2
    have hu_ofFn : u = List.ofFn fun k : Fin (m + 1) => (bu k, αu k, fu k) :=
      List.ext_getElem (by simp [hu]) fun k h1 h2 => by rw [List.getElem_ofFn]
    have hu_lt {k : Fin (m + 1)} (hk : k.1 < p) :
        u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
          (b₁ ⟨p - 1 - k.1, hlt_p hk⟩, α₁ ⟨p - 1 - k.1, hlt_p hk⟩, f₁ ⟨p - 1 - k.1, hlt_p hk⟩) := by
      have hlen2 : (pureAdjWord w₂).length = q := by simp [pureAdjWord, q]
      have hge : (pureAdjWord w₂).length ≤ (Fin.rev k).1 := by simp only [hlen2, Fin.val_rev]; omega
      have hidx : (Fin.rev k).1 - (pureAdjWord w₂).length = p - 1 - k.1 := by simp only [hlen2, Fin.val_rev]; omega
      exact (List.getElem_append_right hge).trans (by congr 1)
    have hu_ge {k : Fin (m + 1)} (hk : p ≤ k.1) :
        u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
          (!(b₂ ⟨k.1 - p, hlt_q hk⟩), α₂ ⟨k.1 - p, hlt_q hk⟩, conjTestFn (f₂ ⟨k.1 - p, hlt_q hk⟩)) := by
      have hlen2 : (pureAdjWord w₂).length = q := by simp [pureAdjWord, q]
      have hlt : (Fin.rev k).1 < (pureAdjWord w₂).length := by simp only [hlen2, Fin.val_rev]; omega
      have hidx : w₂.length - 1 - (Fin.rev k).1 = k.1 - p := by simp only [show w₂.length = q from rfl, Fin.val_rev]; omega
      calc u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm)
          = (pureAdjWord w₂)[(Fin.rev k).1]'hlt := List.getElem_append_left hlt
        _ = (fun x => (!x.1, x.2.1, conjTestFn x.2.2)) (w₂[w₂.length - 1 - (Fin.rev k).1]'(by omega)) := by
              simp only [pureAdjWord, List.getElem_map, List.getElem_reverse]
        _ = _ := by congr 2
    let e : ((Fin p → Fin d) × (Fin q → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
      { toFun := fun βp k => if hk : k.1 < p then βp.1 ⟨p - 1 - k.1, by omega⟩ else βp.2 ⟨k.1 - p, by omega⟩
        invFun := fun β => (fun i => β ⟨p - 1 - i.1, by omega⟩, fun j => β ⟨p + j.1, by omega⟩)
        left_inv := fun ⟨β₁, β₂⟩ => Prod.ext
          (funext fun i => by
            have hlt : p - 1 - i.1 < p := by omega
            simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega)
          (funext fun j => by
            have hge : ¬ p + j.1 < p := by omega
            simp only [hge, ↓reduceDIte]; congr 1; ext; dsimp; omega)
        right_inv := fun β => funext fun k => by
          by_cases hk : k.1 < p
          · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega
          · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega }
    have hword_eq (β₁ : Fin p → Fin d) (β₂ : Fin q → Fin d) :
        pureAdjWord (List.ofFn fun i : Fin p => (!(b₁ i), β₁ i, cptTestFn (f₁ i))) ++
          (List.ofFn fun j : Fin q => (!(b₂ j), β₂ j, cptTestFn (f₂ j))) =
        List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), e (β₁, β₂) k, negTestFnOp (fu (Fin.rev k))) := by
      refine List.ext_getElem (by simp [pureAdjWord]; omega) fun k h1 h2 => ?_
      simp only [List.length_ofFn] at h2
      rw [List.getElem_ofFn]
      by_cases hk : k < p
      · have hrev := hu_lt (k := ⟨k, h2⟩) hk
        rw [List.getElem_append_left (by simp [pureAdjWord]; exact hk)]
        simp only [pureAdjWord, List.getElem_map, List.getElem_reverse, List.length_ofFn,
          List.getElem_ofFn, Bool.not_not, conjTestFn_cptTestFn_op, bu, fu, hrev, e,
          Equiv.coe_fn_mk, hk, ↓reduceDIte]
      · have hrev := hu_ge (k := ⟨k, h2⟩) (by dsimp; omega)
        rw [List.getElem_append_right (by simp [pureAdjWord]; omega)]
        simp only [pureAdjWord, List.length_map, List.length_reverse, List.length_ofFn,
          List.getElem_ofFn, bu, fu, hrev, negTestFn_conjTestFn_op, e, Equiv.coe_fn_mk, hk, ↓reduceDIte]
    have hcoeff_eq (β₁ : Fin p → Fin d) (β₂ : Fin q → Fin d) :
        (starRingEnd ℂ) (∏ i : Fin p, cptSpinorMatrix ρ (b₁ i) (α₁ i) (β₁ i)) *
          (∏ j : Fin q, cptSpinorMatrix ρ (b₂ j) (α₂ j) (β₂ j)) =
        cptPhaseScalar ρ ^ (m + 1) *
          ∏ k : Fin (m + 1), slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k) := by
      rw [map_prod]
      have hp_prod : (∏ i : Fin p, (starRingEnd ℂ) (cptSpinorMatrix ρ (b₁ i) (α₁ i) (β₁ i))) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.1 < p),
            (cptPhaseScalar ρ * slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
        refine (Finset.prod_bij (fun (i : Fin p) _ => (⟨p - 1 - i.1, by omega⟩ : Fin (m + 1)))
          (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => ⟨⟨p - 1 - k.1, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
          fun i _ => ?_)
        have hk : p - 1 - i.1 < p := by omega
        have hrev := hu_lt (k := ⟨p - 1 - i.1, by omega⟩) hk
        have hi_eq : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
        simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hi_eq]
        exact cptSpinorMatrix_star_eq hρ (b₁ i) (α₁ i) (β₁ i)
      have hq_prod : (∏ j : Fin q, cptSpinorMatrix ρ (b₂ j) (α₂ j) (β₂ j)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k.1 < p),
            (cptPhaseScalar ρ * slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
        refine (Finset.prod_bij (fun (j : Fin q) _ => (⟨p + j.1, by omega⟩ : Fin (m + 1)))
          (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun j₁ _ j₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => ⟨⟨k.1 - p, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
          fun j _ => ?_)
        have hk : ¬ p + j.1 < p := by omega
        have hrev := hu_ge (k := ⟨p + j.1, by omega⟩) (by dsimp; omega)
        have hj_eq : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
        simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hj_eq]
        rfl
      rw [hp_prod, hq_prod, Finset.prod_filter_mul_prod_filter_not, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [hw₁, hw₂, pureCptWordEval_ofFn, pureCptWordEval_ofFn]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc, inner_evalPureStarWord_eq_vac,
      hword_eq, hcoeff_eq]
    rw [← Fintype.sum_prod_type']
    have hreindex := Equiv.sum_comp e fun β : Fin (m + 1) → Fin d =>
      cptPhaseScalar ρ ^ (m + 1) *
        (∏ k : Fin (m + 1), slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (β k)) *
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), β k, negTestFnOp (fu (Fin.rev k)))) : H)⟫_ℂ
    rw [hreindex]
    simp_rw [mul_assoc, ← Finset.mul_sum, negTestFnOp]
    rw [← evalPureStarWord_vac_cpt F hρ hloc bu αu fu, ← hu_ofFn, ← inner_evalPureStarWord_eq_vac]

/-! ### Section 3: Dense Extension to Antiunitary Operator `generalCptOp : H ≃ₗᵢ⋆[ℂ] H` -/

/-- Borchers submodule spanned by all mixed field/adjoint monomial vectors `evalPureStarWord F w`. -/
def pureBorchersSubmodule (F : PureWightmanField4D ρ H) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun w : BorchersWord d => (evalPureStarWord F w : H))

lemma pureBorchersSubmodule_le_domain (F : PureWightmanField4D ρ H) :
    pureBorchersSubmodule F ≤ F.domain :=
  Submodule.span_le.mpr (by rintro _ ⟨w, rfl⟩; exact (evalPureStarWord F w).2)

lemma dense_pureBorchersSubmodule (F : StandardWightmanField4D ρ H) :
    Dense (pureBorchersSubmodule F.toPureWightmanField4D : Set H) := by
  have heq : (Set.range fun w : BorchersWord d => (evalPureStarWord F.toPureWightmanField4D w : H)) =
      localPureStarFieldMonomials F.toPureWightmanField4D Set.univ := by
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, fun _ _ => Set.subset_univ _, rfl⟩
    · rintro ⟨w, _, rfl⟩; exact ⟨w, rfl⟩
  unfold pureBorchersSubmodule; rw [heq]; exact F.vacuum_cyclic

private lemma denseRange_pureBorchersSubmodule (F : StandardWightmanField4D ρ H) :
    DenseRange (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL := by
  simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using dense_pureBorchersSubmodule F

private def pureCptLinComb (F : PureWightmanField4D ρ H) (c : BorchersWord d →₀ ℂ) : H :=
  c.sum fun w a => star a • (pureCptWordEval F w : H)

private lemma norm_pureCptLinComb_eq (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) (c : BorchersWord d →₀ ℂ) :
    ‖pureCptLinComb F.toPureWightmanField4D c‖ =
      ‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ := by
  have hsq : ((‖pureCptLinComb F.toPureWightmanField4D c‖ ^ 2 : ℝ) : ℂ) =
      ((‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ ^ 2 : ℝ) : ℂ) := by
    have hns (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hns, hns]; simp only [pureCptLinComb, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Complex.star_def, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
    rw [inner_pureCptWordEval_eq F hρ hloc w₂ w₁]; ring
  have hreal : ‖pureCptLinComb F.toPureWightmanField4D c‖ ^ 2 =
      ‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ ^ 2 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (pureCptLinComb F.toPureWightmanField4D c),
    norm_nonneg (c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H))]

private lemma pureCptLinComb_wd (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) {c₁ c₂ : BorchersWord d →₀ ℂ}
    (heq : (c₁.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)) =
      (c₂.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H))) :
    pureCptLinComb F.toPureWightmanField4D c₁ = pureCptLinComb F.toPureWightmanField4D c₂ := by
  have hsub : pureCptLinComb F.toPureWightmanField4D (c₁ - c₂) =
      pureCptLinComb F.toPureWightmanField4D c₁ - pureCptLinComb F.toPureWightmanField4D c₂ :=
    Finsupp.sum_sub_index fun _ _ _ => by rw [star_sub, sub_smul]
  have heval : ((c₁ - c₂).sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), heq, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hsub, norm_pureCptLinComb_eq F hρ hloc, heval, norm_zero]))

private lemma mem_borchers_iff (F : PureWightmanField4D ρ H) {v : H} :
    v ∈ pureBorchersSubmodule F ↔
      ∃ c : BorchersWord d →₀ ℂ, (c.sum fun x a => a • (evalPureStarWord F x : H)) = v :=
  Finsupp.mem_span_range_iff_exists_finsupp

private def pureCptDenseCLM (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) :
    pureBorchersSubmodule F.toPureWightmanField4D →SL[starRingEnd ℂ] H := by
  have hex (u : pureBorchersSubmodule F.toPureWightmanField4D) := (mem_borchers_iff F.toPureWightmanField4D).mp u.2
  refine LinearMap.mkContinuous
    { toFun := fun u => pureCptLinComb F.toPureWightmanField4D (hex u).choose
      map_add' := fun u v => by
        refine (pureCptLinComb_wd F hρ hloc (c₂ := (hex u).choose + (hex v).choose) ?_).trans
          (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [star_add, add_smul]))
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
          (hex u).choose_spec, (hex v).choose_spec]; exact (hex (u + v)).choose_spec
      map_smul' := fun a u => by
        refine (pureCptLinComb_wd F hρ hloc (c₂ := a • (hex u).choose) ?_).trans (by
          unfold pureCptLinComb; rw [Finsupp.sum_smul_index' (fun _ => by simp)]
          simp only [smul_eq_mul, star_mul', mul_smul, ← Finsupp.smul_sum]; rfl)
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        change _ = (hex u).choose.sum fun w b => (a * b) • (evalPureStarWord F.toPureWightmanField4D w : H)
        simp only [mul_smul, ← Finsupp.smul_sum, (hex u).choose_spec]; exact (hex (a • u)).choose_spec }
    1 (fun u => by
      rw [one_mul]; change ‖pureCptLinComb F.toPureWightmanField4D (hex u).choose‖ ≤ ‖u.1‖
      rw [norm_pureCptLinComb_eq F hρ hloc, (hex u).choose_spec])

/-- Continuous conjugate-linear CPT operator on `H` extending `evalPureStarWord F w ↦ pureCptWordEval F w`. -/
def generalCptCLM (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) : H →SL[starRingEnd ℂ] H :=
  (pureCptDenseCLM F hρ hloc).extend (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL

lemma generalCptCLM_evalPureStarWord (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hloc : RightStatisticsLocality F) (w : BorchersWord d) :
    generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D w : H) =
      (pureCptWordEval F.toPureWightmanField4D w : H) := by
  refine (ContinuousLinearMap.extend_eq (pureCptDenseCLM F hρ hloc) (denseRange_pureBorchersSubmodule F)
    isometry_subtype_coe.isUniformInducing ⟨_, Submodule.subset_span ⟨w, rfl⟩⟩).trans ?_
  dsimp only [pureCptDenseCLM, LinearMap.mkContinuous_apply]
  refine (pureCptLinComb_wd F hρ hloc (c₂ := Finsupp.single w (1 : ℂ)) ?_).trans (by simp [pureCptLinComb])
  simpa using ((mem_borchers_iff F.toPureWightmanField4D).mp
    (Submodule.subset_span ⟨w, rfl⟩ : (evalPureStarWord F.toPureWightmanField4D w : H) ∈
      pureBorchersSubmodule F.toPureWightmanField4D)).choose_spec

private lemma pureFieldOrAdj_mem_borchers (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d)
    (f : TestFn4D) (u : F.domain) (hu : (u : H) ∈ pureBorchersSubmodule F) :
    (pureFieldOrAdj F b α f u : H) ∈ pureBorchersSubmodule F := by
  obtain ⟨c, hc⟩ := (mem_borchers_iff F).mp hu
  have hu_dom : u = c.sum fun x a => a • evalPureStarWord F x := Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  rw [hu_dom, map_finsuppSum, Finsupp.sum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun x _ => by
    rw [map_smul, Submodule.coe_smul_of_tower]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, α, f) :: x, rfl⟩)

private lemma pureCptWordEval_mem_borchers (F : PureWightmanField4D ρ H) :
    ∀ w : BorchersWord d, (pureCptWordEval F w : H) ∈ pureBorchersSubmodule F
  | [] => Submodule.subset_span ⟨[], rfl⟩
  | (b, α, f) :: w' => by
      simp only [pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
        (pureFieldOrAdj_mem_borchers F (!b) β (cptTestFn f) _ (pureCptWordEval_mem_borchers F w'))

private lemma generalCptCLM_mem_borchers (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hloc : RightStatisticsLocality F)
    {v : H} (hv : v ∈ pureBorchersSubmodule F.toPureWightmanField4D) :
    generalCptCLM F hρ hloc v ∈ pureBorchersSubmodule F.toPureWightmanField4D := by
  obtain ⟨c, hc⟩ := (mem_borchers_iff F.toPureWightmanField4D).mp hv
  rw [← hc, map_finsuppSum]; refine Submodule.sum_mem _ fun x _ => ?_
  dsimp only; rw [map_smulₛₗ, generalCptCLM_evalPureStarWord]
  exact Submodule.smul_mem _ _ (pureCptWordEval_mem_borchers F.toPureWightmanField4D x)

private lemma generalCptCLM_pureFieldOrAdj_on_borchers (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hloc : RightStatisticsLocality F)
    (u : F.domain) (hu : (u : H) ∈ pureBorchersSubmodule F.toPureWightmanField4D)
    (b : Bool) (α : Fin d) (f : TestFn4D) :
    generalCptCLM F hρ hloc (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
      ∑ β : Fin d, cptSpinorMatrix ρ b α β •
        (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
          ⟨generalCptCLM F hρ hloc (u : H),
            pureBorchersSubmodule_le_domain F.toPureWightmanField4D
              (generalCptCLM_mem_borchers F hρ hloc hu)⟩ : H) := by
  obtain ⟨c, hc⟩ := (mem_borchers_iff F.toPureWightmanField4D).mp hu
  have hu_dom : u = c.sum fun x a => a • evalPureStarWord F.toPureWightmanField4D x :=
    Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  have hΘu : (⟨generalCptCLM F hρ hloc (u : H),
      pureBorchersSubmodule_le_domain F.toPureWightmanField4D
        (generalCptCLM_mem_borchers F hρ hloc hu)⟩ : F.domain) =
      c.sum fun x a => star a • pureCptWordEval F.toPureWightmanField4D x := Subtype.ext (by
    simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← hc, map_finsuppSum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only; rw [map_smulₛₗ, generalCptCLM_evalPureStarWord]; rfl)
  rw [hΘu, hu_dom, map_finsuppSum]
  simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smulₛₗ,
    Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw := generalCptCLM_evalPureStarWord F hρ hloc ((b, α, f) :: x)
  simp only [evalPureStarWord, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hw
  rw [hw, Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ => by
    simp only [smul_smul, Complex.star_def, RingHom.id_apply]; congr 1; ring

lemma generalCptCLM_sq_word (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hloc : RightStatisticsLocality F) (w : BorchersWord d) :
    generalCptCLM F hρ hloc (generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D w : H)) =
      ((-1 : ℂ) ^ (ρ.parity * w.length)) • (evalPureStarWord F.toPureWightmanField4D w : H) := by
  induction w with
  | nil =>
    simp only [evalPureStarWord, List.length_nil, mul_zero, pow_zero, one_smul]
    change generalCptCLM F hρ hloc (generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D [] : H)) = _
    rw [generalCptCLM_evalPureStarWord, show (pureCptWordEval F.toPureWightmanField4D [] : H) =
      (evalPureStarWord F.toPureWightmanField4D [] : H) from rfl, generalCptCLM_evalPureStarWord]; rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    rw [generalCptCLM_evalPureStarWord]
    have hcw_mem := pureCptWordEval_mem_borchers F.toPureWightmanField4D w'
    have hdom_eq : (⟨generalCptCLM F hρ hloc (pureCptWordEval F.toPureWightmanField4D w' : H),
        pureBorchersSubmodule_le_domain F.toPureWightmanField4D
          (generalCptCLM_mem_borchers F hρ hloc hcw_mem)⟩ : F.domain) =
        ((-1 : ℂ) ^ (ρ.parity * w'.length)) • evalPureStarWord F.toPureWightmanField4D w' :=
      Subtype.ext (by
        change generalCptCLM F hρ hloc (pureCptWordEval F.toPureWightmanField4D w' : H) = _
        rw [← generalCptCLM_evalPureStarWord F hρ hloc w', ih]; rfl)
    have hstep (β : Fin d) :
        generalCptCLM F hρ hloc
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            (pureCptWordEval F.toPureWightmanField4D w') : H) =
        ∑ γ : Fin d, cptSpinorMatrix ρ (!b) β γ •
          (((-1 : ℂ) ^ (ρ.parity * w'.length)) •
            (pureFieldOrAdj F.toPureWightmanField4D b γ f
              (evalPureStarWord F.toPureWightmanField4D w') : H)) := by
      have h1 := generalCptCLM_pureFieldOrAdj_on_borchers F hρ hloc
        (pureCptWordEval F.toPureWightmanField4D w') hcw_mem (!b) β (cptTestFn f)
      simpa [hdom_eq, cptTestFn_involutive, map_smul] using h1
    simp only [pureCptWordEval, evalPureStarWord, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      map_sum, map_smulₛₗ]
    simp_rw [hstep, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    calc ∑ γ : Fin d, ∑ β : Fin d,
            ((starRingEnd ℂ) (cptSpinorMatrix ρ b α β) * (cptSpinorMatrix ρ (!b) β γ * (-1 : ℂ) ^ (ρ.parity * w'.length))) •
              (pureFieldOrAdj F.toPureWightmanField4D b γ f (evalPureStarWord F.toPureWightmanField4D w') : H)
        = ∑ γ : Fin d,
            ((((cptSpinorMatrix ρ b).map star * cptSpinorMatrix ρ (!b)) α γ) * (-1 : ℂ) ^ (ρ.parity * w'.length)) •
              (pureFieldOrAdj F.toPureWightmanField4D b γ f (evalPureStarWord F.toPureWightmanField4D w') : H) :=
          Finset.sum_congr rfl fun γ _ => by
            rw [← Finset.sum_smul, Matrix.mul_apply, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun β _ => by simp [Matrix.map_apply]; ring
      _ = ((-1 : ℂ) ^ (ρ.parity * (w'.length + 1))) •
            (pureFieldOrAdj F.toPureWightmanField4D b α f (evalPureStarWord F.toPureWightmanField4D w') : H) := by
          rw [cptSpinorMatrix_conj_mul hρ b, Finset.sum_eq_single α]
          · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_add, pow_add]
            congr 1; ring
          · intro γ _ hγα; simp [Matrix.one_apply_ne hγα.symm]
          · intro h; exact absurd (Finset.mem_univ α) h

/-- **Unconditional Antiunitary CPT Operator `Θ : H ≃ₗᵢ⋆[ℂ] H`:**
Constructed for EVERY `StandardWightmanField4D ρ H` with `IsHolomorphicSpinorRep ρ` and
`RightStatisticsLocality F` (arbitrary integer or half-integer spin, zero spectral-measure,
density, growth, or extended-tube axioms). -/
def generalCptOp (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) : H ≃ₗᵢ⋆[ℂ] H := by
  have hde := denseRange_pureBorchersSubmodule F
  have hnorm (ψ : H) : ‖generalCptCLM F hρ hloc ψ‖ = ‖ψ‖ :=
    hde.induction_on ψ (isClosed_eq (continuous_norm.comp (generalCptCLM F hρ hloc).continuous) continuous_norm)
      fun u => by
        change ‖(pureCptDenseCLM F hρ hloc).extend (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL
          ((pureBorchersSubmodule F.toPureWightmanField4D).subtypeL u)‖ = ‖(u : H)‖
        rw [ContinuousLinearMap.extend_eq _ hde isometry_subtype_coe.isUniformInducing u]
        change ‖pureCptLinComb F.toPureWightmanField4D _‖ = ‖(u : H)‖
        rw [norm_pureCptLinComb_eq F hρ hloc]
        exact congr_arg norm ((mem_borchers_iff F.toPureWightmanField4D).mp u.2).choose_spec
  let T : H →SL[starRingEnd ℂ] H := generalCptCLM F hρ hloc
  have hfour (ψ : H) : T (T (T (T ψ))) = ψ :=
    hde.induction_on ψ
      (isClosed_eq (T.continuous.comp (T.continuous.comp (T.continuous.comp T.continuous))) continuous_id)
      fun u => by
        obtain ⟨c, hc⟩ := (mem_borchers_iff F.toPureWightmanField4D).mp u.2
        change T (T (T (T u.1))) = u.1
        rw [← hc, map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
        refine Finset.sum_congr rfl fun w _ => ?_; dsimp only
        rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, map_smulₛₗ, map_smulₛₗ,
          starRingEnd_self_apply, generalCptCLM_sq_word F hρ hloc w, map_smulₛₗ, map_smulₛₗ,
          starRingEnd_self_apply, generalCptCLM_sq_word F hρ hloc w, smul_smul, smul_smul, mul_assoc,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  exact ⟨⟨⟨⟨T, T.map_add⟩, T.map_smulₛₗ⟩, fun ψ => T (T (T ψ)), fun ψ => hfour ψ, fun ψ => hfour ψ⟩, hnorm⟩

lemma generalCptOp_apply (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) (ψ : H) :
    generalCptOp F hρ hloc ψ = generalCptCLM F hρ hloc ψ := rfl

lemma generalCptOp_poincare (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) (g : PoincareCover) (ψ : H) :
    generalCptOp F hρ hloc (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (generalCptOp F hρ hloc ψ) := by
  have hde := denseRange_pureBorchersSubmodule F
  have hcov (g' : PoincareCover) (b : Bool) (α : Fin d) (f : TestFn4D) (u : F.domain) :
      F.U g' (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
        ∑ β : Fin d, (slotSpinorRep ρ b).toRealRep g'.rot⁻¹ α β •
          (pureFieldOrAdj F.toPureWightmanField4D b β (poincareTestAct g' f)
            ⟨F.U g' (u : H), F.domain_poincare_inv g' u.2⟩ : H) := by
    cases b
    · simpa [pureFieldOrAdj, slotSpinorRep] using F.poincare_covariant g' α f u
    · simpa [pureFieldOrAdj, slotSpinorRep, conjSpinorRep_toRealRep] using
        F.fieldAdj_poincare_covariant g' α f u
  have hstar_slot (A : SL2C) (b : Bool) (α β : Fin d) :
      (starRingEnd ℂ) ((slotSpinorRep ρ b).toRealRep A α β) =
        (slotSpinorRep ρ (!b)).toRealRep A α β := by
    cases b <;> simp [slotSpinorRep, conjSpinorRep_toRealRep]
  have hword : ∀ w : BorchersWord d,
      (F.U g (evalPureStarWord F.toPureWightmanField4D w : H) ∈ pureBorchersSubmodule F.toPureWightmanField4D) ∧
      generalCptCLM F hρ hloc (F.U g (evalPureStarWord F.toPureWightmanField4D w : H)) =
        F.U ⟨g.rot, -g.trans⟩ (generalCptCLM F hρ hloc (evalPureStarWord F.toPureWightmanField4D w : H)) := by
    intro w; induction w with
    | nil =>
      refine ⟨by change F.U g F.Ω ∈ _; rw [F.Ω_inv g]; exact Submodule.subset_span ⟨[], rfl⟩, ?_⟩
      change generalCptCLM F hρ hloc (F.U g F.Ω) = F.U ⟨g.rot, -g.trans⟩ (generalCptCLM F hρ hloc F.Ω)
      rw [F.Ω_inv g, show F.Ω = (evalPureStarWord F.toPureWightmanField4D [] : H) from rfl,
        generalCptCLM_evalPureStarWord, pureCptWordEval, F.Ω_inv]
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      refine ⟨by rw [evalPureStarWord, hcov]; exact Submodule.sum_mem _ fun β _ =>
          Submodule.smul_mem _ _ (pureFieldOrAdj_mem_borchers F.toPureWightmanField4D b β _ _ ih.1), ?_⟩
      have hΘw' : (⟨generalCptCLM F hρ hloc (F.U g (evalPureStarWord F.toPureWightmanField4D w' : H)),
          pureBorchersSubmodule_le_domain F.toPureWightmanField4D
            (generalCptCLM_mem_borchers F hρ hloc ih.1)⟩ : F.domain) =
          ⟨F.U ⟨g.rot, -g.trans⟩ (pureCptWordEval F.toPureWightmanField4D w' : H),
            F.domain_poincare_inv _ (pureCptWordEval F.toPureWightmanField4D w').2⟩ :=
        Subtype.ext (by dsimp only; rw [ih.2, generalCptCLM_evalPureStarWord])
      have hstep (β : Fin d) :
          generalCptCLM F hρ hloc (pureFieldOrAdj F.toPureWightmanField4D b β (poincareTestAct g f)
            ⟨F.U g (evalPureStarWord F.toPureWightmanField4D w' : H),
              F.domain_poincare_inv g (evalPureStarWord F.toPureWightmanField4D w').2⟩ : H) =
          ∑ γ : Fin d, cptSpinorMatrix ρ b β γ •
            (pureFieldOrAdj F.toPureWightmanField4D (!b) γ (poincareTestAct ⟨g.rot, -g.trans⟩ (cptTestFn f))
              ⟨F.U ⟨g.rot, -g.trans⟩ (pureCptWordEval F.toPureWightmanField4D w' : H),
                F.domain_poincare_inv _ (pureCptWordEval F.toPureWightmanField4D w').2⟩ : H) := by
        simpa [hΘw', cptTestFn_poincare] using
          generalCptCLM_pureFieldOrAdj_on_borchers F hρ hloc
            ⟨F.U g (evalPureStarWord F.toPureWightmanField4D w' : H),
              F.domain_poincare_inv g (evalPureStarWord F.toPureWightmanField4D w').2⟩ ih.1 b β (poincareTestAct g f)
      rw [generalCptCLM_evalPureStarWord, evalPureStarWord, pureCptWordEval, hcov, map_sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, map_smulₛₗ]
      simp_rw [hstep, hcov]; simp only [Finset.smul_sum, smul_smul, hstar_slot]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_; rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
      have hmat := congr_fun (congr_fun (cptSpinorMatrix_comm_real ρ b g.rot⁻¹) α) γ
      simp only [Matrix.mul_apply] at hmat; exact hmat.symm
  refine hde.induction_on ψ
    (isClosed_eq ((generalCptOp F hρ hloc).continuous.comp (F.U g).continuous)
      ((F.U ⟨g.rot, -g.trans⟩).continuous.comp (generalCptOp F hρ hloc).continuous)) fun u => ?_
  obtain ⟨c, hc⟩ := (mem_borchers_iff F.toPureWightmanField4D).mp u.2
  change generalCptCLM F hρ hloc (F.U g u.1) = F.U ⟨g.rot, -g.trans⟩ (generalCptCLM F hρ hloc u.1)
  rw [← hc, map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun w _ => by
    dsimp only; rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, (hword w).2]

end OperatorConstruction
end
end SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
