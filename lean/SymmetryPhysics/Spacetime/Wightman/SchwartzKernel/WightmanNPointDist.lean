/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.SchwartzKernelTheorem
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardWightmanAxioms

/-!
# Unconditional General-Spinor `n`-Point Wightman Tempered Distributions

Applies `schwartz_kernel_theorem_4d` directly to any `F : StandardWightmanField4D ρ H` (arbitrary
spinor dimension `d : ℕ` and arbitrary representation `ρ : SpinorRep d`):

1. **Unconditional General-Spinor `n`-Point Wightman Tempered Distributions (`wightmanDist`):**
   For every `n : ℕ`, field/adjoint flags `b : Fin n → Bool`, and spinor indices `α : Fin n → Fin d`,
   constructs the unique tempered distribution `wightmanDist F b α : SchwartzConfig n →L[ℂ] ℂ`
   satisfying
   `wightmanDist F b α (prodSchwartz f) = ⟪F.Ω, evalPureStarWord F (List.ofFn ...)⟫_ℂ`.
2. **Exact Poincaré and Real `SL(2, ℂ)` Spinor Covariance (`wightmanDist_poincare_covariant`,
   `wightmanDist_trans_invariant`, `wightmanDist_sl2c_covariant`):**
   Tracks `ρ.toRealRep` on fields (`b k = false`) and `star (ρ.toRealRep)` on adjoint fields
   (`b k = true`) in all `n` spinor indices simultaneously.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open Filter Topology Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Simultaneous Poincaré Action and Spinor Matrix Entries -/

/-- Spinor representation matrix entry for field (`false` ↦ `ρ.toRealRep A`) or adjoint field
(`true` ↦ `star (ρ.toRealRep A)`). -/
def spinorOrConjEntry {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A : SL2C) (α β : Fin d) : ℂ :=
  if b then star (ρ.toRealRep A α β) else ρ.toRealRep A α β

/-- Simultaneous spacetime translation `(transConfigSchwartz n a Φ) x = Φ (fun k => x k - a)`. -/
def transConfigSchwartz (n : ℕ) (a : Momentum) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  ContinuousLinearEquiv.equivOfInverse
    (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => a))
    (SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => -a))
    (fun Φ => by ext x; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; ext k; simp)
    (fun Φ => by ext x; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; ext k; simp)

lemma transConfigSchwartz_apply {n : ℕ} (a : Momentum) (Φ : SchwartzConfig n) (x : Fin n → Momentum) :
    transConfigSchwartz n a Φ x = Φ (fun k => x k - a) := rfl

/-- Simultaneous Poincaré action `(poincareConfigSchwartz n g Φ) x = Φ (fun k => sl2Act g.rot⁻¹ (x k - g.trans))`. -/
def poincareConfigSchwartz (n : ℕ) (g : PoincareCover) : SchwartzConfig n ≃L[ℂ] SchwartzConfig n :=
  (sl2ActSchwartz n g.rot).trans (transConfigSchwartz n g.trans)

lemma poincareConfigSchwartz_apply {n : ℕ} (g : PoincareCover) (Φ : SchwartzConfig n) (x : Fin n → Momentum) :
    poincareConfigSchwartz n g Φ x = Φ (fun k => sl2Act g.rot⁻¹ (x k - g.trans)) := rfl

lemma poincareConfigSchwartz_prodSchwartz {n : ℕ} (g : PoincareCover) (f : Fin n → TestFn4D) :
    poincareConfigSchwartz n g (prodSchwartz f) = prodSchwartz (fun k => poincareTestAct g (f k)) := by
  ext x; rfl

lemma poincareConfigSchwartz_trans {n : ℕ} (a : Momentum) (Φ : SchwartzConfig n) :
    poincareConfigSchwartz n (poincareTrans a) Φ = transConfigSchwartz n a Φ := by
  ext x; simp [poincareConfigSchwartz_apply, transConfigSchwartz_apply, poincareTrans, sl2Act_one]

lemma poincareConfigSchwartz_rot {n : ℕ} (A : SL2C) (Φ : SchwartzConfig n) :
    poincareConfigSchwartz n (poincareRot A) Φ = sl2ActSchwartz n A Φ := by
  ext x; simp [poincareConfigSchwartz_apply, sl2ActSchwartz_apply, poincareRot]; rfl

private lemma poincareTestAct_inv_apply (g : PoincareCover) (f : TestFn4D) :
    poincareTestAct g⁻¹ (poincareTestAct g f) = f := by
  ext x
  simp only [poincareTestAct_apply]
  have hrot : (g⁻¹).rot = g.rot⁻¹ := rfl
  have htrans : (g⁻¹).trans = -(sl2Act g.rot⁻¹ g.trans) := rfl
  rw [hrot, inv_inv, htrans, sub_neg_eq_add, sl2Act_add, ← sl2Act_mul, mul_inv_cancel, sl2Act_one,
    add_sub_cancel_right, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]

/-! ### Section 2: Unconditional General-Spinor `n`-Point Wightman Tempered Distributions -/

/-- The `n`-linear Wightman vacuum expectation functional
`f ↦ ⟪F.Ω, evalPureStarWord F (List.ofFn fun k => (b k, α k, f k))⟫_ℂ`. -/
def wightmanMultilinear {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) :
    MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ :=
  (innerSL ℂ F.Ω).toLinearMap.compMultilinearMap (evalPureStarWordMLM F.toPureWightmanField4D b α)

lemma wightmanMultilinear_separately_continuous {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (k : Fin n) (f : Fin n → TestFn4D) :
    Continuous fun g : TestFn4D => wightmanMultilinear F b α (Function.update f k g) :=
  (innerSL ℂ F.Ω).continuous.comp (evalPureStarWord_separately_continuous F b α k f)

/-- **Unconditional General-Spinor `n`-Point Wightman Tempered Distribution:**
Constructed directly from `StandardWightmanField4D` via `schwartz_kernel_theorem_4d` for every
`n : ℕ`, every field/adjoint word `b : Fin n → Bool`, and every spinor multi-index `α : Fin n → Fin d`. -/
def wightmanDist {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) :
    SchwartzConfig n →L[ℂ] ℂ :=
  schwartzKernelDist (wightmanMultilinear F b α) (wightmanMultilinear_separately_continuous F b α)

lemma wightmanDist_prodSchwartz {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (f : Fin n → TestFn4D) :
    wightmanDist F b α (prodSchwartz f) =
      ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ :=
  schwartzKernelDist_prodSchwartz (wightmanMultilinear F b α)
    (wightmanMultilinear_separately_continuous F b α) f

theorem wightmanDist_unique {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    {W : SchwartzConfig n →L[ℂ] ℂ}
    (hW : ∀ f : Fin n → TestFn4D, W (prodSchwartz f) =
      ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ) :
    W = wightmanDist F b α :=
  temperedDist_ext_prodSchwartz fun f => (hW f).trans (wightmanDist_prodSchwartz F b α f).symm

private lemma pureFieldOrAdj_poincare_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (g : PoincareCover) (b : Bool) (α : Fin d) (f : TestFn4D)
    (ψ : F.domain) :
    F.U g (pureFieldOrAdj F b α f ψ : H) =
      ∑ β : Fin d, spinorOrConjEntry ρ b g.rot⁻¹ α β •
        (pureFieldOrAdj F b β (poincareTestAct g f)
          ⟨F.U g (ψ : H), F.domain_poincare_inv g ψ.2⟩ : H) := by
  cases b
  · simpa [pureFieldOrAdj, spinorOrConjEntry] using F.poincare_covariant g α f ψ
  · simpa [pureFieldOrAdj, spinorOrConjEntry] using F.fieldAdj_poincare_covariant g α f ψ

/-- Operator-level Poincaré covariance for arbitrary `n`-point mixed field/adjoint Borchers words. -/
lemma evalPureStarWord_poincare_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (g : PoincareCover) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      F.U g (evalPureStarWord F (List.ofFn fun k => (b k, α k, f k)) : H) =
        ∑ β : Fin n → Fin d,
          (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot⁻¹ (α k) (β k)) •
            (evalPureStarWord F (List.ofFn fun k => (b k, β k, poincareTestAct g (f k))) : H)
  | 0, _, _, _ => by
    simp only [List.ofFn_zero, evalPureStarWord, F.Ω_inv, Finset.univ_unique, Finset.sum_singleton,
      Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | n + 1, b, α, f => by
    simp only [List.ofFn_succ, evalPureStarWord]
    rw [pureFieldOrAdj_poincare_covariant F g (b 0) (α 0) (f 0)]
    have htail_dom (hmem : F.U g (evalPureStarWord F (List.ofFn fun k : Fin n => (b k.succ, α k.succ, f k.succ)) : H) ∈ F.domain) :
        (⟨F.U g (evalPureStarWord F (List.ofFn fun k : Fin n => (b k.succ, α k.succ, f k.succ)) : H),
          hmem⟩ : F.domain) =
        ∑ β' : Fin n → Fin d,
          (∏ k : Fin n, spinorOrConjEntry ρ (b k.succ) g.rot⁻¹ (α k.succ) (β' k)) •
            evalPureStarWord F (List.ofFn fun k : Fin n => (b k.succ, β' k, poincareTestAct g (f k.succ))) := by
      apply Subtype.ext
      dsimp only
      rw [evalPureStarWord_poincare_covariant F g (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ)]
      simp only [Submodule.coe_sum, Submodule.coe_smul]
    simp_rw [htail_dom, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.smul_sum, smul_smul]
    let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun β => (β 0, fun j => β j.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun β => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (Equiv.sum_comp e fun β : Fin (n + 1) → Fin d =>
        (∏ k : Fin (n + 1), spinorOrConjEntry ρ (b k) g.rot⁻¹ (α k) (β k)) •
          (pureFieldOrAdj F (b 0) (β 0) (poincareTestAct g (f 0))
            (evalPureStarWord F (List.ofFn fun i : Fin n =>
              (b i.succ, β i.succ, poincareTestAct g (f i.succ)))) : H))
    rw [Fin.prod_univ_succ]; rfl

/-- **Full General-Spinor `n`-Point Poincaré Covariance of `wightmanDist`:**
For every `g : PoincareCover`, `b : Fin n → Bool`, `α : Fin n → Fin d`, and `Φ : SchwartzConfig n`,
`wightmanDist F b α (poincareConfigSchwartz n g Φ) = ∑ β, (∏ k, spinorOrConjEntry ρ (b k) g.rot (α k) (β k)) * wightmanDist F b β Φ`. -/
theorem wightmanDist_poincare_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (g : PoincareCover) (Φ : SchwartzConfig n) :
    wightmanDist F b α (poincareConfigSchwartz n g Φ) =
      ∑ β : Fin n → Fin d,
        (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot (α k) (β k)) * wightmanDist F b β Φ := by
  let L₁ : SchwartzConfig n →L[ℂ] ℂ :=
    (wightmanDist F b α).comp (poincareConfigSchwartz n g).toContinuousLinearMap
  let L₂ : SchwartzConfig n →L[ℂ] ℂ :=
    ∑ β : Fin n → Fin d,
      (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot (α k) (β k)) • wightmanDist F b β
  suffices h : L₁ = L₂ by
    have hΦ := congr_arg (fun L : SchwartzConfig n →L[ℂ] ℂ => L Φ) h
    simpa [L₁, L₂, sum_apply] using hΦ
  refine temperedDist_ext_prodSchwartz fun f => ?_
  simp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    sum_apply, smul_apply, smul_eq_mul]
  rw [poincareConfigSchwartz_prodSchwartz, wightmanDist_prodSchwartz]
  have hinv : ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k => (b k, α k, poincareTestAct g (f k))) : H)⟫_ℂ =
      ⟪F.Ω, F.U g⁻¹ (evalPureStarWord F.toPureWightmanField4D
        (List.ofFn fun k => (b k, α k, poincareTestAct g (f k))) : H)⟫_ℂ := by
    conv_rhs => rw [← F.Ω_inv g⁻¹]
    exact ((F.U g⁻¹).inner_map_map _ _).symm
  rw [hinv, evalPureStarWord_poincare_covariant F.toPureWightmanField4D g⁻¹ b α (fun k => poincareTestAct g (f k)),
    inner_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [inner_smul_right, wightmanDist_prodSchwartz]
  have hrot : (g⁻¹).rot⁻¹ = g.rot := inv_inv g.rot
  simp_rw [hrot, poincareTestAct_inv_apply]

/-- **Simultaneous Translation Invariance of `wightmanDist`.** -/
theorem wightmanDist_trans_invariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (a : Momentum) (Φ : SchwartzConfig n) :
    wightmanDist F b α (transConfigSchwartz n a Φ) = wightmanDist F b α Φ := by
  rw [← poincareConfigSchwartz_trans, wightmanDist_poincare_covariant]
  have h1 : ∀ k : Fin n, ∀ β : Fin d,
      spinorOrConjEntry ρ (b k) (poincareTrans a).rot (α k) β = if α k = β then 1 else 0 := fun k β => by
    have hrot : (poincareTrans a).rot = 1 := rfl
    rw [hrot]; cases b k <;> simp [spinorOrConjEntry, Matrix.one_apply]
  simp_rw [h1]
  have hprod (β : Fin n → Fin d) :
      (∏ k : Fin n, (if α k = β k then (1 : ℂ) else 0)) = if β = α then 1 else 0 := by
    by_cases hβα : β = α
    · subst hβα; simp
    · rw [if_neg hβα]
      have hex : ∃ k : Fin n, α k ≠ β k := by
        by_contra hall; push Not at hall
        exact hβα (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hprod]
  simp

/-- **Real `SL(2, ℂ)` Spinor Covariance of `wightmanDist`** for general mixed field/adjoint words. -/
theorem wightmanDist_sl2c_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (A : SL2C) (Φ : SchwartzConfig n) :
    wightmanDist F b α (sl2ActSchwartz n A Φ) =
      ∑ β : Fin n → Fin d,
        (∏ k : Fin n, spinorOrConjEntry ρ (b k) A (α k) (β k)) * wightmanDist F b β Φ := by
  rw [← poincareConfigSchwartz_rot, wightmanDist_poincare_covariant]; rfl

/-- Specialization of `wightmanDist_sl2c_covariant` to pure-field words (`b = fun _ => false`),
matching the `ρ.holoRep (realSL2CEmbed A)` convention of `UnconditionalNPointWightmanCPT`. -/
theorem wightmanDist_sl2c_covariant_pure {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (α : Fin n → Fin d)
    (A : SL2C) (Φ : SchwartzConfig n) :
    wightmanDist F (fun _ => false) α (sl2ActSchwartz n A Φ) =
      ∑ β : Fin n → Fin d,
        (∏ k : Fin n, ρ.holoRep (realSL2CEmbed A) (α k) (β k)) *
          wightmanDist F (fun _ => false) β Φ :=
  wightmanDist_sl2c_covariant F (fun _ => false) α A Φ

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
