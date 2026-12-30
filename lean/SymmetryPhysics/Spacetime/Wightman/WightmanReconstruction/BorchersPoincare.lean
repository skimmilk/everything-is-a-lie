/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.BorchersGNS
import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.PoincareSchwartzCont

/-!
# Reconstructed Unitary Poincaré Representation, Field Covariance, and Strong Continuity

Constructs the unitary representation `reconstructedU S : PoincareCover →* (H_W →ₗᵢ[ℂ] H_W)`
(and unitary equivalence `reconstructedUEquiv S : PoincareCover → (H_W ≃ₗᵢ[ℂ] H_W)`) on the GNS
Hilbert space `ReconstructedHilbert S` directly from `S.poincare_cov`:

1. **Borchers-Algebra Poincaré Action (`poincareWordAct`, `poincareAlgAct`):**
   Exact group action on `BorchersAlg d` intertwining `leftMulAlg` with `spinorOrConjEntry` and
   `poincareTestAct`, preserving `borchersInner S` (`borchersInner_poincareAlgAct`).
2. **Unitary Extension (`reconstructedU`, `reconstructedUEquiv`):**
   Descends to `GNSQuot S` as a linear isometry and extends by completion to `ReconstructedHilbert S`,
   fixing `reconstructedΩ S`, preserving `reconstructedDomain S`, and proving exact field Poincaré
   covariance (`reconstructedField_poincare_covariant`).
3. **Strong Continuity (`reconstructedU_trans_cont`, `reconstructedU_continuous`):**
   Proves unconditional strong continuity of spacetime translations `a ↦ reconstructedU S (poincareTrans a) ψ`
   for arbitrary `ρ : SpinorRep d`, and full strong continuity of `g ↦ reconstructedU S g ψ` on
   `PoincareCover` whenever `Continuous ρ.toRealRep`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Spinor Matrix Identities and Poincaré Action on `BorchersAlg d` -/

lemma spinorOrConjEntry_one {d : ℕ} (ρ : SpinorRep d) (b : Bool) (α β : Fin d) :
    spinorOrConjEntry ρ b 1 α β = if α = β then 1 else 0 := by cases b <;> simp [spinorOrConjEntry, Matrix.one_apply]
lemma spinorOrConjEntry_mul {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A B : SL2C) (α γ : Fin d) :
    ∑ β : Fin d, spinorOrConjEntry ρ b A α β * spinorOrConjEntry ρ b B β γ =
      spinorOrConjEntry ρ b (A * B) α γ := by
  cases b <;> simp [spinorOrConjEntry, map_mul, Matrix.mul_apply, star_sum, star_mul']
lemma star_spinorOrConjEntry {d : ℕ} (ρ : SpinorRep d) (b : Bool) (A : SL2C) (α β : Fin d) :
    star (spinorOrConjEntry ρ b A α β) = spinorOrConjEntry ρ (!b) A α β := by cases b <;> simp [spinorOrConjEntry]
lemma poincareTestAct_one (f : TestFn4D) : poincareTestAct 1 f = f := by
  ext x; have h1 : (1 : PoincareCover).rot = 1 := rfl; have h2 : (1 : PoincareCover).trans = 0 := rfl
  simp [poincareTestAct_apply, h1, h2, sl2Act_one]

lemma poincareTestAct_mul (g₁ g₂ : PoincareCover) (f : TestFn4D) :
    poincareTestAct g₁ (poincareTestAct g₂ f) = poincareTestAct (g₁ * g₂) f := by
  ext x; simp only [poincareTestAct_apply]
  have hrot : (g₁ * g₂).rot = g₁.rot * g₂.rot := rfl
  have htrans : (g₁ * g₂).trans = g₁.trans + sl2Act g₁.rot g₂.trans := rfl
  have hsub : sl2Act g₁.rot⁻¹ (x - g₁.trans - sl2Act g₁.rot g₂.trans) =
      sl2Act g₁.rot⁻¹ (x - g₁.trans) - g₂.trans := by
    change sl2ActCLE g₁.rot⁻¹ (x - g₁.trans - sl2Act g₁.rot g₂.trans) = _
    rw [map_sub]
    change sl2Act g₁.rot⁻¹ (x - g₁.trans) - sl2Act g₁.rot⁻¹ (sl2Act g₁.rot g₂.trans) = _
    rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]
  rw [hrot, htrans, mul_inv_rev, sl2Act_mul, ← sub_sub, hsub]

lemma conjTestFn_poincareTestAct (g : PoincareCover) (f : TestFn4D) :
    conjTestFn (poincareTestAct g f) = poincareTestAct g (conjTestFn f) := rfl

private lemma list_ofFn_append {α : Type*} {p q : ℕ} (u : Fin p → α) (v : Fin q → α) :
    List.ofFn u ++ List.ofFn v = List.ofFn (Fin.append u v) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < p + q := by simpa using h2
  by_cases hlt : i < p
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn,
      show (⟨i, hi⟩ : Fin (p + q)) = Fin.castAdd q ⟨i, hlt⟩ from Fin.ext rfl, Fin.append_left]
  · have hge : p ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn, List.getElem_ofFn,
      show (⟨i, hi⟩ : Fin (p + q)) = Fin.natAdd p ⟨i - p, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]; simp

private lemma fin_append_triple {d p q : ℕ}
    (b₁ : Fin p → Bool) (α₁ : Fin p → Fin d) (f₁ : Fin p → TestFn4D)
    (b₂ : Fin q → Bool) (α₂ : Fin q → Fin d) (f₂ : Fin q → TestFn4D) :
    Fin.append (fun i => (b₁ i, α₁ i, f₁ i)) (fun j => (b₂ j, α₂ j, f₂ j)) =
      fun k => (Fin.append b₁ b₂ k, Fin.append α₁ α₂ k, Fin.append f₁ f₂ k) := by
  funext k; refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Recursive Poincaré action on a single Borchers word. -/
def poincareWordAct {d : ℕ} (ρ : SpinorRep d) (g : PoincareCover) : ReconWord d → BorchersAlg d
  | [] => wordSingle []
  | (b, α, f) :: w =>
      ∑ β : Fin d, spinorOrConjEntry ρ b g.rot⁻¹ α β •
        leftMulAlg b β (poincareTestAct g f) (poincareWordAct ρ g w)

/-- Linear Poincaré action on `BorchersAlg d`. -/
def poincareAlgAct {d : ℕ} (ρ : SpinorRep d) (g : PoincareCover) :
    BorchersAlg d →ₗ[ℂ] BorchersAlg d :=
  Finsupp.linearCombination ℂ (poincareWordAct ρ g)

lemma poincareAlgAct_wordSingle {d : ℕ} (ρ : SpinorRep d) (g : PoincareCover) (w : ReconWord d) :
    poincareAlgAct ρ g (wordSingle w) = poincareWordAct ρ g w := by
  simp [poincareAlgAct, wordSingle]

lemma poincareAlgAct_leftMul {d : ℕ} (ρ : SpinorRep d) (g : PoincareCover)
    (b : Bool) (α : Fin d) (f : TestFn4D) (x : BorchersAlg d) :
    poincareAlgAct ρ g (leftMulAlg b α f x) =
      ∑ β : Fin d, spinorOrConjEntry ρ b g.rot⁻¹ α β •
        leftMulAlg b β (poincareTestAct g f) (poincareAlgAct ρ g x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add, Finset.sum_add_distrib]
  | single w c =>
    rw [leftMulAlg_single]
    simp only [poincareAlgAct, Finsupp.linearCombination_single, poincareWordAct,
      map_smul, Finset.smul_sum, smul_comm c]

lemma poincareAlgAct_one {d : ℕ} (ρ : SpinorRep d) :
    poincareAlgAct ρ 1 = LinearMap.id := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  rw [show Finsupp.single w (1 : ℂ) = wordSingle w from rfl, poincareAlgAct_wordSingle]
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    simp only [poincareWordAct, ih, poincareTestAct_one]
    have hrot : (1 : PoincareCover).rot⁻¹ = 1 := by change (1 : SL2C)⁻¹ = 1; exact inv_one
    simp_rw [hrot, spinorOrConjEntry_one]
    simp [wordSingle, leftMulAlg_single]

lemma poincareAlgAct_mul {d : ℕ} (ρ : SpinorRep d) (g₁ g₂ : PoincareCover) :
    poincareAlgAct ρ (g₁ * g₂) = (poincareAlgAct ρ g₁).comp (poincareAlgAct ρ g₂) := by
  refine Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [show Finsupp.single w (1 : ℂ) = wordSingle w from rfl, poincareAlgAct_wordSingle,
    poincareAlgAct_wordSingle]
  induction w with
  | nil => simp [poincareWordAct, poincareAlgAct_wordSingle]
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    simp only [poincareWordAct, ih, map_sum, map_smul, poincareAlgAct_leftMul,
      Finset.smul_sum, smul_smul, poincareTestAct_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [← Finset.sum_smul]; congr 1
    rw [show (g₁ * g₂).rot⁻¹ = g₂.rot⁻¹ * g₁.rot⁻¹ from mul_inv_rev g₁.rot g₂.rot, spinorOrConjEntry_mul]

lemma poincareWordAct_trans {d : ℕ} (ρ : SpinorRep d) (a : Momentum) (w : ReconWord d) :
    poincareWordAct ρ (poincareTrans a) w =
      wordSingle (w.map fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    simp only [poincareWordAct, ih, List.map_cons]
    have hrot : (poincareTrans a).rot⁻¹ = 1 := by simp [poincareTrans]
    simp_rw [hrot, spinorOrConjEntry_one]
    simp [wordSingle, leftMulAlg_single]

lemma poincareWordAct_ofFn {d : ℕ} (ρ : SpinorRep d) (g : PoincareCover) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      poincareWordAct ρ g (List.ofFn fun k : Fin n => (b k, α k, f k)) =
        ∑ β : Fin n → Fin d,
          (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot⁻¹ (α k) (β k)) •
            wordSingle (List.ofFn fun k : Fin n => (b k, β k, poincareTestAct g (f k)))
  | 0, _, _, _ => by simp [poincareWordAct, Finset.univ_unique]
  | n + 1, b, α, f => by
    simp only [List.ofFn_succ, poincareWordAct,
      poincareWordAct_ofFn ρ g (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ),
      map_sum, map_smul, Finset.smul_sum, smul_smul]
    let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun β => (β 0, fun j => β j.succ)
        left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
        right_inv := fun β => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      (Equiv.sum_comp e fun β : Fin (n + 1) → Fin d =>
        (∏ k : Fin (n + 1), spinorOrConjEntry ρ (b k) g.rot⁻¹ (α k) (β k)) •
          wordSingle ((b 0, β 0, poincareTestAct g (f 0)) ::
            List.ofFn fun k : Fin n => (b k.succ, β k.succ, poincareTestAct g (f k.succ))))
    rw [Fin.prod_univ_succ]; simp [e, wordSingle, leftMulAlg_single]

/-! ### Section 2: Poincaré Invariance of `borchersInner` and Unitary Extension to `ReconstructedHilbert` -/

section UnitaryPoincare

variable {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ)

private lemma borchersInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → BorchersAlg d) (y : BorchersAlg d) :
    borchersInner S (∑ i ∈ s, u i) y = ∑ i ∈ s, borchersInner S (u i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [borchersInner_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, borchersInner_add_left, ih, Finset.sum_insert ha]

private lemma borchersInner_sum_right {ι : Type*} (s : Finset ι) (x : BorchersAlg d) (v : ι → BorchersAlg d) :
    borchersInner S x (∑ i ∈ s, v i) = ∑ i ∈ s, borchersInner S x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [borchersInner_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, borchersInner_add_right, ih, Finset.sum_insert ha]

private lemma borchersInner_poincareWordAct (g : PoincareCover) (w₁ w₂ : ReconWord d) :
    borchersInner S (poincareWordAct ρ g w₁) (poincareWordAct ρ g w₂) =
      borchersInner S (wordSingle w₁) (wordSingle w₂) := by
  let p : ℕ := w₁.length; let q : ℕ := w₂.length
  let b₁ : Fin p → Bool := fun i => w₁[i.1].1
  let α₁ : Fin p → Fin d := fun i => w₁[i.1].2.1
  let f₁ : Fin p → TestFn4D := fun i => w₁[i.1].2.2
  let b₂ : Fin q → Bool := fun j => w₂[j.1].1
  let α₂ : Fin q → Fin d := fun j => w₂[j.1].2.1
  let f₂ : Fin q → TestFn4D := fun j => w₂[j.1].2.2
  have hw₁ : w₁ = List.ofFn fun i : Fin p => (b₁ i, α₁ i, f₁ i) :=
    List.ext_getElem (by simp [p]) fun i _ _ => by simp [b₁, α₁, f₁]
  have hw₂ : w₂ = List.ofFn fun j : Fin q => (b₂ j, α₂ j, f₂ j) :=
    List.ext_getElem (by simp [q]) fun j _ _ => by simp [b₂, α₂, f₂]
  rw [hw₁, hw₂, poincareWordAct_ofFn, poincareWordAct_ofFn, borchersInner_sum_left]
  simp_rw [borchersInner_sum_right, borchersInner_smul_left, borchersInner_smul_right, borchersInner_wordSingle]
  let bu : Fin (p + q) → Bool := Fin.append (fun i => !(b₁ (Fin.rev i))) b₂
  let αu : Fin (p + q) → Fin d := Fin.append (fun i => α₁ (Fin.rev i)) α₂
  let fu : Fin (p + q) → TestFn4D := Fin.append (fun i => conjTestFn (f₁ (Fin.rev i))) f₂
  let e : (Fin p → Fin d) × (Fin q → Fin d) ≃ (Fin (p + q) → Fin d) :=
    { toFun := fun β => Fin.append (fun i => β.1 (Fin.rev i)) β.2
      invFun := fun β => (fun i => β (Fin.castAdd q (Fin.rev i)), fun j => β (Fin.natAdd p j))
      left_inv := fun ⟨β₁, β₂⟩ => Prod.ext
        (funext fun i => by simp [Fin.append_left]) (funext fun j => by simp [Fin.append_right])
      right_inv := fun β => funext fun k => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  have hterm (β₁ : Fin p → Fin d) (β₂ : Fin q → Fin d) :
      star (∏ i : Fin p, spinorOrConjEntry ρ (b₁ i) g.rot⁻¹ (α₁ i) (β₁ i)) *
        ((∏ j : Fin q, spinorOrConjEntry ρ (b₂ j) g.rot⁻¹ (α₂ j) (β₂ j)) *
          evalWordDist S.W (wordAdj (List.ofFn fun i : Fin p => (b₁ i, β₁ i, poincareTestAct g (f₁ i))) ++
            List.ofFn fun j : Fin q => (b₂ j, β₂ j, poincareTestAct g (f₂ j)))) =
      (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (e (β₁, β₂) k)) *
        S.W bu (e (β₁, β₂)) (poincareConfigSchwartz (p + q) g (prodSchwartz fu)) := by
    have hstar : star (∏ i : Fin p, spinorOrConjEntry ρ (b₁ i) g.rot⁻¹ (α₁ i) (β₁ i)) =
        ∏ i : Fin p, spinorOrConjEntry ρ (!(b₁ (Fin.rev i))) g.rot⁻¹ (α₁ (Fin.rev i)) (β₁ (Fin.rev i)) := by
      rw [star_prod]
      refine (Equiv.prod_comp Fin.revPerm fun i : Fin p =>
        star (spinorOrConjEntry ρ (b₁ i) g.rot⁻¹ (α₁ i) (β₁ i))).symm.trans
        (Finset.prod_congr rfl fun i _ => star_spinorOrConjEntry ρ (b₁ (Fin.rev i)) g.rot⁻¹ _ _)
    have hprod_split :
        (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (e (β₁, β₂) k)) =
          (∏ i : Fin p, spinorOrConjEntry ρ (!(b₁ (Fin.rev i))) g.rot⁻¹ (α₁ (Fin.rev i)) (β₁ (Fin.rev i))) *
          (∏ j : Fin q, spinorOrConjEntry ρ (b₂ j) g.rot⁻¹ (α₂ j) (β₂ j)) := by
      rw [Fin.prod_univ_add]
      congr 1 <;> refine Finset.prod_congr rfl fun k _ => by simp [bu, αu, e, Fin.append_left, Fin.append_right]
    have hword : wordAdj (List.ofFn fun i : Fin p => (b₁ i, β₁ i, poincareTestAct g (f₁ i))) ++
          (List.ofFn fun j : Fin q => (b₂ j, β₂ j, poincareTestAct g (f₂ j))) =
        List.ofFn fun k : Fin (p + q) => (bu k, e (β₁, β₂) k, poincareTestAct g (fu k)) := by
      rw [wordAdj_ofFn, list_ofFn_append, fin_append_triple]
      refine congrArg List.ofFn (funext fun k => ?_)
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp [bu, fu, e, Fin.append_left, conjTestFn_poincareTestAct]
      · simp [bu, fu, e, Fin.append_right]
    rw [hstar, hword, evalWordDist_ofFn, poincareConfigSchwartz_prodSchwartz, hprod_split, mul_assoc]
  rw [← Fintype.sum_prod_type']
  refine (Finset.sum_congr rfl fun β _ => hterm β.1 β.2).trans ?_
  rw [Equiv.sum_comp e fun β : Fin (p + q) → Fin d =>
    (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (β k)) *
      S.W bu β (poincareConfigSchwartz (p + q) g (prodSchwartz fu))]
  simp_rw [S.poincare_cov, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcollapse (γ : Fin (p + q) → Fin d) :
      (∑ β : Fin (p + q) → Fin d,
        (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (β k)) *
          ((∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot (β k) (γ k)) *
            S.W bu γ (prodSchwartz fu))) =
      (if γ = αu then 1 else 0) * S.W bu γ (prodSchwartz fu) := by
    have hfac (β : Fin (p + q) → Fin d) :
        (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (β k)) *
          ((∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot (β k) (γ k)) *
            S.W bu γ (prodSchwartz fu)) =
        (∏ k : Fin (p + q), spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) (β k) *
          spinorOrConjEntry ρ (bu k) g.rot (β k) (γ k)) * S.W bu γ (prodSchwartz fu) := by
      rw [Finset.prod_mul_distrib, mul_assoc]
    simp_rw [hfac, ← Finset.sum_mul]; congr 1
    rw [← Fintype.prod_sum (fun k b => spinorOrConjEntry ρ (bu k) g.rot⁻¹ (αu k) b *
      spinorOrConjEntry ρ (bu k) g.rot b (γ k))]
    simp_rw [spinorOrConjEntry_mul, inv_mul_cancel, spinorOrConjEntry_one]
    by_cases hγα : γ = αu
    · subst hγα; simp
    · rw [if_neg hγα]
      have hex : ∃ k : Fin (p + q), αu k ≠ γ k := by
        by_contra hall; push Not at hall; exact hγα (funext fun k => (hall k).symm)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hcollapse]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [wordAdj_ofFn, list_ofFn_append, fin_append_triple, evalWordDist_ofFn]

/-- Exact Poincaré invariance of the Borchers sesquilinear form. -/
theorem borchersInner_poincareAlgAct (g : PoincareCover) (x y : BorchersAlg d) :
    borchersInner S (poincareAlgAct ρ g x) (poincareAlgAct ρ g y) = borchersInner S x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [borchersInner_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, borchersInner_add_left, ih₁, ih₂]
  | single w₁ c₁ =>
    induction y using Finsupp.induction_linear with
    | zero => simp [borchersInner_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, borchersInner_add_right, ih₁, ih₂]
    | single w₂ c₂ =>
      have hx : Finsupp.single w₁ c₁ = c₁ • wordSingle w₁ := by simp [wordSingle]
      have hy : Finsupp.single w₂ c₂ = c₂ • wordSingle w₂ := by simp [wordSingle]
      rw [hx, hy, map_smul, map_smul, borchersInner_smul_left, borchersInner_smul_right,
        borchersInner_smul_left, borchersInner_smul_right,
        poincareAlgAct_wordSingle, poincareAlgAct_wordSingle, borchersInner_poincareWordAct]

private lemma poincareAlgAct_mem_gnsNullSpace (g : PoincareCover) {x : BorchersAlg d}
    (hx : x ∈ gnsNullSpace S) : poincareAlgAct ρ g x ∈ gnsNullSpace S := by
  rw [mem_gnsNullSpace_iff] at hx ⊢
  rw [borchersInner_poincareAlgAct, hx]

/-- Linear map on `GNSQuot S` induced by `poincareAlgAct ρ g`. -/
def gnsQuotULM (g : PoincareCover) : GNSQuot S →ₗ[ℂ] GNSQuot S :=
  Submodule.mapQ (gnsNullSpace S) (gnsNullSpace S) (poincareAlgAct ρ g)
    (fun _ hx => poincareAlgAct_mem_gnsNullSpace S g hx)

/-- Linear isometry on `GNSQuot S` induced by `poincareAlgAct ρ g`. -/
def gnsQuotU (g : PoincareCover) : GNSQuot S →ₗᵢ[ℂ] GNSQuot S where
  toLinearMap := gnsQuotULM S g
  norm_map' q := by
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q
    have hsq : ‖gnsQuotULM S g (gnsQuotMk S x)‖ ^ 2 = ‖gnsQuotMk S x‖ ^ 2 := by
      change ‖gnsQuotMk S (poincareAlgAct ρ g x)‖ ^ 2 = ‖gnsQuotMk S x‖ ^ 2
      have h1 : ⟪gnsQuotMk S (poincareAlgAct ρ g x), gnsQuotMk S (poincareAlgAct ρ g x)⟫_ℂ =
          ⟪gnsQuotMk S x, gnsQuotMk S x⟫_ℂ := by
        rw [gnsQuot_inner_mk, gnsQuot_inner_mk, borchersInner_poincareAlgAct]
      have hre := congrArg (RCLike.re (K := ℂ)) h1
      simpa only [inner_self_eq_norm_sq] using hre
    nlinarith [norm_nonneg (gnsQuotMk S x), norm_nonneg (gnsQuotULM S g (gnsQuotMk S x))]

lemma gnsQuotU_mk (g : PoincareCover) (x : BorchersAlg d) :
    gnsQuotU S g (gnsQuotMk S x) = gnsQuotMk S (poincareAlgAct ρ g x) := rfl
/-- Extend a linear isometry `T : GNSQuot S →ₗᵢ[ℂ] GNSQuot S` to `ReconstructedHilbert S`. -/
def completeGNSIsometry (T : GNSQuot S →ₗᵢ[ℂ] GNSQuot S) :
    ReconstructedHilbert S →ₗᵢ[ℂ] ReconstructedHilbert S :=
  let f : ReconstructedHilbert S → ReconstructedHilbert S := UniformSpace.Completion.map T
  have hf_cont : Continuous f := UniformSpace.Completion.continuous_map
  have hf_coe (q : GNSQuot S) : f (q : ReconstructedHilbert S) = (T q : ReconstructedHilbert S) :=
    UniformSpace.Completion.map_coe T.isometry.uniformContinuous q
  { toFun := f
    map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
      (isClosed_eq (hf_cont.comp continuous_add) ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd)))
      fun a b => by
        change f ((a : ReconstructedHilbert S) + (b : ReconstructedHilbert S)) = f a + f b
        rw [← UniformSpace.Completion.coe_add, hf_coe, hf_coe, hf_coe, map_add, UniformSpace.Completion.coe_add]
    map_smul' := fun c u => UniformSpace.Completion.induction_on u
      (isClosed_eq (hf_cont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hf_cont))
      fun a => by
        change f (c • (a : ReconstructedHilbert S)) = c • f a
        rw [← UniformSpace.Completion.coe_smul, hf_coe, hf_coe, map_smul, UniformSpace.Completion.coe_smul]
    norm_map' := fun u => UniformSpace.Completion.induction_on u
      (isClosed_eq (continuous_norm.comp hf_cont) continuous_norm) fun a => by
        change ‖f a‖ = ‖(a : ReconstructedHilbert S)‖
        rw [hf_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, T.norm_map] }
lemma completeGNSIsometry_coe (T : GNSQuot S →ₗᵢ[ℂ] GNSQuot S) (q : GNSQuot S) :
    completeGNSIsometry S T (gnsToHilbert S q) = gnsToHilbert S (T q) :=
  UniformSpace.Completion.map_coe T.isometry.uniformContinuous q

/-- Reconstructed unitary Poincaré representation `U_W : PoincareCover →* (H_W →ₗᵢ[ℂ] H_W)`. -/
def reconstructedU : PoincareCover →* (ReconstructedHilbert S →ₗᵢ[ℂ] ReconstructedHilbert S) where
  toFun g := completeGNSIsometry S (gnsQuotU S g)
  map_one' := by
    refine LinearIsometry.ext fun u => UniformSpace.Completion.induction_on u
      (isClosed_eq (completeGNSIsometry S (gnsQuotU S 1)).continuous continuous_id) fun q => ?_
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q
    change completeGNSIsometry S (gnsQuotU S 1) (gnsToHilbert S (gnsQuotMk S x)) =
      gnsToHilbert S (gnsQuotMk S x)
    rw [completeGNSIsometry_coe, gnsQuotU_mk, poincareAlgAct_one, LinearMap.id_apply]
  map_mul' g₁ g₂ := by
    refine LinearIsometry.ext fun u => UniformSpace.Completion.induction_on u
      (isClosed_eq (completeGNSIsometry S (gnsQuotU S (g₁ * g₂))).continuous
        ((completeGNSIsometry S (gnsQuotU S g₁)).continuous.comp
          (completeGNSIsometry S (gnsQuotU S g₂)).continuous)) fun q => ?_
    obtain ⟨x, rfl⟩ := gnsQuotMk_surjective S q
    change completeGNSIsometry S (gnsQuotU S (g₁ * g₂)) (gnsToHilbert S (gnsQuotMk S x)) =
      completeGNSIsometry S (gnsQuotU S g₁)
        (completeGNSIsometry S (gnsQuotU S g₂) (gnsToHilbert S (gnsQuotMk S x)))
    rw [completeGNSIsometry_coe, completeGNSIsometry_coe, completeGNSIsometry_coe,
      gnsQuotU_mk, gnsQuotU_mk, gnsQuotU_mk, poincareAlgAct_mul, LinearMap.comp_apply]

/-- Reconstructed unitary Poincaré equivalence `H_W ≃ₗᵢ[ℂ] H_W` for each `g : PoincareCover`. -/
def reconstructedUEquiv (g : PoincareCover) :
    ReconstructedHilbert S ≃ₗᵢ[ℂ] ReconstructedHilbert S :=
  LinearIsometryEquiv.ofLinearIsometry (reconstructedU S g) (reconstructedU S g⁻¹).toLinearMap
    (LinearMap.ext fun ψ => by
      change reconstructedU S g (reconstructedU S g⁻¹ ψ) = ψ
      rw [unitary_mul_apply, mul_inv_cancel, map_one]; rfl)
    (LinearMap.ext fun ψ => by
      change reconstructedU S g⁻¹ (reconstructedU S g ψ) = ψ
      rw [unitary_mul_apply, inv_mul_cancel, map_one]; rfl)

lemma reconstructedU_embed (g : PoincareCover) (x : BorchersAlg d) :
    reconstructedU S g (gnsEmbed S x) = gnsEmbed S (poincareAlgAct ρ g x) :=
  completeGNSIsometry_coe S (gnsQuotU S g) (gnsQuotMk S x)
lemma reconstructedU_Ω (g : PoincareCover) :
    reconstructedU S g (reconstructedΩ S) = reconstructedΩ S := by
  change reconstructedU S g (gnsEmbed S (wordSingle [])) = gnsEmbed S (wordSingle [])
  rw [reconstructedU_embed, poincareAlgAct_wordSingle]; rfl
lemma reconstructedDomain_poincare_inv (g : PoincareCover) {ψ : ReconstructedHilbert S}
    (hψ : ψ ∈ reconstructedDomain S) : reconstructedU S g ψ ∈ reconstructedDomain S := by
  rcases hψ with ⟨x, rfl⟩; exact ⟨poincareAlgAct ρ g x, (reconstructedU_embed S g x).symm⟩
lemma reconstructedU_trans_wordVec (a : Momentum) (w : ReconWord d) :
    reconstructedU S (poincareTrans a) (gnsWordVec S w) =
      gnsWordVec S (w.map fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) := by
  dsimp only [gnsWordVec]; rw [reconstructedU_embed, poincareAlgAct_wordSingle, poincareWordAct_trans]

/-- Exact field Poincaré covariance on `reconstructedDomain S`. -/
theorem reconstructedField_poincare_covariant (g : PoincareCover) (α : Fin d)
    (f : TestFn4D) (ψ : reconstructedDomain S) :
    reconstructedU S g (reconstructedField S α f ψ : ReconstructedHilbert S) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) •
        (reconstructedField S β (poincareTestAct g f)
          ⟨reconstructedU S g (ψ : ReconstructedHilbert S),
            reconstructedDomain_poincare_inv S g ψ.2⟩ : ReconstructedHilbert S) := by
  rcases ψ with ⟨_, ⟨x, rfl⟩⟩
  dsimp only [reconstructedField]
  rw [reconstructedFieldOrAdj_embed, reconstructedU_embed, poincareAlgAct_leftMul, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hdom : (⟨reconstructedU S g (gnsEmbed S x),
        reconstructedDomain_poincare_inv S g (gnsEmbed_mem_domain S x)⟩ : reconstructedDomain S) =
      ⟨gnsEmbed S (poincareAlgAct ρ g x), gnsEmbed_mem_domain S _⟩ :=
    Subtype.ext (reconstructedU_embed S g x)
  rw [hdom, reconstructedFieldOrAdj_embed, map_smul]; rfl

/-! ### Section 3: Unconditional Translation Strong Continuity & Full Poincaré Strong Continuity -/

private lemma norm_sub_sq_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (v : H) :
    ‖T v - v‖ ^ 2 = 2 * ‖v‖ ^ 2 - 2 * (⟪v, T v⟫_ℂ).re := by
  have h1 : ⟪T v - v, T v - v⟫_ℂ = ⟪T v, T v⟫_ℂ - ⟪T v, v⟫_ℂ - ⟪v, T v⟫_ℂ + ⟪v, v⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hre := congrArg Complex.re h1
  have hconj : (⟪T v, v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re := by rw [← inner_conj_symm]; exact Complex.conj_re _
  have hnormT : (⟪T v, T v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, T.norm_map]
  have hnormv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  have hnorm_sub : (⟪T v - v, T v - v⟫_ℂ).re = ‖T v - v‖ ^ 2 := by rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  simp only [Complex.add_re, Complex.sub_re] at hre; linarith

private lemma tendsto_unitary_of_word_inner {X : Type*} [TopologicalSpace X] {x₀ : X}
    (T : X → ReconstructedHilbert S →ₗᵢ[ℂ] ReconstructedHilbert S)
    (hword : ∀ w : ReconWord d,
      Tendsto (fun x : X => ⟪gnsWordVec S w, T x (gnsWordVec S w)⟫_ℂ)
        (𝓝 x₀) (𝓝 ⟪gnsWordVec S w, gnsWordVec S w⟫_ℂ))
    (ψ : ReconstructedHilbert S) :
    Tendsto (fun x : X => T x ψ) (𝓝 x₀) (𝓝 ψ) := by
  have hword_vec (w : ReconWord d) :
      Tendsto (fun x : X => T x (gnsWordVec S w)) (𝓝 x₀) (𝓝 (gnsWordVec S w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun x : X => ‖T x (gnsWordVec S w) - gnsWordVec S w‖ ^ 2) (𝓝 x₀) (𝓝 0) := by
      simp_rw [norm_sub_sq_unitary (T _) (gnsWordVec S w)]
      have h0 : 2 * ‖gnsWordVec S w‖ ^ 2 - 2 * (⟪gnsWordVec S w, gnsWordVec S w⟫_ℂ).re = 0 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]; ring
      rw [← h0]
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (hword w)))
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hdom (y : BorchersAlg d) : Tendsto (fun x : X => T x (gnsEmbed S y)) (𝓝 x₀) (𝓝 (gnsEmbed S y)) := by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | single w c =>
      have hy : Finsupp.single w c = c • wordSingle w := by simp [wordSingle]
      rw [hy, map_smul]; simp_rw [map_smul]; exact (hword_vec w).const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨v, hv_dom, hv_dist⟩ := Metric.mem_closure_iff.mp
    (by rw [(reconstructedDomain_dense S).closure_eq]; trivial : ψ ∈ closure (reconstructedDomain S : Set _))
    (ε / 3) (by positivity)
  rcases hv_dom with ⟨y, rfl⟩
  filter_upwards [(Metric.tendsto_nhds.mp (hdom y)) (ε / 3) (by positivity)] with x hx
  rw [dist_eq_norm] at hv_dist hx ⊢
  have htri : ‖T x ψ - ψ‖ ≤ ‖T x (ψ - gnsEmbed S y)‖ +
      ‖T x (gnsEmbed S y) - gnsEmbed S y‖ + ‖gnsEmbed S y - ψ‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (T x ψ) (T x (gnsEmbed S y)) ψ
    have h2 := norm_sub_le_norm_sub_add_norm_sub (T x (gnsEmbed S y)) (gnsEmbed S y) ψ
    rw [← map_sub] at h1; linarith
  rw [(T x).norm_map, norm_sub_rev (gnsEmbed S y) ψ] at htri
  linarith

/-- **Unconditional Strong Continuity of Spacetime Translations (`U_trans_cont`):**
Holds for EVERY `S : WightmanDistSystem ρ` without any extra assumption on `ρ`. -/
theorem reconstructedU_trans_cont (ψ : ReconstructedHilbert S) :
    Continuous fun a : Momentum => reconstructedU S (poincareTrans a) ψ := by
  have hpsi_at0 : Tendsto (fun a : Momentum => reconstructedU S (poincareTrans a) ψ) (𝓝 0) (𝓝 ψ) := by
    refine tendsto_unitary_of_word_inner S (fun a => reconstructedU S (poincareTrans a)) (fun w => ?_) ψ
    let n : ℕ := w.length
    let b₁ : Fin n → Bool := fun i => w[i.1].1
    let α₁ : Fin n → Fin d := fun i => w[i.1].2.1
    let f₁ : Fin n → TestFn4D := fun i => w[i.1].2.2
    have hw : w = List.ofFn fun i : Fin n => (b₁ i, α₁ i, f₁ i) :=
      List.ext_getElem (by simp [n]) fun i _ _ => by simp [b₁, α₁, f₁]
    let b : Fin (n + n) → Bool := Fin.append (fun i => !(b₁ (Fin.rev i))) b₁
    let α : Fin (n + n) → Fin d := Fin.append (fun i => α₁ (Fin.rev i)) α₁
    let f (a : Momentum) : Fin (n + n) → TestFn4D :=
      Fin.append (fun i => conjTestFn (f₁ (Fin.rev i))) (fun j => poincareTestAct (poincareTrans a) (f₁ j))
    have heq (a : Momentum) :
        ⟪gnsWordVec S w, reconstructedU S (poincareTrans a) (gnsWordVec S w)⟫_ℂ =
          S.W b α (prodSchwartz (f a)) := by
      rw [reconstructedU_trans_wordVec, gnsWordVec_inner, hw, wordAdj_ofFn, List.map_ofFn,
        list_ofFn_append, show ((fun p : Bool × Fin d × TestFn4D =>
          (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) ∘ fun i : Fin n => (b₁ i, α₁ i, f₁ i)) =
          fun j => (b₁ j, α₁ j, poincareTestAct (poincareTrans a) (f₁ j)) from rfl,
        fin_append_triple, evalWordDist_ofFn]
    have hval0 : ⟪gnsWordVec S w, gnsWordVec S w⟫_ℂ = S.W b α (prodSchwartz (f 0)) := by
      rw [← heq 0, poincareTrans_zero, map_one]; rfl
    rw [hval0]; simp_rw [heq]
    refine ((continuous_temperedDist_prodSchwartz (S.W b α)).comp (continuous_pi fun k => ?_)).tendsto 0
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [f, Fin.append_left] using continuous_const
    · simpa only [f, Fin.append_right] using continuous_poincareTrans_testFn (f₁ j)
  rw [continuous_iff_continuousAt]; intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift (a : Momentum) :
      ‖reconstructedU S (poincareTrans a) ψ - reconstructedU S (poincareTrans a₀) ψ‖ =
        ‖reconstructedU S (poincareTrans (a - a₀)) ψ - ψ‖ := by
    have hmul : reconstructedU S (poincareTrans a) ψ =
        reconstructedU S (poincareTrans a₀) (reconstructedU S (poincareTrans (a - a₀)) ψ) := by
      rw [unitary_mul_apply, poincareTrans_add, add_sub_cancel]
    rw [hmul, ← map_sub, (reconstructedU S _).norm_map]
  simp_rw [hshift]
  have hsub : Tendsto (fun a : Momentum => a - a₀) (𝓝 a₀) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right a₀).tendsto a₀
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hpsi_at0).comp hsub

/-- **Full Strong Continuity of the Reconstructed Unitary Poincaré Representation:**
Whenever `Continuous ρ.toRealRep`, the reconstructed unitary Poincaré representation
`g ↦ reconstructedU S g ψ` is strongly continuous on all of `PoincareCover` for every `ψ ∈ H_W`. -/
theorem reconstructedU_continuous
    (hρ : Continuous ρ.toRealRep)
    (ψ : ReconstructedHilbert S) :
    Continuous fun g : PoincareCover => reconstructedU S g ψ := by
  have hspin_cont (b : Bool) (α β : Fin d) :
      Continuous fun g : PoincareCover => spinorOrConjEntry ρ b g.rot⁻¹ α β := by
    have hrot_inv : Continuous fun g : PoincareCover => g.rot⁻¹ :=
      continuous_inv.comp continuous_poincareCover_rot
    have hent : Continuous fun g : PoincareCover => ρ.toRealRep g.rot⁻¹ α β :=
      (continuous_apply β).comp ((continuous_apply α).comp (hρ.comp hrot_inv))
    cases b
    · exact hent
    · exact Complex.continuous_conj.comp hent
  have hpsi_at1 : Tendsto (fun g : PoincareCover => reconstructedU S g ψ) (𝓝 1) (𝓝 ψ) := by
    refine tendsto_unitary_of_word_inner S (fun g => reconstructedU S g) (fun w => ?_) ψ
    let n : ℕ := w.length
    let b : Fin n → Bool := fun i => w[i.1].1
    let α : Fin n → Fin d := fun i => w[i.1].2.1
    let f : Fin n → TestFn4D := fun i => w[i.1].2.2
    have hw : w = List.ofFn fun i : Fin n => (b i, α i, f i) :=
      List.ext_getElem (by simp [n]) fun i _ _ => by simp [b, α, f]
    have hexp (g : PoincareCover) :
        ⟪gnsWordVec S w, reconstructedU S g (gnsWordVec S w)⟫_ℂ =
          ∑ β : Fin n → Fin d, (∏ k : Fin n, spinorOrConjEntry ρ (b k) g.rot⁻¹ (α k) (β k)) *
            S.W (Fin.append (fun i => !(b (Fin.rev i))) b)
                (Fin.append (fun i => α (Fin.rev i)) β)
                (prodSchwartz (Fin.append (fun i => conjTestFn (f (Fin.rev i)))
                  (fun j => poincareTestAct g (f j)))) := by
      dsimp only [gnsWordVec]; rw [reconstructedU_embed, poincareAlgAct_wordSingle]
      conv_lhs => rw [hw, poincareWordAct_ofFn]
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [map_smul, inner_smul_right, gnsEmbed_inner, borchersInner_wordSingle, wordAdj_ofFn,
        list_ofFn_append, fin_append_triple, evalWordDist_ofFn]
    have hval1 : ⟪gnsWordVec S w, gnsWordVec S w⟫_ℂ =
        ⟪gnsWordVec S w, reconstructedU S 1 (gnsWordVec S w)⟫_ℂ := by simp
    rw [hval1]; simp_rw [hexp]
    refine tendsto_finsetSum Finset.univ fun β _ => ?_
    refine ((continuous_finsetProd Finset.univ fun k _ => hspin_cont (b k) (α k) (β k)).tendsto 1).mul ?_
    refine ((continuous_temperedDist_prodSchwartz _).tendsto _).comp ?_
    rw [tendsto_pi_nhds]; intro k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]; exact tendsto_const_nhds
    · simp only [Fin.append_right, poincareTestAct_one]; exact tendsto_poincareTestAct_one (f j)
  rw [continuous_iff_continuousAt]; intro g₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift (g : PoincareCover) :
      ‖reconstructedU S g ψ - reconstructedU S g₀ ψ‖ = ‖reconstructedU S (g₀⁻¹ * g) ψ - ψ‖ := by
    have hmul : reconstructedU S g ψ = reconstructedU S g₀ (reconstructedU S (g₀⁻¹ * g) ψ) := by
      rw [unitary_mul_apply, mul_inv_cancel_left]
    rw [hmul, ← map_sub, (reconstructedU S g₀).norm_map]
  simp_rw [hshift]
  have hmul_tend : Tendsto (fun g : PoincareCover => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hpsi_at1).comp hmul_tend

end UnitaryPoincare

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
