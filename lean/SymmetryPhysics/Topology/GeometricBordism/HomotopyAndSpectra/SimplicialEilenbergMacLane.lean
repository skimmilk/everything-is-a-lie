/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2CapProduct
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialEMDeltaShift

/-!
# Cohomology Representability and Homotopy Groups of `K(G, n)`

Building on `SimplicialEilenbergMacLaneCore`, `SimplicialEMDeltaShift`, and `Mod2CapProduct`,
this module proves:

1. **Mod-2 cochain/cohomology identification (`simpCohomologyZMod2Equiv`):**
   `SimpCohomology (ZMod 2) S n ≃+ Mod2CapProduct.Cohomology S n`.
2. **Homotopy representability (`simplicialEM_representability`, `simplicialK_representability`,
   `simplicialEM_relRepresentability`):** via the prism cochain homotopy `prismHomotopy` and the
   explicit homotopy `π^* α₀ + d γ`, two maps `S ⟶ simplicialEM G n` are simplicially homotopic
   iff their cocycles differ by a coboundary, yielding
   `SimplicialHomotopyClasses S (simplicialEM (ZMod 2) n) ≃ Mod2CapProduct.Cohomology S n`.
3. **Simplicial homotopy groups (`simplicialHomotopyGroup_simplicialEM_self`, `_ne`):**
   `SimplicialHomotopyGroup G n n ≃+ G` and `Subsingleton (SimplicialHomotopyGroup G k n)`
   for `k ≠ n`, with concrete witnesses for `K(ZMod 2, 1)` and `K(ZMod 2, 2)`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Identification with `Mod2CapProduct.Cohomology` -/

section Mod2Bridge

private lemma neg_one_pow_zsmul_zmod2 (k : ℕ) (x : ZMod 2) : (-1 : ℤ) ^ k • x = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_neg_one, neg_zsmul, ih, Mod2CapProduct.zmod2_neg_eq]

lemma coboundary_zmod2_eq (S : SSet.{0}) (m : ℕ) (α : Cochain (ZMod 2) S m) :
    coboundary (ZMod 2) S m α = Mod2CapProduct.coboundary S m α := by
  funext σ; simp only [coboundary_apply, Mod2CapProduct.coboundary_apply, neg_one_pow_zsmul_zmod2]

/-- Canonical identification `Cocycles (ZMod 2) S n ≃+ Mod2CapProduct.cocycles S n`. -/
def cocyclesZMod2Equiv (S : SSet.{0}) (n : ℕ) :
    Cocycles (ZMod 2) S n ≃+ Mod2CapProduct.cocycles S n where
  toFun α := ⟨α.1, by change Mod2CapProduct.coboundary S n α.1 = 0; rw [← coboundary_zmod2_eq]; exact α.2⟩
  invFun α := ⟨α.1, by change coboundary (ZMod 2) S n α.1 = 0; rw [coboundary_zmod2_eq]; exact α.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Canonical identification `SimpCohomology (ZMod 2) S n ≃+ Mod2CapProduct.Cohomology S n`. -/
def simpCohomologyZMod2Equiv (S : SSet.{0}) (n : ℕ) :
    SimpCohomology (ZMod 2) S n ≃+ Mod2CapProduct.Cohomology S n := by
  let e := cocyclesZMod2Equiv S n
  let F : SimpCohomology (ZMod 2) S n →+ Mod2CapProduct.Cohomology S n :=
    QuotientAddGroup.lift (Coboundaries (ZMod 2) S n)
      ((Mod2CapProduct.cohomologyMk S n).toAddMonoidHom.comp e.toAddMonoidHom) <| by
      cases n with
      | zero => simp [Coboundaries]
      | succ m =>
        rintro _ ⟨β, rfl⟩; rw [AddMonoidHom.mem_ker]
        change Mod2CapProduct.cohomologyMk S (m + 1) _ = 0
        rw [Mod2CapProduct.cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨β, Subtype.ext (coboundary_zmod2_eq S m β).symm⟩
  let B : Mod2CapProduct.Cohomology S n →+ SimpCohomology (ZMod 2) S n :=
    QuotientAddGroup.lift (Mod2CapProduct.coboundaries S n).toAddSubgroup
      ((simpCohomologyMk (ZMod 2) S n).comp e.symm.toAddMonoidHom) <| by
      cases n with
      | zero => simp [Mod2CapProduct.coboundaries]
      | succ m =>
        rintro _ ⟨β, rfl⟩; rw [AddMonoidHom.mem_ker]
        change simpCohomologyMk (ZMod 2) S (m + 1) _ = 0
        rw [simpCohomologyMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact ⟨β, Subtype.ext (coboundary_zmod2_eq S m β)⟩
  exact
    { toFun := F, invFun := B
      left_inv := fun x => Quotient.inductionOn' x fun _ => rfl
      right_inv := fun y => Quotient.inductionOn' y fun _ => rfl
      map_add' := F.map_add }

end Mod2Bridge

/-! ### 2. Prism Cochain Homotopy and Homotopy Representability -/
section Representability
variable (G : Type) [AddCommGroup G]

/-- Prism cochain homotopy `P : C^{m+1}(S ⊗ Δ[1]; G) →+ C^m(S; G)`. -/
def prismHomotopy (S : SSet.{0}) (m : ℕ) :
    Cochain G (S ⊗ Δ[1]) (m + 1) →+ Cochain G S m where
  toFun η σ := ∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • η (S.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc)
  map_zero' := by funext σ; change (∑ _ : Fin (m + 1), (-1 : ℤ) ^ (_ : ℕ) • (0 : G)) = 0; simp
  map_add' α β := by
    funext σ; change (∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) • (α _ + β _)) = _
    simp [Finset.sum_add_distrib]

private lemma ι₀_app_eq (S : SSet.{0}) (m : ℕ) (σ : S _⦋m⦌) :
    (SSet.ι₀ (X := S)).app (op ⦋m⦌) σ = (σ, SSet.stdSimplex.objMk₁ (Fin.last (m + 1))) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by
    rw [SSet.stdSimplex.objMk₁_of_castSucc_lt _ _ j.castSucc_lt_last]; rfl)

private lemma ι₁_app_eq (S : SSet.{0}) (m : ℕ) (σ : S _⦋m⦌) :
    (SSet.ι₁ (X := S)).app (op ⦋m⦌) σ = (σ, SSet.stdSimplex.objMk₁ 0) :=
  Prod.ext rfl (SSet.stdSimplex.ext _ _ fun j => by
    rw [SSet.stdSimplex.objMk₁_of_le_castSucc _ _ (Fin.zero_le _)]; rfl)

private lemma prism_term_split (S : SSet.{0}) (m : ℕ) (η : Cochain G (S ⊗ Δ[1]) (m + 1))
    (σ : S _⦋m + 1⦌) (l : Fin (m + 2)) :
    (∑ j : Fin (m + 3), (-1 : ℤ) ^ (l.val + j.val) •
      η ((S ⊗ Δ[1]).δ j (S.σ l σ, SSet.stdSimplex.objMk₁ l.succ.castSucc))) =
    η (σ, SSet.stdSimplex.objMk₁ l.castSucc) - η (σ, SSet.stdSimplex.objMk₁ l.succ) +
    ((∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => j < l.castSucc),
      (-1 : ℤ) ^ (l.val + j.val) • η (S.δ j (S.σ l σ), Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc))) +
    (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => l.succ < j),
      (-1 : ℤ) ^ (l.val + j.val) • η (S.δ j (S.σ l σ), Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc)))) := by
  have hδ0 : S.δ l.castSucc (S.σ l σ) = σ := ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := l)) σ
  have hδ1 : S.δ l.succ (S.σ l σ) = σ := ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := l)) σ
  have hm0 : Δ[1].δ l.castSucc (SSet.stdSimplex.objMk₁ l.succ.castSucc) = SSet.stdSimplex.objMk₁ l.castSucc := by
    rw [SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by change l.1 < l.1 + 1; omega)]; rfl
  have hm1 : Δ[1].δ l.succ (SSet.stdSimplex.objMk₁ l.succ.castSucc) = SSet.stdSimplex.objMk₁ l.succ := by
    rw [SSet.stdSimplex.δ_objMk₁_of_le _ _ (by change l.1 + 1 ≤ l.1 + 1; omega)]; rfl
  have hpos : (-1 : ℤ) ^ (l.val + l.castSucc.val) • η (σ, SSet.stdSimplex.objMk₁ l.castSucc) =
      η (σ, SSet.stdSimplex.objMk₁ l.castSucc) := by
    rw [Fin.val_castSucc, ← two_mul, pow_mul, neg_one_sq, one_pow, one_zsmul]
  have hneg : (-1 : ℤ) ^ (l.val + l.succ.val) • η (σ, SSet.stdSimplex.objMk₁ l.succ) =
      -η (σ, SSet.stdSimplex.objMk₁ l.succ) := by
    rw [Fin.val_succ, ← add_assoc, pow_succ, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, neg_one_zsmul]
  have hne : l.castSucc ≠ l.succ := Fin.ne_of_lt l.castSucc_lt_succ
  change (∑ j : Fin (m + 3), (-1 : ℤ) ^ (l.val + j.val) •
      η (S.δ j (S.σ l σ), Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc))) = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ l.succ⟩),
      ← add_assoc, hδ0, hδ1, hm0, hm1, hpos, hneg, ← sub_eq_add_neg]
  congr 1
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin (m + 3) => j < l.castSucc)
      (Finset.univ.filter fun j : Fin (m + 3) => l.succ < j) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 =>
      not_lt_of_ge (le_of_lt (lt_trans h1 l.castSucc_lt_succ)) h2
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr (by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, ne_eq, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    omega) fun _ _ => rfl

/-- Prism identity `d (P η) + P (d η) = ι₁^* η - ι₀^* η`. -/
theorem prismHomotopy_identity (S : SSet.{0}) (m : ℕ) (η : Cochain G (S ⊗ Δ[1]) (m + 1)) :
    coboundary G S m (prismHomotopy G S m η) +
      prismHomotopy G S (m + 1) (coboundary G (S ⊗ Δ[1]) (m + 1) η) =
    cochainMap G SSet.ι₁ (m + 1) η - cochainMap G SSet.ι₀ (m + 1) η := by
  funext σ
  change (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • ∑ k : Fin (m + 1), (-1 : ℤ) ^ k.val •
      η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) +
    (∑ l : Fin (m + 2), (-1 : ℤ) ^ l.val • ∑ j : Fin (m + 3), (-1 : ℤ) ^ j.val •
      η ((S ⊗ Δ[1]).δ j (S.σ l σ, SSet.stdSimplex.objMk₁ l.succ.castSucc))) =
    η ((SSet.ι₁ (X := S)).app (op ⦋m + 1⦌) σ) - η ((SSet.ι₀ (X := S)).app (op ⦋m + 1⦌) σ)
  simp_rw [Finset.smul_sum, smul_smul, ← pow_add, ι₀_app_eq, ι₁_app_eq,
    prism_term_split G S m η σ, Finset.sum_add_distrib]
  have htelesc : (∑ l : Fin (m + 2),
      (η (σ, SSet.stdSimplex.objMk₁ l.castSucc) - η (σ, SSet.stdSimplex.objMk₁ l.succ))) =
      η (σ, SSet.stdSimplex.objMk₁ 0) - η (σ, SSet.stdSimplex.objMk₁ (Fin.last (m + 2))) := by
    let f : Fin (m + 3) → G := fun r => η (σ, SSet.stdSimplex.objMk₁ r)
    rw [Finset.sum_sub_distrib,
      show (∑ i : Fin (m + 2), f i.castSucc) = (∑ i : Fin (m + 3), f i) - f (Fin.last (m + 2)) by
        rw [Fin.sum_univ_castSucc (f := f), add_sub_cancel_right],
      show (∑ i : Fin (m + 2), f i.succ) = (∑ i : Fin (m + 3), f i) - f 0 by
        rw [Fin.sum_univ_succ (f := f), add_sub_cancel_left]]
    abel
  have h1split : ∀ i : Fin (m + 2),
      (∑ k : Fin (m + 1), (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => i.val ≤ k.val),
        (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ i.val ≤ k.val),
        (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) :=
    fun i => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hA : (∑ l : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => j < l.castSucc),
      (-1 : ℤ) ^ (l.val + j.val) • η (S.δ j (S.σ l σ), Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc))) =
      ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => i.val ≤ k.val),
        (-1 : ℤ) ^ (i.val + k.val + 1) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x hx => ⟨⟨x.2.1, by have : x.2.1 < x.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; omega⟩,
        ⟨x.1.1 - 1, by have : x.2.1 < x.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; omega⟩⟩)
      (fun x hx => by have : x.2.1 < x.1.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; simp; omega)
      (fun ⟨l₁, j₁⟩ hx₁ ⟨l₂, j₂⟩ hx₂ h => by
        have h1 : j₁.1 < l₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
        have h2 : j₂.1 < l₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.mk.injEq] at h
        have hj : j₁.1 = j₂.1 := h.1; have hl : l₁.1 - 1 = l₂.1 - 1 := h.2
        exact Sigma.ext (Fin.ext (show l₁.1 = l₂.1 by omega)) (heq_of_eq (Fin.ext hj)))
      (fun ⟨i, k⟩ hy => ⟨⟨k.succ, i.castSucc⟩, by
        have hik : i.1 ≤ k.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; change i.1 < k.1 + 1; omega,
        by ext <;> simp⟩)
      (fun ⟨l, j⟩ hx => by
        have hjl : j.1 < l.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        let i : Fin (m + 2) := ⟨j.1, by omega⟩; let k : Fin (m + 1) := ⟨l.1 - 1, by omega⟩
        have hS : S.δ j (S.σ l σ) = S.σ k (S.δ i σ) := by
          rw [show j = i.castSucc from Fin.ext rfl, show l = k.succ from Fin.ext (by change l.1 = l.1 - 1 + 1; omega)]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_le (i := i) (j := k) (by change j.1 ≤ l.1 - 1; omega)) σ
        have hM : Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc) = SSet.stdSimplex.objMk₁ k.succ.castSucc := by
          rw [show j = i.castSucc from Fin.ext rfl, show l = k.succ from Fin.ext (by change l.1 = l.1 - 1 + 1; omega),
            SSet.stdSimplex.δ_objMk₁_of_lt _ _ (by change j.1 < l.1 - 1 + 2; omega)]; rfl
        rw [hS, hM, show l.val + j.val = i.val + k.val + 1 by change l.1 + j.1 = j.1 + (l.1 - 1) + 1; omega])
  have hB : (∑ l : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) => l.succ < j),
      (-1 : ℤ) ^ (l.val + j.val) • η (S.δ j (S.σ l σ), Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc))) =
      ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ i.val ≤ k.val),
        (-1 : ℤ) ^ (i.val + k.val + 1) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x hx => ⟨⟨x.2.1 - 1, by have : x.1.1 + 1 < x.2.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; omega⟩,
        ⟨x.1.1, by have : x.1.1 + 1 < x.2.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; omega⟩⟩)
      (fun x hx => by have : x.1.1 + 1 < x.2.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2; simp; omega)
      (fun ⟨l₁, j₁⟩ hx₁ ⟨l₂, j₂⟩ hx₂ h => by
        have h1 : l₁.1 + 1 < j₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2
        have h2 : l₂.1 + 1 < j₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2
        simp only [Sigma.mk.inj_iff, heq_eq_eq, Fin.mk.injEq] at h
        have hj : j₁.1 - 1 = j₂.1 - 1 := h.1; have hl : l₁.1 = l₂.1 := h.2
        exact Sigma.ext (Fin.ext hl) (heq_of_eq (Fin.ext (show j₁.1 = j₂.1 by omega))))
      (fun ⟨i, k⟩ hy => ⟨⟨k.castSucc, i.succ⟩, by
        have hki : k.1 < i.1 := not_le.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]; change k.1 + 1 < i.1 + 1; omega,
        by ext <;> simp⟩)
      (fun ⟨l, j⟩ hx => by
        have hgt : l.1 + 1 < j.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
        let i : Fin (m + 2) := ⟨j.1 - 1, by omega⟩; let k : Fin (m + 1) := ⟨l.1, by omega⟩
        have hS : S.δ j (S.σ l σ) = S.σ k (S.δ i σ) := by
          rw [show j = i.succ from Fin.ext (by change j.1 = j.1 - 1 + 1; omega), show l = k.castSucc from Fin.ext rfl]
          exact ConcreteCategory.congr_hom (S.δ_comp_σ_of_gt (i := i) (j := k) (by change l.1 < j.1 - 1; omega)) σ
        have hM : Δ[1].δ j (SSet.stdSimplex.objMk₁ l.succ.castSucc) = SSet.stdSimplex.objMk₁ k.succ.castSucc := by
          rw [show j = i.succ from Fin.ext (by change j.1 = j.1 - 1 + 1; omega), show l = k.castSucc from Fin.ext rfl,
            SSet.stdSimplex.δ_objMk₁_of_le _ _ (by change l.1 + 1 ≤ j.1 - 1 + 1; omega)]; rfl
        rw [hS, hM, show l.val + j.val = i.val + k.val + 1 by change l.1 + j.1 = (j.1 - 1) + l.1 + 1; omega])
  rw [htelesc, hA, hB]; simp_rw [h1split, Finset.sum_add_distrib]
  have hzero : ∀ (P : Fin (m + 2) → Fin (m + 1) → Prop) [∀ i, DecidablePred (P i)],
      (∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (P i),
        (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) +
      (∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (P i),
        (-1 : ℤ) ^ (i.val + k.val + 1) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0 :=
    fun _ _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun k _ => by rw [add_comm]; exact neg_one_zsmul_add_succ G _ _
  have hZ1 := hzero (fun i k => i.val ≤ k.val)
  have hZ2 := hzero (fun i k => ¬ i.val ≤ k.val)
  let T1 := ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => i.val ≤ k.val),
    (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)
  let T2 := ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ i.val ≤ k.val),
    (-1 : ℤ) ^ (i.val + k.val) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)
  let U1 := ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => i.val ≤ k.val),
    (-1 : ℤ) ^ (i.val + k.val + 1) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)
  let U2 := ∑ i : Fin (m + 2), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ i.val ≤ k.val),
    (-1 : ℤ) ^ (i.val + k.val + 1) • η (S.σ k (S.δ i σ), SSet.stdSimplex.objMk₁ k.succ.castSucc)
  change (T1 + T2) + ((η (σ, SSet.stdSimplex.objMk₁ 0) - η (σ, SSet.stdSimplex.objMk₁ (Fin.last (m + 2)))) + (U1 + U2)) = _
  calc (T1 + T2) + ((η (σ, SSet.stdSimplex.objMk₁ 0) - η (σ, SSet.stdSimplex.objMk₁ (Fin.last (m + 2)))) + (U1 + U2))
      = (T1 + U1) + (T2 + U2) + (η (σ, SSet.stdSimplex.objMk₁ 0) - η (σ, SSet.stdSimplex.objMk₁ (Fin.last (m + 2)))) := by abel
    _ = _ := by rw [hZ1, hZ2, zero_add, zero_add]

private lemma simplicialHomotopic_zero_eq {S : SSet.{0}} {f g : S ⟶ simplicialEM G 0}
    (H : SSet.Homotopy f g) : f = g := by
  apply (simplicialEMHomEquivCocycles G S 0).injective; apply Subtype.ext; funext σ
  let η := simplicialEMHomEquivCocycles G (S ⊗ Δ[1]) 0 H.h
  let e : (S ⊗ Δ[1]) _⦋1⦌ := (S.σ 0 σ, SSet.stdSimplex.objMk₁ 1)
  have hd : coboundary G (S ⊗ Δ[1]) 0 η.1 e = 0 := congrFun η.2 e
  rw [coboundary_apply, Fin.sum_univ_two] at hd
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul] at hd
  have h0 : (S ⊗ Δ[1]).δ 0 e = (SSet.ι₁ (X := S)).app (op ⦋0⦌) σ :=
    Prod.ext (by change S.δ 0 (S.σ 0 σ) = σ; exact ConcreteCategory.congr_hom (S.δ_comp_σ_self (i := (0 : Fin 1))) σ)
      (by rw [ι₁_app_eq]; exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  have h1 : (S ⊗ Δ[1]).δ 1 e = (SSet.ι₀ (X := S)).app (op ⦋0⦌) σ :=
    Prod.ext (by change S.δ 1 (S.σ 0 σ) = σ; exact ConcreteCategory.congr_hom (S.δ_comp_σ_succ (i := (0 : Fin 1))) σ)
      (by rw [ι₀_app_eq]; exact SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  rw [h0, h1] at hd
  have hf : η.1 ((SSet.ι₀ (X := S)).app (op ⦋0⦌) σ) = (simplicialEMHomEquivCocycles G S 0 f).1 σ := by
    change cochainMap G SSet.ι₀ 0 η.1 σ = _; rw [← simplicialEMHomEquivCocycles_natural, H.h₀]
  have hg : η.1 ((SSet.ι₁ (X := S)).app (op ⦋0⦌) σ) = (simplicialEMHomEquivCocycles G S 0 g).1 σ := by
    change cochainMap G SSet.ι₁ 0 η.1 σ = _; rw [← simplicialEMHomEquivCocycles_natural, H.h₁]
  rw [hf, hg] at hd; exact (sub_eq_zero.mp (by rwa [sub_eq_add_neg])).symm

/-- Canonical basepoint `0`-simplex inside `ofSimplex (simplicialEMBase G n)`. -/
def simplicialEMBaseObj (n : ℕ) :
    (SSet.Subcomplex.ofSimplex (simplicialEMBase G n) : SSet.{0}) _⦋0⦌ :=
  ⟨simplicialEMBase G n, SSet.Subcomplex.mem_ofSimplex_obj _⟩

/-- **Relative homotopy characterization:** two relative morphisms `(S, A) ⟶ (K(G, n), 0)` are
simplicially homotopic rel `A` iff their relative `n`-cocycles differ by a relative coboundary. -/
theorem relSimplicialHomotopic_simplicialEM_iff {S : SSet.{0}} (A : S.Subcomplex) (n : ℕ)
    (f g : SSet.RelativeMorphism A (SSet.Subcomplex.ofSimplex (simplicialEMBase G n))
      (SSet.const (simplicialEMBaseObj G n))) :
    Nonempty (SSet.RelativeMorphism.Homotopy f g) ↔
      (⟨(simplicialEMHomEquivCocycles G S n g.map).1 - (simplicialEMHomEquivCocycles G S n f.map).1,
        AddSubgroup.mem_inf.mpr
          ⟨sub_mem ((simplicialEMHomEquivCocycles_comp_eq_zero_iff G A n g.map).mp g.comm)
            ((simplicialEMHomEquivCocycles_comp_eq_zero_iff G A n f.map).mp f.comm),
           sub_mem (simplicialEMHomEquivCocycles G S n g.map).2
            (simplicialEMHomEquivCocycles G S n f.map).2⟩⟩ : RelCocycles G S A n) ∈
        RelCoboundaries G S A n := by
  constructor
  · rintro ⟨H⟩
    cases n with
    | zero =>
      have heq := simplicialHomotopic_zero_eq G
        { h := H.h, h₀ := H.h₀, h₁ := H.h₁, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }
      simp [RelCoboundaries, heq]
    | succ m =>
      let η := simplicialEMHomEquivCocycles G (S ⊗ Δ[1]) (m + 1) H.h
      let β : Cochain G S m := prismHomotopy G S m η.1
      have hβA : β ∈ RelCochains G S A m := funext fun ⟨σ, hσ⟩ => by
        change (∑ k : Fin (m + 1), (-1 : ℤ) ^ (k : ℕ) •
          η.1 (S.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc)) = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have hrel := congrArg (fun u => (simplicialEMHomEquivCocycles G ((A : SSet.{0}) ⊗ Δ[1]) (m + 1) u).1
          (⟨S.σ k σ, A.map _ hσ⟩, SSet.stdSimplex.objMk₁ k.succ.castSucc)) H.rel
        have h0 : η.1 (S.σ k σ, SSet.stdSimplex.objMk₁ k.succ.castSucc) = 0 := hrel
        rw [h0, smul_zero]
      refine ⟨⟨β, hβA⟩, Subtype.ext ?_⟩
      have hid := prismHomotopy_identity G S m η.1
      rw [show coboundary G (S ⊗ Δ[1]) (m + 1) η.1 = 0 from η.2, map_zero, add_zero] at hid
      change coboundary G S m β = _
      rw [hid, ← simplicialEMHomEquivCocycles_natural, ← simplicialEMHomEquivCocycles_natural, H.h₀, H.h₁]
  · intro hmem
    cases n with
    | zero =>
      have hsub : (simplicialEMHomEquivCocycles G S 0 g.map).1 -
          (simplicialEMHomEquivCocycles G S 0 f.map).1 = 0 := congrArg Subtype.val hmem
      exact ⟨SSet.RelativeMorphism.Homotopy.ofEq (SSet.RelativeMorphism.ext
        ((simplicialEMHomEquivCocycles G S 0).injective (Subtype.ext (sub_eq_zero.mp hsub).symm)))⟩
    | succ m =>
      rcases hmem with ⟨⟨β, hβA⟩, hβeq⟩
      have hdβ : coboundary G S m β = (simplicialEMHomEquivCocycles G S (m + 1) g.map).1 -
          (simplicialEMHomEquivCocycles G S (m + 1) f.map).1 := congrArg Subtype.val hβeq
      let γ : Cochain G (S ⊗ Δ[1]) m := fun p => if p.2 0 = 1 then β p.1 else 0
      let α₀ := simplicialEMHomEquivCocycles G S (m + 1) f.map
      let η : Cocycles G (S ⊗ Δ[1]) (m + 1) :=
        ⟨cochainMap G (fst S Δ[1]) (m + 1) α₀.1 + coboundary G (S ⊗ Δ[1]) m γ, by
          change coboundary G _ (m + 1) _ = 0
          rw [map_add, ← cochainMap_coboundary, show coboundary G S (m + 1) α₀.1 = 0 from α₀.2,
            map_zero, coboundary_coboundary, add_zero]⟩
      let h := (simplicialEMHomEquivCocycles G (S ⊗ Δ[1]) (m + 1)).symm η
      have hη : (simplicialEMHomEquivCocycles G (S ⊗ Δ[1]) (m + 1) h).1 = η.1 :=
        congrArg Subtype.val ((simplicialEMHomEquivCocycles G (S ⊗ Δ[1]) (m + 1)).apply_symm_apply η)
      have hγ0 : cochainMap G SSet.ι₀ m γ = 0 := funext fun σ => by
        rw [cochainMap_apply, ι₀_app_eq]
        change (if SSet.stdSimplex.objMk₁.{0} (Fin.last (m + 1)) 0 = 1 then β σ else 0) = 0
        have h0lt : (0 : Fin (m + 2)) < Fin.last (m + 1) := by change 0 < m + 1; omega
        simp [SSet.stdSimplex.objMk₁_apply, h0lt]
      have hγ1 : cochainMap G SSet.ι₁ m γ = β := funext fun σ => by
        rw [cochainMap_apply, ι₁_app_eq]
        change (if SSet.stdSimplex.objMk₁.{0} 0 0 = 1 then β σ else 0) = β σ
        simp [SSet.stdSimplex.objMk₁_apply]
      have hh0 : SSet.ι₀ ≫ h = f.map := by
        apply (simplicialEMHomEquivCocycles G S (m + 1)).injective; apply Subtype.ext
        rw [simplicialEMHomEquivCocycles_natural, hη]
        change cochainMap G SSet.ι₀ (m + 1) (cochainMap G (fst S Δ[1]) (m + 1) α₀.1 + coboundary G (S ⊗ Δ[1]) m γ) = α₀.1
        rw [map_add, ← cochainMap_comp, cochainMap_coboundary, hγ0, map_zero, add_zero,
          show SSet.ι₀ (X := S) ≫ fst S Δ[1] = 𝟙 S by simp, cochainMap_id]
      have hh1 : SSet.ι₁ ≫ h = g.map := by
        apply (simplicialEMHomEquivCocycles G S (m + 1)).injective; apply Subtype.ext
        rw [simplicialEMHomEquivCocycles_natural, hη]
        change cochainMap G SSet.ι₁ (m + 1) (cochainMap G (fst S Δ[1]) (m + 1) α₀.1 + coboundary G (S ⊗ Δ[1]) m γ) = _
        rw [map_add, ← cochainMap_comp, cochainMap_coboundary, hγ1, hdβ,
          show SSet.ι₁ (X := S) ≫ fst S Δ[1] = 𝟙 S by simp, cochainMap_id, add_sub_cancel]
      have hrel : A.ι ▷ Δ[1] ≫ h = fst (A : SSet.{0}) Δ[1] ≫ SSet.const (simplicialEMBaseObj G (m + 1)) ≫
            (SSet.Subcomplex.ofSimplex (simplicialEMBase G (m + 1))).ι := by
        apply (simplicialEMHomEquivCocycles G ((A : SSet.{0}) ⊗ Δ[1]) (m + 1)).injective
        apply Subtype.ext; rw [simplicialEMHomEquivCocycles_natural, hη]
        have hγA : cochainMap G (A.ι ▷ Δ[1]) m γ = 0 := funext fun ⟨⟨σ, hσ⟩, τ⟩ => by
          change (if τ 0 = 1 then β σ else 0) = 0
          have h0 : β σ = 0 := congrFun hβA ⟨σ, hσ⟩; simp [h0]
        have hαA : cochainMap G A.ι (m + 1) α₀.1 = 0 :=
          (simplicialEMHomEquivCocycles_comp_eq_zero_iff G A (m + 1) f.map).mp f.comm
        have hrhs : (simplicialEMHomEquivCocycles G ((A : SSet.{0}) ⊗ Δ[1]) (m + 1)
            (fst (A : SSet.{0}) Δ[1] ≫ SSet.const (simplicialEMBaseObj G (m + 1)) ≫
              (SSet.Subcomplex.ofSimplex (simplicialEMBase G (m + 1))).ι)).1 = 0 := funext fun _ => rfl
        rw [hrhs]; change cochainMap G (A.ι ▷ Δ[1]) (m + 1) (cochainMap G (fst S Δ[1]) (m + 1) α₀.1 +
          coboundary G (S ⊗ Δ[1]) m γ) = 0
        rw [map_add, ← cochainMap_comp, cochainMap_coboundary, hγA, map_zero, add_zero,
          show A.ι ▷ Δ[1] ≫ fst S Δ[1] = fst (A : SSet.{0}) Δ[1] ≫ A.ι by simp,
          cochainMap_comp, hαA, map_zero]
      exact ⟨{ h := h, h₀ := hh0, h₁ := hh1, rel := hrel }⟩

/-- Simplicial homotopy classes `[S, T]` of simplicial maps `S ⟶ T` modulo `SSet.Homotopy`. -/
def SimplicialHomotopyClasses (S T : SSet.{0}) : Type :=
  Quot (α := S ⟶ T) (fun f g => Nonempty (SSet.Homotopy f g))

/-- Absolute homotopy characterization for `S ⟶ simplicialEM G n`. -/
theorem simplicialHomotopic_simplicialEM_iff {S : SSet.{0}} (n : ℕ) (f g : S ⟶ simplicialEM G n) :
    Nonempty (SSet.Homotopy f g) ↔
      (simplicialEMHomEquivCocycles G S n g - simplicialEMHomEquivCocycles G S n f) ∈
        Coboundaries G S n := by
  let f' : SSet.RelativeMorphism (⊥ : S.Subcomplex) (SSet.Subcomplex.ofSimplex (simplicialEMBase G n))
      (SSet.const (simplicialEMBaseObj G n)) := ⟨f, by ext q ⟨_, hx⟩; exact hx.elim⟩
  let g' : SSet.RelativeMorphism (⊥ : S.Subcomplex) (SSet.Subcomplex.ofSimplex (simplicialEMBase G n))
      (SSet.const (simplicialEMBaseObj G n)) := ⟨g, by ext q ⟨_, hx⟩; exact hx.elim⟩
  have hrel : Nonempty (SSet.Homotopy f g) ↔ Nonempty (SSet.RelativeMorphism.Homotopy f' g') :=
    ⟨fun ⟨H⟩ => ⟨{ h := H.h, h₀ := H.h₀, h₁ := H.h₁, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩,
     fun ⟨H⟩ => ⟨{ h := H.h, h₀ := H.h₀, h₁ := H.h₁, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩⟩
  rw [hrel, relSimplicialHomotopic_simplicialEM_iff G ⊥ n f' g']
  cases n with
  | zero => simp only [RelCoboundaries, Coboundaries, AddSubgroup.mem_bot, Subtype.ext_iff]; rfl
  | succ m =>
    exact ⟨fun ⟨⟨β, _⟩, hβ⟩ => ⟨β, Subtype.ext (show coboundary G S m β = _ from congrArg Subtype.val hβ)⟩,
      fun ⟨β, hβ⟩ => ⟨⟨β, funext fun ⟨_, hx⟩ => hx.elim⟩,
        Subtype.ext (show coboundary G S m β = _ from congrArg Subtype.val hβ)⟩⟩

/-- **Representability for `G`-valued cohomology:**
`SimplicialHomotopyClasses S (simplicialEM G n) ≃ SimpCohomology G S n`. -/
def simplicialEM_representability (S : SSet.{0}) (n : ℕ) :
    SimplicialHomotopyClasses S (simplicialEM G n) ≃ SimpCohomology G S n where
  toFun := Quot.lift (fun f => simpCohomologyMk G S n (simplicialEMHomEquivCocycles G S n f))
    fun f g h => QuotientAddGroup.eq.mpr (by
      rw [neg_add_eq_sub]; exact (simplicialHomotopic_simplicialEM_iff G n f g).mp h)
  invFun := Quotient.lift (fun α => Quot.mk _ ((simplicialEMHomEquivCocycles G S n).symm α))
    fun α β h => Quot.sound ((simplicialHomotopic_simplicialEM_iff G n _ _).mpr (by
      simp only [AddEquiv.apply_symm_apply]
      have h' : -α + β ∈ Coboundaries G S n := QuotientAddGroup.leftRel_apply.mp h
      rwa [neg_add_eq_sub] at h'))
  left_inv c := Quot.inductionOn c fun f =>
    congrArg (Quot.mk _) ((simplicialEMHomEquivCocycles G S n).symm_apply_apply f)
  right_inv x := Quotient.inductionOn' x fun α =>
    congrArg (simpCohomologyMk G S n) ((simplicialEMHomEquivCocycles G S n).apply_symm_apply α)

/-- **Mod-2 representability theorem:** for every `S : SSet.{0}` and `n : ℕ`,
`SimplicialHomotopyClasses S (simplicialEM (ZMod 2) n) ≃ Mod2CapProduct.Cohomology S n`. -/
def simplicialK_representability (S : SSet.{0}) (n : ℕ) :
    SimplicialHomotopyClasses S (simplicialEM (ZMod 2) n) ≃ Mod2CapProduct.Cohomology S n :=
  (simplicialEM_representability (ZMod 2) S n).trans (simpCohomologyZMod2Equiv S n).toEquiv
/-- Explicit classifying map `S ⟶ K(ZMod 2, n)` representing a mod-2 `n`-cocycle `α`. -/
def representingMap (S : SSet.{0}) {n : ℕ} (α : Mod2CapProduct.cocycles S n) :
    S ⟶ simplicialEM (ZMod 2) n :=
  (simplicialEMHomEquivCocycles (ZMod 2) S n).symm ((cocyclesZMod2Equiv S n).symm α)
@[simp] theorem simplicialK_representability_representingMap (S : SSet.{0}) {n : ℕ}
    (α : Mod2CapProduct.cocycles S n) :
    simplicialK_representability S n (Quot.mk _ (representingMap S α)) =
      Mod2CapProduct.cohomologyMk S n α := by
  change simpCohomologyZMod2Equiv S n (simpCohomologyMk (ZMod 2) S n
    (simplicialEMHomEquivCocycles (ZMod 2) S n (representingMap S α))) = _
  rw [representingMap, AddEquiv.apply_symm_apply]; rfl
/-- Relative simplicial homotopy classes `[(S, A), (K(G, n), 0)]`. -/
abbrev RelSimplicialHomotopyClasses (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) : Type :=
  SSet.RelativeMorphism.HomotopyClass A (SSet.Subcomplex.ofSimplex (simplicialEMBase G n))
    (SSet.const (simplicialEMBaseObj G n))

/-- Relative representability: `RelSimplicialHomotopyClasses G S A n ≃ RelSimpCohomology G S A n`. -/
def simplicialEM_relRepresentability (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    RelSimplicialHomotopyClasses G S A n ≃ RelSimpCohomology G S A n where
  toFun := Quot.lift
    (fun f => relSimpCohomologyMk G S A n
      ⟨(simplicialEMHomEquivCocycles G S n f.map).1,
        AddSubgroup.mem_inf.mpr
          ⟨(simplicialEMHomEquivCocycles_comp_eq_zero_iff G A n f.map).mp f.comm,
           (simplicialEMHomEquivCocycles G S n f.map).2⟩⟩)
    fun f g h => QuotientAddGroup.eq.mpr (by
      rw [neg_add_eq_sub]; exact (relSimplicialHomotopic_simplicialEM_iff G A n f g).mp h)
  invFun := Quotient.lift
    (fun α => SSet.RelativeMorphism.homotopyClass
      ⟨(simplicialEMHomEquivCocycles G S n).symm ⟨α.1, (AddSubgroup.mem_inf.mp α.2).2⟩,
        (simplicialEMHomEquivCocycles_comp_eq_zero_iff G A n _).mpr
          (by simpa using (AddSubgroup.mem_inf.mp α.2).1)⟩)
    fun α β h => Quot.sound ((relSimplicialHomotopic_simplicialEM_iff G A n _ _).mpr (by
      have h' : β - α ∈ RelCoboundaries G S A n := by
        have := QuotientAddGroup.leftRel_apply.mp h; rwa [neg_add_eq_sub] at this
      convert h' using 1; apply Subtype.ext; simp))
  left_inv c := Quot.inductionOn c fun f => by
    change SSet.RelativeMorphism.homotopyClass _ = SSet.RelativeMorphism.homotopyClass f
    congr 1; exact SSet.RelativeMorphism.ext (by simp)
  right_inv x := Quotient.inductionOn' x fun α => by
    change relSimpCohomologyMk G S A n _ = relSimpCohomologyMk G S A n α
    congr 1; apply Subtype.ext; funext σ; simp

end Representability

/-! ### 3. Simplicial Homotopy Groups `π_k(K(G, n))` and Concrete Witnesses -/

section HomotopyGroups

variable (G : Type) [AddCommGroup G]

/-- The `k`-th simplicial homotopy group `π_k(K(G, n), 0) := [(Δ[k], ∂Δ[k]), (K(G, n), 0)]`. -/
abbrev SimplicialHomotopyGroup (k n : ℕ) : Type := RelSimplicialHomotopyClasses G Δ[k] ∂Δ[k] n
instance instAddCommGroupSimplicialHomotopyGroup (k n : ℕ) :
    AddCommGroup (SimplicialHomotopyGroup G k n) :=
  (simplicialEM_relRepresentability G Δ[k] ∂Δ[k] n).addCommGroup
private def relRepAddEquiv (k n : ℕ) :
    SimplicialHomotopyGroup G k n ≃+ RelSimpCohomology G Δ[k] ∂Δ[k] n :=
  { simplicialEM_relRepresentability G Δ[k] ∂Δ[k] n with
    map_add' := fun _ _ => (simplicialEM_relRepresentability G Δ[k] ∂Δ[k] n).apply_symm_apply _ }
/-- **Homotopy groups of `K(G, n)` in degree `n`:** `π_n(K(G, n)) ≃+ G`. -/
def simplicialHomotopyGroup_simplicialEM_self (n : ℕ) : SimplicialHomotopyGroup G n n ≃+ G :=
  match n with
  | 0 => (relRepAddEquiv G 0 0).trans (relSimpCohomology_deltaZero_zero G)
  | n + 1 => (relRepAddEquiv G (n + 1) (n + 1)).trans ((relSimpCohomology_delta_shift G n n).symm.trans
      ((relRepAddEquiv G n n).symm.trans (simplicialHomotopyGroup_simplicialEM_self n)))
/-- **Vanishing of `π_k(K(G, n))` for `k ≠ n`:** `Subsingleton (π_k(K(G, n)))`. -/
theorem simplicialHomotopyGroup_simplicialEM_ne (k n : ℕ) (h : k ≠ n) :
    Subsingleton (SimplicialHomotopyGroup G k n) :=
  match k, n with
  | 0, 0 => absurd rfl h
  | 0, n + 1 =>
    letI := subsingleton_relSimpCohomology_deltaZero_succ G n
    (simplicialEM_relRepresentability G Δ[0] ∂Δ[0] (n + 1)).subsingleton
  | k + 1, 0 =>
    letI := subsingleton_relSimpCohomology_succ_zero G k
    (simplicialEM_relRepresentability G Δ[k + 1] ∂Δ[k + 1] 0).subsingleton
  | k + 1, n + 1 => by
    have := simplicialHomotopyGroup_simplicialEM_ne k n (fun heq => h (congrArg Nat.succ heq))
    have : Subsingleton (RelSimpCohomology G Δ[k] ∂Δ[k] n) :=
      (simplicialEM_relRepresentability G Δ[k] ∂Δ[k] n).symm.subsingleton
    have : Subsingleton (RelSimpCohomology G Δ[k + 1] ∂Δ[k + 1] (n + 1)) :=
      (relSimpCohomology_delta_shift G k n).toEquiv.symm.subsingleton
    exact (simplicialEM_relRepresentability G Δ[k + 1] ∂Δ[k + 1] (n + 1)).subsingleton

/-- Non-vacuous witness for `K(𝔽₂, 1)`. -/
theorem kzmod2_one_witness :
    Nontrivial (SimplicialHomotopyGroup (ZMod 2) 1 1) ∧
    Subsingleton (SimplicialHomotopyGroup (ZMod 2) 0 1) ∧
    Subsingleton (SimplicialHomotopyGroup (ZMod 2) 2 1) :=
  ⟨⟨(simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 1).symm 0,
    (simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 1).symm 1,
    fun h => zero_ne_one ((simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 1).symm.injective h)⟩,
   simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) 0 1 (by omega),
   simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) 2 1 (by omega)⟩
/-- Non-vacuous witness for `K(𝔽₂, 2)`. -/
theorem kzmod2_two_witness :
    Nontrivial (SimplicialHomotopyGroup (ZMod 2) 2 2) ∧
    Subsingleton (SimplicialHomotopyGroup (ZMod 2) 1 2) ∧
    Subsingleton (SimplicialHomotopyGroup (ZMod 2) 3 2) :=
  ⟨⟨(simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 2).symm 0,
    (simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 2).symm 1,
    fun h => zero_ne_one ((simplicialHomotopyGroup_simplicialEM_self (ZMod 2) 2).symm.injective h)⟩,
   simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) 1 2 (by omega),
   simplicialHomotopyGroup_simplicialEM_ne (ZMod 2) 3 2 (by omega)⟩
/-- Non-vacuous representability witness on `Δ[0]`. -/
theorem representingMap_cohomologyOne_ne_zero :
    simplicialK_representability Δ[0] 0
      (Quot.mk _ (representingMap Δ[0]
        ⟨Mod2CapProduct.cochainOne Δ[0], Mod2CapProduct.coboundary_cochainOne Δ[0]⟩)) ≠ 0 := by
  rw [simplicialK_representability_representingMap]
  intro h
  have h1 := congrArg (fun c => Mod2CapProduct.homologyKronecker Δ[0] 0 c
    (Mod2CapProduct.homologyMk Δ[0] 0
      ⟨Mod2CapProduct.simplexChain Δ[0] (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)), trivial⟩)) h
  simp [Mod2CapProduct.kronecker_simplexChain, Mod2CapProduct.cochainOne] at h1

end HomotopyGroups

end SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
