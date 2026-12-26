/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SimplicialHurewiczMap

/-!
# Simplicial Hurewicz Theorem

For any `(m - 1)`-connected Kan complex `(F, f₀)` and any abelian group `G`:

1. **Hurewicz Cocycle (`hurewiczCocycleOfHom`, `hurewiczCocycle`):** on any `n`-reduced Kan
   complex `E`, every additive homomorphism `φ : Additive (kanPi E e₀ (n + 1)) →+ G` defines an
   `(n + 1)`-cocycle in `Cocycles G E (n + 1)` (valid for all `n : ℕ`, including `n = 0` when
   `π₁(E)` is non-abelian). When `kanPi E e₀ (n + 1)` is abelian (automatic for `n ≥ 1`), taking
   `φ = id` yields the universal Hurewicz `(n + 1)`-cocycle.
2. **Cohomological Hurewicz Vanishing (`hurewicz_cohomology_vanish`):** `SimpCohomology G F k`
   vanishes for all `0 < k < m`.
3. **Cohomological Simplicial Hurewicz Theorem (`hurewicz_cohomology_equiv`,
   `hurewicz_mod2_equiv`):** `SimpCohomology G F (n + 1) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ G)`
   for any `n`-connected Kan complex `F`, using the intrinsic Kan homotopy group structure.
4. **Non-vacuous Witness (`hurewicz_kzmod2_witness`):** `H^1(K(ℤ/2, 2); ℤ/2) = 0` and
   `H^2(K(ℤ/2, 2); ℤ/2)` is nontrivial.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz

open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM

/-! ### 1. Universal Hurewicz Cocycle -/

section HurewiczCocycle

private lemma δ_constSimplex {X : SSet.{0}} (x₀ : X _⦋0⦌) (n : ℕ) (i : Fin (n + 2)) :
    X.δ i (constSimplex x₀ (n + 1)) = constSimplex x₀ n := by
  change X.map (SimplexCategory.δ i).op (X.map (⦋n + 1⦌.const ⦋0⦌ 0).op x₀) =
    X.map (⦋n⦌.const ⦋0⦌ 0).op x₀
  rw [← Functor.map_comp_apply, ← op_comp]; congr 1

private lemma δ_yonedaEquiv {X : SSet.{0}} {n : ℕ} (f : Δ[n + 1] ⟶ X) (i : Fin (n + 2)) :
    X.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]; symm
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))

/-- A simplex of dimension `n + 1` in an `n`-reduced simplicial set is automatically a pointed simplex. -/
def reducedPtSimplex {E : SSet.{0}} {e₀ : E _⦋0⦌} {n : ℕ}
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k) (σ : E _⦋n + 1⦌) :
    E.PtSimplex (n + 1) e₀ :=
  ptSimplexOfFaces (SSet.yonedaEquiv.symm σ) fun _ =>
    SSet.yonedaEquiv.injective (hred n (Nat.lt_succ_self n) _)

/-- Every additive homomorphism `φ : Additive (kanPi E e₀ (n + 1)) →+ G` into an abelian group `G`
defines an `(n + 1)`-cocycle on an `n`-reduced Kan complex `E` (valid for all `n`, including `n = 0`
when `π₁(E)` is non-abelian). -/
def hurewiczCocycleOfHom {G : Type} [AddCommGroup G] {E : SSet.{0}} [KanComplex E] {e₀ : E _⦋0⦌}
    {n : ℕ} (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k)
    (φ : Additive (kanPi E e₀ (n + 1)) →+ G) : Cocycles G E (n + 1) :=
  ⟨fun σ => φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred σ))), by
    funext τ0
    let τ : Δ[n + 2] ⟶ E := SSet.yonedaEquiv.symm τ0
    have hsum : ∀ d : ℕ, ∀ (k : ℕ) (_ : n - k = d) (τ : Δ[n + 2] ⟶ E),
        (∀ j : Fin (n + 3), j.1 < k → stdSimplex.δ j ≫ τ = SSet.const e₀) →
        (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 •
          φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ)))))) = 0 := by
      intro d; induction d with
      | zero =>
        intro k hk τ hτlt
        have hkn : n ≤ k := by omega
        let f : Fin (n + 3) → E.PtSimplex (n + 1) e₀ :=
          fun j => reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ))
        have hfmap : ∀ j, (f j).map = stdSimplex.δ j ≫ τ := fun _ => SSet.yonedaEquiv.symm_apply_apply _
        have hlt_zero : ∀ j : Fin (n + 3), j.1 < n → φ (Additive.ofMul (kanPiMk (f j))) = 0 := fun j hj => by
          have h1 : kanPiMk (f j) = 1 := by
            rw [kanPi_one_eq]; congr 1; apply RelativeMorphism.ext
            rw [hfmap j, hτlt j (lt_of_lt_of_le hj hkn)]; rfl
          rw [h1]; exact map_zero φ
        let M : PtSimplex.MulStruct (f (Fin.last n).succ.succ) (f (Fin.last n).castSucc.castSucc)
            (f (Fin.last n).succ.castSucc) (Fin.last n) :=
          ⟨τ, (hfmap _).symm, (hfmap _).symm, (hfmap _).symm,
            fun j hj => hτlt j (lt_of_lt_of_le (by simpa [Fin.lt_def, Fin.last] using hj) hkn),
            fun j hj => by
              exfalso; have h1 := j.2
              have h2 : n + 2 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
              omega⟩
        have hmul : φ (Additive.ofMul (kanPiMk (f (Fin.last n).succ.castSucc))) =
            φ (Additive.ofMul (kanPiMk (f (Fin.last n).succ.succ))) +
            φ (Additive.ofMul (kanPiMk (f (Fin.last n).castSucc.castSucc))) := by
          rw [kanPi_mul_eq_of_mulStruct_any M, ofMul_mul, map_add]
        have hsplit : (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 • φ (Additive.ofMul (kanPiMk (f j)))) =
            (-1 : ℤ) ^ n • φ (Additive.ofMul (kanPiMk (f (Fin.last n).castSucc.castSucc))) +
            (-1 : ℤ) ^ (n + 1) • φ (Additive.ofMul (kanPiMk (f (Fin.last n).succ.castSucc))) +
            (-1 : ℤ) ^ (n + 2) • φ (Additive.ofMul (kanPiMk (f (Fin.last n).succ.succ))) := by
          have hrest : ∑ j ∈ (Finset.univ : Finset (Fin (n + 3))) \
              {(Fin.last n).castSucc.castSucc, (Fin.last n).succ.castSucc, (Fin.last n).succ.succ},
              (-1 : ℤ) ^ j.1 • φ (Additive.ofMul (kanPiMk (f j))) = 0 := by
            apply Finset.sum_eq_zero; intro j hj
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have : j.1 < n := by
              have h1 : j.1 ≠ n := fun h => hj.2.1 (Fin.ext (by simp [h]))
              have h2 : j.1 ≠ n + 1 := fun h => hj.2.2.1 (Fin.ext (by simp [h]))
              have h3 : j.1 ≠ n + 2 := fun h => hj.2.2.2 (Fin.ext (by simp [h]))
              have := j.2; omega
            rw [hlt_zero j this, smul_zero]
          rw [← Finset.sum_sdiff (Finset.subset_univ
                {(Fin.last n).castSucc.castSucc, (Fin.last n).succ.castSucc, (Fin.last n).succ.succ}),
              hrest, zero_add,
              Finset.sum_insert (by simp [Fin.ext_iff]; omega),
              Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
          simp [Fin.last, add_assoc]
        rw [hsplit, hmul, smul_add,
            show (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n by rw [pow_add]; norm_num,
            show (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) by rw [pow_succ]; ring, neg_smul, neg_smul]
        abel
      | succ d ih =>
        intro k hk τ hτlt
        have hkn : k < n := by omega
        let f : Fin (n + 3) → E.PtSimplex (n + 1) e₀ :=
          fun j => reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ))
        have hfmap : ∀ j, (f j).map = stdSimplex.δ j ≫ τ := fun _ => SSet.yonedaEquiv.symm_apply_apply _
        let mFaces : ∀ (j : Fin (n + 3)) (_ : j ≠ ⟨k + 1, by omega⟩), Δ[n + 1] ⟶ E := fun j _ =>
          if j.1 = k then (f ⟨k, by omega⟩).map
          else if j.1 = k + 2 then (f ⟨k + 2, by omega⟩).map else SSet.const e₀
        have hmComp : horn.IsCompatible mFaces := by
          rw [horn.isCompatible_iff]; intro j l _ _ _; dsimp only [mFaces]
          split_ifs <;> simp [PtSimplex.δ_map]
        let Mmap := hmComp.liftOfKanComplex
        let c : E.PtSimplex (n + 1) e₀ :=
          reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ ⟨k + 1, by omega⟩ ≫ Mmap))
        have hc_map : c.map = stdSimplex.δ ⟨k + 1, by omega⟩ ≫ Mmap := SSet.yonedaEquiv.symm_apply_apply _
        let M : PtSimplex.MulStruct (f ⟨k + 2, by omega⟩) (f ⟨k, by omega⟩) c ⟨k, by omega⟩ :=
          ⟨Mmap,
           by rw [hmComp.δ_liftOfKanComplex _ (fun h => by have hv := congrArg Fin.val h; simp at hv)]
              dsimp [mFaces]; rw [if_pos rfl],
           hc_map.symm,
           by rw [hmComp.δ_liftOfKanComplex _ (fun h => by have hv := congrArg Fin.val h; simp at hv)]
              dsimp [mFaces]; rw [if_neg (by change k + 2 ≠ k; omega), if_pos rfl],
           fun j hj => by
             have hlt : j.1 < k := hj
             rw [hmComp.δ_liftOfKanComplex j (fun h => by have hv := congrArg Fin.val h; simp at hv; omega)]
             dsimp [mFaces]; rw [if_neg (by omega), if_neg (by omega)],
           fun j hj => by
             have hgt : k + 2 < j.1 := by simpa [Fin.lt_def] using hj
             rw [hmComp.δ_liftOfKanComplex j (fun h => by have hv := congrArg Fin.val h; simp at hv; omega)]
             dsimp [mFaces]; rw [if_neg (by omega), if_neg (by omega)]⟩
        have hcmul : φ (Additive.ofMul (kanPiMk c)) =
            φ (Additive.ofMul (kanPiMk (f ⟨k + 2, by omega⟩))) +
            φ (Additive.ofMul (kanPiMk (f ⟨k, by omega⟩))) := by
          rw [kanPi_mul_eq_of_mulStruct_any M, ofMul_mul, map_add]
        let D (a : E.PtSimplex (n + 1) e₀) := PtSimplex.RelStruct.refl a ⟨k + 1, by omega⟩
        let wFaces : ∀ (j : Fin (n + 4)) (_ : j ≠ ⟨k + 1, by omega⟩), Δ[n + 2] ⟶ E := fun j _ =>
          if j.1 = k then (D (f ⟨k, by omega⟩)).map
          else if j.1 = k + 2 then τ
          else if j.1 = k + 3 then Mmap
          else if hgt : k + 4 ≤ j.1 then (D (f ⟨j.1 - 1, by have := j.2; omega⟩)).map
          else SSet.const e₀
        have hwComp : horn.IsCompatible wFaces := by
          rw [horn.isCompatible_iff]; intro j l hj hl hjl; dsimp only [wFaces]
          have hlj : j.1 < l.1 := hjl
          have hj1 : j.1 ≠ k + 1 := fun h => hj (Fin.ext h)
          have hl1 : l.1 ≠ k + 1 := fun h => hl (Fin.ext h)
          by_cases hjk : j.1 = k
          · rw [if_pos hjk, if_neg (by omega)]
            by_cases hl2 : l.1 = k + 2
            · rw [if_pos hl2, show l.pred _ = (⟨k + 1, by omega⟩ : Fin (n + 2)).castSucc from Fin.ext (by simp; omega),
                  show j.castPred _ = ⟨k, by omega⟩ from Fin.ext (by simp; omega), (D _).δ_castSucc_map, hfmap]
            · by_cases hl3 : l.1 = k + 3
              · rw [if_neg hl2, if_pos hl3,
                    show l.pred _ = (⟨k + 1, by omega⟩ : Fin (n + 2)).succ from Fin.ext (by simp; omega),
                    show j.castPred _ = (⟨k, by omega⟩ : Fin (n + 1)).castSucc.castSucc from Fin.ext (by simp; omega),
                    (D _).δ_succ_map, M.δ_castSucc_castSucc_map]
              · have hl4 : k + 4 ≤ l.1 := by omega
                rw [if_neg hl2, if_neg hl3, dif_pos hl4,
                    (D _).δ_map_of_gt _ (by simp [Fin.lt_def]; omega),
                    (D _).δ_map_of_lt _ (by simp [Fin.lt_def]; omega)]
          · by_cases hj2 : j.1 = k + 2
            · rw [if_neg hjk, if_pos hj2, if_neg (by omega), if_neg (by omega)]
              by_cases hl3 : l.1 = k + 3
              · rw [if_pos hl3, show l.pred _ = ⟨k + 2, by omega⟩ from Fin.ext (by simp; omega),
                    show j.castPred _ = (⟨k, by omega⟩ : Fin (n + 1)).succ.succ from Fin.ext (by simp; omega),
                    M.δ_succ_succ_map, hfmap]
              · have hl4 : k + 4 ≤ l.1 := by omega
                rw [if_neg hl3, dif_pos hl4,
                    show j.castPred _ = (⟨k + 1, by omega⟩ : Fin (n + 2)).succ from Fin.ext (by simp; omega),
                    (D _).δ_succ_map, hfmap]; congr 2
            · by_cases hj3 : j.1 = k + 3
              · have hl4 : k + 4 ≤ l.1 := by omega
                rw [if_neg hjk, if_neg hj2, if_pos hj3, if_neg (by omega), if_neg (by omega), if_neg (by omega),
                    dif_pos hl4, M.δ_map_of_gt _ (by simp [Fin.lt_def]; omega),
                    (D _).δ_map_of_gt _ (by simp [Fin.lt_def]; omega)]
              · by_cases hj4 : k + 4 ≤ j.1
                · have hl4 : k + 4 ≤ l.1 := by omega
                  rw [if_neg hjk, if_neg hj2, if_neg hj3, dif_pos hj4,
                      if_neg (by omega), if_neg (by omega), if_neg (by omega), dif_pos hl4,
                      (D _).δ_map_of_gt _ (by simp [Fin.lt_def]; omega),
                      (D _).δ_map_of_gt _ (by simp [Fin.lt_def]; omega)]
                · rw [if_neg hjk, if_neg hj2, if_neg hj3, dif_neg hj4]
                  have hjlt : j.1 < k := by omega
                  split_ifs with hl0 hl2 hl3 hl4
                  · exact ((D _).δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
                  · exact (hτlt _ (by simp; omega)).symm
                  · exact (M.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
                  · exact ((D _).δ_map_of_lt _ (by simp [Fin.lt_def]; omega)).symm
                  · rfl
        let W := hwComp.liftOfKanComplex
        let τ' : Δ[n + 2] ⟶ E := stdSimplex.δ ⟨k + 1, by omega⟩ ≫ W
        have hτ'_face : ∀ r : Fin (n + 3),
            stdSimplex.δ r ≫ τ' =
              if r.1 < k + 1 then SSet.const e₀
              else if r.1 = k + 1 then (f ⟨k + 1, by omega⟩).map
              else if r.1 = k + 2 then c.map else (f r).map := by
          intro r; dsimp only [τ']
          by_cases hr : r.1 < k + 1
          · rw [if_pos hr, ← Category.assoc, stdSimplex_δ_δ_of_lt hr, Category.assoc,
                hwComp.δ_liftOfKanComplex r.castSucc (fun h => by have := congrArg Fin.val h; simp at this; omega)]
            dsimp only [wFaces]
            by_cases h0 : r.castSucc.1 = k
            · rw [if_pos h0]; exact (D _).δ_map_of_lt _ (by simp [Fin.lt_def])
            · rw [if_neg h0, if_neg (by simp; omega), if_neg (by simp; omega), dif_neg (by simp; omega)]; rfl
          · rw [if_neg hr, ← Category.assoc, stdSimplex_δ_δ_of_ge (not_lt.mp hr), Category.assoc,
                hwComp.δ_liftOfKanComplex r.succ (fun h => by have := congrArg Fin.val h; simp at this; omega)]
            dsimp only [wFaces]
            have hcp : (⟨k + 1, by omega⟩ : Fin (n + 4)).castPred
                (fun h => by have hv := congrArg Fin.val h; simp at hv; omega) = ⟨k + 1, by omega⟩ := Fin.ext rfl
            rw [hcp]
            by_cases hr1 : r.1 = k + 1
            · rw [if_pos hr1, if_neg (by simp; omega), if_pos (by simp; omega), hfmap]
            · by_cases hr2 : r.1 = k + 2
              · rw [if_neg hr1, if_pos hr2, if_neg (by simp; omega), if_neg (by simp; omega),
                    if_pos (by simp; omega), hc_map]
              · rw [if_neg hr1, if_neg hr2, if_neg (by simp; omega), if_neg (by simp; omega),
                    if_neg (by simp; omega), dif_pos (by simp; omega),
                    show (⟨k + 1, by omega⟩ : Fin (n + 3)) = (⟨k + 1, by omega⟩ : Fin (n + 2)).castSucc from rfl,
                    (D _).δ_castSucc_map]; congr 2
        have hih := ih (k + 1) (by omega) τ' (fun j hj => by rw [hτ'_face j, if_pos hj])
        have heq_sum : (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 • φ (Additive.ofMul (kanPiMk (f j)))) =
            ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 •
              φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ'))))) := by
          let g' : Fin (n + 3) → G := fun j =>
            φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ j ≫ τ')))))
          have hg'_eq : ∀ j : Fin (n + 3),
              g' j = if j.1 < k + 1 then 0 else if j.1 = k + 2 then φ (Additive.ofMul (kanPiMk c))
                     else φ (Additive.ofMul (kanPiMk (f j))) := fun j => by
            dsimp only [g']; rw [hτ'_face j]; split_ifs with h1 h2 h3
            · have h1' : kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (SSet.const e₀))) = 1 := by
                rw [kanPi_one_eq]; congr 1; apply RelativeMorphism.ext
                exact SSet.yonedaEquiv.symm_apply_apply _
              rw [h1']; exact map_zero φ
            · exfalso; omega
            · congr 3; apply RelativeMorphism.ext
              exact (SSet.yonedaEquiv.symm_apply_apply _).trans (by rw [hfmap, hfmap]; congr 2; exact Fin.ext (by simp; omega))
            · congr 3; apply RelativeMorphism.ext; exact SSet.yonedaEquiv.symm_apply_apply _
            · congr 3; apply RelativeMorphism.ext; exact SSet.yonedaEquiv.symm_apply_apply _
          change _ = ∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 • g' j
          simp_rw [hg'_eq]
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
          have hzero : ∀ j : Fin (n + 3), j ≠ ⟨k, by omega⟩ → j ≠ ⟨k + 2, by omega⟩ →
              (-1 : ℤ) ^ j.1 • φ (Additive.ofMul (kanPiMk (f j))) -
                (-1 : ℤ) ^ j.1 • (if j.1 < k + 1 then 0 else if j.1 = k + 2 then φ (Additive.ofMul (kanPiMk c))
                  else φ (Additive.ofMul (kanPiMk (f j)))) = 0 := fun j hjk hjk2 => by
            split_ifs with h1 h2
            · have hjlt : j.1 < k := by have : j.1 ≠ k := fun h => hjk (Fin.ext h); omega
              have h1' : kanPiMk (f j) = 1 := by
                rw [kanPi_one_eq]; congr 1; apply RelativeMorphism.ext; rw [hfmap, hτlt j hjlt]; rfl
              rw [h1', ofMul_one, map_zero φ, smul_zero, sub_self]
            · exact absurd (Fin.ext h2) hjk2
            · exact sub_self _
          rw [← Finset.sum_sdiff (Finset.subset_univ ({⟨k, by omega⟩, ⟨k + 2, by omega⟩} : Finset (Fin (n + 3)))),
              Finset.sum_eq_zero (fun j hj => by
                simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
                exact hzero j hj.2.1 hj.2.2),
              zero_add, Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
          simp only [Nat.lt_succ_self, ↓reduceIte, smul_zero, sub_zero, show ¬(k + 2 < k + 1) by omega]
          rw [hcmul, smul_add, show (-1 : ℤ) ^ (k + 2) = (-1 : ℤ) ^ k by rw [pow_add]; norm_num]; abel
        exact heq_sum.trans hih
    have h0 := hsum n 0 (Nat.sub_zero n) τ (fun _ hj => absurd hj (Nat.not_lt_zero _))
    have hδ : ∀ j : Fin (n + 3), E.δ j τ0 = SSet.yonedaEquiv (stdSimplex.δ j ≫ τ) := fun j => by
      simpa [τ] using δ_yonedaEquiv τ j
    change (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.1 •
      φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (E.δ j τ0))))) = 0
    simp_rw [hδ]; exact h0⟩

/-- The universal Hurewicz `(n + 1)`-cocycle on an `n`-reduced Kan complex `E` whose `(n + 1)`-st
homotopy group is commutative (automatically true for `n ≥ 1` via `kanPi_mul_comm`). -/
def hurewiczCocycle {E : SSet.{0}} [KanComplex E] {e₀ : E _⦋0⦌} {n : ℕ}
    (hcomm : ∀ a b : kanPi E e₀ (n + 1), a * b = b * a)
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k) :
    @Cocycles (Additive (kanPi E e₀ (n + 1)))
      (@Additive.addCommGroup _ (commGroupOfMulComm hcomm)) E (n + 1) :=
  @hurewiczCocycleOfHom (Additive (kanPi E e₀ (n + 1)))
    (@Additive.addCommGroup _ (commGroupOfMulComm hcomm)) E _ e₀ n hred (AddMonoidHom.id _)

lemma hurewiczCocycleOfHom_const {G : Type} [AddCommGroup G] {E : SSet.{0}} [KanComplex E]
    {e₀ : E _⦋0⦌} {n : ℕ} (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k)
    (φ : Additive (kanPi E e₀ (n + 1)) →+ G) :
    (hurewiczCocycleOfHom hred φ).1 (constSimplex e₀ (n + 1)) = 0 := by
  have h1 : reducedPtSimplex hred (constSimplex e₀ (n + 1)) = RelativeMorphism.const :=
    RelativeMorphism.ext (SSet.yonedaEquiv.injective (SSet.yonedaEquiv.apply_symm_apply _))
  change φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (constSimplex e₀ (n + 1))))) = 0
  rw [h1, ← kanPi_one_eq]; exact map_zero φ

end HurewiczCocycle

/-! ### 2. Cohomological Simplicial Hurewicz Theorem -/

section HurewiczTheorem

/-- Alternating sum of `1`s of length `k + 1` is `1` for `k` even and `0` for `k` odd. -/
private lemma sum_neg_one_pow (k : ℕ) :
    (∑ i : Fin (k + 1), (-1 : ℤ) ^ i.1) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    by_cases hk : Even k
    · rw [if_pos hk, if_neg (by rwa [Nat.even_add_one, not_not]),
          show (-1 : ℤ) ^ (k + 1) = -1 from Odd.neg_one_pow (Nat.even_iff.mp hk |> fun h => ⟨k / 2, by omega⟩)]
      ring
    · rw [if_neg hk, if_pos (by rwa [Nat.even_add_one]),
          show (-1 : ℤ) ^ (k + 1) = 1 from Even.neg_one_pow (by rwa [Nat.even_add_one])]
      ring

/-- **Cohomological Hurewicz Vanishing:** if `F` is an `(m - 1)`-connected Kan complex, then
`SimpCohomology G F k` vanishes for all `0 < k < m`. -/
theorem hurewicz_cohomology_vanish (G : Type) [AddCommGroup G] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) {m k : ℕ} (hk0 : 0 < k) (hkm : k < m)
    (hconn : ∀ j < m, Subsingleton (kanPi F f₀ j)) :
    Subsingleton (SimpCohomology G F k) := by
  let E := eilenbergSub F f₀ m
  refine ⟨fun a b => (eilenbergSub_cohomologyEquiv G f₀ m k hconn).injective ?_⟩
  suffices Subsingleton (SimpCohomology G E k) from this.elim _ _
  refine ⟨fun x y => QuotientAddGroup.induction_on x fun α => QuotientAddGroup.induction_on y fun β => ?_⟩
  suffices hzero : ∀ γ : Cocycles G E k, simpCohomologyMk G E k γ = 0 by
    change simpCohomologyMk G E k α = simpCohomologyMk G E k β; rw [hzero α, hzero β]
  intro γ; change (γ : SimpCohomology G E k) = 0; rw [QuotientAddGroup.eq_zero_iff]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0)
  have hconst : ∀ σ : E _⦋k' + 1⦌, γ.1 σ = γ.1 (constSimplex (eilenbergSubBase F f₀ m) (k' + 1)) := fun σ =>
    congrArg γ.1 (Subtype.ext (eilenbergSub_eq_const_of_lt hkm σ.2))
  by_cases hev : Even k'
  · have h0 := congrFun γ.2 (constSimplex (eilenbergSubBase F f₀ m) (k' + 2))
    simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h0
    simp_rw [δ_constSimplex, ← Finset.sum_smul, sum_neg_one_pow (k' + 2), if_pos (hev.add even_two), one_zsmul] at h0
    exact ⟨0, by rw [map_zero]; exact Subtype.ext (funext fun σ => by rw [hconst σ, h0]; rfl)⟩
  · refine ⟨fun _ => γ.1 (constSimplex (eilenbergSubBase F f₀ m) (k' + 1)), Subtype.ext (funext fun σ => ?_)⟩
    change (∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1 • γ.1 (constSimplex (eilenbergSubBase F f₀ m) (k' + 1))) = γ.1 σ
    rw [← Finset.sum_smul, sum_neg_one_pow (k' + 1), if_pos (by rwa [Nat.even_add_one]), one_zsmul, hconst σ]

/-- **Cohomological Simplicial Hurewicz Theorem:** for any `n`-connected Kan complex `F` and any
abelian group `G`, `SimpCohomology G F (n + 1) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ G)`. -/
def hurewicz_cohomology_equiv (G : Type) [AddCommGroup G] {F : SSet.{0}} [KanComplex F]
    (f₀ : F _⦋0⦌) (n : ℕ) (hconn : ∀ k < n + 1, Subsingleton (kanPi F f₀ k)) :
    SimpCohomology G F (n + 1) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ G) := by
  let E := eilenbergSub F f₀ (n + 1)
  let e₀ := eilenbergSubBase F f₀ (n + 1)
  have hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k := fun _ hk σ =>
    Subtype.ext (eilenbergSub_eq_const_of_lt hk σ.2)
  have heval_rel : ∀ (α : Cocycles G E (n + 1)) {s₁ s₂ : (E : SSet.{0}).PtSimplex (n + 1) e₀},
      Nonempty (PtSimplex.RelStruct s₁ s₂ (Fin.last (n + 1))) →
      α.1 (SSet.yonedaEquiv s₁.map) - α.1 (constSimplex e₀ (n + 1)) =
      α.1 (SSet.yonedaEquiv s₂.map) - α.1 (constSimplex e₀ (n + 1)) := by
    intro α s₁ s₂ ⟨R⟩
    have h0 := congrFun α.2 (SSet.yonedaEquiv R.map)
    simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h0
    have hface : ∀ i : Fin (n + 3), (E : SSet.{0}).δ i (SSet.yonedaEquiv R.map) =
        if i = (Fin.last (n + 1)).castSucc then SSet.yonedaEquiv s₁.map
        else if i = (Fin.last (n + 1)).succ then SSet.yonedaEquiv s₂.map
        else constSimplex e₀ (n + 1) := fun i => by
      rw [δ_yonedaEquiv]
      split_ifs with h1 h2
      · rw [h1, R.δ_castSucc_map]
      · rw [h2, R.δ_succ_map]
      · have hlt : i < (Fin.last (n + 1)).castSucc := by
          have : i.1 ≠ n + 1 := fun h => h1 (Fin.ext (by simp [h]))
          have : i.1 ≠ n + 2 := fun h => h2 (Fin.ext (by simp [h]))
          have := i.2; change i.1 < n + 1; omega
        rw [R.δ_map_of_lt i hlt]; rfl
    simp_rw [hface, apply_ite α.1] at h0
    have hsum : (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.1 • (if i = (Fin.last (n + 1)).castSucc then
          α.1 (SSet.yonedaEquiv s₁.map) else if i = (Fin.last (n + 1)).succ then
          α.1 (SSet.yonedaEquiv s₂.map) else α.1 (constSimplex e₀ (n + 1)))) =
        (-1 : ℤ) ^ (n + 1) • (α.1 (SSet.yonedaEquiv s₁.map) - α.1 (SSet.yonedaEquiv s₂.map)) +
          (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
        show Fin.last (n + 2) = (Fin.last (n + 1)).succ from Fin.ext rfl, Fin.val_succ,
        show (Fin.last (n + 1)).succ ≠ (Fin.last (n + 1)).castSucc from Fin.ne_of_gt Fin.castSucc_lt_succ]
      have hpre : ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 • (if i.castSucc.castSucc = (Fin.last (n + 1)).castSucc then
            α.1 (SSet.yonedaEquiv s₁.map) else if i.castSucc.castSucc = (Fin.last (n + 1)).succ then
            α.1 (SSet.yonedaEquiv s₂.map) else α.1 (constSimplex e₀ (n + 1))) =
          (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) := by
        rw [Finset.sum_smul]; apply Finset.sum_congr rfl; intro i _
        rw [if_neg (fun h => by have hv := congrArg Fin.val h; simp at hv; omega),
            if_neg (fun h => by have hv := congrArg Fin.val h; simp at hv; omega)]
      rw [hpre, show (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) by rw [pow_succ]; ring, neg_smul, smul_sub]; abel
    have hconst0 : (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) = 0 := by
      rw [sum_neg_one_pow n]; split_ifs with hev
      · have hc := congrFun α.2 (constSimplex e₀ (n + 2))
        simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
        simp_rw [δ_constSimplex, ← Finset.sum_smul, sum_neg_one_pow (n + 2), if_pos (hev.add even_two), one_zsmul] at hc
        rw [hc, smul_zero]
      · exact zero_smul _ _
    rw [hsum, hconst0, add_zero] at h0
    rcases Nat.even_or_odd (n + 1) with h | h
    · rw [h.neg_one_pow, one_zsmul, sub_eq_zero] at h0; rw [h0]
    · rw [h.neg_one_pow, neg_smul, one_zsmul, neg_eq_zero, sub_eq_zero] at h0; rw [h0]
  have heval_mul : ∀ (α : Cocycles G E (n + 1)) {a b c : (E : SSet.{0}).PtSimplex (n + 1) e₀}
      (M : PtSimplex.MulStruct a b c (Fin.last n)),
      α.1 (SSet.yonedaEquiv c.map) - α.1 (constSimplex e₀ (n + 1)) =
      (α.1 (SSet.yonedaEquiv a.map) - α.1 (constSimplex e₀ (n + 1))) +
      (α.1 (SSet.yonedaEquiv b.map) - α.1 (constSimplex e₀ (n + 1))) := by
    intro α a b c M
    have h0 := congrFun α.2 (SSet.yonedaEquiv M.map)
    simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at h0
    have hface : ∀ i : Fin (n + 3), (E : SSet.{0}).δ i (SSet.yonedaEquiv M.map) =
        if i = (Fin.last n).castSucc.castSucc then SSet.yonedaEquiv b.map
        else if i = (Fin.last n).succ.castSucc then SSet.yonedaEquiv c.map
        else if i = (Fin.last n).succ.succ then SSet.yonedaEquiv a.map
        else constSimplex e₀ (n + 1) := fun i => by
      rw [δ_yonedaEquiv]
      split_ifs with h1 h2 h3
      · rw [h1, M.δ_castSucc_castSucc_map]
      · rw [h2, show (Fin.last n).succ.castSucc = (Fin.last n).castSucc.succ from Fin.ext rfl,
            M.δ_succ_castSucc_map]
      · rw [h3, M.δ_succ_succ_map]
      · have hlt : i < (Fin.last n).castSucc.castSucc := by
          have : i.1 ≠ n := fun h => h1 (Fin.ext (by simp [h]))
          have : i.1 ≠ n + 1 := fun h => h2 (Fin.ext (by simp [h]))
          have : i.1 ≠ n + 2 := fun h => h3 (Fin.ext (by simp [h]))
          have := i.2; change i.1 < n; omega
        rw [M.δ_map_of_lt i hlt]; rfl
    simp_rw [hface, apply_ite α.1] at h0
    have hsum : (∑ i : Fin (n + 3), (-1 : ℤ) ^ i.1 • (if i = (Fin.last n).castSucc.castSucc then
          α.1 (SSet.yonedaEquiv b.map) else if i = (Fin.last n).succ.castSucc then
          α.1 (SSet.yonedaEquiv c.map) else if i = (Fin.last n).succ.succ then
          α.1 (SSet.yonedaEquiv a.map) else α.1 (constSimplex e₀ (n + 1)))) =
        (-1 : ℤ) ^ n • (α.1 (SSet.yonedaEquiv b.map) - α.1 (SSet.yonedaEquiv c.map) + α.1 (SSet.yonedaEquiv a.map)) +
          (∑ i : Fin n, (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte,
        show Fin.last (n + 2) = (Fin.last n).succ.succ from Fin.ext rfl,
        show (Fin.last (n + 1)).castSucc = (Fin.last n).succ.castSucc from Fin.ext rfl, Fin.val_succ,
        show (Fin.last n).succ.succ ≠ (Fin.last n).castSucc.castSucc from fun h => by have hv := congrArg Fin.val h; simp at hv; omega,
        show (Fin.last n).succ.succ ≠ (Fin.last n).succ.castSucc from fun h => by have hv := congrArg Fin.val h; simp at hv,
        show (Fin.last n).succ.castSucc ≠ (Fin.last n).castSucc.castSucc from fun h => by have hv := congrArg Fin.val h; simp at hv]
      have hpre : ∑ i : Fin n, (-1 : ℤ) ^ i.1 • (if i.castSucc.castSucc.castSucc = (Fin.last n).castSucc.castSucc then
            α.1 (SSet.yonedaEquiv b.map) else if i.castSucc.castSucc.castSucc = (Fin.last n).succ.castSucc then
            α.1 (SSet.yonedaEquiv c.map) else if i.castSucc.castSucc.castSucc = (Fin.last n).succ.succ then
            α.1 (SSet.yonedaEquiv a.map) else α.1 (constSimplex e₀ (n + 1))) =
          (∑ i : Fin n, (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) := by
        rw [Finset.sum_smul]; apply Finset.sum_congr rfl; intro i _
        rw [if_neg (fun h => by have hv := congrArg Fin.val h; simp at hv; omega),
            if_neg (fun h => by have hv := congrArg Fin.val h; simp at hv; omega),
            if_neg (fun h => by have hv := congrArg Fin.val h; simp at hv; omega)]
      rw [hpre, show (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n by rw [pow_add]; norm_num,
          show (-1 : ℤ) ^ (n + 1) = -((-1 : ℤ) ^ n) by rw [pow_succ]; ring, neg_smul, smul_add, smul_sub]; abel
    have htail : (∑ i : Fin n, (-1 : ℤ) ^ i.1) • α.1 (constSimplex e₀ (n + 1)) =
        -((-1 : ℤ) ^ n • α.1 (constSimplex e₀ (n + 1))) := by
      obtain _ | n' := n
      · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_smul, pow_zero, one_zsmul]
        have hc := congrFun α.2 (constSimplex e₀ 2)
        simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
        simp_rw [δ_constSimplex] at hc
        simp [Fin.sum_univ_three] at hc; rw [hc, neg_zero]
      · rw [sum_neg_one_pow n']; by_cases hev : Even n'
        · rw [if_pos hev, one_zsmul,
              show (-1 : ℤ) ^ (n' + 1) = -1 from Odd.neg_one_pow (Nat.even_iff.mp hev |> fun h => ⟨n' / 2, by omega⟩),
              neg_smul, one_zsmul, neg_neg]
        · rw [if_neg hev, zero_smul]
          have hc := congrFun α.2 (constSimplex e₀ (n' + 3))
          simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
          have hev3 : Even (n' + 3) := (by rwa [Nat.even_add_one] : Even (n' + 1)).add even_two
          simp_rw [δ_constSimplex, ← Finset.sum_smul, sum_neg_one_pow (n' + 3)] at hc
          rw [if_pos hev3, one_zsmul] at hc
          rw [hc, smul_zero, neg_zero]
    rw [hsum, htail, ← sub_eq_add_neg, ← smul_sub] at h0
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow, one_zsmul] at h0; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h0]; abel)
    · rw [h.neg_one_pow, neg_smul, one_zsmul, neg_eq_zero] at h0; exact eq_of_sub_eq_zero (by rw [← neg_zero, ← h0]; abel)
  let evalQ (α : Cocycles G E (n + 1)) : kanPi E e₀ (n + 1) → G :=
    Quot.lift (fun s => α.1 (SSet.yonedaEquiv s.map) - α.1 (constSimplex e₀ (n + 1)))
      (fun _ _ ⟨H⟩ => heval_rel α (homotopy_to_relStruct_last H))
  let evalCocycle : Cocycles G E (n + 1) →+ (Additive (kanPi E e₀ (n + 1)) →+ G) :=
    { toFun := fun α =>
        { toFun := fun x => evalQ α (Additive.toMul x)
          map_zero' := sub_self _
          map_add' := fun x y => by
            let x' := Additive.toMul x; let y' := Additive.toMul y
            change evalQ α (x' * y') = evalQ α x' + evalQ α y'
            refine Quot.inductionOn x' fun s => Quot.inductionOn y' fun t => ?_
            obtain ⟨st, ⟨M⟩⟩ := exists_mulStruct s t
            change evalQ α (kanPiMk s * kanPiMk t) = evalQ α (kanPiMk s) + evalQ α (kanPiMk t)
            rw [kanPi_mul_eq_of_mulStruct M]; exact heval_mul α M }
      map_zero' := by
        apply AddMonoidHom.ext; intro x; let x' := Additive.toMul x; change evalQ 0 x' = 0
        exact Quot.inductionOn x' fun _ => sub_self 0
      map_add' := fun α β => by
        apply AddMonoidHom.ext; intro x; let x' := Additive.toMul x; change evalQ (α + β) x' = evalQ α x' + evalQ β x'
        exact Quot.inductionOn x' fun _ => by dsimp [evalQ]; abel }
  let evalE : SimpCohomology G E (n + 1) →+ (Additive (kanPi E e₀ (n + 1)) →+ G) :=
    QuotientAddGroup.lift (Coboundaries G E (n + 1)) evalCocycle (by
      rintro α ⟨β, hβ⟩; rw [AddMonoidHom.mem_ker]; apply AddMonoidHom.ext; intro x
      let x' := Additive.toMul x; change evalQ α x' = 0
      refine Quot.inductionOn x' fun s => ?_
      change α.1 (SSet.yonedaEquiv s.map) - α.1 (constSimplex e₀ (n + 1)) = 0
      have hα := congrArg Subtype.val hβ
      have hσ : ∀ σ : E _⦋n + 1⦌, α.1 σ = (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1) • β (constSimplex e₀ n) := fun σ => by
        rw [← congrFun hα σ]; change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • β ((E : SSet.{0}).δ i σ)) = _
        have hδ : ∀ i : Fin (n + 2), (E : SSet.{0}).δ i σ = constSimplex e₀ n := fun _ => hred n (Nat.lt_succ_self n) _
        simp_rw [hδ, ← Finset.sum_smul]
      rw [hσ _, hσ _, sub_self])
  let invE : (Additive (kanPi E e₀ (n + 1)) →+ G) →+ SimpCohomology G E (n + 1) :=
    { toFun := fun φ => simpCohomologyMk G E (n + 1) (hurewiczCocycleOfHom hred φ)
      map_zero' := by
        have h0 : hurewiczCocycleOfHom hred (0 : Additive (kanPi E e₀ (n + 1)) →+ G) = 0 :=
          Subtype.ext (funext fun _ => rfl)
        change simpCohomologyMk G E (n + 1) (hurewiczCocycleOfHom hred 0) = 0; rw [h0, map_zero]
      map_add' := fun φ ψ => by rw [← map_add]; congr 1 }
  let equivE : SimpCohomology G E (n + 1) ≃+ (Additive (kanPi E e₀ (n + 1)) →+ G) :=
    { toFun := evalE
      invFun := invE
      left_inv := fun c => QuotientAddGroup.induction_on c fun α => by
        change simpCohomologyMk G E (n + 1) _ = simpCohomologyMk G E (n + 1) α
        rw [← sub_eq_zero, ← map_sub]
        change ((_ - α : Cocycles G E (n + 1)) : SimpCohomology G E (n + 1)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        have hev_val : ∀ σ : E _⦋n + 1⦌, (hurewiczCocycleOfHom hred (evalE (α : SimpCohomology G E (n + 1)))).1 σ =
            α.1 (SSet.yonedaEquiv (reducedPtSimplex hred σ).map) - α.1 (constSimplex e₀ (n + 1)) := fun _ => rfl
        by_cases hev : Even n
        · refine ⟨0, ?_⟩; rw [map_zero]; apply Subtype.ext; funext σ
          have hc := congrFun α.2 (constSimplex e₀ (n + 2))
          simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hc
          simp_rw [δ_constSimplex, ← Finset.sum_smul, sum_neg_one_pow (n + 2), if_pos (hev.add even_two), one_zsmul] at hc
          change (0 : G) = (hurewiczCocycleOfHom hred (evalE (α : SimpCohomology G E (n + 1)))).1 σ - α.1 σ
          rw [hev_val, hc, sub_zero,
              show SSet.yonedaEquiv (reducedPtSimplex hred σ).map = σ from SSet.yonedaEquiv.apply_symm_apply σ, sub_self]
        · refine ⟨fun _ => -α.1 (constSimplex e₀ (n + 1)), Subtype.ext (funext fun σ => ?_)⟩
          change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 • (-α.1 (constSimplex e₀ (n + 1)))) =
            (hurewiczCocycleOfHom hred (evalE (α : SimpCohomology G E (n + 1)))).1 σ - α.1 σ
          rw [hev_val, ← Finset.sum_smul, sum_neg_one_pow (n + 1), if_pos (by rwa [Nat.even_add_one]), one_zsmul,
              show SSet.yonedaEquiv (reducedPtSimplex hred σ).map = σ from SSet.yonedaEquiv.apply_symm_apply σ]; abel
      right_inv := fun φ => by
        apply AddMonoidHom.ext; intro x
        let x' := Additive.toMul x
        change (evalE (invE φ)) (Additive.ofMul x') = φ (Additive.ofMul x')
        refine Quot.inductionOn x' fun s => ?_
        have hval : (evalE (invE φ)) (Additive.ofMul (kanPiMk s)) =
            φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv s.map)))) -
            φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (constSimplex e₀ (n + 1))))) := rfl
        have h1 : reducedPtSimplex hred (SSet.yonedaEquiv s.map) = s :=
          RelativeMorphism.ext (SSet.yonedaEquiv.symm_apply_apply _)
        have h2 : reducedPtSimplex hred (constSimplex e₀ (n + 1)) = RelativeMorphism.const :=
          RelativeMorphism.ext (SSet.yonedaEquiv.injective (SSet.yonedaEquiv.apply_symm_apply _))
        change (evalE (invE φ)) (Additive.ofMul (kanPiMk s)) = φ (Additive.ofMul (kanPiMk s))
        rw [hval, h1, h2, ← kanPi_one_eq]; simp
      map_add' := evalE.map_add }
  let hpi_iso := eilenbergSub_kanPiMulEquiv f₀ (n + 1) n hconn
  let homEquiv : (Additive (kanPi E e₀ (n + 1)) →+ G) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ G) :=
    { toFun := fun φ => φ.comp (MulEquiv.toAdditive hpi_iso.symm).toAddMonoidHom
      invFun := fun ψ => ψ.comp (MulEquiv.toAdditive hpi_iso).toAddMonoidHom
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp
      map_add' := fun _ _ => by ext x; rfl }
  exact (eilenbergSub_cohomologyEquiv G f₀ (n + 1) (n + 1) hconn).trans (equivE.trans homEquiv)

/-- Mod-2 Cohomological Simplicial Hurewicz isomorphism on `Mod2CapProduct.Cohomology`. -/
def hurewicz_mod2_equiv {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌) (n : ℕ)
    (hconn : ∀ k < n + 1, Subsingleton (kanPi F f₀ k)) :
    Mod2CapProduct.Cohomology F (n + 1) ≃+ (Additive (kanPi F f₀ (n + 1)) →+ ZMod 2) :=
  (simpCohomologyZMod2Equiv F (n + 1)).symm.trans (hurewicz_cohomology_equiv (ZMod 2) f₀ n hconn)

/-- Concrete non-vacuous Hurewicz witness on `K(ℤ/2, 2)`: `H^1 = 0` and `H^2 ≃+ (π_2 →+ ℤ/2)` is nontrivial. -/
theorem hurewicz_kzmod2_witness :
    Subsingleton (Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) 2) 1) ∧
    Nontrivial (Mod2CapProduct.Cohomology (simplicialEM (ZMod 2) 2) 2) := by
  have hconn : ∀ k < 2, Subsingleton (kanPi (simplicialEM (ZMod 2) 2) (simplicialEMBase (ZMod 2) 2) k) :=
    fun _ hk => kanPi_simplicialEM_ne (ZMod 2) (by omega)
  refine ⟨(simpCohomologyZMod2Equiv _ 1).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (simplicialEMBase (ZMod 2) 2) (by omega) (by omega) hconn), ?_⟩
  let e := hurewicz_mod2_equiv (simplicialEMBase (ZMod 2) 2) 1 hconn
  let φ : Additive (kanPi (simplicialEM (ZMod 2) 2) (simplicialEMBase (ZMod 2) 2) 2) →+ ZMod 2 :=
    (kanPi_simplicialEM_self_succ (ZMod 2) 1).toAddMonoidHom
  refine ⟨e.symm 0, e.symm φ, fun h => ?_⟩
  have h0 := congrArg (fun f => f ((kanPi_simplicialEM_self_succ (ZMod 2) 1).symm 1)) (e.symm.injective h)
  simp [φ] at h0

end HurewiczTheorem

end SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
