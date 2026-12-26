/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingleGroupKanCore

/-!
# Skeletal Inverse and Homotopy on Reduced Single-Group Kan Complexes

Given an `n`-reduced Kan complex `(E, e₀)` with `Subsingleton (kanPi E e₀ k)` for all `k > n + 1`:

1. **`singleGroup_skeletalInverse`:** for any abelian group `G` and isomorphism
   `φ : Additive (kanPi E e₀ (n + 1)) ≃+ G`, constructs a pointed simplicial map
   `ψ : eilenbergSub (simplicialEM G (n + 1)) 0 (n + 1) ⟶ E` realizing `φ⁻¹` on `(n + 1)`-simplices,
   by skeletal induction on `skeletonOfMono`.
2. **`singleGroup_skeletalHomotopy`:** any pointed endomorphism `g : E ⟶ E` inducing the identity
   on `kanPi E e₀ (n + 1)` is simplicially homotopic to `𝟙 E`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan

open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz

/-- Given an `n`-reduced Kan complex `(E, e₀)` with `Subsingleton (kanPi E e₀ k)` for all `k > n + 1`,
an abelian group `G`, and an isomorphism `φ : Additive (kanPi E e₀ (n + 1)) ≃+ G`, there is a
pointed morphism `ψ : eilenbergSub (simplicialEM G (n + 1)) 0 (n + 1) ⟶ E` realizing `φ⁻¹` on
`(n + 1)`-simplices. -/
theorem singleGroup_skeletalInverse (G : Type) [AddCommGroup G]
    {E : SSet.{0}} [KanComplex E] (e₀ : E _⦋0⦌) (n : ℕ)
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k)
    (hhigh : ∀ k > n + 1, Subsingleton (kanPi E e₀ k))
    (φ : Additive (kanPi E e₀ (n + 1)) ≃+ G) :
    let E_K := eilenbergSub (simplicialEM G (n + 1)) (simplicialEMBase G (n + 1)) (n + 1)
    ∃ ψ : (E_K : SSet.{0}) ⟶ E,
      ψ.app (op ⦋0⦌) (eilenbergSubBase _ _ _) = e₀ ∧
      ∀ σ : (E_K : SSet.{0}) _⦋n + 1⦌,
        φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (ψ.app (op ⦋n + 1⦌) σ)))) =
          σ.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := by
  intro E_K
  let e_K : (E_K : SSet.{0}) _⦋0⦌ := eilenbergSubBase _ _ _
  let B : (E_K : SSet.{0}).Subcomplex := Subcomplex.ofSimplex e_K
  let S := skeletonOfMono B.ι
  have hS0 : S 0 = B := by rw [skeletonOfMono_zero]; ext ⟨⟨q⟩⟩ σ; simp [Subcomplex.range]
  have hB_le : ∀ d : ℕ, B ≤ S d := fun d => hS0 ▸ S.monotone (Nat.zero_le d)
  have hE0 : ∀ x : E _⦋0⦌, x = e₀ := fun x =>
    (hred 0 (Nat.zero_lt_succ n) x).trans (by
      change E.map (⦋0⦌.const ⦋0⦌ 0).op e₀ = e₀
      rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from by ext i; exact congrArg Fin.val (Fin.eq_zero i).symm,
          op_id, Functor.map_id_apply])
  have hEK_lt : ∀ k < n + 1, ∀ σ : (E_K : SSet.{0}) _⦋k⦌, σ = constSimplex e_K k := fun _ hk σ =>
    Subtype.ext (eilenbergSub_eq_const_of_lt hk σ.2)
  have hS_eq_B : ∀ k ≤ n + 1, S k = B := by
    intro k hk; induction k with
    | zero => exact hS0
    | succ k ih =>
      have hkB := ih (Nat.le_of_succ_le hk)
      apply le_antisymm _ (hB_le (k + 1))
      intro ⟨⟨q⟩⟩ σ hσ
      have hx := relativeCellComplexOfMono.range_r_app_union_range_b_app B.ι k (op ⦋q⦌)
      have hmem : (⟨σ, hσ⟩ : (S (k + 1) : SSet.{0}) _⦋q⦌) ∈
          Set.range ((relativeCellComplexOfMono.r B.ι k).app (op ⦋q⦌)) ∪
          Set.range ((relativeCellComplexOfMono.b B.ι k).app (op ⦋q⦌)) := hx ▸ Set.mem_univ _
      rcases hmem with ⟨y, hy⟩ | ⟨y, hy⟩
      · have hy1 : σ = y.1 := (congrArg Subtype.val hy).symm
        rw [hy1]; exact hkB.le (op ⦋q⦌) y.2
      · obtain ⟨c, _, _⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective y
        have hc0 : c.simplex = constSimplex e_K k := hEK_lt k (Nat.lt_of_succ_le hk) c.simplex
        exact False.elim (c.notMem ⟨⟨c.simplex, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr
          ⟨⦋k⦌.const ⦋0⦌ 0, hc0.symm⟩⟩, rfl⟩)
  let Data (d : ℕ) := { f : (S d : SSet.{0}) ⟶ E //
    Subcomplex.homOfLE (hB_le d) ≫ f = SSet.const e₀ ∧
    (∀ (hd : n + 1 < d) (σ : (E_K : SSet.{0}) _⦋n + 1⦌),
      φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred
        (f.app (op ⦋n + 1⦌) ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι hd]; trivial⟩)))) =
        σ.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) }
  let step : ∀ d (D : Data d), { D' : Data (d + 1) // relativeCellComplexOfMono.r B.ι d ≫ D'.1 = D.1 } := by
    intro d ⟨fd, hfd0, hfdn⟩
    have cellExt : ∀ c : relativeCellComplexOfMono.Cell B.ι d,
        ∃ fc : Δ[d] ⟶ E,
          ∂Δ[d].ι ≫ fc = c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι d ≫ fd ∧
          (∀ (h : d = n + 1),
            φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (h ▸ fc))))) =
              (h ▸ c.simplex).1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) := by
      intro c
      let g : (∂Δ[d] : SSet.{0}) ⟶ E := c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι d ≫ fd
      by_cases hlt : d < n + 1
      · exfalso
        have hc0 : c.simplex = constSimplex e_K d := hEK_lt d hlt c.simplex
        exact c.notMem ⟨⟨c.simplex, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨⦋d⦌.const ⦋0⦌ 0, hc0.symm⟩⟩, rfl⟩
      · by_cases heq : d = n + 1
        · subst heq
          let x : G := c.simplex.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
          let s : E.PtSimplex (n + 1) e₀ := (Additive.toMul (φ.symm x)).out
          have hs_eq : kanPiMk s = Additive.toMul (φ.symm x) := Quot.out_eq _
          refine ⟨s.map, ?_, fun _ => ?_⟩
          · ext ⟨⟨q⟩⟩ ⟨σ, hσ⟩
            have hg0 : g.app (op ⦋q⦌) ⟨σ, hσ⟩ = constSimplex e₀ q := by
              obtain ⟨j, σ', rfl⟩ := factor_through_δ_of_boundary σ hσ
              let topj : (∂Δ[n + 1] : SSet.{0}) _⦋n⦌ := (boundary.ι j).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
              have hnat := ConcreteCategory.congr_hom (g.naturality (stdSimplex.objEquiv σ').op) topj
              have hmap : (∂Δ[n + 1] : SSet.{0}).map (stdSimplex.objEquiv σ').op topj = ⟨(stdSimplex.δ j).app (op ⦋q⦌) σ', hσ⟩ := by
                apply Subtype.ext; apply stdSimplex.objEquiv.injective; ext a; rfl
              rw [← hmap]; change ((∂Δ[n + 1] : SSet.{0}).map _ ≫ g.app (op ⦋q⦌)) topj = _
              rw [hnat]; change E.map (stdSimplex.objEquiv σ').op (g.app (op ⦋n⦌) topj) = constSimplex e₀ q
              rw [hred n (Nat.lt_succ_self n) (g.app (op ⦋n⦌) topj)]
              exact eilenbergSub_const_mem E e₀ (q + 1) n q (Nat.lt_succ_self q) (stdSimplex.objEquiv σ')
            have hs0 : (∂Δ[n + 1].ι ≫ s.map).app (op ⦋q⦌) ⟨σ, hσ⟩ = constSimplex e₀ q :=
              ConcreteCategory.congr_hom (NatTrans.congr_app s.comm (op ⦋q⦌)) ⟨σ, hσ⟩
            exact hs0.trans hg0.symm
          · have h1 : reducedPtSimplex hred (SSet.yonedaEquiv s.map) = s :=
              RelativeMorphism.ext (SSet.yonedaEquiv.symm_apply_apply _)
            rw [h1, hs_eq]; exact φ.apply_symm_apply x
        · obtain ⟨d'', rfl⟩ : ∃ d'', d = d'' + 2 := ⟨d - 2, by omega⟩
          let hfaces : ∀ (j : Fin (d'' + 3)) (_ : j ≠ 0), Δ[d'' + 1] ⟶ E := fun j _ => boundary.ι j ≫ g
          have hcomp : horn.IsCompatible hfaces := by
            rw [horn.isCompatible_iff]; intro j l _ _ hjl; dsimp only [hfaces]
            have hface_eq : stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ boundary.ι j =
                stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ boundary.ι l := by
              rw [← cancel_mono ∂Δ[d'' + 2].ι, Category.assoc, Category.assoc]
              change stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ stdSimplex.δ j =
                stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ stdSimplex.δ l
              have hle : j.castPred (Fin.ne_last_of_lt hjl) ≤ l.pred (Fin.ne_zero_of_lt hjl) := by
                rw [Fin.le_def]; change j.1 ≤ l.1 - 1; omega
              have hδ := stdSimplex.δ_comp_δ (i := j.castPred (Fin.ne_last_of_lt hjl))
                (j := l.pred (Fin.ne_zero_of_lt hjl)) hle
              simpa [Fin.castSucc_castPred, Fin.succ_pred] using hδ.symm
            rw [← Category.assoc _ _ g, ← Category.assoc _ _ g, hface_eq]
          let K := hcomp.liftOfKanComplex
          have hK : ∀ j : Fin (d'' + 3), j ≠ 0 → stdSimplex.δ j ≫ K = boundary.ι j ≫ g :=
            fun j hj => hcomp.δ_liftOfKanComplex j hj
          have hH : ∃ H : Δ[d'' + 1] ⊗ Δ[1] ⟶ E,
              ι₀ ≫ H = stdSimplex.δ 0 ≫ K ∧ ι₁ ≫ H = boundary.ι 0 ≫ g ∧
              (∂Δ[d'' + 1].ι ▷ Δ[1]) ≫ H = fst _ _ ≫ ∂Δ[d'' + 1].ι ≫ stdSimplex.δ 0 ≫ K := by
            by_cases hd' : d'' + 1 = n + 1
            · have hd'' : d'' = n := by omega
              subst d''
              let u : E.PtSimplex (n + 1) e₀ := reducedPtSimplex hred (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ K))
              let v : E.PtSimplex (n + 1) e₀ := reducedPtSimplex hred (SSet.yonedaEquiv (boundary.ι 0 ≫ g))
              have hu_map : u.map = stdSimplex.δ 0 ≫ K := SSet.yonedaEquiv.symm_apply_apply _
              have hv_map : v.map = boundary.ι 0 ≫ g := SSet.yonedaEquiv.symm_apply_apply _
              have hαK := congrFun (hurewiczCocycleOfHom hred φ.toAddMonoidHom).2 (SSet.yonedaEquiv K)
              simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hαK
              have hαc := congrFun c.simplex.1.2 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
              simp only [coboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply] at hαc
              have hg_face : ∀ j : Fin (n + 3),
                  φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (SSet.yonedaEquiv (boundary.ι j ≫ g))))) =
                    c.simplex.1.1 ((Δ[n + 2]).δ j (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) := fun j => by
                have hbg : SSet.yonedaEquiv (boundary.ι j ≫ g) =
                    fd.app (op ⦋n + 1⦌) ⟨(E_K : SSet.{0}).δ j c.simplex,
                      by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩ := by
                  have h1 : (boundary.ι j ≫ c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι (n + 2)).app (op ⦋n + 1⦌)
                      (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
                      ⟨(E_K : SSet.{0}).δ j c.simplex, by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩ := by
                    apply Subtype.ext
                    have h2 := ConcreteCategory.congr_hom
                      (NatTrans.congr_app (c.ι_t_ι_eq_ι_l_b_ι.trans (congrArg (∂Δ[n + 2].ι ≫ ·) c.ι_b_ι)) (op ⦋n + 1⦌))
                      ((boundary.ι j).app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
                    exact h2.trans (by
                      have hδc := ConcreteCategory.congr_hom (c.map.naturality (SimplexCategory.δ j).op)
                        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
                      have harg : (stdSimplex.δ j).app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) =
                          (Δ[n + 2]).map (SimplexCategory.δ j).op (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)) := by
                        apply stdSimplex.objEquiv.injective; ext a; rfl
                      change c.map.app (op ⦋n + 1⦌) ((stdSimplex.δ j).app (op ⦋n + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))) = _
                      rw [harg]
                      exact hδc.trans (congrArg ((E_K : SSet.{0}).δ j)
                        (SSet.yonedaEquiv.apply_symm_apply c.simplex)))
                  exact congrArg (fd.app (op ⦋n + 1⦌)) h1
                rw [hbg, hfdn (Nat.lt_succ_self _) ((E_K : SSet.{0}).δ j c.simplex)]; rfl
              have hδK : ∀ j : Fin (n + 3), E.δ j (SSet.yonedaEquiv K) = SSet.yonedaEquiv (stdSimplex.δ j ≫ K) := fun j => by
                rw [SSet.yonedaEquiv_comp]; symm
                exact ConcreteCategory.congr_hom (K.naturality (SimplexCategory.δ j).op)
                  (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))
              rw [Fin.sum_univ_succ] at hαK hαc
              simp only [Fin.val_zero, pow_zero, one_zsmul] at hαK hαc
              have htail_eq : (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.1 •
                  (hurewiczCocycleOfHom hred φ.toAddMonoidHom).1 (E.δ i.succ (SSet.yonedaEquiv K))) =
                ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.1 •
                  c.simplex.1.1 ((Δ[n + 2]).δ i.succ (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) :=
                Finset.sum_congr rfl fun i _ => congrArg _ (by rw [hδK, hK i.succ (Fin.succ_ne_zero i)]; exact hg_face i.succ)
              have hφuv : φ (Additive.ofMul (kanPiMk u)) = φ (Additive.ofMul (kanPiMk v)) := by
                have hK0 : (hurewiczCocycleOfHom hred φ.toAddMonoidHom).1 (E.δ 0 (SSet.yonedaEquiv K)) =
                    φ (Additive.ofMul (kanPiMk u)) := by rw [hδK 0]; rfl
                rw [hK0, htail_eq] at hαK
                rw [hg_face 0]
                have hαc' : c.simplex.1.1 ((Δ[n + 2]).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) +
                    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.1 •
                      c.simplex.1.1 ((Δ[n + 2]).δ i.succ (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) = 0 := hαc
                apply eq_of_sub_eq_zero
                calc φ (Additive.ofMul (kanPiMk u)) -
                      c.simplex.1.1 ((Δ[n + 2]).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)))
                    = (φ (Additive.ofMul (kanPiMk u)) + ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.1 •
                        c.simplex.1.1 ((Δ[n + 2]).δ i.succ (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)))) -
                      (c.simplex.1.1 ((Δ[n + 2]).δ 0 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌))) +
                        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.succ.1 •
                          c.simplex.1.1 ((Δ[n + 2]).δ i.succ (stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)))) := by abel
                  _ = 0 - 0 := by rw [hαK, hαc']
                  _ = 0 := sub_self 0
              have huv : kanPiMk u = kanPiMk v := Additive.ofMul.injective (φ.injective hφuv)
              obtain ⟨R⟩ := kanPiMk_eq_iff.mp huv.symm
              let HL := relStruct_last_to_homotopy_symm R
              refine ⟨HL.h, HL.h₀.trans hu_map, HL.h₁.trans hv_map, ?_⟩
              rw [HL.rel]; ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
              have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app u.comm (op ⦋q⦌)) ⟨σ, hσ⟩
              rw [hu_map] at h1; exact h1.symm
            · have hgt : d'' + 1 > n + 1 := by omega
              refine exists_relHomotopy_of_eq_boundary hE0 (hhigh (d'' + 1) hgt) (stdSimplex.δ 0 ≫ K) (boundary.ι 0 ≫ g) ?_
              ext ⟨⟨q⟩⟩ ⟨σ, hσ⟩
              have hns : ¬∀ x : Fin (d'' + 2), ∃ a, (stdSimplex.objEquiv σ).toOrderHom a = x := hσ
              push Not at hns; obtain ⟨i, hi⟩ := hns
              obtain ⟨σ', hσ'⟩ := factor_through_δ_of_miss ((stdSimplex.δ 0).app (op ⦋q⦌) σ) i.succ (fun a h =>
                hi a (Fin.ext (by
                  have hv : ((stdSimplex.objEquiv σ).toOrderHom a).1 + 1 = i.1 + 1 := congrArg Fin.val h
                  omega)))
              have hKj : K.app (op ⦋q⦌) ((stdSimplex.δ i.succ).app (op ⦋q⦌) σ') =
                  g.app (op ⦋q⦌) ((boundary.ι i.succ).app (op ⦋q⦌) σ') :=
                ConcreteCategory.congr_hom (NatTrans.congr_app (hK i.succ (Fin.succ_ne_zero i)) (op ⦋q⦌)) σ'
              change K.app (op ⦋q⦌) ((stdSimplex.δ 0).app (op ⦋q⦌) σ) = g.app (op ⦋q⦌) ((boundary.ι 0).app (op ⦋q⦌) σ)
              have hbg : (boundary.ι 0).app (op ⦋q⦌) σ = (boundary.ι i.succ).app (op ⦋q⦌) σ' := Subtype.ext hσ'.symm
              rw [hbg]; exact (congrArg (K.app (op ⦋q⦌)) hσ'.symm).trans hKj
          obtain ⟨H, hH0, hH1, hHb⟩ := hH
          obtain ⟨K', hK'⟩ := exists_boundary_extend_of_relHomotopy g K hK H hH0 hH1 hHb
          exact ⟨K', hK', fun h => absurd h heq⟩
    let bMap : relativeCellComplexOfMono.sigmaStdSimplex B.ι d ⟶ E := Sigma.desc (fun c => (cellExt c).choose)
    have hsq : relativeCellComplexOfMono.t B.ι d ≫ fd = relativeCellComplexOfMono.l B.ι d ≫ bMap := by
      refine (coproductIsCoproduct _).hom_ext fun ⟨c⟩ => ?_
      change c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι d ≫ fd =
        (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l B.ι d) ≫ bMap
      rw [c.ι_l, Category.assoc, Sigma.ι_desc, (cellExt c).choose_spec.1]
    let fd' : (S (d + 1) : SSet.{0}) ⟶ E := (relativeCellComplexOfMono.isPushout B.ι d).desc fd bMap hsq
    have hfd'_r : relativeCellComplexOfMono.r B.ι d ≫ fd' = fd :=
      (relativeCellComplexOfMono.isPushout B.ι d).inl_desc fd bMap hsq
    have hfd'_b : ∀ c : relativeCellComplexOfMono.Cell B.ι d,
        c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d ≫ fd' = (cellExt c).choose := fun c => by
      rw [(relativeCellComplexOfMono.isPushout B.ι d).inr_desc fd bMap hsq, Sigma.ι_desc]
    refine ⟨⟨fd', ?_, ?_⟩, hfd'_r⟩
    · rw [show Subcomplex.homOfLE (hB_le (d + 1)) = Subcomplex.homOfLE (hB_le d) ≫ relativeCellComplexOfMono.r B.ι d from rfl,
          Category.assoc, hfd'_r, hfd0]
    · intro hd σ
      by_cases hprev : n + 1 < d
      · have h1 : fd'.app (op ⦋n + 1⦌) ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι hd]; trivial⟩ =
            fd.app (op ⦋n + 1⦌) ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι hprev]; trivial⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hfd'_r (op ⦋n + 1⦌))
            ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι hprev]; trivial⟩
        rw [h1]; exact hfdn hprev σ
      · have hdn : d = n + 1 := by omega
        subst hdn
        let x : (S (n + 2) : SSet.{0}) _⦋n + 1⦌ := ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩
        have hconst_case : σ = constSimplex e_K (n + 1) →
            φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (fd'.app (op ⦋n + 1⦌) x)))) =
              σ.1.1 (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)) := fun hσ0 => by
          have hxB : x = (Subcomplex.homOfLE (hB_le (n + 2))).app (op ⦋n + 1⦌)
              ⟨constSimplex e_K (n + 1), (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨⦋n + 1⦌.const ⦋0⦌ 0, rfl⟩⟩ :=
            Subtype.ext hσ0
          have hf0 : fd'.app (op ⦋n + 1⦌) x = constSimplex e₀ (n + 1) := by
            rw [hxB]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app
              (by rw [show Subcomplex.homOfLE (hB_le (n + 2)) = Subcomplex.homOfLE (hB_le (n + 1)) ≫
                relativeCellComplexOfMono.r B.ι (n + 1) from rfl, Category.assoc, hfd'_r, hfd0] :
                Subcomplex.homOfLE (hB_le (n + 2)) ≫ fd' = SSet.const e₀) (op ⦋n + 1⦌)) _
          rw [hf0, hσ0]
          have h1 : reducedPtSimplex hred (constSimplex e₀ (n + 1)) = RelativeMorphism.const :=
            RelativeMorphism.ext (SSet.yonedaEquiv.injective (SSet.yonedaEquiv.apply_symm_apply _))
          rw [h1, ← kanPi_one_eq, ofMul_one, map_zero]; rfl
        have hx := relativeCellComplexOfMono.range_r_app_union_range_b_app B.ι (n + 1) (op ⦋n + 1⦌)
        have hmem : x ∈ Set.range ((relativeCellComplexOfMono.r B.ι (n + 1)).app (op ⦋n + 1⦌)) ∪
            Set.range ((relativeCellComplexOfMono.b B.ι (n + 1)).app (op ⦋n + 1⦌)) := hx ▸ Set.mem_univ x
        rcases hmem with ⟨y, hy⟩ | ⟨y, hy⟩
        · apply hconst_case
          have hmemB : σ ∈ B.obj (op ⦋n + 1⦌) := by
            rw [show σ = y.1 from (congrArg Subtype.val hy).symm]
            exact (hS_eq_B (n + 1) le_rfl).le (op ⦋n + 1⦌) y.2
          obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hmemB
          have hψ0 : ψ = ⦋n + 1⦌.const ⦋0⦌ 0 := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
          rw [← hψ, hψ0]
        · obtain ⟨c, τ, rfl⟩ := relativeCellComplexOfMono.ιSigmaStdSimplex_jointly_surjective y
          have hσc : σ = (E_K : SSet.{0}).map (stdSimplex.objEquiv τ).op c.simplex := by
            have h1 := congrArg Subtype.val hy
            have hτ' : τ = stdSimplex.objEquiv.symm (stdSimplex.objEquiv τ) := (stdSimplex.objEquiv.symm_apply_apply τ).symm
            rw [hτ'] at h1
            exact h1.symm.trans (c.b_app_ι_app_objEquiv_symm_val (stdSimplex.objEquiv τ))
          by_cases hτ : stdSimplex.objEquiv τ = 𝟙 ⦋n + 1⦌
          · have hτid : τ = stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌) := by
              apply stdSimplex.objEquiv.injective; simpa using hτ
            have hσeq : σ = c.simplex := by rw [hσc, hτ, op_id, Functor.map_id_apply]
            have hfval : fd'.app (op ⦋n + 1⦌) x = SSet.yonedaEquiv (cellExt c).choose := by
              rw [← hy, hτid]
              exact ConcreteCategory.congr_hom (NatTrans.congr_app (hfd'_b c) (op ⦋n + 1⦌)) _
            change φ (Additive.ofMul (kanPiMk (reducedPtSimplex hred (fd'.app (op ⦋n + 1⦌) x)))) = _
            rw [hfval, hσeq]; exact (cellExt c).choose_spec.2 rfl
          · apply hconst_case
            have hns : ¬Function.Surjective (stdSimplex.objEquiv τ).toOrderHom := fun hs => hτ (by
              let f : Fin (n + 2) →o Fin (n + 2) := (stdSimplex.objEquiv τ).toOrderHom
              have hinj := Finite.injective_iff_surjective.mpr hs
              have hsm : StrictMono f := f.monotone.strictMono_of_injective hinj
              have hle : ∀ k (hk : k < n + 2), k ≤ (f ⟨k, hk⟩).1 := by
                intro k; induction k with
                | zero => intro _; exact Nat.zero_le _
                | succ k ih =>
                  intro hk
                  have h1 := ih (by omega)
                  have h2 : (f ⟨k, by omega⟩).1 < (f ⟨k + 1, hk⟩).1 := hsm (by change k < k + 1; omega)
                  omega
              have hge : ∀ k (hk : k < n + 2), (f ⟨n + 1 - k, by omega⟩).1 ≤ n + 1 - k := by
                intro k; induction k with
                | zero => intro _; have h1 : (f ⟨n + 1, by omega⟩).1 < n + 2 := (f ⟨n + 1, by omega⟩).2; omega
                | succ k ih =>
                  intro hk
                  have h1 := ih (by omega)
                  have h2 : (f ⟨n + 1 - (k + 1), by omega⟩).1 < (f ⟨n + 1 - k, by omega⟩).1 :=
                    hsm (by change n + 1 - (k + 1) < n + 1 - k; omega)
                  omega
              ext a
              have ha2 : a.1 < n + 2 := a.2
              have h1 := hle a.1 ha2
              have h2 := hge (n + 1 - a.1) (by omega)
              have ha : (⟨n + 1 - (n + 1 - a.1), by omega⟩ : Fin (n + 2)) = ⟨a.1, ha2⟩ :=
                Fin.ext (by change n + 1 - (n + 1 - a.1) = a.1; omega)
              rw [ha] at h2
              have ha' : (⟨a.1, ha2⟩ : Fin (n + 2)) = a := Fin.ext rfl
              rw [ha'] at h1 h2
              change (f a).1 = a.1; omega)
            obtain ⟨j, τ', hτ'⟩ := factor_through_δ_of_boundary τ hns
            have hfac : stdSimplex.objEquiv τ = stdSimplex.objEquiv τ' ≫ SimplexCategory.δ j := by
              rw [← hτ']; rfl
            rw [hσc, hfac, op_comp, Functor.map_comp_apply,
                hEK_lt n (Nat.lt_succ_self n) ((E_K : SSet.{0}).map (SimplexCategory.δ j).op c.simplex)]
            exact Subtype.ext (eilenbergSub_const_mem _ _ (n + 2) n (n + 1) (Nat.lt_succ_self _) (stdSimplex.objEquiv τ'))
  let D0 : Data 0 := ⟨SSet.const e₀, by ext ⟨⟨q⟩⟩ _; rfl, fun h => absurd h (Nat.not_lt_zero _)⟩
  have hrec : ∃ seq : ∀ d : ℕ, Data d, ∀ d₁ d₂ (h : d₁ ≤ d₂),
      Subcomplex.homOfLE (S.monotone h) ≫ (seq d₂).1 = (seq d₁).1 := by
    let s0 : ∀ d : ℕ, Data d := Nat.rec D0 (fun d hd => (step d hd).1)
    refine ⟨s0, fun d₁ d₂ h => ?_⟩
    induction h with
    | refl => rw [show Subcomplex.homOfLE (S.monotone (le_refl d₁)) = 𝟙 _ from rfl, Category.id_comp]
    | @step d h ih =>
      rw [show Subcomplex.homOfLE (S.monotone (Nat.le_succ_of_le h)) =
            Subcomplex.homOfLE (S.monotone h) ≫ relativeCellComplexOfMono.r B.ι d from rfl,
          Category.assoc, (step d (s0 d)).2, ih]
  obtain ⟨seq, hcompat⟩ := hrec
  let ψ : (E_K : SSet.{0}) ⟶ E :=
    { app := fun q => TypeCat.ofHom fun σ =>
        (seq (q.unop.len + 1)).1.app q ⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩
      naturality := fun p q f => by
        ext σ
        let M := max (p.unop.len + 1) (q.unop.len + 1)
        have hpM : p.unop.len + 1 ≤ M := le_max_left _ _
        have hqM : q.unop.len + 1 ≤ M := le_max_right _ _
        have hσp : σ ∈ (S (p.unop.len + 1)).obj p := by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
        have hσq : (E_K : SSet.{0}).map f σ ∈ (S (q.unop.len + 1)).obj q := by
          rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
        have h1 : (seq M).1.app p ⟨σ, S.monotone hpM p hσp⟩ = (seq (p.unop.len + 1)).1.app p ⟨σ, hσp⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat _ M hpM) p) ⟨σ, hσp⟩
        have h2 : (seq M).1.app q ⟨(E_K : SSet.{0}).map f σ, S.monotone hqM q hσq⟩ =
            (seq (q.unop.len + 1)).1.app q ⟨(E_K : SSet.{0}).map f σ, hσq⟩ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat _ M hqM) q) ⟨(E_K : SSet.{0}).map f σ, hσq⟩
        have hnat := ConcreteCategory.congr_hom ((seq M).1.naturality f) ⟨σ, S.monotone hpM p hσp⟩
        change (seq (q.unop.len + 1)).1.app q ⟨(E_K : SSet.{0}).map f σ, hσq⟩ =
          E.map f ((seq (p.unop.len + 1)).1.app p ⟨σ, hσp⟩)
        rw [← h1, ← h2]; exact hnat }
  refine ⟨ψ, ?_, fun σ => (seq (n + 2)).2.2 (Nat.lt_succ_self _) σ⟩
  have heB : (⟨e_K, by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩ : (S 1 : SSet.{0}) _⦋0⦌) =
      (Subcomplex.homOfLE (hB_le 1)).app (op ⦋0⦌) ⟨e_K, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩ := rfl
  change (seq 1).1.app (op ⦋0⦌) _ = e₀
  rw [heB]
  have h1 : (seq 1).1.app (op ⦋0⦌) ((Subcomplex.homOfLE (hB_le 1)).app (op ⦋0⦌)
      ⟨e_K, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩) = constSimplex e₀ 0 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (seq 1).2.1 (op ⦋0⦌)) _
  exact h1.trans (hE0 (constSimplex e₀ 0) |> fun h => by
    change E.map (⦋0⦌.const ⦋0⦌ 0).op e₀ = e₀
    rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from by ext i; exact congrArg Fin.val (Fin.eq_zero i).symm,
        op_id, Functor.map_id_apply])

/-- Any pointed endomorphism `g : E ⟶ E` of an `n`-reduced Kan complex `E` with
`Subsingleton (kanPi E e₀ k)` for all `k > n + 1` that induces the identity on `kanPi E e₀ (n + 1)`
is simplicially homotopic to `𝟙 E`. -/
theorem singleGroup_skeletalHomotopy {E : SSet.{0}} [KanComplex E] (e₀ : E _⦋0⦌) (n : ℕ)
    (hred : ∀ k < n + 1, ∀ σ : E _⦋k⦌, σ = constSimplex e₀ k)
    (hhigh : ∀ k > n + 1, Subsingleton (kanPi E e₀ k))
    (g : E ⟶ E) (hg0 : g.app (op ⦋0⦌) e₀ = e₀)
    (hgn : ∀ σ : E _⦋n + 1⦌, kanPiMk (reducedPtSimplex hred (g.app (op ⦋n + 1⦌) σ)) =
      kanPiMk (reducedPtSimplex hred σ)) :
    ∃ H : E ⊗ Δ[1] ⟶ E, ι₀ ≫ H = 𝟙 E ∧ ι₁ ≫ H = g := by
  let B : E.Subcomplex := Subcomplex.ofSimplex e₀
  let S := skeletonOfMono B.ι
  have hS0 : S 0 = B := by rw [skeletonOfMono_zero]; ext ⟨⟨q⟩⟩ σ; simp [Subcomplex.range]
  have hB_le : ∀ d : ℕ, B ≤ S d := fun d => hS0 ▸ S.monotone (Nat.zero_le d)
  have hE0 : ∀ x : E _⦋0⦌, x = e₀ := fun x =>
    (hred 0 (Nat.zero_lt_succ n) x).trans (by
      change E.map (⦋0⦌.const ⦋0⦌ 0).op e₀ = e₀
      rw [show (⦋0⦌.const ⦋0⦌ 0) = 𝟙 ⦋0⦌ from by ext i; exact congrArg Fin.val (Fin.eq_zero i).symm,
          op_id, Functor.map_id_apply])
  let Data (d : ℕ) := { H : (S d : SSet.{0}) ⊗ Δ[1] ⟶ E //
    ι₀ ≫ H = (S d).ι ∧ ι₁ ≫ H = (S d).ι ≫ g ∧
    (Subcomplex.homOfLE (hB_le d) ▷ Δ[1]) ≫ H = SSet.const e₀ }
  let step : ∀ d (D : Data d), { D' : Data (d + 1) // (relativeCellComplexOfMono.r B.ι d ▷ Δ[1]) ≫ D'.1 = D.1 } := by
    intro d ⟨Hd, hHd0, hHd1, hHdB⟩
    have cellFill : ∀ c : relativeCellComplexOfMono.Cell B.ι d,
        ∃ Hc : Δ[d] ⊗ Δ[1] ⟶ E,
          ι₀ ≫ Hc = c.map ∧ ι₁ ≫ Hc = c.map ≫ g ∧
          (∂Δ[d].ι ▷ Δ[1]) ≫ Hc = ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι d) ▷ Δ[1]) ≫ Hd := by
      intro c
      let hb : (∂Δ[d] : SSet.{0}) ⊗ Δ[1] ⟶ E :=
        ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι d) ▷ Δ[1]) ≫ Hd
      have hcomm0 : ∂Δ[d].ι ≫ c.map = ι₀ ≫ hb := by
        dsimp only [hb]; rw [ι₀_comp_assoc, hHd0]; exact (c.ι_t_ι_eq_ι_l_b_ι.trans (by simp [c.ι_b_ι])).symm
      have hcomm1 : ∂Δ[d].ι ≫ (c.map ≫ g) = ι₁ ≫ hb := by
        dsimp only [hb]; rw [ι₁_comp_assoc, hHd1, ← Category.assoc]
        exact (congrArg (· ≫ g) (c.ι_t_ι_eq_ι_l_b_ι.trans (by simp [c.ι_b_ι]))).symm
      by_cases hlt : d < n + 1
      · exfalso
        have hc0 : c.simplex = constSimplex e₀ d := hred d hlt c.simplex
        exact c.notMem ⟨⟨c.simplex, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨⦋d⦌.const ⦋0⦌ 0, hc0.symm⟩⟩, rfl⟩
      · by_cases heq : d = n + 1
        · subst heq
          have hb_const : hb = SSet.const e₀ := by
            ext ⟨⟨q⟩⟩ ⟨⟨σ, hσ⟩, τ⟩
            have hmemB : (c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι (n + 1)).app (op ⦋q⦌) ⟨σ, hσ⟩ =
                (Subcomplex.homOfLE (hB_le (n + 1))).app (op ⦋q⦌)
                  ⟨constSimplex e₀ q, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨⦋q⦌.const ⦋0⦌ 0, rfl⟩⟩ := by
              apply Subtype.ext
              have h2 : ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι (n + 1)).app (op ⦋q⦌) ⟨σ, hσ⟩).1 =
                  (∂Δ[n + 1].ι ≫ c.map).app (op ⦋q⦌) ⟨σ, hσ⟩ := by
                change ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι (n + 1) ≫ (S (n + 1)).ι).app (op ⦋q⦌)) ⟨σ, hσ⟩ = _
                exact ConcreteCategory.congr_hom
                  (NatTrans.congr_app (c.ι_t_ι_eq_ι_l_b_ι.trans (congrArg (∂Δ[n + 1].ι ≫ ·) c.ι_b_ι)) (op ⦋q⦌)) ⟨σ, hσ⟩
              rw [h2]
              obtain ⟨j, σ', rfl⟩ := factor_through_δ_of_boundary σ hσ
              change c.map.app (op ⦋q⦌) ((stdSimplex.δ j).app (op ⦋q⦌) σ') = constSimplex e₀ q
              have hnat := ConcreteCategory.congr_hom ((stdSimplex.δ j ≫ c.map).naturality (stdSimplex.objEquiv σ').op)
                (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
              have hσ'eq : (Δ[n]).map (stdSimplex.objEquiv σ').op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = σ' := by
                apply stdSimplex.objEquiv.injective; ext a; rfl
              rw [← hσ'eq]; change ((Δ[n]).map _ ≫ (stdSimplex.δ j ≫ c.map).app (op ⦋q⦌)) _ = _
              rw [hnat]; change E.map (stdSimplex.objEquiv σ').op
                ((stdSimplex.δ j ≫ c.map).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) = constSimplex e₀ q
              rw [hred n (Nat.lt_succ_self n) ((stdSimplex.δ j ≫ c.map).app (op ⦋n⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)))]
              exact eilenbergSub_const_mem E e₀ (q + 1) n q (Nat.lt_succ_self q) (stdSimplex.objEquiv σ')
            change Hd.app (op ⦋q⦌) ((c.ιSigmaBoundary ≫ relativeCellComplexOfMono.t B.ι (n + 1)).app (op ⦋q⦌) ⟨σ, hσ⟩, τ) = constSimplex e₀ q
            rw [hmemB]
            exact ConcreteCategory.congr_hom (NatTrans.congr_app hHdB (op ⦋q⦌))
              ((⟨constSimplex e₀ q, (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr ⟨⦋q⦌.const ⦋0⦌ 0, rfl⟩⟩, τ) : ((B : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌))
          let u : E.PtSimplex (n + 1) e₀ := reducedPtSimplex hred c.simplex
          let v : E.PtSimplex (n + 1) e₀ := reducedPtSimplex hred (g.app (op ⦋n + 1⦌) c.simplex)
          have hu_map : u.map = c.map := rfl
          have hv_map : v.map = c.map ≫ g := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
            exact SSet.yonedaEquiv.apply_symm_apply _
          obtain ⟨R⟩ := kanPiMk_eq_iff.mp (hgn c.simplex)
          let HL := relStruct_last_to_homotopy_symm R
          refine ⟨HL.h, HL.h₀.trans hu_map, HL.h₁.trans hv_map, ?_⟩
          change (∂Δ[n + 1].ι ▷ Δ[1]) ≫ HL.h = hb
          rw [HL.rel, hb_const]; ext ⟨⟨q⟩⟩ _; rfl
        · have hgt : d > n + 1 := by omega
          obtain ⟨K, hK0, hKb⟩ := exists_cylinder_fill c.map hb hcomm0
          obtain ⟨L, hL0, hL1, hLb⟩ := exists_relHomotopy_of_eq_boundary hE0 (hhigh d hgt) (ι₁ ≫ K) (c.map ≫ g) (by
            rw [← ι₁_comp_assoc, hKb, hcomm1])
          obtain ⟨Hc, hHc0, hHc1, hHcb⟩ := exists_cylinder_comp K L hL0.symm (by rw [hLb])
          exact ⟨Hc, hHc0.trans hK0, hHc1.trans hL1, hHcb.trans hKb⟩
    have hpo : IsPushout (relativeCellComplexOfMono.t B.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.l B.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.r B.ι d ▷ Δ[1])
        (relativeCellComplexOfMono.b B.ι d ▷ Δ[1]) :=
      (relativeCellComplexOfMono.isPushout B.ι d).map (MonoidalCategory.tensorRight Δ[1])
    let colS := isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
      (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell B.ι d) => (Δ[d] : SSet.{0})))
    let colP := coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell B.ι d) => (Δ[d] ⊗ Δ[1] : SSet.{0}))
    let bMap : (relativeCellComplexOfMono.sigmaStdSimplex B.ι d) ⊗ Δ[1] ⟶ E :=
      (Limits.IsColimit.coconePointUniqueUpToIso colS colP).hom ≫ Sigma.desc (fun c => (cellFill c).choose)
    have hbMap : ∀ c : relativeCellComplexOfMono.Cell B.ι d,
        (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ bMap = (cellFill c).choose := fun c => by
      dsimp only [bMap]; rw [← Category.assoc]
      have hι : (c.ιSigmaStdSimplex ▷ Δ[1]) ≫ (Limits.IsColimit.coconePointUniqueUpToIso colS colP).hom =
          Sigma.ι (fun (_ : relativeCellComplexOfMono.Cell B.ι d) => (Δ[d] ⊗ Δ[1] : SSet.{0})) c :=
        Limits.IsColimit.comp_coconePointUniqueUpToIso_hom colS colP ⟨c⟩
      rw [hι, Sigma.ι_desc]
    have hsq : (relativeCellComplexOfMono.t B.ι d ▷ Δ[1]) ≫ Hd =
        (relativeCellComplexOfMono.l B.ι d ▷ Δ[1]) ≫ bMap := by
      have hcol := isColimitOfPreserves (MonoidalCategory.tensorRight Δ[1])
        (coproductIsCoproduct (fun (_ : relativeCellComplexOfMono.Cell B.ι d) => (∂Δ[d] : SSet.{0})))
      refine hcol.hom_ext fun ⟨c⟩ => ?_
      change (c.ιSigmaBoundary ▷ Δ[1]) ≫ (relativeCellComplexOfMono.t B.ι d ▷ Δ[1]) ≫ Hd =
          (c.ιSigmaBoundary ▷ Δ[1]) ≫ (relativeCellComplexOfMono.l B.ι d ▷ Δ[1]) ≫ bMap
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, c.ι_l,
          comp_whiskerRight_assoc ∂Δ[d].ι c.ιSigmaStdSimplex, hbMap c, (cellFill c).choose_spec.2.2]
    let Hd' : (S (d + 1) : SSet.{0}) ⊗ Δ[1] ⟶ E := hpo.desc Hd bMap hsq
    have hHd'_r : (relativeCellComplexOfMono.r B.ι d ▷ Δ[1]) ≫ Hd' = Hd := hpo.inl_desc Hd bMap hsq
    have hHd'_b : ∀ c : relativeCellComplexOfMono.Cell B.ι d,
        ((c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d) ▷ Δ[1]) ≫ Hd' = (cellFill c).choose := fun c => by
      rw [comp_whiskerRight_assoc, hpo.inr_desc Hd bMap hsq, hbMap c]
    refine ⟨⟨Hd', ?_, ?_, ?_⟩, hHd'_r⟩
    · refine (relativeCellComplexOfMono.isPushout B.ι d).hom_ext ?_ ?_
      · rw [← ι₀_comp_assoc, hHd'_r, hHd0]; rfl
      · refine (coproductIsCoproduct _).hom_ext fun ⟨c⟩ => ?_
        change (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d) ≫ ι₀ ≫ Hd' =
            c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d ≫ (S (d + 1)).ι
        rw [← ι₀_comp_assoc, hHd'_b c, (cellFill c).choose_spec.1, c.ι_b_ι]
    · refine (relativeCellComplexOfMono.isPushout B.ι d).hom_ext ?_ ?_
      · rw [← ι₁_comp_assoc, hHd'_r, hHd1]; rfl
      · refine (coproductIsCoproduct _).hom_ext fun ⟨c⟩ => ?_
        change (c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d) ≫ ι₁ ≫ Hd' =
            c.ιSigmaStdSimplex ≫ relativeCellComplexOfMono.b B.ι d ≫ (S (d + 1)).ι ≫ g
        rw [← ι₁_comp_assoc, hHd'_b c, (cellFill c).choose_spec.2.1, ← Category.assoc, ← Category.assoc,
            Category.assoc c.ιSigmaStdSimplex, c.ι_b_ι]
    · rw [show Subcomplex.homOfLE (hB_le (d + 1)) = Subcomplex.homOfLE (hB_le d) ≫ relativeCellComplexOfMono.r B.ι d from rfl,
          comp_whiskerRight_assoc, hHd'_r, hHdB]
  let H0 : Data 0 :=
    ⟨SSet.const e₀,
     by ext ⟨⟨q⟩⟩ ⟨x, hx⟩
        have hxB : x ∈ B.obj (op ⦋q⦌) := hS0 ▸ hx
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hxB
        have hφ0 : φ = ⦋q⦌.const ⦋0⦌ 0 := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
        change constSimplex e₀ q = x; rw [← hφ, hφ0],
     by ext ⟨⟨q⟩⟩ ⟨x, hx⟩
        have hxB : x ∈ B.obj (op ⦋q⦌) := hS0 ▸ hx
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hxB
        have hφ0 : φ = ⦋q⦌.const ⦋0⦌ 0 := by ext i; exact congrArg Fin.val (Fin.eq_zero _)
        change constSimplex e₀ q = g.app (op ⦋q⦌) x; rw [← hφ, hφ0]
        have hnat : g.app (op ⦋q⦌) (E.map (⦋q⦌.const ⦋0⦌ 0).op e₀) = E.map (⦋q⦌.const ⦋0⦌ 0).op (g.app (op ⦋0⦌) e₀) :=
          ConcreteCategory.congr_hom (g.naturality (⦋q⦌.const ⦋0⦌ 0).op) e₀
        rw [hnat, hg0],
     by ext ⟨⟨q⟩⟩ _; rfl⟩
  have hrec : ∃ seq : ∀ d : ℕ, Data d, ∀ d₁ d₂ (h : d₁ ≤ d₂),
      (Subcomplex.homOfLE (S.monotone h) ▷ Δ[1]) ≫ (seq d₂).1 = (seq d₁).1 := by
    let s0 : ∀ d : ℕ, Data d := Nat.rec H0 (fun d hd => (step d hd).1)
    refine ⟨s0, fun d₁ d₂ h => ?_⟩
    induction h with
    | refl => rw [show Subcomplex.homOfLE (S.monotone (le_refl d₁)) = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp]
    | @step d h ih =>
      rw [show Subcomplex.homOfLE (S.monotone (Nat.le_succ_of_le h)) =
            Subcomplex.homOfLE (S.monotone h) ≫ relativeCellComplexOfMono.r B.ι d from rfl,
          comp_whiskerRight_assoc, (step d (s0 d)).2, ih]
  obtain ⟨seq, hcompat⟩ := hrec
  let H : E ⊗ Δ[1] ⟶ E :=
    { app := fun q => TypeCat.ofHom fun ⟨σ, τ⟩ =>
        (seq (q.unop.len + 1)).1.app q
          ((⟨σ, by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial⟩, τ) :
            ((S (q.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj q)
      naturality := fun p q ψ => by
        ext ⟨σ, τ⟩
        let M := max (p.unop.len + 1) (q.unop.len + 1)
        have hpM : p.unop.len + 1 ≤ M := le_max_left _ _
        have hqM : q.unop.len + 1 ≤ M := le_max_right _ _
        have hσp : σ ∈ (S (p.unop.len + 1)).obj p := by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
        have hσq : E.map ψ σ ∈ (S (q.unop.len + 1)).obj q := by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
        have h1 : (seq M).1.app p ((⟨σ, S.monotone hpM p hσp⟩, τ) : ((S M : SSet.{0}) ⊗ Δ[1]).obj p) =
            (seq (p.unop.len + 1)).1.app p ((⟨σ, hσp⟩, τ) : ((S (p.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj p) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat _ M hpM) p)
            ((⟨σ, hσp⟩, τ) : ((S (p.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj p)
        have h2 : (seq M).1.app q ((⟨E.map ψ σ, S.monotone hqM q hσq⟩, (Δ[1]).map ψ τ) : ((S M : SSet.{0}) ⊗ Δ[1]).obj q) =
            (seq (q.unop.len + 1)).1.app q ((⟨E.map ψ σ, hσq⟩, (Δ[1]).map ψ τ) : ((S (q.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj q) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (hcompat _ M hqM) q)
            ((⟨E.map ψ σ, hσq⟩, (Δ[1]).map ψ τ) : ((S (q.unop.len + 1) : SSet.{0}) ⊗ Δ[1]).obj q)
        have hnat := ConcreteCategory.congr_hom ((seq M).1.naturality ψ)
          ((⟨σ, S.monotone hpM p hσp⟩, τ) : ((S M : SSet.{0}) ⊗ Δ[1]).obj p)
        change (seq (q.unop.len + 1)).1.app q ((⟨E.map ψ σ, hσq⟩, (Δ[1]).map ψ τ) : _) =
          E.map ψ ((seq (p.unop.len + 1)).1.app p ((⟨σ, hσp⟩, τ) : _))
        rw [← h1, ← h2]; exact hnat }
  refine ⟨H, ?_, ?_⟩
  · ext ⟨⟨q⟩⟩ σ
    have hσ : σ ∈ (S (q + 1)).obj (op ⦋q⦌) := by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
    let x : (S (q + 1) : SSet.{0}) _⦋q⦌ := ⟨σ, hσ⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (seq (q + 1)).2.1 (op ⦋q⦌)) x
    have harg : ((⟨σ, hσ⟩, (ι₀.app (op ⦋q⦌) σ).2) : ((S (q + 1) : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌)) = ι₀.app (op ⦋q⦌) x := rfl
    change (seq (q + 1)).1.app (op ⦋q⦌) ((⟨σ, hσ⟩, (ι₀.app (op ⦋q⦌) σ).2) : _) = σ
    rw [harg]; exact h1
  · ext ⟨⟨q⟩⟩ σ
    have hσ : σ ∈ (S (q + 1)).obj (op ⦋q⦌) := by rw [skeletonOfMono_obj_eq_top B.ι (Nat.lt_succ_self _)]; trivial
    let x : (S (q + 1) : SSet.{0}) _⦋q⦌ := ⟨σ, hσ⟩
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (seq (q + 1)).2.2.1 (op ⦋q⦌)) x
    have harg : ((⟨σ, hσ⟩, (ι₁.app (op ⦋q⦌) σ).2) : ((S (q + 1) : SSet.{0}) ⊗ Δ[1]).obj (op ⦋q⦌)) = ι₁.app (op ⦋q⦌) x := rfl
    change (seq (q + 1)).1.app (op ⦋q⦌) ((⟨σ, hσ⟩, (ι₁.app (op ⦋q⦌) σ).2) : _) = g.app (op ⦋q⦌) σ
    rw [harg]; exact h1

end SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan
